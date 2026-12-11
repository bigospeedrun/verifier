import Submission.M100
import Submission.M128
import Submission.M129
import Submission.M131
import Submission.M134
import Submission.M137
import Submission.M139
import Submission.M145
import Submission.M4
import Submission.M85
import Submission.M90
import Submission.M92
import Submission.M96
import Submission.M97
import Submission.M98

set_option autoImplicit true
set_option maxHeartbeats 800000

/-! ### merged from `FrontierH2_Q3_MargM7Scan` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `kpass` (M7): the flag scan and the zero fill

STATUS (M7 kpass, continued from the status note in M7Math): this file is NOT in lakefile.toml (it has
unfinished goals: `m7_Z`, the flag scan, fails in its two `IEnds.set` branches and the final loop).
Proved and registered: M7Math, Rad, Dec, Fin, Code, Step, Inv, Loops, Loops2 (`m7_hloop` = whole
scatter, cost `hi*(din*(lo*(cat*160+20)+30)+20)+10`). Still to do: flag scan (this file), product
scan (lo/hi/din from `m7Dn`, products bounded by `∏ new ≤ space` once other dims >= 1), zero fill,
surjectivity of `h2Q3MRad` onto `range ∏ new` (to get `M7Ctx.hB` from the spec's word bound via
`m7_final` with `x := |a-cells|`), assembly into `IMeets` and the `H2Q3MPart`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Finset Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem m7_Z {σ : State} {r : Set ℤ} {F dp f m : ℕ} (hS : Std lim)
    (l0 : σ.loc 0 = F) (l1 : σ.loc 1 = dp) (l2 : σ.loc 2 = f) (l3 : σ.loc 3 = m)
    (hsp : dp+F ≤ lim.space) (hl : ∀ j < F, ((dp+j : ℕ) : ℤ) ∈ r) (hf : f < F)
    (hm : (m : ℤ) ≤ lim.word) :
    IEnds lim P d h2q3m7Z σ r (40*F+60) fun σ' r' =>
      (∀ x, x ≠ 15 → x ≠ 17 → σ'.loc x = σ.loc x) ∧ σ'.mem = σ.mem ∧ r' = r ∧
      σ'.loc 17 = if (m = 0 ∨ ∃ g < F, g ≠ f ∧ σ.mem (dp+g) = 0) then 1 else 0 := by
  have hw := hS.const_le
  have hsw := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  unfold h2q3m7Z
  have hFw : (F : ℤ) ≤ lim.word := cS _ (by omega)
  refine IEnds.seq 10 (Q₁ := fun σ' r' => r' = r ∧ σ'.mem = σ.mem ∧
      (∀ x, x ≠ 17 → σ'.loc x = σ.loc x) ∧ σ'.loc 17 = if m = 0 then 1 else 0)
    (IEnds.ite (c := v 3 =' k 0) (by m5s [l3, hm]) (by m5s [l3, hm])
    (fun hc => ?_) (fun hc => ?_) (by simp [Cond.cost, Expr.cost])) ?_ (by omega)
  · refine IEnds.set (by m5s [hw]) (by m5s [hw]) (by simp [Expr.cost, Cond.cost]) ?_
    have : m = 0 := by simpa [Cond.Holds, Expr.val, l3] using hc
    refine ⟨rfl, rfl, fun x hx => ?_, ?_⟩
    · simp [Function.update_apply, hx]
    · simp [this, Function.update_apply, Expr.val]
  · refine IEnds.set (by m5s [hw]) (by m5s [hw]) (by simp [Expr.cost, Cond.cost]) ?_
    have : m ≠ 0 := by intro h; apply hc; simp [Cond.Holds, Expr.val, l3, h]
    refine ⟨rfl, rfl, fun x hx => ?_, ?_⟩
    · simp [Function.update_apply, hx]
    · simp [this, Function.update_apply, Expr.val]
  rintro σ0 r0 ⟨rfl, hm0, hl0, h17⟩
  have k0 : ∀ x, x ≠ 17 → σ0.loc x = σ.loc x := hl0
  refine (IEnds.for (σ := σ0) (r := r0) (i := 15) (hi := v 0) (body := .ite (v 15 =' v 2) .skip
      (.ite (M (v 1 +' v 15) =' k 0) (.set 17 (k 1)) .skip)) (T := 40*F+60-10)
    (fun j σ1 r1 => r1 = r0 ∧ σ1.mem = σ.mem ∧ (∀ x, x ≠ 15 → x ≠ 17 → σ1.loc x = σ.loc x) ∧
      σ1.loc 17 = if (m = 0 ∨ ∃ g < j, g ≠ f ∧ σ.mem (dp+g) = 0) then 1 else 0) F 30 ?_ ?_ ?_ ?_
    hFw ?_)
  · refine ⟨rfl, hm0, fun x h15 h17' => ?_, ?_⟩
    · simp [Function.update_apply, h15, h17', k0]
    · simp [Function.update_apply, h17]
  · rintro j σ1 r1 hj hl15 ⟨hr1, hm1, hloc, h171⟩
    have e1 : σ1.loc 1 = dp := by rw [hloc 1 (by omega) (by omega)]; exact l1
    have e2 : σ1.loc 2 = f := by rw [hloc 2 (by omega) (by omega)]; exact l2
    have hjw : (j : ℤ) ≤ lim.word := cS _ (by omega)
    have hdw : ((dp + j : ℕ) : ℤ) ≤ lim.word := cS _ (by omega)
    have hds : ((dp+j : ℕ) : ℤ) < lim.space := by exact_mod_cast (by omega : dp + j < lim.space)
    have hlj' : (dp : ℤ)+j ∈ r1 := by rw [hr1]; exact_mod_cast hl j hj
    have hds' : (dp : ℤ)+j < lim.space := by push_cast at hds; exact hds
    have hdw' : (dp : ℤ)+j ≤ lim.word := by push_cast at hdw; exact hdw
    have hdp : (0:ℤ) ≤ dp+j := by positivity
    have hlj : ((dp + j : ℕ) : ℤ) ∈ r1 := by rw [hr1]; exact hl j hj
    have hfin : ∀ b : Prop, ∀ [Decidable b], ∀ σ2 : State, (σ2.loc 15 = j) →
        (∀ x, x ≠ 15 → x ≠ 17 → σ2.loc x = σ.loc x) → σ2.mem = σ.mem →
        σ2.loc 17 = (if (m = 0 ∨ ∃ g < j, g ≠ f ∧ σ.mem (dp+g) = 0) ∨ b then 1 else 0) →
        (b ↔ (j ≠ f ∧ σ.mem (dp+j) = 0)) →
        σ2.loc 15 = j ∧ (r1 = r0 ∧ { σ2 with loc := Function.update σ2.loc 15 ((j : ℤ)+1) }.mem = σ.mem ∧
          (∀ x, x ≠ 15 → x ≠ 17 → { σ2 with loc := Function.update σ2.loc 15 ((j : ℤ)+1) }.loc x = σ.loc x) ∧
          { σ2 with loc := Function.update σ2.loc 15 ((j : ℤ)+1) }.loc 17 =
            if (m = 0 ∨ ∃ g < j+1, g ≠ f ∧ σ.mem (dp+g) = 0) then 1 else 0) := by
      intro b _ σ2 h15 hl2 hm2 h172 hb
      refine ⟨h15, hr1, hm2, fun x h15' h17' => ?_, ?_⟩
      · simp [Function.update_apply, h15', hl2 x h15' h17']
      · simp only [Function.update_apply]
        rw [if_neg (by omega), h172]
        refine if_congr ?_ rfl rfl
        constructor
        · rintro ((h | ⟨g, hg, h⟩) | h)
          · exact Or.inl h
          · exact Or.inr ⟨g, by omega, h⟩
          · exact Or.inr ⟨j, by omega, hb.1 h⟩
        · rintro (h | ⟨g, hg, h⟩)
          · exact Or.inl (Or.inl h)
          · rcases Nat.lt_succ_iff_lt_or_eq.1 hg with hg | hg
            · exact Or.inl (Or.inr ⟨g, hg, h⟩)
            · subst hg; exact Or.inr (hb.2 h)
    refine IEnds.ite (by m5s [e2, hl15, hjw]) (by m5s [e2, hl15, hjw]) (fun hc => ?_) (fun hc => ?_)
      (by simp [Cond.cost, Expr.cost])
    · have hjf : j = f := by simpa [Cond.Holds, Expr.val, e2, hl15] using hc
      refine IEnds.skip (hfin False σ1 hl15 hloc hm1 (by simpa using h171) ?_)
      simp [hjf]
    · have hjf : j ≠ f := by intro h; apply hc; simp [Cond.Holds, Expr.val, e2, hl15, h]
      refine IEnds.ite (by m5s [e1, hl15, hdw, hjw, e2, hds, hdw', hds', hdp, hlj']) ?_ (fun hc2 => ?_) (fun hc2 => ?_)
        (by simp [Cond.cost, Expr.cost])
      · m5s [e1, hl15, hlj, hm1]
      · have h0 : σ1.mem (dp+j) = 0 := by
          simpa [Cond.Holds, Expr.val, e1, hl15, hm1] using hc2
        refine IEnds.set (by m5s [hw]) (by m5s [hw]) (by simp [Expr.cost, Cond.cost]) ?_
        refine hfin True _ (by simpa [Function.update_apply] using hl15)
          (fun x h15 h17 => by simp [Function.update_apply, h17, hloc x h15 h17]) hm1
          (by simp [Function.update_apply, Expr.val]) ?_
        simp [hjf, ← hm1, h0]
      · have h0 : σ1.mem (dp+j) ≠ 0 := by
          intro h; apply hc2; simpa [Cond.Holds, Expr.val, e1, hl15, hm1] using h
        refine IEnds.skip (hfin False σ1 hl15 hloc hm1 (by simpa using h171) ?_)
        simp [hjf, ← hm1, h0]
  · rintro σ1 r1 hl15 ⟨hr1, hm1, hloc, h171⟩
    exact ⟨hloc, hm1, hr1, h171⟩
  · rintro j σ1 r1 hj hl15 ⟨hr1, hm1, hloc, h171⟩
    have e0 : σ1.loc 0 = F := by rw [hloc 0 (by omega) (by omega)]; exact l0
    refine ⟨by m5s [e0, hFw], by simp [Expr.val, e0], reads_reg (by simp [oracleNativeRegisterExpr])⟩
  · simp [Expr.cost]; omega

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM7Meets` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `kpass` (M7): the whole body
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Finset Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

/-- The body: the flag scan, then (nonzero) products, zero fill, scatter, dims store; or just the
dims store. The dims store is last, so the scatter reads the original cells. -/
def h2q3m7Body2 : Stmt :=
  h2q3m7Z ;; .ite (v 17 =' k 0) (h2q3m7U ;; h2q3m7Main) (.store (v 1 +' v 2) (v 3))

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem m7_cost (a b c m cat F : ℕ) (ha : 1 ≤ a) (hc : 1 ≤ c) (hm : 1 ≤ m) :
    40*F+60+4+(40*F+60 + (10+(20*(a*m*c)+10)+(c*(b*(a*(cat*160+20)+10+10)+10+10)+10)+10)) ≤
      400*((a*b*c)*(cat+1)+a*m*c+F+1) := by
  have e : c*(b*(a*(cat*160+20)+10+10)+10+10) = 160*(a*b*c*cat)+20*(a*b*c)+20*(b*c)+20*c := by ring
  have h1 : b*c ≤ a*b*c := by
    have : a*b*c = a*(b*c) := by ring
    rw [this]; exact Nat.le_mul_of_pos_left _ ha
  have h2 : c ≤ a*m*c := by
    have := Nat.mul_le_mul_right c (Nat.mul_le_mul ha hm); simpa using this
  have h3 : (a*b*c)*(cat+1) = a*b*c*cat + a*b*c := by ring
  omega

theorem m7_flag_zero {F : ℕ} {mem : ℕ → ℤ} {dims : Fin F → ℕ} {f : Fin F} {m dp : ℕ}
    (hseg : Seg mem dp (List.ofFn fun f => (dims f : ℤ)))
    (hfl : m = 0 ∨ ∃ g < F, g ≠ f.val ∧ mem (dp+g) = 0) : ∏ g, Function.update dims f m g = 0 := by
  rcases hfl with h | ⟨g, hg, hne, h0⟩
  · exact Finset.prod_eq_zero (Finset.mem_univ f) (by simp [h])
  · have : dims ⟨g, hg⟩ = 0 := by
      have := hseg g (by simpa using hg)
      rw [h0] at this; simp at this; exact_mod_cast this.symm
    refine Finset.prod_eq_zero (Finset.mem_univ ⟨g, hg⟩) ?_
    rw [Function.update_of_ne (fun e => hne (by simpa using congrArg Fin.val e))]; exact this

theorem m7_meets {addr : ℕ} (hP : P[addr]? = some h2q3m7Body2) {F : ℕ} (mem : ℕ → ℤ) (live : Set ℤ)
    (dims : Fin F → ℕ) (z : (Fin F → ℕ) → ℤ) (f : Fin F) (m dp um cat a a' top : ℕ) (hS : Std lim)
    (hm : (m : ℤ) ≤ lim.word) (hseg : Seg mem dp (List.ofFn fun f => (dims f : ℤ)))
    (hdspan : oracleLightDenseSpan live dp F) (hum : H2Q3SIn live 0 top um (dims f*cat))
    (hmap : ∀ i < dims f, ∀ p < cat, mem (um+i*cat+p) < m) (hArr : H2Q3MArr dims z mem a)
    (hin : oracleLightDenseSpan live a (∏ f, dims f) ∧ a+∏ f, dims f ≤ lim.space) (htop : top ≤ a')
    (hs : a'+∏ g, Function.update dims f m g ≤ lim.space)
    (hdis : (a'+∏ g, Function.update dims f m g ≤ a ∨ a+∏ g, dims g ≤ a')) (hdpa : dp+F ≤ a')
    (hW : ∀ k ∈ h2Q3MBox (Function.update dims f m), ∑ i ∈ Finset.range (dims f),
      (h2Q3MCnt mem um cat (k f) i : ℤ)*|z (Function.update k f i)| ≤ lim.word) :
    IMeets lim P addr d [(F : ℤ),(dp : ℤ),(f.val : ℤ),(m : ℤ),(um : ℤ),(cat : ℤ),(a : ℤ),(a' : ℤ)]
      mem live (400*((∏ g, dims g)*(cat+1)+(∏ g, Function.update dims f m g)+F+1))
      (fun _ μ' r' => M7Post live mem dims z f m dp um cat a a' μ' r') := by
  have hw := hS.const_le
  have hsw := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  have hfF := f.2
  have hsp : dp+F ≤ lim.space := by omega
  have hdl : ∀ j < F, ((dp+j : ℕ) : ℤ) ∈ live := fun j hj => by
    have := hdspan j (by positivity) (by exact_mod_cast hj); simpa using this
  have hdm : ∀ g < F, mem (dp+g) = ((m7Dn dims g : ℕ) : ℤ) := fun g hg => by
    rw [hseg g (by simpa using hg)]; simp [m7Dn, hg]
  refine IMeets.of_body hP ?_
  unfold h2q3m7Body2
  set σ0 : State := ⟨frame [(F : ℤ),(dp : ℤ),(f.val : ℤ),(m : ℤ),(um : ℤ),(cat : ℤ),(a : ℤ),(a' : ℤ)], mem⟩
    with hσ0
  refine IEnds.thenI (40*F+60) (m7_Z (σ := σ0) (r := live) (F := F) (dp := dp) (f := f.val) (m := m) hS
    (by simp [σ0, frame]) (by simp [σ0, frame]) (by simp [σ0, frame]) (by simp [σ0, frame]) hsp hdl hfF hm)
    (by omega) ?_
  rintro σ1 r1 ⟨hloc, hm1, hr1, h17⟩
  subst hr1
  have hmem1 : σ1.mem = mem := hm1
  have hl : ∀ x, x < 8 → σ1.loc x = σ0.loc x := fun x hx => hloc x (by omega) (by omega)
  have l0 : σ1.loc 0 = F := by rw [hl 0 (by omega)]; simp [σ0, frame]
  have l1 : σ1.loc 1 = dp := by rw [hl 1 (by omega)]; simp [σ0, frame]
  have l2 : σ1.loc 2 = f.val := by rw [hl 2 (by omega)]; simp [σ0, frame]
  have l3 : σ1.loc 3 = m := by rw [hl 3 (by omega)]; simp [σ0, frame]
  have l4 : σ1.loc 4 = um := by rw [hl 4 (by omega)]; simp [σ0, frame]
  have l5 : σ1.loc 5 = cat := by rw [hl 5 (by omega)]; simp [σ0, frame]
  have l6 : σ1.loc 6 = a := by rw [hl 6 (by omega)]; simp [σ0, frame]
  have l7 : σ1.loc 7 = a' := by rw [hl 7 (by omega)]; simp [σ0, frame]
  have h17' : σ1.loc 17 = if (m = 0 ∨ ∃ g < F, g ≠ f.val ∧ mem (dp+g) = 0) then 1 else 0 := by
    rw [h17]
  have hw17 : (1 : ℤ) ≤ lim.word := by omega
  by_cases hfl : (m = 0 ∨ ∃ g < F, g ≠ f.val ∧ mem (dp+g) = 0)
  · rw [if_pos hfl] at h17'
    have hP0 := m7_flag_zero hseg hfl
    have hdf : dp+f.val < lim.space := by omega
    have hdf' : (dp : ℤ)+f.val < lim.space := by exact_mod_cast hdf
    have hdw' : (dp : ℤ)+f.val ≤ lim.word := by have := cS (dp+f.val) (by omega); push_cast at this; exact this
    have hT : ((dp : ℤ)+f.val).toNat = dp+f.val := by omega
    refine IEnds.ite (by m5s [h17', hw17]) (by m5s [h17', hw17]) (fun hc => ?_) (fun hc => ?_)
      (by simp [Cond.cost, Expr.cost]; omega)
    · exfalso; simp [Cond.Holds, Expr.val, h17'] at hc
    · refine IEnds.store (by m5s [l1, l2, hdf', hdw', hw]) (by m5s [l3, hm]) (by m5s [l1, l2, hdf', hw])
        (by m5s [hw]) (by m5s [hw]) (by simp [Cond.cost, Expr.cost]; omega) ?_
      simp only [Expr.val, Op.eval, l1, l2, l3, hT, hmem1]
      refine m7_post hseg hdpa hArr hmap (fun y hy hne => ?_) (by simp)
        (fun o ho => by rw [hP0] at ho; omega) (Set.subset_insert _ _) (fun o ho => by rw [hP0] at ho; omega)
      simp only [Function.update_apply]; rw [if_neg (by omega)]
  · rw [if_neg hfl] at h17'
    push_neg at hfl
    have hm1' : 1 ≤ m := by have := hfl.1; omega
    have hpos : ∀ g : Fin F, g ≠ f → 1 ≤ dims g := fun g hg => by
      have h1 := hfl.2 g.val g.2 (fun e => hg (Fin.ext e))
      have h2 := hdm g.val g.2
      simp only [m7Dn, g.2, dif_pos] at h2
      rw [h2] at h1
      have : dims ⟨g.val, g.2⟩ ≠ 0 := fun e => h1 (by simp [e])
      have := Nat.pos_of_ne_zero this; simp at this ⊢; omega
    have hlo := (m7_pos dims f hpos).1
    have hhi := (m7_pos dims f hpos).2
    refine IEnds.ite (by m5s [h17', hw17]) (by m5s [h17', hw17]) (fun hc => ?_) (fun hc => ?_)
      (by simp [Cond.cost, Expr.cost]; omega)
    · refine (m7_nz hS hm hseg hdspan hum hmap hArr hin htop hs hdis hdpa hW hm1' hpos hmem1
        l0 l1 l2 l3 l4 l5 l6 l7).mono ?_ (fun σ' r' h => h)
      have := m7_cost (m7Lo dims f) (dims f) (m7Hi dims f) m cat F hlo hhi hm1'
      rw [m7_prod_split dims f, m7_prod_upd dims f m]
      simp only [Cond.cost, Expr.cost]
      omega
    · exfalso; apply hc; simp [Cond.Holds, Expr.val, h17']

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM7Part` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `kpass` (M7): the part

STATUS: DONE. `h2Q3M_m7_kpass_done` (constant 400). Chain: Math, Rad, Dec, Fin, Code, Step, Inv,
Loops, Loops2 (scatter), Scan (`m7_Z` flag scan), Prod (`m7_U` products), Zero (`m7_zero`), Surj
(`m7_rad_surj`), WB (`m7_hB`: spec word bound to the scatter's), Main (`m7_main`), Post, Nz, Nz2,
Nz3 (`m7_nz`), Meets (`h2q3m7Body2`: the dims store is LAST so the scatter reads original cells,
`m7_meets`), this file. The spec's input hypothesis is `oracleLightDenseSpan live a (∏ dims) ∧
a+∏ dims ≤ lim.space` (not `H2Q3SIn .. top`: the input may sit above the output, for kron's ping-pong),
with `top ≤ a'` and the disjointness `a'+∏' ≤ a ∨ a+∏ ≤ a'`; the proof used it only for cell liveness and
the `< space`, `∏dims ≤ space` facts. The code of M7Code (`h2q3m7Body`) is superseded by `h2q3m7Body2`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

/-- The part; the constant is `400`. -/
def h2q3m7Part : H2Q3MPart 1 (fun A _ => A.kpass) (fun _ _ => True) (H2Q3MKpassSpec 400) where
  lib _ := [h2q3m7Body2]
  len := 1
  hlen _ := rfl
  ent := ![0]
  spec := by
    intro A P base hown hinst _
    have hA : A.kpass = base := by simpa using hown 0
    have hP : P[A.kpass]? = some h2q3m7Body2 := by
      rw [hA]; simpa using hinst 0 (by simp)
    intro lim d F mem live dims z f m dp um cat a a' top hS _ hm hseg hdspan hum hmap hArr hin htop hs hdis
      hdpa hW
    exact m7_meets hP mem live dims z f m dp um cat a a' top hS hm hseg hdspan hum hmap hArr hin htop hs
      hdis hdpa hW

/-- (M7, M) -/
theorem h2Q3M_m7_kpass_done : type_of% @h2Q3M_m7_kpass := ⟨400, ⟨h2q3m7Part⟩⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunFmt` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run` (M10): fixed program and formats of the sub-skeleton

Plan and stub list: `MARG_RUN_PLAN.md`. Stubs: `FrontierH2_Q3_MargRunParts`.

**Library** at `b = A.run`: `b` MAIN, `b+1` COPY' (`h2q3m9Body`, the proved M9 body, with a
disjointness spec instead of `top ≤ vp`), `b+2` RHO, `b+3` NTAB, `b+4` ZERO (the M3 leaves).
All other blocks are **inline** in MAIN: the run is called at depth `d` with only `d+4 ≤ depth`,
and `kron` needs three levels, so `kron`, `copy`, `keyTab` must be called from MAIN's own body.

**Registers of MAIN** (frame `0 r₀, 1 s₀, 2 s₁, 3 us, 4 grp', 5 a, 6 w`):
`7 rd, 8 ra, 9 dsc, 10 geo, 11 count, 12 cols, 13 tags, 14 bank, 15 sites, 16 F, 17 grp, 18 pol,
19 smpT, 20 NC` (HDR); `21 desc₀, 22 τ, 23 code, 24 L, 25 sbt` (CLS); `26 rr, 27 bw, 28 bi, 29 sm,
30 kt₀` (LAY); `31 IN` (DIMS); `32 um₀, 33 sc, 34 OUT, 35 V, 36 a₁, 37 a₂` (SETUP); `38 flag`;
`39` sink; `40–52` DIMS/UNITS temporaries; `56–70` BLOCKS/TAGBLK/COPYS; `71–79` RECS (`72` = end).

**Layout** from `w` (`h2q3mrLay`): `rr` (3 sums), `bw` (`count·F`, then `sites` bases scratch), `bi`
(`count`), `sm` (`8F`: `dp` din-for-kron, `dq` dout, `dz` din copy, `tp` `[um,cat,dout]`, `ktp`
`[kt,5^n]`), `kt₀` (key tables `Σ cat·5^n`; also the NTAB scratch during DIMS), `um₀` (maps
`Σ din·cat`), `sc` (unit scratch `Σ h2Q3MScr`), `a₁`, `a₂` (ping-pong buffers of `V = max(in,out)`).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

/-! ## The program -/

section Code

variable (A : H2Q3MAddr)

/-- HDR: the routes, dictionary, descriptor and geometry records. -/
def h2q3mrHdr : Stmt :=
  .set 7 (M (v 0 +' k 1)) ;; .set 8 (M (v 7 +' k 1)) ;; .set 9 (M (v 7 +' k 2)) ;;
  .set 10 (M (v 7 +' k 3)) ;; .set 11 (M (v 8 +' k 5)) ;; .set 12 (M (v 8 +' k 4)) ;;
  .set 13 (M (v 8 +' k 3)) ;; .set 14 (M (v 8 +' k 2)) ;; .set 15 (M (v 9)) ;;
  .set 16 (M (v 10)) ;; .set 17 (M (v 0 +' k 8)) ;; .set 18 (M (v 0 +' k 5)) ;;
  .set 19 (M (v 0 +' k 6)) ;; .set 20 (M (v 18))

/-- CLS: the class of record `s₀` (its descriptor), `L`, the sample pointers `sbt`. -/
def h2q3mrCls : Stmt :=
  .set 21 (M (v 17 +' k 5 *' v 1 +' k 3)) ;; .set 22 (M (v 21)) ;; .set 23 (M (v 21 +' k 1)) ;;
  .set 24 (M (v 3 +' k 2)) ;; .set 25 (v 19 +' (v 22 *' v 20 +' v 23) *' v 16)

/-- LAY: the fixed part of the layout. -/
def h2q3mrLayS : Stmt :=
  .set 26 (v 6) ;; .set 27 (v 6 +' k 4) ;; .set 28 (v 27 +' v 11 *' v 16 +' v 15) ;;
  .set 29 (v 28 +' v 11) ;; .set 30 (v 29 +' k 8 *' v 16)

/-- DIMS: per unit `din` (`RHO`, `NTAB`, as M3's `PA`), `cat`, `5^n`; the sums `K, M, Sc` at `rr`;
`IN = Π din` (`0` if some `din = 0`). -/
def h2q3mrDims : Stmt :=
  .set 48 (k 0) ;; .set 49 (k 0) ;; .set 50 (k 0) ;; .set 51 (k 1) ;; .set 52 (k 0) ;;
  .set 41 (v 3) ;;
  Stmt.for 40 (v 16) (
    .set 42 (M (v 41)) ;; .set 43 (M (v 41 +' k 5)) ;;
    .call (A.run+2) [v 41] 44 ;;
    .call (A.run+3) [v 30, v 42] 39 ;;
    .set 45 (k 0) ;;
    .ite (.lt (v 44) (v 42 +' k 1)) (.set 45 (M (v 30 +' v 42 *' (v 42 +' k 2) +' v 44 +' k 1))) .skip ;;
    .set 46 (k 1) ;; Stmt.for 47 (v 42) (.set 46 (v 46 *' k 5)) ;;
    .store (v 29 +' v 40) (v 45) ;; .store (v 29 +' k 2 *' v 16 +' v 40) (v 45) ;;
    .store (v 29 +' k 3 *' v 16 +' k 3 *' v 40 +' k 1) (v 43) ;;
    .store (v 29 +' k 6 *' v 16 +' k 2 *' v 40 +' k 1) (v 46) ;;
    .set 48 (v 48 +' v 43 *' v 46) ;; .set 49 (v 49 +' v 45 *' v 43) ;;
    .set 50 (v 50 +' ((v 42 +' k 2) *' (v 42 +' k 2) +' k 4 *' (v 42 +' v 24 +' k 4) +' k 16)) ;;
    .ite (.lt (v 45) (k 1)) (.set 52 (k 1)) (.ite (.lt (k 0) (v 52)) .skip (.set 51 (v 51 *' v 45))) ;;
    .set 41 (v 41 +' (k 14 +' k 3 *' v 24))) ;;
  .store (v 26) (v 48) ;; .store (v 26 +' k 1) (v 49) ;; .store (v 26 +' k 2) (v 50) ;;
  .ite (.lt (k 0) (v 52)) (.set 31 (k 0)) (.set 31 (v 51))

/-- UNITS: per unit `keyTab` (returns `dout`) and `umap`; the tables `dq`, `tp`, `ktp`;
`OUT = Π dout` (`0` if some `dout = 0`). -/
def h2q3mrUnits : Stmt :=
  .set 41 (v 3) ;; .set 42 (v 30) ;; .set 43 (v 32) ;; .set 45 (k 1) ;; .set 46 (k 0) ;;
  Stmt.for 40 (v 16) (
    .set 47 (M (v 29 +' k 3 *' v 16 +' k 3 *' v 40 +' k 1)) ;;
    .set 48 (M (v 29 +' k 6 *' v 16 +' k 2 *' v 40 +' k 1)) ;;
    .set 49 (M (v 29 +' v 40)) ;; .set 50 (M (v 25 +' v 40)) ;;
    .call A.keyTab [v 41, v 50, v 42, v 33] 44 ;;
    .store (v 29 +' v 16 +' v 40) (v 44) ;;
    .store (v 29 +' k 3 *' v 16 +' k 3 *' v 40) (v 43) ;;
    .store (v 29 +' k 3 *' v 16 +' k 3 *' v 40 +' k 2) (v 44) ;;
    .store (v 29 +' k 6 *' v 16 +' k 2 *' v 40) (v 42) ;;
    .call A.umap [v 41, v 42, v 43, v 33] 39 ;;
    .ite (.lt (v 44) (k 1)) (.set 46 (k 1)) .skip ;;
    .set 42 (v 42 +' v 47 *' v 48) ;; .set 43 (v 43 +' v 49 *' v 47) ;;
    .set 41 (v 41 +' (k 14 +' k 3 *' v 24))) ;;
  .ite (.lt (k 0) (v 46)) (.set 34 (k 0))
    (.set 34 (k 1) ;; Stmt.for 40 (v 16) (.set 34 (v 34 *' M (v 29 +' v 16 +' v 40))))

/-- SETUP: `bases`, `bidx`, UNITS, `V`, the buffers (zeroed, so live). -/
def h2q3mrSetup : Stmt :=
  .call A.bases [v 0, v 22, v 27] 39 ;;
  .set 32 (v 30 +' M (v 26)) ;; .set 33 (v 32 +' M (v 26 +' k 1)) ;;
  .call A.bidx [v 3, v 16, v 27, v 28, v 11, v 33] 39 ;;
  h2q3mrUnits A ;;
  .set 35 (v 31) ;; .ite (.lt (v 31) (v 34)) (.set 35 (v 34)) .skip ;;
  .set 36 (v 33 +' M (v 26 +' k 2)) ;; .set 37 (v 36 +' v 35) ;;
  .call (A.run+4) [v 36, v 35 +' v 35] 39

/-- COPYS: `copy'` for the records `[s, e)` (`56`, `59`) at column `cc` (`61`) from `ya` (`63`),
value pointers from `v` (`57`). -/
def h2q3mrCopys : Stmt :=
  .set 66 (v 57) ;;
  Stmt.for 65 (v 59 -' v 56) (
    .set 67 (v 17 +' k 5 *' (v 56 +' v 65)) ;;
    .set 68 (M (v 67 +' k 3)) ;; .set 69 (M (v 67 +' k 4)) ;; .set 70 (M (v 67 +' k 2)) ;;
    .call (A.run+1) [v 16, v 68, v 69, v 70, v 29 +' k 6 *' v 16, v 63, v 29 +' v 16, v 66, v 12, v 61] 39 ;;
    .set 66 (v 66 +' v 70 *' v 12))

/-- TAGBLK: the tag `t` (`58`) of the block `[s, e)`: per column `agg`, reset `dp`, `kron`, COPYS;
then `v += Σ keys·cols`. -/
def h2q3mrTagblk : Stmt :=
  .set 62 (v 14 +' v 58 *' (v 12 *' v 11)) ;;
  Stmt.for 61 (v 12) (
    .call A.agg [v 28, v 11, v 62 +' v 61, v 12, v 36, v 31] 39 ;;
    Stmt.for 64 (v 16) (.store (v 29 +' v 64) (M (v 29 +' k 2 *' v 16 +' v 64))) ;;
    .call A.kron [v 16, v 29, v 29 +' k 3 *' v 16, v 36, v 37, v 35] 63 ;;
    h2q3mrCopys A) ;;
  Stmt.for 64 (v 59 -' v 56) (.set 57 (v 57 +' M (v 17 +' k 5 *' (v 56 +' v 64) +' k 2) *' v 12))

/-- BLOCKS: the maximal blocks of equal tag of `[s₀, s₁)` (records are tag-sorted within a class). -/
def h2q3mrBlocks : Stmt :=
  .set 56 (v 1) ;; .set 57 (v 5) ;;
  .while (.lt (v 56) (v 2)) (
    .set 58 (M (v 17 +' k 5 *' v 56)) ;; .set 59 (v 56 +' k 1) ;; .set 60 (k 1) ;;
    .while (.lt (k 0) (v 60))
      (.ite (.lt (v 59) (v 2))
        (.ite (.eq (M (v 17 +' k 5 *' v 59)) (v 58)) (.set 59 (v 59 +' k 1)) (.set 60 (k 0)))
        (.set 60 (k 0))) ;;
    h2q3mrTagblk A ;; .set 56 (v 59))

/-- FILL: after HDR, under `s₀ < s₁` and `0 < cols`. Flag `38`: `0` values written, `1` zero fill. -/
def h2q3mrFill : Stmt :=
  h2q3mrCls ;; h2q3mrLayS ;; h2q3mrDims A ;;
  .ite (.lt (k 0) (v 31)) (h2q3mrSetup A ;; h2q3mrBlocks A ;; .set 38 (k 0)) (.set 38 (k 1))

/-- PRE: HDR, then FILL or flag `0`. -/
def h2q3mrPre : Stmt :=
  h2q3mrHdr ;;
  .ite (.lt (v 1) (v 2)) (.ite (.lt (k 0) (v 12)) (h2q3mrFill A) (.set 38 (k 0))) (.set 38 (k 0))

/-- RECS: the group records `[tag, entry, keys, valPtr]` at `grp'+4s`, the value pointers from `a`;
zero fill if the flag is `1`. End in `72`. -/
def h2q3mrRecs : Stmt :=
  .set 72 (v 5) ;;
  Stmt.for 73 (v 2 -' v 1) (
    .set 74 (v 1 +' v 73) ;; .set 75 (v 17 +' k 5 *' v 74) ;; .set 76 (M (v 75 +' k 2)) ;;
    .set 77 (v 76 *' v 12) ;; .set 78 (v 4 +' k 4 *' v 74) ;;
    .store (v 78) (M (v 75)) ;; .store (v 78 +' k 1) (M (v 75 +' k 1)) ;;
    .store (v 78 +' k 2) (v 76) ;; .store (v 78 +' k 3) (v 72) ;;
    .ite (.lt (k 0) (v 38)) (Stmt.for 79 (v 77) (.store (v 72 +' v 79) (k 0))) .skip ;;
    .set 72 (v 72 +' v 77))

/-- MAIN. -/
def h2q3mrMain : Stmt := h2q3mrPre A ;; h2q3mrRecs ;; .set 0 (v 72)

/-- The run library at `A.run`. -/
def h2q3mrLib : Program :=
  [h2q3mrMain A, h2q3m9Body, h2q3m3Rho, h2q3m3Ntab (A.run+4), h2q3m3Zero]

end Code

/-! ## Mathematical objects of a run -/

section Math

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3MObj C x hp)

/-- The records of the run. -/
def h2q3mrIn (s₀ s₁ : ℕ) : Finset (Fin o.ng) := Finset.univ.filter fun s => s₀ ≤ s.val ∧ s.val < s₁

/-- Value cells of the records of `[s₀, s₁)`. -/
def h2q3mrTot (s₀ s₁ : ℕ) : ℕ := ∑ s ∈ h2q3mrIn o s₀ s₁, o.O.keys (o.gs s)*o.D.cols

/-- The value pointer of record `s` (prefix sums from `a`). -/
def h2q3mrVP (s₀ a : ℕ) (s : Fin o.ng) : ℕ := a+h2q3mrTot o s₀ s.val

/-- The clock of `H2Q3MRunSpec` (without `c`). -/
def h2q3mrBudget (τ : Fin o.T) (cl : (o.G.fam τ).Cls) (s₀ s₁ : ℕ) : ℕ :=
  (o.L+2)^3*h2Q3MClassW C o.G o.sel o.smp τ cl*(o.D.tags*o.D.cols)+
    ∑ s ∈ h2q3mrIn o s₀ s₁, ((o.F+1)*o.O.keys (o.gs s)*o.D.cols+1)+1+
      ∑ f, h2Q3SUW ((o.G.fam τ).U f)

/-- The list-length part of `keyTab`'s clock (gap G3, fixed: it is at most `3·Σ_f h2Q3SUW`, the last
term of `h2q3mrBudget`; `pre` pays for it inside its clock, from the sample length caps). -/
def h2q3mrKT (τ : Fin o.T) (cl : (o.G.fam τ).Cls) : ℕ :=
  ∑ f, (((o.G.fam τ).U f).n+1)*(o.L+2)*
    (∑ p : ((o.G.fam τ).uact (selPolicy C (o.sel τ)) cl f).Pre, (o.smp τ cl f p).length)*
    2^((o.G.fam τ).U f).n

open Classical in
/-- The padded input of tag `t`, column `cc` (`agg` over the bank). -/
def h2q3mrX (τ : Fin o.T) (cl : (o.G.fam τ).Cls) (mem : ℕ → ℤ) (t cc : ℕ) :
    (Fin o.F → ℕ) → ℤ := fun i =>
  ∑ β ∈ Finset.univ.filter (fun β => h2Q3MBIdx (o.G.fam τ) cl (o.G.bw τ β) =
      (h2Q3MRad (h2Q3MDin (o.G.fam τ) cl) i : ℤ)), mem (o.D.cell t (o.D.rank β).val cc)

open Classical in
/-- The value `copy` writes for record `s`, slot `tt`, column `cc`, in mathematical form: the
Kronecker output of the record's tag at the slot indices of the slot words (`0` for a `-1`
component or a word without a slot). -/
def h2q3mrCV (τ : Fin o.T) (cl : (o.G.fam τ).Cls) (mem : ℕ → ℤ) (s : Fin o.ng) (tt cc : ℕ) : ℤ :=
  if ∀ f : Fin o.F, 0 ≤ mem (o.keyPtr s+tt*(2*o.F)+2*f.val) then
    if ∀ f : Fin o.F, ((mem (o.descPtr s+2+2*f.val)).toNat, (mem (o.keyPtr s+tt*(2*o.F)+2*f.val)).toNat) ∈
        h2Q3MSlots ((o.G.fam τ).U f) ((o.G.fam τ).uact (selPolicy C (o.sel τ)) cl f)
          ((o.G.fam τ).clsρ cl f) (o.smp τ cl f) then
      h2Q3MKr (h2Q3MDin (o.G.fam τ) cl) (h2Q3MMats (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl)
        Finset.univ (h2q3mrX o τ cl mem (o.O.tag (o.gs s)) cc)
        (fun f => (h2Q3MSlots ((o.G.fam τ).U f) ((o.G.fam τ).uact (selPolicy C (o.sel τ)) cl f)
          ((o.G.fam τ).clsρ cl f) (o.smp τ cl f)).idxOf
          ((mem (o.descPtr s+2+2*f.val)).toNat, (mem (o.keyPtr s+tt*(2*o.F)+2*f.val)).toNat))
    else 0
  else 0

/-- **Gap G1** (`H2Q3ODescOK`): every nonnegative slot word of a group is the raw-key word pair of a
key fitting the descriptor's word `ω_f`. -/
def H2Q3MRSlotsFit (mem : ℕ → ℤ) (s : Fin o.ng) : Prop :=
  ∃ (τ : Fin o.T) (c : (o.G.fam τ).Cls) (p : ∀ f, ((o.G.fam τ).uact (selPolicy C (o.sel τ)) c f).Pre)
    (ω : ∀ f, Word ((o.G.fam τ).U f).n),
    Seg mem (o.descPtr s) ([(τ.val : ℤ),(h2Q3ClsCode (o.G.fam τ) c : ℤ)] ++
      (List.finRange o.F).flatMap fun f => [((p f).val : ℤ),(h2Q3WordCode (ω f) : ℤ)]) ∧
    ∀ t < o.O.keys (o.gs s), ∀ f : Fin o.F, 0 ≤ mem (o.keyPtr s+t*(2*o.F)+2*f.val) →
      ∃ κ, ((o.G.fam τ).uact (selPolicy C (o.sel τ)) c f).KeyFits ((o.G.fam τ).clsρ c f) (p f) (ω f) κ ∧
        Seg mem (o.keyPtr s+t*(2*o.F)+2*f.val) (h2Q3RawKeyWords ((o.G.fam τ).U f) κ)

/-- **Gaps G1, G2** (`H2Q3ORoutesAt'`): slot words fit, and records of one class are sorted by tag. -/
def H2Q3MROwnFix (mem : ℕ → ℤ) : Prop :=
  (∀ s, H2Q3MRSlotsFit o mem s) ∧
  ∀ s s' : Fin o.ng, s ≤ s' → mem (o.descPtr s) = mem (o.descPtr s') →
    mem (o.descPtr s+1) = mem (o.descPtr s'+1) → o.O.tag (o.gs s) ≤ o.O.tag (o.gs s')

/-- The class of the run: every record of `[s₀, s₁)` has the descriptor class `(τ, cl)`. -/
def H2Q3MRCls (τ : Fin o.T) (cl : (o.G.fam τ).Cls) (mem : ℕ → ℤ) (s₀ s₁ : ℕ) : Prop :=
  (o.G.fam τ).ValidCls o.D.anchor cl ∧ s₀ ≤ s₁ ∧ s₁ ≤ o.ng ∧
  ∀ s : Fin o.ng, s₀ ≤ s.val → s.val < s₁ → mem (o.descPtr s) = (τ.val : ℤ) ∧
    mem (o.descPtr s+1) = (h2Q3ClsCode (o.G.fam τ) cl : ℤ)

end Math

/-! ## Contracts of PRE and RECS (the composition reads only these) -/

section Contracts

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

/-- The frame of MAIN. -/
def h2q3mrFrame {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3MObj C x hp)
    (s₀ s₁ us grp' a w : ℕ) : List ℤ :=
  [(o.r₀ : ℤ),(s₀ : ℤ),(s₁ : ℤ),(us : ℤ),(grp' : ℤ),(a : ℤ),(w : ℤ)]

/-- After PRE: the frame registers, the flag in `38`, memory changed only in `[a, w+Ws)`;
flag `0`: the values of every record (`h2q3mrCV`, live); flag `1`: `0 < cols`, records exist, and
some padded dimension is `0`. -/
def H2Q3MRPrePost (o : H2Q3MObj C x hp) (τ : Fin o.T) (cl : (o.G.fam τ).Cls) (mem : ℕ → ℤ)
    (live : Set ℤ) (s₀ s₁ us grp' a w : ℕ) (σ : State) (r : Set ℤ) : Prop :=
  (∀ i < 7, σ.loc i = (h2q3mrFrame o s₀ s₁ us grp' a w).getD i 0) ∧
  (σ.loc 38 = 0 ∨ σ.loc 38 = 1) ∧ σ.loc 12 = (o.D.cols : ℤ) ∧ σ.loc 17 = (o.grp : ℤ) ∧
  SameOn (fun y => y < a ∨ w+h2Q3MWs (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl o.D.count ≤ y)
    mem σ.mem ∧ live ⊆ r ∧
  (σ.loc 38 = 0 → ∀ s ∈ h2q3mrIn o s₀ s₁, ∀ tt < o.O.keys (o.gs s), ∀ cc < o.D.cols,
    σ.mem (h2q3mrVP o s₀ a s+tt*o.D.cols+cc) = h2q3mrCV o τ cl mem s tt cc ∧
    ((h2q3mrVP o s₀ a s+tt*o.D.cols+cc : ℕ) : ℤ) ∈ r) ∧
  (σ.loc 38 = 1 → 0 < o.D.cols ∧ s₀ < s₁ ∧ ∏ f, h2Q3MDin (o.G.fam τ) cl f = 0)

/-- After RECS: the end in `72`, the records, the zero fill under flag `1`. -/
def H2Q3MRRecsPost (o : H2Q3MObj C x hp) (μ : ℕ → ℤ) (live : Set ℤ) (s₀ s₁ grp' a fl : ℕ)
    (σ : State) (r : Set ℤ) : Prop :=
  σ.loc 72 = ((a+h2q3mrTot o s₀ s₁ : ℕ) : ℤ) ∧
  SameOn (fun y => (fl = 0 ∨ y < a ∨ a+h2q3mrTot o s₀ s₁ ≤ y) ∧
    ∀ s ∈ h2q3mrIn o s₀ s₁, y < grp'+4*s.val ∨ grp'+4*s.val+4 ≤ y) μ σ.mem ∧ live ⊆ r ∧
  ∀ s ∈ h2q3mrIn o s₀ s₁,
    Seg σ.mem (grp'+4*s.val) [(o.O.tag (o.gs s) : ℤ),(o.O.entry (o.gs s) : ℤ),
      (o.O.keys (o.gs s) : ℤ),(h2q3mrVP o s₀ a s : ℤ)] ∧ oracleLightDenseSpan r (grp'+4*s.val) 4 ∧
    (fl = 1 → ∀ i < o.O.keys (o.gs s)*o.D.cols, σ.mem (h2q3mrVP o s₀ a s+i) = 0 ∧
      ((h2q3mrVP o s₀ a s+i : ℕ) : ℤ) ∈ r)

end Contracts

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunParts` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run` (M10): stubs and the proved composition

`h2Q3M_m10_run_of_parts : type_of% @h2Q3M_m10_run` is proved here from the stubs below (plan:
`MARG_RUN_PLAN.md`). The program is fixed (`FrontierH2_Q3_MargRunFmt`).

STATUS: composition proved; the stubs `env_frame`, `recs`, `copyD`, `value`, `value_zero` and `pre`
are open. The spec gaps are fixed: G1+G2 (`H2Q3ODescOK` slot-fit conjunct, `H2Q3ORoutesAt'` order
`(τ, code, tag)`) give `h2Q3MR_gap_owner`, proved below; G3 (the clock of `H2Q3MRunSpec` and
`h2Q3MFillWork` carry `Σ_f h2Q3SUW`, resp. `h2Q3SmpWork`) is in `h2q3mrBudget`, so `pre`'s clock is
`c·budget` and `pre` itself shows `keyTab`'s list term `h2q3mrKT ≤ 3·Σ_f h2Q3SUW`; G4 (the unit word
bound) is a hypothesis of `H2Q3MRunSpec`, passed on to `pre`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

section Stubs

variable (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage)

/-- (S) The environment only reads memory below `fr₀` (and is monotone in the live set). -/
theorem h2Q3MR_env_frame (lim : Limits) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (o : H2Q3MObj C x hp) (mem μ : ℕ → ℤ) (live r : Set ℤ)
    (h : H2Q3MEnv C Q Nb M ε ps lim o mem live) (hμ : ∀ y < o.fr₀, μ y = mem y) (hr : live ⊆ r) :
    H2Q3MEnv C Q Nb M ε ps lim o μ r := by
  sorry

/-- (L, split as in the plan) **PRE**: HDR, then (records and columns) FILL = CLS, LAY, DIMS,
SETUP (bases, bidx, UNITS, buffers), BLOCKS (TAGBLK, COPYS); otherwise flag `0`. -/
theorem h2Q3MR_pre (c2 c3 c4 c5 c6 c8 : ℕ) : ∃ c : ℕ, ∀ (A : H2Q3MAddr) (P : Program),
    Installed P A.run (h2q3mrLib A) →
    H2Q3MBasesSpec C Q Nb M ε ps c2 A P → H2Q3MBidxSpec c3 A P → H2Q3MKeyTabSpec c4 A P →
    H2Q3MUmapSpec c5 A P → H2Q3MAggSpec c6 A P → H2Q3MKronSpec c8 A P →
    ∀ (lim : Limits) (d : ℕ) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3MObj C x hp)
      (mem : ℕ → ℤ) (live : Set ℤ) (τ : Fin o.T) (cl : (o.G.fam τ).Cls) (s₀ s₁ us top grp' a w : ℕ),
      H2Q3MEnv C Q Nb M ε ps lim o mem live → Std lim → d+4 ≤ lim.depth →
      H2Q3MRCls o τ cl mem s₀ s₁ →
      H2Q3MUnits (o.G.fam τ) (selPolicy C (o.sel τ)) cl mem live us top →
      o.fr₀ ≤ grp' → grp'+4*o.ng ≤ top → top ≤ a → a+h2q3mrTot o s₀ s₁ ≤ w →
      w+h2Q3MWs (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl o.D.count ≤ lim.space →
      (((5^(h2QSites x hp+1) : ℕ) : ℤ) ≤ lim.word) → H2Q3MBankWord o.D mem lim →
      ((h2Q3SUnitWord (h2QSites x hp) o.L : ℕ) : ℤ) ≤ lim.word → H2Q3MROwnFix o mem →
      IEnds lim P d (h2q3mrPre A) ⟨frame (h2q3mrFrame o s₀ s₁ us grp' a w), mem⟩ live
        (c*h2q3mrBudget o τ cl s₀ s₁)
        (H2Q3MRPrePost o τ cl mem live s₀ s₁ us grp' a w) := by
  sorry

/-- (M) **RECS**: the group records and the value pointers; zero fill under flag `1`. -/
theorem h2Q3MR_recs : ∃ c : ℕ, ∀ (lim : Limits) (P : Program) (d : ℕ) {x : OracleInst} [NeZero x.p]
    {hp : 0 < x.p} (o : H2Q3MObj C x hp) (μ : ℕ → ℤ) (r : Set ℤ) (σ : State)
    (s₀ s₁ us grp' a w fl : ℕ),
    H2Q3MEnv C Q Nb M ε ps lim o μ r → Std lim → s₀ ≤ s₁ → s₁ ≤ o.ng → o.fr₀ ≤ grp' →
    grp'+4*o.ng ≤ a → a+h2q3mrTot o s₀ s₁ ≤ lim.space → (fl = 0 ∨ fl = 1) → σ.mem = μ →
    (∀ i < 7, σ.loc i = (h2q3mrFrame o s₀ s₁ us grp' a w).getD i 0) → σ.loc 38 = (fl : ℤ) →
    σ.loc 12 = (o.D.cols : ℤ) → σ.loc 17 = (o.grp : ℤ) →
    IEnds lim P d h2q3mrRecs σ r
      (c*(∑ s ∈ h2q3mrIn o s₀ s₁, (o.O.keys (o.gs s)*o.D.cols+1)+1))
      (H2Q3MRRecsPost o μ r s₀ s₁ grp' a fl) := by
  sorry

/-- (S) **COPY'**: the proved M9 body with `ktp`, `dp` disjoint from the values (instead of
`ktp+2F, dp+F ≤ top ≤ vp`, which no run layout meets: the tables live above `w`). Copy of
`m9_meets` with the disjunctions in `HC`. -/
theorem h2Q3MR_copyD : ∀ {lim : Limits} {P : Program} {d addr : ℕ} (_ : P[addr]? = some h2q3m9Body)
    (F : ℕ) (mem : ℕ → ℤ) (live : Set ℤ) (kt pw dout : Fin F → ℕ)
    (desc kp keys ktp ya dp vp cols cl : ℕ), Std lim →
    (∀ f : Fin F, Seg mem (ktp+2*f.val) [(kt f : ℤ),(pw f : ℤ)]) →
    Seg mem dp (List.ofFn fun f => (dout f : ℤ)) →
    (ktp+2*F ≤ vp ∨ vp+keys*cols ≤ ktp) → (dp+F ≤ vp ∨ vp+keys*cols ≤ dp) →
    ktp+2*F ≤ lim.space → dp+F ≤ lim.space → cl < cols → vp+keys*cols ≤ lim.space →
    oracleLightDenseSpan live ktp (2*F) → oracleLightDenseSpan live dp F →
    oracleLightDenseSpan live desc (2+2*F) → desc+(2+2*F) ≤ lim.space →
    (∀ f : Fin F, 0 ≤ mem (desc+2+2*f.val)) →
    oracleLightDenseSpan live kp (keys*(2*F)) → kp+keys*(2*F) ≤ lim.space →
    oracleLightDenseSpan live ya (∏ f, dout f) → ya+∏ f, dout f ≤ lim.space →
    (∀ i < ∏ f, dout f, |mem (ya+i)| ≤ lim.word) →
    (∀ t < keys, ∀ f : Fin F, 0 ≤ mem (kp+t*(2*F)+2*f.val) →
      ((kt f+(mem (desc+2+2*f.val)).toNat*pw f+(mem (kp+t*(2*F)+2*f.val)).toNat : ℕ) : ℤ) ∈ live ∧
      kt f+(mem (desc+2+2*f.val)).toNat*pw f+(mem (kp+t*(2*F)+2*f.val)).toNat < lim.space ∧
      (0 ≤ mem (kt f+(mem (desc+2+2*f.val)).toNat*pw f+(mem (kp+t*(2*F)+2*f.val)).toNat) →
        (mem (kt f+(mem (desc+2+2*f.val)).toNat*pw f+(mem (kp+t*(2*F)+2*f.val)).toNat)).toNat <
          dout f)) →
    (kp+keys*(2*F) ≤ vp ∨ vp+keys*cols ≤ kp) → (desc+(2+2*F) ≤ vp ∨ vp+keys*cols ≤ desc) →
    (ya+∏ f, dout f ≤ vp ∨ vp+keys*cols ≤ ya) →
    (∀ t < keys, ∀ f : Fin F, 0 ≤ mem (kp+t*(2*F)+2*f.val) →
      (kt f+(mem (desc+2+2*f.val)).toNat*pw f+(mem (kp+t*(2*F)+2*f.val)).toNat < vp ∨
        vp+keys*cols ≤ kt f+(mem (desc+2+2*f.val)).toNat*pw f+(mem (kp+t*(2*F)+2*f.val)).toNat)) →
    IMeets lim P addr d [(F : ℤ),(desc : ℤ),(kp : ℤ),(keys : ℤ),(ktp : ℤ),(ya : ℤ),(dp : ℤ),
        (vp : ℤ),(cols : ℤ),(cl : ℤ)] mem live (400*((keys+1)*(F+1)))
      (fun _ μ' r' => SameOn (fun y => y < vp ∨ vp+keys*cols ≤ y ∨
          ∀ t < keys, y ≠ vp+t*cols+cl) mem μ' ∧ live ⊆ r' ∧
        (∀ t < keys, ((vp+t*cols+cl : ℕ) : ℤ) ∈ r') ∧
        ∀ t < keys, μ' (vp+t*cols+cl) = h2Q3MCopyVal mem desc kp kt pw dout ya t) := by
  sorry

/-- (M) **The value bridge**: `copy`'s Kronecker value of a key slot is the owner value
(`h2Q3M_value`, `H2Q3ODescOK`, `H2Q3MRSlotsFit`), read in any memory that agrees below `fr₀`. -/
theorem h2Q3MR_value (lim : Limits) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (o : H2Q3MObj C x hp) (mem μ : ℕ → ℤ) (live : Set ℤ) (τ : Fin o.T) (cl : (o.G.fam τ).Cls)
    (s₀ s₁ : ℕ) (hE : H2Q3MEnv C Q Nb M ε ps lim o mem live) (hC : H2Q3MRCls o τ cl mem s₀ s₁)
    (hfix : H2Q3MROwnFix o mem) (hμ : ∀ y < o.fr₀, μ y = mem y) (s : Fin o.ng)
    (hs : s ∈ h2q3mrIn o s₀ s₁) (k : o.O.K (o.gs s)) (cc : Fin o.D.cols) :
    h2q3mrCV o τ cl mem s (o.slot (o.gs s) k).val cc.val =
      alignedCompressedOwnerValue o.O.copied o.O.key
        (fun β => μ (o.D.cell (o.O.tag (o.gs s)) (o.D.rank β).val cc.val)) (o.gs s) k := by
  sorry

/-- (S) **The value bridge, empty profile**: if some padded dimension is `0`, no base is copied by a
group of the class (`h2Q3M_value` with `val = 1`: the Kronecker box is empty). -/
theorem h2Q3MR_value_zero (lim : Limits) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ) (τ : Fin o.T) (cl : (o.G.fam τ).Cls)
    (s₀ s₁ : ℕ) (hE : H2Q3MEnv C Q Nb M ε ps lim o mem live) (hC : H2Q3MRCls o τ cl mem s₀ s₁)
    (h0 : ∏ f, h2Q3MDin (o.G.fam τ) cl f = 0) (s : Fin o.ng) (hs : s ∈ h2q3mrIn o s₀ s₁)
    (k : o.O.K (o.gs s)) (val : o.D.Base → ℤ) :
    alignedCompressedOwnerValue o.O.copied o.O.key val (o.gs s) k = 0 := by
  sorry

/-- **Gaps G1+G2** from `H2Q3ODescOK` (slot-fit conjunct) and `H2Q3ORoutesAt'` (order `(τ, code, tag)`). -/
theorem h2Q3MR_gap_owner (lim : Limits) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ)
    (hE : H2Q3MEnv C Q Nb M ε ps lim o mem live) : H2Q3MROwnFix o mem := by
  obtain ⟨hn, source, plan, b, hb, hRec⟩ := hE
  obtain ⟨-, -, -, -, -, -, -, -, hR, -⟩ := hRec
  obtain ⟨-, -, -, -, -, -, -, hrec, -, -, -, hord, -, -⟩ := hR
  refine ⟨fun s => ?_, fun s s' hss h0 h1 => ?_⟩
  · obtain ⟨τ, c, -, p, ω, hdseg, -, -, -, -, -, hfit⟩ := (hrec s).2.2.2.2.2
    exact ⟨τ, c, p, ω, hdseg, hfit⟩
  · rcases hord s s' hss with h | ⟨-, h' | ⟨-, h''⟩⟩
    · omega
    · omega
    · exact h''

end Stubs

/-! ## The composition -/

section Comp

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3MObj C x hp)

theorem h2q3mr_tot_mono (s₀ t t' : ℕ) (h : t ≤ t') : h2q3mrTot o s₀ t ≤ h2q3mrTot o s₀ t' :=
  Finset.sum_le_sum_of_subset (fun s hs => by
    simp only [h2q3mrIn, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢; omega)

theorem h2q3mr_tot_step (s₀ : ℕ) (s : Fin o.ng) (hs : s₀ ≤ s.val) :
    h2q3mrTot o s₀ s.val+o.O.keys (o.gs s)*o.D.cols = h2q3mrTot o s₀ (s.val+1) := by
  unfold h2q3mrTot
  have : h2q3mrIn o s₀ (s.val+1) = insert s (h2q3mrIn o s₀ s.val) := by
    ext s'; simp only [h2q3mrIn, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h; by_cases e : s' = s
      · exact Or.inl e
      · exact Or.inr ⟨h.1, by have := Fin.val_ne_of_ne e; omega⟩
    · rintro (rfl | h) <;> omega
  rw [this, Finset.sum_insert (by simp [h2q3mrIn]), add_comm]

theorem h2q3mr_vp_end (s₀ s₁ a : ℕ) (s : Fin o.ng) (hs : s ∈ h2q3mrIn o s₀ s₁) :
    h2q3mrVP o s₀ a s+o.O.keys (o.gs s)*o.D.cols ≤ a+h2q3mrTot o s₀ s₁ := by
  simp only [h2q3mrIn, Finset.mem_filter, Finset.mem_univ, true_and] at hs
  have := h2q3mr_tot_step o s₀ s hs.1
  have := h2q3mr_tot_mono o s₀ (s.val+1) s₁ (by omega)
  unfold h2q3mrVP; omega

theorem h2q3mr_vp_lt (s₀ a : ℕ) (s s' : Fin o.ng) (hs : s₀ ≤ s.val) (h : s < s') :
    h2q3mrVP o s₀ a s+o.O.keys (o.gs s)*o.D.cols ≤ h2q3mrVP o s₀ a s' := by
  have := h2q3mr_tot_step o s₀ s hs
  have := h2q3mr_tot_mono o s₀ (s.val+1) s'.val (by exact h)
  unfold h2q3mrVP; omega

theorem h2q3mr_recs_le (s₀ s₁ : ℕ) :
    ∑ s ∈ h2q3mrIn o s₀ s₁, (o.O.keys (o.gs s)*o.D.cols+1) ≤
      ∑ s ∈ h2q3mrIn o s₀ s₁, ((o.F+1)*o.O.keys (o.gs s)*o.D.cols+1) :=
  Finset.sum_le_sum fun s _ => by nlinarith [Nat.zero_le (o.F*o.O.keys (o.gs s)*o.D.cols)]

end Comp

set_option maxHeartbeats 1000000 in
/-- (M10) **The composition.** -/
theorem h2Q3M_m10_run_of_parts : type_of% @h2Q3M_m10_run := by
  intro C Q Nb M ε ps c2 c3 c4 c5 c6 c8 c9
  obtain ⟨cP, hP⟩ := h2Q3MR_pre C Q Nb M ε ps c2 c3 c4 c5 c6 c8
  obtain ⟨cR, hR⟩ := h2Q3MR_recs C Q Nb M ε ps
  refine ⟨cP+cR+10, ⟨⟨h2q3mrLib, 5, (fun _ => rfl), ![0], ?_⟩⟩⟩
  intro A P base hown hinst hNeed
  have hA : A.run = base := by simpa using hown 0
  subst hA
  obtain ⟨h2, h3, h4, h5, h6, h8, -⟩ := hNeed
  intro lim d x _ hp o mem live τ cl s₀ s₁ us top grp' a w hE hS hd hv h01 h1n hdesc hU hgf hgt hta
    haw hws h5w hUW hBW
  have hMain : P[A.run]? = some (h2q3mrMain A) := by
    simpa [h2q3mrLib] using hinst 0 (by simp [h2q3mrLib])
  have hCls : H2Q3MRCls o τ cl mem s₀ s₁ := ⟨hv, h01, h1n, hdesc⟩
  have hfix := h2Q3MR_gap_owner C Q Nb M ε ps lim o mem live hE
  set B := h2q3mrBudget o τ cl s₀ s₁ with hBdef
  set Ws := h2Q3MWs (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl o.D.count
  have hRle : ∑ s ∈ h2q3mrIn o s₀ s₁, (o.O.keys (o.gs s)*o.D.cols+1)+1 ≤ B := by
    have := h2q3mr_recs_le o s₀ s₁
    simp only [hBdef, h2q3mrBudget]; omega
  set R := ∑ s ∈ h2q3mrIn o s₀ s₁, (o.O.keys (o.gs s)*o.D.cols+1)+1 with hRdef
  have hB1 : 1 ≤ B := by simp only [hBdef, h2q3mrBudget]; omega
  have t2 : cR*R ≤ cR*B := Nat.mul_le_mul_left cR hRle
  have e1 : (cP+cR+10)*B = cP*B+cR*B+10*B := by ring
  change IMeets lim P A.run d _ mem live ((cP+cR+10)*B) _
  refine IMeets.of_body hMain ?_
  unfold h2q3mrMain
  refine IEnds.seq (cP*B)
    (hP A P hinst h2 h3 h4 h5 h6 h8 lim d o mem live τ cl s₀ s₁ us top grp' a w hE hS hd hCls hU
      hgf hgt hta haw hws h5w hBW hUW hfix) ?_ (by omega)
  rintro σ1 r1 ⟨hfr, hfl, hcols, hgrp, hsame1, hlive1, hval0, hval1⟩
  have hfl' : ∃ fl : ℕ, σ1.loc 38 = (fl : ℤ) ∧ (fl = 0 ∨ fl = 1) := by
    rcases hfl with h | h
    · exact ⟨0, by simpa using h, Or.inl rfl⟩
    · exact ⟨1, by simpa using h, Or.inr rfl⟩
  obtain ⟨fl, hfl38, hfl01⟩ := hfl'
  have haw' : a+h2q3mrTot o s₀ s₁ ≤ w := haw
  have hWs0 : a+h2q3mrTot o s₀ s₁ ≤ w+Ws := by omega
  have hbelow : ∀ y < o.fr₀, σ1.mem y = mem y := fun y hy => hsame1 y (Or.inl (by omega))
  have hE1 := h2Q3MR_env_frame C Q Nb M ε ps lim o mem σ1.mem live r1 hE hbelow hlive1
  refine IEnds.seq (cR*R)
    (hR lim P d o σ1.mem r1 σ1 s₀ s₁ us grp' a w fl hE1 hS h01 h1n hgf (by omega) (by omega)
      hfl01 rfl hfr hfl38 hcols hgrp) ?_ (by omega)
  rintro σ2 r2 ⟨h72, hsame2, hlive2, hrecs⟩
  refine IEnds.set (by simp [Expr.Safe]) (by simp [OracleNativeExpressionReads]) (by simp only [Expr.cost]; omega) ?_
  refine ⟨h2q3mrVP o s₀ a, ?_, ?_, hlive1.trans hlive2, ?_⟩
  · simp only [Function.update_self, Expr.val]; rw [h72]; rfl
  · intro y ⟨hy1, hy2⟩
    simp only
    have e1 : σ1.mem y = mem y := hsame1 y (by rcases hy1 with h | h <;> [exact Or.inl h; exact Or.inr h])
    rw [hsame2 y ⟨?_, fun s hs => ?_⟩, e1]
    · rcases hy1 with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (by omega))
    · simp only [h2q3mrIn, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      exact hy2 s hs.1 hs.2
  · intro s hs0 hs1
    have hs : s ∈ h2q3mrIn o s₀ s₁ := by simp [h2q3mrIn, hs0, hs1]
    obtain ⟨hseg, hdense, hz⟩ := hrecs s hs
    have hend := h2q3mr_vp_end o s₀ s₁ a s hs
    -- the value cells are live and hold the owner values
    have hcell : ∀ tt < o.O.keys (o.gs s), ∀ cc < o.D.cols,
        ((h2q3mrVP o s₀ a s+tt*o.D.cols+cc : ℕ) : ℤ) ∈ r2 ∧
        σ2.mem (h2q3mrVP o s₀ a s+tt*o.D.cols+cc) = if fl = 0 then σ1.mem
          (h2q3mrVP o s₀ a s+tt*o.D.cols+cc) else 0 := by
      intro tt htt cc hcc
      have hlt : tt*o.D.cols+cc < o.O.keys (o.gs s)*o.D.cols := by
        have : (tt+1)*o.D.cols ≤ o.O.keys (o.gs s)*o.D.cols := Nat.mul_le_mul_right _ htt
        nlinarith
      rcases hfl01 with rfl | rfl
      · have hv0 := hval0 (by simpa using hfl38) s hs tt htt cc hcc
        refine ⟨hlive2 hv0.2, ?_⟩
        simp only [ite_true]
        refine hsame2 _ ⟨Or.inl rfl, fun s' hs' => ?_⟩
        have : grp'+4*s'.val+4 ≤ a := by
          have : s'.val < o.ng := s'.isLt
          omega
        unfold h2q3mrVP at *; right; omega
      · have := hz rfl (tt*o.D.cols+cc) hlt
        rw [← add_assoc] at this
        exact ⟨this.2, by simpa using this.1⟩
    refine ⟨hseg, hdense, by unfold h2q3mrVP; omega, ⟨Nat.zero_le _, hend, ?_⟩, ?_, ?_⟩
    · intro i hi0 hi
      have hi' : i.toNat < o.O.keys (o.gs s)*o.D.cols := by omega
      have hpos : 0 < o.D.cols := by
        rcases Nat.eq_zero_or_pos o.D.cols with h | h
        · rw [h, Nat.mul_zero] at hi'; omega
        · exact h
      have hdm := Nat.div_add_mod i.toNat o.D.cols
      have hq : i.toNat / o.D.cols < o.O.keys (o.gs s) := by
        rw [Nat.div_lt_iff_lt_mul hpos]; exact hi'
      have := (hcell (i.toNat / o.D.cols) hq (i.toNat % o.D.cols) (Nat.mod_lt _ hpos)).1
      have e' : i.toNat / o.D.cols*o.D.cols+i.toNat % o.D.cols = i.toNat := by
        rw [Nat.mul_comm]; exact hdm
      have e : ((h2q3mrVP o s₀ a s+i.toNat / o.D.cols*o.D.cols+i.toNat % o.D.cols : ℕ) : ℤ) =
          (h2q3mrVP o s₀ a s : ℤ)+i := by
        rw [add_assoc, e', Nat.cast_add, Int.toNat_of_nonneg hi0]
      rwa [e] at this
    · intro s' hss' hs'1
      exact h2q3mr_vp_lt o s₀ a s s' hs0 hss'
    · intro k cc
      have hk := (o.slot (o.gs s) k).isLt
      have hc := hcell _ hk cc.val cc.isLt
      have hb2 : ∀ y < o.fr₀, σ2.mem y = mem y := fun y hy => by
        rw [hsame2 y ⟨?_, fun s' _ => Or.inl (by omega)⟩, hbelow y hy]
        rcases hfl01 with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl (by omega))
      rw [hc.2]
      rcases hfl01 with rfl | rfl
      · simp only [ite_true]
        rw [(hval0 (by simpa using hfl38) s hs _ hk cc.val cc.isLt).1]
        exact h2Q3MR_value C Q Nb M ε ps lim o mem σ2.mem live τ cl s₀ s₁ hE hCls hfix hb2 s hs k cc
      · simp only [one_ne_zero, ite_false]
        have h0 := (hval1 (by simpa using hfl38)).2.2
        exact (h2Q3MR_value_zero C Q Nb M ε ps lim o mem live τ cl s₀ s₁ hE hCls h0 s hs k _).symm

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunSCopyDone` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

variable (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage)

theorem h2Q3MR_copyD_done : type_of% @h2Q3MR_copyD := by
  intro lim P d addr hP F mem live kt pw dout desc kp keys ktp ya dp vp cols cl hS
  exact h2q3mr_copyD_meets hP F mem live kt pw dout desc kp keys ktp ya dp vp cols cl hS

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunSEnv` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg run: the environment persists (`h2Q3MR_env_frame`)

The routes record `H2Q3ORoutesAt'` (incl. `H2Q3ODescOK`) only reads memory below `fr = r₀ ≤ fr₀`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

theorem h2q3mr_descOK_frame (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {D : H2ADict x hp} {hc : D.AnchorsCapped} {F T : ℕ} {G : H2MGeom D hc F T} {sel : Sel C G}
    {smp : SmpAll C G sel} {O : H2MOwner D} {g : Fin O.groups} {slot : O.K g ≃ Fin (O.keys g)}
    {mem mem' : ℕ → ℤ} {descPtr keyPtr fr : ℕ}
    (h : H2Q3ODescOK C G sel smp O g slot mem descPtr keyPtr)
    (hd : descPtr+(2+2*F) ≤ fr) (hk : keyPtr+O.keys g*(2*F) ≤ fr)
    (hSame : ∀ z < fr, mem' z = mem z) :
    H2Q3ODescOK C G sel smp O g slot mem' descPtr keyPtr := by
  obtain ⟨τ, c, hv, p, ω, hseg, hs, h1, h2, h3, h4, h5⟩ := h
  have bnd : ∀ t i, t < O.keys g → i < 2*F → keyPtr+t*(2*F)+i < fr := fun t i ht hi => by
    have : (t+1)*(2*F) ≤ O.keys g*(2*F) := Nat.mul_le_mul_right _ ht
    nlinarith
  refine ⟨τ, c, hv, p, ω, ?_, hs, h1, h2, ?_, ?_, ?_⟩
  · refine hseg.congr fun i hi => hSame _ ?_
    simp [List.length_flatMap] at hi
    omega
  · intro t t' he
    exact h3 t t' fun i hi => by
      rw [← hSame _ (bnd t i t.isLt hi), ← hSame _ (bnd t' i t'.isLt hi)]; exact he i hi
  · intro β hβ
    have := h4 β hβ
    refine this.congr fun i hi => hSame _ ?_
    have hl : ((List.finRange F).flatMap fun f => h2Q3RawKeyWords ((G.fam τ).U f)
        (((G.fam τ).uact (selPolicy C (sel τ)) c f).rawKey (p f) (G.bw τ β f))).length = 2*F := by
      simp [List.length_flatMap, h2Q3RawKeyWords]; ring
    have hi' : i < 2*F := by
      rw [← hl]; exact hi
    exact bnd (slot (O.key g β)).val i (slot (O.key g β)).isLt hi'
  · intro t ht f hf
    obtain ⟨κ, hκ, hκs⟩ := h5 t ht f (by rw [← hSame _ (bnd t (2*f.val) ht (by omega))]; exact hf)
    refine ⟨κ, hκ, hκs.congr fun i hi => hSame _ ?_⟩
    simp [h2Q3RawKeyWords] at hi
    have := bnd t (2*f.val+1) ht (by omega)
    have := bnd t (2*f.val) ht (by omega)
    omega

theorem h2q3mr_routes_frame {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {D : H2ADict x hp} {hc : D.AnchorsCapped} {F T : ℕ} {G : H2MGeom D hc F T} {sel : Sel C G}
    {smp : SmpAll C G sel} {O : H2MOwner D} {ng : ℕ} {gs : Fin ng → Fin O.groups}
    {slot : ∀ g, O.K g ≃ Fin (O.keys g)} {descPtr keyPtr : Fin ng → ℕ}
    {rl : Fin (h2QReqs x hp) → List (Fin ng)} {sk : Fin (h2QReqs x hp) → Fin ng → List ℕ}
    {rPtr aPtr : Fin (h2QReqs x hp) → ℕ} {mem mem' : ℕ → ℤ} {live live' : Set ℤ}
    {grp rOff aOff fr : ℕ}
    (h : H2Q3ORoutesAt' C hc G sel smp O gs slot descPtr keyPtr rl sk rPtr aPtr mem live grp rOff
      aOff fr)
    (hSame : ∀ z < fr, mem' z = mem z) (hLive : live ⊆ live') :
    H2Q3ORoutesAt' C hc G sel smp O gs slot descPtr keyPtr rl sk rPtr aPtr mem' live' grp rOff
      aOff fr := by
  unfold H2Q3ORoutesAt' at h ⊢
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14⟩ := h
  have dm := fun {a n : ℕ} (hh : oracleLightDenseSpan live a n) => h2q3_dense_mono hLive hh
  refine ⟨r1, r2, dm r3, r4, dm r5, r6, dm r7, fun s => ?_, fun z => ?_, fun z => ?_, r11, ?_,
    r13, r14⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := r8 s
    have hs := s.isLt
    exact ⟨a1.congr fun i hi => hSame _ (by simp at hi; omega), a2, dm a3, a4, dm a5,
      h2q3mr_descOK_frame C a6 a2 a4 hSame⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := r9 z
    have hz := z.isLt
    exact ⟨a1.congr fun i hi => hSame _ (by simp at hi; omega),
      a2.congr fun i hi => hSame _ (by simp at hi; omega), a3, dm a4, a5, a6⟩
  · obtain ⟨a1, a2, a3, a4, a5, a7⟩ := r10 z
    have hz := z.isLt
    refine ⟨a1.congr fun i hi => hSame _ (by simp at hi; omega), a2, dm a3, a4, a5, fun t => ?_⟩
    obtain ⟨kp, b1, b2, b3, b4, b5⟩ := a7 t
    have ht := t.isLt
    refine ⟨kp, ?_, ?_, b3.congr fun i hi => hSame _ (by simp at hi b4; omega), b4, dm b5⟩
    · rw [hSame _ (by omega)]; exact b1
    · rw [hSame _ (by omega)]; exact b2
  · intro s s' hss
    have := r12 s s' hss
    have e := fun (u : Fin ng) (k : ℕ) (hk : k < 2) => hSame (descPtr u + k)
      (by have := (r8 u).2.1; have := u.isLt; omega)
    simp only [hSame _ (by have := (r8 s).2.1; omega : descPtr s < fr),
      hSame _ (by have := (r8 s).2.1; omega : descPtr s+1 < fr),
      hSame _ (by have := (r8 s').2.1; omega : descPtr s' < fr),
      hSame _ (by have := (r8 s').2.1; omega : descPtr s'+1 < fr)]
    exact this

variable (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage)

theorem h2Q3MR_env_frame_done : type_of% @h2Q3MR_env_frame := by
  intro C Q Nb M ε ps lim x _ hp o mem μ live r h hμ hr
  obtain ⟨hn, source, plan, b, hb, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩ := h
  have hNC : ∀ τ, h2Q3NC (o.G.fam τ) ≤ o.NC := by
    obtain ⟨polTab, entTab, -, -, -, p4, -⟩ := r5
    exact p4
  refine ⟨hn, source, plan, b, hb, r1.congr fun i hi => hμ _ (by simp at hi; omega),
    h2q3_dense_mono hr r2, r3,
    h2q3s7c_base_frame r4 (fun z hz => hμ z (by omega)) hr le_rfl,
    h2q3s7c_polAt_frame C r5 (fun z hz => hμ z (by omega)) hr le_rfl, r6,
    h2q3ngk_smpAt_frame C hNC r7 (fun z hz => hμ z (by omega)) hr, r8,
    h2q3mr_routes_frame r9 (fun z hz => hμ z (by omega)) hr, r10⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunSDec` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg run: decoding a record's descriptor (`h2q3mr_decode`)

`h2Q3ClsCode` is injective (mixed radix `nmax+1`), so a record of the class `(τ, cl)` (by
`H2Q3MRCls`) has its descriptor `(τ, cl, p, ω)`, with the `H2Q3ODescOK` facts for `(τ, cl)`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

theorem h2q3mr_radix_inj (B : ℕ) (g g' : ℕ → ℕ) : ∀ m, (∀ j < m, g j < B) → (∀ j < m, g' j < B) →
    ∑ j ∈ Finset.range m, g j * B^j = ∑ j ∈ Finset.range m, g' j * B^j → ∀ j < m, g j = g' j := by
  intro m
  induction m with
  | zero => intro _ _ _ j hj; omega
  | succ m ih =>
    intro h h' he j hj
    rw [Finset.sum_range_succ, Finset.sum_range_succ] at he
    have l1 := h2q3s7c_radix_lt B g m (fun j hj => h j (by omega))
    have l2 := h2q3s7c_radix_lt B g' m (fun j hj => h' j (by omega))
    have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (h 0 (by omega))
    have hp : 0 < B^m := pow_pos hB m
    have e1 := congrArg (· % B^m) he
    simp only [Nat.add_mul_mod_self_right] at e1
    have hm1 : (∑ j ∈ Finset.range m, g j * B^j + g m * B^m) % B^m =
        ∑ j ∈ Finset.range m, g j * B^j := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt l1]
    have hm2 : (∑ j ∈ Finset.range m, g' j * B^j + g' m * B^m) % B^m =
        ∑ j ∈ Finset.range m, g' j * B^j := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt l2]
    have hs : ∑ j ∈ Finset.range m, g j * B^j = ∑ j ∈ Finset.range m, g' j * B^j := by
      rw [← hm1, ← hm2, he]
    have hgm : g m = g' m := by
      have : g m * B^m = g' m * B^m := by omega
      exact Nat.eq_of_mul_eq_mul_right hp this
    by_cases hjm : j < m
    · exact ih (fun j hj => h j (by omega)) (fun j hj => h' j (by omega)) hs j hjm
    · have : j = m := by omega
      subst this; exact hgm

theorem h2q3mr_clsCode_inj {F : ℕ} (fam : UnitFam F) {c c' : fam.Cls}
    (h : h2Q3ClsCode fam c = h2Q3ClsCode fam c') : c = c' := by
  have hsum : ∀ c : fam.Cls, h2Q3ClsCode fam c = ∑ j ∈ Finset.range (F*(fam.L+1)),
      (if hj : j < F*(fam.L+1) then
        (c ⟨j/(fam.L+1), by rw [Nat.div_lt_iff_lt_mul (by omega)]; exact hj⟩
          ⟨j%(fam.L+1), Nat.mod_lt _ (by omega)⟩).val else 0) * (fam.nmax+1)^j := by
    intro c
    unfold h2Q3ClsCode
    rw [← Fin.sum_univ_eq_sum_range (fun j => (if hj : j < F*(fam.L+1) then
        (c ⟨j/(fam.L+1), by rw [Nat.div_lt_iff_lt_mul (by omega)]; exact hj⟩
          ⟨j%(fam.L+1), Nat.mod_lt _ (by omega)⟩).val else 0) * (fam.nmax+1)^j) (F*(fam.L+1))]
    rw [← Fintype.sum_prod_type' (fun (f : Fin F) (d : Fin (fam.L+1)) =>
      (c f d).val*(fam.nmax+1)^(f.val*(fam.L+1)+d.val))]
    refine Fintype.sum_equiv (finProdFinEquiv (m := F) (n := (fam.L+1))).symm _ _ ?_ |>.symm
    intro x
    have hx := x.isLt
    simp only [dif_pos hx, finProdFinEquiv_symm_apply, Fin.coe_divNat, Fin.coe_modNat]
    rw [Nat.div_add_mod']
    rfl
  rw [hsum c, hsum c'] at h
  have := h2q3mr_radix_inj (fam.nmax+1) _ _ _
    (fun j hj => by simp only [dif_pos hj]; exact (c _ _).isLt)
    (fun j hj => by simp only [dif_pos hj]; exact (c' _ _).isLt) h
  funext f d
  have hj : f.val*(fam.L+1)+d.val < F*(fam.L+1) := by
    have := f.isLt; have := d.isLt; nlinarith
  have e := this _ hj
  simp only [dif_pos hj] at e
  have e1 : (f.val*(fam.L+1)+d.val)/(fam.L+1) = f.val := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt d.isLt]; simp
  have e2 : (f.val*(fam.L+1)+d.val)%(fam.L+1) = d.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt d.isLt
  have e3 : (⟨(f.val*(fam.L+1)+d.val)/(fam.L+1), by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; exact hj⟩ : Fin F) = f := Fin.ext e1
  have e4 : (⟨(f.val*(fam.L+1)+d.val)%(fam.L+1), Nat.mod_lt _ (by omega)⟩ : Fin (fam.L+1)) = d :=
    Fin.ext e2
  rw [e3, e4] at e
  exact Fin.ext e

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

/-- The `H2Q3ODescOK` facts of record `s`, at the class `(τ, cl)`. -/
def H2Q3MRDesc (o : H2Q3MObj C x hp) (τ : Fin o.T) (cl : (o.G.fam τ).Cls) (mem : ℕ → ℤ)
    (s : Fin o.ng) : Prop :=
  ∃ (p : ∀ f, ((o.G.fam τ).uact (selPolicy C (o.sel τ)) cl f).Pre)
    (ω : ∀ f, Mix.Word ((o.G.fam τ).U f).n),
    Seg mem (o.descPtr s) ([(τ.val : ℤ),(h2Q3ClsCode (o.G.fam τ) cl : ℤ)] ++
      (List.finRange o.F).flatMap fun f => [((p f).val : ℤ),(h2Q3WordCode (ω f) : ℤ)]) ∧
    (∀ f, ω f ∈ o.smp τ cl f (p f)) ∧
    (∀ β, o.O.copied (o.gs s) β ↔ ∀ f, ((o.G.fam τ).uact (selPolicy C (o.sel τ)) cl f).KeyFits
      ((o.G.fam τ).clsρ cl f) (p f) (ω f)
      (((o.G.fam τ).uact (selPolicy C (o.sel τ)) cl f).rawKey (p f) (o.G.bw τ β f))) ∧
    (∀ β β', o.O.copied (o.gs s) β → o.O.copied (o.gs s) β' →
      (o.O.key (o.gs s) β = o.O.key (o.gs s) β' ↔
      ∀ f, ((o.G.fam τ).uact (selPolicy C (o.sel τ)) cl f).rawKey (p f) (o.G.bw τ β f) =
        ((o.G.fam τ).uact (selPolicy C (o.sel τ)) cl f).rawKey (p f) (o.G.bw τ β' f))) ∧
    (∀ t t' : Fin (o.O.keys (o.gs s)),
      (∀ i < 2*o.F, mem (o.keyPtr s+t.val*(2*o.F)+i) = mem (o.keyPtr s+t'.val*(2*o.F)+i)) →
      t = t') ∧
    (∀ β, o.O.copied (o.gs s) β →
      Seg mem (o.keyPtr s+(o.slot (o.gs s) (o.O.key (o.gs s) β)).val*(2*o.F))
      ((List.finRange o.F).flatMap fun f => h2Q3RawKeyWords ((o.G.fam τ).U f)
        (((o.G.fam τ).uact (selPolicy C (o.sel τ)) cl f).rawKey (p f) (o.G.bw τ β f)))) ∧
    ∀ t < o.O.keys (o.gs s), ∀ f : Fin o.F, 0 ≤ mem (o.keyPtr s+t*(2*o.F)+2*f.val) →
      ∃ κ, ((o.G.fam τ).uact (selPolicy C (o.sel τ)) cl f).KeyFits ((o.G.fam τ).clsρ cl f) (p f)
        (ω f) κ ∧ Seg mem (o.keyPtr s+t*(2*o.F)+2*f.val) (h2Q3RawKeyWords ((o.G.fam τ).U f) κ)

variable (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage)

theorem h2q3mr_decode {lim : Limits} (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ)
    (τ : Fin o.T) (cl : (o.G.fam τ).Cls) (s₀ s₁ : ℕ)
    (hE : H2Q3MEnv C Q Nb M ε ps lim o mem live) (hC : H2Q3MRCls o τ cl mem s₀ s₁)
    (s : Fin o.ng) (hs : s₀ ≤ s.val) (hs' : s.val < s₁) : H2Q3MRDesc o τ cl mem s := by
  obtain ⟨hn, source, plan, b, hb, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩ := hE
  unfold H2Q3ORoutesAt' at r9
  obtain ⟨-, -, -, -, -, -, -, r9, -⟩ := r9
  obtain ⟨-, -, -, -, -, a6⟩ := r9 s
  obtain ⟨τ', c', hv, p, ω, hseg, h1, h2, h3, h4, h5, h6⟩ := a6
  obtain ⟨-, -, -, hcls⟩ := hC
  obtain ⟨e0, e1⟩ := hcls s hs hs'
  have g0 := hseg 0 (by simp)
  have g1 := hseg 1 (by simp)
  simp at g0 g1
  have hτ : τ' = τ := Fin.ext (by have := g0.symm.trans e0; exact_mod_cast this)
  subst hτ
  have hc : c' = cl := h2q3mr_clsCode_inj _ (by have := g1.symm.trans e1; exact_mod_cast this)
  subst hc
  exact ⟨p, ω, hseg, h1, h2, h3, h4, h5, h6⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargRunSValA` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg run: helpers of the value bridge

* `h2q3mr_seg_flat`: a segment holding a `flatMap` of pairs, read per unit;
* `h2q3mr_cell_lt`: the bank cells of a group's tag lie below `fr₀` (so `μ = mem` there).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

theorem h2q3mr_seg_flat {F : ℕ} {L : Fin F → List ℤ} (hL : ∀ f, (L f).length = 2) {mem : ℕ → ℤ}
    {a : ℕ} (h : Seg mem a ((List.finRange F).flatMap L)) (f : Fin F) (j : ℕ) (hj : j < 2) :
    mem (a+2*f.val+j) = (L f).getD j 0 := by
  have e := h2Q3S_getElem?_flatMap_blocks (List.finRange F) L 2 (fun x _ => hL x) f.val j
    (by simp) hj
  have hlen : f.val*2+j < ((List.finRange F).flatMap L).length := by
    rw [List.length_flatMap]
    have : ((List.finRange F).map fun f => (L f).length) = List.replicate F 2 := by
      apply List.ext_getElem <;> simp [hL]
    rw [this]; simp; have := f.isLt; omega
  have h1 := h (f.val*2+j) hlen
  rw [List.getElem?_eq_getElem hlen] at e
  have e2 : (List.finRange F)[f.val]'(by simp) = f := by simp
  rw [e2] at e
  have hjl : j < (L f).length := by rw [hL]; exact hj
  rw [List.getElem?_eq_getElem hjl] at e
  have e3 : ((List.finRange F).flatMap L)[f.val*2+j] = (L f)[j] := Option.some.inj e
  rw [List.getD_eq_getElem _ _ hjl, ← e3, ← h1]
  congr 1; ring

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
variable (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage)

theorem h2q3mr_tag_lt (o : H2Q3MObj C x hp) (g : Fin o.ng) : o.O.tag (o.gs g) < o.D.tags := by
  show (((Fintype.equivFin _).symm (o.gs g) : (ownerSys C o.G o.sel o.smp o.hreq).G).2.val) < _
  exact Fin.isLt _

theorem h2q3mr_cell_lt {lim : Limits} (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ)
    (hE : H2Q3MEnv C Q Nb M ε ps lim o mem live) (g : Fin o.ng) (β : o.D.Base) (cc : ℕ)
    (hcc : cc < o.D.cols) :
    o.D.cell (o.O.tag (o.gs g)) (o.D.rank β).val cc < o.fr₀ := by
  obtain ⟨hn, source, plan, b, hb, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩ := hE
  obtain ⟨hfr, hD, -⟩ := r4
  obtain ⟨-, ⟨ra, fra, dsc, geo, e, -, -, hfra, hr4, -⟩, -, hcap, -⟩ := hD
  have ht := h2q3mr_tag_lt o g
  have hi := (o.D.rank β).isLt
  have h1 := hcap.1
  have e2 : (o.O.tag (o.gs g)+1)*(o.D.cols*o.D.count) ≤ o.D.tags*(o.D.cols*o.D.count) :=
    Nat.mul_le_mul_right _ ht
  have e1 : o.D.cols*(o.D.rank β).val+cc < o.D.cols*o.D.count := by nlinarith
  unfold H2ADict.cell
  nlinarith

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersLibSortRows` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, the record sort: memory holding a list of records
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

theorem h2q3s_seg_append {μ : ℕ → ℤ} {a : ℕ} {A B : List ℤ} :
    Seg μ a (A ++ B) ↔ Seg μ a A ∧ Seg μ (a + A.length) B := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have := h i (by simp; omega)
      rw [this, List.getElem_append_left hi]
    · have := h (A.length + i) (by simp; omega)
      rw [show a + A.length + i = a + (A.length + i) by omega, this,
        List.getElem_append_right (by omega)]
      congr 1; omega
  · rintro ⟨h1, h2⟩ i hi
    by_cases hA : i < A.length
    · rw [List.getElem_append_left hA]; exact h1 i hA
    · have hB : i - A.length < B.length := by simp at hi; omega
      rw [List.getElem_append_right (by omega)]
      have := h2 (i - A.length) hB
      rw [show a + A.length + (i - A.length) = a + i by omega] at this
      exact this

theorem h2q3s_seg_congr {μ μ' : ℕ → ℤ} {a : ℕ} {A : List ℤ} (h : Seg μ a A)
    (hc : ∀ i < A.length, μ' (a + i) = μ (a + i)) : Seg μ' a A := fun i hi => by
  rw [hc i hi]; exact h i hi

/-- The records `L` at `a`, record `i` at `a+i·w`. -/
def h2q3sRows (μ : ℕ → ℤ) (a w : ℕ) (L : List (List ℤ)) : Prop :=
  ∀ (i : ℕ) (hi : i < L.length), Seg μ (a + i*w) L[i]

theorem h2q3sRows_nil (μ : ℕ → ℤ) (a w : ℕ) : h2q3sRows μ a w [] := fun i hi => by simp at hi

theorem h2q3sRows_cons {μ : ℕ → ℤ} {a w : ℕ} {r : List ℤ} {L : List (List ℤ)} :
    h2q3sRows μ a w (r :: L) ↔ Seg μ a r ∧ h2q3sRows μ (a + w) w L := by
  constructor
  · intro h
    refine ⟨by have := h 0 (by simp); simpa using this, fun i hi => ?_⟩
    have := h (i+1) (by simp; omega)
    simpa [Nat.succ_mul, show a + (i * w + w) = a + w + i * w by ring] using this
  · rintro ⟨h1, h2⟩ i hi
    cases i with
    | zero => simpa using h1
    | succ i =>
      have := h2 i (by simpa using hi)
      simpa [Nat.succ_mul, show a + (i * w + w) = a + w + i * w by ring] using this

theorem h2q3s_rows_iff {μ : ℕ → ℤ} {w : ℕ} : ∀ {L : List (List ℤ)} {a : ℕ},
    (∀ row ∈ L, row.length = w) → (Seg μ a L.flatten ↔ h2q3sRows μ a w L)
  | [], a, _ => by
    simp only [List.flatten_nil]
    exact ⟨fun _ => h2q3sRows_nil _ _ _, fun _ i hi => by simp at hi⟩
  | r :: L, a, h => by
    have hr : r.length = w := h r (by simp)
    have ih := h2q3s_rows_iff (μ := μ) (a := a + w) (L := L)
      (fun row hrow => h row (List.mem_cons_of_mem _ hrow))
    rw [h2q3sRows_cons, List.flatten_cons, h2q3s_seg_append, hr, ih]

theorem h2q3sRows_append_one {μ : ℕ → ℤ} {a w : ℕ} {L : List (List ℤ)} {x : List ℤ}
    (h : h2q3sRows μ a w L) (hx : Seg μ (a + L.length*w) x) : h2q3sRows μ a w (L ++ [x]) := by
  intro i hi
  by_cases hL : i < L.length
  · simp only [List.getElem_append_left hL]; exact h i hL
  · have : i = L.length := by simp at hi; omega
    subst this
    simpa using hx

theorem h2q3sRows_congr {μ μ' : ℕ → ℤ} {a w : ℕ} {L : List (List ℤ)} (h : h2q3sRows μ a w L)
    (hl : ∀ row ∈ L, row.length = w) (hc : ∀ z, a ≤ z → z < a + L.length*w → μ' z = μ z) :
    h2q3sRows μ' a w L := by
  intro i hi
  refine h2q3s_seg_congr (h i hi) fun j hj => hc _ (by omega) ?_
  have hjw : j < w := by have := hl L[i] (List.getElem_mem hi); omega
  have : (i+1)*w ≤ L.length*w := Nat.mul_le_mul_right _ hi
  nlinarith


/-- Reading record `i` of an unchanged region. -/
theorem h2q3sRows_read {μ μ' : ℕ → ℤ} {a w : ℕ} {L : List (List ℤ)} {i : ℕ} {x : List ℤ}
    (h : h2q3sRows μ a w L) (hl : ∀ row ∈ L, row.length = w) (hi : L[i]? = some x)
    (hc : ∀ z, a ≤ z → z < a + L.length*w → μ' z = μ z) : Seg μ' (a + i*w) x := by
  have hi' : i < L.length := by
    by_contra hh; rw [List.getElem?_eq_none (by omega)] at hi; simp at hi
  rw [List.getElem?_eq_getElem hi'] at hi
  obtain rfl := Option.some.inj hi
  refine h2q3s_seg_congr (h i hi') fun j hj => hc _ (by omega) ?_
  have hjw : j < w := by have := hl L[i] (List.getElem_mem hi'); omega
  have : (i+1)*w ≤ L.length*w := Nat.mul_le_mul_right _ hi'
  nlinarith

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersLibSortStep` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, the record sort: the start of a block, the decision, the take
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam H2q3s5

noncomputable section

/-- `x := min(u, b)`. -/
def h2q3sMin (x u b : ℕ) : Stmt :=
  .set x (v b) ;; .ite (v u <' v b) (.set x (v u)) .skip

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3s_min {σ : State} {r : Set ℤ} {x u b U B : ℕ} (hS : Std lim)
    (hu : σ.loc u = U) (hb : σ.loc b = B) (hxu : x ≠ u) (hxb : x ≠ b) :
    IEnds lim P d (h2q3sMin x u b) σ r 20 fun σ' r' =>
      σ'.loc x = ((min U B : ℕ) : ℤ) ∧ (∀ q, q ≠ x → σ'.loc q = σ.loc q) ∧ σ'.mem = σ.mem ∧ r' = r := by
  unfold h2q3sMin
  refine IEnds.setI (IPR.var hb) (by simp [Expr.cost]) fun σ1 s1 sl1 sm1 => ?_
  have g : σ1.loc u = U := by rw [sl1 u (Ne.symm hxu)]; exact hu
  have hc : ICR lim σ1 r (v u <' v b) ((U : ℤ) < (B : ℤ)) :=
    ICR.lt (IPR.var g) (IPR.var (by rw [sl1 b (Ne.symm hxb)]; exact hb))
  refine IEnds.iteL hc (fun ht => ?_) (fun ht => ?_) (by simp [Cond.cost])
  · refine IEnds.setL (IPR.var g) (by simp [Expr.cost]) fun σ2 s2 sl2 sm2 => ?_
    refine ⟨by rw [s2, min_eq_left (by exact_mod_cast ht.le)], fun q hq => ?_, ?_, rfl⟩
    · rw [sl2 q hq, sl1 q hq]
    · rw [sm2, sm1]
  · refine IEnds.skip ⟨?_, fun q hq => ?_, sm1, rfl⟩
    · rw [s1, min_eq_right (by exact_mod_cast (not_lt.mp ht))]
    · rw [sl1 q hq]


/-- Start a block at output record `t = v 6`: `v 7 := min (m-t) s`, `v 8 := min s (m-t-v 7)`,
`v 10` and `v 11` the addresses of the two runs. -/
def h2q3sStart : Stmt :=
  .set 9 (v 0 -' v 6) ;; (h2q3sMin 7 9 4 ;; (.set 9 (v 9 -' v 7) ;; (h2q3sMin 8 9 4 ;;
    (.set 10 (v 2 +' (v 6 *' v 1)) ;; .set 11 (v 10 +' (v 7 *' v 1))))))

theorem h2q3s_start {σ : State} {r : Set ℤ} {m w a s t : ℕ} (hS : Std lim)
    (l0 : σ.loc 0 = m) (l1 : σ.loc 1 = w) (l2 : σ.loc 2 = a) (l4 : σ.loc 4 = s)
    (l6 : σ.loc 6 = t) (ht : t ≤ m) (hw : 0 < w) (hbd : a + m*w ≤ lim.space) :
    IEnds lim P d h2q3sStart σ r 100 fun σ' r' =>
      σ'.loc 7 = ((min (m-t) s : ℕ) : ℤ) ∧ σ'.loc 8 = ((min (m-t-min (m-t) s) s : ℕ) : ℤ) ∧
      σ'.loc 10 = ((a + t*w : ℕ) : ℤ) ∧ σ'.loc 11 = ((a + (t + min (m-t) s)*w : ℕ) : ℤ) ∧
      (∀ q, q ≠ 7 → q ≠ 8 → q ≠ 9 → q ≠ 10 → q ≠ 11 → σ'.loc q = σ.loc q) ∧
      σ'.mem = σ.mem ∧ r' = r := by
  have hw100 := hS.const_le
  have hsw := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  have hmw : m ≤ m*w := Nat.le_mul_of_pos_right _ hw
  have htw : t*w ≤ m*w := Nat.mul_le_mul_right _ ht
  unfold h2q3sStart
  refine IEnds.setI (IPR.subN (IPR.var l0) (IPR.var l6) ht (cS m (by omega))) (by simp [Expr.cost])
    fun σ1 s1 sl1 sm1 => ?_
  have a4 : σ1.loc 4 = s := by rw [sl1 4 (by omega)]; exact l4
  refine IEnds.thenI 20 (h2q3s_min (P := P) (d := d) (r := r) hS s1 a4 (by omega) (by omega))
    (by simp [Expr.cost]) ?_
  rintro σ2 r2 ⟨s2, sl2, sm2, hr2⟩
  subst hr2
  have b9 : σ2.loc 9 = ((m-t : ℕ) : ℤ) := by rw [sl2 9 (by omega)]; exact s1
  have b7 := s2
  refine IEnds.setI (IPR.subN (IPR.var b9) (IPR.var b7) (min_le_left _ _) (cS (m-t) (by omega)))
    (by simp [Expr.cost]) fun σ3 s3 sl3 sm3 => ?_
  have c4 : σ3.loc 4 = s := by rw [sl3 4 (by omega), sl2 4 (by omega)]; exact a4
  refine IEnds.thenI 20 (h2q3s_min (P := P) (d := d) (r := r2) hS s3 c4 (by omega) (by omega))
    (by simp [Expr.cost]) ?_
  rintro σ4 r4 ⟨s4, sl4, sm4, hr4⟩
  subst hr4
  have d2 : σ4.loc 2 = a := by rw [sl4 2 (by omega), sl3 2 (by omega), sl2 2 (by omega), sl1 2 (by omega)]; exact l2
  have d1 : σ4.loc 1 = w := by rw [sl4 1 (by omega), sl3 1 (by omega), sl2 1 (by omega), sl1 1 (by omega)]; exact l1
  have d6 : σ4.loc 6 = t := by rw [sl4 6 (by omega), sl3 6 (by omega), sl2 6 (by omega), sl1 6 (by omega)]; exact l6
  have d7 : σ4.loc 7 = ((min (m-t) s : ℕ) : ℤ) := by rw [sl4 7 (by omega), sl3 7 (by omega)]; exact s2
  have hnl : min (m-t) s ≤ m - t := min_le_left _ _
  have e10 : IPR lim σ4 r4 (v 2 +' (v 6 *' v 1)) ((a + t*w : ℕ) : ℤ) :=
    IPR.addN (IPR.var d2) (IPR.mulN (IPR.var d6) (IPR.var d1) (cS _ (by omega))) (cS _ (by omega))
  refine IEnds.setI e10 (by simp [Expr.cost]) fun σ5 s5 sl5 sm5 => ?_
  have f10 : σ5.loc 10 = ((a + t*w : ℕ) : ℤ) := s5
  have f7 : σ5.loc 7 = ((min (m-t) s : ℕ) : ℤ) := by rw [sl5 7 (by omega)]; exact d7
  have f1 : σ5.loc 1 = w := by rw [sl5 1 (by omega)]; exact d1
  have hm2 : (min (m-t) s) * w ≤ (m - t) * w := Nat.mul_le_mul_right _ hnl
  have hm3 : t*w + (m-t)*w = m*w := by rw [← Nat.add_mul]; congr 1; omega
  have e11 : IPR lim σ5 r4 (v 10 +' (v 7 *' v 1)) ((a + t*w + min (m-t) s * w : ℕ) : ℤ) :=
    IPR.addN (IPR.var f10) (IPR.mulN (IPR.var f7) (IPR.var f1) (cS _ (by omega))) (cS _ (by omega))
  refine IEnds.setL e11 (by simp [Expr.cost]) fun σ6 s6 sl6 sm6 => ?_
  refine ⟨?_, ?_, ?_, ?_, fun q h7 h8 h9 h10 h11 => ?_, ?_, rfl⟩
  · rw [sl6 7 (by omega), sl5 7 (by omega)]; exact d7
  · rw [sl6 8 (by omega), sl5 8 (by omega)]; exact s4
  · rw [sl6 10 (by omega)]; exact s5
  · rw [s6]; congr 1; ring_nf
  · rw [sl6 q h11, sl5 q h10, sl4 q h8, sl3 q h9, sl2 q h7, sl1 q h9]
  · rw [sm6, sm5, sm4, sm3, sm2, sm1]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersLibSortPhase` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, the record sort: the phases of one output record
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam H2q3s5

noncomputable section

/-- The fixed data of a pass. -/
structure H2q3sEnv (lim : Limits) (m w a ws s : ℕ) (cs : List (List (List ℤ))) (μ0 : ℕ → ℤ)
    (r0 : Set ℤ) : Prop where
  std : Std lim
  wpos : 0 < w
  good : h2q3sGood s cs
  rowlen : ∀ row ∈ cs.flatten, row.length = w
  len : cs.flatten.length = m
  rows : h2q3sRows μ0 a w cs.flatten
  live : ∀ j < m*w, ((a+j : ℕ) : ℤ) ∈ r0
  hab : a + m*w ≤ ws
  hsp : ws + m*w ≤ lim.space

/-- The registers between two output records. -/
def h2q3sReg (m w a ws s : ℕ) (k5 : ℤ) (ln rn : List (List ℤ)) (iL iR : ℕ) (σ : State) : Prop :=
  σ.loc 0 = m ∧ σ.loc 1 = w ∧ σ.loc 2 = a ∧ σ.loc 3 = ws ∧ σ.loc 4 = s ∧
  σ.loc 7 = ln.length ∧ σ.loc 8 = rn.length ∧ σ.loc 10 = ((a + iL*w : ℕ) : ℤ) ∧
  σ.loc 11 = ((a + iR*w : ℕ) : ℤ) ∧ σ.loc 5 = k5

/-- The memory and the live set after `t` output records `out`. -/
def h2q3sMemI (w a ws : ℕ) (μ0 : ℕ → ℤ) (r0 : Set ℤ) (t : ℕ) (out : List (List ℤ)) (σ : State)
    (r : Set ℤ) : Prop :=
  h2q3sRows σ.mem ws w out ∧ (∀ z, (z < ws ∨ ws + t*w ≤ z) → σ.mem z = μ0 z) ∧ r0 ⊆ r ∧
    ∀ j < t*w, ((ws+j : ℕ) : ℤ) ∈ r

/-- Start a block if the current one is finished. -/
def h2q3sPhaseA : Stmt :=
  .ite (v 7 =' k 0) (.ite (v 8 =' k 0) h2q3sStart .skip) .skip

section

variable {lim : Limits} {P : Program} {d : ℕ} {m w a ws s : ℕ} {k5 : ℤ} {cs : List (List (List ℤ))}
  {μ0 : ℕ → ℤ} {r0 : Set ℤ}

theorem h2q3s_phaseA (E : H2q3sEnv lim m w a ws s cs μ0 r0) {t : ℕ} {out ln rn : List (List ℤ)}
    {rest : List (List (List ℤ))} {iL iR : ℕ} {σ : State} {r : Set ℤ}
    (hAbs : h2q3sAbs cs t out ln rn rest iL iR) (hReg : h2q3sReg m w a ws s k5 ln rn iL iR σ)
    (hMem : h2q3sMemI w a ws μ0 r0 t out σ r) (l6 : σ.loc 6 = t) (ht : t < m) :
    IEnds lim P d h2q3sPhaseA σ r 110 fun σ' r' => σ'.loc 6 = t ∧
      ∃ ln' rn' rest' iL' iR', h2q3sAbs cs t out ln' rn' rest' iL' iR' ∧ (ln' ≠ [] ∨ rn' ≠ []) ∧
        h2q3sReg m w a ws s k5 ln' rn' iL' iR' σ' ∧ h2q3sMemI w a ws μ0 r0 t out σ' r' := by
  have hw100 := E.std.const_le
  obtain ⟨g0, g1, g2, g3, g4, g7, g8, g10, g11, g5⟩ := hReg
  unfold h2q3sPhaseA
  have hc7 : ICR lim σ r (v 7 =' k 0) (σ.loc 7 = ((0 : ℕ) : ℤ)) :=
    ICR.eq (IPR.var rfl) (IPR.const (n := 0) (by omega))
  refine IEnds.iteL hc7 (fun h7 => ?_) (fun h7 => ?_) (by simp [Cond.cost, Expr.cost])
  · have hln : ln = [] := List.length_eq_zero_iff.mp (by rw [g7] at h7; exact_mod_cast h7)
    subst hln
    have hc8 : ICR lim σ r (v 8 =' k 0) (σ.loc 8 = ((0 : ℕ) : ℤ)) :=
      ICR.eq (IPR.var rfl) (IPR.const (n := 0) (by omega))
    refine IEnds.iteL hc8 (fun h8 => ?_) (fun h8 => ?_) (by simp [Cond.cost, Expr.cost])
    · have hrn : rn = [] := List.length_eq_zero_iff.mp (by rw [g8] at h8; exact_mod_cast h8)
      subst hrn
      obtain ⟨ln', rn', rest', hAbs', hl1, hl2, hl3⟩ := h2q3sAbs_start E.good hAbs (by rw [E.len]; exact ht)
      rw [E.len] at hl1 hl2
      have e1 : ln'.length = min (m-t) s := by rw [hl1, min_comm]
      have e2 : rn'.length = min (m-t-min (m-t) s) s := by rw [hl2, e1, min_comm]
      have hst := h2q3s_start (P := P) (d := d) (r := r) E.std g0 g1 g2 g4 l6 ht.le E.wpos
        (by have := E.hab; have := E.hsp; omega)
      refine hst.mono (by simp [Cond.cost, Expr.cost] <;> omega) ?_
      rintro σ' r' ⟨s7, s8, s10, s11, sq, sm, hr⟩
      subst hr
      refine ⟨by rw [sq 6 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact l6,
        ln', rn', rest', t, t + ln'.length, hAbs', Or.inl (List.ne_nil_of_length_pos hl3), ?_, ?_⟩
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [sq 0 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact g0
        · rw [sq 1 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact g1
        · rw [sq 2 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact g2
        · rw [sq 3 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact g3
        · rw [sq 4 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact g4
        · rw [s7, e1]
        · rw [s8, e2]
        · exact s10
        · rw [s11, e1]
        · rw [sq 5 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact g5
      · obtain ⟨m1, m2, m3, m4⟩ := hMem
        exact ⟨by rw [sm]; exact m1, fun z hz => by rw [sm]; exact m2 z hz, m3, m4⟩
    · have hrn : rn ≠ [] := fun h => h8 (by rw [g8, h]; simp)
      refine IEnds.skip ⟨l6, [], rn, rest, iL, iR, hAbs, Or.inr hrn, ⟨g0, g1, g2, g3, g4, g7, g8, g10, g11, g5⟩, hMem⟩
  · have hln : ln ≠ [] := fun h => h7 (by rw [g7, h]; simp)
    exact IEnds.skip ⟨l6, ln, rn, rest, iL, iR, hAbs, Or.inl hln, ⟨g0, g1, g2, g3, g4, g7, g8, g10, g11, g5⟩, hMem⟩

/-- Decide the next record: `v 12 := 1` (left) or `0` (right). -/
def h2q3sPhaseB : Stmt :=
  .ite (v 7 =' k 0) (.set 12 (k 0)) (.ite (v 8 =' k 0) (.set 12 (k 1)) h2q3sCmp)

/-- The decision is the merge's. -/
def h2q3sTakeOk (ln rn : List (List ℤ)) (f : ℤ) : Prop :=
  (f = 1 ∧ ∃ x ln', ln = x :: ln' ∧ (rn = [] ∨ ∃ y rn', rn = y :: rn' ∧ x ≤ y)) ∨
  (f = 0 ∧ ∃ y rn', rn = y :: rn' ∧ (ln = [] ∨ ∃ x ln', ln = x :: ln' ∧ ¬ x ≤ y))

theorem h2q3s_memI_mono {w a ws t out σ σ' r r'} {μ0 : ℕ → ℤ} {r0 : Set ℤ}
    (h : h2q3sMemI w a ws μ0 r0 t out σ r) (hm : σ'.mem = σ.mem) (hr : r ⊆ r') :
    h2q3sMemI w a ws μ0 r0 t out σ' r' := by
  obtain ⟨m1, m2, m3, m4⟩ := h
  exact ⟨by rw [hm]; exact m1, fun z hz => by rw [hm]; exact m2 z hz, m3.trans hr,
    fun j hj => hr (m4 j hj)⟩

theorem h2q3s_phaseB (E : H2q3sEnv lim m w a ws s cs μ0 r0) {t : ℕ} {out ln rn : List (List ℤ)}
    {rest : List (List (List ℤ))} {iL iR : ℕ} {σ : State} {r : Set ℤ}
    (hAbs : h2q3sAbs cs t out ln rn rest iL iR) (hReg : h2q3sReg m w a ws s k5 ln rn iL iR σ)
    (hMem : h2q3sMemI w a ws μ0 r0 t out σ r) (l6 : σ.loc 6 = t) (ht : t < m)
    (hne : ln ≠ [] ∨ rn ≠ []) :
    IEnds lim P d h2q3sPhaseB σ r (60*w+100) fun σ' r' => σ'.loc 6 = t ∧
      h2q3sTakeOk ln rn (σ'.loc 12) ∧ h2q3sReg m w a ws s k5 ln rn iL iR σ' ∧
        h2q3sMemI w a ws μ0 r0 t out σ' r' := by
  have hw100 := E.std.const_le
  have hsw := E.std.space_le
  obtain ⟨g0, g1, g2, g3, g4, g7, g8, g10, g11, g5⟩ := hReg
  unfold h2q3sPhaseB
  have hc7 : ICR lim σ r (v 7 =' k 0) (σ.loc 7 = ((0 : ℕ) : ℤ)) :=
    ICR.eq (IPR.var rfl) (IPR.const (n := 0) (by omega))
  refine IEnds.iteL hc7 (fun h7 => ?_) (fun h7 => ?_) (by simp [Cond.cost, Expr.cost] <;> omega)
  · have hln : ln = [] := List.length_eq_zero_iff.mp (by rw [g7] at h7; exact_mod_cast h7)
    subst hln
    have hrn : rn ≠ [] := by simpa using hne
    obtain ⟨y, rn', rfl⟩ := List.exists_cons_of_ne_nil hrn
    refine IEnds.setL (IPR.const (n := 0) (by omega)) (by simp [Expr.cost] <;> omega)
      fun σ' s' sl sm => ?_
    refine ⟨by rw [sl 6 (by omega)]; exact l6, Or.inr ⟨by simpa using s', y, rn', rfl, Or.inl rfl⟩,
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, h2q3s_memI_mono hMem sm (subset_rfl)⟩
    all_goals first
      | (rw [sl _ (by omega)]; assumption)
      | skip
  · have hln : ln ≠ [] := fun h => h7 (by rw [g7, h]; simp)
    obtain ⟨x, ln', rfl⟩ := List.exists_cons_of_ne_nil hln
    have hc8 : ICR lim σ r (v 8 =' k 0) (σ.loc 8 = ((0 : ℕ) : ℤ)) :=
      ICR.eq (IPR.var rfl) (IPR.const (n := 0) (by omega))
    refine IEnds.iteL hc8 (fun h8 => ?_) (fun h8 => ?_) (by simp [Cond.cost, Expr.cost] <;> omega)
    · have hrn : rn = [] := List.length_eq_zero_iff.mp (by rw [g8] at h8; exact_mod_cast h8)
      subst hrn
      refine IEnds.setL (IPR.const (n := 1) (by omega)) (by simp [Expr.cost] <;> omega)
        fun σ' s' sl sm => ?_
      refine ⟨by rw [sl 6 (by omega)]; exact l6, Or.inl ⟨by simpa using s', x, ln', rfl, Or.inl rfl⟩,
        ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, h2q3s_memI_mono hMem sm (subset_rfl)⟩
      all_goals first
        | (rw [sl _ (by omega)]; assumption)
        | skip
    · have hrn : rn ≠ [] := fun h => h8 (by rw [g8, h]; simp)
      obtain ⟨y, rn', rfl⟩ := List.exists_cons_of_ne_nil hrn
      have hlen := E.len
      have hxL := h2q3sAbs_headL hAbs
      have hyR := h2q3sAbs_headR hAbs
      have hiL : iL < m := by
        by_contra hh; rw [List.getElem?_eq_none (by omega)] at hxL; simp at hxL
      have hiR : iR < m := by
        by_contra hh; rw [List.getElem?_eq_none (by omega)] at hyR; simp at hyR
      obtain ⟨m1, m2, m3, m4⟩ := hMem
      have hcm : ∀ z, a ≤ z → z < a + cs.flatten.length*w → σ.mem z = μ0 z := fun z _ hz =>
        m2 z (Or.inl (by have := E.len; have := E.hab; rw [E.len] at hz; omega))
      have sx : Seg σ.mem (a + iL*w) x := h2q3sRows_read E.rows E.rowlen hxL hcm
      have sy : Seg σ.mem (a + iR*w) y := h2q3sRows_read E.rows E.rowlen hyR hcm
      have hxl : x.length = w := E.rowlen x (List.mem_of_getElem? hxL)
      have hyl : y.length = w := E.rowlen y (List.mem_of_getElem? hyR)
      have hlive : ∀ i, i < m → ∀ j < w, a + i*w + j < lim.space ∧
          ((a + i*w + j : ℕ) : ℤ) ∈ r := fun i hi j hj => by
        have h1 : (i+1)*w ≤ m*w := Nat.mul_le_mul_right _ hi
        have := E.hab; have := E.hsp
        refine ⟨by nlinarith, m3 ?_⟩
        have := E.live (i*w + j) (by nlinarith)
        rwa [← Nat.add_assoc] at this
      have hww : (w : ℤ) ≤ lim.word := by
        have : w ≤ m*w := Nat.le_mul_of_pos_left _ (by omega)
        have := E.hab; have := E.hsp
        have : w ≤ lim.space := by omega
        exact le_trans (by exact_mod_cast this) hsw
      have hcmp := h2q3s_cmp (P := P) (d := d) (σ := σ) (r := r) (x := x) (y := y) E.std g1 g10 g11 hww
        hxl hyl sx sy (hlive iL hiL) (hlive iR hiR)
      refine hcmp.mono (by simp [Cond.cost, Expr.cost] <;> omega) ?_
      rintro σ' r' ⟨hloc, hf, hm, hr⟩
      refine ⟨by rw [hloc 6 (by omega) (by omega) (by omega) (by omega)]; exact l6, ?_,
        ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, h2q3s_memI_mono ⟨m1, m2, m3, m4⟩ hm hr⟩
      · by_cases hxy : x ≤ y
        · rw [hf, if_pos hxy]
          exact Or.inl ⟨rfl, x, ln', rfl, Or.inr ⟨y, rn', rfl, hxy⟩⟩
        · rw [hf, if_neg hxy]
          exact Or.inr ⟨rfl, y, rn', rfl, Or.inr ⟨x, ln', rfl, hxy⟩⟩
      all_goals first
        | (rw [hloc _ (by omega) (by omega) (by omega) (by omega)]; assumption)
        | skip

/-- Copy the chosen record to the output (`v 13` is its address). -/
def h2q3sOTail : Stmt :=
  .set 14 (v 3 +' (v 6 *' v 1)) ;; h2q3sCopy 13 14 1 15

theorem h2q3s_tail {σ : State} {r : Set ℤ} {w ws t src : ℕ} (hS : Std lim)
    (l1 : σ.loc 1 = w) (l3 : σ.loc 3 = ws) (l6 : σ.loc 6 = t) (l13 : σ.loc 13 = src)
    (hsrc : ∀ j < w, src + j < lim.space ∧ ((src + j : ℕ) : ℤ) ∈ r)
    (hdis : src + w ≤ ws + t*w ∨ ws + t*w + w ≤ src) (hsp : ws + (t+1)*w ≤ lim.space) :
    IEnds lim P d h2q3sOTail σ r (40*w+60) fun σ' r' =>
      (∀ q, q ≠ 14 → q ≠ 15 → σ'.loc q = σ.loc q) ∧
      (∀ j < w, σ'.mem (ws + t*w + j) = σ.mem (src + j)) ∧
      (∀ z, (z < ws + t*w ∨ ws + t*w + w ≤ z) → σ'.mem z = σ.mem z) ∧
      r ⊆ r' ∧ ∀ j < w, ((ws + t*w + j : ℕ) : ℤ) ∈ r' := by
  have hw100 := hS.const_le
  have hsw := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  have hsp' : ws + t*w + w ≤ lim.space := by nlinarith
  have htw : t*w ≤ lim.space := by nlinarith
  unfold h2q3sOTail
  have e14 : IPR lim σ r (v 3 +' (v 6 *' v 1)) ((ws + t*w : ℕ) : ℤ) :=
    IPR.addN (IPR.var l3) (IPR.mulN (IPR.var l6) (IPR.var l1) (cS _ htw)) (cS _ (by omega))
  refine IEnds.setI e14 (by simp [Expr.cost]) fun σ1 s1 sl1 sm1 => ?_
  have h13 : σ1.loc 13 = src := by rw [sl1 13 (by omega)]; exact l13
  have h1 : σ1.loc 1 = w := by rw [sl1 1 (by omega)]; exact l1
  have hcp := h2q3s_copy (P := P) (d := d) (σ := σ1) (r := r) (sr := 13) (dr := 14) (nr := 1) (jr := 15)
    (S := src) (D := ws + t*w) (n := w) hS h13 s1 h1 (by omega) (by omega) (by omega)
    (fun j hj => hsrc j hj) hdis hsp'
  refine hcp.mono (by simp [Expr.cost] <;> omega) ?_
  rintro σ' r' ⟨hloc, hm, hout, hr, hl⟩
  refine ⟨fun q h14 h15 => ?_, fun j hj => ?_, fun z hz => ?_, hr, hl⟩
  · rw [hloc q h15, sl1 q h14]
  · rw [hm j hj, sm1]
  · rw [hout z hz, sm1]

/-- A pass is between two output records. -/
def h2q3sPassI (m w a ws s : ℕ) (k5 : ℤ) (cs : List (List (List ℤ))) (μ0 : ℕ → ℤ) (r0 : Set ℤ) (t : ℕ)
    (σ : State) (r : Set ℤ) : Prop :=
  ∃ out ln rn rest iL iR, h2q3sAbs cs t out ln rn rest iL iR ∧
    h2q3sReg m w a ws s k5 ln rn iL iR σ ∧ h2q3sMemI w a ws μ0 r0 t out σ r

theorem h2q3s_memI_step (E : H2q3sEnv lim m w a ws s cs μ0 r0) {t : ℕ} {out : List (List ℤ)}
    {x : List ℤ} {ix : ℕ} {σ σ' : State} {r r' : Set ℤ}
    (hMem : h2q3sMemI w a ws μ0 r0 t out σ r) (hout : out.length = t)
    (hol : ∀ row ∈ out, row.length = w) (hx : cs.flatten[ix]? = some x)
    (hc1 : ∀ j < w, σ'.mem (ws + t*w + j) = σ.mem (a + ix*w + j))
    (hc2 : ∀ z, (z < ws + t*w ∨ ws + t*w + w ≤ z) → σ'.mem z = σ.mem z)
    (hr : r ⊆ r') (hl : ∀ j < w, ((ws + t*w + j : ℕ) : ℤ) ∈ r') :
    h2q3sMemI w a ws μ0 r0 (t+1) (out ++ [x]) σ' r' := by
  obtain ⟨m1, m2, m3, m4⟩ := hMem
  have hcm : ∀ z, a ≤ z → z < a + cs.flatten.length*w → σ.mem z = μ0 z := fun z _ hz =>
    m2 z (Or.inl (by have := E.hab; rw [E.len] at hz; omega))
  have sx : Seg σ.mem (a + ix*w) x := h2q3sRows_read E.rows E.rowlen hx hcm
  have hxl : x.length = w := E.rowlen x (List.mem_of_getElem? hx)
  have hsucc : (t+1)*w = t*w + w := Nat.succ_mul t w
  refine ⟨?_, fun z hz => ?_, m3.trans hr, fun j hj => ?_⟩
  · refine h2q3sRows_append_one (h2q3sRows_congr m1 hol fun z hz1 hz2 => ?_) ?_
    · rw [hout] at hz2
      exact hc2 z (Or.inl (by omega))
    · intro j hj
      rw [hout]
      have hjw : j < w := by omega
      rw [hc1 j hjw]
      have := sx j hj
      rw [show a + ix*w + j = a + ix*w + j from rfl] at this
      exact this
  · rw [hsucc] at hz
    rw [hc2 z (by omega)]
    exact m2 z (by omega)
  · rw [hsucc] at hj
    by_cases hjt : j < t*w
    · exact hr (m4 j hjt)
    · have := hl (j - t*w) (by omega)
      rwa [show ws + t*w + (j - t*w) = ws + j by omega] at this

/-- Take the record and copy it. -/
def h2q3sPhaseC : Stmt :=
  .ite (v 12 =' k 1)
    (.set 13 (v 10) ;; .set 10 (v 10 +' v 1) ;; .set 7 (v 7 -' k 1))
    (.set 13 (v 11) ;; .set 11 (v 11 +' v 1) ;; .set 8 (v 8 -' k 1)) ;;
  h2q3sOTail

set_option maxHeartbeats 1000000 in
theorem h2q3s_phaseC_left (E : H2q3sEnv lim m w a ws s cs μ0 r0) {t : ℕ} {out : List (List ℤ)}
    {x : List ℤ} {ln' rn : List (List ℤ)} {rest : List (List (List ℤ))} {iL iR : ℕ} {σ : State}
    {r : Set ℤ} (hAbs : h2q3sAbs cs t out (x :: ln') rn rest iL iR)
    (hReg : h2q3sReg m w a ws s k5 (x :: ln') rn iL iR σ) (hMem : h2q3sMemI w a ws μ0 r0 t out σ r)
    (l6 : σ.loc 6 = t) (ht : t < m) (hf : σ.loc 12 = 1)
    (hle : rn = [] ∨ ∃ y rn', rn = y :: rn' ∧ x ≤ y) :
    IEnds lim P d h2q3sPhaseC σ r (40*w+100) fun σ' r' => σ'.loc 6 = t ∧
      h2q3sPassI m w a ws s k5 cs μ0 r0 (t+1) σ' r' := by
  have hw100 := E.std.const_le
  have hsw := E.std.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  have hlen := E.len
  have hxL := h2q3sAbs_headL hAbs
  have hiL : iL < m := by
    by_contra hh; rw [List.getElem?_eq_none (by omega)] at hxL; simp at hxL
  have hab := E.hab
  have hsp := E.hsp
  have hmw : (iL+1)*w ≤ m*w := Nat.mul_le_mul_right _ hiL
  have hmm : m ≤ m*w := Nat.le_mul_of_pos_right _ E.wpos
  have hlA := h2q3sAbs_len hAbs
  have htw : (t+1)*w ≤ m*w := Nat.mul_le_mul_right _ ht
  obtain ⟨g0, g1, g2, g3, g4, g7, g8, g10, g11, g5⟩ := hReg
  obtain ⟨hAbs', -⟩ := h2q3sAbs_left hAbs hle
  have hlive : ∀ j < w, a + iL*w + j < lim.space ∧ ((a + iL*w + j : ℕ) : ℤ) ∈ r := fun j hj => by
    refine ⟨by nlinarith, hMem.2.2.1 ?_⟩
    have := E.live (iL*w + j) (by nlinarith)
    rwa [← Nat.add_assoc] at this
  unfold h2q3sPhaseC
  have hc : ICR lim σ r (v 12 =' k 1) (σ.loc 12 = ((1 : ℕ) : ℤ)) :=
    ICR.eq (IPR.var rfl) (IPR.const (n := 1) (by omega))
  refine IEnds.iteI (Q₁ := fun σ' r' => σ'.loc 13 = ((a + iL*w : ℕ) : ℤ) ∧
      σ'.loc 10 = ((a + (iL+1)*w : ℕ) : ℤ) ∧ σ'.loc 7 = ((ln'.length : ℕ) : ℤ) ∧
      (∀ q, q ≠ 13 → q ≠ 10 → q ≠ 7 → σ'.loc q = σ.loc q) ∧ σ'.mem = σ.mem ∧ r' = r)
    30 hc (fun _ => ?_) (fun hn => absurd (by simpa using hf) hn)
    (by simp [Cond.cost, Expr.cost]) ?_
  · refine IEnds.setI (IPR.var g10) (by simp [Expr.cost]) fun σ1 s1 sl1 sm1 => ?_
    have h10 : σ1.loc 10 = ((a + iL*w : ℕ) : ℤ) := by rw [sl1 10 (by omega)]; exact g10
    have h1 : σ1.loc 1 = w := by rw [sl1 1 (by omega)]; exact g1
    have e2 : IPR lim σ1 r (v 10 +' v 1) ((a + iL*w + w : ℕ) : ℤ) :=
      IPR.addN (IPR.var h10) (IPR.var h1) (cS _ (by nlinarith))
    refine IEnds.setI e2 (by simp [Expr.cost]) fun σ2 s2 sl2 sm2 => ?_
    have h7 : σ2.loc 7 = ((x :: ln').length : ℕ) := by rw [sl2 7 (by omega), sl1 7 (by omega)]; exact g7
    have e3 : IPR lim σ2 r (v 7 -' k 1) (((x :: ln').length - 1 : ℕ) : ℤ) :=
      IPR.subN (IPR.var h7) (IPR.const (n := 1) (by omega)) (by simp) (cS _ (by simp only [List.length_cons] at hlA ⊢; omega))
    refine IEnds.setL e3 (by simp [Expr.cost]) fun σ3 s3 sl3 sm3 => ?_
    refine ⟨by rw [sl3 13 (by omega), sl2 13 (by omega)]; exact s1, ?_, by simpa using s3,
      fun q h13 h10' h7' => ?_, by rw [sm3, sm2, sm1], rfl⟩
    · rw [sl3 10 (by omega), s2]; congr 1; ring
    · rw [sl3 q h7', sl2 q h10', sl1 q h13]
  · rintro σ' r' ⟨c13, c10, c7, cq, cm, rfl⟩
    have tl := h2q3s_tail (P := P) (d := d) (σ := σ') (r := r') (src := a + iL*w) (w := w) (ws := ws)
      (t := t) E.std (by rw [cq 1 (by omega) (by omega) (by omega)]; exact g1)
      (by rw [cq 3 (by omega) (by omega) (by omega)]; exact g3)
      (by rw [cq 6 (by omega) (by omega) (by omega)]; exact l6) c13
      (fun j hj => by obtain ⟨h1, h2⟩ := hlive j hj; exact ⟨h1, h2⟩)
      (Or.inl (by nlinarith)) (by nlinarith)
    refine tl.mono (by simp [Cond.cost, Expr.cost] <;> omega) ?_
    rintro σ'' r'' ⟨hloc, hm, hout, hr, hl⟩
    have hmem' : ∀ j < w, σ''.mem (ws + t*w + j) = σ.mem (a + iL*w + j) := fun j hj => by
      rw [hm j hj, cm]
    refine ⟨by rw [hloc 6 (by omega) (by omega), cq 6 (by omega) (by omega) (by omega)]; exact l6,
      out ++ [x], ln', rn, rest, iL+1, iR, hAbs', ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [hloc 0 (by omega) (by omega), cq 0 (by omega) (by omega) (by omega)]; exact g0
    · rw [hloc 1 (by omega) (by omega), cq 1 (by omega) (by omega) (by omega)]; exact g1
    · rw [hloc 2 (by omega) (by omega), cq 2 (by omega) (by omega) (by omega)]; exact g2
    · rw [hloc 3 (by omega) (by omega), cq 3 (by omega) (by omega) (by omega)]; exact g3
    · rw [hloc 4 (by omega) (by omega), cq 4 (by omega) (by omega) (by omega)]; exact g4
    · rw [hloc 7 (by omega) (by omega)]; exact c7
    · rw [hloc 8 (by omega) (by omega), cq 8 (by omega) (by omega) (by omega)]; exact g8
    · rw [hloc 10 (by omega) (by omega)]; exact c10
    · rw [hloc 11 (by omega) (by omega), cq 11 (by omega) (by omega) (by omega)]; exact g11
    · rw [hloc 5 (by omega) (by omega), cq 5 (by omega) (by omega) (by omega)]; exact g5
    · refine h2q3s_memI_step E (σ := σ) hMem (by obtain ⟨-, -, ho, -⟩ := hAbs; exact ho)
        (fun row hrow => E.rowlen row (h2q3sAbs_out_mem hAbs row hrow)) hxL hmem'
        (fun z hz => by rw [hout z hz, cm]) hr hl

set_option maxHeartbeats 1000000 in
theorem h2q3s_phaseC_right (E : H2q3sEnv lim m w a ws s cs μ0 r0) {t : ℕ} {out : List (List ℤ)}
    {y : List ℤ} {ln rn' : List (List ℤ)} {rest : List (List (List ℤ))} {iL iR : ℕ} {σ : State}
    {r : Set ℤ} (hAbs : h2q3sAbs cs t out ln (y :: rn') rest iL iR)
    (hReg : h2q3sReg m w a ws s k5 ln (y :: rn') iL iR σ) (hMem : h2q3sMemI w a ws μ0 r0 t out σ r)
    (l6 : σ.loc 6 = t) (ht : t < m) (hf : σ.loc 12 = 0)
    (hle : ln = [] ∨ ∃ x ln', ln = x :: ln' ∧ ¬ x ≤ y) :
    IEnds lim P d h2q3sPhaseC σ r (40*w+100) fun σ' r' => σ'.loc 6 = t ∧
      h2q3sPassI m w a ws s k5 cs μ0 r0 (t+1) σ' r' := by
  have hw100 := E.std.const_le
  have hsw := E.std.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  have hlen := E.len
  have hyR := h2q3sAbs_headR hAbs
  have hiR : iR < m := by
    by_contra hh; rw [List.getElem?_eq_none (by omega)] at hyR; simp at hyR
  have hab := E.hab
  have hsp := E.hsp
  have hmw : (iR+1)*w ≤ m*w := Nat.mul_le_mul_right _ hiR
  have hmm : m ≤ m*w := Nat.le_mul_of_pos_right _ E.wpos
  have hlA := h2q3sAbs_len hAbs
  have htw : (t+1)*w ≤ m*w := Nat.mul_le_mul_right _ ht
  obtain ⟨g0, g1, g2, g3, g4, g7, g8, g10, g11, g5⟩ := hReg
  obtain ⟨hAbs', -⟩ := h2q3sAbs_right hAbs hle
  have hlive : ∀ j < w, a + iR*w + j < lim.space ∧ ((a + iR*w + j : ℕ) : ℤ) ∈ r := fun j hj => by
    refine ⟨by nlinarith, hMem.2.2.1 ?_⟩
    have := E.live (iR*w + j) (by nlinarith)
    rwa [← Nat.add_assoc] at this
  unfold h2q3sPhaseC
  have hc : ICR lim σ r (v 12 =' k 1) (σ.loc 12 = ((1 : ℕ) : ℤ)) :=
    ICR.eq (IPR.var rfl) (IPR.const (n := 1) (by omega))
  refine IEnds.iteI (Q₁ := fun σ' r' => σ'.loc 13 = ((a + iR*w : ℕ) : ℤ) ∧
      σ'.loc 11 = ((a + (iR+1)*w : ℕ) : ℤ) ∧ σ'.loc 8 = ((rn'.length : ℕ) : ℤ) ∧
      (∀ q, q ≠ 13 → q ≠ 11 → q ≠ 8 → σ'.loc q = σ.loc q) ∧ σ'.mem = σ.mem ∧ r' = r)
    30 hc (fun ht => absurd (by simpa using ht) (by rw [hf]; norm_num)) (fun _ => ?_)
    (by simp [Cond.cost, Expr.cost]) ?_
  · refine IEnds.setI (IPR.var g11) (by simp [Expr.cost]) fun σ1 s1 sl1 sm1 => ?_
    have h10 : σ1.loc 11 = ((a + iR*w : ℕ) : ℤ) := by rw [sl1 11 (by omega)]; exact g11
    have h1 : σ1.loc 1 = w := by rw [sl1 1 (by omega)]; exact g1
    have e2 : IPR lim σ1 r (v 11 +' v 1) ((a + iR*w + w : ℕ) : ℤ) :=
      IPR.addN (IPR.var h10) (IPR.var h1) (cS _ (by nlinarith))
    refine IEnds.setI e2 (by simp [Expr.cost]) fun σ2 s2 sl2 sm2 => ?_
    have h7 : σ2.loc 8 = ((y :: rn').length : ℕ) := by rw [sl2 8 (by omega), sl1 8 (by omega)]; exact g8
    have e3 : IPR lim σ2 r (v 8 -' k 1) (((y :: rn').length - 1 : ℕ) : ℤ) :=
      IPR.subN (IPR.var h7) (IPR.const (n := 1) (by omega)) (by simp) (cS _ (by simp only [List.length_cons] at hlA ⊢; omega))
    refine IEnds.setL e3 (by simp [Expr.cost]) fun σ3 s3 sl3 sm3 => ?_
    refine ⟨by rw [sl3 13 (by omega), sl2 13 (by omega)]; exact s1, ?_, by simpa using s3,
      fun q h13 h10' h7' => ?_, by rw [sm3, sm2, sm1], rfl⟩
    · rw [sl3 11 (by omega), s2]; congr 1; ring
    · rw [sl3 q h7', sl2 q h10', sl1 q h13]
  · rintro σ' r' ⟨c13, c10, c7, cq, cm, rfl⟩
    have tl := h2q3s_tail (P := P) (d := d) (σ := σ') (r := r') (src := a + iR*w) (w := w) (ws := ws)
      (t := t) E.std (by rw [cq 1 (by omega) (by omega) (by omega)]; exact g1)
      (by rw [cq 3 (by omega) (by omega) (by omega)]; exact g3)
      (by rw [cq 6 (by omega) (by omega) (by omega)]; exact l6) c13
      (fun j hj => by obtain ⟨h1, h2⟩ := hlive j hj; exact ⟨h1, h2⟩)
      (Or.inl (by nlinarith)) (by nlinarith)
    refine tl.mono (by simp [Cond.cost, Expr.cost] <;> omega) ?_
    rintro σ'' r'' ⟨hloc, hm, hout, hr, hl⟩
    have hmem' : ∀ j < w, σ''.mem (ws + t*w + j) = σ.mem (a + iR*w + j) := fun j hj => by
      rw [hm j hj, cm]
    refine ⟨by rw [hloc 6 (by omega) (by omega), cq 6 (by omega) (by omega) (by omega)]; exact l6,
      out ++ [y], ln, rn', rest, iL, iR+1, hAbs', ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [hloc 0 (by omega) (by omega), cq 0 (by omega) (by omega) (by omega)]; exact g0
    · rw [hloc 1 (by omega) (by omega), cq 1 (by omega) (by omega) (by omega)]; exact g1
    · rw [hloc 2 (by omega) (by omega), cq 2 (by omega) (by omega) (by omega)]; exact g2
    · rw [hloc 3 (by omega) (by omega), cq 3 (by omega) (by omega) (by omega)]; exact g3
    · rw [hloc 4 (by omega) (by omega), cq 4 (by omega) (by omega) (by omega)]; exact g4
    · rw [hloc 7 (by omega) (by omega), cq 7 (by omega) (by omega) (by omega)]; exact g7
    · rw [hloc 8 (by omega) (by omega)]; exact c7
    · rw [hloc 10 (by omega) (by omega), cq 10 (by omega) (by omega) (by omega)]; exact g10
    · rw [hloc 11 (by omega) (by omega)]; exact c10
    · rw [hloc 5 (by omega) (by omega), cq 5 (by omega) (by omega) (by omega)]; exact g5
    · refine h2q3s_memI_step E (σ := σ) hMem (by obtain ⟨-, -, ho, -⟩ := hAbs; exact ho)
        (fun row hrow => E.rowlen row (h2q3sAbs_out_mem hAbs row hrow)) hyR hmem'
        (fun z hz => by rw [hout z hz, cm]) hr hl

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersLibSortPass` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, the record sort: one merge pass
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam H2q3s5

noncomputable section

/-- One output record of a pass. -/
def h2q3sIter : Stmt := h2q3sPhaseA ;; (h2q3sPhaseB ;; h2q3sPhaseC)

section

variable {lim : Limits} {P : Program} {d : ℕ} {m w a ws s : ℕ} {k5 : ℤ} {cs : List (List (List ℤ))}
  {μ0 : ℕ → ℤ} {r0 : Set ℤ}

theorem h2q3s_iter (E : H2q3sEnv lim m w a ws s cs μ0 r0) {t : ℕ} {σ : State} {r : Set ℤ}
    (hI : h2q3sPassI m w a ws s k5 cs μ0 r0 t σ r) (l6 : σ.loc 6 = t) (ht : t < m) :
    IEnds lim P d h2q3sIter σ r (100*w+400) fun σ' r' => σ'.loc 6 = t ∧
      h2q3sPassI m w a ws s k5 cs μ0 r0 (t+1) σ' r' := by
  obtain ⟨out, ln, rn, rest, iL, iR, hAbs, hReg, hMem⟩ := hI
  unfold h2q3sIter
  refine IEnds.thenI 110 (h2q3s_phaseA (P := P) (d := d) E hAbs hReg hMem l6 ht) (by omega) ?_
  rintro σ1 r1 ⟨l6', ln', rn', rest', iL', iR', hAbs', hne, hReg', hMem'⟩
  refine IEnds.thenI (60*w+100) (h2q3s_phaseB (P := P) (d := d) E hAbs' hReg' hMem' l6' ht hne)
    (by omega) ?_
  rintro σ2 r2 ⟨l6'', hTake, hReg'', hMem''⟩
  rcases hTake with ⟨hf, x, ln'', rfl, hle⟩ | ⟨hf, y, rn'', rfl, hle⟩
  · exact (h2q3s_phaseC_left (P := P) (d := d) E hAbs' hReg'' hMem'' l6'' ht hf hle).mono
      (by omega) (fun _ _ h => h)
  · exact (h2q3s_phaseC_right (P := P) (d := d) E hAbs' hReg'' hMem'' l6'' ht hf hle).mono
      (by omega) (fun _ _ h => h)

theorem h2q3sPassI_update {t : ℕ} {σ : State} {r : Set ℤ} {v : ℤ}
    (h : h2q3sPassI m w a ws s k5 cs μ0 r0 t σ r) :
    h2q3sPassI m w a ws s k5 cs μ0 r0 t { σ with loc := Function.update σ.loc 6 v } r := by
  obtain ⟨out, ln, rn, rest, iL, iR, hAbs, ⟨g0, g1, g2, g3, g4, g7, g8, g10, g11, g5⟩, hMem⟩ := h
  refine ⟨out, ln, rn, rest, iL, iR, hAbs, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hMem⟩
  all_goals first
    | (simp only [Function.update_apply]; rw [if_neg (by omega)]; assumption)
    | skip

theorem h2q3s_loop (E : H2q3sEnv lim m w a ws s cs μ0 r0) {σ : State} {r : Set ℤ}
    (hI0 : h2q3sPassI m w a ws s k5 cs μ0 r0 0 { σ with loc := Function.update σ.loc 6 0 } r) :
    IEnds lim P d (Stmt.for 6 (v 0) h2q3sIter) σ r (m*(100*w+408)+6) fun σ' r' =>
      h2q3sPassI m w a ws s k5 cs μ0 r0 m σ' r' := by
  have hsw := E.std.space_le
  have hmm : m ≤ m*w := Nat.le_mul_of_pos_right _ E.wpos
  have hmw : (m : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by have := E.hab; have := E.hsp; omega : m ≤ lim.space)) hsw
  refine IEnds.for (h2q3sPassI m w a ws s k5 cs μ0 r0) m (100*w+400) hI0 ?_ ?_ ?_ hmw ?_
  · intro j σ1 r1 hj hl hI
    refine (h2q3s_iter (P := P) (d := d) E hI hl hj).mono (by omega) ?_
    rintro σ' r' ⟨h6, hI'⟩
    exact ⟨h6, h2q3sPassI_update hI'⟩
  · intro σ1 r1 hl hI
    exact hI
  · intro j σ1 r1 hj hl hI
    obtain ⟨out, ln, rn, rest, iL, iR, hAbs, ⟨g0, -⟩, hMem⟩ := hI
    exact ⟨trivial, by simpa [Expr.val] using g0, trivial⟩
  · simp [Expr.cost]; nlinarith


theorem h2q3s_flat_len {w : ℕ} : ∀ {L : List (List ℤ)}, (∀ row ∈ L, row.length = w) →
    L.flatten.length = L.length * w
  | [], _ => by simp
  | r :: L, h => by
    have := h2q3s_flat_len (w := w) (L := L) (fun row hr => h row (List.mem_cons_of_mem _ hr))
    rw [List.flatten_cons, List.length_append, this, h r (by simp), List.length_cons, Nat.succ_mul]
    ring

/-- One merge pass: runs of `s` into runs of `2s`, through the scratch. -/
def h2q3sPass : Stmt :=
  .set 7 (k 0) ;; (.set 8 (k 0) ;; (.set 10 (v 2) ;; (.set 11 (v 2) ;;
    (Stmt.for 6 (v 0) h2q3sIter ;; (.set 13 (v 3) ;; (.set 14 (v 2) ;;
      (.set 16 (v 0 *' v 1) ;; h2q3sCopy 13 14 16 15)))))))

set_option maxHeartbeats 1000000 in
theorem h2q3s_pass (E : H2q3sEnv lim m w a ws s cs μ0 r0) {σ : State} {r : Set ℤ}
    (l0 : σ.loc 0 = m) (l1 : σ.loc 1 = w) (l2 : σ.loc 2 = a) (l3 : σ.loc 3 = ws)
    (l4 : σ.loc 4 = s) (l5 : σ.loc 5 = k5) (hm : σ.mem = μ0) (hr : r0 ⊆ r) :
    IEnds lim P d h2q3sPass σ r (m*(140*w+408)+100) fun σ' r' =>
      σ'.loc 0 = m ∧ σ'.loc 1 = w ∧ σ'.loc 2 = a ∧ σ'.loc 3 = ws ∧ σ'.loc 4 = s ∧ σ'.loc 5 = k5 ∧
      Seg σ'.mem a (h2q3sPM cs).flatten.flatten ∧
      (∀ z, (z < a ∨ a + m*w ≤ z) → (z < ws ∨ ws + m*w ≤ z) → σ'.mem z = μ0 z) ∧ r0 ⊆ r' ∧
      ∀ j < m*w, ((a + j : ℕ) : ℤ) ∈ r' := by
  have hw100 := E.std.const_le
  have hsw := E.std.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  have hab := E.hab
  have hsp := E.hsp
  have hlen := E.len
  have hmm : m ≤ m*w := Nat.le_mul_of_pos_right _ E.wpos
  unfold h2q3sPass
  refine IEnds.setI (IPR.const (n := 0) (by omega)) (by simp [Expr.cost]) fun σ1 s1 sl1 sm1 => ?_
  refine IEnds.setI (IPR.const (n := 0) (by omega)) (by simp [Expr.cost]) fun σ2 s2 sl2 sm2 => ?_
  refine IEnds.setI (IPR.var (x := 2) (z := (a : ℤ)) (by rw [sl2 2 (by omega), sl1 2 (by omega)]; exact l2))
    (by simp [Expr.cost]) fun σ3 s3 sl3 sm3 => ?_
  refine IEnds.setI (IPR.var (x := 2) (z := (a : ℤ)) (by rw [sl3 2 (by omega), sl2 2 (by omega), sl1 2 (by omega)]; exact l2))
    (by simp [Expr.cost]) fun σ4 s4 sl4 sm4 => ?_
  have g : ∀ q, q ≠ 7 → q ≠ 8 → q ≠ 10 → q ≠ 11 → σ4.loc q = σ.loc q := fun q a b c e => by
    rw [sl4 q e, sl3 q c, sl2 q b, sl1 q a]
  have m4 : σ4.mem = μ0 := by rw [sm4, sm3, sm2, sm1, hm]
  have hU : ∀ q, q ≠ 6 → ({ σ4 with loc := Function.update σ4.loc 6 0 } : State).loc q = σ4.loc q :=
    fun q h => by simp [Function.update_apply, h]
  have e140 : m*(140*w+408) = m*(100*w+408) + 40*(m*w) := by ring
  refine IEnds.thenI (Q₁ := h2q3sPassI m w a ws s k5 cs μ0 r0 m) (m*(100*w+408)+6) ?_
    (by simp [Expr.cost] <;> omega) ?_
  · refine h2q3s_loop (P := P) (d := d) E ?_
    refine ⟨[], [], [], cs, 0, 0, h2q3sAbs_init cs, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      h2q3sRows_nil _ _ _, fun z _ => ?_, hr, fun j hj => by simp at hj⟩
    · rw [hU 0 (by omega), g 0 (by omega) (by omega) (by omega) (by omega)]; exact l0
    · rw [hU 1 (by omega), g 1 (by omega) (by omega) (by omega) (by omega)]; exact l1
    · rw [hU 2 (by omega), g 2 (by omega) (by omega) (by omega) (by omega)]; exact l2
    · rw [hU 3 (by omega), g 3 (by omega) (by omega) (by omega) (by omega)]; exact l3
    · rw [hU 4 (by omega), g 4 (by omega) (by omega) (by omega) (by omega)]; exact l4
    · rw [hU 7 (by omega), sl4 7 (by omega), sl3 7 (by omega), sl2 7 (by omega)]; simpa using s1
    · rw [hU 8 (by omega), sl4 8 (by omega), sl3 8 (by omega)]; simpa using s2
    · rw [hU 10 (by omega), sl4 10 (by omega)]; simpa using s3
    · rw [hU 11 (by omega)]; simpa using s4
    · rw [hU 5 (by omega), g 5 (by omega) (by omega) (by omega) (by omega)]; exact l5
    · show σ4.mem z = μ0 z
      rw [m4]
  · rintro σ5 r5 ⟨out, ln, rn, rest, iL, iR, hAbs, ⟨g0, g1, g2, g3, g4, g7, g8, g10, g11, g5⟩, hMem⟩
    have hAbs' : h2q3sAbs cs cs.flatten.length out ln rn rest iL iR := by rw [hlen]; exact hAbs
    have hout := h2q3sAbs_final hAbs'
    have hol : ∀ row ∈ out, row.length = w := fun row hrow => E.rowlen row (h2q3sAbs_out_mem hAbs row hrow)
    obtain ⟨m1, m2, m3, m4⟩ := hMem
    have hol' : out.length = m := by obtain ⟨-, -, ho, -⟩ := hAbs; exact ho
    have hsegOut : Seg σ5.mem ws out.flatten := (h2q3s_rows_iff hol).mpr m1
    have hflen : out.flatten.length = m*w := by rw [h2q3s_flat_len hol, hol']
    refine IEnds.setI (IPR.var g3) (by simp [Expr.cost] <;> omega) fun σ6 s6 sl6 sm6 => ?_
    have g2' : σ6.loc 2 = a := by rw [sl6 2 (by omega)]; exact g2
    refine IEnds.setI (IPR.var g2') (by simp [Expr.cost] <;> omega) fun σ7 s7 sl7 sm7 => ?_
    have h7_0 : σ7.loc 0 = m := by rw [sl7 0 (by omega), sl6 0 (by omega)]; exact g0
    have h7_1 : σ7.loc 1 = w := by rw [sl7 1 (by omega), sl6 1 (by omega)]; exact g1
    have e16 : IPR lim σ7 r5 (v 0 *' v 1) ((m*w : ℕ) : ℤ) :=
      IPR.mulN (IPR.var h7_0) (IPR.var h7_1) (cS _ (by omega))
    refine IEnds.setI e16 (by simp [Expr.cost] <;> omega) fun σ8 s8 sl8 sm8 => ?_
    have h13 : σ8.loc 13 = ws := by rw [sl8 13 (by omega), sl7 13 (by omega)]; exact s6
    have h14 : σ8.loc 14 = a := by rw [sl8 14 (by omega)]; exact s7
    have hcp := h2q3s_copy (P := P) (d := d) (σ := σ8) (r := r5) (sr := 13) (dr := 14) (nr := 16)
      (jr := 15) (S := ws) (D := a) (n := m*w) E.std h13 h14 s8 (by omega) (by omega) (by omega)
      (fun j hj => ⟨by omega, m4 j hj⟩) (Or.inr hab) (by omega)
    refine hcp.mono (by simp [Expr.cost] <;> omega) ?_
    rintro σ' r' ⟨hloc, hm, hfr, hr', hl⟩
    have e8 : σ8.mem = σ5.mem := by rw [sm8, sm7, sm6]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hloc 0 (by omega), sl8 0 (by omega), sl7 0 (by omega), sl6 0 (by omega)]; exact g0
    · rw [hloc 1 (by omega), sl8 1 (by omega), sl7 1 (by omega), sl6 1 (by omega)]; exact g1
    · rw [hloc 2 (by omega), sl8 2 (by omega), sl7 2 (by omega), sl6 2 (by omega)]; exact g2
    · rw [hloc 3 (by omega), sl8 3 (by omega), sl7 3 (by omega), sl6 3 (by omega)]; exact g3
    · rw [hloc 4 (by omega), sl8 4 (by omega), sl7 4 (by omega), sl6 4 (by omega)]; exact g4
    · rw [hloc 5 (by omega), sl8 5 (by omega), sl7 5 (by omega), sl6 5 (by omega)]; exact g5
    · rw [← hout]
      intro i hi
      rw [hflen] at hi
      rw [hm i hi, e8]
      exact hsegOut i (by rw [hflen]; exact hi)
    · intro z hz1 hz2
      rw [hfr z (by omega), e8, m2 z (by omega)]
    · exact m3.trans hr'
    · exact hl

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersLibSortDrv` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, the record sort: the passes
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam H2q3s5

noncomputable section

theorem h2q3s_sumbound (m X : ℕ) :
    ∑ j ∈ Finset.range m, (38 + (if 2^j < m then X else 0)) ≤ 38*m + (Nat.log 2 m + 1)*X := by
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have h : ∑ j ∈ Finset.range m, (if 2^j < m then X else 0) =
      ((Finset.range m).filter (fun j => 2^j < m)).card * X := by
    rw [← Finset.sum_filter]; simp
  rw [h]
  have hc : ((Finset.range m).filter (fun j => 2^j < m)).card ≤ Nat.log 2 m + 1 := by
    have : (Finset.range m).filter (fun j => 2^j < m) ⊆ Finset.range (Nat.log 2 m + 1) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
      have := Nat.le_log_of_pow_le (by norm_num : 1 < 2) hj.2.le
      omega
    simpa using Finset.card_le_card this
  have := Nat.mul_le_mul_right X hc
  omega

theorem h2q3s_flat_singletons (rows : List (List ℤ)) : (rows.map fun r => [r]).flatten = rows := by
  induction rows with
  | nil => rfl
  | cons r t ih => simp [ih]

/-- The sort: doubling run width `v 4` until it reaches `m` (at most `m` rounds, idle ones are
cheap). -/
def h2q3sSortBody : Stmt :=
  .set 4 (k 1) ;; Stmt.for 5 (v 0)
    (.ite (v 4 <' v 0) (h2q3sPass ;; .set 4 (v 4 +' v 4)) .skip)

/-- The invariant of the passes loop after `j` rounds. -/
def h2q3sDrvI (m w a ws : ℕ) (rows : List (List ℤ)) (μ : ℕ → ℤ) (r0 : Set ℤ) (j : ℕ)
    (σ : State) (r : Set ℤ) : Prop :=
  ∃ (s : ℕ) (cs : List (List (List ℤ))), σ.loc 0 = m ∧ σ.loc 1 = w ∧ σ.loc 2 = a ∧ σ.loc 3 = ws ∧
    σ.loc 4 = s ∧ h2q3sGood s cs ∧ cs.flatten.Perm rows ∧ 1 ≤ s ∧ s ≤ 2*m+1 ∧ min (2^j) m ≤ s ∧
    Seg σ.mem a cs.flatten.flatten ∧
    (∀ z, (z < a ∨ a + m*w ≤ z) → (z < ws ∨ ws + m*w ≤ z) → σ.mem z = μ z) ∧ r0 ⊆ r ∧
    ∀ i < m*w, ((a + i : ℕ) : ℤ) ∈ r


section

variable {lim : Limits} {P : Program} {d : ℕ} {m w a ws : ℕ} {rows : List (List ℤ)} {μ : ℕ → ℤ}
  {r0 : Set ℤ}

theorem h2q3sDrvI_update {j : ℕ} {σ : State} {r : Set ℤ} {v : ℤ}
    (h : h2q3sDrvI m w a ws rows μ r0 j σ r) :
    h2q3sDrvI m w a ws rows μ r0 j { σ with loc := Function.update σ.loc 5 v } r := by
  obtain ⟨s, cs, g0, g1, g2, g3, g4, hg, hp, hs1, hs2, hmin, hseg, hfr, hr0, hl⟩ := h
  refine ⟨s, cs, ?_, ?_, ?_, ?_, ?_, hg, hp, hs1, hs2, hmin, hseg, hfr, hr0, hl⟩
  all_goals first
    | (simp only [Function.update_apply]; rw [if_neg (by omega)]; assumption)
    | skip

set_option maxHeartbeats 2000000 in
theorem h2q3s_drv_round (hS : Std lim) (hw : 0 < w) (hlen : rows.length = m)
    (hrl : ∀ row ∈ rows, row.length = w) (hab : a + m*w ≤ ws) (hsp : ws + m*w ≤ lim.space)
    {j : ℕ} {σ : State} {r : Set ℤ} (hI : h2q3sDrvI m w a ws rows μ r0 j σ r)
    (l5 : σ.loc 5 = j) :
    IEnds lim P d (.ite (v 4 <' v 0) (h2q3sPass ;; .set 4 (v 4 +' v 4)) .skip) σ r
      (30 + (if 2^j < m then m*(140*w+408)+120 else 0)) fun σ' r' =>
        σ'.loc 5 = j ∧ h2q3sDrvI m w a ws rows μ r0 (j+1) σ' r' := by
  have hw100 := hS.const_le
  have hsw := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  have hmm : m ≤ m*w := Nat.le_mul_of_pos_right _ hw
  obtain ⟨s, cs, g0, g1, g2, g3, g4, hg, hp, hs1, hs2, hmin, hseg, hfr, hr0, hl⟩ := hI
  have hc : ICR lim σ r (v 4 <' v 0) ((s : ℤ) < (m : ℤ)) := ICR.lt (IPR.var g4) (IPR.var g0)
  refine IEnds.iteL hc (fun ht => ?_) (fun ht => ?_) (by simp [Cond.cost, Expr.cost] <;> omega)
  · have hsm : s < m := by exact_mod_cast ht
    have h2j : 2^j < m := by
      have : min (2^j) m ≤ s := hmin
      omega
    rw [if_pos h2j]
    have hcl : ∀ row ∈ cs.flatten, row.length = w := fun row hrow => hrl row (hp.mem_iff.mp hrow)
    have hflen : cs.flatten.length = m := by rw [hp.length_eq, hlen]
    have E : H2q3sEnv lim m w a ws s cs σ.mem r := ⟨hS, hw, hg, hcl, hflen,
      (h2q3s_rows_iff hcl).mp hseg, fun i hi => hl i hi, hab, hsp⟩
    refine IEnds.thenI (m*(140*w+408)+100) (h2q3s_pass (P := P) (d := d) (k5 := (j : ℤ)) E g0 g1 g2 g3 g4
      l5 rfl subset_rfl) (by simp [Cond.cost, Expr.cost] <;> omega) ?_
    rintro σ1 r1 ⟨q0, q1, q2, q3, q4, q5, hseg1, hfr1, hr1, hl1⟩
    have e2s : s + s ≤ lim.space := by omega
    refine IEnds.setL (IPR.addN (IPR.var q4) (IPR.var q4) (cS _ e2s)) (by simp [Expr.cost] <;> omega)
      fun σ2 s2 sl2 sm2 => ?_
    refine ⟨by rw [sl2 5 (by omega)]; exact q5, s + s, h2q3sPM cs, ?_, ?_, ?_, ?_, s2,
      h2q3sGood_pm s cs hg |> fun h => by simpa [two_mul] using h, ?_, by omega, by omega, ?_, ?_,
      ?_, ?_, ?_⟩
    · rw [sl2 0 (by omega)]; exact q0
    · rw [sl2 1 (by omega)]; exact q1
    · rw [sl2 2 (by omega)]; exact q2
    · rw [sl2 3 (by omega)]; exact q3
    · exact (h2q3sPM_perm cs).trans hp
    · have : min (2^j) m ≤ s := hmin
      have h3 : 2^j ≤ s := by omega
      have : 2^(j+1) = 2*2^j := by ring
      omega
    · show Seg σ2.mem a (h2q3sPM cs).flatten.flatten
      rw [sm2]; exact hseg1
    · intro z hz1 hz2
      show σ2.mem z = μ z
      rw [sm2, hfr1 z hz1 hz2, hfr z hz1 hz2]
    · exact hr0.trans hr1
    · exact hl1
  · have hsm : m ≤ s := by
      have : ¬ (s : ℤ) < m := ht
      omega
    refine IEnds.skip ⟨l5, s, cs, g0, g1, g2, g3, g4, hg, hp, hs1, hs2, ?_, hseg, hfr, hr0, hl⟩
    exact le_trans (min_le_right _ _) hsm

end


theorem h2q3s_cost_arith (m w u : ℕ) (hu : 1 ≤ u) :
    38*m + u*(m*(140*w+408)+120) + 20 ≤ 500*((m+1)*u*(w+1)) := by
  obtain ⟨v, rfl⟩ : ∃ v, u = v + 1 := ⟨u - 1, by omega⟩
  nlinarith [Nat.zero_le (v*m*w), Nat.zero_le (v*m), Nat.zero_le (v*w), Nat.zero_le v,
    Nat.zero_le (m*w), Nat.zero_le (m), Nat.zero_le w]


section

variable {lim : Limits} {P : Program} {d : ℕ} {m w a ws : ℕ} {rows : List (List ℤ)} {μ : ℕ → ℤ}
  {r0 : Set ℤ}

set_option maxHeartbeats 4000000 in
theorem h2q3s_sort_body (hS : Std lim) (hw : 0 < w) (hlen : rows.length = m)
    (hrl : ∀ row ∈ rows, row.length = w) (hseg : Seg μ a rows.flatten)
    (hdense : oracleLightDenseSpan r0 a (m*w)) (hab : a + m*w ≤ ws) (hsp : ws + m*w ≤ lim.space)
    (hmw : ((m*w : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d h2q3sSortBody ⟨frame [(m : ℤ), (w : ℤ), (a : ℤ), (ws : ℤ)], μ⟩ r0
      (500*((m+1)*(Nat.log 2 m+1)*(w+1))) fun σ' r' =>
        SameOn (fun y => (y < a ∨ a + m*w ≤ y) ∧ (y < ws ∨ ws + m*w ≤ y)) μ σ'.mem ∧ r0 ⊆ r' ∧
          oracleLightDenseSpan r' a (m*w) ∧ Seg σ'.mem a (h2Q3NSorted rows).flatten := by
  have hw100 := hS.const_le
  have hsw := hS.space_le
  have hmm : m ≤ m*w := Nat.le_mul_of_pos_right _ hw
  have hmw' : (m : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hmm) hmw
  have f0 : (⟨frame [(m : ℤ), (w : ℤ), (a : ℤ), (ws : ℤ)], μ⟩ : State).loc 0 = m := by simp [frame]
  have f1 : (⟨frame [(m : ℤ), (w : ℤ), (a : ℤ), (ws : ℤ)], μ⟩ : State).loc 1 = w := by simp [frame]
  have f2 : (⟨frame [(m : ℤ), (w : ℤ), (a : ℤ), (ws : ℤ)], μ⟩ : State).loc 2 = a := by simp [frame]
  have f3 : (⟨frame [(m : ℤ), (w : ℤ), (a : ℤ), (ws : ℤ)], μ⟩ : State).loc 3 = ws := by simp [frame]
  have hlive : ∀ i < m*w, ((a + i : ℕ) : ℤ) ∈ r0 := fun i hi => by
    have := hdense i (by positivity) (by exact_mod_cast hi)
    simpa using this
  have hA : 1 ≤ (m+1)*(Nat.log 2 m+1)*(w+1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold h2q3sSortBody
  refine IEnds.setI (IPR.const (n := 1) (by omega)) (by simp [Expr.cost]; omega)
    fun σ1 s1 sl1 sm1 => ?_
  have m1 : σ1.mem = μ := sm1
  refine IEnds.forVar (lim := lim) (P := P) (d := d) (i := 5) (hi := v 0)
    (I := h2q3sDrvI m w a ws rows μ r0) m (fun j => 30 + (if 2^j < m then m*(140*w+408)+120 else 0))
    ?_ ?_ ?_ ?_ hmw' ?_
  · refine ⟨1, rows.map (fun r => [r]), ?_, ?_, ?_, ?_, ?_, h2q3sGood_init rows, ?_, le_rfl,
      by omega, ?_, ?_, ?_, subset_rfl, hlive⟩
    · simp only [Function.update_apply]; rw [if_neg (by omega), sl1 0 (by omega)]; exact f0
    · simp only [Function.update_apply]; rw [if_neg (by omega), sl1 1 (by omega)]; exact f1
    · simp only [Function.update_apply]; rw [if_neg (by omega), sl1 2 (by omega)]; exact f2
    · simp only [Function.update_apply]; rw [if_neg (by omega), sl1 3 (by omega)]; exact f3
    · simp only [Function.update_apply]; rw [if_neg (by omega)]; simpa using s1
    · rw [h2q3s_flat_singletons]
    · simp
    · show Seg σ1.mem a _
      rw [m1, h2q3s_flat_singletons]; exact hseg
    · intro z _ _
      show σ1.mem z = μ z
      rw [m1]
  · intro j σ r hj hl hI
    refine (h2q3s_drv_round (P := P) (d := d) hS hw hlen hrl hab hsp hI hl).mono le_rfl ?_
    rintro σ' r' ⟨h5, hI'⟩
    exact ⟨h5, h2q3sDrvI_update hI'⟩
  · intro σ r hl hI
    obtain ⟨s, cs, g0, g1, g2, g3, g4, hg, hp, hs1, hs2, hmin, hseg', hfr, hr0, hl'⟩ := hI
    have hflen : cs.flatten.length = m := by rw [hp.length_eq, hlen]
    have hms : m ≤ s := by
      have := Nat.lt_two_pow_self (n := m)
      have : min (2^m) m ≤ s := hmin
      omega
    have hsorted := h2q3sGood_final hg (by omega)
    have heq : cs.flatten = h2Q3NSorted rows := h2q3s_sorted_eq hp hsorted
    refine ⟨fun b hb => hfr b hb.1 hb.2, hr0, fun i hi0 hi1 => ?_, heq ▸ hseg'⟩
    have := hl' i.toNat (by omega)
    have e : ((a + i.toNat : ℕ) : ℤ) = (a : ℤ) + i := by omega
    rwa [e] at this
  · intro j σ r hj hl hI
    obtain ⟨s, cs, g0, -⟩ := hI
    exact ⟨trivial, by simpa [Expr.val] using g0, trivial⟩
  · have h1 := h2q3s_sumbound m (m*(140*w+408)+120)
    have h2 := h2q3s_cost_arith m w (Nat.log 2 m + 1) (by omega)
    have e : ∑ j ∈ Finset.range m, ((v 0).cost + (30 + (if 2^j < m then m*(140*w+408)+120 else 0)) + 7) =
        ∑ j ∈ Finset.range m, (38 + (if 2^j < m then m*(140*w+408)+120 else 0)) :=
      Finset.sum_congr rfl fun j _ => by simp [Expr.cost]; ring
    rw [e]
    simp only [Expr.cost]
    omega

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersLibSort` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, the record sort leaf `h2q3nlib_sort`

Bottom-up merge sort of `m` records of width `w` at `a`, through the scratch at `ws`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5
  APSP.PriceCertificate

noncomputable section

theorem h2q3s_sort_spec (P : Program) (p : ℕ) (hP : P[p]? = some h2q3sSortBody) :
    H2Q3NSortSpec 500 p P := by
  intro lim d m w a ws rows μ r hS hd hw hlen hrl hseg hdense hab hsp hmw
  refine IMeets.of_body hP ?_
  refine (h2q3s_sort_body (P := P) (d := d) hS hw hlen hrl hseg hdense hab hsp hmw).mono le_rfl ?_
  intro σ' r' h
  exact h

def h2q3sSortLeaf : H2Q3NLeaf (H2Q3NSortSpec 500) where
  lib := [h2q3sSortBody]
  ent := 0
  spec P base hI := by
    have hP : P[base+0]? = some h2q3sSortBody := by simpa using hI 0 (by simp)
    exact h2q3s_sort_spec P (base+0) hP

/-- (leaf, M) The record sort. -/
theorem h2q3nlib_sort_done : type_of% @h2q3nlib_sort :=
  ⟨500, ⟨h2q3sSortLeaf⟩⟩

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2q3nlib_sort_done

end

/-! ### merged from `FrontierH2_Q3_SamplesP2aMath` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P2a (`wiTab`): the private-mask recursion
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open APSPResearch.Mix

noncomputable section

/-- The private mask of a code, digit by digit. -/
def h2q3s2aQ : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, c => (if c % 5 = 0 then 1 else 0) + 2 * h2q3s2aQ n (c/5)

theorem h2q3s2a_letter_le (l : Ltr) : h2QLetter l ≤ 4 := by
  rcases l with _ | ⟨_ | _, _ | _⟩ <;> simp [h2QLetter]

theorem h2q3s2a_letter_zero (l : Ltr) : h2QLetter l = 0 ↔ l = none := by
  rcases l with _ | ⟨_ | _, _ | _⟩ <;> simp [h2QLetter]

theorem h2q3s2a_code_lt : ∀ {n : ℕ} (w : Word n), h2Q3WordCode w < 5^n
  | 0, w => by simp [h2Q3WordCode]
  | n+1, w => by
    have h := h2q3s2a_code_lt (Fin.tail w)
    have e : w = Fin.cons (w 0) (Fin.tail w) := (Fin.cons_self_tail w).symm
    rw [e, h2Q3S_code_cons, pow_succ]
    have := h2q3s2a_letter_le (w 0)
    omega

theorem h2q3s2a_mask_priv_cons {n : ℕ} (l : Ltr) (w : Word n) :
    h2Q3Mask (privSet (Fin.cons l w : Word (n+1))) =
      (if l = none then 1 else 0) + 2 * h2Q3Mask (privSet w) := by
  unfold h2Q3Mask privSet
  rw [Finset.sum_filter, Fin.sum_univ_succ, Finset.sum_filter]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, pow_zero, pow_succ]
  rw [Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

theorem h2q3s2a_Q_code : ∀ {n : ℕ} (w : Word n),
    h2q3s2aQ n (h2Q3WordCode w) = h2Q3Mask (privSet w)
  | 0, w => by
    have : privSet w = ∅ := by ext i; exact i.elim0
    simp [h2q3s2aQ, this, h2Q3Mask]
  | n+1, w => by
    have e : w = Fin.cons (w 0) (Fin.tail w) := (Fin.cons_self_tail w).symm
    rw [e, h2Q3S_code_cons, h2q3s2a_mask_priv_cons, h2q3s2aQ]
    have hl := h2q3s2a_letter_le (w 0)
    have h1 : (h2QLetter (w 0) + 5 * h2Q3WordCode (Fin.tail w)) % 5 = h2QLetter (w 0) % 5 := by omega
    have h2 : (h2QLetter (w 0) + 5 * h2Q3WordCode (Fin.tail w)) / 5 = h2Q3WordCode (Fin.tail w) := by
      omega
    rw [h1, h2, h2q3s2a_Q_code (Fin.tail w)]
    have : h2QLetter (w 0) % 5 = 0 ↔ w 0 = none := by
      rw [← h2q3s2a_letter_zero]; omega
    simp only [this]

theorem h2q3s2a_Q_lt : ∀ (n c : ℕ), h2q3s2aQ n c < 2^n
  | 0, c => by simp [h2q3s2aQ]
  | n+1, c => by
    have := h2q3s2a_Q_lt n (c/5)
    simp only [h2q3s2aQ, pow_succ]
    split_ifs <;> omega

/-- The recursion that pass 1 runs: `Q(c) = [c%5=0] + 2 Q(c/5) - 2^n` (with the top zero digit). -/
theorem h2q3s2a_Q_rec : ∀ (n c : ℕ), c < 5^n →
    h2q3s2aQ n c + 2^n = (if c % 5 = 0 then 1 else 0) + 2 * h2q3s2aQ n (c/5)
  | 0, c, hc => by
    have : c = 0 := by simpa using hc
    subst this; simp [h2q3s2aQ]
  | n+1, c, hc => by
    have hc' : c/5 < 5^n := by rw [pow_succ] at hc; omega
    have ih := h2q3s2a_Q_rec n (c/5) hc'
    simp only [h2q3s2aQ] at ih ⊢
    rw [pow_succ]
    omega

theorem h2q3s2a_Q_zero (n : ℕ) : h2q3s2aQ n 0 + 1 = 2^n := by
  induction n with
  | zero => simp [h2q3s2aQ]
  | succ n ih => simp only [h2q3s2aQ]; rw [pow_succ]; simpa using by omega

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP4Base` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P4 (`sets`): pure lemmas, memory transports
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

theorem h2q3s4_letter_le (l : Ltr) : h2QLetter l ≤ 4 := by
  rcases l with _ | ⟨_ | _, _ | _⟩ <;> simp [h2QLetter]

theorem h2q3s4_code_lt : ∀ {n : ℕ} (w : Word n), h2Q3WordCode w < 5^n
  | 0, w => by simp [h2Q3WordCode]
  | n+1, w => by
    have h := h2q3s4_code_lt (Fin.tail w)
    have e : w = Fin.cons (w 0) (Fin.tail w) := (Fin.cons_self_tail w).symm
    rw [e, h2Q3S_code_cons, pow_succ]
    have := h2q3s4_letter_le (w 0)
    omega

/-- The `k`-th word. -/
def h2q3s4Wd (n k : ℕ) : Word n := (allWords n).getD k fun _ => none

theorem h2q3s4_allWords_eq (n : ℕ) : allWords n = (List.range (5^n)).map (h2q3s4Wd n) := by
  apply List.ext_getElem
  · simp [length_allWords]
  · intro i h1 h2
    simp [h2q3s4Wd, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]

theorem h2q3s4_rank_eq (n k : ℕ) : h2Q3RankCode n k = h2Q3WordCode (h2q3s4Wd n k) := rfl

theorem h2q3s4_fm_aux {α β : Type} (l : List ℕ) (w : ℕ → α) (f : α → Bool) (g : α → β) :
    ((l.map w).filter f).map g = l.filterMap (fun k => if f (w k) then some (g (w k)) else none) := by
  induction l with
  | nil => simp
  | cons k t ih =>
    by_cases h : f (w k) = true <;> simp [List.filter_cons, List.filterMap_cons, h, ih]

/-- Filtering all words by a decidable test, as a `filterMap` over indices. -/
theorem h2q3s4_filter_map (n : ℕ) (f : Word n → Bool) (g : Word n → ℤ) :
    ((allWords n).filter f).map g =
      (List.range (5^n)).filterMap (fun k => if f (h2q3s4Wd n k) then some (g (h2q3s4Wd n k)) else none) := by
  rw [h2q3s4_allWords_eq]
  exact h2q3s4_fm_aux _ _ _ _

theorem h2q3s4_seg_trans {μ μ' : ℕ → ℤ} {a : ℕ} {l : List ℤ} (h : Seg μ a l)
    (hμ : ∀ i < l.length, μ' (a+i) = μ (a+i)) : Seg μ' a l := fun i hi => by
  rw [hμ i hi]; exact h i hi

theorem h2q3s4_span_mono {r r' : Set ℤ} {a l : ℤ} (h : oracleLightDenseSpan r a l) (hr : r ⊆ r') :
    oracleLightDenseSpan r' a l := fun i h1 h2 => hr (h i h1 h2)

theorem h2q3s4_in_mono {r r' : Set ℤ} {lo hi a l : ℕ} (h : H2Q3SIn r lo hi a l) (hr : r ⊆ r') :
    H2Q3SIn r' lo hi a l := ⟨h.1, h.2.1, h2q3s4_span_mono h.2.2 hr⟩

theorem h2q3s4_ctxWords_length (U : UnitSpec) (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ)
    (a b c d e : ℕ) : (h2Q3SCtxWords U A ρ a b c d e).length = h2Q3SCtxW U.L := by
  simp [h2Q3SCtxWords, h2Q3SCtxW]; ring

theorem h2q3s4_hist_length {n : ℕ} (L : ℕ) (h : Hist n) : (h2Q3HistWords L h).length = L+2 := by
  simp [h2Q3HistWords]

theorem h2q3s4_cat_length {n : ℕ} (L : ℕ) (l : List (Hist n)) :
    (l.flatMap (h2Q3HistWords L)).length = (L+2)*l.length := by
  induction l with
  | nil => simp
  | cons h t ih =>
    rw [List.flatMap_cons, List.length_append, ih, h2q3s4_hist_length]
    simp [Nat.mul_succ]; ring

theorem h2q3s4_ctx_trans {U : UnitSpec} {Ac : UnitAct U} {ρ : Fin (U.L+1) → ℕ} {μ μ' : ℕ → ℤ}
    {r r' : Set ℤ} {u top : ℕ} (h : H2Q3SCtxAt U Ac ρ μ r u top) (hμ : ∀ z < top, μ' z = μ z)
    (hr : r ⊆ r') : H2Q3SCtxAt U Ac ρ μ' r' u top := by
  obtain ⟨catJ, catL, s1, i1, s2, i2, dj, s3, i3, dl⟩ := h
  refine ⟨catJ, catL, ?_, h2q3s4_in_mono i1 hr, ?_, h2q3s4_in_mono i2 hr, dj, ?_,
    h2q3s4_in_mono i3 hr, dl⟩
  · refine h2q3s4_seg_trans s1 fun i hi => hμ _ ?_
    rw [h2q3s4_ctxWords_length] at hi; have := i1.2.1; omega
  · refine h2q3s4_seg_trans s2 fun i hi => hμ _ ?_
    rw [h2q3s4_cat_length] at hi; have := i2.2.1; omega
  · refine h2q3s4_seg_trans s3 fun i hi => hμ _ ?_
    rw [h2q3s4_cat_length] at hi; have := i3.2.1; omega

theorem h2q3s4_wi_trans {U : UnitSpec} {Ac : UnitAct U} {μ μ' : ℕ → ℤ} {r r' : Set ℤ} {wi : ℕ}
    (h : H2Q3SWiAt U Ac μ r wi) (hμ : ∀ z < wi+5^U.n*(U.L+3), μ' z = μ z) (hr : r ⊆ r') :
    H2Q3SWiAt U Ac μ' r' wi := by
  intro q
  obtain ⟨h1, h2⟩ := h q
  have hq := h2q3s4_code_lt q
  have hlen : (h2Q3SWiWords U Ac q).length = U.L+3 := by simp [h2Q3SWiWords]
  refine ⟨h2q3s4_seg_trans h1 fun i hi => hμ _ ?_, h2q3s4_span_mono h2 hr⟩
  rw [hlen] at hi
  have : (h2Q3WordCode q+1)*(U.L+3) ≤ 5^U.n*(U.L+3) := Nat.mul_le_mul_right _ hq
  nlinarith

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP2aCat` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P2a: catalog words, levels, truncations, first-match scans
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

open Classical

noncomputable section

/-- Word `k` of the fixed-width words of a history. -/
def h2q3s2aHw {n : ℕ} (L : ℕ) (h : Hist n) (k : ℕ) : ℤ := (h2Q3HistWords L h).getD k 0

theorem h2q3s2a_hw_zero {n : ℕ} (L : ℕ) (h : Hist n) : h2q3s2aHw L h 0 = (h2Q3Mask h.1 : ℤ) := by
  simp [h2q3s2aHw, h2Q3HistWords]

theorem h2q3s2a_hw_succ {n : ℕ} (L : ℕ) (h : Hist n) (k : ℕ) (hk : k < L+1) :
    h2q3s2aHw L h (k+1) = (h2Q3Mask (h.2.getD k ∅) : ℤ) := by
  simp [h2q3s2aHw, h2Q3HistWords, List.getD_eq_getElem?_getD, hk]

theorem h2q3s2a_hw_level {n : ℕ} (L : ℕ) (p : Hist n) (ℓ : ℕ) (hl : ℓ ≤ L) :
    h2q3s2aHw L p (L-ℓ) = (h2Q3Mask (histLevel L p ℓ) : ℤ) := by
  by_cases h : ℓ = L
  · subst h; simp [h2q3s2a_hw_zero, histLevel]
  · have e : L - ℓ = (L-1-ℓ)+1 := by omega
    rw [e, h2q3s2a_hw_succ L p _ (by omega)]
    simp [histLevel, h]

theorem h2q3s2a_cat_get {n : ℕ} (L : ℕ) (mem : ℕ → ℤ) (c : ℕ) (l : List (Hist n))
    (h : Seg mem c (l.flatMap (h2Q3HistWords L))) (i : ℕ) (hi : i < l.length) (k : ℕ)
    (hk : k < L+2) : mem (c + i*(L+2) + k) = h2q3s2aHw L l[i] k := by
  have hl : ∀ x ∈ l, (h2Q3HistWords L x).length = L+2 := fun x _ => by simp [h2Q3HistWords]
  have hg := h2Q3S_getElem?_flatMap_blocks l (h2Q3HistWords L) (L+2) hl i k hi hk
  have hlen : i*(L+2)+k < (l.flatMap (h2Q3HistWords L)).length := by
    by_contra hh
    rw [List.getElem?_eq_none (by omega)] at hg
    have : (h2Q3HistWords L l[i])[k]? ≠ none := by
      rw [Ne, List.getElem?_eq_none_iff]; simp [h2Q3HistWords]; omega
    exact this hg.symm
  have := h (i*(L+2)+k) hlen
  rw [← add_assoc] at this
  rw [this]
  have hg' : (l.flatMap (h2Q3HistWords L))[i*(L+2)+k] = (h2Q3HistWords L l[i])[k]'(by simp [h2Q3HistWords]; omega) := by
    have := Option.some.inj ((List.getElem?_eq_getElem hlen).symm.trans (hg.trans (List.getElem?_eq_getElem (by simp [h2Q3HistWords]; omega))))
    exact this
  rw [hg']
  simp [h2q3s2aHw, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k < (h2Q3HistWords L l[i]).length by simp [h2Q3HistWords]; omega)]

theorem h2q3s2a_getD_drop {α : Type*} (l : List α) (m t : ℕ) (d : α) :
    (l.drop m).getD t d = l.getD (m+t) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- A truncated history equals a history of the shorter catalog iff the words agree. -/
theorem h2q3s2a_trunc_iff {n : ℕ} (L j : ℕ) (hj : j ≤ L) (p h' : Hist n) (hp : p.2.length = L)
    (hh : h'.2.length = j) :
    histTrunc L j p = h' ↔ ∀ k, k ≤ j → h2q3s2aHw L h' k = h2q3s2aHw L p (L-j+k) := by
  have hdl : (p.2.drop (L-j)).length = j := by simp [hp]; omega
  constructor
  · rintro rfl k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp only [histTrunc]
      rw [h2q3s2a_hw_zero, add_zero, h2q3s2a_hw_level L p j hj]
    · obtain ⟨t, rfl⟩ : ∃ t, k = t+1 := ⟨k-1, by omega⟩
      simp only [histTrunc]
      rw [h2q3s2a_hw_succ L _ t (by omega), show L-j+(t+1) = (L-j+t)+1 by omega,
        h2q3s2a_hw_succ L p _ (by omega), h2q3s2a_getD_drop]
  · intro h
    have h0 := h 0 (by omega)
    rw [h2q3s2a_hw_zero, add_zero, h2q3s2a_hw_level L p j hj] at h0
    have h0' : h2Q3Mask h'.1 = h2Q3Mask (histLevel L p j) := by exact_mod_cast h0
    apply Prod.ext
    · exact (h2q3s2a_mask_inj h0').symm
    · apply List.ext_getElem (by simp only [histTrunc]; rw [hdl, hh])
      intro t h1 h2
      have ht := h (t+1) (by omega)
      rw [h2q3s2a_hw_succ L _ t (by omega), show L-j+(t+1) = (L-j+t)+1 by omega,
        h2q3s2a_hw_succ L p _ (by omega)] at ht
      have ht' : h2Q3Mask (h'.2.getD t ∅) = h2Q3Mask (p.2.getD (L-j+t) ∅) := by exact_mod_cast ht
      have := h2q3s2a_mask_inj ht'
      have e1 : h'.2.getD t ∅ = h'.2[t] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
      have h1' : t < (p.2.drop (L-j)).length := by simpa [histTrunc] using h1
      have e2 : (p.2.drop (L-j))[t] = p.2.getD (L-j+t) ∅ := by
        rw [← h2q3s2a_getD_drop]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1']
      simp only [histTrunc]
      rw [e2, ← e1, this]

/-- First index with a property. -/
def h2q3s2aFirst (N : ℕ) (p : ℕ → Prop) (idx : ℕ) : Prop :=
  (idx = N ∧ ∀ i, i < N → ¬ p i) ∨ (idx < N ∧ p idx ∧ ∀ i, i < idx → ¬ p i)

def h2q3s2aScan (N : ℕ) (p : ℕ → Prop) (j idx : ℕ) : Prop :=
  (idx = N ∧ ∀ i, i < j → ¬ p i) ∨ (idx < j ∧ p idx ∧ ∀ i, i < idx → ¬ p i)

theorem h2q3s2aScan_zero (N : ℕ) (p : ℕ → Prop) : h2q3s2aScan N p 0 N :=
  Or.inl ⟨rfl, fun i hi => absurd hi (by omega)⟩

theorem h2q3s2aScan_full (N : ℕ) (p : ℕ → Prop) (idx : ℕ) :
    h2q3s2aScan N p N idx ↔ h2q3s2aFirst N p idx := Iff.rfl

theorem h2q3s2aScan_step (N : ℕ) (p : ℕ → Prop) (j idx : ℕ) (hj : j < N)
    (h : h2q3s2aScan N p j idx) :
    h2q3s2aScan N p (j+1) (if p j ∧ idx = N then j else idx) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · by_cases hp : p j
    · rw [if_pos ⟨hp, h1⟩]
      exact Or.inr ⟨by omega, hp, h2⟩
    · rw [if_neg (fun h => hp h.1)]
      refine Or.inl ⟨h1, fun i hi => ?_⟩
      by_cases hij : i = j
      · subst hij; exact hp
      · exact h2 i (by omega)
  · rw [if_neg (fun h => by omega)]
    exact Or.inr ⟨by omega, h2, h3⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP2aCode` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P2a (`wiTab`): the program

Registers: `0 u, 1 wi, 2 n, 3 L, 4 j, 5 catJ, 6 NJ, 7 catL, 8 NL, 9 W = 5^n, 10 P2 = 2^n,
11 LW = L+3, 12 LL = L+2`; loop counters `13 c, 14 i, 15 jj, 16 k, 17 d, 18 m`; `19 e` (the entry),
`20 ea` (entry of `c/5`), `21 b = c%5`, `22 Q`, `23 idx`, `24 z` (the catalog-`L` entry), `25 pj`,
`26 eqf`, `27 rx, 28 ry, 29 H, 30 f` (subset test), `31 t, 32 zo`.

Pass 1 puts the private mask `Q(c)` in cell 0 of every entry; pass 2 replaces the entry by its words.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

def h2q3s2aLoad : Stmt :=
  .set 2 (M (v 0)) ;; .set 3 (M (v 0 +' k 2)) ;; .set 4 (M (v 0 +' k 3)) ;;
  .set 5 (M (v 0 +' k 4)) ;; .set 6 (M (v 0 +' k 5)) ;; .set 7 (M (v 0 +' k 6)) ;;
  .set 8 (M (v 0 +' k 7))

def h2q3s2aPows : Stmt :=
  .set 9 (k 1) ;; Stmt.for 13 (v 2) (.set 9 (v 9 *' k 5)) ;;
  .set 10 (k 1) ;; Stmt.for 13 (v 2) (.set 10 (v 10 +' v 10)) ;;
  .set 11 (v 3 +' k 3) ;; .set 12 (v 3 +' k 2)

def h2q3s2aP1Round : Stmt :=
  .set 31 (k 0) ;; .ite (v 21 =' k 0) (.set 31 (k 1)) .skip ;;
  .store (v 19) ((v 31 +' (k 2 *' M (v 20))) -' v 10) ;;
  .set 19 (v 19 +' v 11) ;; .set 21 (v 21 +' k 1) ;;
  .ite (v 21 =' k 5) (.set 21 (k 0) ;; .set 20 (v 20 +' v 11)) .skip

def h2q3s2aPass1 : Stmt :=
  .store (v 1) (v 10 -' k 1) ;; .set 20 (v 1) ;; .set 19 (v 1) ;; .set 21 (k 0) ;;
  Stmt.for 13 (v 9) h2q3s2aP1Round

def h2q3s2aSubRound : Stmt :=
  .set 27 (v 27 +' v 27) ;; .set 28 (v 28 +' v 28) ;;
  .ite (v 27 <' v 29) (.ite (v 28 <' v 29) .skip (.set 28 (v 28 -' v 29)))
    (.set 27 (v 27 -' v 29) ;; .ite (v 28 <' v 29) (.set 30 (k 0)) (.set 28 (v 28 -' v 29)))

def h2q3s2aFindRound : Stmt :=
  .set 24 (v 7 +' (v 14 *' v 12)) ;; .set 27 (M (v 24)) ;; .set 28 (v 22) ;; .set 29 (v 10) ;;
  .set 30 (k 1) ;; Stmt.for 18 (v 2) h2q3s2aSubRound ;;
  .ite (v 30 =' k 1) (.ite (v 23 =' v 8) (.set 23 (v 14)) .skip) .skip

def h2q3s2aNoPath : Stmt :=
  .store (v 19) (k 0 -' k 1) ;; .store (v 19 +' k 1) (k 0) ;;
  Stmt.for 17 (v 3 +' k 1) (.store ((v 19 +' k 2) +' v 17) (k 0))

def h2q3s2aShellRound : Stmt :=
  .store ((v 19 +' k 2) +' v 17) (M (v 24 +' ((v 3 -' v 17) -' k 1)) -' M (v 24 +' (v 3 -' v 17)))

def h2q3s2aPrefCmp : Stmt :=
  .ite (M (v 31 +' v 16) =' M (v 32 +' v 16)) .skip (.set 26 (k 0))

def h2q3s2aPrefRound : Stmt :=
  .set 26 (k 1) ;; .set 31 (v 5 +' (v 15 *' v 12)) ;; .set 32 (v 24 +' (v 3 -' v 4)) ;;
  Stmt.for 16 (v 4 +' k 1) h2q3s2aPrefCmp ;;
  .ite (v 26 =' k 1) (.ite (v 25 =' v 6) (.set 25 (v 15)) .skip) .skip

def h2q3s2aHasPath : Stmt :=
  .set 24 (v 7 +' (v 23 *' v 12)) ;;
  .store (v 19 +' k 1) (k 1) ;;
  Stmt.for 17 (v 3) h2q3s2aShellRound ;;
  .store ((v 19 +' k 2) +' v 3) (v 22 -' M (v 24)) ;;
  .set 25 (v 6) ;; Stmt.for 15 (v 6) h2q3s2aPrefRound ;;
  .ite (v 25 =' v 6) (.store (v 19) (k 0 -' k 1)) (.store (v 19) (v 25))

def h2q3s2aRound2 : Stmt :=
  .set 22 (M (v 19)) ;; .set 23 (v 8) ;; Stmt.for 14 (v 8) h2q3s2aFindRound ;;
  .ite (v 23 =' v 8) h2q3s2aNoPath h2q3s2aHasPath ;; .set 19 (v 19 +' v 11)

def h2q3s2aBody : Stmt :=
  h2q3s2aLoad ;; h2q3s2aPows ;; h2q3s2aPass1 ;; .set 19 (v 1) ;;
  Stmt.for 13 (v 9) h2q3s2aRound2

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP2aSub` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P2a: the top-down subset test
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

open Classical

noncomputable section

/-- The bits of `x` at positions `n-k … n-1` are below those of `y`. -/
def h2q3s2aSubP (n k x y : ℕ) : Prop :=
  ∀ i, n - k ≤ i → i < n → (x/2^i) % 2 ≤ (y/2^i) % 2

theorem h2q3s2a_subP_zero (n x y : ℕ) : h2q3s2aSubP n 0 x y := fun i h1 h2 => by omega

theorem h2q3s2a_subP_succ (n k x y : ℕ) (hk : k < n) :
    h2q3s2aSubP n (k+1) x y ↔ h2q3s2aSubP n k x y ∧ (x/2^(n-k-1)) % 2 ≤ (y/2^(n-k-1)) % 2 := by
  constructor
  · intro h
    exact ⟨fun i h1 h2 => h i (by omega) h2, h _ (by omega) (by omega)⟩
  · rintro ⟨h1, h2⟩ i hi hin
    by_cases hc : i = n-k-1
    · subst hc; exact h2
    · exact h1 i (by omega) hin

/-- One round of the test, in arithmetic. -/
theorem h2q3s2a_sub_arith (x m k : ℕ) :
    let t := (x % 2^(m+1))*2^k
    let b := (x/2^m) % 2
    (2*t < 2^(m+1+k) ↔ b = 0) ∧ b < 2 ∧ 2*t = (x % 2^m)*2^(k+1) + b*2^(m+1+k) ∧
      (x % 2^m)*2^(k+1) < 2^(m+1+k) := by
  intro t b
  have hp : 0 < 2^m := by positivity
  have h1 : x % 2^(m+1) = x % 2^m + 2^m * b := Nat.mod_pow_succ
  have hb : b < 2 := Nat.mod_lt _ (by norm_num)
  have h2 : 2*t = (x % 2^m)*2^(k+1) + b*2^(m+1+k) := by
    show 2*((x % 2^(m+1))*2^k) = _
    rw [h1]
    have : (2:ℕ)^(m+1+k) = 2^m * 2^(k+1) := by ring
    rw [this]; ring
  have h3 : (x % 2^m)*2^(k+1) < 2^(m+1+k) := by
    have : (2:ℕ)^(m+1+k) = 2^m * 2^(k+1) := by ring
    rw [this]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ hp) (by positivity)
  refine ⟨?_, hb, h2, h3⟩
  rw [h2]
  have hp2 : 0 < 2^(m+1+k) := by positivity
  interval_cases hbv : b <;> simp <;> omega

theorem h2q3s2a_sub_facts (x m k : ℕ) :
    2*((x % 2^(m+1))*2^k) < 2^(m+1+k+1) ∧
    ((x/2^m) % 2 = 0 → 2*((x % 2^(m+1))*2^k) < 2^(m+1+k) ∧
      2*((x % 2^(m+1))*2^k) = (x % 2^m)*2^(k+1)) ∧
    ((x/2^m) % 2 = 1 → 2^(m+1+k) ≤ 2*((x % 2^(m+1))*2^k) ∧
      2*((x % 2^(m+1))*2^k) - 2^(m+1+k) = (x % 2^m)*2^(k+1)) := by
  obtain ⟨A1, A2, A3, A4⟩ := h2q3s2a_sub_arith x m k
  generalize (x/2^m) % 2 = b at *
  generalize 2*((x % 2^(m+1))*2^k) = t at *
  have hp : (2:ℕ)^(m+1+k+1) = 2*2^(m+1+k) := by ring
  rw [hp]
  interval_cases b <;> simp at A1 A3 ⊢ <;> omega

/-- The loop invariant of the subset test after `k` rounds. -/
def h2q3s2aSubI (σ : State) (r : Set ℤ) (n x y k : ℕ) (σ' : State) (r' : Set ℤ) : Prop :=
  σ'.loc 2 = n ∧ σ'.loc 29 = ((2^n : ℕ) : ℤ) ∧
    σ'.loc 27 = (((x % 2^(n-k))*2^k : ℕ) : ℤ) ∧ σ'.loc 28 = (((y % 2^(n-k))*2^k : ℕ) : ℤ) ∧
    σ'.loc 30 = (if h2q3s2aSubP n k x y then 1 else 0) ∧
    (∀ z, z ≠ 18 → z ≠ 27 → z ≠ 28 → z ≠ 30 → σ'.loc z = σ.loc z) ∧
    σ'.mem = σ.mem ∧ r' = r

theorem h2q3s2aSubI_post {σ σ'' : State} {r : Set ℤ} {n x y k m : ℕ} (hk : n = k+1+m)
    (b2 : σ''.loc 2 = n) (b29 : σ''.loc 29 = ((2^n : ℕ) : ℤ)) (b18 : σ''.loc 18 = k)
    (b27 : σ''.loc 27 = (((x % 2^m)*2^(k+1) : ℕ) : ℤ))
    (b28 : σ''.loc 28 = (((y % 2^m)*2^(k+1) : ℕ) : ℤ))
    (b30 : σ''.loc 30 = (if h2q3s2aSubP n (k+1) x y then 1 else 0))
    (bf : ∀ z, z ≠ 18 → z ≠ 27 → z ≠ 28 → z ≠ 30 → σ''.loc z = σ.loc z)
    (bm : σ''.mem = σ.mem) :
    σ''.loc 18 = k ∧ h2q3s2aSubI σ r n x y (k+1)
      { σ'' with loc := Function.update σ''.loc 18 ((k : ℤ)+1) } r := by
  have hnk' : n - (k+1) = m := by omega
  refine ⟨b18, ?_, ?_, ?_, ?_, ?_, fun z h1 h2 h3 h4 => ?_, bm, rfl⟩
  · simpa [Function.update_apply] using b2
  · simpa [Function.update_apply] using b29
  · simp only [hnk', Function.update_apply]; simpa using b27
  · simp only [hnk', Function.update_apply]; simpa using b28
  · simpa [Function.update_apply] using b30
  · simp only [Function.update_apply, h1, if_false]; exact bf z h1 h2 h3 h4

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3s2aSub_round {σ σ' : State} {r r' : Set ℤ} {n x y k : ℕ}
    (hw : (((2^(n+1) : ℕ)) : ℤ) ≤ lim.word) (hk : k < n) (h18 : σ'.loc 18 = k)
    (hI : h2q3s2aSubI σ r n x y k σ' r') :
    IEnds lim P d h2q3s2aSubRound σ' r' 40 fun σ'' r'' => σ''.loc 18 = k ∧
      h2q3s2aSubI σ r n x y (k+1) { σ'' with loc := Function.update σ''.loc 18 ((k : ℤ)+1) } r'' := by
  obtain ⟨a2, a29, a27, a28, a30, af, am, rfl⟩ := hI
  obtain ⟨m, hm⟩ : ∃ m, n = k + 1 + m := ⟨n - k - 1, by omega⟩
  have hnk : n - k = m + 1 := by omega
  rw [hnk] at a27 a28
  obtain ⟨X1, X2, X3⟩ := h2q3s2a_sub_facts x m k
  obtain ⟨Y1, Y2, Y3⟩ := h2q3s2a_sub_facts y m k
  have hH : 2^n = 2^(m+1+k) := by rw [hm]; ring_nf
  have hH1 : 2^(n+1) = 2^(m+1+k+1) := by rw [hm]; ring_nf
  have cw : ∀ t : ℕ, t < 2^(n+1) → (t : ℤ) ≤ lim.word := fun t ht =>
    le_trans (by exact_mod_cast ht.le) hw
  have hsub := h2q3s2a_subP_succ n k x y hk
  have hmn : n - k - 1 = m := by omega
  rw [hmn] at hsub
  set T := (x % 2^(m+1))*2^k with hT
  set T' := (y % 2^(m+1))*2^k with hT'
  unfold h2q3s2aSubRound
  refine IEnds.setI (IPR.addN (IPR.var a27) (IPR.var a27) (cw _ (by rw [hH1]; omega)))
    (by simp [Expr.cost]) fun σ1 b27 o1 m1 => ?_
  have c28 : σ1.loc 28 = ((T' : ℕ) : ℤ) := by rw [o1 28 (by decide)]; exact a28
  refine IEnds.setI (IPR.addN (IPR.var c28) (IPR.var c28) (cw _ (by rw [hH1]; omega)))
    (by simp [Expr.cost]) fun σ2 b28 o2 m2 => ?_
  have c27 : σ2.loc 27 = (((T+T : ℕ)) : ℤ) := by rw [o2 27 (by decide)]; exact b27
  have c29 : σ2.loc 29 = ((2^n : ℕ) : ℤ) := by rw [o2 29 (by decide), o1 29 (by decide)]; exact a29
  have c18 : σ2.loc 18 = k := by rw [o2 18 (by decide), o1 18 (by decide)]; exact h18
  have c2 : σ2.loc 2 = n := by rw [o2 2 (by decide), o1 2 (by decide)]; exact a2
  have c30 : σ2.loc 30 = (if h2q3s2aSubP n k x y then 1 else 0) := by
    rw [o2 30 (by decide), o1 30 (by decide)]; exact a30
  have cf : ∀ z, z ≠ 18 → z ≠ 27 → z ≠ 28 → z ≠ 30 → σ2.loc z = σ.loc z := fun z h1 h2 h3 h4 => by
    rw [o2 z h3, o1 z h2]; exact af z h1 h2 h3 h4
  have cm : σ2.mem = σ.mem := by rw [m2, m1, am]
  have hc29 : IPR lim σ2 r' (v 29) ((2^n : ℕ) : ℤ) := IPR.var c29
  have hp27 : IPR lim σ2 r' (v 27) (((T+T : ℕ)) : ℤ) := IPR.var c27
  have hp28 : IPR lim σ2 r' (v 28) (((T'+T' : ℕ)) : ℤ) := IPR.var b28
  have hwn : ((2^n : ℕ) : ℤ) ≤ lim.word := cw _ (by rw [pow_succ]; have := Nat.one_le_two_pow (n := n); omega)
  have hbx_cases : ((x/2^m) % 2 = 0 ∧ T+T < 2^n) ∨ ((x/2^m) % 2 = 1 ∧ 2^n ≤ T+T) := by
    rcases Nat.lt_or_ge ((x/2^m) % 2) 1 with h | h
    · left; have h0 : (x/2^m) % 2 = 0 := by omega
      exact ⟨h0, by rw [hH]; have := (X2 h0).1; omega⟩
    · right; have h1 : (x/2^m) % 2 = 1 := by have := Nat.mod_lt (x/2^m) (show 0 < 2 by norm_num); omega
      exact ⟨h1, by rw [hH]; have := (X3 h1).1; omega⟩
  have hby_cases : ((y/2^m) % 2 = 0 ∧ T'+T' < 2^n) ∨ ((y/2^m) % 2 = 1 ∧ 2^n ≤ T'+T') := by
    rcases Nat.lt_or_ge ((y/2^m) % 2) 1 with h | h
    · left; have h0 : (y/2^m) % 2 = 0 := by omega
      exact ⟨h0, by rw [hH]; have := (Y2 h0).1; omega⟩
    · right; have h1 : (y/2^m) % 2 = 1 := by have := Nat.mod_lt (y/2^m) (show 0 < 2 by norm_num); omega
      exact ⟨h1, by rw [hH]; have := (Y3 h1).1; omega⟩
  refine IEnds.iteL (ICR.lt hp27 hc29) (fun h27 => ?_) (fun h27 => ?_) (by simp [Expr.cost])
  · have h27' : T+T < 2^n := by exact_mod_cast h27
    have hbx : (x/2^m) % 2 = 0 := by
      rcases hbx_cases with h | h
      · exact h.1
      · omega
    obtain ⟨X4, X5⟩ := X2 hbx
    refine IEnds.iteL (ICR.lt hp28 hc29) (fun h28 => ?_) (fun h28 => ?_) (by simp [Expr.cost])
    · have h28' : T'+T' < 2^n := by exact_mod_cast h28
      have hby : (y/2^m) % 2 = 0 := by
        rcases hby_cases with h | h
        · exact h.1
        · omega
      obtain ⟨Y4, Y5⟩ := Y2 hby
      refine IEnds.skip (h2q3s2aSubI_post (σ := σ) (m := m) hm c2 c29 c18 ?_ ?_ ?_ cf cm)
      · rw [c27]; congr 1; omega
      · rw [b28]; congr 1; omega
      · rw [c30]
        have : (x/2^m) % 2 ≤ (y/2^m) % 2 := by omega
        simp only [hsub, this, and_true]
    · have h28' : 2^n ≤ T'+T' := by
        have := not_lt.mp h28; exact_mod_cast this
      have hby : (y/2^m) % 2 = 1 := by
        rcases hby_cases with h | h
        · omega
        · exact h.1
      obtain ⟨Y4, Y5⟩ := Y3 hby
      refine IEnds.setL (IPR.subN hp28 hc29 h28' (cw _ (by rw [hH1]; omega))) (by simp [Expr.cost])
        fun σ3 d28 o3 m3 => h2q3s2aSubI_post (σ := σ) (m := m) hm ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · rw [o3 2 (by decide)]; exact c2
      · rw [o3 29 (by decide)]; exact c29
      · rw [o3 18 (by decide)]; exact c18
      · rw [o3 27 (by decide), c27]; congr 1; omega
      · rw [d28]; congr 1; rw [hH]; omega
      · rw [o3 30 (by decide), c30]
        have : (x/2^m) % 2 ≤ (y/2^m) % 2 := by omega
        simp only [hsub, this, and_true]
      · intro z h1 h2 h3 h4; rw [o3 z h3]; exact cf z h1 h2 h3 h4
      · rw [m3]; exact cm
  · have h27' : 2^n ≤ T+T := by
      have := not_lt.mp h27; exact_mod_cast this
    have hbx : (x/2^m) % 2 = 1 := by
      rcases hbx_cases with h | h
      · omega
      · exact h.1
    obtain ⟨X4, X5⟩ := X3 hbx
    refine IEnds.setI (IPR.subN hp27 hc29 h27' (cw _ (by rw [hH1]; omega))) (by simp [Expr.cost])
      fun σ3 d27 o3 m3 => ?_
    have e28 : σ3.loc 28 = (((T'+T' : ℕ)) : ℤ) := by rw [o3 28 (by decide)]; exact b28
    have e29 : σ3.loc 29 = ((2^n : ℕ) : ℤ) := by rw [o3 29 (by decide)]; exact c29
    have e18 : σ3.loc 18 = k := by rw [o3 18 (by decide)]; exact c18
    have e2 : σ3.loc 2 = n := by rw [o3 2 (by decide)]; exact c2
    have e30 : σ3.loc 30 = (if h2q3s2aSubP n k x y then 1 else 0) := by
      rw [o3 30 (by decide)]; exact c30
    have ef : ∀ z, z ≠ 18 → z ≠ 27 → z ≠ 28 → z ≠ 30 → σ3.loc z = σ.loc z := fun z h1 h2 h3 h4 => by
      rw [o3 z h2]; exact cf z h1 h2 h3 h4
    have em : σ3.mem = σ.mem := by rw [m3]; exact cm
    have hd27 : σ3.loc 27 = (((x % 2^m)*2^(k+1) : ℕ) : ℤ) := by
      rw [d27]; congr 1; rw [hH]; omega
    have hq28 : IPR lim σ3 r' (v 28) (((T'+T' : ℕ)) : ℤ) := IPR.var e28
    have hq29 : IPR lim σ3 r' (v 29) ((2^n : ℕ) : ℤ) := IPR.var e29
    refine IEnds.iteL (ICR.lt hq28 hq29) (fun h28 => ?_) (fun h28 => ?_) (by simp [Expr.cost])
    · have h28' : T'+T' < 2^n := by exact_mod_cast h28
      have hby : (y/2^m) % 2 = 0 := by
        rcases hby_cases with h | h
        · exact h.1
        · omega
      obtain ⟨Y4, Y5⟩ := Y2 hby
      refine IEnds.setL (IPR.const (n := 0) (by omega)) (by simp [Expr.cost])
        fun σ4 d30 o4 m4 => h2q3s2aSubI_post (σ := σ) (m := m) hm ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · rw [o4 2 (by decide)]; exact e2
      · rw [o4 29 (by decide)]; exact e29
      · rw [o4 18 (by decide)]; exact e18
      · rw [o4 27 (by decide)]; exact hd27
      · rw [o4 28 (by decide), e28]; congr 1; omega
      · rw [d30]
        have : ¬ ((x/2^m) % 2 ≤ (y/2^m) % 2) := by omega
        simp only [hsub, this, and_false, if_false]; simp
      · intro z h1 h2 h3 h4; rw [o4 z h4]; exact ef z h1 h2 h3 h4
      · rw [m4]; exact em
    · have h28' : 2^n ≤ T'+T' := by
        have := not_lt.mp h28; exact_mod_cast this
      have hby : (y/2^m) % 2 = 1 := by
        rcases hby_cases with h | h
        · omega
        · exact h.1
      obtain ⟨Y4, Y5⟩ := Y3 hby
      refine IEnds.setL (IPR.subN hq28 hq29 h28' (cw _ (by rw [hH1]; omega))) (by simp [Expr.cost])
        fun σ4 d28 o4 m4 => h2q3s2aSubI_post (σ := σ) (m := m) hm ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · rw [o4 2 (by decide)]; exact e2
      · rw [o4 29 (by decide)]; exact e29
      · rw [o4 18 (by decide)]; exact e18
      · rw [o4 27 (by decide)]; exact hd27
      · rw [d28]; congr 1; rw [hH]; omega
      · rw [o4 30 (by decide), e30]
        have : (x/2^m) % 2 ≤ (y/2^m) % 2 := by omega
        simp only [hsub, this, and_true]
      · intro z h1 h2 h3 h4; rw [o4 z h3]; exact ef z h1 h2 h3 h4
      · rw [m4]; exact em

theorem h2q3s2aSub_iends {σ : State} {r : Set ℤ} {n x y : ℕ} (hS : Std lim)
    (hxy : x < 2^n ∧ y < 2^n) (hw : (((2^(n+1) : ℕ)) : ℤ) ≤ lim.word) (hn : (n : ℤ) ≤ lim.word)
    (l2 : σ.loc 2 = n) (l27 : σ.loc 27 = x) (l28 : σ.loc 28 = y)
    (l29 : σ.loc 29 = ((2^n : ℕ) : ℤ)) (l30 : σ.loc 30 = 1) :
    IEnds lim P d (Stmt.for 18 (v 2) h2q3s2aSubRound) σ r (60*n+6) fun σ' r' =>
      σ'.loc 30 = (if ∀ i, i < n → (x/2^i) % 2 ≤ (y/2^i) % 2 then 1 else 0) ∧
      (∀ z, z ≠ 18 → z ≠ 27 → z ≠ 28 → z ≠ 30 → σ'.loc z = σ.loc z) ∧
      σ'.mem = σ.mem ∧ r' = r := by
  have h100 := hS.const_le
  refine IEnds.for (i := 18) (hi := v 2) (fun k σ' r' => h2q3s2aSubI σ r n x y k σ' r') n 40
    ⟨by simpa using l2, by simpa using l29, by simpa [Nat.mod_eq_of_lt hxy.1] using l27,
      by simpa [Nat.mod_eq_of_lt hxy.2] using l28,
      by simp [h2q3s2a_subP_zero, l30], fun z h1 h2 h3 h4 => by simp [Function.update_apply, h1],
      rfl, rfl⟩ ?_ ?_ ?_ hn (by simp [Expr.cost]; omega)
  · rintro k σ' r' hk hc hI
    exact (h2q3s2aSub_round hw hk hc hI).mono le_rfl fun σ'' r'' h => h
  · rintro σ' r' hc ⟨a2, a29, a27, a28, a30, af, am, rfl⟩
    refine ⟨?_, af, am, rfl⟩
    rw [a30]
    have : h2q3s2aSubP n n x y ↔ ∀ i, i < n → (x/2^i) % 2 ≤ (y/2^i) % 2 := by
      unfold h2q3s2aSubP; constructor
      · intro h i hi; exact h i (by omega) hi
      · intro h i h1 hi; exact h i hi
    simp only [this]
  · rintro j σ' r' - - ⟨a2, -⟩
    exact ⟨trivial, by simpa [Expr.val] using a2, reads_reg rfl⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP2aFind` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P2a: the scan of catalog `L` for the first history inside the private set
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

open Classical

noncomputable section

/-- The predicate: the mask of entry `i` lies bitwise inside `Q`. -/
def h2q3s2aFp (n Q : ℕ) (ms : ℕ → ℕ) (i : ℕ) : Prop :=
  ∀ b, b < n → (ms i / 2^b) % 2 ≤ (Q / 2^b) % 2

/-- Invariant of the scan after `i` entries. -/
def h2q3s2aFindI (n catL N LL Q : ℕ) (ms : ℕ → ℕ) (σ0 : State) (i : ℕ) (σ : State) : Prop :=
  σ.loc 2 = n ∧ σ.loc 7 = catL ∧ σ.loc 8 = N ∧ σ.loc 10 = ((2^n : ℕ) : ℤ) ∧ σ.loc 12 = LL ∧
  σ.loc 22 = Q ∧ (∃ idx : ℕ, σ.loc 23 = idx ∧ h2q3s2aScan N (h2q3s2aFp n Q ms) i idx) ∧
  σ.mem = σ0.mem ∧
  ∀ y, y ≠ 14 → y ≠ 18 → y ≠ 23 → y ≠ 24 → y ≠ 27 → y ≠ 28 → y ≠ 29 → y ≠ 30 →
    σ.loc y = σ0.loc y

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3s2aFind_round {σ0 σ : State} {r : Set ℤ} {n catL N LL Q i : ℕ} {ms : ℕ → ℕ}
    (hS : Std lim) (hw : (((2^(n+1) : ℕ)) : ℤ) ≤ lim.word) (hn : (n : ℤ) ≤ lim.word)
    (hQ : Q < 2^n) (hi : i < N)
    (hcat : ∀ i, i < N → catL + i*LL < lim.space)
    (hms : ∀ i, i < N → ms i < 2^n)
    (hmem : ∀ i, i < N → σ0.mem (catL + i*LL) = ms i)
    (hlive : ∀ i, i < N → ((catL + i*LL : ℕ) : ℤ) ∈ r)
    (h14 : σ.loc 14 = i) (hI : h2q3s2aFindI n catL N LL Q ms σ0 i σ) :
    IEnds lim P d h2q3s2aFindRound σ r (60*n+60) fun σ' r' =>
      σ'.loc 14 = i ∧ h2q3s2aFindI n catL N LL Q ms σ0 (i+1) σ' ∧ r' = r := by
  have h100 := hS.const_le
  obtain ⟨a2, a7, a8, a10, a12, a22, ⟨idx, a23, hsc⟩, am, af⟩ := hI
  have hcs := hcat i hi
  have hiLL : i*LL ≤ catL + i*LL := Nat.le_add_left _ _
  have cwS : ∀ t : ℕ, t ≤ lim.space → (t : ℤ) ≤ lim.word := fun t ht =>
    le_trans (Nat.cast_le.mpr ht) hS.space_le
  have hpos : 1 ≤ 2^n := Nat.one_le_two_pow
  unfold h2q3s2aFindRound
  have hmul : IPR lim σ r (v 14 *' v 12) ((i*LL : ℕ) : ℤ) :=
    IPR.mulN (IPR.var h14) (IPR.var a12) (cwS _ (by omega))
  refine IEnds.setI (IPR.addN (IPR.var a7) hmul (cwS _ (by omega))) (by simp [Expr.cost])
    fun σ1 b24 o1 m1 => ?_
  have c24 : σ1.loc 24 = ((catL + i*LL : ℕ) : ℤ) := b24
  have hld : IPR lim σ1 r (M (v 24)) ((ms i : ℕ) : ℤ) :=
    IPR.load (IPR.var c24) hcs (by rw [m1, am]; exact hmem i hi) (hlive i hi)
  refine IEnds.setI hld (by simp [Expr.cost]) fun σ2 b27 o2 m2 => ?_
  have c22 : σ2.loc 22 = Q := by rw [o2 22 (by decide), o1 22 (by decide)]; exact a22
  refine IEnds.setI (IPR.var c22) (by simp [Expr.cost]) fun σ3 b28 o3 m3 => ?_
  have c10 : σ3.loc 10 = ((2^n : ℕ) : ℤ) := by
    rw [o3 10 (by decide), o2 10 (by decide), o1 10 (by decide)]; exact a10
  refine IEnds.setI (IPR.var c10) (by simp [Expr.cost]) fun σ4 b29 o4 m4 => ?_
  refine IEnds.setI (IPR.const (n := 1) (by omega)) (by simp [Expr.cost]) fun σ5 b30 o5 m5 => ?_
  have chain : ∀ y, y ≠ 24 → y ≠ 27 → y ≠ 28 → y ≠ 29 → y ≠ 30 → σ5.loc y = σ.loc y :=
    fun y h1 h2 h3 h4 h5 => by rw [o5 y h5, o4 y h4, o3 y h3, o2 y h2, o1 y h1]
  have cm : σ5.mem = σ.mem := by rw [m5, m4, m3, m2, m1]
  have l27 : σ5.loc 27 = ((ms i : ℕ) : ℤ) := by rw [o5 27 (by decide), o4 27 (by decide), o3 27 (by decide)]; exact b27
  have l28 : σ5.loc 28 = ((Q : ℕ) : ℤ) := by rw [o5 28 (by decide), o4 28 (by decide)]; exact b28
  have l29 : σ5.loc 29 = ((2^n : ℕ) : ℤ) := by rw [o5 29 (by decide)]; exact b29
  have l2 : σ5.loc 2 = n := by rw [chain 2 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact a2
  refine IEnds.thenI (60*n+6) (h2q3s2aSub_iends (n := n) (x := ms i) (y := Q) hS ⟨hms i hi, hQ⟩ hw hn
    l2 l27 l28 l29 b30) (by simp [Expr.cost]) ?_
  rintro σ6 r6 ⟨e30, ef, em, hr6⟩
  subst r6
  have fr : ∀ y, y ≠ 18 → y ≠ 24 → y ≠ 27 → y ≠ 28 → y ≠ 29 → y ≠ 30 → σ6.loc y = σ.loc y :=
    fun y h1 h2 h3 h4 h5 h6 => by rw [ef y h1 h3 h4 h6, chain y h2 h3 h4 h5 h6]
  have g14 : σ6.loc 14 = i := by rw [fr 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h14
  have g2 : σ6.loc 2 = n := by rw [fr 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact a2
  have g7 : σ6.loc 7 = catL := by rw [fr 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact a7
  have g8 : σ6.loc 8 = N := by rw [fr 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact a8
  have g10 : σ6.loc 10 = ((2^n : ℕ) : ℤ) := by rw [fr 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact a10
  have g12 : σ6.loc 12 = LL := by rw [fr 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact a12
  have g22 : σ6.loc 22 = Q := by rw [fr 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact a22
  have g23 : σ6.loc 23 = (idx : ℤ) := by rw [fr 23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact a23
  have gm : σ6.mem = σ0.mem := by rw [em, cm, am]
  have mk : ∀ (σ'' : State) (idx' : ℕ), σ''.loc 14 = i → σ''.loc 2 = n → σ''.loc 7 = catL →
      σ''.loc 8 = N → σ''.loc 10 = ((2^n : ℕ) : ℤ) → σ''.loc 12 = LL → σ''.loc 22 = Q →
      σ''.loc 23 = (idx' : ℤ) → idx' = (if h2q3s2aFp n Q ms i ∧ idx = N then i else idx) →
      σ''.mem = σ0.mem → (∀ y, y ≠ 23 → σ''.loc y = σ6.loc y) →
      σ''.loc 14 = i ∧ h2q3s2aFindI n catL N LL Q ms σ0 (i+1) σ'' ∧ r = r := by
    intro σ'' idx' q14 q2 q7 q8 q10 q12 q22 q23 qi qm qf
    refine ⟨q14, ⟨q2, q7, q8, q10, q12, q22, ⟨idx', q23, ?_⟩, qm, fun y h1 h2 h3 h4 h5 h6 h7 h8 => ?_⟩, rfl⟩
    · rw [qi]; exact h2q3s2aScan_step N _ i idx hi hsc
    · rw [qf y h3, ef y h2 h5 h6 h8, chain y h4 h5 h6 h7 h8]; exact af y h1 h2 h3 h4 h5 h6 h7 h8
  have hf : IPR lim σ6 r (v 30) ((if ∀ b, b < n → (ms i / 2^b) % 2 ≤ (Q / 2^b) % 2 then 1 else 0 : ℤ)) :=
    IPR.var e30
  have hc1 : ICR lim σ6 r (v 30 =' k 1) (h2q3s2aFp n Q ms i) := by
    have := ICR.eq hf (IPR.const (n := 1) (by omega) : IPR lim σ6 r (k 1) ((1 : ℕ) : ℤ))
    refine ⟨this.1, ?_, this.2.2⟩
    rw [this.2.1]
    unfold h2q3s2aFp
    by_cases hh : ∀ b, b < n → (ms i / 2^b) % 2 ≤ (Q / 2^b) % 2 <;> simp [hh]
  refine IEnds.iteL hc1 (fun hp => ?_) (fun hp => ?_) (by simp [Expr.cost])
  · have hc2 : ICR lim σ6 r (v 23 =' v 8) (idx = N) := by
      have := ICR.eq (IPR.var g23 : IPR lim σ6 r (v 23) ((idx : ℕ) : ℤ)) (IPR.var g8 : IPR lim σ6 r (v 8) ((N : ℕ) : ℤ))
      refine ⟨this.1, ?_, this.2.2⟩
      rw [this.2.1]; exact_mod_cast Iff.rfl
    refine IEnds.iteL hc2 (fun he => ?_) (fun he => ?_) (by simp [Expr.cost])
    · refine IEnds.setL (IPR.var (by rw [g14]) : IPR lim σ6 r (v 14) ((i : ℕ) : ℤ)) (by simp [Expr.cost])
        fun σ7 k1 k2 k3 => mk σ7 i ?_ ?_ ?_ ?_ ?_ ?_ ?_ k1 ?_ ?_ k2
      · rw [k2 14 (by decide)]; exact g14
      · rw [k2 2 (by decide)]; exact g2
      · rw [k2 7 (by decide)]; exact g7
      · rw [k2 8 (by decide)]; exact g8
      · rw [k2 10 (by decide)]; exact g10
      · rw [k2 12 (by decide)]; exact g12
      · rw [k2 22 (by decide)]; exact g22
      · rw [if_pos ⟨hp, he⟩]
      · rw [k3, gm]
    · refine IEnds.skip (mk σ6 idx g14 g2 g7 g8 g10 g12 g22 g23 ?_ gm (fun _ _ => rfl))
      rw [if_neg (fun h => he h.2)]
  · refine IEnds.skip (mk σ6 idx g14 g2 g7 g8 g10 g12 g22 g23 ?_ gm (fun _ _ => rfl))
    rw [if_neg (fun h => hp h.1)]

theorem h2q3s2aFindI_upd {n catL N LL Q : ℕ} {ms : ℕ → ℕ} {σ0 σ : State} {i : ℕ}
    (h : h2q3s2aFindI n catL N LL Q ms σ0 i σ) (z : ℤ) :
    h2q3s2aFindI n catL N LL Q ms σ0 i { σ with loc := Function.update σ.loc 14 z } := by
  obtain ⟨a2, a7, a8, a10, a12, a22, ⟨idx, a23, hsc⟩, am, af⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨idx, ?_, hsc⟩, am, fun y h1 h2 h3 h4 h5 h6 h7 h8 => ?_⟩
  all_goals simp only [Function.update_apply]
  · rw [if_neg (by decide)]; exact a2
  · rw [if_neg (by decide)]; exact a7
  · rw [if_neg (by decide)]; exact a8
  · rw [if_neg (by decide)]; exact a10
  · rw [if_neg (by decide)]; exact a12
  · rw [if_neg (by decide)]; exact a22
  · rw [if_neg (by decide)]; exact a23
  · rw [if_neg h1]; exact af y h1 h2 h3 h4 h5 h6 h7 h8

theorem h2q3s2aFind_loop {σ : State} {r : Set ℤ} {n catL N LL Q : ℕ} {ms : ℕ → ℕ}
    (hS : Std lim) (hw : (((2^(n+1) : ℕ)) : ℤ) ≤ lim.word) (hn : (n : ℤ) ≤ lim.word)
    (hQ : Q < 2^n) (hN : (N : ℤ) ≤ lim.word)
    (hcat : ∀ i, i < N → catL + i*LL < lim.space)
    (hms : ∀ i, i < N → ms i < 2^n)
    (hmem : ∀ i, i < N → σ.mem (catL + i*LL) = ms i)
    (hlive : ∀ i, i < N → ((catL + i*LL : ℕ) : ℤ) ∈ r)
    (a2 : σ.loc 2 = n) (a7 : σ.loc 7 = catL) (a8 : σ.loc 8 = N)
    (a10 : σ.loc 10 = ((2^n : ℕ) : ℤ)) (a12 : σ.loc 12 = LL) (a22 : σ.loc 22 = Q)
    (a23 : σ.loc 23 = N) :
    IEnds lim P d (Stmt.for 14 (v 8) h2q3s2aFindRound) σ r (N*(60*n+68)+6) fun σ' r' =>
      (∃ idx : ℕ, σ'.loc 23 = idx ∧ h2q3s2aFirst N (h2q3s2aFp n Q ms) idx) ∧
      (∀ y, y ≠ 14 → y ≠ 18 → y ≠ 23 → y ≠ 24 → y ≠ 27 → y ≠ 28 → y ≠ 29 → y ≠ 30 →
        σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r := by
  refine IEnds.for (i := 14) (hi := v 8)
    (fun i σ' r' => h2q3s2aFindI n catL N LL Q ms σ i σ' ∧ r' = r) N (60*n+60)
    ⟨⟨by simpa using a2, by simpa using a7, by simpa using a8, by simpa using a10,
      by simpa using a12, by simpa using a22, ⟨N, by simpa using a23, h2q3s2aScan_zero _ _⟩, rfl,
      fun y h1 h2 h3 h4 h5 h6 h7 h8 => by simp [Function.update_apply, h1]⟩, rfl⟩ ?_ ?_ ?_ hN
    (le_of_eq (by simp only [Expr.cost]; ring))
  · rintro i σ' r' hi h14 ⟨hI, rfl⟩
    refine (h2q3s2aFind_round hS hw hn hQ hi hcat hms ?_ hlive h14 hI).mono le_rfl
      fun σ'' r'' ⟨e14, h, hr⟩ => ⟨e14, ⟨h2q3s2aFindI_upd h _, hr⟩⟩
    exact hmem
  · rintro σ' r' hc ⟨hI, rfl⟩
    obtain ⟨a2, a7, a8, a10, a12, a22, ⟨idx, a23, hsc⟩, am, af⟩ := hI
    exact ⟨⟨idx, a23, hsc⟩, fun y h1 h2 h3 h4 h5 h6 h7 h8 => af y h1 h2 h3 h4 h5 h6 h7 h8, am, rfl⟩
  · rintro j σ' r' - - ⟨hI, -⟩
    exact ⟨trivial, by simpa [Expr.val] using hI.2.2.1, reads_reg rfl⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP2aShell` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P2a: the shell masks and the no-path fill
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

open Classical

noncomputable section

/-- Invariant of the shell loop after `d` shells. -/
def h2q3s2aShellI (L e z : ℕ) (σ0 : State) (r0 : Set ℤ) (t : ℕ) (σ : State) (r : Set ℤ) : Prop :=
  σ.loc 3 = L ∧ σ.loc 19 = e ∧ σ.loc 24 = z ∧
  (∀ d', d' < t → σ.mem (e+2+d') = σ0.mem (z+(L-d'-1)) - σ0.mem (z+(L-d')) ∧
    ((e+2+d' : ℕ) : ℤ) ∈ r) ∧
  (∀ y, (y < e+2 ∨ e+2+t ≤ y) → σ.mem y = σ0.mem y) ∧ r0 ⊆ r ∧
  (∀ y, y ≠ 17 → σ.loc y = σ0.loc y)

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3s2aShell_round {σ0 σ : State} {r0 r : Set ℤ} {L e z t : ℕ}
    (hS : Std lim) (ht : t < L) (hze : z + L < e) (hsp : e + 2 + L ≤ lim.space)
    (hv : ∀ k, k ≤ L → 0 ≤ σ0.mem (z+k) ∧ σ0.mem (z+k) ≤ lim.word)
    (hlive : ∀ k, k ≤ L → ((z+k : ℕ) : ℤ) ∈ r0)
    (h17 : σ.loc 17 = t) (hI : h2q3s2aShellI L e z σ0 r0 t σ r) :
    IEnds lim P d h2q3s2aShellRound σ r 40 fun σ' r' =>
      σ'.loc 17 = t ∧ h2q3s2aShellI L e z σ0 r0 (t+1) σ' r' := by
  have h100 := hS.const_le
  obtain ⟨a3, a19, a24, aq, af, ar0, afr⟩ := hI
  have cwS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (Nat.cast_le.mpr hx) hS.space_le
  have hzL : z + L < lim.space := by omega
  have hs1 : IPR lim σ r (v 3 -' v 17) ((L - t : ℕ) : ℤ) :=
    IPR.subN (IPR.var a3) (IPR.var h17) ht.le (cwS _ (by omega))
  have hs2 : IPR lim σ r ((v 3 -' v 17) -' k 1) ((L - t - 1 : ℕ) : ℤ) :=
    IPR.subN hs1 (IPR.const (n := 1) (by omega)) (by omega) (cwS _ (by omega))
  have hl1 : IPR lim σ r (M (v 24 +' ((v 3 -' v 17) -' k 1)))
      (σ0.mem (z + (L - t - 1))) :=
    IPR.load (IPR.addN (IPR.var a24) hs2 (cwS _ (by omega))) (by omega)
      (by rw [af _ (Or.inl (by omega))]) (ar0 (hlive _ (by omega)))
  have hl2 : IPR lim σ r (M (v 24 +' (v 3 -' v 17))) (σ0.mem (z + (L - t))) :=
    IPR.load (IPR.addN (IPR.var a24) hs1 (cwS _ (by omega))) (by omega)
      (by rw [af _ (Or.inl (by omega))]) (ar0 (hlive _ (by omega)))
  have hv1 := hv (L - t - 1) (by omega)
  have hv2 := hv (L - t) (by omega)
  have hval := IPR.sub hl1 hl2 (by rw [abs_le]; constructor <;> linarith [hv1.1, hv1.2, hv2.1, hv2.2])
  have hadr : IPR lim σ r ((v 19 +' k 2) +' v 17) ((e + 2 + t : ℕ) : ℤ) :=
    IPR.addN (IPR.addN (IPR.var a19) (IPR.const (n := 2) (by omega)) (cwS _ (by omega)))
      (IPR.var h17) (cwS _ (by omega))
  unfold h2q3s2aShellRound
  refine IEnds.storeL hadr hval (by omega) (by simp [Expr.cost])
    fun σ' g1 g2 g3 => ⟨by rw [g1]; exact h17, by rw [g1]; exact a3, by rw [g1]; exact a19,
      by rw [g1]; exact a24, fun d' hd' => ?_, fun y hy => ?_, ?_, fun y hy => by rw [g1]; exact afr y hy⟩
  · by_cases hdd : d' = t
    · subst hdd; exact ⟨g2, Set.mem_insert _ _⟩
    · obtain ⟨q1, q2⟩ := aq d' (by omega)
      exact ⟨by rw [g3 _ (by omega)]; exact q1, Set.mem_insert_of_mem _ q2⟩
  · rw [g3 y (by omega)]; exact af y (by omega)
  · exact ar0.trans (Set.subset_insert _ _)

theorem h2q3s2aShell_loop {σ : State} {r : Set ℤ} {L e z : ℕ}
    (hS : Std lim) (hze : z + L < e) (hsp : e + 2 + L ≤ lim.space)
    (hv : ∀ k, k ≤ L → 0 ≤ σ.mem (z+k) ∧ σ.mem (z+k) ≤ lim.word)
    (hlive : ∀ k, k ≤ L → ((z+k : ℕ) : ℤ) ∈ r)
    (a3 : σ.loc 3 = L) (a19 : σ.loc 19 = e) (a24 : σ.loc 24 = z) :
    IEnds lim P d (Stmt.for 17 (v 3) h2q3s2aShellRound) σ r (48*L+6) fun σ' r' =>
      (∀ t, t < L → σ'.mem (e+2+t) = σ.mem (z+(L-t-1)) - σ.mem (z+(L-t)) ∧
        ((e+2+t : ℕ) : ℤ) ∈ r') ∧
      (∀ y, (y < e+2 ∨ e+2+L ≤ y) → σ'.mem y = σ.mem y) ∧ r ⊆ r' ∧
      (∀ y, y ≠ 17 → σ'.loc y = σ.loc y) := by
  have hL : (L : ℤ) ≤ lim.word := le_trans (Nat.cast_le.mpr (by omega)) hS.space_le
  refine IEnds.for (i := 17) (hi := v 3) (fun t σ' r' => h2q3s2aShellI L e z σ r t σ' r') L 40
    ⟨by simpa using a3, by simpa using a19, by simpa using a24, fun d' hd' => absurd hd' (by omega),
      fun y _ => rfl, le_rfl, fun y hy => by simp [Function.update_apply, hy]⟩ ?_ ?_ ?_ hL
    (le_of_eq (by simp only [Expr.cost]; ring))
  · rintro t σ' r' ht h17 hI
    refine (h2q3s2aShell_round hS ht hze hsp hv hlive h17 hI).mono le_rfl
      fun σ'' r'' ⟨e17, h⟩ => ⟨e17, ?_⟩
    obtain ⟨b3, b19, b24, bq, bf, br, bfr⟩ := h
    refine ⟨?_, ?_, ?_, bq, bf, br, ?_⟩
    all_goals simp only [Function.update_apply]
    · rw [if_neg (by decide)]; exact b3
    · rw [if_neg (by decide)]; exact b19
    · rw [if_neg (by decide)]; exact b24
    · intro y hy; rw [if_neg hy]; exact bfr y hy
  · rintro σ' r' - ⟨b3, b19, b24, bq, bf, br, bfr⟩
    exact ⟨bq, bf, br, bfr⟩
  · rintro t σ' r' - - ⟨b3, -⟩
    exact ⟨trivial, by simpa [Expr.val] using b3, reads_reg rfl⟩

/-- The zero fill loop after `t` words. -/
def h2q3s2aFillI (L e : ℕ) (σ0 : State) (r0 : Set ℤ) (t : ℕ) (σ : State) (r : Set ℤ) : Prop :=
  σ.loc 3 = L ∧ σ.loc 19 = e ∧
  (∀ t', t' < t → σ.mem (e+2+t') = 0 ∧ ((e+2+t' : ℕ) : ℤ) ∈ r) ∧
  (∀ y, (y < e+2 ∨ e+2+t ≤ y) → σ.mem y = σ0.mem y) ∧ r0 ⊆ r ∧
  (∀ y, y ≠ 17 → σ.loc y = σ0.loc y)

theorem h2q3s2aFill_loop {σ : State} {r : Set ℤ} {L e : ℕ}
    (hS : Std lim) (hsp : e + 2 + L < lim.space)
    (a3 : σ.loc 3 = L) (a19 : σ.loc 19 = e) :
    IEnds lim P d (Stmt.for 17 (v 3 +' k 1) (.store ((v 19 +' k 2) +' v 17) (k 0))) σ r (24*L+40)
      fun σ' r' =>
      (∀ t, t < L+1 → σ'.mem (e+2+t) = 0 ∧ ((e+2+t : ℕ) : ℤ) ∈ r') ∧
      (∀ y, (y < e+2 ∨ e+2+L+1 ≤ y) → σ'.mem y = σ.mem y) ∧ r ⊆ r' ∧
      (∀ y, y ≠ 17 → σ'.loc y = σ.loc y) := by
  have h100 := hS.const_le
  have cwS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (Nat.cast_le.mpr hx) hS.space_le
  refine IEnds.for (i := 17) (hi := v 3 +' k 1) (fun t σ' r' => h2q3s2aFillI L e σ r t σ' r') (L+1) 12
    ⟨by simpa using a3, by simpa using a19, fun d' hd' => absurd hd' (by omega),
      fun y _ => rfl, le_rfl, fun y hy => by simp [Function.update_apply, hy]⟩ ?_ ?_ ?_
    (by exact_mod_cast cwS (L+1) (by omega)) (by simp [Expr.cost]; omega)
  · rintro t σ' r' ht h17 ⟨b3, b19, bq, bf, br, bfr⟩
    have hadr : IPR lim σ' r' ((v 19 +' k 2) +' v 17) ((e + 2 + t : ℕ) : ℤ) :=
      IPR.addN (IPR.addN (IPR.var b19) (IPR.const (n := 2) (by omega)) (cwS _ (by omega)))
        (IPR.var h17) (cwS _ (by omega))
    refine IEnds.storeL hadr (IPR.const (n := 0) (by omega)) (by omega) (by simp [Expr.cost])
      fun σ'' g1 g2 g3 => ⟨by rw [g1]; exact h17, ?_⟩
    refine ⟨?_, ?_, fun d' hd' => ?_, fun y hy => ?_,
      br.trans (Set.subset_insert _ _), fun y hy => ?_⟩
    · simp only [Function.update_apply]; rw [if_neg (by decide), g1]; exact b3
    · simp only [Function.update_apply]; rw [if_neg (by decide), g1]; exact b19
    · by_cases hdd : d' = t
      · subst hdd; exact ⟨g2, Set.mem_insert _ _⟩
      · obtain ⟨q1, q2⟩ := bq d' (by omega)
        exact ⟨by rw [g3 _ (by omega)]; exact q1, Set.mem_insert_of_mem _ q2⟩
    · rw [g3 y (by omega)]; exact bf y (by omega)
    · simp only [Function.update_apply]; rw [if_neg hy, g1]; exact bfr y hy
  · rintro σ' r' - ⟨b3, b19, bq, bf, br, bfr⟩
    exact ⟨bq, bf, br, bfr⟩
  · rintro t σ' r' - - ⟨b3, -⟩
    have := IPR.addN (IPR.var b3 : IPR lim σ' r' (v 3) (L : ℕ)) (IPR.const (n := 1) (by omega)) (cwS (L+1) (by omega))
    exact ⟨this.1, by simpa using this.2.1, this.2.2⟩

/-- The fill of the entry of a word without a path: `[-1, 0, 0 …]`. -/
theorem h2q3s2aNoPath_iends {σ : State} {r : Set ℤ} {L e : ℕ}
    (hS : Std lim) (hsp : e + 2 + L < lim.space)
    (a3 : σ.loc 3 = L) (a19 : σ.loc 19 = e) :
    IEnds lim P d h2q3s2aNoPath σ r (24*L+80) fun σ' r' =>
      σ'.mem e = -1 ∧ σ'.mem (e+1) = 0 ∧ (∀ t, t < L+1 → σ'.mem (e+2+t) = 0) ∧
      (∀ y, (y < e ∨ e+2+L < y) → σ'.mem y = σ.mem y) ∧ r ⊆ r' ∧
      (∀ y, y < L+3 → ((e+y : ℕ) : ℤ) ∈ r') ∧ (∀ y, y ≠ 17 → σ'.loc y = σ.loc y) := by
  have h100 := hS.const_le
  have cwS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (Nat.cast_le.mpr hx) hS.space_le
  unfold h2q3s2aNoPath
  have hval : IPR lim σ r (k 0 -' k 1) (-1 : ℤ) := by
    have := IPR.sub (IPR.const (n := 0) (by omega) : IPR lim σ r (k 0) ((0:ℕ):ℤ))
      (IPR.const (n := 1) (by omega) : IPR lim σ r (k 1) ((1:ℕ):ℤ)) (by norm_num; omega)
    refine this.eq ?_; norm_num
  refine IEnds.storeI (b := e) (IPR.var a19) hval (by omega) (by simp [Expr.cost])
    fun σ1 g1 g2 g3 => ?_
  have c19 : σ1.loc 19 = e := by rw [g1]; exact a19
  have c3 : σ1.loc 3 = L := by rw [g1]; exact a3
  refine IEnds.storeI (b := e+1) (IPR.addN (IPR.var c19) (IPR.const (n := 1) (by omega)) (cwS _ (by omega)))
    (IPR.const (n := 0) (by omega)) (by omega) (by simp [Expr.cost]) fun σ2 h1 h2 h3 => ?_
  have d19 : σ2.loc 19 = e := by rw [h1]; exact c19
  have d3 : σ2.loc 3 = L := by rw [h1]; exact c3
  refine (h2q3s2aFill_loop hS hsp d3 d19).mono (by simp only [Expr.cost]; omega) ?_
  rintro σ3 r3 ⟨fq, ff, fr, fl⟩
  have m1 : σ3.mem e = -1 := by
    rw [ff e (Or.inl (by omega)), h3 e (by omega), g2]
  have m2 : σ3.mem (e+1) = 0 := by
    rw [ff (e+1) (Or.inl (by omega)), h2]; simp
  refine ⟨m1, m2, fun t ht => (fq t ht).1, fun y hy => ?_, ?_, fun y hy => ?_, fun y hy => ?_⟩
  · rw [ff y (by omega), h3 y (by omega), g3 y (by omega)]
  · exact (Set.subset_insert _ _).trans ((Set.subset_insert _ _).trans fr)
  · rcases Nat.lt_or_ge y 2 with h | h
    · interval_cases y
      · exact fr (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      · exact fr (Set.mem_insert _ _)
    · have := (fq (y-2) (by omega)).2
      rwa [show e+2+(y-2) = e+y by omega] at this
  · rw [fl y hy, h1, g1]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP2aPref` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P2a: the scan of catalog `j` for the truncated history
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

open Classical

noncomputable section

/-- The comparison loop after `t` words. -/
def h2q3s2aCmpI (j pa pb : ℕ) (σ0 : State) (t : ℕ) (σ : State) : Prop :=
  σ.loc 4 = j ∧ σ.loc 31 = pa ∧ σ.loc 32 = pb ∧
  σ.loc 26 = (if ∀ k, k < t → σ0.mem (pa+k) = σ0.mem (pb+k) then 1 else 0) ∧
  σ.mem = σ0.mem ∧ ∀ y, y ≠ 16 → y ≠ 26 → σ.loc y = σ0.loc y

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3s2aCmp_round {σ0 σ : State} {r : Set ℤ} {j pa pb t : ℕ}
    (hS : Std lim) (ht : t < j+1) (hpa : pa + j < lim.space) (hpb : pb + j < lim.space)
    (hlive : ∀ k, k ≤ j → ((pa+k : ℕ) : ℤ) ∈ r ∧ ((pb+k : ℕ) : ℤ) ∈ r)
    (h16 : σ.loc 16 = t) (hI : h2q3s2aCmpI j pa pb σ0 t σ) :
    IEnds lim P d h2q3s2aPrefCmp σ r 20 fun σ' r' =>
      σ'.loc 16 = t ∧ h2q3s2aCmpI j pa pb σ0 (t+1)
        { σ' with loc := Function.update σ'.loc 16 ((t : ℤ)+1) } ∧ r' = r := by
  have h100 := hS.const_le
  obtain ⟨a4, a31, a32, a26, am, af⟩ := hI
  have cwS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (Nat.cast_le.mpr hx) hS.space_le
  have hA : IPR lim σ r (M (v 31 +' v 16)) (σ0.mem (pa+t)) :=
    IPR.load (IPR.addN (IPR.var a31) (IPR.var h16) (cwS _ (by omega))) (by omega)
      (by rw [am]) (hlive t (by omega)).1
  have hB : IPR lim σ r (M (v 32 +' v 16)) (σ0.mem (pb+t)) :=
    IPR.load (IPR.addN (IPR.var a32) (IPR.var h16) (cwS _ (by omega))) (by omega)
      (by rw [am]) (hlive t (by omega)).2
  have hc := ICR.eq hA hB
  have post : ∀ σ'' : State, σ''.loc 16 = t → σ''.loc 4 = j → σ''.loc 31 = pa → σ''.loc 32 = pb →
      σ''.loc 26 = (if ∀ k, k < t+1 → σ0.mem (pa+k) = σ0.mem (pb+k) then 1 else 0) →
      σ''.mem = σ0.mem → (∀ y, y ≠ 16 → y ≠ 26 → σ''.loc y = σ0.loc y) →
      σ''.loc 16 = t ∧ h2q3s2aCmpI j pa pb σ0 (t+1)
        { σ'' with loc := Function.update σ''.loc 16 ((t : ℤ)+1) } ∧ r = r := by
    intro σ'' q16 q4 q31 q32 q26 qm qf
    refine ⟨q16, ⟨?_, ?_, ?_, ?_, qm, fun y h1 h2 => ?_⟩, rfl⟩
    all_goals simp only [Function.update_apply]
    · rw [if_neg (by decide)]; exact q4
    · rw [if_neg (by decide)]; exact q31
    · rw [if_neg (by decide)]; exact q32
    · rw [if_neg (by decide)]; exact q26
    · rw [if_neg h1]; exact qf y h1 h2
  unfold h2q3s2aPrefCmp
  refine IEnds.iteL hc (fun he => ?_) (fun he => ?_) (by simp [Expr.cost])
  · refine IEnds.skip (post σ h16 a4 a31 a32 ?_ am af)
    rw [a26]
    have iff : (∀ k, k < t+1 → σ0.mem (pa+k) = σ0.mem (pb+k)) ↔
        (∀ k, k < t → σ0.mem (pa+k) = σ0.mem (pb+k)) :=
      ⟨fun h k hk => h k (by omega), fun h k hk => by
        by_cases hkt : k = t
        · subst hkt; exact he
        · exact h k (by omega)⟩
    simp only [iff]
  · refine IEnds.setL (IPR.const (n := 0) (by omega)) (by simp [Expr.cost])
      fun σ' g1 g2 g3 => post σ' ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [g2 16 (by decide)]; exact h16
    · rw [g2 4 (by decide)]; exact a4
    · rw [g2 31 (by decide)]; exact a31
    · rw [g2 32 (by decide)]; exact a32
    · rw [g1, if_neg (fun h => he (h t (by omega)))]; rfl
    · rw [g3]; exact am
    · intro y h1 h2; rw [g2 y h2]; exact af y h1 h2

theorem h2q3s2aCmp_loop {σ : State} {r : Set ℤ} {j pa pb : ℕ}
    (hS : Std lim) (hpa : pa + j < lim.space) (hpb : pb + j < lim.space)
    (hlive : ∀ k, k ≤ j → ((pa+k : ℕ) : ℤ) ∈ r ∧ ((pb+k : ℕ) : ℤ) ∈ r)
    (a4 : σ.loc 4 = j) (a31 : σ.loc 31 = pa) (a32 : σ.loc 32 = pb) (a26 : σ.loc 26 = 1) :
    IEnds lim P d (Stmt.for 16 (v 4 +' k 1) h2q3s2aPrefCmp) σ r (30*(j+1)+8) fun σ' r' =>
      σ'.loc 26 = (if ∀ k, k < j+1 → σ.mem (pa+k) = σ.mem (pb+k) then 1 else 0) ∧
      (∀ y, y ≠ 16 → y ≠ 26 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r := by
  have h100 := hS.const_le
  have cwS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (Nat.cast_le.mpr hx) hS.space_le
  refine IEnds.for (i := 16) (hi := v 4 +' k 1)
    (fun t σ' r' => h2q3s2aCmpI j pa pb σ t σ' ∧ r' = r) (j+1) 20
    ⟨⟨by simpa using a4, by simpa using a31, by simpa using a32, by simpa using a26, rfl,
      fun y h1 h2 => by simp [Function.update_apply, h1]⟩, rfl⟩ ?_ ?_ ?_
    (by exact_mod_cast cwS (j+1) (by omega)) (le_of_eq (by simp only [Expr.cost]; ring))
  · rintro t σ' r' ht h16 ⟨hI, rfl⟩
    exact (h2q3s2aCmp_round hS ht hpa hpb hlive h16 hI).mono le_rfl
      fun σ'' r'' ⟨e16, h, hr⟩ => ⟨e16, h, hr⟩
  · rintro σ' r' - ⟨⟨b4, b31, b32, b26, bm, bf⟩, rfl⟩
    exact ⟨b26, bf, bm, rfl⟩
  · rintro t σ' r' - - ⟨⟨b4, -⟩, -⟩
    have := IPR.addN (IPR.var b4 : IPR lim σ' r' (v 4) (j : ℕ)) (IPR.const (n := 1) (by omega)) (cwS (j+1) (by omega))
    exact ⟨this.1, by simpa using this.2.1, this.2.2⟩

/-- The predicate: the entry `jj` of catalog `j` agrees with the truncated words at `zo`. -/
def h2q3s2aPp (mem : ℕ → ℤ) (catJ LL j zo : ℕ) (jj : ℕ) : Prop :=
  ∀ k, k < j+1 → mem (catJ + jj*LL + k) = mem (zo + k)

/-- Invariant of the prefix scan after `jj` entries. -/
def h2q3s2aPrefI (L j catJ LL N z : ℕ) (σ0 : State) (jj : ℕ) (σ : State) : Prop :=
  σ.loc 3 = L ∧ σ.loc 4 = j ∧ σ.loc 5 = catJ ∧ σ.loc 6 = N ∧ σ.loc 12 = LL ∧ σ.loc 24 = z ∧
  (∃ idx : ℕ, σ.loc 25 = idx ∧
    h2q3s2aScan N (h2q3s2aPp σ0.mem catJ LL j (z + (L-j))) jj idx) ∧
  σ.mem = σ0.mem ∧ ∀ y, y ≠ 15 → y ≠ 16 → y ≠ 25 → y ≠ 26 → y ≠ 31 → y ≠ 32 → σ.loc y = σ0.loc y

theorem h2q3s2aPref_round {σ0 σ : State} {r : Set ℤ} {L j catJ LL N z jj : ℕ}
    (hS : Std lim) (hjL : j ≤ L) (hjj : jj < N)
    (hpa : ∀ i, i < N → catJ + i*LL + j < lim.space) (hpb : z + (L-j) + j < lim.space)
    (hlive : ∀ i, i < N → ∀ k, k ≤ j →
      ((catJ + i*LL + k : ℕ) : ℤ) ∈ r ∧ ((z + (L-j) + k : ℕ) : ℤ) ∈ r)
    (h15 : σ.loc 15 = jj) (hI : h2q3s2aPrefI L j catJ LL N z σ0 jj σ) :
    IEnds lim P d h2q3s2aPrefRound σ r (30*L+80) fun σ' r' =>
      σ'.loc 15 = jj ∧ h2q3s2aPrefI L j catJ LL N z σ0 (jj+1) σ' ∧ r' = r := by
  have h100 := hS.const_le
  obtain ⟨a3, a4, a5, a6, a12, a24, ⟨idx, a25, hsc⟩, am, af⟩ := hI
  have cwS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (Nat.cast_le.mpr hx) hS.space_le
  have hpaj := hpa jj hjj
  unfold h2q3s2aPrefRound
  refine IEnds.setI (IPR.const (n := 1) (by omega)) (by simp [Expr.cost]) fun σ1 b26 o1 m1 => ?_
  have hmul : IPR lim σ1 r (v 15 *' v 12) ((jj*LL : ℕ) : ℤ) :=
    IPR.mulN (IPR.var (by rw [o1 15 (by decide)]; exact h15)) (IPR.var (by rw [o1 12 (by decide)]; exact a12))
      (cwS _ (by omega))
  refine IEnds.setI (IPR.addN (IPR.var (by rw [o1 5 (by decide)]; exact a5)) hmul
    (cwS _ (by omega))) (by simp [Expr.cost]) fun σ2 b31 o2 m2 => ?_
  have c3 : σ2.loc 3 = L := by rw [o2 3 (by decide), o1 3 (by decide)]; exact a3
  have c4 : σ2.loc 4 = j := by rw [o2 4 (by decide), o1 4 (by decide)]; exact a4
  have c24 : σ2.loc 24 = z := by rw [o2 24 (by decide), o1 24 (by decide)]; exact a24
  have hsub : IPR lim σ2 r (v 3 -' v 4) ((L - j : ℕ) : ℤ) :=
    IPR.subN (IPR.var c3) (IPR.var c4) hjL (cwS _ (by omega))
  refine IEnds.setI (IPR.addN (IPR.var c24) hsub (cwS _ (by omega))) (by simp [Expr.cost])
    fun σ3 b32 o3 m3 => ?_
  have c26 : σ3.loc 26 = 1 := by rw [o3 26 (by decide), o2 26 (by decide)]; exact b26
  have c31 : σ3.loc 31 = ((catJ + jj*LL : ℕ) : ℤ) := by rw [o3 31 (by decide)]; exact b31
  have c4' : σ3.loc 4 = j := by rw [o3 4 (by decide)]; exact c4
  have cm : σ3.mem = σ.mem := by rw [m3, m2, m1]
  refine IEnds.thenI (30*(j+1)+8) (h2q3s2aCmp_loop (j := j) (pa := catJ + jj*LL) (pb := z + (L-j))
    hS (hpa jj hjj) hpb (hlive jj hjj) c4' c31 b32 c26) (by simp only [Expr.cost]; omega) ?_
  rintro σ4 r4 ⟨e26, ef, em, hr4⟩
  subst r4
  have fr : ∀ y, y ≠ 16 → y ≠ 26 → y ≠ 31 → y ≠ 32 → σ4.loc y = σ.loc y :=
    fun y h1 h2 h3 h4 => by rw [ef y h1 h2, o3 y h4, o2 y h3, o1 y h2]
  have gm : σ4.mem = σ0.mem := by rw [em, cm, am]
  have hpp : (∀ k, k < j+1 → σ3.mem (catJ + jj*LL + k) = σ3.mem (z + (L-j) + k)) ↔
      h2q3s2aPp σ0.mem catJ LL j (z + (L-j)) jj := by
    rw [cm, am]; rfl
  have g15 : σ4.loc 15 = jj := by rw [fr 15 (by decide) (by decide) (by decide) (by decide)]; exact h15
  have g3 : σ4.loc 3 = L := by rw [fr 3 (by decide) (by decide) (by decide) (by decide)]; exact a3
  have g4 : σ4.loc 4 = j := by rw [fr 4 (by decide) (by decide) (by decide) (by decide)]; exact a4
  have g5 : σ4.loc 5 = catJ := by rw [fr 5 (by decide) (by decide) (by decide) (by decide)]; exact a5
  have g6 : σ4.loc 6 = N := by rw [fr 6 (by decide) (by decide) (by decide) (by decide)]; exact a6
  have g12 : σ4.loc 12 = LL := by rw [fr 12 (by decide) (by decide) (by decide) (by decide)]; exact a12
  have g24 : σ4.loc 24 = z := by rw [fr 24 (by decide) (by decide) (by decide) (by decide)]; exact a24
  have g25 : σ4.loc 25 = (idx : ℤ) := by rw [fr 25 (by decide) (by decide) (by decide) (by decide)]; exact a25
  have mk : ∀ (σ'' : State) (idx' : ℕ), σ''.loc 15 = jj → σ''.loc 3 = L → σ''.loc 4 = j →
      σ''.loc 5 = catJ → σ''.loc 6 = N → σ''.loc 12 = LL → σ''.loc 24 = z →
      σ''.loc 25 = (idx' : ℤ) →
      idx' = (if h2q3s2aPp σ0.mem catJ LL j (z + (L-j)) jj ∧ idx = N then jj else idx) →
      σ''.mem = σ0.mem → (∀ y, y ≠ 25 → σ''.loc y = σ4.loc y) →
      σ''.loc 15 = jj ∧ h2q3s2aPrefI L j catJ LL N z σ0 (jj+1) σ'' ∧ r = r := by
    intro σ'' idx' q15 q3 q4 q5 q6 q12 q24 q25 qi qm qf
    refine ⟨q15, ⟨q3, q4, q5, q6, q12, q24, ⟨idx', q25, ?_⟩, qm, fun y h1 h2 h3 h4 h5 h6 => ?_⟩, rfl⟩
    · rw [qi]; exact h2q3s2aScan_step N _ jj idx hjj hsc
    · rw [qf y h3, fr y h2 h4 h5 h6]; exact af y h1 h2 h3 h4 h5 h6
  have hf : IPR lim σ4 r (v 26) (if ∀ k, k < j+1 → σ3.mem (catJ + jj*LL + k) = σ3.mem (z + (L-j) + k) then 1 else 0 : ℤ) :=
    IPR.var e26
  have hc1 : ICR lim σ4 r (v 26 =' k 1) (h2q3s2aPp σ0.mem catJ LL j (z + (L-j)) jj) := by
    have := ICR.eq hf (IPR.const (n := 1) (by omega) : IPR lim σ4 r (k 1) ((1 : ℕ) : ℤ))
    refine ⟨this.1, ?_, this.2.2⟩
    rw [this.2.1, ← hpp]
    by_cases hh : ∀ k, k < j+1 → σ3.mem (catJ + jj*LL + k) = σ3.mem (z + (L-j) + k) <;> simp [hh]
  refine IEnds.iteL hc1 (fun hp => ?_) (fun hp => ?_) (by simp [Expr.cost] <;> omega)
  · have hc2 : ICR lim σ4 r (v 25 =' v 6) (idx = N) := by
      have := ICR.eq (IPR.var g25 : IPR lim σ4 r (v 25) ((idx : ℕ) : ℤ)) (IPR.var g6 : IPR lim σ4 r (v 6) ((N : ℕ) : ℤ))
      refine ⟨this.1, ?_, this.2.2⟩
      rw [this.2.1]; exact_mod_cast Iff.rfl
    refine IEnds.iteL hc2 (fun he => ?_) (fun he => ?_) (by simp [Expr.cost] <;> omega)
    · refine IEnds.setL (IPR.var g15 : IPR lim σ4 r (v 15) ((jj : ℕ) : ℤ)) (by simp [Expr.cost] <;> omega)
        fun σ7 k1 k2 k3 => mk σ7 jj ?_ ?_ ?_ ?_ ?_ ?_ ?_ k1 ?_ ?_ k2
      · rw [k2 15 (by decide)]; exact g15
      · rw [k2 3 (by decide)]; exact g3
      · rw [k2 4 (by decide)]; exact g4
      · rw [k2 5 (by decide)]; exact g5
      · rw [k2 6 (by decide)]; exact g6
      · rw [k2 12 (by decide)]; exact g12
      · rw [k2 24 (by decide)]; exact g24
      · rw [if_pos ⟨hp, he⟩]
      · rw [k3, gm]
    · refine IEnds.skip (mk σ4 idx g15 g3 g4 g5 g6 g12 g24 g25 ?_ gm (fun _ _ => rfl))
      rw [if_neg (fun h => he h.2)]
  · refine IEnds.skip (mk σ4 idx g15 g3 g4 g5 g6 g12 g24 g25 ?_ gm (fun _ _ => rfl))
    rw [if_neg (fun h => hp h.1)]

theorem h2q3s2aPrefI_upd {L j catJ LL N z : ℕ} {σ0 σ : State} {jj : ℕ}
    (h : h2q3s2aPrefI L j catJ LL N z σ0 jj σ) (x : ℤ) :
    h2q3s2aPrefI L j catJ LL N z σ0 jj { σ with loc := Function.update σ.loc 15 x } := by
  obtain ⟨a3, a4, a5, a6, a12, a24, ⟨idx, a25, hsc⟩, am, af⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨idx, ?_, hsc⟩, am, fun y h1 h2 h3 h4 h5 h6 => ?_⟩
  all_goals simp only [Function.update_apply]
  · rw [if_neg (by decide)]; exact a3
  · rw [if_neg (by decide)]; exact a4
  · rw [if_neg (by decide)]; exact a5
  · rw [if_neg (by decide)]; exact a6
  · rw [if_neg (by decide)]; exact a12
  · rw [if_neg (by decide)]; exact a24
  · rw [if_neg (by decide)]; exact a25
  · rw [if_neg h1]; exact af y h1 h2 h3 h4 h5 h6

theorem h2q3s2aPref_loop {σ : State} {r : Set ℤ} {L j catJ LL N z : ℕ}
    (hS : Std lim) (hjL : j ≤ L) (hN : (N : ℤ) ≤ lim.word)
    (hpa : ∀ i, i < N → catJ + i*LL + j < lim.space) (hpb : z + (L-j) + j < lim.space)
    (hlive : ∀ i, i < N → ∀ k, k ≤ j →
      ((catJ + i*LL + k : ℕ) : ℤ) ∈ r ∧ ((z + (L-j) + k : ℕ) : ℤ) ∈ r)
    (a3 : σ.loc 3 = L) (a4 : σ.loc 4 = j) (a5 : σ.loc 5 = catJ) (a6 : σ.loc 6 = N)
    (a12 : σ.loc 12 = LL) (a24 : σ.loc 24 = z) (a25 : σ.loc 25 = N) :
    IEnds lim P d (Stmt.for 15 (v 6) h2q3s2aPrefRound) σ r (N*(30*L+88)+6) fun σ' r' =>
      (∃ idx : ℕ, σ'.loc 25 = idx ∧
        h2q3s2aFirst N (h2q3s2aPp σ.mem catJ LL j (z + (L-j))) idx) ∧
      σ'.mem = σ.mem ∧ r' = r ∧
      (∀ y, y ≠ 15 → y ≠ 16 → y ≠ 25 → y ≠ 26 → y ≠ 31 → y ≠ 32 → σ'.loc y = σ.loc y) := by
  refine IEnds.for (i := 15) (hi := v 6)
    (fun jj σ' r' => h2q3s2aPrefI L j catJ LL N z σ jj σ' ∧ r' = r) N (30*L+80)
    ⟨⟨by simpa using a3, by simpa using a4, by simpa using a5, by simpa using a6,
      by simpa using a12, by simpa using a24, ⟨N, by simpa using a25, h2q3s2aScan_zero _ _⟩, rfl,
      fun y h1 h2 h3 h4 h5 h6 => by simp [Function.update_apply, h1]⟩, rfl⟩ ?_ ?_ ?_ hN
    (le_of_eq (by simp only [Expr.cost]; ring))
  · rintro jj σ' r' hjj h15 ⟨hI, rfl⟩
    exact (h2q3s2aPref_round hS hjL hjj hpa hpb hlive h15 hI).mono le_rfl
      fun σ'' r'' ⟨e15, h, hr⟩ => ⟨e15, ⟨h2q3s2aPrefI_upd h _, hr⟩⟩
  · rintro σ' r' - ⟨⟨a3, a4, a5, a6, a12, a24, ⟨idx, a25, hsc⟩, am, af⟩, rfl⟩
    exact ⟨⟨idx, a25, hsc⟩, am, rfl, af⟩
  · rintro t σ' r' - - ⟨hI, -⟩
    exact ⟨trivial, by simpa [Expr.val] using hI.2.2.2.1, reads_reg rfl⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP2aHas` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P2a: the entry of a word with a path (numeric level)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

open Classical

noncomputable section

theorem h2q3s2aFirst_congr {N : ℕ} {p p' : ℕ → Prop} (h : ∀ i, i < N → (p i ↔ p' i)) {idx : ℕ}
    (hf : h2q3s2aFirst N p idx) : h2q3s2aFirst N p' idx := by
  rcases hf with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨h1, fun i hi hp => h2 i hi ((h i hi).2 hp)⟩
  · exact Or.inr ⟨h1, (h idx h1).1 h2, fun i hi hp => h3 i hi ((h i (by omega)).2 hp)⟩

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The postcondition of the entry of a word with a path. -/
def h2q3s2aHasPost (lim : Limits) (L j catJ LL NJ z e q : ℕ) (σ : State) (r : Set ℤ)
    (σ' : State) (r' : Set ℤ) : Prop :=
  (∃ pj : ℕ, h2q3s2aFirst NJ (h2q3s2aPp σ.mem catJ LL j (z+(L-j))) pj ∧
    σ'.mem e = (if pj = NJ then -1 else (pj : ℤ))) ∧
  σ'.mem (e+1) = 1 ∧ (∀ t, t < L → σ'.mem (e+2+t) = σ.mem (z+(L-t-1)) - σ.mem (z+(L-t))) ∧
  σ'.mem (e+2+L) = (q : ℤ) - σ.mem z ∧ (∀ y, (y < e ∨ e+L+3 ≤ y) → σ'.mem y = σ.mem y) ∧
  r ⊆ r' ∧ (∀ y, y < L+3 → ((e+y : ℕ) : ℤ) ∈ r') ∧
  (∀ y, y ≠ 15 → y ≠ 16 → y ≠ 17 → y ≠ 24 → y ≠ 25 → y ≠ 26 → y ≠ 31 → y ≠ 32 →
    σ'.loc y = σ.loc y)

theorem h2q3s2aHas_iends {σ : State} {r : Set ℤ} {L j catJ catL LL NJ idx z e q : ℕ}
    (hS : Std lim) (hjL : j ≤ L) (hNJ : (NJ : ℤ) ≤ lim.word)
    (hz : z = catL + idx*LL) (hze : z + L < e) (hsp : e + 2 + L < lim.space)
    (hpa : ∀ i, i < NJ → catJ + i*LL + j < lim.space)
    (hpe : ∀ i, i < NJ → catJ + i*LL + j < e)
    (hv : ∀ k, k ≤ L → 0 ≤ σ.mem (z+k) ∧ σ.mem (z+k) ≤ lim.word)
    (hq : (q : ℤ) ≤ lim.word)
    (hlive : ∀ k, k ≤ L → ((z+k : ℕ) : ℤ) ∈ r)
    (hlivej : ∀ i, i < NJ → ∀ k, k ≤ j → ((catJ + i*LL + k : ℕ) : ℤ) ∈ r)
    (hzs : z + L < lim.space) (hidx : idx*LL ≤ z)
    (a3 : σ.loc 3 = L) (a4 : σ.loc 4 = j) (a5 : σ.loc 5 = catJ) (a6 : σ.loc 6 = NJ)
    (a7 : σ.loc 7 = catL) (a12 : σ.loc 12 = LL) (a19 : σ.loc 19 = e) (a22 : σ.loc 22 = q)
    (a23 : σ.loc 23 = idx) :
    IEnds lim P d h2q3s2aHasPath σ r (NJ*(30*L+88) + 48*L + 100)
      (h2q3s2aHasPost lim L j catJ LL NJ z e q σ r) := by
  have h100 := hS.const_le
  have cwS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (Nat.cast_le.mpr hx) hS.space_le
  have hidx' : idx*LL ≤ z := by omega
  have hmul : IPR lim σ r (v 23 *' v 12) ((idx*LL : ℕ) : ℤ) :=
    IPR.mulN (IPR.var a23) (IPR.var a12) (cwS _ (by omega))
  unfold h2q3s2aHasPath
  -- z
  have hzI : IPR lim σ r (v 7 +' (v 23 *' v 12)) ((z : ℕ) : ℤ) := by
    rw [hz]; exact IPR.addN (IPR.var a7) hmul (cwS _ (by omega))
  refine IEnds.setI hzI (by simp [Expr.cost])
    fun σ1 b24 o1 m1 => ?_
  have c19 : σ1.loc 19 = e := by rw [o1 19 (by decide)]; exact a19
  -- the flag
  refine IEnds.storeI (b := e+1) (IPR.addN (IPR.var c19) (IPR.const (n := 1) (by omega)) (cwS _ (by omega)))
    (IPR.const (n := 1) (by omega)) (by omega) (by simp [Expr.cost]) fun σ2 g1 g2 g3 => ?_
  have hm2 : ∀ y, y ≠ e+1 → σ2.mem y = σ.mem y := fun y hy => by rw [g3 y hy, m1]
  have d3 : σ2.loc 3 = L := by rw [g1, o1 3 (by decide)]; exact a3
  have d19 : σ2.loc 19 = e := by rw [g1]; exact c19
  have d24 : σ2.loc 24 = z := by rw [g1]; exact b24
  -- the shells
  refine IEnds.thenI (48*L+6) (h2q3s2aShell_loop (r := insert ((e+1 : ℕ) : ℤ) r) (σ := σ2) (L := L) (e := e) (z := z) hS hze (by omega)
    (fun k hk => by rw [hm2 _ (by omega)]; exact hv k hk)
    (fun k hk => Set.mem_insert_of_mem _ (hlive k hk)) d3 d19 d24) (by simp only [Expr.cost]; omega) ?_
  rintro σ3 r3 ⟨sq, sf, sr, sfr⟩
  have e3 : σ3.loc 3 = L := by rw [sfr 3 (by decide)]; exact d3
  have e19 : σ3.loc 19 = e := by rw [sfr 19 (by decide)]; exact d19
  have e24 : σ3.loc 24 = z := by rw [sfr 24 (by decide)]; exact d24
  have e22 : σ3.loc 22 = q := by rw [sfr 22 (by decide), g1, o1 22 (by decide)]; exact a22
  have hzm : σ3.mem z = σ.mem z := by rw [sf z (Or.inl (by omega)), hm2 z (by omega)]
  have hzr : ((z : ℕ) : ℤ) ∈ r3 := sr (Set.mem_insert_of_mem _ (hlive 0 (by omega)))
  have hvz : 0 ≤ σ.mem z ∧ σ.mem z ≤ lim.word := by simpa using hv 0 (by omega)
  have hval : IPR lim σ3 r3 (v 22 -' M (v 24)) (((q : ℕ) : ℤ) - σ.mem z) := by
    refine IPR.sub (IPR.var e22) (IPR.load (IPR.var e24) (by omega) hzm (by simpa using hzr)) ?_
    rw [abs_le]
    have := hq
    constructor <;> linarith [hvz.1, hvz.2]
  have hadr : IPR lim σ3 r3 ((v 19 +' k 2) +' v 3) ((e + 2 + L : ℕ) : ℤ) :=
    IPR.addN (IPR.addN (IPR.var e19) (IPR.const (n := 2) (by omega)) (cwS _ (by omega)))
      (IPR.var e3) (cwS _ (by omega))
  refine IEnds.storeI (b := e+2+L) hadr hval (by omega) (by simp only [Expr.cost]; omega)
    fun σ4 h1 h2 h3 => ?_
  have f19 : σ4.loc 19 = e := by rw [h1]; exact e19
  have f6 : σ4.loc 6 = NJ := by rw [h1, sfr 6 (by decide), g1, o1 6 (by decide)]; exact a6
  refine IEnds.setI (IPR.var f6) (by simp [Expr.cost] <;> omega) fun σ5 i1 i2 i3 => ?_
  have ch5 : ∀ y, y ≠ 17 → y ≠ 24 → y ≠ 25 → σ5.loc y = σ.loc y := fun y h17 h24 h25 => by
    rw [i2 y h25, h1, sfr y h17, g1, o1 y h24]
  have k3 : σ5.loc 3 = L := by rw [ch5 3 (by decide) (by decide) (by decide)]; exact a3
  have k4 : σ5.loc 4 = j := by rw [ch5 4 (by decide) (by decide) (by decide)]; exact a4
  have k5 : σ5.loc 5 = catJ := by rw [ch5 5 (by decide) (by decide) (by decide)]; exact a5
  have k6 : σ5.loc 6 = NJ := by rw [ch5 6 (by decide) (by decide) (by decide)]; exact a6
  have k12 : σ5.loc 12 = LL := by rw [ch5 12 (by decide) (by decide) (by decide)]; exact a12
  have k24 : σ5.loc 24 = z := by rw [i2 24 (by decide), h1, sfr 24 (by decide)]; exact d24
  have k19 : σ5.loc 19 = e := by rw [ch5 19 (by decide) (by decide) (by decide)]; exact a19
  have k25 : σ5.loc 25 = NJ := i1
  have hr34 : r3 ⊆ insert ((e+2+L : ℕ) : ℤ) r3 := Set.subset_insert _ _
  have hrr : r ⊆ insert ((e+2+L : ℕ) : ℤ) r3 := fun x hx =>
    Set.mem_insert_of_mem _ (sr (Set.mem_insert_of_mem _ hx))
  refine IEnds.thenI (NJ*(30*L+88)+6) (h2q3s2aPref_loop (r := insert ((e+2+L : ℕ) : ℤ) r3)
    (σ := σ5) (L := L) (j := j) (catJ := catJ) (LL := LL) (N := NJ) (z := z) hS hjL hNJ hpa (by omega)
    (fun i hi k hk => ⟨hrr (hlivej i hi k hk), hrr (by
      have := hlive (L-j+k) (by omega)
      rwa [← add_assoc] at this)⟩)
    k3 k4 k5 k6 k12 k24 k25) (by simp only [Expr.cost]; omega) ?_
  rintro σ6 r6 ⟨⟨pj, h25, hpj⟩, em6, hr6, fr6⟩
  subst r6
  have hmσ5 : ∀ y, y < e → σ5.mem y = σ.mem y := fun y hy => by
    rw [i3, h3 y (by omega), sf y (Or.inl (by omega)), hm2 y (by omega)]
  have hpj' : h2q3s2aFirst NJ (h2q3s2aPp σ.mem catJ LL j (z+(L-j))) pj := by
    refine h2q3s2aFirst_congr (fun i hi => ?_) hpj
    unfold h2q3s2aPp
    have hh := hpe i hi
    constructor
    · intro h k hk
      have := h k hk
      rw [hmσ5 _ (by omega), hmσ5 _ (by omega)] at this; exact this
    · intro h k hk
      rw [hmσ5 _ (by omega), hmσ5 _ (by omega)]; exact h k hk
  have fin : ∀ (σ7 : State) (r7 : Set ℤ), σ7.mem e = (if pj = NJ then -1 else (pj : ℤ)) →
      (∀ y, y ≠ e → σ7.mem y = σ6.mem y) → r7 = insert ((e : ℕ) : ℤ) (insert ((e+2+L : ℕ) : ℤ) r3) →
      (∀ y, σ7.loc y = σ6.loc y) →
      h2q3s2aHasPost lim L j catJ LL NJ z e q σ r σ7 r7 := by
    intro σ7 r7 m7 m7o hr7 l7
    have mo : ∀ y, y ≠ e → σ7.mem y = σ4.mem y := fun y hy => by rw [m7o y hy, em6, i3]
    refine ⟨⟨pj, hpj', m7⟩, ?_, fun t ht => ?_, ?_, fun y hy => ?_, ?_, fun y hy => ?_, fun y h15 h16 h17 h24 h25 h26 h31 h32 => ?_⟩
    · rw [mo _ (by omega), h3 _ (by omega), sf _ (Or.inl (by omega)), g2]; simp
    · rw [mo _ (by omega), h3 _ (by omega), (sq t ht).1, hm2 _ (by omega), hm2 _ (by omega)]
    · rw [mo _ (by omega), h2]
    · rw [mo _ (by omega), h3 _ (by omega), sf _ (by omega), hm2 _ (by omega)]
    · rw [hr7]; exact fun x hx => Set.mem_insert_of_mem _ (hrr hx)
    · rw [hr7]
      rcases Nat.lt_or_ge y 2 with hy2 | hy2
      · interval_cases y
        · simp
        · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (sr (Set.mem_insert _ _)))
      · by_cases hyL : y = L+2
        · subst hyL; rw [show e + (L+2) = e+2+L by omega]; exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
        · have := (sq (y-2) (by omega)).2
          rw [show e+2+(y-2) = e+y by omega] at this
          exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ this)
    · rw [l7, fr6 y h15 h16 h25 h26 h31 h32, ch5 y h17 h24 h25]
  have h25' : σ6.loc 25 = pj := h25
  have h6' : σ6.loc 6 = NJ := by rw [fr6 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact k6
  have h19' : σ6.loc 19 = e := by rw [fr6 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact k19
  have hc : ICR lim σ6 (insert ((e+2+L : ℕ) : ℤ) r3) (v 25 =' v 6) (pj = NJ) := by
    have := ICR.eq (IPR.var h25' : IPR lim σ6 (insert ((e+2+L : ℕ) : ℤ) r3) (v 25) ((pj : ℕ) : ℤ)) (IPR.var h6' : IPR lim σ6 (insert ((e+2+L : ℕ) : ℤ) r3) (v 6) ((NJ : ℕ) : ℤ))
    refine ⟨this.1, ?_, this.2.2⟩
    rw [this.2.1]; exact_mod_cast Iff.rfl
  have hs6 : e < lim.space := by omega
  refine IEnds.iteL hc (fun hh => ?_) (fun hh => ?_) (by simp [Expr.cost] <;> omega)
  · refine IEnds.storeL (b := e) (IPR.var h19') (z := -1) ?_ hs6 (by simp [Expr.cost] <;> omega)
      fun σ7 g1' g2' g3' => fin σ7 _ ?_ ?_ rfl ?_
    · have := IPR.sub (IPR.const (n := 0) (by omega) : IPR lim σ6 (insert ((e+2+L : ℕ) : ℤ) r3) (k 0) ((0:ℕ):ℤ))
        (IPR.const (n := 1) (by omega) : IPR lim σ6 (insert ((e+2+L : ℕ) : ℤ) r3) (k 1) ((1:ℕ):ℤ)) (by norm_num; omega)
      exact this.eq (by norm_num)
    · rw [g2', if_pos hh]
    · intro y hy; exact g3' y hy
    · intro y; rw [g1']
  · refine IEnds.storeL (b := e) (IPR.var h19') (z := (pj : ℤ)) (IPR.var h25') hs6
      (by simp [Expr.cost] <;> omega) fun σ7 g1' g2' g3' => fin σ7 _ ?_ ?_ rfl ?_
    · rw [g2', if_neg hh]
    · intro y hy; exact g3' y hy
    · intro y; rw [g1']


end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP2aSem` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P2a: the semantics of the entry of a word
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

open Classical

noncomputable section

theorem h2q3s2a_hw_bound {n : ℕ} (L : ℕ) (h : Hist n) (k : ℕ) :
    0 ≤ h2q3s2aHw L h k ∧ h2q3s2aHw L h k < 2^n := by
  unfold h2q3s2aHw h2Q3HistWords
  rw [List.getD_eq_getElem?_getD]
  rcases k with _ | k
  · simp only [List.getElem?_cons_zero, Option.getD_some]
    exact ⟨by positivity, by exact_mod_cast h2q3s2a_mask_lt _⟩
  · simp only [List.getElem?_cons_succ, List.getElem?_map]
    by_cases hk : k < (List.range (L+1)).length
    · rw [List.getElem?_eq_getElem hk]
      simp only [Option.map_some, Option.getD_some]
      exact ⟨by positivity, by exact_mod_cast h2q3s2a_mask_lt _⟩
    · rw [List.getElem?_eq_none (by omega)]
      simp only [Option.map_none, Option.getD_none]
      exact ⟨le_rfl, by positivity⟩

theorem h2q3s2a_code_surj : ∀ (n c : ℕ), c < 5^n → ∃ q : Word n, h2Q3WordCode q = c
  | 0, c, hc => ⟨Fin.elim0, by simp at hc; simp [h2Q3WordCode, hc]⟩
  | n+1, c, hc => by
    have hc' : c/5 < 5^n := by rw [pow_succ] at hc; omega
    obtain ⟨w, hw⟩ := h2q3s2a_code_surj n (c/5) hc'
    have hl : ∃ l : Ltr, h2QLetter l = c % 5 := by
      have : c % 5 < 5 := Nat.mod_lt _ (by norm_num)
      interval_cases hh : c % 5
      · exact ⟨none, rfl⟩
      · exact ⟨some (false, false), rfl⟩
      · exact ⟨some (true, false), rfl⟩
      · exact ⟨some (false, true), rfl⟩
      · exact ⟨some (true, true), rfl⟩
    obtain ⟨l, hl⟩ := hl
    refine ⟨Fin.cons l w, ?_⟩
    rw [h2Q3S_code_cons, hw, hl]; omega

theorem h2q3s2a_seg_words {mem : ℕ → ℤ} {e L : ℕ} {a b : ℤ} {f : Fin (L+1) → ℤ}
    (h0 : mem e = a) (h1 : mem (e+1) = b) (h2 : ∀ t : Fin (L+1), mem (e+2+t.val) = f t) :
    Seg mem e (a :: b :: List.ofFn f) := by
  intro i hi
  rcases i with _ | _ | i
  · simpa using h0
  · simpa using h1
  · simp only [List.length_cons, List.length_ofFn] at hi
    have := h2 ⟨i, by omega⟩
    simp only [List.getElem_cons_succ, List.getElem_ofFn]
    rw [← this]; congr 1; simp; omega

theorem h2q3s2a_histLevel_top {n : ℕ} (L : ℕ) (p : Hist n) : histLevel L p L = p.1 := by
  simp [histLevel]

theorem h2q3s2a_fp_iff {n : ℕ} (s t : Finset (Fin n)) :
    (∀ b, b < n → (h2Q3Mask s / 2^b) % 2 ≤ (h2Q3Mask t / 2^b) % 2) ↔ s ⊆ t :=
  (h2q3s2a_subset_iff s t).symm

/-- The catalog words at `catL`, `catJ`, readable and live. -/
def h2q3s2aCatD (U : UnitSpec) (A : UnitAct U) (catL catJ top : ℕ) (mem : ℕ → ℤ) (r : Set ℤ) : Prop :=
  (∀ i (hi : i < (U.catalog U.L).length), ∀ k, k < U.L+2 →
    mem (catL + i*(U.L+2) + k) = h2q3s2aHw U.L (U.catalog U.L)[i] k ∧
    ((catL + i*(U.L+2) + k : ℕ) : ℤ) ∈ r) ∧
  (∀ i (hi : i < (U.catalog A.j).length), ∀ k, k < U.L+2 →
    mem (catJ + i*(U.L+2) + k) = h2q3s2aHw U.L (U.catalog A.j)[i] k ∧
    ((catJ + i*(U.L+2) + k : ℕ) : ℤ) ∈ r) ∧
  catL + (U.L+2)*(U.catalog U.L).length ≤ top ∧ catJ + (U.L+2)*(U.catalog A.j).length ≤ top

theorem h2q3s2a_cell_lt {LL N i k c top : ℕ} (hi : i < N) (hk : k < LL) (h : c + LL*N ≤ top) :
    c + i*LL + k < top := by
  have : (i+1)*LL ≤ N*LL := Nat.mul_le_mul_right _ hi
  rw [Nat.succ_mul] at this
  rw [Nat.mul_comm LL N] at h
  omega

theorem h2q3s2aCatD_mono {U : UnitSpec} {A : UnitAct U} {catL catJ top : ℕ} {mem mem' : ℕ → ℤ}
    {r r' : Set ℤ} (h : h2q3s2aCatD U A catL catJ top mem r) (hm : ∀ y, y < top → mem' y = mem y)
    (hr : r ⊆ r') : h2q3s2aCatD U A catL catJ top mem' r' := by
  obtain ⟨hL, hJ, tL, tJ⟩ := h
  refine ⟨fun i hi k hk => ?_, fun i hi k hk => ?_, tL, tJ⟩
  · obtain ⟨a, b⟩ := hL i hi k hk
    exact ⟨by rw [hm _ (h2q3s2a_cell_lt hi hk tL), a], hr b⟩
  · obtain ⟨a, b⟩ := hJ i hi k hk
    exact ⟨by rw [hm _ (h2q3s2a_cell_lt hi hk tJ), a], hr b⟩

/-- The masks of the entries of catalog `L`. -/
def h2q3s2aMs (U : UnitSpec) (i : ℕ) : ℕ :=
  if h : i < (U.catalog U.L).length then h2Q3Mask ((U.catalog U.L)[i]).1 else 0

theorem h2q3s2a_fullPath_of_first (U : UnitSpec) (q : Word U.n) (idx : ℕ)
    (hF : h2q3s2aFirst (U.catalog U.L).length
      (h2q3s2aFp U.n (h2Q3Mask (privSet q)) (h2q3s2aMs U)) idx) :
    (idx = (U.catalog U.L).length → U.fullPath q = none) ∧
    (∀ h : idx < (U.catalog U.L).length, U.fullPath q = some (U.catalog U.L)[idx]) := by
  have hp : ∀ i (hi : i < (U.catalog U.L).length),
      h2q3s2aFp U.n (h2Q3Mask (privSet q)) (h2q3s2aMs U) i ↔ ((U.catalog U.L)[i]).1 ⊆ privSet q := by
    intro i hi
    unfold h2q3s2aFp h2q3s2aMs
    rw [dif_pos hi]
    exact h2q3s2a_fp_iff _ _
  unfold UnitSpec.fullPath findMaskHistory
  rcases hF with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · refine ⟨fun _ => ?_, fun h => absurd h (by omega)⟩
    rw [List.find?_eq_none]
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have := h2 i hi
    rw [hp i hi] at this
    simpa using this
  · refine ⟨fun h => absurd h (by omega), fun h => ?_⟩
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨by simpa using (hp idx h).1 h2, idx, h, rfl, fun j hj => ?_⟩
    have := h3 j hj
    rw [hp j (by omega)] at this
    simpa using this

theorem h2q3s2a_pre_len (U : UnitSpec) (t : ℕ) (ht : t ≤ U.L) :
    ∀ p ∈ U.catalog t, p.2.length = t := fun p hp =>
  ((U.catalog_spec t ((U.hmono ht).trans U.hsize)).2 p hp).2.1

theorem h2q3s2a_prefix_of_first (U : UnitSpec) (A : UnitAct U) (q : Word U.n) (idx : ℕ)
    (hidx : idx < (U.catalog U.L).length) (hfp : U.fullPath q = some (U.catalog U.L)[idx])
    (mem : ℕ → ℤ) (catJ z pj : ℕ)
    (hJ : ∀ i (hi : i < (U.catalog A.j).length), ∀ k, k < U.L+2 →
      mem (catJ + i*(U.L+2) + k) = h2q3s2aHw U.L (U.catalog A.j)[i] k)
    (hz : ∀ k, k ≤ U.L → mem (z + k) = h2q3s2aHw U.L (U.catalog U.L)[idx] k)
    (hF : h2q3s2aFirst (U.catalog A.j).length
      (h2q3s2aPp mem catJ (U.L+2) A.j (z + (U.L - A.j))) pj) :
    (match A.prefixIdx q with | none => (-1 : ℤ) | some p => (p.val : ℤ)) =
      (if pj = (U.catalog A.j).length then -1 else (pj : ℤ)) := by
  have hmemL : (U.catalog U.L)[idx] ∈ U.catalog U.L := List.getElem_mem hidx
  have hlenL := h2q3s2a_pre_len U U.L le_rfl _ hmemL
  have hT : ∀ i (hi : i < (U.catalog A.j).length),
      h2q3s2aPp mem catJ (U.L+2) A.j (z + (U.L - A.j)) i ↔
        histTrunc U.L A.j (U.catalog U.L)[idx] = (U.catalog A.j)[i] := by
    intro i hi
    rw [h2q3s2a_trunc_iff U.L A.j A.hj _ _ hlenL
      (h2q3s2a_pre_len U A.j A.hj _ (List.getElem_mem hi))]
    unfold h2q3s2aPp
    constructor
    · intro h k hk
      have := h k (by omega)
      rw [hJ i hi k (by have := A.hj; omega), show z + (U.L - A.j) + k = z + (U.L - A.j + k) by ring,
        hz _ (by have := A.hj; omega)] at this
      exact this
    · intro h k hk
      rw [hJ i hi k (by have := A.hj; omega), show z + (U.L - A.j) + k = z + (U.L - A.j + k) by ring,
        hz _ (by have := A.hj; omega)]
      exact h k (by omega)
  have hpi : A.prefixIdx q = (U.catalog A.j).finIdxOf? (histTrunc U.L A.j (U.catalog U.L)[idx]) := by
    unfold UnitAct.prefixIdx; rw [hfp, Option.bind_some]
  rw [hpi]
  rcases hF with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · have : (U.catalog A.j).finIdxOf? (histTrunc U.L A.j (U.catalog U.L)[idx]) = none := by
      rw [List.finIdxOf?_eq_none_iff]
      intro hmem
      obtain ⟨i, hi, he⟩ := List.getElem_of_mem hmem
      exact h2 i hi ((hT i hi).2 he.symm)
    rw [this, if_pos h1]
  · have : (U.catalog A.j).finIdxOf? (histTrunc U.L A.j (U.catalog U.L)[idx]) = some ⟨pj, h1⟩ := by
      rw [List.finIdxOf?_eq_some_iff]
      refine ⟨((hT pj h1).1 h2).symm, fun i hi he => ?_⟩
      exact h3 i.val hi ((hT i.val i.isLt).2 he.symm)
    rw [this, if_neg (by omega)]

theorem h2q3s2a_entry_some (U : UnitSpec) (A : UnitAct U) (q : Word U.n) (idx : ℕ)
    (hidx : idx < (U.catalog U.L).length) (hfp : U.fullPath q = some (U.catalog U.L)[idx])
    (m0 mem : ℕ → ℤ) (catJ z pj e : ℕ)
    (hJ : ∀ i (hi : i < (U.catalog A.j).length), ∀ k, k < U.L+2 →
      m0 (catJ + i*(U.L+2) + k) = h2q3s2aHw U.L (U.catalog A.j)[i] k)
    (hz : ∀ k, k ≤ U.L → m0 (z + k) = h2q3s2aHw U.L (U.catalog U.L)[idx] k)
    (hF : h2q3s2aFirst (U.catalog A.j).length
      (h2q3s2aPp m0 catJ (U.L+2) A.j (z + (U.L - A.j))) pj)
    (hq : (h2Q3Mask (privSet q) : ℤ) = Q)
    (e0 : mem e = (if pj = (U.catalog A.j).length then -1 else (pj : ℤ)))
    (e1 : mem (e+1) = 1)
    (e2 : ∀ t, t < U.L → mem (e+2+t) = m0 (z+(U.L-t-1)) - m0 (z+(U.L-t)))
    (e3 : mem (e+2+U.L) = Q - m0 z) :
    Seg mem e (h2Q3SWiWords U A q) := by
  have hmem : (U.catalog U.L)[idx] ∈ U.catalog U.L := List.getElem_mem hidx
  obtain ⟨hmemC, hsub⟩ := U.fullPath_spec hfp
  have hlev : ∀ ℓ, ℓ ≤ U.L → m0 (z + (U.L - ℓ)) = (h2Q3Mask (histLevel U.L (U.catalog U.L)[idx] ℓ) : ℤ) :=
    fun ℓ hℓ => by rw [hz _ (by omega), h2q3s2a_hw_level _ _ _ hℓ]
  unfold h2Q3SWiWords
  refine h2q3s2a_seg_words ?_ ?_ ?_
  · exact e0.trans (h2q3s2a_prefix_of_first U A q idx hidx hfp m0 catJ z pj hJ hz hF).symm
  · rw [e1, hfp]; simp
  · intro t
    rcases Nat.lt_or_ge t.val U.L with ht | ht
    · rw [e2 t ht, show U.L - t.val - 1 = U.L - (t.val+1) by omega, hlev (t.val+1) (by omega),
        hlev t.val (by omega), U.shell_eq hfp, if_pos ht]
      have hm := h2q3s2a_mask_sdiff (U.histLevel_mono U.hsize hmemC (Nat.le_succ t.val) (by omega) :
        histLevel U.L (U.catalog U.L)[idx] t.val ⊆ histLevel U.L (U.catalog U.L)[idx] (t.val+1))
      rw [← hm]; push_cast; ring
    · have htL : t.val = U.L := by omega
      rw [htL, e3, ← hq]
      have h0 := hlev U.L le_rfl
      rw [Nat.sub_self, add_zero, h2q3s2a_histLevel_top] at h0
      have : (⟨U.L, by omega⟩ : Fin (U.L+1)) = t := by ext; simp [htL]
      rw [← this, U.shell_eq hfp, if_neg (by simp), h2q3s2a_histLevel_top, h0]
      have hm := h2q3s2a_mask_sdiff (show (U.catalog U.L)[idx].1 ⊆ privSet q from hsub)
      rw [← hm]; push_cast; ring

theorem h2q3s2a_entry_none (U : UnitSpec) (A : UnitAct U) (q : Word U.n)
    (hfp : U.fullPath q = none) (mem : ℕ → ℤ) (e : ℕ)
    (e0 : mem e = -1) (e1 : mem (e+1) = 0) (e2 : ∀ t, t < U.L+1 → mem (e+2+t) = 0) :
    Seg mem e (h2Q3SWiWords U A q) := by
  unfold h2Q3SWiWords
  refine h2q3s2a_seg_words ?_ ?_ ?_
  · rw [e0]; unfold UnitAct.prefixIdx; rw [hfp]; rfl
  · rw [e1, hfp]; simp
  · intro t
    rw [e2 t.val t.isLt]
    unfold UnitSpec.shell; rw [hfp]
    simp [h2q3s2a_mask_empty]

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP2aEntry` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P2a: the entry of one word
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate H2q3s5

open Classical

noncomputable section

/-- The clock of one entry. -/
def h2q3s2aTE (n L NL NJ : ℕ) : ℕ := NL*(60*n+68) + NJ*(30*L+88) + 72*L + 250

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3s2aEntry_iends (U : UnitSpec) (A : UnitAct U) {σ : State} {r : Set ℤ}
    {catL catJ top e c : ℕ} (q : Word U.n) (hq : h2Q3WordCode q = c)
    (hS : Std lim) (hw : (((2^(U.n+1) : ℕ)) : ℤ) ≤ lim.word)
    (hn : (U.n : ℤ) ≤ lim.word)
    (hD : h2q3s2aCatD U A catL catJ top σ.mem r) (htop : top ≤ e)
    (hsp : e + U.L + 3 ≤ lim.space)
    (hQe : σ.mem e = ((h2q3s2aQ U.n c : ℕ) : ℤ)) (hQl : (e : ℤ) ∈ r)
    (a2 : σ.loc 2 = U.n) (a3 : σ.loc 3 = U.L) (a4 : σ.loc 4 = A.j)
    (a5 : σ.loc 5 = catJ) (a6 : σ.loc 6 = (U.catalog A.j).length)
    (a7 : σ.loc 7 = catL) (a8 : σ.loc 8 = (U.catalog U.L).length)
    (a10 : σ.loc 10 = ((2^U.n : ℕ) : ℤ)) (a11 : σ.loc 11 = ((U.L + 3 : ℕ) : ℤ))
    (a12 : σ.loc 12 = ((U.L + 2 : ℕ) : ℤ)) (a19 : σ.loc 19 = e) :
    IEnds lim P d h2q3s2aRound2 σ r (h2q3s2aTE U.n U.L (U.catalog U.L).length (U.catalog A.j).length)
      fun σ' r' =>
        Seg σ'.mem e (h2Q3SWiWords U A q) ∧ (∀ y, y < U.L+3 → ((e+y : ℕ) : ℤ) ∈ r') ∧
        (∀ y, (y < e ∨ e+U.L+3 ≤ y) → σ'.mem y = σ.mem y) ∧ r ⊆ r' ∧
        σ'.loc 19 = ((e + (U.L+3) : ℕ) : ℤ) ∧
        (∀ y, y ≠ 14 → y ≠ 15 → y ≠ 16 → y ≠ 17 → y ≠ 18 → y ≠ 19 → y ≠ 22 → y ≠ 23 → y ≠ 24 →
          y ≠ 25 → y ≠ 26 → y ≠ 27 → y ≠ 28 → y ≠ 29 → y ≠ 30 → y ≠ 31 → y ≠ 32 →
          σ'.loc y = σ.loc y) := by
  have h100 := hS.const_le
  have cwS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (Nat.cast_le.mpr hx) hS.space_le
  have hQcode : h2q3s2aQ U.n c = h2Q3Mask (privSet q) := by rw [← hq]; exact h2q3s2a_Q_code q
  have hQlt : h2q3s2aQ U.n c < 2^U.n := h2q3s2a_Q_lt _ _
  obtain ⟨hDL, hDJ, tL, tJ⟩ := id hD
  have hcL : ∀ i, i < (U.catalog U.L).length → ∀ k, k < U.L+2 → catL + i*(U.L+2) + k < e :=
    fun i hi k hk => lt_of_lt_of_le (h2q3s2a_cell_lt hi hk tL) htop
  have hcJ : ∀ i, i < (U.catalog A.j).length → ∀ k, k < U.L+2 → catJ + i*(U.L+2) + k < e :=
    fun i hi k hk => lt_of_lt_of_le (h2q3s2a_cell_lt hi hk tJ) htop
  have hNLs : (U.catalog U.L).length ≤ e := by
    have : (U.catalog U.L).length ≤ (U.L+2)*(U.catalog U.L).length := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hNJs : (U.catalog A.j).length ≤ e := by
    have : (U.catalog A.j).length ≤ (U.L+2)*(U.catalog A.j).length := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hjL := A.hj
  unfold h2q3s2aRound2
  refine IEnds.setI (IPR.load (IPR.var a19) (by omega) hQe hQl) (by simp [Expr.cost, h2q3s2aTE])
    fun σ1 b22 o1 m1 => ?_
  have c8 : σ1.loc 8 = ((U.catalog U.L).length : ℕ) := by rw [o1 8 (by decide)]; exact a8
  refine IEnds.setI (IPR.var c8) (by simp [Expr.cost, h2q3s2aTE]) fun σ2 b23 o2 m2 => ?_
  have g : ∀ y, y ≠ 22 → y ≠ 23 → σ2.loc y = σ.loc y := fun y h1 h2 => by rw [o2 y h2, o1 y h1]
  have gm : σ2.mem = σ.mem := by rw [m2, m1]
  have d22 : σ2.loc 22 = ((h2q3s2aQ U.n c : ℕ) : ℤ) := by rw [o2 22 (by decide)]; exact b22
  refine IEnds.thenI ((U.catalog U.L).length*(60*U.n+68)+6)
    (h2q3s2aFind_loop (σ := σ2) (r := r) (n := U.n) (catL := catL) (N := (U.catalog U.L).length)
      (LL := U.L+2) (Q := h2q3s2aQ U.n c) (ms := h2q3s2aMs U) hS hw hn hQlt
      (cwS _ (by omega)) (fun i hi => by have := hcL i hi 0 (by omega); omega)
      (fun i hi => by unfold h2q3s2aMs; rw [dif_pos hi]; exact_mod_cast h2q3s2a_mask_lt _)
      (fun i hi => by
        obtain ⟨h1, -⟩ := hDL i hi 0 (by omega)
        rw [gm]; unfold h2q3s2aMs; rw [dif_pos hi]
        simpa [h2q3s2a_hw_zero] using h1)
      (fun i hi => by simpa using (hDL i hi 0 (by omega)).2)
      (by rw [g 2 (by decide) (by decide)]; exact a2) (by rw [g 7 (by decide) (by decide)]; exact a7)
      (by rw [g 8 (by decide) (by decide)]; exact a8) (by rw [g 10 (by decide) (by decide)]; exact a10) (by rw [g 12 (by decide) (by decide)]; exact a12)
      d22 b23)
    (by simp [Expr.cost, h2q3s2aTE]; omega) ?_
  rintro σ3 r3 ⟨⟨idx, a23', hF⟩, ef, em, hr3⟩
  subst r3
  have hm3 : σ3.mem = σ.mem := by rw [em, gm]
  have g3 : ∀ y, y ≠ 14 → y ≠ 18 → y ≠ 22 → y ≠ 23 → y ≠ 24 → y ≠ 27 → y ≠ 28 → y ≠ 29 → y ≠ 30 →
      σ3.loc y = σ.loc y := fun y h1 h2 h3 h4 h5 h6 h7 h8 h9 => by
    rw [ef y h1 h2 h4 h5 h6 h7 h8 h9, g y h3 h4]
  have b3 : σ3.loc 3 = U.L := by rw [g3 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact a3
  have b4 : σ3.loc 4 = A.j := by rw [g3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact a4
  have b5 : σ3.loc 5 = catJ := by rw [g3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact a5
  have b6 : σ3.loc 6 = (U.catalog A.j).length := by rw [g3 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact a6
  have b7 : σ3.loc 7 = catL := by rw [g3 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact a7
  have b8 : σ3.loc 8 = (U.catalog U.L).length := by rw [g3 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact a8
  have b11 : σ3.loc 11 = ((U.L+3 : ℕ) : ℤ) := by rw [g3 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact a11
  have b12 : σ3.loc 12 = ((U.L+2 : ℕ) : ℤ) := by rw [g3 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact a12
  have b19 : σ3.loc 19 = e := by rw [g3 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact a19
  have b22 : σ3.loc 22 = ((h2q3s2aQ U.n c : ℕ) : ℤ) := by rw [ef 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact d22
  rw [hQcode] at hF
  obtain ⟨hFn, hFs⟩ := h2q3s2a_fullPath_of_first U q idx hF
  have hpr : IPR lim σ3 r (v 23) ((idx : ℕ) : ℤ) := IPR.var a23'
  have hc : ICR lim σ3 r (v 23 =' v 8) (idx = (U.catalog U.L).length) := by
    have := ICR.eq hpr (IPR.var b8 : IPR lim σ3 r (v 8) (((U.catalog U.L).length : ℕ) : ℤ))
    refine ⟨this.1, ?_, this.2.2⟩
    rw [this.2.1]; exact_mod_cast Iff.rfl
  have hwn : ((2^U.n : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)) hw
  refine IEnds.iteI (Q₁ := fun σ' r' =>
      Seg σ'.mem e (h2Q3SWiWords U A q) ∧ (∀ y, y < U.L+3 → ((e+y : ℕ) : ℤ) ∈ r') ∧
      (∀ y, (y < e ∨ e+U.L+3 ≤ y) → σ'.mem y = σ.mem y) ∧ r ⊆ r' ∧ σ'.loc 19 = e ∧
      (∀ y, y ≠ 14 → y ≠ 15 → y ≠ 16 → y ≠ 17 → y ≠ 18 → y ≠ 22 → y ≠ 23 → y ≠ 24 →
          y ≠ 25 → y ≠ 26 → y ≠ 27 → y ≠ 28 → y ≠ 29 → y ≠ 30 → y ≠ 31 → y ≠ 32 →
          σ'.loc y = σ.loc y))
    ((U.catalog A.j).length*(30*U.L+88) + 48*U.L + 100) hc (fun hh => ?_) (fun hh => ?_)
    (by simp [Expr.cost, h2q3s2aTE]; omega) ?_
  · have hfp := hFn hh
    have hsp' : e + 2 + U.L < lim.space := by omega
    refine (h2q3s2aNoPath_iends (σ := σ3) (r := r) (L := U.L) (e := e) hS hsp' b3 b19).mono (by omega) ?_
    rintro σ' r' ⟨n0, n1, n2, n3, n4, n5, n6⟩
    refine ⟨h2q3s2a_entry_none U A q hfp σ'.mem e n0 n1 n2, n5, fun y hy => ?_, n4, ?_, fun y h14 h15 h16 h17 h18 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 => ?_⟩
    · rw [n3 y (by omega), hm3]
    · rw [n6 19 (by decide), b19]
    · rw [n6 y h17, g3 y h14 h18 h22 h23 h24 h27 h28 h29 h30]
  · have hlt : idx < (U.catalog U.L).length := by
      rcases hF with ⟨h1, -⟩ | ⟨h1, -, -⟩ <;> omega
    have hfp := hFs hlt
    have hwb : ∀ (h : Hist U.n) k, 0 ≤ h2q3s2aHw U.L h k ∧ h2q3s2aHw U.L h k ≤ lim.word := fun h k => by
      have := h2q3s2a_hw_bound (n := U.n) U.L h k
      exact ⟨this.1, le_trans (by exact_mod_cast this.2.le) hwn⟩
    have hz0 : ∀ k, k ≤ U.L → σ3.mem (catL + idx*(U.L+2) + k) = h2q3s2aHw U.L (U.catalog U.L)[idx] k :=
      fun k hk => by rw [hm3]; exact (hDL idx hlt k (by omega)).1
    have hzb := hcL idx hlt U.L (by omega)
    refine (h2q3s2aHas_iends (σ := σ3) (r := r) (L := U.L) (j := A.j) (catJ := catJ) (catL := catL)
      (LL := U.L+2) (NJ := (U.catalog A.j).length) (idx := idx) (z := catL + idx*(U.L+2)) (e := e)
      (q := h2q3s2aQ U.n c) hS hjL (cwS _ (by omega)) rfl (by omega) (by omega)
      (fun i hi => by have := hcJ i hi A.j (by omega); omega) (fun i hi => hcJ i hi A.j (by omega))
      (fun k hk => by rw [hz0 k hk]; exact hwb _ _) (le_trans (by exact_mod_cast hQlt.le) hwn)
      (fun k hk => by have := (hDL idx hlt k (by omega)).2; simpa [add_assoc] using this)
      (fun i hi k hk => (hDJ i hi k (by omega)).2) (by omega) (by omega) b3 b4 b5 b6 b7 b12 b19 b22 a23')
      |>.mono (by omega) ?_
    rintro σ' r' ⟨⟨pj, hpF, e0⟩, e1, e2, e3, e4, e5, e6, e7⟩
    refine ⟨?_, e6, fun y hy => by rw [e4 y (by omega), hm3], e5, by rw [e7 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), b19], fun y h14 h15 h16 h17 h18 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 => ?_⟩
    · refine h2q3s2a_entry_some U A q idx hlt hfp σ3.mem σ'.mem catJ (catL + idx*(U.L+2)) pj e
        (fun i hi k hk => by rw [hm3]; exact (hDJ i hi k hk).1) hz0 hpF
        (by rw [hQcode]) e0 e1 e2 e3
    · rw [e7 y h15 h16 h17 h24 h25 h26 h31 h32, g3 y h14 h18 h22 h23 h24 h27 h28 h29 h30]
  · rintro σ' r' ⟨q1, q2, q3, q4, q5, q6⟩
    have b11' : σ'.loc 11 = ((U.L+3 : ℕ) : ℤ) := by
      rw [q6 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact a11
    refine IEnds.setL (IPR.addN (IPR.var q5) (IPR.var b11') (cwS (e + (U.L+3)) (by omega))) (by simp [Expr.cost, h2q3s2aTE]; omega)
      fun σ'' b o m => ⟨by rw [m]; exact q1, q2, fun y hy => by rw [m]; exact q3 y hy, q4, b, fun y h14 h15 h16 h17 h18 h19 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 => ?_⟩
    rw [o y h19, q6 y h14 h15 h16 h17 h18 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP2aLoop` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P2a: pass 2 (the entries)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate H2q3s5

open Classical

noncomputable section

theorem h2q3s2a_letter_inj (a b : Ltr) (h : h2QLetter a = h2QLetter b) : a = b := by
  rcases a with _ | ⟨_ | _, _ | _⟩ <;> rcases b with _ | ⟨_ | _, _ | _⟩ <;> simp [h2QLetter] at h ⊢

theorem h2q3s2a_code_inj : ∀ {n : ℕ} (a b : Word n), h2Q3WordCode a = h2Q3WordCode b → a = b
  | 0, a, b, _ => funext fun i => Fin.elim0 i
  | n+1, a, b, h => by
    rw [← Fin.cons_self_tail a, ← Fin.cons_self_tail b, h2Q3S_code_cons, h2Q3S_code_cons] at h
    have h1 := h2q3s2a_letter_le (a 0)
    have h2 := h2q3s2a_letter_le (b 0)
    have e1 : h2QLetter (a 0) = h2QLetter (b 0) := by omega
    have e2 : h2Q3WordCode (Fin.tail a) = h2Q3WordCode (Fin.tail b) := by omega
    rw [← Fin.cons_self_tail a, ← Fin.cons_self_tail b, h2q3s2a_letter_inj _ _ e1,
      h2q3s2a_code_inj _ _ e2]

theorem h2q3s2a_words_len (U : UnitSpec) (A : UnitAct U) (q : Word U.n) :
    (h2Q3SWiWords U A q).length = U.L + 3 := by
  simp [h2Q3SWiWords]

theorem h2q3s2a_span {r : Set ℤ} {e L : ℕ} (h : ∀ y, y < L+3 → ((e+y : ℕ) : ℤ) ∈ r) :
    oracleLightDenseSpan r (e : ℤ) ((L+3 : ℕ) : ℤ) := by
  intro i h0 h1
  have := h i.toNat (by omega)
  rw [show ((e + i.toNat : ℕ) : ℤ) = (e : ℤ) + i by omega] at this
  exact this

theorem h2q3s2a_span_back {r : Set ℤ} {e L : ℕ}
    (h : oracleLightDenseSpan r (e : ℤ) ((L+3 : ℕ) : ℤ)) : ∀ y, y < L+3 → ((e+y : ℕ) : ℤ) ∈ r := by
  intro y hy
  have := h (y : ℤ) (by omega) (by omega)
  simpa using this

theorem h2q3s2a_seg_frame {mem mem' : ℕ → ℤ} {a : ℕ} {l : List ℤ} (h : Seg mem a l)
    (hm : ∀ i, i < l.length → mem' (a+i) = mem (a+i)) : Seg mem' a l := by
  intro i hi
  rw [hm i hi]; exact h i hi

/-- The invariant of pass 2 before entry `c`. -/
def h2q3s2aP2I (U : UnitSpec) (A : UnitAct U) (wi : ℕ) (σ1 : State) (r1 : Set ℤ) (c : ℕ)
    (σ : State) (r : Set ℤ) : Prop :=
  σ.loc 19 = ((wi + c*(U.L+3) : ℕ) : ℤ) ∧ σ.loc 9 = ((5^U.n : ℕ) : ℤ) ∧
  (∀ y, y ≠ 13 → y ≠ 14 → y ≠ 15 → y ≠ 16 → y ≠ 17 → y ≠ 18 → y ≠ 19 → y ≠ 22 → y ≠ 23 →
    y ≠ 24 → y ≠ 25 → y ≠ 26 → y ≠ 27 → y ≠ 28 → y ≠ 29 → y ≠ 30 → y ≠ 31 → y ≠ 32 →
    σ.loc y = σ1.loc y) ∧
  (∀ q : Word U.n, h2Q3WordCode q < c →
    Seg σ.mem (wi + h2Q3WordCode q*(U.L+3)) (h2Q3SWiWords U A q) ∧
    ∀ y, y < U.L+3 → ((wi + h2Q3WordCode q*(U.L+3) + y : ℕ) : ℤ) ∈ r) ∧
  (∀ c', c ≤ c' → c' < 5^U.n → σ.mem (wi + c'*(U.L+3)) = ((h2q3s2aQ U.n c' : ℕ) : ℤ) ∧
    ((wi + c'*(U.L+3) : ℕ) : ℤ) ∈ r) ∧
  (∀ z, (z < wi ∨ wi + 5^U.n*(U.L+3) ≤ z) → σ.mem z = σ1.mem z) ∧ r1 ⊆ r

theorem h2q3s2aP2I_upd {U : UnitSpec} {A : UnitAct U} {wi c : ℕ} {σ1 σ : State} {r1 r : Set ℤ}
    (h : h2q3s2aP2I U A wi σ1 r1 c σ r) (z : ℤ) :
    h2q3s2aP2I U A wi σ1 r1 c { σ with loc := Function.update σ.loc 13 z } r := by
  obtain ⟨a19, a9, af, aw, aq, ao, ar⟩ := h
  refine ⟨?_, ?_, fun y h13 => ?_, aw, aq, ao, ar⟩
  · simp only [Function.update_apply]; rw [if_neg (by decide)]; exact a19
  · simp only [Function.update_apply]; rw [if_neg (by decide)]; exact a9
  · simp only [Function.update_apply]; rw [if_neg h13]; exact af y h13

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3s2aP2_round (U : UnitSpec) (A : UnitAct U) {σ1 σ : State} {r1 r : Set ℤ}
    {catL catJ top wi c : ℕ}
    (hS : Std lim) (hw : (((2^(U.n+1) : ℕ)) : ℤ) ≤ lim.word) (hn : (U.n : ℤ) ≤ lim.word)
    (hD1 : h2q3s2aCatD U A catL catJ top σ1.mem r1) (htop : top ≤ wi)
    (hsp : wi + 5^U.n*(U.L+3) ≤ lim.space) (hc : c < 5^U.n)
    (b2 : σ1.loc 2 = U.n) (b3 : σ1.loc 3 = U.L) (b4 : σ1.loc 4 = A.j)
    (b5 : σ1.loc 5 = catJ) (b6 : σ1.loc 6 = (U.catalog A.j).length)
    (b7 : σ1.loc 7 = catL) (b8 : σ1.loc 8 = (U.catalog U.L).length)
    (b10 : σ1.loc 10 = ((2^U.n : ℕ) : ℤ)) (b11 : σ1.loc 11 = ((U.L + 3 : ℕ) : ℤ))
    (b12 : σ1.loc 12 = ((U.L + 2 : ℕ) : ℤ))
    (hI : h2q3s2aP2I U A wi σ1 r1 c σ r) :
    IEnds lim P d h2q3s2aRound2 σ r
      (h2q3s2aTE U.n U.L (U.catalog U.L).length (U.catalog A.j).length) fun σ' r' =>
      σ'.loc 13 = σ.loc 13 ∧ h2q3s2aP2I U A wi σ1 r1 (c+1) σ' r' := by
  have hI0 := hI
  obtain ⟨i19, i9, ifr, iw, iq, io, ir⟩ := hI
  obtain ⟨q, hq⟩ := h2q3s2a_code_surj U.n c hc
  have hcl : c*(U.L+3) + (U.L+3) ≤ 5^U.n*(U.L+3) := by
    have := Nat.mul_le_mul_right (U.L+3) (show c+1 ≤ 5^U.n from hc)
    rw [Nat.succ_mul] at this; exact this
  have hmt : ∀ y, y < top → σ.mem y = σ1.mem y := fun y hy => io y (Or.inl (by omega))
  have hD : h2q3s2aCatD U A catL catJ top σ.mem r :=
    h2q3s2aCatD_mono hD1 hmt ir
  have hrg : ∀ y, y ≠ 13 → y ≠ 14 → y ≠ 15 → y ≠ 16 → y ≠ 17 → y ≠ 18 → y ≠ 19 → y ≠ 22 → y ≠ 23 →
      y ≠ 24 → y ≠ 25 → y ≠ 26 → y ≠ 27 → y ≠ 28 → y ≠ 29 → y ≠ 30 → y ≠ 31 → y ≠ 32 →
      σ.loc y = σ1.loc y := ifr
  have a2 : σ.loc 2 = U.n := by rw [hrg 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact b2
  have a3 : σ.loc 3 = U.L := by rw [hrg 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact b3
  have a4 : σ.loc 4 = A.j := by rw [hrg 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact b4
  have a5 : σ.loc 5 = catJ := by rw [hrg 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact b5
  have a6 : σ.loc 6 = (U.catalog A.j).length := by rw [hrg 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact b6
  have a7 : σ.loc 7 = catL := by rw [hrg 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact b7
  have a8 : σ.loc 8 = (U.catalog U.L).length := by rw [hrg 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact b8
  have a10 : σ.loc 10 = ((2^U.n : ℕ) : ℤ) := by rw [hrg 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact b10
  have a11 : σ.loc 11 = ((U.L + 3 : ℕ) : ℤ) := by rw [hrg 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact b11
  have a12 : σ.loc 12 = ((U.L + 2 : ℕ) : ℤ) := by rw [hrg 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact b12
  obtain ⟨hQe, hQl⟩ := iq c le_rfl hc
  refine (h2q3s2aEntry_iends U A (σ := σ) (r := r) (catL := catL) (catJ := catJ) (top := top)
    (e := wi + c*(U.L+3)) (c := c) q hq hS hw hn hD (by omega) (by omega) hQe hQl a2 a3 a4 a5 a6 a7 a8
    a10 a11 a12 i19).mono le_rfl ?_
  rintro σ' r' ⟨hseg, hlive, hout, hr, h19', hf⟩
  have hf' := hf
  have hl : ∀ cc : ℕ, cc < c → ∀ i, i < U.L+3 → wi + cc*(U.L+3) + i < wi + c*(U.L+3) := by
    intro cc hcc i hi
    have := Nat.mul_le_mul_right (U.L+3) (show cc+1 ≤ c from hcc)
    rw [Nat.succ_mul] at this; omega
  refine ⟨hf 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ?_, ?_, ?_, fun q' hq' => ?_, fun c' hc1 hc2 => ?_, fun z hz => ?_, ir.trans hr⟩
  · rw [h19']; congr 1; ring
  · rw [hf 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact i9
  · intro y y13 y14 y15 y16 y17 y18 y19 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 y32
    rw [hf' y y14 y15 y16 y17 y18 y19 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 y32]
    exact ifr y y13 y14 y15 y16 y17 y18 y19 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 y32
  · by_cases hcq : h2Q3WordCode q' = c
    · have : q' = q := h2q3s2a_code_inj _ _ (hcq.trans hq.symm)
      subst this
      rw [hcq]
      exact ⟨hseg, fun y hy => by simpa [add_assoc] using hlive y hy⟩
    · obtain ⟨s1, s2⟩ := iw q' (by omega)
      refine ⟨h2q3s2a_seg_frame s1 (fun i hi => ?_), fun y hy => hr (s2 y hy)⟩
      rw [h2q3s2a_words_len] at hi
      exact hout _ (Or.inl (hl _ (by omega) i hi))
  · rcases Nat.lt_or_ge c c' with h | h
    · obtain ⟨m1, m2⟩ := iq c' (by omega) hc2
      have hge : c*(U.L+3) + (U.L+3) ≤ c'*(U.L+3) := by
        have := Nat.mul_le_mul_right (U.L+3) (show c+1 ≤ c' from h)
        rw [Nat.succ_mul] at this; exact this
      exact ⟨by rw [hout _ (Or.inr (by omega))]; exact m1, hr m2⟩
    · omega
  · have hz' : z < wi + c*(U.L+3) ∨ wi + c*(U.L+3) + (U.L+3) ≤ z := by
      rcases hz with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    rw [hout z (by rcases hz' with h | h <;> [exact Or.inl h; exact Or.inr (by omega)])]
    exact io z hz

end

theorem h2q3s2aP2_loop (U : UnitSpec) (A : UnitAct U) {σ1 σ : State} {r1 r : Set ℤ}
    {catL catJ top wi : ℕ}
    (hS : Std lim) (hw : (((2^(U.n+1) : ℕ)) : ℤ) ≤ lim.word) (hn : (U.n : ℤ) ≤ lim.word)
    (hD1 : h2q3s2aCatD U A catL catJ top σ1.mem r1) (htop : top ≤ wi)
    (hsp : wi + 5^U.n*(U.L+3) ≤ lim.space)
    (b2 : σ1.loc 2 = U.n) (b3 : σ1.loc 3 = U.L) (b4 : σ1.loc 4 = A.j)
    (b5 : σ1.loc 5 = catJ) (b6 : σ1.loc 6 = (U.catalog A.j).length)
    (b7 : σ1.loc 7 = catL) (b8 : σ1.loc 8 = (U.catalog U.L).length)
    (b10 : σ1.loc 10 = ((2^U.n : ℕ) : ℤ)) (b11 : σ1.loc 11 = ((U.L + 3 : ℕ) : ℤ))
    (b12 : σ1.loc 12 = ((U.L + 2 : ℕ) : ℤ))
    (hI : h2q3s2aP2I U A wi σ1 r1 0 σ r) :
    IEnds lim P d (Stmt.for 13 (v 9) h2q3s2aRound2) σ r
      (5^U.n*(h2q3s2aTE U.n U.L (U.catalog U.L).length (U.catalog A.j).length + 8) + 6)
      fun σ' r' => h2q3s2aP2I U A wi σ1 r1 (5^U.n) σ' r' := by
  have hW : 5^U.n ≤ lim.space := by
    have : 5^U.n ≤ 5^U.n*(U.L+3) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  refine IEnds.for (i := 13) (hi := v 9) (fun c σ' r' => h2q3s2aP2I U A wi σ1 r1 c σ' r')
    (5^U.n) (h2q3s2aTE U.n U.L (U.catalog U.L).length (U.catalog A.j).length)
    (h2q3s2aP2I_upd hI 0) ?_ ?_ ?_ (le_trans (Nat.cast_le.mpr hW) hS.space_le)
    (le_of_eq (by simp [Expr.cost]; ring))
  · rintro c σ' r' hc h13 hI'
    exact (h2q3s2aP2_round U A hS hw hn hD1 htop hsp hc b2 b3 b4 b5 b6 b7 b8 b10 b11 b12 hI').mono le_rfl
      fun σ'' _ ⟨e13, h⟩ => ⟨by rw [e13]; exact h13, h2q3s2aP2I_upd h _⟩
  · rintro σ' r' - h; exact h
  · rintro c σ' r' - - hI'
    exact ⟨trivial, by simpa [Expr.val] using hI'.2.1, reads_reg rfl⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersIncKWord` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `incid`, I1 `iroute`: the word loop of the main procedure (model and invariant)

Per word: its code `c`, the mark cell `ws+c`, the route test; emit `[p, c]` at `out+2k` if routed
and unmarked, else the two stores are redirected to the mark cell; then the mark is set.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

open Classical in
/-- The first occurrences of the routed words, after `t` words. -/
def nikAcc {n : ℕ} (S : List (Word n)) (Rk : Word n → Prop) : ℕ → List (Word n)
  | 0 => []
  | t+1 => match S[t]? with
    | none => nikAcc S Rk t
    | some ω => if ω ∈ S.take t then nikAcc S Rk t
        else if Rk ω then nikAcc S Rk t ++ [ω] else nikAcc S Rk t

/-- The items `[p, code ω]`. -/
def nikItems {n : ℕ} (p : ℕ) (l : List (Word n)) : List ℤ :=
  l.flatMap fun ω => [(p : ℤ), (h2Q3WordCode ω : ℤ)]

open Classical in
/-- The memory after `t` words. -/
def nikWMem {n : ℕ} (μ : ℕ → ℤ) (S : List (Word n)) (Rk : Word n → Prop) (ws out p : ℕ) (t : ℕ) :
    ℕ → ℤ := fun z =>
  if ws ≤ z ∧ z < ws+5^n then (if z-ws ∈ (S.take t).map h2Q3WordCode then 1 else 0)
  else if out ≤ z ∧ z < out+2*(nikAcc S Rk t).length then (nikItems p (nikAcc S Rk t)).getD (z-out) 0
  else μ z

theorem nikAcc_nodup {n : ℕ} (S : List (Word n)) (Rk : Word n → Prop) :
    ∀ t, (nikAcc S Rk t).Nodup ∧ ∀ ω, ω ∈ nikAcc S Rk t → ω ∈ S.take t ∧ Rk ω
  | 0 => by simp [nikAcc]
  | t+1 => by
    obtain ⟨h1, h2⟩ := nikAcc_nodup S Rk t
    simp only [nikAcc]
    cases hS : S[t]? with
    | none =>
      simp only
      refine ⟨h1, fun ω hω => ?_⟩
      obtain ⟨a, b⟩ := h2 ω hω
      have : S.take (t+1) = S.take t := by
        rw [List.take_of_length_le]; rw [List.take_of_length_le]
        all_goals simp_all [List.getElem?_eq_none_iff]; try omega
      exact ⟨this ▸ a, b⟩
    | some ω0 =>
      simp only
      have htk : S.take (t+1) = S.take t ++ [ω0] := by
        rw [List.take_succ, hS]; rfl
      by_cases hm : ω0 ∈ S.take t
      · simp only [hm, if_true]
        refine ⟨h1, fun ω hω => ?_⟩
        obtain ⟨a, b⟩ := h2 ω hω
        exact ⟨by rw [htk]; simp [a], b⟩
      · simp only [hm, if_false]
        by_cases hR : Rk ω0
        · simp only [hR, if_true]
          refine ⟨?_, fun ω hω => ?_⟩
          · rw [List.nodup_append]
            refine ⟨h1, by simp, ?_⟩
            intro a ha b hb
            simp at hb; subst hb
            intro hab; subst hab
            exact hm (h2 _ ha).1
          · rw [List.mem_append] at hω
            rcases hω with hω | hω
            · obtain ⟨a, b⟩ := h2 ω hω
              exact ⟨by rw [htk]; simp [a], b⟩
            · simp at hω; subst hω
              exact ⟨by rw [htk]; simp, hR⟩
        · simp only [hR, if_false]
          refine ⟨h1, fun ω hω => ?_⟩
          obtain ⟨a, b⟩ := h2 ω hω
          exact ⟨by rw [htk]; simp [a], b⟩

theorem nikAcc_complete {n : ℕ} (S : List (Word n)) (Rk : Word n → Prop) :
    ∀ t ω, ω ∈ S.take t → Rk ω → ω ∈ nikAcc S Rk t
  | 0, ω, h, _ => by simp at h
  | t+1, ω, h, hR => by
    simp only [nikAcc]
    cases hS : S[t]? with
    | none =>
      have : S.take (t+1) = S.take t := by
        rw [List.take_of_length_le]; rw [List.take_of_length_le]
        all_goals simp_all [List.getElem?_eq_none_iff]; try omega
      exact nikAcc_complete S Rk t ω (this ▸ h) hR
    | some ω0 =>
      simp only
      have htk : S.take (t+1) = S.take t ++ [ω0] := by
        rw [List.take_add_one, hS]; rfl
      rw [htk] at h
      by_cases hm : ω0 ∈ S.take t
      · simp only [hm, ite_true]
        rcases List.mem_append.mp h with h | h
        · exact nikAcc_complete S Rk t ω h hR
        · simp at h; subst h; exact nikAcc_complete S Rk t ω hm hR
      · simp only [hm, ite_false]
        rcases List.mem_append.mp h with h | h
        · have := nikAcc_complete S Rk t ω h hR
          by_cases hR0 : Rk ω0 <;> simp [hR0, this]
        · simp at h; subst h; simp [hR]

theorem nikItems_append {n : ℕ} (p : ℕ) (l : List (Word n)) (ω : Word n) :
    nikItems p (l ++ [ω]) = nikItems p l ++ [(p : ℤ), (h2Q3WordCode ω : ℤ)] := by
  simp [nikItems]

theorem nikItems_length {n : ℕ} (p : ℕ) (l : List (Word n)) : (nikItems p l).length = 2*l.length := by
  induction l with
  | nil => simp [nikItems]
  | cons a l ih => simp [nikItems] at ih ⊢; omega

open Classical in
theorem nikW_step_emit {n : ℕ} (μ : ℕ → ℤ) (S : List (Word n)) (Rk : Word n → Prop) (ws out p j : ℕ)
    (ω : Word n) (hS : S[j]? = some ω)
    (hnm : h2Q3WordCode ω ∉ (S.take j).map h2Q3WordCode) (hR : Rk ω)
    (hdis : ws+5^n ≤ out) :
    Function.update (Function.update (Function.update (nikWMem μ S Rk ws out p j)
        (out+2*(nikAcc S Rk j).length) (p : ℤ))
        (out+2*(nikAcc S Rk j).length+1) (h2Q3WordCode ω : ℤ))
        (ws+h2Q3WordCode ω) 1 = nikWMem μ S Rk ws out p (j+1) := by
  have hlt := h2Q3S_code_lt ω
  have hmem : ω ∉ S.take j := fun h => hnm (List.mem_map_of_mem h)
  have hacc : nikAcc S Rk (j+1) = nikAcc S Rk j ++ [ω] := by
    simp [nikAcc, hS, hmem, hR]
  have htk : S.take (j+1) = S.take j ++ [ω] := by rw [List.take_add_one, hS]; rfl
  have hlen := nikItems_length p (nikAcc S Rk j)
  funext z
  simp only [nikWMem, hacc, htk, nikItems_append, List.map_append, List.mem_append,
    List.length_append, List.length_singleton, Function.update_apply]
  by_cases h1 : z = ws + h2Q3WordCode ω
  · subst h1
    have : ws ≤ ws + h2Q3WordCode ω ∧ ws + h2Q3WordCode ω < ws + 5^n := by omega
    simp [this]
  · by_cases h2 : z = out + 2 * (nikAcc S Rk j).length + 1
    · subst h2
      have : ¬ (ws ≤ out + 2 * (nikAcc S Rk j).length + 1 ∧ out + 2 * (nikAcc S Rk j).length + 1 < ws + 5^n) := by omega
      have h3 : out ≤ out + 2 * (nikAcc S Rk j).length + 1 ∧ out + 2 * (nikAcc S Rk j).length + 1 < out + 2 * ((nikAcc S Rk j).length + 1) := by omega
      simp only [if_neg h1, if_pos rfl, this, h3, if_false, and_self, if_true]
      rw [List.getD_append_right _ _ _ _ (by omega)]
      have e : out + 2 * (nikAcc S Rk j).length + 1 - out - 2 * (nikAcc S Rk j).length = 1 := by omega
      simp [hlen, e]
    · by_cases h3 : z = out + 2 * (nikAcc S Rk j).length
      · subst h3
        have : ¬ (ws ≤ out + 2 * (nikAcc S Rk j).length ∧ out + 2 * (nikAcc S Rk j).length < ws + 5^n) := by omega
        have h4 : out ≤ out + 2 * (nikAcc S Rk j).length ∧ out + 2 * (nikAcc S Rk j).length < out + 2 * ((nikAcc S Rk j).length + 1) := by omega
        simp only [if_neg h1, if_neg h2, if_pos rfl, this, h4, if_false, and_self, if_true]
        rw [List.getD_append_right _ _ _ _ (by omega)]
        have e : out + 2 * (nikAcc S Rk j).length - out - 2 * (nikAcc S Rk j).length = 0 := by omega
        simp [hlen, e]
      · simp only [if_neg h1, if_neg h2, if_neg h3]
        by_cases ht : ws ≤ z ∧ z < ws + 5^n
        · have hc : z - ws ∈ List.map h2Q3WordCode [ω] ↔ False := by simp; omega
          simp only [if_pos ht, hc, or_false]
        · by_cases ho : out ≤ z ∧ z < out + 2 * (nikAcc S Rk j).length
          · have ho' : out ≤ z ∧ z < out + 2 * ((nikAcc S Rk j).length + 1) := by omega
            simp only [if_neg ht, if_pos ho, if_pos ho']
            rw [List.getD_append _ _ _ _ (by omega)]
          · have ho' : ¬ (out ≤ z ∧ z < out + 2 * ((nikAcc S Rk j).length + 1)) := by omega
            simp only [if_neg ht, if_neg ho, if_neg ho']

open Classical in
theorem nikW_step_skip {n : ℕ} (μ : ℕ → ℤ) (S : List (Word n)) (Rk : Word n → Prop) (ws out p j : ℕ)
    (ω : Word n) (hS : S[j]? = some ω) (hskip : ω ∈ S.take j ∨ ¬ Rk ω) (a b : ℤ) :
    Function.update (Function.update (Function.update (nikWMem μ S Rk ws out p j)
        (ws+h2Q3WordCode ω) a) (ws+h2Q3WordCode ω) b) (ws+h2Q3WordCode ω) 1 =
      nikWMem μ S Rk ws out p (j+1) := by
  have hlt := h2Q3S_code_lt ω
  have hacc : nikAcc S Rk (j+1) = nikAcc S Rk j := by
    by_cases hm : ω ∈ S.take j
    · simp [nikAcc, hS, hm]
    · have hR : ¬ Rk ω := hskip.resolve_left hm
      simp [nikAcc, hS, hm, hR]
  have htk : S.take (j+1) = S.take j ++ [ω] := by rw [List.take_add_one, hS]; rfl
  simp only [Function.update_idem]
  funext z
  simp only [nikWMem, hacc, htk, List.map_append, List.mem_append, Function.update_apply]
  by_cases h1 : z = ws + h2Q3WordCode ω
  · subst h1
    have : ws ≤ ws + h2Q3WordCode ω ∧ ws + h2Q3WordCode ω < ws + 5^n := by omega
    simp [this]
  · simp only [if_neg h1]
    by_cases ht : ws ≤ z ∧ z < ws + 5^n
    · have hc : z - ws ∈ List.map h2Q3WordCode [ω] ↔ False := by simp; omega
      simp only [if_pos ht, hc, or_false]
    · simp only [if_neg ht]

open Classical in
theorem nikW_step_skip1 {n : ℕ} (μ : ℕ → ℤ) (S : List (Word n)) (Rk : Word n → Prop) (ws out p j : ℕ)
    (ω : Word n) (hS : S[j]? = some ω) (hskip : ω ∈ S.take j ∨ ¬ Rk ω) :
    Function.update (nikWMem μ S Rk ws out p j) (ws+h2Q3WordCode ω) 1 =
      nikWMem μ S Rk ws out p (j+1) := by
  have := nikW_step_skip μ S Rk ws out p j ω hS hskip 0 0
  simpa [Function.update_idem] using this

open Classical in
theorem nikAcc_skip {n : ℕ} (S : List (Word n)) (Rk : Word n → Prop) (j : ℕ) (ω : Word n)
    (hS : S[j]? = some ω) (hskip : ω ∈ S.take j ∨ ¬ Rk ω) : nikAcc S Rk (j+1) = nikAcc S Rk j := by
  by_cases hm : ω ∈ S.take j
  · simp [nikAcc, hS, hm]
  · have hR : ¬ Rk ω := hskip.resolve_left hm
    simp [nikAcc, hS, hm, hR]

open Classical in
theorem nikAcc_emit {n : ℕ} (S : List (Word n)) (Rk : Word n → Prop) (j : ℕ) (ω : Word n)
    (hS : S[j]? = some ω) (hm : ω ∉ S.take j) (hR : Rk ω) :
    nikAcc S Rk (j+1) = nikAcc S Rk j ++ [ω] := by
  simp [nikAcc, hS, hm, hR]

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP2bRoute` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P2b: the `route` predicate
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

/-- `route(u, wi, p, q, ω)`: addresses of `cnt0`, `cnt1` and `shell0`. -/
def h2q3sRouteBody (c0 c1 s0 : ℕ) : Stmt :=
  .set 5 (M (v 0)) ;; .set 6 (M (v 0 +' k 2)) ;; .set 7 (M (v 0 +' k 4)) ;;
  .set 8 (M (v 7 +' v 2 *' (v 6 +' k 2))) ;; .set 9 (M (v 0 +' k 3)) ;;
  .call c0 [v 4, k 0, v 8, k 0, v 5] 10 ;;
  .call c1 [v 3, v 4, k 0, k 0, v 5] 11 ;;
  .call s0 [v 0, v 1, v 3, v 4, k 0, k 0, v 9, k 1, k 1] 12 ;;
  .set 13 (k 0) ;;
  h2q3sAndEq [(10, 13), (11, 13), (12, 13)]

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3sBad_zero_iff {U : UnitSpec} (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (q ω : Word U.n)
    (dd : ℕ) (hd : dd < U.L+1) :
    h2q3sBad h2q3sG0 (h2Q3WordCode ω) 0 0 U.n A.j 1 1
        (h2q3sExt ρ) (h2q3sExt A.w) (h2q3sExt (fun d => h2Q3Mask (U.shell q d))) dd = 0 ↔
      (A.j ≤ dd → resolvedIn (U.shell q ⟨dd, hd⟩) ω = ρ ⟨dd, hd⟩ + A.w ⟨dd, hd⟩) := by
  unfold h2q3sBad
  simp only [h2q3sExt, hd, dite_true, one_mul]
  rw [h2q3sK0]
  unfold resolvedIn
  generalize ((U.shell q ⟨dd, hd⟩).filter (fun i => ω i ≠ none)).card = c
  generalize ρ ⟨dd, hd⟩ + A.w ⟨dd, hd⟩ = e
  by_cases hj : A.j ≤ dd <;> by_cases he : c = e <;> simp [hj, he]

/-- The route predicate as three counts. -/
theorem h2q3sRoute_iff {U : UnitSpec} (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (p : A.Pre)
    (q ω : Word U.n) :
    (h2q3sS h2q3sG0 (h2Q3WordCode ω) 0 (h2Q3Mask (A.erased p)) 0 U.n = 0 ∧
      h2q3sS h2q3sG1 (h2Q3WordCode q) (h2Q3WordCode ω) 0 0 U.n = 0 ∧
      ∑ dd ∈ Finset.range (U.L+1), h2q3sBad h2q3sG0 (h2Q3WordCode ω) 0 0 U.n A.j 1 1
        (h2q3sExt ρ) (h2q3sExt A.w) (h2q3sExt (fun d => h2Q3Mask (U.shell q d))) dd = 0) ↔
    A.RouteOK ρ p q ω := by
  rw [h2q3sK0, h2q3sK1, h2q3sBadSum_zero_iff]
  unfold UnitAct.RouteOK MixDescends
  refine and_congr ?_ (and_congr ?_ ?_)
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    constructor
    · intro h i hi; by_contra hn; exact h hi hn
    · intro h i hi hn; exact hn (h i hi)
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    constructor
    · intro h i l hq
      by_contra hn
      refine h (Finset.mem_univ i) ⟨by simp [hq], ?_⟩
      intro heq; apply hn; rw [heq, hq]
    · intro h i _ ⟨h1, h2⟩
      obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp h1
      exact h2 (by rw [h i l hl, hl])
  · constructor
    · intro h d hd
      exact (h2q3sBad_zero_iff A ρ q ω d.val d.2).mp (h d.val d.2) hd
    · intro h dd hdd
      exact (h2q3sBad_zero_iff A ρ q ω dd hdd).mpr (fun hj => h ⟨dd, hdd⟩ hj)

theorem h2q3sRoute_imeets {U : UnitSpec} {A : UnitAct U} {ρ : Fin (U.L+1) → ℕ} {μ : ℕ → ℤ}
    {r : Set ℤ} {u top wi rAddr c0 c1 s0 : ℕ}
    (hU : H2Q3SUnitLim U lim d 2) (hC : H2Q3SCtxAt U A ρ μ r u top)
    (hW : H2Q3SWiAt U A μ r wi) (htop : top ≤ wi) (hwi : wi + 5^U.n*(U.L+3) ≤ lim.space)
    (hb : ∀ d : Fin (U.L+1), ρ d ≤ U.n ∧ A.w d ≤ U.n)
    (hR : P[rAddr]? = some (h2q3sRouteBody c0 c1 s0))
    (h0 : P[c0]? = some (h2q3sCntBody h2q3sT0)) (h1 : P[c1]? = some (h2q3sCntBody h2q3sT1))
    (hs0 : P[s0]? = some (h2q3sShellBody c0)) (p : A.Pre) (q ω : Word U.n) :
    IMeets lim P rAddr d [(u : ℤ), (wi : ℤ), (p.val : ℤ), h2Q3SC q, h2Q3SC ω] μ r
      (5000*((U.n+1)*(U.L+2)))
      (fun ret μ' r' => ret = (if A.RouteOK ρ p q ω then 1 else 0) ∧ μ' = μ ∧ r ⊆ r') := by
  obtain ⟨hS, hdep, hword⟩ := hU
  obtain ⟨w5, w2, wn, wbig, wn1, wL, w4⟩ := h2q3s_limFacts hword
  have h100 := hS.const_le
  have hsp := hS.space_le
  obtain ⟨catJ, mn, mh, mL, mj, mcat, hspan, htopc, hcell, hcat⟩ := h2q3sCtx_facts hC
  have hdata := h2q3sShellData_mk q hb hC hW
  obtain ⟨pm, pr, ptop⟩ := hcat p
  have hcq : h2Q3WordCode q < 5^U.n := h2Q3S_code_lt q
  have hE : wi + h2Q3WordCode q*(U.L+3) + U.L + 3 ≤ lim.space := by
    have : (h2Q3WordCode q + 1)*(U.L+3) ≤ 5^U.n*(U.L+3) := Nat.mul_le_mul_right _ hcq
    nlinarith
  have hCW : h2Q3SCtxW U.L = 11 + 3*(U.L+1) := rfl
  have hu : u + 12 + U.L + U.L + 1 < lim.space := by omega
  have hZ : 2 ≤ (U.n+1)*(U.L+2) := by nlinarith
  have hnZ : U.n + 1 ≤ (U.n+1)*(U.L+2) := Nat.le_mul_of_pos_right _ (by omega)
  have e3 : 1000*(U.n+1)*(U.L+2) = 1000*((U.n+1)*(U.L+2)) := by ring
  have rspan : ∀ a, a < 11 + 3*(U.L+1) → ((u+a : ℕ) : ℤ) ∈ r := hspan
  have hn0 : (0 : ℕ) < 5^U.n := by positivity
  have hn02 : (0 : ℕ) < 2^U.n := by positivity
  have hcnt0 : ∀ d', H2q3sCntAt lim P c0 h2q3sG0 d' U.n := fun d' =>
    h2q3sCntAt_of hS (h2q3sTerm0 hS) w5 w2 wn1 h0
  have hcnt1 : ∀ d', H2q3sCntAt lim P c1 h2q3sG1 d' U.n := fun d' =>
    h2q3sCntAt_of hS (h2q3sTerm1 hS) w5 w2 wn1 h1
  have hcq' : h2Q3WordCode ω < 5^U.n := h2Q3S_code_lt ω
  have hmE : h2Q3Mask (A.erased p) < 2^U.n := h2Q3S_mask_lt _
  generalize (U.n+1)*(U.L+2) = Z at hZ hnZ e3 ⊢
  refine IMeets.of_body hR ?_
  unfold h2q3sRouteBody
  -- loads
  refine IEnds.setLdP2b (σ := ⟨frame [(u : ℤ), (wi : ℤ), (p.val : ℤ), h2Q3SC q, h2Q3SC ω], μ⟩) u rfl
    (by simp [Expr.Safe]) (by simp [Expr.val, frame]) (by omega) (by simpa using rspan 0 (by omega))
    (by simp [Expr.cost] <;> omega) ?_
  intro σ1 a5 k1 m1
  have a5' : σ1.loc 5 = U.n := by rw [a5]; exact mn
  have b0 : σ1.loc 0 = u := by rw [k1 0 (by norm_num)]; simp [frame]
  refine IEnds.setLdP2b (u+2) rfl (by simp [Expr.Safe, Expr.val, Op.eval, abs_le, b0] <;> omega)
    (by simp [Expr.val, Op.eval, b0]) (by omega) (by simpa using rspan 2 (by omega))
    (by simp [Expr.cost] <;> omega) ?_
  intro σ2 a6 k2 m2
  have a6' : σ2.loc 6 = U.L := by rw [a6, m1]; exact mL
  have c0' : σ2.loc 0 = u := by rw [k2 0 (by norm_num), b0]
  refine IEnds.setLdP2b (u+4) rfl (by simp [Expr.Safe, Expr.val, Op.eval, abs_le, c0'] <;> omega)
    (by simp [Expr.val, Op.eval, c0']) (by omega) (by simpa using rspan 4 (by omega))
    (by simp [Expr.cost] <;> omega) ?_
  intro σ3 a7 k3 m3
  have a7' : σ3.loc 7 = catJ := by rw [a7, m2, m1]; exact mcat
  have d2 : σ3.loc 2 = p.val := by
    rw [k3 2 (by norm_num), k2 2 (by norm_num), k1 2 (by norm_num)]; simp [frame]
  have d6 : σ3.loc 6 = U.L := by rw [k3 6 (by norm_num), a6']
  have hq : (p.val : ℤ) * ((U.L : ℤ) + 2) = ((p.val*(U.L+2) : ℕ) : ℤ) := by push_cast; ring
  refine IEnds.setLdP2b (catJ + p.val*(U.L+2)) rfl ?_ ?_ (by omega) pr (by simp [Expr.cost] <;> omega) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, a7', d2, d6, hq]
    refine ⟨trivial, ⟨trivial, ⟨trivial, ?_, ?_⟩, ?_⟩, ?_⟩ <;> (try rw [abs_le]) <;>
      push_cast <;> omega
  · simp only [Expr.val, Op.eval, a7', d2, d6, hq]; push_cast; ring
  intro σ4 a8 k4 m4
  have a8' : σ4.loc 8 = ((h2Q3Mask (A.erased p) : ℕ) : ℤ) := by
    rw [a8, m3, m2, m1]; exact pm
  have e0 : σ4.loc 0 = u := by rw [k4 0 (by norm_num), k3 0 (by norm_num), c0']
  refine IEnds.setLdP2b (u+3) rfl (by simp [Expr.Safe, Expr.val, Op.eval, abs_le, e0] <;> omega)
    (by simp [Expr.val, Op.eval, e0]) (by omega) (by simpa using rspan 3 (by omega))
    (by simp [Expr.cost] <;> omega) ?_
  intro σ5 a9 k5 m5
  have mm5 : σ5.mem = μ := by rw [m5, m4, m3, m2, m1]
  have a9' : σ5.loc 9 = A.j := by rw [a9, m4, m3, m2, m1]; exact mj
  have f1 : σ5.loc 1 = wi := by
    rw [k5 1 (by norm_num), k4 1 (by norm_num), k3 1 (by norm_num), k2 1 (by norm_num),
      k1 1 (by norm_num)]; simp [frame]
  have f3 : σ5.loc 3 = h2Q3WordCode q := by
    rw [k5 3 (by norm_num), k4 3 (by norm_num), k3 3 (by norm_num), k2 3 (by norm_num),
      k1 3 (by norm_num)]; simp [frame]
  have f4 : σ5.loc 4 = h2Q3WordCode ω := by
    rw [k5 4 (by norm_num), k4 4 (by norm_num), k3 4 (by norm_num), k2 4 (by norm_num),
      k1 4 (by norm_num)]; simp [frame]
  have f0 : σ5.loc 0 = u := by rw [k5 0 (by norm_num), e0]
  have f5 : σ5.loc 5 = U.n := by
    rw [k5 5 (by norm_num), k4 5 (by norm_num), k3 5 (by norm_num), k2 5 (by norm_num), a5']
  have f8 : σ5.loc 8 = ((h2Q3Mask (A.erased p) : ℕ) : ℤ) := by rw [k5 8 (by norm_num), a8']
  have hcw : ((h2Q3WordCode ω : ℕ) : ℤ) ≤ lim.word := by
    have : h2Q3WordCode ω ≤ 5^(U.n+1) := by
      have : 5^U.n ≤ 5^(U.n+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    exact le_trans (by exact_mod_cast this) w5
  have hcwq : ((h2Q3WordCode q : ℕ) : ℤ) ≤ lim.word := by
    have : h2Q3WordCode q ≤ 5^(U.n+1) := by
      have : 5^U.n ≤ 5^(U.n+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    exact le_trans (by exact_mod_cast this) w5
  have hmw : ((h2Q3Mask (A.erased p) : ℕ) : ℤ) ≤ lim.word := by
    have : h2Q3Mask (A.erased p) ≤ 2^(U.n+1) := by
      have : 2^U.n ≤ 2^(U.n+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    exact le_trans (by exact_mod_cast this) w2
  have hlw : (0 : ℤ) ≤ lim.word := by omega
  -- call 1
  have hc1 := hcnt0 (d+1) μ r (h2Q3WordCode ω) 0 (h2Q3Mask (A.erased p)) 0 hcq' hn0 hmE hn02
  refine IEnds.callSP2b (x := 10) (by rw [mm5]; exact hc1) ?_ ?_ ?_ (by omega) ?_ ?_
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;>
      simp [Expr.Safe, Expr.val, f4, f8, f5, abs_le] <;> omega
  · simp [Expr.val, f4, f8, f5]
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> exact reads_reg rfl
  · simp [Expr.cost]; omega
  rintro ret μ' r' ⟨hret6, hμ6, hr6⟩
  subst μ' r'
  intro σ6 g10' k6 m6
  have g10 := g10'.trans hret6
  have mm6 : σ6.mem = μ := m6
  have h3 : σ6.loc 3 = h2Q3WordCode q := by rw [k6 3 (by norm_num), f3]
  have h4 : σ6.loc 4 = h2Q3WordCode ω := by rw [k6 4 (by norm_num), f4]
  have h5 : σ6.loc 5 = U.n := by rw [k6 5 (by norm_num), f5]
  have h0 : σ6.loc 0 = u := by rw [k6 0 (by norm_num), f0]
  have h1 : σ6.loc 1 = wi := by rw [k6 1 (by norm_num), f1]
  have h9 : σ6.loc 9 = A.j := by rw [k6 9 (by norm_num), a9']
  -- call 2
  have hc2 := hcnt1 (d+1) μ r (h2Q3WordCode q) (h2Q3WordCode ω) 0 0 (h2Q3S_code_lt q) hcq' hn02 hn02
  refine IEnds.callSP2b (x := 11) (by rw [mm6]; exact hc2) ?_ ?_ ?_ (by omega) ?_ ?_
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;>
      simp [Expr.Safe, Expr.val, h3, h4, h5, abs_le] <;> omega
  · simp [Expr.val, h3, h4, h5]
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> exact reads_reg rfl
  · simp [Expr.cost]; omega
  rintro ret μ' r' ⟨hret7, hμ7, hr7⟩
  subst μ' r'
  intro σ7 g11' k7 m7
  have g11 := g11'.trans hret7
  have mm7 : σ7.mem = μ := m7
  have i3 : σ7.loc 3 = h2Q3WordCode q := by rw [k7 3 (by norm_num), h3]
  have i4 : σ7.loc 4 = h2Q3WordCode ω := by rw [k7 4 (by norm_num), h4]
  have i0 : σ7.loc 0 = u := by rw [k7 0 (by norm_num), h0]
  have i1 : σ7.loc 1 = wi := by rw [k7 1 (by norm_num), h1]
  have i9 : σ7.loc 9 = A.j := by rw [k7 9 (by norm_num), h9]
  have i10 : σ7.loc 10 = ((h2q3sS h2q3sG0 (h2Q3WordCode ω) 0 (h2Q3Mask (A.erased p)) 0 U.n : ℕ) : ℤ) := by
    rw [k7 10 (by norm_num), g10]
  -- call 3
  have hjw : (A.j : ℤ) ≤ lim.word := by
    have := A.hj
    push_cast at wL
    omega
  have hc3 := h2q3sShell_imeets (addr := s0) (cnt := c0) (gf := h2q3sG0) (u := u) (wi := wi)
    (qc := h2Q3WordCode q) (E := wi + h2Q3WordCode q*(U.L+3)) (X := h2Q3WordCode ω) (Y := 0)
    (M2 := 0) (lo := A.j) (a1 := 1) (a2 := 1) (n := U.n) (L := U.L) (d := d+1) hS hs0
    (hcnt0 (d+1+1)) (by omega) hcq' hn0 hn02 le_rfl le_rfl wn rfl (by omega) hu
    (h2q3sShellData_mk q hb hC hW) mn mL (by simpa using rspan 0 (by omega))
    (by simpa using rspan 2 (by omega))
  refine IEnds.callSP2b (x := 12) (by rw [mm7]; exact hc3) ?_ ?_ ?_ (by omega) ?_ ?_
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Expr.Safe, Expr.val, i0, i1, i3, i4, i9, abs_le] <;> omega
  · simp [Expr.val, i0, i1, i3, i4, i9]
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact reads_reg rfl
  · simp [Expr.cost]; omega
  rintro ret μ' r' ⟨hret8, hμ8, hr8⟩
  subst μ' r'
  intro σ8 g12' k8 m8
  have g12 := g12'.trans hret8
  have mm8 : σ8.mem = μ := m8
  have j10 : σ8.loc 10 = ((h2q3sS h2q3sG0 (h2Q3WordCode ω) 0 (h2Q3Mask (A.erased p)) 0 U.n : ℕ) : ℤ) := by
    rw [k8 10 (by norm_num), i10]
  have j11 : σ8.loc 11 = ((h2q3sS h2q3sG1 (h2Q3WordCode q) (h2Q3WordCode ω) 0 0 U.n : ℕ) : ℤ) := by
    rw [k8 11 (by norm_num), g11]
  refine IEnds.setSP2b 0 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) (reads_reg rfl)
    (by simp [Expr.cost]; omega) ?_
  intro σ9 g13 k9 m9
  refine (h2q3sAndEq_iends hS [(10, 13), (11, 13), (12, 13)] (σ := σ9) (r := r)).mono
    (by simp [Expr.cost]; omega) ?_
  rintro σ' r' ⟨h0', -, hm, rfl⟩
  refine ⟨?_, ?_, subset_rfl⟩
  · rw [h0']
    have e10 : σ9.loc 10 = σ8.loc 10 := k9 10 (by norm_num)
    have e11 : σ9.loc 11 = σ8.loc 11 := k9 11 (by norm_num)
    have e12 : σ9.loc 12 = ((∑ dd ∈ Finset.range (U.L+1), h2q3sBad h2q3sG0 (h2Q3WordCode ω) 0 0
        U.n A.j 1 1 (h2q3sExt ρ) (h2q3sExt A.w) (h2q3sExt (fun d => h2Q3Mask (U.shell q d))) dd : ℕ) : ℤ) := by
      rw [k9 12 (by norm_num), g12]
    have hiff := h2q3sRoute_iff A ρ p q ω
    by_cases hok : A.RouteOK ρ p q ω
    · have := hiff.mpr hok
      rw [if_pos hok, if_pos]
      intro pr hpr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      rcases hpr with rfl | rfl | rfl <;> simp [g13, e10, e11, e12, j10, j11, this.1, this.2.1, this.2.2]
    · rw [if_neg hok, if_neg]
      intro hall
      apply hok; apply hiff.mp
      have a := hall (10, 13) (by simp)
      have b := hall (11, 13) (by simp)
      have c := hall (12, 13) (by simp)
      simp only [g13, e10, e11, e12, j10, j11] at a b c
      exact ⟨by exact_mod_cast a, by exact_mod_cast b, by exact_mod_cast c⟩
  · rw [hm, m9, m8]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersIncKZero` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `incid`, I1 `iroute`: `pow5(n)` and `zero(a, len)`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- `pow5(n) = 5^n`; registers `0 n, 1 t, 2 acc`. -/
def h2q3nikPow5Body : List Sm := [.set 2 (v 2 *' k 5)]
def h2q3nikPow5 : Stmt :=
  smStmt [.set 2 (k 1)] ;; (Stmt.for 1 (v 0) (smStmt h2q3nikPow5Body) ;; smStmt [.set 0 (v 2)])

/-- `zero(a, len)` is the marg zeroing loop `h2q3m3Zero` (`h2q3m3Zero_imeets`, `m3zeroMem`). -/
abbrev h2q3nikZero : Stmt := h2q3m3Zero

section

variable {lim : Limits} {P : Program} {d B : ℕ} (E : SmEnv)

theorem nikPow5_iter (n : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) :
    ∀ j ≤ n, (smIter E h2q3nikPow5Body 1 (smRun E [.set 2 (k 1)] (m3init [n] μ r0)) j).ρ 0 = n ∧
      (smIter E h2q3nikPow5Body 1 (smRun E [.set 2 (k 1)] (m3init [n] μ r0)) j).ρ 1 = j ∧
      (smIter E h2q3nikPow5Body 1 (smRun E [.set 2 (k 1)] (m3init [n] μ r0)) j).ρ 2 = 5^j ∧
      (smIter E h2q3nikPow5Body 1 (smRun E [.set 2 (k 1)] (m3init [n] μ r0)) j).μ = μ ∧
      (smIter E h2q3nikPow5Body 1 (smRun E [.set 2 (k 1)] (m3init [n] μ r0)) j).r = r0 := by
  intro j
  induction j with
  | zero =>
    intro _
    simp [smIter, smRun, m3init, Sm.step, slEv, Function.update_apply]
  | succ j ih =>
    intro hj
    obtain ⟨h0, h1, h2, hm, hr⟩ := ih (by omega)
    simp only [smIter]
    generalize smIter E h2q3nikPow5Body 1 (smRun E [.set 2 (k 1)] (m3init [n] μ r0)) j = s at *
    simp [smRun, h2q3nikPow5Body, Sm.step, slEv, Function.update_apply, h0, h1, h2, hm, hr, pow_succ]

include E in
theorem nikPow5_imeets {p : ℕ} (hB : (B : ℤ) ≤ lim.word) (hp : P[p]? = some h2q3nikPow5)
    (n : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (hw : 5^(n+1) ≤ B) (hn : (n : ℤ) ≤ lim.word) :
    IMeets lim P p d [(n : ℤ)] μ r0 (30*n+30)
      fun ret μ' r' => ret = ((5^n : ℕ) : ℤ) ∧ μ' = μ ∧ r0 ⊆ r' := by
  have hit := nikPow5_iter E n μ r0
  have hp1 : 1 ≤ 5^(n+1) := Nat.one_le_pow _ _ (by omega)
  have p5 : ∀ j ≤ n, 5^(j+1) ≤ B := fun j hj =>
    le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hw
  refine (m3proc3_imeets (d := d) E hB [.set 2 (k 1)] [.set 0 (v 2)] h2q3nikPow5Body 1 (v 0) n
    [n] μ r0 hp ?_ ?_ ?_ ?_ ?_ hn).mono ?_ ?_
  · simp only [smOk, Sm.ok, Sm.step, slRok, slEv, and_true]; omega
  · simp [h2q3nikPow5Body, Sm.dest]
  · intro j hj
    obtain ⟨h0, h1, h2, hm, hr⟩ := hit j hj
    generalize smIter E h2q3nikPow5Body 1 (smRun E [.set 2 (k 1)] (m3init [n] μ r0)) j = s at *
    simp [slRok, slEv, h0]
  · intro j hj
    obtain ⟨h0, h1, h2, hm, hr⟩ := hit j hj.le
    generalize smIter E h2q3nikPow5Body 1 (smRun E [.set 2 (k 1)] (m3init [n] μ r0)) j = s at *
    have := p5 j hj.le
    simp [smOk, h2q3nikPow5Body, Sm.ok, slRok, slEv, h2]
    omega
  · simp [smOk, Sm.ok, slRok]
  · unfold m3cost
    simp [smCost, Sm.cost, Expr.cost, h2q3nikPow5Body, Finset.sum_const]
    omega
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    obtain ⟨h0, h1', h2', hm, hr⟩ := hit n le_rfl
    unfold m3fin at h1 h2 h3
    generalize smIter E h2q3nikPow5Body 1 (smRun E [.set 2 (k 1)] (m3init [n] μ r0)) n = s at *
    simp only [smRun, Sm.step, slEv, Function.update_apply] at h1 h2 h3
    refine ⟨?_, ?_, ?_⟩
    · rw [h1]; simp [h2']
    · rw [h2]; exact hm
    · rw [← hr]; exact h3

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersIncKFor` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `incid` natives: counting loops with a hand-proved body

Like `smFor_iends`, but the body is any statement whose effect is a state function `stp`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

def nikIter (stp : SlSt → SlSt) (i : ℕ) (s0 : SlSt) : ℕ → SlSt
  | 0 => { s0 with ρ := Function.update s0.ρ i 0 }
  | j+1 =>
    let s1 := stp (nikIter stp i s0 j)
    { s1 with ρ := Function.update s1.ρ i (j+1) }

theorem nikIter_counter (stp : SlSt → SlSt) (i : ℕ) (s0 : SlSt) :
    ∀ j, (nikIter stp i s0 j).ρ i = j
  | 0 => by simp [nikIter]
  | j+1 => by simp [nikIter]

section

variable {lim : Limits} {P : Program} {d B : ℕ}

theorem nikFor_iends (hB : (B : ℤ) ≤ lim.word) (i : ℕ) (hi : Expr) (n : ℕ) (bs : Stmt)
    (stp : SlSt → SlSt) (cst : SlSt → ℕ) (s0 : SlSt) (r0 : Set ℤ) (hr0 : s0.r ⊆ r0)
    (hdest : ∀ s, (stp s).ρ i = s.ρ i)
    (hhi : ∀ j ≤ n, slRok (nikIter stp i s0 j).ρ B hi ∧ slEv (nikIter stp i s0 j).ρ hi = n)
    (hbody : ∀ j < n, ∀ r, (nikIter stp i s0 j).r ⊆ r →
      IEnds lim P d bs (nikIter stp i s0 j).σ r (cst (nikIter stp i s0 j))
        fun σ' r' => σ' = (stp (nikIter stp i s0 j)).σ ∧ (stp (nikIter stp i s0 j)).r ⊆ r')
    (hn : (n : ℤ) ≤ lim.word) :
    IEnds lim P d (Stmt.for i hi bs) s0.σ r0
      ((∑ j ∈ Finset.range n, (hi.cost+cst (nikIter stp i s0 j)+7))+hi.cost+5)
      fun σ' r' => σ' = (nikIter stp i s0 n).σ ∧ (nikIter stp i s0 n).r ⊆ r' := by
  refine IEnds.forVar (fun j σ r => σ = (nikIter stp i s0 j).σ ∧ (nikIter stp i s0 j).r ⊆ r) n
    (fun j => cst (nikIter stp i s0 j)) ?_ ?_ ?_ ?_ hn le_rfl
  · refine ⟨?_, hr0⟩
    simp only [nikIter, SlSt.σ, State.mk.injEq, and_true]
    exact (update_σ_loc s0 i 0)
  · rintro j σ r hj hc ⟨rfl, hr⟩
    refine (hbody j hj r hr).mono le_rfl ?_
    rintro σ' r' ⟨rfl, hr'⟩
    have hc' : (stp (nikIter stp i s0 j)).ρ i = j := by
      rw [hdest]; exact nikIter_counter stp i s0 j
    refine ⟨?_, ?_, hr'⟩
    · simpa [SlSt.σ] using congrArg (fun z : ℕ => (z : ℤ)) hc'
    · simp only [nikIter, SlSt.σ, State.mk.injEq, and_true]
      exact (update_σ_loc (stp (nikIter stp i s0 j)) i (j+1))
  · rintro σ r _ ⟨h1, h2⟩; exact ⟨h1, h2⟩
  · rintro j σ r hj hc ⟨rfl, hr⟩
    have := slEsr (r := r) (lim := lim) (σ := (nikIter stp i s0 j).σ)
      (fun x => rfl) hB hi (hhi j hj).1
    rw [(hhi j hj).2] at this
    exact ⟨this.1, this.2.1, this.2.2⟩

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersIncKMask` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `incid`, I1 `iroute`: the shell mask `smask(qa, n, d)`

`Σ_{i<n, mem[qa+n+i] = d} 2^i`. The shell cells may be negative (a site in no shell), so the
comparison reads the cell directly (no `ld` into a natural register).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- Registers `0 qa, 1 n, 2 d, 3 t, 4 acc, 5 pw, 9 qa+n`. -/
def h2q3nikMkPre : List Sm := [.set 4 (k 0), .set 5 (k 1), .set 9 (v 0 +' v 1)]
def h2q3nikMkBs : Stmt :=
  (.ite (.eq (M (v 9 +' v 3)) (v 2)) (.set 4 (v 4 +' v 5)) .skip) ;; .set 5 (v 5 *' k 2)
def h2q3nikMkPost : List Sm := [.set 0 (v 4)]
def h2q3nikMask : Stmt :=
  smStmt h2q3nikMkPre ;; (Stmt.for 3 (v 1) h2q3nikMkBs ;; smStmt h2q3nikMkPost)

def nikMkStp (s : SlSt) : SlSt :=
  { s with ρ := Function.update (Function.update s.ρ 4
      (if s.μ (s.ρ 9 + s.ρ 3) = (s.ρ 2 : ℤ) then s.ρ 4 + s.ρ 5 else s.ρ 4)) 5 (s.ρ 5 * 2) }

/-- The mask of the first `j` sites. -/
def nikMkSum (f : ℕ → ℤ) (d j : ℕ) : ℕ := ∑ i ∈ Finset.range j, if f i = (d : ℤ) then 2^i else 0

/-- An environment without calls. -/
def nikE0 : SmEnv := ⟨fun _ _ _ => 0, fun _ _ μ => μ, fun _ _ r => r, fun _ _ => 0⟩

section

variable {lim : Limits} {P : Program} {d B : ℕ}

theorem nikMk_body (hB : (B : ℤ) ≤ lim.word) (s : SlSt) (r : Set ℤ) (hr : s.r ⊆ r)
    (hsp : s.ρ 9 + s.ρ 3 < lim.space) (hlive : ((s.ρ 9 + s.ρ 3 : ℕ) : ℤ) ∈ s.r)
    (hs9 : s.ρ 9 + s.ρ 3 ≤ B) (hs4 : s.ρ 4 + s.ρ 5 ≤ B) (hs5 : s.ρ 5 * 2 ≤ B) (hB2 : 2 ≤ B) :
    IEnds lim P d h2q3nikMkBs s.σ r 30
      fun σ' r' => σ' = (nikMkStp s).σ ∧ (nikMkStp s).r ⊆ r' := by
  have hσ : ∀ x, s.σ.loc x = (s.ρ x : ℤ) := fun x => rfl
  unfold h2q3nikMkBs
  have ha : slRok s.ρ B (v 9 +' v 3) := ⟨trivial, trivial, by simp only [slEv]; omega⟩
  have hae := slEsr (r := r) hσ hB _ ha
  have hMs : (M (v 9 +' v 3)).Safe lim s.σ := ⟨hae.1, by
    rw [hae.2.1]; exact ⟨by positivity, by exact_mod_cast hsp⟩⟩
  have hMr : OracleNativeExpressionReads s.σ r (M (v 9 +' v 3)) :=
    ⟨hae.2.2, by rw [hae.2.1]; exact hr hlive⟩
  have hv2 := slEsr (r := r) hσ hB (v 2) trivial
  have hMv : (M (v 9 +' v 3)).val s.σ = s.μ (s.ρ 9 + s.ρ 3) := by
    simp only [Expr.val, hae.2.1, slEv]; simp [Int.toNat_natCast]; rfl
  have hHold : Cond.Holds s.σ (M (v 9 +' v 3) =' v 2) ↔ s.μ (s.ρ 9 + s.ρ 3) = (s.ρ 2 : ℤ) := by
    simp only [Cond.Holds]; rw [hMv]; rfl
  have hv5 := slEsr (r := r) hσ hB (v 5 *' k 2) ⟨trivial, hB2, by simpa [slEv] using hs5⟩
  refine IEnds.seq 24 (T := 30) (Q₁ := fun σ' r' => σ' =
      { s.σ with loc := Function.update s.σ.loc 4 ((if s.μ (s.ρ 9 + s.ρ 3) = (s.ρ 2 : ℤ) then s.ρ 4 + s.ρ 5
        else s.ρ 4 : ℕ) : ℤ) } ∧ s.r ⊆ r') ?_ ?_ (by omega)
  · refine IEnds.ite (T := 24) ⟨hMs, hv2.1⟩ ⟨hMr, hv2.2.2⟩ (fun ht => ?_) (fun ht => ?_) ?_
    · have hh := hHold.mp ht
      have hs := slEsr (r := r) hσ hB (v 4 +' v 5) ⟨trivial, trivial, hs4⟩
      refine IEnds.set hs.1 hs.2.2 (by simp [Expr.cost, Cond.cost]) ?_
      rw [hs.2.1]
      simp only [hh, ite_true]
      exact ⟨by simp [slEv], hr⟩
    · have hh : ¬ s.μ (s.ρ 9 + s.ρ 3) = (s.ρ 2 : ℤ) := fun h => ht (hHold.mpr h)
      refine IEnds.skip ?_
      simp only [hh, ite_false]
      have hup : Function.update s.σ.loc 4 (s.ρ 4 : ℤ) = s.σ.loc := by
        funext x; by_cases hx : x = 4
        · subst hx; simp [Function.update_apply, hσ]
        · simp [Function.update_apply, hx]
      refine ⟨?_, hr⟩
      simp only [hup]
    · simp [Cond.cost, Expr.cost]
  · rintro σ1 r1 ⟨rfl, hr1⟩
    set acc' : ℕ := if s.μ (s.ρ 9 + s.ρ 3) = (s.ρ 2 : ℤ) then s.ρ 4 + s.ρ 5 else s.ρ 4 with hacc
    let s1 : SlSt := { s with ρ := Function.update s.ρ 4 acc' }
    have e1 : ({ s.σ with loc := Function.update s.σ.loc 4 (acc' : ℤ) } : State) = s1.σ := by
      simp only [SlSt.σ, s1, State.mk.injEq, and_true]; exact update_σ_loc s 4 acc'
    rw [e1]
    have hok : (Sm.set 5 (v 5 *' k 2)).ok nikE0 lim P d B s1 := by
      simp only [Sm.ok, slRok, slEv, s1, Function.update_apply]
      simpa using ⟨hB2, hs5⟩
    have := Sm.iends nikE0 (P := P) (d := d) hB (.set 5 (v 5 *' k 2)) s1 r1 hr1 hok
    have hstep : (Sm.set 5 (v 5 *' k 2)).step nikE0 s1 = nikMkStp s := by
      simp only [Sm.step, nikMkStp, slEv, s1, Function.update_apply, hacc]
      simp
    rw [hstep] at this
    refine this.mono (by simp [Sm.cost, Expr.cost]) fun σ' r' h => h

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersIncKProc` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `incid` natives: `pre ; for ; post` with a hand-proved loop body
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ} (E : SmEnv)

theorem nikProc3_imeets {p : ℕ} (hB : (B : ℤ) ≤ lim.word) (pre post : List Sm) (bs : Stmt)
    (stp : SlSt → SlSt) (cst : SlSt → ℕ) (i : ℕ) (hi : Expr) (n : ℕ) (vals : List ℕ)
    (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hp : P[p]? = some (smStmt pre ;; (Stmt.for i hi bs ;; smStmt post)))
    (hpre : smOk E lim P d B pre (m3init vals μ r0))
    (hdest : ∀ s, (stp s).ρ i = s.ρ i)
    (hhi : ∀ j ≤ n, slRok (nikIter stp i (smRun E pre (m3init vals μ r0)) j).ρ B hi ∧
      slEv (nikIter stp i (smRun E pre (m3init vals μ r0)) j).ρ hi = n)
    (hbody : ∀ j < n, ∀ r, (nikIter stp i (smRun E pre (m3init vals μ r0)) j).r ⊆ r →
      IEnds lim P d bs (nikIter stp i (smRun E pre (m3init vals μ r0)) j).σ r
        (cst (nikIter stp i (smRun E pre (m3init vals μ r0)) j))
        fun σ' r' => σ' = (stp (nikIter stp i (smRun E pre (m3init vals μ r0)) j)).σ ∧
          (stp (nikIter stp i (smRun E pre (m3init vals μ r0)) j)).r ⊆ r')
    (hpost : smOk E lim P d B post (nikIter stp i (smRun E pre (m3init vals μ r0)) n))
    (hn : (n : ℤ) ≤ lim.word) :
    IMeets lim P p d (vals.map (fun z : ℕ => (z : ℤ))) μ r0
      (smCost E pre (m3init vals μ r0) +
        (((∑ j ∈ Finset.range n, (hi.cost+cst (nikIter stp i (smRun E pre (m3init vals μ r0)) j)+7))+
          hi.cost+5) + smCost E post (nikIter stp i (smRun E pre (m3init vals μ r0)) n)))
      fun ret μ' r' =>
        ret = (((smRun E post (nikIter stp i (smRun E pre (m3init vals μ r0)) n)).ρ 0 : ℕ) : ℤ) ∧
        μ' = (smRun E post (nikIter stp i (smRun E pre (m3init vals μ r0)) n)).μ ∧
        (smRun E post (nikIter stp i (smRun E pre (m3init vals μ r0)) n)).r ⊆ r' := by
  refine IMeets.of_body hp ?_
  rw [← m3init_σ]
  have h0 := smIEnds E hB pre (m3init vals μ r0) r0 (Set.Subset.refl _) hpre
  refine IEnds.seq _ h0 ?_ (by omega)
  rintro σ1 r1 ⟨rfl, hr1⟩
  refine IEnds.seq _ (nikFor_iends hB i hi n bs stp cst (smRun E pre (m3init vals μ r0)) r1 hr1
    hdest hhi hbody hn) ?_ (by omega)
  rintro σ2 r2 ⟨rfl, hr2⟩
  refine ((smIEnds E hB post _ r2 hr2 hpost).mono (by omega) ?_)
  rintro σ' r' ⟨rfl, hr⟩
  exact ⟨rfl, rfl, hr⟩

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersIncKMaskRun` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `incid`, I1 `iroute`: `smask` loop invariant and `IMeets`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem nikMkSum_lt (f : ℕ → ℤ) (d : ℕ) : ∀ j, nikMkSum f d j < 2^j
  | 0 => by simp [nikMkSum]
  | j+1 => by
    have := nikMkSum_lt f d j
    simp only [nikMkSum, Finset.sum_range_succ] at this ⊢
    rw [pow_succ]; split_ifs <;> omega

/-- The initial state of the loop. -/
def nikMkS0 (qa n d : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) : SlSt :=
  smRun nikE0 h2q3nikMkPre (m3init [qa, n, d] μ r0)

theorem nikMk_iter (qa n d : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) :
    ∀ j ≤ n, (nikIter nikMkStp 3 (nikMkS0 qa n d μ r0) j).ρ 0 = qa ∧
      (nikIter nikMkStp 3 (nikMkS0 qa n d μ r0) j).ρ 1 = n ∧
      (nikIter nikMkStp 3 (nikMkS0 qa n d μ r0) j).ρ 2 = d ∧
      (nikIter nikMkStp 3 (nikMkS0 qa n d μ r0) j).ρ 3 = j ∧
      (nikIter nikMkStp 3 (nikMkS0 qa n d μ r0) j).ρ 4 = nikMkSum (fun i => μ (qa+n+i)) d j ∧
      (nikIter nikMkStp 3 (nikMkS0 qa n d μ r0) j).ρ 5 = 2^j ∧
      (nikIter nikMkStp 3 (nikMkS0 qa n d μ r0) j).ρ 9 = qa+n ∧
      (nikIter nikMkStp 3 (nikMkS0 qa n d μ r0) j).μ = μ ∧
      (nikIter nikMkStp 3 (nikMkS0 qa n d μ r0) j).r = r0 := by
  intro j
  induction j with
  | zero =>
    intro _
    simp [nikIter, nikMkS0, h2q3nikMkPre, smRun, m3init, Sm.step, slEv, nikMkSum, Function.update_apply]
  | succ j ih =>
    intro hj
    obtain ⟨h0, h1, h2, h3, h4, h5, h9, hm, hr⟩ := ih (by omega)
    simp only [nikIter]
    generalize nikIter nikMkStp 3 (nikMkS0 qa n d μ r0) j = s at *
    simp [nikMkStp, Function.update_apply, h0, h1, h2, h3, h4, h5, h9, hm, hr, nikMkSum,
      Finset.sum_range_succ, pow_succ]
    split_ifs <;> rfl

section

variable {lim : Limits} {P : Program} {d' B : ℕ}

theorem nikMask_imeets {p : ℕ} (hB : (B : ℤ) ≤ lim.word) (hp : P[p]? = some h2q3nikMask)
    (qa n d : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (hw : 2^(n+1) ≤ B) (hq : qa+n+n+1 ≤ B)
    (hsp : qa+n+n ≤ lim.space) (hlive : ∀ i < n, ((qa+n+i : ℕ) : ℤ) ∈ r0)
    (hn : (n : ℤ) ≤ lim.word) :
    IMeets lim P p d' [(qa : ℤ),(n : ℤ),(d : ℤ)] μ r0 (60*n+60)
      fun ret μ' r' => ret = ((nikMkSum (fun i => μ (qa+n+i)) d n : ℕ) : ℤ) ∧ μ' = μ ∧ r0 ⊆ r' := by
  have hit := nikMk_iter qa n d μ r0
  have hp2 : 1 ≤ 2^(n+1) := Nat.one_le_two_pow
  have hB2 : 2 ≤ B := by
    have : 2 ≤ 2^(n+1) := by
      calc 2 = 2^1 := by norm_num
        _ ≤ 2^(n+1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have e0 : nikMkS0 qa n d μ r0 = smRun nikE0 h2q3nikMkPre (m3init [qa, n, d] μ r0) := rfl
  refine (nikProc3_imeets (d := d') nikE0 hB h2q3nikMkPre h2q3nikMkPost h2q3nikMkBs nikMkStp
    (fun _ => 30) 3 (v 1) n [qa, n, d] μ r0 hp ?_ ?_ ?_ ?_ ?_ hn).mono ?_ ?_
  · simp only [smOk, h2q3nikMkPre, Sm.ok, Sm.step, slRok, slEv, m3init, and_true]
    simp [Function.update_apply, List.getD]
    omega
  · intro s; simp [nikMkStp, Function.update_apply]
  · intro j hj
    obtain ⟨h0, h1, h2, h3, h4, h5, h9, hm, hr⟩ := hit j hj
    rw [← e0]
    simp [slRok, slEv, h1]
  · intro j hj r hr
    obtain ⟨h0, h1, h2, h3, h4, h5, h9, hm, hr0⟩ := hit j hj.le
    rw [← e0] at hr ⊢
    have hl := nikMkSum_lt (fun i => μ (qa+n+i)) d j
    have p1 : 2^j ≤ 2^n := Nat.pow_le_pow_right (by omega) hj.le
    have p2 : 2^(j+1) ≤ 2^(n+1) := Nat.pow_le_pow_right (by omega) (by omega)
    have p3 : 2^(j+1) = 2^j*2 := by ring
    refine nikMk_body hB _ r (by rw [hr0] at hr ⊢; exact hr0.symm ▸ hr) ?_ ?_ ?_ ?_ ?_ hB2
    · rw [h9, h3]; omega
    · rw [h9, h3, hr0]; exact hlive j hj
    · rw [h9, h3]; omega
    · rw [h4, h5]; omega
    · rw [h5]; omega
  · simp [smOk, h2q3nikMkPost, Sm.ok, slRok]
  · simp [smCost, Sm.cost, Expr.cost, h2q3nikMkPre, h2q3nikMkPost, Finset.sum_const, nikMkS0, nikIter]
    omega
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    obtain ⟨h0, h1', h2', h3', h4, h5, h9, hm, hr⟩ := hit n le_rfl
    simp only [← e0] at h1 h2 h3
    generalize nikIter nikMkStp 3 (nikMkS0 qa n d μ r0) n = s at *
    simp only [smRun, h2q3nikMkPost, Sm.step, slEv, Function.update_apply] at h1 h2 h3
    refine ⟨?_, ?_, ?_⟩
    · rw [h1]; simp [h4]
    · rw [h2]; exact hm
    · rw [← hr]; exact h3

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersIncKShell` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `incid`, I1 `iroute`: the shell loop `shells(u, qa, X)`

The number of visible shells `dd ≥ lo` whose resolved count in `ω` (code `X`) differs from
`ρ dd + w dd`; the shell masks come from `smask`, no table.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- Registers `0 u, 1 qa, 2 X, 3 n, 4 L, 5 lo, 6 viol, 7 dd, 8 m, 9 c, 10 ρ, 11 w, 12 tgt, 13 b,
14 L+1`. -/
def h2q3nikShPre : List Sm :=
  [.ld 3 (v 0), .ld 4 (v 0 +' k 2), .ld 5 (v 0 +' k 3), .set 6 (k 0), .set 14 (v 4 +' k 1)]
def h2q3nikShBody (pSm c0 : ℕ) : List Sm :=
  [.call pSm [v 1, v 3, v 7] 8, .call c0 [v 2, k 0, v 8, k 0, v 3] 9,
   .ld 10 ((v 0 +' k 11) +' v 7), .ld 11 (((v 0 +' k 12) +' v 4) +' v 7), .set 12 (v 10 +' v 11),
   .set 13 (k 0), .cset (.lt (v 9) (v 12)) 13 (k 1), .cset (.lt (v 12) (v 9)) 13 (k 1),
   .cset (.lt (v 7) (v 5)) 13 (k 0), .set 6 (v 6 +' v 13)]
def h2q3nikShPost : List Sm := [.set 0 (v 6)]
def h2q3nikShells (pSm c0 : ℕ) : Stmt :=
  smStmt h2q3nikShPre ;; (Stmt.for 7 (v 14) (smStmt (h2q3nikShBody pSm c0)) ;; smStmt h2q3nikShPost)

/-- The call oracles: `smask` and the `G0` scan. -/
def nikEsh (pSm c0 : ℕ) : SmEnv where
  O := fun p args μ =>
    if p = pSm then nikMkSum (fun i => μ (args.getD 0 0 + args.getD 1 0 + i)) (args.getD 2 0) (args.getD 1 0)
    else if p = c0 then h2q3sS h2q3sG0 (args.getD 0 0) 0 (args.getD 2 0) 0 (args.getD 4 0) else 0
  Mf := fun _ _ μ => μ
  Rf := fun _ _ r => r
  Tc := fun p args => if p = pSm then 60*(args.getD 1 0)+60 else 700*(args.getD 4 0+1)

/-- The shell mismatch indicators. -/
def nikBad (X n lo : ℕ) (R W : ℕ → ℕ) (f : ℕ → ℤ) (dd : ℕ) : ℕ :=
  h2q3sBad h2q3sG0 X 0 0 n lo 1 1 R W (fun e => nikMkSum f e n) dd

theorem nikBad_eq (X n lo : ℕ) (R W : ℕ → ℕ) (f : ℕ → ℤ) (dd : ℕ) :
    nikBad X n lo R W f dd = if lo ≤ dd ∧ h2q3sS h2q3sG0 X 0 (nikMkSum f dd n) 0 n ≠ R dd + W dd
      then 1 else 0 := by
  simp [nikBad, h2q3sBad]

section

variable (pSm c0 : ℕ)

/-- Memory data of the context for the loop. -/
structure NikShData (μ : ℕ → ℤ) (r0 : Set ℤ) (u n L lo : ℕ) (R W : ℕ → ℕ) : Prop where
  hn : μ u = n
  hL : μ (u+2) = L
  hj : μ (u+3) = lo
  hR : ∀ dd ≤ L, μ (u+11+dd) = R dd
  hW : ∀ dd ≤ L, μ (u+12+L+dd) = W dd
  lu : ((u : ℕ) : ℤ) ∈ r0
  lu2 : ((u+2 : ℕ) : ℤ) ∈ r0
  lu3 : ((u+3 : ℕ) : ℤ) ∈ r0
  lR : ∀ dd ≤ L, ((u+11+dd : ℕ) : ℤ) ∈ r0
  lW : ∀ dd ≤ L, ((u+12+L+dd : ℕ) : ℤ) ∈ r0

theorem nikSh_iter (hne : pSm ≠ c0) (u qa X n L lo : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (R W : ℕ → ℕ)
    (hD : NikShData μ r0 u n L lo R W) :
    ∀ j ≤ L+1, let s0 := smRun (nikEsh pSm c0) h2q3nikShPre (m3init [u, qa, X] μ r0)
      let s := smIter (nikEsh pSm c0) (h2q3nikShBody pSm c0) 7 s0 j
      s.ρ 0 = u ∧ s.ρ 1 = qa ∧ s.ρ 2 = X ∧ s.ρ 3 = n ∧ s.ρ 4 = L ∧ s.ρ 5 = lo ∧ s.ρ 14 = L+1 ∧
      s.ρ 7 = j ∧ s.ρ 6 = ∑ dd ∈ Finset.range j, nikBad X n lo R W (fun i => μ (qa+n+i)) dd ∧
      s.μ = μ ∧ s.r = r0 := by
  intro j
  induction j with
  | zero =>
    intro _
    simp [smIter, smRun, h2q3nikShPre, m3init, Sm.step, slEv, Function.update_apply, hD.hn, hD.hL, hD.hj]
  | succ j ih =>
    intro hj
    obtain ⟨h0, h1, h2, h3, h4, h5, h14, h7, h6, hm, hr⟩ := ih (by omega)
    simp only [smIter]
    generalize smIter (nikEsh pSm c0) (h2q3nikShBody pSm c0) 7
      (smRun (nikEsh pSm c0) h2q3nikShPre (m3init [u, qa, X] μ r0)) j = s at *
    have hRj : (μ (u+11+j)).toNat = R j := by rw [hD.hR j (by omega)]; simp
    have hWj : (μ (u+12+L+j)).toNat = W j := by rw [hD.hW j (by omega)]; simp
    simp [smRun, h2q3nikShBody, Sm.step, slEv, nikEsh, Cn.b, Function.update_apply, h0, h1, h2, h3, h4, h5,
      h14, h7, h6, hm, hr, hne.symm, hRj, hWj, h2q3sBad]
    split_ifs <;> simp_all [Function.update_apply] <;> (rw [Finset.sum_range_succ, nikBad_eq]; simp_all <;> omega)

theorem nikSh_cost_iter (hne : pSm ≠ c0) (u qa X n L lo : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (R W : ℕ → ℕ) (hD : NikShData μ r0 u n L lo R W) (j : ℕ) (hj : j ≤ L+1) :
    smCost (nikEsh pSm c0) (h2q3nikShBody pSm c0)
      (smIter (nikEsh pSm c0) (h2q3nikShBody pSm c0) 7
        (smRun (nikEsh pSm c0) h2q3nikShPre (m3init [u, qa, X] μ r0)) j) ≤ 900*(n+1) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h14, h7, h6, hm, hr⟩ := nikSh_iter pSm c0 hne u qa X n L lo μ r0 R W hD j hj
  generalize smIter (nikEsh pSm c0) (h2q3nikShBody pSm c0) 7
    (smRun (nikEsh pSm c0) h2q3nikShPre (m3init [u, qa, X] μ r0)) j = s at *
  simp [smCost, h2q3nikShBody, Sm.cost, Expr.cost, Sm.step, slEv, nikEsh, Cn.b, Cn.cost, Function.update_apply,
    h0, h1, h2, h3, h4, h5, h14, h7, hne.symm]
  omega

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersIncKShellRun` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `incid`, I1 `iroute`: `shells` as a procedure
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {B : ℕ} (pSm c0 : ℕ)

theorem nikSh_ok_iter (hne : pSm ≠ c0) (hB : (B : ℤ) ≤ lim.word) (d u qa X n L lo : ℕ) (μ : ℕ → ℤ)
    (r0 : Set ℤ) (R W : ℕ → ℕ) (hD : NikShData μ r0 u n L lo R W)
    (hsm : P[pSm]? = some h2q3nikMask) (hc0 : H2q3sCntAt lim P c0 h2q3sG0 (d+1) n)
    (hdep : d < lim.depth) (hX : X < 5^n) (hw : 5^(n+1) ≤ B) (hsB : lim.space ≤ B)
    (hsp : u+12+L+L < lim.space) (hRW : ∀ dd ≤ L, R dd ≤ n ∧ W dd ≤ n)
    (hqa : ∀ i < n, qa+n+i < lim.space ∧ ((qa+n+i : ℕ) : ℤ) ∈ r0) (hqB : qa+n+n+1 ≤ B) (hqs : qa+n+n ≤ lim.space) (hnB : n+n+1 ≤ B)
    (j : ℕ) (hj : j < L+1) :
    smOk (nikEsh pSm c0) lim P d B (h2q3nikShBody pSm c0)
      (smIter (nikEsh pSm c0) (h2q3nikShBody pSm c0) 7
        (smRun (nikEsh pSm c0) h2q3nikShPre (m3init [u, qa, X] μ r0)) j) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h14, h7, h6, hm, hr⟩ := nikSh_iter pSm c0 hne u qa X n L lo μ r0 R W hD j hj.le
  generalize smIter (nikEsh pSm c0) (h2q3nikShBody pSm c0) 7
    (smRun (nikEsh pSm c0) h2q3nikShPre (m3init [u, qa, X] μ r0)) j = s at *
  have hRj : (μ (u+11+j)).toNat = R j := by rw [hD.hR j (by omega)]; simp
  have hWj : (μ (u+12+L+j)).toNat = W j := by rw [hD.hW j (by omega)]; simp
  have hRW' := hRW j (by omega)
  have hc : ∀ (r1 : Set ℤ) (m : ℕ), m < 2^n → r0 ⊆ r1 → True := fun _ _ _ _ => trivial
  simp [smOk, h2q3nikShBody, Sm.ok, Sm.step, slEv, slRok, nikEsh, Cn.b, Cn.ok, Function.update_apply,
    h0, h1, h2, h3, h4, h5, h14, h7, hne.symm, hm, hr, hRj, hWj]
  have hnW : (n : ℤ) ≤ lim.word := by
    have : (n : ℤ) ≤ B := by exact_mod_cast (by omega : n ≤ B)
    linarith
  have h25 : 2^(n+1) ≤ B := le_trans (Nat.pow_le_pow_left (by norm_num) _) hw
  have h5n : 5^n < 5^(n+1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  refine ⟨⟨hdep, fun r1 hr1 => ?_⟩, ⟨hdep, fun r1 hr1 => ?_⟩, ?_⟩
  · refine (nikMask_imeets (d' := d+1) hB hsm qa n j μ r1 h25 hqB hqs
      (fun i hi => hr1 (hr ▸ (hqa i hi).2)) hnW).mono le_rfl ?_
    rintro ret μ' r' ⟨h1, h2, h3⟩
    exact ⟨h1, h2, hr1.trans h3⟩
  · have hm2 : nikMkSum (fun i => μ (qa+n+i)) j n < 2^n := nikMkSum_lt _ _ _
    have hm3 : 2^n ≤ 5^n := Nat.pow_le_pow_left (by norm_num) _
    refine (hc0 μ r1 X 0 _ 0 hX (by positivity) (by omega) (by positivity)).mono le_rfl ?_
    rintro ret μ' r' ⟨h1, h2, h3⟩
    exact ⟨h1, h2, by rw [h3]; exact hr1⟩
  · have hsum : ∑ dd ∈ Finset.range j, nikBad X n lo R W (fun i => μ (qa+n+i)) dd ≤ j := by
      calc _ ≤ ∑ dd ∈ Finset.range j, 1 := Finset.sum_le_sum fun dd _ => by
            rw [nikBad_eq]; split_ifs <;> omega
        _ = j := by simp
    have n1 : 0 ≤ μ (u+11+j) := by rw [hD.hR j (by omega)]; positivity
    have n2 : 0 ≤ μ (u+12+L+j) := by rw [hD.hW j (by omega)]; positivity
    have l1 := hD.lR j (by omega)
    have l2 := hD.lW j (by omega)
    have l1' : ((u : ℤ) + 11 + j) ∈ r0 := by push_cast at l1; exact l1
    have l2' : ((u : ℤ) + 12 + L + j) ∈ r0 := by push_cast at l2; exact l2
    have hs6 : s.ρ 6 ≤ j := h6 ▸ hsum
    refine ⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega, l1', n1⟩,
      ⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega, l2', n2⟩, by omega, fun _ => by omega, ?_⟩
    split_ifs <;> simp [Function.update_apply] <;> omega

theorem nikShells_imeets {p : ℕ} (hne : pSm ≠ c0) (hB : (B : ℤ) ≤ lim.word) (d u qa X n L lo : ℕ)
    (μ : ℕ → ℤ) (r0 : Set ℤ) (R W : ℕ → ℕ) (hD : NikShData μ r0 u n L lo R W)
    (hp : P[p]? = some (h2q3nikShells pSm c0))
    (hsm : P[pSm]? = some h2q3nikMask) (hc0 : H2q3sCntAt lim P c0 h2q3sG0 (d+1) n)
    (hdep : d < lim.depth) (hX : X < 5^n) (hw : 5^(n+1) ≤ B) (hsB : lim.space ≤ B)
    (hsp : u+12+L+L < lim.space) (hRW : ∀ dd ≤ L, R dd ≤ n ∧ W dd ≤ n)
    (hqa : ∀ i < n, qa+n+i < lim.space ∧ ((qa+n+i : ℕ) : ℤ) ∈ r0)
    (hqB : qa+n+n+1 ≤ B) (hqs : qa+n+n ≤ lim.space) (hnB : n+n+1 ≤ B) :
    IMeets lim P p d [(u : ℤ),(qa : ℤ),(X : ℤ)] μ r0 (1000*((n+1)*(L+2)))
      fun ret μ' r' => ret = ((∑ dd ∈ Finset.range (L+1), nikBad X n lo R W (fun i => μ (qa+n+i)) dd : ℕ) : ℤ) ∧
        μ' = μ ∧ r0 ⊆ r' := by
  have hit := nikSh_iter pSm c0 hne u qa X n L lo μ r0 R W hD
  have hLB : L+1 ≤ B := by omega
  have hnW : (L+1 : ℤ) ≤ lim.word := by
    have : ((L+1 : ℕ) : ℤ) ≤ B := by exact_mod_cast hLB
    push_cast at this; linarith
  have hu := hD.lu
  refine (m3proc3_imeets (d := d) (nikEsh pSm c0) hB h2q3nikShPre h2q3nikShPost (h2q3nikShBody pSm c0) 7
    (v 14) (L+1) [u, qa, X] μ r0 hp ?_ ?_ ?_ ?_ ?_ (by exact_mod_cast hnW)).mono ?_ ?_
  · have n0 : 0 ≤ μ u := by rw [hD.hn]; positivity
    have n2 : 0 ≤ μ (u+2) := by rw [hD.hL]; positivity
    have n3 : 0 ≤ μ (u+3) := by rw [hD.hj]; positivity
    simp only [smOk, h2q3nikShPre, Sm.ok, Sm.step, slRok, slEv, m3init, and_true]
    simp [Function.update_apply, List.getD, hD.hn, hD.hL, hD.hj]
    have l2 := hD.lu2
    have l3 := hD.lu3
    push_cast at l2 l3
    exact ⟨⟨by omega, hu⟩, ⟨⟨by omega, by omega⟩, by omega, l2⟩, ⟨⟨by omega, by omega⟩, by omega, l3⟩, by omega, by omega⟩
  · simp [h2q3nikShBody, Sm.dest]
  · intro j hj
    obtain ⟨h0, h1, h2, h3, h4, h5, h14, h7, h6, hm, hr⟩ := hit j hj
    simp [slRok, slEv, h14]
  · intro j hj
    exact nikSh_ok_iter pSm c0 hne hB d u qa X n L lo μ r0 R W hD hsm hc0 hdep hX hw hsB hsp hRW hqa
      hqB hqs hnB j hj
  · simp [smOk, h2q3nikShPost, Sm.ok, slRok]
  · unfold m3cost
    have hc : ∑ j ∈ Finset.range (L+1), ((v 14).cost + smCost (nikEsh pSm c0) (h2q3nikShBody pSm c0)
        (smIter (nikEsh pSm c0) (h2q3nikShBody pSm c0) 7
          (smRun (nikEsh pSm c0) h2q3nikShPre (m3init [u, qa, X] μ r0)) j) + 7) ≤
        (L+1)*(900*(n+1)+8) := by
      calc _ ≤ ∑ j ∈ Finset.range (L+1), (900*(n+1)+8) := Finset.sum_le_sum fun j hj => by
            have := nikSh_cost_iter pSm c0 hne u qa X n L lo μ r0 R W hD j (by
              have := Finset.mem_range.mp hj; omega)
            have e : (v 14).cost = 1 := rfl
            rw [e]; omega
        _ = _ := by simp
    have hpre : smCost (nikEsh pSm c0) h2q3nikShPre (m3init [u, qa, X] μ r0) ≤ 40 := by
      simp [smCost, h2q3nikShPre, Sm.cost, Expr.cost, Sm.step, m3init, slEv]
    have hpost : smCost (nikEsh pSm c0) h2q3nikShPost (smIter (nikEsh pSm c0) (h2q3nikShBody pSm c0) 7
        (smRun (nikEsh pSm c0) h2q3nikShPre (m3init [u, qa, X] μ r0)) (L+1)) ≤ 10 := by
      simp [smCost, h2q3nikShPost, Sm.cost, Expr.cost]
    have hA : 0 < n+1 := by omega
    have hL : 0 < L+2 := by omega
    have : (L+1)*(900*(n+1)+8) + 60 ≤ 1000*((n+1)*(L+2)) := by nlinarith
    simp only [Expr.cost] at hc ⊢
    omega
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    obtain ⟨h0, h1', h2', h3', h4, h5, h14, h7, h6, hm, hr⟩ := hit (L+1) le_rfl
    unfold m3fin at h1 h2 h3
    generalize smIter (nikEsh pSm c0) (h2q3nikShBody pSm c0) 7
      (smRun (nikEsh pSm c0) h2q3nikShPre (m3init [u, qa, X] μ r0)) (L+1) = s at *
    simp only [smRun, h2q3nikShPost, Sm.step, slEv, Function.update_apply] at h1 h2 h3
    refine ⟨?_, ?_, ?_⟩
    · rw [h1]; simp [h6]
    · rw [h2]; exact hm
    · rw [← hr]; exact h3

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersIncKXfer` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `incid`, I1 `iroute`: the context and the query data survive a memory change
above `top`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem nikCtx_xfer {U : UnitSpec} {A : UnitAct U} {ρ : Fin (U.L+1) → ℕ} {μ m : ℕ → ℤ} {r r1 : Set ℤ}
    {u top : ℕ} (h : H2Q3SCtxAt U A ρ μ r u top) (hm : ∀ z, z < top → m z = μ z) (hr : r ⊆ r1) :
    H2Q3SCtxAt U A ρ m r1 u top := by
  obtain ⟨catJ, catL, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have hl := h2q3s4_cat_length (n := U.n) U.L
  have hw := h2q3s4_ctxWords_length U A ρ catJ catL (A.rateK ρ) (A.tK ρ) (A.tR ρ)
  refine ⟨catJ, catL, h1.congr fun i hi => hm _ ?_, h2q3s4_in_mono h2 hr, h3.congr fun i hi => hm _ ?_,
    h2q3s4_in_mono h4 hr, h5, h6.congr fun i hi => hm _ ?_, h2q3s4_in_mono h7 hr, h8⟩
  · have := h2.2.1; rw [hw] at hi; omega
  · have := h4.2.1; rw [hl _] at hi; omega
  · have := h7.2.1; rw [hl _] at hi; omega

theorem nikQ_xfer {U : UnitSpec} {q : Word U.n} {μ m : ℕ → ℤ} {r r1 : Set ℤ} {qa qtop : ℕ}
    (h : H2Q3NQAt U q μ r qa qtop) (hm : ∀ z, z < qtop → m z = μ z) (hr : r ⊆ r1) :
    H2Q3NQAt U q m r1 qa qtop := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h2q3s4_in_mono h1 hr, fun j => ?_, fun j d => ?_⟩
  · rw [hm _ (by have := h1.2.1; have := j.2; omega)]; exact h2 j
  · rw [hm _ (by have := h1.2.1; have := j.2; omega)]; exact h3 j d

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersIncMcostAbs` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `h2q3ninc_cost`: the request count times a polylog and `Dm^{1/(5·10^11)}` fits the envelope

`Dm = 4^{mid} ≤ 4·s·p ≤ 8·n^{0.09}` on the regular set, so `Dm^{1/(5·10^11)} ≤ 8·n^{1.8·10^{-13}}`,
inside the read slack `h2EnvSlack = 2.5·10^{-13}` together with `n^{10^{-14}}` for the logs.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The slack factor. -/
def h2q3nicD (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) : ℝ :=
  ((2 : ℝ)^(2*mid x hp : ℕ))^((1 : ℝ)/(5*10^11))

set_option maxHeartbeats 1600000 in
/-- `len·(sites+1)^c·Dm^δ ≤ K·(env+1)` on the regular set. -/
theorem h2q3nic_absorb (c : ℕ) : ∃ K N : ℕ, ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p),
    h2Regular N (foldedScratchOracleTask.pars x) →
    (x.len : ℝ)*(((h2QSites x hp : ℝ)+1)^c*h2q3nicD x hp) ≤
      K*((h2Env (foldedScratchOracleTask.pars x) : ℝ)+1) := by
  set k : ℕ := c+1 with hk
  have hk0 : (0 : ℝ) < k := by positivity
  set ε : ℝ := 1/10^14 with hεd
  have hε0 : 0 < ε := by norm_num [ε]
  set A : ℝ := 2/(ε/k)+1 with hA
  have hA1 : 1 ≤ A := by
    have : 0 ≤ 2/(ε/k) := by positivity
    linarith
  refine ⟨⌈2*50^k*A^k*8⌉₊, 2, fun x _ hp hReg => ?_⟩
  obtain ⟨hN,hs,hp2,hpb⟩ := hReg
  set pars := foldedScratchOracleTask.pars x with hpars
  set n := parN pars with hn
  set s := parS pars with hsdef
  set p := parP pars with hpdef
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn1R : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  have hnx : n = x.n := rfl
  have hsx : s = x.s := rfl
  have hpx : p = x.p := rfl
  obtain ⟨hs1,hs2,hs3,hsn⟩ := fullFoldWitnessBlock_bounds hn1
  rw [← hs] at hs1 hs2 hs3 hsn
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
  set φ := h2Phase pars with hφdef
  set ℓ := Nat.log 2 n with hℓ
  have hMl : h2Mid pars ≤ ℓ+1 := by
    change Nat.clog 4 (s*p) ≤ ℓ+1
    have hsp : 1 ≤ s*p := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    have hM4 := c6_four_pow_clog_le _ hsp
    have h1 : n < 2^(ℓ+1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have h2 : n*n < 4^(ℓ+1) := by
      calc n*n < 2^(ℓ+1)*2^(ℓ+1) := Nat.mul_lt_mul'' h1 h1
        _ = 4^(ℓ+1) := by rw [← mul_pow]; norm_num
    have h3 : 4^(Nat.clog 4 (s*p)) < 4^(ℓ+2) := by
      calc 4^(Nat.clog 4 (s*p)) ≤ 4*(s*p) := hM4
        _ ≤ 4*(n*n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hsn hpn)
        _ < 4*4^(ℓ+1) := by omega
        _ = 4^(ℓ+2) := by ring
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 4)).mp h3
    omega
  have hmid : mid x hp = h2Mid pars := rfl
  have hSites := h2Q3_sites_le x hp
  have hYn : h2QSites x hp+1 ≤ 50*(ℓ+1) := by
    have h1 : ((h2QSites x hp : ℕ) : ℝ) ≤ 24*((mid x hp : ℝ)+1) := hSites
    have h2 : (mid x hp : ℝ) ≤ ℓ+1 := by rw [hmid]; exact_mod_cast hMl
    have : ((h2QSites x hp : ℕ) : ℝ) ≤ 24*((ℓ : ℝ)+2) := by linarith
    have h3 : h2QSites x hp ≤ 24*(ℓ+2) := by exact_mod_cast this
    omega
  -- Dm ≤ 8 n^{0.09}
  have hDm : ((2 : ℝ)^(2*mid x hp : ℕ)) ≤ 8*(n : ℝ)^((9 : ℝ)/100) := by
    have hsp : 1 ≤ s*p := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    have hM4 : 4^(mid x hp) ≤ 4*(s*p) := by rw [hmid]; exact c6_four_pow_clog_le _ hsp
    have e4 : (2 : ℝ)^(2*mid x hp : ℕ) = 4^(mid x hp) := by
      rw [pow_mul]; norm_num
    rw [e4]
    have h1 : ((4 : ℝ)^(mid x hp)) ≤ 4*((s : ℝ)*p) := by exact_mod_cast hM4
    have h2 : (s : ℝ)*p ≤ (2*(n : ℝ)^fullFoldWitnessBlockExponent)*
        (n : ℝ)^(fullFoldWitnessBlockExponent+1/10^14) :=
      mul_le_mul hs2 hpb hp0.le (by positivity)
    have h3 : (n : ℝ)^fullFoldWitnessBlockExponent*(n : ℝ)^(fullFoldWitnessBlockExponent+1/10^14) ≤
        (n : ℝ)^((9 : ℝ)/100) := by
      rw [← Real.rpow_add hn0]
      refine Real.rpow_le_rpow_of_exponent_le hnR ?_
      unfold fullFoldWitnessBlockExponent; norm_num
    calc ((4 : ℝ)^(mid x hp)) ≤ 4*((s : ℝ)*p) := h1
      _ ≤ 4*((2*(n : ℝ)^fullFoldWitnessBlockExponent)*
        (n : ℝ)^(fullFoldWitnessBlockExponent+1/10^14)) := by gcongr
      _ = 8*((n : ℝ)^fullFoldWitnessBlockExponent*
        (n : ℝ)^(fullFoldWitnessBlockExponent+1/10^14)) := by ring
      _ ≤ 8*(n : ℝ)^((9 : ℝ)/100) := by gcongr
  have hDδ : h2q3nicD x hp ≤ 8*(n : ℝ)^(((9 : ℝ)/100)*((1 : ℝ)/(5*10^11))) := by
    unfold h2q3nicD
    have h1 := Real.rpow_le_rpow (by positivity) hDm (show (0 : ℝ) ≤ (1 : ℝ)/(5*10^11) by positivity)
    refine h1.trans ?_
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hn0.le]
    have : (8 : ℝ)^((1 : ℝ)/(5*10^11)) ≤ 8 := by
      calc (8 : ℝ)^((1 : ℝ)/(5*10^11)) ≤ (8 : ℝ)^(1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 8 := Real.rpow_one _
    gcongr
  have hlen : x.len = walshNativeBlockCount x.n x.s*x.n*x.n := h2q3km_len_eq x
  have hS : x.s = fullFoldWitnessBlock x.n := hs
  have hQ : (x.len : ℝ) ≤ 2*(n : ℝ)^(3-fullFoldWitnessBlockExponent) := by
    have h := selectorWitnessBlockMajorRequests_le hn1
    rw [hlen, hS]
    exact_mod_cast h
  have hrows := savedHighSparseRowsExponent_le_read φ hφ
  have hEnv : (n : ℝ)^(savedHighSparsePerTrialReadExponent φ+h2EnvSlack) ≤ (h2Env pars : ℝ) := by
    refine le_trans ?_ (h2Env_ceil_le _)
    refine le_trans ?_ (Nat.le_ceil _)
    have : (0 : ℝ) ≤ (parN pars : ℝ)^(savedHighProductPerTrialStartupExponent φ+h2EnvSlack) := by
      positivity
    linarith
  have hExp : (n : ℝ)^(3-fullFoldWitnessBlockExponent)*((n : ℝ)^ε*
      (n : ℝ)^(((9 : ℝ)/100)*((1 : ℝ)/(5*10^11)))) ≤
      (n : ℝ)^(savedHighSparsePerTrialReadExponent φ+h2EnvSlack) := by
    rw [← Real.rpow_add hn0, ← Real.rpow_add hn0]
    apply Real.rpow_le_rpow_of_exponent_le hnR
    simp only [hεd,h2EnvSlack]; norm_num; linarith
  have hL : (ℓ : ℝ)+1 ≤ A*(n : ℝ)^(ε/k) := c6_natLog_succ_le_rpow hn1 (by positivity)
  have hLk : ((ℓ : ℝ)+1)^k ≤ A^k*(n : ℝ)^ε := by
    calc ((ℓ : ℝ)+1)^k ≤ (A*(n : ℝ)^(ε/k))^k := pow_le_pow_left₀ (by positivity) hL _
      _ = A^k*((n : ℝ)^(ε/k))^k := mul_pow _ _ _
      _ = A^k*(n : ℝ)^ε := by
          have : ((n : ℝ)^(ε/k))^k = (n : ℝ)^ε := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
            congr 1
            field_simp
          rw [this]
  have hY : ((h2QSites x hp : ℝ)+1) ≤ 50*((ℓ : ℝ)+1) := by exact_mod_cast hYn
  have hl1 : (1 : ℝ) ≤ (ℓ : ℝ)+1 := by linarith [(Nat.cast_nonneg ℓ : (0:ℝ) ≤ ℓ)]
  have hY0 : (0 : ℝ) ≤ (h2QSites x hp : ℝ)+1 := by positivity
  have hYc : ((h2QSites x hp : ℝ)+1)^c ≤ 50^k*(A^k*(n : ℝ)^ε) := by
    calc ((h2QSites x hp : ℝ)+1)^c ≤ (50*((ℓ : ℝ)+1))^c := pow_le_pow_left₀ hY0 hY _
      _ ≤ (50*((ℓ : ℝ)+1))^k := pow_le_pow_right₀ (by linarith) (by omega)
      _ = 50^k*((ℓ : ℝ)+1)^k := mul_pow _ _ _
      _ ≤ 50^k*(A^k*(n : ℝ)^ε) := mul_le_mul_of_nonneg_left hLk (by positivity)
  have hD0 : 0 ≤ h2q3nicD x hp := by unfold h2q3nicD; positivity
  have hmain : (x.len : ℝ)*(((h2QSites x hp : ℝ)+1)^c*h2q3nicD x hp) ≤
      (2*50^k*A^k*8)*(h2Env pars : ℝ) := by
    calc (x.len : ℝ)*(((h2QSites x hp : ℝ)+1)^c*h2q3nicD x hp)
        ≤ (2*(n : ℝ)^(3-fullFoldWitnessBlockExponent))*((50^k*(A^k*(n : ℝ)^ε))*
          (8*(n : ℝ)^(((9 : ℝ)/100)*((1 : ℝ)/(5*10^11))))) := by
          gcongr
      _ = (2*50^k*A^k*8)*((n : ℝ)^(3-fullFoldWitnessBlockExponent)*((n : ℝ)^ε*
          (n : ℝ)^(((9 : ℝ)/100)*((1 : ℝ)/(5*10^11))))) := by ring
      _ ≤ (2*50^k*A^k*8)*(h2Env pars : ℝ) :=
          mul_le_mul_of_nonneg_left (hExp.trans hEnv) (by positivity)
  have h0 : (0 : ℝ) ≤ (h2Env pars : ℝ) := by positivity
  have hc1 : 2*50^k*A^k*8 ≤ (⌈2*50^k*A^k*8⌉₊ : ℝ) := Nat.le_ceil _
  have hKp : (0 : ℝ) ≤ 2*50^k*A^k*8 := by positivity
  refine hmain.trans ?_
  nlinarith

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersKeyFmt` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, b2' `owners` / `keys`: formats and procedure specifications

The keys stage (`H2Q3NGrp → H2Q3NKeys`) writes, per group record `s` (descriptor
`gd s = [τ, code, tag, (p_f, ω_f)_f]`), the record `[tag, entry, keys, descPtr, keyPtr]`, the
descriptor without its tag, and the key list `H2Q3NRecAt`: every combination over the units of
`none` (`[-1, 0]`) or a raw key fitting `(p_f, ω_f)`.

| part | procedure | calls | size |
|---|---|---|---|
| leaf | `oglob` (`H2Q3NOglobL`), `cdig` (`H2Q3NCdigL`), `prod` (`H2Q3NProdL`) | – | (lib) |
| samples | `consts`, `valid`/`ctx` (`H2Q3SClassSpec`) | – | (samples P3b, P7a) |
| K1 | `kunit(u, ωc, out)`: the options of one unit (`none`, then the fitting raw keys) | – | M |
| K2 | `krec(r₃, g, s, …)`: one record | `cdig, ctx, kunit, prod` | L |
| K3 | `driver` | `oglob, krec` | M |

**Fitting keys** (`KeyFits ρ p ω κ`) for a routed `ω` (`ω` is `none` on the erased mask): `κ.1` is
`ω` with exactly `Σ_d w_d` of its resolved sites unresolved, `κ.2 d = ρ_d` for `d < j` and `0`
above. So `kunit` enumerates the `Σw`-subsets of the resolved sites of `ω` (an odometer over
combinations, no division) and writes `[code κ.1, Σ_{d<j} ρ_d·(n+1)^d]` (`h2Q3RawKeyWords`).

**K2 `krec`**: from `gd s`: `cdig` of `code` (`dg`), then per unit `ctx` and `kunit` (option lists
in the workspace), `prod` with the empty header into the key area, the descriptor copy, and the
record `[tag, entTab[τ·NC+code], keys, descPtr, keyPtr]` at `grp+5s`.

**K3 driver** (group record `[fr, r₀, ng, gdT, rOff]` at `r₃`, frontier `fr₃`). From `fr₃`: the
globals `g`, the record table `grp` (`5·ng`), the workspace, then per record the descriptor copy and
its keys, finally the record `[fr', r₀, ng, gdT, rOff, grp]` (6 cells, above every table).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

/-- The objects of `H2Q3NGrp` with the record position `r₃` and its frontier `fr₃`. -/
structure H2Q3NGObj (C : MixCert) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) : Type 1 where
  o : H2Q3NObj C x hp
  ng : ℕ
  gdT : ℕ
  rOff : ℕ
  gd : Fin ng → List ℤ
  rl : Fin (h2QReqs x hp) → List (Fin ng)
  rPtr : Fin (h2QReqs x hp) → ℕ
  r₃ : ℕ
  fr₃ : ℕ

namespace H2Q3NGObj

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (k : H2Q3NGObj C x hp)

/-- The `H2Q3NGrp` record of the objects at `r₃`. -/
def Rec (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage) (lim : Limits)
    (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ) : Prop :=
  k.o.Rec Q Nb M ε ps lim hn source plan b hb mem live ∧ k.o.fr₀ ≤ k.r₃ ∧
    Seg mem k.r₃ [(k.fr₃ : ℤ),(k.o.r₀ : ℤ),(k.ng : ℤ),(k.gdT : ℤ),(k.rOff : ℤ)] ∧
    oracleLightDenseSpan live k.r₃ 5 ∧ k.r₃+5 ≤ k.fr₃ ∧
    H2Q3SIn live 0 k.r₃ k.gdT (k.ng*(3+2*k.o.F)) ∧
    (∀ s, Seg mem (k.gdT+s.val*(3+2*k.o.F)) (k.gd s)) ∧
    (∀ s, (k.gd s).length = 3+2*k.o.F) ∧ (∀ s s' : Fin k.ng, s < s' → k.gd s < k.gd s') ∧
    H2Q3SIn live 0 k.r₃ k.rOff (2*h2QReqs x hp) ∧
    (∀ z, Seg mem (k.rOff+2*z.val) [(k.rPtr z : ℤ),((k.rl z).length : ℤ)] ∧
      Seg mem (k.rPtr z) ((k.rl z).map fun s => (s.val : ℤ)) ∧
      H2Q3SIn live 0 k.r₃ (k.rPtr z) (k.rl z).length ∧
      (k.rl z).Pairwise (· < ·) ∧ ∀ e, (∃ s ∈ k.rl z, k.gd s = e) ↔ h2Q3NRte k.o z e) ∧
    (∀ s, ∃ z, s ∈ k.rl z) ∧
    (∑ z, (k.rl z).length) ≤ polyBound 64 32 [x.n]

end H2Q3NGObj

/-- (proved) `H2Q3NGrp` is `Rec` for some objects. -/
theorem h2q3nkey_grp_iff {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ}
    {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} {r fr : ℕ} :
    H2Q3NGrp C Q Nb M ε ps lim x hp hn source plan b hb mem live r fr ↔
      ∃ k : H2Q3NGObj C x hp, k.r₃ = r ∧ k.fr₃ = fr ∧
        k.Rec Q Nb M ε ps lim hn source plan b hb mem live := by
  constructor
  · rintro ⟨o,ng,gdT,rOff,gd,rl,rPtr,h⟩
    exact ⟨⟨o,ng,gdT,rOff,gd,rl,rPtr,r,fr⟩,rfl,rfl,h⟩
  · rintro ⟨k,rfl,rfl,h⟩
    exact ⟨k.o,k.ng,k.gdT,k.rOff,k.gd,k.rl,k.rPtr,h⟩

/-- The read-only inputs of the keys procedures: the group record of `k` (below `k.fr₃`). -/
def H2Q3NGEnv (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage)
    (lim : Limits) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (k : H2Q3NGObj C x hp)
    (mem : ℕ → ℤ) (live : Set ℤ) : Prop :=
  ∃ (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length),
    k.Rec Q Nb M ε ps lim hn source plan b hb mem live

/-! ## Pure layer -/

/-- The option words of one unit: `[-1, 0]` for `none`, the raw key words of a fitting key. -/
def H2Q3NOptW {U : UnitSpec} (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (p : A.Pre) (ω : Word U.n)
    (kw : List ℤ) : Prop :=
  ∃ ko : Option (UnitAct.RawKey U), (∀ κ, ko = some κ → A.KeyFits ρ p ω κ) ∧ kw = h2Q3NKeyW U ko

/-- The key words of a descriptor `e` (the key list of `H2Q3NRecAt`, as a set). -/
def h2Q3NKSet {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3NObj C x hp)
    (e : List ℤ) : Set (List ℤ) :=
  {kw | ∃ (t : ℕ) (τ : Fin o.T) (c : (o.G.fam τ).Cls) (p : ∀ f, (o.act τ c f).Pre)
    (ω : ∀ f, Word ((o.G.fam τ).U f).n) (k : ∀ f, Option (UnitAct.RawKey ((o.G.fam τ).U f))),
    h2Q3NIsDesc o e t τ c p ω ∧
    (∀ f κ, k f = some κ → (o.act τ c f).KeyFits ((o.G.fam τ).clsρ c f) (p f) (ω f) κ) ∧
    kw = (List.finRange o.F).flatMap fun f => h2Q3NKeyW _ (k f)}

/-- The key count of a descriptor. -/
def h2Q3NKCnt {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3NObj C x hp)
    (e : List ℤ) : ℕ :=
  (h2Q3NKSet o e).ncard

/-! ## Sizes and work -/

/-- The `kunit` scans of one record: per unit `(2^n+1)(n+1)(L+2)` (the clock of `kunit`), the
largest over the partitions. (Added: `kunit` scans all `2^n` masks even when few are valid.) -/
def h2Q3NKUnitW {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3NObj C x hp) :
    ℕ :=
  Finset.univ.sup fun τ : Fin o.T => ∑ f, (2^((o.G.fam τ).U f).n+1)*(((o.G.fam τ).U f).n+1)*(o.L+2)

/-- The per-record overhead: the digits, `ctx` per unit, the `kunit` scans. -/
def h2Q3NKRecW {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3NObj C x hp) :
    ℕ :=
  (o.F+1)*((o.F+1)*(o.L+2)*(o.nmax+2)+(h2QSites x hp+o.L+2)^3) + h2Q3NKUnitW o

/-- The per-record workspace: digits, unit context and its scratch, the option lists
(`≤ 1+2^{n_f}` items of width 2 per unit), the item table. -/
def h2Q3NKWs {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3NObj C x hp) : ℕ :=
  o.F*(o.L+1)+h2Q3SCtxW o.L+(h2QSites x hp+o.L+8)+o.F*(2*2^(h2QSites x hp)+4)+16

/-- The keys work. -/
def h2Q3NKeyWork {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (k : H2Q3NGObj C x hp) : ℕ :=
  ∑ s, (h2Q3NKRecW k.o+(h2Q3NKCnt k.o (k.gd s)+1)*(2*k.o.F+1)*(h2QSites x hp+1)*(k.o.L+2)) +
    k.o.T*(h2QSites x hp+k.o.F+1)+1

/-- The keys cells. -/
def h2Q3NKeyCells {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (k : H2Q3NGObj C x hp) : ℕ :=
  (10+k.o.T*k.o.F)+5*k.ng+h2Q3NKWs k.o+∑ s, ((2+2*k.o.F)+h2Q3NKCnt k.o (k.gd s)*(2*k.o.F))+16

/-! ## Linking -/

/-- Entry addresses of the keys procedures. -/
structure H2Q3NKAddr where
  consts : ℕ
  valid : ℕ
  ctx : ℕ
  oglob : ℕ
  cdig : ℕ
  prod : ℕ
  kunit : ℕ
  krec : ℕ
  driver : ℕ

/-- The samples addresses of the keys library (only `consts`, `valid`, `ctx` are linked). -/
def H2Q3NKAddr.toS (A : H2Q3NKAddr) : H2Q3SAddr where
  rank := 0
  wiTab := 0
  shaped := 0
  inc := 0
  elig := 0
  keyFits := 0
  route := 0
  covHat := 0
  capHat := 0
  consts := A.consts
  sets := 0
  greedy := 0
  complete := 0
  valid := A.valid
  ctx := A.ctx
  unitRun := 0
  driver := 0

/-- A relocatable part of the keys library. -/
structure H2Q3NKPart (m : ℕ) (own : H2Q3NKAddr → Fin m → ℕ)
    (Need Give : H2Q3NKAddr → Program → Prop) where
  lib : H2Q3NKAddr → Program
  len : ℕ
  hlen : ∀ A, (lib A).length = len
  ent : Fin m → ℕ
  spec : ∀ (A : H2Q3NKAddr) (P : Program) (base : ℕ), (∀ i, own A i = base+ent i) →
    Installed P base (lib A) → Need A P → Give A P

/-- (proved) A samples part as a keys part. -/
def H2Q3SPart.toNK {m : ℕ} {own : H2Q3SAddr → Fin m → ℕ} {Need Give : H2Q3SAddr → Program → Prop}
    (X : H2Q3SPart m own Need Give) : H2Q3NKPart m (fun A => own A.toS) (fun A => Need A.toS)
      (fun A => Give A.toS) where
  lib A := X.lib A.toS
  len := X.len
  hlen A := X.hlen A.toS
  ent := X.ent
  spec A P base h hI hN := X.spec A.toS P base h hI hN

/-- (proved) A shared leaf as a keys part. -/
def H2Q3NLeaf.toNK {Give : ℕ → Program → Prop} (X : H2Q3NLeaf Give) (sel : H2Q3NKAddr → ℕ) :
    H2Q3NKPart 1 (fun A _ => sel A) (fun _ _ => True) (fun A P => Give (sel A) P) where
  lib _ := X.lib
  len := X.lib.length
  hlen _ := rfl
  ent _ := X.ent
  spec A P base h hI _ := by
    have := h 0
    rw [this]
    exact X.spec P base hI

/-! ## Specifications -/

/-- (K1) `kunit(u, ωc, out)`: with the unit context of `(A, ρ)` at `u` and the owner word code
`ωc = code ω` (`ω` is `none` on the erased mask of the ghost prefix `p`), writes a duplicate-free
list of option words (`H2Q3NOptW`, width 2) at `out` and returns its length. -/
def H2Q3NKunitSpec (c : ℕ) (A : H2Q3NKAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) (U : UnitSpec) (Ac : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (p : Ac.Pre)
    (ω : Word U.n) (μ : ℕ → ℤ) (r : Set ℤ) (u top out sites : ℕ),
    H2Q3SCtxAt U Ac ρ μ r u top → H2Q3SBnd U Ac ρ → (∀ i ∈ Ac.erased p, ω i = none) →
    top ≤ out → U.n ≤ sites → out+2*(1+2^sites) ≤ lim.space → Std lim → d+2 ≤ lim.depth →
    ((h2Q3SUnitWord sites U.L : ℕ) : ℤ) ≤ lim.word →
    IMeets lim P A.kunit d [(u : ℤ),(h2Q3WordCode ω : ℤ),(out : ℤ)] μ r
      (c*((2^U.n+1)*(U.n+1)*(U.L+2)))
      (fun ret μ' r' => ∃ l : List (List ℤ), ret = (l.length : ℤ) ∧ l.length ≤ 1+2^U.n ∧
        l.Nodup ∧ (∀ kw, kw ∈ l ↔ H2Q3NOptW Ac ρ p ω kw) ∧ (∀ kw ∈ l, kw.length = 2) ∧
        SameOutside μ μ' out (2*l.length) ∧ r ⊆ r' ∧ oracleLightDenseSpan r' out (2*l.length) ∧
        Seg μ' out l.flatten)

/-- (K2) `krec(r₃, g, grp, s, ws, kp)`: record `s` with the globals at `g`, the workspace at `ws`
(`h2Q3NKWs`), its descriptor copy and keys from `kp`; returns the end `kp'` of its outputs. -/
def H2Q3NKrecSpec (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage)
    (c : ℕ) (A : H2Q3NKAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (k : H2Q3NGObj C x hp)
    (mem : ℕ → ℤ) (live : Set ℤ) (g grp ws kp : ℕ) (s : Fin k.ng),
    H2Q3NGEnv C Q Nb M ε ps lim k mem live →
    H2Q3SGlobAt C k.o.G k.o.sel k.o.NC mem live g (g+(10+k.o.T*k.o.F)) →
    k.fr₃ ≤ g → g+(10+k.o.T*k.o.F) ≤ grp → grp+5*k.ng ≤ ws → ws+h2Q3NKWs k.o ≤ kp →
    oracleLightDenseSpan live grp (5*k.ng) →
    kp+(2+2*k.o.F)+h2Q3NKCnt k.o (k.gd s)*(2*k.o.F) ≤ lim.space → Std lim → d+6 ≤ lim.depth →
    ((h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) k.o.L : ℕ) : ℤ) ≤ lim.word →
    ((((x.n+h2QSites x hp+2)^2 : ℕ) : ℤ) ≤ lim.word) →
    IMeets lim P A.krec d [(k.r₃ : ℤ),(g : ℤ),(grp : ℤ),(s.val : ℤ),(ws : ℤ),(kp : ℤ)] mem live
      (c*(h2Q3NKRecW k.o+(h2Q3NKCnt k.o (k.gd s)+1)*(2*k.o.F+1)*(h2QSites x hp+1)*(k.o.L+2)))
      (fun ret μ' r' => ret = ((kp+(2+2*k.o.F)+h2Q3NKCnt k.o (k.gd s)*(2*k.o.F) : ℕ) : ℤ) ∧
        SameOn (fun y => (y < grp+5*s.val ∨ grp+5*s.val+5 ≤ y) ∧ (y < ws ∨ ws+h2Q3NKWs k.o ≤ y) ∧
          (y < kp ∨ kp+(2+2*k.o.F)+h2Q3NKCnt k.o (k.gd s)*(2*k.o.F) ≤ y)) mem μ' ∧ live ⊆ r' ∧
        oracleLightDenseSpan r' kp ((2+2*k.o.F)+h2Q3NKCnt k.o (k.gd s)*(2*k.o.F)) ∧
        ∃ (t : ℕ) (τ : Fin k.o.T) (cc : (k.o.G.fam τ).Cls) (p : ∀ f, (k.o.act τ cc f).Pre)
          (ω : ∀ f, Word ((k.o.G.fam τ).U f).n) (kl : List (List ℤ)),
          h2Q3NIsDesc k.o (k.gd s) t τ cc p ω ∧
          Seg μ' (grp+5*s.val) [(t : ℤ),(k.o.entC τ cc : ℤ),(kl.length : ℤ),(kp : ℤ),
            ((kp+(2+2*k.o.F) : ℕ) : ℤ)] ∧
          Seg μ' kp ((k.gd s).eraseIdx 2) ∧ kl.Nodup ∧ Seg μ' (kp+(2+2*k.o.F)) kl.flatten ∧
          kl.length = h2Q3NKCnt k.o (k.gd s) ∧
          ∀ kw, kw ∈ kl ↔ ∃ kk : ∀ f, Option (UnitAct.RawKey ((k.o.G.fam τ).U f)),
            (∀ f κ, kk f = some κ →
              (k.o.act τ cc f).KeyFits ((k.o.G.fam τ).clsρ cc f) (p f) (ω f) κ) ∧
            kw = (List.finRange k.o.F).flatMap fun f => h2Q3NKeyW _ (kk f))

/-- (K3) **The stage body** at `driver`. Cells below `fr₃` are unchanged. -/
def H2Q3NKDriverSpec (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) (c : ℕ) (A : H2Q3NKAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (mem : ℕ → ℤ) (live : Set ℤ) (k : H2Q3NGObj C x hp),
    k.Rec Q Nb M ε ps lim hn source plan b hb mem live → Std lim → d+8 ≤ lim.depth →
    k.fr₃+h2Q3NKeyCells k ≤ lim.space →
    (0 < k.o.T → ((h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) k.o.L : ℕ) : ℤ) ≤ lim.word) →
    ((((x.n+h2QSites x hp+2)^2 : ℕ) : ℤ) ≤ lim.word) →
    ∃ body, P[A.driver]? = some body ∧
      ∃ (out : State) (t : ℕ) (live' : Set ℤ) (r' : ℕ),
        t ≤ c*(h2Q3NKeyWork k+1) ∧
        OracleNativeInitializedExec lim P d body ⟨frame [(b : ℤ),(k.r₃ : ℤ),(k.fr₃ : ℤ)],mem⟩ out t
          live live' ∧
        out.loc 0 = (r' : ℤ) ∧ k.fr₃ ≤ r' ∧ r'+6 ≤ k.fr₃+h2Q3NKeyCells k ∧
        out.mem r' = ((r'+6 : ℕ) : ℤ) ∧ ((r' : ℕ) : ℤ) ∈ live' ∧ (∀ z < k.fr₃, out.mem z = mem z) ∧
        H2Q3NKeys C Q Nb M ε ps lim x hp hn source plan b hb out.mem live' r' (r'+6)

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersKeyParts` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, b2' `owners` / `keys`: the parts (stubs)

One theorem per procedure of the keys kit (`FrontierH2_Q3_OwnersKeyFmt`), and the math parts.
The assembly `FrontierH2_Q3_OwnersKey` (proved) links them with the samples parts
`h2Q3S_p3b_consts`, `h2Q3S_p7a_class` and the shared leaves `oglob`, `cdig`, `prod`.

| part | size | notes |
|---|---|---|
| `h2q3nkey_k1_kunit` | M | decode `ω` against `5^i`; the resolved sites; `[-1,0]` then the `Σw`-combinations (odometer); key word `code κ.1` by Horner in base 5, erased word `Σ_{d<j} ρ_d (n+1)^d` |
| `h2q3nkey_k2_krec` | L | module doc of the Fmt; `KeyFits` membership of products (`h2Q3NProd`), `Nodup` of products of duplicate-free fixed-width lists; `ω` none on the erased mask and `ρ_d ≤ n` from `h2Q3NRte` (every record is routed: `∀ s, ∃ z`); `kl.length = h2Q3NKCnt` by injectivity of the descriptor (`h2Q3ClsCode`, `h2Q3WordCode`) |
| `h2q3nkey_k3_driver` | M | loop over the records; frames; `H2Q3NRecAt` from the `krec` outputs |
| `h2q3nkey_cost` | M | math: `Σ_s h2Q3NKCnt (gd s) = Σ_g keys g` of the explicit owner, inventory and `h2Q3_rowKeyArea` (`rows ≥ 1`) |
| `h2q3nkey_caps` | M | math: every-input caps (`h2Q3NKCnt ≤ Π_f (1+2^{n_f}) ≤ 2^F·2^{sites}`) |
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

/-- (K1, M) -/
theorem h2q3nkey_k1_kunit : ∃ c : ℕ,
    Nonempty (H2Q3NKPart 1 (fun A _ => A.kunit) (fun _ _ => True) (H2Q3NKunitSpec c)) := by
  sorry

/-- (K2, L) -/
theorem h2q3nkey_k2_krec (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) (c7a cd cp c1 : ℕ) : ∃ c : ℕ,
    Nonempty (H2Q3NKPart 1 (fun A _ => A.krec)
      (fun A P => H2Q3SClassSpec C c7a A.toS P ∧ H2Q3NCdigL C cd A.cdig P ∧
        H2Q3NProdL cp A.prod P ∧ H2Q3NKunitSpec c1 A P)
      (H2Q3NKrecSpec C Q Nb M ε ps c)) := by
  sorry

/-- (K3, M) -/
theorem h2q3nkey_k3_driver (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) (cg c2 : ℕ) : ∃ c : ℕ,
    Nonempty (H2Q3NKPart 1 (fun A _ => A.driver)
      (fun A P => H2Q3NOglobL C Q Nb M ε ps cg A.oglob P ∧ H2Q3NKrecSpec C Q Nb M ε ps c2 A P)
      (H2Q3NKDriverSpec C Q Nb M ε ps c)) := by
  sorry

/-- (cost, math M) **The keys work fits the clock on the regular set.** Route: as
`h2q3nsel_cost`, the records are the routed groups `g` of the explicit owner and
`h2Q3NKCnt (gd s) = keys g` (`H2Q3NRecAt`/the owner's key type); `rows g ≥ 1` (every record is
routed, `∀ s, ∃ z`) and `keys g ≥ 1` (`h2Q3Owner_keys_pos`), so
`Σ_s (KCnt+1)·poly(sites) ≤ 2·(Σ_g rows g·keys g)·poly(sites)` and `h2Q3_rowKeyArea` applies.
**`cols = 0` does not occur on the regular set:** `H2ADictedAt'` gives `H2MDictPack Q.U …` there
(threshold `Q.N`), whose first conjunct `Dm^U/2 ≤ cols` with `0 < Dm^U/2` forces `1 ≤ cols`; so
the hypothesis `0 < D.cols` of `h2Q3_rowKeyArea` holds (take `N ≥ max Q.N M.N`). The `T·(…)` term
is `≤ (n+sites+1)·poly(sites) ≤ C·(h2Env+1)`. -/
theorem h2q3nkey_cost (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) (hH : H2Q3NHyp C Q M ε) : ∃ K₁ N : ℕ,
    ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
      (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
      (k : H2Q3NGObj C x hp), k.Rec Q Nb M ε ps lim hn source plan b hb mem live →
      h2Regular N (foldedScratchOracleTask.pars x) →
      h2Q3NKeyWork k ≤ K₁*(h2Env (foldedScratchOracleTask.pars x)+1) := by
  sorry

/-- (caps, math M) **Every-input caps.** `ng ≤ Σ|rl| ≤ polyBound 64 32 [n]`,
`h2Q3NKCnt ≤ Π_f (1+2^{n_f}) ≤ 2^F·2^{sites}`, `sites = O(log n)` (`h2Q3K_guard`), `F ≤ sites`,
`T·NC ≤ n+sites+1`, `L+1 ≤ |sizes|` (`H2MGeoCap`), `nmax ≤ n+sites`. -/
theorem h2q3nkey_caps (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) : ∃ s k : ℕ,
    ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
      (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
      (kk : H2Q3NGObj C x hp), kk.Rec Q Nb M ε ps lim hn source plan b hb mem live →
      h2Q3NKeyWork kk ≤ polyBound s k (foldedScratchOracleTask.pars x) ∧
      h2Q3NKeyCells kk ≤ polyBound s k (foldedScratchOracleTask.pars x) ∧
      (0 < kk.o.T → h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) kk.o.L ≤
        polyBound s k (foldedScratchOracleTask.pars x)) ∧
      (x.n+h2QSites x hp+2)^2 ≤ polyBound s k (foldedScratchOracleTask.pars x) := by
  sorry

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersKey` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, b2' `owners` / `keys`: the kit, the stage and the composition (proved)

* `h2q3nkey_kit`: the parts of `FrontierH2_Q3_OwnersKeyParts` with their constants;
* `H2Q3NKKit.driver_spec`: the linked library meets the driver specification;
* `h2q3nkeyStage`: the stage `H2Q3NGrp → H2Q3NKeys`;
* `frontierH2Q3N_keys_done : type_of% @frontierH2Q3N_keys`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

/-- All keys parts with their constants. -/
structure H2Q3NKKit (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) where
  c3b : ℕ
  c7a : ℕ
  cg : ℕ
  cd : ℕ
  cp : ℕ
  c1 : ℕ
  c2 : ℕ
  c3 : ℕ
  X3b : H2Q3NKPart 1 (fun A _ => A.consts) (fun _ _ => True) (fun A P => H2Q3SConstSpec c3b A.toS P)
  X7a : H2Q3NKPart 2 (fun A => ![A.valid, A.ctx]) (fun A P => H2Q3SConstSpec c3b A.toS P)
    (fun A P => H2Q3SClassSpec C c7a A.toS P)
  Xg : H2Q3NKPart 1 (fun A _ => A.oglob) (fun _ _ => True)
    (fun A P => H2Q3NOglobL C Q Nb M ε ps cg A.oglob P)
  Xc : H2Q3NKPart 1 (fun A _ => A.cdig) (fun _ _ => True) (fun A P => H2Q3NCdigL C cd A.cdig P)
  Xp : H2Q3NKPart 1 (fun A _ => A.prod) (fun _ _ => True) (fun A P => H2Q3NProdL cp A.prod P)
  X1 : H2Q3NKPart 1 (fun A _ => A.kunit) (fun _ _ => True) (H2Q3NKunitSpec c1)
  X2 : H2Q3NKPart 1 (fun A _ => A.krec)
    (fun A P => H2Q3SClassSpec C c7a A.toS P ∧ H2Q3NCdigL C cd A.cdig P ∧
      H2Q3NProdL cp A.prod P ∧ H2Q3NKunitSpec c1 A P)
    (H2Q3NKrecSpec C Q Nb M ε ps c2)
  X3 : H2Q3NKPart 1 (fun A _ => A.driver)
    (fun A P => H2Q3NOglobL C Q Nb M ε ps cg A.oglob P ∧ H2Q3NKrecSpec C Q Nb M ε ps c2 A P)
    (H2Q3NKDriverSpec C Q Nb M ε ps c3)

/-- (proved) The kit from the parts. -/
theorem h2q3nkey_kit (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) : Nonempty (H2Q3NKKit C Q Nb M ε ps) := by
  obtain ⟨c3b, ⟨X3b⟩⟩ := h2Q3S_p3b_consts
  obtain ⟨c7a, ⟨X7a⟩⟩ := h2Q3S_p7a_class C c3b
  obtain ⟨cg, ⟨Xg⟩⟩ := h2q3nlib_oglob C Q Nb M ε ps
  obtain ⟨cd, ⟨Xc⟩⟩ := h2q3nlib_cdig C
  obtain ⟨cp, ⟨Xp⟩⟩ := h2q3nlib_prod
  obtain ⟨c1, ⟨X1⟩⟩ := h2q3nkey_k1_kunit
  obtain ⟨c2, ⟨X2⟩⟩ := h2q3nkey_k2_krec C Q Nb M ε ps c7a cd cp c1
  obtain ⟨c3, ⟨X3⟩⟩ := h2q3nkey_k3_driver C Q Nb M ε ps cg c2
  exact ⟨⟨c3b,c7a,cg,cd,cp,c1,c2,c3,X3b.toNK,X7a.toNK,Xg.toNK (fun A => A.oglob),
    Xc.toNK (fun A => A.cdig),Xp.toNK (fun A => A.prod),X1,X2,X3⟩⟩

namespace H2Q3NKKit

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
  (K : H2Q3NKKit C Q Nb M ε ps)

/-- Slot offsets of the eight libraries. -/
def o2 : ℕ := K.X3b.len
def o3 : ℕ := K.o2+K.X7a.len
def o4 : ℕ := K.o3+K.Xg.len
def o5 : ℕ := K.o4+K.Xc.len
def o6 : ℕ := K.o5+K.Xp.len
def o7 : ℕ := K.o6+K.X1.len
def o8 : ℕ := K.o7+K.X2.len

/-- The address record of the library at `base`. -/
def addr (base : ℕ) : H2Q3NKAddr where
  consts := base+K.X3b.ent 0
  valid := base+K.o2+K.X7a.ent 0
  ctx := base+K.o2+K.X7a.ent 1
  oglob := base+K.o3+K.Xg.ent 0
  cdig := base+K.o4+K.Xc.ent 0
  prod := base+K.o5+K.Xp.ent 0
  kunit := base+K.o6+K.X1.ent 0
  krec := base+K.o7+K.X2.ent 0
  driver := base+K.o8+K.X3.ent 0

/-- The linked library at `base`. -/
def lib (base : ℕ) : Program :=
  K.X3b.lib (K.addr base) ++ (K.X7a.lib (K.addr base) ++ (K.Xg.lib (K.addr base) ++
    (K.Xc.lib (K.addr base) ++ (K.Xp.lib (K.addr base) ++ (K.X1.lib (K.addr base) ++
    (K.X2.lib (K.addr base) ++ K.X3.lib (K.addr base)))))))

/-- (proved) The linked library meets the driver specification. -/
theorem driver_spec {P : Program} {base : ℕ} (h : Installed P base (K.lib base)) :
    H2Q3NKDriverSpec C Q Nb M ε ps K.c3 (K.addr base) P := by
  set A := K.addr base with hA
  unfold lib at h
  obtain ⟨h3b, h⟩ := h2Q3S_installed_append h
  obtain ⟨h7a, h⟩ := h2Q3S_installed_append h
  obtain ⟨hg, h⟩ := h2Q3S_installed_append h
  obtain ⟨hc, h⟩ := h2Q3S_installed_append h
  obtain ⟨hp, h⟩ := h2Q3S_installed_append h
  obtain ⟨h1, h⟩ := h2Q3S_installed_append h
  obtain ⟨h2, h3⟩ := h2Q3S_installed_append h
  simp only [K.X3b.hlen, K.X7a.hlen, K.Xg.hlen, K.Xc.hlen, K.Xp.hlen, K.X1.hlen, K.X2.hlen]
    at h7a hg hc hp h1 h2 h3
  have g3b : H2Q3SConstSpec K.c3b A.toS P := K.X3b.spec A P base (fun i => by fin_cases i; rfl)
    h3b trivial
  have g7a : H2Q3SClassSpec C K.c7a A.toS P := K.X7a.spec A P (base+K.o2)
    (fun i => by fin_cases i <;> rfl) (h2Q3S_installed_eq (by simp only [o2]) h7a) g3b
  have gg : H2Q3NOglobL C Q Nb M ε ps K.cg A.oglob P := K.Xg.spec A P (base+K.o3)
    (fun i => by fin_cases i; rfl) (h2Q3S_installed_eq (by simp only [o2, o3]; omega) hg) trivial
  have gc : H2Q3NCdigL C K.cd A.cdig P := K.Xc.spec A P (base+K.o4)
    (fun i => by fin_cases i; rfl) (h2Q3S_installed_eq (by simp only [o2, o3, o4]; omega) hc) trivial
  have gp : H2Q3NProdL K.cp A.prod P := K.Xp.spec A P (base+K.o5)
    (fun i => by fin_cases i; rfl)
    (h2Q3S_installed_eq (by simp only [o2, o3, o4, o5]; omega) hp) trivial
  have g1 : H2Q3NKunitSpec K.c1 A P := K.X1.spec A P (base+K.o6)
    (fun i => by fin_cases i; rfl)
    (h2Q3S_installed_eq (by simp only [o2, o3, o4, o5, o6]; omega) h1) trivial
  have g2 : H2Q3NKrecSpec C Q Nb M ε ps K.c2 A P := K.X2.spec A P (base+K.o7)
    (fun i => by fin_cases i; rfl)
    (h2Q3S_installed_eq (by simp only [o2, o3, o4, o5, o6, o7]; omega) h2) ⟨g7a, gc, gp, g1⟩
  exact K.X3.spec A P (base+K.o8) (fun i => by fin_cases i; rfl)
    (h2Q3S_installed_eq (by simp only [o2, o3, o4, o5, o6, o7, o8]; omega) h3) ⟨gg, g2⟩

end H2Q3NKKit

/-! ## The keys stage -/

set_option maxHeartbeats 4000000 in
/-- (proved) The keys stage from the kit, the regular-set cost and the caps. -/
def h2q3nkeyStage (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage)
    (K : H2Q3NKKit C Q Nb M ε ps) (K₁ N s k : ℕ)
    (hcost : ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
      (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
      (kk : H2Q3NGObj C x hp), kk.Rec Q Nb M ε ps lim hn source plan b hb mem live →
      h2Regular N (foldedScratchOracleTask.pars x) →
      h2Q3NKeyWork kk ≤ K₁*(h2Env (foldedScratchOracleTask.pars x)+1))
    (hcap : ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
      (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
      (kk : H2Q3NGObj C x hp), kk.Rec Q Nb M ε ps lim hn source plan b hb mem live →
      h2Q3NKeyWork kk ≤ polyBound s k (foldedScratchOracleTask.pars x) ∧
      h2Q3NKeyCells kk ≤ polyBound s k (foldedScratchOracleTask.pars x) ∧
      (0 < kk.o.T → h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) kk.o.L ≤
        polyBound s k (foldedScratchOracleTask.pars x)) ∧
      (x.n+h2QSites x hp+2)^2 ≤ polyBound s k (foldedScratchOracleTask.pars x)) :
    H2QStage (H2Q3NGrp C Q Nb M ε ps) (H2Q3NKeys C Q Nb M ε ps) where
  lib := K.lib
  entry := K.o8+K.X3.ent 0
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
    obtain ⟨kk, rfl, rfl, hRec⟩ := h2q3nkey_grp_iff.mp hPre
    obtain ⟨hWk, hCl, hOW, hNS⟩ := hcap lim x hp hn source plan b hb mem live kk hRec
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
      K.driver_spec hInst lim d x hp hn source plan b hb mem live kk hRec hstd (by omega)
        (by have := hCl.trans hle; omega) (fun hT => hwd _ (hOW hT)) (hwd _ hNS)
    have hc2 := hCl.trans hle
    refine ⟨body, ?_, out, t, live', r', r'+6, ?_, hexec, hret, hfr, by omega,
      (show r'+6 ≤ kk.fr₃+polyBound (s+7) k pars by omega), hrec, hlive, hkeep, hVals⟩
    · simpa [H2Q3NKKit.addr, Nat.add_assoc] using hbody
    · unfold h2Clock
      split_ifs with hRg
      · have hWk' : h2Q3NKeyWork kk ≤ K₁*(h2Env pars+1) :=
          hcost lim x hp hn source plan b hb mem live kk hRec hRg
        have h2 := Nat.mul_le_mul_left K.c3 (Nat.add_le_add_right hWk' 1)
        rw [Nat.add_zero]
        have h4 : K.c3*(K₁*(h2Env pars+1)+1) ≤ K.c3*(K₁+1)*(h2Env pars+1) := by
          rw [Nat.mul_assoc]; apply Nat.mul_le_mul_left; nlinarith
        omega
      · beta_reduce
        have h2 := Nat.mul_le_mul_left K.c3 (Nat.add_le_add_right hWk 1)
        have h3 := Nat.le_add_left (K.c3*(polyBound s k pars+1)) (K.c3*(K₁+1)*(h2Env pars+1))
        omega

/-- (keys, proved from the parts) -/
theorem frontierH2Q3N_keys_done : type_of% @frontierH2Q3N_keys :=
  fun C Q Nb M ε ps hH => by
  obtain ⟨K₁, N, hcost⟩ := h2q3nkey_cost C Q Nb M ε ps hH
  obtain ⟨s, k, hcap⟩ := h2q3nkey_caps C Q Nb M ε ps
  obtain ⟨K⟩ := h2q3nkey_kit C Q Nb M ε ps
  exact ⟨h2q3nkeyStage C Q Nb M ε ps K K₁ N s k hcost hcap⟩

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierH2Q3N_keys_done

end

/-! ### merged from `FrontierH2_Q3_OwnersKeyKBase` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Owners keys kit: the key count of a record is the key count of its routed group

Status note (agent `h2q3nkk_`). Proved (std axioms only, built via bq.sh):
* `h2q3nkey_caps_done` (`…OwnersKeyKCaps`; support `KNum`, `KAtoms`).
* `h2q3nkey_cost_done` (`…OwnersKeyKCost`; support `KFacts`, `KLink`, `KBase`).
  `h2q3nkk_link`: records inject into the groups of the explicit owner with
  `h2Q3NKCnt = keys` and `1 ≤ rows`; `h2q3nkk_kcnt`/`_kcnt_le`: `KCnt` = card of the key type
  `≤ Π_f (2^{n_f}+1)`; `h2q3nkk_sdata`: per-record routed data.
**`h2q3nkey_k1_kunit_done` PROVED** (`…OwnersKeyKUDone`, bq-built, std axioms): c = 101000, lib = [main, scan]
(`h2q3nkuLib`, scan at `A.kunit+1`). Chain: UMath, UScan (defs), UStepA/B (round), UDig (scan invariant),
UOk, UScanRun, UFin, UScanIM (scan `IMeets`), UMem, ULoop, UOut, UBody, ULoopRun (outer loop), UProg, UFor,
UPre1-4 (prelude), UMain (chain), UCtx, UNum, USpec, UDone.
**Spec change (approved by main):** `h2Q3NKRecW` (OwnersKeyFmt) gained `+ h2Q3NKUnitW o` (the `kunit` scan clocks, sup over partitions of
`Σ_f (2^{n_f}+1)(n_f+1)(L+2)`), since `kunit` scans all `2^n` masks regardless of `KCnt`. Re-proved: `h2q3nkk_unit_le` (`≤ ScanW`, KCost),
caps (`hctx2`, KCaps) and `h2q3nkk_work_num` (hCtx now `≤ 2·(n+2)W^8`).
**`h2q3nkey_k2_krec_done` PROVED** (`…OwnersKeyKRDone`, c = 1000*(cd+c7a+c1+cp+1), lib = [`h2q3nkrBodyAll`] in `KRRun`; std axioms
bq-built, std axioms). Chain: KR{Math,Prog,Call,Sem,Inv,It1,It2,Loop,Copy,Dat,Facts,Hyp,Stat,Head,Mid,PM,Prod,Tail,Front,Back1,Back2,Run,Time,Done}
(Front = head+unit loop, Back1 = copy+prod, Back2 = record stores + `KRPost` = spec post, Time = `h2q3nkr_total`).
**`h2q3nkey_k3_driver_done` PROVED** (`…OwnersKeyKD17`, c = cg+c2+600, lib = `h2q3nkdLib` = [driver body, `h2q3m3Init`]; chain KD1..KD17, std axioms).
The text below is the original design for kunit.
* `…OwnersKeyKUMath` (builds): the pure model of `kunit`. `h2q3nkuList n c m E` = `[-1,0]` then,
  for every mask `M < 2^n` that is `h2q3nkuValid` (bits only on resolved digits of `c`, `Σ bits = m`),
  `[kept, E]` with `kept = Σ_i (bit_i ? 0 : dig_i c)·5^i`. Proved: `h2q3nku_nodup`,
  `h2q3nku_length` (`≤ 1+2^n`), and `h2q3nku_mem`: membership iff `H2Q3NOptW A ρ p ω kw`
  (for `c = code ω`, `m = Σ w`, `E = Σ_{d<j} ρ_d (n+1)^d`, `ω` none on the erased mask, `H2Q3SBnd`).
* `…OwnersKeyKUScan` (compiles, ~6 min): the per-mask scan body `h2q3nkuScanBody` (Sm list, top digit
  first with `Z = 5^{j+1}(c % 5^{n-j})`, `Y = 2^{j+1}(M % 2^{n-j})`, no division, `Expr` has only
  `+ - *`) and `h2q3nku_step_run` (one round: new `Z, Y, bad, cnt, C`). Still to write: the loop
  invariant (`smProc3_iends` with `pre/post`; scan returns `kept` if valid else `5^n`), the scan
  procedure at `A.kunit+1` (call target is `A.kunit+1` inside `lib A`), the outer loop over
  `M < 2^n` (`Stmt` level: `smStmt [call scan] ;; ite (res < W5) (stores) skip`, since `Sm` has no
  conditional store and `SameOutside` forbids writing past `2·len`), the prelude (`W5 = 5^n`,
  `W2 = 2^n`, `m = Σ w_d`, `E`; ctx layout `u+0=n, u+2=L, u+3=j, ρ_d at u+11+d, w_d at u+12+L+d`)
  and the spec assembly with `h2q3nku_mem/nodup/length`. Time: `2^n·O(n)`, within
  `c·(2^n+1)(n+1)(L+2)`. Scratch is registers only (`SameOutside` leaves no free cells).
* krec product-leaf word check (`H2Q3NProdL` needs `(∏ items)(2F+1)+F ≤ word`): it FOLLOWS from
  krec's hypotheses, no spec change needed. `∏ |items f|` is the key count `KCnt ≤ 2^(2S)`
  (`h2q3nkk_kcnt_le2`, and `|items f| ≤ 1+2^{n_f}`), `F ≤ S`, so the product is
  `≤ 2^(2S)(3S+1) ≤ 2^(14S+10) ≤ OwnW·UnitWord(S,L)` (`OwnW ≥ 1`, `UnitWord = (S+2)^(L+8)·2^(14S+10)`).
  It also needs `∏ = KCnt` (injective option lists), which krec's own proof provides.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem h2q3nkk_toKT {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (o : H2Q3NObj C x hp) (τ : Fin o.T) (c : (o.G.fam τ).Cls)
    (p : ∀ f, (o.act τ c f).Pre) (ω : ∀ f, Word ((o.G.fam τ).U f).n)
    (k : ∀ f, Option (UnitAct.RawKey ((o.G.fam τ).U f)))
    (hk : ∀ f κ, k f = some κ → (o.act τ c f).KeyFits ((o.G.fam τ).clsρ c f) (p f) (ω f) κ) :
    ∃ k' : h2q3nmrKT C o.G o.sel τ c p ω,
      h2q3nmrKW C o.G o.sel τ c p ω k' = (List.finRange o.F).flatMap fun f => h2Q3NKeyW _ (k f) := by
  have : ∀ f, ∃ o' : Option {κ : UnitAct.RawKey ((o.G.fam τ).U f) //
      (o.act τ c f).KeyFits ((o.G.fam τ).clsρ c f) (p f) (ω f) κ}, o'.map Subtype.val = k f := by
    intro f
    rcases hkf : k f with _ | κ
    · exact ⟨none, rfl⟩
    · exact ⟨some ⟨κ, hk f κ hkf⟩, rfl⟩
  choose k' hk' using this
  refine ⟨k', ?_⟩
  unfold h2q3nmrKW
  simp only [hk']

/-- The key words of a fixed routed group, as a set. -/
theorem h2q3nkk_kset_eq {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (o : H2Q3NObj C x hp) (τ : Fin o.T) (c : (o.G.fam τ).Cls)
    (hv : (o.G.fam τ).ValidCls o.D.anchor c)
    (p : ∀ f, (o.act τ c f).Pre) (ω : ∀ f, Word ((o.G.fam τ).U f).n) (t : ℕ) :
    h2Q3NKSet o (h2Q3NDescW o.F t τ.val (h2Q3ClsCode _ c) (fun f => ((p f).val : ℤ))
      (fun f => (h2Q3WordCode (ω f) : ℤ))) =
    Set.range (h2q3nmrKW C o.G o.sel τ c p ω) := by
  ext kw
  constructor
  · rintro ⟨t', τ', c', p', ω', k, ⟨hv', he⟩, hk, rfl⟩
    obtain ⟨e1, e2, e3, e4, e5⟩ := h2q3nmr_desc_inj he
    have hτ : τ = τ' := Fin.ext e2
    subst hτ
    have hcc : c = c' := h2q3nmr_cls_inj _ _ _ e3
    subst hcc
    have hp1 : p = p' := funext fun f => Fin.ext (by simpa using congrFun e4 f)
    have hω1 : ω = ω' := funext fun f => h2q3m5_code_inj (by simpa using congrFun e5 f)
    subst hp1 hω1
    exact h2q3nkk_toKT o τ c p ω k hk
  · rintro ⟨k, rfl⟩
    refine ⟨t, τ, c, p, ω, fun f => (k f).map Subtype.val, ⟨hv, rfl⟩, fun f κ h => ?_, rfl⟩
    rcases hkf : k f with _ | ⟨κ', hκ'⟩
    · simp [hkf] at h
    · simp only [hkf, Option.map_some, Option.some.injEq] at h
      subst h; exact hκ'

/-- The key count of a routed group is the key count of its group of the owner system. -/
theorem h2q3nkk_kcnt {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (o : H2Q3NObj C x hp) (hreq : ∀ z, o.D.request z < o.D.tags) (τ : Fin o.T)
    (c : (o.G.fam τ).Cls) (hv : (o.G.fam τ).ValidCls o.D.anchor c)
    (p : ∀ f, (o.act τ c f).Pre) (ω : ∀ f, Word ((o.G.fam τ).U f).n)
    (hω : ∀ f, ω f ∈ (o.smp τ c f (p f)).toFinset) (t : Fin o.D.tags) :
    h2Q3NKCnt o (h2Q3NDescW o.F t.val τ.val (h2Q3ClsCode _ c) (fun f => ((p f).val : ℤ))
      (fun f => (h2Q3WordCode (ω f) : ℤ))) =
    Fintype.card ((ownerSys C o.G o.sel o.smp hreq).K
      (h2q3nmrMk C o.G o.sel o.smp hreq τ c hv (h2q3nmrU C o.G o.sel o.smp τ c p ω hω) t)) := by
  unfold h2Q3NKCnt
  rw [h2q3nkk_kset_eq o τ c hv p ω t.val]
  have hinj := h2q3nmr_KW_inj C o.G o.sel τ c p ω
  rw [← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ]
  exact (Nat.card_congr (h2q3nmrKE C o.G o.sel o.smp hreq τ c hv p ω hω t).symm).trans
    (Nat.card_eq_fintype_card)

open Classical in
/-- The key count of a routed group is at most the product of the unit option counts. -/
theorem h2q3nkk_kcnt_le {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (o : H2Q3NObj C x hp) (hreq : ∀ z, o.D.request z < o.D.tags) (τ : Fin o.T)
    (c : (o.G.fam τ).Cls) (hv : (o.G.fam τ).ValidCls o.D.anchor c)
    (p : ∀ f, (o.act τ c f).Pre) (ω : ∀ f, Word ((o.G.fam τ).U f).n)
    (hω : ∀ f, ω f ∈ (o.smp τ c f (p f)).toFinset) (t : Fin o.D.tags) :
    h2Q3NKCnt o (h2Q3NDescW o.F t.val τ.val (h2Q3ClsCode _ c) (fun f => ((p f).val : ℤ))
      (fun f => (h2Q3WordCode (ω f) : ℤ))) ≤ ∏ f, (2^((o.G.fam τ).U f).n+1) := by
  have hfin : (h2Q3NKSet o (h2Q3NDescW o.F t.val τ.val (h2Q3ClsCode _ c)
      (fun f => ((p f).val : ℤ)) (fun f => (h2Q3WordCode (ω f) : ℤ)))).Finite := by
    rw [h2q3nkk_kset_eq o τ c hv p ω t.val]
    have : Finite (h2q3nmrKT C o.G o.sel τ c p ω) :=
      Finite.of_equiv _ (h2q3nmrKE C o.G o.sel o.smp hreq τ c hv p ω hω t)
    exact Set.finite_range _
  set kl := hfin.toFinset.toList with hkl
  have hnd : kl.Nodup := Finset.nodup_toList _
  have hmem : ∀ kw, kw ∈ kl ↔ ∃ k : ∀ f, Option (UnitAct.RawKey ((o.G.fam τ).U f)),
      (∀ f κ, k f = some κ → (o.act τ c f).KeyFits ((o.G.fam τ).clsρ c f) (p f) (ω f) κ) ∧
      kw = (List.finRange o.F).flatMap fun f => h2Q3NKeyW _ (k f) := by
    intro kw
    rw [hkl, Finset.mem_toList, Set.Finite.mem_toFinset, h2q3nkk_kset_eq o τ c hv p ω t.val]
    constructor
    · rintro ⟨k, rfl⟩
      refine ⟨fun f => (k f).map Subtype.val, fun f κ h => ?_, rfl⟩
      rcases hkf : k f with _ | ⟨κ', hκ'⟩
      · simp [hkf] at h
      · simp only [hkf, Option.map_some, Option.some.injEq] at h
        subst h; exact hκ'
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨k', hk'⟩ := h2q3nkk_toKT o τ c p ω k hk
      exact ⟨k', hk'⟩
  have h1 := h2q3nsm_keys_le (o.G.fam τ) (fun f => o.act τ c f)
    (fun f => (o.G.fam τ).clsρ c f) p ω kl hnd hmem
  have h2 : kl.length = h2Q3NKCnt o (h2Q3NDescW o.F t.val τ.val (h2Q3ClsCode _ c)
      (fun f => ((p f).val : ℤ)) (fun f => (h2Q3WordCode (ω f) : ℤ))) := by
    unfold h2Q3NKCnt
    rw [Set.ncard_eq_toFinset_card _ hfin, ← List.toFinset_card_of_nodup hnd, hkl,
      Finset.toList_toFinset]
  rw [← h2]; exact h1

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersKeyKLink` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Owners keys kit: the records are routed groups; atoms
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- The data of a record of `H2Q3NGObj`: a routed group with its key count. -/
theorem h2q3nkk_sdata {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ}
    {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} (k : H2Q3NGObj C x hp)
    (hRec : k.Rec Q Nb M ε ps lim hn source plan b hb mem live) :
    ∃ hreq : ∀ z, k.o.D.request z < k.o.D.tags, ∀ s : Fin k.ng,
      ∃ (τ : Fin k.o.T) (c : (k.o.G.fam τ).Cls) (hv : (k.o.G.fam τ).ValidCls k.o.D.anchor c)
        (p : ∀ f, (k.o.act τ c f).Pre) (ω : ∀ f, Word ((k.o.G.fam τ).U f).n)
        (hω : ∀ f, ω f ∈ (k.o.smp τ c f (p f)).toFinset) (t : Fin k.o.D.tags),
        k.gd s = h2Q3NDescW k.o.F t.val τ.val (h2Q3ClsCode _ c) (fun f => ((p f).val : ℤ))
          (fun f => (h2Q3WordCode (ω f) : ℤ)) ∧
        ∀ z, s ∈ k.rl z → k.o.tau z = τ ∧ k.o.D.request z = t.val ∧
          ∀ f, (k.o.act τ c f).prefixIdx (k.o.G.qword τ (k.o.D.query z) f) = some (p f) ∧
            (k.o.act τ c f).RouteOK ((k.o.G.fam τ).clsρ c f) (p f)
              (k.o.G.qword τ (k.o.D.query z) f) (ω f) := by
  obtain ⟨ho, hr0, hSeg, hspan, hr1, hgdIn, hgdSeg, hlen, hmono, hrOffIn, hrl, hall, hcnt⟩ := hRec
  obtain ⟨hreq, hsmp⟩ := h2q3nmr_ho_facts C Q Nb M ε ps lim hn source plan b hb mem live k.o ho
  refine ⟨hreq, fun s => ?_⟩
  have hR : ∀ z e, (∃ s ∈ k.rl z, k.gd s = e) ↔ h2Q3NRte k.o z e := fun z e => (hrl z).2.2.2.2 e
  obtain ⟨z0, hz0⟩ := hall s
  obtain ⟨c0, hv0, p0, ω0, he0, hf0⟩ := (hR z0 (k.gd s)).1 ⟨s, hz0, rfl⟩
  have hr0 := (hR z0 _).1 ⟨s, hz0, rfl⟩
  rw [he0] at hr0
  have hgd : k.gd s = h2Q3NDescW k.o.F (k.o.D.request z0) (k.o.tau z0).val
      (h2Q3ClsCode _ c0) (fun f => ((p0 f).val : ℤ)) (fun f => (h2Q3WordCode (ω0 f) : ℤ)) := he0
  have htt : k.o.D.request z0 < k.o.D.tags := hreq z0
  refine ⟨k.o.tau z0, c0, hv0, p0, ω0, fun f => List.mem_toFinset.2 (hf0 f).2.1,
    ⟨k.o.D.request z0, htt⟩, hgd, fun z hz => ?_⟩
  have hr : h2Q3NRte k.o z _ := (hR z _).1 ⟨s, hz, hgd⟩
  obtain ⟨h1, h2, -, hc⟩ := h2q3nmr_rte_inv k.o z (k.o.tau z0) c0 p0 ω0 (k.o.D.request z0) hr
  exact ⟨h1, h2, fun f => ⟨(hc f).1, (hc f).2.2⟩⟩

/-- The records are routed groups of the explicit owner, with the same key counts. -/
theorem h2q3nkk_link {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ}
    {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} (k : H2Q3NGObj C x hp)
    (hRec : k.Rec Q Nb M ε ps lim hn source plan b hb mem live) :
    ∃ hreq : ∀ z, k.o.D.request z < k.o.D.tags,
      ∃ gs : Fin k.ng → Fin (h2Q3Owner C k.o.G k.o.sel k.o.smp hreq k.o.entC).groups,
        Function.Injective gs ∧
        (∀ s, h2Q3NKCnt k.o (k.gd s) =
          (h2Q3Owner C k.o.G k.o.sel k.o.smp hreq k.o.entC).keys (gs s)) ∧
        (∀ s, 1 ≤ (h2Q3Owner C k.o.G k.o.sel k.o.smp hreq k.o.entC).rows (gs s)) := by
  classical
  obtain ⟨hreq, hd⟩ := h2q3nkk_sdata k hRec
  obtain ⟨-, -, -, -, -, -, -, -, hmono, -, -, hall, -⟩ := hRec
  refine ⟨hreq, ?_⟩
  choose τs cs hvs ps' ωs hωs ts hgd hrt using hd
  set S := ownerSys C k.o.G k.o.sel k.o.smp hreq with hS
  let m : Fin k.ng → S.G := fun s => h2q3nmrMk C k.o.G k.o.sel k.o.smp hreq (τs s) (cs s) (hvs s)
    (h2q3nmrU C k.o.G k.o.sel k.o.smp (τs s) (cs s) (ps' s) (ωs s) (hωs s)) (ts s)
  have hmd : ∀ s, h2q3nmrDesc C k.o.G k.o.sel k.o.smp hreq (m s) = k.gd s := by
    intro s
    rw [hgd s]
    exact h2q3nmr_desc_mk C k.o.G k.o.sel k.o.smp hreq _ _ _ _ _
  have hminj : Function.Injective m := fun s s' h => by
    have : k.gd s = k.gd s' := by rw [← hmd s, ← hmd s', h]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hl | hl
    · exact absurd this (ne_of_lt (hmono s s' hl))
    · exact absurd this.symm (ne_of_lt (hmono s' s hl))
  have hfwd : ∀ z s, s ∈ k.rl z → m s ∈ S.route z := by
    intro z s hz
    obtain ⟨h1, h2, h3⟩ := hrt s z hz
    refine (h2q3nmr_route_mk C k.o.G k.o.sel k.o.smp hreq z _ _ _ _ _).2 ⟨h1, h2.symm, fun f => ?_⟩
    exact ⟨ps' s f, ωs s f, hωs s f, rfl, (h3 f).1, (h3 f).2⟩
  set O := h2Q3Owner C k.o.G k.o.sel k.o.smp hreq k.o.entC with hO
  refine ⟨fun s => Fintype.equivFin S.G (m s), fun s s' h =>
    hminj ((Fintype.equivFin S.G).injective h), fun s => ?_, fun s => ?_⟩
  · have hk : O.keys (Fintype.equivFin S.G (m s)) = Fintype.card (S.K (m s)) :=
      h2q3nmr_to_keys S (h2Q3EntryFn C k.o.G k.o.sel k.o.smp hreq k.o.entC) (fun g => g.2.val) (m s)
    rw [hk, hgd s]
    exact h2q3nkk_kcnt k.o hreq (τs s) (cs s) (hvs s) (ps' s) (ωs s) (hωs s) (ts s)
  · obtain ⟨z, hz⟩ := hall s
    unfold H2MOwner.rows
    refine Finset.card_pos.2 ⟨_, Finset.mem_image_of_mem _ (a := z) ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (h2q3nmr_to_route S (h2Q3EntryFn C k.o.G k.o.sel k.o.smp hreq k.o.entC)
      (fun g => g.2.val) z _).2 ⟨m s, hfwd z s hz, rfl⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersKeyKAtoms` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Owners keys kit: the atomic bounds of a record
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem h2q3nkk_kcnt_le2 {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ}
    {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} (k : H2Q3NGObj C x hp)
    (hRec : k.Rec Q Nb M ε ps lim hn source plan b hb mem live) (s : Fin k.ng) :
    h2Q3NKCnt k.o (k.gd s) ≤ 2^(2*h2QSites x hp) := by
  obtain ⟨hreq, hd⟩ := h2q3nkk_sdata k hRec
  obtain ⟨τ, c, hv, p, ω, hω, t, hgd, -⟩ := hd s
  obtain ⟨hF, hcap, -, hsum, -⟩ := h2q3nsm_base_facts k.o hRec.1
  rw [hgd]
  refine (h2q3nkk_kcnt_le k.o hreq τ c hv p ω hω t).trans ?_
  have h2 : ∏ f : Fin k.o.F, (2^((k.o.G.fam τ).U f).n+1) ≤
      ∏ f : Fin k.o.F, 2^(((k.o.G.fam τ).U f).n+1) :=
    Finset.prod_le_prod' fun f _ => by
      rw [pow_succ]; have := Nat.one_le_two_pow (n := ((k.o.G.fam τ).U f).n); omega
  refine h2.trans ?_
  rw [Finset.prod_pow_eq_pow_sum]
  apply Nat.pow_le_pow_right (by norm_num)
  rw [Finset.sum_add_distrib, hsum τ]
  simp
  have := hcap.1
  omega

/-- The atomic bounds of a keys-kit record. -/
theorem h2q3nkk_atoms {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ}
    {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} (k : H2Q3NGObj C x hp)
    (h : k.Rec Q Nb M ε ps lim hn source plan b hb mem live) :
    let S := h2QSites x hp
    let ℓ := C.g.sizes.length
    let W := h2Q3SW ℓ S
    0 < k.o.F ∧ k.o.F ≤ S ∧ 0 < k.o.T ∧ k.o.L+1 ≤ ℓ ∧ k.o.T ≤ x.n+S+1 ∧
    k.o.nmax+2 ≤ (x.n+2)*W ∧ (∀ τ f, ((k.o.G.fam τ).U f).n ≤ S) ∧
    k.ng ≤ ∑ z, (k.rl z).length ∧ (∑ z, (k.rl z).length) ≤ polyBound 64 32 [x.n] ∧
    (∀ s, h2Q3NKCnt k.o (k.gd s) ≤ 2^(2*S)) := by
  intro S ℓ W
  have hh := h
  obtain ⟨ho, -, -, -, -, -, -, -, -, -, -, hsurj, hP⟩ := h
  obtain ⟨hF, hcap, hT, hsum, hLn⟩ := h2q3nsm_base_facts k.o ho
  have hτ0 : Fin k.o.T := ⟨0, hT⟩
  have hLℓ : k.o.L+1 ≤ ℓ := by
    have := (hcap.2 hτ0).1
    rwa [(hLn hτ0).1] at this
  have hcap2 := (hcap.2 hτ0).2
  rw [(hLn hτ0).2, (hLn hτ0).1] at hcap2
  have hexp : 1 ≤ k.o.F*(k.o.L+1) := Nat.mul_pos hF (Nat.succ_pos _)
  have hpow : k.o.nmax+1 ≤ (k.o.nmax+1)^(k.o.F*(k.o.L+1)) := by
    calc k.o.nmax+1 = (k.o.nmax+1)^1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) hexp
  have hT1 : k.o.T ≤ x.n+S+1 := by
    calc k.o.T = k.o.T*1 := (mul_one _).symm
      _ ≤ k.o.T*(k.o.nmax+1)^(k.o.F*(k.o.L+1)) := Nat.mul_le_mul_left _
          (Nat.one_le_pow _ _ (by omega))
      _ ≤ _ := hcap2
  have hnm : k.o.nmax+1 ≤ x.n+S+1 := by
    calc k.o.nmax+1 ≤ (k.o.nmax+1)^(k.o.F*(k.o.L+1)) := hpow
      _ ≤ k.o.T*(k.o.nmax+1)^(k.o.F*(k.o.L+1)) := Nat.le_mul_of_pos_left _ hT
      _ ≤ _ := hcap2
  have hW1 : S+1 ≤ W := by
    have h1 : S < 2^S := Nat.lt_two_pow_self
    have h2 : 2^S ≤ 128*(ℓ+2)*2^S := Nat.le_mul_of_pos_left _ (by omega : 0 < 128*(ℓ+2))
    show S+1 ≤ 128*(ℓ+2)*2^S
    omega
  refine ⟨hF, hcap.1, hT, hLℓ, hT1, ?_, ?_, h2q3nsm_ng_le k.rl hsurj, hP, ?_⟩
  · calc k.o.nmax+2 ≤ x.n+S+2 := by omega
      _ ≤ (x.n+2)*(S+1) := by nlinarith
      _ ≤ (x.n+2)*W := Nat.mul_le_mul_left _ hW1
  · intro τ f
    have hs := hsum τ
    show _ ≤ h2QSites x hp
    rw [← hs]
    exact Finset.single_le_sum (f := fun f => ((k.o.G.fam τ).U f).n) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ f)
  · exact fun s => h2q3nkk_kcnt_le2 k hh s

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersKeyKNum` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Owners keys kit caps: numeric bounds of the work and the cells
-/

namespace APSPResearch
namespace Frontier

noncomputable section

theorem h2q3nkk_T_num (n S F T W : ℕ) (hW : 128 ≤ W) (hS : S+1 ≤ W) (hF : F ≤ S)
    (hT : T ≤ n+S+1) : T*(S+F+1)+1 ≤ (n+2)*W^3 := by
  have hT' : T ≤ (n+2)*W := by nlinarith
  have : S+F+1 ≤ 2*W := by omega
  calc T*(S+F+1)+1 ≤ ((n+2)*W)*(2*W)+1 := by
        have := Nat.mul_le_mul hT' this; omega
    _ ≤ (n+2)*W^3 := by
        obtain ⟨a, ha⟩ : ∃ a, a = (n+2)*W*W := ⟨_, rfl⟩
        have ha1 : 1 ≤ a := by
          rw [ha]; exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
        have e1 : ((n+2)*W)*(2*W)+1 = 2*a+1 := by rw [ha]; ring
        have e2 : (n+2)*W^3 = a*W := by rw [ha]; ring
        rw [e1, e2]
        have : a*128 ≤ a*W := Nat.mul_le_mul_left _ hW
        omega

theorem h2q3nkk_work_num {ng : ℕ} (kc : Fin ng → ℕ)
    (n P S F T L ℓ W Ctx : ℕ)
    (hW : 128 ≤ W) (hS : S+1 ≤ W) (hl : ℓ+2 ≤ W) (h2 : 2^S ≤ W) (hF : F ≤ S) (hL : L+1 ≤ ℓ)
    (hT : T ≤ n+S+1) (hng : ng ≤ P) (hkc : ∀ s, kc s ≤ 2^(2*S)) (hCtx : Ctx ≤ 2*((n+2)*W^8)) :
    ∑ s, (Ctx+(kc s+1)*(2*F+1)*(S+1)*(L+2)) + T*(S+F+1)+1 ≤ (n+2)*(P+1)*W^10 := by
  have hW1 : 1 ≤ W := by omega
  have hk2 : ∀ s, kc s ≤ W^2 := fun s => (hkc s).trans (by
    rw [pow_mul']; exact Nat.pow_le_pow_left h2 _)
  have hterm : ∀ s, Ctx+(kc s+1)*(2*F+1)*(S+1)*(L+2) ≤ (n+2)*W^9 := by
    intro s
    have e1 : kc s+1 ≤ 2*W^2 := by
      have : 1 ≤ W^2 := Nat.one_le_pow _ _ hW1
      have := hk2 s; omega
    have e2 : 2*F+1 ≤ 2*W := by omega
    have e3 : S+1 ≤ W := hS
    have e4 : L+2 ≤ W := by omega
    have e5 : (kc s+1)*(2*F+1)*(S+1)*(L+2) ≤ (2*W^2)*(2*W)*W*W :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul e1 e2) e3) e4
    have e6 : (2*W^2)*(2*W)*W*W = 4*W^5 := by ring
    have e7 : 4*W^5 ≤ (n+2)*W^8 := by
      have h4 : 4 ≤ W^3 := by
        calc 4 ≤ 128 := by norm_num
          _ ≤ W := hW
          _ ≤ W^3 := by
            calc W = W^1 := (pow_one _).symm
              _ ≤ W^3 := Nat.pow_le_pow_right hW1 (by norm_num)
      have : W^8 = W^3*W^5 := by ring
      calc 4*W^5 ≤ W^3*W^5 := Nat.mul_le_mul_right _ h4
        _ = W^8 := this.symm
        _ ≤ (n+2)*W^8 := Nat.le_mul_of_pos_left _ (by omega)
    have e8 : 3*((n+2)*W^8) ≤ (n+2)*W^9 := by
      have : (n+2)*W^9 = W*((n+2)*W^8) := by ring
      rw [this]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  have hsum : ∑ s, (Ctx+(kc s+1)*(2*F+1)*(S+1)*(L+2)) ≤ P*((n+2)*W^9) :=
    calc ∑ s, (Ctx+(kc s+1)*(2*F+1)*(S+1)*(L+2)) ≤ ∑ _s : Fin ng, (n+2)*W^9 :=
          Finset.sum_le_sum fun s _ => hterm s
      _ = ng*((n+2)*W^9) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hng
  have hT3 := h2q3nkk_T_num n S F T W hW hS hF hT
  have e9 : (n+2)*W^3 ≤ (n+2)*W^9 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hW1 (by norm_num))
  have e10 : (n+2)*(P+1)*W^9 ≤ (n+2)*(P+1)*W^10 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hW1 (by norm_num))
  calc _ ≤ P*((n+2)*W^9) + (n+2)*W^9 := by omega
    _ = (n+2)*(P+1)*W^9 := by ring
    _ ≤ _ := e10

theorem h2q3nkk_cells_num {ng : ℕ} (kc : Fin ng → ℕ)
    (n P S F T L ℓ W : ℕ)
    (hW : 128 ≤ W) (hS : S+1 ≤ W) (hl : ℓ+2 ≤ W) (h2 : 2^S ≤ W) (hF : F ≤ S) (hL : L+1 ≤ ℓ)
    (hT : T ≤ n+S+1) (hng : ng ≤ P) (hkc : ∀ s, kc s ≤ 2^(2*S)) :
    (10+T*F)+5*ng+(F*(L+1)+(11+3*(L+1))+(S+L+8)+F*(2*2^S+4)+16)+
      ∑ s, ((2+2*F)+kc s*(2*F))+16 ≤ (n+2)*(P+1)*W^10 := by
  set X := (n+2)*(P+1) with hX
  have hW1 : 1 ≤ W := by omega
  have hk2 : ∀ s, kc s ≤ W^2 := fun s => (hkc s).trans (by
    rw [pow_mul']; exact Nat.pow_le_pow_left h2 _)
  have hn : n+2 ≤ X := by
    rw [hX]; calc n+2 = (n+2)*1 := (mul_one _).symm
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  have hPP : P+1 ≤ X := by
    rw [hX]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hX1 : 1 ≤ X := by omega
  have hsum : ∑ s, ((2+2*F)+kc s*(2*F)) ≤ P*(3*W^3) := by
    have : ∀ s, (2+2*F)+kc s*(2*F) ≤ 3*W^3 := fun s => by
      have a1 : 2+2*F ≤ 2*W := by omega
      have a2 : kc s*(2*F) ≤ W^2*(2*W) := Nat.mul_le_mul (hk2 s) (by omega)
      have a3 : 2*W ≤ W^3 := by
        have : W^3 = W*(W*W) := by ring
        rw [this]; nlinarith
      have a4 : W^2*(2*W) ≤ 2*W^3 := by
        have : W^2*(2*W) = 2*W^3 := by ring
        omega
      omega
    calc ∑ s, ((2+2*F)+kc s*(2*F)) ≤ ∑ _s : Fin ng, (3*W^3) :=
          Finset.sum_le_sum fun s _ => this s
      _ = ng*(3*W^3) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hng
  have hTF : T*F ≤ X*W^2 := by
    have : T ≤ X*W := by
      calc T ≤ n+S+1 := hT
        _ ≤ (n+2)*W := by nlinarith
        _ ≤ X*W := Nat.mul_le_mul_right _ hn
    calc T*F ≤ (X*W)*W := Nat.mul_le_mul this (by omega)
      _ = X*W^2 := by ring
  have hws : F*(L+1)+(11+3*(L+1))+(S+L+8)+F*(2*2^S+4)+16 ≤ 100*W^2 := by
    have b1 : F*(L+1) ≤ W*W := Nat.mul_le_mul (by omega) (by omega)
    have b2 : F*(2*2^S+4) ≤ W*(3*W) := Nat.mul_le_mul (by omega) (by omega)
    have b3 : 1 ≤ W*W := Nat.mul_pos (by omega) (by omega)
    have b4 : W ≤ W*W := Nat.le_mul_of_pos_left _ (by omega)
    have : 100*W^2 = 100*(W*W) := by ring
    rw [this]
    nlinarith
  have e1 : X*W^2 ≤ X*W^10 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hW1 (by norm_num))
  have e2 : P*(3*W^3) ≤ X*W^4 := by
    have h2W : 3*W^3 ≤ W^4 := by
      have : W^4 = W*W^3 := by ring
      rw [this]; exact Nat.mul_le_mul_right _ (by omega)
    calc P*(3*W^3) ≤ P*W^4 := Nat.mul_le_mul_left _ h2W
      _ ≤ X*W^4 := Nat.mul_le_mul (by omega) le_rfl
  have e3 : X*W^4 ≤ X*W^10 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hW1 (by norm_num))
  have e4 : 100*W^2 ≤ 100*(X*W^2) := by
    calc 100*W^2 = 100*(1*W^2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hX1)
  have e5 : 5*ng ≤ 5*P := by omega
  have e6 : 10+5*P+16 ≤ 31*X := by omega
  have e7 : 31*X ≤ 31*(X*W^2) := by
    calc 31*X = 31*(X*1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ hW1))
  have e8 : 131*(X*W^2)+ X*W^4 + X*W^2 ≤ X*W^10 := by
    have h2' : X*W^2 ≤ X*W^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hW1 (by norm_num))
    have h4 : 134 ≤ W^2 := by
      calc 134 ≤ 128*128 := by norm_num
        _ ≤ W*W := Nat.mul_le_mul hW hW
        _ = W^2 := by ring
    have : X*W^10 = (X*W^8)*W^2 := by ring
    have h5 : X*W^4 ≤ X*W^8 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hW1 (by norm_num))
    have h6 : 134*(X*W^8) ≤ X*W^10 := by
      rw [this, mul_comm 134]; exact Nat.mul_le_mul_left _ h4
    have h7 : X*W^2 ≤ X*W^8 := h2'.trans h5
    omega
  omega

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersKeyKCaps` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Proof of `h2q3nkey_caps`
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

theorem h2q3nkey_caps_done : type_of% @h2q3nkey_caps := by
  intro C Q Nb M ε ps
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = C.g.sizes.length := ⟨_, rfl⟩
  obtain ⟨OW, hOW⟩ : ∃ OW, OW = h2Q3SOwnW C := ⟨_, rfl⟩
  refine ⟨200+OW+(ℓ+56)*(ℓ+40), 700+12*ℓ, ?_⟩
  intro lim x _ hp hn source plan b hb mem live kk hRec
  have hat := h2q3nkk_atoms kk hRec
  dsimp only at hat
  rw [← hℓ] at hat
  obtain ⟨hF0, hFS, hT0, hL, hT1, hnm, hnS, hng, hP, hkc⟩ := hat
  obtain ⟨W, hWd⟩ : ∃ W, W = h2Q3SW ℓ (h2QSites x hp) := ⟨_, rfl⟩
  rw [← hWd] at hnm
  have hWe : W = 128*(ℓ+2)*2^(h2QSites x hp) := hWd
  have hW1 : 128 ≤ W := by rw [hWd]; exact h2Q3SW_ge _ _
  have hS1 : h2QSites x hp+1 ≤ W := by
    have h1 : h2QSites x hp < 2^(h2QSites x hp) := Nat.lt_two_pow_self
    have h2 : 2^(h2QSites x hp) ≤ 128*(ℓ+2)*2^(h2QSites x hp) :=
      Nat.le_mul_of_pos_left _ (by omega : 0 < 128*(ℓ+2))
    rw [hWe]; omega
  have hl : ℓ+2 ≤ W := by
    have h1 : 1 ≤ 2^(h2QSites x hp) := Nat.one_le_two_pow
    rw [hWe]
    calc ℓ+2 ≤ 128*(ℓ+2) := by omega
      _ = 128*(ℓ+2)*1 := (mul_one _).symm
      _ ≤ _ := Nat.mul_le_mul_left _ h1
  have h2 : 2^(h2QSites x hp) ≤ W := by
    rw [hWe]; exact Nat.le_mul_of_pos_left _ (by omega : 0 < 128*(ℓ+2))
  have hctx : h2Q3NCtxW kk.o ≤ (x.n+2)*W^8 := by
    unfold h2Q3NCtxW
    exact h2q3nsm_ctx_le hW1 hS1 hl hFS hL hnm
  have hwork : h2Q3NKeyWork kk ≤ (x.n+2)*((∑ z, (kk.rl z).length)+1)*W^10 := by
    unfold h2Q3NKeyWork
    have hU : h2Q3NKUnitW kk.o ≤ (x.n+2)*W^8 := by
      unfold h2Q3NKUnitW
      refine Finset.sup_le fun τ _ => ?_
      have hn : ∀ f, ((kk.o.G.fam τ).U f).n ≤ h2QSites x hp := fun f => hnS τ f
      have hf : ∀ f : Fin kk.o.F, (2^((kk.o.G.fam τ).U f).n+1)*(((kk.o.G.fam τ).U f).n+1)*(kk.o.L+2)
          ≤ W^4 := fun f => by
        have a1 : 2^((kk.o.G.fam τ).U f).n ≤ W :=
          (Nat.pow_le_pow_right (by norm_num) (hn f)).trans h2
        have a2 : ((kk.o.G.fam τ).U f).n+1 ≤ W := by have := hn f; omega
        have a3 : kk.o.L+2 ≤ W := by omega
        calc _ ≤ (2*W)*W*W := Nat.mul_le_mul (Nat.mul_le_mul (by omega) a2) a3
          _ ≤ W^4 := by
            have : 2 ≤ W := by omega
            calc (2*W)*W*W = 2*W^3 := by ring
              _ ≤ W*W^3 := Nat.mul_le_mul_right _ this
              _ = W^4 := by ring
      calc ∑ f : Fin kk.o.F, (2^((kk.o.G.fam τ).U f).n+1)*(((kk.o.G.fam τ).U f).n+1)*(kk.o.L+2)
          ≤ ∑ _f : Fin kk.o.F, W^4 := Finset.sum_le_sum fun f _ => hf f
        _ = kk.o.F*W^4 := by simp
        _ ≤ W*W^4 := Nat.mul_le_mul_right _ (by omega)
        _ = W^5 := by ring
        _ ≤ W^8 := Nat.pow_le_pow_right (by omega) (by norm_num)
        _ ≤ (x.n+2)*W^8 := Nat.le_mul_of_pos_left _ (by omega)
    have hctx2 : h2Q3NKRecW kk.o ≤ 2*((x.n+2)*W^8) := by
      have : h2Q3NKRecW kk.o = h2Q3NCtxW kk.o+h2Q3NKUnitW kk.o := rfl
      omega
    exact h2q3nkk_work_num (fun s => h2Q3NKCnt kk.o (kk.gd s)) x.n _ (h2QSites x hp) kk.o.F
      kk.o.T kk.o.L ℓ W _ hW1 hS1 hl h2 hFS hL hT1 hng hkc hctx2
  have hcells : h2Q3NKeyCells kk ≤ (x.n+2)*((∑ z, (kk.rl z).length)+1)*W^10 := by
    unfold h2Q3NKeyCells h2Q3NKWs h2Q3SCtxW
    exact h2q3nkk_cells_num (fun s => h2Q3NKCnt kk.o (kk.gd s)) x.n _ (h2QSites x hp) kk.o.F
      kk.o.T kk.o.L ℓ W hW1 hS1 hl h2 hFS hL hT1 hng hkc
  have hQ := h2q3nsm_Q_pos (foldedScratchOracleTask.pars x)
  have pbn := h2q3nsm_pb_n x
  have pbP := h2q3nsm_pb_P x (∑ z, (kk.rl z).length) hP
  have pbW : h2q3nsmPB ((foldedScratchOracleTask.pars x).map (·+1)).prod (ℓ+56) 12 W := by
    rw [hWd]; exact h2q3nsm_pb_W x hp ℓ
  have pbZ := h2q3nsmPB_mul (h2q3nsmPB_mul pbn pbP) (h2q3nsmPB_pow 10 pbW)
  have hb40 : (ℓ+56)*40 ≤ (ℓ+56)*(ℓ+40) := Nat.mul_le_mul_left _ (by omega)
  have hs1 : 1+65+(ℓ+56)*10 ≤ 200+OW+(ℓ+56)*(ℓ+40) := by omega
  have hk1 : 1+32+12*10 ≤ 700+12*ℓ := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact h2q3nsmPB_poly _ _ _ _ (h2q3nsmPB_mono hQ hs1 hk1 (h2q3nsmPB_le hwork pbZ))
  · exact h2q3nsmPB_poly _ _ _ _ (h2q3nsmPB_mono hQ hs1 hk1 (h2q3nsmPB_le hcells pbZ))
  · intro hT
    have hL1 : kk.o.L+1 ≤ ℓ := hL
    let U₀ : UnitSpec := ⟨h2QSites x hp, 0, kk.o.L, fun _ => 0, rfl, fun _ _ _ => le_rfl, le_rfl,
      Nat.zero_le _⟩
    have hw : h2Q3SUnitWord (h2QSites x hp) kk.o.L ≤ W^(ℓ+23) := by
      rw [hWd]; exact h2Q3SW_word U₀ ℓ (h2QSites x hp) le_rfl hL1
    have hOW1 : h2Q3SOwnW C ≤ 2^OW := by
      rw [← hOW]; exact (Nat.lt_two_pow_self).le
    have pbO : h2q3nsmPB ((foldedScratchOracleTask.pars x).map (·+1)).prod OW 0
        (h2Q3SOwnW C) := by
      unfold h2q3nsmPB; simpa using hOW1
    have := h2q3nsmPB_mul pbO (h2q3nsmPB_pow (ℓ+23) pbW)
    refine h2q3nsmPB_poly _ _ _ _ (h2q3nsmPB_mono hQ ?_ ?_
      (h2q3nsmPB_le (Nat.mul_le_mul_left _ hw) this))
    · have hb23 : (ℓ+56)*(ℓ+23) ≤ (ℓ+56)*(ℓ+40) := Nat.mul_le_mul_left _ (by omega)
      omega
    · omega
  · have e : (x.n+2)*(h2QSites x hp+1) = x.n*h2QSites x hp+x.n+2*h2QSites x hp+2 := by ring
    have e0 := Nat.zero_le (x.n*h2QSites x hp)
    have h7 : x.n+h2QSites x hp+2 ≤ (x.n+2)*(h2QSites x hp+1) := by omega
    have h8 : x.n+h2QSites x hp+2 ≤ (x.n+2)*W := h7.trans (Nat.mul_le_mul_left _ hS1)
    have h6 : (x.n+h2QSites x hp+2)^2 ≤ ((x.n+2)*W)^2 := Nat.pow_le_pow_left h8 2
    have := h2q3nsmPB_pow 2 (h2q3nsmPB_mul pbn pbW)
    refine h2q3nsmPB_poly _ _ _ _ (h2q3nsmPB_mono hQ ?_ ?_ (h2q3nsmPB_le h6 this))
    · omega
    · omega

end

end Frontier
end APSPResearch
#print axioms APSPResearch.Frontier.h2q3nkey_caps_done

end

/-! ### merged from `FrontierH2_Q3_OwnersKeyKFacts` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Owners keys kit cost: regular-set facts and the coefficient bound
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem h2q3nkk_facts {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ}
    {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} (hH : H2Q3NHyp C Q M ε) (k : H2Q3NGObj C x hp)
    (hRec : k.Rec Q Nb M ε ps lim hn source plan b hb mem live)
    (hreg : h2Regular (max Q.N (max Nb M.N)) (foldedScratchOracleTask.pars x)) :
    k.o.F = Q.F ∧ k.o.G.Sized ∧ (∀ τ f, Q.Nh ≤ ((k.o.G.fam τ).U f).h) ∧
    (∀ τ, UnitMatches C (k.o.G.fam τ) k.o.D.anchor) ∧ 0 < k.o.D.cols ∧
    @Fintype.card k.o.D.I k.o.D.fin ≤ h2QSites x hp ∧
    (∀ hreq : ∀ z, k.o.D.request z < k.o.D.tags,
      H2MInventory M (h2Q3Owner C k.o.G k.o.sel k.o.smp hreq k.o.entC)) := by
  have hregQ : h2Regular Q.N (foldedScratchOracleTask.pars x) :=
    h2Regular_mono (le_max_left _ _) hreg
  have hregNb : h2Regular Nb (foldedScratchOracleTask.pars x) :=
    h2Regular_mono (le_trans (le_max_left _ _) (le_max_right _ _)) hreg
  obtain ⟨ho, -⟩ := hRec
  obtain ⟨-, -, -, hB, -, hPol, -, hSmp, -⟩ := ho
  obtain ⟨-, hD, -, -⟩ := hB
  obtain ⟨-, hNat, -, -, hReg⟩ := hD
  obtain ⟨hF, hS, hNh, hUM, hPack⟩ := hReg hregQ
  refine ⟨hF, hS, hNh, hUM, ?_, ?_, fun hreq => ?_⟩
  · obtain ⟨hcolsU, -⟩ := hPack
    have hpos : (0 : ℝ) < ((2 : ℝ)^(2*mid x hp : ℕ))^Q.U := by positivity
    have : (0 : ℝ) < k.o.D.cols := by linarith
    exact_mod_cast this
  · obtain ⟨ra, fra, dsc, geo, e, -⟩ := hNat
    have := @Fintype.card_congr _ _ k.o.D.fin _ e
    simp only [Fintype.card_fin] at this
    omega
  · exact h2q3nsc_inv_aux hH k.o.G hF hS hNh hUM hPack k.o.sel k.o.entC k.o.smp hPol hSmp hregNb hreq


set_option maxHeartbeats 1600000 in
theorem h2q3nkk_coef {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ}
    {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} (hH : H2Q3NHyp C Q M ε) (k : H2Q3NGObj C x hp)
    (hRec : k.Rec Q Nb M ε ps lim hn source plan b hb mem live)
    (hreg : h2Regular (max Q.N (max Nb M.N)) (foldedScratchOracleTask.pars x)) :
    ((h2Q3NCtxW k.o+h2Q3NScanW k.o+1 : ℕ) : ℝ) ≤
      h2q3nscB1 C*((h2QSites x hp : ℝ)+1)^6*
        ((2 : ℝ)^(2*mid x hp : ℕ))^((1 : ℝ)/(5*10^11)) := by
  obtain ⟨hFQ, hSz, hNh, hUM, hcols, hcard, hInv⟩ := h2q3nkk_facts hH k hRec hreg
  have hat := h2q3nkk_atoms k hRec
  dsimp only at hat
  obtain ⟨hF0, hFS, hT0, hL, hT1, hnm, hnS, hng, hP, hkc⟩ := hat
  obtain ⟨-, hε0, hε1, hFε⟩ := hH.2.2
  rw [← hFQ] at hFε
  have hm2 := h2q3nsc_two_m_le x hp
  have hY1 : (1 : ℝ) ≤ (h2QSites x hp : ℝ)+1 := by
    have : (0 : ℝ) ≤ (h2QSites x hp : ℝ) := Nat.cast_nonneg _
    linarith
  have ha1 : (1 : ℝ) ≤ (C.g.sizes.length : ℝ)+1 := by
    have : (0 : ℝ) ≤ (C.g.sizes.length : ℝ) := Nat.cast_nonneg _
    linarith
  have hDm1 : (1 : ℝ) ≤ ((2 : ℝ)^(2*mid x hp : ℕ))^((1 : ℝ)/(5*10^11)) :=
    Real.one_le_rpow (one_le_pow₀ (by norm_num)) (by positivity)
  have hτ0 : Fin k.o.T := ⟨0, hT0⟩
  obtain ⟨-, -, -, -, hLn⟩ := h2q3nsm_base_facts k.o hRec.1
  have hnmax : k.o.nmax+2 ≤ 11*(h2QSites x hp+1) := by
    have h1 := hSz.2.2.2 hτ0
    have h2 := hSz.2.1 hτ0
    rw [h2] at h1
    have := (hLn hτ0).2
    omega
  have hctx := h2q3nsc_ctx_bound k.o C.g.sizes.length hFS hL hnmax
  have hm1 : ((mid x hp : ℝ)+1) ≤ (h2QSites x hp : ℝ)+1 := by
    have : (mid x hp : ℝ) ≤ h2QSites x hp := by exact_mod_cast (by omega : mid x hp ≤ h2QSites x hp)
    linarith
  have hFY : (k.o.F : ℝ) ≤ (h2QSites x hp : ℝ)+1 := by
    have : (k.o.F : ℝ) ≤ h2QSites x hp := by exact_mod_cast hFS
    linarith
  have hunit : ∀ τ f, (25 : ℝ)^((k.o.G.fam τ).U f).n ≤
      (676*((2 : ℝ)^(3*(|(C.g.c : ℝ)|+2)))^2)*((h2QSites x hp : ℝ)+1)^4*
        ((2 : ℝ)^(2*mid x hp : ℕ))^((1 : ℝ)/(5*10^11)) := fun τ f => by
    have := h2q3nsc_unit' k.o.G hSz hUM hε1 hFε _ hm1 hFY τ f
    exact this
  have hXc0 : (0 : ℝ) ≤ 676*((2 : ℝ)^(3*(|(C.g.c : ℝ)|+2)))^2 := by positivity
  have hscan := h2q3nsc_scan_bound k.o hT0
    ((676*((2 : ℝ)^(3*(|(C.g.c : ℝ)|+2)))^2)*((h2QSites x hp : ℝ)+1)^4*
        ((2 : ℝ)^(2*mid x hp : ℕ))^((1 : ℝ)/(5*10^11)))
    ((h2QSites x hp : ℝ)+1) ((C.g.sizes.length : ℝ)+1) (by linarith) (by linarith)
    (mul_nonneg (mul_nonneg hXc0 (pow_nonneg (by linarith) _)) (by linarith)) hunit
    (fun τ f => by
      have : (((k.o.G.fam τ).U f).n : ℝ) ≤ h2QSites x hp := by exact_mod_cast hnS τ f
      linarith)
    (by have : (k.o.L : ℝ)+1 ≤ C.g.sizes.length := by exact_mod_cast hL
        linarith) hFY
  have := h2q3nsc_assemble _ _ _ _ _ _ hY1 ha1 hXc0 hDm1 hctx hscan
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]
  unfold h2q3nscB1
  exact this


end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersKeyKCost` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Proof of `h2q3nkey_cost`
-/

set_option linter.style.haveILetI false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- The record sum, abstract. -/
theorem h2q3nkk_body {ng G : ℕ} (kc : Fin ng → ℕ) (Rg Kg : Fin G → ℕ) (gs : Fin ng → Fin G)
    (hinj : Function.Injective gs) (hk : ∀ s, kc s = Kg (gs s)) (hr : ∀ s, 1 ≤ Rg (gs s))
    (hpos : ∀ s, 1 ≤ kc s) (Ctx A Z : ℕ) (hZ : Ctx+2*A ≤ Z) :
    ∑ s, (Ctx+(kc s+1)*A) ≤ Z*∑ g, Rg g*Kg g := by
  have h1 : ∀ s, Ctx+(kc s+1)*A ≤ (Rg (gs s)*Kg (gs s))*Z := by
    intro s
    have hk1 := hpos s
    have h2 : Ctx+(kc s+1)*A ≤ kc s*(Ctx+2*A) := by nlinarith
    have h3 : kc s ≤ Rg (gs s)*Kg (gs s) := by
      rw [← hk s]; exact Nat.le_mul_of_pos_left _ (hr s)
    calc Ctx+(kc s+1)*A ≤ kc s*(Ctx+2*A) := h2
      _ ≤ kc s*Z := Nat.mul_le_mul_left _ hZ
      _ ≤ (Rg (gs s)*Kg (gs s))*Z := Nat.mul_le_mul_right _ h3
  calc ∑ s, (Ctx+(kc s+1)*A) ≤ ∑ s, (Rg (gs s)*Kg (gs s))*Z :=
        Finset.sum_le_sum fun s _ => h1 s
    _ = Z*∑ s, Rg (gs s)*Kg (gs s) := by rw [← Finset.sum_mul, mul_comm]
    _ ≤ Z*∑ g, Rg g*Kg g := by
        refine Nat.mul_le_mul_left _ ?_
        rw [← Finset.sum_image (f := fun g => Rg g*Kg g) (fun a _ b _ h => hinj h)]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem h2q3nkk_A_le (F S L nmax : ℕ) :
    (2*F+1)*(S+1)*(L+2) ≤ 2*((F+1)*((F+1)*(L+2)*(nmax+2)+(S+L+2)^3)) := by
  have h1 : (S+1)*(L+2) ≤ (S+L+2)^3 := by
    have a : S+1 ≤ S+L+2 := by omega
    have b : L+2 ≤ S+L+2 := by omega
    calc (S+1)*(L+2) ≤ (S+L+2)*(S+L+2) := Nat.mul_le_mul a b
      _ = (S+L+2)^2 := by ring
      _ ≤ (S+L+2)^3 := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : (2*F+1)*((S+1)*(L+2)) ≤ 2*((F+1)*(S+L+2)^3) := by
    calc (2*F+1)*((S+1)*(L+2)) ≤ (2*(F+1))*(S+L+2)^3 := Nat.mul_le_mul (by omega) h1
      _ = _ := by ring
  have h3 : (F+1)*(S+L+2)^3 ≤ (F+1)*((F+1)*(L+2)*(nmax+2)+(S+L+2)^3) :=
    Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  calc (2*F+1)*(S+1)*(L+2) = (2*F+1)*((S+1)*(L+2)) := by ring
    _ ≤ _ := h2.trans (Nat.mul_le_mul_left _ h3)

theorem h2q3nkk_unit_le {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (o : H2Q3NObj C x hp) : h2Q3NKUnitW o ≤ h2Q3NScanW o := by
  unfold h2Q3NKUnitW h2Q3NScanW
  refine Finset.sup_le fun τ _ => (Finset.le_sup (f := fun τ : Fin o.T => ∑ f, (5^((o.G.fam τ).U f).n+
    5^((o.G.fam τ).U f).n*5^((o.G.fam τ).U f).n+1)*(((o.G.fam τ).U f).n+1)*(o.L+2)) (Finset.mem_univ τ)).trans' ?_
  refine Finset.sum_le_sum fun f _ => Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_)
  have h1 : 2^((o.G.fam τ).U f).n ≤ 5^((o.G.fam τ).U f).n := Nat.pow_le_pow_left (by norm_num) _
  have h2 : 1 ≤ 5^((o.G.fam τ).U f).n := Nat.one_le_pow _ _ (by norm_num)
  nlinarith

theorem h2q3nkey_cost_done : type_of% @h2q3nkey_cost := by
  intro C Q Nb M ε ps hH
  obtain ⟨Kabs, Nabs, habs⟩ := h2q3nsc_absorb (Q.F+3)
  obtain ⟨Krk, hrk⟩ := h2Q3_rowKeyArea_done M 6
  refine ⟨⌈5*h2q3nscB1 C*Krk+(23+2*24^Q.F)*Kabs⌉₊,
    max 2 (max Nabs (max Q.N (max Nb M.N))), ?_⟩
  intro lim x _ hp hn source plan b hb mem live k hRec hreg
  have hregA : h2Regular Nabs (foldedScratchOracleTask.pars x) := h2Regular_mono (by omega) hreg
  have hreg' : h2Regular (max Q.N (max Nb M.N)) (foldedScratchOracleTask.pars x) :=
    h2Regular_mono (by omega) hreg
  have hregM : h2Regular M.N (foldedScratchOracleTask.pars x) := h2Regular_mono (by omega) hreg
  have hreg2 : h2Regular (max 0 2) (foldedScratchOracleTask.pars x) :=
    h2Regular_mono (by omega) hreg
  have hR1 := h2q3nsc_reqs_pos x hp 0 hreg2
  obtain ⟨hFQ, hSz, hNh, hUM, hcols, hcard, hInv⟩ := h2q3nkk_facts hH k hRec hreg'
  obtain ⟨hreq, gs, hinj, hkeys, hrows⟩ := h2q3nkk_link k hRec
  have hInv' := hInv hreq
  have hat := h2q3nkk_atoms k hRec
  dsimp only at hat
  obtain ⟨hF0, hFS, hT0, hL, hT1, hnm, hnS, hng, hP, hkc⟩ := hat
  have hpos : ∀ s, 1 ≤ h2Q3NKCnt k.o (k.gd s) := fun s => by
    rw [hkeys s]; exact h2Q3Owner_keys_pos C k.o.G k.o.sel k.o.smp hreq k.o.entC (gs s)
  have hm2 := h2q3nsc_two_m_le x hp
  have hτ0 : Fin k.o.T := ⟨0, hT0⟩
  obtain ⟨-, -, -, -, hLn⟩ := h2q3nsm_base_facts k.o hRec.1
  have hnmax : k.o.nmax+2 ≤ 11*(h2QSites x hp+1) := by
    have h1 := hSz.2.2.2 hτ0
    have h2 := hSz.2.1 hτ0
    rw [h2] at h1
    have := (hLn hτ0).2
    omega
  have hTr := h2Q3_T_le k.o.G hSz hcard
  have hother := h2q3nsc_other (h2QReqs x hp) (h2QSites x hp) k.o.F k.o.T k.o.nmax (mid x hp)
    hR1 hFS (by omega) hnmax hTr
  have hbody := h2q3nkk_body (fun s => h2Q3NKCnt k.o (k.gd s))
    (fun g => (h2Q3Owner C k.o.G k.o.sel k.o.smp hreq k.o.entC).rows g)
    (fun g => (h2Q3Owner C k.o.G k.o.sel k.o.smp hreq k.o.entC).keys g) gs hinj hkeys hrows hpos
    (h2Q3NCtxW k.o+h2Q3NKUnitW k.o) ((2*k.o.F+1)*(h2QSites x hp+1)*(k.o.L+2))
    (5*(h2Q3NCtxW k.o+h2Q3NScanW k.o+1)) (by
      have := h2q3nkk_A_le k.o.F (h2QSites x hp) k.o.L k.o.nmax
      have hu := h2q3nkk_unit_le k.o
      unfold h2Q3NCtxW; unfold h2Q3NCtxW at *
      omega)
  have hcoef := h2q3nkk_coef hH k hRec hreg'
  have hrk' := hrk x hp k.o.D (h2Q3Owner C k.o.G k.o.sel k.o.smp hreq k.o.entC) hregM hInv' hcols
  have habs' := habs x hp hregA
  have hb2 : (∑ s, (h2Q3NKRecW k.o+(h2Q3NKCnt k.o (k.gd s)+1)*(2*k.o.F+1)*(h2QSites x hp+1)*
      (k.o.L+2))) ≤ 5*(h2Q3NCtxW k.o+h2Q3NScanW k.o+1)*∑ g,
      (h2Q3Owner C k.o.G k.o.sel k.o.smp hreq k.o.entC).rows g*
      (h2Q3Owner C k.o.G k.o.sel k.o.smp hreq k.o.entC).keys g :=
    le_trans (Finset.sum_le_sum fun s _ => le_of_eq (by unfold h2Q3NKRecW h2Q3NCtxW; ring)) hbody
  clear hbody
  unfold h2Q3NKeyWork
  generalize hZ : 5*(h2Q3NCtxW k.o+h2Q3NScanW k.o+1) = Z at hb2
  generalize hAn : ∑ g, (h2Q3Owner C k.o.G k.o.sel k.o.smp hreq k.o.entC).rows g*
    (h2Q3Owner C k.o.G k.o.sel k.o.smp hreq k.o.entC).keys g = An at hb2
  generalize hBd : ∑ s, (h2Q3NKRecW k.o+(h2Q3NKCnt k.o (k.gd s)+1)*(2*k.o.F+1)*
    (h2QSites x hp+1)*(k.o.L+2)) = Bd at hb2 ⊢
  have hnat : Bd+k.o.T*(h2QSites x hp+k.o.F+1)+1 ≤
      ((h2QReqs x hp+1)*(Nat.log 2 (h2QReqs x hp)+1)*(k.o.F+1)*(h2QSites x hp+1)*(k.o.nmax+2)+
        k.o.T*(h2QSites x hp+k.o.F+1)+1)+Z*An := by omega
  refine (Nat.cast_le (α := ℝ)).mp ?_
  have hc1 := (Nat.cast_le (α := ℝ)).mpr hnat
  refine hc1.trans ?_
  rw [Nat.cast_add]
  have hEnv0 : (0 : ℝ) ≤ (h2Env (foldedScratchOracleTask.pars x) : ℝ) := Nat.cast_nonneg _
  have hother' := hother.trans (le_of_eq (by rw [hFQ]))
  have hAr : ((An : ℕ) : ℝ) = ∑ g, ((h2Q3Owner C k.o.G k.o.sel k.o.smp hreq k.o.entC).rows g : ℝ)*
      (h2Q3Owner C k.o.G k.o.sel k.o.smp hreq k.o.entC).keys g := by
    rw [← hAn]; push_cast; rfl
  have hA0 : (0 : ℝ) ≤ (An : ℕ) := Nat.cast_nonneg _
  have hcoef5 : ((Z : ℕ) : ℝ) ≤ (5*h2q3nscB1 C)*((h2QSites x hp : ℝ)+1)^6*
      ((2 : ℝ)^(2*mid x hp : ℕ))^((1 : ℝ)/(5*10^11)) := by
    rw [← hZ]; push_cast
    have := mul_le_mul_of_nonneg_left hcoef (by norm_num : (0 : ℝ) ≤ 5)
    push_cast at this
    linarith
  have hZA := h2q3nsc_zA (Z : ℕ) (An : ℕ) (5*h2q3nscB1 C) ((h2QSites x hp : ℝ)+1)
    (((2 : ℝ)^(2*mid x hp : ℕ))^((1 : ℝ)/(5*10^11)))
    ((Krk : ℝ)*((h2Env (foldedScratchOracleTask.pars x) : ℝ)+1))
    (mul_nonneg (by norm_num) (h2q3nscB1_nonneg C)) hA0 hcoef5
    (by rw [hAr]; exact hrk')
  have hK : 5*h2q3nscB1 C*Krk+(23+2*24^Q.F)*Kabs ≤
      (⌈5*h2q3nscB1 C*Krk+(23+2*24^Q.F)*Kabs⌉₊ : ℝ) := Nat.le_ceil _
  have hfin := h2q3nsc_fin _ _ (5*h2q3nscB1 C) (23+2*24^Q.F) Krk Kabs _ _ hEnv0
    (hother'.trans (mul_le_mul_of_nonneg_left habs' (add_nonneg (by norm_num)
      (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _))))) hZA hK
  refine le_trans (le_of_eq (by rw [Nat.cast_add, Nat.cast_mul])) (hfin.trans (le_of_eq ?_))
  push_cast
  rfl

end

end Frontier
end APSPResearch
#print axioms APSPResearch.Frontier.h2q3nkey_cost_done

end

/-! ### merged from `FrontierH2_Q3_OwnersKeyKUMath` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K1 `kunit` (h2q3nku_): the pure model

The option list of one unit: `[-1,0]`, then for every mask `M < 2^n` with the bits of `M` on
resolved sites of `ω` only and `Σ bits = Σ w`, `[kept, E]` where `kept` is the code of `ω` with
the sites of `M` erased and `E = Σ_{d<j} ρ_d (n+1)^d`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

def h2q3nkuBit (M i : ℕ) : ℕ := M / 2^i % 2
def h2q3nkuDig (c i : ℕ) : ℕ := c / 5^i % 5

def h2q3nkuKept (n c M : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, (if h2q3nkuBit M i = 1 then 0 else h2q3nkuDig c i) * 5^i

def h2q3nkuValid (n c m M : ℕ) : Prop :=
  (∀ i < n, h2q3nkuBit M i = 1 → h2q3nkuDig c i ≠ 0) ∧
    ∑ i ∈ Finset.range n, h2q3nkuBit M i = m

instance (n c m M : ℕ) : Decidable (h2q3nkuValid n c m M) := by
  unfold h2q3nkuValid; infer_instance

/-- The option list. -/
def h2q3nkuList (n c m E : ℕ) : List (List ℤ) :=
  [-1,0] :: ((List.range (2^n)).filter (fun M => decide (h2q3nkuValid n c m M))).map
    fun M => [(h2q3nkuKept n c M : ℤ), (E : ℤ)]

/-- The word `ω` with the sites of `M` erased. -/
def h2q3nkuWord {n : ℕ} (ω : Word n) (M : ℕ) : Word n :=
  fun i => if h2q3nkuBit M i.val = 1 then none else ω i

theorem h2q3nku_dig {n : ℕ} (ω : Word n) (i : ℕ) (hi : i < n) :
    h2q3nkuDig (h2Q3WordCode ω) i = h2q3m5Ltr ω i := h2q3m5_code_digit ω i hi

theorem h2q3nku_kept {n : ℕ} (ω : Word n) (M : ℕ) :
    h2q3nkuKept n (h2Q3WordCode ω) M = h2Q3WordCode (h2q3nkuWord ω M) := by
  rw [h2q3m5_code_eq (h2q3nkuWord ω M), h2q3nkuKept]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  rw [h2q3nku_dig ω i hi']
  congr 1
  simp only [h2q3m5Ltr, hi', dif_pos, h2q3nkuWord]
  split_ifs <;> simp [h2QLetter]

theorem h2q3nku_bit_lt (M i : ℕ) : h2q3nkuBit M i < 2 := Nat.mod_lt _ (by norm_num)

/-- masks are determined by their bits below `n`. -/
theorem h2q3nku_mask_ext {n M M' : ℕ} (h : M < 2^n) (h' : M' < 2^n)
    (e : ∀ i < n, h2q3nkuBit M i = h2q3nkuBit M' i) : M = M' := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases hi : i < n
  · rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have := e i hi
    unfold h2q3nkuBit at this
    rw [this]
  · have h1 : M < 2^i := lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h2 : M' < 2^i := lt_of_lt_of_le h' (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

/-- every set of sites is the bit set of a mask. -/
theorem h2q3nku_mask_of (n : ℕ) (T : Finset ℕ) (hT : ∀ i ∈ T, i < n) :
    ∃ M < 2^n, ∀ i < n, h2q3nkuBit M i = if i ∈ T then 1 else 0 := by
  refine ⟨∑ k ∈ Finset.range n, (if k ∈ T then 1 else 0) * 2^k,
    h2q3m5_sum_lt 2 n (by norm_num) _ (fun k _ => by split_ifs <;> norm_num), fun i hi => ?_⟩
  exact h2q3m5_sum_digit 2 n (by norm_num) (fun k => if k ∈ T then 1 else 0)
    (fun k _ => by split_ifs <;> norm_num) i hi

theorem h2q3nku_dig_lt (c i : ℕ) : h2q3nkuDig c i < 5 := Nat.mod_lt _ (by norm_num)

theorem h2q3nku_kept_dig (n c M i : ℕ) (hi : i < n) :
    h2q3nkuKept n c M / 5^i % 5 = if h2q3nkuBit M i = 1 then 0 else h2q3nkuDig c i :=
  h2q3m5_sum_digit 5 n (by norm_num) (fun k => if h2q3nkuBit M k = 1 then 0 else h2q3nkuDig c k)
    (fun k _ => by split_ifs <;> first | omega | exact h2q3nku_dig_lt _ _) i hi

theorem h2q3nku_kept_inj (n c m M M' : ℕ) (hM : M < 2^n) (hM' : M' < 2^n)
    (h : h2q3nkuValid n c m M) (h' : h2q3nkuValid n c m M')
    (e : h2q3nkuKept n c M = h2q3nkuKept n c M') : M = M' := by
  refine h2q3nku_mask_ext hM hM' fun i hi => ?_
  have d1 := h2q3nku_kept_dig n c M i hi
  have d2 := h2q3nku_kept_dig n c M' i hi
  rw [e] at d1
  have b1 := h2q3nku_bit_lt M i
  have b2 := h2q3nku_bit_lt M' i
  have n1 := h.1 i hi
  have n2 := h'.1 i hi
  split_ifs at d1 d2 with c1 c2 c2 <;> first | omega | (exfalso; exact absurd (by omega) (by tauto))

theorem h2q3nku_nodup (n c m E : ℕ) : (h2q3nkuList n c m E).Nodup := by
  unfold h2q3nkuList
  refine List.nodup_cons.2 ⟨?_, ?_⟩
  · simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq, not_exists, not_and]
    intro M _ h
    simp only [List.cons.injEq] at h
    omega
  · refine List.Nodup.map_on ?_ ((List.nodup_range).filter _)
    intro M hM M' hM' e
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hM hM'
    simp only [List.cons.injEq, and_true] at e
    exact h2q3nku_kept_inj n c m M M' hM.1 hM'.1 hM.2 hM'.2 (by exact_mod_cast e)

theorem h2q3nku_length (n c m E : ℕ) : (h2q3nkuList n c m E).length ≤ 1+2^n := by
  unfold h2q3nkuList
  simp only [List.length_cons, List.length_map]
  have := List.length_filter_le (fun M => decide (h2q3nkuValid n c m M)) (List.range (2^n))
  simp at this ⊢; omega

theorem h2q3nku_card_bits (n M : ℕ) (S : Finset (Fin n))
    (hS : ∀ i : Fin n, i ∈ S ↔ h2q3nkuBit M i.val = 1) :
    S.card = ∑ i ∈ Finset.range n, h2q3nkuBit M i := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => h2q3nkuBit M i) n]
  have : S = Finset.univ.filter fun i : Fin n => h2q3nkuBit M i.val = 1 := by
    ext i; simp [hS]
  rw [this, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := h2q3nku_bit_lt M i.val
  split_ifs <;> omega

theorem h2q3nku_mem {U : UnitSpec} (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (p : A.Pre)
    (ω : Word U.n) (hω : ∀ i ∈ A.erased p, ω i = none) (hb : H2Q3SBnd U A ρ) (m E : ℕ)
    (hm : m = ∑ d, A.w d)
    (hE : E = ∑ d : Fin (U.L+1), (if d.val < A.j then ρ d else 0)*(U.n+1)^d.val) (kw : List ℤ) :
    kw ∈ h2q3nkuList U.n (h2Q3WordCode ω) m E ↔ H2Q3NOptW A ρ p ω kw := by
  unfold h2q3nkuList H2Q3NOptW
  rw [List.mem_cons]
  constructor
  · rintro (rfl | h)
    · exact ⟨none, by simp, rfl⟩
    · simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq] at h
      obtain ⟨M, ⟨hM, hv1, hv2⟩, rfl⟩ := h
      have hρ : ∀ d : Fin (U.L+1), (if d.val < A.j then ρ d else 0) < U.n+1 := fun d => by
        have := (hb d).1; split_ifs <;> omega
      refine ⟨some (h2q3nkuWord ω M, fun d => ⟨if d.val < A.j then ρ d else 0, hρ d⟩),
        fun κ hκ => ?_, ?_⟩
      · obtain rfl := Option.some.inj hκ
        refine ⟨fun i hi => ⟨?_, hω i hi⟩, fun i l hl => ?_, ?_, fun d hd => ?_, fun d hd => ?_⟩
        · simp [h2q3nkuWord, hω i hi]
        · simp only [h2q3nkuWord] at hl
          split_ifs at hl; exact hl
        · rw [← hm, ← hv2]
          refine h2q3nku_card_bits U.n M _ fun i => ?_
          rw [Finset.mem_filter]
          simp only [Finset.mem_univ, true_and, h2q3nkuWord]
          constructor
          · rintro ⟨h1, h2⟩
            by_contra hne
            rw [if_neg hne] at h1
            exact h2 h1
          · intro h1
            refine ⟨by simp [h1], ?_⟩
            have := hv1 i.val i.2 h1
            rw [h2q3nku_dig ω i.val i.2] at this
            intro h0
            exact this (by simp [h2q3m5Ltr, i.2, h0, h2QLetter])
        · simp [hd]
        · simp [Nat.not_lt.2 hd]
      · simp only [h2Q3NKeyW, h2Q3RawKeyWords, List.cons.injEq, and_true]
        refine ⟨?_, ?_⟩
        · rw [← h2q3nku_kept]
        · rw [hE]
  · rintro ⟨ko, hko, rfl⟩
    rcases ko with _ | κ
    · simp [h2Q3NKeyW]
    · have hk := hko κ rfl
      obtain ⟨k1, k2, k3, k4, k5⟩ := hk
      obtain ⟨M, hM, hbit⟩ := h2q3nku_mask_of U.n
        ((Finset.univ.filter fun i : Fin U.n => κ.1 i = none ∧ ω i ≠ none).image Fin.val)
        (fun i hi => by obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hi; exact j.2)
      have hbit' : ∀ i : Fin U.n, h2q3nkuBit M i.val = 1 ↔ (κ.1 i = none ∧ ω i ≠ none) := by
        intro i
        rw [hbit i.val i.2]
        constructor
        · intro h; split_ifs at h with hh
          · obtain ⟨j, hj, hji⟩ := Finset.mem_image.1 hh
            rw [Finset.mem_filter] at hj
            have := Fin.ext hji
            subst this; exact hj.2
        · intro h; rw [if_pos (Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, rfl⟩)]
      have hw : κ.1 = h2q3nkuWord ω M := by
        funext i
        simp only [h2q3nkuWord]
        by_cases h1 : h2q3nkuBit M i.val = 1
        · rw [if_pos h1]; exact ((hbit' i).1 h1).1
        · rw [if_neg h1]
          have : ¬ (κ.1 i = none ∧ ω i ≠ none) := fun h => h1 ((hbit' i).2 h)
          rcases hc : κ.1 i with _ | l
          · by_contra hne; exact this ⟨hc, fun h => hne h.symm⟩
          · exact (k2 i l hc).symm
      refine Or.inr (List.mem_map.2 ⟨M, List.mem_filter.2 ⟨List.mem_range.2 hM,
        decide_eq_true ⟨fun i hi h1 => ?_, ?_⟩⟩, ?_⟩)
      · have := ((hbit' ⟨i, hi⟩).1 h1).2
        rw [h2q3nku_dig ω i hi]
        intro h0
        apply this
        have := (h2q3m5_letter_zero (ω ⟨i, hi⟩)).1 (by simpa [h2q3m5Ltr, hi] using h0)
        exact this
      · rw [hm, ← k3]
        exact (h2q3nku_card_bits U.n M
          (Finset.univ.filter fun i : Fin U.n => κ.1 i = none ∧ ω i ≠ none) (fun i => by
            rw [Finset.mem_filter]; simpa using (hbit' i).symm)).symm
      · simp only [h2Q3NKeyW, h2Q3RawKeyWords, List.cons.injEq, and_true]
        refine ⟨?_, ?_⟩
        · rw [h2q3nku_kept, hw]
        · rw [hE]
          congr 1
          refine Finset.sum_congr rfl fun d _ => ?_
          by_cases hd : d.val < A.j
          · rw [if_pos hd, k4 d hd]
          · rw [if_neg hd, k5 d (by omega)]; simp

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersKeyKUMem` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K1 `kunit` (h2q3nku_): the flat option list and its memory image
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

/-- The flat words of the first `j` masks. -/
def h2q3nkuFl (n c m E j : ℕ) : List ℤ :=
  [-1, 0] ++ ((List.range j).filter (fun M => decide (h2q3nkuValid n c m M))).flatMap
    (fun M => [(h2q3nkuKept n c M : ℤ), (E : ℤ)])

theorem h2q3nkuFl_succ (n c m E j : ℕ) :
    h2q3nkuFl n c m E (j+1) = h2q3nkuFl n c m E j ++
      (if h2q3nkuValid n c m j then [(h2q3nkuKept n c j : ℤ), (E : ℤ)] else []) := by
  unfold h2q3nkuFl
  rw [List.range_succ, List.filter_append, List.flatMap_append, List.append_assoc]
  by_cases h : h2q3nkuValid n c m j <;> simp [h]

theorem h2q3nkuFl_flatten (n c m E : ℕ) :
    (h2q3nkuList n c m E).flatten = h2q3nkuFl n c m E (2^n) := by
  simp [h2q3nkuList, h2q3nkuFl, List.flatMap]

theorem h2q3nkuFl_zero (n c m E : ℕ) : h2q3nkuFl n c m E 0 = [-1, 0] := by simp [h2q3nkuFl]

theorem h2q3nkuFl_len (n c m E j : ℕ) : (h2q3nkuFl n c m E j).length ≤ 2 + 2*j := by
  induction j with
  | zero => simp [h2q3nkuFl_zero]
  | succ j ih =>
    rw [h2q3nkuFl_succ]
    split_ifs <;> simp <;> omega

theorem h2q3nkuFl_even (n c m E j : ℕ) : ∃ k, (h2q3nkuFl n c m E j).length = 2*k := by
  induction j with
  | zero => exact ⟨1, by simp [h2q3nkuFl_zero]⟩
  | succ j ih =>
    obtain ⟨k, hk⟩ := ih
    rw [h2q3nkuFl_succ]
    split_ifs
    · exact ⟨k+1, by simp; omega⟩
    · exact ⟨k, by simpa using hk⟩

/-- The memory with the words `l` written at `out`. -/
def h2q3nkuMem (μ0 : ℕ → ℤ) (out : ℕ) (l : List ℤ) (z : ℕ) : ℤ :=
  if out ≤ z ∧ z < out + l.length then l.getD (z-out) 0 else μ0 z

theorem h2q3nkuMem_snoc (μ0 : ℕ → ℤ) (out : ℕ) (l : List ℤ) (a b : ℤ) :
    h2q3nkuMem μ0 out (l ++ [a, b]) =
      Function.update (Function.update (h2q3nkuMem μ0 out l) (out+l.length) a) (out+l.length+1) b := by
  funext z
  simp only [h2q3nkuMem, Function.update_apply, List.length_append, List.length_cons,
    List.length_nil]
  by_cases h1 : z = out+l.length+1
  · subst h1; simp
    rw [List.getElem?_append_right (by omega)]
    rw [if_pos ⟨by omega, by omega⟩]
    have : out + l.length + 1 - out - l.length = 1 := by omega
    rw [this]; rfl
  · by_cases h2 : z = out+l.length
    · subst h2; simp
    · simp only [h1, h2, if_false]
      by_cases h3 : out ≤ z ∧ z < out + l.length
      · rw [if_pos h3, if_pos ⟨h3.1, by omega⟩, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by omega)]
      · rw [if_neg h3, if_neg (by omega)]

theorem h2q3nkuMem_seg (μ0 : ℕ → ℤ) (out : ℕ) (l : List ℤ) : Seg (h2q3nkuMem μ0 out l) out l := by
  intro i hi
  simp [h2q3nkuMem, hi, List.getD_eq_getElem?_getD]

def h2q3nkuScanVal (n c m M : ℕ) : ℕ := if h2q3nkuValid n c m M then h2q3nkuKept n c M else 5^n

theorem h2q3nku_kept_lt (n c M : ℕ) : h2q3nkuKept n c M < 5^n :=
  h2q3m5_sum_lt 5 n (by norm_num) _ (fun k _ => by
    split_ifs
    · norm_num
    · exact h2q3nku_dig_lt _ _)

theorem h2q3nku_scanVal_lt (n c m M : ℕ) :
    h2q3nkuScanVal n c m M < 5^n ↔ h2q3nkuValid n c m M := by
  unfold h2q3nkuScanVal
  split_ifs with h
  · simp [h, h2q3nku_kept_lt]
  · simp [h]

theorem h2q3nku_flatten_len2 (l : List (List ℤ)) (h : ∀ x ∈ l, x.length = 2) :
    l.flatten.length = 2*l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatten_cons, List.length_append, List.length_cons]
    rw [h a (by simp), ih (fun x hx => h x (by simp [hx]))]; ring

theorem h2q3nku_list_len2 (n c m E : ℕ) : ∀ x ∈ h2q3nkuList n c m E, x.length = 2 := by
  intro x hx
  unfold h2q3nkuList at hx
  simp only [List.mem_cons, List.mem_map] at hx
  rcases hx with rfl | ⟨M, -, rfl⟩ <;> simp

theorem h2q3nkuFl_len2 (n c m E : ℕ) :
    (h2q3nkuFl n c m E (2^n)).length = 2*(h2q3nkuList n c m E).length := by
  rw [← h2q3nkuFl_flatten]; exact h2q3nku_flatten_len2 _ (h2q3nku_list_len2 n c m E)

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersKeyKUScan` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K1 `kunit` (h2q3nku_): the per-mask scan body (top digit first, no division)

Registers: `0 Z`, `1 M`, `2 W5=5^n`, `3 W2=2^n`, `4 n`, `5 m`, `6 Y`, `7 a`, `8 b`, `9 bad`, `10 cnt`,
`11 C`, `12 j`. Invariant at round `j`: `Z = 5^{j+1}·(c % 5^{n-j})`, `Y = 2^{j+1}(M % 2^{n-j})`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

def h2q3nkuC5 : List Sm :=
  [.cset (.lt (v 2) (v 0 +' k 1)) 7 (v 7 +' k 1), .cset (.lt (v 2) (v 0 +' k 1)) 0 (v 0 -' v 2)]

def h2q3nkuScanBody : List Sm :=
  [.set 7 (k 0)] ++ h2q3nkuC5 ++ h2q3nkuC5 ++ h2q3nkuC5 ++ h2q3nkuC5 ++
  [.set 0 (v 0 *' k 5), .set 8 (k 0),
    .cset (.lt (v 3) (v 6 +' k 1)) 8 (v 8 +' k 1), .cset (.lt (v 3) (v 6 +' k 1)) 6 (v 6 -' v 3),
    .set 6 (v 6 *' k 2), .cset (.lt (v 7) (k 1)) 9 (v 9 +' v 8), .set 10 (v 10 +' v 8),
    .set 11 ((v 11 *' k 5) +' (v 7 *' (k 1 -' v 8)))]

def h2q3nkuScanPre : List Sm :=
  [.set 6 (v 1 *' k 2), .set 9 (k 0), .set 10 (k 0), .set 11 (k 0)]

def h2q3nkuScanPost : List Sm :=
  [.set 0 (v 11), .cset (.lt (k 0) (v 9)) 0 (v 2), .cset (.lt (v 10) (v 5)) 0 (v 2),
    .cset (.lt (v 5) (v 10)) 0 (v 2)]

section

variable (E : SmEnv) (μ : ℕ → ℤ) (r : Set ℤ)

/-- One digit round of base `b`: pure model. -/
theorem h2q3nku_digs (Z W : ℕ) (hW : 0 < W) (hZ : Z < 5*W) :
    ∃ q, q = Z / W ∧ q < 5 ∧ Z = W*q + Z % W := by
  refine ⟨Z / W, rfl, ?_, (Nat.div_add_mod Z W).symm⟩
  rw [Nat.div_lt_iff_lt_mul hW]; linarith

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRawGates` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, raw gates

The gate-table procedure `top` (`l2gTopBody`, library `l2gLib`) is proved in the
`FrontierL2_Build_BKVecRawGates*` files; the composition is `frontierL2WBV_rawGates_done`.
-/

end

-- ported by pkg/scripts/port.py

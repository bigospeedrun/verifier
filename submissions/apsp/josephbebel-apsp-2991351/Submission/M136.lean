import Submission.M100
import Submission.M128
import Submission.M137
import Submission.M138
import Submission.M4
import Submission.M76
import Submission.M92
import Submission.M94
import Submission.M96
import Submission.M98

set_option autoImplicit true
set_option maxHeartbeats 800000

/-! ### merged from `FrontierH2_Q3_CsrEmitApanCode` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`, EA (`A` panels): code and generic step rules

Status: DONE, `frontierH2Q3CE_apanels_done` (Stage) builds, axioms propext/choice/Quot.sound only.
Machine layer: Pow, Fill, Search, Real, Row, Rows, Read, Job, Loop, Pre, Shape. Run: `h2q3cea_run_iends`
(program lemma; `;;` is right-nested). Tabs: `h2cea_real` (one real row -> `H2cRealData`), `h2cea_rl_le`.
Jobs: `h2cea_jobok` (`H2cJobOK` per job; `D.cols = 0` is vacuous since `D.job z < D.cols`). Post:
`h2cea_post` (panel value = `J.A`, `H2Q3CEA`). Clock: `h2cea_clock` (K = 500*KB+120*W+400,
g = 710*gC+320*gC*(R+1)*(wmax+1)+40*wmax+400). Bound: `h2cea_w_le_pb`. Stage: `h2ceaStage`,
need cells = Pd^2+3Pd+10 with Pd = polyBound (s+W+64) (k+32).

Registers (frame `[b, r, fr]`): `3 rr`, `4 jp`, `5 spc`, `6 total`, `7 w`, `8 ro`, `9 rowT`,
`10 rOff`, `11 aOff`, `12 tb` (power table `2^i`, `w` words after the `ap` table), `13` scratch,
`14 pp` (free pointer of the panels), `15` power, `16` power-loop counter, `17 j`, `18 s`, `19 rb`,
`20 depth`, `21 rows`, `22 inner`, `23 R`, `24 Ii`, `25 wPtr s`, `26 |rw s|`, `27 rb·R`, `28 u`,
`29 rowp = pp+u·Ii`, `30` fill counter, `31 z`, `32 rPtr z`, `33 |rl z|`, `34 aPtr z`, `35 pos`,
`36` search counter, `37` step, `38` candidate, `40 kp`, `41 len`, `42 q`, `43 slot`, `44` scratch,
`45 R·Ii`, `46` power-loop counter.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- `x := m^dr` with the counter `i`. -/
def h2q3ceaPow (x i m dr : ℕ) : Stmt :=
  .set x (k 1) ;; Stmt.for i (v dr) (.set x (v x *' v m))

def h2q3ceaPre : Stmt :=
  .set 3 (M (v 1 +' k 1)) ;; .set 4 (M (v 1 +' k 2)) ;; .set 5 (M (v 1 +' k 5)) ;;
  .set 6 (M (v 1 +' k 7)) ;; .set 7 (M (v 1 +' k 6)) ;; .set 8 (M (v 3 +' k 1)) ;;
  .set 9 (M (v 3 +' k 2)) ;; .set 10 (M (v 8 +' k 4)) ;; .set 11 (M (v 8 +' k 5)) ;;
  .set 12 (v 2 +' v 6) ;; .set 14 (v 12 +' v 7) ;; .set 15 (k 1)

/-- The power table. -/
def h2q3ceaPowTab : Stmt :=
  Stmt.for 16 (v 7) (.store (v 12 +' v 16) (v 15) ;; .set 15 (v 15 *' k 2))

/-- Reads of job `j`; the table entry. -/
def h2q3ceaRead : Stmt :=
  .set 44 (v 4 +' k 3 *' v 17) ;; .set 18 (M (v 44 +' k 0)) ;; .set 19 (M (v 44 +' k 1)) ;;
  .set 44 (v 5 +' k 20 *' v 17) ;; .set 20 (M (v 44 +' k 13)) ;; .set 21 (M (v 44 +' k 14)) ;;
  .set 22 (M (v 44 +' k 15)) ;; .set 44 (v 9 +' k 4 *' v 18) ;; .set 25 (M (v 44 +' k 0)) ;;
  .set 26 (M (v 44 +' k 1)) ;; .store (v 2 +' v 17) (v 14)

/-- Selected slots of the representative `z`: store `1` at `rowp+slot`. -/
def h2q3ceaOnes : Stmt :=
  .set 43 (M (v 40 +' v 42)) ;; .store (v 29 +' v 43) (k 1)

/-- One binary-search step. -/
def h2q3ceaStep : Stmt :=
  .set 37 (M (v 12 +' v 7 -' k 1 -' v 36)) ;; .set 38 (v 35 +' v 37) ;;
  .ite (v 38 <' v 33)
    (.ite (M (v 32 +' v 38) <' v 18 +' k 1) (.set 35 (v 38)) .skip) .skip

/-- The row of a real representative. -/
def h2q3ceaReal : Stmt :=
  .set 31 (M (v 25 +' v 27 +' v 28)) ;; .set 32 (M (v 10 +' k 2 *' v 31)) ;;
  .set 33 (M (v 10 +' k 2 *' v 31 +' k 1)) ;; .set 34 (M (v 11 +' k 2 *' v 31)) ;;
  .set 35 (k 0) ;; Stmt.for 36 (v 7) h2q3ceaStep ;;
  .set 44 (v 34 +' k 2 *' v 35) ;; .set 40 (M (v 44 +' k 0)) ;; .set 41 (M (v 44 +' k 1)) ;;
  Stmt.for 42 (v 41) h2q3ceaOnes

def h2q3ceaRow : Stmt :=
  .set 29 (v 14 +' v 28 *' v 24) ;;
  .ite (v 27 +' v 28 <' v 26) h2q3ceaReal .skip

def h2q3ceaJob : Stmt :=
  h2q3ceaRead ;; h2q3ceaPow 23 46 21 20 ;; h2q3ceaPow 24 46 22 20 ;;
  (.ite (v 19 <' v 26) (.set 27 (v 19 *' v 23)) (.set 27 (v 26))) ;; .set 45 (v 23 *' v 24) ;;
  Stmt.for 30 (v 45) (.store (v 14 +' v 30) (k 0)) ;;
  Stmt.for 28 (v 23) h2q3ceaRow ;; .set 14 (v 14 +' v 45)

def h2q3ceaRec : Stmt :=
  .store (v 14 +' k 0) (v 14 +' k 3) ;; .store (v 14 +' k 1) (v 1) ;;
  .store (v 14 +' k 2) (v 2) ;; .set 0 (v 14)

def h2q3ceaProg : Stmt :=
  h2q3ceaPre ;; h2q3ceaPowTab ;; Stmt.for 17 (v 6) h2q3ceaJob ;; h2q3ceaRec

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrEmitApanPow` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`, EA (`A` panels): the `ite` rule and the power loop
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- `if a < b then s₁ else s₂` with values from `ESR`. -/
theorem IEnds.hiteLt {σ : State} {r : Set ℤ} {T : ℕ} {a b : Expr} {s₁ s₂ : Stmt}
    {Q : State → Set ℤ → Prop} {za zb : ℤ} (ha : ESR lim σ r a za) (hb : ESR lim σ r b zb)
    (h₁ : za < zb → IEnds lim P d s₁ σ r (T-(a.cost+b.cost+2)) Q)
    (h₂ : ¬ za < zb → IEnds lim P d s₂ σ r (T-(a.cost+b.cost+2)) Q) (hT : a.cost+b.cost+2 ≤ T) :
    IEnds lim P d (.ite (a <' b) s₁ s₂) σ r T Q := by
  refine IEnds.ite ⟨ha.1, hb.1⟩ ⟨ha.2.2, hb.2.2⟩ (fun hc => ?_) (fun hc => ?_)
    (by simp only [Cond.cost]; omega)
  · have : za < zb := by
      have := hc; simp only [Cond.Holds] at this; rw [ha.2.1, hb.2.1] at this; exact this
    simpa only [Cond.cost] using h₁ this
  · have : ¬ za < zb := by
      intro h; apply hc; simp only [Cond.Holds]; rw [ha.2.1, hb.2.1]; exact h
    simpa only [Cond.cost] using h₂ this

theorem h2q3cea_pow_pre {m n N i : ℕ} (hi : i ≤ n) (hN : 1 ≤ N) (hmN : m^n ≤ N) : m^i ≤ N := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simpa using hN
    · rw [zero_pow (by omega)]; omega
  · exact le_trans (Nat.pow_le_pow_right hm hi) hmN

/-- The power loop. -/
theorem h2q3cea_pow_iends {σ : State} {L : Set ℤ} {x i m dr a n N : ℕ}
    (hxi : x ≠ i) (hxm : x ≠ m) (hxd : x ≠ dr) (him : i ≠ m) (hid : i ≠ dr)
    (hnw : (n : ℤ) ≤ lim.word) (hNw : (N : ℤ) ≤ lim.word) (hN : 1 ≤ N) (hmN : a^n ≤ N)
    (hm : σ.loc m = a) (hd : σ.loc dr = n) :
    IEnds lim P d (h2q3ceaPow x i m dr) σ L (15*n+30) fun σ' L' =>
      σ'.loc x = ((a^n : ℕ) : ℤ) ∧ (∀ y, y ≠ x → y ≠ i → σ'.loc y = σ.loc y) ∧
      σ'.mem = σ.mem ∧ L' = L := by
  have h1w : ((1 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hN) hNw
  unfold h2q3ceaPow
  refine IEnds.seq 2 (IEnds.hset_last (e := k 1) (z := ((1 : ℕ) : ℤ)) (ESR.const h1w)
    (by simp [Expr.cost]) (Q := fun σ' L' => σ' = { σ with loc := Function.update σ.loc x ((1 : ℕ) : ℤ) } ∧ L' = L)
    ⟨rfl, rfl⟩) ?_ (by omega)
  rintro σ1 L1 ⟨rfl, hL1⟩
  refine IEnds.mono (T := ∑ j ∈ Finset.range n, ((v dr).cost+4+7)+(v dr).cost+5)
    (IEnds.forVar (i := i) (hi := v dr) (body := .set x (v x *' v m))
    (I := fun j σ1 r1 => σ1.loc x = ((a^j : ℕ) : ℤ) ∧
      (∀ y, y ≠ x → y ≠ i → σ1.loc y = σ.loc y) ∧ σ1.mem = σ.mem ∧ r1 = L1) n (fun _ => 4) ?_ ?_ ?_ ?_
    hnw le_rfl) (by simp [Expr.cost]; omega) (fun _ _ h => h)
  · refine ⟨by simp [Function.update_apply, hxi], fun y hy1 hy2 => by simp [Function.update_apply, hy1, hy2], rfl, rfl⟩
  · rintro j σ1 r1 hj hji ⟨i1, i2, i3, i4⟩
    have hpj : a^(j+1) ≤ N := h2q3cea_pow_pre (by omega) hN hmN
    have hpw : ((a^j * a : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by rw [← pow_succ]; exact hpj)) hNw
    have e1 : σ1.loc m = a := by rw [i2 m (Ne.symm hxm) him.symm]; exact hm
    refine IEnds.hset_last (z := ((a^j * a : ℕ) : ℤ)) (ESR.mulN (ESR.var (by simpa using i1)) (ESR.var e1) hpw)
      (by simp [Expr.cost]) ?_
    refine ⟨by simp [Function.update_apply, hxi.symm, hji], ?_, ?_, ?_, ?_⟩
    · simp [Function.update_apply, hxi, hxi.symm, pow_succ]
    · intro y hy1 hy2
      simp [Function.update_apply, hy1, hy2, i2 y hy1 hy2]
    · simpa using i3
    · exact i4
  · rintro σ1 r1 hi ⟨i1, i2, i3, i4⟩
    exact ⟨i1, i2, i3, i4.trans hL1⟩
  · rintro j σ1 r1 hj hi ⟨i1, i2, i3, i4⟩
    refine ⟨trivial, ?_, by subst i4; trivial⟩
    simp [Expr.val, i2 dr (Ne.symm hxd) (Ne.symm hid), hd]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrEmitApanRead` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`, EA (`A` panels): the reads of a job and its table entry
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

macro "lv" : tactic =>
  `(tactic| (simp [Function.update_apply] <;> first | assumption | omega))

section

variable {lim : Limits} {P : Program}  {d : ℕ}

/-- The reads of job `jj` and the table entry `mem[fr+jj] := pp`. -/
theorem h2q3cea_read_iends {σ : State} {L : Set ℤ}
    {fr jp spc rowT pp jj s rb dep rows inner wptr nr : ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hsp : 130 ≤ lim.space)
    (h2 : σ.loc 2 = fr) (h4 : σ.loc 4 = jp) (h5 : σ.loc 5 = spc)
    (h9 : σ.loc 9 = rowT) (h14 : σ.loc 14 = pp) (h17 : σ.loc 17 = jj)
    (m1 : σ.mem (jp+3*jj) = s) (m2 : σ.mem (jp+3*jj+1) = rb) (m3 : σ.mem (spc+20*jj+13) = dep)
    (m4 : σ.mem (spc+20*jj+14) = rows) (m5 : σ.mem (spc+20*jj+15) = inner)
    (m6 : σ.mem (rowT+4*s) = wptr) (m7 : σ.mem (rowT+4*s+1) = nr)
    (l1 : ((jp+3*jj : ℕ) : ℤ) ∈ L) (l2 : ((jp+3*jj+1 : ℕ) : ℤ) ∈ L)
    (l3 : ((spc+20*jj+13 : ℕ) : ℤ) ∈ L) (l4 : ((spc+20*jj+14 : ℕ) : ℤ) ∈ L)
    (l5 : ((spc+20*jj+15 : ℕ) : ℤ) ∈ L) (l6 : ((rowT+4*s : ℕ) : ℤ) ∈ L)
    (l7 : ((rowT+4*s+1 : ℕ) : ℤ) ∈ L)
    (r1 : jp+3*jj+1 < lim.space) (r2 : spc+20*jj+15 < lim.space) (r3 : rowT+4*s+1 < lim.space)
    (r4 : fr+jj < lim.space) :
    IEnds lim P d h2q3ceaRead σ L 200 fun σ' L' =>
      σ'.loc 18 = s ∧ σ'.loc 19 = rb ∧ σ'.loc 20 = dep ∧ σ'.loc 21 = rows ∧ σ'.loc 22 = inner ∧
      σ'.loc 25 = wptr ∧ σ'.loc 26 = nr ∧
      (∀ x, x ≠ 18 → x ≠ 19 → x ≠ 20 → x ≠ 21 → x ≠ 22 → x ≠ 25 → x ≠ 26 → x ≠ 44 →
        σ'.loc x = σ.loc x) ∧
      (∀ a, σ'.mem a = if a = fr+jj then (pp : ℤ) else σ.mem a) ∧ L' = insert ((fr+jj : ℕ) : ℤ) L := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  have hK : ∀ c : ℕ, c ≤ 130 → (c : ℤ) ≤ lim.word := fun c hc =>
    le_trans (by exact_mod_cast le_trans hc hsp) hsw
  unfold h2q3ceaRead
  refine IEnds.hset (z := ((jp+3*jj : ℕ) : ℤ)) (ESR.addN (ESR.var h4)
    (ESR.mulN (ESR.const (hK 3 (by omega))) (ESR.var h17) (hW _ (by omega))) (hW _ (by omega)))
    (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (z := (s : ℤ)) (ESR.h2cLdK (x := 44) (c := 0) (A := jp+3*jj) (by lv) (hK 0 (by omega))
    (by omega) hsw (by simpa using m1) (by simpa using l1)) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (z := (rb : ℤ)) (ESR.h2cLdK (x := 44) (c := 1) (A := jp+3*jj) (by lv) (hK 1 (by omega))
    (by omega) hsw (by simpa using m2) (by simpa using l2)) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (z := ((spc+20*jj : ℕ) : ℤ)) (ESR.addN (ESR.var (by lv))
    (ESR.mulN (ESR.const (hK 20 (by omega))) (ESR.var (by lv)) (hW _ (by omega))) (hW _ (by omega)))
    (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (z := (dep : ℤ)) (ESR.h2cLdK (x := 44) (c := 13) (A := spc+20*jj) (by lv) (hK 13 (by omega))
    (by omega) hsw (by simpa using m3) (by simpa using l3)) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (z := (rows : ℤ)) (ESR.h2cLdK (x := 44) (c := 14) (A := spc+20*jj) (by lv) (hK 14 (by omega))
    (by omega) hsw (by simpa using m4) (by simpa using l4)) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (z := (inner : ℤ)) (ESR.h2cLdK (x := 44) (c := 15) (A := spc+20*jj) (by lv) (hK 15 (by omega))
    (by omega) hsw (by simpa using m5) (by simpa using l5)) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (z := ((rowT+4*s : ℕ) : ℤ)) (ESR.addN (ESR.var (by lv))
    (ESR.mulN (ESR.const (hK 4 (by omega))) (ESR.var (z := (s : ℤ)) (by lv)) (hW _ (by omega)))
    (hW _ (by omega))) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (z := (wptr : ℤ)) (ESR.h2cLdK (x := 44) (c := 0) (A := rowT+4*s) (by lv) (hK 0 (by omega))
    (by omega) hsw (by simpa using m6) (by simpa using l6)) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (z := (nr : ℤ)) (ESR.h2cLdK (x := 44) (c := 1) (A := rowT+4*s) (by lv) (hK 1 (by omega))
    (by omega) hsw (by simpa using m7) (by simpa using l7)) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hstore_last (A := fr+jj) (z := (pp : ℤ)) (ESR.addN (ESR.var (by lv)) (ESR.var (by lv))
    (hW _ (by omega))) (ESR.var (by lv)) r4 (by simp [Expr.cost]) ?_
  refine ⟨by lv, by lv, by lv, by lv, by lv, by lv, by lv, fun x h1 h2 h3 h4 h5 h6 h7 h8 => ?_, fun a => ?_, rfl⟩
  · simp [Function.update_apply, h1, h2, h3, h4, h5, h6, h7, h8]
  · simp [Function.update_apply]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrEmitApanPre` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`, EA (`A` panels): the prologue, the power table and the record
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program}  {d : ℕ}

/-- The prologue: the scalars of the record chain. -/
theorem h2q3cea_pre_iends {σ : State} {L : Set ℤ} {r fr rr jp spc total w ro rowT rOff aOff : ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hsp : 130 ≤ lim.space)
    (h1 : σ.loc 1 = r) (h2 : σ.loc 2 = fr)
    (m1 : σ.mem (r+1) = rr) (m2 : σ.mem (r+2) = jp) (m3 : σ.mem (r+5) = spc)
    (m4 : σ.mem (r+7) = total) (m5 : σ.mem (r+6) = w) (m6 : σ.mem (rr+1) = ro)
    (m7 : σ.mem (rr+2) = rowT) (m8 : σ.mem (ro+4) = rOff) (m9 : σ.mem (ro+5) = aOff)
    (l1 : ((r+1 : ℕ) : ℤ) ∈ L) (l2 : ((r+2 : ℕ) : ℤ) ∈ L) (l3 : ((r+5 : ℕ) : ℤ) ∈ L)
    (l4 : ((r+7 : ℕ) : ℤ) ∈ L) (l5 : ((r+6 : ℕ) : ℤ) ∈ L) (l6 : ((rr+1 : ℕ) : ℤ) ∈ L)
    (l7 : ((rr+2 : ℕ) : ℤ) ∈ L) (l8 : ((ro+4 : ℕ) : ℤ) ∈ L) (l9 : ((ro+5 : ℕ) : ℤ) ∈ L)
    (r1 : r+7 < lim.space) (r2 : rr+2 < lim.space) (r3 : ro+5 < lim.space)
    (hfw : fr+total+w ≤ lim.space) :
    IEnds lim P d h2q3ceaPre σ L 200 fun σ' L' =>
      σ'.loc 3 = rr ∧ σ'.loc 4 = jp ∧ σ'.loc 5 = spc ∧ σ'.loc 6 = total ∧ σ'.loc 7 = w ∧
      σ'.loc 8 = ro ∧ σ'.loc 9 = rowT ∧ σ'.loc 10 = rOff ∧ σ'.loc 11 = aOff ∧
      σ'.loc 12 = ((fr+total : ℕ) : ℤ) ∧ σ'.loc 14 = ((fr+total+w : ℕ) : ℤ) ∧ σ'.loc 15 = 1 ∧
      (∀ x, x < 3 → σ'.loc x = σ.loc x) ∧ σ'.mem = σ.mem ∧ L' = L := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  have hK : ∀ c : ℕ, c ≤ 130 → (c : ℤ) ≤ lim.word := fun c hc =>
    le_trans (by exact_mod_cast le_trans hc hsp) hsw
  unfold h2q3ceaPre
  refine IEnds.hset (z := (rr : ℤ)) (ESR.h2cLdK (x := 1) (c := 1) (A := r) h1 (hK 1 (by omega)) (by omega) hsw
    m1 l1) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (z := (jp : ℤ)) (ESR.h2cLdK (x := 1) (c := 2) (A := r) (by lv) (hK 2 (by omega)) (by omega)
    hsw m2 l2) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (z := (spc : ℤ)) (ESR.h2cLdK (x := 1) (c := 5) (A := r) (by lv) (hK 5 (by omega)) (by omega)
    hsw m3 l3) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (z := (total : ℤ)) (ESR.h2cLdK (x := 1) (c := 7) (A := r) (by lv) (hK 7 (by omega)) (by omega)
    hsw m4 l4) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (z := (w : ℤ)) (ESR.h2cLdK (x := 1) (c := 6) (A := r) (by lv) (hK 6 (by omega)) (by omega)
    hsw m5 l5) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (z := (ro : ℤ)) (ESR.h2cLdK (x := 3) (c := 1) (A := rr) (by lv) (hK 1 (by omega)) (by omega)
    hsw m6 l6) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (z := (rowT : ℤ)) (ESR.h2cLdK (x := 3) (c := 2) (A := rr) (by lv) (hK 2 (by omega)) (by omega)
    hsw m7 l7) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (z := (rOff : ℤ)) (ESR.h2cLdK (x := 8) (c := 4) (A := ro) (by lv) (hK 4 (by omega)) (by omega)
    hsw m8 l8) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (z := (aOff : ℤ)) (ESR.h2cLdK (x := 8) (c := 5) (A := ro) (by lv) (hK 5 (by omega)) (by omega)
    hsw m9 l9) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (z := ((fr+total : ℕ) : ℤ)) (ESR.addN (ESR.var (by lv)) (ESR.var (by lv))
    (hW _ (by omega))) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (z := ((fr+total+w : ℕ) : ℤ)) (ESR.addN (ESR.var (by lv)) (ESR.var (by lv))
    (hW _ (by omega))) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset_last (z := 1) (ESR.const (by simpa using hK 1 (by omega))) (by simp [Expr.cost]) ?_
  refine ⟨by lv, by lv, by lv, by lv, by lv, by lv, by lv, by lv, by lv, by lv, by lv, by lv,
    fun x hx => ?_, rfl, rfl⟩
  simp [Function.update_apply, show x ≠ 3 by omega, show x ≠ 4 by omega, show x ≠ 5 by omega,
    show x ≠ 6 by omega, show x ≠ 7 by omega, show x ≠ 8 by omega, show x ≠ 9 by omega,
    show x ≠ 10 by omega, show x ≠ 11 by omega, show x ≠ 12 by omega, show x ≠ 14 by omega,
    show x ≠ 15 by omega]

/-- The power table `mem[tb+i] := 2^i`. -/
theorem h2q3cea_powtab_iends {σ : State} {L : Set ℤ} {tb w : ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hsp : 130 ≤ lim.space)
    (h7 : σ.loc 7 = w) (h12 : σ.loc 12 = tb) (h15 : σ.loc 15 = 1) (hb : tb+w ≤ lim.space)
    (hword : ((2^(w+1) : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d h2q3ceaPowTab σ L (40*w+30) fun σ' L' =>
      (∀ x, x ≠ 15 → x ≠ 16 → σ'.loc x = σ.loc x) ∧
      (∀ a, σ'.mem a = if tb ≤ a ∧ a < tb+w then ((2^(a-tb) : ℕ) : ℤ) else σ.mem a) ∧
      (∀ i < w, ((tb+i : ℕ) : ℤ) ∈ L') ∧ L ⊆ L' := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  have hK : ∀ c : ℕ, c ≤ 130 → (c : ℤ) ≤ lim.word := fun c hc =>
    le_trans (by exact_mod_cast le_trans hc hsp) hsw
  have hp2 : ∀ j ≤ w, 2^j ≤ 2^(w+1) := fun j hj => Nat.pow_le_pow_right (by norm_num) (by omega)
  have hww : (w : ℤ) ≤ lim.word := by
    have : w ≤ 2^(w+1) := by have := Nat.lt_two_pow_self (n := w); have := hp2 w le_rfl; omega
    exact le_trans (by exact_mod_cast this) hword
  unfold h2q3ceaPowTab
  refine IEnds.mono (T := ∑ j ∈ Finset.range w, ((v 7).cost+24+7)+(v 7).cost+5)
    (IEnds.forVar (i := 16) (hi := v 7) (body := (.store (v 12 +' v 16) (v 15) ;; .set 15 (v 15 *' k 2)))
    (I := fun j σ1 r1 => (∀ x, x ≠ 15 → x ≠ 16 → σ1.loc x = σ.loc x) ∧ σ1.loc 15 = ((2^j : ℕ) : ℤ) ∧
      (∀ a, σ1.mem a = if tb ≤ a ∧ a < tb+j then ((2^(a-tb) : ℕ) : ℤ) else σ.mem a) ∧
      (∀ i < j, ((tb+i : ℕ) : ℤ) ∈ r1) ∧ L ⊆ r1) w (fun _ => 24) ?_ ?_ ?_ ?_ hww le_rfl)
    (by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; simp only [Expr.cost]; nlinarith)
    (fun _ _ h => h)
  · refine ⟨fun x h1 h2 => by simp [Function.update_apply, h2], by simp [Function.update_apply, h15],
      fun a => by simp, fun i hi => by omega, subset_rfl⟩
  · rintro j σ1 r1 hj hj16 ⟨i1, i2, i3, i4, i5⟩
    have e12 : σ1.loc 12 = tb := by rw [i1 12 (by omega) (by omega)]; exact h12
    have hpj := hp2 j hj.le
    refine IEnds.hstore (A := tb+j) (z := ((2^j : ℕ) : ℤ)) (ESR.addN (ESR.var e12) (ESR.var hj16)
      (hW _ (by omega))) (ESR.var i2) (by omega) (by simp [Expr.cost]) (by omega) ?_
    have e2 : 2^j*2 = 2^(j+1) := by ring
    refine IEnds.hset_last (z := ((2^j*2 : ℕ) : ℤ)) (ESR.mulN (ESR.var (by simpa [Function.update_apply] using i2))
      (ESR.const (hK 2 (by omega))) (by
        rw [e2]; exact le_trans (by exact_mod_cast hp2 (j+1) (by omega)) hword)) (by simp [Expr.cost]) ?_
    refine ⟨by simpa using hj16, fun x h15 h16 => ?_, by simp [Function.update_apply, e2, ← pow_succ], fun a => ?_, fun i hi => ?_, ?_⟩
    · simp [Function.update_apply, h15, h16, i1 x h15 h16]
    · by_cases h : a = tb+j
      · subst h; simp
      · simp only [Function.update_apply, h, if_false, i3]
        split_ifs <;> first | rfl | omega | (exfalso; omega)
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · exact Set.mem_insert_of_mem _ (i4 i h)
      · exact Set.mem_insert _ _
    · exact i5.trans (Set.subset_insert _ _)
  · rintro σ1 r1 h16 ⟨i1, i2, i3, i4, i5⟩
    exact ⟨i1, i3, i4, i5⟩
  · rintro j σ1 r1 hj h16 ⟨i1, i2, i3, i4, i5⟩
    refine ⟨trivial, ?_, trivial⟩
    simp [Expr.val, i1 7 (by omega) (by omega), h7]

/-- The output record. -/
theorem h2q3cea_rec_iends {σ : State} {L : Set ℤ} {r fr pp : ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hsp : 130 ≤ lim.space)
    (h1 : σ.loc 1 = r) (h2 : σ.loc 2 = fr) (h14 : σ.loc 14 = pp) (hpp : pp+3 < lim.space) :
    IEnds lim P d h2q3ceaRec σ L 60 fun σ' L' =>
      σ'.loc 0 = pp ∧
      (∀ a, σ'.mem a = if a = pp then ((pp+3 : ℕ) : ℤ) else if a = pp+1 then (r : ℤ) else
        if a = pp+2 then (fr : ℤ) else σ.mem a) ∧
      L' = insert ((pp+2 : ℕ) : ℤ) (insert ((pp+1 : ℕ) : ℤ) (insert (pp : ℤ) L)) := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  have hK : ∀ c : ℕ, c ≤ 130 → (c : ℤ) ≤ lim.word := fun c hc =>
    le_trans (by exact_mod_cast le_trans hc hsp) hsw
  unfold h2q3ceaRec
  refine IEnds.hstore (A := pp) (z := ((pp+3 : ℕ) : ℤ)) (ESR.h2cAddK (x := 14) (c := 0) (A := pp) h14
    (hK 0 (by omega)) (hW _ (by omega))) (ESR.h2cAddK (x := 14) (c := 3) (A := pp) h14 (hK 3 (by omega))
    (hW _ (by omega))) (by omega) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hstore (A := pp+1) (z := (r : ℤ)) (ESR.h2cAddK (x := 14) (c := 1) (A := pp) (by lv) (hK 1 (by omega))
    (hW _ (by omega))) (ESR.var (by lv)) (by omega) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hstore (A := pp+2) (z := (fr : ℤ)) (ESR.h2cAddK (x := 14) (c := 2) (A := pp) (by lv) (hK 2 (by omega))
    (hW _ (by omega))) (ESR.var (by lv)) (by omega) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset_last (ESR.var (by lv)) (by simp [Expr.cost]) ?_
  refine ⟨by simp, fun a => ?_, by simp [Set.insert_comm]⟩
  simp only [Function.update_apply]
  by_cases h2 : a = pp+2
  · subst h2; simp
  · by_cases h1 : a = pp+1
    · subst h1; simp
    · by_cases h0 : a = pp
      · subst h0; simp
      · simp [h0, h1, h2]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrEmitApanFill` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`, EA (`A` panels): the zero fill and the slot stores
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The zero fill of a panel: `mem[base+c] := 0` for `c < n`. -/
theorem h2q3cea_fill_iends {σ : State} {L : Set ℤ} {base n : ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hsp : 130 ≤ lim.space)
    (h14 : σ.loc 14 = base) (h45 : σ.loc 45 = n) (hb : base+n ≤ lim.space) :
    IEnds lim P d (Stmt.for 30 (v 45) (.store (v 14 +' v 30) (k 0))) σ L (20*n+20) fun σ' L' =>
      (∀ x, x ≠ 30 → σ'.loc x = σ.loc x) ∧
      (∀ w, σ'.mem w = if base ≤ w ∧ w < base+n then 0 else σ.mem w) ∧
      (∀ c < n, ((base+c : ℕ) : ℤ) ∈ L') ∧ L ⊆ L' := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  refine IEnds.mono (T := ∑ j ∈ Finset.range n, ((v 45).cost+8+7)+(v 45).cost+5)
    (IEnds.forVar (i := 30) (hi := v 45) (body := .store (v 14 +' v 30) (k 0))
    (I := fun j σ1 r1 => (∀ x, x ≠ 30 → σ1.loc x = σ.loc x) ∧
      (∀ w, σ1.mem w = if base ≤ w ∧ w < base+j then 0 else σ.mem w) ∧
      (∀ c < j, ((base+c : ℕ) : ℤ) ∈ r1) ∧ L ⊆ r1) n (fun _ => 8) ?_ ?_ ?_ ?_ (hW n (by omega)) le_rfl)
    (by simp [Expr.cost]; omega) (fun _ _ h => h)
  · refine ⟨fun x hx => by simp [Function.update_apply, hx], fun w => by simp, fun c hc => by omega,
      subset_rfl⟩
  · rintro j σ1 r1 hj hj30 ⟨i1, i2, i3, i4⟩
    have e14 : σ1.loc 14 = base := by rw [i1 14 (by omega)]; exact h14
    refine IEnds.hstore_last (A := base+j) (z := 0)
      (ESR.addN (ESR.var e14) (ESR.var hj30) (hW _ (by omega))) (ESR.const (by simpa using hW 0 (by omega)))
      (by omega) (by simp [Expr.cost]) ?_
    refine ⟨by simpa using hj30, ?_, ?_, ?_, ?_⟩
    · intro x hx
      simp [Function.update_apply, hx, i1 x hx]
    · intro w
      simp only [Function.update_apply]
      by_cases hw : w = base+j
      · subst hw; simp
      · rw [if_neg hw, i2 w]
        by_cases h1 : base ≤ w ∧ w < base+j
        · rw [if_pos h1, if_pos (by omega)]
        · rw [if_neg h1, if_neg (by omega)]
    · intro c hc
      by_cases hcj : c < j
      · exact Set.mem_insert_of_mem _ (i3 c hcj)
      · obtain rfl : c = j := by omega
        exact Set.mem_insert _ _
    · exact i4.trans (Set.subset_insert _ _)
  · rintro σ1 r1 h30 ⟨i1, i2, i3, i4⟩
    exact ⟨i1, i2, i3, i4⟩
  · rintro j σ1 r1 hj h30 ⟨i1, i2, i3, i4⟩
    refine ⟨trivial, ?_, trivial⟩
    simp [Expr.val, i1 45 (by omega), h45]

/-- The slot stores of one row: `mem[rp+kv q] := 1` for `q < kl`, with the slots read at `kp+q`. -/
theorem h2q3cea_ones_iends {σ : State} {L : Set ℤ} {rp kp kl : ℕ} {kv : ℕ → ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hsp : 130 ≤ lim.space)
    (h29 : σ.loc 29 = rp) (h40 : σ.loc 40 = kp) (h41 : σ.loc 41 = kl)
    (hm : ∀ q < kl, σ.mem (kp+q) = (kv q : ℤ)) (hl : ∀ q < kl, ((kp+q : ℕ) : ℤ) ∈ L)
    (hkp : kp+kl ≤ rp) (hrp : rp ≤ lim.space) (hkv : ∀ q < kl, rp+kv q < lim.space) :
    IEnds lim P d (Stmt.for 42 (v 41) h2q3ceaOnes) σ L (40*kl+20) fun σ' L' =>
      (∀ x, x ≠ 42 → x ≠ 43 → σ'.loc x = σ.loc x) ∧
      (∀ w, σ'.mem w = if ∃ q < kl, w = rp+kv q then 1 else σ.mem w) ∧
      (∀ q < kl, ((rp+kv q : ℕ) : ℤ) ∈ L') ∧ L ⊆ L' := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  have hK : ∀ c : ℕ, c ≤ 130 → (c : ℤ) ≤ lim.word := fun c hc =>
    le_trans (by exact_mod_cast le_trans hc hsp) hsw
  refine IEnds.mono (T := ∑ j ∈ Finset.range kl, ((v 41).cost+24+7)+(v 41).cost+5)
    (IEnds.forVar (i := 42) (hi := v 41) (body := h2q3ceaOnes)
    (I := fun j σ1 r1 => (∀ x, x ≠ 42 → x ≠ 43 → σ1.loc x = σ.loc x) ∧
      (∀ w, σ1.mem w = if ∃ q < j, w = rp+kv q then 1 else σ.mem w) ∧
      (∀ q < j, ((rp+kv q : ℕ) : ℤ) ∈ r1) ∧ L ⊆ r1) kl (fun _ => 24) ?_ ?_ ?_ ?_
      (hW kl (by omega)) le_rfl)
    (by simp [Expr.cost]; omega) (fun _ _ h => h)
  · refine ⟨fun x h42 h43 => by simp [Function.update_apply, h42], fun w => by simp,
      fun q hq => by omega, subset_rfl⟩
  · rintro j σ1 r1 hj hj42 ⟨i1, i2, i3, i4⟩
    have e40 : σ1.loc 40 = kp := by rw [i1 40 (by omega) (by omega)]; exact h40
    have e29 : σ1.loc 29 = rp := by rw [i1 29 (by omega) (by omega)]; exact h29
    have mj : σ1.mem (kp+j) = (kv j : ℤ) := by
      rw [i2, if_neg, hm j hj]
      rintro ⟨q, hq, hh⟩; omega
    refine IEnds.hset (x := 43) (z := (kv j : ℤ)) (ESR.h2cLdR (x := 40) (y := 42) (A := kp) (B := j)
      (by simpa using e40) (by simpa using hj42) (by have := hkv j hj; have := hkp; omega) hsw mj
      (i4 (hl j hj))) (by simp [Expr.cost]) (by omega) ?_
    refine IEnds.hstore_last (A := rp+kv j) (z := 1)
      (ESR.addN (ESR.var (by simpa [Function.update_apply] using e29)) (ESR.var (by simp))
        (hW _ (by have := hkv j hj; omega)))
      (ESR.const (by simpa using hK 1 (by omega))) (hkv j hj) (by simp [Expr.cost]) ?_
    refine ⟨by simpa using hj42, ?_, ?_, ?_, ?_⟩
    · intro x h42 h43
      simp [Function.update_apply, h42, h43, i1 x h42 h43]
    · intro w
      simp only [Function.update_apply]
      by_cases hw : w = rp+kv j
      · subst hw
        rw [if_pos rfl, if_pos ⟨j, by omega, rfl⟩]
      · rw [if_neg hw, i2 w]
        by_cases h1 : ∃ q < j, w = rp+kv q
        · rw [if_pos h1, if_pos (by obtain ⟨q, hq, hh⟩ := h1; exact ⟨q, by omega, hh⟩)]
        · rw [if_neg h1, if_neg (by
          rintro ⟨q, hq, hh⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hq with h | rfl
          · exact h1 ⟨q, h, hh⟩
          · exact hw hh)]
    · intro q hq
      by_cases hqj : q < j
      · exact Set.mem_insert_of_mem _ (i3 q hqj)
      · obtain rfl : q = j := by omega
        exact Set.mem_insert _ _
    · exact i4.trans (Set.subset_insert _ _)
  · rintro σ1 r1 h42 ⟨i1, i2, i3, i4⟩
    exact ⟨i1, i2, i3, i4⟩
  · rintro j σ1 r1 hj h42 ⟨i1, i2, i3, i4⟩
    refine ⟨trivial, ?_, trivial⟩
    simp [Expr.val, i1 41 (by omega) (by omega), h41]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrEmitApanSearch` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`, EA (`A` panels): the binary search of the route list

The search keeps `pos ≤ t < pos+2^(w-i)` and tries the step `2^(w-1-i)` (read from the power table)
in round `i`; `lst` is the strictly increasing route list, `t` the position of `s`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- One round of the search. -/
theorem h2q3cea_step_iends {σ : State} {L : Set ℤ} {w tb s rp len pos i : ℕ} {lst : ℕ → ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hsp : 130 ≤ lim.space)
    (h7 : σ.loc 7 = w) (h12 : σ.loc 12 = tb) (h18 : σ.loc 18 = s) (h32 : σ.loc 32 = rp)
    (h33 : σ.loc 33 = len) (h35 : σ.loc 35 = pos) (h36 : σ.loc 36 = i) (hi : i < w)
    (hpw : ∀ i < w, σ.mem (tb+i) = ((2^i : ℕ) : ℤ)) (hpl : ∀ i < w, ((tb+i : ℕ) : ℤ) ∈ L)
    (hm : ∀ i < len, σ.mem (rp+i) = (lst i : ℤ)) (hl : ∀ i < len, ((rp+i : ℕ) : ℤ) ∈ L)
    (hr : tb+w ≤ lim.space) (hr2 : rp+len ≤ lim.space) (hs1 : s+1 ≤ lim.space)
    (hpos : ((pos+2^(w-1-i) : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d h2q3ceaStep σ L 100 fun σ' L' =>
      (∀ x, x ≠ 35 → x ≠ 37 → x ≠ 38 → σ'.loc x = σ.loc x) ∧ σ'.mem = σ.mem ∧ L' = L ∧
      σ'.loc 35 = ((if pos+2^(w-1-i) < len ∧ lst (pos+2^(w-1-i)) ≤ s then pos+2^(w-1-i) else pos : ℕ) : ℤ) := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  have hK : ∀ c : ℕ, c ≤ 130 → (c : ℤ) ≤ lim.word := fun c hc =>
    le_trans (by exact_mod_cast le_trans hc hsp) hsw
  have ea : ESR lim σ L (v 12 +' v 7 -' k 1 -' v 36) ((tb+w-1-i : ℕ) : ℤ) :=
    ESR.subN (ESR.subN (ESR.addN (ESR.var h12) (ESR.var h7) (hW _ (by omega)))
      (ESR.const (hK 1 (by omega))) (by omega) (hW _ (by omega))) (ESR.var h36) (by omega)
      (hW _ (by omega))
  have m37 : σ.mem (tb+w-1-i) = ((2^(w-1-i) : ℕ) : ℤ) := by
    have := hpw (w-1-i) (by omega)
    rwa [show tb+(w-1-i) = tb+w-1-i by omega] at this
  have l37 : ((tb+w-1-i : ℕ) : ℤ) ∈ L := by
    have := hpl (w-1-i) (by omega)
    rwa [show tb+(w-1-i) = tb+w-1-i by omega] at this
  unfold h2q3ceaStep
  refine IEnds.hset (ESR.load ea (by omega) m37 l37) (by simp [Expr.cost]) (by omega) ?_
  have e38 : ESR lim { σ with loc := Function.update σ.loc 37 ((2^(w-1-i) : ℕ) : ℤ) } L
      (v 35 +' v 37) ((pos+2^(w-1-i) : ℕ) : ℤ) :=
    ESR.addN (ESR.var (by simpa [Function.update_apply] using h35)) (ESR.var (by simp)) hpos
  refine IEnds.hset e38 (by simp [Expr.cost]) (by omega) ?_
  set σ2 : State := { σ with loc := Function.update (Function.update σ.loc 37 ((2^(w-1-i) : ℕ) : ℤ)) 38 ((pos+2^(w-1-i) : ℕ) : ℤ) } with hσ2
  have l35 : σ2.loc 35 = pos := by simp [hσ2, Function.update_apply, h35]
  have l33 : σ2.loc 33 = len := by simp [hσ2, Function.update_apply, h33]
  have l38 : σ2.loc 38 = ((pos+2^(w-1-i) : ℕ) : ℤ) := by simp [hσ2]
  have l32 : σ2.loc 32 = rp := by simp [hσ2, Function.update_apply, h32]
  have l18 : σ2.loc 18 = s := by simp [hσ2, Function.update_apply, h18]
  have lo : ∀ x, x ≠ 35 → x ≠ 37 → x ≠ 38 → σ2.loc x = σ.loc x := fun x h1 h2 h3 => by
    simp [hσ2, Function.update_apply, h2, h3]
  refine IEnds.hiteLt (T := 100-12-12) (ESR.var l38) (ESR.var l33) (fun hc => ?_) (fun hc => ?_) (by simp [Expr.cost])
  · have hc' : pos+2^(w-1-i) < len := by exact_mod_cast hc
    have e1 : ESR lim σ2 L (v 32 +' v 38) ((rp+(pos+2^(w-1-i)) : ℕ) : ℤ) :=
      ESR.addN (ESR.var l32) (ESR.var (by simpa using l38)) (hW _ (by omega))
    have e2 : ESR lim σ2 L (M (v 32 +' v 38)) (lst (pos+2^(w-1-i)) : ℤ) :=
      ESR.load e1 (by omega) (by simpa [hσ2] using hm _ hc') (by simpa using hl _ hc')
    have e3 : ESR lim σ2 L (v 18 +' k 1) ((s+1 : ℕ) : ℤ) :=
      ESR.addN (ESR.var l18) (ESR.const (hK 1 (by omega))) (hW _ (by omega))
    refine IEnds.hiteLt (T := 100-12-12-(1+1+2)) e2 e3 (fun hc2 => ?_) (fun hc2 => ?_) (by simp [Expr.cost])
    · have : lst (pos+2^(w-1-i)) ≤ s := by
        have : (lst (pos+2^(w-1-i)) : ℤ) < ((s+1 : ℕ) : ℤ) := hc2
        omega
      refine IEnds.hset_last (ESR.var l38) (by simp [Expr.cost]) ?_
      refine ⟨fun x h1 h2 h3 => ?_, rfl, rfl, ?_⟩
      · simp [Function.update_apply, h1, lo x h1 h2 h3]
      · simp [if_pos (And.intro hc' this)]
    · have : ¬ lst (pos+2^(w-1-i)) ≤ s := by
        intro h; apply hc2
        have : (lst (pos+2^(w-1-i)) : ℤ) < ((s+1 : ℕ) : ℤ) := by push_cast; exact_mod_cast Nat.lt_succ_of_le h
        exact this
      refine IEnds.skip ⟨lo, rfl, rfl, ?_⟩
      rw [l35, if_neg (by rintro ⟨-, h⟩; exact this h)]
  · have hc' : ¬ pos+2^(w-1-i) < len := fun h => hc (by exact_mod_cast h)
    refine IEnds.skip ⟨lo, rfl, rfl, ?_⟩
    rw [l35, if_neg (by rintro ⟨h, -⟩; exact hc' h)]


theorem h2q3cea_step_math {w j pos t len s : ℕ} {lst : ℕ → ℕ} (hj : j < w)
    (hmono : ∀ i < len, ∀ j < len, i < j → lst i < lst j) (ht : t < len) (hts : lst t = s)
    (h1 : pos ≤ t) (h2 : t < pos+2^(w-j)) :
    (if pos+2^(w-1-j) < len ∧ lst (pos+2^(w-1-j)) ≤ s then pos+2^(w-1-j) else pos) ≤ t ∧
    t < (if pos+2^(w-1-j) < len ∧ lst (pos+2^(w-1-j)) ≤ s then pos+2^(w-1-j) else pos)+2^(w-(j+1)) := by
  have e1 : w-j = (w-1-j)+1 := by omega
  have e2 : w-(j+1) = w-1-j := by omega
  rw [e2]
  rw [e1, pow_succ] at h2
  have hst : 0 < 2^(w-1-j) := by positivity
  generalize 2^(w-1-j) = st at *
  split_ifs with hc
  · refine ⟨?_, by omega⟩
    by_contra hh
    have := hmono t ht _ hc.1 (by omega)
    omega
  · refine ⟨h1, ?_⟩
    by_cases hl : pos+st < len
    · have hh : s < lst (pos+st) := by
        by_contra h; exact hc ⟨hl, by omega⟩
      by_contra hh2
      rcases Nat.lt_or_ge t (pos+st) with h3 | h3
      · omega
      · rcases Nat.eq_or_lt_of_le (show pos+st ≤ t by omega) with h4 | h4
        · rw [h4] at hh; omega
        · have := hmono _ hl t ht h4; omega
    · omega

/-- The binary search. -/
theorem h2q3cea_search_iends {σ : State} {L : Set ℤ} {w tb s rp len t : ℕ} {lst : ℕ → ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hsp : 130 ≤ lim.space)
    (h7 : σ.loc 7 = w) (h12 : σ.loc 12 = tb) (h18 : σ.loc 18 = s) (h32 : σ.loc 32 = rp)
    (h33 : σ.loc 33 = len) (h35 : σ.loc 35 = 0)
    (hpw : ∀ i < w, σ.mem (tb+i) = ((2^i : ℕ) : ℤ)) (hpl : ∀ i < w, ((tb+i : ℕ) : ℤ) ∈ L)
    (hm : ∀ i < len, σ.mem (rp+i) = (lst i : ℤ)) (hl : ∀ i < len, ((rp+i : ℕ) : ℤ) ∈ L)
    (hr : tb+w ≤ lim.space) (hr2 : rp+len ≤ lim.space) (hs1 : s+1 ≤ lim.space)
    (hmono : ∀ i < len, ∀ j < len, i < j → lst i < lst j) (ht : t < len) (hts : lst t = s)
    (hlen : len < 2^w) (hword : ((2^(w+1) : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d (Stmt.for 36 (v 7) h2q3ceaStep) σ L (120*w+20) fun σ' L' =>
      (∀ x, x ≠ 35 → x ≠ 36 → x ≠ 37 → x ≠ 38 → σ'.loc x = σ.loc x) ∧ σ'.loc 35 = t ∧
      σ'.mem = σ.mem ∧ L' = L := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  have hww : (w : ℤ) ≤ lim.word := by
    have : w ≤ 2^(w+1) := by have := Nat.lt_two_pow_self (n := w); have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (Nat.le_succ w); omega
    exact le_trans (by exact_mod_cast this) hword
  refine IEnds.mono (T := ∑ j ∈ Finset.range w, ((v 7).cost+100+7)+(v 7).cost+5)
    (IEnds.forVar (i := 36) (hi := v 7) (body := h2q3ceaStep)
    (I := fun j σ1 r1 => (∀ x, x ≠ 36 → x ≠ 35 → x ≠ 37 → x ≠ 38 → σ1.loc x = σ.loc x) ∧
      (∃ pos : ℕ, σ1.loc 35 = (pos : ℤ) ∧ pos ≤ t ∧ t < pos+2^(w-j)) ∧ σ1.mem = σ.mem ∧ r1 = L)
    w (fun _ => 100) ?_ ?_ ?_ ?_ hww le_rfl)
    (by simp [Expr.cost]; omega) (fun _ _ h => h)
  · refine ⟨fun x h1 h2 h3 h4 => by simp [Function.update_apply, h1], ⟨0, by simpa [Function.update_apply] using h35, by omega, by simpa using ht.trans hlen⟩, rfl, rfl⟩
  · rintro j σ1 r1 hj hj36 ⟨i1, ⟨pos, i2, i3, i4⟩, i5, i6⟩
    subst i6
    have hlt : ∀ x, x ≠ 36 → x ≠ 35 → x ≠ 37 → x ≠ 38 → σ1.loc x = σ.loc x := i1
    have hp2 : pos < 2^w := lt_of_le_of_lt i3 (ht.trans hlen)
    have hp3 : 2^(w-1-j) ≤ 2^w := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hp4 : ((pos+2^(w-1-j) : ℕ) : ℤ) ≤ lim.word := by
      refine le_trans ?_ hword
      have : 2^(w+1) = 2^w+2^w := by rw [pow_succ]; ring
      exact_mod_cast (by omega : pos+2^(w-1-j) ≤ 2^(w+1))
    refine IEnds.mono (h2q3cea_step_iends (σ := σ1) (L := r1) (w := w) (tb := tb) (s := s) (rp := rp)
      (len := len) (pos := pos) (i := j) (lst := lst) hsw hsp (by rw [i1 7 (by omega) (by omega) (by omega) (by omega)]; exact h7)
      (by rw [i1 12 (by omega) (by omega) (by omega) (by omega)]; exact h12)
      (by rw [i1 18 (by omega) (by omega) (by omega) (by omega)]; exact h18)
      (by rw [i1 32 (by omega) (by omega) (by omega) (by omega)]; exact h32)
      (by rw [i1 33 (by omega) (by omega) (by omega) (by omega)]; exact h33) i2 hj36 hj
      (by rw [i5]; exact hpw) hpl (by rw [i5]; exact hm) hl hr hr2 hs1 hp4) le_rfl ?_
    rintro σ' r' ⟨o1, o2, o3, o4⟩
    have hm2 := h2q3cea_step_math hj hmono ht hts i3 i4
    refine ⟨by simpa using (o1 36 (by omega) (by omega) (by omega)).trans hj36, ?_, ?_, ?_, ?_⟩
    · intro x h1 h2 h3 h4
      simp only [Function.update_apply]
      rw [if_neg h1, o1 x h2 h3 h4, i1 x h1 h2 h3 h4]
    · refine ⟨_, ?_, hm2.1, hm2.2⟩
      simp only [Function.update_apply, if_neg (show 35 ≠ 36 by omega)]
      rw [o4]
    · exact o2.trans i5
    · exact o3
  · rintro σ1 r1 h36 ⟨i1, ⟨pos, i2, i3, i4⟩, i5, i6⟩
    refine ⟨fun x h1 h2 h3 h4 => i1 x h2 h1 h3 h4, ?_, i5, i6⟩
    have : pos = t := by simp at i4; omega
    rw [i2, this]
  · rintro j σ1 r1 hj h36 ⟨i1, i2, i3, i4⟩
    refine ⟨trivial, ?_, trivial⟩
    simp [Expr.val, i1 7 (by omega) (by omega) (by omega) (by omega), h7]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrEmitApanReal` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`, EA (`A` panels): the row of a real representative
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The memory facts one real row reads (all below `fr`). -/
structure H2cRealData (mem : ℕ → ℤ) (L : Set ℤ) (lim : Limits) (fr wptr rbR u rOff aOff w s : ℕ)
    (Ii : ℕ) : Type where
  zz : ℕ
  rp0 : ℕ
  len : ℕ
  ap0 : ℕ
  t : ℕ
  kp : ℕ
  kl : ℕ
  lst : ℕ → ℕ
  kv : ℕ → ℕ
  m1 : mem (wptr+rbR+u) = zz
  l1 : ((wptr+rbR+u : ℕ) : ℤ) ∈ L
  r1 : wptr+rbR+u < lim.space
  m2 : mem (rOff+2*zz) = rp0
  l2 : ((rOff+2*zz : ℕ) : ℤ) ∈ L
  m3 : mem (rOff+2*zz+1) = len
  l3 : ((rOff+2*zz+1 : ℕ) : ℤ) ∈ L
  m4 : mem (aOff+2*zz) = ap0
  l4 : ((aOff+2*zz : ℕ) : ℤ) ∈ L
  r2 : rOff+2*zz+1 < lim.space
  r3 : aOff+2*zz < lim.space
  lm : ∀ i < len, mem (rp0+i) = (lst i : ℤ)
  ll : ∀ i < len, ((rp0+i : ℕ) : ℤ) ∈ L
  rl : rp0+len ≤ lim.space
  mono : ∀ i < len, ∀ j < len, i < j → lst i < lst j
  ht : t < len
  hts : lst t = s
  hlen : len < 2^w
  m5 : mem (ap0+2*t) = kp
  l5 : ((ap0+2*t : ℕ) : ℤ) ∈ L
  m6 : mem (ap0+2*t+1) = kl
  l6 : ((ap0+2*t+1 : ℕ) : ℤ) ∈ L
  r4 : ap0+2*t+1 < lim.space
  km : ∀ q < kl, mem (kp+q) = (kv q : ℤ)
  kL : ∀ q < kl, ((kp+q : ℕ) : ℤ) ∈ L
  kfr : kp+kl ≤ fr
  kIi : ∀ q < kl, kv q < Ii
  b1 : wptr+rbR+u < fr
  b2 : rOff+2*zz+1 < fr
  b3 : aOff+2*zz < fr
  b4 : rp0+len ≤ fr
  b5 : ap0+2*t+1 < fr

/-- One real row: the slot stores at `rowp+slot`. -/
theorem h2q3cea_real_iends {σ : State} {L : Set ℤ} {fr wptr rbR u rOff aOff w tb s rowp Ii : ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hsp : 130 ≤ lim.space)
    (h7 : σ.loc 7 = w) (h10 : σ.loc 10 = rOff) (h11 : σ.loc 11 = aOff) (h12 : σ.loc 12 = tb)
    (h18 : σ.loc 18 = s) (h25 : σ.loc 25 = wptr) (h27 : σ.loc 27 = rbR) (h28 : σ.loc 28 = u)
    (h29 : σ.loc 29 = rowp)
    (hpw : ∀ i < w, σ.mem (tb+i) = ((2^i : ℕ) : ℤ)) (hpl : ∀ i < w, ((tb+i : ℕ) : ℤ) ∈ L)
    (hr : tb+w ≤ lim.space) (hs1 : s+1 ≤ lim.space) (hword : ((2^(w+1) : ℕ) : ℤ) ≤ lim.word)
    (hfr : fr ≤ rowp) (hrow : rowp+Ii ≤ lim.space)
    (D : H2cRealData σ.mem L lim fr wptr rbR u rOff aOff w s Ii) :
    IEnds lim P d h2q3ceaReal σ L (120*w+40*D.kl+200) fun σ' L' =>
      (∀ x, (x < 31 ∨ 45 ≤ x ∨ x = 39) → σ'.loc x = σ.loc x) ∧
      (∀ a, σ'.mem a = if ∃ i < D.kl, a = rowp+D.kv i then 1 else σ.mem a) ∧
      (∀ i < D.kl, ((rowp+D.kv i : ℕ) : ℤ) ∈ L') ∧ L ⊆ L' := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  have hK : ∀ c : ℕ, c ≤ 130 → (c : ℤ) ≤ lim.word := fun c hc =>
    le_trans (by exact_mod_cast le_trans hc hsp) hsw
  obtain ⟨zz, rp0, len, ap0, t, kp, kl, lst, kv, m1, l1, r1, m2, l2, m3, l3, m4, l4, r2, r3, lm, ll, rl,
    mono, ht, hts, hlen, m5, l5, m6, l6, r4, km, kL, kfr, kIi, -, -, -, -, -⟩ := D
  unfold h2q3ceaReal
  -- z
  refine IEnds.hset (z := (zz : ℤ)) (ESR.load (ESR.addN (ESR.addN (ESR.var h25) (ESR.var h27)
    (hW _ (by omega))) (ESR.var h28) (hW _ (by omega))) r1 m1 l1) (by simp [Expr.cost]) (by omega) ?_
  -- rep pointer, length, aptr
  refine IEnds.hset (z := (rp0 : ℤ)) (ESR.load (ESR.addN (ESR.var (by simpa [Function.update_apply] using h10))
    (ESR.mulN (ESR.const (hK 2 (by omega))) (ESR.var (z := (zz : ℤ)) (by simp)) (hW _ (by omega))) (hW _ (by omega)))
    (by omega) (by simpa using m2) (by simpa using l2)) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (z := (len : ℤ)) (ESR.load (ESR.addN (ESR.addN (ESR.var (by simpa [Function.update_apply] using h10))
    (ESR.mulN (ESR.const (hK 2 (by omega))) (ESR.var (z := (zz : ℤ)) (by simp)) (hW _ (by omega))) (hW _ (by omega)))
    (ESR.const (hK 1 (by omega))) (hW _ (by omega)))
    (by omega) (by simpa using m3) (by simpa using l3)) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (z := (ap0 : ℤ)) (ESR.load (ESR.addN (ESR.var (by simpa [Function.update_apply] using h11))
    (ESR.mulN (ESR.const (hK 2 (by omega))) (ESR.var (z := (zz : ℤ)) (by simp)) (hW _ (by omega))) (hW _ (by omega)))
    (by omega) (by simpa using m4) (by simpa using l4)) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (z := ((0 : ℕ) : ℤ)) (ESR.const (hK 0 (by omega))) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.seq (120*w+20) (h2q3cea_search_iends (w := w) (tb := tb) (s := s) (rp := rp0) (len := len)
    (t := t) (lst := lst) hsw hsp (by simp [Function.update_apply, h7]) (by simp [Function.update_apply, h12])
    (by simp [Function.update_apply, h18]) (by simp) (by simp) (by simp) hpw hpl lm ll hr rl hs1 mono ht hts
    hlen hword) ?_ (by omega)
  rintro σ1 r1 ⟨o1, o2, o3, o4⟩
  have e29 : σ1.loc 29 = rowp := by
    rw [o1 29 (by omega) (by omega) (by omega) (by omega)]; simpa [Function.update_apply] using h29
  have e34 : σ1.loc 34 = ap0 := by
    rw [o1 34 (by omega) (by omega) (by omega) (by omega)]; simp [Function.update_apply]
  subst o4
  have hmem : σ1.mem = σ.mem := o3
  refine IEnds.hset (z := ((ap0+2*t : ℕ) : ℤ)) (ESR.addN (ESR.var e34)
    (ESR.mulN (ESR.const (hK 2 (by omega))) (ESR.var (by simpa using o2)) (hW _ (by omega)))
    (hW _ (by omega))) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (z := (kp : ℤ)) (ESR.h2cLdK (x := 44) (c := 0) (A := ap0+2*t) (by simp) (hK 0 (by omega))
    (by omega) hsw (by simpa [hmem] using m5) (by simpa using l5)) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (z := (kl : ℤ)) (ESR.h2cLdK (x := 44) (c := 1) (A := ap0+2*t) (by simp) (hK 1 (by omega))
    (by omega) hsw (by simpa [hmem] using m6) (by simpa using l6)) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.mono (h2q3cea_ones_iends (rp := rowp) (kp := kp) (kl := kl) (kv := kv) hsw hsp
    (by simpa [Function.update_apply] using e29) (by simp) (by simp) (fun q hq => by simpa [hmem] using km q hq)
    (fun q hq => by simpa using kL q hq) (by omega) (by omega) (fun q hq => by have := kIi q hq; omega))
    (by dsimp only; omega) ?_
  rintro σ2 r2' ⟨q1, q2, q3, q4⟩
  refine ⟨fun x hx => ?_, fun a => ?_, q3, q4⟩
  · rw [q1 x (by omega) (by omega)]
    have e1 : σ1.loc x = σ.loc x := by
      rw [o1 x (by omega) (by omega) (by omega) (by omega)]
      simp [Function.update_apply, show x ≠ 31 by omega, show x ≠ 32 by omega, show x ≠ 33 by omega,
        show x ≠ 34 by omega, show x ≠ 35 by omega]
    simp [Function.update_apply, show x ≠ 44 by omega, show x ≠ 40 by omega, show x ≠ 41 by omega, e1]
  · rw [q2 a, hmem]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrEmitApanRow` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`, EA (`A` panels): one panel row
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program}  {d : ℕ}

open Classical in
/-- One panel row `u`: row base `rowp = pp+u·Ii`; if `rbR+u < nr` the slots `Sset` of its
representative are stored as `1`. -/
theorem h2q3cea_row_iends {σ : State} {L : Set ℤ} {fr wptr rbR u rOff aOff w tb s pp Ii nr KL : ℕ}
    {Sset : Set ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hsp : 130 ≤ lim.space)
    (h7 : σ.loc 7 = w) (h10 : σ.loc 10 = rOff) (h11 : σ.loc 11 = aOff) (h12 : σ.loc 12 = tb)
    (h14 : σ.loc 14 = pp) (h18 : σ.loc 18 = s) (h24 : σ.loc 24 = Ii) (h25 : σ.loc 25 = wptr)
    (h26 : σ.loc 26 = nr) (h27 : σ.loc 27 = rbR) (h28 : σ.loc 28 = u)
    (hpw : ∀ i < w, σ.mem (tb+i) = ((2^i : ℕ) : ℤ)) (hpl : ∀ i < w, ((tb+i : ℕ) : ℤ) ∈ L)
    (hr : tb+w ≤ lim.space) (hs1 : s+1 ≤ lim.space) (hword : ((2^(w+1) : ℕ) : ℤ) ≤ lim.word)
    (hfr : fr ≤ pp) (hrow : pp+(u+1)*Ii ≤ lim.space) (hw1 : 1 ≤ w) (hnr : nr ≤ lim.space) (hrbu : ((rbR+u : ℕ) : ℤ) ≤ lim.word)
    (hD : rbR+u < nr → ∃ D : H2cRealData σ.mem L lim fr wptr rbR u rOff aOff w s Ii,
      D.kl ≤ KL ∧ ∀ q, q ∈ Sset ↔ ∃ i < D.kl, D.kv i = q) :
    IEnds lim P d h2q3ceaRow σ L (120*w+40*KL+300) fun σ' L' =>
      (∀ x, (x < 29 ∨ 45 ≤ x ∨ x = 39) → σ'.loc x = σ.loc x) ∧ σ'.loc 29 = ((pp+u*Ii : ℕ) : ℤ) ∧
      (∀ a, σ'.mem a = if rbR+u < nr ∧ ∃ q ∈ Sset, a = pp+u*Ii+q then 1 else σ.mem a) ∧
      (∀ q ∈ Sset, rbR+u < nr → ((pp+u*Ii+q : ℕ) : ℤ) ∈ L') ∧ L ⊆ L' := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  have hK : ∀ c : ℕ, c ≤ 130 → (c : ℤ) ≤ lim.word := fun c hc =>
    le_trans (by exact_mod_cast le_trans hc hsp) hsw
  have hui : pp+u*Ii+Ii ≤ lim.space := by
    have : (u+1)*Ii = u*Ii+Ii := by ring
    omega
  unfold h2q3ceaRow
  refine IEnds.hset (z := ((pp+u*Ii : ℕ) : ℤ)) (ESR.addN (ESR.var h14)
    (ESR.mulN (ESR.var h28) (ESR.var h24) (hW _ (by omega))) (hW _ (by omega))) (by simp [Expr.cost])
    (by omega) ?_
  set σ0 : State := { σ with loc := Function.update σ.loc 29 ((pp+u*Ii : ℕ) : ℤ) } with hσ0
  have l27 : σ0.loc 27 = rbR := by simp [hσ0, Function.update_apply, h27]
  have l28 : σ0.loc 28 = u := by simp [hσ0, Function.update_apply, h28]
  have l26 : σ0.loc 26 = nr := by simp [hσ0, Function.update_apply, h26]
  have lo : ∀ x, x ≠ 29 → σ0.loc x = σ.loc x := fun x hx => by simp [hσ0, Function.update_apply, hx]
  refine IEnds.hiteLt (T := 120*w+40*KL+300-12) (ESR.addN (ESR.var l27) (ESR.var l28) hrbu)
    (ESR.var l26) (fun hc => ?_) (fun hc => ?_) (by simp [Expr.cost])
  · have hc' : rbR+u < nr := by exact_mod_cast hc
    obtain ⟨D, hKL, hS⟩ := hD hc'
    refine IEnds.mono (h2q3cea_real_iends (σ := σ0) (L := L) (fr := fr) (wptr := wptr) (rbR := rbR)
      (u := u) (rOff := rOff) (aOff := aOff) (w := w) (tb := tb) (s := s) (rowp := pp+u*Ii) (Ii := Ii)
      hsw hsp (by rw [lo 7 (by omega)]; exact h7) (by rw [lo 10 (by omega)]; exact h10)
      (by rw [lo 11 (by omega)]; exact h11) (by rw [lo 12 (by omega)]; exact h12)
      (by rw [lo 18 (by omega)]; exact h18) (by rw [lo 25 (by omega)]; exact h25) l27 l28
      (by simp [hσ0]) hpw hpl hr hs1 hword (by nlinarith) (by nlinarith) D) (by simp [Expr.cost]; omega) ?_
    rintro σ' L' ⟨o1, o2, o3, o4⟩
    refine ⟨fun x hx => ?_, ?_, fun a => ?_, fun q hq _ => ?_, o4.trans' ?_⟩
    · rw [o1 x (by omega), lo x (by omega)]
    · rw [o1 29 (by omega)]; simp [hσ0]
    · rw [o2 a]
      by_cases h : ∃ i < D.kl, a = pp+u*Ii+D.kv i
      · rw [if_pos h, if_pos]
        obtain ⟨i, hi, rfl⟩ := h
        exact ⟨hc', D.kv i, (hS _).2 ⟨i, hi, rfl⟩, rfl⟩
      · rw [if_neg h, if_neg]
        rintro ⟨-, q, hq, rfl⟩
        obtain ⟨i, hi, rfl⟩ := (hS q).1 hq
        exact h ⟨i, hi, rfl⟩
    · obtain ⟨i, hi, rfl⟩ := (hS q).1 hq
      exact o3 i hi
    · intro x hx; exact hx
  · have hc' : ¬ rbR+u < nr := fun h => hc (by exact_mod_cast h)
    refine IEnds.skip ⟨fun x hx => lo x (by omega), by simp [hσ0], fun a => ?_, fun q hq h => absurd h hc', subset_rfl⟩
    rw [if_neg (fun h => hc' h.1)]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrEmitApanRows` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`, EA (`A` panels): the loop over the panel rows of a job
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The row data survives writes at or above `fr` and growth of the live set. -/
def H2cRealData.transport {mem mem' : ℕ → ℤ} {L L' : Set ℤ} {lim : Limits}
    {fr wptr rbR u rOff aOff w s Ii : ℕ} (D : H2cRealData mem L lim fr wptr rbR u rOff aOff w s Ii)
    (hs : ∀ a < fr, mem' a = mem a) (hL : L ⊆ L') :
    H2cRealData mem' L' lim fr wptr rbR u rOff aOff w s Ii where
  zz := D.zz
  rp0 := D.rp0
  len := D.len
  ap0 := D.ap0
  t := D.t
  kp := D.kp
  kl := D.kl
  lst := D.lst
  kv := D.kv
  m1 := by rw [hs _ D.b1]; exact D.m1
  l1 := hL D.l1
  r1 := D.r1
  m2 := by rw [hs _ (by have := D.b2; omega)]; exact D.m2
  l2 := hL D.l2
  m3 := by rw [hs _ D.b2]; exact D.m3
  l3 := hL D.l3
  m4 := by rw [hs _ D.b3]; exact D.m4
  l4 := hL D.l4
  r2 := D.r2
  r3 := D.r3
  lm := fun i hi => by rw [hs _ (by have := D.b4; omega)]; exact D.lm i hi
  ll := fun i hi => hL (D.ll i hi)
  rl := D.rl
  mono := D.mono
  ht := D.ht
  hts := D.hts
  hlen := D.hlen
  m5 := by rw [hs _ (by have := D.b5; omega)]; exact D.m5
  l5 := hL D.l5
  m6 := by rw [hs _ D.b5]; exact D.m6
  l6 := hL D.l6
  r4 := D.r4
  km := fun q hq => by rw [hs _ (by have := D.kfr; omega)]; exact D.km q hq
  kL := fun q hq => hL (D.kL q hq)
  kfr := D.kfr
  kIi := D.kIi
  b1 := D.b1
  b2 := D.b2
  b3 := D.b3
  b4 := D.b4
  b5 := D.b5

section

variable {lim : Limits} {P : Program}  {d : ℕ}

open Classical in
/-- The loop over the panel rows. -/
theorem h2q3cea_rows_iends {σ : State} {L : Set ℤ}
    {fr wptr rbR rOff aOff w tb s pp Ii nr KL R : ℕ} {Sset : ℕ → Set ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hsp : 130 ≤ lim.space)
    (h7 : σ.loc 7 = w) (h10 : σ.loc 10 = rOff) (h11 : σ.loc 11 = aOff) (h12 : σ.loc 12 = tb)
    (h14 : σ.loc 14 = pp) (h18 : σ.loc 18 = s) (h23 : σ.loc 23 = R) (h24 : σ.loc 24 = Ii)
    (h25 : σ.loc 25 = wptr) (h26 : σ.loc 26 = nr) (h27 : σ.loc 27 = rbR)
    (hpw : ∀ i < w, σ.mem (tb+i) = ((2^i : ℕ) : ℤ)) (hpl : ∀ i < w, ((tb+i : ℕ) : ℤ) ∈ L)
    (htb : tb+w ≤ pp) (hfs : fr ≤ lim.space)
    (hs1 : s+1 ≤ lim.space) (hword : ((2^(w+1) : ℕ) : ℤ) ≤ lim.word)
    (hfr : fr ≤ pp) (hrow : pp+R*Ii ≤ lim.space) (hw1 : 1 ≤ w) (hnr : nr ≤ lim.space)
    (hrbu : ((rbR+R : ℕ) : ℤ) ≤ lim.word)
    (hD : ∀ u < R, rbR+u < nr → ∀ (mem' : ℕ → ℤ) (L' : Set ℤ), (∀ a < fr, mem' a = σ.mem a) → L ⊆ L' →
      ∃ D : H2cRealData mem' L' lim fr wptr rbR u rOff aOff w s Ii,
      D.kl ≤ KL ∧ ∀ q, q ∈ Sset u ↔ ∃ i < D.kl, D.kv i = q) :
    IEnds lim P d (Stmt.for 28 (v 23) h2q3ceaRow) σ L (R*(120*w+40*KL+320)+20) fun σ' L' =>
      (∀ x, (x < 28 ∨ 45 ≤ x ∨ x = 39) → σ'.loc x = σ.loc x) ∧
      (∀ a, σ'.mem a = if ∃ u < R, rbR+u < nr ∧ ∃ q ∈ Sset u, a = pp+u*Ii+q then 1 else σ.mem a) ∧
      (∀ u < R, rbR+u < nr → ∀ q ∈ Sset u, ((pp+u*Ii+q : ℕ) : ℤ) ∈ L') ∧ L ⊆ L' := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  refine IEnds.mono (T := ∑ j ∈ Finset.range R, ((v 23).cost+(120*w+40*KL+300)+7)+(v 23).cost+5)
    (IEnds.forVar (i := 28) (hi := v 23) (body := h2q3ceaRow)
    (I := fun j σ1 r1 => (∀ x, (x < 28 ∨ 45 ≤ x ∨ x = 39) → σ1.loc x = σ.loc x) ∧
      (∀ a, σ1.mem a = if ∃ u < j, rbR+u < nr ∧ ∃ q ∈ Sset u, a = pp+u*Ii+q then 1 else σ.mem a) ∧
      (∀ u < j, rbR+u < nr → ∀ q ∈ Sset u, ((pp+u*Ii+q : ℕ) : ℤ) ∈ r1) ∧ L ⊆ r1)
    R (fun _ => 120*w+40*KL+300) ?_ ?_ ?_ ?_ (le_trans (by exact_mod_cast Nat.le_add_left R rbR) hrbu) le_rfl)
    (by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; simp only [Expr.cost]; nlinarith) (fun _ _ h => h)
  · refine ⟨fun x hx => by simp [Function.update_apply, show x ≠ 28 by omega], fun a => by simp,
      fun u hu => by omega, subset_rfl⟩
  · rintro j σ1 r1 hj hj28 ⟨i1, i2, i3, i4⟩
    have hsame : ∀ a < pp, σ1.mem a = σ.mem a := fun a ha => by
      rw [i2 a, if_neg]
      rintro ⟨u, hu, -, q, hq, rfl⟩
      omega
    have hjj : (j+1)*Ii ≤ R*Ii := Nat.mul_le_mul_right _ hj
    refine IEnds.mono (h2q3cea_row_iends (σ := σ1) (L := r1) (fr := fr) (wptr := wptr) (rbR := rbR)
      (u := j) (rOff := rOff) (aOff := aOff) (w := w) (tb := tb) (s := s) (pp := pp) (Ii := Ii)
      (nr := nr) (KL := KL) (Sset := Sset j) hsw hsp
      (by rw [i1 7 (by omega)]; exact h7) (by rw [i1 10 (by omega)]; exact h10)
      (by rw [i1 11 (by omega)]; exact h11) (by rw [i1 12 (by omega)]; exact h12)
      (by rw [i1 14 (by omega)]; exact h14) (by rw [i1 18 (by omega)]; exact h18)
      (by rw [i1 24 (by omega)]; exact h24) (by rw [i1 25 (by omega)]; exact h25)
      (by rw [i1 26 (by omega)]; exact h26) (by rw [i1 27 (by omega)]; exact h27) hj28
      (fun i hi => by rw [hsame _ (by omega)]; exact hpw i hi) (fun i hi => i4 (hpl i hi))
      (by omega) hs1 hword hfr (by omega) hw1 hnr (le_trans (by exact_mod_cast (by omega : rbR+j ≤ rbR+R)) hrbu)
      (fun hc => by
        obtain ⟨D, h1, h2⟩ := hD j hj hc σ1.mem r1 (fun a ha => hsame a (by omega)) i4
        exact ⟨D, h1, h2⟩)) le_rfl ?_
    rintro σ' r' ⟨o1, o2, o3, o4, o5⟩
    refine ⟨by simpa using (o1 28 (by omega)).trans hj28, fun x hx => ?_, fun a => ?_, fun u hu hc q hq => ?_,
      i4.trans o5⟩
    · simp only [Function.update_apply]
      rw [if_neg (by omega), o1 x (by omega), i1 x hx]
    · simp only [Function.update_apply]
      rw [o3 a, i2 a]
      by_cases h1 : rbR+j < nr ∧ ∃ q ∈ Sset j, a = pp+j*Ii+q
      · rw [if_pos h1, if_pos]
        obtain ⟨hc, q, hq, hh⟩ := h1
        exact ⟨j, by omega, hc, q, hq, hh⟩
      · rw [if_neg h1]
        by_cases h2 : ∃ u < j, rbR+u < nr ∧ ∃ q ∈ Sset u, a = pp+u*Ii+q
        · rw [if_pos h2, if_pos]
          obtain ⟨u, hu, h⟩ := h2
          exact ⟨u, by omega, h⟩
        · rw [if_neg h2, if_neg]
          rintro ⟨u, hu, h⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hu with hu | rfl
          · exact h2 ⟨u, hu, h⟩
          · exact h1 h
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hu with hu | rfl
      · exact o5 (i3 u hu hc q hq)
      · exact o4 q hq hc
  · rintro σ1 r1 h28 ⟨i1, i2, i3, i4⟩
    exact ⟨i1, i2, i3, i4⟩
  · rintro j σ1 r1 hj h28 ⟨i1, i2, i3, i4⟩
    refine ⟨trivial, ?_, trivial⟩
    simp [Expr.val, i1 23 (by omega), h23]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrEmitApanJob` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`, EA (`A` panels`): one job
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program}  {d : ℕ}

set_option maxHeartbeats 2000000 in
open Classical in
/-- Job `jj`: its reads, the table entry `mem[fr+jj] := pp`, the zero fill of the panel
`[pp, pp+R·Ii)` and the slot stores of its rows. -/
theorem h2q3cea_job_iends {σ : State} {L : Set ℤ}
    {fr jp spc rowT w rOff aOff tb pp jj s rb dep rows inner wptr nr R Ii KL rbR : ℕ}
    {Sset : ℕ → Set ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hsp : 130 ≤ lim.space)
    (h2 : σ.loc 2 = fr) (h4 : σ.loc 4 = jp) (h5 : σ.loc 5 = spc) (h7 : σ.loc 7 = w)
    (h9 : σ.loc 9 = rowT) (h10 : σ.loc 10 = rOff) (h11 : σ.loc 11 = aOff) (h12 : σ.loc 12 = tb)
    (h14 : σ.loc 14 = pp) (h17 : σ.loc 17 = jj)
    (m1 : σ.mem (jp+3*jj) = s) (m2 : σ.mem (jp+3*jj+1) = rb) (m3 : σ.mem (spc+20*jj+13) = dep)
    (m4 : σ.mem (spc+20*jj+14) = rows) (m5 : σ.mem (spc+20*jj+15) = inner)
    (m6 : σ.mem (rowT+4*s) = wptr) (m7 : σ.mem (rowT+4*s+1) = nr)
    (l1 : ((jp+3*jj : ℕ) : ℤ) ∈ L) (l2 : ((jp+3*jj+1 : ℕ) : ℤ) ∈ L)
    (l3 : ((spc+20*jj+13 : ℕ) : ℤ) ∈ L) (l4 : ((spc+20*jj+14 : ℕ) : ℤ) ∈ L)
    (l5 : ((spc+20*jj+15 : ℕ) : ℤ) ∈ L) (l6 : ((rowT+4*s : ℕ) : ℤ) ∈ L)
    (l7 : ((rowT+4*s+1 : ℕ) : ℤ) ∈ L)
    (r1 : jp+3*jj+1 < lim.space) (r2 : spc+20*jj+15 < lim.space) (r3 : rowT+4*s+1 < lim.space)
    (hfj : fr+jj < tb) (htb : tb+w ≤ pp) (hfr : fr ≤ pp)
    (hpw : ∀ i < w, σ.mem (tb+i) = ((2^i : ℕ) : ℤ)) (hpl : ∀ i < w, ((tb+i : ℕ) : ℤ) ∈ L)
    (hs1 : s+1 ≤ lim.space) (hword : ((2^(w+1) : ℕ) : ℤ) ≤ lim.word) (hw1 : 1 ≤ w)
    (hR : rows^dep = R) (hI : inner^dep = Ii) (hR1 : 1 ≤ R) (hI1 : 1 ≤ Ii) (hdep : dep ≤ lim.space)
    (hRI : pp+R*Ii ≤ lim.space) (hnr : nr ≤ lim.space) (hrbR1 : rb < nr → rbR = rb*R)
    (hrbR2 : ¬ rb < nr → rbR = nr) (hnrR : ((nr*R+R : ℕ) : ℤ) ≤ lim.word)
    (hS : ∀ u q, q ∈ Sset u → q < Ii)
    (hD : ∀ u < R, rbR+u < nr → ∀ (mem' : ℕ → ℤ) (L' : Set ℤ), (∀ a < fr, mem' a = σ.mem a) →
      L ⊆ L' → ∃ D : H2cRealData mem' L' lim fr wptr (rbR) u rOff aOff w s Ii,
      D.kl ≤ KL ∧ ∀ q, q ∈ Sset u ↔ ∃ i < D.kl, D.kv i = q) :
    IEnds lim P d h2q3ceaJob σ L (30*dep+20*(R*Ii)+R*(120*w+40*KL+320)+600) fun σ' L' =>
      σ'.loc 14 = ((pp+R*Ii : ℕ) : ℤ) ∧ (∀ x, x < 18 → x ≠ 14 → σ'.loc x = σ.loc x) ∧
      (∀ a, σ'.mem a = if ∃ u < R, rbR+u < nr ∧ ∃ q ∈ Sset u, a = pp+u*Ii+q then 1
        else if pp ≤ a ∧ a < pp+R*Ii then 0 else if a = fr+jj then (pp : ℤ) else σ.mem a) ∧
      (∀ c < R*Ii, ((pp+c : ℕ) : ℤ) ∈ L') ∧ ((fr+jj : ℕ) : ℤ) ∈ L' ∧ L ⊆ L' := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  have hK : ∀ c : ℕ, c ≤ 130 → (c : ℤ) ≤ lim.word := fun c hc =>
    le_trans (by exact_mod_cast le_trans hc hsp) hsw
  have hRle : R ≤ R*Ii := Nat.le_mul_of_pos_right _ hI1
  have hIle : Ii ≤ R*Ii := Nat.le_mul_of_pos_left _ hR1
  unfold h2q3ceaJob
  refine IEnds.seq 200 (h2q3cea_read_iends (σ := σ) (L := L) (fr := fr) (jp := jp) (spc := spc)
    (rowT := rowT) (pp := pp) (jj := jj) (s := s) (rb := rb) (dep := dep) (rows := rows)
    (inner := inner) (wptr := wptr) (nr := nr) hsw hsp h2 h4 h5 h9 h14 h17 m1 m2 m3 m4 m5 m6 m7
    l1 l2 l3 l4 l5 l6 l7 r1 r2 r3 (by omega)) ?_ (by omega)
  rintro σ0 L0 ⟨a18, a19, a20, a21, a22, a25, a26, ao, am, aL⟩
  have g : ∀ x, x ≠ 18 → x ≠ 19 → x ≠ 20 → x ≠ 21 → x ≠ 22 → x ≠ 25 → x ≠ 26 → x ≠ 44 →
      σ0.loc x = σ.loc x := ao
  have hpowR : rows^dep ≤ lim.space := by rw [hR]; omega
  have hpowI : inner^dep ≤ lim.space := by rw [hI]; omega
  have hmem0 : ∀ a, a < pp → a ≠ fr+jj → σ0.mem a = σ.mem a := fun a h1 h2 => by rw [am a, if_neg h2]
  refine IEnds.seq (15*dep+30) (h2q3cea_pow_iends (σ := σ0) (x := 23) (i := 46) (m := 21) (dr := 20)
    (a := rows) (n := dep) (N := lim.space) (by omega) (by omega) (by omega) (by omega) (by omega)
    (hW dep hdep) hsw (by omega) hpowR a21 a20) ?_ (by omega)
  rintro σ1 r1 ⟨p1, p2, p3, p4⟩
  refine IEnds.seq (15*dep+30) (h2q3cea_pow_iends (σ := σ1) (x := 24) (i := 46) (m := 22) (dr := 20)
    (a := inner) (n := dep) (N := lim.space) (by omega) (by omega) (by omega) (by omega) (by omega)
    (hW dep hdep) hsw (by omega) hpowI (by rw [p2 22 (by omega) (by omega)]; exact a22)
    (by rw [p2 20 (by omega) (by omega)]; exact a20)) ?_ (by omega)
  rintro σ2 r2 ⟨q1, q2, q3, q4⟩
  have e23 : σ2.loc 23 = R := by rw [q2 23 (by omega) (by omega), p1, hR]
  have e24 : σ2.loc 24 = Ii := by rw [q1, hI]
  have hloc : ∀ x, x ≠ 18 → x ≠ 19 → x ≠ 20 → x ≠ 21 → x ≠ 22 → x ≠ 25 → x ≠ 26 → x ≠ 44 →
      x ≠ 23 → x ≠ 24 → x ≠ 46 → σ2.loc x = σ.loc x := fun x h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 => by
    rw [q2 x h10 h11, p2 x h9 h11, g x h1 h2 h3 h4 h5 h6 h7 h8]
  have hmem2 : σ2.mem = σ0.mem := by rw [q3, p3]
  have f19 : σ2.loc 19 = rb := by rw [q2 19 (by omega) (by omega), p2 19 (by omega) (by omega)]; exact a19
  have f25 : σ2.loc 25 = wptr := by rw [q2 25 (by omega) (by omega), p2 25 (by omega) (by omega)]; exact a25
  have f26 : σ2.loc 26 = nr := by rw [q2 26 (by omega) (by omega), p2 26 (by omega) (by omega)]; exact a26
  have f18 : σ2.loc 18 = s := by rw [q2 18 (by omega) (by omega), p2 18 (by omega) (by omega)]; exact a18
  have f14 : σ2.loc 14 = pp := by rw [hloc 14 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h14
  have f12 : σ2.loc 12 = tb := by rw [hloc 12 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h12
  have f7 : σ2.loc 7 = w := by rw [hloc 7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h7
  have f10 : σ2.loc 10 = rOff := by rw [hloc 10 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h10
  have f11 : σ2.loc 11 = aOff := by rw [hloc 11 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h11
  have hmem2o := hmem2
  have hLr2o : r2 = insert ((fr+jj : ℕ) : ℤ) L := by rw [q4, p4, aL]
  have hrR : rb < nr → ((rb*R : ℕ) : ℤ) ≤ lim.word := fun h => by
    refine le_trans ?_ hnrR
    exact_mod_cast (Nat.le_trans (Nat.mul_le_mul_right R h.le) (Nat.le_add_right _ _))
  refine IEnds.seq 40 (IEnds.hiteLt (T := 40) (Q := fun σ' L' => σ'.loc 27 = (rbR : ℤ) ∧
    (∀ x, x ≠ 27 → σ'.loc x = σ2.loc x) ∧ σ'.mem = σ2.mem ∧ L' = r2) (ESR.var f19) (ESR.var f26)
    (fun hc => ?_) (fun hc => ?_) (by simp [Expr.cost])) ?_ (by omega)
  · have hc' : rb < nr := by exact_mod_cast hc
    refine IEnds.hset_last (z := ((rbR : ℕ) : ℤ)) (by rw [hrbR1 hc']; exact ESR.mulN (ESR.var f19) (ESR.var e23) (hrR hc'))
      (by simp [Expr.cost]) ?_
    exact ⟨by simp, fun x hx => by simp [Function.update_apply, hx], rfl, rfl⟩
  · have hc' : ¬ rb < nr := fun h => hc (by exact_mod_cast h)
    refine IEnds.hset_last (z := ((rbR : ℕ) : ℤ)) (by rw [hrbR2 hc']; exact ESR.var f26)
      (by simp [Expr.cost]) ?_
    exact ⟨by simp, fun x hx => by simp [Function.update_apply, hx], rfl, rfl⟩
  rintro σ2b r2b ⟨c1, c2, c3, c4⟩
  have e23 : σ2b.loc 23 = R := by rw [c2 23 (by omega)]; exact e23
  have e24 : σ2b.loc 24 = Ii := by rw [c2 24 (by omega)]; exact e24
  have f7 : σ2b.loc 7 = w := by rw [c2 7 (by omega)]; exact f7
  have f10 : σ2b.loc 10 = rOff := by rw [c2 10 (by omega)]; exact f10
  have f11 : σ2b.loc 11 = aOff := by rw [c2 11 (by omega)]; exact f11
  have f12 : σ2b.loc 12 = tb := by rw [c2 12 (by omega)]; exact f12
  have f14 : σ2b.loc 14 = pp := by rw [c2 14 (by omega)]; exact f14
  have f18 : σ2b.loc 18 = s := by rw [c2 18 (by omega)]; exact f18
  have f25 : σ2b.loc 25 = wptr := by rw [c2 25 (by omega)]; exact f25
  have f26 : σ2b.loc 26 = nr := by rw [c2 26 (by omega)]; exact f26
  have hmem2 : σ2b.mem = σ0.mem := c3.trans hmem2o
  have hLr2 : r2b = insert ((fr+jj : ℕ) : ℤ) L := c4.trans hLr2o
  refine IEnds.hset (z := ((R*Ii : ℕ) : ℤ)) (ESR.mulN (ESR.var e23) (ESR.var e24) (hW _ (by omega)))
    (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.seq (20*(R*Ii)+20) (h2q3cea_fill_iends (base := pp) (n := R*Ii) hsw hsp
    (by simp [Function.update_apply, f14]) (by simp) (by omega)) ?_ (by omega)
  rintro σ3 r3 ⟨b1, b2, b3, b4⟩
  have l3 : ∀ x, x ≠ 30 → x ≠ 45 → σ3.loc x = σ2b.loc x := fun x h1 h2 => by
    rw [b1 x h1]; simp [Function.update_apply, h2]
  have hold : ∀ a, a < pp → a ≠ fr+jj → σ3.mem a = σ.mem a := fun a h1 h2 => by
    rw [b2 a, if_neg (by omega), hmem2, hmem0 a h1 h2]
  have hLr3 : L ⊆ r3 := by rw [hLr2] at b4; exact (Set.subset_insert _ _).trans b4
  have hfjr : ((fr+jj : ℕ) : ℤ) ∈ r3 := b4 (by rw [hLr2]; exact Set.mem_insert _ _)
  have hrbu : ((rbR+R : ℕ) : ℤ) ≤ lim.word := by
    refine le_trans ?_ hnrR
    have : rbR ≤ nr*R := by
      by_cases hb : rb < nr
      · rw [hrbR1 hb]; exact Nat.mul_le_mul_right R hb.le
      · rw [hrbR2 hb]; exact Nat.le_mul_of_pos_right _ hR1
    exact_mod_cast (by omega : rbR+R ≤ nr*R+R)
  refine IEnds.seq (R*(120*w+40*KL+320)+20) (h2q3cea_rows_iends (σ := σ3) (L := r3) (fr := fr)
    (wptr := wptr) (rbR := rbR) (rOff := rOff) (aOff := aOff) (w := w) (tb := tb) (s := s) (pp := pp)
    (Ii := Ii) (nr := nr) (KL := KL) (R := R) (Sset := Sset) hsw hsp
    (by rw [l3 7 (by omega) (by omega)]; exact f7)
    (by rw [l3 10 (by omega) (by omega)]; exact f10)
    (by rw [l3 11 (by omega) (by omega)]; exact f11)
    (by rw [l3 12 (by omega) (by omega)]; exact f12)
    (by rw [l3 14 (by omega) (by omega)]; exact f14)
    (by rw [l3 18 (by omega) (by omega)]; exact f18)
    (by rw [l3 23 (by omega) (by omega)]; exact e23)
    (by rw [l3 24 (by omega) (by omega)]; exact e24)
    (by rw [l3 25 (by omega) (by omega)]; exact f25)
    (by rw [l3 26 (by omega) (by omega)]; exact f26)
    (by rw [l3 27 (by omega) (by omega)]; exact c1)
    (fun i hi => by rw [hold _ (by omega) (by omega)]; exact hpw i hi)
    (fun i hi => hLr3 (hpl i hi)) (by omega) (by omega) hs1 hword hfr hRI hw1 hnr hrbu
    (fun u hu hc mem' L' h h' => hD u hu hc mem' L' (fun a ha => (h a ha).trans (hold a (by omega) (by omega)))
      (hLr3.trans h'))) ?_ (by omega)
  rintro σ4 r4 ⟨w1, w2, w3, w4⟩
  have f45 : σ4.loc 45 = ((R*Ii : ℕ) : ℤ) := by
    rw [w1 45 (by omega), b1 45 (by omega)]; simp
  have g14 : σ4.loc 14 = pp := by
    rw [w1 14 (by omega), l3 14 (by omega) (by omega)]; exact f14
  refine IEnds.hset_last (ESR.addN (ESR.var g14) (ESR.var f45) (hW _ (by omega))) (by simp [Expr.cost]; omega) ?_
  refine ⟨by simp, fun x h1 h2 => ?_, fun a => ?_, fun c hc => ?_, ?_, ?_⟩
  · simp only [Function.update_apply]
    rw [if_neg h2, w1 x (by omega), l3 x (by omega) (by omega), c2 x (by omega),
      hloc x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)]
  · rw [w2 a, b2 a, hmem2, am a]
  · exact w4 (b3 c hc)
  · exact w4 hfjr
  · exact hLr3.trans w4

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrEmitApanLoop` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`, EA (`A` panels): the loop over the jobs
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The start of panel `j`: after the tables, `sz i` cells per earlier panel. -/
def h2ceaPp (b : ℕ) (sz : ℕ → ℕ) (j : ℕ) : ℕ := b+∑ i ∈ Finset.range j, sz i

section

variable {lim : Limits} {P : Program}  {d : ℕ}

/-- The facts job `j` reads (below `fr`), in terms of its scalars. -/
def H2cJobOK (mem : ℕ → ℤ) (L : Set ℤ) (lim : Limits) (fr jp spc rowT w rOff aOff : ℕ) (j s rb dep rows inner
    wptr nr : ℕ) (Sset : ℕ → Set ℕ) : Prop :=
  mem (jp+3*j) = s ∧ mem (jp+3*j+1) = rb ∧ mem (spc+20*j+13) = dep ∧ mem (spc+20*j+14) = rows ∧
  mem (spc+20*j+15) = inner ∧ mem (rowT+4*s) = wptr ∧ mem (rowT+4*s+1) = nr ∧
  ((jp+3*j : ℕ) : ℤ) ∈ L ∧ ((jp+3*j+1 : ℕ) : ℤ) ∈ L ∧ ((spc+20*j+13 : ℕ) : ℤ) ∈ L ∧
  ((spc+20*j+14 : ℕ) : ℤ) ∈ L ∧ ((spc+20*j+15 : ℕ) : ℤ) ∈ L ∧ ((rowT+4*s : ℕ) : ℤ) ∈ L ∧
  ((rowT+4*s+1 : ℕ) : ℤ) ∈ L ∧ jp+3*j+1 < fr ∧ spc+20*j+15 < fr ∧ rowT+4*s+1 < fr ∧
  s+1 ≤ lim.space ∧ 1 ≤ rows^dep ∧ 1 ≤ inner^dep ∧ dep ≤ lim.space ∧ nr ≤ lim.space ∧
  nr*rows^dep+rows^dep ≤ lim.space ∧ (∀ u q, q ∈ Sset u → q < inner^dep) ∧
  ∀ u < rows^dep, rb*rows^dep+u < nr → ∀ (mem' : ℕ → ℤ) (L' : Set ℤ),
    (∀ a < fr, mem' a = mem a) → L ⊆ L' →
      ∃ D : H2cRealData mem' L' lim fr wptr (rb*rows^dep) u rOff aOff w s (inner^dep),
      D.kl ≤ inner^dep ∧ ∀ q, q ∈ Sset u ↔ ∃ i < D.kl, D.kv i = q

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
open Classical in
/-- The loop over the jobs. `sz j = R j·Ii j`; panel `j` starts at `h2ceaPp (tb+w) sz j`. -/
theorem h2q3cea_jobs_iends {σ : State} {L : Set ℤ}
    {fr jp spc rowT w rOff aOff tb total : ℕ} {sv rbv depv rowsv innerv wptrv nrv : ℕ → ℕ}
    {Sset : ℕ → ℕ → Set ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hsp : 130 ≤ lim.space)
    (h2 : σ.loc 2 = fr) (h4 : σ.loc 4 = jp) (h5 : σ.loc 5 = spc) (h6 : σ.loc 6 = total)
    (h7 : σ.loc 7 = w) (h9 : σ.loc 9 = rowT) (h10 : σ.loc 10 = rOff) (h11 : σ.loc 11 = aOff)
    (h12 : σ.loc 12 = tb) (h14 : σ.loc 14 = ((tb+w : ℕ) : ℤ))
    (hpw : ∀ i < w, σ.mem (tb+i) = ((2^i : ℕ) : ℤ)) (hpl : ∀ i < w, ((tb+i : ℕ) : ℤ) ∈ L)
    (htot : fr+total ≤ tb) (hword : ((2^(w+1) : ℕ) : ℤ) ≤ lim.word) (hw1 : 1 ≤ w)
    (hok : ∀ j < total, H2cJobOK σ.mem L lim fr jp spc rowT w rOff aOff j (sv j) (rbv j) (depv j)
      (rowsv j) (innerv j) (wptrv j) (nrv j) (Sset j))
    (hRI : tb+w+∑ i ∈ Finset.range total, (rowsv i^depv i)*(innerv i^depv i) ≤ lim.space) :
    IEnds lim P d (Stmt.for 17 (v 6) h2q3ceaJob) σ L
      (∑ j ∈ Finset.range total, (30*depv j+20*((rowsv j^depv j)*(innerv j^depv j))+
        (rowsv j^depv j)*(120*w+40*(innerv j^depv j)+320)+620)+20) fun σ' L' =>
      σ'.loc 14 = ((h2ceaPp (tb+w) (fun i => (rowsv i^depv i)*(innerv i^depv i)) total : ℕ) : ℤ) ∧
      (∀ x, x < 17 → x ≠ 14 → σ'.loc x = σ.loc x) ∧
      (∀ a < fr, σ'.mem a = σ.mem a) ∧ (∀ i < w, σ'.mem (tb+i) = σ.mem (tb+i)) ∧
      (∀ j < total, σ'.mem (fr+j) =
        ((h2ceaPp (tb+w) (fun i => (rowsv i^depv i)*(innerv i^depv i)) j : ℕ) : ℤ)) ∧
      (∀ j < total, ∀ u < rowsv j^depv j, ∀ c < innerv j^depv j,
        σ'.mem (h2ceaPp (tb+w) (fun i => (rowsv i^depv i)*(innerv i^depv i)) j+u*(innerv j^depv j)+c) =
          if rbv j*(rowsv j^depv j)+u < nrv j ∧ c ∈ Sset j u then 1 else 0) ∧
      (∀ j < total, ∀ c < (rowsv j^depv j)*(innerv j^depv j),
        ((h2ceaPp (tb+w) (fun i => (rowsv i^depv i)*(innerv i^depv i)) j+c : ℕ) : ℤ) ∈ L') ∧
      (∀ j < total, ((fr+j : ℕ) : ℤ) ∈ L') ∧ L ⊆ L' := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  set sz : ℕ → ℕ := fun i => (rowsv i^depv i)*(innerv i^depv i) with hsz
  have hpp1 : ∀ j, h2ceaPp (tb+w) sz (j+1) = h2ceaPp (tb+w) sz j + sz j := fun j => by
    unfold h2ceaPp; rw [Finset.sum_range_succ]; ring
  have hppm : ∀ j k, j ≤ k → h2ceaPp (tb+w) sz j ≤ h2ceaPp (tb+w) sz k := fun j k h => by
    unfold h2ceaPp
    have := Finset.sum_le_sum_of_subset (f := sz) (Finset.range_mono h)
    omega
  have hppT : h2ceaPp (tb+w) sz total ≤ lim.space := by unfold h2ceaPp; exact hRI
  have hpp0 : h2ceaPp (tb+w) sz 0 = tb+w := by simp [h2ceaPp]
  have hsplit : ∀ u u' c q I : ℕ, c < I → q < I → u*I+c = u'*I+q → u = u' ∧ c = q := by
    intro u u' c q I hc hq h
    have h1 : (u*I+c)/I = u := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hc]; simp
    have h2 : (u'*I+q)/I = u' := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hq]; simp
    rw [h] at h1
    have : u = u' := by rw [← h1, h2]
    subst this
    exact ⟨rfl, by omega⟩
  refine IEnds.mono (T := ∑ j ∈ Finset.range total, ((v 6).cost+(30*depv j+20*(sz j)+
      (rowsv j^depv j)*(120*w+40*(innerv j^depv j)+320)+600)+7)+(v 6).cost+5)
    (IEnds.forVar (i := 17) (hi := v 6) (body := h2q3ceaJob)
    (I := fun j σ1 r1 => σ1.loc 14 = ((h2ceaPp (tb+w) sz j : ℕ) : ℤ) ∧
      (∀ x, x < 17 → x ≠ 14 → σ1.loc x = σ.loc x) ∧ (∀ a < fr, σ1.mem a = σ.mem a) ∧
      (∀ i < w, σ1.mem (tb+i) = σ.mem (tb+i)) ∧
      (∀ j' < j, σ1.mem (fr+j') = ((h2ceaPp (tb+w) sz j' : ℕ) : ℤ)) ∧
      (∀ j' < j, ∀ u < rowsv j'^depv j', ∀ c < innerv j'^depv j',
        σ1.mem (h2ceaPp (tb+w) sz j'+u*(innerv j'^depv j')+c) =
          if rbv j'*(rowsv j'^depv j')+u < nrv j' ∧ c ∈ Sset j' u then 1 else 0) ∧
      (∀ j' < j, ∀ c < sz j', ((h2ceaPp (tb+w) sz j'+c : ℕ) : ℤ) ∈ r1) ∧
      (∀ j' < j, ((fr+j' : ℕ) : ℤ) ∈ r1) ∧ L ⊆ r1)
    total (fun j => 30*depv j+20*(sz j)+(rowsv j^depv j)*(120*w+40*(innerv j^depv j)+320)+600)
    ?_ ?_ ?_ ?_ (hW total (by omega)) le_rfl)
    (by
      have : ∑ j ∈ Finset.range total, ((v 6).cost+(30*depv j+20*(sz j)+
          (rowsv j^depv j)*(120*w+40*(innerv j^depv j)+320)+600)+7) ≤
          ∑ j ∈ Finset.range total, (30*depv j+20*(sz j)+
          (rowsv j^depv j)*(120*w+40*(innerv j^depv j)+320)+620) :=
        Finset.sum_le_sum fun j _ => by simp [Expr.cost]; omega
      have key : ∀ j, sz j = rowsv j^depv j*innerv j^depv j := fun _ => rfl
      simp only [Expr.cost, key] at this ⊢
      omega) (fun _ _ h => h)
  · -- start
    refine ⟨by simp [Function.update_apply, hpp0, h14], fun x hx hx14 => by simp [Function.update_apply, show x ≠ 17 by omega],
      fun a ha => rfl, fun i hi => rfl, fun j hj => by omega, fun j hj => by omega, fun j hj => by omega,
      fun j hj => by omega, subset_rfl⟩
  · -- round
    rintro j σ1 r1 hj hj17 ⟨i14, iloc, iM1, iM2, iM3, iM4, iL1, iL2, iL3⟩
    obtain ⟨m1, m2, m3, m4, m5, m6, m7, l1, l2, l3, l4, l5, l6, l7, b1, b2, b3, hs1, hR1, hI1, hdep, hnr,
      hrbu, hS, hD⟩ := hok j hj
    have hRIj : h2ceaPp (tb+w) sz j+sz j ≤ lim.space := by
      have := hppm (j+1) total (by omega); rw [hpp1] at this; omega
    have hpjt : tb+w ≤ h2ceaPp (tb+w) sz j := by unfold h2ceaPp; omega
    have hfs : fr ≤ lim.space := by omega
    obtain ⟨rbR, hrb1, hrb2, hiff⟩ : ∃ rbR, (rbv j < nrv j → rbR = rbv j*(rowsv j^depv j)) ∧
        (¬ rbv j < nrv j → rbR = nrv j) ∧ ∀ u, rbR+u < nrv j ↔ rbv j*(rowsv j^depv j)+u < nrv j := by
      by_cases hb : rbv j < nrv j
      · exact ⟨_, fun _ => rfl, fun h => absurd hb h, fun u => Iff.rfl⟩
      · refine ⟨nrv j, fun h => absurd h hb, fun _ => rfl, fun u => ?_⟩
        have : nrv j ≤ rbv j*(rowsv j^depv j) := by
          have := Nat.mul_le_mul_right (rowsv j^depv j) (not_lt.1 hb)
          exact le_trans (Nat.le_mul_of_pos_right _ hR1) this
        constructor <;> intro h <;> omega
    have hnrR : ((nrv j*(rowsv j^depv j)+rowsv j^depv j : ℕ) : ℤ) ≤ lim.word :=
      le_trans (by exact_mod_cast hrbu) hsw
    refine IEnds.mono (h2q3cea_job_iends (σ := σ1) (L := r1) (fr := fr) (jp := jp) (spc := spc)
      (rowT := rowT) (w := w) (rOff := rOff) (aOff := aOff) (tb := tb) (pp := h2ceaPp (tb+w) sz j) (jj := j)
      (s := sv j) (rb := rbv j) (dep := depv j) (rows := rowsv j) (inner := innerv j) (wptr := wptrv j)
      (nr := nrv j) (R := rowsv j^depv j) (Ii := innerv j^depv j) (KL := innerv j^depv j)
      (Sset := Sset j) (rbR := rbR) hsw hsp
      (by rw [iloc 2 (by omega) (by omega)]; exact h2) (by rw [iloc 4 (by omega) (by omega)]; exact h4)
      (by rw [iloc 5 (by omega) (by omega)]; exact h5) (by rw [iloc 7 (by omega) (by omega)]; exact h7)
      (by rw [iloc 9 (by omega) (by omega)]; exact h9) (by rw [iloc 10 (by omega) (by omega)]; exact h10)
      (by rw [iloc 11 (by omega) (by omega)]; exact h11) (by rw [iloc 12 (by omega) (by omega)]; exact h12)
      i14 hj17
      (by rw [iM1 _ (by omega)]; exact m1) (by rw [iM1 _ (by omega)]; exact m2)
      (by rw [iM1 _ (by omega)]; exact m3) (by rw [iM1 _ (by omega)]; exact m4)
      (by rw [iM1 _ (by omega)]; exact m5) (by rw [iM1 _ (by omega)]; exact m6)
      (by rw [iM1 _ (by omega)]; exact m7)
      (iL3 l1) (iL3 l2) (iL3 l3) (iL3 l4) (iL3 l5) (iL3 l6) (iL3 l7)
      (by omega) (by omega) (by omega) (by omega) hpjt (by omega)
      (fun i hi => by rw [iM2 i hi]; exact hpw i hi) (fun i hi => iL3 (hpl i hi)) hs1 hword hw1
      rfl rfl hR1 hI1 hdep hRIj hnr hrb1 hrb2 hnrR hS
      (fun u hu hc mem' L' h h' => by
        have hb : rbv j < nrv j := by
          by_contra hb; rw [hrb2 hb] at hc; omega
        obtain rfl := hrb1 hb
        exact hD u hu hc mem' L' (fun a ha => (h a ha).trans (iM1 a ha)) (iL3.trans h'))) le_rfl ?_
    rintro σ' r' ⟨o14, oloc, omem, olc, olt, oL⟩
    simp only [hiff] at omem
    have hAfr : ∀ a, a < h2ceaPp (tb+w) sz j → a ≠ fr+j → σ'.mem a = σ1.mem a := fun a h1 h2 => by
      rw [omem a, if_neg, if_neg (by omega), if_neg h2]
      rintro ⟨u, -, -, q, -, rfl⟩; omega
    have hlt : ∀ j' u c, u < rowsv j'^depv j' → c < innerv j'^depv j' →
        u*(innerv j'^depv j')+c < sz j' := fun j' u c hu hc => by
      have : (u+1)*(innerv j'^depv j') ≤ (rowsv j'^depv j')*(innerv j'^depv j') :=
        Nat.mul_le_mul_right _ hu
      have e : (u+1)*(innerv j'^depv j') = u*(innerv j'^depv j')+innerv j'^depv j' := by ring
      show _ < (rowsv j'^depv j')*(innerv j'^depv j')
      omega
    refine ⟨(oloc 17 (by omega) (by omega)).trans hj17, ?_, fun x hx hx14 => ?_, fun a ha => ?_,
      fun i hi => ?_, fun j' hj' => ?_, fun j' hj' u hu c hc => ?_, fun j' hj' c hc => ?_,
      fun j' hj' => ?_, iL3.trans oL⟩
    · simp only [Function.update_apply]
      rw [if_neg (by omega), o14, hpp1]
    · simp only [Function.update_apply]
      rw [if_neg (by omega), oloc x (by omega) hx14, iloc x hx hx14]
    · simp only []
      rw [hAfr a (by omega) (by omega), iM1 a ha]
    · simp only []
      rw [hAfr (tb+i) (by omega) (by omega), iM2 i hi]
    · simp only []
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with h | rfl
      · rw [hAfr (fr+j') (by omega) (by omega), iM3 j' h]
      · rw [omem, if_neg, if_neg (by omega), if_pos rfl]
        rintro ⟨u, -, -, q, -, h⟩; omega
    · simp only []
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with h | rfl
      · have h1 := hppm (j'+1) j h
        rw [hpp1] at h1
        have h2 := hlt j' u c hu hc
        have h3 := hpp1 j'
        have h0 := hppm 0 j' (by omega)
        rw [hpp0] at h0
        rw [hAfr _ (by omega) (by omega), iM4 j' h u hu c hc]
      · have h2 : u*(innerv j'^depv j')+c < (rowsv j'^depv j')*(innerv j'^depv j') := hlt j' u c hu hc
        by_cases hh : rbv j'*(rowsv j'^depv j')+u < nrv j' ∧ c ∈ Sset j' u
        · rw [omem, if_pos ⟨u, hu, hh.1, c, hh.2, rfl⟩, if_pos hh]
        · rw [omem, if_neg, if_pos ⟨by omega, by omega⟩,
            if_neg hh]
          rintro ⟨u', hu', hc', q, hq, heq⟩
          obtain ⟨rfl, rfl⟩ := hsplit u' u q c _ (hS u' q hq) hc (by omega)
          exact hh ⟨hc', hq⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with h | rfl
      · exact oL (iL1 j' h c hc)
      · exact olc c hc
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with h | rfl
      · exact oL (iL2 j' h)
      · exact olt
  · rintro σ1 r1 h17 ⟨i14, iloc, iM1, iM2, iM3, iM4, iL1, iL2, iL3⟩
    exact ⟨i14, iloc, iM1, iM2, iM3, iM4, iL1, iL2, iL3⟩
  · rintro j σ1 r1 hj h17 ⟨i14, iloc, iM1, iM2, iM3, iM4, iL1, iL2, iL3⟩
    refine ⟨trivial, ?_, trivial⟩
    simp [Expr.val, iloc 6 (by omega) (by omega), h6]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrEmitApanRun` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`, EA (`A` panels): the whole run
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- Job facts survive a change of memory above `fr` and a larger live set. -/
theorem H2cJobOK.rebase {mem mem' : ℕ → ℤ} {L L' : Set ℤ} {lim : Limits}
    {fr jp spc rowT w rOff aOff j s rb dep rows inner wptr nr : ℕ} {Sset : ℕ → Set ℕ}
    (h : H2cJobOK mem L lim fr jp spc rowT w rOff aOff j s rb dep rows inner wptr nr Sset)
    (hm : ∀ a < fr, mem' a = mem a) (hL : L ⊆ L') :
    H2cJobOK mem' L' lim fr jp spc rowT w rOff aOff j s rb dep rows inner wptr nr Sset := by
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, l1, l2, l3, l4, l5, l6, l7, b1, b2, b3, hs1, hR1, hI1, hdep, hnr,
    hrbu, hS, hD⟩ := h
  refine ⟨by rw [hm _ (by omega)]; exact m1, by rw [hm _ (by omega)]; exact m2,
    by rw [hm _ (by omega)]; exact m3, by rw [hm _ (by omega)]; exact m4,
    by rw [hm _ (by omega)]; exact m5, by rw [hm _ (by omega)]; exact m6,
    by rw [hm _ (by omega)]; exact m7, hL l1, hL l2, hL l3, hL l4, hL l5, hL l6, hL l7,
    b1, b2, b3, hs1, hR1, hI1, hdep, hnr, hrbu, hS, fun u hu hb mem'' L'' h1 h2 => ?_⟩
  exact hD u hu hb mem'' L'' (fun a ha => (h1 a ha).trans (hm a ha)) (hL.trans h2)

theorem h2cea_pp_le (b : ℕ) (sz : ℕ → ℕ) {j k : ℕ} (h : j+1 ≤ k) :
    h2ceaPp b sz j + sz j ≤ h2ceaPp b sz k := by
  unfold h2ceaPp
  have := Finset.sum_le_sum_of_subset (f := sz) (Finset.range_mono h)
  rw [Finset.sum_range_succ] at this
  omega

open Classical in
/-- The postcondition of the `A` panels program on raw words. -/
def H2ceaOut (mem : ℕ → ℤ) (L : Set ℤ) (fr tot r w : ℕ) (rbv depv rowsv innerv nrv : ℕ → ℕ)
    (Sset : ℕ → ℕ → Set ℕ) (σ' : State) (L' : Set ℤ) : Prop :=
  σ'.loc 0 = ((h2ceaPp (fr+tot+w) (fun i => (rowsv i^depv i)*(innerv i^depv i)) tot : ℕ) : ℤ) ∧
  (∀ j < tot, σ'.mem (fr+j) =
    ((h2ceaPp (fr+tot+w) (fun i => (rowsv i^depv i)*(innerv i^depv i)) j : ℕ) : ℤ)) ∧
  (∀ j < tot, ∀ u < rowsv j^depv j, ∀ c < innerv j^depv j,
    σ'.mem (h2ceaPp (fr+tot+w) (fun i => (rowsv i^depv i)*(innerv i^depv i)) j+u*(innerv j^depv j)+c) =
      if rbv j*(rowsv j^depv j)+u < nrv j ∧ c ∈ Sset j u then 1 else 0) ∧
  σ'.mem (h2ceaPp (fr+tot+w) (fun i => (rowsv i^depv i)*(innerv i^depv i)) tot) =
    ((h2ceaPp (fr+tot+w) (fun i => (rowsv i^depv i)*(innerv i^depv i)) tot+3 : ℕ) : ℤ) ∧
  σ'.mem (h2ceaPp (fr+tot+w) (fun i => (rowsv i^depv i)*(innerv i^depv i)) tot+1) = (r : ℤ) ∧
  σ'.mem (h2ceaPp (fr+tot+w) (fun i => (rowsv i^depv i)*(innerv i^depv i)) tot+2) = (fr : ℤ) ∧
  (∀ a < fr, σ'.mem a = mem a) ∧
  (∀ j < tot, ((fr+j : ℕ) : ℤ) ∈ L') ∧
  (∀ j < tot, ∀ c < (rowsv j^depv j)*(innerv j^depv j),
    ((h2ceaPp (fr+tot+w) (fun i => (rowsv i^depv i)*(innerv i^depv i)) j+c : ℕ) : ℤ) ∈ L') ∧
  (∀ c < 3, ((h2ceaPp (fr+tot+w) (fun i => (rowsv i^depv i)*(innerv i^depv i)) tot+c : ℕ) : ℤ) ∈ L') ∧
  L ⊆ L'

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem h2q3cea_run_iends {σ : State} {L : Set ℤ}
    {r fr rr jp spc total w ro rowT rOff aOff : ℕ} {sv rbv depv rowsv innerv wptrv nrv : ℕ → ℕ}
    {Sset : ℕ → ℕ → Set ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hsp : 130 ≤ lim.space)
    (h1 : σ.loc 1 = r) (h2 : σ.loc 2 = fr)
    (m1 : σ.mem (r+1) = rr) (m2 : σ.mem (r+2) = jp) (m3 : σ.mem (r+5) = spc)
    (m4 : σ.mem (r+7) = total) (m5 : σ.mem (r+6) = w) (m6 : σ.mem (rr+1) = ro)
    (m7 : σ.mem (rr+2) = rowT) (m8 : σ.mem (ro+4) = rOff) (m9 : σ.mem (ro+5) = aOff)
    (l1 : ((r+1 : ℕ) : ℤ) ∈ L) (l2 : ((r+2 : ℕ) : ℤ) ∈ L) (l3 : ((r+5 : ℕ) : ℤ) ∈ L)
    (l4 : ((r+7 : ℕ) : ℤ) ∈ L) (l5 : ((r+6 : ℕ) : ℤ) ∈ L) (l6 : ((rr+1 : ℕ) : ℤ) ∈ L)
    (l7 : ((rr+2 : ℕ) : ℤ) ∈ L) (l8 : ((ro+4 : ℕ) : ℤ) ∈ L) (l9 : ((ro+5 : ℕ) : ℤ) ∈ L)
    (r1 : r+7 < lim.space) (r2 : rr+2 < lim.space) (r3 : ro+5 < lim.space)
    (hword : ((2^(w+1) : ℕ) : ℤ) ≤ lim.word) (hw1 : 1 ≤ w)
    (hok : ∀ j < total, H2cJobOK σ.mem L lim fr jp spc rowT w rOff aOff j (sv j) (rbv j) (depv j)
      (rowsv j) (innerv j) (wptrv j) (nrv j) (Sset j))
    (hRI : fr+total+w+∑ i ∈ Finset.range total, (rowsv i^depv i)*(innerv i^depv i) ≤ lim.space)
    (hst : h2ceaPp (fr+total+w) (fun i => (rowsv i^depv i)*(innerv i^depv i)) total+3 < lim.space) :
    IEnds lim P d h2q3ceaProg σ L
      (∑ j ∈ Finset.range total, (30*depv j+20*((rowsv j^depv j)*(innerv j^depv j))+
        (rowsv j^depv j)*(120*w+40*(innerv j^depv j)+320)+620)+40*w+400)
      (H2ceaOut σ.mem L fr total r w rbv depv rowsv innerv nrv Sset) := by
  have hpp : h2ceaPp (fr+total+w) (fun i => (rowsv i^depv i)*(innerv i^depv i)) total =
      fr+total+w+∑ i ∈ Finset.range total, (rowsv i^depv i)*(innerv i^depv i) := rfl
  have hfw : fr+total+w ≤ lim.space := by omega
  unfold h2q3ceaProg
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  refine IEnds.seq 200 (h2q3cea_pre_iends hsw hsp h1 h2 m1 m2 m3 m4 m5 m6 m7 m8 m9
    l1 l2 l3 l4 l5 l6 l7 l8 l9 r1 r2 r3 (by omega)) ?_ (by omega)
  rintro σ1 L1 ⟨e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e14, e15, ex, em, eL⟩
  subst eL
  refine IEnds.seq (40*w+30) (h2q3cea_powtab_iends (σ := σ1) (L := L1) (tb := fr+total) (w := w)
    hsw hsp e7 e12 e15 (by omega) hword) ?_ (by omega)
  rintro σ2 L2 ⟨q1, q2, q3, q4⟩
  have lc : ∀ x, x ≠ 15 → x ≠ 16 → σ2.loc x = σ1.loc x := q1
  have hmem : ∀ a < fr, σ2.mem a = σ.mem a := fun a ha => by rw [q2 a, if_neg (by omega), em]
  refine IEnds.seq (∑ j ∈ Finset.range total, (30*depv j+20*((rowsv j^depv j)*(innerv j^depv j))+
        (rowsv j^depv j)*(120*w+40*(innerv j^depv j)+320)+620)+20)
    (h2q3cea_jobs_iends (σ := σ2) (L := L2) (fr := fr) (jp := jp) (spc := spc) (rowT := rowT) (w := w)
      (rOff := rOff) (aOff := aOff) (tb := fr+total) (total := total) (sv := sv) (rbv := rbv)
      (depv := depv) (rowsv := rowsv) (innerv := innerv) (wptrv := wptrv) (nrv := nrv) (Sset := Sset)
      hsw hsp (by rw [lc 2 (by omega) (by omega), ex 2 (by omega)]; exact h2)
      (by rw [lc 4 (by omega) (by omega)]; exact e4) (by rw [lc 5 (by omega) (by omega)]; exact e5)
      (by rw [lc 6 (by omega) (by omega)]; exact e6) (by rw [lc 7 (by omega) (by omega)]; exact e7)
      (by rw [lc 9 (by omega) (by omega)]; exact e9) (by rw [lc 10 (by omega) (by omega)]; exact e10)
      (by rw [lc 11 (by omega) (by omega)]; exact e11) (by rw [lc 12 (by omega) (by omega)]; exact e12)
      (by rw [lc 14 (by omega) (by omega)]; exact e14)
      (fun i hi => by rw [q2, if_pos ⟨by omega, by omega⟩]; simp)
      (fun i hi => q3 i hi) (le_refl _) hword hw1
      (fun j hj => (hok j hj).rebase (fun a ha => (hmem a ha)) q4)
      hRI) ?_ (by omega)
  rintro σ3 L3 ⟨p14, ploc, pm, pw, ptab, pv, pl, pt, pL⟩
  have k1 : σ3.loc 1 = r := by
    rw [ploc 1 (by omega) (by omega), lc 1 (by omega) (by omega), ex 1 (by omega)]; exact h1
  have k2 : σ3.loc 2 = fr := by
    rw [ploc 2 (by omega) (by omega), lc 2 (by omega) (by omega), ex 2 (by omega)]; exact h2
  refine IEnds.mono (h2q3cea_rec_iends (σ := σ3) (L := L3) (r := r) (fr := fr)
    (pp := h2ceaPp (fr+total+w) (fun i => (rowsv i^depv i)*(innerv i^depv i)) total)
    hsw hsp k1 k2 p14 hst) (by omega) ?_
  rintro σ4 L4 ⟨t0, t1, t2⟩
  have hge : fr+total+w ≤ h2ceaPp (fr+total+w) (fun i => (rowsv i^depv i)*(innerv i^depv i)) total := by
    rw [hpp]; omega
  have hlt : ∀ j < total, h2ceaPp (fr+total+w) (fun i => (rowsv i^depv i)*(innerv i^depv i)) j +
      (rowsv j^depv j)*(innerv j^depv j) ≤
      h2ceaPp (fr+total+w) (fun i => (rowsv i^depv i)*(innerv i^depv i)) total := fun j hj => by
    exact h2cea_pp_le _ _ (show j+1 ≤ total from hj)
  have hpj : ∀ j, fr+total+w ≤ h2ceaPp (fr+total+w) (fun i => (rowsv i^depv i)*(innerv i^depv i)) j :=
    fun j => by unfold h2ceaPp; omega
  have hne : ∀ a, a < h2ceaPp (fr+total+w) (fun i => (rowsv i^depv i)*(innerv i^depv i)) total →
      σ4.mem a = σ3.mem a := fun a ha => by
    rw [t1 a, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  refine ⟨t0, fun j hj => ?_, fun j hj u hu c hc => ?_, by rw [t1, if_pos rfl], by rw [t1, if_neg (by omega), if_pos rfl],
    by rw [t1, if_neg (by omega), if_neg (by omega), if_pos rfl], fun a ha => ?_, fun j hj => ?_,
    fun j hj c hc => ?_, fun c hc => ?_, fun y hy => ?_⟩
  · rw [hne _ (by have := hlt j hj; omega)]
    exact ptab j hj
  · have h1' : u*(innerv j^depv j)+c < (rowsv j^depv j)*(innerv j^depv j) := by
      have : (u+1)*(innerv j^depv j) ≤ (rowsv j^depv j)*(innerv j^depv j) := Nat.mul_le_mul_right _ hu
      have e : (u+1)*(innerv j^depv j) = u*(innerv j^depv j)+innerv j^depv j := by ring
      omega
    rw [hne _ (by have := hlt j hj; omega)]
    exact pv j hj u hu c hc
  · rw [hne _ (by omega), pm a ha, hmem a ha]
  · rw [t2]; exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (pt j hj)))
  · rw [t2]; exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (pl j hj c hc)))
  · rw [t2]
    rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl
    · simp
    · simp
    · simp
  · rw [t2]; exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (pL (q4 hy))))

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `OracleLightHighSeededCappedDictionaryInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

set_option maxRecDepth 1800 in
set_option maxHeartbeats 4200000 in
open Classical in
theorem oracleLightHighSeededCappedDictionary_initialized {G : Type} {n : ℕ} {lim : Limits} {P : Program}
    {d t pSeed pFullPow pSweep seedFuel binLen pRun pLimit pNormal pOpposite pSlabNormal pSlabOpposite pNormalRow pOppositeRow pPlan pRow pRanked pRecord pMark pMap pClass pTest pPointer pLocate pLookup pStep pDecode pDigit pDiv pMod pQuot pMerge pLinkRow pChildren pChild
      pKey pCompact pPair pPack pLinks pRank levels offsets powers slot p2 p4 fr bits
      maskTape labelTape decoded mask digits keys arena fiberLimits rows outputLimits marks maps expanded ctx cut V : ℕ} {μ : ℕ → ℤ} {out : State} {ready : Set ℤ} {seedCode : Stmt}
    (sites : G → Finset (Fin n)) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin n) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (firstNormal : Bool) (pStage pPacked pLayer pGuard pJob pFiber pCoord : Bool → ℕ)
    (pTilePack pFill : ℕ) (seedArgs : List ℤ) (hSeedLen : seedArgs.length = 21)
    (hSeedCode : P[pSeed]? = some seedCode) (hFullPow : P[pFullPow]? = some powTableBody)
    (hSweepCode : P[pSweep]? = some (selectorHighPreparedDictionaryScheduleBody pLimit pRun))
    (hRun : P[pRun]? = some (selectorHighDictionaryScheduleBody (pStage firstNormal) (pStage (!firstNormal))))
    (hLimit : P[pLimit]? = some (selectorHighDictionaryOrientedLimitTablesBody pNormal pOpposite))
    (hNormal : P[pNormal]? = some (selectorHighDictionaryLimitTablesBody pSlabNormal))
    (hOpposite : P[pOpposite]? = some (selectorHighDictionaryLimitTablesBody pSlabOpposite))
    (hNormalSlab : P[pSlabNormal]? = some (selectorHighDictionaryLimitSlabBody pNormalRow))
    (hOppositeSlab : P[pSlabOpposite]? = some (selectorHighDictionaryLimitSlabBody pOppositeRow))
    (hNormalRow : P[pNormalRow]? = some (selectorHighDictionaryLimitRowWithRadicesBody 4 3))
    (hOppositeRow : P[pOppositeRow]? = some (selectorHighDictionaryLimitRowWithRadicesBody 3 4))
    (hStageCode : ∀ b, P[pStage b]? = some (selectorHighDictionaryPlannedLayerBody pPlan (pPacked b)))
    (hPackedCode : ∀ b, P[pPacked b]? = some (selectorHighDictionaryPackedLayerBody (pLayer b) pTilePack))
    (hLayerCode : ∀ b, P[pLayer b]? = some (walshDenseSweepBody (pGuard b)))
    (hGuardCode : ∀ b, P[pGuard b]? = some (selectorHighDictionaryGuardedJobBody (pJob b) pFill))
    (hJobCode : ∀ b, P[pJob b]? = some (selectorHighDictionaryLayerJobBody b (pFiber b)))
    (hFiberCode : ∀ b, P[pFiber b]? = some (if b then selectorHighNormalFiberBody (pCoord b)
      else selectorHighOppositeFiberBody (pCoord b)))
    (hCoordCode : ∀ b, P[pCoord b]? = some
      (if b then selectorHighNormalCoordinateBody else selectorHighOppositeCoordinateBody))
    (hTilePack : P[pTilePack]? = some selectorPackTileOperandBody)
    (hFill : P[pFill]? = some oracleOneFillBody)
    (hPlan : P[pPlan]? = some (selectorHighDictionaryPlanSweepBody pRow))
    (hRow : P[pRow]? = some (selectorHighDictionaryPlanRowBody pRanked pMark pMap))
    (hRanked : P[pRanked]? = some (selectorHighZetaRankedLinksBody pLocate pDecode pLinkRow))
    (hMark : P[pMark]? = some (selectorHighDictionaryMarkBody pClass))
    (hMap : P[pMap]? = some (selectorHighDictionaryGuardedPackBody pClass pPointer))
    (hClass : P[pClass]? = some (selectorHighOwnerScanBody pTest))
    (hTest : P[pTest]? = some selectorHighDictionaryDigitAcceptBody)
    (hPointer : P[pPointer]? = some selectorHighDictionaryPackPointerBody)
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
    (hLinkRow : P[pLinkRow]? = some (selectorHighDictionaryRecordAdapterBody pRecord))
    (hRecord : P[pRecord]? = some (selectorHighDictionaryRecordBody pChildren pLinks))
    (hChildren : P[pChildren]? = some (selectorHighZetaChildKeysBody pChild))
    (hChild : P[pChild]? = some (selectorHighZetaChildKeyBody pKey))
    (hKey : P[pKey]? = some (selectorHighZetaCompactKeyBody pCompact pPair))
    (hCompact : P[pCompact]? = some selectorHighZetaDigitCompactBody)
    (hPair : P[pPair]? = some (selectorHighZetaPackKeyBody pPack))
    (hPack : P[pPack]? = some selectorHighZetaPackDigitsBody)
    {pRankLookup : ℕ}
    (hLinks : P[pLinks]? = some (selectorHighZetaLinksBody pRankLookup))
    (hRankLookup : P[pRankLookup]? = some selectorHighZetaRankLookupBody)
    (hDepth : d+12 < lim.depth) (hSlot : slot < lim.space)
    (hPowers : powers+levels ≤ lim.space) (hLevels : (levels : ℤ) ≤ lim.word)
    (hBinary : 2^Fintype.card (Fin n)+1 < 2^levels)
    (hFit : ((2^Fintype.card (Fin n)+1+2^levels : ℕ) : ℤ) ≤ lim.word)
    (hPlaces2 : ∀ i < n, Emod.Pre lim (2^i) V fr)
    (hPlaces4 : ∀ i < n, Emod.Pre lim (4^i) V fr)
    (hRadix2 : Emod.Pre lim 2 V fr) (hRadix4 : Emod.Pre lim 4 V fr)
    (hPlace2Word : ∀ i < n, ((2^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPlace4Word : ∀ i < n, ((4^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hRadixWord : (4 : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hRegion : powers+bits ≤ fr)
    (hPlaces2Fit : p2+n ≤ fr) (hPlaces4Fit : p4+n ≤ fr)
    (hMaskTapeFit : maskTape+n ≤ fr) (hLabelTapeFit : labelTape+n ≤ fr) (hDecoded : decoded+n ≤ fr)
    (hMaskPowers : Apart maskTape n powers bits) (hLabelsPowers : Apart labelTape n powers bits)
    (hMaskPlaces2 : Apart maskTape n p2 n) (hMaskPlaces4 : Apart maskTape n p4 n)
    (hLabelsPlaces4 : Apart labelTape n p4 n) (hLabelsMask : Apart labelTape n maskTape n)
    (hDecodedMask : Apart decoded n maskTape n) (hDecodedLabels : Apart decoded n labelTape n)
    (hSlotPow : Outside powers bits slot) (hSlotP2 : Outside p2 n slot) (hSlotP4 : Outside p4 n slot)
    (hMask : mask+n ≤ lim.space) (hDigits : digits+n+1 ≤ lim.space)
    (hKeys : keys+8 ≤ lim.space) (hDst : rows+5*(∑ code, alignedMaskBlockSize sites cap code) ≤ fr)
    (hSmall : (8 : ℤ) ≤ lim.word) (hMaskCap : ((2^n : ℕ) : ℤ) ≤ lim.word)
    (hLabelCap : ((4^n : ℕ) : ℤ) ≤ lim.word)
    (hSep : Apart mask n digits (n+1)) (hMaskRaw : Apart mask n decoded n)
    (hDigitsRaw : Apart digits (n+1) decoded n) (hKeysRaw : Apart keys 8 decoded n)
    (hKeysMask : Apart keys 8 mask n) (hKeysDigits : Apart keys 8 digits (n+1))
    (hDstKeys : Apart rows (5*(∑ code, alignedMaskBlockSize sites cap code)) keys 8) (hDstRaw : Apart rows (5*(∑ code, alignedMaskBlockSize sites cap code)) decoded n)
    (hOff : offsets+(2^Fintype.card (Fin n)+1) ≤ fr)
    (hDstOff : Apart rows (5*(∑ code, alignedMaskBlockSize sites cap code)) offsets (2^Fintype.card (Fin n)))
    (hMaskOff : Apart mask n offsets (2^Fintype.card (Fin n)))
    (hDigitsOff : Apart digits (n+1) offsets (2^Fintype.card (Fin n)))
    (hKeysOff : Apart keys 8 offsets (2^Fintype.card (Fin n)))
    (hRawOff : Apart decoded n offsets (2^Fintype.card (Fin n)))
    (hMaskTapeOff : Apart maskTape n offsets (2^Fintype.card (Fin n)))
    (hLabelTapeOff : Apart labelTape n offsets (2^Fintype.card (Fin n)))
    (hSlotOff : Outside offsets (2^Fintype.card (Fin n)) slot)
    (hOffsets : ∀ code : Fin (2^Fintype.card (Fin n)+1),
      μ (offsets+code.val) = ((alignedBlockOffsets (alignedMaskBlockSize sites cap)).get code : ℤ))
    (hFiberLimits : fiberLimits+n*n ≤ fr) (hOutputLimits : outputLimits+n*n ≤ fr)
    (hCtx : ctx+2 ≤ fr) (hCut : cut ≤ n)
    (hLimitApart : Apart fiberLimits (n*n) outputLimits (n*n))
    (hContext : μ ctx = (rows : ℤ) ∧ μ (ctx+1) = (marks : ℤ)) :
    let count := ∑ c, alignedMaskBlockSize sites cap c
    let blocks := 2^Fintype.card (Fin n)
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let normal := fun i : Fin n => if i.val < cut then firstNormal else !firstNormal
    let radix := fun i => selectorHighDictionaryRawRadix (normal i)
    let planScratch := fun x =>
      fr ≤ x ∨ x = slot ∨ ¬ Outside maskTape n x ∨ ¬ Outside labelTape n x ∨ ¬ Outside decoded n x ∨
      ¬ Outside mask n x ∨ ¬ Outside digits (n+1) x ∨ ¬ Outside keys 8 x
    let scratch := fun x => planScratch x ∨ ¬ Outside rows (5*count) x ∨
      ¬ Outside marks count x ∨ ¬ Outside maps count x ∨ ¬ Outside expanded (5*count) x
    ∀ raw : (∀ i, Fin (radix i)) → ℤ, ∀ B : ℤ, 0 ≤ B → (∀ w, |raw w| ≤ B) →
    B*3^(n+1) ≤ lim.word →
    arena+count*(n+1) ≤ fr → marks+count ≤ fr → maps+count ≤ fr → expanded+5*count ≤ fr →
    Apart rows (5*count) marks count → Apart rows (5*count) maps count → Apart marks count maps count →
    Apart expanded (5*count) rows (5*count) → Apart expanded (5*count) marks count →
    Apart expanded (5*count) maps count → Apart expanded (5*count) ctx 2 →
    Apart expanded (5*count) arena (count*(n+1)) → Apart maps count arena (count*(n+1)) →
    (∀ x, planScratch x → Outside rows (5*count) x ∧ Outside marks count x ∧ Outside maps count x) →
    (∀ x, scratch x → Outside arena (count*(n+1)) x) →
    (∀ x, (¬ Outside powers bits x ∨ ¬ Outside powers levels x ∨ ¬ Outside p2 n x ∨
      ¬ Outside p4 n x ∨ ¬ Outside offsets (blocks+1) x ∨
      ¬ Outside fiberLimits (n*n) x ∨ ¬ Outside outputLimits (n*n) x ∨ ¬ Outside ctx 2 x) →
      Outside arena (count*(n+1)) x ∧ ¬ scratch x) →
    (∀ x, (¬ Outside powers bits x ∨ ¬ Outside powers levels x ∨ ¬ Outside p2 n x ∨
      ¬ Outside p4 n x ∨ ¬ Outside offsets (blocks+1) x ∨
      ¬ Outside ctx 2 x ∨ ¬ Outside arena count x) →
      Outside fiberLimits (n*n) x ∧ Outside outputLimits (n*n) x) →
    4^n ≤ V → 2*n+1 ≤ bits →
    let args := selectorHighDictionaryScheduleArgs n count levels blocks offsets powers slot p2 p4 fr bits
      maskTape labelTape decoded mask digits keys arena fiberLimits rows outputLimits marks maps expanded ctx cut
      ++ [(firstNormal.toNat : ℤ)]
    levels ≤ binLen → bits ≤ binLen →
    Apart p2 n p4 n → Apart arena count p2 n → Apart arena count p4 n →
    Apart powers binLen p2 n → Apart powers binLen p4 n →
    Apart offsets (blocks+1) p2 n → Apart offsets (blocks+1) p4 n →
    Apart ctx 2 p2 n → Apart ctx 2 p4 n →
    oracleLightDenseSpan ready offsets ((blocks+1 : ℕ) : ℤ) → oracleLightDenseSpan ready ctx 2 →
    (∀ {b : State} {work : ℕ}, Exec lim P (d+1) seedCode ⟨frame seedArgs,μ⟩ b work →
      ∃ live, OracleNativeInitializedExec lim P (d+1) seedCode ⟨frame seedArgs,μ⟩ b work ready live ∧
        oracleLightDenseSpan live arena count ∧ oracleLightDenseSpan live powers binLen) →
    Meets lim P pSeed (d+1) seedArgs μ seedFuel (fun _ out =>
      (∀ j : Fin count, out (arena+j.val) =
        selectorHighDictionaryStageValue sites cap normal raw 0 (ranking.symm j)) ∧
      Seg out powers (powList 2 binLen) ∧
      (∀ j < blocks+1, out (offsets+j) = μ (offsets+j)) ∧
      out ctx = μ ctx ∧ out (ctx+1) = μ (ctx+1)) →
    Exec lim P d (selectorHighSeededDictionaryEntryBody pSeed pFullPow pSweep)
      ⟨frame (seedArgs++args),μ⟩ out t →
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighSeededDictionaryEntryBody pSeed pFullPow pSweep)
      ⟨frame (seedArgs++args),μ⟩ out t ready final ∧
      oracleLightDenseSpan final arena (count*(n+1) : ℕ) := by
  intro count blocks ranking normal radix planScratch scratch raw B hB hRaw hWord hArena hMarks
    hMaps hExpanded hRM hRP hMP hER hEM hEP hEC hEA hPA hScratchPlan hScratch hStatic
    hLimitKeep hV hBits args hSearchLen hDivLen hPlacesApart hArena2 hArena4 hPowers2 hPowers4
    hOffsets2 hOffsets4 hCtx2 hCtx4 hOffsetsReady hCtxReady hSeedInit hSeedSem h
  let Extra : Set ℤ := Set.Ico (powers : ℤ) ((powers : ℤ)+binLen)
  let Q (mem : ℕ → ℤ) :=
    (∀ j : Fin count, mem (arena+j.val) =
      selectorHighDictionaryStageValue sites cap normal raw 0 (ranking.symm j)) ∧
    Seg mem powers (powList 2 binLen) ∧ (∀ j < blocks+1, mem (offsets+j) = μ (offsets+j)) ∧
      mem ctx = μ ctx ∧ mem (ctx+1) = μ (ctx+1)
  have hArgsLen : args.length = 27 := by simp [args,selectorHighDictionaryScheduleArgs]
  have hLoc21 : frame (seedArgs++args) 21 = (n : ℤ) := by
    simp [frame,args,hSeedLen,selectorHighDictionaryScheduleArgs]
  have hLoc28 : frame (seedArgs++args) 28 = (p2 : ℤ) := by
    simp [frame,args,hSeedLen,selectorHighDictionaryScheduleArgs]
  have hLoc29 : frame (seedArgs++args) 29 = (p4 : ℤ) := by
    simp [frame,args,hSeedLen,selectorHighDictionaryScheduleArgs]
  have hSpace := hRadix4.space
  have hFrSpace : fr ≤ lim.space := (Nat.le_add_right fr _).trans hRadix4.free
  apply selectorHighSeededDictionaryEntry_withExtra_initialized hSeedCode hFullPow hSweepCode Q Extra
    hLoc21 hLoc28 hLoc29 hSpace (hPlaces2Fit.trans hFrSpace) (hPlaces4Fit.trans hFrSpace)
    hPlacesApart hLabelCap h
  · intro seeded fuel hExec
    rw [selectorHighSeededDictionarySeedArgs seedArgs args hSeedLen μ] at hExec ⊢
    obtain ⟨live,hTrack,hArenaReady,hPowerReady⟩ := hSeedInit hExec
    obtain ⟨code,hCode,refState,spent,hRef,_,hPost⟩ := hSeedSem
    rw [hSeedCode,Option.some.injEq] at hCode
    subst code
    obtain ⟨rfl,rfl⟩ := oracleNativeExec_unique hRef hExec
    refine ⟨live,hTrack,hArenaReady,?_,hPost⟩
    intro z hz
    obtain ⟨hLo,hHi⟩ := hz
    have hCell := hPowerReady (z-powers) (by omega) (by omega)
    convert hCell using 1
    omega
  · intro seeded before result fuel live hPost hLive hExtra hArenaReady hReady2 hReady4
      hSeg2 hSeg4 hFrame hLoc hExec
    obtain ⟨hInitial,hPower,hOffsetKeep,hKeep0,hKeep1⟩ := hPost
    have hArgs : (selectorHighSeededDictionaryLocalArgs 21 27).map (·.val before) = args :=
      selectorHighSeededDictionarySweepArgs_of_locals seedArgs args hSeedLen hArgsLen before hLoc
    rw [hArgs] at hExec ⊢
    have hRead (base len off : ℕ) (hi : off < len) (hA : Apart base len p2 n)
        (hB : Apart base len p4 n) : before.mem (base+off) = seeded (base+off) := by
      apply hFrame
      unfold Apart Outside at *
      exact ⟨by omega,by omega⟩
    have hPower' : Seg before.mem powers (powList 2 binLen) := hPower.congr (by
      intro j hj
      rw [length_powList] at hj
      exact hRead powers binLen j hj hPowers2 hPowers4)
    have hSearch (j : ℕ) (hj : j < levels) : before.mem (powers+j) = ((2^j : ℕ) : ℤ) :=
      selectorHighDictionaryRawPowers_read hPower' j (hj.trans_le hSearchLen)
    have hPow : Seg before.mem powers (powList 2 bits) :=
      selectorHighDictionaryRawPowers_prefix hPower' hDivLen
    have hOffsets' (j : Fin (blocks+1)) :
        before.mem (offsets+j.val) = ((alignedBlockOffsets (alignedMaskBlockSize sites cap)).get j : ℤ) :=
      (hRead offsets (blocks+1) j.val j.isLt hOffsets2 hOffsets4).trans
        ((hOffsetKeep j.val j.isLt).trans (hOffsets j))
    have hContext' : before.mem ctx = (rows : ℤ) ∧ before.mem (ctx+1) = (marks : ℤ) := by
      refine ⟨?_,(hRead ctx 2 1 (by decide) hCtx2 hCtx4).trans (hKeep1.trans hContext.2)⟩
      have he : before.mem ctx = seeded ctx := by simpa using hRead ctx 2 0 (by decide) hCtx2 hCtx4
      exact he.trans (hKeep0.trans hContext.1)
    have hInitial' := selectorHighSeededDictionary_placeTables_keepSeed hFrame hArena2 hArena4 _ hInitial
    have hReady (len : ℕ) (hL : len ≤ binLen) : oracleLightDenseSpan live powers len := by
      intro j hj hJ
      apply hExtra
      change (powers : ℤ) ≤ (powers : ℤ)+j ∧ (powers : ℤ)+j < (powers : ℤ)+binLen
      exact ⟨by omega,by omega⟩
    exact oracleLightHighPreparedCappedDictionarySchedule_initialized (d := d+1) (μ := before.mem)
      sites cap firstNormal pStage pPacked pLayer pGuard pJob pFiber pCoord pTilePack pFill hRun
      hLimit hNormal hOpposite hNormalSlab hOppositeSlab hNormalRow hOppositeRow hStageCode
      hPackedCode hLayerCode hGuardCode hJobCode hFiberCode hCoordCode hTilePack hFill hPlan hRow
      hRanked hMark hMap hClass hTest hPointer hl hLookup hs hd hDecode hDigit hDiv hm hq hMerge
      hLinkRow hRecord hChildren hChild hKey hCompact hPair hPack hLinks hRankLookup (by omega)
      hSlot hPowers hLevels hBinary hFit hSearch hPlaces2 hPlaces4 hRadix2 hRadix4
      hPlace2Word hPlace4Word hRadixWord hPow hRegion hPlaces2Fit hPlaces4Fit hMaskTapeFit
      hLabelTapeFit hDecoded hMaskPowers hLabelsPowers hMaskPlaces2 hMaskPlaces4 hLabelsPlaces4
      hLabelsMask hDecodedMask hDecodedLabels (selectorHighDictionaryRawPowers_read hSeg2)
      (selectorHighDictionaryRawPowers_read hSeg4) hSlotPow hSlotP2 hSlotP4
      hMask hDigits hKeys hDst hSmall hMaskCap hLabelCap hSep hMaskRaw hDigitsRaw hKeysRaw hKeysMask
      hKeysDigits hDstKeys hDstRaw hOff hDstOff hMaskOff hDigitsOff hKeysOff hRawOff hMaskTapeOff
      hLabelTapeOff hSlotOff hOffsets' hFiberLimits hOutputLimits hCtx hCut hLimitApart hContext'
      raw B hB hRaw hWord hArena hMarks hMaps hExpanded hRM hRP hMP hER hEM hEP hEC hEA hPA
      hScratchPlan hScratch hStatic hLimitKeep hV hBits hInitial' hArenaReady
      (fun j hj hJ => hLive (hOffsetsReady j hj hJ)) (hReady levels hSearchLen) (hReady bits hDivLen)
      hReady2 hReady4 (fun j hj hJ => hLive (hCtxReady j hj hJ)) hExec


/-- Keep the seed pipeline's exact stage-zero values and generated binary
table, selecting the offset and context cells from its protected backing. -/
theorem oracleLightHighDictionarySeed_packet_of_backing
    {lim : Limits} {P : Program} {d pSeed arena count powers binLen offsets blocks ctx fuel : ℕ}
    {args : List ℤ} {μ : ℕ → ℤ} (value : Fin count → ℤ)
    (backing : List (ℕ × ℕ))
    (hOffsets : (offsets,blocks+1) ∈ backing) (hContext : (ctx,2) ∈ backing)
    (h : Meets lim P pSeed d args μ fuel (fun ret out =>
      ret = 0 ∧ (∀ j : Fin count, out (arena+j.val) = value j) ∧
      (∀ p n, (p,n) ∈ backing → ∀ off < n, out (p+off) = μ (p+off)) ∧
      Seg out powers (powList 2 binLen))) :
    Meets lim P pSeed d args μ fuel (fun _ out =>
      (∀ j : Fin count, out (arena+j.val) = value j) ∧
      Seg out powers (powList 2 binLen) ∧
      (∀ j < blocks+1, out (offsets+j) = μ (offsets+j)) ∧
      out ctx = μ ctx ∧ out (ctx+1) = μ (ctx+1)) := by
  refine h.mono le_rfl ?_
  rintro _ _ ⟨_,hValue,hBack,hBinary⟩
  exact ⟨hValue,hBinary,hBack _ _ hOffsets,
    by simpa only [Nat.add_zero] using hBack _ _ hContext 0 (by decide),
    hBack _ _ hContext 1 (by decide)⟩

end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1bSwLib` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F1b `dict`, sweep: the library

Library of the sweep sub-part at base `b`: the 51 legacy bodies of
`selectorHighPreparedDictionarySchedule_meets`, the powers table, the two entries (one per side)
and the adapter (the entry, last). Indices: see `h2q3k1lSwLib`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The stage procedures `pStage c = b+7+c`, etc. (Bool-indexed families take two slots). -/
def h2q3k1lPStage (b : ℕ) (c : Bool) : ℕ := b+7+c.toNat
def h2q3k1lPPacked (b : ℕ) (c : Bool) : ℕ := b+9+c.toNat
def h2q3k1lPLayer (b : ℕ) (c : Bool) : ℕ := b+11+c.toNat
def h2q3k1lPGuard (b : ℕ) (c : Bool) : ℕ := b+13+c.toNat
def h2q3k1lPJob (b : ℕ) (c : Bool) : ℕ := b+15+c.toNat
def h2q3k1lPFiber (b : ℕ) (c : Bool) : ℕ := b+17+c.toNat
def h2q3k1lPCoord (b : ℕ) (c : Bool) : ℕ := b+19+c.toNat
def h2q3k1lPRun (b : ℕ) (fn : Bool) : ℕ := b+51+fn.toNat
def h2q3k1lPEntry (b : ℕ) (fn : Bool) : ℕ := b+54+fn.toNat

/-- The two legacy entries (one per `firstNormal`) are at `b+54`, `b+55`; the powers table at
`b+53`; `b+56` is the adapter and `b+57` the halving procedure. -/
def h2q3k1lSwLib (b : ℕ) (adapter half : Stmt) : Program :=
  [selectorHighDictionaryOrientedLimitTablesBody (b+1) (b+2),
   selectorHighDictionaryLimitTablesBody (b+3),
   selectorHighDictionaryLimitTablesBody (b+4),
   selectorHighDictionaryLimitSlabBody (b+5),
   selectorHighDictionaryLimitSlabBody (b+6),
   selectorHighDictionaryLimitRowWithRadicesBody 4 3,
   selectorHighDictionaryLimitRowWithRadicesBody 3 4] ++
  (([false, true].map fun c =>
      selectorHighDictionaryPlannedLayerBody (b+23) (h2q3k1lPPacked b c)) ++
   ([false, true].map fun c =>
      selectorHighDictionaryPackedLayerBody (h2q3k1lPLayer b c) (b+21)) ++
   ([false, true].map fun c => walshDenseSweepBody (h2q3k1lPGuard b c)) ++
   ([false, true].map fun c => selectorHighDictionaryGuardedJobBody (h2q3k1lPJob b c) (b+22)) ++
   ([false, true].map fun c => selectorHighDictionaryLayerJobBody c (h2q3k1lPFiber b c)) ++
   ([false, true].map fun c => if c then selectorHighNormalFiberBody (h2q3k1lPCoord b c)
      else selectorHighOppositeFiberBody (h2q3k1lPCoord b c)) ++
   ([false, true].map fun c => if c then selectorHighNormalCoordinateBody
      else selectorHighOppositeCoordinateBody)) ++
  [selectorPackTileOperandBody,
   oracleOneFillBody,
   selectorHighDictionaryPlanSweepBody (b+24),
   selectorHighDictionaryPlanRowBody (b+25) (b+26) (b+27),
   selectorHighZetaRankedLinksBody (b+31) (b+34) (b+41),
   selectorHighDictionaryMarkBody (b+28),
   selectorHighDictionaryGuardedPackBody (b+28) (b+30),
   selectorHighOwnerScanBody (b+29),
   selectorHighDictionaryDigitAcceptBody,
   selectorHighDictionaryPackPointerBody,
   selectorHighZetaBlockLocateBody (b+32),
   selectorMaskLookupBody (b+33),
   selectorMaskLookupStepBody,
   selectorHighZetaDecodeKeyBody (b+35) (b+40),
   selectorHighOwnerCatalogDecodeBody (b+36),
   selectorHighOwnerCatalogDigitBody (b+37),
   selectorNatDivmodBody (b+38) (b+39),
   emodBody,
   exactQuotientBody,
   selectorHighZetaParentDigitsBody,
   selectorHighDictionaryRecordAdapterBody (b+42),
   selectorHighDictionaryRecordBody (b+43) (b+49),
   selectorHighZetaChildKeysBody (b+44),
   selectorHighZetaChildKeyBody (b+45),
   selectorHighZetaCompactKeyBody (b+46) (b+47),
   selectorHighZetaDigitCompactBody,
   selectorHighZetaPackKeyBody (b+48),
   selectorHighZetaPackDigitsBody,
   selectorHighZetaLinksBody (b+50),
   selectorHighZetaRankLookupBody,
   selectorHighDictionaryScheduleBody (h2q3k1lPStage b false) (h2q3k1lPStage b true),
   selectorHighDictionaryScheduleBody (h2q3k1lPStage b true) (h2q3k1lPStage b false),
   powTableBody,
   selectorHighPreparedDictionaryScheduleBody b (b+51),
   selectorHighPreparedDictionaryScheduleBody b (b+52),
   adapter, half]

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1bSwPow` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F1b `dict`, sweep: `powTable` and the halving procedure as `IMeets`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

section Pow

variable {lim : Limits} {P : Program} {d : ℕ}

/-- `powTable_ends` with the returned local (`dst`, untouched). -/
theorem h2q3k1l_pow_ends {μ : ℕ → ℤ} {dst L b : ℕ} (e p : ℤ) (t : List ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hdst : dst + L ≤ lim.space)
    (hpow : ∀ j ≤ L, ((b ^ j : ℕ) : ℤ) ≤ lim.word) :
    Ends lim P d powTableBody ⟨frame (dst :: L :: b :: e :: p :: t), μ⟩ (powTableTime L) fun σ' =>
      σ'.loc 0 = dst ∧ Seg σ'.mem dst (powList b L) ∧ SameOutside μ σ'.mem dst L := by
  have h1 : (1 : ℤ) ≤ lim.word := by simpa using hpow 0 (Nat.zero_le _)
  unfold powTableBody powTableTime
  light_set 1
  refine Ends.for (PowTable.Filled μ dst L b t) L powTableRound.blockCost ?start ?round ?done ?bound
    (hT := by light_time [powTableRound])
  case start => exact ⟨μ, by simp [update_frame_setLocal], fun i hi => absurd hi (by omega), .refl⟩
  case bound =>
    rintro j _ - - ⟨μ', rfl, -⟩
    light_side
  case done =>
    rintro _ - ⟨μ', rfl, powers, same⟩
    exact ⟨by simp [frame],
      fun i hi => by rw [getElem_powList]; exact powers i (by simpa using hi), same⟩
  case round =>
    rintro j _ hj - ⟨μ', rfl, powers, same⟩
    have hfits : (b : ℤ) ^ (j + 1) ≤ lim.word := by exact_mod_cast hpow (j + 1) (by omega)
    have hnonneg : 0 ≤ (b : ℤ) ^ (j + 1) := by positivity
    unfold powTableRound
    light_store (dst + j) (b ^ j : ℕ)
    light_set (b ^ (j + 1) : ℕ) using ← pow_succ
    refine ⟨by simp, Function.update μ' (dst + j) (b ^ j : ℕ), by simp [update_frame_setLocal],
      fun i hi => ?_, by light_keep⟩
    obtain hi | rfl := Nat.lt_succ_iff_lt_or_eq.1 hi
    · rw [Function.update_of_ne (by omega)]
      exact powers i hi
    · exact Function.update_self ..

/-- `powTable(dst, L, b)` as an initialized procedure with its result. -/
theorem h2q3k1l_pow_imeets {p dst L b : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    (hp : P[p]? = some powTableBody) (hw : (lim.space : ℤ) ≤ lim.word)
    (hdst : dst + L ≤ lim.space) (hpow : ∀ j ≤ L, ((b ^ j : ℕ) : ℤ) ≤ lim.word) :
    IMeets lim P p d [(dst : ℤ), (L : ℤ), (b : ℤ)] μ r (powTableTime L)
      (fun ret μ' r' => (ret = dst ∧ Seg μ' dst (powList b L) ∧ SameOutside μ μ' dst L) ∧
        (r ⊆ r' ∧ oracleLightDenseSpan r' dst L)) := by
  have hM : Meets lim P p d [(dst : ℤ), (L : ℤ), (b : ℤ)] μ (powTableTime L)
      (fun ret μ' => ret = dst ∧ Seg μ' dst (powList b L) ∧ SameOutside μ μ' dst L) :=
    .of_body hp (frame_append_zeros [(dst : ℤ), L, b] 2 ▸ h2q3k1l_pow_ends 0 0 [] hw hdst hpow)
  refine IMeets.of_meets hM ?_
  intro body out t hb hE
  rw [hp, Option.some.injEq] at hb
  subst hb
  obtain ⟨r', hI, hspan⟩ := oracleLightPowTable_initialized (r := r) hE
  refine ⟨r', hI, hI.keeps, ?_⟩
  intro i hi hil
  have := hspan i hi (by simpa [frame] using hil)
  simpa [frame] using this

end Pow

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1bSwHalf` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F1b `dict`, sweep: the halving procedure

`h2q3k1lHalf` (locals `0 S, 1 L, 2 i`): `L := 0; for i < S: if 2(i+1) = S then L := i+1; return L`.
For `S = L+L` it returns `L`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

def h2q3k1lHalfPre : List Sm := [.set 1 (k 0)]
def h2q3k1lHalfBody : List Sm :=
  [.cset (.eq ((v 2 +' k 1) +' (v 2 +' k 1)) (v 0)) 1 (v 2 +' k 1)]
def h2q3k1lHalfPost : List Sm := [.set 0 (v 1)]

def h2q3k1lHalf : Stmt :=
  smStmt h2q3k1lHalfPre ;; (Stmt.for 2 (v 0) (smStmt h2q3k1lHalfBody) ;; smStmt h2q3k1lHalfPost)

section

variable {lim : Limits} {P : Program} {d : ℕ} (E : SmEnv)

theorem h2q3k1l_half_iter (L : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) :
    ∀ j ≤ 2*L, ∀ s, s = smIter E h2q3k1lHalfBody 2 (smRun E h2q3k1lHalfPre (m3init [2*L] μ r0)) j →
      s.ρ 0 = 2*L ∧ s.ρ 1 = (if 1 ≤ L ∧ L ≤ j then L else 0) ∧ s.ρ 2 = j ∧ s.μ = μ ∧ s.r = r0 := by
  intro j
  induction j with
  | zero =>
    intro _ s hs
    subst hs
    simp [smIter, smRun, h2q3k1lHalfPre, Sm.step, m3init, slEv]
    omega
  | succ j ih =>
    intro hj s hs
    obtain ⟨h0, h1, h2, hm, hr⟩ := ih (by omega) _ rfl
    subst hs
    simp only [smIter]
    generalize smIter E h2q3k1lHalfBody 2 (smRun E h2q3k1lHalfPre (m3init [2*L] μ r0)) j = s' at *
    simp only [smRun, h2q3k1lHalfBody, Sm.step, slEv, Cn.b, h0, h1, h2]
    refine ⟨?_, ?_, ?_, hm, hr⟩
    · by_cases hL : j+1+(j+1) = 2*L <;> simp [hL, Function.update_apply, h0]
    · by_cases hL : j+1+(j+1) = 2*L
      · have hjl : j+1 = L := by omega
        simp [hL, Function.update_apply, ← hjl]
      · by_cases hc : 1 ≤ L ∧ L ≤ j
        · have : 1 ≤ L ∧ L ≤ j+1 := by omega
          simp [hL, Function.update_apply, h1, hc, this]
        · have : ¬ (1 ≤ L ∧ L ≤ j+1) := by omega
          simp [hL, Function.update_apply, h1, hc, this]
    · by_cases hL : j+1+(j+1) = 2*L <;> simp [hL, Function.update_apply, h2]

theorem h2q3k1l_half_cost (s : SlSt) : smCost E h2q3k1lHalfBody s = 14 := by
  simp [smCost, Sm.cost, Cn.cost, Expr.cost, h2q3k1lHalfBody]

theorem h2q3k1l_half_imeets (E : SmEnv) {p : ℕ} {B : ℕ} (hB : (B : ℤ) ≤ lim.word)
    (hp : P[p]? = some h2q3k1lHalf) (L : ℕ) (hBL : 4*L+4 ≤ B) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hn : ((2*L : ℕ) : ℤ) ≤ lim.word) :
    IMeets lim P p d [((2*L : ℕ) : ℤ)] μ r0 (60*L+40)
      fun ret μ' r' => ret = (L : ℤ) ∧ μ' = μ ∧ r0 ⊆ r' := by
  have hit := h2q3k1l_half_iter E L μ r0
  have hrun := fun j (hj : j ≤ 2*L) => hit j hj _ rfl
  have h := m3proc3_imeets (lim := lim) (P := P) (d := d) E hB h2q3k1lHalfPre h2q3k1lHalfPost
    h2q3k1lHalfBody 2 (v 0) (2*L) [2*L] μ r0 hp ?_ ?_ ?_ ?_ ?_ hn
  · refine (by simpa using h : IMeets lim P p d [((2*L : ℕ) : ℤ)] μ r0 _ _).mono ?_ ?_
    · unfold m3cost
      simp only [h2q3k1l_half_cost, smCost, Sm.cost, Expr.cost, h2q3k1lHalfPre, h2q3k1lHalfPost,
        Finset.sum_const, Finset.card_range, smul_eq_mul]
      omega
    · rintro ret μ' r' ⟨h1, h2, h3⟩
      obtain ⟨a0, a1, a2, am, ar⟩ := hrun (2*L) le_rfl
      have hfin : (m3fin E h2q3k1lHalfPre h2q3k1lHalfBody h2q3k1lHalfPost 2 (2*L)
          (m3init [2*L] μ r0)).ρ 0 = L := by
        unfold m3fin
        generalize hs : smIter E h2q3k1lHalfBody 2 (smRun E h2q3k1lHalfPre (m3init [2*L] μ r0)) (2*L) = s'
          at a0 a1 a2 am ar
        simp only [smRun, h2q3k1lHalfPost, Sm.step, slEv, Function.update_apply]
        simp only [a1]
        by_cases hc : 1 ≤ L ∧ L ≤ 2*L
        · simp [hc]
        · have : L = 0 := by omega
          simp [hc, this]
      have hfm : (m3fin E h2q3k1lHalfPre h2q3k1lHalfBody h2q3k1lHalfPost 2 (2*L)
          (m3init [2*L] μ r0)).μ = μ := by
        unfold m3fin
        generalize hs : smIter E h2q3k1lHalfBody 2 (smRun E h2q3k1lHalfPre (m3init [2*L] μ r0)) (2*L) = s'
          at a0 a1 a2 am ar
        simpa [smRun, h2q3k1lHalfPost, Sm.step] using am
      have hfr : (m3fin E h2q3k1lHalfPre h2q3k1lHalfBody h2q3k1lHalfPost 2 (2*L)
          (m3init [2*L] μ r0)).r = r0 := by
        unfold m3fin
        generalize hs : smIter E h2q3k1lHalfBody 2 (smRun E h2q3k1lHalfPre (m3init [2*L] μ r0)) (2*L) = s'
          at a0 a1 a2 am ar
        simpa [smRun, h2q3k1lHalfPost, Sm.step] using ar
      refine ⟨by rw [h1, hfin], by rw [h2, hfm], by rw [← hfr]; exact h3⟩
  · simp [h2q3k1lHalfPre, smOk, Sm.ok, slRok]
  · simp [h2q3k1lHalfBody, Sm.dest]
  · intro j hj
    obtain ⟨a0, -, -, -, -⟩ := hrun j hj
    exact ⟨by trivial, a0⟩
  · intro j hj
    obtain ⟨a0, a1, a2, am, ar⟩ := hrun j (by omega)
    generalize smIter E h2q3k1lHalfBody 2 (smRun E h2q3k1lHalfPre (m3init [2*L] μ r0)) j = s' at *
    simp only [smOk, h2q3k1lHalfBody, Sm.ok, Cn.ok, slRok, slEv, a2, smRun, Sm.step, and_true]
    exact ⟨⟨⟨trivial, by omega, by omega⟩, ⟨trivial, by omega, by omega⟩, by omega⟩, fun _ => ⟨trivial, by omega, by omega⟩⟩
  · simp [h2q3k1lHalfPost, smOk, Sm.ok, slRok]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1bSwAd` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F1b `dict`, sweep: the adapter body

Locals `0 r₀, 1 side, 2 w`. It reads `S`, `count`, `offT`, computes `L = S/2`, the header layout and
the arena, builds the tables `p2`, `p4`, `powers` and the context pair, and calls the legacy entry
of the side (`firstNormal = 1 - side`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The straight-line prefix of the adapter. Registers: `3 S`, `4 count`, `5 offT`, `6 L`,
`7 p2`, `8 p4`, `9 powers`, `10 maskTape`, `11 labelTape`, `12 decoded`, `13 mask`, `14 digits`,
`15 fiberLimits`, `16 outputLimits`, `17 arena`, `18 rows`, `19 marks`, `20 maps`, `21 expanded`,
`22 fr`, `23 blocks`. -/
def h2q3k1lAdSm (b : ℕ) : List Sm :=
  [.ld 6 (v 0 +' k 1), .ld 6 (v 6 +' k 2), .ld 3 (v 6), .ld 4 (v 0 +' k 6), .ld 5 (v 0 +' k 4),
   .call (b+57) [v 3] 6,
   .set 7 (v 2 +' k 11), .set 8 (v 7 +' v 3), .set 9 (v 8 +' v 3),
   .set 10 ((v 9 +' (v 3 +' v 3)) +' k 2), .set 11 (v 10 +' v 3), .set 12 (v 11 +' v 3),
   .set 13 (v 12 +' v 3), .set 14 (v 13 +' v 3), .set 15 ((v 14 +' v 3) +' k 1),
   .set 16 (v 15 +' (v 3 *' v 3)),
   .set 17 (v 2 +' (k 16 *' ((v 3 +' k 8) *' (v 3 +' k 8)))),
   .set 18 (v 17 +' (v 4 *' (v 3 +' k 1))), .set 19 (v 18 +' (k 5 *' v 4)), .set 20 (v 19 +' v 4),
   .set 21 (v 20 +' v 4), .set 22 (v 21 +' (k 5 *' v 4)),
   .call (b+53) [v 7, v 3, k 2] 23, .call (b+53) [v 8, v 3, k 4] 23,
   .call (b+53) [v 9, (v 3 +' v 3) +' k 2, k 2] 23,
   .ld 23 (v 9 +' v 3),
   .st (v 2 +' k 1) (v 18), .st (v 2 +' k 2) (v 19)]

/-- The 27 arguments of the legacy entry. -/
def h2q3k1lAdArgs : List Expr :=
  [v 3, v 4, v 3 +' k 2, v 23, v 5, v 9, v 2, v 7, v 8, v 22, (v 3 +' v 3) +' k 1, v 10, v 11,
   v 12, v 13, v 14, v 2 +' k 3, v 17, v 15, v 18, v 16, v 19, v 20, v 21, v 2 +' k 1, v 6,
   k 1 -' v 1]

def h2q3k1lAd (b : ℕ) : Stmt :=
  smStmt (h2q3k1lAdSm b) ;;
    .ite (.eq (v 1) (k 1)) (.call (b+54) h2q3k1lAdArgs 0) (.call (b+55) h2q3k1lAdArgs 0)

/-- The oracles of the calls of the adapter. -/
def h2q3k1lE (b : ℕ) : SmEnv where
  O p vals _ := if p = b+57 then vals.getD 0 0 / 2 else vals.getD 0 0
  Mf p vals μ := if p = b+57 then μ else fun z =>
    if vals.getD 0 0 ≤ z ∧ z < vals.getD 0 0 + vals.getD 1 0
    then ((vals.getD 2 0 ^ (z - vals.getD 0 0) : ℕ) : ℤ) else μ z
  Rf p vals r := if p = b+57 then r else r ∪ m3cells (vals.getD 0 0) (vals.getD 1 0)
  Tc p vals := if p = b+57 then 60*(vals.getD 0 0 / 2)+40 else powTableTime (vals.getD 1 0)

theorem h2q3k1lE_O (b : ℕ) (p : ℕ) (vals : List ℕ) (μ : ℕ → ℤ) :
    (h2q3k1lE b).O p vals μ = if p = b+57 then vals.getD 0 0 / 2 else vals.getD 0 0 := rfl

theorem h2q3k1lE_Mf (b : ℕ) (p : ℕ) (vals : List ℕ) (μ : ℕ → ℤ) :
    (h2q3k1lE b).Mf p vals μ = if p = b+57 then μ else fun z =>
    if vals.getD 0 0 ≤ z ∧ z < vals.getD 0 0 + vals.getD 1 0
    then ((vals.getD 2 0 ^ (z - vals.getD 0 0) : ℕ) : ℤ) else μ z := rfl

theorem h2q3k1lE_Rf (b : ℕ) (p : ℕ) (vals : List ℕ) (r : Set ℤ) :
    (h2q3k1lE b).Rf p vals r = if p = b+57 then r else r ∪ m3cells (vals.getD 0 0) (vals.getD 1 0) :=
  rfl

/-! ## The layout -/

def h2q3k1lP2 (w : ℕ) : ℕ := w+11
def h2q3k1lP4 (w S : ℕ) : ℕ := h2q3k1lP2 w+S
def h2q3k1lPw (w S : ℕ) : ℕ := h2q3k1lP4 w S+S
def h2q3k1lMt (w S : ℕ) : ℕ := h2q3k1lPw w S+(2*S+2)
def h2q3k1lLt (w S : ℕ) : ℕ := h2q3k1lMt w S+S
def h2q3k1lDec (w S : ℕ) : ℕ := h2q3k1lLt w S+S
def h2q3k1lMask (w S : ℕ) : ℕ := h2q3k1lDec w S+S
def h2q3k1lDig (w S : ℕ) : ℕ := h2q3k1lMask w S+S
def h2q3k1lFl (w S : ℕ) : ℕ := h2q3k1lDig w S+(S+1)
def h2q3k1lOl (w S : ℕ) : ℕ := h2q3k1lFl w S+S*S
def h2q3k1lRows (w S c : ℕ) : ℕ := h2q3k1bArena w S+c*(S+1)
def h2q3k1lMarks (w S c : ℕ) : ℕ := h2q3k1lRows w S c+5*c
def h2q3k1lMaps (w S c : ℕ) : ℕ := h2q3k1lMarks w S c+c
def h2q3k1lExp (w S c : ℕ) : ℕ := h2q3k1lMaps w S c+c
def h2q3k1lFr (w S c : ℕ) : ℕ := h2q3k1lExp w S c+5*c

theorem h2q3k1lSq (S : ℕ) : (S+8)^2 = (S+8)*(S+8) := by ring

/-- The registers after the prefix. -/
theorem h2q3k1lAd_regs (b S cnt off w r0 rw dsc side : ℕ) (μ : ℕ → ℤ) (r : Set ℤ)
    (hm1 : μ (r0+1) = rw) (hm2 : μ (rw+2) = dsc) (hm3 : μ dsc = S) (hm4 : μ (r0+6) = cnt)
    (hm5 : μ (r0+4) = off) :
    let s := smRun (h2q3k1lE b) (h2q3k1lAdSm b) (m3init [r0, side, w] μ r)
    s.ρ 0 = r0 ∧ s.ρ 1 = side ∧ s.ρ 2 = w ∧ s.ρ 3 = S ∧ s.ρ 4 = cnt ∧ s.ρ 5 = off ∧
    s.ρ 6 = S/2 ∧ s.ρ 7 = h2q3k1lP2 w ∧ s.ρ 8 = h2q3k1lP4 w S ∧ s.ρ 9 = h2q3k1lPw w S ∧
    s.ρ 10 = h2q3k1lMt w S ∧ s.ρ 11 = h2q3k1lLt w S ∧ s.ρ 12 = h2q3k1lDec w S ∧
    s.ρ 13 = h2q3k1lMask w S ∧ s.ρ 14 = h2q3k1lDig w S ∧ s.ρ 15 = h2q3k1lFl w S ∧
    s.ρ 16 = h2q3k1lOl w S ∧ s.ρ 17 = h2q3k1bArena w S ∧ s.ρ 18 = h2q3k1lRows w S cnt ∧
    s.ρ 19 = h2q3k1lMarks w S cnt ∧ s.ρ 20 = h2q3k1lMaps w S cnt ∧ s.ρ 21 = h2q3k1lExp w S cnt ∧
    s.ρ 22 = h2q3k1lFr w S cnt ∧ s.ρ 23 = 2^S := by
  intro s
  simp [s, h2q3k1lAdSm, smRun, Sm.step, slEv, m3init, Function.update_apply, h2q3k1lE_O,
    h2q3k1lE_Mf, hm1, hm2, hm3, hm4, hm5, h2q3k1lP2, h2q3k1lP4, h2q3k1lPw, h2q3k1lMt, h2q3k1lLt,
    h2q3k1lDec, h2q3k1lMask, h2q3k1lDig, h2q3k1lFl, h2q3k1lOl, h2q3k1bArena, h2q3k1lRows,
    h2q3k1lMarks, h2q3k1lMaps, h2q3k1lExp, h2q3k1lFr, h2q3k1lSq]
  refine ⟨by omega, by omega, ?_⟩
  rw [if_pos (by omega)]
  have := Int.toNat_natCast (2^S)
  push_cast at this
  exact this

/-- The memory after the prefix. -/
theorem h2q3k1lAd_mem (b S cnt off w r0 rw dsc side : ℕ) (μ : ℕ → ℤ) (r : Set ℤ)
    (hm1 : μ (r0+1) = rw) (hm2 : μ (rw+2) = dsc) (hm3 : μ dsc = S) (hm4 : μ (r0+6) = cnt)
    (hm5 : μ (r0+4) = off) :
    let s := smRun (h2q3k1lE b) (h2q3k1lAdSm b) (m3init [r0, side, w] μ r)
    (∀ z, (z < w ∨ w+13+4*S ≤ z) → s.μ z = μ z) ∧
    (∀ i < S, s.μ (h2q3k1lP2 w+i) = ((2^i : ℕ) : ℤ)) ∧
    (∀ i < S, s.μ (h2q3k1lP4 w S+i) = ((4^i : ℕ) : ℤ)) ∧
    (∀ i < 2*S+2, s.μ (h2q3k1lPw w S+i) = ((2^i : ℕ) : ℤ)) ∧
    s.μ (w+1) = (h2q3k1lRows w S cnt : ℕ) ∧ s.μ (w+2) = (h2q3k1lMarks w S cnt : ℕ) := by
  intro s
  have hsimp : s.μ = fun z => 
    if z = w+2 then ((h2q3k1lMarks w S cnt : ℕ) : ℤ) else if z = w+1 then ((h2q3k1lRows w S cnt : ℕ) : ℤ)
    else if h2q3k1lPw w S ≤ z ∧ z < h2q3k1lPw w S+(S+S+2) then ((2^(z-h2q3k1lPw w S) : ℕ) : ℤ)
    else if h2q3k1lP4 w S ≤ z ∧ z < h2q3k1lP4 w S+S then ((4^(z-h2q3k1lP4 w S) : ℕ) : ℤ)
    else if h2q3k1lP2 w ≤ z ∧ z < h2q3k1lP2 w+S then ((2^(z-h2q3k1lP2 w) : ℕ) : ℤ) else μ z := by
    funext z
    simp [s, h2q3k1lAdSm, smRun, Sm.step, slEv, m3init, Function.update_apply, h2q3k1lE_O,
      h2q3k1lE_Mf, hm1, hm2, hm3, hm4, hm5, h2q3k1lP2, h2q3k1lP4, h2q3k1lPw, h2q3k1lMt, h2q3k1lLt,
      h2q3k1lDec, h2q3k1lMask, h2q3k1lDig, h2q3k1lFl, h2q3k1lOl, h2q3k1bArena, h2q3k1lRows,
      h2q3k1lMarks, h2q3k1lMaps, h2q3k1lExp, h2q3k1lFr, h2q3k1lSq]
  have hP : ∀ z, s.μ z = _ := fun z => congrFun hsimp z
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    rw [hP z]
    simp only [h2q3k1lP2, h2q3k1lP4, h2q3k1lPw]
    split_ifs <;> first | rfl | omega
  · intro i hi
    rw [hP]
    simp only [h2q3k1lP2, h2q3k1lP4, h2q3k1lPw, Nat.add_sub_cancel_left]
    split_ifs <;> first | omega | rfl
  · intro i hi
    rw [hP]
    simp only [h2q3k1lP2, h2q3k1lP4, h2q3k1lPw, Nat.add_sub_cancel_left]
    split_ifs <;> first | omega | rfl
  · intro i hi
    rw [hP]
    simp only [h2q3k1lP2, h2q3k1lP4, h2q3k1lPw, Nat.add_sub_cancel_left]
    split_ifs <;> first | omega | rfl
  · rw [hP]
    simp only [h2q3k1lP2, h2q3k1lP4, h2q3k1lPw]
    split_ifs <;> first | omega | rfl
  · rw [hP]
    simp only [h2q3k1lP2, h2q3k1lP4, h2q3k1lPw]
    split_ifs <;> first | omega | rfl

/-- The live set after the prefix. -/
theorem h2q3k1lAd_live (b S cnt off w r0 rw dsc side : ℕ) (μ : ℕ → ℤ) (r : Set ℤ)
    (hm1 : μ (r0+1) = rw) (hm2 : μ (rw+2) = dsc) (hm3 : μ dsc = S) (hm4 : μ (r0+6) = cnt)
    (hm5 : μ (r0+4) = off) :
    let s := smRun (h2q3k1lE b) (h2q3k1lAdSm b) (m3init [r0, side, w] μ r)
    s.r = insert ((w+2 : ℕ) : ℤ) (insert ((w+1 : ℕ) : ℤ)
      (((r ∪ m3cells (h2q3k1lP2 w) S) ∪ m3cells (h2q3k1lP4 w S) S) ∪
        m3cells (h2q3k1lPw w S) (S+S+2))) := by
  intro s
  simp [s, h2q3k1lAdSm, smRun, Sm.step, slEv, m3init, Function.update_apply, h2q3k1lE_O,
    h2q3k1lE_Rf, h2q3k1lE_Mf, hm1, hm2, hm3, hm4, hm5, h2q3k1lP2, h2q3k1lP4, h2q3k1lPw,
    h2q3k1lMt, h2q3k1lLt, h2q3k1lDec, h2q3k1lMask, h2q3k1lDig, h2q3k1lFl, h2q3k1lOl,
    h2q3k1bArena, h2q3k1lRows, h2q3k1lMarks, h2q3k1lMaps, h2q3k1lExp, h2q3k1lFr, h2q3k1lSq]

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1bSwAdOk` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F1b `dict`, sweep: the adapter prefix is `smOk`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The powers table call, in the oracle form of `Sm.ok`. -/
theorem h2q3k1l_pow_call {lim : Limits} {P : Program} {d p dst L bs : ℕ} {μ : ℕ → ℤ}
    {s r0 : Set ℤ} (hp : P[p]? = some powTableBody) (hw : (lim.space : ℤ) ≤ lim.word)
    (hdst : dst + L ≤ lim.space) (hpow : ∀ j ≤ L, ((bs ^ j : ℕ) : ℤ) ≤ lim.word)
    (hr : s ⊆ r0) :
    IMeets lim P p d [(dst : ℤ), (L : ℤ), (bs : ℤ)] μ r0 (powTableTime L)
      (fun ret μ' r' => ret = (dst : ℤ) ∧
        μ' = (fun z => if dst ≤ z ∧ z < dst + L then ((bs ^ (z - dst) : ℕ) : ℤ) else μ z) ∧
        s ∪ m3cells dst L ⊆ r') := by
  refine (h2q3k1l_pow_imeets hp hw hdst hpow).mono le_rfl ?_
  rintro ret μ' r' ⟨⟨h1, h2, h3⟩, h4, h5⟩
  refine ⟨h1, ?_, Set.union_subset (hr.trans h4) ?_⟩
  · funext z
    by_cases hz : dst ≤ z ∧ z < dst + L
    · rw [if_pos hz]
      have := h2 (z - dst) (by simp [powList]; omega)
      rw [show dst + (z - dst) = z by omega] at this
      simpa [powList] using this
    · rw [if_neg hz]
      exact h3 z (by unfold Outside; omega)
  · intro z ⟨hz1, hz2⟩
    have := h5 (z - dst) (by omega) (by omega)
    rwa [show (dst : ℤ) + (z - dst) = z by ring] at this

/-- The adapter prefix is `smOk`. -/
theorem h2q3k1lAd_ok {lim : Limits} {P : Program} {d b B S L cnt off w r0 rw dsc side : ℕ}
    {μ : ℕ → ℤ} {r : Set ℤ}
    (hm1 : μ (r0+1) = rw) (hm2 : μ (rw+2) = dsc) (hm3 : μ dsc = S) (hm4 : μ (r0+6) = cnt)
    (hm5 : μ (r0+4) = off) (hL : S = 2*L)
    (hB : (B : ℤ) ≤ lim.word) (hw : (lim.space : ℤ) ≤ lim.word) (hd : d < lim.depth)
    (l1 : (r0 : ℤ)+1 ∈ r) (l2 : (rw : ℤ)+2 ∈ r) (l3 : (dsc : ℤ) ∈ r) (l4 : (r0 : ℤ)+6 ∈ r)
    (l5 : (r0 : ℤ)+4 ∈ r)
    (s1 : r0+1 < lim.space) (s2 : rw+2 < lim.space) (s3 : dsc < lim.space)
    (s4 : r0+6 < lim.space) (s5 : r0+4 < lim.space)
    (b1 : r0+6 ≤ B) (b2 : rw+2 ≤ B)
    (hfit : w+16*((S+8)*(S+8))+cnt*(S+1)+12*cnt ≤ B) (h5c : 5*cnt ≤ B) (hcs : cnt*(S+1) ≤ B)
    (hS8 : S+8 ≤ B) (h16 : 16 ≤ B)
    (hfs : w+16*((S+8)*(S+8))+cnt*(S+1)+12*cnt+(2*S+4) ≤ lim.space)
    (hPm : P[b+53]? = some powTableBody) (hPh : P[b+57]? = some h2q3k1lHalf)
    (hpow2 : ∀ j ≤ S, ((2 ^ j : ℕ) : ℤ) ≤ lim.word) (hpow4 : ∀ j ≤ S, ((4 ^ j : ℕ) : ℤ) ≤ lim.word)
    (hpow2' : ∀ j ≤ S+S+2, ((2 ^ j : ℕ) : ℤ) ≤ lim.word)
    (hSw : (S : ℤ) ≤ lim.word) (hBL : 4*L+4 ≤ B) :
    smOk (h2q3k1lE b) lim P d B (h2q3k1lAdSm b) (m3init [r0, side, w] μ r) := by
  simp [h2q3k1lAdSm, smOk, Sm.ok, smRun, Sm.step, slRok, slEv, m3init, Function.update_apply,
    h2q3k1lE_O, h2q3k1lE_Mf, h2q3k1lE_Rf, hm1, hm2, hm3, hm4, hm5]
  have hsq : (S+8)*(S+8) = S*S+16*S+64 := by ring
  and_intros
  all_goals try omega
  all_goals try assumption
  · intro r0' hr
    subst hL
    refine (h2q3k1l_half_imeets (E := h2q3k1lE b) hB hPh L hBL μ r0' (by exact_mod_cast hSw)).mono ?_ ?_
    · simp [h2q3k1lE]
    · rintro ret μ' r' ⟨h1, h2, h3⟩
      exact ⟨by rw [h1]; push_cast; omega, h2, hr.trans h3⟩
  · intro r0' hr
    refine (h2q3k1l_pow_call (s := r) hPm hw (by simp only [Nat.cast_ofNat] at *; omega) hpow2 hr).mono ?_ ?_
    · simp [h2q3k1lE]
    · rintro ret μ' r' ⟨h1, h2, h3⟩
      refine ⟨by rw [h1]; push_cast; rfl, by simpa using h2, ?_⟩
      simpa [Set.union_subset_iff] using h3
  · intro r0' hr hc
    refine (h2q3k1l_pow_call (s := r ∪ m3cells (w+11) S) hPm hw (by simp only [Nat.cast_ofNat] at *; omega) hpow4
      (Set.union_subset hr hc)).mono ?_ ?_
    · simp [h2q3k1lE]
    · rintro ret μ' r' ⟨h1, h2, h3⟩
      refine ⟨by rw [h1]; push_cast; rfl, by simpa using h2, ?_⟩
      simpa [Set.union_subset_iff] using h3
  · intro r0' hr hc hc2
    refine (h2q3k1l_pow_call (s := r ∪ m3cells (w+11) S ∪ m3cells (w+11+S) S) hPm hw (by simp only [Nat.cast_ofNat] at *; omega)
      hpow2' (Set.union_subset (Set.union_subset hr hc) hc2)).mono ?_ ?_
    · simp [h2q3k1lE]
    · rintro ret μ' r' ⟨h1, h2, h3⟩
      refine ⟨by rw [h1]; push_cast; rfl, by simpa using h2, ?_⟩
      simpa [Set.union_subset_iff] using h3
  · right; simp only [m3cells, Set.mem_setOf_eq]; push_cast; omega
  · split_ifs <;> first | positivity | omega

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1bSwAdRun` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F1b `dict`, sweep: the adapter as an `IMeets`

The prefix is `smIEnds`, then the side test and the call of the legacy entry.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2q3k1lAd_args_cost : (h2q3k1lAdArgs.map Expr.cost).sum ≤ 400 := by
  simp [h2q3k1lAdArgs, Expr.cost]

/-- The adapter, from the prefix facts and the two entry calls. -/
theorem h2q3k1l_ad_imeets {lim : Limits} {P : Program} {d b B r0 side w : ℕ} {μ : ℕ → ℤ}
    {r : Set ℤ} {T1 : ℕ} {R : ℤ → (ℕ → ℤ) → Set ℤ → Prop}
    (hP : P[b+56]? = some (h2q3k1lAd b))
    (hB : (B : ℤ) ≤ lim.word) (hd : d < lim.depth) (h1B : 1 ≤ B)
    (hpre : smOk (h2q3k1lE b) lim P d B (h2q3k1lAdSm b) (m3init [r0, side, w] μ r))
    (hargs : ∀ e ∈ h2q3k1lAdArgs,
      slRok (smRun (h2q3k1lE b) (h2q3k1lAdSm b) (m3init [r0, side, w] μ r)).ρ B e)
    (hC1 : (smRun (h2q3k1lE b) (h2q3k1lAdSm b) (m3init [r0, side, w] μ r)).ρ 1 = 1 →
      ∀ r', (smRun (h2q3k1lE b) (h2q3k1lAdSm b) (m3init [r0, side, w] μ r)).r ⊆ r' →
      IMeets lim P (b+54) (d+1)
        ((h2q3k1lAdArgs.map (slEv (smRun (h2q3k1lE b) (h2q3k1lAdSm b)
          (m3init [r0, side, w] μ r)).ρ)).map (fun z : ℕ => (z : ℤ)))
        (smRun (h2q3k1lE b) (h2q3k1lAdSm b) (m3init [r0, side, w] μ r)).μ r' T1 R)
    (hC0 : (smRun (h2q3k1lE b) (h2q3k1lAdSm b) (m3init [r0, side, w] μ r)).ρ 1 ≠ 1 →
      ∀ r', (smRun (h2q3k1lE b) (h2q3k1lAdSm b) (m3init [r0, side, w] μ r)).r ⊆ r' →
      IMeets lim P (b+55) (d+1)
        ((h2q3k1lAdArgs.map (slEv (smRun (h2q3k1lE b) (h2q3k1lAdSm b)
          (m3init [r0, side, w] μ r)).ρ)).map (fun z : ℕ => (z : ℤ)))
        (smRun (h2q3k1lE b) (h2q3k1lAdSm b) (m3init [r0, side, w] μ r)).μ r' T1 R) :
    IMeets lim P (b+56) d [(r0 : ℤ), (side : ℤ), (w : ℤ)] μ r
      (smCost (h2q3k1lE b) (h2q3k1lAdSm b) (m3init [r0, side, w] μ r)+410+T1) R := by
  set s := smRun (h2q3k1lE b) (h2q3k1lAdSm b) (m3init [r0, side, w] μ r) with hs
  refine IMeets.of_body hP ?_
  unfold h2q3k1lAd
  have hpre' := smIEnds (h2q3k1lE b) (lim := lim) (P := P) (d := d) hB (h2q3k1lAdSm b)
    (m3init [r0, side, w] μ r) r (Set.Subset.refl _) hpre
  have e0 : (m3init [r0, side, w] μ r).σ =
      ⟨frame ([(r0 : ℤ), (side : ℤ), (w : ℤ)]), μ⟩ := by
    rw [m3init_σ]; rfl
  rw [e0] at hpre'
  refine IEnds.seq _ hpre' ?_ (by omega)
  rintro σ' r' ⟨rfl, hr'⟩
  have hσ : ∀ x, s.σ.loc x = (s.ρ x : ℤ) := fun x => rfl
  obtain ⟨hsf, hrd, hh⟩ := Cn.iends_ite (r := r') (Cn.eq (v 1) (k 1)) hB hσ ⟨trivial, h1B⟩
  have hcall : ∀ p (hC : ∀ r'', s.r ⊆ r'' →
      IMeets lim P p (d+1) ((h2q3k1lAdArgs.map (slEv s.ρ)).map (fun z : ℕ => (z : ℤ))) s.μ r'' T1 R),
      IEnds lim P d (.call p h2q3k1lAdArgs 0) s.σ r' (smCost (h2q3k1lE b) (h2q3k1lAdSm b)
        (m3init [r0, side, w] μ r)+410+T1-smCost (h2q3k1lE b) (h2q3k1lAdSm b)
        (m3init [r0, side, w] μ r)-(Cond.cost (Cn.eq (v 1) (k 1)).cond+1))
        (fun σ' r' => R (σ'.loc 0) σ'.mem r') := by
    intro p hC
    have h400 := h2q3k1lAd_args_cost
    refine IEnds.call (args := h2q3k1lAdArgs)
      (vals := (h2q3k1lAdArgs.map (slEv s.ρ)).map (fun z : ℕ => (z : ℤ))) (T' := T1) (R := R)
      (hC r' hr') (fun e he => (slEsr (r := r') hσ hB e (hargs e he)).1) ?_
      (fun e he => (slEsr (r := r') hσ hB e (hargs e he)).2.2) hd ?_ ?_
    · rw [List.map_map]
      refine List.map_congr_left fun e he => ?_
      simp only [Function.comp]
      exact (slEsr (r := r') hσ hB e (hargs e he)).2.1
    · simp only [Cn.cond, Cond.cost, Expr.cost]
      omega
    · intro ret μ' r'' h
      simpa using h
  refine IEnds.ite hsf hrd (fun ht => ?_) (fun ht => ?_) (by simp [Cn.cond, Cond.cost, Expr.cost]; omega)
  · have : s.ρ 1 = 1 := by
      have := hh.mp ht
      simp only [Cn.b, slEv] at this
      exact of_decide_eq_true this
    exact hcall _ (hC1 this)
  · have : s.ρ 1 ≠ 1 := by
      intro h1
      apply ht
      apply hh.mpr
      simp [Cn.b, slEv, h1]
    exact hcall _ (hC0 this)

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1bSwNum` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F1b `dict`, sweep: word-size facts of the layout
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The word facts the sweep needs, from `2^(7n+5) ≤ word` and `Std`. -/
theorem h2q3k1l_numfacts {lim : Limits} (hS : Std lim) {n : ℕ}
    (hW : (2 : ℤ)^(7*n+5) ≤ lim.word) :
    (((n+2 : ℕ) : ℤ) ≤ lim.word) ∧
    (((2^n+1+2^(n+2) : ℕ) : ℤ) ≤ lim.word) ∧
    (∀ i < n, ((2^i : ℕ) : ℤ)*(2 : ℤ)^(2*n+1) ≤ lim.word) ∧
    (∀ i < n, ((4^i : ℕ) : ℤ)*(2 : ℤ)^(2*n+1) ≤ lim.word) ∧
    ((4 : ℤ)*(2 : ℤ)^(2*n+1) ≤ lim.word) ∧
    (((2^n : ℕ) : ℤ) ≤ lim.word) ∧ (((4^n : ℕ) : ℤ) ≤ lim.word) ∧
    (∀ Mo : ℕ, Mo ≤ 4^n+4 → 4*((4^n : ℕ) : ℤ)+4*(Mo : ℤ)+16 ≤ lim.word) ∧
    (∀ j ≤ 2*n+2, ((2^j : ℕ) : ℤ) ≤ lim.word) ∧
    (∀ j ≤ n, ((4^j : ℕ) : ℤ) ≤ lim.word) := by
  have h100 := hS.const_le
  have p2 : ∀ a b : ℕ, a ≤ b → (2 : ℤ)^a ≤ 2^b := fun a b h =>
    pow_le_pow_right₀ (by norm_num) h
  have hp : ∀ m : ℕ, m ≤ 7*n+5 → ((2^m : ℕ) : ℤ) ≤ lim.word := fun m hm => by
    have := p2 m _ hm
    push_cast
    exact this.trans hW
  have e4 : ∀ i : ℕ, ((4^i : ℕ) : ℤ) = (2 : ℤ)^(2*i) := fun i => by
    push_cast; rw [pow_mul]; norm_num
  have mulp : ∀ a b : ℕ, (2 : ℤ)^a*2^b = 2^(a+b) := fun a b => (pow_add _ _ _).symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := hp (n+2) (by omega)
    have h1 : n+2 ≤ 2^(n+2) := (Nat.lt_two_pow_self).le
    exact (by exact_mod_cast h1 : ((n+2 : ℕ) : ℤ) ≤ ((2^(n+2) : ℕ) : ℤ)).trans this
  · have h1 : 2^n+1+2^(n+2) ≤ 2^(7*n+5) := by
      have a : 1 ≤ 2^n := Nat.one_le_two_pow
      have b : 2^(n+2) ≤ 2^(7*n+4) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have c : 2^n+1 ≤ 2^(7*n+4) := Nat.pow_lt_pow_right (by norm_num) (by omega)
      have d : 2^(7*n+5) = 2*2^(7*n+4) := by rw [pow_succ]; ring
      omega
    exact (by exact_mod_cast h1 : ((2^n+1+2^(n+2) : ℕ) : ℤ) ≤ ((2^(7*n+5) : ℕ) : ℤ)).trans
      (hp _ le_rfl)
  · intro i hi
    push_cast
    rw [mulp]
    exact (p2 _ _ (by omega)).trans hW
  · intro i hi
    rw [e4, mulp]
    exact (p2 _ _ (by omega)).trans hW
  · have : (4 : ℤ) = 2^2 := by norm_num
    rw [this, mulp]
    exact (p2 _ _ (by omega)).trans hW
  · exact hp n (by omega)
  · have h1 : 4^n = 2^(2*n) := by rw [pow_mul]; norm_num
    rw [h1]; exact hp (2*n) (by omega)
  · intro Mo hMo
    have h1 : 4^n = 2^(2*n) := by rw [pow_mul]; norm_num
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      have : Mo ≤ 5 := by simpa using hMo
      have h6 : (Mo : ℤ) ≤ 5 := by exact_mod_cast this
      simp only [pow_zero, Nat.cast_one]
      linarith
    · have h2 : 2^(2*n+5) ≤ 2^(7*n+5) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3 : 2^(2*n+5) = 32*4^n := by rw [pow_add, h1]; ring
      have h4 : 4 ≤ 4^n := by
        calc 4 = 4^1 := by norm_num
          _ ≤ 4^n := Nat.pow_le_pow_right (by norm_num) hn
      have key : 32*4^n ≤ 2^(7*n+5) := h3 ▸ h2
      have : (4*4^n+4*Mo+16 : ℕ) ≤ 2^(7*n+5) := by
        generalize 4^n = T at *
        generalize 2^(7*n+5) = Wv at *
        omega
      have h5 : ((4*4^n+4*Mo+16 : ℕ) : ℤ) ≤ ((2^(7*n+5) : ℕ) : ℤ) := by exact_mod_cast this
      push_cast at h5
      exact h5.trans (by exact_mod_cast hW)
  · intro j hj
    exact hp j (by omega)
  · intro j hj
    rw [e4]
    exact (p2 _ _ (by omega)).trans hW

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1bSwCode` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F1b `dict`, sweep: the code facts of the library
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem h2q3k1lSwLib_length (b : ℕ) (ad hf : Stmt) : (h2q3k1lSwLib b ad hf).length = 58 := by
  simp [h2q3k1lSwLib]

/-- The code facts of the sweep library, in the form the legacy lemmas want. -/
structure H2q3k1lSwCode (P : Program) (b : ℕ) (firstNormal : Bool) : Prop where
  he : P[h2q3k1lPEntry b firstNormal]? = some (selectorHighPreparedDictionaryScheduleBody b (h2q3k1lPRun b firstNormal))
  hRun : P[h2q3k1lPRun b firstNormal]? = some (selectorHighDictionaryScheduleBody ((h2q3k1lPStage b) firstNormal) ((h2q3k1lPStage b) (!firstNormal)))
  hLimit : P[b]? = some (selectorHighDictionaryOrientedLimitTablesBody (b+1) (b+2))
  hNormal : P[b+1]? = some (selectorHighDictionaryLimitTablesBody (b+3))
  hOpposite : P[b+2]? = some (selectorHighDictionaryLimitTablesBody (b+4))
  hNormalSlab : P[b+3]? = some (selectorHighDictionaryLimitSlabBody (b+5))
  hOppositeSlab : P[b+4]? = some (selectorHighDictionaryLimitSlabBody (b+6))
  hNormalRow : P[b+5]? = some (selectorHighDictionaryLimitRowWithRadicesBody 4 3)
  hOppositeRow : P[b+6]? = some (selectorHighDictionaryLimitRowWithRadicesBody 3 4)
  hStageCode : ∀ c : Bool, P[(h2q3k1lPStage b) c]? = some (selectorHighDictionaryPlannedLayerBody (b+23) ((h2q3k1lPPacked b) c))
  hPackedCode : ∀ c : Bool, P[(h2q3k1lPPacked b) c]? = some (selectorHighDictionaryPackedLayerBody ((h2q3k1lPLayer b) c) (b+21))
  hLayerCode : ∀ c : Bool, P[(h2q3k1lPLayer b) c]? = some (walshDenseSweepBody ((h2q3k1lPGuard b) c))
  hGuardCode : ∀ c : Bool, P[(h2q3k1lPGuard b) c]? = some (selectorHighDictionaryGuardedJobBody ((h2q3k1lPJob b) c) (b+22))
  hJobCode : ∀ c : Bool, P[(h2q3k1lPJob b) c]? = some (selectorHighDictionaryLayerJobBody c ((h2q3k1lPFiber b) c))
  hFiberCode : ∀ c : Bool, P[(h2q3k1lPFiber b) c]? = some (if c then selectorHighNormalFiberBody ((h2q3k1lPCoord b) c) else selectorHighOppositeFiberBody ((h2q3k1lPCoord b) c))
  hCoordCode : ∀ c : Bool, P[(h2q3k1lPCoord b) c]? = some (if c then selectorHighNormalCoordinateBody else selectorHighOppositeCoordinateBody)
  hTilePack : P[b+21]? = some selectorPackTileOperandBody
  hFill : P[b+22]? = some oracleOneFillBody
  hPlan : P[b+23]? = some (selectorHighDictionaryPlanSweepBody (b+24))
  hRow : P[b+24]? = some (selectorHighDictionaryPlanRowBody (b+25) (b+26) (b+27))
  hRanked : P[b+25]? = some (selectorHighZetaRankedLinksBody (b+31) (b+34) (b+41))
  hMark : P[b+26]? = some (selectorHighDictionaryMarkBody (b+28))
  hMap : P[b+27]? = some (selectorHighDictionaryGuardedPackBody (b+28) (b+30))
  hClass : P[b+28]? = some (selectorHighOwnerScanBody (b+29))
  hTest : P[b+29]? = some selectorHighDictionaryDigitAcceptBody
  hPointer : P[b+30]? = some selectorHighDictionaryPackPointerBody
  hl : P[b+31]? = some (selectorHighZetaBlockLocateBody (b+32))
  hLookup : P[b+32]? = some (selectorMaskLookupBody (b+33))
  hs : P[b+33]? = some selectorMaskLookupStepBody
  hd : P[b+34]? = some (selectorHighZetaDecodeKeyBody (b+35) (b+40))
  hDecode : P[b+35]? = some (selectorHighOwnerCatalogDecodeBody (b+36))
  hDigit : P[b+36]? = some (selectorHighOwnerCatalogDigitBody (b+37))
  hDiv : P[b+37]? = some (selectorNatDivmodBody (b+38) (b+39))
  hm : P[b+38]? = some emodBody
  hq : P[b+39]? = some exactQuotientBody
  hMerge : P[b+40]? = some selectorHighZetaParentDigitsBody
  hLinkRow : P[b+41]? = some (selectorHighDictionaryRecordAdapterBody (b+42))
  hRecord : P[b+42]? = some (selectorHighDictionaryRecordBody (b+43) (b+49))
  hChildren : P[b+43]? = some (selectorHighZetaChildKeysBody (b+44))
  hChild : P[b+44]? = some (selectorHighZetaChildKeyBody (b+45))
  hKey : P[b+45]? = some (selectorHighZetaCompactKeyBody (b+46) (b+47))
  hCompact : P[b+46]? = some selectorHighZetaDigitCompactBody
  hPair : P[b+47]? = some (selectorHighZetaPackKeyBody (b+48))
  hPack : P[b+48]? = some selectorHighZetaPackDigitsBody
  hLinks : P[b+49]? = some (selectorHighZetaLinksBody (b+50))
  hRankLookup : P[b+50]? = some selectorHighZetaRankLookupBody

theorem H2q3k1lSwCode.of_installed {P : Program} {b : ℕ} {ad hf : Stmt}
    (h : Installed P b (h2q3k1lSwLib b ad hf)) (firstNormal : Bool) : H2q3k1lSwCode P b firstNormal := by
  have hc : ∀ i (hi : i < 58), P[b+i]? = (h2q3k1lSwLib b ad hf)[i]? := fun i hi =>
    h i (by simpa [h2q3k1lSwLib] using hi)
  exact ⟨by cases firstNormal; exacts [hc 54 (by decide), hc 55 (by decide)],
    by cases firstNormal; exacts [hc 51 (by decide), hc 52 (by decide)],
    hc 0 (by decide),
    hc 1 (by decide),
    hc 2 (by decide),
    hc 3 (by decide),
    hc 4 (by decide),
    hc 5 (by decide),
    hc 6 (by decide),
    fun c => by cases c; exacts [hc 7 (by decide), hc 8 (by decide)],
    fun c => by cases c; exacts [hc 9 (by decide), hc 10 (by decide)],
    fun c => by cases c; exacts [hc 11 (by decide), hc 12 (by decide)],
    fun c => by cases c; exacts [hc 13 (by decide), hc 14 (by decide)],
    fun c => by cases c; exacts [hc 15 (by decide), hc 16 (by decide)],
    fun c => by cases c; exacts [hc 17 (by decide), hc 18 (by decide)],
    fun c => by cases c; exacts [hc 19 (by decide), hc 20 (by decide)],
    hc 21 (by decide),
    hc 22 (by decide),
    hc 23 (by decide),
    hc 24 (by decide),
    hc 25 (by decide),
    hc 26 (by decide),
    hc 27 (by decide),
    hc 28 (by decide),
    hc 29 (by decide),
    hc 30 (by decide),
    hc 31 (by decide),
    hc 32 (by decide),
    hc 33 (by decide),
    hc 34 (by decide),
    hc 35 (by decide),
    hc 36 (by decide),
    hc 37 (by decide),
    hc 38 (by decide),
    hc 39 (by decide),
    hc 40 (by decide),
    hc 41 (by decide),
    hc 42 (by decide),
    hc 43 (by decide),
    hc 44 (by decide),
    hc 45 (by decide),
    hc 46 (by decide),
    hc 47 (by decide),
    hc 48 (by decide),
    hc 49 (by decide),
    hc 50 (by decide)⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1bSwRun` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F1b `dict`, sweep: the legacy call as an initialized procedure

`h2q3k1l_sw_run`: the entry body of the prepared dictionary schedule (one per `firstNormal`)
called on the generic layout, as an `IMeets` (`selectorHighPreparedDictionarySchedule_meets` with
`oracleLightHighPreparedCappedDictionarySchedule_initialized`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem h2q3k1l_log (n : ℕ) : Nat.log 2 (4^n+1) ≤ 2*n+1 := by
  have h1 : 1 ≤ 4^n := Nat.one_le_pow _ _ (by norm_num)
  have h2 : 4^n+1 < 2^(2*n+2) := by
    have : 2^(2*n+2) = 4*4^n := by rw [pow_add, pow_mul]; norm_num; ring
    omega
  have := Nat.log_lt_of_lt_pow (by omega) h2
  omega

open Classical in
theorem h2q3k1l_sw_run {G : Type} {n : ℕ} {lim : Limits} {P : Program} {d b : ℕ} {μ : ℕ → ℤ}
    {live : Set ℤ} {ad hf : Stmt}
    (sites : G → Finset (Fin n)) (cap : G → ℕ) (fn : Bool)
    {offsets cut levels bits V slot ctx keys p2 p4 powers maskTape labelTape decoded mask digits
      fiberLimits outputLimits arena rows marks maps expanded fr w : ℕ}
    (hI : Installed P b (h2q3k1lSwLib b ad hf)) (hStd : Std lim) (hDepth : d+12 < lim.depth)
    (hW : (2 : ℤ)^(7*n+5) ≤ lim.word) (hcut : cut ≤ n) (hlev : levels = n+2) (hbits : bits = 2*n+1)
    (hV : V = 4^n)
    (hslot : slot = w) (hctx : ctx = w+1) (hkeys : keys = w+3) (hp2 : p2 = w+11) (hp4 : p4 = p2+n)
    (hpw : powers = p4+n) (hmt : maskTape = powers+(2*n+2)) (hlt : labelTape = maskTape+n)
    (hdec : decoded = labelTape+n) (hmask : mask = decoded+n) (hdig : digits = mask+n)
    (hfl : fiberLimits = digits+(n+1)) (hol : outputLimits = fiberLimits+n*n)
    (hhdr : outputLimits+n*n ≤ arena)
    (hrows : rows = arena+(∑ code, alignedMaskBlockSize sites cap code)*(n+1))
    (hmarks : marks = rows+5*(∑ code, alignedMaskBlockSize sites cap code))
    (hmaps : maps = marks+(∑ code, alignedMaskBlockSize sites cap code))
    (hexp : expanded = maps+(∑ code, alignedMaskBlockSize sites cap code))
    (hfr : fr = expanded+5*(∑ code, alignedMaskBlockSize sites cap code))
    (hspace : fr+(2*n+4) ≤ lim.space)
    (hoff : offsets+(2^Fintype.card (Fin n)+1) ≤ w)
    (hOffsets : ∀ code : Fin (2^Fintype.card (Fin n)+1), μ (offsets+code.val) =
      ((alignedBlockOffsets (alignedMaskBlockSize sites cap)).get code : ℤ))
    (hPw : Seg μ powers (powList 2 (2*n+2))) (hP2 : Seg μ p2 (powList 2 n))
    (hP4 : Seg μ p4 (powList 4 n)) (hContext : μ ctx = (rows : ℤ) ∧ μ (ctx+1) = (marks : ℤ))
    (raw : (∀ i : Fin n, Fin (selectorHighDictionaryRawRadix (if i.val < cut then fn else !fn))) → ℤ)
    (B : ℤ) (hB : 0 ≤ B) (hRaw : ∀ u, |raw u| ≤ B) (hBW : B*3^(n+1) ≤ lim.word)
    (hArena : ∀ j : Fin (∑ code, alignedMaskBlockSize sites cap code), μ (arena+j.val) =
      selectorHighDictionaryStageValue sites cap (fun i : Fin n => if i.val < cut then fn else !fn)
        raw 0 ((alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl).symm j))
    (rA : oracleLightDenseSpan live arena ((∑ code, alignedMaskBlockSize sites cap code : ℕ) : ℤ))
    (rO : oracleLightDenseSpan live offsets ((2^Fintype.card (Fin n)+1 : ℕ) : ℤ))
    (rPl : oracleLightDenseSpan live powers levels) (rPb : oracleLightDenseSpan live powers bits)
    (r2 : oracleLightDenseSpan live p2 n) (r4 : oracleLightDenseSpan live p4 n)
    (rC : oracleLightDenseSpan live ctx 2) :
    IMeets lim P (h2q3k1lPEntry b fn) d
      (selectorHighDictionaryScheduleArgs n (∑ code, alignedMaskBlockSize sites cap code) levels
        (2^Fintype.card (Fin n)) offsets powers slot p2 p4 fr bits maskTape labelTape decoded mask
        digits keys arena fiberLimits rows outputLimits marks maps expanded ctx cut ++
        [(fn.toNat : ℤ)]) μ live
      (selectorHighDictionaryOrientedLimitTablesTime n +
        selectorHighDictionaryScheduleTime n (∑ code, alignedMaskBlockSize sites cap code) levels
          V bits + 60)
      (fun ret μ' r' => ((ret = 0 ∧
        (∀ j : Fin (∑ code, alignedMaskBlockSize sites cap code),
          μ' (arena+(∑ code, alignedMaskBlockSize sites cap code)*n+j.val) =
            selectorHighDictionaryCanonicalValue (fun i : Fin n => if i.val < cut then fn else !fn)
              raw Finset.univ ((alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl).symm j).val) ∧
        ∀ y, y < w → μ' y = μ y) ∧ live ⊆ r' ∧
        oracleLightDenseSpan r' arena ((∑ code, alignedMaskBlockSize sites cap code)*(n+1) : ℕ))) := by
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  obtain ⟨nLev, nFit, nP2, nP4, nRad, nMask, nLab, nEm, nPow, nPow4⟩ := h2q3k1l_numfacts hStd hW
  have hlog : Nat.log 2 (V+1) ≤ 2*n+1 := by rw [hV]; exact h2q3k1l_log n
  have hDepth : d+11 < lim.depth := by omega
  have hSlot : slot < lim.space := by omega
  have hPowers : powers+levels ≤ lim.space := by omega
  have hLevels : (levels : ℤ) ≤ lim.word := by rw [hlev]; exact nLev
  have hBinary : 2^Fintype.card (Fin n)+1 < 2^levels := by rw [hcard, hlev, Nat.pow_add]; have h := @Nat.one_le_two_pow n; omega
  have hFit : ((2^Fintype.card (Fin n)+1+2^levels : ℕ) : ℤ) ≤ lim.word := by rw [hcard, hlev]; exact nFit
  have hPowSearch : ∀ i < levels, μ (powers+i) = ((2^i : ℕ) : ℤ) := fun i hi => selectorHighDictionaryRawPowers_read hPw i (by omega)
  have hPlaces2 : ∀ i < n, Emod.Pre lim (2^i) V fr := fun i hi => ⟨Nat.one_le_two_pow, hStd.space_le, by
    have h4 : 2^i ≤ 4^n := (Nat.pow_le_pow_left (by norm_num) i).trans (Nat.pow_le_pow_right (by norm_num) hi.le)
    rw [hV]; exact nEm (2^i) (by omega), by omega⟩
  have hPlaces4 : ∀ i < n, Emod.Pre lim (4^i) V fr := fun i hi => ⟨Nat.one_le_pow _ _ (by norm_num), hStd.space_le, by
    have h4 : 4^i ≤ 4^n := Nat.pow_le_pow_right (by norm_num) hi.le
    rw [hV]; exact nEm (4^i) (by omega), by omega⟩
  have hRadix2 : Emod.Pre lim 2 V fr := ⟨by norm_num, hStd.space_le, by
    have : 1 ≤ 4^n := Nat.one_le_pow _ _ (by norm_num)
    rw [hV]; exact nEm 2 (by omega), by omega⟩
  have hRadix4 : Emod.Pre lim 4 V fr := ⟨by norm_num, hStd.space_le, by
    have : 1 ≤ 4^n := Nat.one_le_pow _ _ (by norm_num)
    rw [hV]; exact nEm 4 (by omega), by omega⟩
  have hPlace2Word : ∀ i < n, ((2^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word := fun i hi => by rw [hbits]; exact nP2 i hi
  have hPlace4Word : ∀ i < n, ((4^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word := fun i hi => by rw [hbits]; exact nP4 i hi
  have hRadixWord : (4 : ℤ)*(2 : ℤ)^bits ≤ lim.word := by rw [hbits]; exact nRad
  have hPow : Seg μ powers (powList 2 bits) := by rw [hbits]; exact selectorHighDictionaryRawPowers_prefix hPw (by omega)
  have hRegion : powers+bits ≤ fr := by omega
  have hPlaces2Fit : p2+n ≤ fr := by omega
  have hPlaces4Fit : p4+n ≤ fr := by omega
  have hMaskTapeFit : maskTape+n ≤ fr := by omega
  have hLabelTapeFit : labelTape+n ≤ fr := by omega
  have hDecoded : decoded+n ≤ fr := by omega
  have hMaskPowers : Apart maskTape n powers bits := by unfold Apart; omega
  have hLabelsPowers : Apart labelTape n powers bits := by unfold Apart; omega
  have hMaskPlaces2 : Apart maskTape n p2 n := by unfold Apart; omega
  have hMaskPlaces4 : Apart maskTape n p4 n := by unfold Apart; omega
  have hLabelsPlaces4 : Apart labelTape n p4 n := by unfold Apart; omega
  have hLabelsMask : Apart labelTape n maskTape n := by unfold Apart; omega
  have hDecodedMask : Apart decoded n maskTape n := by unfold Apart; omega
  have hDecodedLabels : Apart decoded n labelTape n := by unfold Apart; omega
  have hData2 : ∀ i < n, μ (p2+i) = ((2^i : ℕ) : ℤ) := fun i hi => selectorHighDictionaryRawPowers_read hP2 i hi
  have hData4 : ∀ i < n, μ (p4+i) = ((4^i : ℕ) : ℤ) := fun i hi => selectorHighDictionaryRawPowers_read hP4 i hi
  have hSlotPow : Outside powers bits slot := by unfold Outside; omega
  have hSlotP2 : Outside p2 n slot := by unfold Outside; omega
  have hSlotP4 : Outside p4 n slot := by unfold Outside; omega
  have hMask : mask+n ≤ lim.space := by omega
  have hDigits : digits+n+1 ≤ lim.space := by omega
  have hKeys : keys+8 ≤ lim.space := by omega
  have hDst : rows+5*(∑ code, alignedMaskBlockSize sites cap code) ≤ fr := by omega
  have hSmall : (8 : ℤ) ≤ lim.word := by have := hStd.const_le; linarith
  have hMaskCap : ((2^n : ℕ) : ℤ) ≤ lim.word := nMask
  have hLabelCap : ((4^n : ℕ) : ℤ) ≤ lim.word := nLab
  have hSep : Apart mask n digits (n+1) := by unfold Apart; omega
  have hMaskRaw : Apart mask n decoded n := by unfold Apart; omega
  have hDigitsRaw : Apart digits (n+1) decoded n := by unfold Apart; omega
  have hKeysRaw : Apart keys 8 decoded n := by unfold Apart; omega
  have hKeysMask : Apart keys 8 mask n := by unfold Apart; omega
  have hKeysDigits : Apart keys 8 digits (n+1) := by unfold Apart; omega
  have hDstKeys : Apart rows (5*(∑ code, alignedMaskBlockSize sites cap code)) keys 8 := by unfold Apart; omega
  have hDstRaw : Apart rows (5*(∑ code, alignedMaskBlockSize sites cap code)) decoded n := by unfold Apart; omega
  have hOff : offsets+(2^Fintype.card (Fin n)+1) ≤ fr := by omega
  have hDstOff : Apart rows (5*(∑ code, alignedMaskBlockSize sites cap code)) offsets (2^Fintype.card (Fin n)) := by unfold Apart; omega
  have hMaskOff : Apart mask n offsets (2^Fintype.card (Fin n)) := by unfold Apart; omega
  have hDigitsOff : Apart digits (n+1) offsets (2^Fintype.card (Fin n)) := by unfold Apart; omega
  have hKeysOff : Apart keys 8 offsets (2^Fintype.card (Fin n)) := by unfold Apart; omega
  have hRawOff : Apart decoded n offsets (2^Fintype.card (Fin n)) := by unfold Apart; omega
  have hMaskTapeOff : Apart maskTape n offsets (2^Fintype.card (Fin n)) := by unfold Apart; omega
  have hLabelTapeOff : Apart labelTape n offsets (2^Fintype.card (Fin n)) := by unfold Apart; omega
  have hSlotOff : Outside offsets (2^Fintype.card (Fin n)) slot := by unfold Outside; omega
  have hOffsets : ∀ code : Fin (2^Fintype.card (Fin n)+1), μ (offsets+code.val) = ((alignedBlockOffsets (alignedMaskBlockSize sites cap)).get code : ℤ) := hOffsets
  have hFiberLimits : fiberLimits+n*n ≤ fr := by omega
  have hOutputLimits : outputLimits+n*n ≤ fr := by omega
  have hCtx : ctx+2 ≤ fr := by omega
  have hCut : cut ≤ n := by omega
  have hLimitApart : Apart fiberLimits (n*n) outputLimits (n*n) := by unfold Apart; omega
  have hContext : μ ctx = (rows : ℤ) ∧ μ (ctx+1) = (marks : ℤ) := hContext
  have hCode := H2q3k1lSwCode.of_installed (ad := ad) (hf := hf) hI fn
  have hArenaE : arena+(∑ code, alignedMaskBlockSize sites cap code)*(n+1) ≤ fr := by omega
  have hMarksE : marks+(∑ code, alignedMaskBlockSize sites cap code) ≤ fr := by omega
  have hMapsE : maps+(∑ code, alignedMaskBlockSize sites cap code) ≤ fr := by omega
  have hExpE : expanded+5*(∑ code, alignedMaskBlockSize sites cap code) ≤ fr := by omega
  have hRM : Apart rows (5*(∑ code, alignedMaskBlockSize sites cap code)) marks (∑ code, alignedMaskBlockSize sites cap code) := by unfold Apart; omega
  have hRP : Apart rows (5*(∑ code, alignedMaskBlockSize sites cap code)) maps (∑ code, alignedMaskBlockSize sites cap code) := by unfold Apart; omega
  have hMP : Apart marks (∑ code, alignedMaskBlockSize sites cap code) maps (∑ code, alignedMaskBlockSize sites cap code) := by unfold Apart; omega
  have hER : Apart expanded (5*(∑ code, alignedMaskBlockSize sites cap code)) rows (5*(∑ code, alignedMaskBlockSize sites cap code)) := by unfold Apart; omega
  have hEM : Apart expanded (5*(∑ code, alignedMaskBlockSize sites cap code)) marks (∑ code, alignedMaskBlockSize sites cap code) := by unfold Apart; omega
  have hEP : Apart expanded (5*(∑ code, alignedMaskBlockSize sites cap code)) maps (∑ code, alignedMaskBlockSize sites cap code) := by unfold Apart; omega
  have hEC : Apart expanded (5*(∑ code, alignedMaskBlockSize sites cap code)) ctx 2 := by unfold Apart; omega
  have hEA : Apart expanded (5*(∑ code, alignedMaskBlockSize sites cap code)) arena ((∑ code, alignedMaskBlockSize sites cap code)*(n+1)) := by unfold Apart; omega
  have hPA : Apart maps (∑ code, alignedMaskBlockSize sites cap code) arena ((∑ code, alignedMaskBlockSize sites cap code)*(n+1)) := by unfold Apart; omega
  have hScratchPlan : ∀ x, (fr ≤ x ∨ x = slot ∨ ¬ Outside maskTape n x ∨ ¬ Outside labelTape n x ∨
      ¬ Outside decoded n x ∨ ¬ Outside mask n x ∨ ¬ Outside digits (n+1) x ∨ ¬ Outside keys 8 x) →
      Outside rows (5*(∑ code, alignedMaskBlockSize sites cap code)) x ∧ Outside marks (∑ code, alignedMaskBlockSize sites cap code) x ∧ Outside maps (∑ code, alignedMaskBlockSize sites cap code) x := by
    intro x hx; unfold Outside at *; omega
  have hScratch : ∀ x, ((fr ≤ x ∨ x = slot ∨ ¬ Outside maskTape n x ∨ ¬ Outside labelTape n x ∨
      ¬ Outside decoded n x ∨ ¬ Outside mask n x ∨ ¬ Outside digits (n+1) x ∨ ¬ Outside keys 8 x) ∨
      ¬ Outside rows (5*(∑ code, alignedMaskBlockSize sites cap code)) x ∨ ¬ Outside marks (∑ code, alignedMaskBlockSize sites cap code) x ∨ ¬ Outside maps (∑ code, alignedMaskBlockSize sites cap code) x ∨
      ¬ Outside expanded (5*(∑ code, alignedMaskBlockSize sites cap code)) x) → Outside arena ((∑ code, alignedMaskBlockSize sites cap code)*(n+1)) x := by
    intro x hx; unfold Outside at *; omega
  have hStatic : ∀ x, (¬ Outside powers bits x ∨ ¬ Outside powers levels x ∨ ¬ Outside p2 n x ∨
      ¬ Outside p4 n x ∨ ¬ Outside offsets (2^Fintype.card (Fin n)+1) x ∨
      ¬ Outside fiberLimits (n*n) x ∨ ¬ Outside outputLimits (n*n) x ∨ ¬ Outside ctx 2 x) →
      Outside arena ((∑ code, alignedMaskBlockSize sites cap code)*(n+1)) x ∧ ¬ ((fr ≤ x ∨ x = slot ∨ ¬ Outside maskTape n x ∨
        ¬ Outside labelTape n x ∨ ¬ Outside decoded n x ∨ ¬ Outside mask n x ∨
        ¬ Outside digits (n+1) x ∨ ¬ Outside keys 8 x) ∨
        ¬ Outside rows (5*(∑ code, alignedMaskBlockSize sites cap code)) x ∨ ¬ Outside marks (∑ code, alignedMaskBlockSize sites cap code) x ∨ ¬ Outside maps (∑ code, alignedMaskBlockSize sites cap code) x ∨
        ¬ Outside expanded (5*(∑ code, alignedMaskBlockSize sites cap code)) x) := by
    intro x hx; unfold Outside at *; omega
  have hLimitKeep : ∀ x, (¬ Outside powers bits x ∨ ¬ Outside powers levels x ∨ ¬ Outside p2 n x ∨
      ¬ Outside p4 n x ∨ ¬ Outside offsets (2^Fintype.card (Fin n)+1) x ∨
      ¬ Outside ctx 2 x ∨ ¬ Outside arena (∑ code, alignedMaskBlockSize sites cap code) x) →
      Outside fiberLimits (n*n) x ∧ Outside outputLimits (n*n) x := by
    intro x hx; unfold Outside at *; omega
  have hV4 : 4^n ≤ V := by rw [hV]
  have hBits : 2*n+1 ≤ bits := by omega
  have hBW' : B*3^(n+1) ≤ lim.word := hBW
  have hMeets := selectorHighPreparedDictionarySchedule_meets
      (d := d) (μ := μ) (lim := lim) (P := P) (n := n) (offsets := offsets) (cut := cut)
      (levels := levels) (bits := bits) (V := V) (slot := slot) (ctx := ctx) (keys := keys) (p2 := p2)
      (p4 := p4) (powers := powers) (maskTape := maskTape) (labelTape := labelTape)
      (decoded := decoded) (mask := mask) (digits := digits) (fiberLimits := fiberLimits)
      (outputLimits := outputLimits) (arena := arena) (rows := rows) (marks := marks)
      (maps := maps) (expanded := expanded) (fr := fr)
      (entry := h2q3k1lPEntry b fn) (pRun := h2q3k1lPRun b fn) (pLimit := b) (pNormal := b+1)
      (pOpposite := b+2) (pSlabNormal := b+3) (pSlabOpposite := b+4) (pNormalRow := b+5)
      (pOppositeRow := b+6) (pPlan := b+23) (pRow := b+24) (pRanked := b+25) (pMark := b+26)
      (pMap := b+27) (pClass := b+28) (pTest := b+29) (pPointer := b+30) (pLocate := b+31)
      (pLookup := b+32) (pStep := b+33) (pDecode := b+34) (pDigit := b+35) (pDiv := b+36)
      (pMod := b+37) (pQuot := b+38) (pMerge := b+40) (pLinkRow := b+41) (pRecord := b+42)
      (pChildren := b+43) (pChild := b+44) (pKey := b+45) (pCompact := b+46) (pPair := b+47)
      (pPack := b+48) (pLinks := b+49) (pRankLookup := b+50) (pRank := b+39)
      sites cap fn (h2q3k1lPStage b) (h2q3k1lPPacked b) (h2q3k1lPLayer b)
      (h2q3k1lPGuard b) (h2q3k1lPJob b) (h2q3k1lPFiber b) (h2q3k1lPCoord b) (b+21) (b+22)
      hCode.he hCode.hRun hCode.hLimit hCode.hNormal hCode.hOpposite hCode.hNormalSlab hCode.hOppositeSlab hCode.hNormalRow hCode.hOppositeRow hCode.hStageCode hCode.hPackedCode hCode.hLayerCode hCode.hGuardCode hCode.hJobCode hCode.hFiberCode hCode.hCoordCode hCode.hTilePack hCode.hFill hCode.hPlan hCode.hRow hCode.hRanked hCode.hMark hCode.hMap hCode.hClass hCode.hTest hCode.hPointer hCode.hl hCode.hLookup hCode.hs hCode.hd hCode.hDecode hCode.hDigit hCode.hDiv hCode.hm hCode.hq hCode.hMerge hCode.hLinkRow hCode.hRecord hCode.hChildren hCode.hChild hCode.hKey hCode.hCompact hCode.hPair hCode.hPack hCode.hLinks hCode.hRankLookup
      hDepth hSlot hPowers hLevels hBinary hFit hPowSearch hPlaces2 hPlaces4 hRadix2 hRadix4 hPlace2Word hPlace4Word hRadixWord hPow hRegion hPlaces2Fit hPlaces4Fit hMaskTapeFit hLabelTapeFit hDecoded hMaskPowers hLabelsPowers hMaskPlaces2 hMaskPlaces4 hLabelsPlaces4 hLabelsMask hDecodedMask hDecodedLabels hData2 hData4 hSlotPow hSlotP2 hSlotP4 hMask hDigits hKeys hDst hSmall hMaskCap hLabelCap hSep hMaskRaw hDigitsRaw hKeysRaw hKeysMask hKeysDigits hDstKeys hDstRaw hOff hDstOff hMaskOff hDigitsOff hKeysOff hRawOff hMaskTapeOff hLabelTapeOff hSlotOff hOffsets hFiberLimits hOutputLimits hCtx hCut hLimitApart hContext
  dsimp only at hMeets
  have hM := hMeets raw B hB hRaw hBW hArenaE hMarksE hMapsE hExpE hRM hRP hMP hER hEM hEP hEC hEA hPA hScratchPlan hScratch hStatic hLimitKeep hV4 hBits hArena
  refine (IMeets.of_meets (r := live)
    (Rl := fun μ' r' => live ⊆ r' ∧ oracleLightDenseSpan r' arena ((∑ code, alignedMaskBlockSize sites cap code)*(n+1) : ℕ)) hM ?_).mono
    le_rfl ?_
  · intro body out t hb hExec
    rw [hCode.he, Option.some.injEq] at hb
    subst hb
    have hInit := oracleLightHighPreparedCappedDictionarySchedule_initialized (out := out) (t := t)
      (ready := live) (d := d) (μ := μ) (lim := lim) (P := P) (n := n) (offsets := offsets) (cut := cut)
      (levels := levels) (bits := bits) (V := V) (slot := slot) (ctx := ctx) (keys := keys) (p2 := p2)
      (p4 := p4) (powers := powers) (maskTape := maskTape) (labelTape := labelTape)
      (decoded := decoded) (mask := mask) (digits := digits) (fiberLimits := fiberLimits)
      (outputLimits := outputLimits) (arena := arena) (rows := rows) (marks := marks)
      (maps := maps) (expanded := expanded) (fr := fr)
      (pRun := h2q3k1lPRun b fn) (pLimit := b) (pNormal := b+1)
      (pOpposite := b+2) (pSlabNormal := b+3) (pSlabOpposite := b+4) (pNormalRow := b+5)
      (pOppositeRow := b+6) (pPlan := b+23) (pRow := b+24) (pRanked := b+25) (pMark := b+26)
      (pMap := b+27) (pClass := b+28) (pTest := b+29) (pPointer := b+30) (pLocate := b+31)
      (pLookup := b+32) (pStep := b+33) (pDecode := b+34) (pDigit := b+35) (pDiv := b+36)
      (pMod := b+37) (pQuot := b+38) (pMerge := b+40) (pLinkRow := b+41) (pRecord := b+42)
      (pChildren := b+43) (pChild := b+44) (pKey := b+45) (pCompact := b+46) (pPair := b+47)
      (pPack := b+48) (pLinks := b+49) (pRankLookup := b+50) (pRank := b+39)
      sites cap fn (h2q3k1lPStage b) (h2q3k1lPPacked b) (h2q3k1lPLayer b)
      (h2q3k1lPGuard b) (h2q3k1lPJob b) (h2q3k1lPFiber b) (h2q3k1lPCoord b) (b+21) (b+22)
      hCode.hRun hCode.hLimit hCode.hNormal hCode.hOpposite hCode.hNormalSlab hCode.hOppositeSlab hCode.hNormalRow hCode.hOppositeRow hCode.hStageCode hCode.hPackedCode hCode.hLayerCode hCode.hGuardCode hCode.hJobCode hCode.hFiberCode hCode.hCoordCode hCode.hTilePack hCode.hFill hCode.hPlan hCode.hRow hCode.hRanked hCode.hMark hCode.hMap hCode.hClass hCode.hTest hCode.hPointer hCode.hl hCode.hLookup hCode.hs hCode.hd hCode.hDecode hCode.hDigit hCode.hDiv hCode.hm hCode.hq hCode.hMerge hCode.hLinkRow hCode.hRecord hCode.hChildren hCode.hChild hCode.hKey hCode.hCompact hCode.hPair hCode.hPack hCode.hLinks hCode.hRankLookup
      hDepth hSlot hPowers hLevels hBinary hFit hPowSearch hPlaces2 hPlaces4 hRadix2 hRadix4 hPlace2Word hPlace4Word hRadixWord hPow hRegion hPlaces2Fit hPlaces4Fit hMaskTapeFit hLabelTapeFit hDecoded hMaskPowers hLabelsPowers hMaskPlaces2 hMaskPlaces4 hLabelsPlaces4 hLabelsMask hDecodedMask hDecodedLabels hData2 hData4 hSlotPow hSlotP2 hSlotP4 hMask hDigits hKeys hDst hSmall hMaskCap hLabelCap hSep hMaskRaw hDigitsRaw hKeysRaw hKeysMask hKeysDigits hDstKeys hDstRaw hOff hDstOff hMaskOff hDigitsOff hKeysOff hRawOff hMaskTapeOff hLabelTapeOff hSlotOff hOffsets hFiberLimits hOutputLimits hCtx hCut hLimitApart hContext
    dsimp only at hInit
    obtain ⟨final, hIx, hSp⟩ := hInit raw B hB hRaw hBW hArenaE hMarksE hMapsE hExpE hRM hRP hMP hER hEM hEP hEC hEA hPA hScratchPlan hScratch hStatic hLimitKeep hV4 hBits hArena rA rO rPl rPb r2 r4 rC hExec
    exact ⟨final, hIx, hIx.keeps, hSp⟩
  · rintro ret μ' r' ⟨⟨hr0, hv, hk⟩, hsub, hsp⟩
    refine ⟨⟨hr0, hv, fun y hy => hk y ?_ ?_ ?_ ?_⟩, hsub, hsp⟩ 
    · unfold Outside; omega
    · intro hs; unfold Outside at hs; omega
    · unfold Outside; omega
    · unfold Outside; omega

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1bSwAdSw` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F1b `dict`, sweep: the adapter on a generic layout

`h2q3k1l_ad_sweep`: the adapter at `b+56`, with the legacy entry run (`h2q3k1l_sw_run`) after the
prefix. Everything is over an abstract site family; the specialization is in `SwSpec`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The registers of the prefix as the arguments of the legacy entry. -/
theorem h2q3k1l_ad_vals (b S cnt off w r0 rw dsc side : ℕ) (μ : ℕ → ℤ) (r : Set ℤ)
    (hm1 : μ (r0+1) = rw) (hm2 : μ (rw+2) = dsc) (hm3 : μ dsc = S) (hm4 : μ (r0+6) = cnt)
    (hm5 : μ (r0+4) = off) (hside : side ≤ 1) :
    (h2q3k1lAdArgs.map (slEv (smRun (h2q3k1lE b) (h2q3k1lAdSm b) (m3init [r0, side, w] μ r)).ρ)).map
      (fun z : ℕ => (z : ℤ)) =
    selectorHighDictionaryScheduleArgs S cnt (S+2) (2^S) off (h2q3k1lPw w S) w (h2q3k1lP2 w)
      (h2q3k1lP4 w S) (h2q3k1lFr w S cnt) (2*S+1) (h2q3k1lMt w S) (h2q3k1lLt w S)
      (h2q3k1lDec w S) (h2q3k1lMask w S) (h2q3k1lDig w S) (w+3) (h2q3k1bArena w S)
      (h2q3k1lFl w S) (h2q3k1lRows w S cnt) (h2q3k1lOl w S) (h2q3k1lMarks w S cnt)
      (h2q3k1lMaps w S cnt) (h2q3k1lExp w S cnt) (w+1) (S/2) ++ [((1-side : ℕ) : ℤ)] := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
    a20, a21, a22, a23⟩ := h2q3k1lAd_regs b S cnt off w r0 rw dsc side μ r hm1 hm2 hm3 hm4 hm5
  simp only [h2q3k1lAdArgs, selectorHighDictionaryScheduleArgs, List.map_cons, List.map_nil, slEv,
    a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
    a20, a21, a22, a23, List.cons_append, List.nil_append]
  rw [show S+S+1 = 2*S+1 by omega]

open Classical in
/-- The adapter on a generic layout. -/
theorem h2q3k1l_ad_sweep {G : Type} {n : ℕ} {lim : Limits} {P : Program} {d b : ℕ} {μ : ℕ → ℤ}
    {live : Set ℤ} (sites : G → Finset (Fin n)) (cap : G → ℕ) (fn : Bool) {r0 rw dsc off w L : ℕ}
    (hI : Installed P b (h2q3k1lSwLib b (h2q3k1lAd b) h2q3k1lHalf)) (hStd : Std lim)
    (hDepth : d+13 < lim.depth) (hW : (2 : ℤ)^(7*n+5) ≤ lim.word) (hL : n = 2*L)
    (hm1 : μ (r0+1) = rw) (hm2 : μ (rw+2) = dsc) (hm3 : μ dsc = n)
    (hm4 : μ (r0+6) = (∑ code, alignedMaskBlockSize sites cap code : ℕ)) (hm5 : μ (r0+4) = off)
    (l1 : (r0 : ℤ)+1 ∈ live) (l2 : (rw : ℤ)+2 ∈ live) (l3 : (dsc : ℤ) ∈ live)
    (l4 : (r0 : ℤ)+6 ∈ live) (l5 : (r0 : ℤ)+4 ∈ live)
    (s1 : r0+1 < lim.space) (s2 : rw+2 < lim.space) (s3 : dsc < lim.space)
    (s4 : r0+6 < lim.space) (s5 : r0+4 < lim.space)
    (hspace : h2q3k1lFr w n (∑ code, alignedMaskBlockSize sites cap code)+(2*n+4) ≤ lim.space)
    (hoff : off+(2^Fintype.card (Fin n)+1) ≤ w) (hr0 : r0+6 ≤ w) (hrw : rw+2 ≤ w) (hdsc : dsc ≤ w)
    (hOffsets : ∀ code : Fin (2^Fintype.card (Fin n)+1), μ (off+code.val) =
      ((alignedBlockOffsets (alignedMaskBlockSize sites cap)).get code : ℤ))
    (raw : (∀ i : Fin n, Fin (selectorHighDictionaryRawRadix (if i.val < L then fn else !fn))) → ℤ)
    (B : ℤ) (hB : 0 ≤ B) (hRaw : ∀ u, |raw u| ≤ B) (hBW : B*3^(n+1) ≤ lim.word)
    (hArena : ∀ j : Fin (∑ code, alignedMaskBlockSize sites cap code), μ (h2q3k1bArena w n+j.val) =
      selectorHighDictionaryStageValue sites cap (fun i : Fin n => if i.val < L then fn else !fn)
        raw 0 ((alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl).symm j))
    (rA : oracleLightDenseSpan live (h2q3k1bArena w n)
      ((∑ code, alignedMaskBlockSize sites cap code : ℕ) : ℤ))
    (rO : oracleLightDenseSpan live off ((2^Fintype.card (Fin n)+1 : ℕ) : ℤ)) :
    IMeets lim P (b+56) d [(r0 : ℤ), (((!fn).toNat : ℕ) : ℤ), (w : ℤ)] μ live
      (smCost (h2q3k1lE b) (h2q3k1lAdSm b) (m3init [r0, (!fn).toNat, w] μ live)+410+
        (selectorHighDictionaryOrientedLimitTablesTime n +
          selectorHighDictionaryScheduleTime n (∑ code, alignedMaskBlockSize sites cap code) (n+2)
            (4^n) (2*n+1) + 60))
      (fun ret μ' r' => ((ret = 0 ∧
        (∀ j : Fin (∑ code, alignedMaskBlockSize sites cap code),
          μ' (h2q3k1bArena w n+(∑ code, alignedMaskBlockSize sites cap code)*n+j.val) =
            selectorHighDictionaryCanonicalValue (fun i : Fin n => if i.val < L then fn else !fn)
              raw Finset.univ ((alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl).symm j).val) ∧
        ∀ y, y < w → μ' y = μ y) ∧ live ⊆ r' ∧
        oracleLightDenseSpan r' (h2q3k1bArena w n)
          ((∑ code, alignedMaskBlockSize sites cap code)*(n+1) : ℕ))) := by
  have hsp := hStd.space_le
  have hw100 := hStd.const_le
  obtain ⟨nLev, nFit, nP2, nP4, nRad, nMask, nLab, nEm, nPow, nPow4⟩ := h2q3k1l_numfacts hStd hW
  have hlen : (h2q3k1lSwLib b (h2q3k1lAd b) h2q3k1lHalf).length = 58 := h2q3k1lSwLib_length _ _ _
  have hP56 : P[b+56]? = some (h2q3k1lAd b) := hI 56 (by omega)
  have hP57 : P[b+57]? = some h2q3k1lHalf := hI 57 (by omega)
  have hPm : P[b+53]? = some powTableBody := hI 53 (by omega)
  have hside1 : (!fn).toNat ≤ 1 := by cases fn <;> decide
  have hsq : (n+8)*(n+8) = n*n+16*n+64 := by ring
  have hsp2 := hspace
  simp only [h2q3k1lFr, h2q3k1lExp, h2q3k1lMaps, h2q3k1lMarks, h2q3k1lRows, h2q3k1bArena,
    h2q3k1lSq, pow_two] at hsp2
  obtain ⟨B0, hB0def⟩ : ∃ B0 : ℕ, B0 = lim.word.toNat := ⟨_, rfl⟩
  have hB0 : (B0 : ℤ) ≤ lim.word := by omega
  have hsB : lim.space ≤ B0 := by omega
  have hpre := h2q3k1lAd_ok (lim := lim) (P := P) (d := d) (b := b) (B := B0) (S := n) (L := L)
    (cnt := ∑ code, alignedMaskBlockSize sites cap code) (off := off) (w := w) (r0 := r0) (rw := rw)
    (dsc := dsc) (side := (!fn).toNat) (μ := μ) (r := live) hm1 hm2 hm3 hm4 hm5 hL hB0 hsp
    (by omega) l1 l2 l3 l4 l5 s1 s2 s3 s4 s5 (b1 := by omega) (b2 := by omega)
    (hfit := by omega) (h5c := by omega) (hcs := by omega) (hS8 := by omega) (h16 := by omega)
    (hfs := by omega) (hPm := hPm) (hPh := hP57)
    (hpow2 := fun j hj => nPow j (by omega)) (hpow4 := fun j hj => nPow4 j (by omega))
    (hpow2' := fun j hj => nPow j (by omega)) (hSw := by have := nPow n (by omega); simpa using this.trans' (by exact_mod_cast Nat.lt_two_pow_self.le))
    (hBL := by omega)
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
    a20, a21, a22, a23⟩ := h2q3k1lAd_regs b n (∑ code, alignedMaskBlockSize sites cap code) off w r0
      rw dsc (!fn).toNat μ live hm1 hm2 hm3 hm4 hm5
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := h2q3k1lAd_mem b n (∑ code, alignedMaskBlockSize sites cap code)
    off w r0 rw dsc (!fn).toNat μ live hm1 hm2 hm3 hm4 hm5
  have hlive := h2q3k1lAd_live b n (∑ code, alignedMaskBlockSize sites cap code)
    off w r0 rw dsc (!fn).toNat μ live hm1 hm2 hm3 hm4 hm5
  have hargs : ∀ e ∈ h2q3k1lAdArgs, slRok (smRun (h2q3k1lE b) (h2q3k1lAdSm b)
      (m3init [r0, (!fn).toNat, w] μ live)).ρ B0 e := by
    intro e he
    simp only [h2q3k1lAdArgs, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
      rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [slRok, slEv, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
      a17, a18, a19, a20, a21, a22, a23, h2q3k1lP2, h2q3k1lP4, h2q3k1lPw, h2q3k1lMt,
      h2q3k1lLt, h2q3k1lDec, h2q3k1lMask, h2q3k1lDig, h2q3k1lFl, h2q3k1lOl, h2q3k1bArena,
      h2q3k1lRows, h2q3k1lMarks, h2q3k1lMaps, h2q3k1lExp, h2q3k1lFr, h2q3k1lSq] <;>
    first | omega | skip
  have hnn : ∀ i < n, True := fun _ _ => trivial
  have hv := h2q3k1l_ad_vals b n (∑ code, alignedMaskBlockSize sites cap code) off w r0 rw dsc
    (!fn).toNat μ live hm1 hm2 hm3 hm4 hm5 hside1
  have hHalf : n/2 = L := by omega
  have hOne : (1 - (!fn).toNat : ℕ) = fn.toNat := by cases fn <;> rfl
  rw [hHalf, hOne] at hv
  have hEntry : ∀ r', (smRun (h2q3k1lE b) (h2q3k1lAdSm b) (m3init [r0, (!fn).toNat, w] μ live)).r ⊆ r' →
      IMeets lim P (h2q3k1lPEntry b fn) (d+1)
        ((h2q3k1lAdArgs.map (slEv (smRun (h2q3k1lE b) (h2q3k1lAdSm b)
          (m3init [r0, (!fn).toNat, w] μ live)).ρ)).map (fun z : ℕ => (z : ℤ)))
        (smRun (h2q3k1lE b) (h2q3k1lAdSm b) (m3init [r0, (!fn).toNat, w] μ live)).μ r'
        (selectorHighDictionaryOrientedLimitTablesTime n +
          selectorHighDictionaryScheduleTime n (∑ code, alignedMaskBlockSize sites cap code) (n+2)
            (4^n) (2*n+1) + 60)
        (fun ret μ' r'' => ((ret = 0 ∧
          (∀ j : Fin (∑ code, alignedMaskBlockSize sites cap code),
            μ' (h2q3k1bArena w n+(∑ code, alignedMaskBlockSize sites cap code)*n+j.val) =
              selectorHighDictionaryCanonicalValue (fun i : Fin n => if i.val < L then fn else !fn)
                raw Finset.univ ((alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl).symm j).val) ∧
          ∀ y, y < w → μ' y = μ y) ∧ live ⊆ r'' ∧
          oracleLightDenseSpan r'' (h2q3k1bArena w n)
            ((∑ code, alignedMaskBlockSize sites cap code)*(n+1) : ℕ))) := by
    intro r' hr'
    rw [hv]
    have hpw : ∀ i < 2*n+2, (smRun (h2q3k1lE b) (h2q3k1lAdSm b)
        (m3init [r0, (!fn).toNat, w] μ live)).μ (h2q3k1lPw w n+i) = ((2^i : ℕ) : ℤ) := c4
    have hls : live ⊆ (smRun (h2q3k1lE b) (h2q3k1lAdSm b)
        (m3init [r0, (!fn).toNat, w] μ live)).r := by
      rw [hlive]; intro z hz; exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inl hz))))
    have hLr : live ⊆ r' := hls.trans hr'
    have hsub : ∀ z, (z < w ∨ w+13+4*n ≤ z) → (smRun (h2q3k1lE b) (h2q3k1lAdSm b)
        (m3init [r0, (!fn).toNat, w] μ live)).μ z = μ z := c1
    have hAr : w+13+4*n ≤ h2q3k1bArena w n := by
      simp only [h2q3k1bArena, pow_two]; omega
    have h := h2q3k1l_sw_run (lim := lim) (P := P) (d := d+1) (b := b)
      (μ := (smRun (h2q3k1lE b) (h2q3k1lAdSm b) (m3init [r0, (!fn).toNat, w] μ live)).μ)
      (live := r') (ad := h2q3k1lAd b) (hf := h2q3k1lHalf) sites cap fn
      (offsets := off) (cut := L) (levels := n+2) (bits := 2*n+1) (V := 4^n) (slot := w)
      (ctx := w+1) (keys := w+3) (p2 := h2q3k1lP2 w) (p4 := h2q3k1lP4 w n)
      (powers := h2q3k1lPw w n) (maskTape := h2q3k1lMt w n) (labelTape := h2q3k1lLt w n)
      (decoded := h2q3k1lDec w n) (mask := h2q3k1lMask w n) (digits := h2q3k1lDig w n)
      (fiberLimits := h2q3k1lFl w n) (outputLimits := h2q3k1lOl w n) (arena := h2q3k1bArena w n)
      (rows := h2q3k1lRows w n (∑ code, alignedMaskBlockSize sites cap code))
      (marks := h2q3k1lMarks w n (∑ code, alignedMaskBlockSize sites cap code))
      (maps := h2q3k1lMaps w n (∑ code, alignedMaskBlockSize sites cap code))
      (expanded := h2q3k1lExp w n (∑ code, alignedMaskBlockSize sites cap code))
      (fr := h2q3k1lFr w n (∑ code, alignedMaskBlockSize sites cap code)) (w := w)
      hI hStd (by omega) hW (by omega) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (by simp only [h2q3k1lOl, h2q3k1lFl, h2q3k1lDig, h2q3k1lMask, h2q3k1lDec, h2q3k1lLt,
          h2q3k1lMt, h2q3k1lPw, h2q3k1lP4, h2q3k1lP2, h2q3k1bArena, h2q3k1lSq]; omega)
      rfl rfl rfl rfl rfl hspace hoff
      (hOffsets := fun code => by
        rw [hsub _ (Or.inl (by have := code.2; simp only [Fintype.card_fin] at this ⊢; omega))]
        exact hOffsets code)
      (hPw := fun i hi => by
        rw [length_powList] at hi; rw [c4 i hi]; simp [powList])
      (hP2 := fun i hi => by
        rw [length_powList] at hi; rw [c2 i hi]; simp [powList])
      (hP4 := fun i hi => by
        rw [length_powList] at hi; rw [c3 i hi]; simp [powList])
      (hContext := ⟨c5, c6⟩) (raw := raw) (B := B) (hB := hB) (hRaw := hRaw)
      (hBW := hBW)
      (hArena := fun j => by
        rw [hsub _ (Or.inr (by omega))]; exact hArena j)
      (rA := fun i h0 h1 => hr' (hls (rA i h0 h1)))
      (rO := fun i h0 h1 => hr' (hls (rO i h0 h1)))
      (rPl := fun i h0 h1 => hr' (by
        rw [hlive]
        refine Or.inr (Or.inr (Or.inr ⟨by omega, by push_cast at h1 ⊢; omega⟩))))
      (rPb := fun i h0 h1 => hr' (by
        rw [hlive]
        refine Or.inr (Or.inr (Or.inr ⟨by omega, by push_cast at h1 ⊢; omega⟩))))
      (r2 := fun i h0 h1 => hr' (by
        rw [hlive]
        refine Or.inr (Or.inr (Or.inl (Or.inl (Or.inr ⟨by omega, by push_cast at h1 ⊢; omega⟩))))))
      (r4 := fun i h0 h1 => hr' (by
        rw [hlive]
        refine Or.inr (Or.inr (Or.inl (Or.inr ⟨by omega, by push_cast at h1 ⊢; omega⟩)))))
      (rC := fun i h0 h1 => by
        have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl
        · rw [show ((w+1:ℕ):ℤ)+0 = ((w+1:ℕ):ℤ) by ring]
          exact hr' (by rw [hlive]; exact Or.inr (Or.inl rfl))
        · rw [show ((w+1:ℕ):ℤ)+1 = ((w+2:ℕ):ℤ) by push_cast; ring]
          exact hr' (by rw [hlive]; exact Or.inl rfl))
    simp only [Fintype.card_fin] at h
    refine h.mono le_rfl ?_
    rintro ret μ' r'' ⟨⟨h1, h2, h3⟩, h4, h5⟩
    exact ⟨⟨h1, h2, fun y hy => (h3 y hy).trans (hsub y (Or.inl hy))⟩, hLr.trans h4, h5⟩
  refine h2q3k1l_ad_imeets hP56 hB0 (by omega) (by omega) hpre hargs ?_ ?_
  · intro h r' hr'
    cases fn
    · exact hEntry r' hr'
    · exact absurd (h.symm.trans a1) (by decide)
  · intro h r' hr'
    cases fn
    · exact absurd (a1.trans rfl) h
    · exact hEntry r' hr'

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1bSwClk` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F1b `dict`, sweep: the clock
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The cost of the adapter prefix. -/
theorem h2q3k1lAd_cost (b S cnt off w r0 rw dsc side : ℕ) (μ : ℕ → ℤ) (r : Set ℤ)
    (hm1 : μ (r0+1) = rw) (hm2 : μ (rw+2) = dsc) (hm3 : μ dsc = S) (hm4 : μ (r0+6) = cnt)
    (hm5 : μ (r0+4) = off) :
    smCost (h2q3k1lE b) (h2q3k1lAdSm b) (m3init [r0, side, w] μ r) ≤ 100*S+1000 := by
  simp [h2q3k1lAdSm, smCost, Sm.cost, smRun, Sm.step, slEv, m3init, Function.update_apply,
    h2q3k1lE_O, h2q3k1lE_Mf, h2q3k1lE, hm1, hm2, hm3, hm4, hm5, Expr.cost, powTableTime]
  omega

/-- The clock of the sweep. -/
theorem h2q3k1l_clock (n cnt P : ℕ) (hP : P ≤ 100*n+1000) :
    P+410+(selectorHighDictionaryOrientedLimitTablesTime n +
      selectorHighDictionaryScheduleTime n cnt (n+2) (4^n) (2*n+1) + 60) ≤
      20000*((cnt+1)*(n+1)^4) := by
  rw [selectorHighDictionaryScheduleTime_eq]
  have hlog := h2q3k1l_log n
  unfold selectorHighDictionaryOrientedLimitTablesTime selectorHighDictionaryLimitTablesTime
    selectorHighDictionaryLimitSlabTime selectorHighDictionaryLimitRowTime
  have h1 : n ≤ (n+1)^4 := by nlinarith [Nat.zero_le n, pow_pos (Nat.succ_pos n) 4, Nat.le_self_pow (by norm_num : 4 ≠ 0) (n+1)]
  have h2 : n*n ≤ (n+1)^4 := by nlinarith [Nat.zero_le n]
  have h3 : n*n*n ≤ (n+1)^4 := by nlinarith [Nat.zero_le n]
  have h0 : 1 ≤ (n+1)^4 := Nat.one_le_pow _ _ (by omega)
  have hl : 172*Nat.log 2 (4^n+1) ≤ 172*(2*n+1) := Nat.mul_le_mul_left _ hlog
  have e1 : n*(cnt*(n*(172*Nat.log 2 (4^n+1)+116*(2*n+1)+1510)+70*(n+2)+2455)+275)+20 ≤
      n*(cnt*(n*(172*(2*n+1)+116*(2*n+1)+1510)+70*(n+2)+2455)+275)+20 := by gcongr
  have e2 : n*(cnt*(n*(172*(2*n+1)+116*(2*n+1)+1510)+70*(n+2)+2455)+275)+20 =
      cnt*(576*(n*n*n)+1868*(n*n)+2595*n)+275*n+20 := by ring
  have e3 : cnt*(576*(n*n*n)+1868*(n*n)+2595*n) ≤ cnt*(5039*(n+1)^4) := by
    apply Nat.mul_le_mul_left; omega
  have e4 : 20000*((cnt+1)*(n+1)^4) = 20000*(cnt*(n+1)^4)+20000*(n+1)^4 := by ring
  nlinarith
end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1bSwSpec` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F1b `dict`, sweep: the specification from the record

`h2q3k1bl_sweep_spec`: the sweep spec for the installed library, by the adapter under restricted
limits and the restriction tool.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2q3k1bl_fit (S cnt : ℕ) : 16*((S+8)^2)+cnt*(S+1)+12*cnt+(2*S+4) ≤
    64*(cnt+1)*(S+8)^2+4096*(S+8)^2 := by
  have e1 : (S+8)^2 = S^2+16*S+64 := by ring
  have h1 : S+1 ≤ (S+8)^2 := by omega
  have h2 : 12 ≤ (S+8)^2 := by omega
  have h3 : 2*S+4 ≤ (S+8)^2 := by omega
  have h4 : cnt*(S+1) ≤ cnt*(S+8)^2 := Nat.mul_le_mul_left _ h1
  have h5 : 12*cnt ≤ (S+8)^2*cnt := Nat.mul_le_mul_right _ h2
  have h6 : 64 ≤ (S+8)^2 := by omega
  linarith only [h3,h4,h5,h6,Nat.zero_le (cnt*(S+8)^2)]

open Classical in
theorem h2q3k1bl_sweep_spec (Q : H2MDictReq) (ps : PlanStage) (A : H2Q3K1bAddr) (P : Program)
    (b : ℕ) (hA : A.sweep = b+56)
    (hI : Installed P b (h2q3k1lSwLib b (h2q3k1lAd b) h2q3k1lHalf)) :
    H2Q3K1bSweepSpec Q ps 20000 A P := by
  intro lim d x _ hp hn source plan bb hbb mem₀ mem live₀ live o right operand B w hRec hStd hd hOp
    hBW hfr hws hW hmem hlive hspan hvals
  obtain ⟨f1, f2, f3, f4, f5, g1, g2, g3, l1, l2, l3, l4, l5, hoffle, hoffsp, hoffval, hs1, hsp4,
    hcnt, hmono, hpos⟩ := h2q3k1bl_rec_facts hRec
  have hWord : (2 : ℤ)^(7*h2QSites x hp+5) ≤ lim.word := by
    have := h2q3kw_pow_le_W x hp hs1 hsp4
    exact (by exact_mod_cast this : (2 : ℤ)^(7*h2QSites x hp+5) ≤ (h2Q3KW x : ℤ)).trans hW
  have hv : ∀ z < w, mem z = mem₀ z := hmem
  have hcnt' : (∑ code, alignedMaskBlockSize (h2Q3KTSites o.D o.e) o.D.cap code) = o.D.count := hcnt
  have hSL : h2QSites x hp = 2*(mid x hp+outer x hp) := by simp only [h2QSites]; omega
  have hspw : (lim.space : ℤ) ≤ lim.word := hStd.space_le
  have hStd' : Std (h2Q3KLim lim (w+h2Q3KColWs o.D)) :=
    ⟨by
      show (((w+h2Q3KColWs o.D : ℕ)) : ℤ) ≤ lim.word
      exact (by exact_mod_cast hws : ((w+h2Q3KColWs o.D : ℕ) : ℤ) ≤ lim.space).trans hspw,
     hStd.const_le⟩
  have hfit := h2q3k1bl_fit (h2QSites x hp) o.D.count
  have hm1 : mem (o.r₀+1) = o.rw := by rw [hv _ (by omega)]; exact f1
  have hm2 : mem (o.rw+2) = o.dsc := by rw [hv _ (by omega)]; exact f2
  have hm3 : mem o.dsc = h2QSites x hp := by rw [hv _ (by omega)]; exact f3
  have hm4 : mem (o.r₀+6) = ((∑ code, alignedMaskBlockSize (h2Q3KTSites o.D o.e) o.D.cap code : ℕ) : ℤ) := by
    rw [hv _ (by omega)]; exact f4
  have hm5 : mem (o.r₀+4) = o.offT := by rw [hv _ (by omega)]; exact f5
  have hlsp : (h2Q3KLim lim (w+h2Q3KColWs o.D)).space = w+h2Q3KColWs o.D := rfl
  have h := h2q3k1l_ad_sweep (lim := h2Q3KLim lim (w+h2Q3KColWs o.D)) (P := P) (d := d) (b := b)
    (μ := mem) (live := live) (h2Q3KTSites o.D o.e) o.D.cap (!right) (r0 := o.r₀) (rw := o.rw)
    (dsc := o.dsc) (off := o.offT) (w := w) (L := mid x hp+outer x hp) hI hStd' (by simp only [h2Q3KLim]; omega)
    (by exact hWord) hSL hm1 hm2 hm3 hm4 hm5
    (by have := hlive l1; push_cast at this; exact this)
    (by have := hlive l2; push_cast at this; exact this) (hlive l3)
    (by have := hlive l4; push_cast at this; exact this)
    (by have := hlive l5; push_cast at this; exact this)
    (by rw [hlsp]; omega) (by rw [hlsp]; omega) (by rw [hlsp]; omega) (by rw [hlsp]; omega)
    (by rw [hlsp]; omega)
    (by rw [hlsp, hcnt']; simp only [h2q3k1lFr, h2q3k1lExp, h2q3k1lMaps, h2q3k1lMarks, h2q3k1lRows,
          h2q3k1bArena, pow_two]; unfold h2Q3KColWs; simp only [pow_two] at hfit ⊢; omega)
    (by simp only [Fintype.card_fin]; omega) (by omega) (by omega) (by omega)
    (fun code => by
      rw [hv _ (by have := code.2; simp only [Fintype.card_fin] at this; omega)]
      exact hoffval code)
    (h2q3k1bRaw right operand) (B : ℤ) (by positivity) (fun u => hOp _)
    (by
      have h3 : B*3^(h2QSites x hp+1) ≤ (B+1)*16^(h2QSites x hp+1) :=
        Nat.mul_le_mul (Nat.le_succ B) (Nat.pow_le_pow_left (by norm_num) _)
      exact (by exact_mod_cast h3 : ((B : ℤ))*3^(h2QSites x hp+1) ≤ (((B+1)*16^(h2QSites x hp+1) : ℕ) : ℤ)).trans hBW)
    (fun j => hvals j)
    (fun i h0 h1 => hspan i h0 h1)
    (fun i h0 h1 => hlive (hoffsp i h0 (by simpa using h1)))
  have hT := h2q3k1l_clock (h2QSites x hp) o.D.count _ (h2q3k1lAd_cost b (h2QSites x hp) _ o.offT w o.r₀ o.rw o.dsc
    (!(!right)).toNat mem live hm1 hm2 hm3 (by rw [hm4]) hm5)
  rw [← hA] at h
  have e : (((!(!right)).toNat : ℕ) : ℤ) = if right then 1 else 0 := by cases right <;> rfl
  rw [e] at h
  refine (h2Q3K_imeets_restrict hws h).mono ?_ ?_
  · rw [hcnt']; exact hT
  · rintro ret μ' r' ⟨⟨⟨-, hv, hf⟩, hl, hs⟩, hout⟩
    have hN : (fun i : Fin (mid x hp + outer x hp + (mid x hp + outer x hp)) =>
        if (i : ℕ) < mid x hp + outer x hp then !right else !!right) =
        selectorHighDictionaryHalfNormal (mid x hp + outer x hp) !right := by
      funext i
      simp only [selectorHighDictionaryHalfNormal, selectorHighDictionaryLimitNormal]
    refine ⟨fun y hy => ?_, hl, ?_, fun j => ?_⟩
    · rcases hy with hy | hy
      · exact hf y hy
      · exact hout y hy
    · intro i h0 h1
      have h2 := hs ((h2Q3KTCount o.D o.e : ℕ) * (h2QSites x hp : ℕ) + i) (by positivity) (by
        simp only [h2Q3KTCount] at h1 ⊢; push_cast at h1 ⊢; nlinarith)
      rw [add_assoc]
      exact h2
    · have := hv j
      convert this using 3
      all_goals rfl


/-- (K1b-b) The sweep sub-part. -/
theorem h2Q3K1b_sweep_done : type_of% @h2Q3K1b_sweep := by
  intro Q ps
  refine ⟨20000, ⟨{ lib := fun A => h2q3k1lSwLib (A.sweep-56) (h2q3k1lAd (A.sweep-56)) h2q3k1lHalf
                    len := 58
                    hlen := fun A => h2q3k1lSwLib_length _ _ _
                    ent := ![56]
                    spec := ?_ }⟩⟩
  intro A P base hown hI _
  have hb : A.sweep = base + 56 := by simpa using hown 0
  have hb' : A.sweep - 56 = base := by omega
  rw [hb'] at hI
  exact h2q3k1bl_sweep_spec Q ps A P base hb hI

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1bTop` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F1b `dict`: proof of `h2Q3K1b_top`

The top body from the two sub-specs: seed call, sweep call, copy tail.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- A call of register arguments, from an `IMeets` of the callee. -/
theorem h2q3k1bl_call {lim : Limits} {P : Program} {d p x : ℕ} {σ : State} {r : Set ℤ} {T' : ℕ}
    {args : List Expr} {vals : List ℤ} {R : ℤ → (ℕ → ℤ) → Set ℤ → Prop}
    (hp : IMeets lim P p (d+1) vals σ.mem r T' R) (hreg : ∀ e ∈ args, ∃ i, e = v i)
    (hv : args.map (·.val σ) = vals) (hd : d < lim.depth) :
    IEnds lim P d (.call p args x) σ r ((args.map Expr.cost).sum+2+T') fun σ' r' =>
      (∀ y, y ≠ x → σ'.loc y = σ.loc y) ∧ ∃ ret, R ret σ'.mem r' := by
  refine IEnds.call hp (fun e he => ?_) hv (fun e he => ?_) hd le_rfl ?_
  · obtain ⟨i, rfl⟩ := hreg e he; trivial
  · obtain ⟨i, rfl⟩ := hreg e he; trivial
  · intro ret μ' r' hR
    exact ⟨fun y hy => by simp [Function.update_apply, hy], ret, hR⟩

open Classical in
theorem h2q3k1bl_top_spec (Q : H2MDictReq) (ps : PlanStage) (cs cw : ℕ) (A : H2Q3KAddr)
    (A1 : H2Q3K1bAddr) (P : Program) (hop : A1.oper = A.oper)
    (hb : P[A.dict]? = some (h2q3k1bBody A1.seed A1.sweep))
    (hS : H2Q3K1bSeedSpec Q ps cs A1 P) (hW : H2Q3K1bSweepSpec Q ps cw A1 P) :
    H2Q3KDictSpec Q ps (cs+cw+300) A P := by
  intro lim d x _ hp hn source plan bb hbb mem live o right operand B oc ctx fuel dst w run hRec hStd
    hd hSeg hSpan hfr hOp hrun hctx hB hBW hocdst hdstw hws hWd
  have hOp' := hOp
  rw [← hop] at hOp'
  have hseed := hS lim (d+1) hn source plan bb hbb mem live o right operand B oc ctx fuel w run hRec
    hStd (by omega) hSeg hSpan hfr hOp' hrun hctx hB hBW (by omega) hws hWd
  refine IMeets.of_body hb ?_
  rw [h2q3k1bBody_eq]
  obtain ⟨f1, f2, f3, f4, f5, g1, g2, g3, l1, l2, l3, l4, l5, hoffle, hoffsp, hoffval, hs1, hsp4,
    hcnt, hmono, hpos⟩ := h2q3k1bl_rec_facts hRec
  have hcnt' : (∑ code, alignedMaskBlockSize (h2Q3KTSites o.D o.e) o.D.cap code) = o.D.count := hcnt
  have hspw : (lim.space : ℤ) ≤ lim.word := hStd.space_le
  have hfit := h2q3k1bl_fit (h2QSites x hp) o.D.count
  set σ0 : State := ⟨frame [(o.r₀ : ℤ), (oc : ℤ), (if right then 1 else 0), (dst : ℤ), (w : ℤ)], mem⟩
    with hσ0
  have hc1 := h2q3k1bl_call (d := d) (x := 5) (σ := σ0) (args := [v 0, v 1, v 2, v 4])
    (vals := [(o.r₀ : ℤ), (oc : ℤ), (if right then 1 else 0), (w : ℤ)]) hseed
    (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩)
    (by simp [σ0, Expr.val, frame]) (by omega)
  set X := (o.D.count+1)*((h2QSites x hp+1)^4+fuel) with hX
  set Y := (o.D.count+1)*(h2QSites x hp+1)^4 with hY
  have hYX : Y ≤ X := Nat.mul_le_mul_left _ (by omega)
  have hXc : o.D.count+1 ≤ X := by
    have h1 : 1 ≤ (h2QSites x hp+1)^4 := Nat.one_le_pow _ _ (by omega)
    calc o.D.count+1 = (o.D.count+1)*1 := by ring
      _ ≤ X := Nat.mul_le_mul_left _ (by omega)
  have hcw : cw*Y ≤ cw*X := Nat.mul_le_mul_left _ hYX
  have hTT : (cs+cw+300)*X = cs*X + cw*X + 300*X := by ring
  have hc1' := hc1.mono (T' := 6+cs*X) (by simp [Expr.cost]) fun _ _ h => h
  refine IEnds.seq (6+cs*X) hc1' ?_ (by omega)
  rintro σ1 r1 ⟨hl1, ret1, hF1, hL1, hS1, hV1⟩
  have hmem1 : ∀ y < w, σ1.mem y = mem y := fun y hy => hF1 y (Or.inl hy)
  have hsw := hW lim (d+1) hn source plan bb hbb mem σ1.mem live r1 o right operand B w hRec hStd
    (by omega) hB hBW (by omega) hws hWd hmem1 hL1 hS1 hV1
  have hc2 := h2q3k1bl_call (d := d) (x := 5) (σ := σ1) (args := [v 0, v 2, v 4])
    (vals := [(o.r₀ : ℤ), (if right then 1 else 0), (w : ℤ)]) hsw
    (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl <;> exact ⟨_, rfl⟩)
    (by simp [Expr.val, hl1 0 (by decide), hl1 2 (by decide), hl1 4 (by decide), hσ0, frame])
    (by omega)
  have hc2' := hc2.mono (T' := 5+cw*X) (by simp [Expr.cost]; omega) fun _ _ h => h
  refine IEnds.seq (5+cw*X) hc2' ?_ (by omega)
  rintro σ2 r2 ⟨hl2, ret2, hF2, hL2, hS2, hV2⟩
  have hmem2 : ∀ y < w, σ2.mem y = mem y := fun y hy => (hF2 y (Or.inl hy)).trans (hmem1 y hy)
  have hloc : ∀ y, y ≠ 5 → σ2.loc y = σ0.loc y := fun y hy => (hl2 y hy).trans (hl1 y hy)
  have m1 : σ2.mem (o.r₀+1) = o.rw := by rw [hmem2 _ (by omega)]; exact f1
  have m2 : σ2.mem (o.rw+2) = o.dsc := by rw [hmem2 _ (by omega)]; exact f2
  have m3 : σ2.mem o.dsc = h2QSites x hp := by rw [hmem2 _ (by omega)]; exact f3
  have m6 : σ2.mem (o.r₀+6) = o.D.count := by
    rw [hmem2 _ (by omega), f4]; exact_mod_cast hcnt'
  have hlr : live ⊆ r2 := hL1.trans hL2
  have hcol : 16*((h2QSites x hp+8)*(h2QSites x hp+8))+o.D.count*h2QSites x hp+o.D.count+1 ≤ h2Q3KColWs o.D := by
    unfold h2Q3KColWs; simp only [pow_two] at hfit ⊢
    have e : o.D.count*(h2QSites x hp+1) = o.D.count*h2QSites x hp+o.D.count := by ring
    rw [e] at hfit; clear * - hfit; omega
  have htail := h2q3k1bl_tail (d := d) (P := P) (σ := σ2) (r := r2) (r0 := o.r₀) (rw := o.rw) (dsc := o.dsc)
    (S := h2QSites x hp) (cnt := o.D.count) (dst := dst) (w := w) hspw hStd.const_le
    (by rw [hloc 0 (by decide)]; simp [hσ0, frame]) (by rw [hloc 3 (by decide)]; simp [hσ0, frame])
    (by rw [hloc 4 (by decide)]; simp [hσ0, frame]) m1 m2 m3 m6 (hlr l1) (hlr l2) (hlr l3) (hlr l4)
    (by omega) (by omega) (by omega) (by omega)
    (by omega) hdstw
    (fun j hj => by
      have h1 := hS2 (j : ℤ) (by positivity) (by rw [hcnt]; exact_mod_cast hj)
      have h3 : ((w+16*((h2QSites x hp+8)*(h2QSites x hp+8))+o.D.count*h2QSites x hp+j : ℕ) : ℤ) =
          ((h2q3k1bArena w (h2QSites x hp) : ℕ) : ℤ) + (h2Q3KTCount o.D o.e : ℕ) * (h2QSites x hp : ℕ) + (j : ℤ) := by
        rw [hcnt]; simp only [h2q3k1bArena, pow_two]; push_cast; ring
      rw [h3]; exact h1)
  refine htail.mono (by omega) ?_
  rintro σ' r' ⟨hF, hV, hr, hm⟩
  refine ⟨fun y ⟨h1, h2⟩ => ?_, hlr.trans hr, fun i h0 h1 => ?_, fun j => ?_⟩
  · rw [hF y h1, hF2 y h2, hF1 y h2]
  · lift i to ℕ using h0
    have := hm i (by exact_mod_cast h1)
    push_cast at this; exact this
  · have hj : (j : ℕ) < o.D.count := j.2
    have hj' : (Fin.cast hcnt.symm j : Fin (h2Q3KTCount o.D o.e)) = ⟨j, by rw [hcnt]; exact hj⟩ := rfl
    have e1 : σ2.mem (h2q3k1bArena w (h2QSites x hp) + h2Q3KTCount o.D o.e * h2QSites x hp + j) =
        selectorHighDictionaryCanonicalValue (selectorHighDictionaryHalfNormal (mid x hp + outer x hp) !right)
          (h2q3k1bRaw right operand) Finset.univ ↑((h2q3k1bRank o.D o.e).symm (Fin.cast hcnt.symm j)) :=
      hV2 (Fin.cast hcnt.symm j)
    have e2 : σ2.mem (w+16*((h2QSites x hp+8)*(h2QSites x hp+8))+o.D.count*h2QSites x hp+j) =
        σ2.mem (h2q3k1bArena w (h2QSites x hp) + h2Q3KTCount o.D o.e * h2QSites x hp + j) := by
      rw [hcnt]; simp only [h2q3k1bArena, pow_two]
    have e3 := selectorHighDictionaryPhysicalCanonicalValue right operand
      ((h2q3k1bRank o.D o.e).symm (Fin.cast hcnt.symm j)).val
    have e4 := h2q3k1b_dictVal o.D o.e hpos right operand
      (h2Q3KTLeaf o.D o.e (Fin.cast hcnt.symm j))
    rw [hV j hj, e2, e1]
    refine e3.trans ?_
    rw [h2Q3KT_leaf_done o.D o.e hmono j, e4]
    rfl

/-- (K1b-c) The top body meets the dictionary specification. -/
theorem h2Q3K1b_top_done : type_of% @h2Q3K1b_top := by
  intro Q ps cs cw
  exact ⟨cs+cw+300, fun A A1 P hop hb hS hW => h2q3k1bl_top_spec Q ps cs cw A A1 P hop hb hS hW⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM5DecIn` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, digit library: the digit search loop of `dec`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

/-- The largest `t < b` with `t·pwv ≤ rem` (registers `1 b, 5 rem, 8 pwv, 9 dig, 10 t`). -/
def h2q3m5DecIn : Stmt :=
  Stmt.for 10 (v 1) (.ite (v 15 <' v 10 *' v 8) .skip (.set 9 (v 10)))

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3m5_decIn_iends {σ : State} {r : Set ℤ} {b rem pwv : ℕ} (hS : Std lim)
    (l1 : σ.loc 1 = b) (l5 : σ.loc 15 = rem) (l8 : σ.loc 8 = pwv) (l9 : σ.loc 9 = 0)
    (hp : 0 < pwv) (hrem : rem < b*pwv) (hbw : ((b*pwv : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d h2q3m5DecIn σ r (30*b+30) fun σ' r' =>
      (∀ x, x ≠ 9 → x ≠ 10 → σ'.loc x = σ.loc x) ∧ σ'.loc 9 = ((rem / pwv : ℕ) : ℤ) ∧
      σ'.mem = σ.mem ∧ r' = r := by
  have hw := hS.const_le
  have hq : rem / pwv < b := by
    rw [Nat.div_lt_iff_lt_mul hp]; linarith
  refine IEnds.for (fun j σ1 r1 => (∀ x, x ≠ 9 → x ≠ 10 → σ1.loc x = σ.loc x) ∧
      σ1.loc 9 = ((min (j-1) (rem / pwv) : ℕ) : ℤ) ∧ σ1.mem = σ.mem ∧ r1 = r) b 20 ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨fun x h9 h10 => by simp [Function.update_apply, h10], ?_, rfl, rfl⟩
    simp [l9]
  · rintro j σ1 r1 hj hl10 ⟨hloc, h9, hm, hr⟩
    have a5 : σ1.loc 15 = rem := by rw [hloc 15 (by omega) (by omega)]; exact l5
    have a8 : σ1.loc 8 = pwv := by rw [hloc 8 (by omega) (by omega)]; exact l8
    have hjw : ((j*pwv : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast Nat.mul_le_mul_right pwv hj.le) hbw
    have hjw' : (j : ℤ) * pwv ≤ lim.word := by exact_mod_cast hjw
    have hrw : (rem : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hrem.le) hbw
    have hjj : (j : ℤ) ≤ lim.word := by
      have : j ≤ j*pwv := Nat.le_mul_of_pos_right j hp
      exact le_trans (by exact_mod_cast this) hjw
    have hfin : ∀ y : ℕ, σ1.loc 9 = ((y : ℕ) : ℤ) → σ1.loc 9 = ((y : ℕ) : ℤ) := fun _ h => h
    refine IEnds.ite (by m5s [a5, a8, hl10, hjw'])
      (by simp [OracleNativeConditionReads, OracleNativeExpressionReads]) (fun hc => ?_) (fun hc => ?_) (by simp [Cond.cost, Expr.cost])
    · simp [Cond.Holds, Expr.val, Op.eval, a5, a8, hl10] at hc
      have : rem / pwv < j := by rw [Nat.div_lt_iff_lt_mul hp]; exact_mod_cast hc
      have e : min (j+1-1) (rem/pwv) = min (j-1) (rem/pwv) := by omega
      refine IEnds.skip ⟨hl10, fun x h9' h10' => ?_, ?_, hm, hr⟩
      · simp [Function.update_apply, h10', hloc x h9' h10']
      · simp only [Function.update_apply]; rw [if_neg (by omega), h9, e]
    · simp [Cond.Holds, Expr.val, Op.eval, a5, a8, hl10] at hc
      have : j ≤ rem / pwv := by rw [Nat.le_div_iff_mul_le hp]; exact_mod_cast hc
      have e : min (j+1-1) (rem/pwv) = j := by omega
      refine h2q3m5_lastSet ?_ ?_ (by simp [Expr.cost]) ?_
      · simp [Expr.Safe] <;> omega
      · simp [OracleNativeExpressionReads]
      · refine ⟨by simp [Function.update_apply, hl10], fun x h9' h10' => ?_, ?_, hm, hr⟩
        · simp [Function.update_apply, h10', h9', hloc x h9' h10']
        · rw [e]; simp [Function.update_apply, Expr.val, hl10]
  · intro σ1 r1 hl10 ⟨hloc, h9, hm, hr⟩
    exact ⟨hloc, by rw [h9, show min (b-1) (rem/pwv) = rem/pwv by omega], hm, hr⟩
  · intro j σ1 r1 hj hl10 ⟨hloc, h9, hm, hr⟩
    exact ⟨trivial, by simpa [Expr.val] using (hloc 1 (by omega) (by omega)).trans l1, trivial⟩
  · exact le_trans (by exact_mod_cast Nat.le_mul_of_pos_right b hp) hbw
  · simp [Expr.cost]; omega

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM5DecRound` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, digit library: one round of `dec`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

/-- Round `i` of `dec`: the digit of weight `pw[n-1-i]` (registers `5 rem, 6 i, 7 idx, 8 pwv,
9 dig, 10 t, 11 acc, 12 tmp`; frame `[x, b, n, pw, out]`). -/
def h2q3m5DecRound : Stmt :=
  .set 7 (v 2 -' k 1 -' v 6) ;; .set 8 (M (v 3 +' v 7)) ;; .set 13 (M (v 3 +' v 6)) ;; .set 9 (k 0) ;;
  h2q3m5DecIn ;;
  .set 14 (M (v 5 +' v 9)) ;;
  .set 15 (v 15 -' v 9 *' v 8) ;;
  .store (v 4 +' v 7) (v 9) ;;
  .set 12 (v 9 *' v 8) ;;
  .store (v 4 +' v 2 +' v 2 +' v 7) (v 12) ;;
  .set 11 (v 11 +' v 14 *' v 13) ;;
  .ite (v 9 <' k 1) (.store (v 4 +' v 2 +' v 7) (k 0)) (.store (v 4 +' v 2 +' v 7) (k 1))

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 3000000 in
theorem h2q3m5_decCore {σ : State} {r : Set ℤ} {b n pw out i acc idx W V R D R' perm PD : ℕ}
    (hS : Std lim)
    (l1 : σ.loc 1 = b) (l2 : σ.loc 2 = n) (l3 : σ.loc 3 = pw)
    (l4 : σ.loc 4 = out) (l6 : σ.loc 6 = i) (l11 : σ.loc 11 = acc)
    (lperm : σ.loc 5 = perm) (hPD : PD < b) (hpe1 : σ.mem (perm+D) = PD)
    (hpe2 : ((perm+D : ℕ) : ℤ) ∈ r) (hpel : perm+D < lim.space) (hpeW : (perm : ℤ) + D ≤ lim.word)
    (l5 : σ.loc 15 = R) (hn : n = idx+1+i) (hb : 2 ≤ b) (hWp : 0 < W)
    (hR : R = W*D+R') (hR' : R' < W) (hDb : D < b)
    (hmul : ((b*W : ℕ) : ℤ) ≤ lim.word) (hnW : (n : ℤ) ≤ lim.word)
    (hVW : (V : ℤ) ≤ lim.word) (hDV : ((PD*V : ℕ) : ℤ) ≤ lim.word)
    (hAcc : ((acc+PD*V : ℕ) : ℤ) ≤ lim.word) (hDW : ((D*W : ℕ) : ℤ) ≤ lim.word)
    (hsp : out+3*n ≤ lim.space)
    (hpw1 : σ.mem (pw+idx) = W) (hpw2 : ((pw+idx : ℕ) : ℤ) ∈ r)
    (hpi1 : σ.mem (pw+i) = V) (hpi2 : ((pw+i : ℕ) : ℤ) ∈ r)
    (hpl : pw+n < lim.space) (hpo : pw+n+1 ≤ out ∨ out+3*n ≤ pw) :
    IEnds lim P d h2q3m5DecRound σ r (30*b+200) fun σ' r' =>
      σ'.loc 6 = i ∧ σ'.loc 15 = R' ∧ σ'.loc 11 = ((acc + PD*V : ℕ) : ℤ) ∧
      (∀ y, y ≠ 15 → y ≠ 7 → y ≠ 8 → y ≠ 9 → y ≠ 10 → y ≠ 11 → y ≠ 12 → y ≠ 13 → y ≠ 14 → σ'.loc y = σ.loc y) ∧
      (∀ z, σ'.mem z = if z = out+idx then (D : ℤ)
        else if z = out+n+idx then (if D = 0 then 0 else 1)
        else if z = out+2*n+idx then ((D*W : ℕ) : ℤ)
        else σ.mem z) ∧
      r ⊆ r' ∧ ((out+idx : ℕ) : ℤ) ∈ r' ∧ ((out+n+idx : ℕ) : ℤ) ∈ r' ∧
      ((out+2*n+idx : ℕ) : ℤ) ∈ r' := by
  have hsw := hS.space_le
  have e7 : (n : ℤ) - 1 - (i : ℤ) = (idx : ℤ) := by omega
  have hpw2' : (pw : ℤ) + (idx : ℤ) ∈ r := by exact_mod_cast hpw2
  have hpi2' : (pw : ℤ) + (i : ℤ) ∈ r := by exact_mod_cast hpi2
  have htn7 : ((pw : ℤ) + (idx : ℤ)).toNat = pw + idx := by omega
  have htn6 : ((pw : ℤ) + (i : ℤ)).toNat = pw + i := by omega
  have hq : R / W = D := by
    rw [hR, Nat.add_comm, Nat.add_mul_div_left _ _ hWp, Nat.div_eq_of_lt hR', zero_add]
  have hRlt : R < b*W := by
    have h3 : (D+1)*W ≤ b*W := Nat.mul_le_mul_right _ hDb
    have h4 := hR; rw [Nat.mul_comm W D] at h4; rw [Nat.add_mul, Nat.one_mul] at h3
    clear * - h3 h4 hR'; omega
  have hRW : (R : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hRlt.le) hmul
  have hWW : (W : ℤ) ≤ lim.word := le_trans (by exact_mod_cast Nat.le_mul_of_pos_left W (by omega : 0 < b)) hmul
  unfold h2q3m5DecRound
  refine h2q3m5_seqSet (T := 30*b+200) (by m5s [l2, l6, e7, hnW]) (by m5s []) (by simp [Expr.cost]) ?_
  refine h2q3m5_seqSet (by m5s [l3, l2, l6, e7, hpw2', hpw1, htn7, hWW]) (by m5s [l3, l2, l6, e7, hpw2']) (by simp [Expr.cost]) ?_
  refine h2q3m5_seqSet (by m5s [l3, l6, hpi2', hpi1, htn6, hpl, hVW]) (by m5s [l3, l6, hpi2']) (by simp [Expr.cost]) ?_
  refine h2q3m5_seqSet (by m5s []) (by m5s []) (by simp [Expr.cost]) ?_
  refine IEnds.seq (30*b+30) (h2q3m5_decIn_iends (σ := _) (r := r) (b := b) (rem := R) (pwv := W) hS (by m5s [l1]) (by m5s [l5]) (by m5s [l3, l2, l6, e7, hpw1, htn7]) (by m5s []) hWp hRlt hmul) ?_ (by simp [Expr.cost])
  rintro σ2 r2 ⟨hloc2, h9, hm2, hr2⟩
  have s2 : σ2.loc 2 = n := by rw [hloc2 2 (by norm_num) (by norm_num)]; try simp [l2]
  have s3 : σ2.loc 3 = pw := by rw [hloc2 3 (by norm_num) (by norm_num)]; try simp [l3]
  have s4 : σ2.loc 4 = out := by rw [hloc2 4 (by norm_num) (by norm_num)]; try simp [l4]
  have s5 : σ2.loc 15 = R := by rw [hloc2 15 (by norm_num) (by norm_num)]; try simp [l5]
  have s6 : σ2.loc 6 = i := by rw [hloc2 6 (by norm_num) (by norm_num)]; try simp [l6]
  have s7 : σ2.loc 7 = idx := by rw [hloc2 7 (by norm_num) (by norm_num)]; try simp [l2, l6, e7]
  have s8 : σ2.loc 8 = W := by rw [hloc2 8 (by norm_num) (by norm_num)]; try simp [l3, l2, l6, e7, hpw1, htn7]
  have s13 : σ2.loc 13 = V := by rw [hloc2 13 (by norm_num) (by norm_num)]; try simp [l3, l6, hpi1, htn6]
  have s5p : σ2.loc 5 = perm := by rw [hloc2 5 (by norm_num) (by norm_num)]; try simp [lperm]
  have s11 : σ2.loc 11 = acc := by rw [hloc2 11 (by norm_num) (by norm_num)]; try simp [l11]
  have s9 : σ2.loc 9 = D := by rw [h9, hq]
  have hmm : σ2.mem = σ.mem := by rw [hm2]
  have hpe2' : (perm : ℤ) + (D : ℤ) ∈ r := by exact_mod_cast hpe2
  have htnp : ((perm : ℤ) + (D : ℤ)).toNat = perm + D := by omega
  have hPDW : (PD : ℤ) ≤ lim.word := le_trans (Nat.cast_le.mpr (hPD.le.trans (Nat.le_mul_of_pos_right b hWp))) hmul
  have h5 : (R : ℤ) - (D : ℤ) * (W : ℤ) = (R' : ℤ) := by have := hR; zify at this; linarith
  have hn0 : 0 < n := by omega
  have hoW : ((out+3*n : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hsp) hsw
  have hiW : (i : ℤ) ≤ lim.word := by omega
  have hq' : ((out+idx : ℕ) : ℤ) = (out : ℤ)+(idx : ℤ) := by push_cast; ring
  subst hr2
  have hmpe : σ2.mem (perm+D) = PD := by rw [hmm]; exact hpe1
  refine h2q3m5_seqSet (by m5s [s5p, s9, htnp, hmpe, hpe2', hpel, hPDW, hpeW]) (by m5s [s5p, s9, hpe2']) (by simp [Expr.cost]) ?_
  have h14v : Expr.val σ2 (M (v 5 +' v 9)) = (PD : ℤ) := by simp [Expr.val, s5p, s9, htnp, hmpe]
  refine h2q3m5_seqSet (by m5s [s5, s9, s8, h5, hRW, hDW]) (by m5s []) (by simp [Expr.cost]) ?_
  refine h2q3m5_seqStore (by m5s [s4, s7, hoW]) (by m5s []) (by m5s [s4, s7, hoW]) (by m5s []) (by m5s []) (by simp [Expr.cost]) ?_
  refine h2q3m5_seqSet (by m5s [s9, s8, hDW]) (by m5s []) (by simp [Expr.cost]) ?_
  refine h2q3m5_seqStore (by m5s [s4, s2, s7, hoW]) (by m5s [s9, s8, hDW]) (by m5s [s4, s2, s7, hoW]) (by m5s []) (by m5s []) (by simp [Expr.cost]) ?_
  refine h2q3m5_seqSet (by m5s [s11, s9, s13, hDV, hAcc, s5p, htnp, hmpe]) (by m5s []) (by simp [Expr.cost]) ?_
  have hidxn : idx < n := by omega
  have hA1 : (out : ℤ) + (idx : ℤ) < lim.space := by omega
  refine IEnds.ite (by m5s [s9]) (by simp [OracleNativeConditionReads, OracleNativeExpressionReads]) (fun hc => ?_) (fun hc => ?_) (by simp [Cond.cost, Expr.cost])
  all_goals
    refine h2q3m5_lastStore (by m5s [s4, s2, s7, hoW]) (by m5s []) (by m5s [s4, s2, s7, hoW]) (by m5s []) (by m5s []) (by simp [Expr.cost]) ?_
    by_cases hD0 : D = 0
    all_goals
      have hq5 : σ2.loc 15 - σ2.loc 9 * σ2.loc 8 = (R' : ℤ) := by rw [s5, s8, s9]; exact h5
      have hk7 : (out : ℤ) + (idx : ℤ) = ((out+idx : ℕ) : ℤ) := by push_cast; ring
      have hk8 : (out : ℤ) + (n : ℤ) + (idx : ℤ) = ((out+n+idx : ℕ) : ℤ) := by push_cast; ring
      have hk9 : (out : ℤ) + (n : ℤ) + (n : ℤ) + (idx : ℤ) = ((out+2*n+idx : ℕ) : ℤ) := by push_cast; ring
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [Function.update_apply, s6]
      · simp [Function.update_apply, hq5]
      · simp [Function.update_apply, s9, s8, s11, s13, s5p, htnp, hmpe]
      · intro y h5' h7 h8 h9' h10 h11 h12 h13 h14
        simp only [Function.update_of_ne h5', Function.update_of_ne h7, Function.update_of_ne h8,
          Function.update_of_ne h9', Function.update_of_ne h10, Function.update_of_ne h11,
          Function.update_of_ne h12, Function.update_of_ne h13, Function.update_of_ne h14]
        rw [hloc2 y h9' h10]
        simp only [Function.update_of_ne h5', Function.update_of_ne h7, Function.update_of_ne h8,
          Function.update_of_ne h9', Function.update_of_ne h10, Function.update_of_ne h11,
          Function.update_of_ne h12, Function.update_of_ne h13, Function.update_of_ne h14]
      · intro z
        have t1 : ((out : ℤ)+(idx : ℤ)).toNat = out+idx := by omega
        have t2 : ((out : ℤ)+(n : ℤ)+(idx : ℤ)).toNat = out+n+idx := by omega
        have t3 : ((out : ℤ)+(n : ℤ)+(n : ℤ)+(idx : ℤ)).toNat = out+2*n+idx := by omega
        simp [Function.update_apply, hmm, s2, s4, s7, s9, s8, t1, t2, t3]
        split_ifs <;> try (first | rfl | (exfalso; omega))
        all_goals (simp [Cond.Holds, Expr.val, Op.eval, s9] at hc; omega)
      · intro w hw; simp [hw]
      · simp [s2, s4, s7]
      · simp [s2, s4, s7]
      · simp [s2, s4, s7]; ring_nf; simp

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM5Dec` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, digit library: `dec(x, b, n, pw, out)`

`out[k] = x / b^k % b`, `out[n+k] = [that ≠ 0]`, `out[2n+k] = (x / b^k % b)·b^k` for `k < n`, and
the result `Σ_k (x / b^(n-1-k) % b)·b^k` (the digits read from the top, weighted ascending).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

/-- Frame `[x, b, n, pw, out]`. -/
def h2q3m5DecBody : Stmt :=
  .set 15 (v 0) ;; .set 11 (k 0) ;; Stmt.for 6 (v 2) h2q3m5DecRound ;; .set 0 (v 11)

/-- The digit `k` of `x` in base `b`. -/
def h2q3m5Dg (x b k : ℕ) : ℕ := x / b^k % b

/-- The reversed weighted sum of the first `j` digits from the top. -/
def h2q3m5Acc (π : ℕ → ℕ) (x b n j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range j, π (h2q3m5Dg x b (n-1-i)) * b^i

theorem h2q3m5Acc_succ (π : ℕ → ℕ) (x b n j : ℕ) :
    h2q3m5Acc π x b n (j+1) = h2q3m5Acc π x b n j + π (h2q3m5Dg x b (n-1-j)) * b^j := by
  unfold h2q3m5Acc; rw [Finset.sum_range_succ]

theorem h2q3m5Acc_lt (π : ℕ → ℕ) (x b n : ℕ) (hb : 2 ≤ b) (hπ : ∀ t < b, π t < b) :
    ∀ j, h2q3m5Acc π x b n j < b^j := by
  intro j
  induction j with
  | zero => simp [h2q3m5Acc]
  | succ j ih =>
    rw [h2q3m5Acc_succ]
    have hD : π (h2q3m5Dg x b (n-1-j)) < b := hπ _ (Nat.mod_lt _ (by omega))
    have : (π (h2q3m5Dg x b (n-1-j))+1)*b^j ≤ b*b^j := Nat.mul_le_mul_right _ hD
    rw [pow_succ]; nlinarith

/-- The invariant of the loop before round `j`. -/
def h2q3m5DecI (π : ℕ → ℕ) (σ0 : State) (r0 : Set ℤ) (x b n out : ℕ) (j : ℕ) (σ1 : State) (r1 : Set ℤ) : Prop :=
  (∀ y, y ≠ 15 → y ≠ 6 → y ≠ 7 → y ≠ 8 → y ≠ 9 → y ≠ 10 → y ≠ 11 → y ≠ 12 → y ≠ 13 → y ≠ 14 →
    σ1.loc y = σ0.loc y) ∧
  σ1.loc 15 = ((x % b^(n-j) : ℕ) : ℤ) ∧ σ1.loc 11 = ((h2q3m5Acc π x b n j : ℕ) : ℤ) ∧
  (∀ z, (z < out ∨ out+3*n ≤ z) → σ1.mem z = σ0.mem z) ∧
  (∀ k, n-j ≤ k → k < n →
    σ1.mem (out+k) = ((h2q3m5Dg x b k : ℕ) : ℤ) ∧
    σ1.mem (out+n+k) = (if h2q3m5Dg x b k = 0 then 0 else 1) ∧
    σ1.mem (out+2*n+k) = (((h2q3m5Dg x b k)*b^k : ℕ) : ℤ) ∧
    ((out+k : ℕ) : ℤ) ∈ r1 ∧ ((out+n+k : ℕ) : ℤ) ∈ r1 ∧ ((out+2*n+k : ℕ) : ℤ) ∈ r1) ∧
  r0 ⊆ r1

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 3000000 in
theorem h2q3m5_dec_loop {σ : State} {r : Set ℤ} {x b n pw out perm : ℕ} (π : ℕ → ℕ) (hS : Std lim)
    (lperm : σ.loc 5 = perm) (hπ : ∀ t < b, π t < b)
    (hperm : ∀ t < b, σ.mem (perm+t) = ((π t : ℕ) : ℤ) ∧ ((perm+t : ℕ) : ℤ) ∈ r)
    (hpoo : perm+b ≤ out ∨ out+3*n ≤ perm) (hpeS : perm+b ≤ lim.space)
    (l1 : σ.loc 1 = b) (l2 : σ.loc 2 = n) (l3 : σ.loc 3 = pw) (l4 : σ.loc 4 = out)
    (l5 : σ.loc 15 = x) (l11 : σ.loc 11 = 0) (hb : 2 ≤ b) (hx : x < b^n)
    (hbn : ((b^n : ℕ) : ℤ) ≤ lim.word) (hsp : out+3*n ≤ lim.space)
    (hpm : ∀ k ≤ n, σ.mem (pw+k) = ((b^k : ℕ) : ℤ) ∧ ((pw+k : ℕ) : ℤ) ∈ r)
    (hpo : pw+n+1 ≤ out ∨ out+3*n ≤ pw) (hpl : pw+n < lim.space) :
    IEnds lim P d (Stmt.for 6 (v 2) h2q3m5DecRound) σ r (n*(30*b+210)+10)
      fun σ' r' => h2q3m5DecI π σ r x b n out n σ' r' := by
  have hsw := hS.space_le
  have hbpos : 0 < b := by omega
  refine IEnds.for (h2q3m5DecI π σ r x b n out) n (30*b+200) ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨fun y h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 => by simp [Function.update_apply, h6],
      ?_, ?_, fun z _ => rfl, fun k hk hk' => by omega, subset_rfl⟩
    · simp [l5, Nat.mod_eq_of_lt hx]
    · simp [l11, h2q3m5Acc]
  · rintro j σ1 r1 hj hl6 ⟨hloc, h5, h11, hout, hcell, hr⟩
    obtain ⟨idx, hidx⟩ : ∃ idx, n-1-j = idx := ⟨_, rfl⟩
    have hn : n = idx+1+j := by omega
    have hni : n-j = idx+1 := by omega
    have hni' : n-(j+1) = idx := by omega
    rw [hni] at h5
    have hpwpos : 0 < b^idx := by positivity
    have hdiv := Nat.mod_pow_succ (b := b) (x := x) (k := idx)
    have hDdef : h2q3m5Dg x b idx = x / b^idx % b := rfl
    have hDb : h2q3m5Dg x b idx < b := Nat.mod_lt _ hbpos
    have hlow : x % b^idx < b^idx := Nat.mod_lt _ hpwpos
    have hR : x % b^(idx+1) = b^idx * h2q3m5Dg x b idx + x % b^idx := by rw [hdiv, hDdef]; ring
    have hbi : b^j ≤ b^n := Nat.pow_le_pow_right hbpos (by omega)
    have hbidx : b^idx ≤ b^n := Nat.pow_le_pow_right hbpos (by omega)
    have hbnn : b^(idx+1) ≤ b^n := Nat.pow_le_pow_right hbpos (by omega)
    have hmul : ((b*b^idx : ℕ) : ℤ) ≤ lim.word := by
      rw [mul_comm, ← pow_succ]; exact le_trans (by exact_mod_cast hbnn) hbn
    have hnW : (n : ℤ) ≤ lim.word := by
      have : n ≤ b^n := (Nat.lt_pow_self (by omega)).le
      exact le_trans (by exact_mod_cast this) hbn
    have hVW : ((b^j : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hbi) hbn
    have hacc := h2q3m5Acc_lt π x b n hb hπ j
    have hacc' := h2q3m5Acc_lt π x b n hb hπ (j+1)
    have hPDb : π (h2q3m5Dg x b idx) < b := hπ _ hDb
    have hDV : ((π (h2q3m5Dg x b idx) * b^j : ℕ) : ℤ) ≤ lim.word := by
      refine le_trans (Nat.cast_le.mpr ?_) hbn
      calc π (h2q3m5Dg x b idx) * b^j ≤ b * b^j := Nat.mul_le_mul_right _ hPDb.le
        _ = b^(j+1) := by rw [pow_succ]; ring
        _ ≤ b^n := Nat.pow_le_pow_right hbpos (by omega)
    have hAcc : ((h2q3m5Acc π x b n j + π (h2q3m5Dg x b idx) * b^j : ℕ) : ℤ) ≤ lim.word := by
      refine le_trans (Nat.cast_le.mpr ?_) hbn
      have := h2q3m5Acc_succ π x b n j
      rw [hidx] at this
      rw [← this]
      exact (hacc'.trans_le (Nat.pow_le_pow_right hbpos (by omega))).le
    have hDW : ((h2q3m5Dg x b idx * b^idx : ℕ) : ℤ) ≤ lim.word := by
      refine le_trans (Nat.cast_le.mpr ?_) hmul
      exact Nat.mul_le_mul_right _ hDb.le
    have hp1 : σ1.mem (pw+idx) = ((b^idx : ℕ) : ℤ) := by
      rw [hout _ (by omega)]; exact (hpm idx (by omega)).1
    have hp2 : ((pw+idx : ℕ) : ℤ) ∈ r1 := hr (hpm idx (by omega)).2
    have hi1 : σ1.mem (pw+j) = ((b^j : ℕ) : ℤ) := by
      rw [hout _ (by omega)]; exact (hpm j (by omega)).1
    have hi2 : ((pw+j : ℕ) : ℤ) ∈ r1 := hr (hpm j (by omega)).2
    have hpe1 : σ1.mem (perm + h2q3m5Dg x b idx) = (π (h2q3m5Dg x b idx) : ℤ) := by
      rw [hout _ (by omega)]; exact (hperm _ hDb).1
    have hpe2 : ((perm + h2q3m5Dg x b idx : ℕ) : ℤ) ∈ r1 := hr (hperm _ hDb).2
    have hpel : perm + h2q3m5Dg x b idx < lim.space := by omega
    have hpeW : (perm : ℤ) + (h2q3m5Dg x b idx : ℤ) ≤ lim.word := by
      have : perm + h2q3m5Dg x b idx ≤ lim.space := by omega
      have h := le_trans (by exact_mod_cast this : ((perm + h2q3m5Dg x b idx : ℕ) : ℤ) ≤ lim.space) hsw
      push_cast at h; exact h
    have a5 : σ1.loc 5 = perm := by rw [hloc 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact lperm
    have a1 : σ1.loc 1 = b := by rw [hloc 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact l1
    have a2 : σ1.loc 2 = n := by rw [hloc 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact l2
    have a3 : σ1.loc 3 = pw := by rw [hloc 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact l3
    have a4 : σ1.loc 4 = out := by rw [hloc 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact l4
    have key := h2q3m5_decCore (σ := σ1) (r := r1) (b := b) (n := n) (pw := pw) (out := out) (i := j)
      (acc := h2q3m5Acc π x b n j) (perm := perm) (PD := π (h2q3m5Dg x b idx)) (idx := idx) (W := b^idx) (V := b^j) (R := x % b^(idx+1))
      (D := h2q3m5Dg x b idx) (R' := x % b^idx) (lim := lim) (P := P) (d := d) hS a1 a2 a3 a4 hl6 h11 a5 hPDb hpe1 hpe2 hpel hpeW h5 hn hb hpwpos hR hlow hDb hmul hnW hVW hDV hAcc hDW hsp hp1 hp2 hi1 hi2 hpl hpo
    refine key.mono (by omega) ?_
    rintro σ' r' ⟨e6, e5, e11, eo, em, er, c1, c2, c3⟩
    have hidx' : h2q3m5Dg x b idx = x / b^idx % b := rfl
    refine ⟨e6, ?_, ?_, ?_, ?_, ?_, hr.trans er⟩
    · intro y h5' h6 h7 h8 h9 h10 h11' h12 h13 h14
      show Function.update σ'.loc 6 ((j:ℤ)+1) y = _
      rw [Function.update_of_ne h6, eo y h5' h7 h8 h9 h10 h11' h12 h13 h14]
      exact hloc y h5' h6 h7 h8 h9 h10 h11' h12 h13 h14
    · show Function.update σ'.loc 6 ((j:ℤ)+1) 15 = _
      rw [Function.update_of_ne (by norm_num), e5, hni']
    · show Function.update σ'.loc 6 ((j:ℤ)+1) 11 = _
      rw [Function.update_of_ne (by norm_num), e11, h2q3m5Acc_succ, hidx]
    · intro z hz
      show σ'.mem z = _
      rw [em z]
      split_ifs <;> first | (exfalso; omega) | exact hout z hz
    · intro k hk1 hk2
      by_cases hkk : k = idx
      · subst hkk
        refine ⟨?_, ?_, ?_, c1, c2, c3⟩ <;> (rw [em]; split_ifs <;> first | (exfalso; omega) | rfl | (push_cast; ring))
      · have hk3 : n-j ≤ k := by omega
        obtain ⟨m1, m2, m3, m4, m5, m6⟩ := hcell k hk3 hk2
        refine ⟨?_, ?_, ?_, er m4, er m5, er m6⟩ <;> (rw [em]; split_ifs <;> first | (exfalso; omega) | assumption | (rw [m2]; simp [*]))
  · intro σ1 r1 hl6 h; exact h
  · intro j σ1 r1 hj hl6 h
    have a2 : σ1.loc 2 = n := by rw [h.1 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact l2
    exact ⟨trivial, by simpa [Expr.val] using a2, trivial⟩
  · exact le_trans (by exact_mod_cast (Nat.lt_pow_self (by omega : 1 < b)).le) hbn
  · simp [Expr.cost]; nlinarith

theorem h2q3m5_dec_meets {addr : ℕ} (hP : P[addr]? = some h2q3m5DecBody)
    (mem : ℕ → ℤ) (live : Set ℤ) (x b n pw out perm : ℕ) (π : ℕ → ℕ) (hS : Std lim) (hb : 2 ≤ b)
    (hx : x < b^n) (hπ : ∀ t < b, π t < b)
    (hbn : ((b^n : ℕ) : ℤ) ≤ lim.word) (hsp : out+3*n ≤ lim.space)
    (hpm : ∀ k ≤ n, mem (pw+k) = ((b^k : ℕ) : ℤ) ∧ ((pw+k : ℕ) : ℤ) ∈ live)
    (hpo : pw+n+1 ≤ out ∨ out+3*n ≤ pw) (hpl : pw+n < lim.space)
    (hperm : ∀ t < b, mem (perm+t) = ((π t : ℕ) : ℤ) ∧ ((perm+t : ℕ) : ℤ) ∈ live)
    (hpoo : perm+b ≤ out ∨ out+3*n ≤ perm) (hpeS : perm+b ≤ lim.space) :
    IMeets lim P addr d [(x : ℤ),(b : ℤ),(n : ℤ),(pw : ℤ),(out : ℤ),(perm : ℤ)] mem live (n*(30*b+210)+40)
      (fun ret μ' r' => ret = ((h2q3m5Acc π x b n n : ℕ) : ℤ) ∧
        (∀ z, (z < out ∨ out+3*n ≤ z) → μ' z = mem z) ∧ live ⊆ r' ∧
        ∀ k < n, μ' (out+k) = ((h2q3m5Dg x b k : ℕ) : ℤ) ∧
          μ' (out+n+k) = (if h2q3m5Dg x b k = 0 then 0 else 1) ∧
          μ' (out+2*n+k) = (((h2q3m5Dg x b k)*b^k : ℕ) : ℤ) ∧
          ((out+k : ℕ) : ℤ) ∈ r' ∧ ((out+n+k : ℕ) : ℤ) ∈ r' ∧ ((out+2*n+k : ℕ) : ℤ) ∈ r') := by
  refine IMeets.of_body hP ?_
  unfold h2q3m5DecBody
  have hsw := hS.space_le
  have hnW : (x : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hx.le) hbn
  refine h2q3m5_seqSet (by m5s [frame, hnW]) (by m5s [frame]) (by simp [Expr.cost]) ?_
  refine h2q3m5_seqSet (by m5s [frame]) (by m5s [frame]) (by simp [Expr.cost]) ?_
  refine IEnds.seq (n*(30*b+210)+10) (h2q3m5_dec_loop (σ := _) (r := live) (x := x) (b := b) (n := n)
    (pw := pw) (out := out) (perm := perm) π hS (by simp [frame]) hπ (by simpa using hperm) hpoo hpeS (by simp [frame]) (by simp [frame]) (by simp [frame]) (by simp [frame])
    (by simp [frame, Expr.val]) (by simp [frame, Expr.val]) hb hx hbn hsp (by simpa using hpm) hpo hpl) ?_ (by simp [Expr.cost])
  intro σ' r' hI
  obtain ⟨hl, h5, h11, hout, hcell, hr⟩ := hI
  refine h2q3m5_lastSet (by m5s []) (by m5s []) (by simp [Expr.cost]) ?_
  refine ⟨?_, fun z hz => ?_, hr, fun k hk => ?_⟩
  · simp [Expr.val, h11]
  · simpa using hout z hz
  · have := hcell k (by omega) hk
    simpa using this

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM5Cnt` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `umap` (M5): masks, counts and the dot products of the shell checks
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

/-- The indicator of position `k` in a set. -/
def m5in {n : ℕ} (s : Finset (Fin n)) (k : ℕ) : ℕ :=
  if h : k < n then (if (⟨k, h⟩ : Fin n) ∈ s then 1 else 0) else 0

/-- The indicator that position `k` of `w` is ordinary. -/
def m5nz {n : ℕ} (w : Word n) (k : ℕ) : ℕ := if h2q3m5Ltr w k = 0 then 0 else 1

theorem m5in_le {n : ℕ} (s : Finset (Fin n)) (k : ℕ) : m5in s k ≤ 1 := by
  unfold m5in; split_ifs <;> omega

theorem m5in_lt {n : ℕ} (s : Finset (Fin n)) (k : ℕ) : m5in s k < 2 := by
  have := m5in_le s k; omega

theorem m5in_mul_self {n : ℕ} (s : Finset (Fin n)) (k : ℕ) : m5in s k * m5in s k = m5in s k := by
  unfold m5in; split_ifs <;> simp

theorem m5mask_eq {n : ℕ} (s : Finset (Fin n)) :
    h2Q3Mask s = ∑ k ∈ Finset.range n, m5in s k * 2^k := by
  unfold h2Q3Mask
  rw [← Fin.sum_univ_eq_sum_range (fun k => m5in s k * 2^k) n]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ s)]
  have : ∑ x ∈ Finset.univ.filter (fun x => ¬ x ∈ s), m5in s x.val * 2^x.val = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    simp [m5in, x.2, (Finset.mem_filter.mp hx).2]
  rw [this, add_zero]
  have e : Finset.univ.filter (· ∈ s) = s := by ext x; simp
  rw [e]
  exact Finset.sum_congr rfl fun x hx => by simp [m5in, x.2, hx]

theorem m5mask_lt {n : ℕ} (s : Finset (Fin n)) : h2Q3Mask s < 2^n := by
  rw [m5mask_eq]
  exact h2q3m5_sum_lt 2 n (by norm_num) _ (fun k _ => m5in_lt s k)

theorem m5mask_dg {n : ℕ} (s : Finset (Fin n)) (k : ℕ) (hk : k < n) :
    h2q3m5Dg (h2Q3Mask s) 2 k = m5in s k := by
  unfold h2q3m5Dg
  rw [m5mask_eq]
  exact h2q3m5_sum_digit 2 n (by norm_num) _ (fun k _ => m5in_lt s k) k hk

theorem m5nz_le {n : ℕ} (w : Word n) (k : ℕ) : m5nz w k ≤ 1 := by
  unfold m5nz; split_ifs <;> omega

/-- `m5nz` is the ordinary indicator. -/
theorem m5nz_eq {n : ℕ} (w : Word n) (i : Fin n) : m5nz w i.val = if w i = none then 0 else 1 := by
  unfold m5nz h2q3m5Ltr
  simp only [i.2, dif_pos]
  rw [show (⟨i.val, i.2⟩ : Fin n) = i from rfl]
  by_cases h : w i = none <;> simp [h, h2q3m5_letter_zero]

/-- The dot product of two masks with the ordinary indicator. -/
theorem m5cnt_dot {n : ℕ} (A B : Finset (Fin n)) (w : Word n) :
    ∑ k ∈ Finset.range n, m5nz w k * m5in A k * m5in B k =
      ((A ∩ B).filter fun i => w i ≠ none).card := by
  rw [← Fin.sum_univ_eq_sum_range (fun k => m5nz w k * m5in A k * m5in B k) n]
  rw [Finset.card_filter]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ A ∩ B)]
  have h0 : ∑ x ∈ Finset.univ.filter (fun x => ¬ x ∈ A ∩ B), m5nz w x.val * m5in A x.val * m5in B x.val = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    have := (Finset.mem_filter.mp hx).2
    rw [Finset.mem_inter, not_and_or] at this
    rcases this with h | h <;> simp [m5in, x.2, h]
  rw [h0, add_zero]
  have e : Finset.univ.filter (· ∈ A ∩ B) = A ∩ B := by ext x; simp
  rw [e]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hA := (Finset.mem_inter.mp hx).1
  have hB := (Finset.mem_inter.mp hx).2
  simp only [m5nz_eq, m5in, x.2, dif_pos, hA, hB, if_true, mul_one]
  by_cases h : w x = none <;> simp [h]

/-- Resolved sites of a set difference. -/
theorem m5resolved_sdiff {n : ℕ} (A B : Finset (Fin n)) (w : Word n) :
    resolvedIn (A \ B) w =
      ∑ k ∈ Finset.range n, m5nz w k * m5in A k * m5in A k -
        ∑ k ∈ Finset.range n, m5nz w k * m5in A k * m5in B k := by
  rw [m5cnt_dot, m5cnt_dot, Finset.inter_self]
  unfold resolvedIn
  have h1 : (A.filter fun i => w i ≠ none) =
      ((A \ B).filter fun i => w i ≠ none) ∪ ((A ∩ B).filter fun i => w i ≠ none) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have h2 : Disjoint ((A \ B).filter fun i => w i ≠ none) ((A ∩ B).filter fun i => w i ≠ none) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter] at hx hx'
    exact hx.1.2 hx'.1.2
  rw [h1, Finset.card_union_of_disjoint h2]
  omega

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM5Map` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `umap` (M5): the map entry from the slot table, and the key code
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

open Classical in
theorem m5_slots_mem (U : UnitSpec) (Ac : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (S : Ac.Sample)
    (p : Ac.Pre) (γ : Word U.n) :
    (p.val, h2Q3WordCode γ) ∈ h2Q3MSlots U Ac ρ S ↔
      ∃ ω ∈ S p, Ac.KeyFits ρ p ω (γ, Ac.canonKey ρ) := by
  unfold h2Q3MSlots
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
    Prod.mk.injEq]
  constructor
  · rintro ⟨p', γ', ⟨-, h⟩, h1, h2⟩
    have hp : p' = p := Fin.ext h1
    have hγ : γ' = γ := h2q3m5_code_inj h2
    subst hp; subst hγ
    simpa using h
  · intro h
    exact ⟨p, γ, ⟨mem_allWords γ, by simpa using h⟩, rfl, rfl⟩

/-- The key fits iff the erased counts are those of the profile and the outside word fits. -/
theorem m5_keyFits_iff (U : UnitSpec) (Ac : UnitAct U) (ρ : Fin (U.L+1) → ℕ)
    (hb : H2Q3SBnd U Ac ρ) (p : Ac.Pre) (ω w : Word U.n) :
    Ac.KeyFits ρ p ω (Ac.rawKey p w) ↔
      (∀ d : Fin (U.L+1), d.val < Ac.j → resolvedIn (Ac.pshell p d) w = ρ d) ∧
        Ac.KeyFits ρ p ω ((Ac.rawKey p w).1, Ac.canonKey ρ) := by
  unfold UnitAct.KeyFits
  have hc : ∀ d : Fin (U.L+1), d.val < Ac.j → ((Ac.canonKey ρ d : Fin (U.n+1)) : ℕ) = ρ d := by
    intro d hd
    simp only [UnitAct.canonKey, hd, if_true]
    exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le (hb d).1)
  have hc0 : ∀ d : Fin (U.L+1), Ac.j ≤ d.val → Ac.canonKey ρ d = 0 := by
    intro d hd; simp [UnitAct.canonKey, show ¬ d.val < Ac.j by omega]
  have hr : ∀ d : Fin (U.L+1), d.val < Ac.j → (((Ac.rawKey p w).2 d : Fin (U.n+1)) : ℕ) =
      resolvedIn (Ac.pshell p d) w := by
    intro d hd; simp [UnitAct.rawKey, hd]
  have hr0 : ∀ d : Fin (U.L+1), Ac.j ≤ d.val → (Ac.rawKey p w).2 d = 0 := by
    intro d hd; simp [UnitAct.rawKey, show ¬ d.val < Ac.j by omega]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨fun d hd => ((hr d hd).symm.trans (h4 d hd)), h1, h2, h3, fun d hd => hc d hd, hc0⟩
  · rintro ⟨h0, h1, h2, h3, -, -⟩
    exact ⟨h1, h2, h3, fun d hd => (hr d hd).trans (h0 d hd), hr0⟩

open Classical in
/-- The map entry. -/
theorem m5_map_eq (U : UnitSpec) (Ac : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (S : Ac.Sample)
    (hb : H2Q3SBnd U Ac ρ) (mem : ℕ → ℤ) (kt : ℕ) (hkt : H2Q3MKeyTab U Ac ρ S mem kt)
    (w : Word U.n) (p : Ac.Pre) :
    h2Q3MMap U Ac ρ S w p =
      if ∀ d : Fin (U.L+1), d.val < Ac.j → resolvedIn (Ac.pshell p d) w = ρ d then
        mem (kt+p.val*5^U.n+h2Q3WordCode (Ac.rawKey p w).1) else -1 := by
  unfold h2Q3MMap
  by_cases hcnt : ∀ d : Fin (U.L+1), d.val < Ac.j → resolvedIn (Ac.pshell p d) w = ρ d
  · rw [if_pos hcnt, hkt p (Ac.rawKey p w).1]
    have e : (∃ ω ∈ S p, Ac.KeyFits ρ p ω (Ac.rawKey p w)) ↔
        (p.val, h2Q3WordCode (Ac.rawKey p w).1) ∈ h2Q3MSlots U Ac ρ S := by
      rw [m5_slots_mem]
      refine exists_congr fun ω => and_congr_right fun _ => ?_
      rw [m5_keyFits_iff U Ac ρ hb]
      exact ⟨fun h => h.2, fun h => ⟨hcnt, h⟩⟩
    by_cases hm : (p.val, h2Q3WordCode (Ac.rawKey p w).1) ∈ h2Q3MSlots U Ac ρ S
    · rw [if_pos (e.mpr hm), if_pos hm]
    · rw [if_neg (fun h => hm (e.mp h)), if_neg hm]
  · rw [if_neg hcnt, if_neg]
    rintro ⟨ω, -, h⟩
    exact hcnt ((m5_keyFits_iff U Ac ρ hb p ω w).mp h).1

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM5Gam` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `umap` (M5): the privacy count and the outside code of a word
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

theorem m5nz3 {n : ℕ} (w : Word n) :
    ∑ k ∈ Finset.range n, m5nz w k * m5nz w k * m5nz w k = n - (privSet w).card := by
  rw [← Fin.sum_univ_eq_sum_range (fun k => m5nz w k * m5nz w k * m5nz w k) n]
  have h1 : ∀ i : Fin n, m5nz w i.val * m5nz w i.val * m5nz w i.val = if w i = none then 0 else 1 := by
    intro i; rw [m5nz_eq]; split_ifs <;> simp
  simp only [h1]
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun i => w i = none)
  rw [Finset.card_univ, Fintype.card_fin] at this
  have e : ∑ i : Fin n, (if w i = none then 0 else 1) = (Finset.univ.filter fun i => ¬ w i = none).card := by
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp_all
  rw [e]
  unfold privSet
  omega

/-- The word with the sites of `E` erased. -/
def m5erase {n : ℕ} (E : Finset (Fin n)) (w : Word n) : Word n := fun i => if i ∈ E then none else w i

theorem m5_gamma {n : ℕ} (E : Finset (Fin n)) (w : Word n) :
    h2Q3WordCode w = h2Q3WordCode (m5erase E w) +
      ∑ k ∈ Finset.range n, m5in E k * m5in E k * (h2q3m5Dg (h2Q3WordCode w) 5 k * 5^k) := by
  rw [← Fin.sum_univ_eq_sum_range (fun k => m5in E k * m5in E k * (h2q3m5Dg (h2Q3WordCode w) 5 k * 5^k)) n]
  unfold h2Q3WordCode
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd : h2q3m5Dg (∑ j : Fin n, h2QLetter (w j) * 5^j.val) 5 i.val = h2QLetter (w i) := by
    have := h2q3m5_code_digit w i.val i.2
    unfold h2Q3WordCode at this
    simp only [h2q3m5Dg, this, h2q3m5Ltr, i.2, dif_pos]
  rw [hd]
  simp only [m5in, i.2, dif_pos, m5erase]
  by_cases h : i ∈ E <;> simp [h, h2QLetter]

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM4Math` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `keyTab` (M4): the mask words and the slot membership
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

/-- The word `ω` kept on the set bits of `m`. -/
def m4keep {n : ℕ} (ω : Word n) (m : ℕ) : Word n := fun i => if m / 2^i.val % 2 = 1 then ω i else none

/-- The number of ordinary sites of `ω`. -/
def m4nn {n : ℕ} (ω : Word n) : ℕ := ∑ k ∈ Finset.range n, m5nz ω k

/-- The code of `keep ω m`, as the program computes it. -/
def m4code {n : ℕ} (ω : Word n) (m : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, h2q3m5Dg m 2 k * h2q3m5Dg m 2 k * (h2q3m5Ltr ω k * 5^k)

/-- The program's test on `(p, ω, m)`. -/
def m4Cond {n : ℕ} (E : Finset (Fin n)) (W : ℕ) (ω : Word n) (m : ℕ) : Prop :=
  ∑ k ∈ Finset.range n, m5in E k * m5nz ω k = 0 ∧
    m4nn ω - ∑ k ∈ Finset.range n, h2q3m5Dg m 2 k * m5nz ω k = W

theorem m4_dg2_le (m k : ℕ) : h2q3m5Dg m 2 k ≤ 1 := by
  have : m / 2^k % 2 < 2 := Nat.mod_lt _ (by norm_num)
  unfold h2q3m5Dg; omega

theorem m4_code_keep {n : ℕ} (ω : Word n) (m : ℕ) : h2Q3WordCode (m4keep ω m) = m4code ω m := by
  unfold m4code
  rw [← Fin.sum_univ_eq_sum_range (fun k => h2q3m5Dg m 2 k * h2q3m5Dg m 2 k * (h2q3m5Ltr ω k * 5^k)) n]
  unfold h2Q3WordCode
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := m4_dg2_le m i.val
  simp only [m4keep, h2q3m5Dg, h2q3m5Ltr, i.2, dif_pos] at h1 ⊢
  by_cases h : m / 2^i.val % 2 = 1
  · simp [h]
  · have : m / 2^i.val % 2 = 0 := by omega
    simp [this, h2QLetter]

theorem m4_erased {n : ℕ} (E : Finset (Fin n)) (ω : Word n) :
    ∑ k ∈ Finset.range n, m5in E k * m5nz ω k = 0 ↔ ∀ i ∈ E, ω i = none := by
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro h i hi
    have := h i.val (Finset.mem_range.mpr i.2)
    simp only [m5in, i.2, dif_pos, hi, if_true, one_mul, m5nz_eq] at this
    by_contra hc; simp [hc] at this
  · intro h k hk
    have hk' := Finset.mem_range.mp hk
    simp only [m5in, hk', dif_pos]
    by_cases hm : (⟨k, hk'⟩ : Fin n) ∈ E
    · have := h _ hm
      have e := m5nz_eq ω ⟨k, hk'⟩
      simp [hm, this] at e ⊢; exact e
    · simp [hm]

theorem m4_count {n : ℕ} (ω : Word n) (m : ℕ) :
    (Finset.univ.filter fun i : Fin n => m4keep ω m i = none ∧ ω i ≠ none).card +
      ∑ k ∈ Finset.range n, h2q3m5Dg m 2 k * m5nz ω k = m4nn ω := by
  unfold m4nn
  rw [← Fin.sum_univ_eq_sum_range (fun k => h2q3m5Dg m 2 k * m5nz ω k) n,
    ← Fin.sum_univ_eq_sum_range (fun k => m5nz ω k) n, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e := m5nz_eq ω i
  have h1 := m4_dg2_le m i.val
  simp only [m4keep, h2q3m5Dg] at h1 ⊢
  by_cases h : m / 2^i.val % 2 = 1
  · by_cases hw : ω i = none <;> simp [h, hw] at e ⊢ <;> omega
  · have : m / 2^i.val % 2 = 0 := by omega
    by_cases hw : ω i = none <;> simp [this, hw] at e ⊢ <;> omega

theorem m4_keyFits_iff (U : UnitSpec) (Ac : UnitAct U) (ρ : Fin (U.L+1) → ℕ)
    (hb : H2Q3SBnd U Ac ρ) (p : Ac.Pre) (ω γ : Word U.n) :
    Ac.KeyFits ρ p ω (γ, Ac.canonKey ρ) ↔
      (∀ i ∈ Ac.erased p, γ i = none ∧ ω i = none) ∧ (∀ i l, γ i = some l → ω i = some l) ∧
      (Finset.univ.filter fun i => γ i = none ∧ ω i ≠ none).card = ∑ d, Ac.w d := by
  unfold UnitAct.KeyFits
  have hc : ∀ d : Fin (U.L+1), d.val < Ac.j → ((Ac.canonKey ρ d : Fin (U.n+1)) : ℕ) = ρ d := by
    intro d hd
    simp only [UnitAct.canonKey, hd, if_true]
    exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le (hb d).1)
  have hc0 : ∀ d : Fin (U.L+1), Ac.j ≤ d.val → Ac.canonKey ρ d = 0 := by
    intro d hd; simp [UnitAct.canonKey, show ¬ d.val < Ac.j by omega]
  constructor
  · rintro ⟨h1, h2, h3, -, -⟩; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, h3, fun d hd => hc d hd, hc0⟩

open Classical in
theorem m4_slots_mem (U : UnitSpec) (Ac : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (S : Ac.Sample)
    (hb : H2Q3SBnd U Ac ρ) (p : Ac.Pre) (γ : Word U.n) :
    (p.val, h2Q3WordCode γ) ∈ h2Q3MSlots U Ac ρ S ↔
      ∃ ω ∈ S p, ∃ m < 2^U.n, m4Cond (Ac.erased p) (∑ d, Ac.w d) ω m ∧
        h2Q3WordCode γ = m4code ω m := by
  rw [m5_slots_mem]
  refine exists_congr fun ω => and_congr_right fun _ => ?_
  rw [m4_keyFits_iff U Ac ρ hb]
  constructor
  · rintro ⟨h1, h2, h3⟩
    let T : Finset (Fin U.n) := Finset.univ.filter fun i => γ i ≠ none
    have hm : h2Q3Mask T < 2^U.n := m5mask_lt T
    have hdg : ∀ k, k < U.n → h2q3m5Dg (h2Q3Mask T) 2 k = m5in T k := fun k hk => m5mask_dg T k hk
    have hγ : γ = m4keep ω (h2Q3Mask T) := by
      funext i
      have := hdg i.val i.2
      simp only [m4keep]
      have e : h2q3m5Dg (h2Q3Mask T) 2 i.val = (h2Q3Mask T) / 2^i.val % 2 := rfl
      rw [e] at this
      rw [this]
      by_cases hi : γ i = none
      · simp [m5in, i.2, T, hi]
      · obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp hi
        simp [m5in, i.2, T, hi, hl, h2 i l hl]
    refine ⟨h2Q3Mask T, hm, ⟨?_, ?_⟩, by rw [hγ, m4_code_keep]⟩
    · rw [m4_erased]; exact fun i hi => (h1 i hi).2
    · have := m4_count ω (h2Q3Mask T)
      rw [← hγ, h3] at this; omega
  · rintro ⟨m, hm, ⟨c1, c2⟩, hc⟩
    have hγ := h2q3m5_code_inj (hc.trans (m4_code_keep ω m).symm)
    subst hγ
    refine ⟨fun i hi => ⟨?_, (m4_erased _ ω |>.mp c1) i hi⟩, fun i l hl => ?_, ?_⟩
    · simp [m4keep, (m4_erased _ ω |>.mp c1) i hi]
    · simp only [m4keep] at hl; split_ifs at hl; exact hl
    · have := m4_count ω m; omega

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM5List` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `umap` (M5): the row index of the profile words in a list
-/

namespace APSPResearch
namespace Frontier

noncomputable section

/-- The number of selected elements among the first `r`. -/
def m5row {α : Type} (l : List α) (P : α → Bool) (r : ℕ) : ℕ := ((l.take r).filter P).length

/-- The indicator of a selected element at `r`. -/
def m5ind {α : Type} (l : List α) (P : α → Bool) (r : ℕ) : ℕ :=
  match l[r]? with
  | some x => if P x then 1 else 0
  | none => 0

theorem m5row_succ {α : Type} (l : List α) (P : α → Bool) (r : ℕ) (h : r < l.length) :
    m5row l P (r+1) = m5row l P r + (if P l[r] then 1 else 0) := by
  unfold m5row
  rw [List.take_succ, List.getElem?_eq_getElem h, List.filter_append]
  simp only [Option.toList_some, List.filter_cons, List.filter_nil, List.length_append]
  split_ifs <;> simp

theorem m5ind_eq {α : Type} (l : List α) (P : α → Bool) (r : ℕ) (h : r < l.length) :
    m5ind l P r = if P l[r] then 1 else 0 := by
  unfold m5ind; rw [List.getElem?_eq_getElem h]

theorem m5row_sum {α : Type} (l : List α) (P : α → Bool) :
    ∀ N, N ≤ l.length → ∑ r ∈ Finset.range N, m5ind l P r = m5row l P N
  | 0, _ => by simp [m5row]
  | N+1, h => by
    rw [Finset.sum_range_succ, m5row_sum l P N (by omega), m5row_succ l P N (by omega),
      m5ind_eq l P N (by omega)]

theorem m5row_le {α : Type} (l : List α) (P : α → Bool) (r : ℕ) : m5row l P r ≤ r := by
  unfold m5row
  exact (List.length_filter_le _ _).trans (by simp)

theorem m5row_full {α : Type} (l : List α) (P : α → Bool) : m5row l P l.length = (l.filter P).length := by
  unfold m5row; rw [List.take_length]

theorem m5row_get {α : Type} (l : List α) (P : α → Bool) (r : ℕ) (h : r < l.length)
    (hp : P l[r] = true) :
    ∃ hi : m5row l P r < (l.filter P).length, (l.filter P)[m5row l P r] = l[r] := by
  have hl : l = l.take r ++ l[r] :: l.drop (r+1) := by
    rw [← List.drop_eq_getElem_cons h, List.take_append_drop]
  have hf : l.filter P = (l.take r).filter P ++ l[r] :: (l.drop (r+1)).filter P := by
    conv_lhs => rw [hl]
    rw [List.filter_append, List.filter_cons_of_pos hp]
  have hi : m5row l P r < (l.filter P).length := by
    rw [hf]; simp [m5row]
  refine ⟨hi, ?_⟩
  simp only [hf, m5row]
  rw [List.getElem_append_right (by simp)]
  simp

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM4Cnt` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `keyTab` (M4): the slot index of a cell is the running count
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

/-- Rows of a flat map over `range cat`: the index of an element is the lengths of the earlier
rows plus its index in its row. -/
theorem m4_idx_flat {β : Type} [BEq β] [LawfulBEq β] (row : ℕ → List β) (hdis : ∀ q q', q ≠ q' → ∀ x ∈ row q, x ∉ row q') :
    ∀ (cat p : ℕ) (x : β), p < cat → x ∈ row p →
      ((List.range cat).flatMap row).idxOf x =
        ((List.range p).map fun q => (row q).length).sum + (row p).idxOf x := by
  intro cat
  induction cat with
  | zero => intro p x hp; omega
  | succ cat ih =>
    intro p x hp hx
    rw [List.range_succ, List.flatMap_append]
    by_cases hpc : p < cat
    · have hm : x ∈ (List.range cat).flatMap row :=
        List.mem_flatMap.mpr ⟨p, List.mem_range.mpr hpc, hx⟩
      rw [List.idxOf_append_of_mem hm]; exact ih p x hpc hx
    · have hpe : p = cat := by omega
      subst hpe
      have hn : x ∉ (List.range p).flatMap row := by
        intro h
        obtain ⟨q, hq, hxq⟩ := List.mem_flatMap.mp h
        exact hdis q p (by have := List.mem_range.mp hq; omega) x hxq hx
      rw [List.idxOf_append_of_notMem hn]
      simp [List.length_flatMap]

theorem m4_idx_filter {α : Type} [BEq α] [LawfulBEq α] (P : α → Bool) :
    ∀ (l : List α), l.Nodup → ∀ (k : ℕ) (hk : k < l.length), P l[k] = true →
      (l.filter P).idxOf l[k] = ((l.take k).filter P).length := by
  intro l
  induction l with
  | nil => intro _ k hk; simp at hk
  | cons a t ih =>
    intro hnd k hk hP
    have hnd' := List.nodup_cons.mp hnd
    cases k with
    | zero =>
      have hP' : P a = true := by simpa using hP
      simp [List.filter_cons, hP']
    | succ k =>
      have hk' : k < t.length := by simpa using hk
      have hne : t[k] ≠ a := fun h => hnd'.1 (h ▸ List.getElem_mem hk')
      have := ih hnd'.2 k hk' (by simpa using hP)
      by_cases ha : P a = true
      · simp only [List.getElem_cons_succ, List.filter_cons, ha, if_true, List.take_succ_cons]
        rw [List.idxOf_cons_ne _ hne.symm, this]; simp
      · simp only [List.getElem_cons_succ, List.filter_cons, ha, if_false, List.take_succ_cons]
        simpa using this

theorem m4_idx_map {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β] (f : α → β)
    (hf : Function.Injective f) (a : α) : ∀ l : List α, (l.map f).idxOf (f a) = l.idxOf a
  | [] => by simp
  | b :: t => by
    by_cases h : b = a
    · subst h; simp
    · rw [List.map_cons, List.idxOf_cons_ne _ (fun e => h (hf e)), List.idxOf_cons_ne _ h,
        m4_idx_map f hf a t]

open Classical in
/-- Row `q` of the slot predicate. -/
def m4pp (U : UnitSpec) (Ac : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (S : Ac.Sample) (q : ℕ)
    (γ : Word U.n) : Bool :=
  if h : q < (U.catalog Ac.j).length then
    decide (∃ ω ∈ S ⟨q, h⟩, Ac.KeyFits ρ ⟨q, h⟩ ω (γ, Ac.canonKey ρ)) else false

def m4row (U : UnitSpec) (Ac : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (S : Ac.Sample) (q : ℕ) :
    List (ℕ × ℕ) := ((allWords U.n).filter (m4pp U Ac ρ S q)).map fun γ => (q, h2Q3WordCode γ)

def m4off (U : UnitSpec) (Ac : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (S : Ac.Sample) (q : ℕ) : ℕ :=
  ((List.range q).map fun q' => (m4row U Ac ρ S q').length).sum

theorem m4_off_succ (U : UnitSpec) (Ac : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (S : Ac.Sample) (q : ℕ) :
    m4off U Ac ρ S (q+1) = m4off U Ac ρ S q + (m4row U Ac ρ S q).length := by
  unfold m4off; rw [List.range_succ]; simp

open Classical in
theorem m4_slots_eq (U : UnitSpec) (Ac : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (S : Ac.Sample) :
    h2Q3MSlots U Ac ρ S = (List.range (U.catalog Ac.j).length).flatMap (m4row U Ac ρ S) := by
  unfold h2Q3MSlots
  rw [← List.map_coe_finRange_eq_range, List.flatMap_map]
  refine List.flatMap_congr fun p _ => ?_
  unfold m4row m4pp
  simp only [p.2, dif_pos]

theorem m4_row_dis (U : UnitSpec) (Ac : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (S : Ac.Sample)
    (q q' : ℕ) (h : q ≠ q') : ∀ x ∈ m4row U Ac ρ S q, x ∉ m4row U Ac ρ S q' := by
  intro x hx hx'
  unfold m4row at hx hx'
  obtain ⟨γ, -, rfl⟩ := List.mem_map.mp hx
  obtain ⟨γ', -, e⟩ := List.mem_map.mp hx'
  exact h (by simpa using (Prod.ext_iff.mp e).1.symm)

theorem m4_slots_idx (U : UnitSpec) (Ac : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (S : Ac.Sample)
    (p r : ℕ) (hp : p < (U.catalog Ac.j).length) (hr : r < (allWords U.n).length)
    (hP : m4pp U Ac ρ S p (allWords U.n)[r] = true) :
    (h2Q3MSlots U Ac ρ S).idxOf (p, h2Q3WordCode (allWords U.n)[r]) =
      m4off U Ac ρ S p + m5row (allWords U.n) (m4pp U Ac ρ S p) r := by
  have hmem : (p, h2Q3WordCode (allWords U.n)[r]) ∈ m4row U Ac ρ S p := by
    unfold m4row
    exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨List.getElem_mem hr, hP⟩, rfl⟩
  rw [m4_slots_eq]
  refine (m4_idx_flat (m4row U Ac ρ S) (m4_row_dis U Ac ρ S) _ p _ hp hmem).trans ?_
  congr 1
  unfold m4row m5row
  have hf : Function.Injective fun γ : Word U.n => (p, h2Q3WordCode γ) := fun a b e =>
    h2q3m5_code_inj (by simpa using (Prod.ext_iff.mp e).2)
  rw [m4_idx_map (fun γ : Word U.n => (p, h2Q3WordCode γ)) hf]
  exact m4_idx_filter _ _ (nodup_allWords U.n) r hr hP

theorem m4_slots_len (U : UnitSpec) (Ac : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (S : Ac.Sample) :
    (h2Q3MSlots U Ac ρ S).length = m4off U Ac ρ S (U.catalog Ac.j).length := by
  rw [m4_slots_eq]; simp [List.length_flatMap, m4off]

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM5Ht` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `umap` (M5): Hoare triples over the `Sm` blocks

`HT S pre T post`: from every state satisfying `pre`, `S` runs within `T s` steps to a state
related by `post`. Rules for blocks, sequences, tests, counted loops and cell copies.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable (lim : Limits) (P : Program) (d : ℕ)

def HT (S : Stmt) (pre : SlSt → Prop) (T : SlSt → ℕ) (post : SlSt → SlSt → Prop) : Prop :=
  ∀ (s : SlSt) (r0 : Set ℤ), s.r ⊆ r0 → pre s →
    IEnds lim P d S s.σ r0 (T s) fun σ' r' => ∃ s', post s s' ∧ σ' = s'.σ ∧ s'.r ⊆ r'

variable {lim P d}

theorem HT.mono {S : Stmt} {pre pre' : SlSt → Prop} {T T' : SlSt → ℕ} {post post' : SlSt → SlSt → Prop}
    (h : HT lim P d S pre T post) (hp : ∀ s, pre' s → pre s) (hT : ∀ s, pre' s → T s ≤ T' s)
    (hq : ∀ s s', pre' s → post s s' → post' s s') : HT lim P d S pre' T' post' := by
  intro s r0 hr hs
  refine (h s r0 hr (hp s hs)).mono (hT s hs) ?_
  rintro σ' r' ⟨s', h1, h2, h3⟩
  exact ⟨s', hq s s' hs h1, h2, h3⟩

theorem HT.skip {pre : SlSt → Prop} : HT lim P d .skip pre (fun _ => 0) (fun s s' => s' = s) :=
  fun s r0 hr _ => IEnds.skip ⟨s, rfl, rfl, hr⟩

theorem HT.seq {S1 S2 : Stmt} {pre1 pre2 pre : SlSt → Prop} {T1 T2 T : SlSt → ℕ}
    {post1 post2 post : SlSt → SlSt → Prop}
    (h1 : HT lim P d S1 pre1 T1 post1) (h2 : HT lim P d S2 pre2 T2 post2)
    (hpre : ∀ s, pre s → pre1 s) (hmid : ∀ s s1, pre s → post1 s s1 → pre2 s1)
    (hT1 : ∀ s, pre s → T1 s ≤ T s) (hT : ∀ s s1, pre s → post1 s s1 → T2 s1 ≤ T s - T1 s)
    (hpost : ∀ s s1 s2, pre s → post1 s s1 → post2 s1 s2 → post s s2) :
    HT lim P d (S1 ;; S2) pre T post := by
  intro s r0 hr hs
  refine IEnds.seq (T1 s) (h1 s r0 hr (hpre s hs)) ?_ (hT1 s hs)
  rintro σ' r' ⟨s1, hq1, rfl, hr1⟩
  refine (h2 s1 r' hr1 (hmid s s1 hs hq1)).mono (hT s s1 hs hq1) ?_
  rintro σ'' r'' ⟨s2, hq2, rfl, hr2⟩
  exact ⟨s2, hpost s s1 s2 hs hq1 hq2, rfl, hr2⟩

variable {B : ℕ}

theorem HT.sm (E : SmEnv) (hB : (B : ℤ) ≤ lim.word) (l : List Sm) :
    HT lim P d (smStmt l) (smOk E lim P d B l) (smCost E l) (fun s s' => s' = smRun E l s) := by
  intro s r0 hr hs
  refine (smIEnds E hB l s r0 hr hs).mono le_rfl ?_
  rintro σ' r' ⟨rfl, hr'⟩
  exact ⟨_, rfl, rfl, hr'⟩

theorem HT.ite (hB : (B : ℤ) ≤ lim.word) (c : Cn) {S1 S2 : Stmt} {pre : SlSt → Prop}
    {T : SlSt → ℕ} {post : SlSt → SlSt → Prop} (hc : ∀ s, pre s → c.ok s.ρ B)
    (h1 : HT lim P d S1 (fun s => pre s ∧ c.b s.ρ = true) T post)
    (h2 : HT lim P d S2 (fun s => pre s ∧ c.b s.ρ = false) T post) :
    HT lim P d (.ite c.cond S1 S2) pre (fun s => c.cost+1+T s) post := by
  intro s r0 hr hs
  obtain ⟨hsf, hrd, hh⟩ := Cn.iends_ite (r := r0) (σ := s.σ) (ρ := s.ρ) c hB (fun x => rfl) (hc s hs)
  refine IEnds.ite hsf hrd (fun ht => ?_) (fun ht => ?_) (by rw [Cn.cond_cost]; show _ ≤ c.cost+1+T s; omega)
  · rw [Cn.cond_cost, Nat.add_sub_cancel_left]
    exact h1 s r0 hr ⟨hs, hh.mp ht⟩
  · rw [Cn.cond_cost, Nat.add_sub_cancel_left]
    refine h2 s r0 hr ⟨hs, ?_⟩
    cases hb : c.b s.ρ
    · rfl
    · exact absurd (hh.mpr hb) ht

/-- Counted loops: the invariant `inv j` holds before round `j`; the counter is not written. -/
theorem HT.for (hB : (B : ℤ) ≤ lim.word) (i : ℕ) (hi : Expr) (n : ℕ) (body : Stmt)
    (inv : ℕ → SlSt → Prop) (Tb : ℕ → ℕ)
    (hhi : ∀ j ≤ n, ∀ s, inv j s → slRok s.ρ B hi ∧ slEv s.ρ hi = n)
    (hbody : ∀ j < n, HT lim P d body (fun s => inv j s ∧ s.ρ i = j) (fun _ => Tb j)
      (fun _ s' => s'.ρ i = j ∧ inv (j+1) ⟨Function.update s'.ρ i (j+1), s'.μ, s'.r⟩))
    (hn : (n : ℤ) ≤ lim.word) :
    HT lim P d (Stmt.for i hi body) (fun s => inv 0 ⟨Function.update s.ρ i 0, s.μ, s.r⟩)
      (fun _ => (∑ j ∈ Finset.range n, (hi.cost+Tb j+7))+hi.cost+5)
      (fun _ s' => s'.ρ i = n ∧ inv n s') := by
  intro s r0 hr hs
  refine IEnds.forVar (fun j σ r => ∃ s', inv j s' ∧ σ = s'.σ ∧ s'.r ⊆ r) n Tb ?_ ?_ ?_ ?_ hn le_rfl
  · refine ⟨_, hs, ?_, hr⟩
    simp only [SlSt.σ, State.mk.injEq, and_true]
    exact update_σ_loc s i 0
  · rintro j σ r hj hc ⟨s', hI, rfl, hr'⟩
    have hci : s'.ρ i = j := by simpa [SlSt.σ] using hc
    refine (hbody j hj s' r hr' ⟨hI, hci⟩).mono le_rfl ?_
    rintro σ' r' ⟨s'', ⟨h1, h2⟩, rfl, hr''⟩
    refine ⟨by simpa [SlSt.σ] using congrArg (fun z : ℕ => (z : ℤ)) h1, _, h2, ?_, hr''⟩
    simp only [SlSt.σ, State.mk.injEq, and_true]
    exact update_σ_loc s'' i (j+1)
  · rintro σ r hc ⟨s', hI, rfl, hr'⟩
    have hci : s'.ρ i = n := by simpa [SlSt.σ] using hc
    exact ⟨s', ⟨hci, hI⟩, rfl, hr'⟩
  · rintro j σ r hj hc ⟨s', hI, rfl, hr'⟩
    have := slEsr (r := r) (lim := lim) (σ := s'.σ) (fun x => rfl) hB hi (hhi j hj s' hI).1
    rw [(hhi j hj s' hI).2] at this
    exact ⟨this.1, this.2.1, this.2.2⟩

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM5Pw` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, digit library: `pw(b, n, tab)`, the table `tab[i] = b^i` for `i ≤ n`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

/-- Frame `[b, n, tab, i]`. -/
def h2q3m5PwBody : Stmt :=
  .store (v 2) (k 1) ;;
  Stmt.for 3 (v 1) (.store (v 2 +' v 3 +' k 1) (v 0 *' M (v 2 +' v 3)))

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3m5_pw_loop {σ : State} {r : Set ℤ} {b n tab : ℕ} (hS : Std lim)
    (l0 : σ.loc 0 = b) (l1 : σ.loc 1 = n) (l2 : σ.loc 2 = tab) (hb : 1 ≤ b)
    (hsp : tab+n+1 ≤ lim.space) (hbn : ((b^n : ℕ) : ℤ) ≤ lim.word)
    (m0 : σ.mem tab = 1) (r0 : (tab : ℤ) ∈ r) :
    IEnds lim P d (Stmt.for 3 (v 1) (.store (v 2 +' v 3 +' k 1) (v 0 *' M (v 2 +' v 3))))
      σ r (40*n+40) fun σ' r' =>
      (∀ x, x ≠ 3 → σ'.loc x = σ.loc x) ∧ r ⊆ r' ∧
      (∀ i ≤ n, σ'.mem (tab+i) = ((b^i : ℕ) : ℤ) ∧ ((tab+i : ℕ) : ℤ) ∈ r') ∧
      ∀ z, (z < tab ∨ tab+n+1 ≤ z) → σ'.mem z = σ.mem z := by
  have hsw := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  have hpow : ∀ i ≤ n, b^i ≤ b^n := fun i hi => Nat.pow_le_pow_right hb hi
  refine IEnds.for (fun j σ1 r1 => (∀ x, x ≠ 3 → σ1.loc x = σ.loc x) ∧ r ⊆ r1 ∧
      (∀ i ≤ j, σ1.mem (tab+i) = ((b^i : ℕ) : ℤ) ∧ ((tab+i : ℕ) : ℤ) ∈ r1) ∧
      ∀ z, (z < tab ∨ tab+j+1 ≤ z) → σ1.mem z = σ.mem z) n 30 ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨fun x hx => by simp [Function.update_apply, hx], subset_rfl, fun i hi => ?_,
      fun z _ => rfl⟩
    obtain rfl : i = 0 := by omega
    exact ⟨by simpa using m0, by simpa using r0⟩
  · rintro j σ1 r1 hj hl3 ⟨hloc, hr, hc, hout⟩
    have a0 : σ1.loc 0 = b := by rw [hloc 0 (by omega)]; exact l0
    have a2 : σ1.loc 2 = tab := by rw [hloc 2 (by omega)]; exact l2
    obtain ⟨hcj, hlj⟩ := hc j le_rfl
    have hbj : ((b^(j+1) : ℕ) : ℤ) ≤ lim.word :=
      le_trans (by exact_mod_cast hpow (j+1) (by omega)) hbn
    have hbj' : ((b^j : ℕ) : ℤ) ≤ lim.word :=
      le_trans (by exact_mod_cast hpow j (by omega)) hbn
    have hbw : (b : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (Nat.le_self_pow (by omega) b)) hbn
    have e1 : (b : ℤ) * ((b^j : ℕ) : ℤ) = ((b^(j+1) : ℕ) : ℤ) := by push_cast; ring
    have hT : tab+j < lim.space := by omega
    have hT' : tab+j+1 < lim.space := by omega
    have c1 := cS (tab+j) (by omega)
    have c2 := cS (tab+j+1) (by omega)
    have e2 : (b : ℤ) * (b : ℤ)^j = ((b^(j+1) : ℕ) : ℤ) := by push_cast; ring
    have hbj'' : (b : ℤ)^(j+1) ≤ lim.word := by exact_mod_cast hbj
    have hlj' : (tab : ℤ)+(j : ℤ) ∈ r1 := by exact_mod_cast hlj
    have htn : ((tab : ℤ)+(j : ℤ)).toNat = tab+j := by omega
    have e3 : ((b^j : ℕ) : ℤ) = (b : ℤ)^j := by push_cast; ring
    refine h2q3m5_lastStore (a := v 2 +' v 3 +' k 1) (e := v 0 *' M (v 2 +' v 3)) ?_ ?_ ?_ ?_ ?_
      (by simp [Expr.cost]) ?_
    · m5s [a2, hl3]
    · m5s [a0, a2, hl3, hcj, e2, e3, htn, hbj'', hlj']
    · m5s [a2, hl3]
    · m5s [a2, hl3]
    · m5s [a0, a2, hl3, hcj, e2, e3, htn]
    · simp only [Expr.val, Op.eval, a0, a2, hl3, hcj, htn]
      have hadr : ((tab : ℤ)+(j : ℤ)+((1:ℕ):ℤ)).toNat = tab+j+1 := by omega
      have hadr' : ((tab : ℤ)+(j : ℤ)+((1:ℕ):ℤ)) = ((tab+j+1 : ℕ) : ℤ) := by push_cast; ring
      rw [hadr, hadr']
      refine ⟨trivial, fun x hx => ?_, hr.trans (Set.subset_insert _ _), fun i hi => ?_, fun z hz => ?_⟩
      · simp [Function.update_apply, hx, hloc x hx]
      · by_cases hij : i = j+1
        · subst hij
          rw [show tab+(j+1) = tab+j+1 by omega, Function.update_self, ← e1]
          exact ⟨rfl, Set.mem_insert _ _⟩
        · rw [Function.update_of_ne (by omega)]
          obtain ⟨h1, h2⟩ := hc i (by omega)
          exact ⟨h1, Set.mem_insert_of_mem _ h2⟩
      · rw [Function.update_of_ne (by omega)]
        exact hout z (by omega)
  · intro σ1 r1 hl3 ⟨hloc, hr, hc, hout⟩
    exact ⟨hloc, hr, hc, hout⟩
  · intro j σ1 r1 hj hl3 ⟨hloc, hr, hc, hout⟩
    exact ⟨trivial, by simpa [Expr.val] using (hloc 1 (by omega)).trans l1, trivial⟩
  · exact cS _ (by omega)
  · simp [Expr.cost]; omega

theorem h2q3m5_pw_meets {addr : ℕ} (hP : P[addr]? = some h2q3m5PwBody)
    (mem : ℕ → ℤ) (live : Set ℤ) (b n tab : ℕ) (hS : Std lim) (hb : 1 ≤ b)
    (hsp : tab+n+1 ≤ lim.space) (hbn : ((b^n : ℕ) : ℤ) ≤ lim.word) :
    IMeets lim P addr d [(b : ℤ),(n : ℤ),(tab : ℤ)] mem live (40*n+60)
      (fun ret μ' r' => ret = (b : ℤ) ∧ (∀ z, (z < tab ∨ tab+n+1 ≤ z) → μ' z = mem z) ∧ live ⊆ r' ∧
        ∀ i ≤ n, μ' (tab+i) = ((b^i : ℕ) : ℤ) ∧ ((tab+i : ℕ) : ℤ) ∈ r') := by
  refine IMeets.of_body hP ?_
  unfold h2q3m5PwBody
  have hsw := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  have c1 := cS tab (by omega)
  refine IEnds.seq 10 (h2q3m5_lastStore (Q := fun σ' r' =>
      σ' = { (⟨frame [(b : ℤ),(n : ℤ),(tab : ℤ)], mem⟩ : State) with
        mem := Function.update mem tab 1 } ∧ r' = insert (tab : ℤ) live)
    (a := v 2) (e := k 1) ?_ ?_ ?_ ?_ ?_ (by simp [Expr.cost]) ?_) ?_ (by omega)
  · m5s [frame]
  · m5s [frame]
  · m5s [frame]
  · m5s [frame]
  · m5s [frame]
  · simp [Expr.val, frame]
  · rintro _ _ ⟨rfl, rfl⟩
    refine (h2q3m5_pw_loop (σ := { (⟨frame [(b : ℤ),(n : ℤ),(tab : ℤ)], mem⟩ : State) with
        mem := Function.update mem tab 1 }) (r := insert (tab : ℤ) live) hS (by simp [frame])
      (by simp [frame]) (by simp [frame]) hb hsp hbn (by simp) (Set.mem_insert _ _)).mono
      (by omega) ?_
    rintro σ' r' ⟨hl, hr, hc, hout⟩
    refine ⟨by rw [hl 0 (by omega)]; simp [frame], fun z hz => ?_, fun z hz => hr (Set.mem_insert_of_mem _ hz), hc⟩
    rw [hout z hz]; simp only [Function.update_apply]; rw [if_neg (by omega)]
end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM5Dot` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, digit library: `dot(a, b, c, n) = Σ_{i<n} a[i]·b[i]·c[i]`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

/-- Frame `[a, b, c, n]`; registers `4 i, 5 acc, 6 tmp`. -/
def h2q3m5DotBody : Stmt :=
  .set 5 (k 0) ;;
  Stmt.for 4 (v 3) (.set 6 (M (v 0 +' v 4) *' M (v 1 +' v 4)) ;;
    .set 5 (v 5 +' v 6 *' M (v 2 +' v 4))) ;;
  .set 0 (v 5)

/-- The loop invariant. -/
def h2q3m5DotI (a b c n : ℕ) (A B C : ℕ → ℕ) (mem : ℕ → ℤ) (live : Set ℤ) (j : ℕ) (σ1 : State)
    (r1 : Set ℤ) : Prop :=
  (∀ y, y ≠ 4 → y ≠ 5 → y ≠ 6 → σ1.loc y = (frame [(a : ℤ),(b : ℤ),(c : ℤ),(n : ℤ)]) y) ∧
  σ1.loc 5 = ((∑ i ∈ Finset.range j, A i * B i * C i : ℕ) : ℤ) ∧ σ1.mem = mem ∧ r1 = live

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3m5_dot_meets {addr : ℕ} (hP : P[addr]? = some h2q3m5DotBody)
    (mem : ℕ → ℤ) (live : Set ℤ) (a b c n : ℕ) (A B C : ℕ → ℕ) (hS : Std lim)
    (hA : ∀ i < n, mem (a+i) = (A i : ℤ) ∧ ((a+i : ℕ) : ℤ) ∈ live)
    (hB : ∀ i < n, mem (b+i) = (B i : ℤ) ∧ ((b+i : ℕ) : ℤ) ∈ live)
    (hC : ∀ i < n, mem (c+i) = (C i : ℤ) ∧ ((c+i : ℕ) : ℤ) ∈ live)
    (hsp : a+n ≤ lim.space ∧ b+n ≤ lim.space ∧ c+n ≤ lim.space)
    (hAB : ∀ i < n, ((A i * B i : ℕ) : ℤ) ≤ lim.word)
    (hsum : ((∑ i ∈ Finset.range n, A i * B i * C i : ℕ) : ℤ) ≤ lim.word) :
    IMeets lim P addr d [(a : ℤ),(b : ℤ),(c : ℤ),(n : ℤ)] mem live (60*n+40)
      (fun ret μ' r' => ret = ((∑ i ∈ Finset.range n, A i * B i * C i : ℕ) : ℤ) ∧ μ' = mem ∧ r' = live) := by
  refine IMeets.of_body hP ?_
  unfold h2q3m5DotBody
  have hsw := hS.space_le
  have cS : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hsw
  obtain ⟨hsa, hsb, hsc⟩ := hsp
  have hpart : ∀ j ≤ n, ((∑ i ∈ Finset.range j, A i * B i * C i : ℕ) : ℤ) ≤ lim.word := fun j hj =>
    le_trans (by exact_mod_cast Finset.sum_le_sum_of_subset (Finset.range_mono hj)) hsum
  refine h2q3m5_seqSet (by m5s [frame]) (by m5s [frame]) (by simp [Expr.cost]) ?_
  refine IEnds.seq (60*n+30) (IEnds.for (Q := h2q3m5DotI a b c n A B C mem live n) (h2q3m5DotI a b c n A B C mem live)
    n 50 ?_ ?_ ?_ ?_ (cS _ (by omega)) ?_) ?_ (by simp [Expr.cost])
  · refine ⟨fun y h4 h5 h6 => by simp [Function.update_apply, h4, h5], by simp, rfl, rfl⟩
  · rintro j σ1 r1 hj hl4 ⟨hloc, h5, hm, hr⟩
    subst hr
    have e0 : σ1.loc 0 = a := by rw [hloc 0 (by omega) (by omega) (by omega)]; simp [frame]
    have e1 : σ1.loc 1 = b := by rw [hloc 1 (by omega) (by omega) (by omega)]; simp [frame]
    have e2 : σ1.loc 2 = c := by rw [hloc 2 (by omega) (by omega) (by omega)]; simp [frame]
    have ma := hA j hj
    have mb := hB j hj
    have mc := hC j hj
    have hma : σ1.mem (a+j) = (A j : ℤ) := by rw [hm]; exact ma.1
    have hmb : σ1.mem (b+j) = (B j : ℤ) := by rw [hm]; exact mb.1
    have hmc : σ1.mem (c+j) = (C j : ℤ) := by rw [hm]; exact mc.1
    have la : (a : ℤ) + (j : ℤ) ∈ r1 := by exact_mod_cast ma.2
    have lb : (b : ℤ) + (j : ℤ) ∈ r1 := by exact_mod_cast mb.2
    have lc : (c : ℤ) + (j : ℤ) ∈ r1 := by exact_mod_cast mc.2
    have ta : ((a : ℤ) + (j : ℤ)).toNat = a + j := by omega
    have tb : ((b : ℤ) + (j : ℤ)).toNat = b + j := by omega
    have tc : ((c : ℤ) + (j : ℤ)).toNat = c + j := by omega
    have hab := hAB j hj
    have hp1 := hpart (j+1) (by omega)
    have hp0 := hpart j (by omega)
    have hsucc : ((∑ i ∈ Finset.range (j+1), A i * B i * C i : ℕ) : ℤ) =
        ((∑ i ∈ Finset.range j, A i * B i * C i : ℕ) : ℤ) + (A j : ℤ) * B j * C j := by
      rw [Finset.sum_range_succ]; push_cast; ring
    have hab' : (A j : ℤ) * (B j : ℤ) ≤ lim.word := by exact_mod_cast hab
    have hn1 : (0 : ℤ) ≤ (A j : ℤ) * (B j : ℤ) := by positivity
    have hn2 : (0 : ℤ) ≤ (A j : ℤ) * (B j : ℤ) * (C j : ℤ) := by positivity
    have hsm0 : (0 : ℤ) ≤ ((∑ i ∈ Finset.range j, A i * B i * C i : ℕ) : ℤ) := by positivity
    have hABC : (A j : ℤ) * (B j : ℤ) * (C j : ℤ) ≤ lim.word := by linarith
    have hacc' : ((∑ i ∈ Finset.range j, A i * B i * C i : ℕ) : ℤ) + (A j : ℤ) * (B j : ℤ) * (C j : ℤ) ≤ lim.word := by linarith
    have hacc2 := hacc'
    push_cast at hacc2
    have hsm0' : (0 : ℤ) ≤ ∑ x ∈ Finset.range j, (A x : ℤ) * (B x : ℤ) * (C x : ℤ) := Finset.sum_nonneg (fun _ _ => by positivity)
    have s0 : (a : ℤ) ≤ lim.word := cS a (by omega)
    have s1 : (b : ℤ) ≤ lim.word := cS b (by omega)
    have s2 : (c : ℤ) ≤ lim.word := cS c (by omega)
    have s0j : (a : ℤ) + (j : ℤ) < lim.space := by omega
    have s1j : (b : ℤ) + (j : ℤ) < lim.space := by omega
    have s2j : (c : ℤ) + (j : ℤ) < lim.space := by omega
    refine h2q3m5_seqSet (by m5s [e0, e1, hl4, ta, tb, hma, hmb, la, lb, hab', hn1, s0, s1])
      (by m5s [e0, e1, hl4, ta, tb, hma, hmb, la, lb]) (by simp [Expr.cost]) ?_
    refine h2q3m5_lastSet (by simp [Limits.Addr, abs_le, -abs_mul, Expr.Safe, Expr.val, Op.eval, Function.update_apply, e0, e1, e2, hl4, h5, tc, hmc, lc, hma, hmb, la, lb, ta, tb, hn2, hABC, hacc2, hsm0', hp0]; (try constructorm* _ ∧ _) <;> first | omega | linarith)
      (by m5s [e0, e1, e2, hl4, lc, tc, la, lb, ta, tb, hma, hmb]) (by simp [Expr.cost]) ?_
    refine ⟨by simp [Function.update_apply, hl4], fun y h4 h5' h6 => ?_, ?_, ?_, ?_⟩
    · simp [Function.update_apply, h4, h5', h6, hloc y h4 h5' h6]
    · simp [Function.update_apply, Expr.val, h5, e0, e1, e2, hl4, hmc, tc, hma, hmb, ta, tb, Finset.sum_range_succ]
    · simpa using hm
    · rfl
  · intro σ1 r1 hl4 h; exact h
  · intro j σ1 r1 hj hl4 h
    have e3 : σ1.loc 3 = n := by rw [h.1 3 (by omega) (by omega) (by omega)]; simp [frame]
    exact ⟨trivial, by simpa [Expr.val] using e3, trivial⟩
  · simp [Expr.cost]; nlinarith
  · intro σ1 r1 ⟨hloc, h5, hm, hr⟩
    subst hr
    refine h2q3m5_lastSet (by m5s []) (by m5s []) (by simp [Expr.cost]) ?_
    refine ⟨by simp [Expr.val, h5], hm, rfl⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM5Env` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `umap` (M5): the call environment (`pw`, `dec`, `dot`) of the `Sm` blocks
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The memory after `dec`: digits, nonzero flags, digit weights. -/
def m5DecMem (μ : ℕ → ℤ) (x b n out : ℕ) : ℕ → ℤ := fun z =>
  if out ≤ z ∧ z < out+n then ((h2q3m5Dg x b (z-out) : ℕ) : ℤ)
  else if out+n ≤ z ∧ z < out+2*n then (if h2q3m5Dg x b (z-out-n) = 0 then 0 else 1)
  else if out+2*n ≤ z ∧ z < out+3*n then (((h2q3m5Dg x b (z-out-2*n))*b^(z-out-2*n) : ℕ) : ℤ)
  else μ z

/-- The memory after `pw`. -/
def m5PwMem (μ : ℕ → ℤ) (b n tab : ℕ) : ℕ → ℤ := fun z =>
  if tab ≤ z ∧ z < tab+n+1 then ((b^(z-tab) : ℕ) : ℤ) else μ z

/-- The calls: `a+1 = pw`, `a+2 = dec`, `a+3 = dot`. -/
def m5E (a : ℕ) : SmEnv where
  O := fun p args μ =>
    if p = a+1 then args.getD 0 0
    else if p = a+2 then h2q3m5Acc (fun t => (μ (args.getD 5 0+t)).toNat) (args.getD 0 0)
      (args.getD 1 0) (args.getD 2 0) (args.getD 2 0)
    else ∑ i ∈ Finset.range (args.getD 3 0), (μ (args.getD 0 0+i)).toNat *
      (μ (args.getD 1 0+i)).toNat * (μ (args.getD 2 0+i)).toNat
  Mf := fun p args μ =>
    if p = a+1 then m5PwMem μ (args.getD 0 0) (args.getD 1 0) (args.getD 2 0)
    else if p = a+2 then m5DecMem μ (args.getD 0 0) (args.getD 1 0) (args.getD 2 0) (args.getD 4 0)
    else μ
  Rf := fun p args r =>
    if p = a+1 then r ∪ m3cells (args.getD 2 0) (args.getD 1 0+1)
    else if p = a+2 then r ∪ m3cells (args.getD 4 0) (3*args.getD 2 0)
    else r
  Tc := fun p args =>
    if p = a+1 then 40*args.getD 1 0+60
    else if p = a+2 then args.getD 2 0*(30*args.getD 1 0+210)+40
    else 60*args.getD 3 0+40

section

variable {lim : Limits} {P : Program} {d B a : ℕ}

theorem m5_ok_pw (hP : P[a+1]? = some h2q3m5PwBody) (es : List Expr) (x : ℕ) (s : SlSt)
    (b n tab : ℕ) (hes : es.map (slEv s.ρ) = [b, n, tab]) (hrok : ∀ e ∈ es, slRok s.ρ B e)
    (hd : d < lim.depth) (hS : Std lim) (hb : 1 ≤ b) (hsp : tab+n+1 ≤ lim.space)
    (hbn : ((b^n : ℕ) : ℤ) ≤ lim.word) :
    Sm.ok (m5E a) lim P d B (.call (a+1) es x) s := by
  refine ⟨hrok, hd, ?_, fun r0 hr0 => ?_⟩
  · simp only [hes, m5E, ite_true, List.getD_cons_zero, List.getD_cons_succ]
    exact Set.subset_union_left
  · simp only [hes, m5E, ite_true, List.map_cons, List.map_nil, List.getD_cons_zero,
      List.getD_cons_succ, List.getD_nil]
    refine (h2q3m5_pw_meets (d := d+1) hP s.μ r0 b n tab hS hb hsp hbn).mono le_rfl ?_
    rintro ret μ' r' ⟨hret, hout, hlive, hcell⟩
    refine ⟨hret, ?_, Set.union_subset (hr0.trans hlive) ?_⟩
    · funext z
      unfold m5PwMem
      split_ifs with h
      · have := (hcell (z-tab) (by omega)).1
        rwa [show tab + (z-tab) = z by omega] at this
      · exact hout z (by omega)
    · intro z ⟨h1, h2⟩
      have := (hcell (z.toNat-tab) (by omega)).2
      have e : ((tab+(z.toNat-tab) : ℕ) : ℤ) = z := by omega
      rwa [e] at this

theorem m5_ok_dec (hP : P[a+2]? = some h2q3m5DecBody) (es : List Expr) (x' : ℕ) (s : SlSt)
    (x b n pw out perm : ℕ) (hes : es.map (slEv s.ρ) = [x, b, n, pw, out, perm])
    (hrok : ∀ e ∈ es, slRok s.ρ B e) (hd : d < lim.depth) (hS : Std lim) (hb : 2 ≤ b)
    (hx : x < b^n) (hbn : ((b^n : ℕ) : ℤ) ≤ lim.word) (hsp : out+3*n ≤ lim.space)
    (hpm : ∀ k ≤ n, s.μ (pw+k) = ((b^k : ℕ) : ℤ) ∧ ((pw+k : ℕ) : ℤ) ∈ s.r)
    (hpo : pw+n+1 ≤ out ∨ out+3*n ≤ pw) (hpl : pw+n < lim.space)
    (hperm : ∀ t < b, ∃ y : ℕ, s.μ (perm+t) = (y : ℤ) ∧ y < b ∧ ((perm+t : ℕ) : ℤ) ∈ s.r)
    (hpoo : perm+b ≤ out ∨ out+3*n ≤ perm) (hpeS : perm+b ≤ lim.space) :
    Sm.ok (m5E a) lim P d B (.call (a+2) es x') s := by
  have hne : a+2 ≠ a+1 := by omega
  refine ⟨hrok, hd, ?_, fun r0 hr0 => ?_⟩
  · simp only [hes, m5E, hne, ite_true, ite_false, List.getD_cons_zero, List.getD_cons_succ]
    exact Set.subset_union_left
  · simp only [hes, m5E, hne, ite_true, ite_false, List.map_cons, List.map_nil, List.getD_cons_zero,
      List.getD_cons_succ, List.getD_nil]
    refine (h2q3m5_dec_meets (d := d+1) hP s.μ r0 x b n pw out perm
      (fun t => (s.μ (perm+t)).toNat) hS hb hx (fun t ht => ?_) hbn hsp
      (fun k hk => ⟨(hpm k hk).1, hr0 (hpm k hk).2⟩) hpo hpl
      (fun t ht => ?_) hpoo hpeS).mono le_rfl ?_
    · obtain ⟨y, h1, h2, -⟩ := hperm t ht; simp only [h1, Int.toNat_natCast]; exact h2
    · obtain ⟨y, h1, h2, h3⟩ := hperm t ht
      exact ⟨by simp [h1], hr0 h3⟩
    rintro ret μ' r' ⟨hret, hout, hlive, hcell⟩
    refine ⟨hret, ?_, Set.union_subset (hr0.trans hlive) ?_⟩
    · funext z
      unfold m5DecMem
      by_cases h1 : out ≤ z ∧ z < out+n
      · rw [if_pos h1]
        have := (hcell (z-out) (by omega)).1
        rwa [show out + (z-out) = z by omega] at this
      rw [if_neg h1]
      by_cases h2 : out+n ≤ z ∧ z < out+2*n
      · rw [if_pos h2]
        have := (hcell (z-out-n) (by omega)).2.1
        rwa [show out + n + (z-out-n) = z by omega] at this
      rw [if_neg h2]
      by_cases h3 : out+2*n ≤ z ∧ z < out+3*n
      · rw [if_pos h3]
        have := (hcell (z-out-2*n) (by omega)).2.2.1
        rwa [show out + 2*n + (z-out-2*n) = z by omega] at this
      rw [if_neg h3]
      exact hout z (by omega)
    · intro z ⟨h1, h2⟩
      have hz : z = ((z.toNat : ℕ) : ℤ) := by omega
      rw [hz]
      by_cases g1 : z.toNat < out+n
      · have := (hcell (z.toNat-out) (by omega)).2.2.2.1
        rwa [show out + (z.toNat-out) = z.toNat by omega] at this
      by_cases g2 : z.toNat < out+2*n
      · have := (hcell (z.toNat-out-n) (by omega)).2.2.2.2.1
        rwa [show out + n + (z.toNat-out-n) = z.toNat by omega] at this
      · have := (hcell (z.toNat-out-2*n) (by omega)).2.2.2.2.2
        rwa [show out + 2*n + (z.toNat-out-2*n) = z.toNat by omega] at this

theorem m5_ok_dot (hP : P[a+3]? = some h2q3m5DotBody) (es : List Expr) (x' : ℕ) (s : SlSt)
    (pa pb pc n : ℕ) (hes : es.map (slEv s.ρ) = [pa, pb, pc, n])
    (hrok : ∀ e ∈ es, slRok s.ρ B e) (hd : d < lim.depth) (hS : Std lim)
    (hA : ∀ i < n, 0 ≤ s.μ (pa+i) ∧ ((pa+i : ℕ) : ℤ) ∈ s.r)
    (hB' : ∀ i < n, 0 ≤ s.μ (pb+i) ∧ ((pb+i : ℕ) : ℤ) ∈ s.r)
    (hC : ∀ i < n, 0 ≤ s.μ (pc+i) ∧ ((pc+i : ℕ) : ℤ) ∈ s.r)
    (hsp : pa+n ≤ lim.space ∧ pb+n ≤ lim.space ∧ pc+n ≤ lim.space)
    (hAB : ∀ i < n, (((s.μ (pa+i)).toNat * (s.μ (pb+i)).toNat : ℕ) : ℤ) ≤ lim.word)
    (hsum : ((∑ i ∈ Finset.range n, (s.μ (pa+i)).toNat * (s.μ (pb+i)).toNat *
      (s.μ (pc+i)).toNat : ℕ) : ℤ) ≤ lim.word) :
    Sm.ok (m5E a) lim P d B (.call (a+3) es x') s := by
  have hne1 : a+3 ≠ a+1 := by omega
  have hne2 : a+3 ≠ a+2 := by omega
  refine ⟨hrok, hd, ?_, fun r0 hr0 => ?_⟩
  · simp only [hes, m5E, hne1, hne2, ite_true, ite_false]
    exact subset_rfl
  · simp only [hes, m5E, hne1, hne2, ite_true, ite_false, List.map_cons, List.map_nil,
      List.getD_cons_zero, List.getD_cons_succ, List.getD_nil]
    refine (h2q3m5_dot_meets (d := d+1) hP s.μ r0 pa pb pc n (fun i => (s.μ (pa+i)).toNat)
      (fun i => (s.μ (pb+i)).toNat) (fun i => (s.μ (pc+i)).toNat) hS
      (fun i hi => ⟨by simp [Int.toNat_of_nonneg (hA i hi).1], hr0 (hA i hi).2⟩)
      (fun i hi => ⟨by simp [Int.toNat_of_nonneg (hB' i hi).1], hr0 (hB' i hi).2⟩)
      (fun i hi => ⟨by simp [Int.toNat_of_nonneg (hC i hi).1], hr0 (hC i hi).2⟩) hsp hAB hsum).mono
      le_rfl ?_
    rintro ret μ' r' ⟨hret, rfl, rfl⟩
    exact ⟨hret, rfl, hr0⟩


end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM5Code` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `umap` (M5): the program

Frame `[u, kt, um, ws]`. Registers: `4 n, 5 h, 6 L, 7 j, 8 catJ, 9 cat, 10 Σρ, 11 pw2, 12 perm5,
13 id5, 14 id2, 15 ltr, 16 ba, 17 bb, 18 5^n, 19 rank, 20 row, 21 code, 22 Σnz, 23 prefix,
24 shell, 25 flag, 26 outside code, 27 junk, 28 catalog row, 29.. temporaries`.
Scratch at `ws`: `pw5 (n+1)`, `pw2 (n+1)`, `perm5 (5)`, `id5 (5)`, `id2 (2)`, then the three arrays
`ltr`, `ba`, `bb` of `3n` cells (digits, nonzero flags, digit weights).
Callees: `a+1 = pw`, `a+2 = dec`, `a+3 = dot`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- One shell of a prefix of a word: the resolved count of the shell against `ρ_d`. -/
def m5ShellBody (a : ℕ) : List Sm :=
  [.ld 29 (((v 28 +' v 7) -' v 24) -' k 1), .ld 30 ((v 28 +' v 7) -' v 24),
   .call (a+2) [v 29, k 2, v 4, v 11, v 16, v 14] 27,
   .call (a+2) [v 30, k 2, v 4, v 11, v 17, v 14] 27,
   .call (a+3) [v 15 +' v 4, v 16, v 16, v 4] 31,
   .call (a+3) [v 15 +' v 4, v 16, v 17, v 4] 32,
   .set 31 (v 31 -' v 32),
   .ld 33 ((v 0 +' k 11) +' v 24),
   .cset (.lt (v 31) (v 33)) 25 (k 1), .cset (.lt (v 33) (v 31)) 25 (k 1)]

/-- Start of a prefix: clear the flag, the catalog row. -/
def m5PreP : List Sm := [.set 25 (k 0), .set 28 (v 8 +' ((v 6 +' k 2) *' v 23))]

/-- End of a prefix: the outside code of the word. -/
def m5PostP (a : ℕ) : List Sm :=
  [.ld 30 (v 28), .call (a+2) [v 30, k 2, v 4, v 11, v 16, v 14] 27,
   .call (a+3) [v 15 +' (k 2 *' v 4), v 16, v 16, v 4] 31, .set 26 (v 21 -' v 31)]

/-- The address of the entry of the current row and prefix. -/
def m5Cell : Expr := (v 2 +' (v 20 *' v 9)) +' v 23

/-- The slot table address of the current prefix and outside code. -/
def m5KtAddr : Expr := (v 1 +' (v 23 *' v 18)) +' v 26

/-- The store of the entry. -/
def m5Store : Stmt :=
  .ite (Cn.eq (v 25) (k 0)).cond (.store m5Cell (M m5KtAddr)) (smStmt [.stm1 m5Cell (k 0)])

/-- One prefix of a word. -/
def m5PBody (a : ℕ) : Stmt :=
  smStmt m5PreP ;; (Stmt.for 24 (v 7) (smStmt (m5ShellBody a)) ;; (smStmt (m5PostP a) ;; m5Store))

/-- The word-level pass: all prefixes, then the next row. -/
def m5Pass (a : ℕ) : Stmt :=
  Stmt.for 23 (v 9) (m5PBody a) ;; smStmt [.set 20 (v 20 +' k 1)]

/-- The decoding of word `r` and its test. -/
def m5W1 (a : ℕ) : List Sm :=
  [.call (a+2) [v 19, k 5, v 4, v 3, v 15, v 12] 21,
   .call (a+2) [v 21, k 5, v 4, v 3, v 15, v 13] 27,
   .call (a+3) [v 15 +' v 4, v 15 +' v 4, v 15 +' v 4, v 4] 22]

/-- The test: the word is a profile word. -/
def m5Test : Cn := .eq (v 4 +' v 10) (v 5 +' v 22)

/-- One rank. -/
def m5RBody (a : ℕ) : Stmt := smStmt (m5W1 a) ;; Stmt.ite m5Test.cond (m5Pass a) .skip

/-- The sum of `ρ`. -/
def m5SumBody : List Sm := [.ld 27 ((v 0 +' k 11) +' v 24), .set 10 (v 10 +' v 27)]

/-- The setup: context, addresses, tables. -/
def m5Setup (a : ℕ) : List Sm :=
  [.ld 4 (v 0), .ld 5 (v 0 +' k 1), .ld 6 (v 0 +' k 2), .ld 7 (v 0 +' k 3), .ld 8 (v 0 +' k 4),
   .ld 9 (v 0 +' k 5),
   .set 11 ((v 3 +' v 4) +' k 1), .set 12 (((v 3 +' (k 2 *' v 4)) +' k 2)),
   .set 13 (v 12 +' k 5), .set 14 (v 13 +' k 5), .set 15 (v 14 +' k 2),
   .set 16 (v 15 +' (k 3 *' v 4)), .set 17 (v 16 +' (k 3 *' v 4)),
   .st (v 12) (k 0), .st (v 12 +' k 1) (k 1), .st (v 12 +' k 2) (k 3), .st (v 12 +' k 3) (k 2),
   .st (v 12 +' k 4) (k 4),
   .st (v 13) (k 0), .st (v 13 +' k 1) (k 1), .st (v 13 +' k 2) (k 2), .st (v 13 +' k 3) (k 3),
   .st (v 13 +' k 4) (k 4), .st (v 14) (k 0), .st (v 14 +' k 1) (k 1),
   .call (a+1) [k 5, v 4, v 3] 27, .call (a+1) [k 2, v 4, v 11] 27,
   .ld 18 (v 3 +' v 4), .set 10 (k 0)]

/-- The procedure. -/
def m5Main (a : ℕ) : Stmt :=
  smStmt (m5Setup a) ;; (Stmt.for 24 (v 6 +' k 1) (smStmt m5SumBody) ;; Stmt.for 19 (v 18) (m5RBody a))

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM5Cfg` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `umap` (M5): the configuration, register and table predicates
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The numbers of a run. -/
structure M5C (lim : Limits) (B : ℕ) where
  u : ℕ
  kt : ℕ
  um : ℕ
  ws : ℕ
  n : ℕ
  h : ℕ
  L : ℕ
  j : ℕ
  catJ : ℕ
  cat : ℕ
  top : ℕ
  din : ℕ
  hS : Std lim
  hBw : (B : ℤ) ≤ lim.word
  hBs : lim.space ≤ B
  h5B : 5^n ≤ B
  hnB : n*(L+3)+200 ≤ B
  hj : j ≤ L
  hkt : kt+cat*5^n ≤ top
  hctx : u+11+3*(L+1) ≤ top
  hcat : catJ+(L+2)*cat ≤ top
  htop : top ≤ um
  hum : um+din*cat ≤ ws
  hws : ws+((n+2)^2+4*(n+L+4)+16) ≤ lim.space

namespace M5C

variable {lim : Limits} {B : ℕ} (c : M5C lim B)

/-- The addresses of the scratch. -/
def pw2 : ℕ := c.ws+c.n+1
def pm5 : ℕ := c.ws+2*c.n+2
def i5 : ℕ := c.ws+2*c.n+7
def i2 : ℕ := c.ws+2*c.n+12
def ltr : ℕ := c.ws+2*c.n+14
def ba : ℕ := c.ws+5*c.n+14
def bb : ℕ := c.ws+8*c.n+14
def en : ℕ := c.ws+11*c.n+14

theorem en_le : c.en ≤ c.ws+((c.n+2)^2+4*(c.n+c.L+4)+16) := by
  unfold en; nlinarith [Nat.zero_le c.L, Nat.zero_le c.n]

theorem en_sp : c.en ≤ lim.space := by
  have := c.en_le; have := c.hws; omega

end M5C

/-- The registers of the run (all but the loop variables and temporaries). -/
def M5Regs {lim : Limits} {B : ℕ} (c : M5C lim B) (s : SlSt) : Prop :=
  s.ρ 0 = c.u ∧ s.ρ 1 = c.kt ∧ s.ρ 2 = c.um ∧ s.ρ 3 = c.ws ∧ s.ρ 4 = c.n ∧ s.ρ 5 = c.h ∧
  s.ρ 6 = c.L ∧ s.ρ 7 = c.j ∧ s.ρ 8 = c.catJ ∧ s.ρ 9 = c.cat ∧ s.ρ 11 = c.pw2 ∧ s.ρ 12 = c.pm5 ∧
  s.ρ 13 = c.i5 ∧ s.ρ 14 = c.i2 ∧ s.ρ 15 = c.ltr ∧ s.ρ 16 = c.ba ∧ s.ρ 17 = c.bb ∧
  s.ρ 18 = 5^c.n

/-- The tables of the scratch: powers of `5` and `2`, the permutation and the identities. -/
def M5Tabs {lim : Limits} {B : ℕ} (c : M5C lim B) (μ : ℕ → ℤ) (r : Set ℤ) : Prop :=
  (∀ k ≤ c.n, μ (c.ws+k) = ((5^k : ℕ) : ℤ) ∧ ((c.ws+k : ℕ) : ℤ) ∈ r) ∧
  (∀ k ≤ c.n, μ (c.pw2+k) = ((2^k : ℕ) : ℤ) ∧ ((c.pw2+k : ℕ) : ℤ) ∈ r) ∧
  (∀ t < 5, μ (c.pm5+t) = ((h2q3m5Pi t : ℕ) : ℤ) ∧ ((c.pm5+t : ℕ) : ℤ) ∈ r) ∧
  (∀ t < 5, μ (c.i5+t) = ((t : ℕ) : ℤ) ∧ ((c.i5+t : ℕ) : ℤ) ∈ r) ∧
  (∀ t < 2, μ (c.i2+t) = ((t : ℕ) : ℤ) ∧ ((c.i2+t : ℕ) : ℤ) ∈ r)

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM5Stp` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `umap` (M5): step lemmas for the `Sm` blocks
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem smOk_cons_of {E : SmEnv} {lim : Limits} {P : Program} {d B : ℕ} {a : Sm} {l : List Sm}
    {s : SlSt} (hok : a.ok E lim P d B s)
    (hrest : ∀ s', s' = a.step E s → smOk E lim P d B l s') : smOk E lim P d B (a :: l) s :=
  ⟨hok, hrest _ rfl⟩

theorem smRun_cons (E : SmEnv) (a : Sm) (l : List Sm) (s : SlSt) :
    smRun E (a :: l) s = smRun E l (a.step E s) := rfl

theorem m5DecMem_out {μ : ℕ → ℤ} {x b n out z : ℕ} (h : z < out ∨ out+3*n ≤ z) :
    m5DecMem μ x b n out z = μ z := by
  unfold m5DecMem; split_ifs <;> first | omega | rfl

theorem m5DecMem_dg {μ : ℕ → ℤ} {x b n out k : ℕ} (hk : k < n) :
    m5DecMem μ x b n out (out+k) = ((h2q3m5Dg x b k : ℕ) : ℤ) := by
  unfold m5DecMem; rw [if_pos (by omega)]; simp only [Nat.add_sub_cancel_left]

theorem m5DecMem_nz {μ : ℕ → ℤ} {x b n out k : ℕ} (hk : k < n) :
    m5DecMem μ x b n out (out+n+k) = (if h2q3m5Dg x b k = 0 then 0 else 1) := by
  unfold m5DecMem; rw [if_neg (by omega), if_pos (by omega)]
  simp only [show out+n+k-out-n = k by omega]

theorem m5DecMem_dp {μ : ℕ → ℤ} {x b n out k : ℕ} (hk : k < n) :
    m5DecMem μ x b n out (out+2*n+k) = (((h2q3m5Dg x b k)*b^k : ℕ) : ℤ) := by
  unfold m5DecMem; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  simp only [show out+2*n+k-out-2*n = k by omega]

theorem m5PwMem_out {μ : ℕ → ℤ} {b n tab z : ℕ} (h : z < tab ∨ tab+n+1 ≤ z) :
    m5PwMem μ b n tab z = μ z := by
  unfold m5PwMem; rw [if_neg (by omega)]

theorem m5PwMem_val {μ : ℕ → ℤ} {b n tab k : ℕ} (hk : k ≤ n) :
    m5PwMem μ b n tab (tab+k) = ((b^k : ℕ) : ℤ) := by
  unfold m5PwMem; rw [if_pos (by omega)]; simp

theorem m3cells_mem {a l z : ℕ} : ((z : ℕ) : ℤ) ∈ m3cells a l ↔ a ≤ z ∧ z < a+l := by
  simp only [m3cells, Set.mem_setOf_eq]; constructor <;> intro h <;> omega

theorem m5E_Ofst (a : ℕ) (args : List ℕ) (μ : ℕ → ℤ) : (m5E a).O (a+1) args μ = args.getD 0 0 := by
  simp [m5E]

theorem m5E_Odec (a : ℕ) (args : List ℕ) (μ : ℕ → ℤ) : (m5E a).O (a+2) args μ =
    h2q3m5Acc (fun t => (μ (args.getD 5 0+t)).toNat) (args.getD 0 0) (args.getD 1 0)
      (args.getD 2 0) (args.getD 2 0) := by
  simp [m5E]

theorem m5E_Odot (a : ℕ) (args : List ℕ) (μ : ℕ → ℤ) : (m5E a).O (a+3) args μ =
    ∑ i ∈ Finset.range (args.getD 3 0), (μ (args.getD 0 0+i)).toNat *
      (μ (args.getD 1 0+i)).toNat * (μ (args.getD 2 0+i)).toNat := by
  simp [m5E]

theorem m5E_Mpw (a : ℕ) (args : List ℕ) (μ : ℕ → ℤ) : (m5E a).Mf (a+1) args μ =
    m5PwMem μ (args.getD 0 0) (args.getD 1 0) (args.getD 2 0) := by
  simp [m5E]

theorem m5E_Mdec (a : ℕ) (args : List ℕ) (μ : ℕ → ℤ) : (m5E a).Mf (a+2) args μ =
    m5DecMem μ (args.getD 0 0) (args.getD 1 0) (args.getD 2 0) (args.getD 4 0) := by
  simp [m5E]

theorem m5E_Mdot (a : ℕ) (args : List ℕ) (μ : ℕ → ℤ) : (m5E a).Mf (a+3) args μ = μ := by
  simp [m5E]

theorem m5E_Tdec (a : ℕ) (args : List ℕ) : (m5E a).Tc (a+2) args =
    args.getD 2 0*(30*args.getD 1 0+210)+40 := by
  simp [m5E]

theorem m5E_Tdot (a : ℕ) (args : List ℕ) : (m5E a).Tc (a+3) args = 60*args.getD 3 0+40 := by
  simp [m5E]

theorem m5E_Rpw (a : ℕ) (args : List ℕ) (r : Set ℤ) : (m5E a).Rf (a+1) args r =
    r ∪ m3cells (args.getD 2 0) (args.getD 1 0+1) := by
  simp [m5E]

theorem m5E_Rdec (a : ℕ) (args : List ℕ) (r : Set ℤ) : (m5E a).Rf (a+2) args r =
    r ∪ m3cells (args.getD 4 0) (3*args.getD 2 0) := by
  simp [m5E]

theorem m5E_Rdot (a : ℕ) (args : List ℕ) (r : Set ℤ) : (m5E a).Rf (a+3) args r = r := by
  simp [m5E]

/-- Bounds of a dot product of indicator-like arrays. -/
theorem m5_dotbnd (n : ℕ) (A B C : ℕ → ℕ) (hA : ∀ i < n, A i ≤ 1) (hB : ∀ i < n, B i ≤ 1)
    (hC : ∀ i < n, C i ≤ 1) :
    (∀ i < n, A i * B i ≤ 1) ∧ ∑ i ∈ Finset.range n, A i * B i * C i ≤ n := by
  refine ⟨fun i hi => by have := hA i hi; have := hB i hi; nlinarith, ?_⟩
  calc ∑ i ∈ Finset.range n, A i * B i * C i ≤ ∑ i ∈ Finset.range n, 1 :=
        Finset.sum_le_sum fun i hi => by
          have hi' := Finset.mem_range.mp hi
          have := hA i hi'; have := hB i hi'; have := hC i hi'
          calc A i * B i * C i ≤ 1*1*1 := Nat.mul_le_mul (Nat.mul_le_mul ‹_› ‹_›) ‹_›
            _ = 1 := rfl
    _ = n := by simp

section QT

variable {lim : Limits} {P : Program} {d B : ℕ} (E : SmEnv)

/-- A block is safe, within `T` steps, and ends in a state with `Q`. -/
def smOkQT (l : List Sm) (s : SlSt) (T : ℕ) (Q : SlSt → Prop) : Prop :=
  smOk E lim P d B l s ∧ smCost E l s ≤ T ∧ Q (smRun E l s)

theorem smOkQT_nil {s : SlSt} {T : ℕ} {Q : SlSt → Prop} (h : Q s) :
    smOkQT (lim := lim) (P := P) (d := d) (B := B) E [] s T Q := ⟨trivial, Nat.zero_le _, h⟩

theorem smOkQT_cons {a : Sm} {l : List Sm} {s : SlSt} {T T1 T2 : ℕ} {Q : SlSt → Prop}
    (hok : a.ok E lim P d B s) (hc : a.cost E s ≤ T1)
    (hrest : ∀ s', s' = a.step E s → smOkQT (lim := lim) (P := P) (d := d) (B := B) E l s' T2 Q)
    (hT : T1 + T2 ≤ T) : smOkQT (lim := lim) (P := P) (d := d) (B := B) E (a :: l) s T Q := by
  obtain ⟨h1, h2, h3⟩ := hrest _ rfl
  exact ⟨⟨hok, h1⟩, by simp only [smCost]; omega, h3⟩

theorem HT.smQT (hB : (B : ℤ) ≤ lim.word) (l : List Sm) (pre : SlSt → Prop) (T : ℕ)
    (Q : SlSt → SlSt → Prop)
    (h : ∀ s, pre s → smOkQT (lim := lim) (P := P) (d := d) (B := B) E l s T (Q s)) :
    HT lim P d (smStmt l) pre (fun _ => T) Q := by
  intro s r0 hr hs
  obtain ⟨h1, h2, h3⟩ := h s hs
  refine (smIEnds E hB l s r0 hr h1).mono h2 ?_
  rintro σ' r' ⟨rfl, hr'⟩
  exact ⟨_, h3, rfl, hr'⟩

end QT

/-- The side conditions of the checks. -/
macro "m5ok" " [" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (simp [Sm.ok, slEv, slRok, Function.update_apply, $ts,*] <;>
    (try (constructorm* _ ∧ _)) <;> first | omega | assumption))

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM5Shell` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `umap` (M5): one shell of a prefix of a word
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- Everything installed: the three leaves. -/
structure M5Inst (P : Program) (a : ℕ) : Prop where
  pw : P[a+1]? = some h2q3m5PwBody
  dec : P[a+2]? = some h2q3m5DecBody
  dot : P[a+3]? = some h2q3m5DotBody

/-- The state at the start of the shell `dd`. -/
structure M5ShIn {lim : Limits} {B : ℕ} (c : M5C lim B) (s : SlSt) (dd row m1 m0 rho : ℕ)
    (nzv : ℕ → ℕ) : Prop where
  regs : M5Regs c s
  tabs : M5Tabs c s.μ s.r
  r24 : s.ρ 24 = dd
  r28 : s.ρ 28 = row
  hdd : dd < c.j
  hrow : row+c.L+2 ≤ c.top
  mk1 : s.μ (row+c.j-dd-1) = (m1 : ℤ) ∧ ((row+c.j-dd-1 : ℕ) : ℤ) ∈ s.r ∧ m1 < 2^c.n
  mk0 : s.μ (row+c.j-dd) = (m0 : ℤ) ∧ ((row+c.j-dd : ℕ) : ℤ) ∈ s.r ∧ m0 < 2^c.n
  hrho : s.μ (c.u+11+dd) = (rho : ℤ) ∧ ((c.u+11+dd : ℕ) : ℤ) ∈ s.r
  nz : ∀ k < c.n, s.μ (c.ltr+c.n+k) = (nzv k : ℤ) ∧ nzv k ≤ 1 ∧ ((c.ltr+c.n+k : ℕ) : ℤ) ∈ s.r

/-- The two dot products of a shell. -/
def m5Dot (n : ℕ) (nzv : ℕ → ℕ) (x y : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, nzv k * h2q3m5Dg x 2 k * h2q3m5Dg y 2 k


section

variable {lim : Limits} {P : Program} {d B a : ℕ}

set_option maxHeartbeats 4000000 in
theorem m5_shell (c : M5C lim B) (hI : M5Inst P a) (hd : d < lim.depth) (s : SlSt)
    (dd row m1 m0 rho : ℕ) (nzv : ℕ → ℕ) (h : M5ShIn c s dd row m1 m0 rho nzv) :
    smOkQT (lim := lim) (P := P) (d := d) (B := B) (m5E a) (m5ShellBody a) s (700*c.n+500) (fun s' =>
      (∀ y, y ≠ 25 → y ≠ 27 → y ≠ 29 → y ≠ 30 → y ≠ 31 → y ≠ 32 → y ≠ 33 → s'.ρ y = s.ρ y) ∧
      s'.ρ 25 = (if m5Dot c.n nzv m1 m1 - m5Dot c.n nzv m1 m0 = rho then s.ρ 25 else 1) ∧
      (∀ z, (z < c.ba ∨ c.ba+3*c.n ≤ z) → (z < c.bb ∨ c.bb+3*c.n ≤ z) → s'.μ z = s.μ z) ∧
      s.r ⊆ s'.r) := by
  obtain ⟨⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r11, r12, r13, r14, r15, r16, r17, r18⟩, ⟨tw5, tw2, tpm, ti5, ti2⟩,
    r24, r28, hdd, hrow, ⟨hm1, hl1, hx1⟩, ⟨hm0, hl0, hx0⟩, ⟨hrh, hlr⟩, hnz⟩ := h
  have hB := c.hBs; have hjL := c.hj; have hcat := c.hcat; have htop := c.htop; have hum := c.hum
  have hctx := c.hctx; have hws := c.hws; have hsp0 := c.en_sp; have hnB := c.hnB; have h5B := c.h5B
  have eb : c.ba = c.ws+5*c.n+14 := rfl
  have ebb : c.bb = c.ws+8*c.n+14 := rfl
  have el : c.ltr = c.ws+2*c.n+14 := rfl
  have ep : c.pw2 = c.ws+c.n+1 := rfl
  have ei : c.i2 = c.ws+2*c.n+12 := rfl
  have een : c.en = c.ws+11*c.n+14 := rfl
  have h2n : 2^c.n ≤ B := le_trans (Nat.pow_le_pow_left (by norm_num) _) h5B
  have hword : ((2^c.n : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h2n) c.hBw
  unfold m5ShellBody
  -- step 1
  refine smOkQT_cons _ (T1 := 10) (T2 := 700*c.n+500-10) ?_ ?_ (fun s1 e1 => ?_) (by omega)
  · m5ok [r28, r7, r24, hm1, hl1]
  · simp [Sm.cost, Expr.cost]
  have ρ1 : s1.ρ = Function.update s.ρ 29 m1 := by
    rw [e1]; simp [Sm.step, slEv, r28, r7, r24, hm1]
  have μ1 : s1.μ = s.μ := by rw [e1]; rfl
  have rr1 : s1.r = s.r := by rw [e1]; rfl
  -- step 2
  refine smOkQT_cons _ (T1 := 10) (T2 := 700*c.n+500-10-10) ?_ ?_ (fun s2 e2 => ?_) (by omega)
  · m5ok [ρ1, μ1, rr1, r28, r7, r24, hm0, hl0]
  · simp [Sm.cost, Expr.cost]
  have ρ2 : s2.ρ = Function.update (Function.update s.ρ 29 m1) 30 m0 := by
    rw [e2, ← ρ1]; simp [Sm.step, slEv, ρ1, Function.update_apply, r28, r7, r24, hm0, μ1]
  have μ2 : s2.μ = s.μ := by rw [e2]; exact μ1
  have rr2 : s2.r = s.r := by rw [e2]; exact rr1
  have hbit : ∀ x k, h2q3m5Dg x 2 k ≤ 1 := fun x k => by
    have := Nat.mod_lt (x / 2^k) (by norm_num : 0 < 2); unfold h2q3m5Dg; omega
  -- step 3: the first mask
  refine smOkQT_cons _ (T1 := c.n*270+50) (T2 := 700*c.n+500-10-10-(c.n*270+50)) ?_ ?_
    (fun s3 e3 => ?_) (by omega)
  · exact m5_ok_dec (a := a) hI.dec [v 29, k 2, v 4, v 11, v 16, v 14] 27 s2 m1 2 c.n c.pw2 c.ba c.i2
      (by simp [slEv, ρ2, Function.update_apply, r4, r11, r14, r16])
      (by intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [slRok] <;> omega)
      hd c.hS (by norm_num) hx1 hword (by omega)
      (fun k hk => by rw [μ2, rr2]; exact tw2 k hk) (Or.inl (by omega)) (by omega)
      (fun t ht => ⟨t, by rw [μ2]; exact (ti2 t ht).1, ht, by rw [rr2]; exact (ti2 t ht).2⟩)
      (Or.inl (by omega)) (by omega)
  · simp [Sm.cost, Expr.cost, m5E_Tdec, slEv, ρ2, Function.update_apply, r4] <;> omega
  obtain ⟨v3, ρ3⟩ : ∃ v, s3.ρ = Function.update s2.ρ 27 v := ⟨_, by rw [e3]; rfl⟩
  have μ3 : s3.μ = m5DecMem s.μ m1 2 c.n c.ba := by
    rw [e3]; simp [Sm.step, m5E_Mdec, slEv, ρ2, Function.update_apply, r4, r11, r14, r16, μ2]
  have rr3 : s3.r = s.r ∪ m3cells c.ba (3*c.n) := by
    rw [e3]; simp [Sm.step, m5E_Rdec, slEv, ρ2, Function.update_apply, r4, r11, r14, r16, rr2]

  have hr3 : s.r ⊆ s3.r := by rw [rr3]; exact Set.subset_union_left
  -- step 4: the second mask
  have μ3o : ∀ z, (z < c.ba ∨ c.ba+3*c.n ≤ z) → s3.μ z = s.μ z := fun z hz => by
    rw [μ3]; exact m5DecMem_out hz
  refine smOkQT_cons _ (T1 := c.n*270+50) (T2 := 700*c.n+500-10-10-(c.n*270+50)-(c.n*270+50)) ?_ ?_
    (fun s4 e4 => ?_) (by omega)
  · exact m5_ok_dec (a := a) hI.dec [v 30, k 2, v 4, v 11, v 17, v 14] 27 s3 m0 2 c.n c.pw2 c.bb c.i2
      (by simp [slEv, ρ3, ρ2, Function.update_apply, r4, r11, r14, r17])
      (by intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [slRok] <;> omega)
      hd c.hS (by norm_num) hx0 hword (by omega)
      (fun k hk => by rw [μ3o _ (by omega), rr3]; exact ⟨(tw2 k hk).1, Or.inl (tw2 k hk).2⟩)
      (Or.inl (by omega)) (by omega)
      (fun t ht => ⟨t, by rw [μ3o _ (by omega)]; exact (ti2 t ht).1, ht,
        by rw [rr3]; exact Or.inl (ti2 t ht).2⟩)
      (Or.inl (by omega)) (by omega)
  · simp [Sm.cost, Expr.cost, m5E_Tdec, slEv, ρ3, ρ2, Function.update_apply, r4] <;> omega
  obtain ⟨v4, ρ4⟩ : ∃ v, s4.ρ = Function.update s3.ρ 27 v := ⟨_, by rw [e4]; rfl⟩
  have μ4 : s4.μ = m5DecMem s3.μ m0 2 c.n c.bb := by
    rw [e4]; simp [Sm.step, m5E_Mdec, slEv, ρ3, ρ2, Function.update_apply, r4, r11, r14, r17]
  have rr4 : s4.r = s3.r ∪ m3cells c.bb (3*c.n) := by
    rw [e4]; simp [Sm.step, m5E_Rdec, slEv, ρ3, ρ2, Function.update_apply, r4, r11, r14, r17]
  have hμ4 : ∀ z, (z < c.ba ∨ c.ba+3*c.n ≤ z) → (z < c.bb ∨ c.bb+3*c.n ≤ z) → s4.μ z = s.μ z :=
    fun z h1 h2 => by rw [μ4, m5DecMem_out h2]; exact μ3o z h1
  have hba : ∀ k < c.n, s4.μ (c.ba+k) = ((h2q3m5Dg m1 2 k : ℕ) : ℤ) := fun k hk => by
    rw [μ4, m5DecMem_out (by omega), μ3, m5DecMem_dg hk]
  have hbb : ∀ k < c.n, s4.μ (c.bb+k) = ((h2q3m5Dg m0 2 k : ℕ) : ℤ) := fun k hk => by
    rw [μ4, m5DecMem_dg hk]
  have hr4 : s.r ⊆ s4.r := by rw [rr4]; exact hr3.trans Set.subset_union_left
  have hlba : ∀ k < c.n, ((c.ba+k : ℕ) : ℤ) ∈ s4.r := fun k hk => by
    rw [rr4, rr3]; exact Or.inl (Or.inr (m3cells_mem.mpr ⟨by omega, by omega⟩))
  have hlbb : ∀ k < c.n, ((c.bb+k : ℕ) : ℤ) ∈ s4.r := fun k hk => by
    rw [rr4]; exact Or.inr (m3cells_mem.mpr ⟨by omega, by omega⟩)
  have hnz4 : ∀ k < c.n, s4.μ (c.ltr+c.n+k) = (nzv k : ℤ) ∧ ((c.ltr+c.n+k : ℕ) : ℤ) ∈ s4.r :=
    fun k hk => ⟨by rw [hμ4 _ (by omega) (by omega)]; exact (hnz k hk).1, hr4 (hnz k hk).2.2⟩
  have hdotsp : c.ltr+c.n+c.n ≤ lim.space ∧ c.ba+c.n ≤ lim.space ∧ c.bb+c.n ≤ lim.space := by
    refine ⟨?_, ?_, ?_⟩ <;> omega
  have hdsp1 : c.ltr+c.n+c.n ≤ lim.space ∧ c.ba+c.n ≤ lim.space ∧ c.ba+c.n ≤ lim.space := by
    refine ⟨?_, ?_, ?_⟩ <;> omega
  have hdsp2 : c.ltr+c.n+c.n ≤ lim.space ∧ c.ba+c.n ≤ lim.space ∧ c.bb+c.n ≤ lim.space := by
    refine ⟨?_, ?_, ?_⟩ <;> omega
  have hd1 := m5_dotbnd c.n nzv (fun i => h2q3m5Dg m1 2 i) (fun i => h2q3m5Dg m1 2 i)
    (fun i hi => (hnz i hi).2.1) (fun i _ => hbit _ _) (fun i _ => hbit _ _)
  have hd2 := m5_dotbnd c.n nzv (fun i => h2q3m5Dg m1 2 i) (fun i => h2q3m5Dg m0 2 i)
    (fun i hi => (hnz i hi).2.1) (fun i _ => hbit _ _) (fun i _ => hbit _ _)
  have hnle : c.n ≤ B := by
    have := Nat.le_mul_of_pos_right c.n (show 0 < c.L+3 by omega); omega
  have hnW : (c.n : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hnle) c.hBw
  have h1W : (1 : ℤ) ≤ lim.word := le_trans (by norm_num) c.hS.const_le
  -- step 5: the first dot product
  have e5v : ∑ i ∈ Finset.range c.n, (s4.μ (c.ltr+c.n+i)).toNat * (s4.μ (c.ba+i)).toNat *
      (s4.μ (c.ba+i)).toNat = m5Dot c.n nzv m1 m1 := by
    unfold m5Dot
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [(hnz4 i hi').1, hba i hi']; simp

  have e5hes : ∀ x : ℕ, ([v 15 +' v 4, v 16, v 16, v 4] : List Expr).map (slEv s4.ρ) =
      [c.ltr+c.n, c.ba, c.ba, c.n] := fun x => by
    simp [slEv, ρ4, ρ3, ρ2, Function.update_apply, r4, r15, r16]
  refine smOkQT_cons _ (T1 := c.n*60+60) (T2 := 700*c.n+500-10-10-(c.n*270+50)-(c.n*270+50)-(c.n*60+60))
    ?_ ?_ (fun s5 e5 => ?_) (by omega)
  · refine m5_ok_dot (a := a) hI.dot [v 15 +' v 4, v 16, v 16, v 4] 31 s4 (c.ltr+c.n) c.ba c.ba c.n
      (e5hes 0) ?_ hd c.hS ?_ ?_ ?_ hdsp1 ?_ ?_
    · intro e he; simp at he
      rcases he with rfl | rfl | rfl | rfl <;> simp [slRok, slEv, ρ4, ρ3, ρ2, Function.update_apply, r4, r15, r16] <;> omega
    · intro i hi; rw [(hnz4 i hi).1]; exact ⟨by positivity, (hnz4 i hi).2⟩
    · intro i hi; rw [hba i hi]; exact ⟨by positivity, hlba i hi⟩
    · intro i hi; rw [hba i hi]; exact ⟨by positivity, hlba i hi⟩
    · intro i hi; rw [(hnz4 i hi).1, hba i hi]
      have := hd1.1 i hi
      simp only [Int.toNat_natCast]
      exact le_trans (by exact_mod_cast this) h1W
    · have := hd1.2
      rw [e5v]; exact le_trans (by exact_mod_cast this) hnW
  · simp [Sm.cost, Expr.cost, m5E_Tdot, slEv, ρ4, ρ3, ρ2, Function.update_apply, r4] <;> omega
  obtain ⟨ρ5⟩ : Nonempty (s5.ρ = Function.update s4.ρ 31 (m5Dot c.n nzv m1 m1)) := ⟨by
    rw [e5]; simp only [Sm.step]; congr 1
    rw [m5E_Odot]
    simp only [e5hes 0, List.getD_cons_zero, List.getD_cons_succ]
    exact e5v⟩
  have μ5 : s5.μ = s4.μ := by rw [e5]; simp [Sm.step, m5E_Mdot]
  have rr5 : s5.r = s4.r := by rw [e5]; simp [Sm.step, m5E_Rdot]

  have e6v : ∑ i ∈ Finset.range c.n, (s5.μ (c.ltr+c.n+i)).toNat * (s5.μ (c.ba+i)).toNat *
      (s5.μ (c.bb+i)).toNat = m5Dot c.n nzv m1 m0 := by
    unfold m5Dot
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [μ5, (hnz4 i hi').1, hba i hi', hbb i hi']; simp
  have e6hes : ([v 15 +' v 4, v 16, v 17, v 4] : List Expr).map (slEv s5.ρ) =
      [c.ltr+c.n, c.ba, c.bb, c.n] := by
    simp [slEv, ρ5, ρ4, ρ3, ρ2, Function.update_apply, r4, r15, r16, r17]
  refine smOkQT_cons _ (T1 := c.n*60+60) (T2 := 700*c.n+500-10-10-(c.n*270+50)-(c.n*270+50)-(c.n*60+60)-(c.n*60+60))
    ?_ ?_ (fun s6 e6 => ?_) (by omega)
  · refine m5_ok_dot (a := a) hI.dot [v 15 +' v 4, v 16, v 17, v 4] 32 s5 (c.ltr+c.n) c.ba c.bb c.n
      e6hes ?_ hd c.hS ?_ ?_ ?_ hdsp2 ?_ ?_
    · intro e he; simp at he
      rcases he with rfl | rfl | rfl | rfl <;> simp [slRok, slEv, ρ5, ρ4, ρ3, ρ2, Function.update_apply, r4, r15, r16, r17] <;> omega
    · intro i hi; rw [μ5, (hnz4 i hi).1, rr5]; exact ⟨by positivity, (hnz4 i hi).2⟩
    · intro i hi; rw [μ5, hba i hi, rr5]; exact ⟨by positivity, hlba i hi⟩
    · intro i hi; rw [μ5, hbb i hi, rr5]; exact ⟨by positivity, hlbb i hi⟩
    · intro i hi; rw [μ5, (hnz4 i hi).1, hba i hi]
      have := hd1.1 i hi
      simp only [Int.toNat_natCast]
      exact le_trans (by exact_mod_cast this) h1W
    · have := hd2.2
      rw [e6v]; exact le_trans (by exact_mod_cast this) hnW
  · simp [Sm.cost, Expr.cost, m5E_Tdot, slEv, ρ5, ρ4, ρ3, ρ2, Function.update_apply, r4] <;> omega
  obtain ⟨ρ6⟩ : Nonempty (s6.ρ = Function.update s5.ρ 32 (m5Dot c.n nzv m1 m0)) := ⟨by
    rw [e6]; simp only [Sm.step]; congr 1
    rw [m5E_Odot]
    simp only [e6hes, List.getD_cons_zero, List.getD_cons_succ]
    exact e6v⟩
  have μ6 : s6.μ = s4.μ := by rw [e6]; simp [Sm.step, m5E_Mdot, μ5]
  have rr6 : s6.r = s4.r := by rw [e6]; simp [Sm.step, m5E_Rdot, rr5]
  -- step 7: the count
  have hle : m5Dot c.n nzv m1 m0 ≤ m5Dot c.n nzv m1 m1 := by
    unfold m5Dot
    refine Finset.sum_le_sum fun i hi => ?_
    have hb1 := hbit m1 i; have hb0 := hbit m0 i
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb1 with h | h <;> rw [h]
    · simp
    · simpa using Nat.mul_le_mul_left (nzv i) hb0
  have hdm : m5Dot c.n nzv m1 m1 ≤ c.n := hd1.2
  refine smOkQT_cons _ (T1 := 10) (T2 := 700*c.n+500-10-10-(c.n*270+50)-(c.n*270+50)-(c.n*60+60)-(c.n*60+60)-10)
    ?_ ?_ (fun s7 e7 => ?_) (by omega)
  · m5ok [ρ6, ρ5]
  · simp [Sm.cost, Expr.cost]
  have ρ7 : s7.ρ = Function.update s6.ρ 31 (m5Dot c.n nzv m1 m1 - m5Dot c.n nzv m1 m0) := by
    rw [e7]; simp [Sm.step, slEv, ρ6, ρ5, Function.update_apply]
  have μ7 : s7.μ = s4.μ := by rw [e7, ← μ6]; rfl
  have rr7 : s7.r = s4.r := by rw [e7, ← rr6]; rfl
  -- step 8: the profile entry
  refine smOkQT_cons _ (T1 := 10) (T2 := 700*c.n+500-10-10-(c.n*270+50)-(c.n*270+50)-(c.n*60+60)-(c.n*60+60)-10-10)
    ?_ ?_ (fun s8 e8 => ?_) (by omega)
  · have hz := hμ4 (c.u+11+dd) (by omega) (by omega)
    have hlr' : ((c.u:ℤ) + 11 + dd) ∈ s4.r := by exact_mod_cast hr4 hlr
    m5ok [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, r0, r24, μ7, rr7, hz, hrh, hlr']
  · simp [Sm.cost, Expr.cost]
  have ρ8 : s8.ρ = Function.update s7.ρ 33 rho := by
    rw [e8]; simp only [Sm.step]; congr 1
    simp [slEv, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, Function.update_apply, r0, r24, μ7, hμ4 (c.u+11+dd) (by omega) (by omega), hrh]
  have μ8 : s8.μ = s4.μ := by rw [e8, ← μ7]; rfl
  have rr8 : s8.r = s4.r := by rw [e8, ← rr7]; rfl

  have hρ8 : ∀ y, y ≠ 31 → y ≠ 32 → y ≠ 33 → y ≠ 27 → y ≠ 29 → y ≠ 30 → s8.ρ y = s.ρ y := by
    intro y h1 h2 h3 h4 h5 h6
    simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, Function.update_apply, h1, h2, h3, h4, h5, h6]
  have h8_31 : s8.ρ 31 = m5Dot c.n nzv m1 m1 - m5Dot c.n nzv m1 m0 := by
    simp [ρ8, ρ7, Function.update_apply]
  have h8_33 : s8.ρ 33 = rho := by simp [ρ8, Function.update_apply]
  have h1B : 1 ≤ B := by omega
  -- steps 9 and 10: the flag
  refine smOkQT_cons _ (T1 := 10) (T2 := 700*c.n+500-10-10-(c.n*270+50)-(c.n*270+50)-(c.n*60+60)-(c.n*60+60)-10-10-10)
    ?_ ?_ (fun s9 e9 => ?_) (by omega)
  · simp [Sm.ok, Cn.ok, Cn.b, slEv, slRok, h8_31, h8_33, h1B]
  · simp [Sm.cost, Cn.cost, Expr.cost]
  have ρ9 : s9.ρ = if m5Dot c.n nzv m1 m1 - m5Dot c.n nzv m1 m0 < rho then Function.update s8.ρ 25 1
      else s8.ρ := by
    rw [e9]; simp [Sm.step, Cn.b, slEv, h8_31, h8_33]
  have μ9 : s9.μ = s4.μ := by rw [e9, ← μ8]; rfl
  have rr9 : s9.r = s4.r := by rw [e9, ← rr8]; rfl
  have h9_31 : s9.ρ 31 = m5Dot c.n nzv m1 m1 - m5Dot c.n nzv m1 m0 := by
    rw [ρ9]; split_ifs <;> simp [h8_31, Function.update_apply]
  have h9_33 : s9.ρ 33 = rho := by
    rw [ρ9]; split_ifs <;> simp [h8_33, Function.update_apply]
  refine smOkQT_cons _ (T1 := 10) (T2 := 10) ?_ ?_ (fun s10 e10 => smOkQT_nil _ ?_) (by omega)
  · simp [Sm.ok, Cn.ok, Cn.b, slEv, slRok, h9_31, h9_33, h1B]
  · simp [Sm.cost, Cn.cost, Expr.cost]
  have ρ10 : s10.ρ = if rho < m5Dot c.n nzv m1 m1 - m5Dot c.n nzv m1 m0 then Function.update s9.ρ 25 1
      else s9.ρ := by
    rw [e10]; simp [Sm.step, Cn.b, slEv, h9_31, h9_33]
  have μ10 : s10.μ = s4.μ := by rw [e10, ← μ9]; rfl
  have rr10 : s10.r = s4.r := by rw [e10, ← rr9]; rfl
  refine ⟨fun y h25 h27 h29 h30 h31 h32 h33 => ?_, ?_, fun z h1 h2 => ?_, ?_⟩
  · rw [ρ10, ρ9]
    have := hρ8 y h31 h32 h33 h27 h29 h30
    split_ifs <;> simp [Function.update_apply, h25, this]
  · rw [ρ10, ρ9]
    have h8_25 : s8.ρ 25 = s.ρ 25 := hρ8 25 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    split_ifs <;> simp [Function.update_apply, h8_25] <;> omega
  · rw [μ10]; exact hμ4 z h1 h2
  · rw [rr10]; exact hr4

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM5Core` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `umap` (M5): the invariants shared by the loops, and the static facts
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {B : ℕ} (c : M5C lim B)

/-- The static part of the state: registers, tables, agreement with the original memory outside
the map table and the scratch, and the original live set. -/
def M5St (mem0 : ℕ → ℤ) (live0 : Set ℤ) (s : SlSt) : Prop :=
  M5Regs c s ∧ M5Tabs c s.μ s.r ∧
  (∀ z, (z < c.um ∨ c.um+c.din*c.cat ≤ z) → (z < c.ws ∨ c.ws+((c.n+2)^2+4*(c.n+c.L+4)+16) ≤ z) →
    s.μ z = mem0 z) ∧ live0 ⊆ s.r

/-- The indicator array of the word at `ltr+n`. -/
def M5Nz (s : SlSt) (nzv : ℕ → ℕ) : Prop :=
  ∀ k < c.n, s.μ (c.ltr+c.n+k) = (nzv k : ℤ) ∧ nzv k ≤ 1 ∧ ((c.ltr+c.n+k : ℕ) : ℤ) ∈ s.r

theorem M5St.frame {mem0 : ℕ → ℤ} {live0 : Set ℤ} {s s' : SlSt} (h : M5St c mem0 live0 s)
    (lo : ℕ) (hlo : c.ltr ≤ lo)
    (hμ : ∀ z, (z < c.um ∨ c.um+c.din*c.cat ≤ z) → (z < lo ∨ c.en ≤ z) → s'.μ z = s.μ z)
    (hr : s.r ⊆ s'.r)
    (hρ : ∀ y, (y ≤ 9 ∨ (11 ≤ y ∧ y ≤ 18)) → s'.ρ y = s.ρ y) : M5St c mem0 live0 s' := by
  obtain ⟨⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r11, r12, r13, r14, r15, r16, r17, r18⟩,
    ⟨tw5, tw2, tpm, ti5, ti2⟩, hag, hl⟩ := h
  have hen := c.en_le
  have eb : c.ba = c.ws+5*c.n+14 := rfl
  have el : c.ltr = c.ws+2*c.n+14 := rfl
  have ep : c.pw2 = c.ws+c.n+1 := rfl
  have ei : c.i2 = c.ws+2*c.n+12 := rfl
  have ei5 : c.i5 = c.ws+2*c.n+7 := rfl
  have epm : c.pm5 = c.ws+2*c.n+2 := rfl
  have een : c.en = c.ws+11*c.n+14 := rfl
  have hws := c.hws
  have hμ' : ∀ z, c.ws ≤ z → z < c.ltr → s'.μ z = s.μ z := fun z h1 h2 => by
    refine hμ z (Or.inr ?_) (Or.inl (by omega))
    have := c.hum; omega
  refine ⟨⟨by rw [hρ 0 (by omega)]; exact r0, by rw [hρ 1 (by omega)]; exact r1,
    by rw [hρ 2 (by omega)]; exact r2, by rw [hρ 3 (by omega)]; exact r3,
    by rw [hρ 4 (by omega)]; exact r4, by rw [hρ 5 (by omega)]; exact r5,
    by rw [hρ 6 (by omega)]; exact r6, by rw [hρ 7 (by omega)]; exact r7,
    by rw [hρ 8 (by omega)]; exact r8, by rw [hρ 9 (by omega)]; exact r9,
    by rw [hρ 11 (by omega)]; exact r11, by rw [hρ 12 (by omega)]; exact r12,
    by rw [hρ 13 (by omega)]; exact r13, by rw [hρ 14 (by omega)]; exact r14,
    by rw [hρ 15 (by omega)]; exact r15, by rw [hρ 16 (by omega)]; exact r16,
    by rw [hρ 17 (by omega)]; exact r17, by rw [hρ 18 (by omega)]; exact r18⟩,
    ⟨fun k hk => by rw [hμ' _ (by omega) (by omega)]; exact ⟨(tw5 k hk).1, hr (tw5 k hk).2⟩,
     fun k hk => by rw [hμ' _ (by omega) (by omega)]; exact ⟨(tw2 k hk).1, hr (tw2 k hk).2⟩,
     fun t ht => by rw [hμ' _ (by omega) (by omega)]; exact ⟨(tpm t ht).1, hr (tpm t ht).2⟩,
     fun t ht => by rw [hμ' _ (by omega) (by omega)]; exact ⟨(ti5 t ht).1, hr (ti5 t ht).2⟩,
     fun t ht => by rw [hμ' _ (by omega) (by omega)]; exact ⟨(ti2 t ht).1, hr (ti2 t ht).2⟩⟩,
    fun z h1 h2 => by
      rw [hμ z h1 (by rcases h2 with h | h; exacts [Or.inl (by omega), Or.inr (by omega)])]; exact hag z h1 h2,
    hl.trans hr⟩

theorem M5Nz.frame {s s' : SlSt} {nzv : ℕ → ℕ} (h : M5Nz c s nzv)
    (hμ : ∀ z, (z < c.ba ∨ c.en ≤ z) → s'.μ z = s.μ z) (hr : s.r ⊆ s'.r) : M5Nz c s' nzv := by
  have eb : c.ba = c.ws+5*c.n+14 := rfl
  have el : c.ltr = c.ws+2*c.n+14 := rfl
  intro k hk
  obtain ⟨h1, h2, h3⟩ := h k hk
  exact ⟨by rw [hμ (c.ltr+c.n+k) (Or.inl (by omega))]; exact h1, h2, hr h3⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM5ShLoop` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `umap` (M5): the loop over the shells of a prefix
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

/-- The flag after `n` shells: `1` once a count differs. -/
def m5fl (f g : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 => if f d = g d then m5fl f g d else 1

theorem m5fl_eq_zero (f g : ℕ → ℕ) : ∀ n, m5fl f g n = 0 ↔ ∀ d < n, f d = g d
  | 0 => by simp [m5fl]
  | n+1 => by
    rw [m5fl]
    by_cases h : f n = g n
    · rw [if_pos h, m5fl_eq_zero f g n]
      constructor
      · intro h1 d hd; rcases Nat.lt_succ_iff_lt_or_eq.mp hd with h2 | rfl
        exacts [h1 d h2, h]
      · intro h1 d hd; exact h1 d (by omega)
    · rw [if_neg h]
      simp only [one_ne_zero, false_iff, not_forall]
      exact ⟨n, by omega, h⟩

/-- The resolved count of shell `d` of prefix `p` in `w`. -/
def m5cnt {U : UnitSpec} (Ac : UnitAct U) (p : Ac.Pre) (w : Word U.n) (d : ℕ) : ℕ :=
  if h : d < U.L+1 then resolvedIn (Ac.pshell p ⟨d, h⟩) w else 0

/-- The profile entry `d`. -/
def m5rho {U : UnitSpec} (ρ : Fin (U.L+1) → ℕ) (d : ℕ) : ℕ := if h : d < U.L+1 then ρ ⟨d, h⟩ else 0

section

variable {lim : Limits} {B : ℕ} (c : M5C lim B)

/-- The static facts of a unit and its run. -/
structure M5Sem (U : UnitSpec) (Ac : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (S : Ac.Sample)
    (mem0 : ℕ → ℤ) (live0 : Set ℤ) : Prop where
  hn : c.n = U.n
  hL : c.L = U.L
  hj : c.j = Ac.j
  hcat : c.cat = (U.catalog Ac.j).length
  hbnd : H2Q3SBnd U Ac ρ
  lvl : ∀ (p : Ac.Pre) (t : ℕ), t ≤ Ac.j →
    mem0 (c.catJ+(c.L+2)*p.val+(Ac.j-t)) = (h2Q3Mask (histLevel Ac.j (Ac.pre p) t) : ℤ) ∧
      ((c.catJ+(c.L+2)*p.val+(Ac.j-t) : ℕ) : ℤ) ∈ live0
  rho : ∀ d : Fin (U.L+1), mem0 (c.u+11+d.val) = (ρ d : ℤ) ∧ ((c.u+11+d.val : ℕ) : ℤ) ∈ live0
  ktv : H2Q3MKeyTab U Ac ρ S mem0 c.kt
  ktl : ∀ z < c.cat*5^c.n, ((c.kt+z : ℕ) : ℤ) ∈ live0

variable {U : UnitSpec} {Ac : UnitAct U} {ρ : Fin (U.L+1) → ℕ} {S : Ac.Sample}
  {mem0 : ℕ → ℤ} {live0 : Set ℤ}

/-- The dot-product count of a shell is the resolved count. -/
theorem m5_dot_cnt (A B' : Finset (Fin U.n)) (w : Word U.n) :
    m5Dot U.n (m5nz w) (h2Q3Mask A) (h2Q3Mask A) - m5Dot U.n (m5nz w) (h2Q3Mask A) (h2Q3Mask B') =
      resolvedIn (A \ B') w := by
  rw [m5resolved_sdiff]
  unfold m5Dot
  congr 1 <;> refine Finset.sum_congr rfl fun k hk => ?_ <;> have hk' := Finset.mem_range.mp hk <;>
    rw [m5mask_dg _ _ hk'] <;> try rw [m5mask_dg _ _ hk']

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM5ShLoop2` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `umap` (M5): the shell loop of a prefix
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

theorem smOkQT_mono {E : SmEnv} {lim : Limits} {P : Program} {d B : ℕ} {l : List Sm} {s : SlSt}
    {T : ℕ} {Q Q' : SlSt → Prop} (h : smOkQT (lim := lim) (P := P) (d := d) (B := B) E l s T Q)
    (hQ : ∀ s', Q s' → Q' s') : smOkQT (lim := lim) (P := P) (d := d) (B := B) E l s T Q' :=
  ⟨h.1, h.2.1, hQ _ h.2.2⟩

section

variable {lim : Limits} {P : Program} {d B a : ℕ} (c : M5C lim B) {U : UnitSpec} {Ac : UnitAct U}
  (ρ : Fin (U.L+1) → ℕ) {S : Ac.Sample} (mem0 : ℕ → ℤ) (live0 : Set ℤ)

/-- The invariant of the shell loop at round `dd`. -/
def M5ShInv (hI : M5Inst P a) (w : Word U.n) (p : Ac.Pre) (row : ℕ) (s0 : SlSt) (dd : ℕ)
    (s : SlSt) : Prop :=
  M5St c mem0 live0 s ∧ M5Nz c s (m5nz w) ∧ s.ρ 28 = row ∧
  s.ρ 25 = m5fl (m5cnt Ac p w) (m5rho ρ) dd ∧
  (∀ z, (z < c.ba ∨ c.en ≤ z) → s.μ z = s0.μ z) ∧ s0.r ⊆ s.r ∧
  (∀ y, y ≤ 23 ∨ y = 28 → s.ρ y = s0.ρ y)

set_option maxHeartbeats 4000000 in
theorem m5_shell_step (hI : M5Inst P a) (hd : d < lim.depth) (sem : M5Sem c U Ac ρ S mem0 live0)
    (w : Word U.n) (p : Ac.Pre) (row : ℕ) (hrow : row = c.catJ+(c.L+2)*p.val) (s0 : SlSt) (dd : ℕ)
    (hdd : dd < c.j) (s : SlSt) (hinv : M5ShInv c ρ mem0 live0 hI w p row s0 dd s) (hr24 : s.ρ 24 = dd) :
    smOkQT (lim := lim) (P := P) (d := d) (B := B) (m5E a) (m5ShellBody a) s (700*c.n+500)
      (fun s' => s'.ρ 24 = dd ∧
        M5ShInv c ρ mem0 live0 hI w p row s0 (dd+1) ⟨Function.update s'.ρ 24 (dd+1), s'.μ, s'.r⟩) := by
  obtain ⟨hst, hnz, h28, hfl, hμ0, hr0, hρ0⟩ := hinv
  have hjL := c.hj; have hcat := c.hcat; have htop := c.htop; have hum := c.hum; have hws := c.hws
  have hctx := c.hctx; have hkt := c.hkt
  have hpc : p.val < c.cat := by rw [sem.hcat]; exact p.2
  have hrow2 : row+c.L+2 ≤ c.top := by
    have : (c.L+2)*(p.val+1) ≤ (c.L+2)*c.cat := Nat.mul_le_mul_left _ hpc
    nlinarith
  have hddL : dd < U.L+1 := by rw [← sem.hL]; omega
  have hddj : dd < Ac.j := by rw [← sem.hj]; exact hdd
  have lv1 := sem.lvl p (dd+1) (by omega)
  have lv0 := sem.lvl p dd (by omega)
  have hrh := sem.rho ⟨dd, hddL⟩
  have ag := hst.2.2.1
  have e1 : row+c.j-dd-1 = c.catJ+(c.L+2)*p.val+(Ac.j-(dd+1)) := by rw [hrow, sem.hj]; omega
  have e0 : row+c.j-dd = c.catJ+(c.L+2)*p.val+(Ac.j-dd) := by rw [hrow, sem.hj]; omega
  have hsp1 : row+c.j-dd-1 < c.um := by omega
  have hsp0 : row+c.j-dd < c.um := by omega
  have hspu : c.u+11+dd < c.um := by omega
  have hin : M5ShIn c s dd row (h2Q3Mask (histLevel Ac.j (Ac.pre p) (dd+1)))
      (h2Q3Mask (histLevel Ac.j (Ac.pre p) dd)) (ρ ⟨dd, hddL⟩) (m5nz w) :=
    { regs := hst.1, tabs := hst.2.1, r24 := hr24, r28 := h28, hdd := hdd, hrow := hrow2
      mk1 := ⟨by rw [ag _ (Or.inl hsp1) (Or.inl (by omega)), e1]; exact lv1.1,
        by rw [e1]; exact hst.2.2.2 lv1.2, by rw [sem.hn]; exact m5mask_lt _⟩
      mk0 := ⟨by rw [ag _ (Or.inl hsp0) (Or.inl (by omega)), e0]; exact lv0.1,
        by rw [e0]; exact hst.2.2.2 lv0.2, by rw [sem.hn]; exact m5mask_lt _⟩
      hrho := ⟨by rw [ag _ (Or.inl hspu) (Or.inl (by omega))]; exact hrh.1, hst.2.2.2 hrh.2⟩
      nz := hnz }
  refine smOkQT_mono (m5_shell c hI hd s dd row _ _ _ (m5nz w) hin) ?_
  rintro s' ⟨h1, h2, h3, h4⟩
  have hdot : m5Dot c.n (m5nz w) (h2Q3Mask (histLevel Ac.j (Ac.pre p) (dd+1)))
      (h2Q3Mask (histLevel Ac.j (Ac.pre p) (dd+1))) - m5Dot c.n (m5nz w)
      (h2Q3Mask (histLevel Ac.j (Ac.pre p) (dd+1))) (h2Q3Mask (histLevel Ac.j (Ac.pre p) dd)) =
      m5cnt Ac p w dd := by
    rw [sem.hn, m5_dot_cnt]
    simp [m5cnt, hddL, UnitAct.pshell]
  have hrr : ρ ⟨dd, hddL⟩ = m5rho ρ dd := by simp [m5rho, hddL]
  have e24 : s'.ρ 24 = dd := by rw [h1 24 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)]; exact hr24
  refine ⟨e24, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine M5St.frame c hst c.ba (by simp [M5C.ba, M5C.ltr] <;> omega) ?_ h4 ?_
    · intro z _ hz; exact h3 z (by rcases hz with h | h <;> [left; right] <;> simp only [M5C.ba, M5C.bb, M5C.en] at * <;> omega)
        (by rcases hz with h | h <;> [left; right] <;> simp only [M5C.ba, M5C.bb, M5C.en] at * <;> omega)
    · intro y hy
      simp only [Function.update_apply]
      rw [if_neg (by omega)]
      exact h1 y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) |>.trans (by rfl)
  · refine M5Nz.frame c hnz ?_ h4
    intro z hz
    exact h3 z (by rcases hz with h | h <;> [left; right] <;> simp only [M5C.ba, M5C.bb, M5C.en] at * <;> omega)
      (by rcases hz with h | h <;> [left; right] <;> simp only [M5C.ba, M5C.bb, M5C.en] at * <;> omega)
  · simp only [Function.update_apply]
    rw [if_neg (by omega)]; rw [h1 28 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)]; exact h28
  · simp only [Function.update_apply]
    rw [if_neg (by omega), h2, hdot, hrr, hfl, m5fl]
  · intro z hz
    rw [h3 z (by rcases hz with h | h <;> [left; right] <;> simp only [M5C.ba, M5C.bb, M5C.en] at * <;> omega)
      (by rcases hz with h | h <;> [left; right] <;> simp only [M5C.ba, M5C.bb, M5C.en] at * <;> omega)]
    exact hμ0 z hz
  · exact hr0.trans h4
  · intro y hy
    simp only [Function.update_apply]
    rw [if_neg (by omega)]
    rw [h1 y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact hρ0 y hy

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM5ShLoop3` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `umap` (M5): the shell loop as a triple
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

theorem m5fl_le (f g : ℕ → ℕ) : ∀ n, m5fl f g n ≤ 1
  | 0 => by simp [m5fl]
  | n+1 => by rw [m5fl]; split_ifs; exacts [m5fl_le f g n, le_rfl]

section

variable {lim : Limits} {P : Program} {d B a : ℕ} (c : M5C lim B) {U : UnitSpec} {Ac : UnitAct U}
  (ρ : Fin (U.L+1) → ℕ) {S : Ac.Sample} (mem0 : ℕ → ℤ) (live0 : Set ℤ)

set_option maxHeartbeats 4000000 in
theorem m5_shloop (hB : (B : ℤ) ≤ lim.word) (hI : M5Inst P a) (hd : d < lim.depth)
    (sem : M5Sem c U Ac ρ S mem0 live0) (w : Word U.n) (p : Ac.Pre) (row : ℕ)
    (hrow : row = c.catJ+(c.L+2)*p.val) :
    HT lim P d (Stmt.for 24 (v 7) (smStmt (m5ShellBody a)))
      (fun s => M5St c mem0 live0 s ∧ M5Nz c s (m5nz w) ∧ s.ρ 28 = row ∧ s.ρ 25 = 0)
      (fun _ => c.j*(700*c.n+520)+10)
      (fun s s' => M5St c mem0 live0 s' ∧ M5Nz c s' (m5nz w) ∧ s'.ρ 28 = row ∧
        (s'.ρ 25 = 0 ↔ ∀ d : Fin (U.L+1), d.val < Ac.j → resolvedIn (Ac.pshell p d) w = ρ d) ∧
        s'.ρ 25 ≤ 1 ∧ (∀ z, (z < c.ba ∨ c.en ≤ z) → s'.μ z = s.μ z) ∧ s.r ⊆ s'.r ∧
        (∀ y, y ≤ 23 ∨ y = 28 → s'.ρ y = s.ρ y)) := by
  intro s0 r0 hr hs0
  obtain ⟨hst, hnz, h28, h25⟩ := hs0
  have hjL := c.hj; have hctx := c.hctx; have htop := c.htop; have hum := c.hum; have hws := c.hws
  have hBs := c.hBs
  have hjB : c.j ≤ B := by omega
  have key := HT.for (lim := lim) (P := P) (d := d) (B := B) hB 24 (v 7) c.j
    (smStmt (m5ShellBody a)) (M5ShInv c ρ mem0 live0 hI w p row s0) (fun _ => 700*c.n+500)
    (fun j hj s hinv => by
      refine ⟨by simp [slRok], ?_⟩
      simp only [slEv, hinv.1.1.2.2.2.2.2.2.2.1])
    (fun dd hdd => by
      refine HT.smQT (m5E a) hB _ _ (700*c.n+500) _ ?_
      rintro s ⟨hinv, hr24⟩
      exact m5_shell_step c ρ mem0 live0 hI hd sem w p row hrow s0 dd hdd s hinv hr24)
    (le_trans (by exact_mod_cast hjB) c.hBw)
  refine (key s0 r0 hr ?_).mono (by
    have h7 : (v 7).cost = 1 := by simp [Expr.cost]
    simp only [h7, Finset.sum_const, Finset.card_range, smul_eq_mul]
    nlinarith) ?_
  · refine ⟨?_, ?_, ?_, ?_, ?_, subset_rfl, fun y hy => ?_⟩
    · refine M5St.frame c hst c.ba (by simp [M5C.ba, M5C.ltr] <;> omega) (fun z _ _ => rfl) subset_rfl ?_
      intro y hy; simp only [Function.update_apply]; rw [if_neg (by omega)]
    · exact hnz
    · simp only [Function.update_apply]; rw [if_neg (by omega)]; exact h28
    · simp only [Function.update_apply]; rw [if_neg (by omega), h25]; rfl
    · intro z _; rfl
    · simp only [Function.update_apply]; rw [if_neg (by omega)]
  · rintro σ' r' ⟨s', hpost, rfl, hr'⟩
    obtain ⟨-, hst', hnz', h28', hfl, hμ, hr0, hρ⟩ := hpost
    refine ⟨s', ⟨hst', hnz', h28', ?_, ?_, hμ, hr0, hρ⟩, rfl, hr'⟩
    · rw [hfl, m5fl_eq_zero]
      constructor
      · intro h d hd'
        have := h d.val (by rw [sem.hj]; exact hd')
        simpa [m5cnt, m5rho, d.2] using this
      · intro h d hd'
        have hd2 : d < U.L+1 := by rw [← sem.hL]; omega
        have := h ⟨d, hd2⟩ (by rw [← sem.hj]; exact hd')
        simpa [m5cnt, m5rho, hd2] using this
    · rw [hfl]; exact m5fl_le _ _ _

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM5Post` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `umap` (M5): the outside code of a word at the end of a prefix
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d B a : ℕ} (c : M5C lim B) {U : UnitSpec} {Ac : UnitAct U}
  (ρ : Fin (U.L+1) → ℕ) {S : Ac.Sample} (mem0 : ℕ → ℤ) (live0 : Set ℤ)

/-- The weight array of the word at `ltr+2n`. -/
def M5Dp (s : SlSt) (dpv : ℕ → ℕ) : Prop :=
  ∀ k < c.n, s.μ (c.ltr+2*c.n+k) = (dpv k : ℤ) ∧ ((c.ltr+2*c.n+k : ℕ) : ℤ) ∈ s.r

theorem M5Dp.frame {s s' : SlSt} {dpv : ℕ → ℕ} (h : M5Dp c s dpv)
    (hμ : ∀ z, (z < c.ba ∨ c.en ≤ z) → s'.μ z = s.μ z) (hr : s.r ⊆ s'.r) : M5Dp c s' dpv := by
  have eb : c.ba = c.ws+5*c.n+14 := rfl
  have el : c.ltr = c.ws+2*c.n+14 := rfl
  intro k hk
  obtain ⟨h1, h3⟩ := h k hk
  exact ⟨by rw [hμ (c.ltr+2*c.n+k) (Or.inl (by omega))]; exact h1, hr h3⟩

theorem m5_dg2_le (x k : ℕ) : h2q3m5Dg x 2 k ≤ 1 := by
  have := Nat.mod_lt (x / 2^k) (by norm_num : 0 < 2); unfold h2q3m5Dg; omega

set_option maxHeartbeats 4000000 in
theorem m5_postp (hI : M5Inst P a) (hd : d < lim.depth) (sem : M5Sem c U Ac ρ S mem0 live0)
    (w : Word U.n) (p : Ac.Pre) (row : ℕ) (hrow : row = c.catJ+(c.L+2)*p.val) (s : SlSt)
    (hst : M5St c mem0 live0 s) (h28 : s.ρ 28 = row) (h21 : s.ρ 21 = h2Q3WordCode w)
    (hdp : M5Dp c s (fun k => h2q3m5Ltr w k * 5^k)) :
    smOkQT (lim := lim) (P := P) (d := d) (B := B) (m5E a) (m5PostP a) s (400*c.n+200) (fun s' =>
      s'.ρ 26 = h2Q3WordCode (Ac.rawKey p w).1 ∧
      (∀ y, y ≠ 26 → y ≠ 27 → y ≠ 30 → y ≠ 31 → s'.ρ y = s.ρ y) ∧
      (∀ z, (z < c.ba ∨ c.ba+3*c.n ≤ z) → s'.μ z = s.μ z) ∧ s.r ⊆ s'.r) := by
  obtain ⟨⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r11, r12, r13, r14, r15, r16, r17, r18⟩,
    ⟨tw5, tw2, tpm, ti5, ti2⟩, ag, hl0⟩ := hst
  have hjL := c.hj; have hcat := c.hcat; have htop := c.htop; have hum := c.hum
  have hws := c.hws; have hsp0 := c.en_sp; have hnB := c.hnB; have h5B := c.h5B; have hB := c.hBs
  have hctx := c.hctx
  have eb : c.ba = c.ws+5*c.n+14 := rfl
  have ebb : c.bb = c.ws+8*c.n+14 := rfl
  have el : c.ltr = c.ws+2*c.n+14 := rfl
  have ep : c.pw2 = c.ws+c.n+1 := rfl
  have ei : c.i2 = c.ws+2*c.n+12 := rfl
  have een : c.en = c.ws+11*c.n+14 := rfl
  have h2n : 2^c.n ≤ B := le_trans (Nat.pow_le_pow_left (by norm_num) _) h5B
  have hword : ((2^c.n : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h2n) c.hBw
  have hnle : c.n ≤ B := by
    have := Nat.le_mul_of_pos_right c.n (show 0 < c.L+3 by omega); omega
  have hnW : (c.n : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hnle) c.hBw
  have hpc : p.val < c.cat := by rw [sem.hcat]; exact p.2
  have hrow2 : row+c.L+2 ≤ c.top := by
    have : (c.L+2)*(p.val+1) ≤ (c.L+2)*c.cat := Nat.mul_le_mul_left _ hpc
    nlinarith
  have lvj := sem.lvl p Ac.j le_rfl
  have e0 : row = c.catJ+(c.L+2)*p.val+(Ac.j-Ac.j) := by rw [hrow]; omega
  set E : Finset (Fin U.n) := histLevel Ac.j (Ac.pre p) Ac.j with hE
  have hmx : h2Q3Mask E < 2^c.n := by rw [sem.hn]; exact m5mask_lt _
  have hmem : s.μ row = (h2Q3Mask E : ℤ) := by
    rw [ag _ (Or.inl (by omega)) (Or.inl (by omega)), e0]; exact lvj.1
  have hmeml : ((row : ℕ) : ℤ) ∈ s.r := by rw [e0]; exact hl0 lvj.2
  have hcodeB : h2Q3WordCode w < 5^c.n := by rw [sem.hn]; exact h2q3m5_code_lt w
  unfold m5PostP
  -- step 1
  refine smOkQT_cons _ (T1 := 10) (T2 := 400*c.n+200-10) ?_ ?_ (fun s1 e1 => ?_) (by omega)
  · m5ok [h28, hmem, hmeml]
  · simp [Sm.cost, Expr.cost]
  have ρ1 : s1.ρ = Function.update s.ρ 30 (h2Q3Mask E) := by
    rw [e1]; simp [Sm.step, slEv, h28, hmem]
  have μ1 : s1.μ = s.μ := by rw [e1]; rfl
  have rr1 : s1.r = s.r := by rw [e1]; rfl
  -- step 2: the bits of the erased mask
  refine smOkQT_cons _ (T1 := c.n*270+50) (T2 := 400*c.n+200-10-(c.n*270+50)) ?_ ?_
    (fun s2 e2 => ?_) (by omega)
  · exact m5_ok_dec (a := a) hI.dec [v 30, k 2, v 4, v 11, v 16, v 14] 27 s1 (h2Q3Mask E) 2 c.n c.pw2 c.ba c.i2
      (by simp [slEv, ρ1, Function.update_apply, r4, r11, r14, r16])
      (by intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [slRok] <;> omega)
      hd c.hS (by norm_num) hmx hword (by omega)
      (fun k hk => by rw [μ1, rr1]; exact tw2 k hk) (Or.inl (by omega)) (by omega)
      (fun t ht => ⟨t, by rw [μ1]; exact (ti2 t ht).1, ht, by rw [rr1]; exact (ti2 t ht).2⟩)
      (Or.inl (by omega)) (by omega)
  · simp [Sm.cost, Expr.cost, m5E_Tdec, slEv, ρ1, Function.update_apply, r4] <;> omega
  obtain ⟨v2, ρ2⟩ : ∃ v, s2.ρ = Function.update s1.ρ 27 v := ⟨_, by rw [e2]; rfl⟩
  have μ2 : s2.μ = m5DecMem s.μ (h2Q3Mask E) 2 c.n c.ba := by
    rw [e2]; simp [Sm.step, m5E_Mdec, slEv, ρ1, Function.update_apply, r4, r11, r14, r16, μ1]
  have rr2 : s2.r = s.r ∪ m3cells c.ba (3*c.n) := by
    rw [e2]; simp [Sm.step, m5E_Rdec, slEv, ρ1, Function.update_apply, r4, r11, r14, r16, rr1]
  have hμ2o : ∀ z, (z < c.ba ∨ c.ba+3*c.n ≤ z) → s2.μ z = s.μ z := fun z hz => by
    rw [μ2]; exact m5DecMem_out hz
  have hba : ∀ k < c.n, s2.μ (c.ba+k) = ((h2q3m5Dg (h2Q3Mask E) 2 k : ℕ) : ℤ) := fun k hk => by
    rw [μ2, m5DecMem_dg hk]
  have hlba : ∀ k < c.n, ((c.ba+k : ℕ) : ℤ) ∈ s2.r := fun k hk => by
    rw [rr2]; exact Or.inr (m3cells_mem.mpr ⟨by omega, by omega⟩)
  have hr2 : s.r ⊆ s2.r := by rw [rr2]; exact Set.subset_union_left
  have hdp2 : ∀ k < c.n, s2.μ (c.ltr+2*c.n+k) = ((h2q3m5Ltr w k * 5^k : ℕ) : ℤ) ∧
      ((c.ltr+2*c.n+k : ℕ) : ℤ) ∈ s2.r := fun k hk =>
    ⟨by rw [hμ2o _ (Or.inl (by omega))]; exact (hdp k hk).1, hr2 (hdp k hk).2⟩
  -- the sum
  have hdpb : ∀ k, h2q3m5Ltr w k * 5^k ≤ h2Q3WordCode w := fun k => by
    by_cases hk : k < U.n
    · rw [h2q3m5_code_eq]
      exact Finset.single_le_sum (f := fun k => h2q3m5Ltr w k * 5^k) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr hk)
    · simp [h2q3m5Ltr, hk]
  have hsum : ∑ k ∈ Finset.range c.n, h2q3m5Ltr w k * 5^k = h2Q3WordCode w := by
    rw [sem.hn, h2q3m5_code_eq]
  have hsum2 : ∑ k ∈ Finset.range c.n, h2q3m5Ltr w k * 5^k * h2q3m5Dg (h2Q3Mask E) 2 k *
      h2q3m5Dg (h2Q3Mask E) 2 k ≤ h2Q3WordCode w := by
    rw [← hsum]
    refine Finset.sum_le_sum fun k hk => ?_
    have := m5_dg2_le (h2Q3Mask E) k
    calc h2q3m5Ltr w k * 5^k * h2q3m5Dg (h2Q3Mask E) 2 k * h2q3m5Dg (h2Q3Mask E) 2 k
        ≤ h2q3m5Ltr w k * 5^k * 1 * 1 := Nat.mul_le_mul (Nat.mul_le_mul le_rfl this) this
      _ = _ := by ring
  have e3v : ∑ i ∈ Finset.range c.n, (s2.μ (c.ltr+2*c.n+i)).toNat * (s2.μ (c.ba+i)).toNat *
      (s2.μ (c.ba+i)).toNat = ∑ k ∈ Finset.range c.n, h2q3m5Ltr w k * 5^k *
        h2q3m5Dg (h2Q3Mask E) 2 k * h2q3m5Dg (h2Q3Mask E) 2 k := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [(hdp2 i hi').1, hba i hi']; simp only [Int.toNat_natCast]

  have hdsp : c.ltr+2*c.n+c.n ≤ lim.space ∧ c.ba+c.n ≤ lim.space ∧ c.ba+c.n ≤ lim.space := by
    refine ⟨?_, ?_, ?_⟩ <;> omega
  have e3hes : ([v 15 +' (k 2 *' v 4), v 16, v 16, v 4] : List Expr).map (slEv s2.ρ) =
      [c.ltr+2*c.n, c.ba, c.ba, c.n] := by
    simp [slEv, ρ2, ρ1, Function.update_apply, r4, r15, r16]
  have h1W : (1 : ℤ) ≤ lim.word := le_trans (by norm_num) c.hS.const_le
  have hcB : (h2Q3WordCode w : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (hcodeB.le.trans h5B)) c.hBw
  refine smOkQT_cons _ (T1 := c.n*60+60) (T2 := 400*c.n+200-10-(c.n*270+50)-(c.n*60+60))
    ?_ ?_ (fun s3 e3 => ?_) (by omega)
  · refine m5_ok_dot (a := a) hI.dot [v 15 +' (k 2 *' v 4), v 16, v 16, v 4] 31 s2
      (c.ltr+2*c.n) c.ba c.ba c.n e3hes ?_ hd c.hS ?_ ?_ ?_ hdsp ?_ ?_
    · intro e he; simp at he
      rcases he with rfl | rfl | rfl | rfl <;> simp [slRok, slEv, ρ2, ρ1, Function.update_apply, r4, r15, r16] <;> omega
    · intro i hi; rw [(hdp2 i hi).1]; exact ⟨by positivity, (hdp2 i hi).2⟩
    · intro i hi; rw [hba i hi]; exact ⟨by positivity, hlba i hi⟩
    · intro i hi; rw [hba i hi]; exact ⟨by positivity, hlba i hi⟩
    · intro i hi; rw [(hdp2 i hi).1, hba i hi]
      simp only [Int.toNat_natCast]
      have := m5_dg2_le (h2Q3Mask E) i
      refine le_trans (by exact_mod_cast (Nat.mul_le_mul_left (h2q3m5Ltr w i * 5^i) this |>.trans (by
        simpa using hdpb i))) hcB
    · rw [e3v]; exact le_trans (by exact_mod_cast hsum2) hcB
  · simp [Sm.cost, Expr.cost, m5E_Tdot, slEv, ρ2, ρ1, Function.update_apply, r4] <;> omega
  obtain ⟨ρ3⟩ : Nonempty (s3.ρ = Function.update s2.ρ 31 (∑ k ∈ Finset.range c.n,
      h2q3m5Ltr w k * 5^k * h2q3m5Dg (h2Q3Mask E) 2 k * h2q3m5Dg (h2Q3Mask E) 2 k)) := ⟨by
    rw [e3]; simp only [Sm.step]; congr 1
    rw [m5E_Odot]
    simp only [e3hes, List.getD_cons_zero, List.getD_cons_succ]
    exact e3v⟩
  have μ3 : s3.μ = s2.μ := by rw [e3]; simp [Sm.step, m5E_Mdot]
  have rr3 : s3.r = s2.r := by rw [e3]; simp [Sm.step, m5E_Rdot]
  have hSE : ∑ k ∈ Finset.range c.n, h2q3m5Ltr w k * 5^k * h2q3m5Dg (h2Q3Mask E) 2 k *
      h2q3m5Dg (h2Q3Mask E) 2 k = ∑ k ∈ Finset.range U.n, m5in E k * m5in E k *
        (h2q3m5Dg (h2Q3WordCode w) 5 k * 5^k) := by
    rw [sem.hn]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    have hdg : h2q3m5Dg (h2Q3WordCode w) 5 k = h2q3m5Ltr w k := h2q3m5_code_digit w k hk'
    rw [m5mask_dg E k hk', hdg]; ring
  have hgam := m5_gamma E w
  -- step 4: the outside code
  refine smOkQT_cons _ (T1 := 10) (T2 := 10) ?_ ?_ (fun s4 e4 => smOkQT_nil _ ?_) (by omega)
  · have := hsum2
    m5ok [ρ3, ρ2, ρ1, h21]
  · simp [Sm.cost, Expr.cost]
  have ρ4 : s4.ρ = Function.update s3.ρ 26 (h2Q3WordCode w - ∑ k ∈ Finset.range c.n,
      h2q3m5Ltr w k * 5^k * h2q3m5Dg (h2Q3Mask E) 2 k * h2q3m5Dg (h2Q3Mask E) 2 k) := by
    rw [e4]; simp [Sm.step, slEv, ρ3, ρ2, ρ1, Function.update_apply, h21]
  have μ4 : s4.μ = s2.μ := by rw [e4, ← μ3]; rfl
  have rr4 : s4.r = s2.r := by rw [e4, ← rr3]; rfl
  have hrk : (Ac.rawKey p w).1 = m5erase E w := by
    funext i; simp [UnitAct.rawKey, m5erase, UnitAct.erased, hE, histLevel]; by_cases h : i ∈ (Ac.pre p).1 <;> simp [h]
  refine ⟨?_, fun y h26 h27 h30 h31 => ?_, fun z hz => ?_, ?_⟩
  · rw [ρ4, hrk]; simp only [Function.update_apply, if_true]
    rw [← hSE] at hgam; omega
  · rw [ρ4]; simp only [Function.update_apply, if_neg h26]
    rw [ρ3]; simp only [Function.update_apply, if_neg h31]
    rw [ρ2]; simp only [Function.update_apply, if_neg h27]
    rw [ρ1]; simp only [Function.update_apply, if_neg h30]
  · rw [μ4]; exact hμ2o z hz
  · rw [rr4]; exact hr2

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM5Store` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `umap` (M5): the store of the map entry
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d B a : ℕ}

/-- Copy a cell: `mem[ea] := mem[eb]`. -/
theorem HT.cp (hB : (B : ℤ) ≤ lim.word) (ea eb : Expr) (pre : SlSt → Prop)
    (hpre : ∀ s, pre s → slRok s.ρ B ea ∧ slRok s.ρ B eb ∧ slEv s.ρ ea < lim.space ∧
      slEv s.ρ eb < lim.space ∧ ((slEv s.ρ eb : ℕ) : ℤ) ∈ s.r) :
    HT lim P d (.store ea (M eb)) pre (fun _ => ea.cost+(M eb).cost+1)
      (fun s s' => s' = ⟨s.ρ, Function.update s.μ (slEv s.ρ ea) (s.μ (slEv s.ρ eb)),
        insert ((slEv s.ρ ea : ℕ) : ℤ) s.r⟩) := by
  intro s r0 hr hs
  obtain ⟨h1, h2, h3, h4, h5⟩ := hpre s hs
  have hσ : ∀ x, s.σ.loc x = (s.ρ x : ℤ) := fun x => rfl
  have hea := slEsr (r := r0) hσ hB ea h1
  have heb := slEsr (r := r0) hσ hB eb h2
  have hM := ESR.load heb h4 rfl (hr h5)
  refine IEnds.storeL (b := slEv s.ρ ea) hea hM h3 le_rfl ?_
  intro σ' hl hm hm'
  refine ⟨_, rfl, ?_, Set.insert_subset_insert hr⟩
  rcases σ' with ⟨l', m'⟩
  simp only [SlSt.σ, State.mk.injEq] at hl hm hm' ⊢
  refine ⟨hl, ?_⟩
  funext y
  by_cases hy : y = slEv s.ρ ea
  · subst hy; simp [hm]
  · simp [Function.update_apply, hy, hm' y hy]

end

section

variable {lim : Limits} {P : Program} {d B a : ℕ} (c : M5C lim B) {U : UnitSpec} {Ac : UnitAct U}
  (ρ : Fin (U.L+1) → ℕ) {S : Ac.Sample} (mem0 : ℕ → ℤ) (live0 : Set ℤ)

/-- The entry of word `w` at prefix `p` is the slot or `-1`. -/
def M5StoreOut (S : Ac.Sample) (w : Word U.n) (p : Ac.Pre) (i : ℕ) (s s' : SlSt) : Prop :=
  s'.μ (c.um+i*c.cat+p.val) = h2Q3MMap U Ac ρ S w p ∧ ((c.um+i*c.cat+p.val : ℕ) : ℤ) ∈ s'.r ∧
  s'.ρ = s.ρ ∧ (∀ z, z ≠ c.um+i*c.cat+p.val → s'.μ z = s.μ z) ∧ s.r ⊆ s'.r

set_option maxHeartbeats 4000000 in
theorem m5_store (hB : (B : ℤ) ≤ lim.word) (sem : M5Sem c U Ac ρ S mem0 live0) (w : Word U.n)
    (p : Ac.Pre) (i : ℕ) :
    HT lim P d m5Store
      (fun s => M5St c mem0 live0 s ∧ s.ρ 20 = i ∧ i < c.din ∧ s.ρ 23 = p.val ∧
        s.ρ 26 = h2Q3WordCode (Ac.rawKey p w).1 ∧
        (s.ρ 25 = 0 ↔ ∀ d : Fin (U.L+1), d.val < Ac.j → resolvedIn (Ac.pshell p d) w = ρ d))
      (fun _ => 100) (M5StoreOut c ρ S w p i) := by
  have hkt := c.hkt; have htop := c.htop; have hum := c.hum; have hws := c.hws; have hBs := c.hBs
  have hpc : p.val < c.cat := by rw [sem.hcat]; exact p.2
  have h5B := c.h5B
  have hcell : c.um+i*c.cat+p.val < c.um+c.din*c.cat → True := fun _ => trivial
  have hpk : p.val*5^c.n+h2Q3WordCode (Ac.rawKey p w).1 < c.cat*5^c.n := by
    have h1 : h2Q3WordCode (Ac.rawKey p w).1 < 5^c.n := by rw [sem.hn]; exact h2q3m5_code_lt _
    have : (p.val+1)*5^c.n ≤ c.cat*5^c.n := Nat.mul_le_mul_right _ hpc
    nlinarith
  refine HT.mono (HT.ite hB (Cn.eq (v 25) (k 0)) (fun s _ => by simp [Cn.ok, slRok])
    (S1 := .store m5Cell (M m5KtAddr)) (S2 := smStmt [.stm1 m5Cell (k 0)])
    (pre := fun s => M5St c mem0 live0 s ∧ s.ρ 20 = i ∧ i < c.din ∧ s.ρ 23 = p.val ∧
        s.ρ 26 = h2Q3WordCode (Ac.rawKey p w).1 ∧
        (s.ρ 25 = 0 ↔ ∀ d : Fin (U.L+1), d.val < Ac.j → resolvedIn (Ac.pshell p d) w = ρ d))
    (T := fun _ => 90) (post := M5StoreOut c ρ S w p i) ?_ ?_) (fun s hs => hs)
    (fun s _ => by simp [Cn.cost, Expr.cost]) (fun s s' _ h => h)
  · -- then branch: the counts agree
    refine HT.mono (HT.cp hB m5Cell m5KtAddr _ (fun s hs => ?_)) (fun s hs => hs.1)
      (fun s _ => by simp [Expr.cost, m5Cell, m5KtAddr]) (fun s s' hs h => ?_)
    · obtain ⟨hst, h20, hi, h23, h26, hiff⟩ := hs
      obtain ⟨⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r11, r12, r13, r14, r15, r16, r17, r18⟩,
        ⟨tw5, tw2, tpm, ti5, ti2⟩, ag, hl⟩ := hst
      have hdin : (i+1)*c.cat ≤ c.din*c.cat := Nat.mul_le_mul_right _ hi
      have hdin2 : i*c.cat+c.cat ≤ c.din*c.cat := by rw [Nat.add_mul, one_mul] at hdin; exact hdin
      have eA : slEv s.ρ m5Cell = c.um+i*c.cat+p.val := by
        simp [m5Cell, slEv, r2, r9, h20, h23]
      have eK : slEv s.ρ m5KtAddr = c.kt+(p.val*5^c.n+h2Q3WordCode (Ac.rawKey p w).1) := by
        simp [m5KtAddr, slEv, r1, r18, h23, h26]; ring
      have hlsp : lim.space ≤ B := c.hBs
      have hk := sem.ktl _ hpk
      rw [eA, eK]
      refine ⟨?_, ?_, ?_, ?_, hl hk⟩
      · simp [slRok, m5Cell, slEv, r2, r9, h20, h23]; omega
      · simp [slRok, m5KtAddr, slEv, r1, r18, h23, h26]; omega
      · omega
      · omega
    · obtain ⟨⟨hst, h20, hi, h23, h26, hiff⟩, hb⟩ := hs
      have h25 : s.ρ 25 = 0 := by have h := hb; simp [Cn.b, Cn.eq, slEv] at h; exact decide_eq_true_iff.mp h
      have hcnt := hiff.mp h25
      obtain ⟨⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r11, r12, r13, r14, r15, r16, r17, r18⟩,
        ⟨tw5, tw2, tpm, ti5, ti2⟩, ag, hl⟩ := hst
      have hdin2 : i*c.cat+c.cat ≤ c.din*c.cat := by
        have := Nat.mul_le_mul_right c.cat (Nat.succ_le_of_lt hi)
        rw [Nat.succ_mul] at this; exact this
      have eA : slEv s.ρ m5Cell = c.um+i*c.cat+p.val := by
        simp [m5Cell, slEv, r2, r9, h20, h23]
      have eK : slEv s.ρ m5KtAddr = c.kt+(p.val*5^c.n+h2Q3WordCode (Ac.rawKey p w).1) := by
        simp [m5KtAddr, slEv, r1, r18, h23, h26]; ring
      have hme := m5_map_eq U Ac ρ S sem.hbnd mem0 c.kt sem.ktv w p
      rw [if_pos hcnt] at hme
      subst h
      rw [eA, eK]
      refine ⟨?_, ?_, rfl, ?_, ?_⟩
      · simp only [Function.update_self]
        rw [ag _ (Or.inl (by omega)) (Or.inl (by omega)), hme, sem.hn]
        congr 1; omega
      · simp
      · intro z hz; simp [Function.update_apply, hz]
      · exact Set.subset_insert _ _
  · -- else branch: the counts differ
    refine HT.smQT (m5E 0) hB _ _ 90 _ ?_
    rintro s ⟨⟨hst, h20, hi, h23, h26, hiff⟩, hb⟩
    have hdin2 : i*c.cat+c.cat ≤ c.din*c.cat := by
      have := Nat.mul_le_mul_right c.cat (Nat.succ_le_of_lt hi)
      rw [Nat.succ_mul] at this; exact this
    have h25 : s.ρ 25 ≠ 0 := fun h => by
      have h' := hb; simp [Cn.b, Cn.eq, slEv, h] at h'
    have hcnt : ¬ ∀ d : Fin (U.L+1), d.val < Ac.j → resolvedIn (Ac.pshell p d) w = ρ d :=
      fun h => h25 (hiff.mpr h)
    have hme := m5_map_eq U Ac ρ S sem.hbnd mem0 c.kt sem.ktv w p
    rw [if_neg hcnt] at hme
    obtain ⟨⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r11, r12, r13, r14, r15, r16, r17, r18⟩,
      ⟨tw5, tw2, tpm, ti5, ti2⟩, ag, hl⟩ := hst
    have eA : slEv s.ρ m5Cell = c.um+i*c.cat+p.val := by
      simp [m5Cell, slEv, r2, r9, h20, h23]
    refine smOkQT_cons _ (T1 := 30) (T2 := 60) ?_ ?_ (fun s1 e1 => smOkQT_nil _ ?_) (by omega)
    · simp only [Sm.ok]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp [slRok, m5Cell, slEv, r2, r9, h20, h23]; omega
      · simp [slRok, slEv]
      · rw [eA]; omega
      · simp [slEv]
      · omega
    · simp [Sm.cost, Expr.cost, m5Cell]
    · rw [e1]; simp only [Sm.step, eA]
      refine ⟨?_, ?_, rfl, ?_, ?_⟩
      · simp [hme, slEv]
      · simp
      · intro z hz; simp [Function.update_apply, hz]
      · exact Set.subset_insert _ _

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM5PBody` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `umap` (M5): the body of a prefix
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d B a : ℕ} (c : M5C lim B) {U : UnitSpec} {Ac : UnitAct U}
  (ρ : Fin (U.L+1) → ℕ) {S : Ac.Sample} (mem0 : ℕ → ℤ) (live0 : Set ℤ)

/-- The state at the start of a prefix of a word. -/
def M5PIn (w : Word U.n) (p : Ac.Pre) (i : ℕ) (s : SlSt) : Prop :=
  M5St c mem0 live0 s ∧ M5Nz c s (m5nz w) ∧ M5Dp c s (fun k => h2q3m5Ltr w k * 5^k) ∧
  s.ρ 20 = i ∧ i < c.din ∧ s.ρ 21 = h2Q3WordCode w ∧ s.ρ 23 = p.val

theorem m5_prep (sem : M5Sem c U Ac ρ S mem0 live0) (p : Ac.Pre) (s : SlSt)
    (h23 : s.ρ 23 = p.val) (hst : M5St c mem0 live0 s) :
    smOkQT (lim := lim) (P := P) (d := d) (B := B) (m5E a) m5PreP s 30 (fun s' =>
      s'.ρ = Function.update (Function.update s.ρ 25 0) 28 (c.catJ+(c.L+2)*p.val) ∧
      s'.μ = s.μ ∧ s'.r = s.r) := by
  obtain ⟨⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r11, r12, r13, r14, r15, r16, r17, r18⟩,
    ⟨tw5, tw2, tpm, ti5, ti2⟩, ag, hl⟩ := hst
  have hcat := c.hcat; have htop := c.htop; have hum := c.hum; have hws := c.hws
  have hBs := c.hBs
  have hpc : p.val < c.cat := by rw [sem.hcat]; exact p.2
  have hrow : c.catJ+(c.L+2)*p.val + c.L + 2 ≤ c.top := by
    have := Nat.mul_le_mul_left (c.L+2) (Nat.succ_le_of_lt hpc)
    rw [Nat.mul_succ] at this
    omega
  unfold m5PreP
  refine smOkQT_cons _ (T1 := 5) (T2 := 25) ?_ ?_ (fun s1 e1 => ?_) (by omega)
  · simp [Sm.ok, slRok, slEv]
  · simp [Sm.cost, Expr.cost]
  refine smOkQT_cons _ (T1 := 25) (T2 := 0) ?_ ?_ (fun s2 e2 => smOkQT_nil _ ?_) (by omega)
  · simp [Sm.ok, slRok, slEv, e1, Sm.step, Function.update_apply, r8, r6, h23]; omega
  · simp [Sm.cost, Expr.cost]
  · rw [e2, e1]; simp [Sm.step, slEv, Function.update_apply, r8, r6, h23]

theorem M5PIn.frame {w : Word U.n} {p : Ac.Pre} {i : ℕ} {s s' : SlSt}
    (h : M5PIn c mem0 live0 w p i s)
    (hμ : ∀ z, (z < c.um ∨ c.um+c.din*c.cat ≤ z) → (z < c.ba ∨ c.en ≤ z) → s'.μ z = s.μ z)
    (hr : s.r ⊆ s'.r) (hρ : ∀ y, y ≤ 23 → s'.ρ y = s.ρ y) : M5PIn c mem0 live0 w p i s' := by
  obtain ⟨hst, hnz, hdp, h20, hi, h21, h23⟩ := h
  have hum := c.hum
  have eb : c.ba = c.ws+5*c.n+14 := rfl
  have el : c.ltr = c.ws+2*c.n+14 := rfl
  refine ⟨M5St.frame c hst c.ba (by simp [M5C.ba, M5C.ltr] <;> omega) hμ hr
    (fun y hy => hρ y (by omega)), ?_, ?_, by rw [hρ 20 (by omega)]; exact h20, hi,
    by rw [hρ 21 (by omega)]; exact h21, by rw [hρ 23 (by omega)]; exact h23⟩
  · intro k hk
    obtain ⟨h1, h2, h3⟩ := hnz k hk
    exact ⟨by rw [hμ _ (Or.inr (by omega)) (Or.inl (by omega))]; exact h1, h2, hr h3⟩
  · intro k hk
    obtain ⟨h1, h3⟩ := hdp k hk
    exact ⟨by rw [hμ _ (Or.inr (by omega)) (Or.inl (by omega))]; exact h1, hr h3⟩

/-- The postcondition of a prefix. -/
def M5PPost (S : Ac.Sample) (w : Word U.n) (p : Ac.Pre) (i : ℕ) (s s' : SlSt) : Prop :=
  M5PIn c mem0 live0 w p i s' ∧ s'.μ (c.um+i*c.cat+p.val) = h2Q3MMap U Ac ρ S w p ∧
  ((c.um+i*c.cat+p.val : ℕ) : ℤ) ∈ s'.r ∧
  (∀ z, (z < c.ba ∨ c.en ≤ z) → z ≠ c.um+i*c.cat+p.val → s'.μ z = s.μ z) ∧ s.r ⊆ s'.r ∧
  (∀ y, y ≤ 23 → s'.ρ y = s.ρ y)

set_option maxHeartbeats 4000000 in
theorem m5_pbody (hB : (B : ℤ) ≤ lim.word) (hI : M5Inst P a) (hd : d < lim.depth)
    (sem : M5Sem c U Ac ρ S mem0 live0) (w : Word U.n) (p : Ac.Pre) (i : ℕ) :
    HT lim P d (m5PBody a) (M5PIn c mem0 live0 w p i)
      (fun _ => c.j*(700*c.n+520)+400*c.n+400) (M5PPost c ρ mem0 live0 S w p i) := by
  have hrow := c.hBs
  set row := c.catJ+(c.L+2)*p.val with hrowdef
  -- the pieces
  have hA : HT lim P d (smStmt m5PreP) (M5PIn c mem0 live0 w p i) (fun _ => 30)
      (fun s s1 => s1.ρ = Function.update (Function.update s.ρ 25 0) 28 row ∧ s1.μ = s.μ ∧
        s1.r = s.r) :=
    HT.smQT (m5E a) hB m5PreP _ 30 _ (fun s hs =>
      m5_prep c ρ mem0 live0 sem p s hs.2.2.2.2.2.2 hs.1)
  have hL : HT lim P d (Stmt.for 24 (v 7) (smStmt (m5ShellBody a)))
      (fun s => M5PIn c mem0 live0 w p i s ∧ s.ρ 25 = 0 ∧ s.ρ 28 = row)
      (fun _ => c.j*(700*c.n+520)+10)
      (fun s s' => M5PIn c mem0 live0 w p i s' ∧ s'.ρ 28 = row ∧
        (s'.ρ 25 = 0 ↔ ∀ d : Fin (U.L+1), d.val < Ac.j → resolvedIn (Ac.pshell p d) w = ρ d) ∧
        (∀ z, (z < c.ba ∨ c.en ≤ z) → s'.μ z = s.μ z) ∧ s.r ⊆ s'.r ∧
        (∀ y, y ≤ 23 → s'.ρ y = s.ρ y)) := by
    refine HT.mono (m5_shloop c ρ mem0 live0 hB hI hd sem w p row rfl) (fun s hs => ?_)
      (fun s _ => le_rfl) (fun s s' hs h => ?_)
    · exact ⟨hs.1.1, hs.1.2.1, hs.2.2, hs.2.1⟩
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
      have hfr := hs.1.frame c mem0 live0 (s' := s') (fun z _ hz => h6 z hz) h7
        (fun y hy => h8 y (Or.inl hy))
      exact ⟨hfr, h3, h4, h6, h7, fun y hy => h8 y (Or.inl hy)⟩
  have hP : HT lim P d (smStmt (m5PostP a))
      (fun s => M5PIn c mem0 live0 w p i s ∧ s.ρ 28 = row)
      (fun _ => 400*c.n+200)
      (fun s s3 => s3.ρ 26 = h2Q3WordCode (Ac.rawKey p w).1 ∧ s3.ρ 25 = s.ρ 25 ∧
        M5PIn c mem0 live0 w p i s3 ∧ (∀ z, (z < c.ba ∨ c.en ≤ z) → s3.μ z = s.μ z) ∧
        s.r ⊆ s3.r ∧ (∀ y, y ≤ 23 → s3.ρ y = s.ρ y)) := by
    refine HT.smQT (m5E a) hB _ _ _ _ (fun s hs => ?_)
    obtain ⟨hin, h28⟩ := hs
    refine smOkQT_mono (m5_postp c ρ mem0 live0 hI hd sem w p row rfl s hin.1 h28 hin.2.2.2.2.2.1
      hin.2.2.1) ?_
    rintro s3 ⟨h1, h2, h3, h4⟩
    have hμ : ∀ z, (z < c.ba ∨ c.en ≤ z) → s3.μ z = s.μ z := fun z hz =>
      h3 z (by rcases hz with h | h <;> [left; right] <;> simp only [M5C.ba, M5C.en] at * <;> omega)
    refine ⟨h1, h2 25 (by omega) (by omega) (by omega) (by omega), ?_, hμ, h4, fun y hy =>
      h2 y (by omega) (by omega) (by omega) (by omega)⟩
    exact hin.frame c mem0 live0 (fun z _ hz => hμ z hz) h4
      (fun y hy => h2 y (by omega) (by omega) (by omega) (by omega))
  have hS : HT lim P d m5Store
      (fun s => M5PIn c mem0 live0 w p i s ∧ s.ρ 26 = h2Q3WordCode (Ac.rawKey p w).1 ∧
        (s.ρ 25 = 0 ↔ ∀ d : Fin (U.L+1), d.val < Ac.j → resolvedIn (Ac.pshell p d) w = ρ d))
      (fun _ => 100) (fun s s' => M5PIn c mem0 live0 w p i s' ∧
        s'.μ (c.um+i*c.cat+p.val) = h2Q3MMap U Ac ρ S w p ∧
        ((c.um+i*c.cat+p.val : ℕ) : ℤ) ∈ s'.r ∧
        (∀ z, z ≠ c.um+i*c.cat+p.val → s'.μ z = s.μ z) ∧ s.r ⊆ s'.r ∧
        (∀ y, s'.ρ y = s.ρ y)) := by
    refine HT.mono (m5_store c ρ mem0 live0 hB sem w p i) (fun s hs => ?_) (fun s _ => le_rfl)
      (fun s s' hs h => ?_)
    · obtain ⟨hin, h26, hiff⟩ := hs
      exact ⟨hin.1, hin.2.2.2.1, hin.2.2.2.2.1, hin.2.2.2.2.2.2, h26, hiff⟩
    · obtain ⟨hin, h26, hiff⟩ := hs
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      have hdin2 : i*c.cat+c.cat ≤ c.din*c.cat := by
        have := Nat.mul_le_mul_right c.cat (Nat.succ_le_of_lt hin.2.2.2.2.1)
        rw [Nat.succ_mul] at this; exact this
      have hpc : p.val < c.cat := by rw [sem.hcat]; exact p.2
      refine ⟨hin.frame c mem0 live0 (fun z hz _ => h4 z (by omega)) h5 (fun y _ => by rw [h3]),
        h1, h2, h4, h5, fun y => by rw [h3]⟩
  have hST : HT lim P d (smStmt (m5PostP a) ;; m5Store)
      (fun s => M5PIn c mem0 live0 w p i s ∧ s.ρ 28 = row ∧
        (s.ρ 25 = 0 ↔ ∀ d : Fin (U.L+1), d.val < Ac.j → resolvedIn (Ac.pshell p d) w = ρ d))
      (fun _ => 400*c.n+300) (M5PPost c ρ mem0 live0 S w p i) := by
    refine HT.seq hP hS (fun s hs => ⟨hs.1, hs.2.1⟩) (fun s s3 hs hq => ⟨hq.2.2.1, hq.1, ?_⟩)
      (fun s _ => by omega) (fun s s1 _ _ => by omega) (fun s s1 s2 hs hq hq2 => ?_)
    · rw [hq.2.1]; exact hs.2.2
    · have hdin2 : i*c.cat+c.cat ≤ c.din*c.cat := by
        have := Nat.mul_le_mul_right c.cat (Nat.succ_le_of_lt hs.1.2.2.2.2.1)
        rw [Nat.succ_mul] at this; exact this
      have hpc : p.val < c.cat := by rw [sem.hcat]; exact p.2
      obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hq
      obtain ⟨t1, t2, t3, t4, t5, t6⟩ := hq2
      refine ⟨t1, t2, t3, fun z hz hne => ?_, q5.trans t5, fun y hy => ?_⟩
      · rw [t4 z hne]; exact q4 z hz
      · rw [t6 y, q6 y hy]
  have hLS : HT lim P d (Stmt.for 24 (v 7) (smStmt (m5ShellBody a)) ;;
      (smStmt (m5PostP a) ;; m5Store))
      (fun s => M5PIn c mem0 live0 w p i s ∧ s.ρ 25 = 0 ∧ s.ρ 28 = row)
      (fun _ => c.j*(700*c.n+520)+400*c.n+310) (M5PPost c ρ mem0 live0 S w p i) := by
    refine HT.seq hL hST (fun s hs => hs) (fun s s1 hs hq => ⟨hq.1, hq.2.1, hq.2.2.1⟩)
      (fun s _ => by omega) (fun s s1 _ _ => by omega) (fun s s1 s2 hs hq hq2 => ?_)
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hq
    obtain ⟨t1, t2, t3, t4, t5, t6⟩ := hq2
    refine ⟨t1, t2, t3, fun z hz hne => ?_, q5.trans t5, fun y hy => ?_⟩
    · rw [t4 z hz hne]; exact q4 z hz
    · rw [t6 y hy, q6 y hy]
  refine HT.seq hA hLS (fun s hs => hs) (fun s s1 hs hq => ?_) (fun s _ => by omega)
    (fun s s1 _ _ => by omega) (fun s s1 s2 hs hq hq2 => ?_)
  · obtain ⟨q1, q2, q3⟩ := hq
    refine ⟨hs.frame c mem0 live0 (fun z _ _ => by rw [q2]) (by rw [q3]) (fun y hy => ?_), ?_, ?_⟩
    · rw [q1]; simp only [Function.update_apply]; rw [if_neg (by omega), if_neg (by omega)]
    · rw [q1]; simp
    · rw [q1]; simp
  · obtain ⟨q1, q2, q3⟩ := hq
    obtain ⟨t1, t2, t3, t4, t5, t6⟩ := hq2
    refine ⟨t1, t2, t3, fun z hz hne => ?_, (show s.r ⊆ s1.r by rw [q3]).trans t5, fun y hy => ?_⟩
    · rw [t4 z hz hne, q2]
    · rw [t6 y hy, q1]; simp only [Function.update_apply]; rw [if_neg (by omega), if_neg (by omega)]


end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM5PLoop` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `umap` (M5): the loop over the prefixes of a word
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d B a : ℕ} (c : M5C lim B) {U : UnitSpec} {Ac : UnitAct U}
  (ρ : Fin (U.L+1) → ℕ) {S : Ac.Sample} (mem0 : ℕ → ℤ) (live0 : Set ℤ)

/-- The state of a word (before or after its prefixes) at row `i`. -/
def M5WIn (w : Word U.n) (i : ℕ) (s : SlSt) : Prop :=
  M5St c mem0 live0 s ∧ M5Nz c s (m5nz w) ∧ M5Dp c s (fun k => h2q3m5Ltr w k * 5^k) ∧
  s.ρ 20 = i ∧ s.ρ 21 = h2Q3WordCode w

/-- The cell of row `i`, prefix `t`. -/
def m5cell (i t : ℕ) : ℕ := c.um+i*c.cat+t

/-- The invariant of the prefix loop at round `t`. -/
def M5PLInv (w : Word U.n) (i : ℕ) (s0 : SlSt) (t : ℕ) (s : SlSt) : Prop :=
  M5WIn c mem0 live0 w i s ∧ i < c.din ∧
  (∀ t' (h : t' < (U.catalog Ac.j).length), t' < t →
    s.μ (m5cell c i t') = h2Q3MMap U Ac ρ S w ⟨t', h⟩ ∧
    ((m5cell c i t' : ℕ) : ℤ) ∈ s.r) ∧
  (∀ z, (z < c.ba ∨ c.en ≤ z) → (∀ t' < c.cat, z ≠ m5cell c i t') → s.μ z = s0.μ z) ∧
  s0.r ⊆ s.r ∧ (∀ y, y ≤ 22 → s.ρ y = s0.ρ y)

theorem M5WIn.upd23 {w : Word U.n} {i : ℕ} {s : SlSt} (h : M5WIn c mem0 live0 w i s) (x : ℕ) :
    M5WIn c mem0 live0 w i ⟨Function.update s.ρ 23 x, s.μ, s.r⟩ := by
  obtain ⟨hst, hnz, hdp, h20, h21⟩ := h
  refine ⟨M5St.frame c hst c.ba (by simp [M5C.ba, M5C.ltr] <;> omega) (fun z _ _ => rfl)
    subset_rfl (fun y hy => ?_), hnz, hdp, ?_, ?_⟩
  · simp only [Function.update_apply]; rw [if_neg (by omega)]
  · simp only [Function.update_apply]; rw [if_neg (by omega)]; exact h20
  · simp only [Function.update_apply]; rw [if_neg (by omega)]; exact h21

theorem M5PIn.of_WIn {w : Word U.n} {p : Ac.Pre} {i : ℕ} {s : SlSt}
    (h : M5WIn c mem0 live0 w i s) (hi : i < c.din) (h23 : s.ρ 23 = p.val) :
    M5PIn c mem0 live0 w p i s := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hi, h.2.2.2.2, h23⟩

set_option maxHeartbeats 4000000 in
theorem m5_ploop (hB : (B : ℤ) ≤ lim.word) (hI : M5Inst P a) (hd : d < lim.depth)
    (sem : M5Sem c U Ac ρ S mem0 live0) (w : Word U.n) (i : ℕ) :
    HT lim P d (Stmt.for 23 (v 9) (m5PBody a))
      (fun s => M5WIn c mem0 live0 w i s ∧ i < c.din)
      (fun _ => c.cat*(c.j*(700*c.n+520)+400*c.n+410)+10)
      (fun s s' => s'.ρ 23 = c.cat ∧ M5WIn c mem0 live0 w i s' ∧ i < c.din ∧
        (∀ t' (h : t' < (U.catalog Ac.j).length),
          s'.μ (m5cell c i t') = h2Q3MMap U Ac ρ S w ⟨t', h⟩ ∧ ((m5cell c i t' : ℕ) : ℤ) ∈ s'.r) ∧
        (∀ z, (z < c.ba ∨ c.en ≤ z) → (∀ t' < c.cat, z ≠ m5cell c i t') → s'.μ z = s.μ z) ∧
        s.r ⊆ s'.r ∧ (∀ y, y ≤ 22 → s'.ρ y = s.ρ y)) := by
  intro s0 r0 hr hs0
  obtain ⟨hw0, hi0⟩ := hs0
  have hcat := c.hcat; have htop := c.htop; have hum := c.hum; have hws := c.hws
  have hBs := c.hBs
  have hcB : c.cat ≤ B := by
    have := Nat.le_mul_of_pos_left c.cat (show 0 < c.L+2 by omega); omega
  have hlen : (U.catalog Ac.j).length = c.cat := sem.hcat.symm
  have key := HT.for (lim := lim) (P := P) (d := d) (B := B) hB 23 (v 9) c.cat (m5PBody a)
    (M5PLInv c ρ mem0 live0 w i s0) (fun _ => c.j*(700*c.n+520)+400*c.n+400)
    (fun t ht s hinv => by
      obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, -⟩ := hinv.1.1.1
      refine ⟨by simp [slRok, r9], by simp [slEv, r9]⟩)
    (fun t ht => by
      have htl : t < (U.catalog Ac.j).length := by omega
      refine HT.mono (m5_pbody c ρ mem0 live0 hB hI hd sem w ⟨t, htl⟩ i) (fun s hs => ?_)
        (fun s _ => le_rfl) (fun s s' hs h => ?_)
      · exact M5PIn.of_WIn c mem0 live0 hs.1.1 hs.1.2.1 hs.2
      · obtain ⟨⟨hin, hi, hprev, hmem, hr1, hρ1⟩, h23⟩ := hs
        obtain ⟨q1, q2, q3, q4, q5, q6⟩ := h
        have hcell : ∀ t'', t'' < c.cat → m5cell c i t'' < c.ba := by
          intro t'' ht''
          unfold m5cell
          have hdin2 : i*c.cat+c.cat ≤ c.din*c.cat := by
            have := Nat.mul_le_mul_right c.cat (Nat.succ_le_of_lt hi)
            rw [Nat.succ_mul] at this; exact this
          have : c.ws ≤ c.ba := by simp [M5C.ba]; omega
          omega
        have h23' : s'.ρ 23 = t := by rw [q6 23 le_rfl, h23]
        refine ⟨h23', ?_⟩
        have hW : M5WIn c mem0 live0 w i s' :=
          ⟨q1.1, q1.2.1, q1.2.2.1, q1.2.2.2.1, q1.2.2.2.2.2.1⟩
        refine ⟨hW.upd23 c mem0 live0 (t+1), q1.2.2.2.2.1, ?_, ?_, ?_, ?_⟩
        · intro t' ht' hlt
          by_cases he : t' = t
          · subst he; exact ⟨q2, q3⟩
          · have hne : m5cell c i t' ≠ m5cell c i t := by unfold m5cell; omega
            obtain ⟨e1, e2⟩ := hprev t' ht' (by omega)
            refine ⟨?_, q5 e2⟩
            rw [q4 _ (Or.inl (hcell t' (by omega))) hne]; exact e1
        · intro z hz hne
          show s'.μ z = _
          rw [q4 z hz (hne t (by omega))]; exact hmem z hz hne
        · exact hr1.trans q5
        · intro y hy
          show Function.update s'.ρ 23 (t+1) y = _
          rw [Function.update_apply, if_neg (by omega), q6 y (by omega)]; exact hρ1 y hy)
    (by exact le_trans (by exact_mod_cast hcB) hB)
  refine (key s0 r0 hr ?_).mono (by
    have h1 : (v 9).cost = 1 := by simp [Expr.cost]
    simp only [h1, Finset.sum_const, Finset.card_range, smul_eq_mul]
    nlinarith) ?_
  · refine ⟨hw0.upd23 c mem0 live0 0, hi0, fun t' _ ht' => absurd ht' (by omega),
      fun z _ _ => rfl, subset_rfl, fun y hy => ?_⟩
    show Function.update s0.ρ 23 0 y = _
    rw [Function.update_apply, if_neg (by omega)]
  · rintro σ' r' ⟨s', ⟨h23, hinv⟩, rfl, hr'⟩
    obtain ⟨hW, hi, hprev, hmem, hr1, hρ1⟩ := hinv
    exact ⟨s', ⟨h23, hW, hi, fun t' h => hprev t' h (by omega), hmem, hr1, hρ1⟩, rfl, hr'⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM5Pass` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `umap` (M5): the pass over one profile word
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d B a : ℕ} (c : M5C lim B) {U : UnitSpec} {Ac : UnitAct U}
  (ρ : Fin (U.L+1) → ℕ) {S : Ac.Sample} (mem0 : ℕ → ℤ) (live0 : Set ℤ)

/-- The result of a pass over word `w` at row `i`. -/
def M5PassPost (S : Ac.Sample) (w : Word U.n) (i : ℕ) (s s' : SlSt) : Prop :=
  M5WIn c mem0 live0 w (i+1) s' ∧
  (∀ t' (h : t' < (U.catalog Ac.j).length),
    s'.μ (m5cell c i t') = h2Q3MMap U Ac ρ S w ⟨t', h⟩ ∧ ((m5cell c i t' : ℕ) : ℤ) ∈ s'.r) ∧
  (∀ z, (z < c.ba ∨ c.en ≤ z) → (∀ t' < c.cat, z ≠ m5cell c i t') → s'.μ z = s.μ z) ∧
  s.r ⊆ s'.r ∧ (∀ y, y ≤ 19 → s'.ρ y = s.ρ y)

set_option maxHeartbeats 4000000 in
theorem m5_pass (hB : (B : ℤ) ≤ lim.word) (hI : M5Inst P a) (hd : d < lim.depth)
    (sem : M5Sem c U Ac ρ S mem0 live0) (w : Word U.n) (i : ℕ) (hiB : i+1 ≤ B) :
    HT lim P d (m5Pass a) (fun s => M5WIn c mem0 live0 w i s ∧ i < c.din)
      (fun _ => c.cat*(c.j*(700*c.n+520)+400*c.n+410)+40) (M5PassPost c ρ mem0 live0 S w i) := by
  unfold m5Pass
  have hset : HT lim P d (smStmt [.set 20 (v 20 +' k 1)]) (fun s => s.ρ 20 = i) (fun _ => 20)
      (fun s s' => s' = ⟨Function.update s.ρ 20 (i+1), s.μ, s.r⟩) := by
    refine HT.smQT (m5E a) hB _ _ 20 _ (fun s hs => ?_)
    refine smOkQT_cons _ (T1 := 10) (T2 := 10) ?_ ?_ (fun s1 e1 => smOkQT_nil _ ?_) (by omega)
    · simp [Sm.ok, slRok, slEv, hs]; omega
    · simp [Sm.cost, Expr.cost]
    · rw [e1]; simp [Sm.step, slEv, hs]
  refine HT.seq (m5_ploop c ρ mem0 live0 hB hI hd sem w i) hset
    (fun s hs => hs) (fun s s1 hs hq => ?_) (fun s _ => by omega) (fun s s1 _ _ => by omega)
    (fun s s1 s2 hs hq hq2 => ?_)
  · rw [hq.2.2.2.2.2.2 20 (by omega)]; exact hs.1.2.2.2.1
  · obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := hq
    rw [hq2]
    refine ⟨⟨?_, q2.2.1, q2.2.2.1, ?_, ?_⟩, q4, q5, q6, fun y hy => ?_⟩
    · exact (M5St.frame c q2.1 c.ba (by simp [M5C.ba, M5C.ltr] <;> omega) (fun z _ _ => rfl)
        subset_rfl (fun y hy => by
          show Function.update s1.ρ 20 (i+1) y = _
          rw [Function.update_apply, if_neg (by omega)]))
    · simp
    · show Function.update s1.ρ 20 (i+1) 21 = _
      rw [Function.update_apply, if_neg (by omega)]; exact q2.2.2.2.2
    · show Function.update s1.ρ 20 (i+1) y = _
      rw [Function.update_apply, if_neg (by omega), q7 y (by omega)]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM5W1` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `umap` (M5): the decoding of a rank into a word
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

theorem m5_acc_congr (π π' : ℕ → ℕ) (x b n j : ℕ) (hb : 0 < b) (h : ∀ t < b, π t = π' t) :
    h2q3m5Acc π x b n j = h2q3m5Acc π' x b n j := by
  unfold h2q3m5Acc
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h _ (by unfold h2q3m5Dg; exact Nat.mod_lt _ hb)]

section

variable {lim : Limits} {P : Program} {d B a : ℕ} (c : M5C lim B) {U : UnitSpec} {Ac : UnitAct U}
  (ρ : Fin (U.L+1) → ℕ) {S : Ac.Sample} (mem0 : ℕ → ℤ) (live0 : Set ℤ)

set_option maxHeartbeats 4000000 in
theorem m5_w1 (hI : M5Inst P a) (hd : d < lim.depth) (sem : M5Sem c U Ac ρ S mem0 live0)
    (w : Word U.n) (r : ℕ) (hr : r < 5^c.n)
    (hcode : h2q3m5Acc h2q3m5Pi r 5 c.n c.n = h2Q3WordCode w) (s : SlSt)
    (hst : M5St c mem0 live0 s) (h19 : s.ρ 19 = r) :
    smOkQT (lim := lim) (P := P) (d := d) (B := B) (m5E a) (m5W1 a) s (800*c.n+400) (fun s' =>
      M5St c mem0 live0 s' ∧ M5Nz c s' (m5nz w) ∧ M5Dp c s' (fun k => h2q3m5Ltr w k * 5^k) ∧
      s'.ρ 21 = h2Q3WordCode w ∧ s'.ρ 22 = c.n - (privSet w).card ∧
      (∀ y, y ≠ 21 → y ≠ 22 → y ≠ 27 → s'.ρ y = s.ρ y) ∧
      (∀ z, (z < c.ltr ∨ c.ltr+3*c.n ≤ z) → s'.μ z = s.μ z) ∧ s.r ⊆ s'.r) := by
  have hst0 := hst
  obtain ⟨⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r11, r12, r13, r14, r15, r16, r17, r18⟩,
    ⟨tw5, tw2, tpm, ti5, ti2⟩, ag, hl0⟩ := hst
  have hws := c.hws; have hnB := c.hnB; have h5B := c.h5B; have hB := c.hBs
  have hsp0 := c.en_sp
  have el : c.ltr = c.ws+2*c.n+14 := rfl
  have ep : c.pw2 = c.ws+c.n+1 := rfl
  have epm : c.pm5 = c.ws+2*c.n+2 := rfl
  have ei5 : c.i5 = c.ws+2*c.n+7 := rfl
  have een : c.en = c.ws+11*c.n+14 := rfl
  have hword : ((5^c.n : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h5B) c.hBw
  have hnle : c.n ≤ B := by
    have := Nat.le_mul_of_pos_right c.n (show 0 < c.L+3 by omega); omega
  have hnW : (c.n : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hnle) c.hBw
  have hPi : ∀ t < 5, h2q3m5Pi t < 5 := fun t ht => by unfold h2q3m5Pi; split_ifs <;> omega
  unfold m5W1
  refine smOkQT_cons _ (T1 := c.n*360+100) (T2 := 800*c.n+400-(c.n*360+100)) ?_ ?_
    (fun s1 e1 => ?_) (by omega)
  · refine m5_ok_dec (a := a) hI.dec [v 19, k 5, v 4, v 3, v 15, v 12] 21 s r 5 c.n c.ws c.ltr c.pm5
      (by simp [slEv, h19, r4, r3, r15, r12])
      (by intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [slRok] <;> omega)
      hd c.hS (by norm_num) hr hword (by omega) (fun k hk => tw5 k hk) (Or.inl (by omega)) (by omega)
      (fun t ht => ⟨h2q3m5Pi t, (tpm t ht).1, hPi t ht, (tpm t ht).2⟩) (Or.inl (by omega)) (by omega)
  · simp [Sm.cost, Expr.cost, m5E_Tdec, slEv, h19, r4] <;> omega
  obtain ⟨v1, ρ1⟩ : ∃ v, s1.ρ = Function.update s.ρ 21 v := ⟨_, by rw [e1]; rfl⟩
  have hv1 : s1.ρ 21 = h2Q3WordCode w := by
    rw [e1]; simp only [Sm.step, m5E_Odec]
    simp [slEv, h19, r4, r3, r15, r12]
    rw [← hcode]
    refine m5_acc_congr _ _ _ _ _ _ (by norm_num) (fun t ht => ?_)
    rw [tpm t ht |>.1]; simp
  have hvv : v1 = h2Q3WordCode w := by
    have := hv1; rw [ρ1] at this; simpa using this
  subst hvv
  have μ1 : s1.μ = m5DecMem s.μ r 5 c.n c.ltr := by
    rw [e1]; simp [Sm.step, m5E_Mdec, slEv, h19, r4, r3, r15, r12]
  have rr1 : s1.r = s.r ∪ m3cells c.ltr (3*c.n) := by
    rw [e1]; simp [Sm.step, m5E_Rdec, slEv, h19, r4, r3, r15, r12]
  have hμ1o : ∀ z, (z < c.ltr ∨ c.ltr+3*c.n ≤ z) → s1.μ z = s.μ z := fun z hz => by
    rw [μ1]; exact m5DecMem_out hz
  have hr1 : s.r ⊆ s1.r := by rw [rr1]; exact Set.subset_union_left
  have hcodeB : h2Q3WordCode w < 5^c.n := by rw [sem.hn]; exact h2q3m5_code_lt w
  refine smOkQT_cons _ (T1 := c.n*360+100) (T2 := 800*c.n+400-(c.n*360+100)-(c.n*360+100))
    ?_ ?_ (fun s2 e2 => ?_) (by omega)
  · refine m5_ok_dec (a := a) hI.dec [v 21, k 5, v 4, v 3, v 15, v 13] 27 s1 (h2Q3WordCode w) 5 c.n
      c.ws c.ltr c.i5 (by simp [slEv, ρ1, Function.update_apply, hv1, r4, r3, r15, r13])
      (by intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [slRok, ρ1, Function.update_apply, r4, r3, r15, r13] <;> omega)
      hd c.hS (by norm_num) hcodeB hword (by omega)
      (fun k hk => by rw [hμ1o _ (Or.inl (by omega))]; exact ⟨(tw5 k hk).1, hr1 (tw5 k hk).2⟩)
      (Or.inl (by omega)) (by omega)
      (fun t ht => ⟨t, by rw [hμ1o _ (Or.inl (by omega))]; exact (ti5 t ht).1, ht,
        hr1 (ti5 t ht).2⟩) (Or.inl (by omega)) (by omega)
  · simp [Sm.cost, Expr.cost, m5E_Tdec, slEv, ρ1, Function.update_apply, r4] <;> omega
  obtain ⟨v2, ρ2⟩ : ∃ v, s2.ρ = Function.update s1.ρ 27 v := ⟨_, by rw [e2]; rfl⟩
  have μ2 : s2.μ = m5DecMem s1.μ (h2Q3WordCode w) 5 c.n c.ltr := by
    rw [e2]; simp [Sm.step, m5E_Mdec, slEv, ρ1, Function.update_apply, hv1, r4, r3, r15, r13]
  have rr2 : s2.r = s1.r ∪ m3cells c.ltr (3*c.n) := by
    rw [e2]; simp [Sm.step, m5E_Rdec, slEv, ρ1, Function.update_apply, hv1, r4, r3, r15, r13]
  have hμ2o : ∀ z, (z < c.ltr ∨ c.ltr+3*c.n ≤ z) → s2.μ z = s.μ z := fun z hz => by
    rw [μ2, m5DecMem_out hz]; exact hμ1o z hz
  have hr2 : s.r ⊆ s2.r := by rw [rr2]; exact hr1.trans Set.subset_union_left
  have hdg : ∀ k < c.n, s2.μ (c.ltr+k) = ((h2q3m5Ltr w k : ℕ) : ℤ) := fun k hk => by
    have hk' : k < U.n := by rw [← sem.hn]; exact hk
    have : h2q3m5Dg (h2Q3WordCode w) 5 k = h2q3m5Ltr w k := h2q3m5_code_digit w k hk'
    rw [μ2, m5DecMem_dg hk, this]
  have hnz : ∀ k < c.n, s2.μ (c.ltr+c.n+k) = ((m5nz w k : ℕ) : ℤ) := fun k hk => by
    have hk' : k < U.n := by rw [← sem.hn]; exact hk
    have e : h2q3m5Dg (h2Q3WordCode w) 5 k = h2q3m5Ltr w k := h2q3m5_code_digit w k hk'
    rw [μ2, m5DecMem_nz hk, e]; unfold m5nz; split_ifs <;> simp
  have hdpv : ∀ k < c.n, s2.μ (c.ltr+2*c.n+k) = ((h2q3m5Ltr w k * 5^k : ℕ) : ℤ) := fun k hk => by
    have hk' : k < U.n := by rw [← sem.hn]; exact hk
    have e : h2q3m5Dg (h2Q3WordCode w) 5 k = h2q3m5Ltr w k := h2q3m5_code_digit w k hk'
    rw [μ2, m5DecMem_dp hk, e]
  have hlr : ∀ k < 3*c.n, ((c.ltr+k : ℕ) : ℤ) ∈ s2.r := fun k hk => by
    rw [rr2]; exact Or.inr (m3cells_mem.mpr ⟨by omega, by omega⟩)
  have hlr' : ∀ k < c.n, ((c.ltr+c.n+k : ℕ) : ℤ) ∈ s2.r := fun k hk => by
    have := hlr (c.n+k) (by omega); rwa [← add_assoc] at this
  have hnz1 : ∀ k, m5nz w k ≤ 1 := fun k => by unfold m5nz; split_ifs <;> omega
  have e3hes : ([v 15 +' v 4, v 15 +' v 4, v 15 +' v 4, v 4] : List Expr).map (slEv s2.ρ) =
      [c.ltr+c.n, c.ltr+c.n, c.ltr+c.n, c.n] := by
    simp [slEv, ρ2, ρ1, Function.update_apply, r4, r15]
  have h1W : (1 : ℤ) ≤ lim.word := le_trans (by norm_num) c.hS.const_le
  have hsum : ∑ i ∈ Finset.range c.n, (s2.μ (c.ltr+c.n+i)).toNat * (s2.μ (c.ltr+c.n+i)).toNat *
      (s2.μ (c.ltr+c.n+i)).toNat = ∑ k ∈ Finset.range c.n, m5nz w k * m5nz w k * m5nz w k := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hnz i (Finset.mem_range.mp hi)]; simp only [Int.toNat_natCast]
  have hsum_le : ∑ k ∈ Finset.range c.n, m5nz w k * m5nz w k * m5nz w k ≤ c.n := by
    calc _ ≤ ∑ k ∈ Finset.range c.n, 1 := Finset.sum_le_sum fun k _ => by
          have := hnz1 k
          calc m5nz w k * m5nz w k * m5nz w k ≤ 1 * 1 * 1 :=
            Nat.mul_le_mul (Nat.mul_le_mul this this) this
            _ = 1 := by norm_num
      _ = c.n := by simp
  refine smOkQT_cons _ (T1 := c.n*60+60) (T2 := 800*c.n+400-(c.n*360+100)-(c.n*360+100)-(c.n*60+60))
    ?_ ?_ (fun s3 e3 => smOkQT_nil _ ?_) (by omega)
  · refine m5_ok_dot (a := a) hI.dot [v 15 +' v 4, v 15 +' v 4, v 15 +' v 4, v 4] 22 s2
      (c.ltr+c.n) (c.ltr+c.n) (c.ltr+c.n) c.n e3hes ?_ hd c.hS ?_ ?_ ?_ (by omega) ?_ ?_
    · intro e he; simp at he
      rcases he with rfl | rfl | rfl | rfl <;>
        simp [slRok, slEv, ρ2, ρ1, Function.update_apply, r4, r15] <;> omega
    · intro i hi; rw [hnz i hi]; exact ⟨by positivity, hlr' i hi⟩
    · intro i hi; rw [hnz i hi]; exact ⟨by positivity, hlr' i hi⟩
    · intro i hi; rw [hnz i hi]; exact ⟨by positivity, hlr' i hi⟩
    · intro i hi; rw [hnz i hi]; simp only [Int.toNat_natCast]
      have := hnz1 i
      exact le_trans (by exact_mod_cast (Nat.mul_le_mul this this)) h1W
    · rw [hsum]; exact le_trans (by exact_mod_cast hsum_le) hnW
  · simp [Sm.cost, Expr.cost, m5E_Tdot, slEv, ρ2, ρ1, Function.update_apply, r4] <;> omega
  have ρ3 : s3.ρ = Function.update s2.ρ 22 (∑ k ∈ Finset.range c.n,
      m5nz w k * m5nz w k * m5nz w k) := by
    rw [e3]; simp only [Sm.step]; congr 1
    rw [m5E_Odot]
    simp only [e3hes, List.getD_cons_zero, List.getD_cons_succ]
    exact hsum
  have μ3 : s3.μ = s2.μ := by rw [e3]; simp [Sm.step, m5E_Mdot]
  have rr3 : s3.r = s2.r := by rw [e3]; simp [Sm.step, m5E_Rdot]
  have hρ3 : ∀ y, y ≠ 21 → y ≠ 22 → y ≠ 27 → s3.ρ y = s.ρ y := fun y h1 h2 h3 => by
    rw [ρ3]; simp only [Function.update_apply, if_neg h2]
    rw [ρ2]; simp only [Function.update_apply, if_neg h3]
    rw [ρ1]; simp only [Function.update_apply, if_neg h1]
  have hμ3 : s3.μ = s2.μ := μ3
  refine ⟨?_, ?_, ?_, ?_, ?_, hρ3, fun z hz => by rw [μ3]; exact hμ2o z hz, by rw [rr3]; exact hr2⟩
  · refine M5St.frame c hst0 c.ltr le_rfl (fun z _ hz => by rw [μ3]; exact hμ2o z (by rcases hz with h | h; exacts [Or.inl h, Or.inr (by omega)]))
      (by rw [rr3]; exact hr2) (fun y hy => hρ3 y (by omega) (by omega) (by omega))
  · intro k hk; rw [μ3, rr3, hnz k hk]
    exact ⟨rfl, hnz1 k, hlr' k hk⟩
  · intro k hk; rw [μ3, rr3, hdpv k hk]
    exact ⟨rfl, by have := hlr (2*c.n+k) (by omega); rwa [← add_assoc] at this⟩
  · rw [ρ3]; simp only [Function.update_apply, if_neg (show (21:ℕ) ≠ 22 by norm_num)]
    rw [ρ2]; simp only [Function.update_apply, if_neg (show (21:ℕ) ≠ 27 by norm_num)]
    rw [ρ1]; simp
  · rw [ρ3]; simp only [Function.update_apply, if_true]
    rw [sem.hn, m5nz3]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM5Rank` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `umap` (M5): the invariant of the rank loop and its body
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

/-- The profile filter. -/
def m5pred {U : UnitSpec} (ρ : Fin (U.L+1) → ℕ) (w : Word U.n) : Bool :=
  decide ((privSet w).card+∑ d, ρ d = U.h)

theorem m5_prof {U : UnitSpec} (ρ : Fin (U.L+1) → ℕ) :
    h2Q3MProf U ρ = (allWords U.n).filter (m5pred ρ) := rfl

section

variable {lim : Limits} {P : Program} {d B a : ℕ} (c : M5C lim B) {U : UnitSpec} {Ac : UnitAct U}
  (ρ : Fin (U.L+1) → ℕ) {S : Ac.Sample} (mem0 : ℕ → ℤ) (live0 : Set ℤ)

/-- The filled rows. -/
def M5Cells (S : Ac.Sample) (s : SlSt) (k : ℕ) : Prop :=
  ∀ i p (hi : i < (h2Q3MProf U ρ).length) (hp : p < (U.catalog Ac.j).length), i < k →
    s.μ (m5cell c i p) = h2Q3MMap U Ac ρ S ((h2Q3MProf U ρ).get ⟨i, hi⟩) ⟨p, hp⟩ ∧
      ((m5cell c i p : ℕ) : ℤ) ∈ s.r

/-- The invariant of the rank loop before rank `r`. -/
def M5RInv (S : Ac.Sample) (r : ℕ) (s : SlSt) : Prop :=
  M5St c mem0 live0 s ∧ s.ρ 10 = ∑ d, ρ d ∧ s.ρ 20 = m5row (allWords U.n) (m5pred ρ) r ∧
  M5Cells c ρ S s (m5row (allWords U.n) (m5pred ρ) r)

theorem M5Cells.frame {s s' : SlSt} {k : ℕ} (h : M5Cells c ρ S s k) (hdin : c.din = (h2Q3MProf U ρ).length)
    (hcat : c.cat = (U.catalog Ac.j).length)
    (hμ : ∀ z, z < c.ltr → s'.μ z = s.μ z) (hr : s.r ⊆ s'.r) : M5Cells c ρ S s' k := by
  intro i p hi hp hik
  obtain ⟨h1, h2⟩ := h i p hi hp hik
  have hum := c.hum
  have hdin2 : i*c.cat+c.cat ≤ c.din*c.cat := by
    have := Nat.mul_le_mul_right c.cat (Nat.succ_le_of_lt (hdin ▸ hi))
    rw [Nat.succ_mul] at this; exact this
  have : c.ws ≤ c.ltr := by simp [M5C.ltr]; omega
  refine ⟨by rw [hμ _ (by unfold m5cell; omega)]; exact h1, hr h2⟩

theorem m5_test_b (n h priv sρ : ℕ) (hp : priv ≤ n) :
    (decide (n + sρ = h + (n - priv)) = decide (priv + sρ = h)) := by
  by_cases e : priv + sρ = h
  · simp [e]; omega
  · simp [e]; omega

theorem m5_acc_rank (U : UnitSpec) (r : ℕ) (hr : r < 5^U.n) (hW : r < (allWords U.n).length) :
    h2q3m5Acc h2q3m5Pi r 5 U.n U.n = h2Q3WordCode ((allWords U.n)[r]'hW) := by
  rw [h2q3m5_rank_code U.n r hr hW]; rfl

/-- The state after decoding the rank. -/
def M5Mid (S : Ac.Sample) (r : ℕ) (w : Word U.n) (s : SlSt) : Prop :=
  M5St c mem0 live0 s ∧ M5Nz c s (m5nz w) ∧ M5Dp c s (fun k => h2q3m5Ltr w k * 5^k) ∧
  s.ρ 21 = h2Q3WordCode w ∧ s.ρ 22 = c.n - (privSet w).card ∧ s.ρ 19 = r ∧
  s.ρ 10 = ∑ d, ρ d ∧ s.ρ 20 = m5row (allWords U.n) (m5pred ρ) r ∧
  M5Cells c ρ S s (m5row (allWords U.n) (m5pred ρ) r)

set_option maxHeartbeats 4000000 in
theorem m5_rbody (hB : (B : ℤ) ≤ lim.word) (hI : M5Inst P a) (hd : d < lim.depth)
    (sem : M5Sem c U Ac ρ S mem0 live0) (hh : c.h = U.h) (hdin : c.din = (h2Q3MProf U ρ).length)
    (hsB : ∑ d, ρ d + c.n ≤ B) (hhB : c.h + c.n ≤ B) (r : ℕ) (hr : r < 5^c.n) :
    HT lim P d (m5RBody a) (fun s => M5RInv c ρ mem0 live0 S r s ∧ s.ρ 19 = r)
      (fun _ => 800*c.n+430 + m5ind (allWords U.n) (m5pred ρ) r *
        (c.cat*(c.j*(700*c.n+520)+400*c.n+410)+40))
      (fun s s' => M5RInv c ρ mem0 live0 S (r+1) s' ∧ s'.ρ 19 = r) := by
  have hr' : r < 5^U.n := by rw [← sem.hn]; exact hr
  have hW : r < (allWords U.n).length := by rw [h2q3m5_len_allWords]; exact hr'
  set w : Word U.n := (allWords U.n)[r]'hW with hw
  have hA : HT lim P d (smStmt (m5W1 a)) (fun s => M5RInv c ρ mem0 live0 S r s ∧ s.ρ 19 = r)
      (fun _ => 800*c.n+400) (fun s s1 => M5Mid c ρ mem0 live0 S r w s1) := by
    refine HT.smQT (m5E a) hB _ _ _ _ (fun s hs => ?_)
    obtain ⟨⟨hst, h10, h20, hcl⟩, h19⟩ := hs
    refine smOkQT_mono (m5_w1 c ρ mem0 live0 hI hd sem w r hr ?_ s hst h19) ?_
    · rw [sem.hn]; exact m5_acc_rank U r hr' hW
    rintro s1 ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩
    refine ⟨q1, q2, q3, q4, q5, ?_, ?_, ?_, hcl.frame c ρ hdin sem.hcat (fun z hz => q7 z (Or.inl hz)) q8⟩
    · rw [q6 19 (by omega) (by omega) (by omega)]; exact h19
    · rw [q6 10 (by omega) (by omega) (by omega)]; exact h10
    · rw [q6 20 (by omega) (by omega) (by omega)]; exact h20
  have hbeq : ∀ s : SlSt, M5Mid c ρ mem0 live0 S r w s → m5Test.b s.ρ = m5pred ρ w := by
    intro s hs
    obtain ⟨⟨⟨r0, r1, r2, r3, r4, r5, -⟩, -⟩, -, -, -, h22, -, h10, -⟩ := hs
    simp only [m5Test, Cn.b, Cn.eq, slEv, m5pred, r4, r5, h22, h10]
    rw [hh, sem.hn]
    exact m5_test_b _ _ _ _ (by have := Finset.card_le_univ (privSet w); simpa [sem.hn] using this)
  have hI2 : HT lim P d (Stmt.ite m5Test.cond (m5Pass a) .skip) (M5Mid c ρ mem0 live0 S r w)
      (fun _ => 30 + m5ind (allWords U.n) (m5pred ρ) r * (c.cat*(c.j*(700*c.n+520)+400*c.n+410)+40))
      (fun s s' => M5RInv c ρ mem0 live0 S (r+1) s' ∧ s'.ρ 19 = r) := by
    refine HT.mono (HT.ite hB m5Test (T := fun s => if m5Test.b s.ρ = true then
      (c.cat*(c.j*(700*c.n+520)+400*c.n+410)+40) else 0) (fun s hs => ?_) ?_ ?_)
      (fun s hs => hs) (fun s hs => ?_) (fun s s' _ h => h)
    · obtain ⟨⟨⟨r0, r1, r2, r3, r4, r5, -⟩, -⟩, -, -, -, h22, -, h10, -⟩ := hs
      simp only [Cn.ok, m5Test, slRok, slEv, r4, r5, h22, h10]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [true_and, and_true] <;> first | trivial | omega
    · -- the word is a profile word
      have hrowlt : m5row (allWords U.n) (m5pred ρ) r < r+1 := by
        have := m5row_le (allWords U.n) (m5pred ρ) r; omega
      refine HT.mono (m5_pass c ρ mem0 live0 hB hI hd sem w (m5row (allWords U.n) (m5pred ρ) r)
        (by have := m5row_le (allWords U.n) (m5pred ρ) r
            have := c.h5B; omega)) (fun s hs => ?_) (fun s hs => ?_) (fun s s' hs h => ?_)
      · obtain ⟨⟨hst, hnz, hdp, h21, h22, h19, h10, h20, hcl⟩, hb⟩ := hs
        have hp : m5pred ρ w = true := by rw [← hbeq s ⟨hst, hnz, hdp, h21, h22, h19, h10, h20, hcl⟩]; exact hb
        obtain ⟨hlt, -⟩ := m5row_get (allWords U.n) (m5pred ρ) r hW hp
        exact ⟨⟨hst, hnz, hdp, h20, h21⟩, by rw [hdin, m5_prof]; exact hlt⟩
      · obtain ⟨hm, hb⟩ := hs
        rw [if_pos hb]
      · obtain ⟨⟨hst, hnz, hdp, h21, h22, h19, h10, h20, hcl⟩, hb⟩ := hs
        have hp : m5pred ρ w = true := by rw [← hbeq s ⟨hst, hnz, hdp, h21, h22, h19, h10, h20, hcl⟩]; exact hb
        obtain ⟨hlt, hget⟩ := m5row_get (allWords U.n) (m5pred ρ) r hW hp
        obtain ⟨q1, q2, q3, q4, q5⟩ := h
        have hrs := m5row_succ (allWords U.n) (m5pred ρ) r hW
        rw [← hw, hp] at hrs
        refine ⟨⟨q1.1, ?_, ?_, ?_⟩, ?_⟩
        · rw [q5 10 (by omega)]; exact h10
        · rw [q1.2.2.2.1, hrs]; simp
        · intro i' p hi hp' hik
          have hik' : i' < m5row (allWords U.n) (m5pred ρ) r + 1 := by rw [hrs] at hik; simpa using hik
          by_cases he : i' = m5row (allWords U.n) (m5pred ρ) r
          · subst he
            obtain ⟨hmap, hmem⟩ := q2 p hp'
            have hgw : (h2Q3MProf U ρ).get ⟨_, hi⟩ = w := by
              simpa [m5_prof, hw] using hget
            exact ⟨by rw [hmap, hgw], hmem⟩
          · obtain ⟨e1, e2⟩ := hcl i' p hi hp' (by omega)
            have hlt' : i' < m5row (allWords U.n) (m5pred ρ) r := by omega
            have hum := c.hum
            have hm1 : (i'+1)*c.cat ≤ c.din*c.cat :=
              Nat.mul_le_mul_right _ (by rw [hdin]; exact hi)
            have hm2 : (i'+1)*c.cat ≤ (m5row (allWords U.n) (m5pred ρ) r)*c.cat :=
              Nat.mul_le_mul_right _ hlt'
            rw [Nat.succ_mul] at hm1 hm2
            have hws : c.ws ≤ c.ba := by simp [M5C.ba]; omega
            have hpc : p < c.cat := by rw [sem.hcat]; exact hp'
            refine ⟨?_, q4 e2⟩
            rw [q3 _ (Or.inl (by unfold m5cell; omega)) (fun t' ht' => by unfold m5cell; omega)]
            exact e1
        · rw [q5 19 (by omega)]; exact h19
    · -- the word is not a profile word
      refine HT.mono (HT.skip (lim := lim) (P := P) (d := d)) (fun s _ => trivial) (fun s _ => Nat.zero_le _)
        (fun s s' hs h => ?_)
      obtain ⟨⟨hst, hnz, hdp, h21, h22, h19, h10, h20, hcl⟩, hb⟩ := hs
      have hp : m5pred ρ w = false := by
        rw [← hbeq s ⟨hst, hnz, hdp, h21, h22, h19, h10, h20, hcl⟩]; simpa using hb
      have hrs := m5row_succ (allWords U.n) (m5pred ρ) r hW
      rw [← hw, hp] at hrs
      simp only [Bool.false_eq_true, if_false, add_zero] at hrs
      subst h
      exact ⟨⟨hst, h10, by rw [hrs]; exact h20, by rw [hrs]; exact hcl⟩, h19⟩
    · have hb := hbeq s hs
      have hc : m5Test.cost ≤ 28 := by simp [Cn.cost, m5Test, Expr.cost]
      have hind := m5ind_eq (allWords U.n) (m5pred ρ) r hW
      rw [← hw] at hind
      rw [hb]
      by_cases hp : m5pred ρ w = true
      · rw [if_pos hp, hind, if_pos hp]; omega
      · rw [if_neg hp, hind, if_neg hp]; omega
  unfold m5RBody
  exact HT.seq hA hI2 (fun s hs => hs) (fun s s1 _ hq => hq) (fun s _ => by omega)
    (fun s s1 _ _ => by omega) (fun s s1 s2 _ _ hq2 => hq2)

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM5RLoop` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `umap` (M5): the loop over the ranks
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d B a : ℕ} (c : M5C lim B) {U : UnitSpec} {Ac : UnitAct U}
  (ρ : Fin (U.L+1) → ℕ) {S : Ac.Sample} (mem0 : ℕ → ℤ) (live0 : Set ℤ)

theorem M5RInv.upd19 {r : ℕ} {s : SlSt} (h : M5RInv c ρ mem0 live0 S r s) (x : ℕ) :
    M5RInv c ρ mem0 live0 S r ⟨Function.update s.ρ 19 x, s.μ, s.r⟩ := by
  obtain ⟨hst, h10, h20, hcl⟩ := h
  refine ⟨M5St.frame c hst c.ba (by simp [M5C.ba, M5C.ltr] <;> omega) (fun z _ _ => rfl)
    subset_rfl (fun y hy => ?_), ?_, ?_, hcl⟩
  · simp only [Function.update_apply]; rw [if_neg (by omega)]
  · simp only [Function.update_apply]; rw [if_neg (by omega)]; exact h10
  · simp only [Function.update_apply]; rw [if_neg (by omega)]; exact h20

set_option maxHeartbeats 4000000 in
theorem m5_rloop (hB : (B : ℤ) ≤ lim.word) (hI : M5Inst P a) (hd : d < lim.depth)
    (sem : M5Sem c U Ac ρ S mem0 live0) (hh : c.h = U.h) (hdin : c.din = (h2Q3MProf U ρ).length)
    (hsB : ∑ d, ρ d + c.n ≤ B) (hhB : c.h + c.n ≤ B) :
    HT lim P d (Stmt.for 19 (v 18) (m5RBody a))
      (fun s => M5St c mem0 live0 s ∧ s.ρ 10 = ∑ d, ρ d ∧ s.ρ 20 = 0)
      (fun _ => 5^c.n*(800*c.n+440) +
        c.din*(c.cat*(c.j*(700*c.n+520)+400*c.n+410)+40) + 10)
      (fun _ s' => M5RInv c ρ mem0 live0 S (5^c.n) s') := by
  have h5B := c.h5B
  have hlen : (allWords U.n).length = 5^c.n := by rw [h2q3m5_len_allWords, sem.hn]
  have key := HT.for (lim := lim) (P := P) (d := d) (B := B) hB 19 (v 18) (5^c.n) (m5RBody a)
    (M5RInv c ρ mem0 live0 S)
    (fun r => 800*c.n+430 + m5ind (allWords U.n) (m5pred ρ) r *
        (c.cat*(c.j*(700*c.n+520)+400*c.n+410)+40))
    (fun r hr s hinv => by
      obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r11, r12, r13, r14, r15, r16, r17, r18⟩ :=
        hinv.1.1
      exact ⟨by simp [slRok, r18], by simp [slEv, r18]⟩)
    (fun r hr => by
      refine HT.mono (m5_rbody c ρ mem0 live0 hB hI hd sem hh hdin hsB hhB r hr) (fun s hs => hs)
        (fun s _ => le_rfl) (fun s s' hs h => ⟨h.2, h.1.upd19 c ρ mem0 live0 (r+1)⟩))
    (le_trans (by exact_mod_cast h5B) hB)
  refine HT.mono key (fun s hs => ?_) (fun s hs => ?_) (fun s s' _ h => h.2)
  · refine ⟨M5St.frame c hs.1 c.ba (by simp [M5C.ba, M5C.ltr] <;> omega) (fun z _ _ => rfl)
      subset_rfl (fun y hy => ?_), ?_, ?_, ?_⟩
    · simp only [Function.update_apply]; rw [if_neg (by omega)]
    · simp only [Function.update_apply]; rw [if_neg (by omega)]; exact hs.2.1
    · simp only [Function.update_apply]; rw [if_neg (by omega), hs.2.2]; simp [m5row]
    · intro i p hi hp hik; simp [m5row] at hik
  · have h1 : (v 18).cost = 1 := by simp [Expr.cost]
    simp only [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
    rw [← Finset.sum_mul, m5row_sum (allWords U.n) (m5pred ρ) (5^c.n) hlen.ge]
    rw [← hlen, m5row_full, ← m5_prof, ← hdin]
    nlinarith

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM5Setup` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `umap` (M5): the setup block
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ}

theorem smCost_append (E : SmEnv) : ∀ (l1 l2 : List Sm) (s : SlSt),
    smCost E (l1 ++ l2) s = smCost E l1 s + smCost E l2 (smRun E l1 s)
  | [], l2, s => by simp [smCost, smRun]
  | a :: l, l2, s => by
    simp only [List.cons_append, smCost, smRun, smCost_append E l l2]; omega

theorem smOkQT_append (E : SmEnv) (l1 l2 : List Sm) (s : SlSt) (T1 T2 : ℕ) (Q : SlSt → Prop)
    (h : smOkQT (lim := lim) (P := P) (d := d) (B := B) E l1 s T1 (fun s1 =>
      smOkQT (lim := lim) (P := P) (d := d) (B := B) E l2 s1 T2 Q)) :
    smOkQT (lim := lim) (P := P) (d := d) (B := B) E (l1 ++ l2) s (T1+T2) Q := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨(smOk_append E l1 l2 s).mpr ⟨h1, h3⟩, ?_, by rw [smRun_append]; exact h5⟩
  rw [smCost_append]; omega

end

/-- The first part of the setup: the context and the addresses. -/
def m5SR : List Sm :=
  [.ld 4 (v 0), .ld 5 (v 0 +' k 1), .ld 6 (v 0 +' k 2), .ld 7 (v 0 +' k 3), .ld 8 (v 0 +' k 4),
   .ld 9 (v 0 +' k 5),
   .set 11 ((v 3 +' v 4) +' k 1), .set 12 (((v 3 +' (k 2 *' v 4)) +' k 2)),
   .set 13 (v 12 +' k 5), .set 14 (v 13 +' k 5), .set 15 (v 14 +' k 2),
   .set 16 (v 15 +' (k 3 *' v 4)), .set 17 (v 16 +' (k 3 *' v 4))]

section

variable {lim : Limits} {P : Program} {d B : ℕ} (c : M5C lim B)

set_option maxHeartbeats 4000000 in
theorem m5_setupR (E : SmEnv) (mem0 : ℕ → ℤ) (live0 : Set ℤ) (s : SlSt)
    (h0 : s.ρ 0 = c.u) (h1 : s.ρ 1 = c.kt) (h2 : s.ρ 2 = c.um) (h3 : s.ρ 3 = c.ws)
    (hv : ∀ k < 6, s.μ (c.u+k) = (([c.n, c.h, c.L, c.j, c.catJ, c.cat].getD k 0 : ℕ) : ℤ) ∧
      ((c.u+k : ℕ) : ℤ) ∈ s.r) :
    smOkQT (lim := lim) (P := P) (d := d) (B := B) E m5SR s 300 (fun s' =>
      s'.ρ 0 = c.u ∧ s'.ρ 1 = c.kt ∧ s'.ρ 2 = c.um ∧ s'.ρ 3 = c.ws ∧ s'.ρ 4 = c.n ∧ s'.ρ 5 = c.h ∧
      s'.ρ 6 = c.L ∧ s'.ρ 7 = c.j ∧ s'.ρ 8 = c.catJ ∧ s'.ρ 9 = c.cat ∧ s'.ρ 11 = c.pw2 ∧
      s'.ρ 12 = c.pm5 ∧ s'.ρ 13 = c.i5 ∧ s'.ρ 14 = c.i2 ∧ s'.ρ 15 = c.ltr ∧ s'.ρ 16 = c.ba ∧
      s'.ρ 17 = c.bb ∧ (∀ y, (y < 4 ∨ 18 ≤ y) → s'.ρ y = s.ρ y) ∧ s'.μ = s.μ ∧ s'.r = s.r) := by
  have hctx := c.hctx; have htop := c.htop; have hum := c.hum; have hws := c.hws
  have hBs := c.hBs; have hsp0 := c.en_sp
  have ep : c.pw2 = c.ws+c.n+1 := rfl
  have epm : c.pm5 = c.ws+2*c.n+2 := rfl
  have ei5 : c.i5 = c.ws+2*c.n+7 := rfl
  have ei2 : c.i2 = c.ws+2*c.n+12 := rfl
  have el : c.ltr = c.ws+2*c.n+14 := rfl
  have eb : c.ba = c.ws+5*c.n+14 := rfl
  have ebb : c.bb = c.ws+8*c.n+14 := rfl
  have een : c.en = c.ws+11*c.n+14 := rfl
  unfold m5SR
  have hvk : ∀ k < 6, (s.μ (c.u+k)).toNat = [c.n, c.h, c.L, c.j, c.catJ, c.cat].getD k 0 := fun k hk => by
    rw [(hv k hk).1]; simp
  have hv0 := hv 0 (by norm_num); have hv1 := hv 1 (by norm_num); have hv2 := hv 2 (by norm_num)
  have hv3 := hv 3 (by norm_num); have hv4 := hv 4 (by norm_num); have hv5 := hv 5 (by norm_num)
  simp only [List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.add_zero] at hv0 hv1 hv2 hv3 hv4 hv5
  have hm0 := hv0.2; have hm1 := hv1.2; have hm2 := hv2.2; have hm3 := hv3.2; have hm4 := hv4.2
  have hm5 := hv5.2
  push_cast at hm0 hm1 hm2 hm3 hm4 hm5
  have e0 : s.μ c.u = (c.n : ℤ) := hv0.1
  refine ⟨?_, ?_, ?_⟩
  · simp only [smOk, Sm.ok, Sm.step, slEv, slRok, Function.update_apply, h0, h3]
    simp (config := {decide := true}) [e0, hv0, hv1, hv2, hv3, hv4, hv5]
    and_intros <;> try omega
  · simp [smCost, Sm.cost, Expr.cost]
  · simp only [smRun, Sm.step, slEv, Function.update_apply, h0, h1, h2, h3, e0]
    simp (config := {decide := true}) [hv1, hv2, hv3, hv4, hv5, ep, epm, ei5, ei2, el, eb, ebb]
    refine ⟨by omega, by omega, fun y hy => ?_⟩
    rcases hy with hy | hy <;> simp only [show y ≠ 17 by omega, show y ≠ 16 by omega, show y ≠ 15 by omega, show y ≠ 14 by omega, show y ≠ 13 by omega, show y ≠ 12 by omega, show y ≠ 11 by omega, show y ≠ 9 by omega, show y ≠ 8 by omega, show y ≠ 7 by omega, show y ≠ 6 by omega, show y ≠ 5 by omega, show y ≠ 4 by omega, if_false]

end

/-- The second part of the setup: the small tables. -/
def m5ST : List Sm :=
  [.st (v 12) (k 0), .st (v 12 +' k 1) (k 1), .st (v 12 +' k 2) (k 3), .st (v 12 +' k 3) (k 2),
   .st (v 12 +' k 4) (k 4),
   .st (v 13) (k 0), .st (v 13 +' k 1) (k 1), .st (v 13 +' k 2) (k 2), .st (v 13 +' k 3) (k 3),
   .st (v 13 +' k 4) (k 4), .st (v 14) (k 0), .st (v 14 +' k 1) (k 1)]

section

variable {lim : Limits} {P : Program} {d B : ℕ} (c : M5C lim B)

set_option maxHeartbeats 4000000 in
theorem m5_setupT (E : SmEnv) (s : SlSt)
    (h12 : s.ρ 12 = c.pm5) (h13 : s.ρ 13 = c.i5) (h14 : s.ρ 14 = c.i2) :
    smOkQT (lim := lim) (P := P) (d := d) (B := B) E m5ST s 200 (fun s' =>
      s'.ρ = s.ρ ∧ (∀ t < 5, s'.μ (c.pm5+t) = ((h2q3m5Pi t : ℕ) : ℤ) ∧ ((c.pm5+t : ℕ) : ℤ) ∈ s'.r) ∧
      (∀ t < 5, s'.μ (c.i5+t) = ((t : ℕ) : ℤ) ∧ ((c.i5+t : ℕ) : ℤ) ∈ s'.r) ∧
      (∀ t < 2, s'.μ (c.i2+t) = ((t : ℕ) : ℤ) ∧ ((c.i2+t : ℕ) : ℤ) ∈ s'.r) ∧
      (∀ z, (z < c.pm5 ∨ c.i2+2 ≤ z) → s'.μ z = s.μ z) ∧ s.r ⊆ s'.r) := by
  have hws := c.hws; have hBs := c.hBs; have hsp0 := c.en_sp
  have epm : c.pm5 = c.ws+2*c.n+2 := rfl
  have ei5 : c.i5 = c.ws+2*c.n+7 := rfl
  have ei2 : c.i2 = c.ws+2*c.n+12 := rfl
  have een : c.en = c.ws+11*c.n+14 := rfl
  unfold m5ST
  refine ⟨?_, ?_, ?_⟩
  · simp only [smOk, Sm.ok, Sm.step, slEv, slRok, h12, h13, h14, Function.update_apply]
    simp (config := {decide := true}) []
    and_intros <;> omega
  · simp [smCost, Sm.cost, Expr.cost]
  · simp only [smRun, Sm.step, slEv, h12, h13, h14]
    refine ⟨trivial, ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht; interval_cases t <;> simp [Function.update_apply, h2q3m5Pi] <;> omega
    · intro t ht; interval_cases t <;> simp [Function.update_apply] <;> omega
    · intro t ht; interval_cases t <;> simp [Function.update_apply] <;> omega
    · intro z hz
      simp only [Function.update_apply]
      split_ifs <;> first | rfl | omega
    · intro x hx; simp [hx]

end

/-- The third part of the setup: the power tables, `5^n`, the sum. -/
def m5SP (a : ℕ) : List Sm :=
  [.call (a+1) [k 5, v 4, v 3] 27, .call (a+1) [k 2, v 4, v 11] 27,
   .ld 18 (v 3 +' v 4), .set 10 (k 0)]

section

variable {lim : Limits} {P : Program} {d B a : ℕ} (c : M5C lim B)

set_option maxHeartbeats 4000000 in
theorem m5_setupP (hI : M5Inst P a) (hd : d < lim.depth) (s : SlSt)
    (h3 : s.ρ 3 = c.ws) (h4 : s.ρ 4 = c.n) (h11 : s.ρ 11 = c.pw2) :
    smOkQT (lim := lim) (P := P) (d := d) (B := B) (m5E a) (m5SP a) s (160*c.n+400) (fun s' =>
      (∀ k ≤ c.n, s'.μ (c.ws+k) = ((5^k : ℕ) : ℤ) ∧ ((c.ws+k : ℕ) : ℤ) ∈ s'.r) ∧
      (∀ k ≤ c.n, s'.μ (c.pw2+k) = ((2^k : ℕ) : ℤ) ∧ ((c.pw2+k : ℕ) : ℤ) ∈ s'.r) ∧
      s'.ρ 18 = 5^c.n ∧ s'.ρ 10 = 0 ∧ (∀ y, y ≠ 18 → y ≠ 10 → y ≠ 27 → s'.ρ y = s.ρ y) ∧
      (∀ z, (z < c.ws ∨ c.pw2+c.n+1 ≤ z) → s'.μ z = s.μ z) ∧ s.r ⊆ s'.r) := by
  have hws := c.hws; have hnB := c.hnB; have h5B := c.h5B; have hBs := c.hBs
  have hsp0 := c.en_sp
  have ep : c.pw2 = c.ws+c.n+1 := rfl
  have een : c.en = c.ws+11*c.n+14 := rfl
  have hnle : c.n ≤ B := by
    have := Nat.le_mul_of_pos_right c.n (show 0 < c.L+3 by omega); omega
  have h5W : ((5^c.n : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h5B) c.hBw
  have h2n : 2^c.n ≤ 5^c.n := Nat.pow_le_pow_left (by norm_num) _
  have h2W : ((2^c.n : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h2n) h5W
  unfold m5SP
  refine smOkQT_cons _ (T1 := 40*c.n+100) (T2 := 160*c.n+400-(40*c.n+100)) ?_ ?_
    (fun s1 e1 => ?_) (by omega)
  · refine m5_ok_pw (a := a) hI.pw [k 5, v 4, v 3] 27 s 5 c.n c.ws
      (by simp [slEv, h4, h3]) (by intro e he; simp at he; rcases he with rfl | rfl | rfl <;>
        simp [slRok, h3, h4] <;> omega) hd c.hS (by norm_num) (by omega) h5W
  · simp [Sm.cost, Expr.cost, m5E, slEv, h4]; omega
  obtain ⟨v1, ρ1⟩ : ∃ v, s1.ρ = Function.update s.ρ 27 v := ⟨_, by rw [e1]; rfl⟩
  have μ1 : s1.μ = m5PwMem s.μ 5 c.n c.ws := by
    rw [e1]; simp [Sm.step, m5E_Mpw, slEv, h4, h3]
  have rr1 : s1.r = s.r ∪ m3cells c.ws (c.n+1) := by
    rw [e1]; simp [Sm.step, m5E_Rpw, slEv, h4, h3]
  have hμ1v : ∀ k ≤ c.n, s1.μ (c.ws+k) = ((5^k : ℕ) : ℤ) := fun k hk => by
    rw [μ1]; exact m5PwMem_val hk
  have hμ1o : ∀ z, (z < c.ws ∨ c.ws+c.n+1 ≤ z) → s1.μ z = s.μ z := fun z hz => by
    rw [μ1]; exact m5PwMem_out hz
  have hr1 : s.r ⊆ s1.r := by rw [rr1]; exact Set.subset_union_left
  have h11' : s1.ρ 11 = c.pw2 := by rw [ρ1]; simp [Function.update_apply, h11]
  have h4' : s1.ρ 4 = c.n := by rw [ρ1]; simp [Function.update_apply, h4]
  refine smOkQT_cons _ (T1 := 40*c.n+100) (T2 := 160*c.n+400-(40*c.n+100)-(40*c.n+100)) ?_ ?_
    (fun s2 e2 => ?_) (by omega)
  · refine m5_ok_pw (a := a) hI.pw [k 2, v 4, v 11] 27 s1 2 c.n c.pw2
      (by simp [slEv, h4', h11']) (by intro e he; simp at he; rcases he with rfl | rfl | rfl <;>
        simp [slRok, h11', h4'] <;> omega) hd c.hS (by norm_num) (by omega) h2W
  · simp [Sm.cost, Expr.cost, m5E, slEv, h4']; omega
  obtain ⟨v2, ρ2⟩ : ∃ v, s2.ρ = Function.update s1.ρ 27 v := ⟨_, by rw [e2]; rfl⟩
  have μ2 : s2.μ = m5PwMem s1.μ 2 c.n c.pw2 := by
    rw [e2]; simp [Sm.step, m5E_Mpw, slEv, h4', h11']
  have rr2 : s2.r = s1.r ∪ m3cells c.pw2 (c.n+1) := by
    rw [e2]; simp [Sm.step, m5E_Rpw, slEv, h4', h11']
  have hμ2o1 : ∀ k ≤ c.n, s2.μ (c.ws+k) = ((5^k : ℕ) : ℤ) := fun k hk => by
    rw [μ2, m5PwMem_out (Or.inl (by omega))]; exact hμ1v k hk
  have hμ2v : ∀ k ≤ c.n, s2.μ (c.pw2+k) = ((2^k : ℕ) : ℤ) := fun k hk => by
    rw [μ2]; exact m5PwMem_val hk
  have hμ2o : ∀ z, (z < c.ws ∨ c.pw2+c.n+1 ≤ z) → s2.μ z = s.μ z := fun z hz => by
    rw [μ2, m5PwMem_out (by omega : z < c.pw2 ∨ c.pw2+c.n+1 ≤ z)]; exact hμ1o z (by omega)
  have hr2 : s.r ⊆ s2.r := by rw [rr2]; exact hr1.trans Set.subset_union_left
  have hc1 : ∀ k ≤ c.n, ((c.ws+k : ℕ) : ℤ) ∈ s2.r := fun k hk => by
    rw [rr2, rr1]; exact Or.inl (Or.inr (m3cells_mem.mpr ⟨by omega, by omega⟩))
  have hc2 : ∀ k ≤ c.n, ((c.pw2+k : ℕ) : ℤ) ∈ s2.r := fun k hk => by
    rw [rr2]; exact Or.inr (m3cells_mem.mpr ⟨by omega, by omega⟩)
  have h3' : s2.ρ 3 = c.ws := by
    rw [ρ2, ρ1]; simp [Function.update_apply, h3]
  have h4'' : s2.ρ 4 = c.n := by rw [ρ2, ρ1]; simp [Function.update_apply, h4]
  refine smOkQT_cons _ (T1 := 10) (T2 := 10) ?_ ?_ (fun s3 e3 => ?_) (by omega)
  · simp only [Sm.ok, slRok, slEv, h3', h4'']
    and_intros
    all_goals try omega
    all_goals first | trivial | (have := hc1 c.n le_rfl; simpa using this) | (rw [hμ2o1 c.n le_rfl]; positivity)
  · simp [Sm.cost, Expr.cost]
  have ρ3 : s3.ρ = Function.update s2.ρ 18 (5^c.n) := by
    rw [e3]; simp only [Sm.step, slEv, h3', h4'']
    rw [hμ2o1 c.n le_rfl, Int.toNat_natCast]
  have μ3 : s3.μ = s2.μ := by rw [e3]; rfl
  have rr3 : s3.r = s2.r := by rw [e3]; rfl
  refine smOkQT_cons _ (T1 := 10) (T2 := 0) ?_ ?_ (fun s4 e4 => smOkQT_nil _ ?_) (by omega)
  · simp [Sm.ok, slRok, slEv]
  · simp [Sm.cost, Expr.cost]
  have ρ4 : s4.ρ = Function.update s3.ρ 10 0 := by rw [e4]; simp [Sm.step, slEv]
  have μ4 : s4.μ = s2.μ := by rw [e4]; exact μ3
  have rr4 : s4.r = s2.r := by rw [e4]; exact rr3
  refine ⟨fun k hk => ?_, fun k hk => ?_, ?_, ?_, fun y h18 h10 h27 => ?_, fun z hz => ?_, ?_⟩
  · rw [μ4, rr4]; exact ⟨hμ2o1 k hk, hc1 k hk⟩
  · rw [μ4, rr4]; exact ⟨hμ2v k hk, hc2 k hk⟩
  · rw [ρ4, ρ3]; simp [Function.update_apply]
  · rw [ρ4]; simp
  · rw [ρ4, ρ3, ρ2, ρ1]; simp [Function.update_apply, h18, h10, h27]
  · rw [μ4]; exact hμ2o z hz
  · rw [rr4]; exact hr2

end

section

variable {lim : Limits} {P : Program} {d B a : ℕ} (c : M5C lim B)

theorem m5Setup_eq : m5Setup a = m5SR ++ m5ST ++ m5SP a := rfl

set_option maxHeartbeats 4000000 in
theorem m5_setup (hI : M5Inst P a) (hd : d < lim.depth) (mem0 : ℕ → ℤ) (live0 : Set ℤ) (s : SlSt)
    (h0 : s.ρ 0 = c.u) (h1 : s.ρ 1 = c.kt) (h2 : s.ρ 2 = c.um) (h3 : s.ρ 3 = c.ws)
    (hμ : s.μ = mem0) (hr : s.r = live0)
    (hv : ∀ k < 6, mem0 (c.u+k) = (([c.n, c.h, c.L, c.j, c.catJ, c.cat].getD k 0 : ℕ) : ℤ) ∧
      ((c.u+k : ℕ) : ℤ) ∈ live0) :
    smOkQT (lim := lim) (P := P) (d := d) (B := B) (m5E a) (m5Setup a) s (160*c.n+900) (fun s' =>
      M5St c mem0 live0 s' ∧ s'.ρ 10 = 0 ∧ s'.ρ 20 = s.ρ 20) := by
  have hws := c.hws; have hsp0 := c.en_sp
  have ep : c.pw2 = c.ws+c.n+1 := rfl
  have epm : c.pm5 = c.ws+2*c.n+2 := rfl
  have ei2 : c.i2 = c.ws+2*c.n+12 := rfl
  have een : c.en = c.ws+11*c.n+14 := rfl
  rw [m5Setup_eq]
  have := smOkQT_append (lim := lim) (P := P) (d := d) (B := B) (m5E a) (m5SR ++ m5ST) (m5SP a) s
    500 (160*c.n+400) (fun s' => M5St c mem0 live0 s' ∧ s'.ρ 10 = 0 ∧ s'.ρ 20 = s.ρ 20) ?_
  · simpa [show 500 + (160*c.n+400) = 160*c.n+900 by omega] using this
  subst hμ hr
  have hR := m5_setupR (P := P) (d := d) c (m5E a) s.μ s.r s h0 h1 h2 h3 hv
  refine smOkQT_append _ _ _ s 300 200 _ (smOkQT_mono hR (fun s1 hq => ?_))
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q11, q12, q13, q14, q15, q16, q17, qρ, qμ, qr⟩ := hq
  refine smOkQT_mono (m5_setupT (P := P) (d := d) c (m5E a) s1 q12 q13 q14) (fun s2 qt => ?_)
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := qt
  have h3' : s2.ρ 3 = c.ws := by rw [t1]; exact q3
  have h4' : s2.ρ 4 = c.n := by rw [t1]; exact q4
  have h11' : s2.ρ 11 = c.pw2 := by rw [t1]; exact q11
  refine smOkQT_mono (m5_setupP (P := P) (d := d) c hI hd s2 h3' h4' h11') (fun s3 qp => ?_)
  obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := qp
  have hws := c.hws; have hsp0 := c.en_sp
  have ep : c.pw2 = c.ws+c.n+1 := rfl
  have epm : c.pm5 = c.ws+2*c.n+2 := rfl
  have ei5 : c.i5 = c.ws+2*c.n+7 := rfl
  have ei2 : c.i2 = c.ws+2*c.n+12 := rfl
  have een : c.en = c.ws+11*c.n+14 := rfl
  have hρ : ∀ y, y ≠ 18 → y ≠ 10 → y ≠ 27 → s3.ρ y = s1.ρ y := fun y a b c' => by
    rw [p5 y a b c', t1]
  have hr3 : s.r ⊆ s3.r := (qr.symm ▸ subset_rfl : s.r ⊆ s1.r).trans (t6.trans p7)
  have hr1 : s1.r = s.r := qr
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨p1, p2, ?_, ?_, ?_⟩, ?_, hr3⟩, p4, by rw [hρ 20 (by omega) (by omega) (by omega), qρ 20 (Or.inr (by omega))]⟩
  · rw [hρ 0 (by omega) (by omega) (by omega)]; exact q0
  · rw [hρ 1 (by omega) (by omega) (by omega)]; exact q1
  · rw [hρ 2 (by omega) (by omega) (by omega)]; exact q2
  · rw [hρ 3 (by omega) (by omega) (by omega)]; exact q3
  · rw [hρ 4 (by omega) (by omega) (by omega)]; exact q4
  · rw [hρ 5 (by omega) (by omega) (by omega)]; exact q5
  · rw [hρ 6 (by omega) (by omega) (by omega)]; exact q6
  · rw [hρ 7 (by omega) (by omega) (by omega)]; exact q7
  · rw [hρ 8 (by omega) (by omega) (by omega)]; exact q8
  · rw [hρ 9 (by omega) (by omega) (by omega)]; exact q9
  · rw [hρ 11 (by omega) (by omega) (by omega)]; exact q11
  · rw [hρ 12 (by omega) (by omega) (by omega)]; exact q12
  · rw [hρ 13 (by omega) (by omega) (by omega)]; exact q13
  · rw [hρ 14 (by omega) (by omega) (by omega)]; exact q14
  · rw [hρ 15 (by omega) (by omega) (by omega)]; exact q15
  · rw [hρ 16 (by omega) (by omega) (by omega)]; exact q16
  · rw [hρ 17 (by omega) (by omega) (by omega)]; exact q17
  · exact p3
  · intro t ht
    obtain ⟨e1, e2⟩ := (t2 t ht)
    exact ⟨by rw [p6 _ (Or.inr (by omega)), e1], p7 e2⟩
  · intro t ht
    obtain ⟨e1, e2⟩ := (t3 t ht)
    exact ⟨by rw [p6 _ (Or.inr (by omega)), e1], p7 e2⟩
  · intro t ht
    obtain ⟨e1, e2⟩ := (t4 t ht)
    exact ⟨by rw [p6 _ (Or.inr (by omega)), e1], p7 e2⟩
  · intro z _ hz
    rw [p6 z (by omega), t5 z (by omega), qμ]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersGrpKCostA` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `groups`, cost: the item count is at most the incidence count
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem h2q3ngkc_link {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ}
    {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} (k : H2Q3NIObj C x hp)
    (hRec : k.Rec Q Nb M ε ps lim hn source plan b hb mem live) :
    ∃ hreq : ∀ z, k.o.D.request z < k.o.D.tags,
      ∀ z, (k.ie z).length ≤
        ((h2Q3Owner C k.o.G k.o.sel k.o.smp hreq k.o.entC).route z).card := by
  classical
  obtain ⟨hRo, -, -, -, -, -, htab, -⟩ := hRec
  obtain ⟨hreq, hsmp⟩ := h2q3nmr_ho_facts C Q Nb M ε ps lim hn source plan b hb mem live k.o hRo
  refine ⟨hreq, fun z => ?_⟩
  set S := ownerSys C k.o.G k.o.sel k.o.smp hreq with hS
  have hex : ∀ e, h2Q3NRte k.o z e →
      ∃ g ∈ S.route z, h2q3nmrDesc C k.o.G k.o.sel k.o.smp hreq g = e := by
    intro e he
    obtain ⟨c, hv, p, ω, hed, hf⟩ := he
    have hω : ∀ f, ω f ∈ (k.o.smp (k.o.tau z) c f (p f)).toFinset :=
      fun f => List.mem_toFinset.2 (hf f).2.1
    refine ⟨h2q3nmrMk C k.o.G k.o.sel k.o.smp hreq (k.o.tau z) c hv
      (h2q3nmrU C k.o.G k.o.sel k.o.smp (k.o.tau z) c p ω hω) ⟨k.o.D.request z, hreq z⟩, ?_, ?_⟩
    · exact (h2q3nmr_route_mk C k.o.G k.o.sel k.o.smp hreq z _ _ _ _ _).2
        ⟨rfl, rfl, fun f => ⟨p f, ω f, hω f, rfl, (hf f).1, (hf f).2.2⟩⟩
    · rw [h2q3nmr_desc_mk]; exact hed.symm
  have hnd : (k.ie z).Nodup := (htab z).2.2.2.2.1
  have hmem := (htab z).2.2.2.2.2
  by_cases h0 : (k.ie z).length = 0
  · rw [h0]; exact Nat.zero_le _
  obtain ⟨e0, he0⟩ := List.exists_mem_of_length_pos (Nat.pos_of_ne_zero h0)
  haveI : Nonempty S.G := ⟨(hex e0 ((hmem e0).1 he0)).choose⟩
  choose! f hf using hex
  calc (k.ie z).length = (k.ie z).toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ (S.route z).card := by
        refine Finset.card_le_card_of_injOn f (fun e he => ?_) (fun e he e' he' h => ?_)
        · exact (hf e ((hmem e).1 (List.mem_toFinset.1 he))).1
        · have h1 := (hf e ((hmem e).1 (List.mem_toFinset.1 he))).2
          have h2 := (hf e' ((hmem e').1 (List.mem_toFinset.1 he'))).2
          rw [← h1, ← h2, h]
    _ = _ := (Finset.card_map _).symm

end

end Frontier
end APSPResearch

end

-- ported by pkg/scripts/port.py

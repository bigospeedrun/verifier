import Submission.M131
import Submission.M137
import Submission.M145
import Submission.M146
import Submission.M148
import Submission.M4
import Submission.M6
import Submission.M91
import Submission.M92
import Submission.M93
import Submission.M94
import Submission.M95
import Submission.M97
import Submission.M98

set_option autoImplicit true
set_option maxHeartbeats 800000

/-! ### merged from `FrontierH2_Q3_OwnersSelK4Leaf` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S4 `utest`: the counting leaves `cz`, `cnt`, `bad`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate
  ThreeSumApsp

noncomputable section

/-- Cells `[a, a+n)` hold non-negative, live words. -/
structure NskArr (μ : ℕ → ℤ) (r0 : Set ℤ) (a n : ℕ) : Prop where
  nonneg : ∀ i < n, 0 ≤ μ (a+i)
  live : ∀ i < n, ((a+i : ℕ) : ℤ) ∈ r0

/-- The `i`-th cell as a natural number. -/
def nskAt (μ : ℕ → ℤ) (a i : ℕ) : ℕ := (μ (a+i)).toNat

/-! ### `cz(x, n)`: the number of zero cells -/

def h2q3nskCzBody : List Sm :=
  [.ld 14 (v 0 +' v 12), .set 15 (k 0), .cset (.eq (v 14) (k 0)) 15 (k 1), .set 13 (v 13 +' v 15)]
def h2q3nskCz : Stmt := nskCntProc 1 h2q3nskCzBody

def nskCzFlag (μ : ℕ → ℤ) (x i : ℕ) : ℕ := if nskAt μ x i = 0 then 1 else 0

section

variable {lim : Limits} {P : Program} {d B : ℕ} (E : SmEnv)

theorem nskCz_run {x n : ℕ} {μ : ℕ → ℤ} {r0 : Set ℤ} (i : ℕ) (s : SlSt)
    (hs : NskCntInv [x, n] μ r0 (nskCzFlag μ x) i s) :
    (smRun E h2q3nskCzBody s).ρ 12 = s.ρ 12 ∧
      (smRun E h2q3nskCzBody s).ρ 13 = s.ρ 13 + nskCzFlag μ x i ∧
      (∀ y < ([x, n] : List ℕ).length, (smRun E h2q3nskCzBody s).ρ y = s.ρ y) ∧
      (smRun E h2q3nskCzBody s).μ = s.μ ∧ (smRun E h2q3nskCzBody s).r = s.r := by
  obtain ⟨h1, h12, h13, hm, hr⟩ := hs
  have h0 : s.ρ 0 = x := h1 0 (by simp)
  have e0 : ∀ y, y < 2 → s.ρ y = [x, n].getD y 0 := fun y hy => h1 y (by simpa using hy)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [h2q3nskCzBody, smRun, Sm.step_set', Sm.step_ld', Sm.step_cset', slEv, Function.update_apply]
  · by_cases hz : (μ (x+i)).toNat = 0 <;>
      simp [h2q3nskCzBody, smRun, Sm.step_set', Sm.step_ld', Sm.step_cset', slEv, Cn.b,
        Function.update_apply, h0, h12, hm, nskCzFlag, nskAt, hz, h13]
  · intro y hy
    simp only [List.length_cons, List.length_nil] at hy
    have e1 : y ≠ 13 := by omega
    have e2 : y ≠ 14 := by omega
    have e3 : y ≠ 15 := by omega
    simp [h2q3nskCzBody, smRun, Sm.step_set', Sm.step_ld', Sm.step_cset', slEv, Cn.b,
      Function.update_apply, e1, e2, e3]
  · simp [h2q3nskCzBody, smRun, Sm.step_set', Sm.step_ld', Sm.step_cset']
  · simp [h2q3nskCzBody, smRun, Sm.step_set', Sm.step_ld', Sm.step_cset']

theorem nskCz_ok {x n : ℕ} {μ : ℕ → ℤ} {r0 : Set ℤ} (ha : NskArr μ r0 x n)
    (hsp : x+n ≤ lim.space) (hsB : lim.space ≤ B) (hnB : n+1 ≤ B) (i : ℕ) (hi : i < n) (s : SlSt)
    (hs : NskCntInv [x, n] μ r0 (nskCzFlag μ x) i s) : smOk E lim P d B h2q3nskCzBody s := by
  obtain ⟨h1, h12, h13, hm, hr⟩ := hs
  have h0 : s.ρ 0 = x := h1 0 (by simp)
  have hc := nskCnt_le (nskCzFlag μ x) (fun i => by unfold nskCzFlag; split_ifs <;> omega) i
  have lv := ha.live i hi
  have nn := ha.nonneg i hi
  simp only [h2q3nskCzBody, smOk, Sm.ok, Sm.step_set', Sm.step_ld', Sm.step_cset', slRok, slEv,
    Cn.ok, Cn.b, Function.update_apply, h0, h12, hm, hr, h13, and_true]
  norm_num
  push_cast at lv
  and_intros <;> first | omega | exact lv | exact nn | (intro _; omega) | skip
  all_goals (split_ifs <;> omega)

theorem nskCz_imeets (E : SmEnv) {p : ℕ} (hB : (B : ℤ) ≤ lim.word) (hp : P[p]? = some h2q3nskCz) {x n : ℕ}
    {μ : ℕ → ℤ} {r0 : Set ℤ} (ha : NskArr μ r0 x n) (hsp : x+n ≤ lim.space) (hsB : lim.space ≤ B)
    (hnB : n+1 ≤ B) (hnw : (n : ℤ) ≤ lim.word) :
    IMeets lim P p d [(x : ℤ),(n : ℤ)] μ r0 (60*n+30)
      fun ret μ' r' => ret = ((nskCnt (nskCzFlag μ x) n : ℕ) : ℤ) ∧ μ' = μ ∧ r0 ⊆ r' := by
  have := nskCnt_imeets (d := d) (B := B) (E := E) (p := p) (nreg := 1) (body := h2q3nskCzBody)
    (vals := [x, n]) (μ := μ) (r0 := r0) (ff := nskCzFlag μ x) (n := n) (cb := 46) hB hp
    (by simp) (by simp) (by simp) hnB hnw (by simp [h2q3nskCzBody, Sm.dest])
    (fun i s hs => nskCz_run E i s hs) (fun i hi s hs => nskCz_ok E ha hsp hsB hnB i hi s hs)
    (fun s => by simp [h2q3nskCzBody, smCost, Sm.cost, Expr.cost, Cn.cost])
  exact this.mono (by omega) (fun _ _ _ h => h)

end

/-! ### `cnt(sc, a1, a2, mode, d, n)`: sites of shell `d` with `a1 ≠ 0` (and `a2 = 0` if `mode ≠ 0`) -/

def h2q3nskCntBody : List Sm :=
  [.ld 14 (v 0 +' v 12), .ld 15 (v 1 +' v 12), .ld 16 (v 2 +' v 12),
   .set 17 (k 0), .cset (.eq (v 14) (v 4)) 17 (k 1), .cset (.eq (v 15) (k 0)) 17 (k 0),
   .cset (.eq (v 3) (k 0)) 16 (k 0), .cset (.lt (k 0) (v 16)) 17 (k 0), .set 13 (v 13 +' v 17)]
def h2q3nskCnt : Stmt := nskCntProc 5 h2q3nskCntBody

def nskCntFlag (μ : ℕ → ℤ) (sc a1 a2 mode d i : ℕ) : ℕ :=
  if nskAt μ sc i = d ∧ nskAt μ a1 i ≠ 0 ∧ (mode ≠ 0 → nskAt μ a2 i = 0) then 1 else 0

section

variable {lim : Limits} {P : Program} {d B : ℕ}

theorem nskCnt_run (E : SmEnv) {sc a1 a2 mode dd n : ℕ} {μ : ℕ → ℤ} {r0 : Set ℤ} (i : ℕ) (s : SlSt)
    (hs : NskCntInv [sc, a1, a2, mode, dd, n] μ r0 (nskCntFlag μ sc a1 a2 mode dd) i s) :
    (smRun E h2q3nskCntBody s).ρ 12 = s.ρ 12 ∧
      (smRun E h2q3nskCntBody s).ρ 13 = s.ρ 13 + nskCntFlag μ sc a1 a2 mode dd i ∧
      (∀ y < ([sc, a1, a2, mode, dd, n] : List ℕ).length, (smRun E h2q3nskCntBody s).ρ y = s.ρ y) ∧
      (smRun E h2q3nskCntBody s).μ = s.μ ∧ (smRun E h2q3nskCntBody s).r = s.r := by
  obtain ⟨h1, h12, h13, hm, hr⟩ := hs
  have e0 : s.ρ 0 = sc := h1 0 (by simp)
  have e1 : s.ρ 1 = a1 := h1 1 (by simp)
  have e2 : s.ρ 2 = a2 := h1 2 (by simp)
  have e3 : s.ρ 3 = mode := h1 3 (by simp)
  have e4 : s.ρ 4 = dd := h1 4 (by simp)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [h2q3nskCntBody, smRun, Sm.step_set', Sm.step_ld', Sm.step_cset', slEv, Function.update_apply]
  · simp only [h2q3nskCntBody, smRun, Sm.step_set', Sm.step_ld', Sm.step_cset', slEv, Cn.b,
      Function.update_apply, e0, e1, e2, e3, e4, h12, hm, nskCntFlag, nskAt, h13]
    simp
    split_ifs <;> simp_all <;> omega
  · intro y hy
    simp only [List.length_cons, List.length_nil] at hy
    have f1 : y ≠ 13 := by omega
    have f2 : y ≠ 14 := by omega
    have f3 : y ≠ 15 := by omega
    have f4 : y ≠ 16 := by omega
    have f5 : y ≠ 17 := by omega
    simp [h2q3nskCntBody, smRun, Sm.step_set', Sm.step_ld', Sm.step_cset', slEv, Cn.b,
      Function.update_apply, f1, f2, f3, f4, f5]
  · simp [h2q3nskCntBody, smRun, Sm.step_set', Sm.step_ld', Sm.step_cset']
  · simp [h2q3nskCntBody, smRun, Sm.step_set', Sm.step_ld', Sm.step_cset']

theorem nskCnt_flag_le (μ : ℕ → ℤ) (sc a1 a2 mode dd i : ℕ) :
    nskCntFlag μ sc a1 a2 mode dd i ≤ 1 := by unfold nskCntFlag; split_ifs <;> omega

theorem nskCntLeaf_ok (E : SmEnv) {sc a1 a2 mode dd n : ℕ} {μ : ℕ → ℤ} {r0 : Set ℤ}
    (hs1 : NskArr μ r0 sc n) (hs2 : NskArr μ r0 a1 n) (hs3 : NskArr μ r0 a2 n)
    (hsp1 : sc+n ≤ lim.space) (hsp2 : a1+n ≤ lim.space) (hsp3 : a2+n ≤ lim.space)
    (hsB : lim.space ≤ B) (hnB : n+1 ≤ B) (hdd : dd ≤ B) (i : ℕ) (hi : i < n) (s : SlSt)
    (hS : NskCntInv [sc, a1, a2, mode, dd, n] μ r0 (nskCntFlag μ sc a1 a2 mode dd) i s) :
    smOk E lim P d B h2q3nskCntBody s := by
  obtain ⟨h1, h12, h13, hm, hr⟩ := hS
  have e0 : s.ρ 0 = sc := h1 0 (by simp)
  have e1 : s.ρ 1 = a1 := h1 1 (by simp)
  have e2 : s.ρ 2 = a2 := h1 2 (by simp)
  have e3 : s.ρ 3 = mode := h1 3 (by simp)
  have e4 : s.ρ 4 = dd := h1 4 (by simp)
  have hc := nskCnt_le _ (nskCnt_flag_le μ sc a1 a2 mode dd) i
  have l1 := hs1.live i hi
  have l2 := hs2.live i hi
  have l3 := hs3.live i hi
  have n1 := hs1.nonneg i hi
  have n2 := hs2.nonneg i hi
  have n3 := hs3.nonneg i hi
  simp only [h2q3nskCntBody, smOk, Sm.ok, Sm.step_set', Sm.step_ld', Sm.step_cset', slRok, slEv,
    Cn.ok, Cn.b, Function.update_apply, e0, e1, e2, e3, e4, h12, hm, hr, h13, and_true]
  norm_num
  push_cast at l1 l2 l3
  and_intros <;> first | omega | exact l1 | exact l2 | exact l3 | exact n1 | exact n2 | exact n3 | (intro _; omega) | skip
  all_goals (split_ifs <;> omega)

theorem nskCntLeaf_imeets (E : SmEnv) {p : ℕ} (hB : (B : ℤ) ≤ lim.word)
    (hp : P[p]? = some h2q3nskCnt) {sc a1 a2 mode dd n : ℕ} {μ : ℕ → ℤ} {r0 : Set ℤ}
    (hs1 : NskArr μ r0 sc n) (hs2 : NskArr μ r0 a1 n) (hs3 : NskArr μ r0 a2 n)
    (hsp1 : sc+n ≤ lim.space) (hsp2 : a1+n ≤ lim.space) (hsp3 : a2+n ≤ lim.space)
    (hsB : lim.space ≤ B) (hnB : n+1 ≤ B) (hdd : dd ≤ B) (hnw : (n : ℤ) ≤ lim.word) :
    IMeets lim P p d [(sc : ℤ),(a1 : ℤ),(a2 : ℤ),(mode : ℤ),(dd : ℤ),(n : ℤ)] μ r0 (80*n+30)
      fun ret μ' r' => ret = ((nskCnt (nskCntFlag μ sc a1 a2 mode dd) n : ℕ) : ℤ) ∧ μ' = μ ∧
        r0 ⊆ r' := by
  have := nskCnt_imeets (d := d) (B := B) (E := E) (p := p) (nreg := 5) (body := h2q3nskCntBody)
    (vals := [sc, a1, a2, mode, dd, n]) (μ := μ) (r0 := r0) (ff := nskCntFlag μ sc a1 a2 mode dd)
    (n := n) (cb := 66) hB hp (by simp) (by simp) (by simp) hnB hnw
    (by simp [h2q3nskCntBody, Sm.dest])
    (fun i s hs => nskCnt_run E i s hs)
    (fun i hi s hs => nskCntLeaf_ok E hs1 hs2 hs3 hsp1 hsp2 hsp3 hsB hnB hdd i hi s hs)
    (fun s => by simp [h2q3nskCntBody, smCost, Sm.cost, Expr.cost, Cn.cost])
  exact this.mono (by omega) (fun _ _ _ h => h)

end

/-! ### `bad(sc, x, y, j, n)`: the sites violating the key / owner compatibility -/

def h2q3nskBadBody : List Sm :=
  [.ld 14 (v 0 +' v 12), .ld 15 (v 1 +' v 12), .ld 16 (v 2 +' v 12),
   .set 17 (k 0), .cset (.lt (v 14) (v 3)) 17 (k 1),
   .set 18 (k 0), .cset (.lt (k 0) (v 16)) 18 (v 17),
   .set 19 (k 0), .cset (.lt (v 16) (v 15)) 19 (k 1), .cset (.lt (v 15) (v 16)) 19 (k 1),
   .cset (.eq (v 15) (k 0)) 19 (k 0), .cset (.lt (k 0) (v 19)) 18 (k 1),
   .set 13 (v 13 +' v 18)]
def h2q3nskBad : Stmt := nskCntProc 4 h2q3nskBadBody

/-- Site violation: erased (shell `< j`) with `y ≠ 0`, or `x ≠ 0` with `y ≠ x`. -/
def nskBadP (j s x y : ℕ) : Prop := (s < j ∧ 0 < y) ∨ (0 < x ∧ y ≠ x)

instance (j s x y : ℕ) : Decidable (nskBadP j s x y) := by unfold nskBadP; infer_instance

def nskBadFlag (μ : ℕ → ℤ) (sc x y j i : ℕ) : ℕ :=
  if nskBadP j (nskAt μ sc i) (nskAt μ x i) (nskAt μ y i) then 1 else 0

section

variable {lim : Limits} {P : Program} {d B : ℕ}

theorem nskBad_run (E : SmEnv) {sc x y j n : ℕ} {μ : ℕ → ℤ} {r0 : Set ℤ} (i : ℕ) (s : SlSt)
    (hs : NskCntInv [sc, x, y, j, n] μ r0 (nskBadFlag μ sc x y j) i s) :
    (smRun E h2q3nskBadBody s).ρ 12 = s.ρ 12 ∧
      (smRun E h2q3nskBadBody s).ρ 13 = s.ρ 13 + nskBadFlag μ sc x y j i ∧
      (∀ z < ([sc, x, y, j, n] : List ℕ).length, (smRun E h2q3nskBadBody s).ρ z = s.ρ z) ∧
      (smRun E h2q3nskBadBody s).μ = s.μ ∧ (smRun E h2q3nskBadBody s).r = s.r := by
  obtain ⟨h1, h12, h13, hm, hr⟩ := hs
  have e0 : s.ρ 0 = sc := h1 0 (by simp)
  have e1 : s.ρ 1 = x := h1 1 (by simp)
  have e2 : s.ρ 2 = y := h1 2 (by simp)
  have e3 : s.ρ 3 = j := h1 3 (by simp)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [h2q3nskBadBody, smRun, Sm.step_set', Sm.step_ld', Sm.step_cset', slEv, Function.update_apply]
  · simp only [h2q3nskBadBody, smRun, Sm.step_set', Sm.step_ld', Sm.step_cset', slEv, Cn.b,
      Function.update_apply, e0, e1, e2, e3, h12, hm, nskBadFlag, nskAt, nskBadP, h13]
    simp
    split_ifs <;> simp_all <;> omega
  · intro z hz
    simp only [List.length_cons, List.length_nil] at hz
    have f1 : z ≠ 13 := by omega
    have f2 : z ≠ 14 := by omega
    have f3 : z ≠ 15 := by omega
    have f4 : z ≠ 16 := by omega
    have f5 : z ≠ 17 := by omega
    have f6 : z ≠ 18 := by omega
    have f7 : z ≠ 19 := by omega
    simp [h2q3nskBadBody, smRun, Sm.step_set', Sm.step_ld', Sm.step_cset', slEv, Cn.b,
      Function.update_apply, f1, f2, f3, f4, f5, f6, f7]
  · simp [h2q3nskBadBody, smRun, Sm.step_set', Sm.step_ld', Sm.step_cset']
  · simp [h2q3nskBadBody, smRun, Sm.step_set', Sm.step_ld', Sm.step_cset']

theorem nskBad_flag_le (μ : ℕ → ℤ) (sc x y j i : ℕ) : nskBadFlag μ sc x y j i ≤ 1 := by
  unfold nskBadFlag; split_ifs <;> omega

theorem nskBad_ok (E : SmEnv) {sc x y j n : ℕ} {μ : ℕ → ℤ} {r0 : Set ℤ}
    (hs1 : NskArr μ r0 sc n) (hs2 : NskArr μ r0 x n) (hs3 : NskArr μ r0 y n)
    (hsp1 : sc+n ≤ lim.space) (hsp2 : x+n ≤ lim.space) (hsp3 : y+n ≤ lim.space)
    (hsB : lim.space ≤ B) (hnB : n+1 ≤ B) (i : ℕ) (hi : i < n) (s : SlSt)
    (hS : NskCntInv [sc, x, y, j, n] μ r0 (nskBadFlag μ sc x y j) i s) :
    smOk E lim P d B h2q3nskBadBody s := by
  obtain ⟨h1, h12, h13, hm, hr⟩ := hS
  have e0 : s.ρ 0 = sc := h1 0 (by simp)
  have e1 : s.ρ 1 = x := h1 1 (by simp)
  have e2 : s.ρ 2 = y := h1 2 (by simp)
  have e3 : s.ρ 3 = j := h1 3 (by simp)
  have hc := nskCnt_le _ (nskBad_flag_le μ sc x y j) i
  have l1 := hs1.live i hi
  have l2 := hs2.live i hi
  have l3 := hs3.live i hi
  have n1 := hs1.nonneg i hi
  have n2 := hs2.nonneg i hi
  have n3 := hs3.nonneg i hi
  simp only [h2q3nskBadBody, smOk, Sm.ok, Sm.step_set', Sm.step_ld', Sm.step_cset', slRok, slEv,
    Cn.ok, Cn.b, Function.update_apply, e0, e1, e2, e3, h12, hm, hr, h13, and_true]
  norm_num
  push_cast at l1 l2 l3
  and_intros <;> first | omega | exact l1 | exact l2 | exact l3 | exact n1 | exact n2 | exact n3 | (intro _; omega) | skip
  all_goals (split_ifs <;> omega)

theorem nskBadLeaf_imeets (E : SmEnv) {p : ℕ} (hB : (B : ℤ) ≤ lim.word)
    (hp : P[p]? = some h2q3nskBad) {sc x y j n : ℕ} {μ : ℕ → ℤ} {r0 : Set ℤ}
    (hs1 : NskArr μ r0 sc n) (hs2 : NskArr μ r0 x n) (hs3 : NskArr μ r0 y n)
    (hsp1 : sc+n ≤ lim.space) (hsp2 : x+n ≤ lim.space) (hsp3 : y+n ≤ lim.space)
    (hsB : lim.space ≤ B) (hnB : n+1 ≤ B) (hnw : (n : ℤ) ≤ lim.word) :
    IMeets lim P p d [(sc : ℤ),(x : ℤ),(y : ℤ),(j : ℤ),(n : ℤ)] μ r0 (100*n+30)
      fun ret μ' r' => ret = ((nskCnt (nskBadFlag μ sc x y j) n : ℕ) : ℤ) ∧ μ' = μ ∧
        r0 ⊆ r' := by
  have := nskCnt_imeets (d := d) (B := B) (E := E) (p := p) (nreg := 4) (body := h2q3nskBadBody)
    (vals := [sc, x, y, j, n]) (μ := μ) (r0 := r0) (ff := nskBadFlag μ sc x y j)
    (n := n) (cb := 86) hB hp (by simp) (by simp) (by simp) hnB hnw
    (by simp [h2q3nskBadBody, Sm.dest])
    (fun i s hs => nskBad_run E i s hs)
    (fun i hi s hs => nskBad_ok E hs1 hs2 hs3 hsp1 hsp2 hsp3 hsB hnB i hi s hs)
    (fun s => by simp [h2q3nskBadBody, smCost, Sm.cost, Expr.cost, Cn.cost])
  exact this.mono (by omega) (fun _ _ _ h => h)

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersSelK4Chk` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S4 `utest`: the shell-count check `chk`

`chk(sc, a1, a2, mode, tgt, j, L1, n)` counts the shells `d < L1`, `d ≥ j`, whose site count
(`cnt`) differs from the target cell `mem[tgt+d]`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate
  ThreeSumApsp

noncomputable section

def h2q3nskChkBody (pc : ℕ) : List Sm :=
  [.call pc [v 0, v 1, v 2, v 3, v 12, v 7] 14, .ld 15 (v 4 +' v 12),
   .set 16 (k 0), .cset (.lt (v 14) (v 15)) 16 (k 1), .cset (.lt (v 15) (v 14)) 16 (k 1),
   .cset (.lt (v 12) (v 5)) 16 (k 0), .set 13 (v 13 +' v 16)]
def h2q3nskChk (pc : ℕ) : Stmt := nskAccProc 6 (h2q3nskChkBody pc)

/-- The oracle of the `cnt` call (the clock is fixed by `n`). -/
def nskECnt (pc n : ℕ) : SmEnv where
  O := fun p args μ => if p = pc then
    nskCnt (nskCntFlag μ (args.getD 0 0) (args.getD 1 0) (args.getD 2 0) (args.getD 3 0)
      (args.getD 4 0)) (args.getD 5 0) else 0
  Mf := fun _ _ μ => μ
  Rf := fun _ _ r => r
  Tc := fun _ _ => 80*n+30

/-- The shell count. -/
def nskShellCnt (μ : ℕ → ℤ) (sc a1 a2 mode n d : ℕ) : ℕ :=
  nskCnt (nskCntFlag μ sc a1 a2 mode d) n

def nskChkG (μ : ℕ → ℤ) (sc a1 a2 mode tgt j n : ℕ) (d acc : ℕ) : ℕ :=
  acc + (if j ≤ d ∧ nskShellCnt μ sc a1 a2 mode n d ≠ nskAt μ tgt d then 1 else 0)

section

variable {lim : Limits} {P : Program} {d B : ℕ}

theorem nskChk_run (pc : ℕ) {sc a1 a2 mode tgt j L1 n : ℕ} {μ : ℕ → ℤ} {r0 : Set ℤ} (i : ℕ) (s : SlSt) (hnn : 0 ≤ μ (tgt+i))
    (hs : NskAccInv [sc, a1, a2, mode, tgt, j, L1, n] μ r0 (nskChkG μ sc a1 a2 mode tgt j n) i s) :
    (smRun (nskECnt pc n) (h2q3nskChkBody pc) s).ρ 12 = s.ρ 12 ∧
      (smRun (nskECnt pc n) (h2q3nskChkBody pc) s).ρ 13 =
        nskChkG μ sc a1 a2 mode tgt j n i (s.ρ 13) ∧
      (∀ y < ([sc, a1, a2, mode, tgt, j, L1, n] : List ℕ).length,
        (smRun (nskECnt pc n) (h2q3nskChkBody pc) s).ρ y = s.ρ y) ∧
      (smRun (nskECnt pc n) (h2q3nskChkBody pc) s).μ = s.μ ∧
      (smRun (nskECnt pc n) (h2q3nskChkBody pc) s).r = s.r := by
  obtain ⟨h1, h12, h13, hm, hr⟩ := hs
  have e0 : s.ρ 0 = sc := h1 0 (by simp)
  have e1 : s.ρ 1 = a1 := h1 1 (by simp)
  have e2 : s.ρ 2 = a2 := h1 2 (by simp)
  have e3 : s.ρ 3 = mode := h1 3 (by simp)
  have e4 : s.ρ 4 = tgt := h1 4 (by simp)
  have e5 : s.ρ 5 = j := h1 5 (by simp)
  have e7 : s.ρ 7 = n := h1 7 (by simp)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [h2q3nskChkBody, smRun, Sm.step_set', Sm.step_ld', Sm.step_cset', Sm.step_call',
      slEv, Function.update_apply]
  · simp only [h2q3nskChkBody, smRun, Sm.step_set', Sm.step_ld', Sm.step_cset', Sm.step_call',
      nskECnt, slEv, Cn.b, List.map, Function.update_apply, e0, e1, e2, e3, e4, e5, e7, h12, hm,
      nskChkG, nskShellCnt, nskAt, h13, List.getD_cons_zero, List.getD_cons_succ]
    simp
    by_cases hij : i < j
    · have : ¬ (j ≤ i) := by omega
      simp [hij, this]
    · have : j ≤ i := by omega
      simp only [hij, this, if_false, true_and]
      split_ifs <;> omega
  · intro y hy
    simp only [List.length_cons, List.length_nil] at hy
    have f1 : y ≠ 13 := by omega
    have f2 : y ≠ 14 := by omega
    have f3 : y ≠ 15 := by omega
    have f4 : y ≠ 16 := by omega
    simp [h2q3nskChkBody, smRun, Sm.step_set', Sm.step_ld', Sm.step_cset', Sm.step_call', nskECnt,
      slEv, Cn.b, Function.update_apply, f1, f2, f3, f4]
  · simp [h2q3nskChkBody, smRun, Sm.step_set', Sm.step_ld', Sm.step_cset', Sm.step_call', nskECnt]
  · simp [h2q3nskChkBody, smRun, Sm.step_set', Sm.step_ld', Sm.step_cset', Sm.step_call', nskECnt]

theorem NskArr.mono {μ : ℕ → ℤ} {r0 r1 : Set ℤ} {a n : ℕ} (h : NskArr μ r0 a n) (hr : r0 ⊆ r1) :
    NskArr μ r1 a n := ⟨h.nonneg, fun i hi => hr (h.live i hi)⟩

theorem nskChk_flag_le (μ : ℕ → ℤ) (sc a1 a2 mode tgt j n i : ℕ) :
    nskChkG μ sc a1 a2 mode tgt j n i 0 ≤ 1 := by
  unfold nskChkG; split_ifs <;> omega

theorem nskChk_acc_le (μ : ℕ → ℤ) (sc a1 a2 mode tgt j n : ℕ) :
    ∀ i, nskAcc (nskChkG μ sc a1 a2 mode tgt j n) i ≤ i
  | 0 => le_rfl
  | i+1 => by
      have := nskChk_acc_le μ sc a1 a2 mode tgt j n i
      simp only [nskAcc, nskChkG]; split_ifs <;> omega

theorem nskChk_ok (pc : ℕ) (hpc : P[pc]? = some h2q3nskCnt) (hB : (B : ℤ) ≤ lim.word)
    (hd : d < lim.depth) {sc a1 a2 mode tgt j L1 n : ℕ} {μ : ℕ → ℤ} {r0 : Set ℤ}
    (hs1 : NskArr μ r0 sc n) (hs2 : NskArr μ r0 a1 n) (hs3 : NskArr μ r0 a2 n)
    (ht : NskArr μ r0 tgt L1) (hsp1 : sc+n ≤ lim.space) (hsp2 : a1+n ≤ lim.space)
    (hsp3 : a2+n ≤ lim.space) (hspt : tgt+L1 ≤ lim.space) (hsB : lim.space ≤ B)
    (hnB : n+1 ≤ B) (hLB : L1+1 ≤ B) (i : ℕ) (hi : i < L1) (s : SlSt)
    (hS : NskAccInv [sc, a1, a2, mode, tgt, j, L1, n] μ r0 (nskChkG μ sc a1 a2 mode tgt j n) i s) :
    smOk (nskECnt pc n) lim P d B (h2q3nskChkBody pc) s := by
  obtain ⟨h1, h12, h13, hm, hr⟩ := hS
  have e0 : s.ρ 0 = sc := h1 0 (by simp)
  have e1 : s.ρ 1 = a1 := h1 1 (by simp)
  have e2 : s.ρ 2 = a2 := h1 2 (by simp)
  have e3 : s.ρ 3 = mode := h1 3 (by simp)
  have e4 : s.ρ 4 = tgt := h1 4 (by simp)
  have e5 : s.ρ 5 = j := h1 5 (by simp)
  have e7 : s.ρ 7 = n := h1 7 (by simp)
  have hc := nskChk_acc_le μ sc a1 a2 mode tgt j n i
  have lt := ht.live i hi
  have nt := ht.nonneg i hi
  have hw := hB
  simp only [h2q3nskChkBody, smOk, Sm.ok, Sm.step_set', Sm.step_ld', Sm.step_cset', Sm.step_call',
    nskECnt, slRok, slEv, Cn.ok, Cn.b, List.map, Function.update_apply, e0, e1, e2, e3, e4, e5, e7,
    h12, hm, hr, h13, and_true, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.getD_cons_zero, List.getD_cons_succ]
  norm_num
  refine ⟨⟨hd, fun r1 hr1 => ?_⟩, ⟨by omega, by omega, by exact_mod_cast lt, nt⟩, fun _ => by omega,
    fun _ => by omega, ?_⟩
  · exact (nskCntLeaf_imeets (d := d+1) (B := B) (nskECnt pc n) hB hpc (hs1.mono hr1) (hs2.mono hr1) (hs3.mono hr1)
      hsp1 hsp2 hsp3 hsB hnB (by omega) (by omega)).mono le_rfl (fun _ _ _ h => ⟨h.1, h.2.1, hr1.trans h.2.2⟩)
  · split_ifs <;> omega

theorem nskChk_imeets (pc : ℕ) {p : ℕ} (hpc : P[pc]? = some h2q3nskCnt)
    (hp : P[p]? = some (h2q3nskChk pc)) (hB : (B : ℤ) ≤ lim.word)
    (hd : d < lim.depth) {sc a1 a2 mode tgt j L1 n : ℕ} {μ : ℕ → ℤ} {r0 : Set ℤ}
    (hs1 : NskArr μ r0 sc n) (hs2 : NskArr μ r0 a1 n) (hs3 : NskArr μ r0 a2 n)
    (ht : NskArr μ r0 tgt L1) (hsp1 : sc+n ≤ lim.space) (hsp2 : a1+n ≤ lim.space)
    (hsp3 : a2+n ≤ lim.space) (hspt : tgt+L1 ≤ lim.space) (hsB : lim.space ≤ B)
    (hnB : n+1 ≤ B) (hLB : L1+1 ≤ B) :
    IMeets lim P p d [(sc : ℤ),(a1 : ℤ),(a2 : ℤ),(mode : ℤ),(tgt : ℤ),(j : ℤ),(L1 : ℤ),(n : ℤ)] μ r0
      ((80*n+104)*L1+30)
      fun ret μ' r' => ret = ((nskAcc (nskChkG μ sc a1 a2 mode tgt j n) L1 : ℕ) : ℤ) ∧ μ' = μ ∧
        r0 ⊆ r' := by
  have := nskAcc_imeets (d := d) (B := B) (E := nskECnt pc n) (p := p) (nreg := 6)
    (body := h2q3nskChkBody pc) (vals := [sc, a1, a2, mode, tgt, j, L1, n]) (μ := μ) (r0 := r0)
    (g := nskChkG μ sc a1 a2 mode tgt j n) (n := L1) (cb := 80*n+90) hB hp (by simp) (by simp)
    (by simp) hLB (by omega) (by simp [h2q3nskChkBody, Sm.dest])
    (fun i hi s hs => nskChk_run pc i s (ht.nonneg i hi) hs)
    (fun i hi s hs => nskChk_ok pc hpc hB hd hs1 hs2 hs3 ht hsp1 hsp2 hsp3 hspt hsB hnB hLB i hi s hs)
    (fun s => by simp [h2q3nskChkBody, smCost, Sm.cost, Expr.cost, Cn.cost, nskECnt]; omega)
  exact this.mono (le_of_eq (by ring)) (fun _ _ _ h => h)

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersSelK4Main` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S4 `utest`: the main body and its call environment

Library (offsets from the entry `b`): `0` main, `1` pow, `2` ldc, `3` cp, `4` dec, `5` cnt,
`6` chk, `7` bad, `8` cz, `9` k2.

Registers of main: `0 u, 1 qa, 2 sl, 3 len, 4 ω, 5 kp, 6 ws`; `7 n, 8 h, 9 L+1, 10 j`;
`11 ptab, 12 sc, 13 kl, 14 od`; `15 kcode, 16 k2code`; checks `17 bad, 18 cz, 19 k2, 20 chk`;
`21` result; sample loop `22 t, 23 code, 24 bad, 25 chk, 26 el, 27 act, 28 eq, 29 found, 30 hit`;
`31` scratch for call results.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate
  ThreeSumApsp

noncomputable section

def h2q3nskMainPre (b : ℕ) : List Sm :=
  [.ld 7 (v 0), .ld 8 (v 0 +' k 1), .ld 9 (v 0 +' k 2), .set 9 (v 9 +' k 1), .ld 10 (v 0 +' k 3),
   .set 11 (v 6), .set 12 ((v 6 +' v 7) +' k 1), .set 13 ((v 12 +' v 7) +' k 1),
   .set 14 ((v 13 +' v 7) +' k 1),
   .call (b+1) [v 11, v 7] 31, .call (b+3) [v 1 +' v 7, v 12, v 7, v 9] 31,
   .ld 15 (v 5), .ld 16 (v 5 +' k 1),
   .call (b+4) [v 15, v 7, v 13, k 0, v 11] 31,
   .call (b+7) [v 12, v 1, v 13, v 10, v 7] 17, .call (b+8) [v 1, v 7] 18,
   .call (b+9) [v 0, v 10, v 7] 19,
   .call (b+6) [v 12, v 13, v 13, k 0, v 0 +' k 11, v 10, v 9, v 7] 20,
   .set 29 (k 0), .set 30 (k 0)]

def h2q3nskMainBody (b : ℕ) : List Sm :=
  [.ld 23 (v 2 +' v 22), .call (b+4) [v 23, v 7, v 14, k 0, v 11] 31,
   .call (b+7) [v 12, v 13, v 14, v 10, v 7] 24,
   .call (b+6) [v 12, v 14, v 13, k 1, (v 0 +' k 11) +' v 9, v 10, v 9, v 7] 25,
   .set 26 (k 0), .cset (.eq (v 24) (k 0)) 26 (k 1), .cset (.lt (k 0) (v 25)) 26 (k 0),
   .set 27 (v 26), .cset (.lt (k 0) (v 29)) 27 (k 0), .set 29 (v 29 +' v 27),
   .set 28 (k 0), .cset (.eq (v 23) (v 4)) 28 (k 1), .set 30 (v 30 +' (v 27 *' v 28))]

def h2q3nskMainPost : List Sm :=
  [.set 21 (k 1), .cset (.lt (k 0) (v 17)) 21 (k 0), .cset (.lt (v 18) (v 8)) 21 (k 0),
   .cset (.lt (v 8) (v 18)) 21 (k 0), .cset (.lt (v 19) (v 16)) 21 (k 0),
   .cset (.lt (v 16) (v 19)) 21 (k 0), .cset (.lt (k 0) (v 20)) 21 (k 0),
   .cset (.lt (v 30) (k 1)) 21 (k 0), .cset (.lt (k 1) (v 30)) 21 (k 0), .set 0 (v 21)]

def h2q3nskMain (b : ℕ) : Stmt :=
  smStmt (h2q3nskMainPre b) ;; (Stmt.for 22 (v 3) (smStmt (h2q3nskMainBody b)) ;;
    smStmt h2q3nskMainPost)

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersSelK4Env` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S4 `utest`: the call environment of `main`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate
  ThreeSumApsp

noncomputable section

def nskEMain (b : ℕ) : SmEnv where
  O := fun p args μ =>
    if p = b+1 then args.getD 0 0
    else if p = b+3 then args.getD 0 0
    else if p = b+4 then 0
    else if p = b+7 then nskCnt (nskBadFlag μ (args.getD 0 0) (args.getD 1 0) (args.getD 2 0)
      (args.getD 3 0)) (args.getD 4 0)
    else if p = b+8 then nskCnt (nskCzFlag μ (args.getD 0 0)) (args.getD 1 0)
    else if p = b+9 then nskK2Val μ (args.getD 0 0) (args.getD 1 0) (args.getD 2 0)
    else if p = b+6 then nskAcc (nskChkG μ (args.getD 0 0) (args.getD 1 0) (args.getD 2 0)
      (args.getD 3 0) (args.getD 4 0) (args.getD 5 0) (args.getD 7 0)) (args.getD 6 0)
    else 0
  Mf := fun p args μ =>
    if p = b+1 then m3powMem μ (args.getD 0 0) (args.getD 1 0)
    else if p = b+3 then nskCpMem μ (args.getD 0 0) (args.getD 1 0) (args.getD 3 0) (args.getD 2 0)
    else if p = b+4 then nskDecMem μ (args.getD 0 0) (args.getD 2 0) (args.getD 1 0) (args.getD 1 0)
    else μ
  Rf := fun p args r =>
    if p = b+1 then r ∪ m3cells (args.getD 0 0) (args.getD 1 0 + 1)
    else if p = b+3 then r ∪ m3cells (args.getD 1 0) (args.getD 2 0)
    else if p = b+4 then r ∪ m3cells (args.getD 2 0) (args.getD 1 0)
    else r
  Tc := fun p args =>
    if p = b+1 then 22*(args.getD 1 0)+9
    else if p = b+3 then 70*(args.getD 2 0)+10
    else if p = b+4 then 150*(args.getD 1 0)+60
    else if p = b+7 then 100*(args.getD 4 0)+30
    else if p = b+8 then 60*(args.getD 1 0)+30
    else if p = b+9 then 80*(args.getD 1 0)+30
    else if p = b+6 then (80*(args.getD 7 0)+104)*(args.getD 6 0)+30
    else 0

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersSelK4Pure` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S4 `utest`: the pure values computed by `main`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate
  ThreeSumApsp

noncomputable section

/-- The natural parameters of `main`: arguments and context words. -/
structure NskP where
  u : ℕ
  qa : ℕ
  sl : ℕ
  len : ℕ
  ωc : ℕ
  kp : ℕ
  ws : ℕ
  n : ℕ
  h : ℕ
  L1 : ℕ
  j : ℕ

namespace NskP

variable (a : NskP)

def sc : ℕ := a.ws+a.n+1
def kl : ℕ := a.ws+a.n+1+a.n+1
def od : ℕ := a.ws+a.n+1+a.n+1+a.n+1

theorem sc_eq : a.sc = a.ws+a.n+1 := rfl
theorem kl_eq : a.kl = a.ws+2*a.n+2 := by simp only [kl]; omega
theorem od_eq : a.od = a.ws+3*a.n+3 := by simp only [od]; omega

/-- The memory after the table and the copy. -/
def mem2 (μ : ℕ → ℤ) : ℕ → ℤ := nskCpMem (m3powMem μ a.ws a.n) (a.qa+a.n) a.sc a.L1 a.n

/-- The memory after the three writes of the preamble. -/
def mem3 (μ : ℕ → ℤ) : ℕ → ℤ := nskDecMem (a.mem2 μ) (μ a.kp).toNat a.kl a.n a.n

def cz (μ : ℕ → ℤ) : ℕ := nskCnt (nskCzFlag (a.mem3 μ) a.qa) a.n
def bad1 (μ : ℕ → ℤ) : ℕ := nskCnt (nskBadFlag (a.mem3 μ) a.sc a.qa a.kl a.j) a.n
def k2v (μ : ℕ → ℤ) : ℕ := nskK2Val (a.mem3 μ) a.u a.j a.n
def chk1 (μ : ℕ → ℤ) : ℕ := nskAcc (nskChkG (a.mem3 μ) a.sc a.kl a.kl 0 (a.u+11) a.j a.n) a.L1

/-- Eligibility of the sample word with code `c` (after decoding it into `od`). -/
def el (μ : ℕ → ℤ) (c : ℕ) : Prop :=
  nskCnt (nskBadFlag (nskDecMem (a.mem3 μ) c a.od a.n a.n) a.sc a.kl a.od a.j) a.n = 0 ∧
  nskAcc (nskChkG (nskDecMem (a.mem3 μ) c a.od a.n a.n) a.sc a.od a.kl 1 (a.u+11+a.L1) a.j a.n)
    a.L1 = 0

open Classical in
/-- The loop state `(found, hit)` after `t` samples. -/
def loop (μ : ℕ → ℤ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | t+1 =>
    let c := (a.mem3 μ (a.sl+t)).toNat
    let act := if a.el μ c ∧ (loop μ t).1 = 0 then 1 else 0
    ((loop μ t).1+act, (loop μ t).2+act*(if c = a.ωc then 1 else 0))

open Classical in
def res (μ : ℕ → ℤ) : ℕ :=
  if a.bad1 μ = 0 ∧ a.cz μ = a.h ∧ a.k2v μ = (a.mem3 μ (a.kp+1)).toNat ∧ a.chk1 μ = 0 ∧
    (a.loop μ a.len).2 = 1 then 1 else 0

end NskP

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersSelK4Mem` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S4 `utest`: the machine hypotheses and the memory after the preamble
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate
  ThreeSumApsp

noncomputable section

/-- The machine-level hypotheses of `main`. -/
structure NskMC (lim : Limits) (B : ℕ) (a : NskP) (μ : ℕ → ℤ) (r0 : Set ℤ) : Prop where
  hS : Std lim
  hB : (B : ℤ) ≤ lim.word
  hsB : lim.space ≤ B
  hw5 : 5^(a.n+1) ≤ B
  hk2 : (a.n+1)^a.j ≤ B
  hLB : a.L1+1 ≤ B
  c_n : μ a.u = (a.n : ℤ)
  c_h : μ (a.u+1) = (a.h : ℤ)
  c_L : μ (a.u+2) + 1 = (a.L1 : ℤ)
  c_Lnn : 0 ≤ μ (a.u+2)
  c_j : μ (a.u+3) = (a.j : ℤ)
  c_live : ∀ i < 4, ((a.u+i : ℕ) : ℤ) ∈ r0
  rho : NskArr μ r0 (a.u+11) a.L1
  wA : NskArr μ r0 (a.u+11+a.L1) a.L1
  rho_le : ∀ d < a.j, nskRho μ a.u d ≤ a.n
  q : NskArr μ r0 a.qa a.n
  shl : ∀ i < a.n, ((a.qa+a.n+i : ℕ) : ℤ) ∈ r0
  smp : NskArr μ r0 a.sl a.len
  smp_lt : ∀ t < a.len, (μ (a.sl+t)).toNat < 5^a.n
  kpa : NskArr μ r0 a.kp 2
  kc_lt : (μ a.kp).toNat < 5^a.n
  jL : a.j < a.L1
  d1 : a.u+11+2*a.L1 ≤ a.ws
  d2 : a.qa+2*a.n ≤ a.ws
  d3 : a.sl+a.len ≤ a.ws
  d4 : a.kp+2 ≤ a.ws
  sp : a.ws+4*a.n+3 ≤ lim.space
  nB : a.n+1 ≤ B

namespace NskP

variable (a : NskP) (μ : ℕ → ℤ)

theorem mem3_dec (z : ℕ) (h : a.kl ≤ z ∧ z < a.kl+a.n) :
    a.mem3 μ z = ((((μ a.kp).toNat / 5^(z-a.kl)) % 5 : ℕ) : ℤ) := by
  have h1 : a.kl+a.n-a.n ≤ z ∧ z < a.kl+a.n := ⟨by omega, h.2⟩
  simp only [mem3, nskDecMem, if_pos h1]

theorem mem3_ndec (z : ℕ) (h : ¬ (a.kl ≤ z ∧ z < a.kl+a.n)) :
    a.mem3 μ z = a.mem2 μ z := by
  have h1 : ¬ (a.kl+a.n-a.n ≤ z ∧ z < a.kl+a.n) := by omega
  simp only [mem3, nskDecMem, if_neg h1]

theorem mem3_lo (z : ℕ) (hz : z < a.ws) : a.mem3 μ z = μ z := by
  have h1 : ¬ (a.kl ≤ z ∧ z < a.kl+a.n) := by simp only [kl]; omega
  have h2 : ¬ (a.sc ≤ z ∧ z < a.sc+a.n) := by simp only [sc]; omega
  have h3 : ¬ (a.ws ≤ z ∧ z ≤ a.ws+a.n) := by omega
  rw [mem3_ndec a μ z h1]
  simp only [mem2, nskCpMem, m3powMem, if_neg h2, if_neg h3]

theorem mem3_pow (i : ℕ) (hi : i ≤ a.n) : a.mem3 μ (a.ws+i) = ((5^i : ℕ) : ℤ) := by
  have h1 : ¬ (a.kl ≤ a.ws+i ∧ a.ws+i < a.kl+a.n) := by simp only [kl]; omega
  have h2 : ¬ (a.sc ≤ a.ws+i ∧ a.ws+i < a.sc+a.n) := by simp only [sc]; omega
  have h3 : (a.ws ≤ a.ws+i ∧ a.ws+i ≤ a.ws+a.n) := by omega
  rw [mem3_ndec a μ _ h1]
  simp only [mem2, nskCpMem, m3powMem, if_neg h2, if_pos h3, Nat.add_sub_cancel_left]

theorem mem3_sc (i : ℕ) (hi : i < a.n) (hq : a.qa+a.n+i < a.ws) :
    a.mem3 μ (a.sc+i) = ((nskClamp (μ (a.qa+a.n+i)) a.L1 : ℕ) : ℤ) := by
  have h1 : ¬ (a.kl ≤ a.sc+i ∧ a.sc+i < a.kl+a.n) := by simp only [kl, sc]; omega
  have h2 : (a.sc ≤ a.sc+i ∧ a.sc+i < a.sc+a.n) := by omega
  have h3 : ¬ (a.ws ≤ a.qa+a.n+i ∧ a.qa+a.n+i ≤ a.ws+a.n) := by omega
  rw [mem3_ndec a μ _ h1]
  simp only [mem2, nskCpMem, m3powMem, if_pos h2, Nat.add_sub_cancel_left, if_neg h3]

theorem mem3_kl (i : ℕ) (hi : i < a.n) :
    a.mem3 μ (a.kl+i) = ((((μ a.kp).toNat / 5^i) % 5 : ℕ) : ℤ) := by
  rw [mem3_dec a μ _ ⟨by omega, by omega⟩]; simp

theorem mem3_hi (z : ℕ) (hz : a.od ≤ z) : a.mem3 μ z = μ z := by
  have h1 : ¬ (a.kl ≤ z ∧ z < a.kl+a.n) := by simp only [kl, od] at *; omega
  have h2 : ¬ (a.sc ≤ z ∧ z < a.sc+a.n) := by simp only [sc, od] at *; omega
  have h3 : ¬ (a.ws ≤ z ∧ z ≤ a.ws+a.n) := by simp only [od] at *; omega
  rw [mem3_ndec a μ z h1]
  simp only [mem2, nskCpMem, m3powMem, if_neg h2, if_neg h3]

theorem mem3_ext (z : ℕ) (hz : a.od ≤ z ∨ z < a.ws) : a.mem3 μ z = μ z := by
  rcases hz with h | h
  · exact a.mem3_hi μ z h
  · exact a.mem3_lo μ z h

theorem mem2_lo (z : ℕ) (hz : z < a.ws) : a.mem2 μ z = μ z := by
  have h2 : ¬ (a.sc ≤ z ∧ z < a.sc+a.n) := by simp only [sc]; omega
  have h3 : ¬ (a.ws ≤ z ∧ z ≤ a.ws+a.n) := by omega
  simp only [mem2, nskCpMem, m3powMem, if_neg h2, if_neg h3]

theorem mem2_pow (i : ℕ) (hi : i ≤ a.n) : a.mem2 μ (a.ws+i) = ((5^i : ℕ) : ℤ) := by
  have h2 : ¬ (a.sc ≤ a.ws+i ∧ a.ws+i < a.sc+a.n) := by simp only [sc]; omega
  have h3 : (a.ws ≤ a.ws+i ∧ a.ws+i ≤ a.ws+a.n) := by omega
  simp only [mem2, nskCpMem, m3powMem, if_neg h2, if_pos h3, Nat.add_sub_cancel_left]

end NskP

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersSelK4PreA` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S4 `utest`: the preamble of `main`, register setup and the first calls
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate
  ThreeSumApsp

noncomputable section

/-- The registers `0..14` of `main` after the setup. -/
def NskR1 (a : NskP) (s : SlSt) : Prop :=
  s.ρ 0 = a.u ∧ s.ρ 1 = a.qa ∧ s.ρ 2 = a.sl ∧ s.ρ 3 = a.len ∧ s.ρ 4 = a.ωc ∧ s.ρ 5 = a.kp ∧
  s.ρ 6 = a.ws ∧ s.ρ 7 = a.n ∧ s.ρ 8 = a.h ∧ s.ρ 9 = a.L1 ∧ s.ρ 10 = a.j ∧ s.ρ 11 = a.ws ∧
  s.ρ 12 = a.sc ∧ s.ρ 13 = a.kl ∧ s.ρ 14 = a.od

/-- The setup block. -/
def h2q3nskMainSetup : List Sm :=
  [.ld 7 (v 0), .ld 8 (v 0 +' k 1), .ld 9 (v 0 +' k 2), .set 9 (v 9 +' k 1), .ld 10 (v 0 +' k 3),
   .set 11 (v 6), .set 12 ((v 6 +' v 7) +' k 1), .set 13 ((v 12 +' v 7) +' k 1),
   .set 14 ((v 13 +' v 7) +' k 1)]

section

variable {lim : Limits} {P : Program} {d B : ℕ} (E : SmEnv) (a : NskP) {μ : ℕ → ℤ} {r0 : Set ℤ}

theorem nskSetup (hc : NskMC lim B a μ r0) :
    smOk E lim P d B h2q3nskMainSetup (m3init [a.u, a.qa, a.sl, a.len, a.ωc, a.kp, a.ws] μ r0) ∧
    NskR1 a (smRun E h2q3nskMainSetup (m3init [a.u, a.qa, a.sl, a.len, a.ωc, a.kp, a.ws] μ r0)) ∧
    (smRun E h2q3nskMainSetup (m3init [a.u, a.qa, a.sl, a.len, a.ωc, a.kp, a.ws] μ r0)).μ = μ ∧
    (smRun E h2q3nskMainSetup (m3init [a.u, a.qa, a.sl, a.len, a.ωc, a.kp, a.ws] μ r0)).r = r0 := by
  have hw := hc.hS.const_le
  have hsw := hc.hS.space_le
  have l0 := hc.c_live 0 (by omega)
  have l1 := hc.c_live 1 (by omega)
  have l2 := hc.c_live 2 (by omega)
  have l3 := hc.c_live 3 (by omega)
  have cn := hc.c_n
  have ch := hc.c_h
  have cL := hc.c_L
  have cj := hc.c_j
  have n2 := hc.c_Lnn
  have sp := hc.sp
  have d1 := hc.d1
  have hsB := hc.hsB
  simp only [add_zero] at l0 cn
  simp only [h2q3nskMainSetup, smOk, Sm.ok, Sm.step_set', Sm.step_ld', smRun, slRok, slEv, m3init,
    Function.update_apply, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, NskR1,
    Nat.reduceEqDiff, reduceIte, and_true]
  have tL : (μ (a.u+2)).toNat + 1 = a.L1 := by omega
  have tn : (μ a.u).toNat = a.n := by rw [cn]; simp
  have th : (μ (a.u+1)).toNat = a.h := by rw [ch]; simp
  have tj : (μ (a.u+3)).toNat = a.j := by rw [cj]; simp
  simp only [tn, th, tj, tL, NskP.sc, NskP.kl, NskP.od]
  and_intros <;> first | trivial | omega | (rw [cn]; omega) | (rw [ch]; omega) | (rw [cj]; omega) | assumption

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersSelK4PreB` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S4 `utest`: the preamble of `main`, the table, copy and decode calls
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate
  ThreeSumApsp

noncomputable section

theorem nskb1 (b : ℕ) : (b+1 = b) = False := by simp
theorem nskb2 (b : ℕ) : (b+2 = b) = False := by simp
theorem nskb3 (b : ℕ) : (b+3 = b) = False := by simp
theorem nskb4 (b : ℕ) : (b+4 = b) = False := by simp
theorem nskb5 (b : ℕ) : (b+5 = b) = False := by simp
theorem nskb6 (b : ℕ) : (b+6 = b) = False := by simp
theorem nskb7 (b : ℕ) : (b+7 = b) = False := by simp
theorem nskb8 (b : ℕ) : (b+8 = b) = False := by simp
theorem nskb9 (b : ℕ) : (b+9 = b) = False := by simp

theorem nskc1 (b : ℕ) : (b = b+1) = False := by simp
theorem nskc2 (b : ℕ) : (b = b+2) = False := by simp
theorem nskc3 (b : ℕ) : (b = b+3) = False := by simp

/-- The library entries of the `utest` kit at offsets from `b`. -/
structure NskLib (P : Program) (b : ℕ) : Prop where
  pow : P[b+1]? = some h2q3m3Pow
  ldc : P[b+2]? = some h2q3nskLdc
  cp : P[b+3]? = some (h2q3nskCp (b+2))
  dec : P[b+4]? = some h2q3nskDec
  cnt : P[b+5]? = some h2q3nskCnt
  chk : P[b+6]? = some (h2q3nskChk (b+5))
  bad : P[b+7]? = some h2q3nskBad
  cz : P[b+8]? = some h2q3nskCz
  k2 : P[b+9]? = some h2q3nskK2

/-- The first two calls. -/
def h2q3nskMainCallA (b : ℕ) : List Sm :=
  [.call (b+1) [v 11, v 7] 31, .call (b+3) [v 1 +' v 7, v 12, v 7, v 9] 31]

section

variable {lim : Limits} {P : Program} {d B b : ℕ} (a : NskP) {μ : ℕ → ℤ} {r0 : Set ℤ}

theorem nskCallA (hl : NskLib P b) (hc : NskMC lim B a μ r0) (hd : d+1 < lim.depth) (s : SlSt)
    (h1 : NskR1 a s) (hm : s.μ = μ) (hr : s.r = r0) :
    smOk (nskEMain b) lim P d B (h2q3nskMainCallA b) s ∧
    NskR1 a (smRun (nskEMain b) (h2q3nskMainCallA b) s) ∧
    (smRun (nskEMain b) (h2q3nskMainCallA b) s).μ =
      nskCpMem (m3powMem μ a.ws a.n) (a.qa+a.n) a.sc a.L1 a.n ∧
    (smRun (nskEMain b) (h2q3nskMainCallA b) s).r = (r0 ∪ m3cells a.ws (a.n+1)) ∪ m3cells a.sc a.n := by
  have sp := hc.sp
  have d2 := hc.d2
  have hsc := a.sc_eq
  have hBw := hc.hB
  have hLB := hc.hLB
  have hnB := hc.nB
  have hkl := a.kl_eq
  have hod := a.od_eq
  have p5 : 5^1 ≤ 5^(a.n+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have p5' := hc.hw5
  have pn : 5^a.n ≤ 5^(a.n+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have pnn : a.n+1 ≤ 5^(a.n+1) := Nat.lt_pow_self (by norm_num) |>.le
  have hsB := hc.hsB
  have hS := hc.hS
  have hw := hS.const_le
  have hsw := hS.space_le
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14⟩ := h1
  simp only [h2q3nskMainCallA, smOk, Sm.ok, smRun, Sm.step_call', nskEMain, slRok, slEv, List.map,
    Function.update_apply, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14,
    List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceEqDiff, reduceIte, and_true,
    nskb1, nskb2, nskb3, nskb4, nskb5, nskb6, nskb7, nskb8, nskb9, if_false, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hm, hr, NskR1]
  refine ⟨⟨trivial, by omega, Set.subset_union_left, fun r1 hr1 => ?_⟩, ⟨trivial, trivial, by omega⟩,
    by omega, Set.subset_union_left, fun r1 hr1 => ?_⟩
  · refine (h2q3m3Pow_imeets (nskEMain b) (B := B) hc.hB hl.pow a.ws a.n μ r1 (by omega)
      (by omega) hsB (by omega) (by omega)).mono le_rfl ?_
    rintro ret μ' r' ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, Set.union_subset (hr1.trans h3) h4⟩
  · have hcc : NskCpCtx (m3powMem μ a.ws a.n) r1 (a.qa+a.n) a.sc a.n :=
      ⟨fun i hi => hr1 (Set.subset_union_left (hc.shl i hi)), Or.inl (by simp only [NskP.sc]; omega)⟩
    refine (nskCp_imeets (b+2) hl.cp hl.ldc hS hcc (by omega) (by omega) (by omega)
      (by omega)).mono le_rfl ?_
    rintro ret μ' r' ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, Set.union_subset (hr1.trans h3) h4⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersSelK4PreC` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S4 `utest`: the preamble of `main`, the key loads and the key decode
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate
  ThreeSumApsp

noncomputable section

def h2q3nskMainCallC (b : ℕ) : List Sm :=
  [.ld 15 (v 5), .ld 16 (v 5 +' k 1), .call (b+4) [v 15, v 7, v 13, k 0, v 11] 31]

section

variable {lim : Limits} {P : Program} {d B b : ℕ} (a : NskP) {μ : ℕ → ℤ} {r0 : Set ℤ}

theorem nskCallC (hl : NskLib P b) (hc : NskMC lim B a μ r0) (hd : d+1 < lim.depth) (s : SlSt)
    (h1 : NskR1 a s) (hm : s.μ = a.mem2 μ) (hr : s.r = (r0 ∪ m3cells a.ws (a.n+1)) ∪ m3cells a.sc a.n) :
    smOk (nskEMain b) lim P d B (h2q3nskMainCallC b) s ∧
    NskR1 a (smRun (nskEMain b) (h2q3nskMainCallC b) s) ∧
    (smRun (nskEMain b) (h2q3nskMainCallC b) s).ρ 15 = (μ a.kp).toNat ∧
    (smRun (nskEMain b) (h2q3nskMainCallC b) s).ρ 16 = (μ (a.kp+1)).toNat ∧
    (smRun (nskEMain b) (h2q3nskMainCallC b) s).μ = a.mem3 μ ∧
    (smRun (nskEMain b) (h2q3nskMainCallC b) s).r =
      ((r0 ∪ m3cells a.ws (a.n+1)) ∪ m3cells a.sc a.n) ∪ m3cells a.kl a.n := by
  have sp := hc.sp
  have d4 := hc.d4
  have hsB := hc.hsB
  have hS := hc.hS
  have hw := hS.const_le
  have hsw := hS.space_le
  have hsc := a.sc_eq
  have hkl := a.kl_eq
  have hod := a.od_eq
  have hBw := hc.hB
  have hLB := hc.hLB
  have hnB := hc.nB
  have p5' := hc.hw5
  have pnn : a.n+1 ≤ 5^(a.n+1) := Nat.lt_pow_self (by norm_num) |>.le
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14⟩ := h1
  have m1 : s.μ a.kp = μ a.kp := by rw [hm]; exact a.mem2_lo μ _ (by omega)
  have m2 : s.μ (a.kp+1) = μ (a.kp+1) := by rw [hm]; exact a.mem2_lo μ _ (by omega)
  have k0 := hc.kpa.nonneg 0 (by omega)
  have k1 := hc.kpa.nonneg 1 (by omega)
  have l0 := hc.kpa.live 0 (by omega)
  have l1 := hc.kpa.live 1 (by omega)
  simp only [add_zero] at k0 l0
  have m2' : a.mem2 μ (a.kp+1) = μ (a.kp+1) := a.mem2_lo μ _ (by omega)
  simp only [h2q3nskMainCallC, smOk, Sm.ok, smRun, Sm.step_ld', Sm.step_call', nskEMain, slRok, slEv,
    List.map, Function.update_apply, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14,
    List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceEqDiff, reduceIte, and_true,
    nskb1, nskb2, nskb3, nskb4, nskb5, nskb6, nskb7, nskb8, nskb9, if_false, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hm, hr, NskR1, m1, m2']
  have cw : ∀ i < a.n+1, ((a.ws+i : ℕ) : ℤ) ∈ m3cells a.ws (a.n+1) := by
    intro i hi; simp only [m3cells, Set.mem_setOf_eq]; push_cast; omega
  refine ⟨⟨⟨trivial, by omega, Set.mem_union_left _ (Set.mem_union_left _ l0), k0⟩,
    ⟨⟨trivial, by omega, by omega⟩, by omega, Set.mem_union_left _ (Set.mem_union_left _ l1), k1⟩,
    ⟨trivial, trivial, trivial, by omega⟩, by omega, Set.subset_union_left, fun r1 hr1 => ?_⟩, trivial,
    trivial, trivial, rfl⟩
  have hcc : NskDecCtx (a.mem2 μ) r1 (μ a.kp).toNat a.n a.kl a.ws :=
    ⟨hc.kc_lt, fun j hj => a.mem2_pow μ j hj.le,
      fun j hj => hr1 (Set.mem_union_left _ (Set.mem_union_right _ (cw j (by omega)))),
      Or.inl (by omega)⟩
  refine (nskDec_imeets (nskEMain b) hc.hB hl.dec hcc (by omega) (by omega) hsB p5' (by omega)).mono
    le_rfl ?_
  rintro ret μ' r' ⟨h1, h2, h3, h4⟩
  exact ⟨h1, h2, Set.union_subset (hr1.trans h3) h4⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersSelK4Arr` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S4 `utest`: the arrays of the memory after the preamble
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate
  ThreeSumApsp

noncomputable section

namespace NskP

variable {lim : Limits} {B : ℕ} (a : NskP) {μ : ℕ → ℤ} {r0 : Set ℤ}

/-- The live set after the preamble. -/
def r3 (r0 : Set ℤ) : Set ℤ := ((r0 ∪ m3cells a.ws (a.n+1)) ∪ m3cells a.sc a.n) ∪ m3cells a.kl a.n

theorem mem_cells {x l i : ℕ} (hi : i < l) : ((x+i : ℕ) : ℤ) ∈ m3cells x l := by
  simp only [m3cells, Set.mem_setOf_eq]; push_cast; omega

theorem arr_q (hc : NskMC lim B a μ r0) {r : Set ℤ} (hr : a.r3 r0 ⊆ r) :
    NskArr (a.mem3 μ) r a.qa a.n where
  nonneg := fun i hi => by
    have := hc.d2
    rw [a.mem3_lo μ _ (by omega)]; exact hc.q.nonneg i hi
  live := fun i hi => hr (by
    have := hc.q.live i hi
    exact Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _ this)))

theorem arr_sc (hc : NskMC lim B a μ r0) {r : Set ℤ} (hr : a.r3 r0 ⊆ r) :
    NskArr (a.mem3 μ) r a.sc a.n where
  nonneg := fun i hi => by
    have := hc.d2
    rw [a.mem3_sc μ i hi (by omega)]; positivity
  live := fun i hi => hr (Set.mem_union_left _ (Set.mem_union_right _ (NskP.mem_cells hi)))

theorem arr_kl (hc : NskMC lim B a μ r0) {r : Set ℤ} (hr : a.r3 r0 ⊆ r) :
    NskArr (a.mem3 μ) r a.kl a.n where
  nonneg := fun i hi => by
    rw [a.mem3_kl μ i hi]; positivity
  live := fun i hi => hr (Set.mem_union_right _ (NskP.mem_cells hi))

theorem arr_rho (hc : NskMC lim B a μ r0) {r : Set ℤ} (hr : a.r3 r0 ⊆ r) :
    NskArr (a.mem3 μ) r (a.u+11) a.L1 where
  nonneg := fun i hi => by
    have := hc.d1
    rw [a.mem3_lo μ _ (by omega)]; exact hc.rho.nonneg i hi
  live := fun i hi => hr (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _
    (hc.rho.live i hi))))

theorem arr_w (hc : NskMC lim B a μ r0) {r : Set ℤ} (hr : a.r3 r0 ⊆ r) :
    NskArr (a.mem3 μ) r (a.u+11+a.L1) a.L1 where
  nonneg := fun i hi => by
    have := hc.d1
    rw [a.mem3_lo μ _ (by omega)]; exact hc.wA.nonneg i hi
  live := fun i hi => hr (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _
    (hc.wA.live i hi))))

theorem k2ctx (hc : NskMC lim B a μ r0) {r : Set ℤ} (hr : a.r3 r0 ⊆ r) :
    NskK2Ctx (a.mem3 μ) r a.u a.j a.n where
  nonneg := fun d hd => by
    have := hc.d1; have := hc.jL
    rw [a.mem3_lo μ _ (by omega)]; exact hc.rho.nonneg d (by omega)
  live := fun d hd => by
    have := hc.jL
    exact hr (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _
      (hc.rho.live d (by omega)))))
  le := fun d hd => by
    have := hc.d1; have := hc.jL
    have h := hc.rho_le d hd
    simp only [nskRho] at h ⊢
    rw [a.mem3_lo μ _ (by omega)]; exact h

end NskP

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersSelK4PreD` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S4 `utest`: the preamble of `main`, the four checks
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate
  ThreeSumApsp

noncomputable section

def h2q3nskMainCallD (b : ℕ) : List Sm :=
  [.call (b+7) [v 12, v 1, v 13, v 10, v 7] 17, .call (b+8) [v 1, v 7] 18,
   .call (b+9) [v 0, v 10, v 7] 19,
   .call (b+6) [v 12, v 13, v 13, k 0, v 0 +' k 11, v 10, v 9, v 7] 20,
   .set 29 (k 0), .set 30 (k 0)]

/-- The registers after the preamble. -/
def NskR3 (a : NskP) (μ : ℕ → ℤ) (s : SlSt) : Prop :=
  NskR1 a s ∧ s.ρ 15 = (μ a.kp).toNat ∧ s.ρ 16 = (μ (a.kp+1)).toNat ∧ s.ρ 17 = a.bad1 μ ∧
  s.ρ 18 = a.cz μ ∧ s.ρ 19 = a.k2v μ ∧ s.ρ 20 = a.chk1 μ ∧ s.ρ 29 = 0 ∧ s.ρ 30 = 0

section

variable {lim : Limits} {P : Program} {d B b : ℕ} (a : NskP) {μ : ℕ → ℤ} {r0 : Set ℤ}

theorem nskCallD (hl : NskLib P b) (hc : NskMC lim B a μ r0) (hd : d+1 < lim.depth) (s : SlSt)
    (h1 : NskR1 a s) (h15 : s.ρ 15 = (μ a.kp).toNat) (h16 : s.ρ 16 = (μ (a.kp+1)).toNat)
    (hm : s.μ = a.mem3 μ) (hr : s.r = a.r3 r0) :
    smOk (nskEMain b) lim P d B (h2q3nskMainCallD b) s ∧
    NskR3 a μ (smRun (nskEMain b) (h2q3nskMainCallD b) s) ∧
    (smRun (nskEMain b) (h2q3nskMainCallD b) s).μ = a.mem3 μ ∧
    (smRun (nskEMain b) (h2q3nskMainCallD b) s).r = a.r3 r0 := by
  have sp := hc.sp
  have d1 := hc.d1
  have d2 := hc.d2
  have hsB := hc.hsB
  have hS := hc.hS
  have hw := hS.const_le
  have hsw := hS.space_le
  have hsc := a.sc_eq
  have hkl := a.kl_eq
  have hod := a.od_eq
  have hBw := hc.hB
  have hLB := hc.hLB
  have hnB := hc.nB
  have hjL := hc.jL
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14⟩ := h1
  have hpk : (1 : ℕ) ≤ a.L1 := by omega
  simp only [h2q3nskMainCallD, smOk, Sm.ok, smRun, Sm.step_set', Sm.step_call', nskEMain, slRok, slEv,
    List.map, Function.update_apply, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14,
    List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceEqDiff, reduceIte, and_true,
    nskb1, nskb2, nskb3, nskb4, nskb5, nskb6, nskb7, nskb8, nskb9, nskc1, nskc2, nskc3, if_false, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hm, hr, NskR1, NskR3]
  have hnw : (a.n : ℤ) ≤ lim.word := by omega
  have hjw : (a.j : ℤ) ≤ lim.word := by omega
  refine ⟨⟨⟨trivial, by omega, subset_rfl, fun r1 hr1 => ?_⟩, ⟨trivial, by omega, subset_rfl, fun r1 hr1 => ?_⟩,
    ⟨trivial, by omega, subset_rfl, fun r1 hr1 => ?_⟩,
    ⟨⟨trivial, trivial, trivial, by omega, trivial, by omega, by omega⟩, by omega, subset_rfl,
      fun r1 hr1 => ?_⟩, by omega, by omega⟩, trivial, h15, h16, rfl, rfl, rfl, rfl⟩
  · refine (nskBadLeaf_imeets (nskEMain b) hc.hB hl.bad (a.arr_sc hc hr1) (a.arr_q hc hr1)
      (a.arr_kl hc hr1) (by rw [hsc]; omega) (by omega) (by omega) hsB hnB hnw).mono le_rfl ?_
    rintro ret μ' r' ⟨h1, h2, h3⟩
    exact ⟨h1, h2, hr1.trans h3⟩
  · refine (nskCz_imeets (nskEMain b) hc.hB hl.cz (a.arr_q hc hr1) (by omega) hsB hnB hnw).mono
      (by omega) ?_
    rintro ret μ' r' ⟨h1, h2, h3⟩
    exact ⟨h1, h2, hr1.trans h3⟩
  · refine (nskK2_imeets (nskEMain b) hc.hB hl.k2 (a.k2ctx hc hr1) (by omega) hsB hc.hk2 hnB
      (by omega) hjw).mono le_rfl ?_
    rintro ret μ' r' ⟨h1, h2, h3⟩
    exact ⟨h1, h2, hr1.trans h3⟩
  · refine (nskChk_imeets (b+5) hl.cnt hl.chk hc.hB (by omega) (a.arr_sc hc hr1) (a.arr_kl hc hr1)
      (a.arr_kl hc hr1) (a.arr_rho hc hr1) (by omega) (by omega) (by omega) (by omega) hsB hnB
      hLB).mono le_rfl ?_
    rintro ret μ' r' ⟨h1, h2, h3⟩
    exact ⟨h1, h2, hr1.trans h3⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersSelK4PreE` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S4 `utest`: the whole preamble of `main`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate
  ThreeSumApsp

noncomputable section

theorem nskPre_eq (b : ℕ) : h2q3nskMainPre b = h2q3nskMainSetup ++ (h2q3nskMainCallA b ++
    (h2q3nskMainCallC b ++ h2q3nskMainCallD b)) := rfl

section

variable {lim : Limits} {P : Program} {d B b : ℕ} (a : NskP) {μ : ℕ → ℤ} {r0 : Set ℤ}

/-- The state at the entry of `main`. -/
def nskS0 (a : NskP) (μ : ℕ → ℤ) (r0 : Set ℤ) : SlSt :=
  m3init [a.u, a.qa, a.sl, a.len, a.ωc, a.kp, a.ws] μ r0

theorem nskPre (hl : NskLib P b) (hc : NskMC lim B a μ r0) (hd : d+1 < lim.depth) :
    smOk (nskEMain b) lim P d B (h2q3nskMainPre b) (nskS0 a μ r0) ∧
    NskR3 a μ (smRun (nskEMain b) (h2q3nskMainPre b) (nskS0 a μ r0)) ∧
    (smRun (nskEMain b) (h2q3nskMainPre b) (nskS0 a μ r0)).μ = a.mem3 μ ∧
    (smRun (nskEMain b) (h2q3nskMainPre b) (nskS0 a μ r0)).r = a.r3 r0 := by
  obtain ⟨o1, r1, m1, q1⟩ := nskSetup (P := P) (d := d) (nskEMain b) a hc
  obtain ⟨o2, r2, m2, q2⟩ := nskCallA a hl hc hd _ r1 m1 q1
  obtain ⟨o3, r3, p15, p16, m3, q3⟩ := nskCallC a hl hc hd _ r2 (by rw [m2]; rfl) q2
  obtain ⟨o4, r4, m4, q4⟩ := nskCallD a hl hc hd _ r3 p15 p16 m3 (by rw [q3]; rfl)
  rw [nskPre_eq, smOk_append, smOk_append, smOk_append, smRun_append, smRun_append, smRun_append]
  exact ⟨⟨o1, o2, o3, o4⟩, r4, m4, q4⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersSelK4Body` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S4 `utest`: one iteration of the sample loop of `main`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate
  ThreeSumApsp

noncomputable section

/-- The loop invariant at the start of iteration `t`. -/
def NskLI (a : NskP) (μ : ℕ → ℤ) (r0 : Set ℤ) (t : ℕ) (s : SlSt) : Prop :=
  NskR1 a s ∧ s.ρ 15 = (μ a.kp).toNat ∧ s.ρ 16 = (μ (a.kp+1)).toNat ∧ s.ρ 17 = a.bad1 μ ∧
  s.ρ 18 = a.cz μ ∧ s.ρ 19 = a.k2v μ ∧ s.ρ 20 = a.chk1 μ ∧ s.ρ 22 = t ∧
  s.ρ 29 = (a.loop μ t).1 ∧ s.ρ 30 = (a.loop μ t).2 ∧
  (∀ z, (z < a.od ∨ a.od+a.n ≤ z) → s.μ z = a.mem3 μ z) ∧ a.r3 r0 ⊆ s.r ∧
  (0 < t → m3cells a.od a.n ⊆ s.r)

theorem NskArr.congr {f g : ℕ → ℤ} {r : Set ℤ} {x n : ℕ} (h : NskArr g r x n)
    (hfg : ∀ i < n, f (x+i) = g (x+i)) : NskArr f r x n where
  nonneg := fun i hi => by rw [hfg i hi]; exact h.nonneg i hi
  live := h.live

theorem NskArr.dec {μ' : ℕ → ℤ} {r : Set ℤ} {x k c out n : ℕ} (h : NskArr μ' r x k) (hx : x+k ≤ out) :
    NskArr (nskDecMem μ' c out n n) r x k :=
  h.congr fun i hi => nskDecMem_out _ _ _ _ _ (Or.inl (by omega))

theorem NskP.loop_le (a : NskP) (μ : ℕ → ℤ) : ∀ t, (a.loop μ t).2 ≤ (a.loop μ t).1 ∧ (a.loop μ t).1 ≤ 1
  | 0 => by simp [NskP.loop]
  | t+1 => by
    have := NskP.loop_le a μ t
    simp only [NskP.loop]
    split_ifs <;> simp_all <;> omega

theorem nskDec_congr (f g : ℕ → ℤ) (c out n : ℕ) (h : ∀ z, (z < out ∨ out+n ≤ z) → f z = g z) :
    nskDecMem f c out n n = nskDecMem g c out n n := by
  funext z
  simp only [nskDecMem]
  split_ifs with h1
  · rfl
  · exact h z (by omega)

section

variable {lim : Limits} {P : Program} {d B b : ℕ} (a : NskP) {μ : ℕ → ℤ} {r0 : Set ℤ}

set_option maxHeartbeats 1600000 in
theorem nskBody_ok (hl : NskLib P b) (hc : NskMC lim B a μ r0) (hd : d+1 < lim.depth) (t : ℕ)
    (ht : t < a.len) (s : SlSt) (hs : NskLI a μ r0 t s) :
    smOk (nskEMain b) lim P d B (h2q3nskMainBody b) s := by
  have sp := hc.sp
  have d1 := hc.d1
  have d2 := hc.d2
  have d3 := hc.d3
  have hsB := hc.hsB
  have hS := hc.hS
  have hw := hS.const_le
  have hsw := hS.space_le
  have hsc := a.sc_eq
  have hkl := a.kl_eq
  have hod := a.od_eq
  have hBw := hc.hB
  have hLB := hc.hLB
  have hnB := hc.nB
  have hjL := hc.jL
  have p5' := hc.hw5
  obtain ⟨⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14⟩, e15, e16, e17, e18, e19,
    e20, e22, e29, e30, hm, hr, hr2⟩ := hs
  have mt : s.μ (a.sl+t) = μ (a.sl+t) := by rw [hm _ (Or.inl (by omega)), a.mem3_lo μ _ (by omega)]
  have hdm : nskDecMem s.μ (μ (a.sl+t)).toNat a.od a.n a.n =
      nskDecMem (a.mem3 μ) (μ (a.sl+t)).toNat a.od a.n a.n := nskDec_congr _ _ _ _ _ hm
  have nn := hc.smp.nonneg t ht
  have lv := hc.smp.live t ht
  simp only [h2q3nskMainBody, smOk, Sm.ok, smRun, Sm.step_ld', Sm.step_set', Sm.step_cset',
    Sm.step_call', nskEMain, slRok, slEv, Cn.ok, Cn.b, List.map, Function.update_apply,
    e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e22, e29, e30,
    List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceEqDiff, reduceIte, and_true,
    nskb1, nskb2, nskb3, nskb4, nskb5, nskb6, nskb7, nskb8, nskb9, nskc1, nskc2, nskc3, if_false,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, mt, hdm]
  have hlp := a.loop_le μ t
  have p5 : 5^1 ≤ 5^(a.n+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hnn' : ∀ i < a.n, 0 ≤ nskDecMem (a.mem3 μ) (μ (a.sl+t)).toNat a.od a.n a.n (a.od+i) := by
    intro i hi; rw [nskDecMem_in _ _ _ _ _ hi]; positivity
  have outM : ∀ z, z < a.od →
      nskDecMem (a.mem3 μ) (μ (a.sl+t)).toNat a.od a.n a.n z = a.mem3 μ z :=
    fun z hz => nskDecMem_out _ _ _ _ _ (Or.inl hz)
  have hcl : ∀ r1 : Set ℤ, s.r ∪ m3cells a.od a.n ⊆ r1 → m3cells a.od a.n ⊆ r1 :=
    fun r1 h => (Set.subset_union_right).trans h
  have r3s : ∀ r1 : Set ℤ, s.r ⊆ r1 → a.r3 r0 ⊆ r1 := fun r1 h => hr.trans h
  have lvl : ((a.sl+t : ℕ) : ℤ) ∈ s.r :=
    hr (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _ lv)))
  simp only [decide_eq_true_eq] at *
  and_intros
  all_goals first
    | trivial
    | omega
    | exact lvl
    | exact nn
    | (split_ifs <;> omega)
    | skip
  · exact Set.subset_union_left
  · intro r1 hr1
    have cw : ∀ i < a.n+1, ((a.ws+i : ℕ) : ℤ) ∈ r1 := fun i hi => hr1 (hr
      (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_right _ (NskP.mem_cells hi)))))
    have hcc : NskDecCtx s.μ r1 (μ (a.sl+t)).toNat a.n a.od a.ws :=
      ⟨hc.smp_lt t ht, fun j hj => by rw [hm _ (Or.inl (by omega)), a.mem3_pow μ j hj.le],
        fun j hj => cw j (by omega), Or.inl (by omega)⟩
    refine (nskDec_imeets (nskEMain b) hc.hB hl.dec hcc (by omega) (by omega) hsB p5' (by omega)).mono
      le_rfl ?_
    rintro ret μ' r' ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2.trans hdm, Set.union_subset (hr1.trans h3) h4⟩
  · intro r1 hr1
    have h31 : a.r3 r0 ⊆ r1 := hr.trans (Set.subset_union_left.trans hr1)
    have hy : NskArr (nskDecMem (a.mem3 μ) (μ (a.sl+t)).toNat a.od a.n a.n) r1 a.od a.n :=
      ⟨hnn', fun i hi => hcl r1 hr1 (NskP.mem_cells hi)⟩
    have s1 : a.sc+a.n ≤ lim.space := by omega
    have s2 : a.kl+a.n ≤ lim.space := by omega
    have s3 : a.od+a.n ≤ lim.space := by omega
    have hnw : (a.n : ℤ) ≤ lim.word := by omega
    refine (nskBadLeaf_imeets (nskEMain b) hc.hB hl.bad
      ((a.arr_sc hc h31).dec (c := (μ (a.sl+t)).toNat) (out := a.od) (n := a.n) (by omega))
      ((a.arr_kl hc h31).dec (c := (μ (a.sl+t)).toNat) (out := a.od) (n := a.n) (by omega))
      hy
      s1 s2 s3 hsB hnB hnw).mono le_rfl ?_
    rintro ret μ' r' ⟨h1, h2, h3⟩
    exact ⟨h1, h2, hr1.trans h3⟩
  · intro r1 hr1
    have h31 : a.r3 r0 ⊆ r1 := hr.trans (Set.subset_union_left.trans hr1)
    have hy : NskArr (nskDecMem (a.mem3 μ) (μ (a.sl+t)).toNat a.od a.n a.n) r1 a.od a.n :=
      ⟨hnn', fun i hi => hcl r1 hr1 (NskP.mem_cells hi)⟩
    refine (nskChk_imeets (b+5) hl.cnt hl.chk hc.hB (by omega)
      ((a.arr_sc hc h31).dec (c := (μ (a.sl+t)).toNat) (out := a.od) (n := a.n) (by omega))
      hy
      ((a.arr_kl hc h31).dec (c := (μ (a.sl+t)).toNat) (out := a.od) (n := a.n) (by omega))
      ((a.arr_w hc h31).dec (c := (μ (a.sl+t)).toNat) (out := a.od) (n := a.n) (by omega))
      (by omega) (by omega) (by omega) (by omega) hsB hnB hLB).mono le_rfl ?_
    rintro ret μ' r' ⟨h1, h2, h3⟩
    exact ⟨h1, h2, hr1.trans h3⟩

theorem nskBody_run (hc : NskMC lim B a μ r0) (t : ℕ) (ht : t < a.len) (s : SlSt)
    (hs : NskLI a μ r0 t s) :
    NskLI a μ r0 (t+1) { smRun (nskEMain b) (h2q3nskMainBody b) s with
      ρ := Function.update (smRun (nskEMain b) (h2q3nskMainBody b) s).ρ 22 (t+1) } := by
  have d1 := hc.d1
  have d3 := hc.d3
  have hsc := a.sc_eq
  have hkl := a.kl_eq
  have hod := a.od_eq
  obtain ⟨⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14⟩, e15, e16, e17, e18, e19,
    e20, e22, e29, e30, hm, hr, hr2⟩ := hs
  have mt : s.μ (a.sl+t) = μ (a.sl+t) := by rw [hm _ (Or.inl (by omega)), a.mem3_lo μ _ (by omega)]
  have mt' : a.mem3 μ (a.sl+t) = μ (a.sl+t) := a.mem3_lo μ _ (by omega)
  have hdm : nskDecMem s.μ (μ (a.sl+t)).toNat a.od a.n a.n =
      nskDecMem (a.mem3 μ) (μ (a.sl+t)).toNat a.od a.n a.n := nskDec_congr _ _ _ _ _ hm
  simp only [h2q3nskMainBody, smRun, Sm.step_ld', Sm.step_set', Sm.step_cset',
    Sm.step_call', nskEMain, slEv, Cn.b, List.map, Function.update_apply,
    e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e22, e29, e30,
    List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceEqDiff, reduceIte,
    nskb1, nskb2, nskb3, nskb4, nskb5, nskb6, nskb7, nskb8, nskb9, nskc1, nskc2, nskc3, if_false,
    mt, hdm, NskLI, NskR1, NskP.loop, mt', NskP.el]
  refine ⟨by and_intros <;> trivial, e15, e16, e17, e18, e19, e20, trivial, ?_, ?_, fun z hz => nskDecMem_out _ _ _ _ _ hz,
    hr.trans Set.subset_union_left, fun _ => Set.subset_union_right⟩
  · generalize nskCnt (nskBadFlag (nskDecMem (a.mem3 μ) (μ (a.sl + t)).toNat a.od a.n a.n) a.sc a.kl
      a.od a.j) a.n = x
    generalize nskAcc (nskChkG (nskDecMem (a.mem3 μ) (μ (a.sl + t)).toNat a.od a.n a.n) a.sc a.od a.kl 1
      (a.u + 11 + a.L1) a.j a.n) a.L1 = y
    by_cases h1 : x = 0 <;> by_cases h2 : y = 0 <;> by_cases h3 : (a.loop μ t).1 = 0 <;>
      simp [h1, h2, h3] <;> omega
  · generalize nskCnt (nskBadFlag (nskDecMem (a.mem3 μ) (μ (a.sl + t)).toNat a.od a.n a.n) a.sc a.kl
      a.od a.j) a.n = x
    generalize nskAcc (nskChkG (nskDecMem (a.mem3 μ) (μ (a.sl + t)).toNat a.od a.n a.n) a.sc a.od a.kl 1
      (a.u + 11 + a.L1) a.j a.n) a.L1 = y
    by_cases h1 : x = 0 <;> by_cases h2 : y = 0 <;> by_cases h3 : (a.loop μ t).1 = 0 <;>
      simp [h1, h2, h3]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersSelK4Cost` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S4 `utest`: the clock of `main`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate
  ThreeSumApsp

noncomputable section

theorem nskCost_append (E : SmEnv) : ∀ (l1 l2 : List Sm) (s : SlSt),
    smCost E (l1 ++ l2) s = smCost E l1 s + smCost E l2 (smRun E l1 s)
  | [], l2, s => by simp [smCost, smRun]
  | a :: l, l2, s => by
      simp only [List.cons_append, smCost, smRun, nskCost_append E l l2, add_assoc]

section

variable {b : ℕ} (a : NskP) {μ : ℕ → ℤ} {r0 : Set ℤ}

theorem nskCost_setup (E : SmEnv) (s : SlSt) : smCost E h2q3nskMainSetup s ≤ 100 := by
  simp [h2q3nskMainSetup, smCost, Sm.cost, Expr.cost]

theorem nskCost_A (s : SlSt) (h1 : NskR1 a s) :
    smCost (nskEMain b) (h2q3nskMainCallA b) s ≤ 92*a.n+40 := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14⟩ := h1
  simp only [h2q3nskMainCallA, smCost, Sm.cost, Sm.step_call', nskEMain, Expr.cost, slEv, List.map,
    Function.update_apply, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14,
    List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceEqDiff, reduceIte,
    nskb1, nskb2, nskb3, nskb4, nskb5, nskb6, nskb7, nskb8, nskb9, nskc1, nskc2, nskc3, if_false,
    List.sum_cons, List.sum_nil]
  omega

theorem nskCost_C (s : SlSt) (h1 : NskR1 a s) :
    smCost (nskEMain b) (h2q3nskMainCallC b) s ≤ 150*a.n+80 := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14⟩ := h1
  simp only [h2q3nskMainCallC, smCost, Sm.cost, Sm.step_ld', Sm.step_call', nskEMain, Expr.cost, slEv,
    List.map, Function.update_apply, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14,
    List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceEqDiff, reduceIte,
    nskb1, nskb2, nskb3, nskb4, nskb5, nskb6, nskb7, nskb8, nskb9, nskc1, nskc2, nskc3, if_false,
    List.sum_cons, List.sum_nil]
  omega

theorem nskCost_D (s : SlSt) (h1 : NskR1 a s) :
    smCost (nskEMain b) (h2q3nskMainCallD b) s ≤ 240*a.n+80*a.j+(80*a.n+104)*a.L1+240 := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14⟩ := h1
  simp only [h2q3nskMainCallD, smCost, Sm.cost, Sm.step_set', Sm.step_call', nskEMain, Expr.cost, slEv,
    List.map, Function.update_apply, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14,
    List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceEqDiff, reduceIte,
    nskb1, nskb2, nskb3, nskb4, nskb5, nskb6, nskb7, nskb8, nskb9, nskc1, nskc2, nskc3, if_false,
    List.sum_cons, List.sum_nil]
  omega

theorem nskCost_body (s : SlSt) (hs : NskLI a μ r0 t s) :
    smCost (nskEMain b) (h2q3nskMainBody b) s ≤ 250*a.n+(80*a.n+104)*a.L1+250 := by
  obtain ⟨⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14⟩, e15, e16, e17, e18, e19,
    e20, e22, e29, e30, hm, hr, hr2⟩ := hs
  simp only [h2q3nskMainBody, smCost, Sm.cost, Sm.step_ld', Sm.step_set', Sm.step_cset',
    Sm.step_call', nskEMain, Expr.cost, Cn.cost, slEv, Cn.b, List.map, Function.update_apply,
    e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e22, e29, e30,
    List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.reduceEqDiff, reduceIte,
    nskb1, nskb2, nskb3, nskb4, nskb5, nskb6, nskb7, nskb8, nskb9, nskc1, nskc2, nskc3, if_false,
    List.sum_cons, List.sum_nil]
  omega

theorem nskCost_post (E : SmEnv) (s : SlSt) : smCost E h2q3nskMainPost s ≤ 60 := by
  simp [h2q3nskMainPost, smCost, Sm.cost, Expr.cost, Cn.cost]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersSelK4Fin` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S4 `utest`: the `IMeets` of `main`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate
  ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d B b : ℕ} (a : NskP) {μ : ℕ → ℤ} {r0 : Set ℤ}

theorem nskLI_init (hc : NskMC lim B a μ r0) (hl : NskLib P b) (hd : d+1 < lim.depth) :
    NskLI a μ r0 0 (smIter (nskEMain b) (h2q3nskMainBody b) 22
      (smRun (nskEMain b) (h2q3nskMainPre b) (nskS0 a μ r0)) 0) := by
  obtain ⟨-, ⟨⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14⟩, h15, h16, h17, h18, h19,
    h20, h29, h30⟩, hm, hr⟩ := nskPre a hl hc hd
  simp only [smIter, NskLI, NskR1, Function.update_apply, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10,
    e11, e12, e13, e14, h15, h16, h17, h18, h19, h20, h29, h30, hm, hr, Nat.reduceEqDiff, reduceIte,
    if_false]
  refine ⟨by and_intros <;> trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, rfl, rfl,
    fun z hz => trivial, subset_rfl, fun h => absurd h (by omega)⟩

theorem nskLI_iter (hc : NskMC lim B a μ r0) (hl : NskLib P b) (hd : d+1 < lim.depth) :
    ∀ j ≤ a.len, NskLI a μ r0 j (smIter (nskEMain b) (h2q3nskMainBody b) 22
      (smRun (nskEMain b) (h2q3nskMainPre b) (nskS0 a μ r0)) j) := by
  intro j
  induction j with
  | zero => intro _; exact nskLI_init a hc hl hd
  | succ j ih =>
    intro hj
    exact nskBody_run a hc j (by omega) _ (ih (by omega))

theorem nskPost (hc : NskMC lim B a μ r0) (s : SlSt) (hs : NskLI a μ r0 a.len s) :
    smOk (nskEMain b) lim P d B h2q3nskMainPost s ∧
    (smRun (nskEMain b) h2q3nskMainPost s).ρ 0 = a.res μ ∧
    (smRun (nskEMain b) h2q3nskMainPost s).μ = s.μ ∧ (smRun (nskEMain b) h2q3nskMainPost s).r = s.r := by
  have hw5 := hc.hw5
  have p5 : 5^1 ≤ 5^(a.n+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14⟩, e15, e16, e17, e18, e19,
    e20, e22, e29, e30, hm, hr, hr2⟩ := hs
  have m1 : a.mem3 μ (a.kp+1) = μ (a.kp+1) := a.mem3_lo μ _ (by have := hc.d4; omega)
  simp only [h2q3nskMainPost, smOk, Sm.ok, smRun, Sm.step_set', Sm.step_cset', slRok, slEv, Cn.ok, Cn.b,
    Function.update_apply, e8, e15, e16, e17, e18, e19, e20, e29, e30, Nat.reduceEqDiff, reduceIte,
    NskP.res, m1]
  refine ⟨by and_intros <;> first | trivial | omega | (intro h; omega), ?_, trivial, trivial⟩
  simp only [decide_eq_true_eq]
  split_ifs <;> omega

set_option maxHeartbeats 3000000 in
theorem nskMain_cost (hc : NskMC lim B a μ r0) (hl : NskLib P b) (hd : d+1 < lim.depth) :
    m3cost (nskEMain b) (h2q3nskMainPre b) (h2q3nskMainBody b) h2q3nskMainPost 22 (v 3) a.len
      (nskS0 a μ r0) ≤ 700*((a.len+1)*((a.n+1)*(a.L1+1))) := by
  obtain ⟨-, ⟨⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14⟩, -⟩, -, -⟩ :=
    nskPre a hl hc hd
  have hit := nskLI_iter a hc hl hd
  have hjL := hc.jL
  have hpre : smCost (nskEMain b) (h2q3nskMainPre b) (nskS0 a μ r0) ≤
      482*a.n+80*a.j+(80*a.n+104)*a.L1+460 := by
    obtain ⟨o1, r1, m1, q1⟩ := nskSetup (P := P) (d := d) (B := B) (nskEMain b) a hc
    obtain ⟨o2, r2, m2, q2⟩ := nskCallA a hl hc hd _ r1 m1 q1
    obtain ⟨o3, r3, p15, p16, m3, q3⟩ := nskCallC a hl hc hd _ r2 (by rw [m2]; rfl) q2
    rw [nskPre_eq, nskCost_append, nskCost_append, nskCost_append]
    have c1 := nskCost_setup (nskEMain b) (nskS0 a μ r0)
    have c2 := nskCost_A (b := b) a _ r1
    have c3 := nskCost_C (b := b) a _ r2
    have c4 := nskCost_D (b := b) a _ r3
    unfold nskS0 at *
    omega
  have hbody : ∀ j ∈ Finset.range a.len, (Expr.cost (v 3) + smCost (nskEMain b) (h2q3nskMainBody b)
      (smIter (nskEMain b) (h2q3nskMainBody b) 22 (smRun (nskEMain b) (h2q3nskMainPre b) (nskS0 a μ r0)) j)
      + 7) ≤ 250*a.n+(80*a.n+104)*a.L1+260 := by
    intro j hj
    have := nskCost_body (b := b) a _ (hit j (by simp at hj; omega))
    simp [Expr.cost] at *
    omega
  have hsum := Finset.sum_le_card_nsmul _ _ _ hbody
  simp only [Finset.card_range, smul_eq_mul] at hsum
  have hpost := nskCost_post (nskEMain b) (smIter (nskEMain b) (h2q3nskMainBody b) 22
    (smRun (nskEMain b) (h2q3nskMainPre b) (nskS0 a μ r0)) a.len)
  unfold m3cost
  simp only [Expr.cost] at *
  have k1 : (80*a.n+104)*a.L1 ≤ 104*((a.n+1)*(a.L1+1)) := by nlinarith
  have k2 : a.len*((80*a.n+104)*a.L1) ≤ a.len*(104*((a.n+1)*(a.L1+1))) := Nat.mul_le_mul_left _ k1
  have k3 : 250*a.n+260 ≤ 260*((a.n+1)*(a.L1+1)) := by nlinarith
  have k4 : a.len*(250*a.n+260) ≤ a.len*(260*((a.n+1)*(a.L1+1))) := Nat.mul_le_mul_left _ k3
  have k5 : 482*a.n+80*a.j+460 ≤ 600*((a.n+1)*(a.L1+1)) := by nlinarith
  nlinarith

theorem nskMain_imeets (hl : NskLib P b) (hP : P[b]? = some (h2q3nskMain b)) (hc : NskMC lim B a μ r0)
    (hd : d+1 < lim.depth) :
    IMeets lim P b d [(a.u : ℤ),(a.qa : ℤ),(a.sl : ℤ),(a.len : ℤ),(a.ωc : ℤ),(a.kp : ℤ),(a.ws : ℤ)] μ r0
      (700*((a.len+1)*((a.n+1)*(a.L1+1))))
      fun ret μ' r' => ret = ((a.res μ : ℕ) : ℤ) ∧ (∀ z, (z < a.ws ∨ a.ws+4*a.n+4 ≤ z) → μ' z = μ z) ∧
        r0 ⊆ r' := by
  have hit := nskLI_iter a hc hl hd
  have hsB := hc.hsB
  have hd3 := hc.d3
  have sp := hc.sp
  have hB5 : 5^1 ≤ 5^(a.n+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hw5 := hc.hw5
  have hsw := hc.hS.space_le
  have hBw := hc.hB
  obtain ⟨hpre, -⟩ := nskPre a hl hc hd
  refine (m3proc3_imeets (d := d) (nskEMain b) hc.hB (h2q3nskMainPre b) h2q3nskMainPost
    (h2q3nskMainBody b) 22 (v 3) a.len [a.u, a.qa, a.sl, a.len, a.ωc, a.kp, a.ws] μ r0 hP hpre ?_ ?_ ?_
    ?_ (by omega)).mono (nskMain_cost a hc hl hd) ?_
  · simp [h2q3nskMainBody, Sm.dest]
  · intro j hj
    obtain ⟨⟨e0, e1, e2, e3, -⟩, -⟩ := hit j hj
    exact ⟨trivial, by simp only [slEv]; exact e3⟩
  · intro j hj
    exact nskBody_ok a hl hc hd j hj _ (hit j hj.le)
  · exact (nskPost a hc _ (hit a.len le_rfl)).1
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    obtain ⟨-, p1, p2, p3⟩ := nskPost (P := P) (d := d) (b := b) a hc _ (hit a.len le_rfl)
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hm, hr, -⟩ := hit a.len le_rfl
    unfold m3fin at h1 h2 h3
    have hh : m3init [a.u, a.qa, a.sl, a.len, a.ωc, a.kp, a.ws] μ r0 = nskS0 a μ r0 := rfl
    rw [hh] at h1 h2 h3
    refine ⟨?_, fun z hz => ?_, ?_⟩
    · rw [h1, p1]
    · rw [h2, p2, hm z (by have := a.od_eq; omega), a.mem3_ext μ z (by have := a.od_eq; omega)]
    · have h0 : r0 ⊆ a.r3 r0 := fun z hz =>
        Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _ hz))
      exact h0.trans (hr.trans (p3 ▸ h3))

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersSelK4G1` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S4 `utest`: counting lemmas for the glue
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate
  ThreeSumApsp

noncomputable section

theorem nskCnt_congr (f g : ℕ → ℕ) (n : ℕ) (h : ∀ i < n, f i = g i) : nskCnt f n = nskCnt g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [nskCnt]; rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem nskCnt_eq_sum (f : ℕ → ℕ) (n : ℕ) : nskCnt f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [nskCnt, Finset.sum_range_succ, ih]

open Classical in
theorem nskCnt_eq_card {n : ℕ} (P : Fin n → Prop) (f : ℕ → ℕ)
    (hf : ∀ i : Fin n, f i.val = if P i then 1 else 0) :
    nskCnt f n = (Finset.univ.filter P).card := by
  rw [nskCnt_eq_sum, Finset.sum_range]
  rw [Finset.card_filter]
  exact Finset.sum_congr rfl fun i _ => hf i

open Classical in
theorem nskCnt_eq_zero {n : ℕ} (P : Fin n → Prop) (f : ℕ → ℕ)
    (hf : ∀ i : Fin n, f i.val = if P i then 1 else 0) :
    nskCnt f n = 0 ↔ ∀ i, ¬ P i := by
  classical
  rw [nskCnt_eq_card P f hf, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp

theorem nskAcc_eq_sum (f : ℕ → ℕ) (g : ℕ → ℕ → ℕ) (hg : ∀ d acc, g d acc = acc + f d) (n : ℕ) :
    nskAcc g n = ∑ d ∈ Finset.range n, f d := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [nskAcc, hg, ih, Finset.sum_range_succ]

theorem nskAcc_eq_zero (f : ℕ → ℕ) (g : ℕ → ℕ → ℕ) (hg : ∀ d acc, g d acc = acc + f d) (n : ℕ) :
    nskAcc g n = 0 ↔ ∀ d < n, f d = 0 := by
  rw [nskAcc_eq_sum f g hg, Finset.sum_eq_zero_iff]
  simp

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersSelK4G2` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S4 `utest`: the erased mask is the union of the shells below `j`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate
  ThreeSumApsp

noncomputable section

theorem nsk_level_shell {U : UnitSpec} {q : Word U.n} {fp : Hist U.n} (hfp : U.fullPath q = some fp)
    (i : Fin U.n) : ∀ t, t ≤ U.L → i ∈ histLevel U.L fp t →
      ∃ d : Fin (U.L+1), d.val < t ∧ i ∈ U.shell q d := by
  intro t
  induction t with
  | zero =>
    intro _ hi
    obtain ⟨hmem, -⟩ := U.fullPath_spec hfp
    have h0 : histLevel U.L fp 0 = ∅ := by
      apply Finset.card_eq_zero.mp
      rw [U.histLevel_card' U.L le_rfl fp hmem 0 (Nat.zero_le _), U.hzero]
    rw [h0] at hi; simp at hi
  | succ t ih =>
    intro ht hi
    by_cases hit : i ∈ histLevel U.L fp t
    · obtain ⟨d, hd, hid⟩ := ih (by omega) hit
      exact ⟨d, by omega, hid⟩
    · refine ⟨⟨t, by omega⟩, by simp, ?_⟩
      rw [U.shell_eq hfp, if_pos (by simp; omega)]
      exact Finset.mem_sdiff.mpr ⟨hi, hit⟩

theorem nsk_erased_iff {U : UnitSpec} (A : UnitAct U) {q : Word U.n} {p : A.Pre}
    (hp : A.prefixIdx q = some p) (i : Fin U.n) :
    i ∈ A.erased p ↔ ∃ d : Fin (U.L+1), d.val < A.j ∧ i ∈ U.shell q d := by
  obtain ⟨fp, hfp⟩ := A.prefix_fullPath hp
  rw [A.erased_eq hp hfp]
  constructor
  · intro hi
    exact nsk_level_shell hfp i A.j A.hj hi
  · rintro ⟨d, hd, hid⟩
    exact U.shell_sub_level hfp d hd A.hj hid

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP2aInit` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P2a: the set-up (load, powers)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate H2q3s5

open Classical

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3s2aLoad_iends {σ : State} {r : Set ℤ} {u : ℕ} (a : ℕ → ℕ)
    (hS : Std lim) (hu : σ.loc 0 = u) (hsp : u + 8 ≤ lim.space)
    (hm : ∀ i, i < 8 → σ.mem (u+i) = (a i : ℤ)) (hl : ∀ i, i < 8 → ((u+i : ℕ) : ℤ) ∈ r) :
    IEnds lim P d h2q3s2aLoad σ r 60 fun σ' r' =>
      σ'.loc 2 = a 0 ∧ σ'.loc 3 = a 2 ∧ σ'.loc 4 = a 3 ∧ σ'.loc 5 = a 4 ∧ σ'.loc 6 = a 5 ∧
      σ'.loc 7 = a 6 ∧ σ'.loc 8 = a 7 ∧ σ'.loc 0 = u ∧ (∀ y, y ≠ 2 → y ≠ 3 → y ≠ 4 → y ≠ 5 → y ≠ 6 → y ≠ 7 → y ≠ 8 → σ'.loc y = σ.loc y) ∧
      σ'.mem = σ.mem ∧ r' = r := by
  have h100 := hS.const_le
  have cwS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (Nat.cast_le.mpr hx) hS.space_le
  unfold h2q3s2aLoad
  have e0 : IPR lim σ r (M (v 0)) ((a 0 : ℕ) : ℤ) :=
    IPR.load (IPR.var hu) (by omega) (by simpa using hm 0 (by omega)) (by simpa using hl 0 (by omega))
  refine IEnds.setI e0 (by simp [Expr.cost]) fun σ1 b1 o1 m1 => ?_
  have u1 : σ1.loc 0 = u := by rw [o1 0 (by decide)]; exact hu
  have m1' : σ1.mem = σ.mem := by rw [m1]
  have x2 : IPR lim σ1 r (M (v 0 +' k 2)) ((a 2 : ℕ) : ℤ) :=
    IPR.load (IPR.addN (IPR.var u1) (IPR.const (n := 2) (by omega)) (cwS _ (by omega))) (by omega)
      (by rw [m1']; exact hm 2 (by omega)) (by exact hl 2 (by omega))
  refine IEnds.setI x2 (by simp [Expr.cost]) fun σ2 b2 o2 m2 => ?_
  have u2 : σ2.loc 0 = u := by rw [o2 0 (by decide)]; exact u1
  have m2' : σ2.mem = σ.mem := by rw [m2, m1']
  have x3 : IPR lim σ2 r (M (v 0 +' k 3)) ((a 3 : ℕ) : ℤ) :=
    IPR.load (IPR.addN (IPR.var u2) (IPR.const (n := 3) (by omega)) (cwS _ (by omega))) (by omega)
      (by rw [m2']; exact hm 3 (by omega)) (by exact hl 3 (by omega))
  refine IEnds.setI x3 (by simp [Expr.cost]) fun σ3 b3 o3 m3 => ?_
  have u3 : σ3.loc 0 = u := by rw [o3 0 (by decide)]; exact u2
  have m3' : σ3.mem = σ.mem := by rw [m3, m2']
  have x4 : IPR lim σ3 r (M (v 0 +' k 4)) ((a 4 : ℕ) : ℤ) :=
    IPR.load (IPR.addN (IPR.var u3) (IPR.const (n := 4) (by omega)) (cwS _ (by omega))) (by omega)
      (by rw [m3']; exact hm 4 (by omega)) (by exact hl 4 (by omega))
  refine IEnds.setI x4 (by simp [Expr.cost]) fun σ4 b4 o4 m4 => ?_
  have u4 : σ4.loc 0 = u := by rw [o4 0 (by decide)]; exact u3
  have m4' : σ4.mem = σ.mem := by rw [m4, m3']
  have x5 : IPR lim σ4 r (M (v 0 +' k 5)) ((a 5 : ℕ) : ℤ) :=
    IPR.load (IPR.addN (IPR.var u4) (IPR.const (n := 5) (by omega)) (cwS _ (by omega))) (by omega)
      (by rw [m4']; exact hm 5 (by omega)) (by exact hl 5 (by omega))
  refine IEnds.setI x5 (by simp [Expr.cost]) fun σ5 b5 o5 m5 => ?_
  have u5 : σ5.loc 0 = u := by rw [o5 0 (by decide)]; exact u4
  have m5' : σ5.mem = σ.mem := by rw [m5, m4']
  have x6 : IPR lim σ5 r (M (v 0 +' k 6)) ((a 6 : ℕ) : ℤ) :=
    IPR.load (IPR.addN (IPR.var u5) (IPR.const (n := 6) (by omega)) (cwS _ (by omega))) (by omega)
      (by rw [m5']; exact hm 6 (by omega)) (by exact hl 6 (by omega))
  refine IEnds.setI x6 (by simp [Expr.cost]) fun σ6 b6 o6 m6 => ?_
  have u6 : σ6.loc 0 = u := by rw [o6 0 (by decide)]; exact u5
  have m6' : σ6.mem = σ.mem := by rw [m6, m5']
  have x7 : IPR lim σ6 r (M (v 0 +' k 7)) ((a 7 : ℕ) : ℤ) :=
    IPR.load (IPR.addN (IPR.var u6) (IPR.const (n := 7) (by omega)) (cwS _ (by omega))) (by omega)
      (by rw [m6']; exact hm 7 (by omega)) (by exact hl 7 (by omega))
  refine IEnds.setL x7 (by simp [Expr.cost]) fun σ7 b7 o7 m7 => ?_
  refine ⟨by rw [o7 2 (by decide), o6 2 (by decide), o5 2 (by decide), o4 2 (by decide), o3 2 (by decide), o2 2 (by decide)]; exact b1, by rw [o7 3 (by decide), o6 3 (by decide), o5 3 (by decide), o4 3 (by decide), o3 3 (by decide)]; exact b2, by rw [o7 4 (by decide), o6 4 (by decide), o5 4 (by decide), o4 4 (by decide)]; exact b3, by rw [o7 5 (by decide), o6 5 (by decide), o5 5 (by decide)]; exact b4, by rw [o7 6 (by decide), o6 6 (by decide)]; exact b5, by rw [o7 7 (by decide)]; exact b6, b7, by rw [o7 0 (by decide)]; exact u6, fun y h2 h3 h4 h5 h6 h7 h8 => by rw [o7 y h8, o6 y h7, o5 y h6, o4 y h5, o3 y h4, o2 y h3, o1 y h2], by rw [m7, m6'], rfl⟩

/-- A loop that iterates a register: `x ← f c`. -/
theorem h2q3s2a_iter_loop {σ : State} {r : Set ℤ} {n x b : ℕ} {e : Expr} (f : ℕ → ℕ)
    (hx13 : x ≠ 13) (hx2 : x ≠ 2) (hn : (n : ℤ) ≤ lim.word) (hb : e.cost + 1 ≤ b)
    (a2 : σ.loc 2 = n) (ax : σ.loc x = f 0)
    (hexp : ∀ (σ' : State) (c : ℕ), c < n → σ'.loc x = f c → IPR lim σ' r e (f (c+1))) :
    IEnds lim P d (Stmt.for 13 (v 2) (.set x e)) σ r (n*(b+8)+6) fun σ' r' =>
      σ'.loc x = f n ∧ (∀ y, y ≠ x → y ≠ 13 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r := by
  let I : ℕ → State → Set ℤ → Prop := fun c σ' r' =>
    σ'.loc x = f c ∧ (∀ y, y ≠ x → y ≠ 13 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r
  have hI : ∀ (c : ℕ) (σ' : State) (r' : Set ℤ) (z : ℤ), I c σ' r' →
      I c { σ' with loc := Function.update σ'.loc 13 z } r' := by
    rintro c σ' r' z ⟨h1, h2, h3, h4⟩
    refine ⟨?_, fun y hy h13 => ?_, h3, h4⟩
    · simp only [Function.update_apply]; rw [if_neg hx13]; exact h1
    · simp only [Function.update_apply]; rw [if_neg h13]; exact h2 y hy h13
  refine IEnds.for (i := 13) (hi := v 2) I n b (hI 0 σ r 0 ⟨ax, fun _ _ _ => rfl, rfl, rfl⟩) ?_ ?_ ?_ hn
    (by rw [show (v 2 : Expr).cost = 1 from rfl]; apply le_of_eq; ring)
  · rintro c σ' r' hc h13 ⟨h1, h2, h3, h4⟩
    subst h4
    refine (IEnds.setL (hexp σ' c hc h1) (by omega) fun σ'' g1 g2 g3 => ?_).mono le_rfl fun _ _ h => h
    refine ⟨by rw [g2 13 hx13.symm, h13], ?_⟩
    refine hI _ _ _ _ ⟨g1, fun y hy h13' => ?_, by rw [g3, h3], rfl⟩
    rw [g2 y hy, h2 y hy h13']
  · rintro σ' r' - ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, h3, h4⟩
  · rintro c σ' r' - h2 ⟨h1, h2', h3, h4⟩
    refine ⟨trivial, ?_, reads_reg rfl⟩
    simp only [Expr.val]
    rw [h2' 2 hx2.symm (by decide), a2]

theorem h2q3s2aPows_iends {σ : State} {r : Set ℤ} {n L : ℕ} (hS : Std lim)
    (a2 : σ.loc 2 = n) (a3 : σ.loc 3 = L) (hn : (n : ℤ) ≤ lim.word)
    (h5 : ((5^n : ℕ) : ℤ) ≤ lim.word) (h2 : ((2^(n+1) : ℕ) : ℤ) ≤ lim.word)
    (hL : ((L+3 : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d h2q3s2aPows σ r (2*(n*16+6)+40) fun σ' r' =>
      σ'.loc 9 = ((5^n : ℕ) : ℤ) ∧ σ'.loc 10 = ((2^n : ℕ) : ℤ) ∧ σ'.loc 11 = ((L+3 : ℕ) : ℤ) ∧
      σ'.loc 12 = ((L+2 : ℕ) : ℤ) ∧
      (∀ y, y ≠ 9 → y ≠ 10 → y ≠ 11 → y ≠ 12 → y ≠ 13 → σ'.loc y = σ.loc y) ∧
      σ'.mem = σ.mem ∧ r' = r := by
  have h100 := hS.const_le
  unfold h2q3s2aPows
  refine IEnds.setI (IPR.const (n := 1) (by omega)) (by simp [Expr.cost]) fun σ1 b1 o1 m1 => ?_
  have c2 : σ1.loc 2 = n := by rw [o1 2 (by decide)]; exact a2
  have hp5 : ∀ c, c ≤ n → ((5^c : ℕ) : ℤ) ≤ lim.word := fun c hc =>
    le_trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hc) h5
  have hp2 : ∀ c, c ≤ n → ((2^c : ℕ) : ℤ) ≤ lim.word := fun c hc =>
    le_trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (hc.trans (Nat.le_succ n))) h2
  refine IEnds.thenI (n*16+6) (h2q3s2a_iter_loop (σ := σ1) (r := r) (x := 9) (b := 8) (fun c => 5^c)
    (by decide) (by decide) hn (by simp [Expr.cost]) c2 (by rw [b1]; simp)
    (fun σ' c hc hx => ?_)) (by simp [Expr.cost]; omega) ?_
  · have := IPR.mulN (IPR.var hx : IPR lim σ' r (v 9) ((5^c : ℕ) : ℤ))
      (IPR.const (n := 5) (by omega) : IPR lim σ' r (k 5) ((5 : ℕ) : ℤ)) (by rw [← pow_succ]; exact hp5 _ hc)
    rw [← pow_succ] at this; exact this
  rintro σ2 r2 ⟨d9, d1, d2, d3⟩
  have d3' := d3.symm
  subst d3'
  refine IEnds.setI (IPR.const (n := 1) (by omega)) (by simp [Expr.cost]; omega) fun σ3 b3 o3 m3 => ?_
  have c2' : σ3.loc 2 = n := by rw [o3 2 (by decide), d1 2 (by decide) (by decide), o1 2 (by decide)]; exact a2
  refine IEnds.thenI (n*16+6) (h2q3s2a_iter_loop (σ := σ3) (r := r) (x := 10) (b := 8) (fun c => 2^c)
    (by decide) (by decide) hn (by simp [Expr.cost]) c2' (by rw [b3]; simp)
    (fun σ' c hc hx => ?_)) (by simp [Expr.cost]; omega) ?_
  · have := IPR.addN (IPR.var hx : IPR lim σ' r (v 10) ((2^c : ℕ) : ℤ))
      (IPR.var hx : IPR lim σ' r (v 10) ((2^c : ℕ) : ℤ)) (by rw [← two_mul, ← pow_succ']; exact hp2 _ (by omega))
    rw [← two_mul, ← pow_succ'] at this; exact this
  rintro σ4 r4 ⟨e10, e1, e2, e3⟩
  have e3' := e3.symm
  subst e3'
  have f3 : σ4.loc 3 = L := by
    rw [e1 3 (by decide) (by decide), o3 3 (by decide), d1 3 (by decide) (by decide), o1 3 (by decide)]; exact a3
  refine IEnds.setI (IPR.addN (IPR.var f3) (IPR.const (n := 3) (by omega)) hL) (by simp [Expr.cost]; omega)
    fun σ5 g5 p5 q5 => ?_
  have f3' : σ5.loc 3 = L := by rw [p5 3 (by decide)]; exact f3
  refine IEnds.setL (IPR.addN (IPR.var f3') (IPR.const (n := 2) (by omega)) (le_trans (by exact_mod_cast Nat.le_succ _) hL))
    (by simp [Expr.cost]; omega) fun σ6 g6 p6 q6 => ?_
  refine ⟨?_, ?_, ?_, g6, fun y h9 h10 h11 h12 h13 => ?_, ?_, rfl⟩
  · rw [p6 9 (by decide), p5 9 (by decide), e1 9 (by decide) (by decide), o3 9 (by decide), d9]
  · rw [p6 10 (by decide), p5 10 (by decide), e10]
  · rw [p6 11 (by decide), g5]
  · rw [p6 y h12, p5 y h11, e1 y h10 h13, o3 y h10, d1 y h9 h13, o1 y h9]
  · rw [q6, q5, e2, m3, d2, m1]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP2aP1` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P2a: pass 1 (the private masks)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

open Classical

noncomputable section

/-- The invariant of pass 1 before round `c`. -/
def h2q3s2aP1I (n wi lw : ℕ) (σ0 : State) (μ0 : ℕ → ℤ) (r0 : Set ℤ) (c : ℕ)
    (σ : State) (r : Set ℤ) : Prop :=
  σ.loc 1 = wi ∧ σ.loc 9 = ((5^n : ℕ) : ℤ) ∧ σ.loc 10 = ((2^n : ℕ) : ℤ) ∧ σ.loc 11 = lw ∧
  σ.loc 19 = ((wi + c*lw : ℕ) : ℤ) ∧ σ.loc 20 = ((wi + (c/5)*lw : ℕ) : ℤ) ∧
  σ.loc 21 = ((c % 5 : ℕ) : ℤ) ∧
  (∀ c', (c' < c ∨ c' = 0) → σ.mem (wi + c'*lw) = ((h2q3s2aQ n c' : ℕ) : ℤ) ∧
    ((wi + c'*lw : ℕ) : ℤ) ∈ r) ∧
  (∀ z, (z < wi ∨ wi + 5^n*lw ≤ z) → σ.mem z = μ0 z) ∧ r0 ⊆ r ∧
  (∀ y, y ≠ 13 → y ≠ 19 → y ≠ 20 → y ≠ 21 → y ≠ 31 → σ.loc y = σ0.loc y)

theorem h2q3s2aP1I_post {σ0 σ σ' : State} {r r' : Set ℤ} {n wi lw c : ℕ} {μ0 : ℕ → ℤ} {r0 : Set ℤ}
    (hlw : 1 ≤ lw) (hc : c < 5^n)
    (hI : h2q3s2aP1I n wi lw σ0 μ0 r0 c σ r)
    (b1 : σ'.loc 1 = wi) (b9 : σ'.loc 9 = ((5^n : ℕ) : ℤ)) (b10 : σ'.loc 10 = ((2^n : ℕ) : ℤ))
    (b11 : σ'.loc 11 = lw) (b19 : σ'.loc 19 = ((wi + (c+1)*lw : ℕ) : ℤ))
    (b20 : σ'.loc 20 = ((wi + ((c+1)/5)*lw : ℕ) : ℤ))
    (b21 : σ'.loc 21 = (((c+1) % 5 : ℕ) : ℤ))
    (hm : σ'.mem (wi + c*lw) = ((h2q3s2aQ n c : ℕ) : ℤ))
    (hmo : ∀ z, z ≠ wi + c*lw → σ'.mem z = σ.mem z)
    (hr : r' = insert ((wi + c*lw : ℕ) : ℤ) r)
    (bf : ∀ y, y ≠ 13 → y ≠ 19 → y ≠ 20 → y ≠ 21 → y ≠ 31 → σ'.loc y = σ.loc y) :
    h2q3s2aP1I n wi lw σ0 μ0 r0 (c+1) σ' r' := by
  obtain ⟨a1, a9, a10, a11, a19, a20, a21, aq, af, ar0, afr⟩ := hI
  have hlt : ∀ c', c' < c → c' * lw < c * lw := fun c' h => Nat.mul_lt_mul_of_pos_right h (by omega)
  have hcl : c * lw < 5^n * lw := Nat.mul_lt_mul_of_pos_right hc (by omega)
  refine ⟨b1, b9, b10, b11, b19, b20, b21, fun c' hc' => ?_, fun z hz => ?_, ?_, fun y h13 h19 h20 h21 h31 => ?_⟩
  · by_cases hcc : c' = c
    · subst hcc; exact ⟨hm, by rw [hr]; exact Set.mem_insert _ _⟩
    · have hc'' : c' < c ∨ c' = 0 := by omega
      have hne : wi + c'*lw ≠ wi + c*lw := by
        rcases hc'' with h | h
        · have := hlt c' h; omega
        · subst h
          have : 0 < c := by omega
          have := hlt 0 this; omega
      obtain ⟨q1, q2⟩ := aq c' hc''
      exact ⟨by rw [hmo _ hne]; exact q1, by rw [hr]; exact Set.mem_insert_of_mem _ q2⟩
  · rw [hmo z (by omega)]; exact af z hz
  · rw [hr]; exact ar0.trans (Set.subset_insert _ _)
  · rw [bf y h13 h19 h20 h21 h31]; exact afr y h13 h19 h20 h21 h31

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3s2aP1_round {σ0 σ : State} {r : Set ℤ} {n wi lw c : ℕ} {μ0 : ℕ → ℤ} {r0 : Set ℤ}
    (hS : Std lim) (hlw : 1 ≤ lw) (hsp : wi + 5^n*lw ≤ lim.space)
    (hw : ((2^(n+2) : ℕ) : ℤ) ≤ lim.word) (hc : c < 5^n)
    (hI : h2q3s2aP1I n wi lw σ0 μ0 r0 c σ r) :
    IEnds lim P d h2q3s2aP1Round σ r 60 fun σ' r' =>
      σ'.loc 13 = σ.loc 13 ∧ h2q3s2aP1I n wi lw σ0 μ0 r0 (c+1) σ' r' := by
  have h100 := hS.const_le
  have hI0 := hI
  obtain ⟨a1, a9, a10, a11, a19, a20, a21, aq, af, ar0, afr⟩ := hI
  have hQc := h2q3s2a_Q_rec n c (by simpa using hc)
  have hQa := h2q3s2a_Q_lt n (c/5)
  have hQ0 := h2q3s2a_Q_lt n c
  have hca : c/5 < c ∨ c/5 = 0 := by omega
  obtain ⟨aqv, aql⟩ := aq (c/5) (by omega)
  have hspc : wi + c*lw < lim.space := by
    have : c*lw < 5^n*lw := Nat.mul_lt_mul_of_pos_right hc (by omega)
    omega
  have hspa : wi + (c/5)*lw < lim.space := by
    have : (c/5)*lw ≤ c*lw := Nat.mul_le_mul_right _ (by omega)
    omega
  have hp2 : 2^(n+2) = 4*2^n := by ring
  have cw : ∀ t : ℕ, t ≤ 4*2^n → (t : ℤ) ≤ lim.word := fun t ht =>
    le_trans (by exact_mod_cast (ht.trans (by omega))) hw
  have cwS : ∀ t : ℕ, t ≤ lim.space → (t : ℤ) ≤ lim.word := fun t ht =>
    le_trans (Nat.cast_le.mpr ht) hS.space_le
  have hpos : 1 ≤ 2^n := Nat.one_le_two_pow
  have hlwN : lw ≤ lim.space := by
    have : lw ≤ 5^n*lw := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have hc1 : c*lw + lw ≤ 5^n*lw := by
    have := Nat.mul_le_mul_right lw (show c+1 ≤ 5^n from hc)
    rw [Nat.succ_mul] at this; exact this
  have hc5 : c + 1 ≤ lim.space := by
    have : 5^n ≤ 5^n*lw := Nat.le_mul_of_pos_right _ hlw
    omega
  set zq := (if c % 5 = 0 then 1 else 0 : ℕ) with hzq
  unfold h2q3s2aP1Round
  refine IEnds.setI (IPR.const (n := 0) (by omega)) (by simp [Expr.cost]) fun σ1 b31 o1 m1 => ?_
  have c19 : σ1.loc 19 = ((wi + c*lw : ℕ) : ℤ) := by rw [o1 19 (by decide)]; exact a19
  have c20 : σ1.loc 20 = ((wi + (c/5)*lw : ℕ) : ℤ) := by rw [o1 20 (by decide)]; exact a20
  have c21 : σ1.loc 21 = ((c % 5 : ℕ) : ℤ) := by rw [o1 21 (by decide)]; exact a21
  have c10 : σ1.loc 10 = ((2^n : ℕ) : ℤ) := by rw [o1 10 (by decide)]; exact a10
  have c11 : σ1.loc 11 = lw := by rw [o1 11 (by decide)]; exact a11
  refine IEnds.iteI (Q₁ := fun σ' r' => σ'.loc 31 = ((zq : ℕ) : ℤ) ∧ (∀ y, y ≠ 31 → σ'.loc y = σ1.loc y) ∧
      σ'.mem = σ1.mem ∧ r' = r) 8
    (ICR.eq (IPR.var c21) (IPR.const (n := 0) (by omega))) (fun h => ?_) (fun h => ?_)
    (by simp [Expr.cost]) fun σ2 r2 ⟨d31, d1, d2, d3⟩ => ?_
  · have : c % 5 = 0 := by exact_mod_cast h
    refine IEnds.setL (IPR.const (n := 1) (by omega)) (by simp [Expr.cost]) fun σ' e31 e1 e2 => ?_
    refine ⟨by rw [e31, hzq, if_pos this], e1, e2, rfl⟩
  · have : ¬ c % 5 = 0 := fun h' => h (by exact_mod_cast h')
    exact IEnds.skip ⟨by rw [b31, hzq, if_neg this], fun y _ => rfl, rfl, rfl⟩
  subst r2
  have e19 : σ2.loc 19 = ((wi + c*lw : ℕ) : ℤ) := by rw [d1 19 (by decide)]; exact c19
  have e20 : σ2.loc 20 = ((wi + (c/5)*lw : ℕ) : ℤ) := by rw [d1 20 (by decide)]; exact c20
  have e21 : σ2.loc 21 = ((c % 5 : ℕ) : ℤ) := by rw [d1 21 (by decide)]; exact c21
  have e10 : σ2.loc 10 = ((2^n : ℕ) : ℤ) := by rw [d1 10 (by decide)]; exact c10
  have e11 : σ2.loc 11 = lw := by rw [d1 11 (by decide)]; exact c11
  have hmem2 : σ2.mem = σ.mem := by rw [d2, m1]
  have e31 : σ2.loc 31 = ((zq : ℕ) : ℤ) := d31
  have hQcz : h2q3s2aQ n c + 2^n = zq + 2 * h2q3s2aQ n (c/5) := hQc
  have hexp : IPR lim σ2 r (((v 31 +' (k 2 *' M (v 20))) -' v 10)) ((h2q3s2aQ n c : ℕ) : ℤ) := by
    have h1 : IPR lim σ2 r (M (v 20)) ((h2q3s2aQ n (c/5) : ℕ) : ℤ) :=
      IPR.load (IPR.var e20) hspa (by rw [hmem2]; exact aqv) aql
    have h2 : IPR lim σ2 r (k 2 *' M (v 20)) ((2 * h2q3s2aQ n (c/5) : ℕ) : ℤ) :=
      IPR.mulN (IPR.const (n := 2) (by omega)) h1 (cw _ (by omega))
    have h3 : IPR lim σ2 r (v 31 +' (k 2 *' M (v 20))) ((zq + 2 * h2q3s2aQ n (c/5) : ℕ) : ℤ) :=
      IPR.addN (IPR.var e31) h2 (cw _ (by omega))
    have h4 := IPR.subN h3 (IPR.var e10) (by omega) (cw _ (by omega))
    refine h4.eq ?_
    congr 1; omega
  refine IEnds.storeI (b := wi + c*lw) (IPR.var e19) hexp hspc (by simp [Expr.cost])
    fun σ3 g1 g2 g3 => ?_
  have f19 : σ3.loc 19 = ((wi + c*lw : ℕ) : ℤ) := by rw [g1]; exact e19
  have f11 : σ3.loc 11 = lw := by rw [g1]; exact e11
  refine IEnds.setI (IPR.addN (IPR.var f19) (IPR.var f11) (cwS _ (by omega))) (by simp [Expr.cost])
    fun σ4 h1 h2 h3 => ?_
  have h19 : σ4.loc 19 = ((wi + (c+1)*lw : ℕ) : ℤ) := by
    rw [h1]; congr 1; ring
  have i21 : σ4.loc 21 = ((c % 5 : ℕ) : ℤ) := by rw [h2 21 (by decide), g1]; exact e21
  refine IEnds.setI (IPR.addN (IPR.var i21) (IPR.const (n := 1) (by omega)) (cwS _ (by omega)))
    (by simp [Expr.cost]) fun σ5 j1 j2 j3 => ?_
  have k21 : σ5.loc 21 = ((c % 5 + 1 : ℕ) : ℤ) := j1
  have k20 : σ5.loc 20 = ((wi + (c/5)*lw : ℕ) : ℤ) := by
    rw [j2 20 (by decide), h2 20 (by decide), g1]; exact e20
  have k19 : σ5.loc 19 = ((wi + (c+1)*lw : ℕ) : ℤ) := by rw [j2 19 (by decide)]; exact h19
  have k11 : σ5.loc 11 = lw := by rw [j2 11 (by decide), h2 11 (by decide), g1]; exact e11
  have kmem : σ5.mem = σ3.mem := by rw [j3, h3]
  have hmo : ∀ z, z ≠ wi + c*lw → σ5.mem z = σ.mem z := fun z hz => by
    rw [kmem, g3 z hz, hmem2]
  have hm : σ5.mem (wi + c*lw) = ((h2q3s2aQ n c : ℕ) : ℤ) := by rw [kmem, g2]
  have kf : ∀ y, y ≠ 13 → y ≠ 19 → y ≠ 20 → y ≠ 21 → y ≠ 31 → σ5.loc y = σ.loc y := by
    intro y y13 y19 y20 y21 y31
    rw [j2 y y21, h2 y y19, g1, d1 y y31, o1 y y31]
  have k13 : σ5.loc 13 = σ.loc 13 := by
    rw [j2 13 (by decide), h2 13 (by decide), g1, d1 13 (by decide), o1 13 (by decide)]
  have kpost : ∀ σ'' : State, σ''.loc 13 = σ5.loc 13 → σ''.loc 1 = wi → σ''.loc 9 = ((5^n : ℕ) : ℤ) →
      σ''.loc 10 = ((2^n : ℕ) : ℤ) → σ''.loc 11 = lw → σ''.loc 19 = ((wi + (c+1)*lw : ℕ) : ℤ) →
      σ''.loc 20 = ((wi + ((c+1)/5)*lw : ℕ) : ℤ) → σ''.loc 21 = (((c+1) % 5 : ℕ) : ℤ) →
      σ''.mem = σ5.mem → (∀ y, y ≠ 13 → y ≠ 19 → y ≠ 20 → y ≠ 21 → y ≠ 31 → σ''.loc y = σ5.loc y) →
      σ''.loc 13 = σ.loc 13 ∧ h2q3s2aP1I n wi lw σ0 μ0 r0 (c+1) σ'' (insert ((wi + c*lw : ℕ) : ℤ) r) := by
    intro σ'' q13 q1 q9 q10 q11 q19 q20 q21 qm qf
    refine ⟨by rw [q13, k13], ?_⟩
    refine h2q3s2aP1I_post hlw hc hI0 q1 q9 q10 q11 q19 q20 q21 (by rw [qm]; exact hm)
      (fun z hz => by rw [qm]; exact hmo z hz) rfl (fun y h13 h19 h20 h21 h31 => ?_)
    rw [qf y h13 h19 h20 h21 h31]; exact kf y h13 h19 h20 h21 h31
  have k1 : σ5.loc 1 = wi := by
    rw [j2 1 (by decide), h2 1 (by decide), g1, d1 1 (by decide), o1 1 (by decide)]; exact a1
  have k9 : σ5.loc 9 = ((5^n : ℕ) : ℤ) := by
    rw [j2 9 (by decide), h2 9 (by decide), g1, d1 9 (by decide), o1 9 (by decide)]; exact a9
  have k10 : σ5.loc 10 = ((2^n : ℕ) : ℤ) := by
    rw [j2 10 (by decide), h2 10 (by decide), g1]; exact e10
  have hcond : ICR lim σ5 (insert ((wi + c*lw : ℕ) : ℤ) r) (v 21 =' k 5)
      (((c % 5 + 1 : ℕ) : ℤ) = ((5 : ℕ) : ℤ)) := ICR.eq (IPR.var k21) (IPR.const (n := 5) (by omega))
  refine IEnds.iteL hcond (fun h => ?_) (fun h => ?_) (by simp [Expr.cost])
  · have h5 : c % 5 + 1 = 5 := by exact_mod_cast h
    have hdiv : (c+1)/5 = c/5 + 1 := by omega
    have hmod : (c+1) % 5 = 0 := by omega
    refine IEnds.setI (IPR.const (n := 0) (by omega)) (by simp [Expr.cost]) fun σ6 l1 l2 l3 => ?_
    have m20 : σ6.loc 20 = ((wi + (c/5)*lw : ℕ) : ℤ) := by rw [l2 20 (by decide)]; exact k20
    have m11 : σ6.loc 11 = lw := by rw [l2 11 (by decide)]; exact k11
    have hb : wi + (c/5)*lw + lw ≤ lim.space := by
      have := Nat.mul_le_mul_right lw (show c/5+1 ≤ 5^n by omega)
      rw [Nat.succ_mul] at this; omega
    refine IEnds.setL (IPR.addN (IPR.var m20) (IPR.var m11) (cwS _ hb)) (by simp [Expr.cost])
      fun σ7 n1 n2 n3 => ?_
    refine kpost σ7 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [n2 13 (by decide), l2 13 (by decide)]
    · rw [n2 1 (by decide), l2 1 (by decide)]; exact k1
    · rw [n2 9 (by decide), l2 9 (by decide)]; exact k9
    · rw [n2 10 (by decide), l2 10 (by decide)]; exact k10
    · rw [n2 11 (by decide)]; exact m11
    · rw [n2 19 (by decide), l2 19 (by decide)]; exact k19
    · rw [n1, hdiv]; congr 1; ring
    · rw [n2 21 (by decide), l1, hmod]
    · rw [n3, l3]
    · intro y y13 y19 y20 y21 y31
      rw [n2 y y20, l2 y y21]
  · have h5 : c % 5 + 1 ≠ 5 := fun h' => h (by exact_mod_cast h')
    have hdiv : (c+1)/5 = c/5 := by omega
    have hmod : (c+1) % 5 = c % 5 + 1 := by omega
    refine IEnds.skip (kpost σ5 rfl k1 k9 k10 k11 k19 ?_ ?_ rfl (fun _ _ _ _ _ _ => rfl))
    · rw [hdiv]; exact k20
    · rw [k21, hmod]

theorem h2q3s2aP1I_upd {σ0 σ : State} {r : Set ℤ} {n wi lw c : ℕ} {μ0 : ℕ → ℤ} {r0 : Set ℤ}
    (h : h2q3s2aP1I n wi lw σ0 μ0 r0 c σ r) (z : ℤ) :
    h2q3s2aP1I n wi lw σ0 μ0 r0 c { σ with loc := Function.update σ.loc 13 z } r := by
  obtain ⟨a1, a9, a10, a11, a19, a20, a21, aq, af, ar0, afr⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, aq, af, ar0, fun y h13 h19 h20 h21 h31 => ?_⟩
  all_goals simp only [Function.update_apply]
  · rw [if_neg (by decide)]; exact a1
  · rw [if_neg (by decide)]; exact a9
  · rw [if_neg (by decide)]; exact a10
  · rw [if_neg (by decide)]; exact a11
  · rw [if_neg (by decide)]; exact a19
  · rw [if_neg (by decide)]; exact a20
  · rw [if_neg (by decide)]; exact a21
  · rw [if_neg h13]; exact afr y h13 h19 h20 h21 h31

theorem h2q3s2aP1_loop {σ : State} {r : Set ℤ} {n wi lw : ℕ} {μ0 : ℕ → ℤ} {r0 : Set ℤ}
    (hS : Std lim) (hlw : 1 ≤ lw) (hsp : wi + 5^n*lw ≤ lim.space)
    (hw : ((2^(n+2) : ℕ) : ℤ) ≤ lim.word)
    (hI : h2q3s2aP1I n wi lw σ μ0 r0 0 σ r) :
    IEnds lim P d (Stmt.for 13 (v 9) h2q3s2aP1Round) σ r (68*5^n+6) fun σ' r' =>
      h2q3s2aP1I n wi lw σ μ0 r0 (5^n) σ' r' := by
  have hW : 5^n ≤ lim.space := by
    have : 5^n ≤ 5^n*lw := Nat.le_mul_of_pos_right _ hlw
    omega
  refine IEnds.for (i := 13) (hi := v 9) (fun c σ' r' => h2q3s2aP1I n wi lw σ μ0 r0 c σ' r') (5^n) 60
    (h2q3s2aP1I_upd hI 0) ?_ ?_ ?_ (le_trans (Nat.cast_le.mpr hW) hS.space_le)
    (by simp [Expr.cost]; omega)
  · rintro c σ' r' hc h13 hI'
    exact (h2q3s2aP1_round hS hlw hsp hw hc hI').mono le_rfl fun σ'' _ ⟨e13, h⟩ =>
      ⟨by rw [e13]; exact h13, h2q3s2aP1I_upd h _⟩
  · rintro σ' r' - h; exact h
  · rintro c σ' r' - - hI'
    exact ⟨trivial, by simpa [Expr.val] using hI'.2.1, reads_reg rfl⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP2aRun` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P2a: the two passes
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate H2q3s5

open Classical

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- Time of the two passes. -/
def h2q3s2aTRun (n L NL NJ : ℕ) : ℕ := 5^n*(h2q3s2aTE n L NL NJ + 8) + 68*5^n + 60

theorem h2q3s2aRun_iends (U : UnitSpec) (A : UnitAct U) {σ : State} {r : Set ℤ}
    {catL catJ top wi : ℕ} (hS : Std lim) (hw : (((2^(U.n+2) : ℕ)) : ℤ) ≤ lim.word)
    (hn : (U.n : ℤ) ≤ lim.word)
    (hD : h2q3s2aCatD U A catL catJ top σ.mem r) (htop : top ≤ wi)
    (hsp : wi + 5^U.n*(U.L+3) ≤ lim.space)
    (a1 : σ.loc 1 = wi) (a2 : σ.loc 2 = U.n) (a3 : σ.loc 3 = U.L) (a4 : σ.loc 4 = A.j)
    (a5 : σ.loc 5 = catJ) (a6 : σ.loc 6 = (U.catalog A.j).length)
    (a7 : σ.loc 7 = catL) (a8 : σ.loc 8 = (U.catalog U.L).length)
    (a9 : σ.loc 9 = ((5^U.n : ℕ) : ℤ)) (a10 : σ.loc 10 = ((2^U.n : ℕ) : ℤ))
    (a11 : σ.loc 11 = ((U.L + 3 : ℕ) : ℤ)) (a12 : σ.loc 12 = ((U.L + 2 : ℕ) : ℤ)) :
    IEnds lim P d (h2q3s2aPass1 ;; .set 19 (v 1) ;; Stmt.for 13 (v 9) h2q3s2aRound2) σ r
      (h2q3s2aTRun U.n U.L (U.catalog U.L).length (U.catalog A.j).length) fun σ' r' =>
      (∀ z, (z < wi ∨ wi + 5^U.n*(U.L+3) ≤ z) → σ'.mem z = σ.mem z) ∧ r ⊆ r' ∧
      ∀ q : Word U.n, Seg σ'.mem (wi + h2Q3WordCode q*(U.L+3)) (h2Q3SWiWords U A q) ∧
        ∀ y, y < U.L+3 → ((wi + h2Q3WordCode q*(U.L+3) + y : ℕ) : ℤ) ∈ r' := by
  have h100 := hS.const_le
  have cwS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (Nat.cast_le.mpr hx) hS.space_le
  have hw1 : (((2^(U.n+1) : ℕ)) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)) hw
  have hwn : ((2^U.n : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)) hw
  have hpos : 1 ≤ 2^U.n := Nat.one_le_two_pow
  have hW1 : 1 ≤ 5^U.n := Nat.one_le_pow _ _ (by norm_num)
  have hwi : wi < lim.space := by
    have : 1 ≤ 5^U.n*(U.L+3) := Nat.mul_pos hW1 (by omega)
    omega
  have hT0 : 68*5^U.n + 60 + 5^U.n*(h2q3s2aTE U.n U.L (U.catalog U.L).length (U.catalog A.j).length + 8)
      ≤ h2q3s2aTRun U.n U.L (U.catalog U.L).length (U.catalog A.j).length := by
    unfold h2q3s2aTRun; omega
  generalize h2q3s2aTRun U.n U.L (U.catalog U.L).length (U.catalog A.j).length = T at hT0 ⊢
  have hlw : 1 ≤ U.L + 3 := by omega
  have hf1 : 1 ≤ 5^U.n*(U.L+3) := Nat.mul_pos hW1 (by omega)
  refine IEnds.thenI (68*5^U.n+20)
    (Q₁ := fun σ' r' => h2q3s2aP1I U.n wi (U.L+3) σ σ.mem r (5^U.n) σ' r') ?_ (by omega) ?_
  · unfold h2q3s2aPass1
    have hv : IPR lim σ r (v 10 -' k 1) ((2^U.n - 1 : ℕ) : ℤ) :=
      IPR.subN (IPR.var a10) (IPR.const (n := 1) (by omega)) hpos hwn
    refine IEnds.storeI (T := 68*5^U.n+20) (b := wi) (IPR.var a1) hv hwi (by simp [Expr.cost] <;> omega)
      fun σ1 g1 g2 g3 => ?_
    have c1 : σ1.loc 1 = wi := by rw [g1]; exact a1
    refine IEnds.setI (IPR.var c1) (by simp [Expr.cost] <;> omega) fun σ2 b2 o2 m2 => ?_
    have c1' : σ2.loc 1 = wi := by rw [o2 1 (by decide)]; exact c1
    refine IEnds.setI (IPR.var c1') (by simp [Expr.cost] <;> omega) fun σ3 b3 o3 m3 => ?_
    refine IEnds.setI (IPR.const (n := 0) (by omega)) (by simp [Expr.cost] <;> omega) fun σ4 b4 o4 m4 => ?_
    have hmem : σ4.mem = σ1.mem := by rw [m4, m3, m2]
    have fr : ∀ y, y ≠ 19 → y ≠ 20 → y ≠ 21 → σ4.loc y = σ.loc y := fun y h19 h20 h21 => by
      rw [o4 y h21, o3 y h19, o2 y h20, g1]
    have hQ0 : σ4.mem wi = ((h2q3s2aQ U.n 0 : ℕ) : ℤ) := by
      rw [hmem, g2]
      have := h2q3s2a_Q_zero U.n
      have e : h2q3s2aQ U.n 0 = 2^U.n - 1 := by omega
      rw [e]
    have hI0 : h2q3s2aP1I U.n wi (U.L+3) σ4 σ.mem r 0 σ4 (insert (wi : ℤ) r) := by
      refine ⟨by rw [fr 1 (by decide) (by decide) (by decide)]; exact a1,
        by rw [fr 9 (by decide) (by decide) (by decide)]; exact a9,
        by rw [fr 10 (by decide) (by decide) (by decide)]; exact a10,
        by rw [fr 11 (by decide) (by decide) (by decide)]; exact a11,
        by rw [o4 19 (by decide), b3]; simp, by rw [o4 20 (by decide), o3 20 (by decide), b2]; simp,
        by simp [b4], fun c' hc' => ?_, fun z hz => ?_, Set.subset_insert _ _,
        fun y h13 h19 h20 h21 h31 => rfl⟩
      · have : c' = 0 := by omega
        subst this
        exact ⟨by simpa using hQ0, by simp⟩
      · rw [hmem, g3 z (by omega)]
    refine (h2q3s2aP1_loop (σ := σ4) (r := insert (wi : ℤ) r) (n := U.n) (wi := wi) (lw := U.L+3)
      (μ0 := σ.mem) (r0 := r) hS hlw hsp (by simpa using hw) hI0).mono (by simp [Expr.cost] <;> omega) fun σ' r' h => ?_
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, afr⟩ := h
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, fun y h13 h19 h20 h21 h31 => by
      rw [afr y h13 h19 h20 h21 h31, fr y h19 h20 h21]⟩
  rintro σ' r' ⟨b1, b9, b10, b11, b19, b20, b21, bq, bo, br, bfr⟩
  have hb : ∀ y, y ≠ 13 → y ≠ 19 → y ≠ 20 → y ≠ 21 → y ≠ 31 → σ'.loc y = σ.loc y := bfr
  have hD1 : h2q3s2aCatD U A catL catJ top σ'.mem r' :=
    h2q3s2aCatD_mono hD (fun y hy => bo y (Or.inl (by omega))) br
  refine IEnds.setI (IPR.var b1) (by simp [Expr.cost] <;> omega) fun σ'' g1 g2 g3 => ?_
  have hI : h2q3s2aP2I U A wi σ' r' 0 σ'' r' := by
    refine ⟨by rw [g1]; simp, by rw [g2 9 (by decide)]; exact b9, fun y h13 h14 h15 h16 h17 h18 h19 _ _ _ _ _ _ _ _ _ _ _ =>
      g2 y h19, fun q hq => absurd hq (Nat.not_lt_zero _), fun c' _ hc' => ?_, fun z _ => by rw [g3], Set.Subset.rfl⟩
    rw [g3]; exact bq c' (Or.inl hc')
  have rg : ∀ k, k ≠ 13 → k ≠ 19 → k ≠ 20 → k ≠ 21 → k ≠ 31 → σ'.loc k = σ.loc k := hb
  refine (h2q3s2aP2_loop U A (σ1 := σ') (σ := σ'') (r1 := r') (r := r') (catL := catL) (catJ := catJ)
    (top := top) (wi := wi) hS hw1 hn hD1 htop hsp
    (by rw [rg 2 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact a2)
    (by rw [rg 3 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact a3)
    (by rw [rg 4 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact a4)
    (by rw [rg 5 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact a5)
    (by rw [rg 6 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact a6)
    (by rw [rg 7 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact a7)
    (by rw [rg 8 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact a8)
    b10 b11
    (by rw [rg 12 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact a12) hI).mono
    (by simp [Expr.cost] <;> omega) ?_
  rintro σ3 r3 ⟨c19, c9, cf, cw, cq, co, cr⟩
  refine ⟨fun z hz => ?_, br.trans cr, fun q => cw q (h2q3s2a_code_lt q)⟩
  rw [co z hz]; exact bo z hz

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP2aTime` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P2a: the time bound
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

noncomputable section

theorem h2q3s2a_TE_le (n L NL NJ : ℕ) :
    h2q3s2aTE n L NL NJ + 8 ≤ 129*((NL+NJ+1)*(n+1)*(L+2)) := by
  unfold h2q3s2aTE
  have h1 : NL*(60*n+68) ≤ 34*(NL*((n+1)*(L+2))) := by
    have : 60*n+68 ≤ 34*((n+1)*(L+2)) := by nlinarith
    calc NL*(60*n+68) ≤ NL*(34*((n+1)*(L+2))) := Nat.mul_le_mul_left _ this
      _ = 34*(NL*((n+1)*(L+2))) := by ring
  have h2 : NJ*(30*L+88) ≤ 44*(NJ*((n+1)*(L+2))) := by
    have : 30*L+88 ≤ 44*((n+1)*(L+2)) := by nlinarith
    calc NJ*(30*L+88) ≤ NJ*(44*((n+1)*(L+2))) := Nat.mul_le_mul_left _ this
      _ = 44*(NJ*((n+1)*(L+2))) := by ring
  have h3 : 72*L+250+8 ≤ 129*((n+1)*(L+2)) := by nlinarith
  have e : (NL+NJ+1)*(n+1)*(L+2) = NL*((n+1)*(L+2)) + NJ*((n+1)*(L+2)) + (n+1)*(L+2) := by ring
  rw [e]
  omega

theorem h2q3s2a_time (n L NL NJ : ℕ) :
    60 + (2*(n*16+6)+40) + h2q3s2aTRun n L NL NJ ≤ 2000*(5^n*(NL+NJ+1)*(n+1)*(L+2)) := by
  unfold h2q3s2aTRun
  have hW : 1 ≤ 5^n := Nat.one_le_pow _ _ (by norm_num)
  have hn : n ≤ 5^n := (Nat.lt_pow_self (by norm_num : 1 < 5)).le
  have hTE := h2q3s2a_TE_le n L NL NJ
  set X := (NL+NJ+1)*(n+1)*(L+2) with hX
  have hX2 : 2 ≤ X := by
    have : 1 ≤ (NL+NJ+1)*(n+1) := Nat.mul_pos (by omega) (by omega)
    rw [hX]; nlinarith
  have e : 5^n*(NL+NJ+1)*(n+1)*(L+2) = 5^n*X := by rw [hX]; ring
  rw [e]
  have h1 : 5^n*(h2q3s2aTE n L NL NJ + 8) ≤ 5^n*(129*X) := Nat.mul_le_mul_left _ hTE
  have h2 : 5^n*(129*X) = 129*(5^n*X) := by ring
  have h3 : 5^n*1 ≤ 5^n*X := Nat.mul_le_mul_left _ (by omega)
  nlinarith

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP2aBody` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P2a: the body
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate H2q3s5

open Classical

noncomputable section

theorem h2q3s2a_unitWord_bounds (n L : ℕ) :
    2^(n+2) ≤ h2Q3SUnitWord n L ∧ n ≤ h2Q3SUnitWord n L ∧ 5^n ≤ h2Q3SUnitWord n L ∧
      L+3 ≤ h2Q3SUnitWord n L := by
  unfold h2Q3SUnitWord
  have hp : 1 ≤ (n+2)^(L+8) := Nat.one_le_pow _ _ (by omega)
  have hq : 2^(14*n+10) ≤ (n+2)^(L+8)*2^(14*n+10) := Nat.le_mul_of_pos_left _ (by omega)
  have h1 : 2^(n+2) ≤ 2^(14*n+10) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : n ≤ 2^(14*n+10) :=
    ((Nat.lt_two_pow_self (n := n)).le).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h3 : 5^n ≤ 2^(14*n+10) := by
    calc 5^n ≤ 8^n := Nat.pow_le_pow_left (by norm_num) n
      _ = 2^(3*n) := by rw [pow_mul]; norm_num
      _ ≤ 2^(14*n+10) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : L+3 ≤ (n+2)^(L+8)*2^(14*n+10) := by
    have a1 : L + 8 < 2^(L+8) := Nat.lt_two_pow_self
    have a2 : 2^(L+8) ≤ (n+2)^(L+8) := Nat.pow_le_pow_left (by omega) _
    have a3 : (n+2)^(L+8) ≤ (n+2)^(L+8)*2^(14*n+10) :=
      Nat.le_mul_of_pos_right _ (by positivity)
    omega
  refine ⟨?_, ?_, ?_, h4⟩ <;> omega

theorem h2q3s2a_ctx_get (U : UnitSpec) (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) {μ : ℕ → ℤ}
    {u catJ catL K tK tR : ℕ} (h : Seg μ u (h2Q3SCtxWords U A ρ catJ catL K tK tR)) :
    ∀ i, i < 8 → μ (u+i) =
      (([U.n, U.h, U.L, A.j, catJ, (U.catalog A.j).length, catL, (U.catalog U.L).length] :
        List ℕ).getD i 0 : ℕ) := by
  intro i hi
  have hl : i < (h2Q3SCtxWords U A ρ catJ catL K tK tR).length := by
    simp [h2Q3SCtxWords]; omega
  have := h i hl
  rw [this]
  interval_cases i <;> simp [h2Q3SCtxWords]

theorem h2q3s2a_catD (U : UnitSpec) (A : UnitAct U) {μ : ℕ → ℤ} {r : Set ℤ} {catJ catL top : ℕ}
    (hsJ : Seg μ catJ ((U.catalog A.j).flatMap (h2Q3HistWords U.L)))
    (hiJ : H2Q3SIn r 0 top catJ ((U.L+2)*(U.catalog A.j).length))
    (hsL : Seg μ catL ((U.catalog U.L).flatMap (h2Q3HistWords U.L)))
    (hiL : H2Q3SIn r 0 top catL ((U.L+2)*(U.catalog U.L).length)) :
    h2q3s2aCatD U A catL catJ top μ r := by
  refine ⟨fun i hi k hk => ⟨h2q3s2a_cat_get U.L μ catL _ hsL i hi k hk, ?_⟩,
    fun i hi k hk => ⟨h2q3s2a_cat_get U.L μ catJ _ hsJ i hi k hk, ?_⟩, hiL.2.1, hiJ.2.1⟩
  · have := hiL.2.2 ((i*(U.L+2)+k : ℕ) : ℤ) (by positivity) (by
      have h' := h2q3s2a_cell_lt (c := 0) hi hk (le_refl _)
      simp only [zero_add] at h'
      exact_mod_cast h')
    rw [show ((catL + i*(U.L+2) + k : ℕ) : ℤ) = (catL : ℤ) + ((i*(U.L+2)+k : ℕ) : ℤ) by push_cast; ring]
    exact this
  · have := hiJ.2.2 ((i*(U.L+2)+k : ℕ) : ℤ) (by positivity) (by
      have h' := h2q3s2a_cell_lt (c := 0) hi hk (le_refl _)
      simp only [zero_add] at h'
      exact_mod_cast h')
    rw [show ((catJ + i*(U.L+2) + k : ℕ) : ℤ) = (catJ : ℤ) + ((i*(U.L+2)+k : ℕ) : ℤ) by push_cast; ring]
    exact this

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3s2aBody_iends (U : UnitSpec) (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) {μ : ℕ → ℤ}
    {r : Set ℤ} {u top wi : ℕ} (hU : H2Q3SUnitLim U lim d 3) (hC : H2Q3SCtxAt U A ρ μ r u top)
    (htop : top ≤ wi) (hsp : wi + 5^U.n*(U.L+3) ≤ lim.space) :
    IEnds lim P d h2q3s2aBody ⟨frame [(u : ℤ), (wi : ℤ)], μ⟩ r
      (2000*(5^U.n*((U.catalog U.L).length+(U.catalog A.j).length+1)*(U.n+1)*(U.L+2)))
      fun σ' r' => SameOutside μ σ'.mem wi (5^U.n*(U.L+3)) ∧ r ⊆ r' ∧ H2Q3SWiAt U A σ'.mem r' wi := by
  obtain ⟨hS, -, hW⟩ := hU
  obtain ⟨b1, b2, b3, b4⟩ := h2q3s2a_unitWord_bounds U.n U.L
  have wb : ∀ x : ℕ, x ≤ h2Q3SUnitWord U.n U.L → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hW
  unfold H2Q3SCtxAt H2Q3SCtxRaw at hC
  obtain ⟨catJ, catL, hseg, hin, hsJ, hiJ, -, hsL, hiL, -⟩ := hC
  have hD := h2q3s2a_catD U A hsJ hiJ hsL hiL
  have hu8 : u + 8 ≤ lim.space := by
    have := hin.2.1
    unfold h2Q3SCtxW at this
    omega
  have hm8 := h2q3s2a_ctx_get U A ρ hseg
  have hl8 : ∀ i, i < 8 → ((u+i : ℕ) : ℤ) ∈ r := by
    intro i hi
    have := hin.2.2 (i : ℤ) (by omega) (by unfold h2Q3SCtxW; omega)
    simpa using this
  have htm := h2q3s2a_time U.n U.L (U.catalog U.L).length (U.catalog A.j).length
  unfold h2q3s2aBody
  refine IEnds.thenI 60 (h2q3s2aLoad_iends (P := P) (d := d) (σ := ⟨frame [(u : ℤ), (wi : ℤ)], μ⟩) (r := r)
    (u := u) (fun i => ([U.n, U.h, U.L, A.j, catJ, (U.catalog A.j).length, catL,
      (U.catalog U.L).length] : List ℕ).getD i 0) hS (by simp [frame]) hu8 hm8 hl8) (by omega) ?_
  rintro σ1 r1 ⟨l2, l3, l4, l5, l6, l7, l8, l0, lf, lm, lr⟩
  have lr' := lr.symm
  subst lr'
  have hmm : σ1.mem = μ := lm
  have hp2 : (((2^(U.n+2) : ℕ)) : ℤ) ≤ lim.word := wb _ b1
  have hp1 : (((2^(U.n+1) : ℕ)) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)) hp2
  refine IEnds.thenI (2*(U.n*16+6)+40) (h2q3s2aPows_iends (P := P) (d := d) (σ := σ1) (r := r)
    (n := U.n) (L := U.L) hS l2 l3 (wb _ b2) (wb _ b3) hp1 (wb _ b4)) (by omega) ?_
  rintro σ2 r2 ⟨m9, m10, m11, m12, mf, mm, mr⟩
  have mr' := mr.symm
  subst mr'
  have hmem : σ2.mem = μ := by rw [mm, hmm]
  have fr : ∀ y, y ≠ 9 → y ≠ 10 → y ≠ 11 → y ≠ 12 → y ≠ 13 → y ≠ 2 → y ≠ 3 → y ≠ 4 → y ≠ 5 → y ≠ 6 →
      y ≠ 7 → y ≠ 8 → σ2.loc y = (frame [(u : ℤ), (wi : ℤ)]) y := fun y h9 h10 h11 h12 h13 h2 h3 h4 h5 h6 h7 h8 => by
    rw [mf y h9 h10 h11 h12 h13]; exact lf y h2 h3 h4 h5 h6 h7 h8
  have g1 : σ2.loc 1 = wi := by
    rw [fr 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [frame]
  have g2 : σ2.loc 2 = U.n := by rw [mf 2 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact l2
  have g3 : σ2.loc 3 = U.L := by rw [mf 3 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact l3
  have g4 : σ2.loc 4 = A.j := by rw [mf 4 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact l4
  have g5 : σ2.loc 5 = catJ := by rw [mf 5 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact l5
  have g6 : σ2.loc 6 = (U.catalog A.j).length := by rw [mf 6 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact l6
  have g7 : σ2.loc 7 = catL := by rw [mf 7 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact l7
  have g8 : σ2.loc 8 = (U.catalog U.L).length := by rw [mf 8 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact l8
  have hD2 : h2q3s2aCatD U A catL catJ top σ2.mem r := by rw [hmem]; exact hD
  refine (h2q3s2aRun_iends U A (σ := σ2) (r := r) hS hp2 (wb _ b2) hD2 htop hsp g1 g2 g3 g4 g5 g6 g7 g8 m9 m10 m11 m12).mono
    (by omega) ?_
  rintro σ' r' ⟨ho, hr, hs⟩
  refine ⟨fun b hb => by rw [ho b hb, hmem], hr, fun q => ⟨(hs q).1, ?_⟩⟩
  have := h2q3s2a_span (r := r') (e := wi + h2Q3WordCode q*(U.L+3)) (L := U.L) (hs q).2
  simpa using this

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP2aPart` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P2a (`wiTab`): the part
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

/-- The part: the word-table body. -/
def h2q3s2aPart : H2Q3SPart 1 (fun A _ => A.wiTab) (fun _ _ => True) (H2Q3SWiSpec 2000) where
  lib := fun _ => [h2q3s2aBody]
  len := 1
  hlen := fun _ => rfl
  ent := fun _ => 0
  spec := by
    intro A P base hown hinst _
    have hA : A.wiTab = base := by simpa using hown 0
    have hP0 : P[A.wiTab]? = some h2q3s2aBody := by
      rw [hA]; simpa using hinst 0 (by simp)
    intro lim d U Ac ρ μ r u top wi hU hC _ htop hsp
    exact ⟨_, hP0, (h2q3s2aBody_iends U Ac ρ hU hC htop hsp).mono le_rfl fun σ' r' h => h⟩

/-- (P2a, M) The word table. -/
theorem h2Q3S_p2a_wi_done : type_of% @h2Q3S_p2a_wi :=
  ⟨2000, ⟨h2q3s2aPart⟩⟩

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2Q3S_p2a_wi_done

end

/-! ### merged from `FrontierH2_Q3_SamplesP7cOdo` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P7c: the class-code odometer

The digit `k` of `c` in base `B = nmax+1` is `c / B^k % B`. One pass of `h2q3s7cOdoStep` over
`k < K` with a carry turns the digits of `c` into those of `c+1` (also at the wrap-around).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

theorem h2q3s7c_div_carry (B c i : ℕ) (hB : 0 < B) (h : c % B^i = B^i-1) :
    (c+1)/B^i = c/B^i+1 := by
  have hP : 0 < B^i := pow_pos hB i
  have e := Nat.div_add_mod c (B^i)
  have : c+1 = B^i*(c/B^i+1) := by rw [h] at e; rw [Nat.mul_add, Nat.mul_one]; omega
  rw [this, Nat.mul_div_cancel_left _ hP]

theorem h2q3s7c_div_nocarry (B c i : ℕ) (hB : 0 < B) (h : c % B^i ≠ B^i-1) :
    (c+1)/B^i = c/B^i := by
  have hP : 0 < B^i := pow_pos hB i
  have e := Nat.div_add_mod c (B^i)
  have hm := Nat.mod_lt c hP
  have : c+1 = (c%B^i+1)+B^i*(c/B^i) := by omega
  rw [this, Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt (by omega), zero_add]

theorem h2q3s7c_mod_succ (B c i : ℕ) (hB : 0 < B) :
    c % B^(i+1) = B^(i+1)-1 ↔ c % B^i = B^i-1 ∧ c/B^i % B = B-1 := by
  have hP : 0 < B^i := pow_pos hB i
  have hm := Nat.mod_lt c hP
  have hq := Nat.mod_lt (c/B^i) hB
  rw [Nat.mod_pow_succ, pow_succ]
  generalize c % B^i = m at hm ⊢
  generalize c/B^i % B = q at hq ⊢
  generalize B^i = P at hP hm ⊢
  constructor
  · intro h
    rcases Nat.lt_or_ge q (B-1) with hq' | hq'
    · exfalso
      have : P*q+P ≤ P*(B-1) := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
      have h2 : P*(B-1)+P = P*B := by
        rw [← Nat.mul_succ]; congr 1; omega
      omega
    · have hq2 : q = B-1 := by omega
      subst hq2
      have h2 : P*(B-1)+P = P*B := by
        rw [← Nat.mul_succ]; congr 1; omega
      omega
  · rintro ⟨rfl, rfl⟩
    have h2 : P*(B-1)+P = P*B := by
      rw [← Nat.mul_succ]; congr 1; omega
    omega

/-- The digit `k` of `c+1`. -/
theorem h2q3s7c_digit_succ (B c i : ℕ) (hB : 0 < B) :
    (c+1)/B^i % B = if c % B^i = B^i-1 then (c/B^i % B+1) % B else c/B^i % B := by
  split_ifs with h
  · rw [h2q3s7c_div_carry B c i hB h]
    exact (Nat.mod_add_mod _ B 1).symm
  · rw [h2q3s7c_div_nocarry B c i hB h]

namespace H2q3s5

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The odometer pass (with the carry set first). -/
theorem h2q3s7c_odo {σ : State} {r : Set ℤ} {nmax dg K c : ℕ} (hS : Std lim)
    (h15 : σ.loc 15 = (nmax : ℤ)) (h21 : σ.loc 21 = (dg : ℤ)) (h35 : σ.loc 35 = (K : ℤ))
    (hK : dg+K ≤ lim.space) (hn : (nmax : ℤ) ≤ lim.word)
    (hD : ∀ e, e < K → σ.mem (dg+e) = ((c/(nmax+1)^e % (nmax+1) : ℕ) : ℤ) ∧ ((dg+e : ℕ) : ℤ) ∈ r) :
    IEnds lim P d (.set 30 (k 1) ;; Stmt.for 28 (v 35) h2q3s7cOdoStep) σ r (40*K+10) fun σ' r' =>
      (∀ y, y ≠ 28 → y ≠ 30 → σ'.loc y = σ.loc y) ∧ r ⊆ r' ∧
      (∀ e, e < K → σ'.mem (dg+e) = (((c+1)/(nmax+1)^e % (nmax+1) : ℕ) : ℤ) ∧
        ((dg+e : ℕ) : ℤ) ∈ r') ∧
      ∀ z, (z < dg ∨ dg+K ≤ z) → σ'.mem z = σ.mem z := by
  have hw := hS.const_le
  have hsp := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsp
  have hB : 0 < nmax+1 := by omega
  refine IEnds.setI (IPR.const (n := 1) (by omega)) (by simp [Expr.cost] <;> omega) fun σ1 a1 o1 m1 => ?_
  refine (IEnds.for (Q := fun σ' r' =>
      (∀ y, y ≠ 28 → y ≠ 30 → σ'.loc y = σ.loc y) ∧ r ⊆ r' ∧
      (∀ e, e < K → σ'.mem (dg+e) = (((c+1)/(nmax+1)^e % (nmax+1) : ℕ) : ℤ) ∧
        ((dg+e : ℕ) : ℤ) ∈ r') ∧
      ∀ z, (z < dg ∨ dg+K ≤ z) → σ'.mem z = σ.mem z)
    (fun j σ' r' => (∀ y, y ≠ 28 → y ≠ 30 → σ'.loc y = σ.loc y) ∧ r ⊆ r' ∧
      σ'.loc 30 = (if c % (nmax+1)^j = (nmax+1)^j-1 then 1 else 0) ∧
      (∀ e, e < j → σ'.mem (dg+e) = (((c+1)/(nmax+1)^e % (nmax+1) : ℕ) : ℤ)) ∧
      (∀ e, e < K → ((dg+e : ℕ) : ℤ) ∈ r') ∧
      (∀ e, j ≤ e → e < K → σ'.mem (dg+e) = ((c/(nmax+1)^e % (nmax+1) : ℕ) : ℤ)) ∧
      ∀ z, (z < dg ∨ dg+K ≤ z) → σ'.mem z = σ.mem z) K 30
    ⟨fun y h1 h2 => by simp [Function.update_apply, h1]; exact o1 y h2, subset_rfl,
      by simp [Function.update_apply, a1, Nat.mod_one], fun e he => by omega, fun e he => (hD e he).2,
      fun e _ he => by simp [m1]; exact (hD e he).1, fun z _ => by simp [m1]⟩ ?_ ?_ ?_
    (cS _ (by omega)) le_rfl).mono (by simp [Expr.cost] <;> omega) fun _ _ h => h
  · rintro j σ2 r2 hj h28 ⟨b1, b2, b3, b4, b5, b6, b7⟩
    have k21 : σ2.loc 21 = (dg : ℤ) := by rw [b1 21 (by decide) (by decide)]; exact h21
    have k15 : σ2.loc 15 = (nmax : ℤ) := by rw [b1 15 (by decide) (by decide)]; exact h15
    have hdig := h2q3s7c_digit_succ (nmax+1) c j hB
    have hsc := h2q3s7c_mod_succ (nmax+1) c j hB
    have hqB := Nat.mod_lt (c/(nmax+1)^j) hB
    have hA : IPR lim σ2 r2 (v 21 +' v 28) ((dg+j : ℕ) : ℤ) :=
      IPR.addN (IPR.var k21) (IPR.var h28) (cS _ (by omega))
    have hL : IPR lim σ2 r2 (M (v 21 +' v 28)) ((c/(nmax+1)^j % (nmax+1) : ℕ) : ℤ) :=
      IPR.load hA (by omega) (b6 j le_rfl hj) (b5 j hj)
    unfold h2q3s7cOdoStep
    refine IEnds.iteL (ICR.eq (IPR.var b3) (IPR.const (n := 1) (by omega))) (fun hc => ?_)
      (fun hc => ?_) (by simp [Expr.cost])
    · -- carry
      have hcar : c % (nmax+1)^j = (nmax+1)^j-1 := by
        by_contra hh; rw [if_neg hh] at hc; norm_num at hc
      rw [if_pos hcar] at hdig
      refine IEnds.iteL (ICR.eq hL (IPR.var k15)) (fun hz => ?_) (fun hz => ?_)
        (by simp [Expr.cost] <;> omega)
      · have hz' : c/(nmax+1)^j % (nmax+1) = nmax := by exact_mod_cast hz
        refine IEnds.storeL (b := dg+j) hA (IPR.const (n := 0) (by omega)) (by omega)
          (by simp [Expr.cost] <;> omega) fun σ3 l3 m3 o3 => ?_
        refine ⟨by rw [l3]; exact h28, fun y h1 h2 => ?_, fun z hz => Set.mem_insert_of_mem _ (b2 hz),
          ?_, fun e he => ?_, fun e he => Set.mem_insert_of_mem _ (b5 e he), fun e h1 h2 => ?_,
          fun z hz => ?_⟩
        · show Function.update σ3.loc 28 ((j : ℤ)+1) y = σ.loc y
          rw [Function.update_of_ne h1, l3]; exact b1 y h1 h2
        · show Function.update σ3.loc 28 ((j : ℤ)+1) 30 = _
          rw [Function.update_of_ne (by decide), l3, b3, if_pos hcar,
            if_pos (hsc.2 ⟨hcar, by rw [hz']; omega⟩)]
        · rcases Nat.lt_succ_iff_lt_or_eq.mp he with he | rfl
          · rw [o3 _ (by omega)]; exact b4 e he
          · rw [m3, hdig, hz', Nat.mod_self]
        · rw [o3 _ (by omega)]; exact b6 e (by omega) h2
        · rw [o3 _ (by omega)]; exact b7 z hz
      · have hz' : c/(nmax+1)^j % (nmax+1) ≠ nmax := fun h => hz (by rw [h])
        have hlt : c/(nmax+1)^j % (nmax+1)+1 ≤ nmax := by omega
        refine IEnds.storeI (b := dg+j) hA (IPR.addN hL (IPR.const (n := 1) (by omega))
          (le_trans (by exact_mod_cast hlt) hn)) (by omega) (by simp [Expr.cost] <;> omega)
          fun σ3 l3 m3 o3 => ?_
        refine IEnds.setL (IPR.const (n := 0) (by omega)) (by simp [Expr.cost] <;> omega)
          fun σ4 a4 o4 m4 => ?_
        refine ⟨by rw [o4 28 (by decide), l3]; exact h28, fun y h1 h2 => ?_,
          fun z hz => Set.mem_insert_of_mem _ (b2 hz), ?_, fun e he => ?_,
          fun e he => Set.mem_insert_of_mem _ (b5 e he), fun e h1 h2 => ?_, fun z hz => ?_⟩
        · show Function.update σ4.loc 28 ((j : ℤ)+1) y = σ.loc y
          rw [Function.update_of_ne h1, o4 y h2, l3]; exact b1 y h1 h2
        · show Function.update σ4.loc 28 ((j : ℤ)+1) 30 = _
          rw [Function.update_of_ne (by decide), a4,
            if_neg (fun h => hz' (by have := (hsc.1 h).2; omega))]
          rfl
        · show σ4.mem (dg+e) = _
          rw [m4]
          rcases Nat.lt_succ_iff_lt_or_eq.mp he with he | rfl
          · rw [o3 _ (by omega)]; exact b4 e he
          · rw [m3, hdig, Nat.mod_eq_of_lt (show c/(nmax+1)^e % (nmax+1)+1 < nmax+1 by omega)]
        · show σ4.mem (dg+e) = _
          rw [m4, o3 _ (by omega)]; exact b6 e (by omega) h2
        · show σ4.mem z = _
          rw [m4, o3 _ (by omega)]; exact b7 z hz
    · -- no carry
      have hcar : ¬ c % (nmax+1)^j = (nmax+1)^j-1 := by
        intro hh; rw [if_pos hh] at hc; exact hc rfl
      rw [if_neg hcar] at hdig
      refine IEnds.skip ⟨h28, fun y h1 h2 => ?_, b2, ?_, fun e he => ?_, b5, fun e h1 h2 => ?_, b7⟩
      · show Function.update σ2.loc 28 ((j : ℤ)+1) y = σ.loc y
        rw [Function.update_of_ne h1]; exact b1 y h1 h2
      · show Function.update σ2.loc 28 ((j : ℤ)+1) 30 = _
        rw [Function.update_of_ne (by decide), b3, if_neg hcar, if_neg (fun h => hcar (hsc.1 h).1)]
      · rcases Nat.lt_succ_iff_lt_or_eq.mp he with he | rfl
        · exact b4 e he
        · rw [b6 e le_rfl (by omega), hdig]
      · exact b6 e (by omega) h2
  · rintro σ2 r2 h28 ⟨b1, b2, -, b4, b5, -, b7⟩
    exact ⟨b1, b2, fun e he => ⟨b4 e he, b5 e he⟩, b7⟩
  · rintro j σ2 r2 - - ⟨b1, -⟩
    exact IPR.var (by rw [b1 35 (by decide) (by decide)]; exact h35)

end H2q3s5

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP7cCodeR` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P7c: one class code (`valid`, the units of a valid class, the odometer)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

section

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp} {hc : D.AnchorsCapped}
  {F T : ℕ}

/-- Cells of unit `j` of partition `τ` (`0` past `F`). -/
def h2q3s7cUC (G : H2MGeom D hc F T) (τ : Fin T) (j : ℕ) : ℕ :=
  if h : j < F then h2Q3SCellsU ((G.fam τ).U ⟨j, h⟩)+h2Q3SCtxW (G.fam τ).L else 0

/-- Time of unit `j` of partition `τ` (`0` past `F`). -/
def h2q3s7cTU (G : H2MGeom D hc F T) (c1 c2 : ℕ) (τ : Fin T) (j : ℕ) : ℕ :=
  if h : j < F then
    c1*((F+1)*((G.fam τ).L+2)+(((G.fam τ).U ⟨j, h⟩).n+((G.fam τ).U ⟨j, h⟩).L+2)^3)+
      c2*h2Q3SUW ((G.fam τ).U ⟨j, h⟩)+60
  else 0

theorem h2q3s7c_sum_mono (g : ℕ → ℕ) {a b : ℕ} (h : a ≤ b) :
    ∑ j ∈ Finset.range a, g j ≤ ∑ j ∈ Finset.range b, g j :=
  Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 h)

end

theorem h2q3s7c_blk {a b f F : ℕ} (hf : f < F) (h1 : b*F ≤ a*F+f) (h2 : a*F+f < b*F+F) : a = b := by
  rcases Nat.lt_trichotomy a b with h | h | h
  · have := Nat.mul_le_mul_right F (show a+1 ≤ b by omega); rw [Nat.succ_mul] at this; omega
  · exact h
  · have := Nat.mul_le_mul_right F (show b+1 ≤ a by omega); rw [Nat.succ_mul] at this; omega

namespace H2q3s5

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3s7c_coder {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {D : H2ADict x hp} {hc : D.AnchorsCapped} {F T : ℕ} {G : H2MGeom D hc F T} {sel : Sel C G}
    {E : H2q3s7cD} {A : H2Q3SAddr} {c1 c2 : ℕ} {σ : State} {r : Set ℤ} {bump code : ℕ}
    (hCl : H2Q3SClassSpec C c1 A P) (hUR : H2Q3SUnitRunSpec c2 A P)
    (hS : Std lim) (hdep : d+6 ≤ lim.depth) (eF : E.F = F) (eT : E.T = T) (hF0 : 0 < F)
    (τ : Fin T) (eL : (G.fam τ).L = E.L) (enm : (G.fam τ).nmax = E.nmax) (hcode : code < E.NC)
    (hG : H2Q3SGlobAt C G sel E.NC σ.mem r E.fr E.dg)
    (hdg : ∀ e, e < F*(E.L+1) → σ.mem (E.dg+e) = ((code/(E.nmax+1)^e % (E.nmax+1) : ℕ) : ℤ) ∧
      ((E.dg+e : ℕ) : ℤ) ∈ r)
    (hUW : ((h2Q3SUnitWord (h2QSites x hp) (G.fam τ).L : ℕ) : ℤ) ≤ lim.word)
    (hOW : ((h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) (G.fam τ).L : ℕ) : ℤ) ≤ lim.word)
    (hnS : ∀ f, ((G.fam τ).U f).n ≤ h2QSites x hp)
    (hsum : ((∑ f : Fin F, (((G.fam τ).U f).n+1) : ℕ) : ℤ) ≤ lim.word)
    (hR : E.Regs σ.loc) (h24 : σ.loc 24 = (bump : ℤ)) (h25 : σ.loc 25 = (τ.val : ℤ))
    (h26 : σ.loc 26 = (code : ℤ)) (h35 : σ.loc 35 = ((F*(E.L+1) : ℕ) : ℤ))
    (hb : E.top ≤ bump)
    (hbs : bump+∑ j ∈ Finset.range F, h2q3s7cUC G τ j ≤ lim.space)
    (hD : H2q3s7cDone C G sel E.NC E.smpTab E.top ((τ.val*E.NC+code)*F) σ.mem r bump) :
    IEnds lim P d (h2q3s7cCode A.valid A.ctx A.unitRun) σ r
      (c1*((F+1)*((G.fam τ).L+2))+∑ j ∈ Finset.range F, (h2q3s7cTU G c1 c2 τ j+8)+40*(F*(E.L+1))+40)
      fun σ' r' =>
      ∃ bump' : ℕ, (∀ y, y ≠ 24 → y ≠ 27 → y ≠ 28 → y ≠ 30 → y ≠ 31 → y ≠ 32 → y ≠ 33 → y ≠ 34 →
          y ≠ 37 → σ'.loc y = σ.loc y) ∧
        σ'.loc 24 = (bump' : ℤ) ∧ bump ≤ bump' ∧
        bump' ≤ bump+∑ j ∈ Finset.range F, h2q3s7cUC G τ j ∧ r ⊆ r' ∧
        (∀ z, z < bump → (z < E.dg ∨ E.dg+F*(E.L+1) ≤ z) →
          (z < E.smpTab+(τ.val*E.NC+code)*F ∨ E.smpTab+(τ.val*E.NC+code)*F+F ≤ z) →
          σ'.mem z = σ.mem z) ∧
        (∀ e, e < F*(E.L+1) → σ'.mem (E.dg+e) = (((code+1)/(E.nmax+1)^e % (E.nmax+1) : ℕ) : ℤ) ∧
          ((E.dg+e : ℕ) : ℤ) ∈ r') ∧
        H2q3s7cDone C G sel E.NC E.smpTab E.top ((τ.val*E.NC+code)*F+F) σ'.mem r' bump' := by
  have hw := hS.const_le
  have hsp := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsp
  have hT1 : 1 ≤ T := by have := τ.isLt; omega
  have hK : F*(E.L+1) ≤ E.T*E.F*E.L+E.T*E.F := by
    rw [eT, eF]
    have := Nat.mul_le_mul_right (F*(E.L+1)) hT1
    nlinarith
  have hsm : E.smpTab = E.dg+E.T*E.F*E.L+E.T*E.F := rfl
  have hTop : E.top = E.smpTab+E.T*E.F*E.NC := rfl
  have hspace : E.top ≤ lim.space := by
    have := Nat.zero_le (∑ j ∈ Finset.range F, h2q3s7cUC G τ j); omega
  have hGt : H2Q3SGlobAt C G sel E.NC σ.mem r E.fr E.top :=
    h2q3s7c_globAt_frame C hG (fun _ _ => rfl) subset_rfl (by omega)
  have hdgC : ∀ (f : Fin F) (dd : Fin ((G.fam τ).L+1)),
      σ.mem (E.dg+f.val*((G.fam τ).L+1)+dd.val) = ((h2Q3ClsOf (G.fam τ) code f dd : ℕ) : ℤ) := by
    intro f dd
    have hfd : f.val*(E.L+1)+dd.val < F*(E.L+1) := by
      have := h2q3_idx_lt f.isLt (show dd.val < E.L+1 by have := dd.isLt; omega); exact this
    have e1 : E.dg+f.val*((G.fam τ).L+1)+dd.val = E.dg+(f.val*(E.L+1)+dd.val) := by
      generalize dd.val = dv; rw [eL, Nat.add_assoc]
    rw [e1, (hdg _ hfd).1]
    simp only [h2Q3ClsOf, eL, enm]
  have hdgIn : H2Q3SIn r 0 E.top E.dg (F*((G.fam τ).L+1)) := by
    refine ⟨Nat.zero_le _, by rw [eL]; omega, fun i h0 hi => ?_⟩
    have hi' : i.toNat < F*(E.L+1) := by rw [eL] at hi; omega
    have := (hdg i.toNat hi').2
    rw [show (E.dg : ℤ)+i = ((E.dg+i.toNat : ℕ) : ℤ) by push_cast; omega]; exact this
  have l2 := hR.get 2 (z := E.fr) (by decide) rfl
  have l21 := hR.get 21 (z := E.dg) (by decide) rfl
  have l12 := hR.get 12 (z := E.F) (by decide) rfl
  have l15 := hR.get 15 (z := E.nmax) (by decide) rfl
  -- valid
  have hv := (hCl lim (d+1) D hc G sel E.NC σ.mem r E.fr E.top τ code E.dg hGt hspace hcode hdgC hdgIn
    hS (by omega) hUW hOW hnS hsum).1
  unfold h2q3s7cCode
  refine IEnds.callI hv (.cons (IPR.var l2) (.cons (IPR.var h25) (.cons (IPR.var h26)
    (.cons (IPR.var l21) .nil)))) (by omega)
    (by simp only [List.map_cons, List.map_nil, Expr.cost, List.sum_cons, List.sum_nil]; omega) ?_
  rintro ret μ1 r1 ⟨hiff, h01, hμ1, hr1⟩ σ1 a1 o1 m1
  subst hμ1
  have q1 : ∀ y, y ≠ 31 → σ1.loc y = σ.loc y := o1
  have hsumF := h2q3s7c_sum_mono (h2q3s7cUC G τ) (le_refl F)
  -- the common postcondition of both branches
  refine IEnds.iteI (Q₁ := fun σ' r' => ∃ bump' : ℕ,
      (∀ y, y ≠ 24 → y ≠ 27 → y ≠ 32 → y ≠ 33 → y ≠ 34 → y ≠ 37 → σ'.loc y = σ1.loc y) ∧
      σ'.loc 24 = (bump' : ℤ) ∧ bump ≤ bump' ∧ bump' ≤ bump+∑ j ∈ Finset.range F, h2q3s7cUC G τ j ∧
      r1 ⊆ r' ∧
      (∀ z, z < bump → (z < E.smpTab+(τ.val*E.NC+code)*F ∨ E.smpTab+(τ.val*E.NC+code)*F+F ≤ z) →
        σ'.mem z = σ.mem z) ∧
      H2q3s7cDone C G sel E.NC E.smpTab E.top ((τ.val*E.NC+code)*F+F) σ'.mem r' bump')
    (∑ j ∈ Finset.range F, (h2q3s7cTU G c1 c2 τ j+8)+6)
    (ICR.eq (IPR.var a1) (IPR.const (n := 1) (by omega))) (fun ht => ?_) (fun ht => ?_)
    (by simp [Expr.cost]; omega) ?_
  · -- the units
    have hval : (G.fam τ).ValidCls D.anchor (h2Q3ClsOf (G.fam τ) code) := hiff.1 (by exact_mod_cast ht)
    have hsK : E.dg+F*(E.L+1) ≤ E.smpTab+(τ.val*E.NC+code)*F := by omega
    have hFK : F ≤ F*(E.L+1) := Nat.le_mul_of_pos_right _ (by omega)
    have hkF : (τ.val*E.NC+code)*F+F ≤ E.T*E.F*E.NC := by
      have := Nat.mul_le_mul_right F (h2q3_idx_lt τ.isLt hcode)
      rw [Nat.succ_mul] at this
      rw [eT, eF, show T*F*E.NC = T*E.NC*F by ring]; exact this
    refine IEnds.forVar (Q := fun σ' r' => ∃ bump' : ℕ,
        (∀ y, y ≠ 24 → y ≠ 27 → y ≠ 32 → y ≠ 33 → y ≠ 34 → y ≠ 37 → σ'.loc y = σ1.loc y) ∧
        σ'.loc 24 = (bump' : ℤ) ∧ bump ≤ bump' ∧ bump' ≤ bump+∑ j ∈ Finset.range F, h2q3s7cUC G τ j ∧
        r1 ⊆ r' ∧
        (∀ z, z < bump → (z < E.smpTab+(τ.val*E.NC+code)*F ∨ E.smpTab+(τ.val*E.NC+code)*F+F ≤ z) →
          σ'.mem z = σ.mem z) ∧
        H2q3s7cDone C G sel E.NC E.smpTab E.top ((τ.val*E.NC+code)*F+F) σ'.mem r' bump')
      (fun j σ' r' => ∃ bj : ℕ,
        (∀ y, y ≠ 24 → y ≠ 27 → y ≠ 32 → y ≠ 33 → y ≠ 34 → y ≠ 37 → σ'.loc y = σ1.loc y) ∧
        σ'.loc 24 = (bj : ℤ) ∧ bump ≤ bj ∧ bj ≤ bump+∑ i ∈ Finset.range j, h2q3s7cUC G τ i ∧
        r1 ⊆ r' ∧
        (∀ z, z < bump → (z < E.smpTab+(τ.val*E.NC+code)*F ∨ E.smpTab+(τ.val*E.NC+code)*F+j ≤ z) →
          σ'.mem z = σ.mem z) ∧
        H2q3s7cDone C G sel E.NC E.smpTab E.top ((τ.val*E.NC+code)*F+j) σ'.mem r' bj)
      F (h2q3s7cTU G c1 c2 τ)
      ⟨bump, fun y h1 h2 _ _ _ _ => by simp [Function.update_apply, h2],
        by simp [Function.update_apply]; rw [q1 24 (by decide)]; exact h24, le_rfl, by simp,
        subset_rfl, fun z _ _ => by simp [m1], by simp [m1]; exact hD.frame (fun _ _ _ => rfl) (fun _ _ => rfl) hr1 le_rfl⟩
      ?_ ?_ ?_ (cS _ (by omega)) (by
        simp only [Expr.cost]
        rw [show ∑ j ∈ Finset.range F, (1+h2q3s7cTU G c1 c2 τ j+7) =
          ∑ j ∈ Finset.range F, (h2q3s7cTU G c1 c2 τ j+8) from Finset.sum_congr rfl fun j _ => by ring])
    · rintro j σ' r' hj h27 ⟨bj, b1, b2, b3, b4, b5, b6, b7⟩
      have gl : ∀ y, y < 24 → σ'.loc y = σ.loc y := fun y hy => by
        rw [b1 y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), q1 y (by omega)]
      have hR' : E.Regs σ'.loc := hR.frame gl
      have hlow : ∀ z, z < E.smpTab+(τ.val*E.NC+code)*F → σ'.mem z = σ.mem z := fun z hz =>
        b6 z (by omega) (Or.inl hz)
      have hG' : H2Q3SGlobAt C G sel E.NC σ'.mem r' E.fr E.top :=
        h2q3s7c_globAt_frame C hG (fun z hz => hlow z (by omega)) (hr1.trans b5) (by omega)
      have hdg' : ∀ (f : Fin F) (dd : Fin ((G.fam τ).L+1)),
          σ'.mem (E.dg+f.val*((G.fam τ).L+1)+dd.val) = ((h2Q3ClsOf (G.fam τ) code f dd : ℕ) : ℤ) := by
        intro f dd
        have hfd : E.dg+f.val*((G.fam τ).L+1)+dd.val < E.smpTab+(τ.val*E.NC+code)*F := by
          have h1 := h2q3_idx_lt f.isLt dd.isLt
          have h2 : F*((G.fam τ).L+1) = F*(E.L+1) := by rw [eL]
          omega
        rw [hlow _ hfd]; exact hdgC f dd
      have hUCj : h2q3s7cUC G τ j = h2Q3SCellsU ((G.fam τ).U ⟨j, hj⟩)+h2Q3SCtxW E.L := by
        simp [h2q3s7cUC, hj, eL]
      have hsj := h2q3s7c_sum_mono (h2q3s7cUC G τ) (show j+1 ≤ F by omega)
      rw [Finset.sum_range_succ] at hsj
      refine (h2q3s7c_unit hCl hUR hS hdep eF eT τ eL hcode hval ⟨j, hj⟩ hG' hdg'
        (h2q3s7c_in_mono hdgIn (hr1.trans b5) le_rfl) hUW hOW hnS hsum hR' b2
        (by rw [b1 25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          q1 25 (by decide)]; exact h25)
        (by rw [b1 26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          q1 26 (by decide)]; exact h26) h27 (by omega) (by omega) b7).mono
        (le_of_eq (by simp [h2q3s7cTU, hj])) ?_
      rintro σ'' r'' ⟨b', l', h24', hb1, hb2, hsub, hsame, hDone⟩
      refine ⟨by rw [l' 27 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h27, b',
        fun y h1 h2 h3 h4 h5 h6 => ?_, by simp [Function.update_apply]; exact h24', by omega,
        by rw [Finset.sum_range_succ]; omega, b5.trans hsub, fun z hz1 hz2 => ?_, hDone⟩
      · simp [Function.update_apply, h2]
        rw [l' y h1 h3 h4 h5 h6]; exact b1 y h1 h2 h3 h4 h5 h6
      · show σ''.mem z = σ.mem z
        have hz3 : z < bj := by omega
        have hz4 : z ≠ E.smpTab+((τ.val*E.NC+code)*F+j) := by omega
        rw [hsame z hz3 hz4]; exact b6 z hz1 (by omega)
    · rintro σ' r' h27 ⟨bj, b1, b2, b3, b4, b5, b6, b7⟩
      exact ⟨bj, b1, b2, b3, b4, b5, b6, b7⟩
    · rintro j σ' r' - - ⟨bj, b1, -⟩
      exact IPR.var (by
        rw [b1 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          q1 12 (by decide), l12, eF])
  · -- an invalid code
    have hval : ¬ (G.fam τ).ValidCls D.anchor (h2Q3ClsOf (G.fam τ) code) := fun h =>
      ht (by have := hiff.2 h; exact_mod_cast this)
    refine IEnds.skip ⟨bump, fun y _ _ _ _ _ _ => rfl, by rw [q1 24 (by decide)]; exact h24, le_rfl,
      by omega, subset_rfl, fun z _ _ => by rw [m1], fun τ' c' hv' f' hk' => ?_⟩
    rw [m1]
    rcases Nat.lt_or_ge ((τ'.val*E.NC+h2Q3ClsCode (G.fam τ') c')*F+f'.val) ((τ.val*E.NC+code)*F)
      with hlt | hge
    · exact (hD τ' c' hv' f' hlt).frame (fun _ _ _ => rfl) rfl hr1 le_rfl
    · exfalso
      have e1 := h2q3s7c_blk f'.isLt hge hk'
      have hc' := h2q3s7c_glob_code hG τ' c'
      obtain ⟨e3, e4⟩ := h2q3s7c_idx_inj hc' hcode e1
      obtain rfl : τ' = τ := Fin.ext e3
      have hcls : c' = h2Q3ClsOf (G.fam τ') code := by rw [← e4, h2Q3S_clsOf_code_done]
      subst hcls
      exact hval hv'
  -- the odometer
  rintro σ2 r2 ⟨bump', b1, b2, b3, b4, b5, b6, b7⟩
  have k15 : σ2.loc 15 = (E.nmax : ℤ) := by
    rw [b1 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), q1 15 (by decide)]
    exact l15
  have k21 : σ2.loc 21 = (E.dg : ℤ) := by
    rw [b1 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), q1 21 (by decide)]
    exact l21
  have k35 : σ2.loc 35 = ((F*(E.L+1) : ℕ) : ℤ) := by
    rw [b1 35 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), q1 35 (by decide)]
    exact h35
  have hsp2 : E.smpTab+(τ.val*E.NC+code)*F ≥ E.dg+F*(E.L+1) := by omega
  have hnw : (E.nmax : ℤ) ≤ lim.word := by
    obtain ⟨L', nmax', -, -, -, -, -, -, hfam, hNC, -⟩ := hG
    have e1 : nmax' = E.nmax := by rw [← (hfam τ).2, enm]
    have e2 : L' = E.L := by rw [← (hfam τ).1, eL]
    have hF1 : 1 ≤ F := by omega
    have h1 : E.nmax+1 ≤ E.NC := by
      rw [hNC, e1, e2]; exact Nat.le_self_pow (by positivity) _
    have h2 : E.NC ≤ E.T*E.F*E.NC := Nat.le_mul_of_pos_left _ (by rw [eT, eF]; positivity)
    exact cS _ (by omega)
  refine (h2q3s7c_odo (c := code) hS k15 k21 k35 (by omega) hnw fun e he => ⟨?_, b5 (hr1 (hdg e he).2)⟩).mono
    (by simp [Expr.cost]; omega) ?_
  · rw [b6 _ (by omega) (Or.inl (by omega))]; exact (hdg e he).1
  rintro σ3 r3 ⟨c1', c2', c3', c4'⟩
  refine ⟨bump', fun y h1 h2 h3 h4 h5 h6 h7 h8 h9 => ?_, by rw [c1' 24 (by decide) (by decide)]; exact b2,
    b3, b4, fun z hz => c2' (b5 (hr1 hz)), fun z hz1 hz2 hz3 => ?_, c3', ?_⟩
  · rw [c1' y h3 h4, b1 y h1 h2 h6 h7 h8 h9, q1 y h5]
  · rw [c4' z hz2]; exact b6 z hz1 hz3
  · refine b7.frame (fun z hz _ => c4' z (Or.inr (by omega))) (fun i _ => c4' _ (Or.inr (by omega)))
      c2' le_rfl

end H2q3s5

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP7cTauR` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P7c: one partition (`dg` reset, all class codes)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

namespace H2q3s5

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3s7c_taur {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {D : H2ADict x hp} {hc : D.AnchorsCapped} {F T : ℕ} {G : H2MGeom D hc F T} {sel : Sel C G}
    {E : H2q3s7cD} {A : H2Q3SAddr} {c1 c2 : ℕ} {σ : State} {r : Set ℤ} {bump : ℕ}
    (hCl : H2Q3SClassSpec C c1 A P) (hUR : H2Q3SUnitRunSpec c2 A P)
    (hS : Std lim) (hdep : d+6 ≤ lim.depth) (eF : E.F = F) (eT : E.T = T) (hF0 : 0 < F)
    (τ : Fin T) (eL : (G.fam τ).L = E.L) (enm : (G.fam τ).nmax = E.nmax)
    (hG : H2Q3SGlobAt C G sel E.NC σ.mem r E.fr E.dg)
    (hUW : ((h2Q3SUnitWord (h2QSites x hp) (G.fam τ).L : ℕ) : ℤ) ≤ lim.word)
    (hOW : ((h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) (G.fam τ).L : ℕ) : ℤ) ≤ lim.word)
    (hnS : ∀ f, ((G.fam τ).U f).n ≤ h2QSites x hp)
    (hsum : ((∑ f : Fin F, (((G.fam τ).U f).n+1) : ℕ) : ℤ) ≤ lim.word)
    (hR : E.Regs σ.loc) (h24 : σ.loc 24 = (bump : ℤ)) (h25 : σ.loc 25 = (τ.val : ℤ))
    (hb : E.top ≤ bump)
    (hbs : bump+E.NC*∑ j ∈ Finset.range F, h2q3s7cUC G τ j ≤ lim.space)
    (hD : H2q3s7cDone C G sel E.NC E.smpTab E.top (τ.val*E.NC*F) σ.mem r bump) :
    IEnds lim P d (h2q3s7cTau A.valid A.ctx A.unitRun) σ r
      (13*(F*(E.L+1))+E.NC*(c1*((F+1)*((G.fam τ).L+2))+
        ∑ j ∈ Finset.range F, (h2q3s7cTU G c1 c2 τ j+8)+40*(F*(E.L+1))+48)+20)
      fun σ' r' =>
      ∃ bump' : ℕ, (∀ y, (y < 24 ∨ y = 25) → σ'.loc y = σ.loc y) ∧
        σ'.loc 24 = (bump' : ℤ) ∧ bump ≤ bump' ∧
        bump' ≤ bump+E.NC*∑ j ∈ Finset.range F, h2q3s7cUC G τ j ∧ r ⊆ r' ∧
        (∀ z, z < bump → (z < E.dg ∨ E.dg+F*(E.L+1) ≤ z) →
          (z < E.smpTab+τ.val*E.NC*F ∨ E.smpTab+(τ.val+1)*E.NC*F ≤ z) → σ'.mem z = σ.mem z) ∧
        H2q3s7cDone C G sel E.NC E.smpTab E.top ((τ.val+1)*E.NC*F) σ'.mem r' bump' := by
  have hw := hS.const_le
  have hsp := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsp
  have hT1 : 1 ≤ T := by have := τ.isLt; omega
  have hK : F*(E.L+1) ≤ E.T*E.F*E.L+E.T*E.F := by
    rw [eT, eF]
    have := Nat.mul_le_mul_right (F*(E.L+1)) hT1
    nlinarith
  have hsm : E.smpTab = E.dg+E.T*E.F*E.L+E.T*E.F := rfl
  have hTop : E.top = E.smpTab+E.T*E.F*E.NC := rfl
  have hFL : F*(E.L+1) = F*E.L+F := by ring
  have l12 := hR.get 12 (z := E.F) (by decide) rfl
  have l14 := hR.get 14 (z := E.L) (by decide) rfl
  have l18 := hR.get 18 (z := E.NC) (by decide) rfl
  have l21 := hR.get 21 (z := E.dg) (by decide) rfl
  unfold h2q3s7cTau
  refine IEnds.setI ((IPR.addN (IPR.mulN (IPR.var l12) (IPR.var l14) (cS _ (by rw [eF]; omega)))
    (IPR.var l12) (cS _ (by rw [eF]; omega))).eq (show (((E.F*E.L+E.F : ℕ) : ℤ)) = ((F*(E.L+1) : ℕ) : ℤ)
      by rw [eF]; push_cast; ring)) (by simp [Expr.cost]) fun σ1 a1 o1 m1 => ?_
  have q1 : ∀ y, y ≠ 35 → σ1.loc y = σ.loc y := o1
  have k21 : σ1.loc 21 = (E.dg : ℤ) := by rw [q1 21 (by decide)]; exact l21
  have hspace : E.top ≤ lim.space := by
    have := Nat.zero_le (E.NC*∑ j ∈ Finset.range F, h2q3s7cUC G τ j); omega
  -- reset the odometer
  refine IEnds.thenI (13*(F*(E.L+1))+6) (IEnds.for (Q := fun σ' r' =>
      (∀ y, y ≠ 28 → σ'.loc y = σ1.loc y) ∧ r ⊆ r' ∧
      (∀ e, e < F*(E.L+1) → σ'.mem (E.dg+e) = 0 ∧ ((E.dg+e : ℕ) : ℤ) ∈ r') ∧
      ∀ z, (z < E.dg ∨ E.dg+F*(E.L+1) ≤ z) → σ'.mem z = σ.mem z)
    (fun j σ' r' => (∀ y, y ≠ 28 → σ'.loc y = σ1.loc y) ∧ r ⊆ r' ∧
      (∀ e, e < j → σ'.mem (E.dg+e) = 0 ∧ ((E.dg+e : ℕ) : ℤ) ∈ r') ∧
      ∀ z, (z < E.dg ∨ E.dg+j ≤ z) → σ'.mem z = σ.mem z) (F*(E.L+1)) 5
    ⟨fun y hy => by simp [Function.update_apply, hy], subset_rfl, fun e he => by omega,
      fun z _ => by simp [m1]⟩ ?_ ?_ ?_ (cS _ (by omega)) (by simp [Expr.cost]; omega))
    (by simp [Expr.cost]; omega) ?_
  · rintro j σ2 r2 hj h28 ⟨b1, b2, b3, b4⟩
    refine IEnds.storeL (b := E.dg+j) (IPR.addN (IPR.var (by rw [b1 21 (by decide)]; exact k21))
      (IPR.var h28) (cS _ (by omega))) (IPR.const (n := 0) (by omega)) (by omega)
      (by simp [Expr.cost]) fun σ3 l3 m3 o3 => ?_
    refine ⟨by rw [l3]; exact h28, fun y hy => ?_, fun z hz => Set.mem_insert_of_mem _ (b2 hz),
      fun e he => ?_, fun z hz => ?_⟩
    · show Function.update σ3.loc 28 ((j : ℤ)+1) y = σ1.loc y
      rw [Function.update_of_ne hy, l3]; exact b1 y hy
    · rcases Nat.lt_succ_iff_lt_or_eq.mp he with he | rfl
      · rw [o3 _ (by omega)]; exact ⟨(b3 e he).1, Set.mem_insert_of_mem _ (b3 e he).2⟩
      · exact ⟨by rw [m3]; rfl, Set.mem_insert _ _⟩
    · rw [o3 _ (by omega)]; exact b4 z (by omega)
  · rintro σ2 r2 - h; exact h
  · rintro j σ2 r2 - - ⟨b1, -⟩
    exact IPR.var (by rw [b1 35 (by decide)]; exact a1)
  rintro σ2 r2 ⟨b1, b2, b3, b4⟩
  have hNC1 : E.NC ≤ E.T*E.F*E.NC := Nat.le_mul_of_pos_left _ (by rw [eT, eF]; positivity)
  have hsτ : E.smpTab+(τ.val+1)*E.NC*F ≤ E.top := by
    have := Nat.mul_le_mul_right (E.NC*F) (show τ.val+1 ≤ T from τ.isLt)
    rw [hTop, eT, eF]; nlinarith
  have k35 : σ2.loc 35 = ((F*(E.L+1) : ℕ) : ℤ) := by rw [b1 35 (by decide)]; exact a1
  refine (IEnds.for (Q := fun σ' r' =>
      ∃ bump' : ℕ, (∀ y, (y < 24 ∨ y = 25) → σ'.loc y = σ.loc y) ∧
        σ'.loc 24 = (bump' : ℤ) ∧ bump ≤ bump' ∧
        bump' ≤ bump+E.NC*∑ j ∈ Finset.range F, h2q3s7cUC G τ j ∧ r ⊆ r' ∧
        (∀ z, z < bump → (z < E.dg ∨ E.dg+F*(E.L+1) ≤ z) →
          (z < E.smpTab+τ.val*E.NC*F ∨ E.smpTab+(τ.val+1)*E.NC*F ≤ z) → σ'.mem z = σ.mem z) ∧
        H2q3s7cDone C G sel E.NC E.smpTab E.top ((τ.val+1)*E.NC*F) σ'.mem r' bump')
    (fun c σ' r' => ∃ bc : ℕ, (∀ y, (y < 24 ∨ y = 25 ∨ y = 35) → σ'.loc y = σ2.loc y) ∧
      σ'.loc 24 = (bc : ℤ) ∧ bump ≤ bc ∧ bc ≤ bump+c*∑ j ∈ Finset.range F, h2q3s7cUC G τ j ∧
      r2 ⊆ r' ∧
      (∀ z, z < bump → (z < E.dg ∨ E.dg+F*(E.L+1) ≤ z) →
        (z < E.smpTab+τ.val*E.NC*F ∨ E.smpTab+τ.val*E.NC*F+c*F ≤ z) → σ'.mem z = σ.mem z) ∧
      (∀ e, e < F*(E.L+1) → σ'.mem (E.dg+e) = ((c/(E.nmax+1)^e % (E.nmax+1) : ℕ) : ℤ) ∧
        ((E.dg+e : ℕ) : ℤ) ∈ r') ∧
      H2q3s7cDone C G sel E.NC E.smpTab E.top ((τ.val*E.NC+c)*F) σ'.mem r' bc)
    E.NC (c1*((F+1)*((G.fam τ).L+2))+∑ j ∈ Finset.range F, (h2q3s7cTU G c1 c2 τ j+8)+
      40*(F*(E.L+1))+40)
    ⟨bump, fun y hy => by
        rcases hy with hy | hy | hy <;> simp [Function.update_apply, show y ≠ 26 by omega],
      by simp [Function.update_apply]; rw [b1 24 (by decide), q1 24 (by decide)]; exact h24, le_rfl,
      by simp, subset_rfl, fun z hz h1 h2 => by simp; exact b4 z h1,
      fun e he => ⟨by simp only; rw [(b3 e he).1]; simp, (b3 e he).2⟩,
      by simp only [Nat.add_zero]
         exact hD.frame (fun z hz _ => by rw [b4 z (Or.inr (by omega))])
           (fun i _ => by rw [b4 _ (Or.inr (by omega))]) b2 le_rfl⟩ ?_ ?_ ?_
    (cS _ (by omega)) le_rfl).mono (by
      simp only [Expr.cost]
      have : E.NC*(1+(c1*((F+1)*((G.fam τ).L+2))+∑ j ∈ Finset.range F, (h2q3s7cTU G c1 c2 τ j+8)+
        40*(F*(E.L+1))+40)+7) = E.NC*(c1*((F+1)*((G.fam τ).L+2))+
        ∑ j ∈ Finset.range F, (h2q3s7cTU G c1 c2 τ j+8)+40*(F*(E.L+1))+48) := by ring
      omega) fun _ _ h => h
  · rintro c σ' r' hc h26 ⟨bc, c1', c2', c3', c4', c5', c6', c7', c8'⟩
    have gl : ∀ y, y < 24 → σ'.loc y = σ.loc y := fun y hy => by
      rw [c1' y (Or.inl hy), b1 y (by omega), q1 y (by omega)]
    have hR' : E.Regs σ'.loc := hR.frame gl
    have hG' : H2Q3SGlobAt C G sel E.NC σ'.mem r' E.fr E.dg :=
      h2q3s7c_globAt_frame C hG (fun z hz => c6' z (by omega) (Or.inl hz) (Or.inl (by omega)))
        (b2.trans c5') le_rfl
    have hrow := Nat.mul_le_mul_right (∑ j ∈ Finset.range F, h2q3s7cUC G τ j) (show c+1 ≤ E.NC by omega)
    rw [Nat.succ_mul] at hrow
    refine (h2q3s7c_coder hCl hUR hS hdep eF eT hF0 τ eL enm hc hG' c7' hUW hOW hnS hsum hR' c2'
      (by rw [c1' 25 (Or.inr (Or.inl rfl)), b1 25 (by decide), q1 25 (by decide)]; exact h25) h26
      (by rw [c1' 35 (Or.inr (Or.inr rfl))]; exact k35) (by omega) (by omega) c8').mono le_rfl ?_
    rintro σ'' r'' ⟨b', l', h24', hb1, hb2, hsub, hsame, hdig', hDone⟩
    have e1 : (τ.val*E.NC+c)*F = τ.val*E.NC*F+c*F := by ring
    have e2 : (c+1)*F = c*F+F := by ring
    refine ⟨by rw [l' 26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)]; exact h26, b', fun y hy => ?_, by simp [Function.update_apply]; exact h24',
      by omega, by rw [Nat.succ_mul]; omega, c5'.trans hsub, fun z hz h1 h2 => ?_,
      fun e he => by simp; exact hdig' e he, ?_⟩
    · simp [Function.update_apply, show y ≠ 26 by omega]
      rw [l' y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)]
      exact c1' y hy
    · show σ''.mem z = σ.mem z
      rw [hsame z (by omega) h1 (by omega)]; exact c6' z hz h1 (by omega)
    · show H2q3s7cDone C G sel E.NC E.smpTab E.top ((τ.val*E.NC+(c+1))*F) σ''.mem r'' b'
      rw [show (τ.val*E.NC+(c+1))*F = (τ.val*E.NC+c)*F+F by ring]; exact hDone
  · rintro σ' r' h26 ⟨bc, c1', c2', c3', c4', c5', c6', c7', c8'⟩
    refine ⟨bc, fun y hy => ?_, c2', c3', c4', b2.trans c5', fun z hz h1 h2 => c6' z hz h1 (by
      rw [show (τ.val+1)*E.NC*F = τ.val*E.NC*F+E.NC*F by ring] at h2; omega), ?_⟩
    · rcases hy with hy | rfl
      · rw [c1' y (Or.inl hy), b1 y (by omega), q1 y (by omega)]
      · rw [c1' 25 (Or.inr (Or.inl rfl)), b1 25 (by decide), q1 25 (by decide)]
    · rw [show (τ.val+1)*E.NC*F = (τ.val*E.NC+E.NC)*F by ring]; exact c8'
  · rintro c σ' r' - - ⟨bc, c1', -⟩
    exact IPR.var (by rw [c1' 18 (Or.inl (by decide)), b1 18 (by decide), q1 18 (by decide)]; exact l18)

end H2q3s5

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP7cMain` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P7c: the loop over the partitions
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

section

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp} {hc : D.AnchorsCapped}
  {F T : ℕ}

/-- Cells of partition `τ` per class code. -/
def h2q3s7cRowC (G : H2MGeom D hc F T) (τ : ℕ) : ℕ :=
  if h : τ < T then ∑ j ∈ Finset.range F, h2q3s7cUC G ⟨τ, h⟩ j else 0

/-- Time of partition `τ`. -/
def h2q3s7cTT (G : H2MGeom D hc F T) (E : H2q3s7cD) (c1 c2 : ℕ) (τ : ℕ) : ℕ :=
  if h : τ < T then
    13*(F*(E.L+1))+E.NC*(c1*((F+1)*((G.fam ⟨τ, h⟩).L+2))+
      ∑ j ∈ Finset.range F, (h2q3s7cTU G c1 c2 ⟨τ, h⟩ j+8)+40*(F*(E.L+1))+48)+20
  else 0

end

namespace H2q3s5

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3s7c_main {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {D : H2ADict x hp} {hc : D.AnchorsCapped} {F T : ℕ} {G : H2MGeom D hc F T} {sel : Sel C G}
    {E : H2q3s7cD} {A : H2Q3SAddr} {c1 c2 : ℕ} {σ : State} {r : Set ℤ}
    (hCl : H2Q3SClassSpec C c1 A P) (hUR : H2Q3SUnitRunSpec c2 A P)
    (hS : Std lim) (hdep : d+6 ≤ lim.depth) (eF : E.F = F) (eT : E.T = T) (hF0 : 0 < F)
    (eL : ∀ τ, (G.fam τ).L = E.L) (enm : ∀ τ, (G.fam τ).nmax = E.nmax)
    (hG : 0 < T → H2Q3SGlobAt C G sel E.NC σ.mem r E.fr E.dg)
    (hUW : 0 < T → ((h2Q3SUnitWord (h2QSites x hp) E.L : ℕ) : ℤ) ≤ lim.word)
    (hOW : 0 < T → ((h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) E.L : ℕ) : ℤ) ≤ lim.word)
    (hnS : ∀ τ f, ((G.fam τ).U f).n ≤ h2QSites x hp)
    (hsum : ∀ τ, ((∑ f : Fin F, (((G.fam τ).U f).n+1) : ℕ) : ℤ) ≤ lim.word)
    (hR : E.Regs σ.loc) (h24 : σ.loc 24 = (E.top : ℤ))
    (hspace : E.top+∑ t ∈ Finset.range T, E.NC*h2q3s7cRowC G t ≤ lim.space) :
    IEnds lim P d (Stmt.for 25 (v 13) (h2q3s7cTau A.valid A.ctx A.unitRun)) σ r
      (∑ t ∈ Finset.range T, (h2q3s7cTT G E c1 c2 t+8)+6) fun σ' r' =>
      ∃ bump' : ℕ, (∀ y, y < 24 → σ'.loc y = σ.loc y) ∧ σ'.loc 24 = (bump' : ℤ) ∧ E.top ≤ bump' ∧
        bump' ≤ E.top+∑ t ∈ Finset.range T, E.NC*h2q3s7cRowC G t ∧ r ⊆ r' ∧
        (∀ z, z < E.dg → σ'.mem z = σ.mem z) ∧
        H2q3s7cDone C G sel E.NC E.smpTab E.top (T*E.NC*F) σ'.mem r' bump' := by
  have hw := hS.const_le
  have hsp := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsp
  have hTop : E.top = E.smpTab+E.T*E.F*E.NC := rfl
  have hsm : E.smpTab = E.dg+E.T*E.F*E.L+E.T*E.F := rfl
  have hTF : T ≤ E.top := by
    rcases Nat.eq_zero_or_pos T with h | h
    · omega
    · have : T ≤ E.T*E.F := by rw [eT, eF]; exact Nat.le_mul_of_pos_right _ hF0
      omega
  refine IEnds.forVar (fun t σ' r' => ∃ bt : ℕ, (∀ y, y < 24 → σ'.loc y = σ.loc y) ∧
      σ'.loc 24 = (bt : ℤ) ∧ E.top ≤ bt ∧ bt ≤ E.top+∑ i ∈ Finset.range t, E.NC*h2q3s7cRowC G i ∧
      r ⊆ r' ∧ (∀ z, z < E.dg → σ'.mem z = σ.mem z) ∧
      H2q3s7cDone C G sel E.NC E.smpTab E.top (t*E.NC*F) σ'.mem r' bt)
    T (fun t => h2q3s7cTT G E c1 c2 t)
    ⟨E.top, fun y hy => by simp [Function.update_apply, show y ≠ 25 by omega],
      by simp [Function.update_apply]; exact h24, le_rfl, by simp, subset_rfl, fun z _ => rfl,
      fun τ c _ f hk => by simp at hk⟩ ?_ ?_ ?_ (cS _ (by omega))
    (by simp only [Expr.cost]
        rw [show ∑ t ∈ Finset.range T, (1+h2q3s7cTT G E c1 c2 t+7) =
          ∑ t ∈ Finset.range T, (h2q3s7cTT G E c1 c2 t+8) from Finset.sum_congr rfl fun j _ => by ring])
  · rintro t σ' r' ht h25 ⟨bt, b1, b2, b3, b4, b5, b6, b7⟩
    have hT0 : 0 < T := by omega
    set τ : Fin T := ⟨t, ht⟩ with hτ
    have hR' : E.Regs σ'.loc := hR.frame b1
    have hG' : H2Q3SGlobAt C G sel E.NC σ'.mem r' E.fr E.dg :=
      h2q3s7c_globAt_frame C (hG hT0) (fun z hz => b6 z hz) b5 le_rfl
    have hrow : h2q3s7cRowC G t = ∑ j ∈ Finset.range F, h2q3s7cUC G τ j := by
      simp [h2q3s7cRowC, ht, hτ]
    have hsj := h2q3s7c_sum_mono (fun i => E.NC*h2q3s7cRowC G i) (show t+1 ≤ T by omega)
    rw [Finset.sum_range_succ] at hsj
    simp only at hsj
    refine (h2q3s7c_taur hCl hUR hS hdep eF eT hF0 τ (eL τ) (enm τ) hG'
      (by rw [eL τ]; exact hUW hT0) (by rw [eL τ]; exact hOW hT0) (hnS τ) (hsum τ) hR' b2 h25 b3
      (by rw [← hrow]; omega) (by simpa using b7)).mono (le_of_eq (by simp [h2q3s7cTT, ht, hτ])) ?_
    rintro σ'' r'' ⟨b', l', h24', hb1, hb2, hsub, hsame, hDone⟩
    have k24 : Function.update σ''.loc 25 ((t : ℤ)+1) 24 = (b' : ℤ) := by
      simp [Function.update_apply]; exact h24'
    refine ⟨by rw [l' 25 (Or.inr rfl)]; exact h25, b', fun y hy => ?_, k24, by omega, by rw [Finset.sum_range_succ, hrow]; omega, b5.trans hsub,
      fun z hz => ?_, by simpa using hDone⟩
    · simp [Function.update_apply, show y ≠ 25 by omega]
      rw [l' y (Or.inl hy)]; exact b1 y hy
    · show σ''.mem z = σ.mem z
      rw [hsame z (by omega) (Or.inl hz) (Or.inl (by omega))]; exact b6 z hz
  · rintro σ' r' h25 h; exact h
  · rintro t σ' r' - - ⟨bt, b1, -⟩
    exact IPR.var (by rw [b1 13 (by decide)]; exact (hR.get 13 (z := E.T) (by decide) rfl).trans (by rw [eT]))

end H2q3s5

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP7cCount` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P7c: the unit-size table and the zeroed `smpTab`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

theorem h2q3s7c_sites_succ (i : ℕ) (row : ℕ → ℤ) (f : ℕ) :
    (h2MUnitSites (i+1) row f).length =
      (h2MUnitSites i row f).length+(if row i = (f : ℤ) then 1 else 0) := by
  unfold h2MUnitSites
  rw [List.range_succ, List.filter_append, List.length_append]
  by_cases h : row i = (f : ℤ) <;> simp [h]

theorem h2q3s7c_sites_le (i : ℕ) (row : ℕ → ℤ) (f : ℕ) : (h2MUnitSites i row f).length ≤ i := by
  unfold h2MUnitSites
  exact (List.length_filter_le _ _).trans (by simp)

theorem h2q3s7c_sites_congr (n : ℕ) (row row' : ℕ → ℤ) (f : ℕ) (h : ∀ i, i < n → row i = row' i) :
    h2MUnitSites n row f = h2MUnitSites n row' f := by
  unfold h2MUnitSites
  exact List.filter_congr fun i hi => by simp at hi; rw [h i hi]

namespace H2q3s5

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3s7c_row {E : H2q3s7cD} {σ : State} {r : Set ℤ} {τ : ℕ} (hS : Std lim)
    (hR : E.Regs σ.loc) (h25 : σ.loc 25 = (τ : ℤ)) (hτ : τ < E.T) (hsp : E.top ≤ lim.space)
    (hpart : E.partTab+E.T*E.nI ≤ E.fr)
    (hpl : ∀ i, i < E.nI → ((E.partTab+τ*E.nI+i : ℕ) : ℤ) ∈ r)
    (hpv : ∀ i, i < E.nI → ∃ f, f < E.F ∧ σ.mem (E.partTab+τ*E.nI+i) = (f : ℤ)) :
    IEnds lim P d h2q3s7cCountRow σ r (20*E.F+40*E.nI+30) fun σ' r' =>
      E.Regs σ'.loc ∧ σ'.loc 25 = (τ : ℤ) ∧ r ⊆ r' ∧
      (∀ f, f < E.F → σ'.mem (E.nTab+τ*E.F+f) =
          ((h2MUnitSites E.nI (fun i => σ.mem (E.partTab+τ*E.nI+i)) f).length : ℤ) ∧
        ((E.nTab+τ*E.F+f : ℕ) : ℤ) ∈ r') ∧
      ∀ z, (z < E.nTab+τ*E.F ∨ E.nTab+τ*E.F+E.F ≤ z) → σ'.mem z = σ.mem z := by
  have hw := hS.const_le
  have hsp' := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsp'
  have htop := hsp
  rw [E.top_eq] at htop
  have hnT : E.nTab = E.fr+10 := rfl
  have hτF : τ*E.F+E.F ≤ E.T*E.F := by
    have := Nat.mul_le_mul_right E.F (show τ+1 ≤ E.T by omega); rw [Nat.succ_mul] at this; exact this
  have hτn : τ*E.nI+E.nI ≤ E.T*E.nI := by
    have := Nat.mul_le_mul_right E.nI (show τ+1 ≤ E.T by omega); rw [Nat.succ_mul] at this; exact this
  have l12 : σ.loc 12 = (E.F : ℤ) := hR.get 12 (by decide) rfl
  have l11 : σ.loc 11 = (E.nI : ℤ) := hR.get 11 (by decide) rfl
  have l16 : σ.loc 16 = (E.partTab : ℤ) := hR.get 16 (by decide) rfl
  have l20 : σ.loc 20 = (E.nTab : ℤ) := hR.get 20 (by decide) rfl
  unfold h2q3s7cCountRow
  refine IEnds.setI (IPR.mulN (IPR.var h25) (IPR.var l12) (cS _ (by omega)))
    (by simp [Expr.cost]) fun σ1 a1 o1 m1 => ?_
  have q1 : ∀ y, y ≠ 36 → σ1.loc y = σ.loc y := o1
  -- zero the row
  refine IEnds.thenI (15*E.F+6) (IEnds.for (Q := fun σ' r' =>
      (∀ y, y ≠ 36 → y ≠ 27 → σ'.loc y = σ.loc y) ∧
      σ'.loc 36 = ((τ*E.F : ℕ) : ℤ) ∧ r ⊆ r' ∧
      (∀ f, f < E.F → σ'.mem (E.nTab+τ*E.F+f) = 0 ∧ ((E.nTab+τ*E.F+f : ℕ) : ℤ) ∈ r') ∧
      ∀ z, (z < E.nTab+τ*E.F ∨ E.nTab+τ*E.F+E.F ≤ z) → σ'.mem z = σ.mem z) (fun j σ' r' => (∀ y, y ≠ 36 → y ≠ 27 → σ'.loc y = σ.loc y) ∧
      σ'.loc 36 = ((τ*E.F : ℕ) : ℤ) ∧ r ⊆ r' ∧
      (∀ f, f < j → σ'.mem (E.nTab+τ*E.F+f) = 0 ∧ ((E.nTab+τ*E.F+f : ℕ) : ℤ) ∈ r') ∧
      ∀ z, (z < E.nTab+τ*E.F ∨ E.nTab+τ*E.F+j ≤ z) → σ'.mem z = σ.mem z) E.F 7
    ⟨fun y h1 h2 => by simp [Function.update_apply, h2]; exact q1 y h1, by simp [a1],
      subset_rfl, fun f hf => by omega, fun z _ => by simp [m1]⟩ ?_ ?_ ?_ (cS _ (by omega))
    (by simp [Expr.cost]; omega)) (by simp [Expr.cost]; omega) ?_
  · rintro j σ2 r2 hj h27 ⟨b1, b2, b3, b4, b5⟩
    refine IEnds.storeL (b := E.nTab+τ*E.F+j) (IPR.addN (IPR.addN
      (IPR.var (by rw [b1 20 (by decide) (by decide)]; exact l20)) (IPR.var b2) (cS _ (by omega)))
      (IPR.var h27) (cS _ (by omega))) (IPR.const (n := 0) (by omega)) (by omega)
      (by simp [Expr.cost]) fun σ3 l3 m3 o3 => ?_
    refine ⟨by rw [l3]; exact h27, fun y h1 h2 => ?_, ?_, fun z hz => ?_, fun f hf => ?_, fun z hz => ?_⟩
    · simp [Function.update_apply, h2, l3]; exact b1 y h1 h2
    · simp [Function.update_apply, l3]; exact b2
    · exact Set.mem_insert_of_mem _ (b3 hz)
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hf with hf | rfl
      · rw [o3 _ (by omega)]
        exact ⟨(b4 f hf).1, Set.mem_insert_of_mem _ (b4 f hf).2⟩
      · exact ⟨by rw [m3]; rfl, Set.mem_insert _ _⟩
    · rw [o3 _ (by omega)]; exact b5 z (by omega)
  · rintro σ2 r2 - h; exact h
  · rintro j σ2 r2 - - ⟨b1, -⟩
    exact IPR.var (by rw [b1 12 (by decide) (by decide)]; exact l12)
  rintro σ2 r2 ⟨b1, b2, b3, b4, b5⟩
  -- count
  have hrow : ∀ (mem : ℕ → ℤ), (∀ z, (z < E.nTab+τ*E.F ∨ E.nTab+τ*E.F+E.F ≤ z) → mem z = σ.mem z) →
      ∀ i, i < E.nI → mem (E.partTab+τ*E.nI+i) = σ.mem (E.partTab+τ*E.nI+i) := fun mem h i hi =>
    h _ (Or.inl (by omega))
  refine (IEnds.for (fun j σ' r' => (∀ y, y ≠ 36 → y ≠ 27 → y ≠ 28 → y ≠ 29 → σ'.loc y = σ.loc y) ∧
      σ'.loc 36 = ((τ*E.F : ℕ) : ℤ) ∧ r ⊆ r' ∧
      (∀ f, f < E.F → σ'.mem (E.nTab+τ*E.F+f) =
          ((h2MUnitSites j (fun i => σ.mem (E.partTab+τ*E.nI+i)) f).length : ℤ) ∧
        ((E.nTab+τ*E.F+f : ℕ) : ℤ) ∈ r') ∧
      ∀ z, (z < E.nTab+τ*E.F ∨ E.nTab+τ*E.F+E.F ≤ z) → σ'.mem z = σ.mem z) E.nI 25
    ⟨fun y h1 h2 h3 h4 => by simp [Function.update_apply, h3]; exact b1 y h1 h2,
      by simp [Function.update_apply, b2], b3,
      fun f hf => ⟨by rw [(b4 f hf).1]; simp [h2MUnitSites], (b4 f hf).2⟩, b5⟩ ?_ ?_ ?_ (cS _ (by omega))
    le_rfl).mono (by simp [Expr.cost]; omega) fun _ _ h => h
  · rintro j σ3 r3 hj h28 ⟨c1, c2, c3, c4, c5⟩
    have k25 : σ3.loc 25 = (τ : ℤ) := by rw [c1 25 (by decide) (by decide) (by decide) (by decide)]; exact h25
    have k11 : σ3.loc 11 = (E.nI : ℤ) := by rw [c1 11 (by decide) (by decide) (by decide) (by decide)]; exact l11
    have k16 : σ3.loc 16 = (E.partTab : ℤ) := by
      rw [c1 16 (by decide) (by decide) (by decide) (by decide)]; exact l16
    have k20 : σ3.loc 20 = (E.nTab : ℤ) := by
      rw [c1 20 (by decide) (by decide) (by decide) (by decide)]; exact l20
    obtain ⟨f0, hf0, hv0⟩ := hpv j hj
    refine IEnds.setI (IPR.load (z := E.partTab+τ*E.nI+j) (w := (f0 : ℤ))
      (IPR.addN (IPR.addN (IPR.var k16) (IPR.mulN (IPR.var k25) (IPR.var k11) (cS _ (by omega)))
        (cS _ (by omega))) (IPR.var h28) (cS _ (by omega))) (by omega)
      (by rw [hrow _ c5 j hj]; exact hv0) (c3 (hpl j hj))) (by simp [Expr.cost]) fun σ4 a4 o4 m4 => ?_
    have cnt := c4 f0 hf0
    have hcl : (h2MUnitSites j (fun i => σ.mem (E.partTab+τ*E.nI+i)) f0).length+1 ≤ E.nI := by
      have := h2q3s7c_sites_le j (fun i => σ.mem (E.partTab+τ*E.nI+i)) f0; omega
    have hnI : E.nI ≤ lim.space := by omega
    refine IEnds.storeL (b := E.nTab+τ*E.F+f0) (IPR.addN (IPR.addN
      (IPR.var (by rw [o4 20 (by decide)]; exact k20)) (IPR.var (by rw [o4 36 (by decide)]; exact c2))
      (cS _ (by omega))) (IPR.var a4) (cS _ (by omega)))
      (IPR.addN (IPR.load (z := E.nTab+τ*E.F+f0) (IPR.addN (IPR.addN
        (IPR.var (by rw [o4 20 (by decide)]; exact k20)) (IPR.var (by rw [o4 36 (by decide)]; exact c2))
        (cS _ (by omega))) (IPR.var a4) (cS _ (by omega))) (by omega) (by rw [m4]; exact cnt.1) cnt.2)
        (IPR.const (n := 1) (by omega)) (cS _ (by omega)))
      (by omega) (by simp [Expr.cost]) fun σ5 l5 m5 o5 => ?_
    refine ⟨by rw [l5, o4 28 (by decide)]; exact h28, fun y h1 h2 h3 h4 => ?_, ?_, fun z hz => ?_,
      fun f hf => ?_, fun z hz => ?_⟩
    · simp [Function.update_apply, h3, l5]; rw [o4 y h4]; exact c1 y h1 h2 h3 h4
    · simp [Function.update_apply, l5]; rw [o4 36 (by decide)]; exact c2
    · exact Set.mem_insert_of_mem _ (c3 hz)
    · have hs := h2q3s7c_sites_succ j (fun i => σ.mem (E.partTab+τ*E.nI+i)) f
      rw [hs]
      by_cases hff : f = f0
      · subst hff
        rw [ite_cond_eq_true _ _ (eq_true hv0)]
        refine ⟨by rw [m5], Set.mem_insert _ _⟩
      · have hne : σ.mem (E.partTab+τ*E.nI+j) ≠ (f : ℤ) := by
          rw [hv0]; exact_mod_cast hff ∘ Eq.symm
        rw [ite_eq_right_iff.mpr (fun h => absurd h hne), Nat.add_zero, o5 _ (by omega), m4]
        exact ⟨(c4 f hf).1, Set.mem_insert_of_mem _ (c4 f hf).2⟩
    · rw [o5 _ (by omega), m4]; exact c5 z hz
  · rintro σ3 r3 h28 ⟨c1, c2, c3, c4, c5⟩
    refine ⟨fun y hy => ?_, by rw [c1 25 (by decide) (by decide) (by decide) (by decide)]; exact h25, c3,
      c4, c5⟩
    rw [c1 y (by omega) (by omega) (by omega) (by omega)]; exact hR y hy
  · rintro j σ3 r3 - - ⟨c1, -⟩
    exact IPR.var (by rw [c1 11 (by decide) (by decide) (by decide) (by decide)]; exact l11)

theorem h2q3s7c_count {E : H2q3s7cD} {σ : State} {r : Set ℤ} (hS : Std lim)
    (hR : E.Regs σ.loc) (hsp : E.top ≤ lim.space) (hpart : E.partTab+E.T*E.nI ≤ E.fr)
    (hT : E.T ≤ E.fr)
    (hpl : ∀ τ, τ < E.T → ∀ i, i < E.nI → ((E.partTab+τ*E.nI+i : ℕ) : ℤ) ∈ r)
    (hpv : ∀ τ, τ < E.T → ∀ i, i < E.nI → ∃ f, f < E.F ∧ σ.mem (E.partTab+τ*E.nI+i) = (f : ℤ)) :
    IEnds lim P d h2q3s7cCount σ r (E.T*(20*E.F+40*E.nI+38)+13*(E.T*E.F*E.NC)+30) fun σ' r' =>
      E.Regs σ'.loc ∧ r ⊆ r' ∧
      (∀ τ, τ < E.T → ∀ f, f < E.F → σ'.mem (E.nTab+τ*E.F+f) =
          ((h2MUnitSites E.nI (fun i => σ.mem (E.partTab+τ*E.nI+i)) f).length : ℤ) ∧
        ((E.nTab+τ*E.F+f : ℕ) : ℤ) ∈ r') ∧
      (∀ i, i < E.T*E.F*E.NC → σ'.mem (E.smpTab+i) = 0 ∧ ((E.smpTab+i : ℕ) : ℤ) ∈ r') ∧
      ∀ z, (z < E.nTab ∨ (E.nTab+E.T*E.F ≤ z ∧ z < E.smpTab) ∨ E.top ≤ z) → σ'.mem z = σ.mem z := by
  have hw := hS.const_le
  have hsp' := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsp'
  have htop := hsp
  rw [E.top_eq] at htop
  have hnT : E.nTab = E.fr+10 := rfl
  have hsT : E.smpTab = E.fr+10+E.T*E.F+E.T*E.F*E.L+E.T*E.F := by
    unfold H2q3s7cD.smpTab H2q3s7cD.dg H2q3s7cD.nTab; ring
  have hTop : E.top = E.smpTab+E.T*E.F*E.NC := rfl
  unfold h2q3s7cCount
  refine IEnds.thenI (E.T*(20*E.F+40*E.nI+38)+6) (IEnds.for (Q := fun σ' r' =>
      E.Regs σ'.loc ∧ r ⊆ r' ∧
      (∀ τ, τ < E.T → ∀ f, f < E.F → σ'.mem (E.nTab+τ*E.F+f) =
          ((h2MUnitSites E.nI (fun i => σ.mem (E.partTab+τ*E.nI+i)) f).length : ℤ) ∧
        ((E.nTab+τ*E.F+f : ℕ) : ℤ) ∈ r') ∧
      ∀ z, (z < E.nTab ∨ E.nTab+E.T*E.F ≤ z) → σ'.mem z = σ.mem z)
    (fun j σ' r' => E.Regs σ'.loc ∧ r ⊆ r' ∧
      (∀ τ, τ < j → ∀ f, f < E.F → σ'.mem (E.nTab+τ*E.F+f) =
          ((h2MUnitSites E.nI (fun i => σ.mem (E.partTab+τ*E.nI+i)) f).length : ℤ) ∧
        ((E.nTab+τ*E.F+f : ℕ) : ℤ) ∈ r') ∧
      ∀ z, (z < E.nTab ∨ E.nTab+j*E.F ≤ z) → σ'.mem z = σ.mem z) E.T (20*E.F+40*E.nI+30)
    ⟨hR.upd (by decide) _, subset_rfl, fun τ hτ => by omega, fun z _ => rfl⟩ ?_ ?_ ?_
    (cS _ (by omega)) (by simp [Expr.cost]; ring_nf; omega)) (by simp [Expr.cost]; omega) ?_
  · rintro j σ1 r1 hj h25 ⟨b1, b2, b3, b4⟩
    have hjF : j*E.F+E.F ≤ E.T*E.F := by
      have := Nat.mul_le_mul_right E.F (show j+1 ≤ E.T by omega); rw [Nat.succ_mul] at this; exact this
    have hjn : j*E.nI+E.nI ≤ E.T*E.nI := by
      have := Nat.mul_le_mul_right E.nI (show j+1 ≤ E.T by omega); rw [Nat.succ_mul] at this; exact this
    have hpm : ∀ i, i < E.nI → σ1.mem (E.partTab+j*E.nI+i) = σ.mem (E.partTab+j*E.nI+i) :=
      fun i hi => b4 _ (Or.inl (by omega))
    refine (h2q3s7c_row hS b1 h25 hj hsp hpart (fun i hi => b2 (hpl j hj i hi))
      (fun i hi => by rw [hpm i hi]; exact hpv j hj i hi)).mono le_rfl ?_
    rintro σ2 r2 ⟨c1, c2, c3, c4, c5⟩
    refine ⟨c2, (c1.upd (by decide) _), b2.trans c3, fun τ hτ f hf => ?_, fun z hz => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hτ with hτ | rfl
      · have := Nat.mul_le_mul_right E.F (show τ+1 ≤ j by omega); rw [Nat.succ_mul] at this
        rw [c5 _ (Or.inl (by omega))]
        exact ⟨(b3 τ hτ f hf).1, c3 (b3 τ hτ f hf).2⟩
      · rw [(c4 f hf).1, h2q3s7c_sites_congr _ _ _ _ hpm]
        exact ⟨rfl, (c4 f hf).2⟩
    · rw [c5 _ (by rw [Nat.succ_mul] at hz; omega)]; exact b4 z (by rw [Nat.succ_mul] at hz; omega)
  · rintro σ1 r1 - h; exact h
  · rintro j σ1 r1 - - ⟨b1, -⟩
    exact IPR.var (b1.get 13 (by decide) rfl)
  rintro σ1 r1 ⟨b1, b2, b3, b4⟩
  have hTF : E.T*E.F ≤ lim.space := by omega
  refine IEnds.setI (IPR.mulN (IPR.mulN (IPR.var (b1.get 13 (z := E.T) (by decide) rfl))
    (IPR.var (b1.get 12 (z := E.F) (by decide) rfl)) (cS _ hTF)) (IPR.var (b1.get 18 (z := E.NC) (by decide) rfl))
    (cS _ (by omega))) (by simp [Expr.cost]; omega) fun σ2 a2 o2 m2 => ?_
  have k22 : σ2.loc 22 = (E.smpTab : ℤ) := by rw [o2 22 (by decide)]; exact b1.get 22 (by decide) rfl
  refine (IEnds.for (Q := fun σ' r' => E.Regs σ'.loc ∧ r ⊆ r' ∧
      (∀ τ, τ < E.T → ∀ f, f < E.F → σ'.mem (E.nTab+τ*E.F+f) =
          ((h2MUnitSites E.nI (fun i => σ.mem (E.partTab+τ*E.nI+i)) f).length : ℤ) ∧
        ((E.nTab+τ*E.F+f : ℕ) : ℤ) ∈ r') ∧
      (∀ i, i < E.T*E.F*E.NC → σ'.mem (E.smpTab+i) = 0 ∧ ((E.smpTab+i : ℕ) : ℤ) ∈ r') ∧
      ∀ z, (z < E.nTab ∨ (E.nTab+E.T*E.F ≤ z ∧ z < E.smpTab) ∨ E.top ≤ z) → σ'.mem z = σ.mem z)
    (fun j σ' r' => (∀ y, y ≠ 28 → σ'.loc y = σ2.loc y) ∧ r ⊆ r' ∧
      (∀ τ, τ < E.T → ∀ f, f < E.F → σ'.mem (E.nTab+τ*E.F+f) =
          ((h2MUnitSites E.nI (fun i => σ.mem (E.partTab+τ*E.nI+i)) f).length : ℤ) ∧
        ((E.nTab+τ*E.F+f : ℕ) : ℤ) ∈ r') ∧
      (∀ i, i < j → σ'.mem (E.smpTab+i) = 0 ∧ ((E.smpTab+i : ℕ) : ℤ) ∈ r') ∧
      ∀ z, (z < E.nTab ∨ (E.nTab+E.T*E.F ≤ z ∧ z < E.smpTab) ∨ E.smpTab+j ≤ z) → σ'.mem z = σ.mem z)
    (E.T*E.F*E.NC) 5
    ⟨fun y hy => by simp [Function.update_apply, hy], b2, fun τ hτ f hf => by rw [m2]; exact b3 τ hτ f hf,
      fun i hi => by omega, fun z hz => by rw [m2]; exact b4 z (by omega)⟩ ?_ ?_ ?_
    (cS _ (by omega)) le_rfl).mono (by simp [Expr.cost]; omega) fun _ _ h => h
  · rintro j σ3 r3 hj h28 ⟨c1, c2, c3, c4, c5⟩
    refine IEnds.storeL (b := E.smpTab+j) (IPR.addN (IPR.var (by rw [c1 22 (by decide)]; exact k22))
      (IPR.var h28) (cS _ (by omega))) (IPR.const (n := 0) (by omega)) (by omega)
      (by simp [Expr.cost]) fun σ4 l4 m4 o4 => ?_
    refine ⟨by rw [l4]; exact h28, fun y hy => ?_, fun z hz => Set.mem_insert_of_mem _ (c2 hz),
      fun τ hτ f hf => ?_, fun i hi => ?_, fun z hz => ?_⟩
    · simp [Function.update_apply, hy, l4]; exact c1 y hy
    · have := Nat.mul_le_mul_right E.F (show τ+1 ≤ E.T by omega); rw [Nat.succ_mul] at this
      rw [o4 _ (by omega)]; exact ⟨(c3 τ hτ f hf).1, Set.mem_insert_of_mem _ (c3 τ hτ f hf).2⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · rw [o4 _ (by omega)]; exact ⟨(c4 i hi).1, Set.mem_insert_of_mem _ (c4 i hi).2⟩
      · exact ⟨by rw [m4]; rfl, Set.mem_insert _ _⟩
    · rw [o4 _ (by omega)]; exact c5 z (by omega)
  · rintro σ3 r3 h28 ⟨c1, c2, c3, c4, c5⟩
    refine ⟨fun y hy => ?_, c2, c3, c4, fun z hz => c5 z (by omega)⟩
    rw [c1 y (by omega), o2 y (by omega)]; exact b1 y hy
  · rintro j σ3 r3 - - ⟨c1, -⟩
    exact IPR.var (by rw [c1 29 (by decide)]; exact a2)

end H2q3s5

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP7cBody` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P7c: the whole stage body
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

theorem h2q3s7c_dense_of {live : Set ℤ} {a l : ℕ} (h : ∀ i, i < l → ((a+i : ℕ) : ℤ) ∈ live) :
    oracleLightDenseSpan live a l := fun i h0 hi => by
  have := h i.toNat (by omega)
  rw [show (a : ℤ)+i = ((a+i.toNat : ℕ) : ℤ) by push_cast; omega]; exact this

namespace H2q3s5

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3s7c_body {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {D : H2ADict x hp} {hc : D.AnchorsCapped} {F T : ℕ} {G : H2MGeom D hc F T} {sel : Sel C G}
    {E : H2q3s7cD} {A : H2Q3SAddr} {c1 c2 : ℕ} {σ : State} {r : Set ℤ}
    (hCl : H2Q3SClassSpec C c1 A P) (hUR : H2Q3SUnitRunSpec c2 A P)
    (hS : Std lim) (hdep : d+6 ≤ lim.depth) (eF : E.F = F) (eT : E.T = T) (hF0 : 0 < F)
    (h0 : σ.loc 0 = E.b) (h1 : σ.loc 1 = E.r) (h2 : σ.loc 2 = E.fr) (hM : E.LMem lim σ.mem r)
    (hpart : E.partTab+E.T*E.nI ≤ E.fr) (hT : E.T ≤ E.fr)
    (hpl : ∀ τ, τ < E.T → ∀ i, i < E.nI → ((E.partTab+τ*E.nI+i : ℕ) : ℤ) ∈ r)
    (hpv : ∀ τ, τ < E.T → ∀ i, i < E.nI → ∃ f, f < E.F ∧ σ.mem (E.partTab+τ*E.nI+i) = (f : ℤ))
    (hnI : ∀ (τ : Fin T) (f : Fin F),
      (h2MUnitSites E.nI (fun i => σ.mem (E.partTab+τ.val*E.nI+i)) f.val).length = ((G.fam τ).U f).n)
    (hfam : ∀ τ, (G.fam τ).L = E.L ∧ (G.fam τ).nmax = E.nmax)
    (hNC : 0 < T → E.NC = (E.nmax+1)^(F*(E.L+1)))
    (hunit : ∀ (τ : Fin T) (f : Fin F), Seg σ.mem (E.unitTab+(τ.val*F+f.val)*(E.L+2))
      ((((G.fam τ).U f).h : ℤ) :: (List.range (E.L+1)).map fun t => ((((G.fam τ).U f).sizes t : ℕ) : ℤ)))
    (hunitIn : H2Q3SIn r 0 E.fr E.unitTab (T*F*(E.L+2)))
    (hcat : 0 < T → H2Q3OCatAt G E.L σ.mem r E.cat E.fr)
    (hpol : ∀ τ c, (G.fam τ).ValidCls D.anchor c → ∀ f : Fin F,
      Seg σ.mem (E.polTab+((τ.val*E.NC+h2Q3ClsCode (G.fam τ) c)*F+f.val)*2)
        [((sel τ c f).1.val : ℤ),((sel τ c f).2.val : ℤ)])
    (hpolIn : H2Q3SIn r 0 E.fr E.polTab (T*E.NC*F*2))
    (hanc : E.anchor = D.anchor)
    (hUW : 0 < T → ((h2Q3SUnitWord (h2QSites x hp) E.L : ℕ) : ℤ) ≤ lim.word)
    (hOW : 0 < T → ((h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) E.L : ℕ) : ℤ) ≤ lim.word)
    (hnS : ∀ τ f, ((G.fam τ).U f).n ≤ h2QSites x hp)
    (hsum : ∀ τ, ((∑ f : Fin F, (((G.fam τ).U f).n+1) : ℕ) : ℤ) ≤ lim.word)
    (hspace : E.top+∑ t ∈ Finset.range T, E.NC*h2q3s7cRowC G t+7 ≤ lim.space) :
    IEnds lim P d (h2q3s7cBody A.valid A.ctx A.unitRun) σ r
      (E.T*(20*E.F+40*E.nI+38)+13*(E.T*E.F*E.NC)+
        ∑ t ∈ Finset.range T, (h2q3s7cTT G E c1 c2 t+8)+400) fun σ' r' =>
      ∃ bump' : ℕ, σ'.loc 0 = (bump' : ℤ) ∧ E.top ≤ bump' ∧
        bump' ≤ E.top+∑ t ∈ Finset.range T, E.NC*h2q3s7cRowC G t ∧ r ⊆ r' ∧
        (∀ z, z < E.fr → σ'.mem z = σ.mem z) ∧
        Seg σ'.mem bump' [((bump'+7 : ℕ) : ℤ),(E.rd : ℤ),(E.cat : ℤ),(E.sh : ℤ),(E.pre : ℤ),
          (E.pol : ℤ),(E.smpTab : ℤ)] ∧
        (∀ i, i < 7 → ((bump'+i : ℕ) : ℤ) ∈ r') ∧
        (∀ i, i < E.T*E.F*E.NC → ((E.smpTab+i : ℕ) : ℤ) ∈ r') ∧
        H2q3s7cDone C G sel E.NC E.smpTab E.top (T*E.NC*F) σ'.mem r' bump' := by
  have hw := hS.const_le
  have hsp := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsp
  have htop := hM.sp
  have hTe := E.top_eq
  have hTop : E.top = E.smpTab+E.T*E.F*E.NC := rfl
  have hsm : E.smpTab = E.dg+E.T*E.F*E.L+E.T*E.F := rfl
  have hdgE : E.dg = E.nTab+E.T*E.F := rfl
  have hnT : E.nTab = E.fr+10 := rfl
  unfold h2q3s7cBody
  refine IEnds.thenI 200 (h2q3s7c_load hS hM h0 h1 h2 rfl) (by omega) ?_
  rintro σ1 r1 ⟨hR1, hm1, hr1⟩
  subst r1
  have l2 := hR1.get 2 (z := E.fr) (by decide) rfl
  refine IEnds.thenI 61 (h2q3s7c_stores hS 2 [13,12,14,15,18,17,20,4,19,10] 0 σ1 r E.fr l2
    (by simp; omega)) (by omega) ?_
  rintro σ2 r2 ⟨g1, g2, g3, g4⟩
  have hR2 : E.Regs σ2.loc := hR1.frame fun y _ => by rw [g1]
  have low2 : ∀ z, z < E.fr → σ2.mem z = σ.mem z := fun z hz => by
    rw [g4 z (Or.inl (by omega)), hm1]
  have hrow : ∀ τ, τ < E.T → ∀ i, i < E.nI → E.partTab+τ*E.nI+i < E.fr := fun τ hτ i hi => by
    have := h2q3_idx_lt hτ hi; omega
  refine IEnds.thenI (E.T*(20*E.F+40*E.nI+38)+13*(E.T*E.F*E.NC)+30)
    (h2q3s7c_count hS hR2 htop hpart hT (fun τ hτ i hi => g2 (hpl τ hτ i hi))
      (fun τ hτ i hi => by rw [low2 _ (hrow τ hτ i hi)]; exact hpv τ hτ i hi)) (by omega) ?_
  rintro σ3 r3 ⟨hR3, s3, n3, z3, o3⟩
  have low3 : ∀ z, z < E.fr → σ3.mem z = σ.mem z := fun z hz => by
    rw [o3 z (Or.inl (by omega)), low2 z hz]
  have l23 := hR3.get 23 (z := E.top) (by decide) rfl
  refine IEnds.setI (IPR.var l23) (by simp only [Expr.cost]; omega) fun σ4 a4 o4 m4 => ?_
  have q4 : ∀ y, y ≠ 24 → σ4.loc y = σ3.loc y := o4
  have hR4 : E.Regs σ4.loc := hR3.frame fun y hy => q4 y (by omega)
  have low4 : ∀ z, z < E.fr → σ4.mem z = σ.mem z := fun z hz => by rw [m4]; exact low3 z hz
  have hcode : ∀ τ (c : (G.fam τ).Cls), h2Q3ClsCode (G.fam τ) c < E.NC := fun τ c => by
    have := h2q3s7c_clsCode_lt (G.fam τ) c
    rw [(hfam τ).1, (hfam τ).2, ← hNC (by have := τ.isLt; omega)] at this; exact this
  -- the globals
  have hG : 0 < T → H2Q3SGlobAt C G sel E.NC σ4.mem r3 E.fr E.dg := by
    intro hT0
    refine ⟨E.L, E.nmax, E.unitTab, E.nTab, E.cat, E.polTab, ?_, ?_, hfam, hNC hT0, fun τ f => ?_,
      h2q3s7c_in_mono hunitIn (g2.trans s3) (by omega), fun τ f => ?_, ?_,
      h2q3s7c_catAt_frame (hcat hT0) low4 (g2.trans s3) (by omega), fun τ c hv f => ?_,
      h2q3s7c_in_mono hpolIn (g2.trans s3) (by omega)⟩
    · intro i hi
      simp only [List.length_cons, List.length_nil] at hi
      rw [m4, o3 _ (Or.inl (by omega))]
      have := (g3 i (by simp; omega)).1
      rw [Nat.add_zero] at this
      rw [this]
      interval_cases i <;> simp <;> rw [hR1 _ (by decide)] <;> simp [H2q3s7cD.vals, eT, eF, hanc]
    · exact ⟨Nat.zero_le _, by omega, h2q3s7c_dense_of fun i hi => s3 (by
        have := (g3 i (by simp; omega)).2; rw [Nat.add_zero] at this; exact this)⟩
    · refine (hunit τ f).congr fun i hi => low4 _ ?_
      simp only [List.length_cons, List.length_map, List.length_range] at hi
      have := h2q3_idx_lt (h2q3_idx_lt τ.isLt f.isLt) (show i < E.L+2 by omega)
      have := hunitIn.2.1; omega
    · have hτ : τ.val < E.T := by rw [eT]; exact τ.isLt
      have hf : f.val < E.F := by rw [eF]; exact f.isLt
      have e1 := (n3 τ.val hτ f.val hf).1
      rw [eF] at e1
      rw [m4, e1, ← hnI τ f, h2q3s7c_sites_congr _ _ _ _ fun i hi => low2 _ (hrow _ hτ i hi)]
    · refine ⟨Nat.zero_le _, by rw [← eT, ← eF]; omega, h2q3s7c_dense_of fun i hi => ?_⟩
      rw [← eT, ← eF] at hi
      have hF' : 0 < E.F := by omega
      have e1 := Nat.div_add_mod i E.F
      have e2 : i / E.F < E.T := (Nat.div_lt_iff_lt_mul hF').2 hi
      have := (n3 (i/E.F) e2 (i%E.F) (Nat.mod_lt _ hF')).2
      rw [show E.nTab+i = E.nTab+i/E.F*E.F+i%E.F by rw [Nat.mul_comm] at e1; omega]; exact this
    · refine (hpol τ c hv f).congr fun i hi => low4 _ ?_
      simp only [List.length_cons, List.length_nil] at hi
      have := h2q3_idx_lt (h2q3_idx_lt (h2q3_idx_lt τ.isLt (hcode τ c)) f.isLt) (show i < 2 by omega)
      have := hpolIn.2.1; omega
  have h24 : σ4.loc 24 = (E.top : ℤ) := a4
  have hdgT : E.dg+E.T*E.F*E.L+E.T*E.F ≤ E.top := by omega
  refine IEnds.thenI (∑ t ∈ Finset.range T, (h2q3s7cTT G E c1 c2 t+8)+6)
    (h2q3s7c_main hCl hUR hS hdep eF eT hF0 (fun τ => (hfam τ).1) (fun τ => (hfam τ).2)
      hG hUW hOW hnS hsum hR4 h24 (by omega)) (by simp only [Expr.cost]; omega) ?_
  rintro σ5 r5 ⟨bump', b1, b2, b3, b4, b5, b6, b7⟩
  have l0 : σ5.loc 24 = (bump' : ℤ) := b2
  refine IEnds.setI (IPR.var l0) (by simp only [Expr.cost]; omega) fun σ6 a6 o6 m6 => ?_
  have q6 : ∀ y, y ≠ 0 → σ6.loc y = σ5.loc y := o6
  refine IEnds.setI (IPR.addN (IPR.var a6) (IPR.const (n := 7) (by omega)) (cS _ (by omega)))
    (by simp only [Expr.cost]; omega) fun σ7 a7 o7 m7 => ?_
  have q7 : ∀ y, y ≠ 29 → σ7.loc y = σ6.loc y := o7
  have k0 : σ7.loc 0 = (bump' : ℤ) := by rw [q7 0 (by decide)]; exact a6
  refine (h2q3s7c_stores hS 0 [29,3,4,5,6,7,22] 0 σ7 r5 bump' k0 (by simp; omega)).mono
    (by simp; omega) ?_
  rintro σ8 r8 ⟨e1, e2, e3, e4⟩
  have reg : ∀ y, y < 24 → y ≠ 0 → σ7.loc y = ((E.vals.getD y 0 : ℕ) : ℤ) := fun y hy h0' => by
    rw [q7 y (by omega), q6 y h0', b1 y hy]; exact hR4 y hy
  have mem75 : ∀ z, σ7.mem z = σ5.mem z := fun z => by rw [m7, m6]
  have same8 : ∀ z, z < bump' → σ8.mem z = σ5.mem z := fun z hz => by
    rw [e4 z (Or.inl (by omega)), mem75]
  refine ⟨bump', by rw [e1]; exact k0, b3, b4, ((g2.trans s3).trans b5).trans e2, fun z hz => ?_,
    fun i hi => ?_, fun i hi => (e3 i (by simpa using hi)).2, fun i hi => e2 (b5 (z3 i hi).2),
    b7.frame (fun z _ hz => same8 z hz) (fun i hi => same8 _ ?_) e2 le_rfl⟩
  · rw [same8 z (by omega), b6 z (by omega), low4 z hz]
  · have := (e3 i (by simpa using hi)).1
    rw [Nat.add_zero] at this
    rw [this]
    simp only [List.length_cons, List.length_nil] at hi
    interval_cases i
    · simp; rw [a7]; push_cast; ring
    all_goals simp; rw [reg _ (by decide) (by decide)]; simp [H2q3s7cD.vals]
  · have : T*E.NC*F = E.T*E.F*E.NC := by rw [eT, eF]; ring
    omega

end H2q3s5

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP7cCost` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P7c: the clock and the cells of the stage body
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

section

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp} {hc : D.AnchorsCapped}
  {F T : ℕ}

/-- The per-unit work term of `h2Q3SmpWork`. -/
def h2q3s7cW (G : H2MGeom D hc F T) (τ : Fin T) (f : Fin F) : ℕ :=
  (F+1)*(((G.fam τ).U f).L+2)+(((G.fam τ).U f).n+((G.fam τ).U f).L+2)^3+h2Q3SUW ((G.fam τ).U f)

theorem h2q3s7c_rowC_eq (G : H2MGeom D hc F T) (τ : Fin T) :
    h2q3s7cRowC G τ.val = ∑ f : Fin F, (h2Q3SCellsU ((G.fam τ).U f)+h2Q3SCtxW (G.fam τ).L) := by
  simp only [h2q3s7cRowC, τ.isLt, dif_pos]
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp [h2q3s7cUC, f.isLt]

theorem h2q3s7c_tu_le (G : H2MGeom D hc F T) (c1 c2 : ℕ) (τ : Fin T) (f : Fin F) :
    h2q3s7cTU G c1 c2 τ f.val+8 ≤ (c1+c2+68)*h2q3s7cW G τ f := by
  simp only [h2q3s7cTU, f.isLt, dif_pos, h2q3s7cW]
  have hL := (G.fam τ).hL f
  rw [hL]
  have h1 : 1 ≤ (F+1)*((G.fam τ).L+2) := Nat.one_le_iff_ne_zero.2 (by positivity)
  set a := (F+1)*((G.fam τ).L+2)
  set b := (((G.fam τ).U f).n+(G.fam τ).L+2)^3
  set u := h2Q3SUW ((G.fam τ).U f)
  nlinarith

theorem h2q3s7c_tt_le (G : H2MGeom D hc F T) (E : H2q3s7cD) (c1 c2 : ℕ) (hF0 : 0 < F) (hNC : 1 ≤ E.NC)
    (τ : Fin T) (eL : (G.fam τ).L = E.L) :
    h2q3s7cTT G E c1 c2 τ.val+8 ≤ (2*c1+c2+300)*(E.NC*∑ f : Fin F, h2q3s7cW G τ f) := by
  simp only [h2q3s7cTT, τ.isLt, dif_pos]
  set S := ∑ f : Fin F, h2q3s7cW G τ f with hS
  have f0 : Fin F := ⟨0, hF0⟩
  have hW0 : (F+1)*(E.L+2) ≤ S := by
    have h1 : h2q3s7cW G τ ⟨0, hF0⟩ ≤ S :=
      Finset.single_le_sum (f := fun f => h2q3s7cW G τ f) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    have h2 : (F+1)*(E.L+2) ≤ h2q3s7cW G τ ⟨0, hF0⟩ := by
      simp only [h2q3s7cW]; rw [(G.fam τ).hL, eL]; omega
    omega
  have hFL : F*(E.L+1)+1 ≤ (F+1)*(E.L+2) := by nlinarith
  have hsum : ∑ j ∈ Finset.range F, (h2q3s7cTU G c1 c2 τ j+8) ≤ (c1+c2+68)*S := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => h2q3s7cTU G c1 c2 τ j+8), hS, Finset.mul_sum]
    exact Finset.sum_le_sum fun f _ => h2q3s7c_tu_le G c1 c2 τ f
  rw [eL]
  have hc1 : c1*((F+1)*(E.L+2)) ≤ c1*S := Nat.mul_le_mul_left _ hW0
  have hin : c1*((F+1)*(E.L+2))+∑ j ∈ Finset.range F, (h2q3s7cTU G c1 c2 τ j+8)+40*(F*(E.L+1))+48 ≤
      (2*c1+c2+156)*S := by nlinarith
  have hNS := Nat.mul_le_mul_left E.NC hin
  have hS1 : S ≤ E.NC*S := Nat.le_mul_of_pos_left _ (by omega)
  nlinarith

theorem h2q3s7c_cells_le (G : H2MGeom D hc F T) (E : H2q3s7cD) (eF : E.F = F) (eT : E.T = T)
    (hNC1 : 1 ≤ E.NC) (eL : ∀ τ, (G.fam τ).L = E.L) :
    E.top+∑ t ∈ Finset.range T, E.NC*h2q3s7cRowC G t+7 ≤ E.fr+h2Q3SmpCells G E.NC := by
  have hX : ∑ t ∈ Finset.range T, E.NC*h2q3s7cRowC G t =
      E.NC*∑ τ : Fin T, ∑ f : Fin F, (h2Q3SCellsU ((G.fam τ).U f)+h2Q3SCtxW ((G.fam τ).U f).L) := by
    rw [← Fin.sum_univ_eq_sum_range (fun t => E.NC*h2q3s7cRowC G t), Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [h2q3s7c_rowC_eq]
    congr 1
    exact Finset.sum_congr rfl fun f _ => by rw [(G.fam τ).hL]
  have hC : h2Q3SmpCells G E.NC = 32+(T+1)*(F+1)+T*E.NC*F +
      (E.NC*∑ τ : Fin T, ∑ f : Fin F, (h2Q3SCellsU ((G.fam τ).U f)+h2Q3SCtxW ((G.fam τ).U f).L) +
       E.NC*∑ τ : Fin T, ∑ f : Fin F, (((G.fam τ).U f).n+((G.fam τ).U f).L+8)) := by
    unfold h2Q3SmpCells
    congr 1
    rw [← Nat.mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← Finset.sum_add_distrib]
  have hY : T*F*(E.L+8) ≤ ∑ τ : Fin T, ∑ f : Fin F, (((G.fam τ).U f).n+((G.fam τ).U f).L+8) := by
    calc T*F*(E.L+8) = ∑ τ : Fin T, ∑ f : Fin F, (E.L+8) := by simp [Finset.sum_const]; ring
      _ ≤ _ := Finset.sum_le_sum fun τ _ => Finset.sum_le_sum fun f _ => by
          rw [(G.fam τ).hL, eL τ]; omega
  set Y := ∑ τ : Fin T, ∑ f : Fin F, (((G.fam τ).U f).n+((G.fam τ).U f).L+8)
  have hNY : Y ≤ E.NC*Y := Nat.le_mul_of_pos_left _ (by omega)
  rw [hX, hC, E.top_eq, eT, eF]
  have e1 : T*E.NC*F = T*F*E.NC := by ring
  have e2 : (T+1)*(F+1) = T*F+T+F+1 := by ring
  have e3 : T*F*(E.L+8) = T*F*E.L+8*(T*F) := by ring
  omega

theorem h2q3s7c_time_le (G : H2MGeom D hc F T) (E : H2q3s7cD) (c1 c2 : ℕ) (hF0 : 0 < F)
    (eF : E.F = F) (eT : E.T = T) (enI : E.nI = h2QSites x hp) (hNC1 : 1 ≤ E.NC)
    (eL : ∀ τ, (G.fam τ).L = E.L) :
    E.T*(20*E.F+40*E.nI+38)+13*(E.T*E.F*E.NC)+∑ t ∈ Finset.range T, (h2q3s7cTT G E c1 c2 t+8)+400 ≤
      (2*c1+c2+1000)*(h2Q3SmpWork G E.NC+1) := by
  have hW : h2Q3SmpWork G E.NC = (T+1)*(h2QSites x hp+1)*(F+1)+E.NC*∑ τ : Fin T, ∑ f : Fin F,
      h2q3s7cW G τ f := rfl
  have hT : ∑ t ∈ Finset.range T, (h2q3s7cTT G E c1 c2 t+8) ≤
      (2*c1+c2+300)*(E.NC*∑ τ : Fin T, ∑ f : Fin F, h2q3s7cW G τ f) := by
    rw [← Fin.sum_univ_eq_sum_range (fun t => h2q3s7cTT G E c1 c2 t+8), Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun τ _ => h2q3s7c_tt_le G E c1 c2 hF0 hNC1 τ (eL τ)
  have hB : T*F ≤ ∑ τ : Fin T, ∑ f : Fin F, h2q3s7cW G τ f := by
    calc T*F = ∑ τ : Fin T, ∑ f : Fin F, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun τ _ => Finset.sum_le_sum fun f _ => by
          simp only [h2q3s7cW]
          have := Nat.mul_le_mul (show 1 ≤ F+1 by omega) (show 1 ≤ ((G.fam τ).U f).L+2 by omega)
          omega
  set B := ∑ τ : Fin T, ∑ f : Fin F, h2q3s7cW G τ f
  set s := h2QSites x hp
  rw [hW, eT, eF, enI]
  have hTF : T*F*E.NC ≤ E.NC*B := by rw [Nat.mul_comm E.NC]; exact Nat.mul_le_mul_right _ hB
  have hA : T*(20*F+40*s+38) ≤ 98*((T+1)*(s+1)*(F+1)) := by
    have e1 : (T+1)*(s+1)*(F+1) = T*s*F+T*s+T*F+T+s*F+s+F+1 := by ring
    have e2 : T*(20*F+40*s+38) = 20*(T*F)+40*(T*s)+38*T := by ring
    omega
  set M := E.NC*B
  set A := (T+1)*(s+1)*(F+1)
  have k1 : 98*A ≤ (2*c1+c2+1000)*A := Nat.mul_le_mul_right _ (by omega)
  have k2 : (2*c1+c2+300)*M+13*M ≤ (2*c1+c2+1000)*M := by nlinarith
  have k3 : (2*c1+c2+1000)*(A+M+1) = (2*c1+c2+1000)*A+(2*c1+c2+1000)*M+(2*c1+c2+1000) := by ring
  omega

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP7cDrv` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P7c: the driver specification
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

theorem h2q3s7c_dense_get {live : Set ℤ} {a l i : ℕ} (h : oracleLightDenseSpan live a l) (hi : i < l) :
    ((a+i : ℕ) : ℤ) ∈ live := by
  have := h i (by omega) (by exact_mod_cast hi); push_cast; exact this

namespace H2q3s5

set_option maxHeartbeats 1000000 in
theorem h2q3s7c_driver_meets {C : MixCert} {Q : H2MDictReq} {ps : PlanStage} {c1 c2 : ℕ}
    {A : H2Q3SAddr} {P : Program}
    (hCl : H2Q3SClassSpec C c1 A P) (hUR : H2Q3SUnitRunSpec c2 A P)
    (hP : P[A.driver]? = some (h2q3s7cBody A.valid A.ctx A.unitRun)) :
    H2Q3SDriverSpec C Q ps (2*c1+c2+1000) A P := by
  intro lim d x _ hp hn source plan b hb mem live r fr rd frd cat sh pre pol L nmax NC D hc F T G sel
    entC hrec hrecL hrfr hBase hPol hNC hS hdep hcells hUW hOW
  have hw := hS.const_le
  have hsp := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsp
  obtain ⟨hfrd, hDA, hfamB, hcatB, -⟩ := id hBase
  obtain ⟨hF0, hDN, -⟩ := hDA
  obtain ⟨ra, fra, dsc, geo, e, hS4, hL4, hfra, hrd4, -, hNat, hGeo⟩ := hDN
  obtain ⟨nG, siteTab, capTab, reqTab, jobTab, qwTab, widTab, eG, hdSeg, hdL, hd9, -⟩ := hNat
  obtain ⟨L', nmax', partTab, pickTab, unitTab, hgSeg, hgL, hg7, hfam', hpartV, hsites, hunit, -,
    hpartB, hpartL, -, -, hunitB, hunitL⟩ := hGeo
  obtain ⟨polTab, entTab, hpSeg, hpL, hp3, hNCle, hpolB, hpolL, -, -, hpolE⟩ := id hPol
  obtain ⟨E, eb, er, efr, erd, ecat, esh, epre, epol, edsc, egeo, eanc, enI, eF, eT, eL, enm, epart,
      eunit, eNC, epolT⟩ : ∃ E : H2q3s7cD, E.b = b ∧ E.r = r ∧ E.fr = fr ∧ E.rd = rd ∧ E.cat = cat ∧
      E.sh = sh ∧ E.pre = pre ∧ E.pol = pol ∧ E.dsc = dsc ∧ E.geo = geo ∧ E.anchor = D.anchor ∧
      E.nI = h2QSites x hp ∧ E.F = F ∧ E.T = T ∧ E.L = L' ∧ E.nmax = nmax' ∧ E.partTab = partTab ∧
      E.unitTab = unitTab ∧ E.NC = NC ∧ E.polTab = polTab :=
    ⟨⟨b, r, fr, rd, cat, sh, pre, pol, dsc, geo, D.anchor, h2QSites x hp, F, T, L', nmax', partTab,
      unitTab, NC, polTab⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl⟩
  have hNC1 : 1 ≤ NC := by rw [hNC]; exact Nat.one_le_pow _ _ (by omega)
  have hLL : 0 < T → L = L' ∧ nmax = nmax' := fun h =>
    ⟨(hfamB ⟨0, h⟩).1.symm.trans (hfam' ⟨0, h⟩).1, (hfamB ⟨0, h⟩).2.symm.trans (hfam' ⟨0, h⟩).2⟩
  have eL' : ∀ τ, (G.fam τ).L = E.L := fun τ => by rw [eL]; exact (hfam' τ).1
  have hcl := h2q3s7c_cells_le G E eF eT (by omega) eL'
  rw [eNC, efr] at hcl
  have hTop := E.top_eq
  have hTP : T ≤ T*NC*F*2 := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl T) hNC1) hF0) (show 1 ≤ 2 by omega)
    simpa using this
  have hM : E.LMem lim mem live := by
    refine ⟨by omega, by omega, ?_, ?_, ?_, ?_, ?_, fun i hi => by rw [er]; exact h2q3s7c_dense_get hrecL hi,
      by omega, ?_, ?_, fun i hi => by rw [erd]; exact h2q3s7c_dense_get hL4 hi, by omega, ?_, ?_,
      fun i hi => by rw [edsc]; exact h2q3s7c_dense_get hdL hi, by omega, ?_, ?_, ?_, ?_, ?_, ?_,
      fun i hi => by rw [egeo]; exact h2q3s7c_dense_get hgL hi, by omega, ?_, ?_,
      fun i hi => by rw [epol]; exact h2q3s7c_dense_get hpL hi⟩
    · rw [er, erd]; simpa using hrec 1 (by simp)
    · rw [er, ecat]; simpa using hrec 2 (by simp)
    · rw [er, esh]; simpa using hrec 3 (by simp)
    · rw [er, epre]; simpa using hrec 4 (by simp)
    · rw [er, epol]; simpa using hrec 5 (by simp)
    · rw [erd, edsc]; simpa using hS4 2 (by simp)
    · rw [erd, egeo]; simpa using hS4 3 (by simp)
    · rw [edsc, enI]; simpa using hdSeg 0 (by simp)
    · rw [edsc, eanc]; simpa using hdSeg 4 (by simp)
    · rw [egeo, eF]; simpa using hgSeg 0 (by simp)
    · rw [egeo, eT]; simpa using hgSeg 1 (by simp)
    · rw [egeo, eL]; simpa using hgSeg 2 (by simp)
    · rw [egeo, enm]; simpa using hgSeg 3 (by simp)
    · rw [egeo, epart]; simpa using hgSeg 4 (by simp)
    · rw [egeo, eunit]; simpa using hgSeg 6 (by simp)
    · rw [epol, eNC]; simpa using hpSeg 0 (by simp)
    · rw [epol, epolT]; simpa using hpSeg 1 (by simp)
  have hsumW : ∀ τ : Fin T, ((∑ f : Fin F, (((G.fam τ).U f).n+1) : ℕ) : ℤ) ≤ lim.word := by
    intro τ
    have hT0 : 0 < T := by have := τ.isLt; omega
    have h1 : ∑ f : Fin F, (((G.fam τ).U f).n+1) ≤ ∑ f : Fin F, (nmax'+1) :=
      Finset.sum_le_sum fun f _ => by have := (G.fam τ).hn f; rw [(hfam' τ).2] at this; omega
    have h2 : nmax'+1 ≤ NC := by
      rw [hNC, (hLL hT0).2]; exact Nat.le_self_pow (by positivity) _
    have h3 : F*(nmax'+1) ≤ T*NC*F*2 := by
      have := Nat.mul_le_mul (Nat.mul_le_mul (show 1 ≤ T by omega) h2) (le_refl F)
      have e : F*(nmax'+1) = 1*(nmax'+1)*F := by ring
      omega
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
    exact cS _ (by omega)
  have hB := h2q3s7c_body (P := P) (d := d) (E := E) (G := G) (sel := sel) (A := A) (c1 := c1) (c2 := c2)
    (σ := ⟨frame [(b : ℤ),(r : ℤ),(fr : ℤ)], mem⟩) (r := live)
    hCl hUR hS hdep eF eT hF0 (by rw [eb]; rfl) (by rw [er]; rfl) (by rw [efr]; rfl) hM
    (by rw [epart, eT, enI, efr]; omega) (by rw [eT, efr]; omega)
    (fun τ hτ i hi => by
      rw [eT] at hτ; rw [enI] at hi ⊢; rw [epart]
      have := h2q3s7c_dense_get hpartL (h2q3_idx_lt hτ hi)
      rwa [Nat.add_assoc])
    (fun τ hτ i hi => by
      rw [eT] at hτ; rw [enI] at hi ⊢; rw [epart, eF]
      obtain ⟨f, hf⟩ := hpartV ⟨τ, hτ⟩ ⟨i, hi⟩
      exact ⟨f.val, f.isLt, hf⟩)
    (fun τ f => by simp only [enI, epart]; exact (hsites τ f).1)
    (fun τ => by rw [eL, enm]; exact hfam' τ)
    (fun hT0 => by rw [eNC, enm, eL, hNC, (hLL hT0).1, (hLL hT0).2])
    (fun τ f => by rw [eunit, eL]; exact hunit τ f)
    ⟨Nat.zero_le _, by rw [eunit, eL, efr]; omega, by rw [eunit, eL]; exact hunitL⟩
    (fun hT0 => by
      rw [eL, ecat, efr, ← (hLL hT0).1]
      exact h2q3s7c_catAt_frame hcatB (fun _ _ => rfl) subset_rfl (by omega))
    (fun τ c hv f => by rw [epolT, eNC]; exact (hpolE τ c hv).2 f)
    ⟨Nat.zero_le _, by rw [epolT, eNC, efr]; omega, by rw [epolT, eNC]; exact hpolL⟩
    eanc
    (fun hT0 => by rw [eL, ← (hLL hT0).1]; exact hUW hT0)
    (fun hT0 => by rw [eL, ← (hLL hT0).1]; exact hOW hT0)
    (fun τ f => by
      rw [← (hsites τ f).1]; unfold h2MUnitSites
      exact (List.length_filter_le _ _).trans (by simp))
    hsumW (by rw [eNC]; omega)
  obtain ⟨σ', t, r', hexec, ht, bump', k0, ktop, kb, ksub, klow, kseg, klive, ksmpL, kdone⟩ := hB
  have htime : E.T*(20*E.F+40*E.nI+38)+13*(E.T*E.F*E.NC)+
      ∑ t ∈ Finset.range T, (h2q3s7cTT G E c1 c2 t+8)+400 ≤ (2*c1+c2+1000)*(h2Q3SmpWork G NC+1) := by
    rw [← eNC]; exact h2q3s7c_time_le G E c1 c2 hF0 eF eT enI (by omega) eL'
  have hfr : fr ≤ E.top := by omega
  have low' : ∀ z, z < r → σ'.mem z = mem z := fun z hz => klow z (by omega)
  rw [eNC] at kdone ksmpL kb
  rw [erd, ecat, esh, epre, epol] at kseg
  have hTF : E.T*E.F*NC = T*NC*F := by rw [eT, eF]; ring
  have hTF' : E.T*E.F*E.NC = T*NC*F := by rw [eNC]; exact hTF
  have hTop2 : E.top = E.smpTab+E.T*E.F*E.NC := rfl
  refine ⟨_, hP, σ', t, r', bump', bump'+7, E.smpTab, ht.trans htime, hexec, k0, by omega, rfl,
    by omega, by simpa using kseg 0 (by simp), by simpa using klive 0 (by omega), fun z hz => klow z
    (by omega), kseg, h2q3s7c_dense_of klive, h2q3s7c_base_frame hBase low' ksub (by omega),
    h2q3s7c_polAt_frame C hPol low' ksub (by omega), ?_⟩
  refine ⟨by omega, h2q3s7c_dense_of fun i hi => ksmpL i (by omega), fun τ c hv f => ?_⟩
  have hcode : h2Q3ClsCode (G.fam τ) c < NC := lt_of_lt_of_le (h2q3s7c_clsCode_lt (G.fam τ) c) (hNCle τ)
  obtain ⟨base, e1, -, e3, e4, e5⟩ := kdone τ c hv f (h2q3_idx_lt (h2q3_idx_lt τ.isLt hcode) f.isLt)
  refine ⟨base, e1, by omega, e4, fun p => ?_⟩
  obtain ⟨ptr, s1, s2, -, s4, s5⟩ := e5 p
  exact ⟨ptr, s1, s2, by omega, s5⟩

end H2q3s5

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP7cPart` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P7c: the driver part
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

/-- The library: the stage body alone. -/
def h2q3s7cLib (A : H2Q3SAddr) : Program := [h2q3s7cBody A.valid A.ctx A.unitRun]

def h2q3s7cPart (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) (c1 c2 : ℕ) :
    H2Q3SPart 1 (fun A _ => A.driver)
      (fun A P => H2Q3SClassSpec C c1 A P ∧ H2Q3SUnitRunSpec c2 A P)
      (H2Q3SDriverSpec C Q ps (2*c1+c2+1000)) where
  lib := h2q3s7cLib
  len := 1
  hlen := fun _ => rfl
  ent := ![0]
  spec := by
    intro A P base hown hinst hneed
    have hA : A.driver = base := by simpa using hown 0
    have hP : P[A.driver]? = some (h2q3s7cBody A.valid A.ctx A.unitRun) := by
      rw [hA]; simpa [h2q3s7cLib] using hinst 0 (by simp [h2q3s7cLib])
    exact H2q3s5.h2q3s7c_driver_meets hneed.1 hneed.2 hP

/-- (P7c, L) The stage body. -/
theorem h2Q3S_p7c_driver_done : type_of% @h2Q3S_p7c_driver :=
  fun C Q ps c1 c2 => ⟨2*c1+c2+1000, ⟨h2q3s7cPart C Q ps c1 c2⟩⟩

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2Q3S_p7c_driver_done

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabA2Code` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables, A2: the code of the graded channel visitor

Frame `[cx]`, then `1 cut, 2 sh, 3 u0, 4 aA (the coordinates), 5 S = 2M, 6 a = aA+S+4 (the arena
of a channel), 7 j (the size), 8 c (the channel counter `pre j+g`), 9 more, 10 tmp`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam Finset

noncomputable section

/-- One channel: its rank, the call, the next subset. -/
def wbA2Inner (pStep pB : ℕ) : Stmt :=
  .set 10 (v 8 *' v 2 +' v 3) ;;
  .call pB [v 0, v 4, v 7, v 10, v 6] 10 ;;
  .set 8 (v 8 +' k 1) ;;
  .call pStep [v 7, v 5, v 4] 9 ;; .skip

/-- One size. -/
def wbA2Outer (pSuf pStep pB : ℕ) : Stmt :=
  .call pSuf [v 7, v 4, k 0] 10 ;; .set 9 (k 1) ;;
  .while (k 0 <' v 9) (wbA2Inner pStep pB) ;; .set 7 (v 7 +' k 1) ;; .skip

def wbA2Body (pSuf pStep pB : ℕ) : Stmt :=
  .set 1 (M (v 0 +' k 3)) ;; .set 2 (M (v 0 +' k 4)) ;; .set 3 (M (v 0 +' k 5)) ;;
  .set 4 (M (v 0 +' k 9)) ;; .set 5 (M (v 0 +' k 14)) ;; .set 6 (v 4 +' v 5 +' k 4) ;;
  .set 7 (k 0) ;; .set 8 (k 0) ;;
  .while (v 7 <' v 1) (wbA2Outer pSuf pStep pB) ;; .set 0 (k 0)

def wbA2Lib (B : WBCh) (base : ℕ) : Program :=
  [wbA2Body (base+1) (base+3) (base+4+B.entry), selectorSubsetSuffixBody, selectorSubsetPivotBody,
    selectorSubsetStepBody (base+2) (base+1)] ++ B.lib (base+4)

/-- The register list. -/
def wbA2Fr (cx cut sh u0 aA S a j c more tmp : ℤ) : List ℤ :=
  [cx, cut, sh, u0, aA, S, a, j, c, more, tmp]

theorem wbA2Lib_installed (B : WBCh) {P : Program} {base : ℕ} (h : Installed P base (wbA2Lib B base)) :
    P[base+0]? = some (wbA2Body (base+1) (base+3) (base+4+B.entry)) ∧
    P[base+1]? = some selectorSubsetSuffixBody ∧ P[base+2]? = some selectorSubsetPivotBody ∧
    P[base+3]? = some (selectorSubsetStepBody (base+2) (base+1)) ∧
    Installed P (base+4) (B.lib (base+4)) := by
  unfold wbA2Lib at h
  refine ⟨?_,?_,?_,?_,?_⟩
  · have := h 0 (by simp); simpa using this
  · have := h 1 (by simp); simpa using this
  · have := h 2 (by simp); simpa using this
  · have := h 3 (by simp); simpa using this
  · intro i hi
    have := h (4+i) (by simp; omega)
    rw [show base+(4+i) = base+4+i by omega] at this
    rw [this, List.getElem?_append_right (by simp)]
    simp

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_IColsEmit` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, index stage, cols part: the triple writers

`l2wcCopyBody`, `l2wcSlabBody`, `l2wcClassBody` write the lists `l2wcCopyList`,
`l2wcSlabList`, `l2wcList` as consecutive triples at `lp+3·cnt` and return the new count.
-/

namespace APSPResearch
namespace Frontier

open Light

noncomputable section

/-- The triples of `l` at `lp+3·(cnt+b)`. -/
def L2WCWrote (mem : ℕ → ℤ) (lp cnt : ℕ) (l : List (ℕ × ℕ × ℕ)) : Prop :=
  ∀ b (h : b < l.length), Seg mem (lp+3*(cnt+b)) [(l[b].1 : ℤ),(l[b].2.1 : ℤ),(l[b].2.2 : ℤ)]

theorem L2WCWrote.snoc {mem : ℕ → ℤ} {lp cnt : ℕ} {l : List (ℕ × ℕ × ℕ)} (h : L2WCWrote mem lp cnt l)
    {a b c : ℕ} (hs : Seg mem (lp+3*(cnt+l.length)) [(a : ℤ),(b : ℤ),(c : ℤ)]) :
    L2WCWrote mem lp cnt (l ++ [(a,b,c)]) := by
  intro i hi
  rw [List.length_append,List.length_singleton] at hi
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h'|rfl
  · rw [List.getElem_append_left h']; exact h i h'
  · rw [List.getElem_append_right (le_refl _)]; simpa using hs

theorem L2WCWrote.append {mem : ℕ → ℤ} {lp cnt : ℕ} {l₁ l₂ : List (ℕ × ℕ × ℕ)}
    (h₁ : L2WCWrote mem lp cnt l₁) (h₂ : L2WCWrote mem lp (cnt+l₁.length) l₂) :
    L2WCWrote mem lp cnt (l₁ ++ l₂) := by
  intro i hi
  rw [List.length_append] at hi
  by_cases h' : i < l₁.length
  · rw [List.getElem_append_left h']; exact h₁ i h'
  · rw [List.getElem_append_right (by omega)]
    have := h₂ (i-l₁.length) (by omega)
    rwa [show cnt+l₁.length+(i-l₁.length) = cnt+i by omega] at this

theorem L2WCWrote.mono {mem mem' : ℕ → ℤ} {lp cnt : ℕ} {l : List (ℕ × ℕ × ℕ)} (h : L2WCWrote mem lp cnt l)
    (hK : ∀ z, lp+3*cnt ≤ z → z < lp+3*(cnt+l.length) → mem' z = mem z) :
    L2WCWrote mem' lp cnt l := by
  intro i hi j hj
  have hj3 : j < 3 := by simpa using hj
  rw [hK _ (by omega) (by omega)]
  exact h i hi j hj

theorem l2wc_k_safe {lim : Limits} {σ : State} {c : ℕ} (h : (c : ℤ) ≤ lim.word) : (k c).Safe lim σ := h

theorem L2WCWrote.nil (mem : ℕ → ℤ) (lp cnt : ℕ) : L2WCWrote mem lp cnt [] := fun i hi => by simp at hi

theorem l2wc_dense_append {r : Set ℤ} {base a b : ℤ} (h1 : oracleLightDenseSpan r base a)
    (h2 : oracleLightDenseSpan r (base+a) b) : oracleLightDenseSpan r base (a+b) := by
  intro i h0 h1'
  by_cases h : i < a
  · exact h1 i h0 h
  · have := h2 (i-a) (by omega) (by omega)
    rwa [show base+a+(i-a) = base+i by ring] at this

theorem l2wc_dense_mono {r r' : Set ℤ} {base a : ℤ} (h : oracleLightDenseSpan r base a) (hs : r ⊆ r') :
    oracleLightDenseSpan r' base a := fun i h0 h1 => hs (h i h0 h1)

theorem l2wc_slabList_succ (slab j : ℕ) (code act : ℕ → ℕ) (κ : ℕ) :
    l2wcSlabList slab (j+1) code act κ = l2wcSlabList slab j code act κ ++
      (if code j = κ then l2wcCopyList slab j (act j) else []) := by
  unfold l2wcSlabList
  rw [List.range_succ,List.filter_append,List.flatMap_append]
  by_cases h : code j = κ <;> simp [h]

theorem l2wc_slabList_length (slab j : ℕ) (code act : ℕ → ℕ) (κ : ℕ) :
    (l2wcSlabList slab j code act κ).length =
      ∑ c ∈ Finset.range j, (if code c = κ then act c else 0) := by
  induction j with
  | zero => simp [l2wcSlabList]
  | succ j ih =>
    rw [l2wc_slabList_succ,List.length_append,ih,Finset.sum_range_succ]
    by_cases h : code j = κ <;> simp [h,l2wcCopyList]

theorem l2wc_list_succ (j copies : ℕ) (code act : ℕ → ℕ) (κ : ℕ) :
    l2wcList (j+1) copies code act κ = l2wcList j copies code act κ ++ l2wcSlabList j copies code act κ := by
  unfold l2wcList
  rw [List.range_succ,List.flatMap_append]
  simp

theorem l2wc_list_length (j copies : ℕ) (code act : ℕ → ℕ) (κ : ℕ) :
    (l2wcList j copies code act κ).length =
      ∑ s ∈ Finset.range j, (l2wcSlabList s copies code act κ).length := by
  induction j with
  | zero => simp [l2wcList]
  | succ j ih => rw [l2wc_list_succ,List.length_append,ih,Finset.sum_range_succ]

theorem l2wc_sum_affine (n a b : ℕ) (f : ℕ → ℕ) :
    ∑ s ∈ Finset.range n, (a+b*f s) = n*a+b*∑ s ∈ Finset.range n, f s := by
  rw [Finset.sum_add_distrib,Finset.mul_sum]; simp [mul_comm]

theorem l2wc_sum_mono {f : ℕ → ℕ} {j n : ℕ} (h : j ≤ n) :
    ∑ c ∈ Finset.range j, f c ≤ ∑ c ∈ Finset.range n, f c :=
  Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 h)

/-- Time of the copy writer. -/
def l2wcCopyTime (len : ℕ) : ℕ := 50*len+20

/-- Time of the slab writer. -/
def l2wcSlabTime (copies len : ℕ) : ℕ := 100*copies+50*len+20

/-- Time of the class writer. -/
def l2wcClassTime (slabs copies len : ℕ) : ℕ := slabs*(100*copies+60)+50*len+20

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- (part) The copy writer. -/
theorem l2wc_copy_imeets {p lp cnt slab c len : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    (hp : P[p]? = some l2wcCopyBody) (hw : (lim.space : ℤ) ≤ lim.word) (h100 : (100 : ℤ) ≤ lim.word)
    (hsp : lp+3*(cnt+len) ≤ lim.space) :
    IMeets lim P p d [(lp : ℤ),(cnt : ℤ),(slab : ℤ),(c : ℤ),(len : ℤ)] μ r (l2wcCopyTime len)
      fun ret μ' r' => ret = ((cnt+len : ℕ) : ℤ) ∧ L2WCWrote μ' lp cnt (l2wcCopyList slab c len) ∧
        (∀ z, (z < lp+3*cnt ∨ lp+3*(cnt+len) ≤ z) → μ' z = μ z) ∧ r ⊆ r' ∧
        oracleLightDenseSpan r' (lp+3*cnt) (3*len) := by
  have hspZ : ((lp+3*(cnt+len) : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hsp
  push_cast at hspZ
  let I : ℕ → State → Set ℤ → Prop := fun j σ r' =>
    σ.loc 0 = lp ∧ σ.loc 1 = ((cnt+j : ℕ) : ℤ) ∧ σ.loc 2 = slab ∧ σ.loc 3 = c ∧ σ.loc 4 = len ∧
    L2WCWrote σ.mem lp cnt (l2wcCopyList slab c j) ∧
    (∀ z, (z < lp+3*cnt ∨ lp+3*(cnt+j) ≤ z) → σ.mem z = μ z) ∧ r ⊆ r' ∧
    oracleLightDenseSpan r' (lp+3*cnt) (3*j)
  refine IMeets.of_body hp ?_
  unfold l2wcCopyBody l2wcCopyTime
  refine IEnds.seq (len*31+6) (Q₁ := fun σ r' => I len σ r') ?_ ?_ (by omega)
  · refine IEnds.for I len 23 ?_ ?_ (fun σ r' _ h => h) ?_ (by push_cast; omega)
      (by simp only [Expr.cost]; omega)
    · refine ⟨by simp [frame],by simp [frame],by simp [frame],by simp [frame],by simp [frame],
        L2WCWrote.nil _ _ _,fun z _ => rfl,subset_rfl,fun i h0 h1 => by simp at h1; omega⟩
    · rintro j σ r' hj h5 ⟨i0,i1,i2,i3,i4,iW,iM,iL,iD⟩
      have hq : lp+3*(cnt+j)+2 < lim.space := by omega
      refine IEnds.setThen (x := 6) ((lp+3*(cnt+j) : ℕ) : ℤ) ?_ ?_ ?_ (by simp only [Expr.cost]; omega) ?_
      · refine ⟨trivial,⟨l2wc_k_safe (by omega),trivial,?_⟩,?_⟩
        · simp only [Expr.val,Op.eval,i1,abs_le]; push_cast; constructor <;> omega
        · simp only [Expr.val,Op.eval,i0,i1,abs_le]; push_cast; constructor <;> omega
      · simp only [Expr.val,Op.eval,i0,i1]; push_cast; ring
      · simp [OracleNativeExpressionReads]
      refine IEnds.storeThen (lp+3*(cnt+j)) (slab : ℤ) trivial (by simp [Expr.val]) trivial
        (by simp [Expr.val,i2]) (by omega) trivial trivial (by simp only [Expr.cost]; omega) ?_
      refine IEnds.storeThen (lp+3*(cnt+j)+1) (c : ℤ) ⟨trivial,l2wc_k_safe (by omega),?_⟩
        (by simp [Expr.val,Op.eval]) trivial (by simp [Expr.val,Function.update_apply,i3])
        (by omega) ⟨trivial,trivial⟩ trivial (by simp only [Expr.cost]; omega) ?_
      · simp only [Expr.val,Op.eval,Function.update_self,abs_le]; push_cast; constructor <;> omega
      refine IEnds.storeThen (lp+3*(cnt+j)+2) (j : ℤ) ⟨trivial,l2wc_k_safe (by omega),?_⟩
        (by simp [Expr.val,Op.eval]) trivial (by simp [Expr.val,Function.update_apply,h5])
        (by omega) ⟨trivial,trivial⟩ trivial (by simp only [Expr.cost]; omega) ?_
      · simp only [Expr.val,Op.eval,Function.update_self,abs_le]; push_cast; constructor <;> omega
      refine IEnds.set ⟨trivial,l2wc_k_safe (by omega),?_⟩ ⟨trivial,trivial⟩ (by simp only [Expr.cost]; omega) ?_
      · simp only [Expr.val,Op.eval,Function.update_apply,i1]; simp only [abs_le]; push_cast
        constructor <;> omega
      have hv1 : (v 1 +' k 1).val ⟨Function.update σ.loc 6 ((lp+3*(cnt+j) : ℕ) : ℤ),
          Function.update (Function.update (Function.update σ.mem (lp+3*(cnt+j)) (slab : ℤ))
            (lp+3*(cnt+j)+1) (c : ℤ)) (lp+3*(cnt+j)+2) (j : ℤ)⟩ = ((cnt+(j+1) : ℕ) : ℤ) := by
        simp [Expr.val,Op.eval,Function.update_apply,i1]; ring
      have hlist : l2wcCopyList slab c (j+1) = l2wcCopyList slab c j ++ [(slab,c,j)] := by
        simp [l2wcCopyList,List.range_succ]
      have hlen : (l2wcCopyList slab c j).length = j := by simp [l2wcCopyList]
      refine ⟨by simp [Function.update_apply,h5],?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      · simp [Function.update_apply,i0]
      · simp only [Function.update_apply]; simp [hv1,i1]; push_cast; ring
      · simp [Function.update_apply,i2]
      · simp [Function.update_apply,i3]
      · simp [Function.update_apply,i4]
      · dsimp only
        rw [hlist]
        refine L2WCWrote.snoc (iW.mono fun z h1 h2 => ?_) ?_
        · rw [hlen] at h2
          rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega),
            Function.update_of_ne (by omega)]
        · rw [hlen]
          intro i hi
          have hi3 : i < 3 := by simpa using hi
          interval_cases i <;> simp [Function.update_apply]
      · intro z hz
        dsimp only
        rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)]
        exact iM z (by omega)
      · exact iL.trans ((Set.subset_insert _ _).trans ((Set.subset_insert _ _).trans
          (Set.subset_insert _ _)))
      · intro i h0 h1
        by_cases hi : i < 3*j
        · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (iD i h0 hi)))
        · have : i = 3*j ∨ i = 3*j+1 ∨ i = 3*j+2 := by push_cast at h1; omega
          rcases this with rfl|rfl|rfl
          · refine Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ?_)
            convert Set.mem_insert _ _ using 1; push_cast; ring
          · refine Set.mem_insert_of_mem _ ?_
            convert Set.mem_insert _ _ using 1; push_cast; ring
          · convert Set.mem_insert _ _ using 1; push_cast; ring
    · rintro j σ r' hj h5 ⟨i0,i1,i2,i3,i4,-⟩
      exact ⟨trivial,by simp [Expr.val,i4],trivial⟩
  · rintro σ r' ⟨i0,i1,i2,i3,i4,iW,iM,iL,iD⟩
    refine IEnds.set trivial trivial (by simp only [Expr.cost]; omega) ⟨by simp [Expr.val,i1],iW,iM,iL,iD⟩

/-- (part) The slab writer. -/
theorem l2wc_slab_imeets {p pCopy lp cnt slab copies codes lengths κ : ℕ} {μ : ℕ → ℤ}
    {r : Set ℤ} (code act : ℕ → ℕ)
    (hp : P[p]? = some (l2wcSlabBody pCopy)) (hCopy : P[pCopy]? = some l2wcCopyBody)
    (hd : d < lim.depth) (hw : (lim.space : ℤ) ≤ lim.word) (h100 : (100 : ℤ) ≤ lim.word)
    (hcode : ∀ c < copies, μ (codes+c) = (code c : ℤ)) (hact : ∀ c < copies, μ (lengths+c) = (act c : ℤ))
    (hcodeL : oracleLightDenseSpan r codes copies) (hactL : oracleLightDenseSpan r lengths copies)
    (hcodeS : codes+copies ≤ lp) (hactS : lengths+copies ≤ lp)
    (hsp : lp+3*(cnt+(l2wcSlabList slab copies code act κ).length) ≤ lim.space) :
    IMeets lim P p d [(lp : ℤ),(cnt : ℤ),(slab : ℤ),(copies : ℤ),(codes : ℤ),(lengths : ℤ),(κ : ℤ)] μ r
      (l2wcSlabTime copies (l2wcSlabList slab copies code act κ).length)
      fun ret μ' r' => ret = ((cnt+(l2wcSlabList slab copies code act κ).length : ℕ) : ℤ) ∧
        L2WCWrote μ' lp cnt (l2wcSlabList slab copies code act κ) ∧
        (∀ z, (z < lp+3*cnt ∨ lp+3*(cnt+(l2wcSlabList slab copies code act κ).length) ≤ z) →
          μ' z = μ z) ∧ r ⊆ r' ∧
        oracleLightDenseSpan r' (lp+3*cnt) (3*(l2wcSlabList slab copies code act κ).length) := by
  set L := fun j => l2wcSlabList slab j code act κ with hLdef
  have hLlen : ∀ j, (L j).length = ∑ c ∈ Finset.range j, (if code c = κ then act c else 0) :=
    fun j => l2wc_slabList_length slab j code act κ
  have hLmono : ∀ j ≤ copies, (L j).length ≤ (L copies).length := fun j hj => by
    rw [hLlen,hLlen]; exact l2wc_sum_mono hj
  change lp+3*(cnt+(L copies).length) ≤ lim.space at hsp
  have hspZ : ((lp+3*(cnt+(L copies).length) : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hsp
  push_cast at hspZ
  have hcW : (copies : ℤ) ≤ lim.word := by
    have : ((codes+copies : ℕ) : ℤ) ≤ lp := by exact_mod_cast hcodeS
    push_cast at this; omega
  let I : ℕ → State → Set ℤ → Prop := fun j σ r' =>
    σ.loc 0 = lp ∧ σ.loc 1 = ((cnt+(L j).length : ℕ) : ℤ) ∧ σ.loc 2 = slab ∧ σ.loc 3 = copies ∧
    σ.loc 4 = codes ∧ σ.loc 5 = lengths ∧ σ.loc 6 = κ ∧
    L2WCWrote σ.mem lp cnt (L j) ∧
    (∀ z, (z < lp+3*cnt ∨ lp+3*(cnt+(L j).length) ≤ z) → σ.mem z = μ z) ∧ r ⊆ r' ∧
    oracleLightDenseSpan r' (lp+3*cnt) (3*(L j).length)
  refine IMeets.of_body hp ?_
  unfold l2wcSlabBody l2wcSlabTime
  show IEnds _ _ _ _ _ _ (100*copies+50*(L copies).length+20) _
  refine IEnds.seq (45*copies+50*(L copies).length+6) (Q₁ := fun σ r' => I copies σ r') ?_ ?_
    (by omega)
  · refine IEnds.forVar I copies (fun c => 7+(if code c = κ then 30+50*act c else 0)) ?_ ?_
      (fun σ r' _ h => h) ?_ hcW ?_
    · refine ⟨by simp [frame],by simp [frame,hLdef,l2wcSlabList],by simp [frame],by simp [frame],
        by simp [frame],by simp [frame],by simp [frame],?_,fun z _ => rfl,subset_rfl,?_⟩
      · simpa [hLdef,l2wcSlabList] using L2WCWrote.nil μ lp cnt
      · intro i h0 h1; simp [hLdef,l2wcSlabList] at h1; omega
    · rintro j σ r' hj h7 ⟨i0,i1,i2,i3,i4,i5,i6,iW,iM,iL,iD⟩
      have hjL := hLmono (j+1) hj
      have hcj : σ.mem (codes+j) = (code j : ℤ) := by
        rw [iM _ (Or.inl (by omega))]; exact hcode j hj
      have haj : σ.mem (lengths+j) = (act j : ℤ) := by
        rw [iM _ (Or.inl (by omega))]; exact hact j hj
      have hjS : codes+j < lim.space := by omega
      have hjS' : lengths+j < lim.space := by omega
      have hv4 : (v 4 +' v 7).val σ = ((codes+j : ℕ) : ℤ) := by
        simp only [Expr.val,Op.eval,i4,h7]; push_cast; rfl
      have hv5 : (v 5 +' v 7).val σ = ((lengths+j : ℕ) : ℤ) := by
        simp only [Expr.val,Op.eval,i5,h7]; push_cast; rfl
      have hm4 : (M (v 4 +' v 7)).val σ = (code j : ℤ) := by
        change σ.mem ((v 4 +' v 7).val σ).toNat = _; rw [hv4,Int.toNat_natCast,hcj]
      have hm5 : (M (v 5 +' v 7)).val σ = (act j : ℤ) := by
        change σ.mem ((v 5 +' v 7).val σ).toNat = _; rw [hv5,Int.toNat_natCast,haj]
      have hs4 : (M (v 4 +' v 7)).Safe lim σ := by
        refine ⟨⟨trivial,trivial,?_⟩,?_⟩
        · change |(v 4 +' v 7).val σ| ≤ lim.word; rw [hv4,abs_le]; push_cast; constructor <;> omega
        · rw [hv4]; exact ⟨by positivity,by push_cast; omega⟩
      have hs5 : (M (v 5 +' v 7)).Safe lim σ := by
        refine ⟨⟨trivial,trivial,?_⟩,?_⟩
        · change |(v 5 +' v 7).val σ| ≤ lim.word; rw [hv5,abs_le]; push_cast; constructor <;> omega
        · rw [hv5]; exact ⟨by positivity,by push_cast; omega⟩
      have hr4 : OracleNativeExpressionReads σ r' (M (v 4 +' v 7)) :=
        ⟨⟨trivial,trivial⟩,by rw [hv4]; push_cast; exact iL (hcodeL j (by omega) (by exact_mod_cast hj))⟩
      have hr5 : OracleNativeExpressionReads σ r' (M (v 5 +' v 7)) :=
        ⟨⟨trivial,trivial⟩,by rw [hv5]; push_cast; exact iL (hactL j (by omega) (by exact_mod_cast hj))⟩
      refine IEnds.ite ⟨hs4,trivial⟩ ⟨hr4,trivial⟩ (fun hc => ?_) (fun hc => ?_)
        (by simp only [Cond.cost,Expr.cost]; omega)
      · have hcκ : code j = κ := by
          have : (code j : ℤ) = κ := by
            simp only [Cond.Holds] at hc; rw [hm4] at hc; simpa only [Expr.val,i6] using hc
          exact_mod_cast this
        have hsucc : L (j+1) = L j ++ l2wcCopyList slab j (act j) := by
          rw [hLdef]; simp only; rw [l2wc_slabList_succ]; simp [hcκ]
        have hlenS : (L (j+1)).length = (L j).length+act j := by
          rw [hsucc,List.length_append]; simp [l2wcCopyList]
        refine IEnds.call (l2wc_copy_imeets (d := d+1) (lp := lp) (cnt := cnt+(L j).length)
          (slab := slab) (c := j) (len := act j) (μ := σ.mem) (r := r') hCopy hw h100 (by omega))
          ?_ ?_ ?_ hd ?_ ?_
        · intro e he; simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
          rcases he with rfl|rfl|rfl|rfl|rfl
          · trivial
          · trivial
          · trivial
          · trivial
          · exact hs5
        · simp only [List.map_cons,List.map_nil]; rw [hm5]; simp only [Expr.val,i0,i1,i2,h7]
        · intro e he; simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
          rcases he with rfl|rfl|rfl|rfl|rfl
          · trivial
          · trivial
          · trivial
          · trivial
          · exact hr5
        · simp [Expr.cost,l2wcCopyTime,hcκ,Cond.cost] <;> omega
        rintro ret μ' r'' ⟨hret,hW,hK,hL',hD⟩
        refine ⟨by simp [Function.update_apply,h7],?_⟩
        refine ⟨by simp [Function.update_apply,i0],?_,by simp [Function.update_apply,i2],
          by simp [Function.update_apply,i3],by simp [Function.update_apply,i4],
          by simp [Function.update_apply,i5],by simp [Function.update_apply,i6],?_,?_,iL.trans hL',?_⟩
        · show Function.update (Function.update σ.loc 1 ret) 7 ((j : ℤ)+1) 1 = _
          rw [Function.update_of_ne (by decide),Function.update_self,hret,hlenS]; push_cast; ring
        · dsimp only
          rw [hsucc]
          refine L2WCWrote.append (iW.mono fun z h1 h2 => hK z (Or.inl (by omega))) ?_
          simpa using hW
        · intro z hz
          dsimp only
          rw [hlenS] at hz
          by_cases hz' : z < lp+3*(cnt+(L j).length) ∧ lp+3*cnt ≤ z
          · omega
          · rw [hK z (by omega)]; exact iM z (by omega)
        · rw [hlenS]
          have := l2wc_dense_append (l2wc_dense_mono iD hL') (a := 3*((L j).length : ℤ))
            (b := 3*(act j : ℤ)) (by push_cast at hD ⊢; convert hD using 1; ring)
          push_cast; convert this using 1; ring
      · have hcκ : code j ≠ κ := by
          intro h; apply hc
          simp only [Cond.Holds]; rw [hm4]; simp only [Expr.val,i6,h]
        have hsucc : L (j+1) = L j := by
          rw [hLdef]; simp only; rw [l2wc_slabList_succ]; simp [hcκ]
        refine IEnds.skip ?_
        refine ⟨by simp [Function.update_apply,h7],?_⟩
        refine ⟨by simp [Function.update_apply,i0],by simp [Function.update_apply,i1,hsucc],
          by simp [Function.update_apply,i2],by simp [Function.update_apply,i3],
          by simp [Function.update_apply,i4],by simp [Function.update_apply,i5],
          by simp [Function.update_apply,i6],by rw [hsucc]; exact iW,by rw [hsucc]; exact iM,iL,
          by rw [hsucc]; exact iD⟩
    · rintro j σ r' hj h7 ⟨i0,i1,i2,i3,-⟩
      exact ⟨trivial,by simp [Expr.val,i3],trivial⟩
    · simp only [Expr.cost]
      have : ∀ c ∈ Finset.range copies, 1+(7+(if code c = κ then 30+50*act c else 0))+7 ≤
          45+50*(if code c = κ then act c else 0) := by
        intro c _; split_ifs <;> omega
      have h2 := Finset.sum_le_sum this
      have h3 : ∑ c ∈ Finset.range copies, (45+50*(if code c = κ then act c else 0)) =
          45*copies+50*(L copies).length := by
        rw [Finset.sum_add_distrib,← Finset.mul_sum,hLlen]; simp [mul_comm]
      omega
  · rintro σ r' ⟨i0,i1,i2,i3,i4,i5,i6,iW,iM,iL,iD⟩
    exact IEnds.set trivial trivial (by simp only [Expr.cost]; omega) ⟨by simp only [Expr.val,i1]; rfl,iW,iM,iL,iD⟩

/-- (part) The class writer. -/
theorem l2wc_class_imeets {p pSlab pCopy lp cnt slabs copies codes lengths κ : ℕ} {μ : ℕ → ℤ}
    {r : Set ℤ} (code act : ℕ → ℕ)
    (hp : P[p]? = some (l2wcClassBody pSlab)) (hSlab : P[pSlab]? = some (l2wcSlabBody pCopy))
    (hCopy : P[pCopy]? = some l2wcCopyBody)
    (hd : d+1 < lim.depth) (hw : (lim.space : ℤ) ≤ lim.word) (h100 : (100 : ℤ) ≤ lim.word)
    (hslabs : (slabs : ℤ) ≤ lim.word)
    (hcode : ∀ c < copies, μ (codes+c) = (code c : ℤ)) (hact : ∀ c < copies, μ (lengths+c) = (act c : ℤ))
    (hcodeL : oracleLightDenseSpan r codes copies) (hactL : oracleLightDenseSpan r lengths copies)
    (hcodeS : codes+copies ≤ lp) (hactS : lengths+copies ≤ lp)
    (hsp : lp+3*(cnt+(l2wcList slabs copies code act κ).length) ≤ lim.space) :
    IMeets lim P p d [(lp : ℤ),(cnt : ℤ),(slabs : ℤ),(copies : ℤ),(codes : ℤ),(lengths : ℤ),(κ : ℤ)] μ r
      (l2wcClassTime slabs copies (l2wcList slabs copies code act κ).length)
      fun ret μ' r' => ret = ((cnt+(l2wcList slabs copies code act κ).length : ℕ) : ℤ) ∧
        L2WCWrote μ' lp cnt (l2wcList slabs copies code act κ) ∧
        (∀ z, (z < lp+3*cnt ∨ lp+3*(cnt+(l2wcList slabs copies code act κ).length) ≤ z) →
          μ' z = μ z) ∧ r ⊆ r' ∧
        oracleLightDenseSpan r' (lp+3*cnt) (3*(l2wcList slabs copies code act κ).length) := by
  set L := fun j => l2wcList j copies code act κ with hLdef
  set Ls := fun s => l2wcSlabList s copies code act κ with hLsdef
  have hLlen : ∀ j, (L j).length = ∑ s ∈ Finset.range j, (Ls s).length :=
    fun j => l2wc_list_length j copies code act κ
  have hLmono : ∀ j ≤ slabs, (L j).length ≤ (L slabs).length := fun j hj => by
    rw [hLlen,hLlen]; exact l2wc_sum_mono hj
  change lp+3*(cnt+(L slabs).length) ≤ lim.space at hsp
  let I : ℕ → State → Set ℤ → Prop := fun j σ r' =>
    σ.loc 0 = lp ∧ σ.loc 1 = ((cnt+(L j).length : ℕ) : ℤ) ∧ σ.loc 2 = slabs ∧ σ.loc 3 = copies ∧
    σ.loc 4 = codes ∧ σ.loc 5 = lengths ∧ σ.loc 6 = κ ∧
    L2WCWrote σ.mem lp cnt (L j) ∧
    (∀ z, (z < lp+3*cnt ∨ lp+3*(cnt+(L j).length) ≤ z) → σ.mem z = μ z) ∧ r ⊆ r' ∧
    oracleLightDenseSpan r' (lp+3*cnt) (3*(L j).length)
  refine IMeets.of_body hp ?_
  unfold l2wcClassBody l2wcClassTime
  show IEnds _ _ _ _ _ _ (slabs*(100*copies+60)+50*(L slabs).length+20) _
  have h37 : slabs*(100*copies+37)+23*slabs = slabs*(100*copies+60) := by ring
  refine IEnds.seq (slabs*(100*copies+37)+50*(L slabs).length+6) (Q₁ := fun σ r' => I slabs σ r') ?_ ?_
    (by omega)
  · refine IEnds.forVar I slabs (fun s => 29+(100*copies+50*(Ls s).length)) ?_ ?_
      (fun σ r' _ h => h) ?_ hslabs ?_
    · refine ⟨by simp [frame],by simp [frame,hLdef,l2wcList],by simp [frame],by simp [frame],
        by simp [frame],by simp [frame],by simp [frame],?_,fun z _ => rfl,subset_rfl,?_⟩
      · simpa [hLdef,l2wcList] using L2WCWrote.nil μ lp cnt
      · intro i h0 h1; simp [hLdef,l2wcList] at h1; omega
    · rintro j σ r' hj h7 ⟨i0,i1,i2,i3,i4,i5,i6,iW,iM,iL,iD⟩
      have hjL := hLmono (j+1) hj
      have hsucc : L (j+1) = L j ++ Ls j := l2wc_list_succ j copies code act κ
      have hlenS : (L (j+1)).length = (L j).length+(Ls j).length := by
        rw [hsucc,List.length_append]
      have hLsj : (Ls j).length = (l2wcSlabList j copies code act κ).length := rfl
      refine IEnds.call (l2wc_slab_imeets (d := d+1) (lp := lp) (cnt := cnt+(L j).length)
        (slab := j) (copies := copies) (codes := codes) (lengths := lengths) (κ := κ) (μ := σ.mem)
        (r := r') code act hSlab hCopy hd hw h100
        (fun c hc => by rw [iM _ (Or.inl (by omega))]; exact hcode c hc)
        (fun c hc => by rw [iM _ (Or.inl (by omega))]; exact hact c hc)
        (l2wc_dense_mono hcodeL iL) (l2wc_dense_mono hactL iL) (by omega) (by omega)
        (by change lp+3*(cnt+(L j).length+(Ls j).length) ≤ lim.space; omega))
        ?_ ?_ ?_ (by omega) ?_ ?_
      · intro e he; simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
        rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial
      · simp only [List.map_cons,List.map_nil,Expr.val,i0,i1,i3,i4,i5,i6,h7]
      · intro e he; simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
        rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost,l2wcSlabTime]
        change _ ≤ 29+(100*copies+50*(l2wcSlabList j copies code act κ).length)
        omega
      rintro ret μ' r'' ⟨hret,hW,hK,hL',hD⟩
      refine ⟨by simp [Function.update_apply,h7],?_⟩
      refine ⟨by simp [Function.update_apply,i0],?_,by simp [Function.update_apply,i2],
        by simp [Function.update_apply,i3],by simp [Function.update_apply,i4],
        by simp [Function.update_apply,i5],by simp [Function.update_apply,i6],?_,?_,iL.trans hL',?_⟩
      · simp only [Function.update_apply]; simp only [hret,hlenS]; simp; push_cast; ring
      · dsimp only
        rw [hsucc]
        refine L2WCWrote.append (iW.mono fun z h1 h2 => hK z (Or.inl (by omega))) ?_
        exact hW
      · intro z hz
        dsimp only
        rw [hlenS] at hz
        by_cases hz' : z < lp+3*(cnt+(L j).length) ∧ lp+3*cnt ≤ z
        · omega
        · rw [hK z (by omega)]; exact iM z (by omega)
      · rw [hlenS]
        have := l2wc_dense_append (l2wc_dense_mono iD hL') (a := 3*((L j).length : ℤ))
          (b := 3*((Ls j).length : ℤ)) (by push_cast at hD ⊢; convert hD using 1; ring)
        push_cast; convert this using 1; ring
    · rintro j σ r' hj h7 ⟨i0,i1,i2,-⟩
      exact ⟨trivial,by simp [Expr.val,i2],trivial⟩
    · simp only [Expr.cost]
      have h3 := l2wc_sum_affine slabs (100*copies+37) 50 (fun s => (Ls s).length)
      have h4 : ∑ x ∈ Finset.range slabs, (1+(29+(100*copies+50*(Ls x).length))+7) =
          ∑ x ∈ Finset.range slabs, (100*copies+37+50*(Ls x).length) :=
        Finset.sum_congr rfl (fun _ _ => by ring)
      have h5 := hLlen slabs
      omega
  · rintro σ r' ⟨i0,i1,i2,i3,i4,i5,i6,iW,iM,iL,iD⟩
    exact IEnds.set trivial trivial (by simp only [Expr.cost]; omega) ⟨by simp only [Expr.val,i1]; rfl,iW,iM,iL,iD⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_IColsTables` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, index stage, cols part: the class-code tables

`l2wcTablesBody` (frame `[cut, S, cb, M, H, tab0, tab1, T]`) visits, for every size `j < cut`,
the size-`j` subsets of `Fin S` in lexicographic order (`l2wcChanBody`: the proved subset
successor `selectorSubsetStepBody` on the coordinate buffer `cb`), and for the `t`-th of them
(graded index `g = pre j+t`) writes the class codes `l2wcCode H side A (j-A)` of its `T` copies
`g·T+u` at `tab0`/`tab1` (`l2wcVisitBody`, `A = l2wcLow S M j t`). Also `⌈a/b⌉` by counting
(`l2wcCeilBody`).
-/

namespace APSPResearch
namespace Frontier

open Light

noncomputable section

/-- Time of the tables. -/
def l2wcTablesTime (S cut T : ℕ) : ℕ := l2wcPre S cut*(100*S+30*T+400)+cut*(20*S+100)+20

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- (part) `⌈a/b⌉`. -/
theorem l2wc_ceil_imeets {p a b : ℕ} {μ : ℕ → ℤ} {r : Set ℤ} (hp : P[p]? = some l2wcCeilBody)
    (hb : 1 ≤ b) (hw : ((a+b : ℕ) : ℤ) ≤ lim.word) :
    IMeets lim P p d [(a : ℤ),(b : ℤ)] μ r (10*a+20) fun ret μ' r' =>
      ret = (((a+b-1)/b : ℕ) : ℤ) ∧ μ' = μ ∧ r' = r := by
  set q := (a+b-1)/b with hq
  have hqb : q*b ≤ a+b-1 := Nat.div_mul_le_self _ _
  have hlt : ∀ i, i < q ↔ i*b < a := fun i => by
    rw [hq,Nat.lt_iff_add_one_le,Nat.le_div_iff_mul_le (by omega),Nat.add_mul,one_mul]; omega
  have hqa : q ≤ a+1 := by
    by_contra h
    have := (hlt (a+1)).1 (by omega)
    nlinarith
  have hwZ : ((a+b : ℕ) : ℤ) ≤ lim.word := hw
  push_cast at hwZ
  let I : ℕ → State → Set ℤ → Prop := fun i σ r' =>
    σ.loc 0 = a ∧ σ.loc 1 = b ∧ σ.loc 2 = i ∧ σ.mem = μ ∧ r' = r
  have hc : ∀ i σ r', i ≤ q → I i σ r' →
      (v 2 *' v 1 <' v 0).Safe lim σ ∧ ((v 2 *' v 1 <' v 0).Holds σ ↔ i < q) ∧
        OracleNativeConditionReads σ r' (v 2 *' v 1 <' v 0) := by
    rintro i σ r' hi ⟨i0,i1,i2,-,-⟩
    have hib : i*b ≤ a+b-1 := le_trans (Nat.mul_le_mul_right _ hi) hqb
    have hv : (v 2 *' v 1).val σ = ((i*b : ℕ) : ℤ) := by
      simp only [Expr.val,Op.eval,i1,i2]; push_cast; ring
    refine ⟨⟨⟨trivial,trivial,?_⟩,trivial⟩,?_,by simp [OracleNativeConditionReads,OracleNativeExpressionReads]⟩
    · change |(v 2 *' v 1).val σ| ≤ lim.word
      rw [hv,abs_le]
      have : ((i*b : ℕ) : ℤ) ≤ ((a+b-1 : ℕ) : ℤ) := by exact_mod_cast hib
      push_cast at this; constructor <;> omega
    · simp only [Cond.Holds]; rw [hv]; simp only [Expr.val,i0]
      rw [hlt]; exact_mod_cast Iff.rfl
  refine IMeets.of_body hp ?_
  unfold l2wcCeilBody
  refine IEnds.setThen 0 (l2wc_k_safe (by omega)) (by simp [Expr.val]) (by simp [OracleNativeExpressionReads])
    (by simp [Expr.cost]) ?_
  refine IEnds.seq _ (IEnds.while I q 4 ?_ ?_ (Q := fun σ r' => I q σ r') ?_) ?_
    (by simp only [Cond.cost,Expr.cost]; omega)
  · exact ⟨by simp [frame],by simp [frame],by simp [frame],rfl,rfl⟩
  · intro i σ r' hi hI
    obtain ⟨h1,h2,h3⟩ := hc i σ r' hi.le hI
    obtain ⟨i0,i1,i2,i3,i4⟩ := hI
    refine ⟨h1,h2.2 hi,h3,IEnds.set ⟨trivial,l2wc_k_safe (by omega),?_⟩ (by simp [OracleNativeExpressionReads])
      (by simp [Expr.cost]) ⟨by simp [Function.update_apply,i0],by simp [Function.update_apply,i1],
        by simp [Function.update_apply,Expr.val,Op.eval,i2],i3,i4⟩⟩
    simp only [Expr.val,Op.eval,i2,abs_le]; push_cast; constructor <;> omega
  · intro σ r' hI
    obtain ⟨h1,h2,h3⟩ := hc q σ r' le_rfl hI
    exact ⟨h1,fun h => lt_irrefl q (h2.1 h),h3,hI⟩
  · rintro σ r' ⟨i0,i1,i2,i3,i4⟩
    refine IEnds.set trivial (by simp [OracleNativeExpressionReads]) (by simp only [Cond.cost,Expr.cost]; omega) ?_
    exact ⟨by simp [Expr.val,i2],i3,i4⟩

/-! ## Helpers -/

/-- Time side goals. -/
macro "l2wc_tc" : tactic => `(tactic| (simp only [Cond.cost,Expr.cost,List.map_cons,List.map_nil,
  List.sum_cons,List.sum_nil,fillTime] at *; omega))

theorem l2wc_set' {σ : State} {r : Set ℤ} {T x : ℕ} {e : Expr} {s : Stmt}
    {Q : State → Set ℤ → Prop} (z : ℤ) (hs : e.Safe lim σ) (hv : e.val σ = z)
    (hr : OracleNativeExpressionReads σ r e) (hT : e.cost+1 ≤ T)
    (h : ∀ σ' : State, σ'.mem = σ.mem → σ'.loc x = z → (∀ y, y ≠ x → σ'.loc y = σ.loc y) →
      IEnds lim P d s σ' r (T-(e.cost+1)) Q) :
    IEnds lim P d (.set x e ;; s) σ r T Q :=
  IEnds.setThen z hs hv hr hT (h _ rfl (by simp) fun y hy => by simp [Function.update_apply,hy])

theorem l2wc_iteSet' {σ : State} {r : Set ℤ} {T x : ℕ} {c : Cond} {e : Expr} {s : Stmt}
    {Q : State → Set ℤ → Prop} (z : ℤ) (hs : c.Safe lim σ) (hr : OracleNativeConditionReads σ r c)
    (he : c.Holds σ → e.Safe lim σ) (her : OracleNativeExpressionReads σ r e)
    (hz1 : c.Holds σ → e.val σ = z) (hz2 : ¬ c.Holds σ → σ.loc x = z) (hT : c.cost+1+(e.cost+1) ≤ T)
    (h : ∀ σ' : State, σ'.mem = σ.mem → σ'.loc x = z → (∀ y, y ≠ x → σ'.loc y = σ.loc y) →
      IEnds lim P d s σ' r (T-(c.cost+1+(e.cost+1))) Q) :
    IEnds lim P d (.ite c (.set x e) .skip ;; s) σ r T Q := by
  refine IEnds.seq (c.cost+1+(e.cost+1)) (Q₁ := fun σ' r' => r' = r ∧ σ'.mem = σ.mem ∧ σ'.loc x = z ∧
    ∀ y, y ≠ x → σ'.loc y = σ.loc y) ?_ (fun σ' r' hq => by
      obtain ⟨h0,h1,h2,h3⟩ := hq
      subst h0
      exact h σ' h1 h2 h3) hT
  refine IEnds.ite hs hr (fun hc => IEnds.set (he hc) her (by omega)
    ⟨rfl,rfl,by simp [hz1 hc],fun y hy => by simp [Function.update_apply,hy]⟩)
    (fun hc => IEnds.skip ⟨rfl,rfl,hz2 hc,fun _ _ => rfl⟩) (by omega)

/-- The count `#{i < j | a i < M}`. -/
def l2wcCnt (a : ℕ → ℕ) (M j : ℕ) : ℕ := ((Finset.range j).filter fun i => a i < M).card

theorem l2wcCnt_succ (a : ℕ → ℕ) (M j : ℕ) :
    l2wcCnt a M (j+1) = l2wcCnt a M j+(if a j < M then 1 else 0) := by
  unfold l2wcCnt
  rw [Finset.range_add_one,Finset.filter_insert]
  by_cases h : a j < M
  · rw [if_pos h,if_pos h,Finset.card_insert_of_notMem (by simp)]
  · rw [if_neg h,if_neg h]; rfl

theorem l2wcCnt_le (a : ℕ → ℕ) (M j : ℕ) : l2wcCnt a M j ≤ j := by
  unfold l2wcCnt
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- One subset: count, codes, two fills. -/
theorem l2wc_visit_imeets {p pFill j cb Mm H tab0 tab1 T g : ℕ} {μ : ℕ → ℤ} {r : Set ℤ} (a : ℕ → ℕ)
    (hp : P[p]? = some (l2wcVisitBody pFill)) (hFill : P[pFill]? = some fillBody)
    (hd : d < lim.depth) (hw : (lim.space : ℤ) ≤ lim.word) (h100 : (100 : ℤ) ≤ lim.word)
    (ha : ∀ i < j, μ (cb+i) = (a i : ℤ)) (hL : oracleLightDenseSpan r cb j) (hcb : cb+j ≤ lim.space)
    (hH : 1 ≤ H) (hHw : ((4*H : ℕ) : ℤ) ≤ lim.word) (hMw : (Mm : ℤ) ≤ lim.word)
    (htab : tab0+(g+1)*T ≤ tab1) (hsp : tab1+(g+1)*T ≤ lim.space) :
    IMeets lim P p d [(j : ℤ),(cb : ℤ),(Mm : ℤ),(H : ℤ),(tab0 : ℤ),(tab1 : ℤ),(T : ℤ),((g*T : ℕ) : ℤ)] μ r
      (40*j+30*T+200) fun _ μ' r' =>
        (∀ u < T, μ' (tab0+(g*T+u)) = (l2wcCode H false (l2wcCnt a Mm j) (j-l2wcCnt a Mm j) : ℤ) ∧
          μ' (tab1+(g*T+u)) = (l2wcCode H true (l2wcCnt a Mm j) (j-l2wcCnt a Mm j) : ℤ)) ∧
        (∀ z, (z < tab0+g*T ∨ tab0+g*T+T ≤ z) → (z < tab1+g*T ∨ tab1+g*T+T ≤ z) → μ' z = μ z) ∧
        r ⊆ r' ∧ oracleLightDenseSpan r' (tab0+g*T) T ∧ oracleLightDenseSpan r' (tab1+g*T) T := by
  have hgT : (g+1)*T = g*T+T := Nat.succ_mul g T
  have htab' : tab0+g*T+T ≤ tab1 := by omega
  have hsp' : tab1+g*T+T ≤ lim.space := by omega
  have hspZ : ((tab1+g*T+T : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hsp'
  have htabZ : ((tab0+g*T+T : ℕ) : ℤ) ≤ tab1 := by exact_mod_cast htab'
  have hcbZ : ((cb+j : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hcb
  push_cast at hspZ hcbZ htabZ
  have hgT0 : (0 : ℤ) ≤ (g : ℤ)*(T : ℤ) := by positivity
  have hHw' : 4*(H : ℤ) ≤ lim.word := by push_cast at hHw; exact hHw
  have hAj : l2wcCnt a Mm j ≤ j := l2wcCnt_le a Mm j
  obtain ⟨A,hA⟩ : ∃ A, A = l2wcCnt a Mm j := ⟨_,rfl⟩
  obtain ⟨B,hB⟩ : ∃ B, B = j-A := ⟨_,rfl⟩
  rw [← hA]
  rw [← hA] at hAj
  rw [← hB]
  obtain ⟨mx,hmx1,hmx2⟩ : ∃ mx : ℕ, (A < B → mx = B) ∧ (¬ A < B → mx = A) :=
    ⟨if A < B then B else A,fun h => if_pos h,fun h => if_neg h⟩
  obtain ⟨c0,hc01,hc02⟩ : ∃ c0 : ℕ, (A < B → c0 = H-1-mx+H) ∧ (¬ A < B → c0 = H-1-mx) :=
    ⟨if A < B then H-1-mx+H else H-1-mx,fun h => if_pos h,fun h => if_neg h⟩
  obtain ⟨c1,hc11,hc12⟩ : ∃ c1 : ℕ, (B < A → c1 = H-1-mx+H+H+H) ∧ (¬ B < A → c1 = H-1-mx+H+H) :=
    ⟨if B < A then H-1-mx+H+H+H else H-1-mx+H+H,fun h => if_pos h,fun h => if_neg h⟩
  have hmax : max A B = mx := by
    by_cases h : A < B
    · rw [hmx1 h]; exact max_eq_right h.le
    · rw [hmx2 h]; exact max_eq_left (by omega)
  have e0 : l2wcCode H false A B = c0 := by
    unfold l2wcCode; rw [hmax]
    by_cases h : A < B
    · have := hc01 h; simp [h]; omega
    · have := hc02 h; simp [h]; omega
  have e1 : l2wcCode H true A B = c1 := by
    unfold l2wcCode; rw [hmax]
    by_cases h : B < A
    · have := hc11 h; simp [h]; omega
    · have := hc12 h; simp [h]; omega
  have hmxj : mx ≤ j := by by_cases h : A < B <;> [rw [hmx1 h]; rw [hmx2 h]] <;> omega
  have hc0H : c0 ≤ 4*H := by by_cases h : A < B <;> [rw [hc01 h]; rw [hc02 h]] <;> omega
  have hc1H : c1 ≤ 4*H := by by_cases h : B < A <;> [rw [hc11 h]; rw [hc12 h]] <;> omega
  have hjW : (j : ℤ) ≤ lim.word := by omega
  refine IMeets.of_body hp ?_
  unfold l2wcVisitBody
  refine IEnds.setThen 0 (l2wc_k_safe (by omega)) (by simp [Expr.val]) (by simp [OracleNativeExpressionReads])
    (by l2wc_tc) ?_
  let I : ℕ → State → Set ℤ → Prop := fun i σ r' => σ.mem = μ ∧ r = r' ∧ σ.loc 0 = j ∧
    σ.loc 1 = cb ∧ σ.loc 2 = Mm ∧ σ.loc 3 = H ∧ σ.loc 4 = tab0 ∧ σ.loc 5 = tab1 ∧ σ.loc 6 = T ∧
    σ.loc 7 = ((g*T : ℕ) : ℤ) ∧ σ.loc 8 = (l2wcCnt a Mm i : ℤ)
  refine IEnds.seq (j*30+10) (Q₁ := fun σ r' => I j σ r') ?_ ?_ (by l2wc_tc)
  · refine IEnds.for I j 20 ?_ ?_ (fun σ r' _ h => h) ?_ hjW (by l2wc_tc)
    · refine ⟨rfl,rfl,?_⟩
      simp [frame,Function.update_apply,l2wcCnt]
    · rintro i σ r' hi h9 ⟨m,rfl,i0,i1,i2,i3,i4,i5,i6,i7,i8⟩
      have hv : (v 1 +' v 9).val σ = ((cb+i : ℕ) : ℤ) := by
        simp only [Expr.val,Op.eval,i1,h9]; push_cast; rfl
      have hm : (M (v 1 +' v 9)).val σ = (a i : ℤ) := by
        change σ.mem ((v 1 +' v 9).val σ).toNat = _
        rw [hv,Int.toNat_natCast,m]; exact ha i hi
      have hsf : (M (v 1 +' v 9)).Safe lim σ := by
        refine ⟨⟨trivial,trivial,?_⟩,?_⟩
        · change |(v 1 +' v 9).val σ| ≤ lim.word; rw [hv,abs_le]; push_cast; constructor <;> omega
        · rw [hv]; exact ⟨by positivity,by push_cast; omega⟩
      have hrd : OracleNativeExpressionReads σ r (M (v 1 +' v 9)) :=
        ⟨⟨trivial,trivial⟩,by rw [hv]; push_cast; exact hL i (by omega) (by exact_mod_cast hi)⟩
      have hcnt := l2wcCnt_succ a Mm i
      have hci : l2wcCnt a Mm i ≤ i := l2wcCnt_le a Mm i
      have hcc : (M (v 1 +' v 9) <' v 2).cost ≤ 10 := by simp [Cond.cost,Expr.cost]
      refine IEnds.ite ⟨hsf,trivial⟩ ⟨hrd,trivial⟩ (fun hc => ?_) (fun hc => ?_) (by omega)
      · have hlt : a i < Mm := by
          have : (a i : ℤ) < Mm := by simp only [Cond.Holds] at hc; rw [hm] at hc; simpa [Expr.val,i2] using hc
          exact_mod_cast this
        refine IEnds.set (by lp_side [i8]) (by simp [OracleNativeExpressionReads])
          (by l2wc_tc) ?_
        refine ⟨by simp [Function.update_apply,h9],m,rfl,?_⟩
        simp [Function.update_apply,i0,i1,i2,i3,i4,i5,i6,i7,Expr.val,Op.eval,i8,hcnt,hlt]
      · have hlt : ¬ a i < Mm := by
          intro h; apply hc; simp only [Cond.Holds]; rw [hm]; simp only [Expr.val,i2]; exact_mod_cast h
        refine IEnds.skip ⟨by simp [Function.update_apply,h9],m,rfl,?_⟩
        simp [Function.update_apply,i0,i1,i2,i3,i4,i5,i6,i7,i8,hcnt,hlt]
    · rintro i σ r' hi h9 ⟨m,rfl,i0,-⟩
      exact ⟨trivial,by simp [Expr.val,i0],trivial⟩
  rintro σ r' ⟨m,rfl,i0,i1,i2,i3,i4,i5,i6,i7,i8⟩
  rw [← hA] at i8
  -- B
  refine l2wc_set' (B : ℤ) (by lp_side [i0,i8]) (by lp_side [i0,i8]) (by lp_side [])
    (by l2wc_tc) ?_
  intro σ1 m1 i10 y1
  replace i3 := (y1 3 (by decide)).trans i3
  replace i4 := (y1 4 (by decide)).trans i4
  replace i5 := (y1 5 (by decide)).trans i5
  replace i6 := (y1 6 (by decide)).trans i6
  replace i7 := (y1 7 (by decide)).trans i7
  replace i8 := (y1 8 (by decide)).trans i8
  -- mx
  refine l2wc_set' (A : ℤ) trivial (by simp [Expr.val,i8]) (by lp_side []) (by l2wc_tc) ?_
  intro σ2 m2 i11 y2
  replace i3 := (y2 3 (by decide)).trans i3
  replace i4 := (y2 4 (by decide)).trans i4
  replace i5 := (y2 5 (by decide)).trans i5
  replace i6 := (y2 6 (by decide)).trans i6
  replace i7 := (y2 7 (by decide)).trans i7
  replace i8 := (y2 8 (by decide)).trans i8
  replace i10 := (y2 10 (by decide)).trans i10
  have hAB : (v 8 <' v 10).Holds σ2 ↔ A < B := by simp [Cond.Holds,Expr.val,i8,i10]
  refine l2wc_iteSet' (mx : ℤ) ⟨trivial,trivial⟩ ⟨trivial,trivial⟩ (fun _ => trivial) (by lp_side [])
    (fun hc => by simp [Expr.val,i10,hmx1 (hAB.1 hc)]) (fun hc => by rw [i11,hmx2 (mt hAB.2 hc)])
    (by l2wc_tc) ?_
  intro σ3 m3 i11 y3
  replace i3 := (y3 3 (by decide)).trans i3
  replace i4 := (y3 4 (by decide)).trans i4
  replace i5 := (y3 5 (by decide)).trans i5
  replace i6 := (y3 6 (by decide)).trans i6
  replace i7 := (y3 7 (by decide)).trans i7
  replace i8 := (y3 8 (by decide)).trans i8
  replace i10 := (y3 10 (by decide)).trans i10
  -- rem
  refine l2wc_set' 0 (l2wc_k_safe (by omega)) (by simp [Expr.val]) (by lp_side [])
    (by l2wc_tc) ?_
  intro σ4 m4 i12 y4
  replace i3 := (y4 3 (by decide)).trans i3
  replace i4 := (y4 4 (by decide)).trans i4
  replace i5 := (y4 5 (by decide)).trans i5
  replace i6 := (y4 6 (by decide)).trans i6
  replace i7 := (y4 7 (by decide)).trans i7
  replace i8 := (y4 8 (by decide)).trans i8
  replace i10 := (y4 10 (by decide)).trans i10
  replace i11 := (y4 11 (by decide)).trans i11
  have hmH : (v 11 <' v 3).Holds σ4 ↔ mx < H := by simp [Cond.Holds,Expr.val,i11,i3]
  refine l2wc_iteSet' ((H-1-mx : ℕ) : ℤ) ⟨trivial,trivial⟩ ⟨trivial,trivial⟩
    (fun hc => by have := hmH.1 hc; lp_side [i3,i11]) (by lp_side [])
    (fun hc => by have := hmH.1 hc; simp [Expr.val,Op.eval,i3,i11]; omega)
    (fun hc => by have := mt hmH.2 hc; rw [i12]; omega)
    (by l2wc_tc) ?_
  intro σ5 m5 i12 y5
  replace i3 := (y5 3 (by decide)).trans i3
  replace i4 := (y5 4 (by decide)).trans i4
  replace i5 := (y5 5 (by decide)).trans i5
  replace i6 := (y5 6 (by decide)).trans i6
  replace i7 := (y5 7 (by decide)).trans i7
  replace i8 := (y5 8 (by decide)).trans i8
  replace i10 := (y5 10 (by decide)).trans i10
  -- c0
  refine l2wc_set' ((H-1-mx : ℕ) : ℤ) trivial (by simp [Expr.val,i12]) (by lp_side [])
    (by l2wc_tc) ?_
  intro σ6 m6 i13 y6
  replace i3 := (y6 3 (by decide)).trans i3
  replace i4 := (y6 4 (by decide)).trans i4
  replace i5 := (y6 5 (by decide)).trans i5
  replace i6 := (y6 6 (by decide)).trans i6
  replace i7 := (y6 7 (by decide)).trans i7
  replace i8 := (y6 8 (by decide)).trans i8
  replace i10 := (y6 10 (by decide)).trans i10
  replace i12 := (y6 12 (by decide)).trans i12
  have hAB6 : (v 8 <' v 10).Holds σ6 ↔ A < B := by simp [Cond.Holds,Expr.val,i8,i10]
  refine l2wc_iteSet' (c0 : ℤ) ⟨trivial,trivial⟩ ⟨trivial,trivial⟩
    (fun hc => by have := hAB6.1 hc; lp_side [i3,i12]) (by lp_side [])
    (fun hc => by have := hc01 (hAB6.1 hc); simp [Expr.val,Op.eval,i3,i12]; omega)
    (fun hc => by have := hc02 (mt hAB6.2 hc); rw [i13]; omega)
    (by l2wc_tc) ?_
  intro σ7 m7 i13 y7
  replace i3 := (y7 3 (by decide)).trans i3
  replace i4 := (y7 4 (by decide)).trans i4
  replace i5 := (y7 5 (by decide)).trans i5
  replace i6 := (y7 6 (by decide)).trans i6
  replace i7 := (y7 7 (by decide)).trans i7
  replace i8 := (y7 8 (by decide)).trans i8
  replace i10 := (y7 10 (by decide)).trans i10
  replace i12 := (y7 12 (by decide)).trans i12
  -- c1
  refine l2wc_set' ((H-1-mx+H+H : ℕ) : ℤ) (by lp_side [i3,i12]) (by simp [Expr.val,Op.eval,i3,i12] <;> omega)
    (by lp_side []) (by l2wc_tc) ?_
  intro σ8 m8 i14 y8
  replace i3 := (y8 3 (by decide)).trans i3
  replace i4 := (y8 4 (by decide)).trans i4
  replace i5 := (y8 5 (by decide)).trans i5
  replace i6 := (y8 6 (by decide)).trans i6
  replace i7 := (y8 7 (by decide)).trans i7
  replace i8 := (y8 8 (by decide)).trans i8
  replace i10 := (y8 10 (by decide)).trans i10
  replace i13 := (y8 13 (by decide)).trans i13
  have hBA : (v 10 <' v 8).Holds σ8 ↔ B < A := by simp [Cond.Holds,Expr.val,i8,i10]
  refine l2wc_iteSet' (c1 : ℤ) ⟨trivial,trivial⟩ ⟨trivial,trivial⟩
    (fun hc => by have := hBA.1 hc; lp_side [i3,i14]) (by lp_side [])
    (fun hc => by have := hc11 (hBA.1 hc); simp [Expr.val,Op.eval,i3,i14]; omega)
    (fun hc => by have := hc12 (mt hBA.2 hc); rw [i14]; omega)
    (by l2wc_tc) ?_
  intro σ9 m9 i14 y9
  replace i4 := (y9 4 (by decide)).trans i4
  replace i5 := (y9 5 (by decide)).trans i5
  replace i6 := (y9 6 (by decide)).trans i6
  replace i7 := (y9 7 (by decide)).trans i7
  replace i13 := (y9 13 (by decide)).trans i13
  have hm9 : σ9.mem = μ := by rw [m9,m8,m7,m6,m5,m4,m3,m2,m1,m]
  -- the fills
  have hfa : ∀ (q : ℕ) (hq : σ9.loc q = ((tab0 : ℕ) : ℤ) ∨ σ9.loc q = ((tab1 : ℕ) : ℤ)),
      (v q +' v 7).Safe lim σ9 ∧ OracleNativeExpressionReads σ9 r (v q +' v 7) := by
    intro q hq
    refine ⟨?_,by simp [OracleNativeExpressionReads]⟩
    rcases hq with hq|hq <;> lp_side [hq,i7]
  refine IEnds.callThen (fill_imeets (d := d+1) (μ := σ9.mem) (r := r) (dst := tab0+g*T) (n := T)
    (x := (c0 : ℤ)) hFill hw (by omega)) ?_ ?_ ?_ hd ?_ ?_
  · intro e he; simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl|rfl|rfl
    · exact (hfa 4 (Or.inl i4)).1
    · trivial
    · trivial
  · simp [Expr.val,Op.eval,i4,i6,i7,i13]
  · intro e he; simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl|rfl|rfl
    · exact (hfa 4 (Or.inl i4)).2
    · trivial
    · trivial
  · l2wc_tc
  rintro ret μ2 r2 ⟨hz0,hso0,hr0,hd0⟩
  have j5 : (Function.update σ9.loc 15 ret) 5 = ((tab1 : ℕ) : ℤ) := by simp [Function.update_apply,i5]
  have j6 : (Function.update σ9.loc 15 ret) 6 = T := by simp [Function.update_apply,i6]
  have j7 : (Function.update σ9.loc 15 ret) 7 = ((g*T : ℕ) : ℤ) := by simp [Function.update_apply,i7]
  have j14 : (Function.update σ9.loc 15 ret) 14 = c1 := by simp [Function.update_apply,i14]
  refine IEnds.callThen (fill_imeets (d := d+1) (μ := μ2) (r := r2) (dst := tab1+g*T) (n := T)
    (x := (c1 : ℤ)) hFill hw (by omega)) ?_ ?_ ?_ hd ?_ ?_
  · intro e he; simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl|rfl|rfl
    · lp_side [i5,i6,i7]
    · trivial
    · trivial
  · simp [Expr.val,Op.eval,Function.update_apply,i5,i6,i7,i14]
  · intro e he; simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl|rfl|rfl <;> simp [OracleNativeExpressionReads]
  · l2wc_tc
  rintro ret' μ3 r3 ⟨hz1,hso1,hr1,hd1⟩
  refine IEnds.set (l2wc_k_safe (by omega)) (by simp [OracleNativeExpressionReads])
    (by l2wc_tc) ?_
  have hout1 : ∀ z, (z < tab1+g*T ∨ tab1+g*T+T ≤ z) → μ3 z = μ2 z := fun z hz =>
    (hso1 z (by simp only [Outside]; omega))
  have hout0 : ∀ z, (z < tab0+g*T ∨ tab0+g*T+T ≤ z) → μ2 z = μ z := fun z hz => by
    rw [← hm9]; exact (hso0 z (by simp only [Outside]; omega))
  refine ⟨fun u hu => ⟨?_,?_⟩,fun z h0 h1 => ?_,hr0.trans hr1,fun i a b => hr1 (hd0 i a b),hd1⟩
  · show μ3 _ = _
    rw [hout1 _ (by omega),← add_assoc,hz0 u hu,e0]
  · show μ3 _ = _
    rw [← add_assoc,hz1 u hu,e1]
  · show μ3 _ = _
    rw [hout1 z h1,hout0 z h0]

/-- Time of one size. -/
def l2wcChanTime (S j T : ℕ) : ℕ := S.choose j*(100*S+30*T+400)+20*S+80

theorem l2wc_callThen' {σ : State} {r : Set ℤ} {T p x : ℕ} {args : List Expr}
    {vals : List ℤ} {T' : ℕ} {R : ℤ → (ℕ → ℤ) → Set ℤ → Prop} {s : Stmt}
    {Q : State → Set ℤ → Prop}
    (hp : IMeets lim P p (d+1) vals σ.mem r T' R)
    (ha : ∀ e ∈ args, e.Safe lim σ) (hv : args.map (·.val σ) = vals)
    (hra : ∀ e ∈ args, OracleNativeExpressionReads σ r e) (hd : d < lim.depth)
    (hT : (args.map Expr.cost).sum+2+T' ≤ T)
    (h : ∀ ret μ' r', R ret μ' r' → ∀ σ' : State, σ'.mem = μ' → σ'.loc x = ret →
      (∀ y, y ≠ x → σ'.loc y = σ.loc y) →
      IEnds lim P d s σ' r' (T-((args.map Expr.cost).sum+2+T')) Q) :
    IEnds lim P d (.call p args x ;; s) σ r T Q :=
  IEnds.callThen hp ha hv hra hd hT fun ret μ' r' hR =>
    h ret μ' r' hR _ rfl (by simp) fun y hy => by simp [Function.update_apply,hy]

theorem l2wc_call' {σ : State} {r : Set ℤ} {T p x : ℕ} {args : List Expr}
    {vals : List ℤ} {T' : ℕ} {R : ℤ → (ℕ → ℤ) → Set ℤ → Prop} {Q : State → Set ℤ → Prop}
    (hp : IMeets lim P p (d+1) vals σ.mem r T' R)
    (ha : ∀ e ∈ args, e.Safe lim σ) (hv : args.map (·.val σ) = vals)
    (hra : ∀ e ∈ args, OracleNativeExpressionReads σ r e) (hd : d < lim.depth)
    (hT : (args.map Expr.cost).sum+2+T' ≤ T)
    (h : ∀ ret μ' r', R ret μ' r' → ∀ σ' : State, σ'.mem = μ' → σ'.loc x = ret →
      (∀ y, y ≠ x → σ'.loc y = σ.loc y) → Q σ' r') :
    IEnds lim P d (.call p args x) σ r T Q :=
  IEnds.call hp ha hv hra hd hT fun ret μ' r' hR =>
    h ret μ' r' hR _ rfl (by simp) fun y hy => by simp [Function.update_apply,hy]

theorem l2wc_dense_snoc {r : Set ℤ} {b0 : ℤ} {g t T : ℕ}
    (h1 : oracleLightDenseSpan r (b0+(g : ℤ)*T) ((t : ℤ)*T))
    (h2 : oracleLightDenseSpan r (b0+((g+t : ℕ) : ℤ)*T) T) :
    oracleLightDenseSpan r (b0+(g : ℤ)*T) (((t+1 : ℕ) : ℤ)*T) := by
  intro i h0 h1'
  push_cast at h1' h2
  by_cases hi : i < (t : ℤ)*T
  · exact h1 i h0 hi
  · have := h2 (i-(t : ℤ)*T) (by linarith) (by linarith)
    convert this using 1; ring

theorem l2wc_dense_zero {r : Set ℤ} {b0 : ℤ} {T : ℕ} :
    oracleLightDenseSpan r b0 (((0 : ℕ) : ℤ)*T) := fun i h0 h1 => by simp at h1; omega

theorem l2wc_chan_arith (X Y j S : ℕ) (hj : j ≤ S) (h : X ≤ Y) :
    X+(1+1+1+1) ≤ Y+20*S+80-(1+(1+(1+0))+2+(16*j+15))-(1+1) := by omega

set_option maxHeartbeats 1600000 in
/-- All subsets of one size. -/
theorem l2wc_chan_imeets {p pSuffix pStep pVisit pFill pPivot j S cb Mm H tab0 tab1 T g0 : ℕ}
    {μ : ℕ → ℤ} {r : Set ℤ}
    (hp : P[p]? = some (l2wcChanBody pSuffix pStep pVisit))
    (hVisit : P[pVisit]? = some (l2wcVisitBody pFill)) (hFill : P[pFill]? = some fillBody)
    (hSuffix : P[pSuffix]? = some selectorSubsetSuffixBody)
    (hStep : P[pStep]? = some (selectorSubsetStepBody pPivot pSuffix))
    (hPivot : P[pPivot]? = some selectorSubsetPivotBody)
    (hd : d+2 < lim.depth) (hw : (lim.space : ℤ) ≤ lim.word) (h100 : (100 : ℤ) ≤ lim.word)
    (hj : j ≤ S) (hH : 1 ≤ H) (hHw : ((4*H : ℕ) : ℤ) ≤ lim.word) (hMw : (Mm : ℤ) ≤ lim.word)
    (hcb : cb+S ≤ tab0) (htab : tab0+(g0+S.choose j)*T ≤ tab1)
    (hsp : tab1+(g0+S.choose j)*T ≤ lim.space) :
    IMeets lim P p d [(j : ℤ),(S : ℤ),(cb : ℤ),(Mm : ℤ),(H : ℤ),(tab0 : ℤ),(tab1 : ℤ),(T : ℤ),
      ((g0*T : ℕ) : ℤ)] μ r
      (l2wcChanTime S j T) fun ret μ' r' =>
        ret = (((g0+S.choose j)*T : ℕ) : ℤ) ∧
        (∀ t < S.choose j, ∀ u < T,
          μ' (tab0+((g0+t)*T+u)) = (l2wcCode H false (l2wcLow S Mm j t) (j-l2wcLow S Mm j t) : ℤ) ∧
          μ' (tab1+((g0+t)*T+u)) = (l2wcCode H true (l2wcLow S Mm j t) (j-l2wcLow S Mm j t) : ℤ)) ∧
        (∀ z, (z < cb ∨ (cb+S ≤ z ∧ z < tab0+g0*T) ∨ (tab0+(g0+S.choose j)*T ≤ z ∧ z < tab1+g0*T) ∨
          tab1+(g0+S.choose j)*T ≤ z) → μ' z = μ z) ∧
        r ⊆ r' ∧ oracleLightDenseSpan r' (tab0+g0*T) ((S.choose j : ℕ)*T) ∧
        oracleLightDenseSpan r' (tab1+g0*T) ((S.choose j : ℕ)*T) := by
  unfold l2wcChanTime
  obtain ⟨C,hCdef⟩ : ∃ C, C = S.choose j := ⟨_,rfl⟩
  rw [← hCdef] at htab hsp ⊢
  have hC : 0 < C := hCdef ▸ Nat.choose_pos hj
  have hSw : (S : ℤ) ≤ lim.word := by
    have : cb+S ≤ lim.space := by omega
    have h2 : ((cb+S : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast this
    push_cast at h2; omega
  obtain ⟨a,ha⟩ : ∃ a : ℕ → ℕ → ℕ, a = fun t => (selectorSubsetSequence hj t).coords := ⟨_,rfl⟩
  have hav : ∀ t, ∀ i < j, a t i < S := fun t i hi => by
    subst ha; exact (selectorSubsetSequence hj t).coords_valid.1 i hi
  have ha0 : ∀ i < j, a 0 i = i := fun i hi => by subst ha; exact selectorSubsetSequence_first hj i hi
  have haS : ∀ t < C, ∀ i < j, a (t+1) i =
      if selectorSubsetPivot (a t) S j j = 0 ∨ i < selectorSubsetPivot (a t) S j j-1 then a t i
      else a t (selectorSubsetPivot (a t) S j j-1)+1+(i-(selectorSubsetPivot (a t) S j j-1)) :=
    fun t ht i hi => by subst ha; exact selectorSubsetSequence_step hj (hCdef ▸ ht) hi
  have haE : ∀ t < C, (selectorSubsetPivot (a t) S j j = 0 ↔ ¬ t+1 < C) := fun t ht => by
    subst ha; subst hCdef; exact selectorSubsetSequence_stop hj ht
  have hlow : ∀ t, l2wcLow S Mm j t = l2wcCnt (a t) Mm j := fun t => by
    subst ha; unfold l2wcLow l2wcCnt; rw [dif_pos hj]
  let I : ℕ → State → Set ℤ → Prop := fun t σ r' =>
    σ.loc 0 = j ∧ σ.loc 1 = S ∧ σ.loc 2 = cb ∧ σ.loc 3 = Mm ∧ σ.loc 4 = H ∧ σ.loc 5 = tab0 ∧
    σ.loc 6 = tab1 ∧ σ.loc 7 = T ∧ σ.loc 8 = (((g0+t)*T : ℕ) : ℤ) ∧
    σ.loc 9 = (if t < C then 1 else 0) ∧
    (∀ i < j, σ.mem (cb+i) = (a t i : ℤ)) ∧
    (∀ t' < t, ∀ u < T,
      σ.mem (tab0+((g0+t')*T+u)) = (l2wcCode H false (l2wcLow S Mm j t') (j-l2wcLow S Mm j t') : ℤ) ∧
      σ.mem (tab1+((g0+t')*T+u)) = (l2wcCode H true (l2wcLow S Mm j t') (j-l2wcLow S Mm j t') : ℤ)) ∧
    (∀ z, (z < cb ∨ (cb+S ≤ z ∧ z < tab0+g0*T) ∨ (tab0+(g0+t)*T ≤ z ∧ z < tab1+g0*T) ∨
      tab1+(g0+t)*T ≤ z) → σ.mem z = μ z) ∧
    r ⊆ r' ∧ oracleLightDenseSpan r' cb j ∧ oracleLightDenseSpan r' (tab0+g0*T) ((t : ℕ)*T) ∧
    oracleLightDenseSpan r' (tab1+g0*T) ((t : ℕ)*T)
  refine IMeets.of_body hp ?_
  unfold l2wcChanBody
  -- the first subset
  refine l2wc_callThen' (l2wc_suffix_imeets (d := d+1) (len := j) (ptr := cb) (first := 0) (μ := μ) (r := r)
    hSuffix (by omega) (by push_cast; omega) hw (by omega)) ?_ ?_ ?_ (by omega) (by l2wc_tc) ?_
  · intro e he; simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl|rfl|rfl
    · trivial
    · trivial
    · exact l2wc_k_safe (by omega)
  · simp [Expr.val,frame]
  · intro e he; simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl|rfl|rfl <;> simp [OracleNativeExpressionReads]
  intro ret μ1 r1 ⟨hc1,hso1,hr1,hd1⟩ σ1 m1 _ y1
  refine l2wc_set' 1 (l2wc_k_safe (by omega)) (by simp [Expr.val])
    (by simp [OracleNativeExpressionReads]) (by l2wc_tc) ?_
  intro σ2 m2 i9 y2
  have hfr : ∀ q, q ≠ 9 → σ2.loc q = (frame [(j : ℤ),(S : ℤ),(cb : ℤ),(Mm : ℤ),(H : ℤ),(tab0 : ℤ),
      (tab1 : ℤ),(T : ℤ),((g0*T : ℕ) : ℤ)]) q := fun q hq => by rw [y2 q hq,y1 q hq]
  have hb : ∀ t < C, (g0+t+1)*T ≤ (g0+C)*T := fun t ht => Nat.mul_le_mul_right _ (by omega)
  have hW : IEnds lim P d (.while (k 0 <' v 9)
      (.call pVisit [v 0, v 2, v 3, v 4, v 5, v 6, v 7, v 8] 10 ;;
       .set 8 (v 8 +' v 7) ;;
       .call pStep [v 0, v 1, v 2] 9)) σ2 r1
      (C*((k 0 <' v 9).cost+1+(100*j+30*T+330))+((k 0 <' v 9).cost+1)) (fun σ r' => I C σ r') := by
    refine IEnds.while I C (100*j+30*T+330) ?_ ?_ ?_
    · refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,fun t' ht' => by omega,?_,hr1,hd1,
        l2wc_dense_zero,l2wc_dense_zero⟩
      all_goals first
        | (rw [hfr _ (by decide)]; simp [frame])
        | skip
      · rw [i9,if_pos hC]
      · intro i hi
        rw [m2,m1,hc1 i hi,ha0 i hi]; simp
      · intro z hz
        rw [m2,m1]
        exact hso1 z (by simp only [Outside]; omega)
    · rintro t σ r' ht ⟨f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,iA,iV,iM,iL,iD,iD0,iD1⟩
      have hbt := hb t ht
      have hsm : (g0+t+1)*T = (g0+t)*T+T := by ring
      have hmono : g0*T ≤ (g0+t)*T := Nat.mul_le_mul_right _ (by omega)
      have hsm' : (g0+(t+1))*T = (g0+t)*T+T := by ring
      refine ⟨⟨l2wc_k_safe (by omega),trivial⟩,?_,⟨trivial,trivial⟩,?_⟩
      · simp only [Cond.Holds,Expr.val,f9,if_pos ht]; norm_num
      -- the visit
      refine l2wc_callThen' (l2wc_visit_imeets (d := d+1) (j := j) (cb := cb) (Mm := Mm) (H := H)
        (tab0 := tab0) (tab1 := tab1) (T := T) (g := g0+t) (μ := σ.mem) (r := r') (a t) hVisit hFill
        (by omega) hw h100 iA iD (by omega) hH hHw hMw (by omega) (by omega)) ?_ ?_ ?_ (by omega)
        (by l2wc_tc) ?_
      · intro e he; simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
        rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial
      · simp only [List.map_cons,List.map_nil,Expr.val,f0,f2,f3,f4,f5,f6,f7,f8]
      · intro e he; simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
        rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial
      intro ret2 μ2 r2 ⟨hv2,hK2,hr2,hdv0,hdv1⟩ σa ma _ ya
      have h1 : (g0+t)*T+T ≤ lim.space := by omega
      have hbZ : (((g0+t)*T : ℕ) : ℤ)+T ≤ lim.word := by
        have h2 : (((g0+t)*T+T : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h1) hw
        rw [Nat.cast_add] at h2; exact h2
      have fa8 : σa.loc 8 = (((g0+t)*T : ℕ) : ℤ) := (ya 8 (by decide)).trans f8
      have fa7 : σa.loc 7 = T := (ya 7 (by decide)).trans f7
      refine l2wc_set' ((((g0+t+1)*T : ℕ)) : ℤ) ⟨trivial,trivial,?_⟩ ?_ (by simp [OracleNativeExpressionReads])
        (by l2wc_tc) ?_
      · simp only [Expr.val,Op.eval,fa8,fa7,abs_le]; constructor <;> omega
      · simp only [Expr.val,Op.eval,fa8,fa7]; push_cast; ring
      intro σb mb fb8 yb
      have hyb : ∀ q, q ≠ 8 → q ≠ 10 → σb.loc q = σ.loc q := fun q h8 h10 => by
        rw [yb q h8,ya q h10]
      have hmb : σb.mem = μ2 := by rw [mb,ma]
      have hA2 : ∀ i < j, σb.mem (cb+i) = (a t i : ℤ) := fun i hi => by
        rw [hmb,hK2 _ (Or.inl (by omega)) (Or.inl (by omega))]; exact iA i hi
      -- the step
      refine l2wc_call' (l2wc_step_imeets (d := d+1) (k := j) (n := S) (ptr := cb) (μ := σb.mem) (r := r2) (a t)
        hStep hPivot hSuffix hA2 (hav t) hj (by omega) hSw hw (by omega) (by omega)
        (fun i h0 h1 => hr2 (iD i h0 h1))) ?_ ?_ ?_ (by omega) (by l2wc_tc) ?_
      · intro e he; simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
        rcases he with rfl|rfl|rfl <;> trivial
      · simp [Expr.val,hyb 0 (by decide) (by decide),hyb 1 (by decide) (by decide),
          hyb 2 (by decide) (by decide),f0,f1,f2]
      · intro e he; simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
        rcases he with rfl|rfl|rfl <;> trivial
      intro ret3 μ3 r3 ⟨hst,hr3,hd3⟩ σc mc fc9 yc
      have hyc : ∀ q, q ≠ 9 → q ≠ 8 → q ≠ 10 → σc.loc q = σ.loc q := fun q h9 h8 h10 => by
        rw [yc q h9,hyb q h8 h10]
      dsimp only at hst
      have hE := haE t ht
      have hK3 : ∀ z, (z < cb ∨ cb+j ≤ z) → μ3 z = μ2 z := by
        intro z hz
        by_cases hq : selectorSubsetPivot (a t) S j j = 0
        · rw [if_pos hq] at hst; rw [hst.2,hmb]
        · rw [if_neg hq] at hst; rw [← hmb]; exact hst.2.2 z (by simp only [Outside]; omega)
      have hret : ret3 = (if t+1 < C then 1 else 0) := by
        by_cases hq : selectorSubsetPivot (a t) S j j = 0
        · rw [if_pos hq] at hst; rw [hst.1,if_neg (hE.1 hq)]
        · rw [if_neg hq] at hst; rw [hst.1,if_pos (by by_contra h; exact hq (hE.2 h))]
      refine ⟨(hyc 0 (by decide) (by decide) (by decide)).trans f0,
        (hyc 1 (by decide) (by decide) (by decide)).trans f1,
        (hyc 2 (by decide) (by decide) (by decide)).trans f2,
        (hyc 3 (by decide) (by decide) (by decide)).trans f3,
        (hyc 4 (by decide) (by decide) (by decide)).trans f4,
        (hyc 5 (by decide) (by decide) (by decide)).trans f5,
        (hyc 6 (by decide) (by decide) (by decide)).trans f6,
        (hyc 7 (by decide) (by decide) (by decide)).trans f7,
        (yc 8 (by decide)).trans fb8,fc9.trans hret,?_,?_,?_,iL.trans (hr2.trans hr3),hd3,
        l2wc_dense_snoc (l2wc_dense_mono iD0 (hr2.trans hr3)) (l2wc_dense_mono hdv0 hr3),
        l2wc_dense_snoc (l2wc_dense_mono iD1 (hr2.trans hr3)) (l2wc_dense_mono hdv1 hr3)⟩
      · intro i hi
        rw [mc,haS t ht i hi]
        by_cases hq : selectorSubsetPivot (a t) S j j = 0
        · rw [if_pos (Or.inl hq)]
          rw [if_pos hq] at hst; rw [hst.2,hA2 i hi]
        · rw [if_neg hq] at hst
          rw [hst.2.1 i hi]
          by_cases hi' : i < selectorSubsetPivot (a t) S j j-1
          · simp [hq,hi']
          · simp [hq,hi']
      · intro t' ht' u hu
        rw [mc]
        have hmu : (g0+t')*T+u < (g0+t+1)*T := by
          have : (g0+t'+1)*T ≤ (g0+t+1)*T := Nat.mul_le_mul_right _ (by omega)
          have : (g0+t'+1)*T = (g0+t')*T+T := by ring
          omega
        rw [hK3 _ (Or.inr (by omega)),hK3 _ (Or.inr (by omega))]
        rcases Nat.lt_succ_iff_lt_or_eq.mp ht' with h|rfl
        · have hlt' : (g0+t')*T+u < (g0+t)*T := by
            have : (g0+t'+1)*T ≤ (g0+t)*T := Nat.mul_le_mul_right _ (by omega)
            have : (g0+t'+1)*T = (g0+t')*T+T := by ring
            omega
          rw [hK2 _ (Or.inl (by omega)) (Or.inl (by omega)),
            hK2 _ (Or.inr (by omega)) (Or.inl (by omega))]
          exact iV t' h u hu
        · rw [hlow]; exact hv2 u hu
      · intro z hz
        rw [mc,hK3 z (by omega),hK2 z (by omega) (by omega)]
        exact iM z (by omega)
    · intro σ r' hI
      have f9 := hI.2.2.2.2.2.2.2.2.2.1
      refine ⟨⟨l2wc_k_safe (by omega),trivial⟩,?_,⟨trivial,trivial⟩,hI⟩
      simp [Cond.Holds,Expr.val,f9]
  have hCb : C*((k 0 <' v 9).cost+1+(100*j+30*T+330)) ≤ C*(100*S+30*T+400) :=
    Nat.mul_le_mul_left _ (by simp only [Cond.cost,Expr.cost]; omega)
  refine IEnds.seq _ hW ?_ ?_
  · rintro σ r' ⟨f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,iA,iV,iM,iL,iD,iD0,iD1⟩
    refine IEnds.set trivial trivial (by
      simp only [Cond.cost,Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at hCb ⊢
      omega) ?_
    exact ⟨by simp [Expr.val,f8],iV,iM,iL,iD0,iD1⟩
  · simp only [Cond.cost,Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at hCb ⊢
    exact l2wc_chan_arith _ _ j S hj hCb

/-- (part) The tables. -/
theorem l2wc_tables_imeets {p pChan pVisit pFill pSuffix pStep pPivot cut S Mm H cb tab0 tab1 T : ℕ}
    {μ : ℕ → ℤ} {r : Set ℤ}
    (hp : P[p]? = some (l2wcTablesBody pChan))
    (hChan : P[pChan]? = some (l2wcChanBody pSuffix pStep pVisit))
    (hVisit : P[pVisit]? = some (l2wcVisitBody pFill)) (hFill : P[pFill]? = some fillBody)
    (hSuffix : P[pSuffix]? = some selectorSubsetSuffixBody)
    (hStep : P[pStep]? = some (selectorSubsetStepBody pPivot pSuffix))
    (hPivot : P[pPivot]? = some selectorSubsetPivotBody)
    (hd : d+3 < lim.depth) (hw : (lim.space : ℤ) ≤ lim.word) (h100 : (100 : ℤ) ≤ lim.word)
    (hcut : cut ≤ S+1) (hcw : (cut : ℤ) ≤ lim.word) (hH : 1 ≤ H) (hHw : ((4*H : ℕ) : ℤ) ≤ lim.word)
    (hMw : (Mm : ℤ) ≤ lim.word)
    (hcb : cb+S ≤ tab0) (htab : tab0+l2wcPre S cut*T ≤ tab1)
    (hsp : tab1+l2wcPre S cut*T ≤ lim.space) :
    IMeets lim P p d [(cut : ℤ),(S : ℤ),(cb : ℤ),(Mm : ℤ),(H : ℤ),(tab0 : ℤ),(tab1 : ℤ),(T : ℤ)] μ r
      (l2wcTablesTime S cut T) fun _ μ' r' =>
        (∀ j < cut, ∀ t < S.choose j, ∀ u < T,
          μ' (tab0+((l2wcPre S j+t)*T+u)) =
            (l2wcCode H false (l2wcLow S Mm j t) (j-l2wcLow S Mm j t) : ℤ) ∧
          μ' (tab1+((l2wcPre S j+t)*T+u)) =
            (l2wcCode H true (l2wcLow S Mm j t) (j-l2wcLow S Mm j t) : ℤ)) ∧
        (∀ z, (z < cb ∨ tab1+l2wcPre S cut*T ≤ z) → μ' z = μ z) ∧ r ⊆ r' ∧
        oracleLightDenseSpan r' tab0 (l2wcPre S cut*T) ∧
        oracleLightDenseSpan r' tab1 (l2wcPre S cut*T) := by
  unfold l2wcTablesTime
  have hcm := Nat.mul_le_mul_left cut (show 20*S+99 ≤ 20*S+100 by omega)
  set pre := l2wcPre S with hpre
  have hpreS : ∀ jj, pre (jj+1) = pre jj+S.choose jj := fun jj => by
    simp only [hpre,l2wcPre,Finset.sum_range_succ]
  have hpreM : ∀ a b, a ≤ b → pre a ≤ pre b := fun a b h => by
    simp only [hpre,l2wcPre]; exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 h)
  let I : ℕ → State → Set ℤ → Prop := fun jj σ r' =>
    σ.loc 0 = cut ∧ σ.loc 1 = S ∧ σ.loc 2 = cb ∧ σ.loc 3 = Mm ∧ σ.loc 4 = H ∧ σ.loc 5 = tab0 ∧
    σ.loc 6 = tab1 ∧ σ.loc 7 = T ∧ σ.loc 8 = ((pre jj*T : ℕ) : ℤ) ∧
    (∀ j < jj, ∀ t < S.choose j, ∀ u < T,
      σ.mem (tab0+((pre j+t)*T+u)) = (l2wcCode H false (l2wcLow S Mm j t) (j-l2wcLow S Mm j t) : ℤ) ∧
      σ.mem (tab1+((pre j+t)*T+u)) = (l2wcCode H true (l2wcLow S Mm j t) (j-l2wcLow S Mm j t) : ℤ)) ∧
    (∀ z, (z < cb ∨ (cb+S ≤ z ∧ z < tab0) ∨ (tab0+pre jj*T ≤ z ∧ z < tab1) ∨ tab1+pre jj*T ≤ z) →
      σ.mem z = μ z) ∧
    r ⊆ r' ∧ oracleLightDenseSpan r' tab0 ((pre jj : ℕ)*T) ∧ oracleLightDenseSpan r' tab1 ((pre jj : ℕ)*T)
  refine IMeets.of_body hp ?_
  unfold l2wcTablesBody
  refine IEnds.setThen 0 (l2wc_k_safe (by omega)) (by simp [Expr.val])
    (by simp [OracleNativeExpressionReads]) (by l2wc_tc) ?_
  have hsum : ∑ jj ∈ Finset.range cut, ((v 0).cost+(9+2+l2wcChanTime S jj T)+7) =
      pre cut*(100*S+30*T+400)+cut*(20*S+99) := by
    have hc : (v 0).cost = 1 := rfl
    rw [hc]; simp only [l2wcChanTime]
    rw [Finset.sum_congr rfl (fun jj _ => show 1+(9+2+(S.choose jj*(100*S+30*T+400)+20*S+80))+7 =
      S.choose jj*(100*S+30*T+400)+(20*S+99) by ring),Finset.sum_add_distrib,← Finset.sum_mul]
    simp [hpre,l2wcPre]
  refine IEnds.seq (pre cut*(100*S+30*T+400)+cut*(20*S+99)+6) (Q₁ := fun σ r' => I cut σ r') ?_ ?_
    (by l2wc_tc)
  · refine IEnds.forVar I cut (fun jj => 9+2+l2wcChanTime S jj T) ?_ ?_ (fun σ r' _ h => h) ?_ hcw
      (by beta_reduce; rw [hsum]; simp only [Expr.cost]; omega)
    · refine ⟨by simp [frame,Function.update_apply],by simp [frame,Function.update_apply],
        by simp [frame,Function.update_apply],by simp [frame,Function.update_apply],
        by simp [frame,Function.update_apply],by simp [frame,Function.update_apply],
        by simp [frame,Function.update_apply],by simp [frame,Function.update_apply],
        by simp [frame,Function.update_apply,hpre,l2wcPre],fun j hj => by omega,fun z _ => rfl,subset_rfl,
        fun i h0 h1 => by simp [hpre,l2wcPre] at h1; omega,fun i h0 h1 => by simp [hpre,l2wcPre] at h1; omega⟩
    · rintro jj σ r' hjj h9 ⟨i0,i1,i2,i3,i4,i5,i6,i7,i8,iV,iM,iL,iD0,iD1⟩
      have hjS : jj ≤ S := by omega
      have hm1 : (pre jj+S.choose jj)*T = pre (jj+1)*T := by rw [hpreS]
      have hm2 : pre jj*T ≤ pre (jj+1)*T := Nat.mul_le_mul_right _ (hpreM _ _ (by omega))
      have hm3 : pre (jj+1)*T ≤ pre cut*T := Nat.mul_le_mul_right _ (hpreM _ _ hjj)
      refine l2wc_call' (l2wc_chan_imeets (d := d+1) (j := jj) (S := S) (cb := cb) (Mm := Mm) (H := H)
        (tab0 := tab0) (tab1 := tab1) (T := T) (g0 := pre jj) (μ := σ.mem) (r := r') hChan hVisit hFill
        hSuffix hStep hPivot (by omega) hw h100 hjS hH hHw hMw hcb (by omega) (by omega)) ?_ ?_ ?_
        (by omega) (by l2wc_tc) ?_
      · intro e he; simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
        rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial
      · simp only [List.map_cons,List.map_nil,Expr.val,i0,i1,i2,i3,i4,i5,i6,i7,i8,h9]
      · intro e he; simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
        rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial
      intro ret μ' r'' ⟨hret,hV,hK,hL,hD0,hD1⟩ σ' m' f8 y'
      have hu : ∀ q, q ≠ 9 → q ≠ 8 →
          ({σ' with loc := Function.update σ'.loc 9 ((jj : ℤ)+1)} : State).loc q = σ.loc q :=
        fun q h9 h8 => by simp [Function.update_apply,h9,y' q h8]
      refine ⟨(y' 9 (by decide)).trans h9,(hu 0 (by decide) (by decide)).trans i0,
        (hu 1 (by decide) (by decide)).trans i1,(hu 2 (by decide) (by decide)).trans i2,
        (hu 3 (by decide) (by decide)).trans i3,(hu 4 (by decide) (by decide)).trans i4,
        (hu 5 (by decide) (by decide)).trans i5,(hu 6 (by decide) (by decide)).trans i6,
        (hu 7 (by decide) (by decide)).trans i7,?_,?_,?_,iL.trans hL,?_,?_⟩
      · show (Function.update σ'.loc 9 ((jj : ℤ)+1)) 8 = _
        rw [Function.update_apply,if_neg (by decide),f8,hret,hm1]
      · intro j hj t ht u hu'
        show σ'.mem _ = _ ∧ σ'.mem _ = _
        rw [m']
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h|rfl
        · have h1 : pre j+t+1 ≤ pre jj := by
            have := hpreS j; have := hpreM (j+1) jj (by omega); omega
          have h3 : (pre j+t+1)*T ≤ pre jj*T := Nat.mul_le_mul_right _ h1
          have h4 : (pre j+t+1)*T = (pre j+t)*T+T := by ring
          rw [hK _ (Or.inr (Or.inl ⟨by omega,by omega⟩)),
            hK _ (Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩)))]
          exact iV j h t ht u hu'
        · exact hV t ht u hu'
      · intro z hz
        show σ'.mem z = _
        rw [m',hK z (by omega)]
        exact iM z (by omega)
      · show oracleLightDenseSpan r'' tab0 (((pre (jj+1) : ℕ) : ℤ)*T)
        have e : ((pre (jj+1) : ℕ) : ℤ)*T = (pre jj : ℤ)*T+((S.choose jj : ℕ) : ℤ)*T := by
          rw [hpreS]; push_cast; ring
        rw [e]; exact l2wc_dense_append (l2wc_dense_mono iD0 hL) hD0
      · show oracleLightDenseSpan r'' tab1 (((pre (jj+1) : ℕ) : ℤ)*T)
        have e : ((pre (jj+1) : ℕ) : ℤ)*T = (pre jj : ℤ)*T+((S.choose jj : ℕ) : ℤ)*T := by
          rw [hpreS]; push_cast; ring
        rw [e]; exact l2wc_dense_append (l2wc_dense_mono iD1 hL) hD1
    · rintro jj σ r' hjj h9 ⟨i0,-⟩
      exact ⟨trivial,by simp [Expr.val,i0],trivial⟩
  · rintro σ r' ⟨i0,i1,i2,i3,i4,i5,i6,i7,i8,iV,iM,iL,iD0,iD1⟩
    refine IEnds.set trivial trivial (by l2wc_tc) ?_
    exact ⟨iV,fun z hz => iM z (by omega),iL,iD0,iD1⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabA1Scratch` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

set_option linter.unusedSimpArgs false
namespace APSPResearch
namespace Frontier
open Light
noncomputable section

theorem wbA1_need_le (M k W cut cp Q : ℕ) (hQ : 1 ≤ Q) (hA : 4^M ≤ 5*Q^2) (hk : k ≤ 10*M)
    (hMk : M+1 ≤ k) (hW : W ≤ 2*M) (hc : cut ≤ 2*M+1) (hcp : cp ≤ 4^M*4^M) :
    7+(M/2+1)+128+cp*(k*16^k*cut*2^W)+(wbArA M k W) ≤ 16^(k+1)*(2^17*Q^10+1)+2^17*(k+1) := by
  unfold wbArA wbArC wbArD
  have hMA : M ≤ 4^M := (Nat.lt_pow_self (by norm_num : 1 < 4)).le
  have hXW : 2^W ≤ 4^M := by
    calc 2^W ≤ 2^(2*M) := Nat.pow_le_pow_right (by norm_num) hW
      _ = 4^M := by rw [pow_mul]; norm_num
  have hA1 : 1 ≤ 4^M := Nat.one_le_pow _ _ (by norm_num)
  have hP1 : 1 ≤ 16^k := Nat.one_le_pow _ _ (by norm_num)
  generalize 4^M = A at *
  generalize 2^W = X at *
  have e16 : 16^(k+1) = 16*16^k := by ring
  rw [e16]
  generalize 16^k = P at *
  have hk' : k ≤ 10*A := by omega
  have hc' : cut ≤ 3*A := by omega
  have hA5 : A^5 ≤ 3125*Q^10 := by
    calc A^5 ≤ (5*Q^2)^5 := Nat.pow_le_pow_left hA 5
      _ = 3125*Q^10 := by ring
  have hQ2 : Q^2 ≤ Q^10 := Nat.pow_le_pow_right hQ (by norm_num)
  have h1 : cp*(k*P*cut*X) ≤ (A*A)*((10*A)*P*(3*A)*A) :=
    Nat.mul_le_mul hcp (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hk' le_rfl) hc') hXW)
  have h2 : (A*A)*((10*A)*P*(3*A)*A) = 30*A^5*P := by ring
  have h3 : 30*A^5*P ≤ 30*(3125*Q^10)*P := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hA5)
  have h4 : (2*k+1)*P ≤ (20*A+1)*P := Nat.mul_le_mul_right _ (by omega)
  have h5 : A ≤ 5*Q^2 := hA
  have h6 : (20*A+1)*P ≤ 101*Q^10*P := by
    apply Nat.mul_le_mul_right
    nlinarith
  have h7 : 2*M+4+(2*W+4+(70*k+8)) + 7+(M/2+1)+128 ≤ 2000*(A+1)*P := by
    have : 2*M+4+(2*W+4+(70*k+8)) + 7+(M/2+1)+128 ≤ 2000*(A+1) := by omega
    calc _ ≤ 2000*(A+1) := this
      _ = 2000*(A+1)*1 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hP1
  have h8 : 2000*(A+1)*P ≤ 12000*Q^10*P := by
    apply Nat.mul_le_mul_right
    nlinarith
  have h9 : 16*P*(2^17*Q^10+1) ≥ 2000000*Q^10*P := by nlinarith [Nat.zero_le (P*Q^10)]
  nlinarith [Nat.zero_le (2^17*(k+1)), Nat.zero_le (P*Q^10)]

/-- The scratch need of the prelude. -/
def wbA1Scratch (pars : List ℕ) : ℕ := wbWord (l2wbrOut pars) (polyBound 17 10 pars)

theorem wbA1_scratch_poly : ∃ s k : ℕ, ∀ pars, wbA1Scratch pars ≤ polyBound s k pars := by
  obtain ⟨s, k, h⟩ := wbm_wordPoly_done 17 10
  exact ⟨s, k, h⟩

theorem wbA1_scratch_ok (pars : List ℕ) (W cut cp : ℕ)
    (hMk : l2wbrMid pars+1 ≤ l2wbrOut pars) (hW : W ≤ 2*l2wbrMid pars)
    (hc : cut ≤ 2*l2wbrMid pars+1) (hcp : cp ≤ 4^l2wbrMid pars*4^l2wbrMid pars) :
    7+(l2wbrMid pars/2+1)+128+cp*(l2wbrOut pars*16^(l2wbrOut pars)*cut*2^W)+
      wbArA (l2wbrMid pars) (l2wbrOut pars) W ≤ wbA1Scratch pars := by
  have hQ : 1 ≤ (pars.map (·+1)).prod := le_trans (by omega) (l2wbr_get_le pars 0)
  have := wbA1_need_le (l2wbrMid pars) (l2wbrOut pars) W cut cp ((pars.map (·+1)).prod) hQ
    (l2wbr_A_le pars) (l2wbrOut_le pars) hMk hW hc hcp
  unfold wbA1Scratch wbWord polyBound
  exact this

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabA1Bounds` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

set_option linter.unusedSimpArgs false
namespace APSPResearch
namespace Frontier
open Light
noncomputable section

theorem wbA1_bounds (M k W cut cp sh e rank0 S : ℕ) (hM : 1 ≤ M) (hMk : M+1 ≤ k) (hWk : W ≤ k)
    (hcut : 1 ≤ cut) (hcp : rank0 < cp) (hsh : 0 < sh) (hshcp : sh ≤ cp)
    (hS : 7+(M/2+1)+128+cp*(k*16^k*cut*2^W)+wbArA M k W ≤ S) (h17 : 2^17*(k+1) ≤ S) :
    let aA := e+7+(M/2+1)+128+cp*(k*16^k*cut*2^W)
    aA+wbArA M k W ≤ e+S ∧ 10107*M+10107 ≤ e+S ∧ 1000*(k+M)+1000 ≤ e+S ∧ rank0+sh+1 ≤ e+S ∧
    2^W ≤ e+S ∧ 16^k ≤ e+S ∧ 2^(2*M) ≤ e+S ∧ k*16^k ≤ e+S ∧ k*16^k*cut ≤ e+S ∧
    k*16^k*cut*2^W ≤ e+S ∧ 2 ≤ e+S ∧ M/2*W+k+1 ≤ e+S ∧ 36*M+24+26 ≤ e+S := by
  intro aA
  have haA : aA = e+7+(M/2+1)+128+cp*(k*16^k*cut*2^W) := rfl
  clear_value aA
  have hP1 : 1 ≤ 16^k := Nat.one_le_pow _ _ (by norm_num)
  have hP16 : 16 ≤ 16^k := by
    calc 16 = 16^1 := by norm_num
      _ ≤ 16^k := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hPk : k+1 ≤ 16^k := by
    have := Nat.lt_pow_self (by norm_num : 1 < 16) (n := k)
    omega
  have hX1 : 1 ≤ 2^W := Nat.one_le_pow _ _ (by norm_num)
  have hA : 2^(2*M) ≤ 16^k := by
    calc 2^(2*M) ≤ 2^(4*k) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 16^k := by rw [pow_mul]; norm_num
  have hb1 : 16^k ≤ k*16^k := Nat.le_mul_of_pos_left _ (by omega)
  have hb2 : k*16^k ≤ k*16^k*cut := Nat.le_mul_of_pos_right _ hcut
  have hb3 : k*16^k*cut ≤ k*16^k*cut*2^W := Nat.le_mul_of_pos_right _ hX1
  have hX : 2^W ≤ k*16^k*cut*2^W := Nat.le_mul_of_pos_left _ (by
    have : 1 ≤ k*16^k*cut := le_trans hP1 (hb1.trans hb2)
    omega)
  have hb4 : k*16^k*cut*2^W ≤ cp*(k*16^k*cut*2^W) := Nat.le_mul_of_pos_left _ (by omega)
  generalize k*16^k*cut*2^W = blk at *
  generalize hbb : cp*blk = cb at *
  have hcb16 : 2*cp ≤ cb := by
    rw [← hbb]
    have : 16 ≤ blk := by
      have := hb1.trans (hb2.trans hb3); omega
    nlinarith
  have hpk : (k+1)*(2*k+1) ≤ (2*k+1)*16^k := by nlinarith
  have hq : M/2*W ≤ k*k := Nat.mul_le_mul (by omega) hWk
  have hkk2 : k*k+k+1 ≤ (2*k+1)*16^k := by nlinarith
  unfold wbArA wbArC wbArD at hS ⊢
  have h17' : 131072*(k+1) ≤ S := by simpa using h17
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabA1Facts` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

set_option linter.unusedSimpArgs false
namespace APSPResearch
namespace Frontier
open Light
noncomputable section

theorem wbA1_ceil_iff (M j : ℕ) : j < ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊ ↔ 1000*j < 10107*M := by
  rw [Nat.lt_ceil]
  constructor <;> intro h
  · have : ((1000*j : ℕ) : ℝ) < ((10107*M : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · have : ((1000*j : ℕ) : ℝ) < ((10107*M : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at this; linarith

theorem wbA1_ceil_ge (M : ℕ) : 10*M ≤ ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊ := by
  have h1 : ((10*M : ℕ) : ℝ) ≤ (10107/1000 : ℝ)*(M : ℝ) := by
    push_cast; have : (0:ℝ) ≤ M := Nat.cast_nonneg _; linarith
  exact_mod_cast h1.trans (Nat.le_ceil _)

theorem wbA1_pre_le (M cut : ℕ) (hc : cut ≤ 2*M+1) : l2wcPre (2*M) cut ≤ 4^M := by
  unfold l2wcPre
  calc ∑ i ∈ Finset.range cut, (2*M).choose i ≤ ∑ i ∈ Finset.range (2*M+1), (2*M).choose i :=
        Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr hc)
    _ = 2^(2*M) := Nat.sum_range_choose _
    _ = 4^M := by rw [pow_mul]; norm_num

theorem wbA1_win_le (M : ℕ) : (36*M+24)/25 ≤ 2*M := by
  rcases Nat.eq_zero_or_pos M with rfl | h
  · norm_num
  · omega

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_IColsClasses` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, index stage, cols part: the class lists

`l2wcClassesBody` (frame `[ct, lp, H, slabs, copies, tab0, tab1, lengths]`): for `κ < 4H` write
the header `[lp+3·off κ, len κ]` at `ct+2κ` and the list `l2wcClassList … κ` (code table `tab0`
below `2H`, `tab1` above) from the count `off κ`. Returns the total count `l2wcTot`.
-/

namespace APSPResearch
namespace Frontier

open Light

noncomputable section

/-- The total count of the class writer. -/
def l2wcTot (H slabs copies : ℕ) (code0 code1 act : ℕ → ℕ) : ℕ :=
  l2wcOff H slabs copies code0 code1 act (4*H)

/-- Time of the class writer. -/
def l2wcClassesTime (H slabs copies tot : ℕ) : ℕ := 4*H*(slabs*(100*copies+60)+100)+50*tot+20

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem l2wc_s_addmul {σ : State} {i j a b c : ℕ} (hi : σ.loc i = a) (hj : σ.loc j = b)
    (hc : (c : ℤ) ≤ lim.word) (hw : ((a+c*b : ℕ) : ℤ) ≤ lim.word) :
    (v i +' k c *' v j).Safe lim σ ∧ (v i +' k c *' v j).val σ = ((a+c*b : ℕ) : ℤ) := by
  have hcb : ((c*b : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (show c*b ≤ a+c*b by omega)) hw
  have hv1 : (k c *' v j).val σ = ((c*b : ℕ) : ℤ) := by
    simp only [Expr.val,Op.eval]; rw [hj]; push_cast; rfl
  have hv : (v i +' k c *' v j).val σ = ((a+c*b : ℕ) : ℤ) := by
    simp only [Expr.val,Op.eval]; rw [hi,hj]; push_cast; rfl
  refine ⟨⟨trivial,⟨hc,trivial,?_⟩,?_⟩,hv⟩
  · change |(k c *' v j).val σ| ≤ lim.word
    rw [hv1,abs_le]; constructor <;> omega
  · change |(v i +' k c *' v j).val σ| ≤ lim.word
    rw [hv,abs_le]; constructor <;> omega

theorem l2wc_s_addmul1 {σ : State} {i j a b c : ℕ} (hi : σ.loc i = a) (hj : σ.loc j = b)
    (hc : (c : ℤ) ≤ lim.word) (h1 : (1 : ℤ) ≤ lim.word) (hw : ((a+c*b+1 : ℕ) : ℤ) ≤ lim.word) :
    (v i +' k c *' v j +' k 1).Safe lim σ ∧ (v i +' k c *' v j +' k 1).val σ = ((a+c*b+1 : ℕ) : ℤ) := by
  obtain ⟨hs,hv⟩ := l2wc_s_addmul (lim := lim) hi hj hc
    (le_trans (by exact_mod_cast (show a+c*b ≤ a+c*b+1 by omega)) hw)
  have hv' : (v i +' k c *' v j +' k 1).val σ = ((a+c*b+1 : ℕ) : ℤ) := by
    change Op.add.eval ((v i +' k c *' v j).val σ) _ = _
    rw [hv]; simp [Op.eval,Expr.val]
  refine ⟨⟨hs,h1,?_⟩,hv'⟩
  change |(v i +' k c *' v j +' k 1).val σ| ≤ lim.word
  rw [hv',abs_le]; constructor <;> omega

theorem l2wc_s_sub {σ : State} {i j a b : ℕ} (hi : σ.loc i = ((a+b : ℕ) : ℤ)) (hj : σ.loc j = a)
    (hw : ((a+b : ℕ) : ℤ) ≤ lim.word) :
    (v i -' v j).Safe lim σ ∧ (v i -' v j).val σ = (b : ℤ) := by
  have hv : (v i -' v j).val σ = (b : ℤ) := by
    simp only [Expr.val,Op.eval]; rw [hi,hj]; push_cast; ring
  refine ⟨⟨trivial,trivial,?_⟩,hv⟩
  change |(v i -' v j).val σ| ≤ lim.word
  rw [hv,abs_le]; push_cast at hw; constructor <;> omega

/-- (part) All classes. -/
theorem l2wc_classes_imeets {p pClass pSlab pCopy ct lp H slabs copies tab0 tab1 lengths : ℕ}
    {μ : ℕ → ℤ} {r : Set ℤ} (code0 code1 act : ℕ → ℕ)
    (hp : P[p]? = some (l2wcClassesBody pClass)) (hClass : P[pClass]? = some (l2wcClassBody pSlab))
    (hSlab : P[pSlab]? = some (l2wcSlabBody pCopy)) (hCopy : P[pCopy]? = some l2wcCopyBody)
    (hd : d+2 < lim.depth) (hw : (lim.space : ℤ) ≤ lim.word) (h100 : (100 : ℤ) ≤ lim.word)
    (hslabs : (slabs : ℤ) ≤ lim.word)
    (hcode0 : ∀ c < copies, μ (tab0+c) = (code0 c : ℤ)) (hcode1 : ∀ c < copies, μ (tab1+c) = (code1 c : ℤ))
    (hact : ∀ c < copies, μ (lengths+c) = (act c : ℤ))
    (hL0 : oracleLightDenseSpan r tab0 copies) (hL1 : oracleLightDenseSpan r tab1 copies)
    (hLa : oracleLightDenseSpan r lengths copies)
    (hS0 : tab0+copies ≤ ct) (hS1 : tab1+copies ≤ ct) (hSa : lengths+copies ≤ ct)
    (hct : ct+2*(4*H) ≤ lp)
    (hsp : lp+3*l2wcTot H slabs copies code0 code1 act ≤ lim.space) :
    IMeets lim P p d [(ct : ℤ),(lp : ℤ),(H : ℤ),(slabs : ℤ),(copies : ℤ),(tab0 : ℤ),(tab1 : ℤ),
        (lengths : ℤ)] μ r
      (l2wcClassesTime H slabs copies (l2wcTot H slabs copies code0 code1 act))
      fun ret μ' r' => ret = (l2wcTot H slabs copies code0 code1 act : ℤ) ∧
        (∀ κ < 4*H,
          Seg μ' (ct+2*κ) [((lp+3*l2wcOff H slabs copies code0 code1 act κ : ℕ) : ℤ),
            ((l2wcClassList H slabs copies code0 code1 act κ).length : ℤ)] ∧
          L2WCWrote μ' lp (l2wcOff H slabs copies code0 code1 act κ)
            (l2wcClassList H slabs copies code0 code1 act κ) ∧
          l2wcOff H slabs copies code0 code1 act κ+(l2wcClassList H slabs copies code0 code1 act κ).length ≤
            l2wcTot H slabs copies code0 code1 act) ∧
        (∀ z, (z < ct ∨ lp+3*l2wcTot H slabs copies code0 code1 act ≤ z) → μ' z = μ z) ∧
        r ⊆ r' ∧ oracleLightDenseSpan r' ct (2*(4*H)) ∧
        oracleLightDenseSpan r' lp (3*l2wcTot H slabs copies code0 code1 act) := by
  set off := l2wcOff H slabs copies code0 code1 act with hoffdef
  set Lc := l2wcClassList H slabs copies code0 code1 act with hLcdef
  set tot := l2wcTot H slabs copies code0 code1 act with htotdef
  have hoffS : ∀ κ, off (κ+1) = off κ+(Lc κ).length := fun κ => by
    simp only [hoffdef,hLcdef,l2wcOff,Finset.sum_range_succ]
  have hoffM : ∀ κ ≤ 4*H, off κ ≤ tot := fun κ h => by
    simp only [hoffdef,htotdef,l2wcTot,l2wcOff]; exact l2wc_sum_mono h
  have hoffM' : ∀ κ κ', κ ≤ κ' → off κ ≤ off κ' := fun κ κ' h => by
    simp only [hoffdef,l2wcOff]; exact l2wc_sum_mono h
  have hspZ : ((lp+3*tot : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hsp
  push_cast at hspZ
  have h4H : ((4*H : ℕ) : ℤ) ≤ lim.word := by push_cast; omega
  let I : ℕ → State → Set ℤ → Prop := fun κ σ r' =>
    σ.loc 0 = ct ∧ σ.loc 1 = lp ∧ σ.loc 2 = H ∧ σ.loc 3 = slabs ∧ σ.loc 4 = copies ∧
    σ.loc 5 = tab0 ∧ σ.loc 6 = tab1 ∧ σ.loc 7 = lengths ∧ σ.loc 8 = ((off κ : ℕ) : ℤ) ∧
    (∀ κ' < κ, Seg σ.mem (ct+2*κ') [((lp+3*off κ' : ℕ) : ℤ),((Lc κ').length : ℤ)] ∧
      L2WCWrote σ.mem lp (off κ') (Lc κ')) ∧
    (∀ z, (z < ct ∨ (ct+2*κ ≤ z ∧ z < lp) ∨ lp+3*off κ ≤ z) → σ.mem z = μ z) ∧ r ⊆ r' ∧
    oracleLightDenseSpan r' ct (2*κ) ∧ oracleLightDenseSpan r' lp (3*off κ)
  refine IMeets.of_body hp ?_
  unfold l2wcClassesBody l2wcClassesTime
  have hS : 4*H*(slabs*(100*copies+60)+73)+23*(4*H) = 4*H*(slabs*(100*copies+60)+100)-4*H*4 := by
    have : 4*H*(slabs*(100*copies+60)+100) = 4*H*(slabs*(100*copies+60)+73)+27*(4*H) := by ring
    omega
  refine IEnds.setThen 0 (l2wc_k_safe (by omega)) (by simp [Expr.val]) (by simp [OracleNativeExpressionReads])
    (by simp [Expr.cost]) ?_
  refine IEnds.seq (4*H*(slabs*(100*copies+60)+73)+50*tot+8) (Q₁ := fun σ r' => I (4*H) σ r') ?_ ?_
    (by have : 4*H*(slabs*(100*copies+60)+73) ≤ 4*H*(slabs*(100*copies+60)+100) :=
          Nat.mul_le_mul_left _ (by omega)
        simp only [Expr.cost]; omega)
  · refine IEnds.forVar I (4*H) (fun κ => 63+slabs*(100*copies+60)+50*(Lc κ).length) ?_ ?_
      (fun σ r' _ h => h) ?_ h4H ?_
    · refine ⟨by simp [frame],by simp [frame],by simp [frame],by simp [frame],by simp [frame],
        by simp [frame],by simp [frame],by simp [frame],by simp [frame,Function.update_apply,hoffdef,l2wcOff],
        fun κ' h => by omega,fun z _ => rfl,subset_rfl,fun i h0 h1 => by simp at h1; omega,
        fun i h0 h1 => by simp [hoffdef,l2wcOff] at h1; omega⟩
    · rintro j σ r' hj h9 ⟨i0,i1,i2,i3,i4,i5,i6,i7,i8,iS,iM,iL,iD1,iD2⟩
      have hj1 : off (j+1) ≤ tot := hoffM (j+1) hj
      have hlenS := hoffS j
      set cd : ℕ := if j < 2*H then tab0 else tab1 with hcd
      set codeF := l2wcCodeAt H code0 code1 j with hcodeF
      have hLcj : Lc j = l2wcList slabs copies codeF act j := rfl
      have hLcl : (l2wcList slabs copies codeF act j).length = (Lc j).length := rfl
      have hcdS : cd+copies ≤ ct := by rw [hcd]; split_ifs <;> omega
      have hcdv : ∀ c < copies, μ (cd+c) = (codeF c : ℤ) := by
        intro c hc; rw [hcd,hcodeF,l2wcCodeAt]; split_ifs
        · exact hcode0 c hc
        · exact hcode1 c hc
      have hcdL : oracleLightDenseSpan r cd copies := by
        rw [hcd]; split_ifs
        · exact hL0
        · exact hL1
      -- codes register
      refine IEnds.setThen (tab0 : ℤ) trivial (by simp [Expr.val,i5]) (by simp [OracleNativeExpressionReads])
        (by simp only [Expr.cost]; omega) ?_
      refine IEnds.seq 8 (Q₁ := fun σ' r'' => r' = r'' ∧ σ'.mem = σ.mem ∧ σ'.loc 10 = (cd : ℤ) ∧
        ∀ i, i ≠ 10 → σ'.loc i = σ.loc i) ?_ ?_ (by simp only [Expr.cost]; omega)
      · have hk2 : (k 2 *' v 2).Safe lim { σ with loc := Function.update σ.loc 10 (tab0 : ℤ) } ∧
            (k 2 *' v 2).val { σ with loc := Function.update σ.loc 10 (tab0 : ℤ) } = ((2*H : ℕ) : ℤ) := by
          have hv : (k 2 *' v 2).val { σ with loc := Function.update σ.loc 10 (tab0 : ℤ) } =
              ((2*H : ℕ) : ℤ) := by
            simp [Expr.val,Op.eval,Function.update_apply,i2]
          refine ⟨⟨l2wc_k_safe (by omega),trivial,?_⟩,hv⟩
          change |(k 2 *' v 2).val _| ≤ lim.word
          rw [hv,abs_le]; push_cast; constructor <;> omega
        refine IEnds.ite ⟨trivial,hk2.1⟩ ⟨trivial,by simp [OracleNativeExpressionReads]⟩
          (fun hc => ?_) (fun hc => ?_) (by simp [Cond.cost,Expr.cost])
        · have hlt : j < 2*H := by
            have : (j : ℤ) < ((2*H : ℕ) : ℤ) := by
              simp only [Cond.Holds] at hc; rw [hk2.2] at hc
              simpa [Expr.val,Function.update_apply,h9] using hc
            exact_mod_cast this
          refine IEnds.skip ⟨rfl,rfl,by simp [hcd,hlt],fun i hi => by simp [Function.update_apply,hi]⟩
        · have hlt : ¬ j < 2*H := by
            intro h; apply hc
            simp only [Cond.Holds]; rw [hk2.2]
            simp only [Expr.val,Function.update_apply,h9]; simp; exact_mod_cast h
          refine IEnds.set trivial (by simp [OracleNativeExpressionReads]) (by simp [Expr.cost]) ?_
          refine ⟨rfl,rfl,by simp [hcd,hlt,Expr.val,Function.update_apply,i6],fun i hi => by
            simp [Function.update_apply,hi]⟩
      rintro σ2 r2 ⟨hr2,hm2,h10,hO⟩
      subst hr2
      have j0 : σ2.loc 0 = ct := by rw [hO 0 (by decide)]; exact i0
      have j1 : σ2.loc 1 = lp := by rw [hO 1 (by decide)]; exact i1
      have j3 : σ2.loc 3 = slabs := by rw [hO 3 (by decide)]; exact i3
      have j4 : σ2.loc 4 = copies := by rw [hO 4 (by decide)]; exact i4
      have j7 : σ2.loc 7 = lengths := by rw [hO 7 (by decide)]; exact i7
      have j8 : σ2.loc 8 = ((off j : ℕ) : ℤ) := by rw [hO 8 (by decide)]; exact i8
      have j9 : σ2.loc 9 = (j : ℤ) := by rw [hO 9 (by decide)]; exact h9
      -- header address
      obtain ⟨ha1,ha2⟩ := l2wc_s_addmul (lim := lim) (σ := σ2) (i := 0) (j := 9) (c := 2) j0 j9
        (by omega) (by push_cast; omega)
      obtain ⟨he1,he2⟩ := l2wc_s_addmul (lim := lim) (σ := σ2) (i := 1) (j := 8) (c := 3) j1 j8
        (by omega) (by push_cast; omega)
      refine IEnds.storeThen (ct+2*j) ((lp+3*off j : ℕ) : ℤ) ha1 ha2 he1 he2 (by omega)
        (by simp [OracleNativeExpressionReads]) (by simp [OracleNativeExpressionReads])
        (by simp only [Expr.cost]; omega) ?_
      set μ3 := Function.update σ2.mem (ct+2*j) ((lp+3*off j : ℕ) : ℤ) with hμ3
      have hμ3v : ∀ z, z ≠ ct+2*j → μ3 z = μ z ∨ True := fun _ _ => Or.inr trivial
      have hμ3e : ∀ z, z < ct → μ3 z = μ z := by
        intro z hz; rw [hμ3,Function.update_of_ne (by omega),hm2]; exact iM z (Or.inl hz)
      have hr3 : r ⊆ insert ((ct+2*j : ℕ) : ℤ) r' := iL.trans (Set.subset_insert _ _)
      -- the class
      refine IEnds.callThen (l2wc_class_imeets (d := d+1) (lp := lp) (cnt := off j) (slabs := slabs)
        (copies := copies) (codes := cd) (lengths := lengths) (κ := j) (μ := μ3)
        (r := insert ((ct+2*j : ℕ) : ℤ) r') codeF act hClass hSlab hCopy (by omega) hw h100 hslabs
        (fun c hc => by rw [hμ3e _ (by omega)]; exact hcdv c hc)
        (fun c hc => by rw [hμ3e _ (by omega)]; exact hact c hc)
        (l2wc_dense_mono hcdL hr3) (l2wc_dense_mono hLa hr3) (by omega) (by omega)
        (by rw [← hLcj]; omega)) ?_ ?_ ?_ (by omega) ?_ ?_
      · intro e he; simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
        rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial
      · simp only [List.map_cons,List.map_nil,Expr.val,j1,j8,j3,j4,h10,j7,j9]
      · intro e he; simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
        rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost,l2wcClassTime]
        rw [← hLcj]; omega
      rintro ret μ4 r4 ⟨hret,hW,hK,hL4,hD4⟩
      rw [← hLcj] at hret hW hK hD4
      -- the length
      have k11 : Function.update σ2.loc 11 ret 11 = ((off j+(Lc j).length : ℕ) : ℤ) := by
        rw [Function.update_self,hret]
      have k8 : Function.update σ2.loc 11 ret 8 = ((off j : ℕ) : ℤ) := by
        rw [Function.update_of_ne (by decide),j8]
      have k0 : Function.update σ2.loc 11 ret 0 = ct := by rw [Function.update_of_ne (by decide),j0]
      have k9 : Function.update σ2.loc 11 ret 9 = j := by rw [Function.update_of_ne (by decide),j9]
      obtain ⟨hb1,hb2⟩ := l2wc_s_addmul1 (lim := lim)
        (σ := ⟨Function.update σ2.loc 11 ret,μ4⟩) (i := 0) (j := 9) (c := 2) k0 k9 (by omega) (by omega)
        (by push_cast; omega)
      obtain ⟨hl1,hl2⟩ := l2wc_s_sub (lim := lim) (σ := ⟨Function.update σ2.loc 11 ret,μ4⟩) (i := 11)
        (j := 8) k11 k8 (by push_cast; omega)
      refine IEnds.storeThen (ct+2*j+1) ((Lc j).length : ℤ) hb1 hb2 hl1 hl2 (by omega)
        (by simp [OracleNativeExpressionReads]) (by simp [OracleNativeExpressionReads])
        (by simp only [Expr.cost,l2wcClassTime,hLcl,List.map_cons,List.map_nil,List.sum_cons,
          List.sum_nil]; omega) ?_
      refine IEnds.set trivial (by simp [OracleNativeExpressionReads])
        (by simp only [Expr.cost,l2wcClassTime,hLcl,List.map_cons,List.map_nil,List.sum_cons,
          List.sum_nil]; omega) ?_
      set μ5 := Function.update μ4 (ct+2*j+1) ((Lc j).length : ℤ) with hμ5
      -- memory facts
      have hm5 : ∀ z, z ≠ ct+2*j+1 → z ≠ ct+2*j → (z < lp+3*off j ∨ lp+3*(off j+(Lc j).length) ≤ z) →
          μ5 z = σ.mem z := by
        intro z h1 h2 h3
        rw [hμ5,Function.update_of_ne h1,hK z h3,hμ3,Function.update_of_ne h2,hm2]
      refine ⟨by simp [Function.update_apply,j9],?_⟩
      refine ⟨by simp [Function.update_apply,j0],by simp [Function.update_apply,j1],
        by simp [Function.update_apply,hO 2 (by decide),i2],by simp [Function.update_apply,j3],
        by simp [Function.update_apply,j4],by simp [Function.update_apply,hO 5 (by decide),i5],
        by simp [Function.update_apply,hO 6 (by decide),i6],by simp [Function.update_apply,j7],
        by simp only [Function.update_apply]; simp [hlenS]; exact_mod_cast hret,?_,?_,?_,?_,?_⟩
      · intro κ' hκ'
        dsimp only
        rcases Nat.lt_succ_iff_lt_or_eq.mp hκ' with hκ'|rfl
        · obtain ⟨hs,hw'⟩ := iS κ' hκ'
          have hκ1 := hoffS κ'
          have hκ2 := hoffM' (κ'+1) j hκ'
          refine ⟨fun i hi => ?_,hw'.mono fun z h1 h2 => ?_⟩
          · have hi2 : i < 2 := by simpa using hi
            rw [hm5 _ (by omega) (by omega) (Or.inl (by omega))]
            exact hs i hi
          · rw [hm5 _ (by omega) (by omega) (Or.inl (by omega))]
        · refine ⟨fun i hi => ?_,hW.mono fun z h1 h2 => ?_⟩
          · have hi2 : i < 2 := by simpa using hi
            interval_cases i
            · simp only [hμ5,List.getElem_cons_zero,Nat.add_zero]
              rw [Function.update_of_ne (by omega),hK _ (Or.inl (by omega)),hμ3,Function.update_self]
            · simp [hμ5]
          · rw [hμ5,Function.update_of_ne (by omega)]
      · intro z hz
        dsimp only
        rw [hm5 z (by omega) (by omega) (by omega)]
        exact iM z (by omega)
      · exact hr3.trans (hL4.trans (Set.subset_insert _ _))
      · intro i h0 h1
        by_cases hi : i < 2*j
        · exact Set.mem_insert_of_mem _ (hL4 (Set.mem_insert_of_mem _ (iD1 i h0 hi)))
        · have : i = 2*j ∨ i = 2*j+1 := by push_cast at h1; omega
          rcases this with rfl|rfl
          · refine Set.mem_insert_of_mem _ (hL4 ?_)
            convert Set.mem_insert _ _ using 1; push_cast; ring
          · convert Set.mem_insert _ _ using 1; push_cast; ring
      · rw [hoffS]
        have hA := l2wc_dense_mono iD2 (r' := insert ((ct+2*j+1 : ℕ) : ℤ) r4)
          ((Set.subset_insert ((ct+2*j : ℕ) : ℤ) r').trans (hL4.trans (Set.subset_insert _ _)))
        have hB := l2wc_dense_mono hD4 (r' := insert ((ct+2*j+1 : ℕ) : ℤ) r4) (Set.subset_insert _ r4)
        have := l2wc_dense_append hA hB
        push_cast at this ⊢; convert this using 2; ring
    · rintro j σ r' hj h9 ⟨i0,i1,i2,-⟩
      refine ⟨⟨l2wc_k_safe (by omega),trivial,?_⟩,?_,by simp [OracleNativeExpressionReads]⟩
      · change |(k 4 *' v 2).val σ| ≤ lim.word
        simp only [Expr.val,Op.eval,i2,abs_le]; push_cast at h4H ⊢; constructor <;> omega
      · simp [Expr.val,Op.eval,i2]
    · simp only [Expr.cost]
      have h3 := l2wc_sum_affine (4*H) (73+slabs*(100*copies+60)) 50 (fun κ => (Lc κ).length)
      have h4 : ∑ x ∈ Finset.range (4*H), (1+1+1+(63+slabs*(100*copies+60)+50*(Lc x).length)+7) =
          ∑ x ∈ Finset.range (4*H), (73+slabs*(100*copies+60)+50*(Lc x).length) :=
        Finset.sum_congr rfl (fun _ _ => by ring)
      have h5 : ∑ x ∈ Finset.range (4*H), (Lc x).length = tot := rfl
      have h6 : 4*H*(73+slabs*(100*copies+60)) = 4*H*(slabs*(100*copies+60)+73) := by ring
      omega
  · rintro σ r' ⟨i0,i1,i2,i3,i4,i5,i6,i7,i8,iS,iM,iL,iD1,iD2⟩
    have htot' : off (4*H) = tot := rfl
    refine IEnds.set trivial (by simp [OracleNativeExpressionReads]) (by simp only [Expr.cost]; omega) ?_
    refine ⟨by simp [Expr.val,i8,htot'],fun κ hκ => ⟨(iS κ hκ).1,(iS κ hκ).2,?_⟩,fun z hz => iM z (by omega),
      iL,iD1,iD2⟩
    rw [← hoffS]; exact hoffM (κ+1) hκ

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_IColsClock` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, index stage, cols part: clock and cells

The entry time `l2wcEntryTime` is `O(n+M)` for the three divisions, `O(chan·(M+T)+cut·M)` for the
tables and `O(H·slabs·copies+tot)` for the class lists, with `tot ≤ 4H·slabs·copies·cut`. With
`copies = chan·T`, `T ≤ pairC·(log n+1)²`, `H, cut ≤ 2L` (`L = log₂ n+M+1`) this is
`≤ C·l2LayEnv 4` (`l2wc_clock`). The cells `2M+2·copies+8H+3·tot+7` are polynomial
(`l2wc_cells`).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## Size facts (as in `FrontierL2_Build_BankSize`) -/

theorem l2wc_mid_eq (x : OracleInst) (hp : 0 < x.p) : mid x hp = Nat.clog 4 (x.s*x.p) := rfl

theorem l2wc_pow_mid_le (x : OracleInst) (hp : 0 < x.p) : 4^(mid x hp) ≤ 4*(x.s*x.p)+1 := by
  rw [l2wc_mid_eq]
  rcases Nat.lt_or_ge 1 (x.s*x.p) with h|h
  · have h1 := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 4) h
    have hc : 0 < Nat.clog 4 (x.s*x.p) := Nat.clog_pos (by norm_num) h
    obtain ⟨m,hm⟩ : ∃ m, Nat.clog 4 (x.s*x.p) = m+1 := ⟨_,(Nat.succ_pred_eq_of_pos hc).symm⟩
    rw [hm] at h1 ⊢
    simp only [Nat.pred_eq_sub_one,Nat.add_sub_cancel] at h1
    rw [pow_succ]; omega
  · rw [Nat.clog_of_right_le_one h]; simp

theorem l2wc_channelCount_le (M : ℕ) : lowChannelCount M ≤ 4^M := by
  unfold lowChannelCount
  have hsub : Finset.range (selectorLowFullFoldCutoff M) ⊆ Finset.range (2*M+1) :=
    Finset.range_subset_range.mpr (l2wc_cutoff_le M)
  calc ∑ k ∈ Finset.range (selectorLowFullFoldCutoff M), (2*M).choose k
      ≤ ∑ k ∈ Finset.range (2*M+1), (2*M).choose k := Finset.sum_le_sum_of_subset hsub
    _ = 2^(2*M) := Nat.sum_range_choose (2*M)
    _ = 4^M := by rw [pow_mul]; norm_num

/-- Time of the entry. -/
def l2wcEntryTime (n S M cut T H slabs copies tot : ℕ) : ℕ :=
  400+10*S+10*M+10*n+l2wcTablesTime S cut T+l2wcClassesTime H slabs copies tot

/-- The polynomial comparison behind the clock. -/
theorem l2wc_poly (L E R slabs n M H cut T cps tot pc : ℕ) (hL1 : 1 ≤ L) (hE : 1 ≤ E) (hR1 : 1 ≤ R)
    (hM : M+1 ≤ L) (hH : H ≤ L) (hcut : cut ≤ 2*L) (hn : n ≤ R) (hsl : slabs ≤ R)
    (hT : T ≤ pc*L^2) (hcps : cps = E*T) (htot : tot ≤ 4*H*(slabs*(cps*cut))) :
    400+10*(2*M)+10*M+10*n+(E*(100*(2*M)+30*T+400)+cut*(20*(2*M)+100)+20)+
      (4*H*(slabs*(100*cps+60)+100)+50*tot+20) ≤ 3000*(pc+1)*(R*(L^4*E)) := by
  set Z := R*(L^4*E) with hZ
  have hcps' : cps ≤ E*(pc*L^2) := by rw [hcps]; exact Nat.mul_le_mul_left _ hT
  have hL2 : L ≤ L^2 := Nat.le_self_pow (by norm_num) L
  have hL3 : L^2 ≤ L^3 := Nat.pow_le_pow_right hL1 (by norm_num)
  have hL4 : L^3 ≤ L^4 := Nat.pow_le_pow_right hL1 (by norm_num)
  have hRE : 1 ≤ R*E := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have z1 : L^4 ≤ Z := by
    rw [hZ]; calc L^4 = 1*(L^4*1) := by ring
      _ ≤ R*(L^4*E) := Nat.mul_le_mul hR1 (Nat.mul_le_mul_left _ hE)
  have z2 : R ≤ Z := by
    rw [hZ]; calc R = R*(1*1) := by ring
      _ ≤ R*(L^4*E) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.one_le_pow _ _ hL1) hE)
  have z3 : E*L^2 ≤ Z := by
    rw [hZ]; calc E*L^2 = 1*(L^2*E) := by ring
      _ ≤ R*(L^4*E) := Nat.mul_le_mul hR1 (Nat.mul_le_mul_right _ (hL3.trans hL4))
  have z4 : R*(E*L^3) ≤ Z := by
    rw [hZ]; calc R*(E*L^3) = R*(L^3*E) := by ring
      _ ≤ R*(L^4*E) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hL4)
  have z5 : R*L ≤ Z := by
    rw [hZ]; calc R*L = R*(L*1) := by ring
      _ ≤ R*(L^4*E) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (hL2.trans (hL3.trans hL4)) hE)
  have z6 : E ≤ E*L^2 := Nat.le_mul_of_pos_right _ (by positivity)
  have z7 : E*L ≤ E*L^2 := Nat.mul_le_mul_left _ hL2
  have z8 : L^2 ≤ Z := (hL3.trans hL4).trans z1
  have hZ1 : 1 ≤ Z := le_trans (Nat.one_le_pow _ _ hL1) z1
  -- the pieces
  have p1 : tot ≤ 8*(pc*Z) := by
    calc tot ≤ 4*H*(slabs*(cps*cut)) := htot
      _ ≤ 4*L*(R*((E*(pc*L^2))*(2*L))) := by gcongr
      _ = 8*(pc*Z) := by rw [hZ]; ring
  have p2 : 4*H*(slabs*(100*cps+60)+100) ≤ 400*(pc*(R*(E*L^3)))+240*(R*L)+400*L := by
    calc 4*H*(slabs*(100*cps+60)+100) ≤ 4*L*(R*(100*(E*(pc*L^2))+60)+100) := by gcongr
      _ = 400*(pc*(R*(E*L^3)))+240*(R*L)+400*L := by ring
  have p3 : E*(100*(2*M)+30*T+400) ≤ 200*(E*L)+30*(pc*(E*L^2))+400*E := by
    calc E*(100*(2*M)+30*T+400) ≤ E*(200*L+30*(pc*L^2)+400) := Nat.mul_le_mul_left _ (by omega)
      _ = 200*(E*L)+30*(pc*(E*L^2))+400*E := by ring
  have p4 : cut*(20*(2*M)+100) ≤ 280*L^2 := by
    calc cut*(20*(2*M)+100) ≤ (2*L)*(40*L+100*L) := Nat.mul_le_mul hcut (by omega)
      _ = 280*L^2 := by ring
  have q1 : pc*(R*(E*L^3)) ≤ pc*Z := Nat.mul_le_mul_left _ z4
  have q2 : pc*(E*L^2) ≤ pc*Z := Nat.mul_le_mul_left _ z3
  have q3 : L ≤ Z := (hL2.trans (hL3.trans hL4)).trans z1
  have e : 3000*(pc+1)*Z = 3000*(pc*Z)+3000*Z := by ring
  omega

/-- (part) The entry time is inside the polylog envelope. -/
theorem l2wc_clock (pairC : ℕ) : ∃ C : ℕ, ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p)
    (plan : Plan x hp), PlanGood x hp plan pairC → 1 ≤ x.s → x.s ≤ x.n → ∀ tot : ℕ,
    tot ≤ 4*(mid x hp/2+1)*(l2wSlabs x*(l2Copies x hp plan*selectorLowFullFoldCutoff (mid x hp))) →
    l2wcEntryTime x.n (2*mid x hp) (mid x hp) (selectorLowFullFoldCutoff (mid x hp))
      (plan.shiftsL.length*plan.shiftsR.length) (mid x hp/2+1) (l2wSlabs x) (l2Copies x hp plan) tot ≤
      C*l2LayEnv 4 (foldedScratchOracleTask.pars x) := by
  refine ⟨3000*(pairC+1),fun x _ hp plan hG hs hsn tot htot => ?_⟩
  have hMid : h2Mid (foldedScratchOracleTask.pars x) = mid x hp := by rw [l2wc_mid_eq]; rfl
  have hN : parN (foldedScratchOracleTask.pars x) = x.n := rfl
  have hS : parS (foldedScratchOracleTask.pars x) = x.s := rfl
  unfold l2LayEnv l2Req l2Lg
  rw [hMid,hN,hS]
  set M := mid x hp with hM
  set L := Nat.log 2 x.n+M+1 with hL
  set E := lowChannelCount M with hE
  set slabs := l2wSlabs x with hslabs
  have hsl1 : 1 ≤ slabs := by
    change 1 ≤ (x.n+x.s-1)/x.s
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hn1 : 1 ≤ x.n := by omega
  have hnR : x.n ≤ slabs*(x.n*x.n) := by
    calc x.n = 1*(x.n*1) := by ring
      _ ≤ slabs*(x.n*x.n) := Nat.mul_le_mul hsl1 (Nat.mul_le_mul_left _ hn1)
  have hslR : slabs ≤ slabs*(x.n*x.n) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hn1 hn1)
  have hT : plan.shiftsL.length*plan.shiftsR.length ≤ pairC*L^2 := by
    refine hG.2.2.1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
  have hpre : l2wcPre (2*M) (selectorLowFullFoldCutoff M) = E := rfl
  have hcps : l2Copies x hp plan = E*(plan.shiftsL.length*plan.shiftsR.length) := by
    rw [l2wc_copies_eq,hpre]
  have hcut : selectorLowFullFoldCutoff M ≤ 2*L := by
    have := selectorLowFullFoldCutoff_le M; omega
  unfold l2wcEntryTime l2wcTablesTime l2wcClassesTime
  rw [hpre]
  have := l2wc_poly L E (slabs*(x.n*x.n)+1) slabs x.n M (M/2+1) (selectorLowFullFoldCutoff M)
    (plan.shiftsL.length*plan.shiftsR.length) (l2Copies x hp plan) tot pairC (by omega)
    (lowChannelCount_pos M) (by omega) (by omega) (by omega) hcut (by omega) (by omega) hT hcps htot
  calc _ ≤ _ := this
    _ = _ := by rw [show (x.n+x.s-1)/x.s = slabs from rfl]

/-- (part) The cells are polynomial. -/
theorem l2wc_cells (pairC : ℕ) : ∃ s k : ℕ, ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p)
    (plan : Plan x hp), PlanGood x hp plan pairC → 1 ≤ x.s → ∀ tot : ℕ,
    tot ≤ 4*(mid x hp/2+1)*(l2wSlabs x*(l2Copies x hp plan*selectorLowFullFoldCutoff (mid x hp))) →
    2*mid x hp+2*l2Copies x hp plan+2*(4*(mid x hp/2+1))+3*tot+7 ≤
      polyBound s k (foldedScratchOracleTask.pars x) := by
  refine ⟨20+pairC,8,fun x _ hp plan hG hs tot htot => ?_⟩
  set P := (x.n+1)*((x.U+1)*((x.s+1)*((x.p+1)*1))) with hP
  have hpb : polyBound (20+pairC) 8 (foldedScratchOracleTask.pars x) = 2^(20+pairC)*P^8 := by
    unfold polyBound; rfl
  rw [hpb]
  set M := mid x hp with hM
  have h4 := l2wc_pow_mid_le x hp
  rw [← hM] at h4
  have hP1 : 0 < P := by rw [hP]; positivity
  have hNS : (x.n+1)*(x.s+1) ≤ P := by
    rw [hP,mul_one]
    apply Nat.mul_le_mul_left
    calc x.s+1 ≤ (x.s+1)*(x.p+1) := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ (x.U+1)*((x.s+1)*(x.p+1)) := Nat.le_mul_of_pos_left _ (by omega)
  have hR : (x.s+1)*(x.p+1) ≤ P := by
    rw [hP,mul_one]
    calc (x.s+1)*(x.p+1) ≤ (x.U+1)*((x.s+1)*(x.p+1)) := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ (x.n+1)*((x.U+1)*((x.s+1)*(x.p+1))) := Nat.le_mul_of_pos_left _ (by omega)
  have hPn : x.n+1 ≤ P := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hNS
  have hPs : x.n+x.s ≤ P := by
    have : (x.n+1)*(x.s+1) = x.n*x.s+x.n+x.s+1 := by ring
    omega
  have hPsp : 4*(x.s*x.p)+1 ≤ 4*P := by
    have : (x.s+1)*(x.p+1) = x.s*x.p+x.s+x.p+1 := by ring
    omega
  have h4P : 4^M ≤ 4*P := h4.trans hPsp
  have hMP : M ≤ 4*P := (Nat.lt_pow_self (by norm_num : 1 < 4)).le.trans h4P
  clear_value P
  have hT : plan.shiftsL.length*plan.shiftsR.length ≤ pairC*P^2 := by
    refine hG.2.2.1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ 2))
    have := Nat.log_le_self 2 x.n; omega
  have hCh : lowChannelCount M ≤ 4*P := (l2wc_channelCount_le M).trans h4P
  have hcps : l2Copies x hp plan ≤ 4*pairC*P^3 := by
    rw [l2wc_copies_eq]
    calc l2wcPre (2*M) (selectorLowFullFoldCutoff M)*(plan.shiftsL.length*plan.shiftsR.length)
        ≤ (4*P)*(pairC*P^2) := Nat.mul_le_mul hCh hT
      _ = 4*pairC*P^3 := by ring
  have hCu : selectorLowFullFoldCutoff M ≤ 9*P := by have := l2wc_cutoff_le M; omega
  have hsl : l2wSlabs x ≤ P := by
    change (x.n+x.s-1)/x.s ≤ P
    exact (Nat.div_le_self _ _).trans (by omega)
  have hH : M/2+1 ≤ 5*P := by omega
  have htot' : tot ≤ 720*(pairC*P^6) := by
    calc tot ≤ 4*(M/2+1)*(l2wSlabs x*(l2Copies x hp plan*selectorLowFullFoldCutoff M)) := htot
      _ ≤ 4*(5*P)*(P*((4*pairC*P^3)*(9*P))) := by gcongr
      _ = 720*(pairC*P^6) := by ring
  have hQ1 : 1 ≤ P^6 := Nat.one_le_pow _ _ hP1
  have hPQ : P ≤ P^6 := Nat.le_self_pow (by norm_num) P
  have hP3 : pairC*P^3 ≤ pairC*P^6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hP1 (by norm_num))
  have hc' : l2Copies x hp plan ≤ 4*(pairC*P^3) := by rw [← mul_assoc]; exact hcps
  have hpc : pairC+1 ≤ 2^pairC := Nat.lt_two_pow_self
  have hbig : (2^20*(pairC+1))*P^6 ≤ 2^(20+pairC)*P^8 :=
    Nat.mul_le_mul (by rw [pow_add]; exact Nat.mul_le_mul_left _ hpc)
      (Nat.pow_le_pow_right hP1 (by norm_num))
  have e : (2^20*(pairC+1))*P^6 = 1048576*(pairC*P^6)+1048576*P^6 := by ring
  omega

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_ICols` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, index stage: the cols part `frontierL2WI_cols`

`frontierL2WI_cols_done : type_of% @frontierL2WI_cols`.

The entry body `l2wcEntry` (frame `[0, r, fr]`) reads `lay = mem(r+3)`, the pass context
`stop = mem(lay+10)` (`n`, `s`), the B1 header `hdr = mem(lay+1)` (`copies`, `cut`, `sites = 2M`,
`T`) and `lengths = mem(lay+9)`; computes `M = ⌈2M/2⌉`, `H = ⌈(M+1)/2⌉ = M/2+1`,
`slabs = ⌈n/s⌉` (`l2wcCeilBody`); lays out
`[fr, fr+2M)` coordinate buffer, `tab0`, `tab1` (`copies` words each), `ct` (`8H` header words),
`lp` (the class lists); fills the code tables (`l2wcTablesBody`), writes the class lists
(`l2wcClassesBody`), then the record `[rec+7, srt, xi, lay, B, pt, ct]` at `rec = lp+3·tot`.

Parts (other files): `l2wc_ceil_imeets`, `l2wc_tables_imeets` (Tables), `l2wc_classes_imeets`
(Classes; via `l2wc_copy/slab/class_imeets`, Emit), the math (`l2wc_copies_eq`, `l2wc_decomp`,
`l2wc_codeOf_eq`, `l2wc_kappa_lt`, `l2wc_list_eq`, `l2wc_list_length_le`), the clock
(`l2wc_clock`, `l2wc_cells`). Clock `≤ C·l2LayEnv 4 ≤ C·C'·(h2Env+1)` (`l2LayEnv_le 4`).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

set_option linter.unusedSimpArgs false

/-! ## Transport of the fact predicates to a higher top -/

theorem L2WSortedAt.up {x : OracleInst} {hp : 0 < x.p} {mem mem' : ℕ → ℤ} {live live' : Set ℤ}
    {srt top top' : ℕ} (h : L2WSortedAt x hp mem live srt top) (hK : ∀ z < top, mem' z = mem z)
    (hL : live ⊆ live') (ht : top ≤ top') : L2WSortedAt x hp mem' live' srt top' := by
  obtain ⟨h1,h2,h3,h4⟩ := h
  exact ⟨h1,fun j hj => by rw [hK _ (by omega)]; exact h2 j hj,by omega,fun i a b => hL (h4 i a b)⟩

theorem L2WGammaAt.up {x : OracleInst} {hp : 0 < x.p} {mem mem' : ℕ → ℤ} {live live' : Set ℤ}
    {xi top top' : ℕ} (h : L2WGammaAt x hp mem live xi top) (hK : ∀ z < top, mem' z = mem z)
    (hL : live ⊆ live') (ht : top ≤ top') : L2WGammaAt x hp mem' live' xi top' := by
  obtain ⟨h1,h2,h3⟩ := h
  refine ⟨fun i q => ?_,by omega,fun i a b => hL (h3 i a b)⟩
  have hi := i.isLt; have hq := q.isLt
  have : i.val*pcW x hp+q.val < outer x hp*pcW x hp := by
    calc i.val*pcW x hp+q.val < i.val*pcW x hp+pcW x hp := by omega
      _ = (i.val+1)*pcW x hp := by ring
      _ ≤ outer x hp*pcW x hp := Nat.mul_le_mul_right _ (by omega)
  rw [hK _ (by omega)]
  exact h1 i q

theorem l2wc_tau_lt {k : ℕ} (side opp : Bool) {start : ℕ} (hs : start < k) :
    l2wTau k side opp start < 4*k := by
  unfold l2wTau
  cases side <;> cases opp <;> simp <;> omega

theorem L2WPairTabAt.up {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {mem mem' : ℕ → ℤ} {live live' : Set ℤ} {pt top top' : ℕ}
    (h : L2WPairTabAt x hp hn source mem live pt top) (hK : ∀ z < top, mem' z = mem z)
    (hL : live ⊆ live') (ht : top ≤ top') : L2WPairTabAt x hp hn source mem' live' pt top' := by
  obtain ⟨h1,h2,h3⟩ := h
  refine ⟨fun q hq => ⟨fun i hi => ?_,fun side opp start hs => ?_⟩,by omega,fun i a b => hL (h3 i a b)⟩
  · have hi4 : i < 4 := by simpa using hi
    have hrow : (q+1)*l2wPairStride x hp ≤ x.n*x.n*l2wPairStride x hp :=
      Nat.mul_le_mul_right _ (by omega)
    have hs4 : 4 ≤ l2wPairStride x hp := by unfold l2wPairStride; omega
    rw [hK _ (by rw [Nat.add_mul] at hrow; omega)]
    exact (h1 q hq).1 i hi
  · have hrow : (q+1)*l2wPairStride x hp ≤ x.n*x.n*l2wPairStride x hp :=
      Nat.mul_le_mul_right _ (by omega)
    have htau := l2wc_tau_lt (k := outer x hp) side opp hs
    have hst : l2wPairStride x hp = 4+4*outer x hp := rfl
    rw [hK _ (by rw [Nat.add_mul] at hrow; omega)]
    exact (h1 q hq).2 side opp start hs

/-! ## Pure glue -/

theorem l2wc_tot_le (H slabs copies cut : ℕ) (code0 code1 act : ℕ → ℕ)
    (hact : ∀ c < copies, act c ≤ cut) :
    l2wcTot H slabs copies code0 code1 act ≤ 4*H*(slabs*(copies*cut)) := by
  unfold l2wcTot l2wcOff
  calc ∑ i ∈ Finset.range (4*H), (l2wcClassList H slabs copies code0 code1 act i).length
      ≤ ∑ _i ∈ Finset.range (4*H), slabs*(copies*cut) :=
        Finset.sum_le_sum fun i _ => l2wc_list_length_le _ _ _ _ _ _ hact
    _ = 4*H*(slabs*(copies*cut)) := by simp

theorem l2wc_off_succ (H slabs copies : ℕ) (code0 code1 act : ℕ → ℕ) (κ : ℕ) :
    l2wcOff H slabs copies code0 code1 act (κ+1) =
      l2wcOff H slabs copies code0 code1 act κ+(l2wcClassList H slabs copies code0 code1 act κ).length := by
  unfold l2wcOff; rw [Finset.sum_range_succ]

/-- The code tables in copy-rank form. -/
theorem l2wc_codes {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {plan : Plan x hp} {μ : ℕ → ℤ}
    {tab0 tab1 : ℕ}
    (h : ∀ j < selectorLowFullFoldCutoff (mid x hp), ∀ t < (2*mid x hp).choose j,
      ∀ u < plan.shiftsL.length*plan.shiftsR.length,
        μ (tab0+((l2wcPre (2*mid x hp) j+t)*(plan.shiftsL.length*plan.shiftsR.length)+u)) =
          (l2wcCode (mid x hp/2+1) false (l2wcLow (2*mid x hp) (mid x hp) j t)
            (j-l2wcLow (2*mid x hp) (mid x hp) j t) : ℤ) ∧
        μ (tab1+((l2wcPre (2*mid x hp) j+t)*(plan.shiftsL.length*plan.shiftsR.length)+u)) =
          (l2wcCode (mid x hp/2+1) true (l2wcLow (2*mid x hp) (mid x hp) j t)
            (j-l2wcLow (2*mid x hp) (mid x hp) j t) : ℤ)) :
    (∀ c < l2Copies x hp plan, μ (tab0+c) = (l2wcCodeOf x hp plan false c : ℤ)) ∧
    (∀ c < l2Copies x hp plan, μ (tab1+c) = (l2wcCodeOf x hp plan true c : ℤ)) := by
  constructor <;>
  · intro c hc
    rw [l2wc_copies_eq] at hc
    obtain ⟨j,hj,t,ht,u,hu,rfl⟩ := l2wc_decomp hc
    rw [l2wc_codeOf_eq _ hj ht hu]
    first | exact (h j hj t ht u hu).1 | exact (h j hj t ht u hu).2

/-- The class lists from the class writer's facts. -/
theorem l2wc_colsAt {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {plan : Plan x hp}
    {μ μ' : ℕ → ℤ} {r r' : Set ℤ} {ct lp top : ℕ}
    (hcls : ∀ κ < 4*(mid x hp/2+1),
      Seg μ (ct+2*κ) [((lp+3*l2wcOff (mid x hp/2+1) (l2wSlabs x) (l2Copies x hp plan)
          (l2wcCodeOf x hp plan false) (l2wcCodeOf x hp plan true) (l2Active x hp plan) κ : ℕ) : ℤ),
        ((l2wcClassList (mid x hp/2+1) (l2wSlabs x) (l2Copies x hp plan) (l2wcCodeOf x hp plan false)
          (l2wcCodeOf x hp plan true) (l2Active x hp plan) κ).length : ℤ)] ∧
      L2WCWrote μ lp (l2wcOff (mid x hp/2+1) (l2wSlabs x) (l2Copies x hp plan)
          (l2wcCodeOf x hp plan false) (l2wcCodeOf x hp plan true) (l2Active x hp plan) κ)
        (l2wcClassList (mid x hp/2+1) (l2wSlabs x) (l2Copies x hp plan) (l2wcCodeOf x hp plan false)
          (l2wcCodeOf x hp plan true) (l2Active x hp plan) κ) ∧
      l2wcOff (mid x hp/2+1) (l2wSlabs x) (l2Copies x hp plan) (l2wcCodeOf x hp plan false)
          (l2wcCodeOf x hp plan true) (l2Active x hp plan) κ+
        (l2wcClassList (mid x hp/2+1) (l2wSlabs x) (l2Copies x hp plan) (l2wcCodeOf x hp plan false)
          (l2wcCodeOf x hp plan true) (l2Active x hp plan) κ).length ≤
        l2wcTot (mid x hp/2+1) (l2wSlabs x) (l2Copies x hp plan) (l2wcCodeOf x hp plan false)
          (l2wcCodeOf x hp plan true) (l2Active x hp plan))
    (hct : ct+2*(4*(mid x hp/2+1)) ≤ lp)
    (htop : lp+3*l2wcTot (mid x hp/2+1) (l2wSlabs x) (l2Copies x hp plan) (l2wcCodeOf x hp plan false)
      (l2wcCodeOf x hp plan true) (l2Active x hp plan) ≤ top)
    (hK : ∀ z < top, μ' z = μ z) (hr : r ⊆ r')
    (hd1 : oracleLightDenseSpan r ct (2*(4*(mid x hp/2+1))))
    (hd2 : oracleLightDenseSpan r lp (3*l2wcTot (mid x hp/2+1) (l2wSlabs x) (l2Copies x hp plan)
      (l2wcCodeOf x hp plan false) (l2wcCodeOf x hp plan true) (l2Active x hp plan))) :
    L2WColsAt x hp plan μ' r' ct top := by
  refine ⟨by omega,fun i a b => hr (hd1 i a b),fun side opp rem hrem => ?_⟩
  obtain ⟨hk4,hk2⟩ := l2wc_kappa_lt (x := x) (hp := hp) side opp hrem
  set κ := l2wKappa x hp side opp rem with hκ
  obtain ⟨hseg,hw,hle⟩ := hcls κ hk4
  have hL : l2wcClassList (mid x hp/2+1) (l2wSlabs x) (l2Copies x hp plan) (l2wcCodeOf x hp plan false)
      (l2wcCodeOf x hp plan true) (l2Active x hp plan) κ = l2wColsOf x hp plan side opp rem := by
    unfold l2wcClassList l2wcCodeAt
    rw [← l2wc_list_eq side opp hrem]
    cases side
    · rw [ite_cond_eq_true _ _ (eq_true (hk2.2 rfl))]
    · rw [ite_cond_eq_false _ _ (eq_false (fun h => by simpa using hk2.1 h))]
  rw [hL] at hseg hw hle
  set off := l2wcOff (mid x hp/2+1) (l2wSlabs x) (l2Copies x hp plan) (l2wcCodeOf x hp plan false)
      (l2wcCodeOf x hp plan true) (l2Active x hp plan) κ
  set tot := l2wcTot (mid x hp/2+1) (l2wSlabs x) (l2Copies x hp plan) (l2wcCodeOf x hp plan false)
      (l2wcCodeOf x hp plan true) (l2Active x hp plan)
  refine ⟨lp+3*off,fun i hi => ?_,fun b => fun i hi => ?_,by omega,fun i a b => ?_⟩
  · have hi2 : i < 2 := by simpa using hi
    rw [hK _ (by omega)]; exact hseg i hi
  · have hi3 : i < 3 := by simpa using hi
    have hb := b.isLt
    rw [hK _ (by omega),show lp+3*off+3*b.val+i = lp+3*(off+b.val)+i by ring]
    exact hw b.val hb i hi
  · refine hr ?_
    have := hd2 (3*(off : ℤ)+i) (by omega) (by push_cast at b ⊢; omega)
    push_cast at this ⊢
    rwa [show (lp : ℤ)+(3*(off : ℤ)+i) = (lp : ℤ)+3*(off : ℤ)+i by ring] at this

/-! ## Frame helpers -/

theorem l2wc_load {lim : Limits} {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {i off a : ℕ} {z : ℤ}
    (hi : frame l i = (a : ℤ)) (hoff : (off : ℤ) ≤ lim.word) (hsp : a+off < lim.space)
    (hw : (lim.space : ℤ) ≤ lim.word) (hz : μ (a+off) = z) (hl : ((a+off : ℕ) : ℤ) ∈ r) :
    (M (v i +' k off)).Gives lim ⟨frame l, μ⟩ z ∧
      OracleNativeExpressionReads ⟨frame l, μ⟩ r (M (v i +' k off)) := by
  have hv : (v i +' k off).val ⟨frame l, μ⟩ = ((a+off : ℕ) : ℤ) := by
    simp only [Expr.val,Op.eval]; rw [hi]; push_cast; rfl
  have hspZ : ((a+off : ℕ) : ℤ) < lim.space := by exact_mod_cast hsp
  refine ⟨⟨⟨⟨trivial,hoff,?_⟩,?_⟩,?_⟩,⟨⟨trivial,trivial⟩,?_⟩⟩
  · change |(v i +' k off).val ⟨frame l, μ⟩| ≤ lim.word
    rw [hv,abs_le]; constructor <;> omega
  · rw [hv]; exact ⟨by positivity,hspZ⟩
  · change μ ((v i +' k off).val ⟨frame l, μ⟩).toNat = z
    rw [hv,Int.toNat_natCast,hz]
  · rw [hv]; exact hl

theorem l2wc_var_gives {lim : Limits} {l : List ℤ} {μ : ℕ → ℤ} {i : ℕ} {z : ℤ}
    (hi : frame l i = z) : (v i).Gives lim ⟨frame l, μ⟩ z :=
  ⟨trivial,hi⟩

theorem l2wc_add_gives {lim : Limits} {l : List ℤ} {μ : ℕ → ℤ} {i j a b : ℕ}
    (hi : frame l i = (a : ℤ)) (hj : frame l j = (b : ℤ)) (hw : ((a+b : ℕ) : ℤ) ≤ lim.word) :
    (v i +' v j).Gives lim ⟨frame l, μ⟩ ((a+b : ℕ) : ℤ) := by
  have hv : (v i +' v j).val ⟨frame l, μ⟩ = ((a+b : ℕ) : ℤ) := by
    simp only [Expr.val,Op.eval]; rw [hi,hj]; push_cast; rfl
  refine ⟨⟨trivial,trivial,?_⟩,hv⟩
  change |(v i +' v j).val ⟨frame l, μ⟩| ≤ lim.word
  rw [hv,abs_le]; constructor <;> omega

theorem l2wc_addk_gives {lim : Limits} {l : List ℤ} {μ : ℕ → ℤ} {i a c : ℕ}
    (hi : frame l i = (a : ℤ)) (hc : (c : ℤ) ≤ lim.word) (hw : ((a+c : ℕ) : ℤ) ≤ lim.word) :
    (v i +' k c).Gives lim ⟨frame l, μ⟩ ((a+c : ℕ) : ℤ) := by
  have hv : (v i +' k c).val ⟨frame l, μ⟩ = ((a+c : ℕ) : ℤ) := by
    simp only [Expr.val,Op.eval]; rw [hi]; push_cast; rfl
  refine ⟨⟨trivial,hc,?_⟩,hv⟩
  change |(v i +' k c).val ⟨frame l, μ⟩| ≤ lim.word
  rw [hv,abs_le]; constructor <;> omega

theorem l2wc_addmul_gives {lim : Limits} {l : List ℤ} {μ : ℕ → ℤ} {i j a b c : ℕ}
    (hi : frame l i = (a : ℤ)) (hj : frame l j = (b : ℤ)) (hc : (c : ℤ) ≤ lim.word)
    (hw : ((a+c*b : ℕ) : ℤ) ≤ lim.word) :
    (v i +' k c *' v j).Gives lim ⟨frame l, μ⟩ ((a+c*b : ℕ) : ℤ) := by
  have hcb : ((c*b : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (show c*b ≤ a+c*b by omega)) hw
  have hv1 : (k c *' v j).val ⟨frame l, μ⟩ = ((c*b : ℕ) : ℤ) := by
    simp only [Expr.val,Op.eval]; rw [hj]; push_cast; rfl
  have hv : (v i +' k c *' v j).val ⟨frame l, μ⟩ = ((a+c*b : ℕ) : ℤ) := by
    simp only [Expr.val,Op.eval]; rw [hi,hj]; push_cast; rfl
  refine ⟨⟨trivial,⟨hc,trivial,?_⟩,?_⟩,hv⟩
  · change |(k c *' v j).val ⟨frame l, μ⟩| ≤ lim.word
    rw [hv1,abs_le]; constructor <;> omega
  · change |(v i +' k c *' v j).val ⟨frame l, μ⟩| ≤ lim.word
    rw [hv,abs_le]; constructor <;> omega

/-! ## The stage -/

macro "l2wc_cost" : tactic => `(tactic| (simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,
  List.sum_nil,l2wcTablesArgs,l2wcClassesArgs]; omega))

/-- The need: no word constraint (the stage relies on `space ≤ word` and the input facts),
`polyBound s k` cells, depth `8`. -/
def l2wcNeed (s kk : ℕ) (pars : List ℕ) : Need where
  word := 0
  cells := polyBound s kk pars
  depth := 8

theorem l2wcNeed_poly (s kk : ℕ) : PolyNeedN (l2wcNeed s kk) := by
  refine ⟨s+3,kk,fun pars => ⟨Nat.zero_le _,polyBound_mono (by omega) le_rfl pars,?_⟩⟩
  have hb := one_le_polyBound s kk pars
  have e : polyBound (s+3) kk pars = 8*polyBound s kk pars := by
    rw [show s+3 = s+1+1+1 by rfl,h2Q_polyBound_succ,h2Q_polyBound_succ,h2Q_polyBound_succ]
    ring
  show 8 ≤ _
  omega

set_option maxHeartbeats 16000000 in
theorem l2wc_stage (ps : PlanStage) : Nonempty (L2Stage (L2WIPairs ps) (L2WICols ps)) := by
  obtain ⟨C,hC⟩ := l2wc_clock ps.pairC
  obtain ⟨sc,kc,hcells⟩ := l2wc_cells ps.pairC
  obtain ⟨Cenv,Nenv,hEnv⟩ := l2LayEnv_le 4
  refine ⟨{
    lib := l2wcLib
    entry := 0
    K := C*(Cenv+1)
    N := Nenv
    g := fun pars => C*l2LayEnv 4 pars
    need := l2wcNeed sc kc
    need_poly := l2wcNeed_poly sc kc
    spec := ?_ }⟩
  intro base P hInst lim d x _ hp hn source plan gh mem live r fr hPre hOk
  obtain ⟨hE,hCeil,hTab,hChan,hVis,hCls,hCl,hSl,hCp,hFill,hSuf,hPiv,hStep⟩ := l2wcLib_get hInst
  obtain ⟨hLaid,hlr,srt,xi,pt,hseg,hspan,hrf,hs1,hs2,hs3,hsort,hgam,hpt⟩ := hPre
  have hLaid' := hLaid
  obtain ⟨⟨hIn,-,hGood,-⟩,hCtx,hCtxL,hStopLay,hLayL,hdr,ragged,lengths,h1,h2,h9,h10,-,-,-,-,-,hL⟩ :=
    hLaid'
  dsimp only [L2BLayout] at hL
  obtain ⟨-,a2,-,-,-,a6,a7,-,a9,a10,a11,a12,-,-⟩ := hL
  have hs : 1 ≤ x.s := hIn.pre.2.1
  have hsn : x.s ≤ x.n := hIn.pre.2.2.1
  have hw : (lim.space : ℤ) ≤ lim.word := hOk.space
  have hcellsOk := hOk.cells
  have hdepth := hOk.depth
  simp only [l2wcNeed] at hcellsOk hdepth
  have hnW : (2*x.n : ℤ) ≤ lim.word := by
    have h1' : (2*x.n : ℤ) ≤ (2*x.n : ℤ)^132 :=
      le_self_pow₀ (by have : (1 : ℤ) ≤ x.n := (by exact_mod_cast hn); omega) (by norm_num)
    exact h1'.trans hIn.word
  have h100 : (100 : ℤ) ≤ lim.word := by
    have h1' : (2 : ℤ)^132 ≤ (2*x.n : ℤ)^132 :=
      pow_le_pow_left₀ (by norm_num) (by have : (1 : ℤ) ≤ x.n := (by exact_mod_cast hn); omega) 132
    have h2' : (100 : ℤ) ≤ (2 : ℤ)^132 := by norm_num
    exact h2'.trans (h1'.trans hIn.word)
  have hspW : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => by
    have : (z : ℤ) ≤ lim.space := by exact_mod_cast hz
    omega
  -- names
  set Mx := mid x hp with hMx
  set cut := selectorLowFullFoldCutoff Mx with hcut
  set T := plan.shiftsL.length*plan.shiftsR.length with hT
  set cps := l2Copies x hp plan with hcps
  set H := Mx/2+1 with hH
  set slabs := l2wSlabs x with hslabs
  have hS : Fintype.card (LowRunSite Mx) = 2*Mx := l2wc_sites Mx
  have hcpsEq : cps = l2wcPre (2*Mx) cut*T := l2wc_copies_eq
  -- the header and the context
  have hh1 : mem (hdr+1) = (cps : ℤ) := by
    simpa [oracleLightLowWorkspaceHeader] using a6 1 (by simp [oracleLightLowWorkspaceHeader])
  have hh2 : mem (hdr+2) = (cut : ℤ) := by
    simpa [oracleLightLowWorkspaceHeader] using a6 2 (by simp [oracleLightLowWorkspaceHeader])
  have hh3 : mem (hdr+3) = ((2*Mx : ℕ) : ℤ) := by
    rw [← hS]
    simpa [oracleLightLowWorkspaceHeader] using a6 3 (by simp [oracleLightLowWorkspaceHeader])
  have hh4 : mem (hdr+4) = (T : ℤ) := by
    simpa [oracleLightLowWorkspaceHeader] using a6 4 (by simp [oracleLightLowWorkspaceHeader])
  have hhL (i : ℕ) (hi : i < 7) : ((hdr+i : ℕ) : ℤ) ∈ live := by
    have := a7 i (by omega) (by exact_mod_cast hi); push_cast; exact this
  have hc0 : mem (gh.stop+0) = (x.n : ℤ) := by
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using
      hCtx 0 (by simp [passContext,slabArgVals,foldedScratchOracleTask])
  have hc5 : mem (gh.stop+5) = (x.s : ℤ) := by
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using
      hCtx 5 (by simp [passContext,slabArgVals,foldedScratchOracleTask])
  have hcL (i : ℕ) (hi : i < 14) : ((gh.stop+i : ℕ) : ℤ) ∈ live := by
    have := hCtxL i (by omega) (by exact_mod_cast hi); push_cast; exact this
  have hlayL (i : ℕ) (hi : i < 11) : ((gh.lay+i : ℕ) : ℤ) ∈ live := by
    have := hLayL i (by omega) (by exact_mod_cast hi); push_cast; exact this
  have hrL (i : ℕ) (hi : i < 6) : ((r+i : ℕ) : ℤ) ∈ live := by
    have := hspan i (by omega) (by exact_mod_cast hi); push_cast; exact this
  have hr1 : mem (r+1) = (srt : ℤ) := by simpa using hseg 1 (by simp)
  have hr2 : mem (r+2) = (xi : ℤ) := by simpa using hseg 2 (by simp)
  have hr3 : mem (r+3) = (gh.lay : ℤ) := by simpa using hseg 3 (by simp)
  have hr4 : mem (r+4) = (pcB x hp : ℤ) := by simpa using hseg 4 (by simp)
  have hr5 : mem (r+5) = (pt : ℤ) := by simpa using hseg 5 (by simp)
  -- sizes
  have hlen1 : 1 ≤ x.len := by
    have h1' : 1 ≤ (x.n+x.s-1)/x.s := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have h2' : 1 ≤ x.n*x.n := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    change 1 ≤ (x.n+x.s-1)/x.s*(x.n*x.n)
    exact Nat.mul_pos h1' h2'
  have hjobs : cps ≤ l2Jobs x hp plan := by
    change cps ≤ slabWidth x hp*cps
    have : 1 ≤ slabWidth x hp := by
      change 1 ≤ x.len*runs x hp
      exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by simp [runs]))
    exact Nat.le_mul_of_pos_left cps this
  have hactLe : ∀ c, l2Active x hp plan c ≤ cut := fun c => Nat.sub_le _ _
  set code0 := l2wcCodeOf x hp plan false with hcode0
  set code1 := l2wcCodeOf x hp plan true with hcode1
  set act := l2Active x hp plan with hact
  set tot := l2wcTot H slabs cps code0 code1 act with htot
  have htotLe : tot ≤ 4*H*(slabs*(cps*cut)) := l2wc_tot_le H slabs cps cut code0 code1 act
    (fun c _ => hactLe c)
  have hcellB := hcells x hp plan hGood hs tot htotLe
  have hslabsN : slabs ≤ x.n := by
    change (x.n+x.s-1)/x.s ≤ x.n
    have : x.n+x.s ≤ x.s*x.n+1 := by
      obtain ⟨a, ha⟩ : ∃ a, x.n = a+1 := ⟨x.n-1, by omega⟩
      obtain ⟨b, hb⟩ : ∃ b, x.s = b+1 := ⟨x.s-1, by omega⟩
      rw [ha, hb, Nat.mul_succ]
      have := Nat.le_mul_of_pos_left a (by omega : 0 < b+1)
      omega
    exact Nat.div_le_of_le_mul (by omega)
  -- the layout
  set tab0 := fr+2*Mx with htab0
  set tab1 := tab0+cps with htab1
  set ct := tab1+cps with hct
  set lp := ct+8*H with hlp
  set rec := lp+3*tot with hrec
  have hRecSp : rec+7 ≤ lim.space := by omega
  have hd1 : d < lim.depth := by omega
  -- the run
  have hRun : IEnds lim P d (l2wcEntry (base+1) (base+2) (base+5)) ⟨frame [0,(r : ℤ),(fr : ℤ)],mem⟩ live
      (l2wcEntryTime x.n (2*Mx) Mx cut T H slabs cps tot) (fun σ' r' =>
        σ'.loc 0 = (rec : ℤ) ∧ (∀ z < fr, σ'.mem z = mem z) ∧ live ⊆ r' ∧
        Seg σ'.mem rec [((rec+7 : ℕ) : ℤ),(srt : ℤ),(xi : ℤ),(gh.lay : ℤ),(pcB x hp : ℤ),(pt : ℤ),
          (ct : ℤ)] ∧
        oracleLightDenseSpan r' rec 7 ∧ L2WColsAt x hp plan σ'.mem r' ct rec) := by
    unfold l2wcEntry l2wcEntryTime
    -- reads
    obtain ⟨g,rd⟩ := l2wc_load (l := [0,(r : ℤ),(fr : ℤ)]) (μ := mem) (r := live) (i := 1) (off := 3)
      (a := r) (by simp [frame]) (by push_cast; omega) (by omega) hw hr3 (hrL 3 (by omega))
    refine IEnds.setToThen _ g rd (by simp only [Expr.cost]; omega) ?_
    simp only [setLocal]
    obtain ⟨g,rd⟩ := l2wc_load (l := [0,(r : ℤ),(fr : ℤ),(gh.lay : ℤ)]) (μ := mem) (r := live) (i := 3)
      (off := 10) (a := gh.lay) (by simp [frame]) (by push_cast; omega) (by omega) hw h10
      (hlayL 10 (by omega))
    refine IEnds.setToThen _ g rd (by simp only [Expr.cost]; omega) ?_
    simp only [setLocal]
    obtain ⟨g,rd⟩ := l2wc_load (l := [0,(r : ℤ),(fr : ℤ),(gh.lay : ℤ),(gh.stop : ℤ)]) (μ := mem)
      (r := live) (i := 3) (off := 1) (a := gh.lay) (by simp [frame]) (by push_cast; omega) (by omega)
      hw h1 (hlayL 1 (by omega))
    refine IEnds.setToThen _ g rd (by simp only [Expr.cost]; omega) ?_
    simp only [setLocal]
    obtain ⟨g,rd⟩ := l2wc_load (l := [0,(r : ℤ),(fr : ℤ),(gh.lay : ℤ),(gh.stop : ℤ),(hdr : ℤ)]) (μ := mem)
      (r := live) (i := 3) (off := 9) (a := gh.lay) (by simp [frame]) (by push_cast; omega) (by omega)
      hw h9 (hlayL 9 (by omega))
    refine IEnds.setToThen _ g rd (by simp only [Expr.cost]; omega) ?_
    simp only [setLocal]
    obtain ⟨g,rd⟩ := l2wc_load (l := [0,(r : ℤ),(fr : ℤ),(gh.lay : ℤ),(gh.stop : ℤ),(hdr : ℤ),
      (lengths : ℤ)]) (μ := mem) (r := live) (i := 5) (off := 1) (a := hdr) (by simp [frame])
      (by push_cast; omega) (by omega) hw hh1 (hhL 1 (by omega))
    refine IEnds.setToThen _ g rd (by simp only [Expr.cost]; omega) ?_
    simp only [setLocal]
    obtain ⟨g,rd⟩ := l2wc_load (l := [0,(r : ℤ),(fr : ℤ),(gh.lay : ℤ),(gh.stop : ℤ),(hdr : ℤ),
      (lengths : ℤ),(cps : ℤ)]) (μ := mem) (r := live) (i := 5) (off := 2) (a := hdr) (by simp [frame])
      (by push_cast; omega) (by omega) hw hh2 (hhL 2 (by omega))
    refine IEnds.setToThen _ g rd (by simp only [Expr.cost]; omega) ?_
    simp only [setLocal]
    obtain ⟨g,rd⟩ := l2wc_load (l := [0,(r : ℤ),(fr : ℤ),(gh.lay : ℤ),(gh.stop : ℤ),(hdr : ℤ),
      (lengths : ℤ),(cps : ℤ),(cut : ℤ)]) (μ := mem) (r := live) (i := 5) (off := 3) (a := hdr)
      (by simp [frame]) (by push_cast; omega) (by omega) hw hh3 (hhL 3 (by omega))
    refine IEnds.setToThen _ g rd (by simp only [Expr.cost]; omega) ?_
    simp only [setLocal]
    obtain ⟨g,rd⟩ := l2wc_load (l := [0,(r : ℤ),(fr : ℤ),(gh.lay : ℤ),(gh.stop : ℤ),(hdr : ℤ),
      (lengths : ℤ),(cps : ℤ),(cut : ℤ),((2*Mx : ℕ) : ℤ)]) (μ := mem) (r := live) (i := 5) (off := 4)
      (a := hdr) (by simp [frame]) (by push_cast; omega) (by omega) hw hh4 (hhL 4 (by omega))
    refine IEnds.setToThen _ g rd (by simp only [Expr.cost]; omega) ?_
    simp only [setLocal]
    -- the divisions
    refine IEnds.callToThen (l2wc_ceil_imeets (d := d+1) (a := 2*Mx) (b := 2) (μ := mem) (r := live)
      hCeil (by norm_num) (hspW _ (by omega))) ⟨?_,?_⟩ ?_ hd1 (by simp [Expr.cost]; omega) ?_
    · intro e he; simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
      rcases he with rfl|rfl <;> simp [Expr.Safe] <;> omega
    · simp [Expr.val,frame]
    · intro e he; simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
      rcases he with rfl|rfl <;> simp [OracleNativeExpressionReads]
    rintro _ μ' r' ⟨rfl,hμ,hr'⟩
    subst μ' r'
    rw [show (2*Mx+2-1)/2 = Mx by omega]
    simp only [setLocal]
    refine IEnds.callToThen (l2wc_ceil_imeets (d := d+1) (a := Mx+1) (b := 2) (μ := mem) (r := live)
      hCeil (by norm_num) (hspW _ (by omega))) ⟨?_,?_⟩ ?_ hd1 (by simp [Expr.cost]; omega) ?_
    · intro e he; simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
      rcases he with rfl|rfl <;> simp [Expr.Safe,Expr.val,frame,abs_le] <;> omega
    · simp [Expr.val,frame,Op.eval]
    · intro e he; simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
      rcases he with rfl|rfl <;> simp [OracleNativeExpressionReads]
    rintro _ μ' r' ⟨rfl,hμ,hr'⟩
    subst μ' r'
    rw [show (Mx+1+2-1)/2 = H by omega]
    simp only [setLocal]
    obtain ⟨g0,rd0⟩ := l2wc_load (l := [0,(r : ℤ),(fr : ℤ),(gh.lay : ℤ),(gh.stop : ℤ),(hdr : ℤ),
      (lengths : ℤ),(cps : ℤ),(cut : ℤ),((2*Mx : ℕ) : ℤ),(T : ℤ),(Mx : ℤ),(H : ℤ)]) (μ := mem)
      (r := live) (i := 4) (off := 0) (a := gh.stop) (by simp [frame]) (by push_cast; omega) (by omega)
      hw hc0 (hcL 0 (by omega))
    obtain ⟨g5,rd5⟩ := l2wc_load (l := [0,(r : ℤ),(fr : ℤ),(gh.lay : ℤ),(gh.stop : ℤ),(hdr : ℤ),
      (lengths : ℤ),(cps : ℤ),(cut : ℤ),((2*Mx : ℕ) : ℤ),(T : ℤ),(Mx : ℤ),(H : ℤ)]) (μ := mem)
      (r := live) (i := 4) (off := 5) (a := gh.stop) (by simp [frame]) (by push_cast; omega) (by omega)
      hw hc5 (hcL 5 (by omega))
    refine IEnds.callToThen (l2wc_ceil_imeets (d := d+1) (a := x.n) (b := x.s) (μ := mem) (r := live)
      hCeil hs (by push_cast; omega)) ⟨?_,?_⟩ ?_ hd1 (by simp [Expr.cost]; omega) ?_
    · intro e he; simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
      rcases he with rfl|rfl
      · exact g0.1
      · exact g5.1
    · simp only [List.map_cons,List.map_nil,g0.2,g5.2]
    · intro e he; simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
      rcases he with rfl|rfl
      · exact rd0
      · exact rd5
    rintro _ μ' r' ⟨rfl,hμ,hr'⟩
    subst μ' r'
    rw [show (x.n+x.s-1)/x.s = slabs from rfl]
    simp only [setLocal]
    -- the layout
    refine IEnds.setToThen (tab0 : ℤ) (l2wc_add_gives (a := fr) (b := 2*Mx) (by simp [frame])
      (by simp [frame]) (hspW _ (by omega))) (by simp [OracleNativeExpressionReads])
      (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ?_
    simp only [setLocal]
    refine IEnds.setToThen (tab1 : ℤ) (l2wc_add_gives (a := tab0) (b := cps) (by simp [frame])
      (by simp [frame]) (hspW _ (by omega))) (by simp [OracleNativeExpressionReads])
      (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ?_
    simp only [setLocal]
    refine IEnds.setToThen (ct : ℤ) (l2wc_add_gives (a := tab1) (b := cps) (by simp [frame])
      (by simp [frame]) (hspW _ (by omega))) (by simp [OracleNativeExpressionReads])
      (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ?_
    simp only [setLocal]
    refine IEnds.setToThen (lp : ℤ) (l2wc_addmul_gives (a := ct) (b := H) (c := 8) (by simp [frame])
      (by simp [frame]) (by push_cast; omega) (hspW _ (by omega))) (by simp [OracleNativeExpressionReads])
      (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ?_
    simp only [setLocal]
    -- the tables
    refine IEnds.callToThen (l2wc_tables_imeets (d := d+1) (μ := mem) (r := live) (cut := cut)
      (S := 2*Mx) (Mm := Mx) (H := H) (cb := fr) (tab0 := tab0) (tab1 := tab1) (T := T)
      hTab hChan hVis hFill hSuf hStep hPiv (by omega) hw h100 (l2wc_cutoff_le Mx)
      (hspW _ (by have := l2wc_cutoff_le Mx; omega)) (by omega)
      (hspW _ (by omega)) (hspW _ (by omega)) (by omega) (by rw [← hcpsEq]) (by rw [← hcpsEq]; omega)) ⟨?_,?_⟩ ?_ hd1
      (by simp [Expr.cost,l2wcTablesArgs]; omega) ?_
    · intro e he; simp only [l2wcTablesArgs,List.mem_cons,List.mem_nil_iff,or_false] at he
      rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial
    · simp [Expr.val,frame,l2wcTablesArgs]
    · intro e he; simp only [l2wcTablesArgs,List.mem_cons,List.mem_nil_iff,or_false] at he
      rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial
    rintro _ μ3 r3 ⟨ht1,ht2,ht3,ht4,ht5⟩
    simp only [setLocal]
    obtain ⟨hcode0',hcode1'⟩ := l2wc_codes ht1
    have hcpsZ : ((l2wcPre (2*Mx) cut : ℕ) : ℤ)*(T : ℤ) = (cps : ℤ) := by rw [hcpsEq]; push_cast; ring
    rw [hcpsZ] at ht4 ht5
    -- the class lists
    refine IEnds.callToThen (l2wc_classes_imeets (d := d+1) (μ := μ3) (r := r3) (ct := ct) (lp := lp)
      (H := H) (slabs := slabs) (copies := cps) (tab0 := tab0) (tab1 := tab1) (lengths := lengths)
      code0 code1 act hCls hCl hSl hCp (by omega) hw h100
      (le_trans (by exact_mod_cast hslabsN) (by omega : (x.n : ℤ) ≤ lim.word)) hcode0' hcode1' ?_ ht4 ht5
      ?_ (by omega) (by omega) (by omega) (by omega) (by omega)) ⟨?_,?_⟩ ?_ hd1
      (by have : l2wcClassesTime H slabs cps (l2wcTot H slabs cps code0 code1 act) =
            l2wcClassesTime H slabs cps tot := rfl
          simp [Expr.cost,l2wcClassesArgs,l2wcTablesArgs]; omega) ?_
    · intro c hc
      rw [ht2 _ (Or.inl (by omega))]
      exact a10 c (by omega)
    · intro i h0 h1'
      have hj' : (cps : ℤ) ≤ l2Jobs x hp plan := by exact_mod_cast hjobs
      exact ht3 (a9 i h0 (by omega))
    · intro e he; simp only [l2wcClassesArgs,List.mem_cons,List.mem_nil_iff,or_false] at he
      rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial
    · simp [Expr.val,frame,l2wcClassesArgs]
    · intro e he; simp only [l2wcClassesArgs,List.mem_cons,List.mem_nil_iff,or_false] at he
      rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial
    rintro _ μ4 r4 ⟨rfl,hc1,hc2,hc3,hc4,hc5⟩
    rw [← htot] at hc1 hc2 hc5 ⊢
    simp only [setLocal]
    have hmr : ∀ z < fr, μ4 z = mem z := fun z hz => by
      rw [hc2 z (Or.inl (by omega)),ht2 z (Or.inl hz)]
    have hlive : ∀ z ∈ live, z ∈ r4 := fun z hz => hc3 (ht3 hz)
    have hrr : r+6 ≤ fr := hrf
    -- the record
    refine IEnds.setToThen (rec : ℤ) (l2wc_addmul_gives (a := lp) (b := tot) (c := 3) (by simp [frame])
      (by simp [frame]) (by push_cast; omega) (hspW _ (by omega))) (by simp [OracleNativeExpressionReads])
      (by l2wc_cost) ?_
    simp only [setLocal]
    refine IEnds.storeToThen rec ((rec+7 : ℕ) : ℤ) ⟨l2wc_var_gives (by simp [frame]),
      l2wc_addk_gives (by simp [frame]) (by omega) (hspW _ (by omega)),by omega⟩
      (by simp [OracleNativeExpressionReads]) (by simp [OracleNativeExpressionReads])
      (by l2wc_cost) ?_
    obtain ⟨g1,rd1⟩ := l2wc_load (l := [0,(r : ℤ),(fr : ℤ),(gh.lay : ℤ),(gh.stop : ℤ),(hdr : ℤ),
      (lengths : ℤ),(cps : ℤ),(cut : ℤ),((2*Mx : ℕ) : ℤ),(T : ℤ),(Mx : ℤ),(H : ℤ),(slabs : ℤ),(tab0 : ℤ),
      (tab1 : ℤ),(ct : ℤ),(lp : ℤ),(tot : ℤ),(rec : ℤ)]) (μ := Function.update μ4 rec ((rec+7 : ℕ) : ℤ))
      (r := insert (rec : ℤ) r4) (i := 1) (off := 1) (a := r) (z := (srt : ℤ)) (by simp [frame]) (by push_cast; omega)
      (by omega) hw (by rw [Function.update_of_ne (by omega),hmr _ (by omega)]; exact hr1)
      (Set.mem_insert_of_mem _ (hlive _ (hrL 1 (by omega))))
    refine IEnds.storeToThen (rec+1) (srt : ℤ) ⟨l2wc_addk_gives (by simp [frame]) (by omega)
      (hspW _ (by omega)),g1,by omega⟩ (by simp [OracleNativeExpressionReads]) rd1
      (by l2wc_cost) ?_
    obtain ⟨g2,rd2⟩ := l2wc_load (l := [0,(r : ℤ),(fr : ℤ),(gh.lay : ℤ),(gh.stop : ℤ),(hdr : ℤ),
      (lengths : ℤ),(cps : ℤ),(cut : ℤ),((2*Mx : ℕ) : ℤ),(T : ℤ),(Mx : ℤ),(H : ℤ),(slabs : ℤ),(tab0 : ℤ),
      (tab1 : ℤ),(ct : ℤ),(lp : ℤ),(tot : ℤ),(rec : ℤ)]) (μ := Function.update (Function.update μ4 rec ((rec+7 : ℕ) : ℤ)) (rec+1) (srt : ℤ))
      (r := insert ((rec+1 : ℕ) : ℤ) (insert (rec : ℤ) r4)) (i := 1) (off := 2) (a := r) (z := (xi : ℤ)) (by simp [frame]) (by push_cast; omega)
      (by omega) hw (by simp (disch := omega) only [Function.update_of_ne]; rw [hmr _ (by omega)]; exact hr2)
      (by repeat (first | exact hlive _ (hrL 2 (by omega)) | apply Set.mem_insert_of_mem))
    refine IEnds.storeToThen (rec+2) (xi : ℤ) ⟨l2wc_addk_gives (by simp [frame]) (by omega)
      (hspW _ (by omega)),g2,by omega⟩ (by simp [OracleNativeExpressionReads]) rd2 (by l2wc_cost) ?_
    refine IEnds.storeToThen (rec+3) (gh.lay : ℤ) ⟨l2wc_addk_gives (by simp [frame]) (by omega)
      (hspW _ (by omega)),l2wc_var_gives (by simp [frame]),by omega⟩ (by simp [OracleNativeExpressionReads])
      (by simp [OracleNativeExpressionReads]) (by l2wc_cost) ?_
    obtain ⟨g4,rd4⟩ := l2wc_load (l := [0,(r : ℤ),(fr : ℤ),(gh.lay : ℤ),(gh.stop : ℤ),(hdr : ℤ),
      (lengths : ℤ),(cps : ℤ),(cut : ℤ),((2*Mx : ℕ) : ℤ),(T : ℤ),(Mx : ℤ),(H : ℤ),(slabs : ℤ),(tab0 : ℤ),
      (tab1 : ℤ),(ct : ℤ),(lp : ℤ),(tot : ℤ),(rec : ℤ)]) (μ := Function.update (Function.update (Function.update (Function.update μ4 rec ((rec+7 : ℕ) : ℤ)) (rec+1) (srt : ℤ)) (rec+2) (xi : ℤ)) (rec+3) (gh.lay : ℤ))
      (r := insert ((rec+3 : ℕ) : ℤ) (insert ((rec+2 : ℕ) : ℤ) (insert ((rec+1 : ℕ) : ℤ) (insert (rec : ℤ) r4)))) (i := 1) (off := 4) (a := r) (z := (pcB x hp : ℤ)) (by simp [frame]) (by push_cast; omega)
      (by omega) hw (by simp (disch := omega) only [Function.update_of_ne]; rw [hmr _ (by omega)]; exact hr4)
      (by repeat (first | exact hlive _ (hrL 4 (by omega)) | apply Set.mem_insert_of_mem))
    refine IEnds.storeToThen (rec+4) (pcB x hp : ℤ) ⟨l2wc_addk_gives (by simp [frame]) (by omega)
      (hspW _ (by omega)),g4,by omega⟩ (by simp [OracleNativeExpressionReads]) rd4 (by l2wc_cost) ?_
    obtain ⟨g5,rd5⟩ := l2wc_load (l := [0,(r : ℤ),(fr : ℤ),(gh.lay : ℤ),(gh.stop : ℤ),(hdr : ℤ),
      (lengths : ℤ),(cps : ℤ),(cut : ℤ),((2*Mx : ℕ) : ℤ),(T : ℤ),(Mx : ℤ),(H : ℤ),(slabs : ℤ),(tab0 : ℤ),
      (tab1 : ℤ),(ct : ℤ),(lp : ℤ),(tot : ℤ),(rec : ℤ)]) (μ := Function.update (Function.update (Function.update (Function.update (Function.update μ4 rec ((rec+7 : ℕ) : ℤ)) (rec+1) (srt : ℤ)) (rec+2) (xi : ℤ)) (rec+3) (gh.lay : ℤ)) (rec+4) (pcB x hp : ℤ))
      (r := insert ((rec+4 : ℕ) : ℤ) (insert ((rec+3 : ℕ) : ℤ) (insert ((rec+2 : ℕ) : ℤ) (insert ((rec+1 : ℕ) : ℤ) (insert (rec : ℤ) r4))))) (i := 1) (off := 5) (a := r) (z := (pt : ℤ)) (by simp [frame]) (by push_cast; omega)
      (by omega) hw (by simp (disch := omega) only [Function.update_of_ne]; rw [hmr _ (by omega)]; exact hr5)
      (by repeat (first | exact hlive _ (hrL 5 (by omega)) | apply Set.mem_insert_of_mem))
    refine IEnds.storeToThen (rec+5) (pt : ℤ) ⟨l2wc_addk_gives (by simp [frame]) (by omega)
      (hspW _ (by omega)),g5,by omega⟩ (by simp [OracleNativeExpressionReads]) rd5 (by l2wc_cost) ?_
    refine IEnds.storeToThen (rec+6) (ct : ℤ) ⟨l2wc_addk_gives (by simp [frame]) (by omega)
      (hspW _ (by omega)),l2wc_var_gives (by simp [frame]),by omega⟩ (by simp [OracleNativeExpressionReads])
      (by simp [OracleNativeExpressionReads]) (by l2wc_cost) ?_
    refine IEnds.setTo (rec : ℤ) (l2wc_var_gives (by simp [frame])) (by simp [OracleNativeExpressionReads])
      (by l2wc_cost) ⟨by simp [frame,setLocal],?_,?_,?_,?_,?_⟩
    · intro z hz
      simp (disch := omega) only [Function.update_of_ne]
      exact hmr z hz
    · intro z hz
      repeat (first | exact hlive _ hz | apply Set.mem_insert_of_mem)
    · intro i hi
      have hi7 : i < 7 := by simpa using hi
      interval_cases i <;> simp [Function.update_apply]
    · intro i h0 h1
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
    · refine l2wc_colsAt hc1 (by omega) le_rfl (fun z hz => ?_) (fun z hz => ?_) hc4 hc5
      · simp (disch := omega) only [Function.update_of_ne]
      · repeat (first | exact hz | apply Set.mem_insert_of_mem)
  -- the stage
  obtain ⟨out,t,live',hExec,ht,h0,hlow,hlive,hseg',hdense',hcols⟩ := hRun
  have hT : l2wcEntryTime x.n (2*Mx) Mx cut T H slabs cps tot ≤
      C*l2LayEnv 4 (foldedScratchOracleTask.pars x) := hC x hp plan hGood hs hsn tot htotLe
  refine ⟨_,hE,out,t,live',rec,rec+7,?_,hExec,h0,by omega,by omega,?_,?_,?_,hlow,?_⟩
  · unfold h2Clock
    by_cases hreg : h2Regular Nenv (foldedScratchOracleTask.pars x)
    · rw [if_pos hreg]
      have hb := hEnv _ hreg
      have : C*l2LayEnv 4 (foldedScratchOracleTask.pars x) ≤
          C*(Cenv+1)*(h2Env (foldedScratchOracleTask.pars x)+1) := by
        rw [mul_assoc]
        exact Nat.mul_le_mul_left _ (hb.trans (Nat.mul_le_mul_right _ (by omega)))
      omega
    · rw [if_neg hreg]; dsimp only; omega
  · simp only [l2wcNeed]; omega
  · simpa using hseg' 0 (by simp)
  · simpa using hdense' 0 (by norm_num) (by norm_num)
  · have hkr : ∀ z < r, out.mem z = mem z := fun z hz => hlow z (by omega)
    refine ⟨l2LaidAt_transport' hLaid (fun z hz _ => hlow z (by omega)) hlive,by omega,srt,xi,pt,ct,hseg',
      hdense',le_rfl,hs1,hs2,hs3,by omega,hsort.up hkr hlive (by omega),hgam.up hkr hlive (by omega),
      hpt.up hkr hlive (by omega),hcols⟩

/-- The final form. -/
theorem frontierL2WI_cols_done : type_of% @APSPResearch.Frontier.frontierL2WI_cols :=
  l2wc_stage

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierL2WI_cols_done

end

/-! ### merged from `FrontierL2_Build_BKVecPreFits` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

lemma l2wbv_poly (W : ℕ) : (W+1)^6 ≤ 6^6*2^W := by
  have h1 : W+1 ≤ 6*(W/6+1) := by omega
  have h2 : W/6+1 ≤ 2^(W/6) := Nat.lt_two_pow_self
  have h3 : (W+1)^6 ≤ (6*2^(W/6))^6 := Nat.pow_le_pow_left (h1.trans (Nat.mul_le_mul_left _ h2)) 6
  have h4 : (6*2^(W/6))^6 = 6^6*2^(6*(W/6)) := by rw [mul_pow, ← pow_mul, Nat.mul_comm (W/6)]
  have h5 : 2^(6*(W/6)) ≤ 2^W := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc (W+1)^6 ≤ _ := h3
    _ = _ := h4
    _ ≤ 6^6*2^W := Nat.mul_le_mul_left _ h5

theorem frontierL2WBV_preFits_done : type_of% @frontierL2WBV_preFits := by
  intro ps
  refine ⟨6^6, ?_⟩
  intro x _ hp hn plan hg
  rcases Nat.eq_zero_or_pos x.s with h0 | hs0
  · have hM : mid x hp = 0 := by simp [mid, oracleUnitPackedLayout, h0]
    have hk : outer x hp = 0 := by simp [outer, hM]
    have : l2wbvPreWork x hp = 1 := by simp [l2wbvPreWork, pcW, hM, hk]
    rw [this]
    nlinarith [Nat.zero_le (l2wBankWork x hp plan + h2EnvU (foldedScratchOracleTask.pars x))]
  have hgood := (l2bk_good_pos (mid x hp) (outer x hp)).1
  obtain ⟨_, _, _, hL, hR, _⟩ := hg
  obtain ⟨Q, hQ⟩ := Finset.card_pos.mp hgood
  obtain ⟨sL, hsL, _⟩ := hL Q hQ default
  obtain ⟨sR, hsR, _⟩ := hR Q hQ default
  have hLp : 1 ≤ plan.shiftsL.length := List.length_pos_iff_exists_mem.mpr ⟨_, hsL⟩
  have hRp : 1 ≤ plan.shiftsR.length := List.length_pos_iff_exists_mem.mpr ⟨_, hsR⟩
  have hs : 1 ≤ (x.n+x.s-1)/x.s := (Nat.one_le_div_iff hs0).mpr (by omega)
  have hrun : 1 ≤ runs x hp := by simp [runs]
  have hW : pcW x hp = mid x hp + outer x hp := rfl
  have hbank : 12^(mid x hp+outer x hp)*(2*(mid x hp+outer x hp)+1) ≤ l2wBankWork x hp plan := by
    unfold l2wBankWork
    simp only []
    set good := (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card
    set bands := x.n*oracleUnitSide x.p/selectorPhysicalBandWidth (selectorPhysicalGoodCatalog (mid x hp) (outer x hp))+1
    have hb : 1 ≤ bands^2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have h1 : 1 ≤ bands^2*((x.n+x.s-1)/x.s)*runs x hp*(plan.shiftsL.length*plan.shiftsR.length)*2*good^2 := by
      have := Nat.mul_le_mul hb hs
      have := Nat.mul_le_mul this hrun
      have := Nat.mul_le_mul this (Nat.mul_le_mul hLp hRp)
      have := Nat.mul_le_mul this (show 1 ≤ 2 by norm_num)
      have := Nat.mul_le_mul this (Nat.one_le_pow 2 good hgood)
      simpa using this
    calc _ ≤ 1*(12^(mid x hp+outer x hp)*(2*(mid x hp+outer x hp)+1)) := by simp
      _ ≤ _ := Nat.mul_le_mul h1 (Nat.le_add_right _ _)
  unfold l2wbvPreWork
  rw [hW]
  set M := mid x hp
  set k := outer x hp
  have hc : (M+k).choose M ≤ 2^(M+k) := Nat.choose_le_two_pow _ _
  have hk2 : 2^k ≤ 2^(M+k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hp6 := l2wbv_poly (M+k)
  have h8 : 2^(M+k)*(2^(M+k)*2^(M+k)) ≤ 12^(M+k) := by
    rw [← mul_pow, ← mul_pow]; exact Nat.pow_le_pow_left (by norm_num) _
  calc (M+k+1)^6*2^k*(M+k).choose M
      ≤ (6^6*2^(M+k))*2^(M+k)*2^(M+k) := Nat.mul_le_mul (Nat.mul_le_mul hp6 hk2) hc
    _ = 6^6*(2^(M+k)*(2^(M+k)*2^(M+k))) := by ring
    _ ≤ 6^6*12^(M+k) := Nat.mul_le_mul_left _ h8
    _ ≤ 6^6*(12^(M+k)*(2*(M+k)+1)) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega))
    _ ≤ 6^6*l2wBankWork x hp plan := Nat.mul_le_mul_left _ hbank
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierL2WBV_preFits_done

end

/-! ### merged from `FrontierL2_Build_BKVecRawFill` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, B2 proper: sub-skeleton of the raw fill `frontierL2WBV_rawFill`

The fill writes the `12^W` raw words `l2wbvFillRaw … a` (`W = M+k`) at `tb+1+l2wbvRawIdx a`.
Raw index `c` has base-12 digits `l2wbvDig c p = 3·normal+opposite` (`l2wbvRawOf c`). For side
`w = 1` the normal letters are read through the right block and the opposite letters through the
left one (`l2wbvLetN`, `l2wbvLetO`); both are global words indexed by `Fin W`.

Program (glue `frontierL2WBV_rawFill_of`, frame `[lay, g1, g2, sc, B, bt, gt, w, run, i, j, mL,
mR, g]`):
1. `M := sites/2` (`sites` from the low workspace header), `W := (10107·M+999)/1000`, `k := W−M`.
2. **prep** `[lay, M, k, w, i, j, mL, mR, g] ↦ pr` (`L2WBVFillPrepAt`): powers of two, the
   site tables `pn`/`po` of both blocks, the shift bits of `shiftsL[i]`, `shiftsR[j]`, and the
   region rows `[sites bits, capN, capO]`.
3. state `st` (`4W+M` words, `L2WBVFillStateAt … 0`): zero fill.
4. for `c < 12^W`: `M(tb+1+c) := leaf [...]`; if `c+1 < 12^W`, **step** `[...]`.
   * **leaf** (read only) the explicit leaf formula `l2wbvLeafF` of the letters of `c`: crop,
     run, private block, catalog rank by binary search in `sc`, normal bits, gate, translated
     band read, `2^rare`.
   * **step** base-12 increment with incremental `0/1` vectors `Γ·[N=3]`, `Γ·[O=2]`, `Ξ·[O=1]`
     (xor as `a+b−2ab`). Its clock is `C·(W+1)·(carry c+1)`; the potential `#{digits = 11}`
     bounds the total by `2·12^W` units.

Parts:
* **F1** (math, proved in `…RawFillMath`) `l2wbvFillRaw_eq_leafF_done`, `l2wbvRawIdx_rawOf_done`,
  `l2wbvRawOf_rawIdx_done`.
* **F2** (native) `frontierL2WBV_fillPrep`.
* **F3** (native) `frontierL2WBV_fillLeaf`.
* **F4** (native) `frontierL2WBV_fillStep`.
* **F5** (glue) `frontierL2WBV_rawFill_of`, `frontierL2WBV_rawFill_done`.

Unknown masks (`mL`, `mR` of no block) are harmless: every table entry stays in range (the
robust conjuncts), and only the exact conjuncts assume blocks.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## Raw words and letters -/

/-- Digit `p` of `c` in base 12. -/
def l2wbvDig (c p : ℕ) : ℕ := c/12^p%12

/-- The raw word of index `c` (digits `3·normal+opposite`, inner sites low). -/
def l2wbvRawOf {M k : ℕ} (c : ℕ) : AlignedRawHalf M k :=
  (fun s => ⟨l2wbvDig c (finSumFinEquiv s).val/3,by unfold l2wbvDig; omega⟩,
    fun s => ⟨l2wbvDig c (finSumFinEquiv s).val%3,by omega⟩)

/-- The normal letters of index `c`, read through block `b`. -/
def l2wbvLetN {M k : ℕ} (c : ℕ) (b : WalshBandBlock M k) : Fin (M+k) → Fin 4 :=
  (l2wbvRawOf c).1 ∘ (binaryLocatorIndex M k b).symm

/-- The opposite letters of index `c`, read through block `b`. -/
def l2wbvLetO {M k : ℕ} (c : ℕ) (b : WalshBandBlock M k) : Fin (M+k) → Fin 3 :=
  (l2wbvRawOf c).2 ∘ (binaryLocatorIndex M k b).symm

/-- The number of trailing digits `11` of `c` (the carries of `c ↦ c+1`). -/
def l2wbvCarry (c : ℕ) : ℕ :=
  if h : c%12 = 11 then l2wbvCarry (c/12)+1 else 0
termination_by c
decreasing_by omega

/-- A `0/1` word of a bit. -/
abbrev l2wbvBit (b : Bool) : ℤ := if b then 1 else 0

/-! ## The leaf formula -/

open Classical in
/-- The raw word of a side at letters `N`, `O`, unfolded: crop, run, private block, gate,
translated band, `2^rare`. Shift indices are naturals (`getD`). -/
def l2wbvLeafF (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (plan : Plan x hp)
    (band : WalshBandTransform ℤ (mid x hp) (outer x hp)) (side : Bool) (run i j : ℕ)
    (N : Fin (mid x hp+outer x hp) → Fin 4) (O : Fin (mid x hp+outer x hp) → Fin 3) : ℤ :=
  let M := mid x hp
  let k := outer x hp
  let capN := if side then plan.capR else plan.capL
  let capO := if side then plan.capL else plan.capR
  let nr := (alignedNormalRare N).card
  let orr := (alignedOppositeRare O).card
  if (∀ r ∈ plan.regions, (alignedNormalRare N ∩ plan.sites r).card ≤ capN r ∧
      (alignedOppositeRare O ∩ plan.sites r).card ≤ capO r) ∧
      (if side then (nr : ℤ)-orr else (orr : ℤ)-nr) = (run : ℤ)-((M+k : ℕ) : ℤ) then
    if hc : (alignedNormalPrivate N).card = M then
      let Q : WalshBandBlock M k := ⟨alignedNormalPrivate N,hc⟩
      if Q ∈ selectorPhysicalGoodCatalog M k then
        let nb : Fin k → Bool := fun jj => decide (N (binaryLocatorIndex M k Q (.inr jj)) = 1)
        let fq := walshRawAddress (pcΓ x hp).2 O 1
        let m1 := walshRawAddress (pcΓ x hp).1 N 3
        let m2 := walshRawAddress (pcΓ x hp).1 O 2
        let h : FoldMiddle M := if side then (m2,m1) else (m1,m2)
        l2wbvBit (l2wbvGate x hp plan side (if side then j else i) Q m1)*2^nr*
          walshTransformBand band Q nb fq
            ((walshMiddleShift (plan.shiftsL.getD i 0)).symm h.1,
              (walshMiddleShift (plan.shiftsR.getD j 0)).symm h.2)
      else 0
    else 0
  else 0

/-! F1 (math) is proved in `FrontierL2_Build_BKVecRawFillMath.lean`: `l2wbvFillRaw_eq_leafF_done`,
`l2wbvRawIdx_rawOf_done`, `l2wbvRawOf_rawIdx_done`. -/

/-! ## Formats -/

/-- The prep tables at `pr = [p2, pn, po, sv, rg, nR]` (all below `f`): `2^t` (`t ≤ W`); the
sites of the raw positions through the normal block (`pn`) and the opposite block (`po`); the
shift bits of `shiftsL[i]` and `shiftsR[j]` (`sv`, `2M` words); `nR` region rows of `W+2` words
`[sites bits, capN, capO]` (`rg`), ending exactly at `f = rg+nR·(W+2)`. -/
def L2WBVFillPrepAt (x : OracleInst) (hp : 0 < x.p) (plan : Plan x hp) (side : Bool)
    (i j mL mR : ℕ) (mem : ℕ → ℤ) (live : Set ℤ) (pr f : ℕ) : Prop :=
  let M := mid x hp
  let W := mid x hp+outer x hp
  ∃ p2 pn po sv rg nR : ℕ,
    Seg mem pr [(p2 : ℤ),(pn : ℤ),(po : ℤ),(sv : ℤ),(rg : ℤ),(nR : ℤ)] ∧
    oracleLightDenseSpan live pr 6 ∧
    pr+6 ≤ p2 ∧ p2+(W+1) ≤ pn ∧ pn+W ≤ po ∧ po+W ≤ sv ∧ sv+2*M ≤ rg ∧ rg+nR*(W+2) = f ∧
    oracleLightDenseSpan live p2 (W+1) ∧ oracleLightDenseSpan live pn W ∧
    oracleLightDenseSpan live po W ∧ oracleLightDenseSpan live sv (2*M) ∧
    oracleLightDenseSpan live rg (nR*(W+2)) ∧
    (∀ t ≤ W, mem (p2+t) = ((2^t : ℕ) : ℤ)) ∧
    (∀ p < W, ∃ t < W, mem (pn+p) = (t : ℤ)) ∧ (∀ p < W, ∃ t < W, mem (po+p) = (t : ℤ)) ∧
    (∀ blockL blockR : WalshBandBlock (mid x hp) (outer x hp),
      siteMask blockL.val = mL → siteMask blockR.val = mR → ∀ p : Fin W,
        mem (pn+p.val) =
          ((binaryLocatorIndex M (outer x hp) (if side then blockR else blockL)
            (finSumFinEquiv.symm p)).val : ℤ) ∧
        mem (po+p.val) =
          ((binaryLocatorIndex M (outer x hp) (if side then blockL else blockR)
            (finSumFinEquiv.symm p)).val : ℤ)) ∧
    (∀ q : Fin M, mem (sv+q.val) = ((plan.shiftsL.getD i 0 q).val : ℤ) ∧
      mem (sv+M+q.val) = ((plan.shiftsR.getD j 0 q).val : ℤ)) ∧
    plan.regions = Finset.range nR ∧
    ∀ r < nR, (∀ t : Fin W, mem (rg+r*(W+2)+t.val) = if t ∈ plan.sites r then 1 else 0) ∧
      mem (rg+r*(W+2)+W) = ((if side then plan.capR r else plan.capL r : ℕ) : ℤ) ∧
      mem (rg+r*(W+2)+W+1) = ((if side then plan.capL r else plan.capR r : ℕ) : ℤ)

/-- The size of the fill state: digits, normal letters, opposite letters (`W` each), then the
`0/1` vectors `Γ·[N=3]`, `Γ·[O=2]` (`M` each) and `Ξ·[O=1]` (`k`). -/
def l2wbvStateSize (x : OracleInst) (hp : 0 < x.p) : ℕ := 4*(mid x hp+outer x hp)+mid x hp

/-- The fill state of index `c` at `st` (`l2wbvStateSize` words). -/
def L2WBVFillStateAt (x : OracleInst) (hp : 0 < x.p) (side : Bool) (mL mR c : ℕ) (mem : ℕ → ℤ)
    (live : Set ℤ) (st : ℕ) : Prop :=
  let M := mid x hp
  let W := mid x hp+outer x hp
  oracleLightDenseSpan live st (l2wbvStateSize x hp) ∧
  (∀ p < W, mem (st+p) = (l2wbvDig c p : ℤ)) ∧
  (∀ t < W, ∃ a < 4, mem (st+W+t) = (a : ℤ)) ∧ (∀ t < W, ∃ a < 3, mem (st+2*W+t) = (a : ℤ)) ∧
  (∀ q < W+M, mem (st+3*W+q) = 0 ∨ mem (st+3*W+q) = 1) ∧
  ∀ blockL blockR : WalshBandBlock (mid x hp) (outer x hp),
    siteMask blockL.val = mL → siteMask blockR.val = mR →
    let N := l2wbvLetN c (if side then blockR else blockL)
    let O := l2wbvLetO c (if side then blockL else blockR)
    (∀ t : Fin W, mem (st+W+t.val) = ((N t).val : ℤ) ∧ mem (st+2*W+t.val) = ((O t).val : ℤ)) ∧
    (∀ q : Fin M, mem (st+3*W+q.val) = l2wbvBit (walshRawAddress (pcΓ x hp).1 N 3 q) ∧
      mem (st+3*W+M+q.val) = l2wbvBit (walshRawAddress (pcΓ x hp).1 O 2 q)) ∧
    ∀ q : Fin (outer x hp), mem (st+3*W+2*M+q.val) = l2wbvBit (walshRawAddress (pcΓ x hp).2 O 1 q)

/-! ## The parts -/

/-- (F2) The prep tables, `[lay, M, k, w, i, j, mL, mR, g] ↦ pr`. -/
structure L2WBVFillPrep (ps : PlanStage) where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  depth : ℕ
  scratch : List ℕ → ℕ
  scratch_poly : ∃ s k : ℕ, ∀ pars, scratch pars ≤ polyBound s k pars
  word : List ℕ → ℕ
  word_poly : ∃ s k : ℕ, ∀ pars, word pars ≤ polyBound s k pars
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p)
      (source : ℕ → ℤ) (plan : Plan x hp) (gh : L2Ghost) (mem : ℕ → ℤ) (live : Set ℤ)
      (g : ℕ) (w : ℤ) (i j mL mR : ℕ),
    L2LaidAt ps lim x hp source plan gh mem live gh.lay → gh.lay+11 ≤ g →
    i < plan.shiftsL.length → j < plan.shiftsR.length →
    d+depth ≤ lim.depth → g+scratch (foldedScratchOracleTask.pars x) ≤ lim.space →
    (lim.space : ℤ) ≤ lim.word → (word (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word →
    IMeets lim P (base+entry) d
      [(gh.lay : ℤ),(mid x hp : ℤ),(outer x hp : ℤ),w,(i : ℤ),(j : ℤ),(mL : ℤ),(mR : ℤ),(g : ℤ)]
      mem live (C*l2wbvRootLine x hp)
      fun ret μ' live' => ∃ pr f : ℕ, ret = (pr : ℤ) ∧ g ≤ pr ∧ pr ≤ f ∧
        f ≤ g+scratch (foldedScratchOracleTask.pars x) ∧ live ⊆ live' ∧
        (∀ z, (z < g ∨ f ≤ z) → μ' z = mem z) ∧
        L2WBVFillPrepAt x hp plan (decide (w = 1)) i j mL mR μ' live' pr f

/-- (F3) The leaf, read only: `[lay, M, k, sc, B, bt, gt, w, run, i, j, pr, st] ↦ v` with `v` the
leaf formula of the letters of the state's index and `|v| ≤ 4^W`. -/
structure L2WBVFillLeaf (ps : PlanStage) where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  depth : ℕ
  word : List ℕ → ℕ
  word_poly : ∃ s k : ℕ, ∀ pars, word pars ≤ polyBound s k pars
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p)
      (source : ℕ → ℤ) (plan : Plan x hp) (gh : L2Ghost) (mem : ℕ → ℤ) (live : Set ℤ)
      (band : WalshBandTransform ℤ (mid x hp) (outer x hp))
      (sc top bt fb gt fg pr fp st : ℕ) (w : ℤ) (run i j mL mR c : ℕ),
    L2LaidAt ps lim x hp source plan gh mem live gh.lay →
    L2WSortedAt x hp mem live sc top →
    L2WBVBandTabAt x hp band mem live bt fb →
    L2WBVGateTabAt x hp plan (decide (w = 1)) (if w = 1 then j else i) mem live gt fg →
    L2WBVFillPrepAt x hp plan (decide (w = 1)) i j mL mR mem live pr fp →
    L2WBVFillStateAt x hp (decide (w = 1)) mL mR c mem live st →
    i < plan.shiftsL.length → j < plan.shiftsR.length →
    top ≤ lim.space → fb ≤ lim.space → fg ≤ lim.space → fp ≤ lim.space →
    st+l2wbvStateSize x hp ≤ lim.space →
    d+depth ≤ lim.depth → (lim.space : ℤ) ≤ lim.word →
    (word (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word →
    IMeets lim P (base+entry) d
      [(gh.lay : ℤ),(mid x hp : ℤ),(outer x hp : ℤ),(sc : ℤ),(pcB x hp : ℤ),(bt : ℤ),(gt : ℤ),w,
        (run : ℤ),(i : ℤ),(j : ℤ),(pr : ℤ),(st : ℤ)]
      mem live (C*(mid x hp+outer x hp+1))
      fun ret μ' live' => μ' = mem ∧ live' = live ∧
        |ret| ≤ ((4^(mid x hp+outer x hp) : ℕ) : ℤ) ∧
        ∀ blockL blockR : WalshBandBlock (mid x hp) (outer x hp),
          siteMask blockL.val = mL → siteMask blockR.val = mR →
          ret = l2wbvLeafF x hp plan band (decide (w = 1)) run i j
            (l2wbvLetN c (if w = 1 then blockR else blockL))
            (l2wbvLetO c (if w = 1 then blockL else blockR))

/-- (F4) The step `c ↦ c+1`, in place: `[M, k, g1, g2, pr, st] ↦ ·`. -/
structure L2WBVFillStep (ps : PlanStage) where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  depth : ℕ
  word : List ℕ → ℕ
  word_poly : ∃ s k : ℕ, ∀ pars, word pars ≤ polyBound s k pars
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p)
      (plan : Plan x hp) (mem : ℕ → ℤ) (live : Set ℤ)
      (g1 g2 top pr fp st : ℕ) (side : Bool) (i j mL mR c : ℕ),
    L2WGamma1At x hp mem live g1 top → L2WGammaAt x hp mem live g2 top →
    L2WBVFillPrepAt x hp plan side i j mL mR mem live pr fp →
    L2WBVFillStateAt x hp side mL mR c mem live st →
    c+1 < 12^(mid x hp+outer x hp) →
    top ≤ st → fp ≤ st →
    top ≤ lim.space → fp ≤ lim.space → st+l2wbvStateSize x hp ≤ lim.space →
    d+depth ≤ lim.depth → (lim.space : ℤ) ≤ lim.word →
    (word (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word →
    IMeets lim P (base+entry) d
      [(mid x hp : ℤ),(outer x hp : ℤ),(g1 : ℤ),(g2 : ℤ),(pr : ℤ),(st : ℤ)]
      mem live (C*(mid x hp+outer x hp+1)*(l2wbvCarry c+1))
      fun _ μ' live' => live' = live ∧
        (∀ z, (z < st ∨ st+l2wbvStateSize x hp ≤ z) → μ' z = mem z) ∧
        L2WBVFillStateAt x hp side mL mR (c+1) μ' live' st

theorem frontierL2WBV_fillPrep (ps : PlanStage) : Nonempty (L2WBVFillPrep ps) := by
  sorry

theorem frontierL2WBV_fillLeaf (ps : PlanStage) : Nonempty (L2WBVFillLeaf ps) := by
  sorry

theorem frontierL2WBV_fillStep (ps : PlanStage) : Nonempty (L2WBVFillStep ps) := by
  sorry

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRawFillMath` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-! # F1 of the raw fill: the leaf formula and raw indices -/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem l2wbvDig_sum (c : ℕ) : ∀ n, ∑ i ∈ Finset.range n, l2wbvDig c i*12^i = c%12^n
  | 0 => by simp [Nat.mod_one]
  | n+1 => by
    rw [Finset.sum_range_succ,l2wbvDig_sum c n,Nat.mod_pow_succ,l2wbvDig]
    ring

/-- (F1, math) Indices of raw words. -/
theorem l2wbvRawIdx_rawOf_done {M k c : ℕ} (hc : c < 12^(M+k)) :
    l2wbvRawIdx (l2wbvRawOf (M := M) (k := k) c) = c := by
  unfold l2wbvRawIdx l2wbvRawOf
  simp only [Equiv.apply_symm_apply]
  have h : ∀ i : Fin (M+k), (3*(l2wbvDig c i.val/3)+l2wbvDig c i.val%3)*12^i.val =
      l2wbvDig c i.val*12^i.val := fun i => by
    congr 1; omega
  simp only [h]
  rw [Fin.sum_univ_eq_sum_range (fun i => l2wbvDig c i*12^i),l2wbvDig_sum,Nat.mod_eq_of_lt hc]

theorem l2wbvRawOf_bijective (M k : ℕ) :
    Function.Bijective (fun c : Fin (12^(M+k)) => l2wbvRawOf (M := M) (k := k) c.val) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun a b h => Fin.ext ?_,?_⟩
  · have := congrArg l2wbvRawIdx h
    simp only at this
    rwa [l2wbvRawIdx_rawOf_done a.isLt,l2wbvRawIdx_rawOf_done b.isLt] at this
  · simp [AlignedRawHalf,Fintype.card_sum]
    rw [← mul_pow]; norm_num

/-- (F1, math) Every raw word has an index below `12^W`. -/
theorem l2wbvRawOf_rawIdx_done {M k : ℕ} (a : AlignedRawHalf M k) :
    l2wbvRawIdx a < 12^(M+k) ∧ l2wbvRawOf (l2wbvRawIdx a) = a := by
  obtain ⟨c,rfl⟩ := (l2wbvRawOf_bijective M k).2 a
  simp only
  rw [l2wbvRawIdx_rawOf_done c.isLt]
  exact ⟨c.isLt,rfl⟩

/-- (F1, math) The raw half of a side is the leaf formula of its letters. -/
theorem l2wbvFillRaw_eq_leafF_done (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (plan : Plan x hp)
    (band : WalshBandTransform ℤ (mid x hp) (outer x hp)) (side : Bool) (run : ℕ)
    (i : Fin plan.shiftsL.length) (j : Fin plan.shiftsR.length)
    (blockL blockR : WalshBandBlock (mid x hp) (outer x hp)) (c : ℕ) :
    l2wbvFillRaw x hp plan band side run i j blockL blockR (l2wbvRawOf c) =
      l2wbvLeafF x hp plan band side run i j (l2wbvLetN c (if side then blockR else blockL))
        (l2wbvLetO c (if side then blockL else blockR)) := by
  have hi : plan.shiftsL.getD i 0 = plan.shiftsL.get i := by
    rw [List.getD_eq_getElem _ _ i.isLt]; rfl
  have hj : plan.shiftsR.getD j 0 = plan.shiftsR.get j := by
    rw [List.getD_eq_getElem _ _ j.isLt]; rfl
  cases side
  · simp only [l2wbvFillRaw,l2wbvLeafF,walshRegionalSourceGatedOperands,walshRegionalCrop,
      walshGlobalOperand,walshGlobalRun,walshGlobalRead,walshRegionalSourceGatedBand,
      walshMaskBandByBlock,walshTranslatedBand,l2wbvGate,Bool.false_eq_true,ite_false,
      l2wbvLetN,l2wbvLetO,hi,hj]
    split_ifs <;> simp_all
  · simp only [l2wbvFillRaw,l2wbvLeafF,walshRegionalSourceGatedOperands,walshRegionalCrop,
      walshGlobalOperand,walshGlobalRun,walshGlobalRead,walshRegionalSourceGatedBand,
      walshMaskBandByBlock,walshTranslatedBand,l2wbvGate,ite_true,
      l2wbvLetN,l2wbvLetO,hi,hj,Prod.swap]
    split_ifs <;> simp_all

/-! ## The carry potential -/

/-- The number of digits `11` among the low `W` digits of `c`. -/
def l2wbvPhi : ℕ → ℕ → ℕ
  | 0, _ => 0
  | W+1, c => (if c%12 = 11 then 1 else 0)+l2wbvPhi W (c/12)

theorem l2wbvCarry_eq (c : ℕ) : l2wbvCarry c = if c%12 = 11 then l2wbvCarry (c/12)+1 else 0 := by
  rw [l2wbvCarry]; split_ifs <;> rfl

theorem l2wbvPhi_carry : ∀ (W c : ℕ), c+1 < 12^W → l2wbvPhi W (c+1)+l2wbvCarry c ≤ l2wbvPhi W c+1
  | 0, c, h => by simp at h
  | W+1, c, h => by
    rw [l2wbvCarry_eq]
    simp only [l2wbvPhi]
    by_cases hc : c%12 = 11
    · have h1 : (c+1)%12 = 0 := by omega
      have h2 : (c+1)/12 = c/12+1 := by omega
      have h3 : c/12+1 < 12^W := by rw [pow_succ] at h; omega
      have := l2wbvPhi_carry W (c/12) h3
      rw [h1,h2]; simp only [hc,ite_true]; simp; omega
    · have h2 : (c+1)/12 = c/12 := by omega
      rw [h2]; simp only [hc,ite_false]; split_ifs <;> omega

/-- The total carries of `c ↦ c+1` over `c < m ≤ 12^W−1`. -/
theorem l2wbvCarry_sum (W : ℕ) : ∀ m, m+1 ≤ 12^W →
    (∑ c ∈ Finset.range m, (l2wbvCarry c+1))+l2wbvPhi W m ≤ 2*m+l2wbvPhi W 0
  | 0, _ => by simp
  | m+1, h => by
    rw [Finset.sum_range_succ]
    have := l2wbvCarry_sum W m (by omega)
    have := l2wbvPhi_carry W m (by omega)
    omega

theorem l2wbvPhi_zero : ∀ W, l2wbvPhi W 0 = 0
  | 0 => rfl
  | W+1 => by simp [l2wbvPhi,l2wbvPhi_zero W]

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.l2wbvFillRaw_eq_leafF_done
#print axioms APSPResearch.Frontier.l2wbvRawOf_rawIdx_done

end

/-! ### merged from `FrontierL2_Build_BKVecRawFillLoop` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-! # F5 of the raw fill: the leaf/store/step loop -/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem l2wbvCarry_le (c : ℕ) : l2wbvCarry c ≤ c := by
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    rw [l2wbvCarry_eq]
    split_ifs with h
    · have := ih (c/12) (by omega); omega
    · omega

theorem l2wbvCarry_total (W : ℕ) :
    ∑ c ∈ Finset.range (12^W), (l2wbvCarry c+1) ≤ 3*12^W := by
  have hN : 1 ≤ 12^W := Nat.one_le_pow _ _ (by norm_num)
  obtain ⟨m,hm⟩ : ∃ m, 12^W = m+1 := ⟨12^W-1,by omega⟩
  rw [hm,Finset.sum_range_succ]
  have h1 := l2wbvCarry_sum W m (by omega)
  have h2 := l2wbvCarry_le m
  rw [l2wbvPhi_zero] at h1
  omega

theorem l2wbvPrep_mono {x : OracleInst} {hp : 0 < x.p} {plan : Plan x hp} {side : Bool}
    {i j mL mR : ℕ} {mem mem' : ℕ → ℤ} {live live' : Set ℤ} {pr f : ℕ}
    (h : L2WBVFillPrepAt x hp plan side i j mL mR mem live pr f) (hK : ∀ z < f, mem' z = mem z)
    (hL : live ⊆ live') : L2WBVFillPrepAt x hp plan side i j mL mR mem' live' pr f := by
  obtain ⟨p2,pn,po,sv,rg,nR,hS,hSp,o1,o2,o3,o4,o5,o6,s1,s2,s3,s4,s5,h2,hpn,hpo,hex,hsv,hreg,hrow⟩ := h
  have sp {b n : ℤ} (h : oracleLightDenseSpan live b n) : oracleLightDenseSpan live' b n :=
    fun i h1 h2 => hL (h i h1 h2)
  have hrw : ∀ z < f, mem' z = mem z := hK
  refine ⟨p2,pn,po,sv,rg,nR,?_,sp hSp,o1,o2,o3,o4,o5,o6,sp s1,sp s2,sp s3,sp s4,sp s5,?_,?_,?_,?_,?_,
    hreg,?_⟩
  · intro t ht
    have := hS t ht
    simp only [List.length_cons,List.length_nil] at ht
    rw [hrw _ (by omega)]; exact this
  · intro t ht; rw [hrw _ (by omega)]; exact h2 t ht
  · intro p hp'; rw [hrw _ (by omega)]; exact hpn p hp'
  · intro p hp'; rw [hrw _ (by omega)]; exact hpo p hp'
  · intro bL bR h1 h2 p
    obtain ⟨e1,e2⟩ := hex bL bR h1 h2 p
    have := p.isLt
    exact ⟨by rw [hrw _ (by omega)]; exact e1,by rw [hrw _ (by omega)]; exact e2⟩
  · intro q
    obtain ⟨e1,e2⟩ := hsv q
    have := q.isLt
    exact ⟨by rw [hrw _ (by omega)]; exact e1,by rw [hrw _ (by omega)]; exact e2⟩
  · intro r hr
    obtain ⟨e1,e2,e3⟩ := hrow r hr
    have hr' : (r+1)*(mid x hp+outer x hp+2) ≤ nR*(mid x hp+outer x hp+2) :=
      Nat.mul_le_mul_right _ (by omega)
    have hr'' : r*(mid x hp+outer x hp+2)+(mid x hp+outer x hp+2) ≤ nR*(mid x hp+outer x hp+2) := by
      rw [add_mul,one_mul] at hr'; exact hr'
    refine ⟨fun t => ?_,?_,?_⟩
    · have := t.isLt; rw [hrw _ (by omega)]; exact e1 t
    · rw [hrw _ (by omega)]; exact e2
    · rw [hrw _ (by omega)]; exact e3

theorem l2wbvState_mono {x : OracleInst} {hp : 0 < x.p} {side : Bool} {mL mR c : ℕ}
    {mem mem' : ℕ → ℤ} {live live' : Set ℤ} {st : ℕ}
    (h : L2WBVFillStateAt x hp side mL mR c mem live st)
    (hK : ∀ z, st ≤ z → z < st+l2wbvStateSize x hp → mem' z = mem z)
    (hL : live ⊆ live') : L2WBVFillStateAt x hp side mL mR c mem' live' st := by
  obtain ⟨hsp,hd,hn,ho,hb,hex⟩ := h
  unfold l2wbvStateSize at hK
  refine ⟨fun i h1 h2 => hL (hsp i h1 h2),fun p hp' => ?_,fun t ht => ?_,fun t ht => ?_,
    fun q hq => ?_,fun bL bR h1 h2 => ?_⟩
  · rw [hK _ (by omega) (by omega)]; exact hd p hp'
  · rw [hK _ (by omega) (by omega)]; exact hn t ht
  · rw [hK _ (by omega) (by omega)]; exact ho t ht
  · rw [hK _ (by omega) (by omega)]; exact hb q hq
  · obtain ⟨e1,e2,e3⟩ := hex bL bR h1 h2
    refine ⟨fun t => ?_,fun q => ?_,fun q => ?_⟩
    · have := t.isLt
      exact ⟨by rw [hK _ (by omega) (by omega)]; exact (e1 t).1,
        by rw [hK _ (by omega) (by omega)]; exact (e1 t).2⟩
    · have := q.isLt
      exact ⟨by rw [hK _ (by omega) (by omega)]; exact (e2 q).1,
        by rw [hK _ (by omega) (by omega)]; exact (e2 q).2⟩
    · have := q.isLt
      rw [hK _ (by omega) (by omega)]; exact e3 q

/-! ## The loop -/

/-- The loop, frame `[lay, M, k, g1, g2, sc, B, bt, gt, w, run, i, j, pr, st, tb, N]`. -/
def l2wbvFillLoopBody (pL pS : ℕ) : Stmt :=
  .set 17 (k 0) ;;
  .while (.lt (v 17) (v 16))
    (.call pL [v 0,v 1,v 2,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14] 18 ;;
     .store (v 15 +' k 1 +' v 17) (v 18) ;;
     .ite (.lt (v 17 +' k 1) (v 16)) (.call pS [v 1,v 2,v 3,v 4,v 13,v 14] 19) .skip ;;
     .set 17 (v 17 +' k 1)) ;;
  .set 0 (k 0)

def l2wbvFillLoopTime (U V N : ℕ) : ℕ := N*(U+3*V+100)+20

/-- The locals of the loop. -/
def l2wbvLoopLst (lay M k g1 g2 sc B bt gt : ℕ) (w : ℤ) (run i j pr st tb N c : ℕ) (a b : ℤ) :
    List ℤ :=
  [(lay : ℤ),(M : ℤ),(k : ℤ),(g1 : ℤ),(g2 : ℤ),(sc : ℤ),(B : ℤ),(bt : ℤ),(gt : ℤ),w,(run : ℤ),
    (i : ℤ),(j : ℤ),(pr : ℤ),(st : ℤ),(tb : ℤ),(N : ℤ),(c : ℤ),a,b]

/-- The loop invariant on memory after `c` rounds. -/
def L2WBVLoopGood (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (plan : Plan x hp)
    (band : WalshBandTransform ℤ (mid x hp) (outer x hp)) (w : ℤ) (run i j mL mR st tb N : ℕ)
    (mem0 : ℕ → ℤ) (live0 : Set ℤ) (c : ℕ) (μ : ℕ → ℤ) (r : Set ℤ) : Prop :=
  live0 ⊆ r ∧
  (∀ z, (z < st ∨ (st+l2wbvStateSize x hp ≤ z ∧ z ≤ tb) ∨ tb+1+N ≤ z) → μ z = mem0 z) ∧
  (c < N → L2WBVFillStateAt x hp (decide (w = 1)) mL mR c μ r st) ∧
  ∀ c' < c, ((tb+1+c' : ℕ) : ℤ) ∈ r ∧
    |μ (tb+1+c')| ≤ ((4^(mid x hp+outer x hp) : ℕ) : ℤ) ∧
    ∀ blockL blockR : WalshBandBlock (mid x hp) (outer x hp),
      siteMask blockL.val = mL → siteMask blockR.val = mR →
      μ (tb+1+c') = l2wbvLeafF x hp plan band (decide (w = 1)) run i j
        (l2wbvLetN c' (if w = 1 then blockR else blockL))
        (l2wbvLetO c' (if w = 1 then blockL else blockR))

theorem l2wbvFillLoop_imeets {ps : PlanStage} (L : L2WBVFillLeaf ps) (S : L2WBVFillStep ps)
    {lim : Limits} {P : Program} {d pB pL pS : ℕ}
    (hB : P[pB]? = some (l2wbvFillLoopBody (pL+L.entry) (pS+S.entry)))
    (hIL : Installed P pL (L.lib pL)) (hIS : Installed P pS (S.lib pS))
    {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {source : ℕ → ℤ} {plan : Plan x hp} {gh : L2Ghost}
    {mem : ℕ → ℤ} {live : Set ℤ} {band : WalshBandTransform ℤ (mid x hp) (outer x hp)}
    {g1 g2 sc top bt fb gt fg pr fp st tb N : ℕ} {w : ℤ} {run i j mL mR : ℕ}
    (hLaid : L2LaidAt ps lim x hp source plan gh mem live gh.lay) (hlay : gh.lay+11 ≤ st)
    (hSC : L2WSortedAt x hp mem live sc top) (hG1 : L2WGamma1At x hp mem live g1 top)
    (hG2 : L2WGammaAt x hp mem live g2 top)
    (hBT : L2WBVBandTabAt x hp band mem live bt fb)
    (hGT : L2WBVGateTabAt x hp plan (decide (w = 1)) (if w = 1 then j else i) mem live gt fg)
    (hPr : L2WBVFillPrepAt x hp plan (decide (w = 1)) i j mL mR mem live pr fp)
    (hSt : L2WBVFillStateAt x hp (decide (w = 1)) mL mR 0 mem live st)
    (hi : i < plan.shiftsL.length) (hj : j < plan.shiftsR.length)
    (htop : top ≤ st) (hfb : fb ≤ st) (hfg : fg ≤ st) (hfp : fp ≤ st)
    (hst : st+l2wbvStateSize x hp ≤ tb) (htb : tb+1+N ≤ lim.space)
    (hN : N = 12^(mid x hp+outer x hp))
    (hdL : d+1+L.depth ≤ lim.depth) (hdS : d+1+S.depth ≤ lim.depth)
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (hWL : (L.word (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word)
    (hWS : (S.word (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word) :
    IMeets lim P pB d
      [(gh.lay : ℤ),(mid x hp : ℤ),(outer x hp : ℤ),(g1 : ℤ),(g2 : ℤ),(sc : ℤ),(pcB x hp : ℤ),
        (bt : ℤ),(gt : ℤ),w,(run : ℤ),(i : ℤ),(j : ℤ),(pr : ℤ),(st : ℤ),(tb : ℤ),(N : ℤ)]
      mem live (l2wbvFillLoopTime (L.C*(mid x hp+outer x hp+1)) (S.C*(mid x hp+outer x hp+1)) N)
      fun _ μ' live' => live ⊆ live' ∧
        (∀ z, (z < st ∨ (st+l2wbvStateSize x hp ≤ z ∧ z ≤ tb) ∨ tb+1+N ≤ z) → μ' z = mem z) ∧
        ∀ c < N, ((tb+1+c : ℕ) : ℤ) ∈ live' ∧
          |μ' (tb+1+c)| ≤ ((4^(mid x hp+outer x hp) : ℕ) : ℤ) ∧
          ∀ blockL blockR : WalshBandBlock (mid x hp) (outer x hp),
            siteMask blockL.val = mL → siteMask blockR.val = mR →
            μ' (tb+1+c) = l2wbvLeafF x hp plan band (decide (w = 1)) run i j
              (l2wbvLetN c (if w = 1 then blockR else blockL))
              (l2wbvLetO c (if w = 1 then blockL else blockR)) := by
  have hd : d < lim.depth := by omega
  have hsp0 : (0 : ℤ) ≤ lim.word := le_trans (Int.natCast_nonneg _) hsw
  have hsz : st+l2wbvStateSize x hp ≤ lim.space := by omega
  have hN1 : 1 ≤ N := by rw [hN]; exact Nat.one_le_pow _ _ (by norm_num)
  have hCt := l2wbvCarry_total (mid x hp+outer x hp)
  rw [← hN] at hCt
  refine IMeets.of_body hB ?_
  unfold l2wbvFillLoopBody
  have h0 : frame (setLocal [(gh.lay : ℤ),(mid x hp : ℤ),(outer x hp : ℤ),(g1 : ℤ),(g2 : ℤ),(sc : ℤ),
      (pcB x hp : ℤ),(bt : ℤ),(gt : ℤ),w,(run : ℤ),(i : ℤ),(j : ℤ),(pr : ℤ),(st : ℤ),(tb : ℤ),(N : ℤ)]
      17 0) = frame (l2wbvLoopLst gh.lay (mid x hp) (outer x hp) g1 g2 sc (pcB x hp) bt gt w run i j pr
        st tb N 0 0 0) := by
    rw [show l2wbvLoopLst gh.lay (mid x hp) (outer x hp) g1 g2 sc (pcB x hp) bt gt w run i j pr st tb N
      0 0 0 = setLocal [(gh.lay : ℤ),(mid x hp : ℤ),(outer x hp : ℤ),(g1 : ℤ),(g2 : ℤ),(sc : ℤ),
      (pcB x hp : ℤ),(bt : ℤ),(gt : ℤ),w,(run : ℤ),(i : ℤ),(j : ℤ),(pr : ℤ),(st : ℤ),(tb : ℤ),(N : ℤ)]
      17 0 ++ List.replicate 2 0 by simp [setLocal,l2wbvLoopLst],frame_append_zeros]
  let Lst : ℕ → ℤ → ℤ → List ℤ := fun c a b =>
    l2wbvLoopLst gh.lay (mid x hp) (outer x hp) g1 g2 sc (pcB x hp) bt gt w run i j pr st tb N c a b
  let I : ℕ → State → Set ℤ → Prop := fun c σ r => ∃ a b : ℤ, ∃ μ : ℕ → ℤ,
    σ = ⟨frame (Lst c a b),μ⟩ ∧ L2WBVLoopGood x hp plan band w run i j mL mR st tb N mem live c μ r
  let U := L.C*(mid x hp+outer x hp+1)
  let V := S.C*(mid x hp+outer x hp+1)
  let bT : ℕ → ℕ := fun c => U+V*(l2wbvCarry c+1)+80
  have hsum : ∑ c ∈ Finset.range N, ((Cond.lt (v 17) (v 16)).cost+1+bT c) ≤ N*(U+84)+3*(V*N) := by
    have e : ∀ c ∈ Finset.range N, (Cond.lt (v 17) (v 16)).cost+1+bT c = (U+84)+V*(l2wbvCarry c+1) := by
      intro c _; simp only [bT,Cond.cost,Expr.cost]; ring
    rw [Finset.sum_congr rfl e,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,smul_eq_mul,
      ← Finset.mul_sum]
    have := Nat.mul_le_mul_left V hCt
    have e2 : V*(3*N) = 3*(V*N) := by ring
    omega
  have hTT : l2wbvFillLoopTime U V N = N*(U+84)+3*(V*N)+(16*N+20) := by
    unfold l2wbvFillLoopTime; ring
  refine IEnds.setToThen 0 ⟨by simp [Expr.Safe]; omega,by simp [Expr.val]⟩ trivial
    (by simp [Expr.cost]; unfold l2wbvFillLoopTime; omega) ?_
  rw [h0]
  refine IEnds.seq _ (IEnds.whileVar (Q := I N) I N bT ⟨0,0,mem,rfl,?_⟩ ?_ ?_) ?_
    (by simp only [Expr.cost,Cond.cost] at hsum ⊢; show _ ≤ l2wbvFillLoopTime U V N-_; omega)
  · exact ⟨subset_refl _,fun z _ => rfl,fun _ => hSt,fun c' h => absurd h (Nat.not_lt_zero _)⟩
  rotate_left
  · rintro σ r ⟨a,b,μ,rfl,hg⟩
    refine ⟨⟨trivial,trivial⟩,?_,by simp [OracleNativeConditionReads,OracleNativeExpressionReads],
      ⟨a,b,μ,rfl,hg⟩⟩
    simp [Cond.Holds,Expr.val,frame,Lst,l2wbvLoopLst]
  · rintro σ r ⟨a,b,μ,rfl,hg⟩
    refine IEnds.set (by simp [Expr.Safe]; omega) trivial
      (by simp only [Expr.cost,Cond.cost] at hsum ⊢; show _ ≤ l2wbvFillLoopTime U V N-_-_; omega) ?_
    exact ⟨hg.1,hg.2.1,hg.2.2.2⟩
  rintro c σ r hc ⟨a,b,μ,rfl,hlive,hfr,hstC,hsto⟩
  refine ⟨⟨trivial,trivial⟩,by simp [Cond.Holds,Expr.val,frame,Lst,l2wbvLoopLst]; exact_mod_cast hc,
    by simp [OracleNativeConditionReads,OracleNativeExpressionReads],?_⟩
  have hK0 : ∀ z < st, μ z = mem z := fun z hz => hfr z (Or.inl hz)
  have hLaid1 := frontierL2Bd_laidTransport hLaid (fun z hz => hK0 z (by omega)) hlive
  have hSC1 := l2wbvSorted_mono hSC (fun z hz => hK0 z (by omega)) hlive
  have hBT1 := l2wbvBandTab_mono hBT (fun z hz => hK0 z (by omega)) hlive
  have hGT1 := l2wbvGateTab_mono hGT (fun z hz => hK0 z (by omega)) hlive
  have hPr1 := l2wbvPrep_mono hPr (fun z hz => hK0 z (by omega)) hlive
  have hSt1 := hstC hc
  have hLf := L.spec pL P hIL lim (d+1) x hp source plan gh μ r band sc top bt fb gt fg pr fp st w run
    i j mL mR c hLaid1 hSC1 hBT1 hGT1 hPr1 hSt1 hi hj (by omega) (by omega) (by omega) (by omega) hsz
    (by omega) hsw hWL
  refine IEnds.callToThen hLf ⟨?_,?_⟩ ?_ hd
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,bT,U,V]; omega) ?_
  · intro y hy; simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial
  · simp [Expr.val,frame,Lst,l2wbvLoopLst]
  · intro y hy; simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [OracleNativeExpressionReads]
  rintro ret μ1 r1 ⟨hμ,hr,hbd,hval⟩
  subst hμ hr
  rw [show setLocal (Lst c a b) 18 ret = Lst c ret b by simp [setLocal,Lst,l2wbvLoopLst]]
  refine IEnds.storeToThen (tb+1+c) ret ⟨⟨by lp_side [Lst,l2wbvLoopLst],
      by simp [Expr.val,Op.eval,frame,Lst,l2wbvLoopLst]⟩,
      ⟨trivial,by simp [Expr.val,frame,Lst,l2wbvLoopLst]⟩,by omega⟩
    (by simp [OracleNativeExpressionReads]) (by simp [OracleNativeExpressionReads])
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,bT,U,V]; omega) ?_
  have hK2 : ∀ z, z ≠ tb+1+c → Function.update μ1 (tb+1+c) ret z = μ1 z :=
    fun z hz => Function.update_of_ne hz _ _
  have hlive2 : live ⊆ insert ((tb+1+c : ℕ) : ℤ) r1 := hlive.trans (Set.subset_insert _ _)
  have hfr2 : ∀ z, (z < st ∨ (st+l2wbvStateSize x hp ≤ z ∧ z ≤ tb) ∨ tb+1+N ≤ z) →
      Function.update μ1 (tb+1+c) ret z = mem z := fun z hz => by
    rw [hK2 z (by rcases hz with h|⟨h1,h2⟩|h <;> omega)]; exact hfr z hz
  have hsto2 : ∀ c' < c+1, ((tb+1+c' : ℕ) : ℤ) ∈ insert ((tb+1+c : ℕ) : ℤ) r1 ∧
      |Function.update μ1 (tb+1+c) ret (tb+1+c')| ≤ ((4^(mid x hp+outer x hp) : ℕ) : ℤ) ∧
      ∀ blockL blockR : WalshBandBlock (mid x hp) (outer x hp),
        siteMask blockL.val = mL → siteMask blockR.val = mR →
        Function.update μ1 (tb+1+c) ret (tb+1+c') = l2wbvLeafF x hp plan band (decide (w = 1)) run i j
          (l2wbvLetN c' (if w = 1 then blockR else blockL))
          (l2wbvLetO c' (if w = 1 then blockL else blockR)) := by
    intro c' hc'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hc' with h|rfl
    · obtain ⟨m1,m2,m3⟩ := hsto c' h
      refine ⟨Set.mem_insert_of_mem _ m1,?_,fun bL bR h1 h2 => ?_⟩
      · rw [hK2 _ (by omega)]; exact m2
      · rw [hK2 _ (by omega)]; exact m3 bL bR h1 h2
    · refine ⟨Set.mem_insert _ _,?_,fun bL bR h1 h2 => ?_⟩
      · rw [Function.update_self]; exact hbd
      · rw [Function.update_self]; exact hval bL bR h1 h2
  refine IEnds.seq ((Cond.lt (v 17 +' k 1) (v 16)).cost+1+
      (([v 1,v 2,v 3,v 4,v 13,v 14].map Expr.cost).sum+2+V*(l2wbvCarry c+1)))
    (Q₁ := fun σ r' => ∃ b' : ℤ, ∃ μ' : ℕ → ℤ, σ = ⟨frame (Lst c ret b'),μ'⟩ ∧
      L2WBVLoopGood x hp plan band w run i j mL mR st tb N mem live (c+1) μ' r')
    (IEnds.ite (by lp_side [Lst,l2wbvLoopLst])
      (by simp [OracleNativeConditionReads,OracleNativeExpressionReads]) ?_ ?_ (by omega)) ?_
    (by simp only [Expr.cost,Cond.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,bT,U,V]; omega)
  · intro hlt
    have hlt' : c+1 < N := by
      simp [Cond.Holds,Expr.val,Op.eval,frame,Lst,l2wbvLoopLst] at hlt; exact_mod_cast hlt
    have hK3 : ∀ z < st, Function.update μ1 (tb+1+c) ret z = mem z := fun z hz => hfr2 z (Or.inl hz)
    have hSt2 := l2wbvState_mono (mem' := Function.update μ1 (tb+1+c) ret) hSt1
      (fun z _ h2 => hK2 z (by omega)) (Set.subset_insert ((tb+1+c : ℕ) : ℤ) r1)
    have hG1' := l2wbvG1_mono hG1 (fun z hz => hK3 z (by omega)) hlive2
    have hG2' := l2wbvG2_mono hG2 (fun z hz => hK3 z (by omega)) hlive2
    have hPr2 := l2wbvPrep_mono hPr (fun z hz => hK3 z (by omega)) hlive2
    have hSp := S.spec pS P hIS lim (d+1) x hp plan (Function.update μ1 (tb+1+c) ret)
      (insert ((tb+1+c : ℕ) : ℤ) r1) g1 g2 top pr fp st (decide (w = 1)) i j mL mR c hG1' hG2' hPr2 hSt2
      (by rw [← hN]; exact hlt') (by omega) (by omega) (by omega) (by omega) hsz (by omega) hsw hWS
    refine IEnds.callTo hSp ⟨?_,?_⟩ ?_ hd
      (by simp only [Expr.cost,Cond.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,V]; omega) ?_
    · intro y hy; simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl|rfl|rfl <;> trivial
    · simp [Expr.val,frame,Lst,l2wbvLoopLst]
    · intro y hy; simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [OracleNativeExpressionReads]
    rintro ret' μ3 r3 ⟨hr3,hK4,hSt3⟩
    subst hr3
    refine ⟨ret',μ3,by simp [setLocal,Lst,l2wbvLoopLst],hlive2,fun z hz => ?_,fun _ => hSt3,
      fun c' hc' => ?_⟩
    · rw [hK4 z (by rcases hz with h|⟨h1,h2⟩|h <;> omega)]; exact hfr2 z hz
    · obtain ⟨m1,m2,m3⟩ := hsto2 c' hc'
      have e : μ3 (tb+1+c') = Function.update μ1 (tb+1+c) ret (tb+1+c') := hK4 _ (Or.inr (by omega))
      exact ⟨m1,by rw [e]; exact m2,fun bL bR h1 h2 => by rw [e]; exact m3 bL bR h1 h2⟩
  · intro hlt
    have hlt' : ¬ c+1 < N := by
      intro h; apply hlt; simp [Cond.Holds,Expr.val,Op.eval,frame,Lst,l2wbvLoopLst]; exact_mod_cast h
    exact IEnds.skip ⟨b,_,rfl,hlive2,hfr2,fun h => absurd h hlt',hsto2⟩
  · rintro σ r' ⟨b',μ',rfl,hg⟩
    refine IEnds.setTo ((c : ℤ)+1) ⟨by lp_side [Lst,l2wbvLoopLst],
        by simp [Expr.val,Op.eval,frame,Lst,l2wbvLoopLst]⟩ (by simp [OracleNativeExpressionReads])
      (by simp only [Expr.cost,Cond.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,bT,U,V]; omega) ?_
    refine ⟨ret,b',μ',?_,hg⟩
    simp [setLocal,Lst,l2wbvLoopLst]

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.l2wbvFillLoop_imeets

end

/-! ### merged from `FrontierL2_Build_BKVecRawFillLeafA` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Raw fill leaf, block A: the rare counts and the private mask
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

/-- Registers `13 = W`, `14 = p2`, `20 = sN`, `21 = sO`; writes `23 = #rare normal`,
`24 = #rare opposite`, `25 = private mask`, temporaries `26..29`. -/
def lfABody : Stmt :=
  .set 27 (M (v 20 +' v 26)) ;; .set 28 (M (v 21 +' v 26)) ;;
  .ite (v 27 =' k 3)
    (.set 23 (v 23 +' k 1) ;; .set 29 (M (v 14 +' v 26)) ;; .set 25 (v 25 +' v 29))
    (.ite (v 27 =' k 2) (.set 29 (M (v 14 +' v 26)) ;; .set 25 (v 25 +' v 29)) .skip) ;;
  .ite (v 28 =' k 2) (.set 24 (v 24 +' k 1)) .skip

def lfABlock : Stmt :=
  .set 23 (k 0) ;; .set 24 (k 0) ;; .set 25 (k 0) ;; Stmt.for 26 (v 13) lfABody

/-- The three sums over the first `j` sites. -/
def lfASumN (μ : ℕ → ℤ) (sN j : ℕ) : ℤ := ∑ t ∈ Finset.range j, if μ (sN+t) = 3 then 1 else 0
def lfASumO (μ : ℕ → ℤ) (sO j : ℕ) : ℤ := ∑ t ∈ Finset.range j, if μ (sO+t) = 2 then 1 else 0
def lfASumM (μ : ℕ → ℤ) (sN j : ℕ) : ℤ :=
  ∑ t ∈ Finset.range j, if μ (sN+t) = 3 ∨ μ (sN+t) = 2 then ((2^t : ℕ) : ℤ) else 0

theorem lfASumN_nonneg (μ : ℕ → ℤ) (sN j : ℕ) : 0 ≤ lfASumN μ sN j :=
  Finset.sum_nonneg fun t _ => by split <;> norm_num

theorem lfASumN_le (μ : ℕ → ℤ) (sN j : ℕ) : lfASumN μ sN j ≤ j := by
  unfold lfASumN
  calc _ ≤ ∑ t ∈ Finset.range j, (1 : ℤ) := Finset.sum_le_sum fun t _ => by split <;> norm_num
    _ = j := by simp

theorem lfASumO_nonneg (μ : ℕ → ℤ) (sO j : ℕ) : 0 ≤ lfASumO μ sO j :=
  Finset.sum_nonneg fun t _ => by split <;> norm_num

theorem lfASumO_le (μ : ℕ → ℤ) (sO j : ℕ) : lfASumO μ sO j ≤ j := by
  unfold lfASumO
  calc _ ≤ ∑ t ∈ Finset.range j, (1 : ℤ) := Finset.sum_le_sum fun t _ => by split <;> norm_num
    _ = j := by simp

theorem lfASumM_nonneg (μ : ℕ → ℤ) (sN j : ℕ) : 0 ≤ lfASumM μ sN j :=
  Finset.sum_nonneg fun t _ => by split <;> positivity

theorem lfASumM_le (μ : ℕ → ℤ) (sN j : ℕ) : lfASumM μ sN j ≤ ((2^j : ℕ) : ℤ) - 1 := by
  induction j with
  | zero => simp [lfASumM]
  | succ j ih =>
    unfold lfASumM at ih ⊢
    rw [Finset.sum_range_succ, pow_succ]
    push_cast at ih ⊢
    split <;> linarith [pow_pos (show (0:ℤ) < 2 by norm_num) j]

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRawFillLeafARound` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem lfABody_iends {σ : State} {r : Set ℤ} {W sN sO p2 j : ℕ}
    (l13 : σ.loc 13 = W) (l14 : σ.loc 14 = p2) (l20 : σ.loc 20 = sN) (l21 : σ.loc 21 = sO)
    (l26 : σ.loc 26 = j) (hj : j < W)
    (hP2 : σ.mem (p2+j) = ((2^j : ℕ) : ℤ))
    (hlN : (sN+j : ℤ) ∈ r) (hlO : (sO+j : ℤ) ∈ r) (hlP : (p2+j : ℤ) ∈ r)
    (hsN : sN+j < lim.space) (hsO : sO+j < lim.space) (hsP : p2+j < lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hjW : (W : ℤ) ≤ lim.word) (hw64 : 64 ≤ lim.word) (hmask : ((2^W : ℕ) : ℤ) ≤ lim.word)
    {n m o : ℤ} (hn : n = lfASumN σ.mem sN j) (hm : m = lfASumM σ.mem sN j)
    (ho : o = lfASumO σ.mem sO j)
    (l23 : σ.loc 23 = n) (l24 : σ.loc 24 = o) (l25 : σ.loc 25 = m) :
    IEnds lim P d lfABody σ r 60 fun σ' r' =>
      σ'.mem = σ.mem ∧ r' = r ∧ σ'.loc 26 = j ∧ σ'.loc 23 = lfASumN σ.mem sN (j+1) ∧
      σ'.loc 24 = lfASumO σ.mem sO (j+1) ∧ σ'.loc 25 = lfASumM σ.mem sN (j+1) ∧
      ∀ y, (y < 23 ∨ 30 ≤ y) → σ'.loc y = σ.loc y := by
  have hmle := lfASumM_le σ.mem sN j
  have hmge := lfASumM_nonneg σ.mem sN j
  have h2j : ((2^(j+1) : ℕ) : ℤ) ≤ ((2^W : ℕ) : ℤ) := by
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) hj
  have h2j' : ((2^j : ℕ) : ℤ) + ((2^j : ℕ) : ℤ) ≤ ((2^W : ℕ) : ℤ) := by
    have : (2^(j+1) : ℕ) = 2^j+2^j := by ring
    rw [this] at h2j; push_cast at h2j ⊢; linarith
  have hnle := lfASumN_le σ.mem sN j
  have hnge := lfASumN_nonneg σ.mem sN j
  have hole := lfASumO_le σ.mem sO j
  have hoge := lfASumO_nonneg σ.mem sO j
  have hj1 : (j : ℤ)+1 ≤ lim.word := by
    have : (j : ℤ) + 1 ≤ W := by exact_mod_cast hj
    linarith
  -- loads
  refine IEnds.loadSum (x := 27) (a := 20) (b := 26) (sN+j) (by rw [l20,l26]; push_cast; ring) hsN hsw hlN
    (by norm_num) ?_
  refine IEnds.loadSum (x := 28) (a := 21) (b := 26) (sO+j) (by simp [Function.update_apply, l21,l26] <;> (push_cast; ring)) hsO hsw hlO
    (by norm_num) ?_
  generalize ha : σ.mem (sN+j) = a
  generalize hb : σ.mem (sO+j) = b
  -- first ite: result
  have hfirst : ∀ σ2 : State, σ2.mem = σ.mem → σ2.loc 20 = sN → σ2.loc 14 = p2 → σ2.loc 26 = j →
      σ2.loc 27 = a → σ2.loc 23 = n → σ2.loc 25 = m →
      IEnds lim P d (.ite (v 27 =' k 3)
        (.set 23 (v 23 +' k 1) ;; .set 29 (M (v 14 +' v 26)) ;; .set 25 (v 25 +' v 29))
        (.ite (v 27 =' k 2) (.set 29 (M (v 14 +' v 26)) ;; .set 25 (v 25 +' v 29)) .skip))
        σ2 r 40 fun σ' r' => σ'.mem = σ.mem ∧ r' = r ∧
          σ'.loc 23 = n + (if a = 3 then 1 else 0) ∧
          σ'.loc 25 = m + (if a = 3 ∨ a = 2 then ((2^j : ℕ) : ℤ) else 0) ∧
          ∀ y, (y ≠ 23 ∧ y ≠ 25 ∧ y ≠ 29) → σ'.loc y = σ2.loc y := by
    intro σ2 hmem h20 h14 h26 h27 h23 h25
    obtain ⟨hn0, hn1⟩ : 0 ≤ n ∧ n ≤ j := ⟨hn ▸ hnge, hn ▸ hnle⟩
    obtain ⟨hm0, hm1⟩ : 0 ≤ m ∧ m ≤ ((2^j : ℕ) : ℤ) - 1 := ⟨hm ▸ hmge, hm ▸ hmle⟩
    push_cast at hm1 h2j' hmask hP2
    refine IEnds.ite (by simp [Cond.Safe, Expr.Safe]; omega) ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_
      (by simp [Cond.cost])
    · intro hc
      have ha3 : a = 3 := by simpa [Cond.Holds, Expr.val, h27] using hc
      subst ha3
      refine IEnds.setAtThen' (n+1) ?_ (by simp [Expr.val, Op.eval, h23]) (reads_reg rfl)
        (by simp [Expr.cost]) ?_
      · simp only [Expr.Safe, Expr.val, Op.eval, h23, abs_le, true_and]
        push_cast; and_intros <;> linarith
      refine IEnds.loadSum (x := 29) (a := 14) (b := 26) (p2+j) (by simp [Function.update_apply, h14, h26] <;> (push_cast; ring))
        hsP hsw hlP (by norm_num) ?_
      refine IEnds.set (by
        simp only [Expr.Safe, Expr.val, Op.eval, abs_le, true_and]
        simp [Function.update_apply, h25, hmem, hP2]
        and_intros <;> linarith) (reads_reg rfl) (by simp [Expr.cost]) ?_
      simp [Function.update_apply, h25, hmem, hP2, h23]
      intro y hy1 hy2 hy3
      simp [hy1, hy2, hy3]
    · intro hc
      have ha3 : a ≠ 3 := fun h => hc (by simp [Cond.Holds, Expr.val, h27, h])
      refine IEnds.ite (by simp [Cond.Safe, Expr.Safe]; omega) ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_
        (by simp [Cond.cost])
      · intro hc2
        have ha2 : a = 2 := by simpa [Cond.Holds, Expr.val, h27] using hc2
        subst ha2
        refine IEnds.loadSum (x := 29) (a := 14) (b := 26) (p2+j) (by simp [h14, h26] <;> (push_cast; ring))
          hsP hsw hlP (by norm_num) ?_
        refine IEnds.set (by
          simp only [Expr.Safe, Expr.val, Op.eval, abs_le, true_and]
          simp [Function.update_apply, h25, hmem, hP2]
          and_intros <;> linarith) (reads_reg rfl) (by simp [Expr.cost]) ?_
        simp [Function.update_apply, h25, hmem, hP2, h23]
        intro y hy1 hy2 hy3
        simp [hy1, hy2, hy3]
      · intro hc2
        have ha2 : a ≠ 2 := fun h => hc2 (by simp [Cond.Holds, Expr.val, h27, h])
        refine IEnds.skip ?_
        simp [hmem, h23, h25, ha3, ha2]
  have sN' : lfASumN σ.mem sN (j+1) = n + (if a = 3 then 1 else 0) := by
    rw [hn]; unfold lfASumN; rw [Finset.sum_range_succ, ha]
  have sM' : lfASumM σ.mem sN (j+1) = m + (if a = 3 ∨ a = 2 then ((2^j : ℕ) : ℤ) else 0) := by
    rw [hm]; unfold lfASumM; rw [Finset.sum_range_succ, ha]
  have sO' : lfASumO σ.mem sO (j+1) = o + (if b = 2 then 1 else 0) := by
    rw [ho]; unfold lfASumO; rw [Finset.sum_range_succ, hb]
  refine IEnds.seq 40 (hfirst _ rfl (by simp [l20]) (by simp [l14]) (by simp [l26]) (by simp)
    (by simp [l23]) (by simp [l25])) ?_ (by norm_num)
  rintro σ3 r3 ⟨hm3, hr3, h23, h25, hfr⟩
  subst hr3
  have h24 : σ3.loc 24 = o := by rw [hfr 24 (by omega)]; simp [l24]
  have h28 : σ3.loc 28 = b := by rw [hfr 28 (by omega)]; simp
  have ho0 : 0 ≤ o ∧ o ≤ j := ⟨ho ▸ hoge, ho ▸ hole⟩
  refine IEnds.ite (by simp [Cond.Safe, Expr.Safe]; omega) ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_
    (by simp [Cond.cost])
  · intro hc
    have hb2 : b = 2 := by simpa [Cond.Holds, Expr.val, h28] using hc
    refine IEnds.set (by
      simp only [Expr.Safe, Expr.val, Op.eval, h24, abs_le, true_and]
      have : (0:ℤ) ≤ j := by positivity
      push_cast; and_intros <;> linarith [ho0.1, ho0.2]) (reads_reg rfl) (by simp [Expr.cost]) ?_
    refine ⟨hm3, rfl, by simp [l26, hfr 26 (by omega)], ?_, ?_, ?_, ?_⟩
    · simp [h23, sN']
    · simp [h24, sO', hb2]
    · simp [h25, sM']
    · intro y hy
      simp only [Function.update_apply]
      split_ifs with h
      · omega
      · rw [hfr y (by omega)]; simp [Function.update_apply] <;> omega
  · intro hc
    have hb2 : b ≠ 2 := fun h => hc (by simp [Cond.Holds, Expr.val, h28, h])
    refine IEnds.skip ⟨hm3, rfl, by simp [l26, hfr 26 (by omega)], ?_, ?_, ?_, ?_⟩
    · simp [h23, sN']
    · simp [h24, sO', hb2]
    · simp [h25, sM']
    · intro y hy
      rw [hfr y (by omega)]; simp [Function.update_apply] <;> omega

theorem lfABlock_iends {σ : State} {r : Set ℤ} {W sN sO p2 : ℕ}
    (l13 : σ.loc 13 = W) (l14 : σ.loc 14 = p2) (l20 : σ.loc 20 = sN) (l21 : σ.loc 21 = sO)
    (hP2 : ∀ t < W, σ.mem (p2+t) = ((2^t : ℕ) : ℤ))
    (hlN : ∀ t < W, (sN+t : ℤ) ∈ r) (hlO : ∀ t < W, (sO+t : ℤ) ∈ r)
    (hlP : ∀ t < W, (p2+t : ℤ) ∈ r)
    (hsN : ∀ t < W, sN+t < lim.space) (hsO : ∀ t < W, sO+t < lim.space)
    (hsP : ∀ t < W, p2+t < lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hjW : (W : ℤ) ≤ lim.word) (hw64 : 64 ≤ lim.word)
    (hmask : ((2^W : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d lfABlock σ r (70*W+60) fun σ' r' =>
      σ'.mem = σ.mem ∧ r' = r ∧ σ'.loc 23 = lfASumN σ.mem sN W ∧
      σ'.loc 24 = lfASumO σ.mem sO W ∧ σ'.loc 25 = lfASumM σ.mem sN W ∧
      ∀ y, (y < 23 ∨ 30 ≤ y) → σ'.loc y = σ.loc y := by
  unfold lfABlock
  refine IEnds.setAtThen' 0 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) (reads_reg rfl)
    (by simp [Expr.cost]) ?_
  refine IEnds.setAtThen' 0 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) (reads_reg rfl)
    (by simp [Expr.cost]) ?_
  refine IEnds.setAtThen' 0 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) (reads_reg rfl)
    (by simp [Expr.cost]) ?_
  have key := IEnds.readLoop (lim := lim) (P := P) (d := d)
    (σ := ⟨Function.update (Function.update (Function.update σ.loc 23 0) 24 0) 25 0, σ.mem⟩)
    (r := r) (i := 26) (kr := 13) (body := lfABody) (n := W) (Tb := 60) (T := W*(1+60+7)+6)
    (fun j L => L 23 = lfASumN σ.mem sN j ∧ L 24 = lfASumO σ.mem sO j ∧
      L 25 = lfASumM σ.mem sN j ∧ ∀ y, (y < 23 ∨ 30 ≤ y) → L y = σ.loc y)
    (by norm_num) ?_ ?_ ?_ (by omega) ?_ (le_refl _)
  · refine key.mono (by simp [Expr.cost]; omega) ?_
    rintro σ' r' ⟨hm, hr, hi, h23, h24, h25, hfr⟩
    exact ⟨hm, hr, h23, h24, h25, hfr⟩
  · rintro j L v ⟨h1, h2, h3, h4⟩
    refine ⟨by simpa using h1, by simpa using h2, by simpa using h3, fun y hy => ?_⟩
    simp only [Function.update_apply]
    split_ifs with h
    · omega
    · exact h4 y hy
  · rintro j L ⟨-, -, -, h4⟩
    rw [h4 13 (by omega), l13]
  · simp [lfASumN, lfASumO, lfASumM]
    intro y hy
    simp only [Function.update_apply]
    split_ifs <;> first | omega | rfl
  · intro j hj σ' hm hj26 ⟨h1, h2, h3, h4⟩
    have l13' : σ'.loc 13 = W := by rw [h4 13 (by omega), l13]
    have e14 : σ'.loc 14 = p2 := by rw [h4 14 (by omega), l14]
    have e20 : σ'.loc 20 = sN := by rw [h4 20 (by omega), l20]
    have e21 : σ'.loc 21 = sO := by rw [h4 21 (by omega), l21]
    have := lfABody_iends (P := P) (d := d) (σ := σ') (r := r) (W := W) (sN := sN) (sO := sO)
      (p2 := p2) (j := j) l13' e14 e20 e21 hj26 hj (by rw [hm]; exact hP2 j hj)
      (hlN j hj) (hlO j hj) (hlP j hj) (hsN j hj) (hsO j hj) (hsP j hj) hsw hjW hw64 hmask
      (n := σ'.loc 23) (m := σ'.loc 25) (o := σ'.loc 24)
      (by rw [h1, hm]) (by rw [h3, hm]) (by rw [h2, hm]) rfl rfl rfl
    refine this.mono (by omega) ?_
    rintro σ'' r'' ⟨hm', hr', hj', h1', h2', h3', hfr'⟩
    refine ⟨by rw [hm', hm], hr', hj', by rw [h1', hm], by rw [h2', hm], by rw [h3', hm], fun y hy => ?_⟩
    rw [hfr' y hy, h4 y hy]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRawFillLeafBound` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Raw fill leaf: the size bound `4^W ≤ polyBound 24 11`
-/

set_option linter.unusedSimpArgs false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem l2wbvf_outer_le (x : OracleInst) (hp : 0 < x.p) : outer x hp ≤ 10*mid x hp+1 := by
  have := l2wb_ceil_le (mid x hp)
  unfold outer; omega

theorem l2wbvf_pow_W_le (x : OracleInst) (hp : 0 < x.p) (pars : List ℕ)
    (hpars : pars = foldedScratchOracleTask.pars x) :
    4^(mid x hp+outer x hp) ≤ polyBound 24 11 pars := by
  subst hpars
  have h1 := l2wb_pow_mid_le x hp
  have hprod := l2wb_pars_prod x
  have hPi : 4*(x.s*x.p)+1 ≤ 4*((foldedScratchOracleTask.pars x).map (·+1)).prod := by
    rw [hprod]
    have h3 : x.s*x.p+1 ≤ (x.s+1)*(x.p+1) := by nlinarith [Nat.zero_le x.s, Nat.zero_le x.p]
    have h4 : (x.s+1)*(x.p+1) ≤ (x.n+1)*((x.U+1)*((x.s+1)*((x.p+1)*1))) := by
      have : 1 ≤ (x.n+1)*(x.U+1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
      calc (x.s+1)*(x.p+1) = 1*((x.s+1)*(x.p+1)) := by ring
        _ ≤ ((x.n+1)*(x.U+1))*((x.s+1)*(x.p+1)) := Nat.mul_le_mul_right _ this
        _ = _ := by ring
    omega
  have hW : mid x hp+outer x hp ≤ 11*mid x hp+1 := by have := l2wbvf_outer_le x hp; omega
  calc 4^(mid x hp+outer x hp) ≤ 4^(11*mid x hp+1) := Nat.pow_le_pow_right (by norm_num) hW
    _ = 4*(4^(mid x hp))^11 := by rw [pow_succ, ← pow_mul, mul_comm 11]; ring
    _ ≤ 4*(4*((foldedScratchOracleTask.pars x).map (·+1)).prod)^11 := by
        gcongr; omega
    _ = polyBound 24 11 (foldedScratchOracleTask.pars x) := by
        unfold polyBound; rw [mul_pow]; norm_num; ring

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRawFillPrepCode` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# F2: the prep tables, code

Library (relative to `base`): `0 main, 1 pw, 2 bits, 3 cmp, 4 rows`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- `[nv, pw, dst, W, M]`: for `nv < 2^W` (else nothing): the set bits of `nv` below `W`
(descending) at `dst[0..M)`, the clear ones at `dst[M..W)`; both capped; `dst[0..W)` is zeroed
first. `pw` holds `2^t` for `t ≤ W`. -/
def l2f2CmpBody : Stmt :=
  Stmt.for 7 (v 3) (.store (v 2 +' v 7) (k 0)) ;;
  .set 5 (k 0) ;;
  .set 6 (v 4) ;;
  .ite (v 0 <' M (v 1 +' v 3))
    (Stmt.for 7 (v 3) (
      .set 8 (v 3 -' v 7 -' k 1) ;;
      .set 9 (M (v 1 +' v 8)) ;;
      .ite (v 0 <' v 9)
        (.ite (v 6 <' v 3) (.store (v 2 +' v 6) (v 8) ;; .set 6 (v 6 +' k 1)) .skip)
        (.set 0 (v 0 -' v 9) ;;
          .ite (v 5 <' v 4) (.store (v 2 +' v 5) (v 8) ;; .set 5 (v 5 +' k 1)) .skip)))
    .skip ;;
  .set 0 (k 0)

/-- `[rp, rc, rg, W, pw, cn, co]`: the region rows `[sites bits, capN, capO]`. -/
def l2f2RowsBody (pBits : ℕ) : Stmt :=
  Stmt.for 7 (v 1) (
    .set 8 (v 2 +' v 7 *' (v 3 +' k 2)) ;;
    .set 9 (M (v 0 +' k 3 *' v 7)) ;;
    .call pBits [v 9, v 4, v 8, v 3] 10 ;;
    .store (v 8 +' v 3) (M (v 0 +' k 3 *' v 7 +' v 5)) ;;
    .store (v 8 +' v 3 +' k 1) (M (v 0 +' k 3 *' v 7 +' v 6))) ;;
  .set 0 (k 0)

/-- `[lay, M, k, w, i, j, mL, mR, g] ↦ g`. -/
def l2f2MainBody (pPw pBits pCmp pRows : ℕ) : Stmt :=
  .set 9 (v 1 +' v 2) ;;
  .set 10 (M (v 0 +' k 10)) ;;
  .set 11 (M (v 10 +' k 12)) ;;
  .set 12 (M (v 11 +' k 2)) ;;
  .set 13 (M (v 11 +' k 3)) ;;
  .set 14 (M (v 11 +' k 4)) ;;
  .set 15 (M (v 11 +' k 5)) ;;
  .set 16 (v 8 +' k 6) ;;
  .set 17 (v 16 +' v 9 +' k 1) ;;
  .set 18 (v 17 +' v 9) ;;
  .set 19 (v 18 +' v 9) ;;
  .set 20 (v 19 +' v 1 +' v 1) ;;
  .call pPw [v 16, v 9] 30 ;;
  .ite (v 3 =' k 1)
    (.set 21 (v 7) ;; .set 22 (v 6) ;; .set 23 (k 2) ;; .set 24 (k 1))
    (.set 21 (v 6) ;; .set 22 (v 7) ;; .set 23 (k 1) ;; .set 24 (k 2)) ;;
  .call pCmp [v 21, v 16, v 17, v 9, v 1] 30 ;;
  .call pCmp [v 22, v 16, v 18, v 9, v 1] 30 ;;
  .call pBits [M (v 12 +' v 4), v 16, v 19, v 1] 30 ;;
  .call pBits [M (v 13 +' v 5), v 16, v 19 +' v 1, v 1] 30 ;;
  .call pRows [v 15, v 14, v 20, v 9, v 16, v 23, v 24] 30 ;;
  .store (v 8) (v 16) ;;
  .store (v 8 +' k 1) (v 17) ;;
  .store (v 8 +' k 2) (v 18) ;;
  .store (v 8 +' k 3) (v 19) ;;
  .store (v 8 +' k 4) (v 20) ;;
  .store (v 8 +' k 5) (v 14) ;;
  .set 0 (v 8)

/-- The library at `base`. -/
def l2f2Lib (base : ℕ) : Program :=
  [l2f2MainBody (base+1) (base+2) (base+3) (base+4), l2gPwBody, l2gBitsBody, l2f2CmpBody,
    l2f2RowsBody (base+2)]

end

end Frontier
end APSPResearch

end

-- ported by pkg/scripts/port.py

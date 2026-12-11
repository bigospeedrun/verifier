import Submission.M100
import Submission.M128
import Submission.M129
import Submission.M131
import Submission.M133
import Submission.M136
import Submission.M140
import Submission.M142
import Submission.M144
import Submission.M145
import Submission.M146
import Submission.M148
import Submission.M149
import Submission.M4
import Submission.M6
import Submission.M89
import Submission.M91
import Submission.M92
import Submission.M93
import Submission.M94
import Submission.M97
import Submission.M99

set_option autoImplicit true
set_option maxHeartbeats 800000

/-! ### merged from `FrontierH2_Q3_OwnersIncKQc` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `incid`, I1 `iroute`: the query code and the zeroing loop

**Status note (incid natives i1/i2/i3).** Superseded: see the status note at the top of `FrontierH2_Q3_OwnersIncKAsm`.
This file holds `qcode` + `nikQc_imeets` (`Σ letter_j 5^j`).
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

/-- `qcode(qa, n)`: `Σ_j mem[qa+j]·5^j`. Registers `0 qa, 1 n, 2 t, 3 acc, 4 x, 5 pw, 6 tmp`. -/
def h2q3nikQcBody : List Sm :=
  [.ld 4 (v 0 +' v 2), .set 6 (v 4 *' v 5), .set 3 (v 3 +' v 6), .set 5 (v 5 *' k 5)]
def h2q3nikQc : Stmt :=
  smStmt [.set 3 (k 0), .set 5 (k 1)] ;; (Stmt.for 2 (v 1) (smStmt h2q3nikQcBody) ;;
    smStmt [.set 0 (v 3)])

/-- The partial code of the first `j` letters. -/
def nikQcSum (f : ℕ → ℕ) (j : ℕ) : ℕ := ∑ i ∈ Finset.range j, f i * 5^i

section

variable {lim : Limits} {P : Program} {d : ℕ} (E : SmEnv)

theorem nikQc_iter (qa n : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) :
    ∀ j ≤ n, (smIter E h2q3nikQcBody 2 (smRun E [.set 3 (k 0), .set 5 (k 1)] (m3init [qa, n] μ r0)) j).ρ 0 = qa ∧
      (smIter E h2q3nikQcBody 2 (smRun E [.set 3 (k 0), .set 5 (k 1)] (m3init [qa, n] μ r0)) j).ρ 1 = n ∧
      (smIter E h2q3nikQcBody 2 (smRun E [.set 3 (k 0), .set 5 (k 1)] (m3init [qa, n] μ r0)) j).ρ 2 = j ∧
      (smIter E h2q3nikQcBody 2 (smRun E [.set 3 (k 0), .set 5 (k 1)] (m3init [qa, n] μ r0)) j).ρ 3 =
        nikQcSum (fun i => (μ (qa+i)).toNat) j ∧
      (smIter E h2q3nikQcBody 2 (smRun E [.set 3 (k 0), .set 5 (k 1)] (m3init [qa, n] μ r0)) j).ρ 5 = 5^j ∧
      (smIter E h2q3nikQcBody 2 (smRun E [.set 3 (k 0), .set 5 (k 1)] (m3init [qa, n] μ r0)) j).μ = μ ∧
      (smIter E h2q3nikQcBody 2 (smRun E [.set 3 (k 0), .set 5 (k 1)] (m3init [qa, n] μ r0)) j).r = r0 := by
  intro j
  induction j with
  | zero =>
    intro _
    simp [smIter, smRun, m3init, Sm.step, slEv, nikQcSum, Function.update_apply]
  | succ j ih =>
    intro hj
    obtain ⟨h0, h1, h2, h3, h5, hm, hr⟩ := ih (by omega)
    simp only [smIter]
    generalize smIter E h2q3nikQcBody 2 (smRun E [.set 3 (k 0), .set 5 (k 1)] (m3init [qa, n] μ r0)) j = s at *
    simp only [smRun, h2q3nikQcBody, Sm.step, slEv, Function.update_apply, h0, h1, h2, h3, h5, hm, hr]
    simp [nikQcSum, Finset.sum_range_succ, pow_succ]

theorem nikQcSum_lt (f : ℕ → ℕ) (hf : ∀ i, f i ≤ 4) : ∀ j, nikQcSum f j < 5^j
  | 0 => by simp [nikQcSum]
  | j+1 => by
    have := nikQcSum_lt f hf j
    have h := hf j
    simp only [nikQcSum, Finset.sum_range_succ] at this ⊢
    have : f j * 5^j ≤ 4*5^j := Nat.mul_le_mul_right _ h
    rw [pow_succ]; omega

theorem nikQc_cost (qa n : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) :
    m3cost E [.set 3 (k 0), .set 5 (k 1)] h2q3nikQcBody [.set 0 (v 3)] 2 (v 1) n (m3init [qa, n] μ r0)
      ≤ 60*n+60 := by
  unfold m3cost
  simp [smCost, Sm.cost, Expr.cost, h2q3nikQcBody, Finset.sum_const]
  omega

include E in
theorem nikQc_imeets {B p : ℕ} (hB : (B : ℤ) ≤ lim.word) (hp : P[p]? = some h2q3nikQc)
    (qa n : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (hw : 5^(n+1) ≤ B) (hq : qa+n ≤ B)
    (hl : ∀ i < n, 0 ≤ μ (qa+i) ∧ (μ (qa+i)).toNat ≤ 4 ∧ ((qa+i : ℕ) : ℤ) ∈ r0 ∧ qa+i < lim.space)
    (hn : (n : ℤ) ≤ lim.word) :
    IMeets lim P p d [(qa : ℤ),(n : ℤ)] μ r0 (60*n+60)
      fun ret μ' r' => ret = ((nikQcSum (fun i => (μ (qa+i)).toNat) n : ℕ) : ℤ) ∧ μ' = μ ∧ r0 ⊆ r' := by
  have hit := nikQc_iter E qa n μ r0
  have hp5 : 1 ≤ 5^(n+1) := Nat.one_le_pow _ _ (by omega)
  have hf : ∀ i, (fun i => (μ (qa+i)).toNat) i ≤ 4 ∨ n ≤ i := by
    intro i; by_cases h : i < n
    · left; exact (hl i h).2.1
    · right; omega
  have h5 : ∀ j ≤ n, 5^j ≤ 5^n := fun j hj => Nat.pow_le_pow_right (by omega) hj
  have h5' : 5^(n+1) = 5*5^n := by ring
  have hlt : ∀ j ≤ n, nikQcSum (fun i => (μ (qa+i)).toNat) j < 5^j := by
    intro j hj
    induction j with
    | zero => simp [nikQcSum]
    | succ j ih =>
      have := ih (by omega)
      have h := (hl j (by omega)).2.1
      simp only [nikQcSum, Finset.sum_range_succ] at this ⊢
      have : (μ (qa+j)).toNat * 5^j ≤ 4*5^j := Nat.mul_le_mul_right _ h
      rw [pow_succ]; omega
  refine (m3proc3_imeets (d := d) E hB [.set 3 (k 0), .set 5 (k 1)] [.set 0 (v 3)] h2q3nikQcBody 2 (v 1) n
    [qa, n] μ r0 hp ?_ ?_ ?_ ?_ ?_ hn).mono (nikQc_cost E qa n μ r0) ?_
  · simp only [smOk, Sm.ok, Sm.step, slRok, slEv, and_true]
    omega
  · simp [h2q3nikQcBody, Sm.dest]
  · intro j hj
    obtain ⟨h0, h1, h2, h3, h5, hm, hr⟩ := hit j hj
    generalize smIter E h2q3nikQcBody 2 (smRun E [.set 3 (k 0), .set 5 (k 1)] (m3init [qa, n] μ r0)) j = s at *
    simp only [slRok, slEv, h1]; exact ⟨trivial, trivial⟩
  · intro j hj
    obtain ⟨h0, h1, h2, h3, h5, hm, hr⟩ := hit j hj.le
    generalize smIter E h2q3nikQcBody 2 (smRun E [.set 3 (k 0), .set 5 (k 1)] (m3init [qa, n] μ r0)) j = s at *
    obtain ⟨c0, c1, c2, c3⟩ := hl j hj
    have l1 := hlt j hj.le
    have p1 : 5^j ≤ 5^n := Nat.pow_le_pow_right (by omega) hj.le
    have p2 : 5^(j+1) ≤ 5^n*5 := by rw [pow_succ]; omega
    have : (μ (qa+j)).toNat * 5^j ≤ 4*5^j := Nat.mul_le_mul_right _ c1
    simp only [smOk, h2q3nikQcBody, Sm.ok, Sm.step, slRok, slEv, h0, h1, h2, h3, h5, hm, hr,
      Function.update_apply, and_true, Int.toNat_natCast]
    simp
    have p5 : 5 ≤ 5^(n+1) := by
      calc 5 = 5^1 := by norm_num
        _ ≤ 5^(n+1) := Nat.pow_le_pow_right (by omega) (by omega)
    have e5 : 5^(n+1) = 5*5^n := by ring
    have c2' : ((qa : ℤ) + (j : ℤ)) ∈ r0 := by exact_mod_cast c2
    refine ⟨⟨by omega, c3, c2', c0⟩, by omega, by omega, by omega, by nlinarith⟩
  · trivial
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    obtain ⟨h0, h1', h2', h3', h5', hm, hr⟩ := hit n le_rfl
    unfold m3fin at h1 h2 h3
    generalize smIter E h2q3nikQcBody 2 (smRun E [.set 3 (k 0), .set 5 (k 1)] (m3init [qa, n] μ r0)) n = s at *
    simp only [smRun, Sm.step, slEv, Function.update_apply] at h1 h2 h3
    refine ⟨?_, ?_, ?_⟩
    · rw [h1]; simp [h3']
    · rw [h2]; exact hm
    · rw [← hr]; exact h3

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersIncKRMath` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `incid`, I1 `iroute`: the math of `route2`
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

theorem nikMask_eq_mask {n : ℕ} (s : Finset (Fin n)) (f : ℕ → ℤ) (d : ℕ)
    (h : ∀ j : Fin n, j ∈ s ↔ f j.val = (d : ℤ)) : nikMkSum f d n = h2Q3Mask s := by
  unfold nikMkSum h2Q3Mask
  rw [← Fin.sum_univ_eq_sum_range (fun i => if f i = (d : ℤ) then 2^i else 0) n]
  calc ∑ i : Fin n, (if f i.val = (d : ℤ) then 2^i.val else 0)
      = ∑ i : Fin n, (if i ∈ s then 2^i.val else 0) :=
        Finset.sum_congr rfl fun i _ => by simp [h i]
    _ = ∑ i ∈ s, 2^i.val := by
        rw [← Finset.sum_filter]; congr 1; ext i; simp

theorem nikShData_of_ctx {U : UnitSpec} {A : UnitAct U} {ρ : Fin (U.L+1) → ℕ} {μ : ℕ → ℤ}
    {r : Set ℤ} {u top : ℕ} (hC : H2Q3SCtxAt U A ρ μ r u top) :
    NikShData μ r u U.n U.L A.j (h2q3sExt ρ) (h2q3sExt A.w) := by
  obtain ⟨catJ, hn, -, hL, hj, -, hspan, -, hcell, -⟩ := h2q3sCtx_facts hC
  have hW : h2Q3SCtxW U.L = 11 + 3*(U.L+1) := rfl
  refine ⟨hn, hL, hj, fun dd hdd => ?_, fun dd hdd => ?_, ?_, ?_, ?_, fun dd hdd => ?_, fun dd hdd => ?_⟩
  · have hd : dd < U.L+1 := by omega
    have := (hcell dd hd).1
    rw [show u+11+dd = u+dd+11 by ring, this]; simp [h2q3sExt, hd]
  · have hd : dd < U.L+1 := by omega
    have := (hcell dd hd).2
    rw [show u+12+U.L+dd = u+(U.L+12)+dd by ring, this]; simp [h2q3sExt, hd]
  · simpa using hspan 0 (by omega)
  · simpa using hspan 2 (by omega)
  · simpa using hspan 3 (by omega)
  · have := hspan (11+dd) (by omega)
    rwa [show u+11+dd = u+(11+dd) by ring]
  · have := hspan (12+U.L+dd) (by omega)
    rwa [show u+12+U.L+dd = u+(12+U.L+dd) by ring]

theorem nikBadSum_eq {U : UnitSpec} {A : UnitAct U} {ρ : Fin (U.L+1) → ℕ} {μ : ℕ → ℤ}
    {r : Set ℤ} {qa qtop : ℕ} (q : Word U.n) (hQ : H2Q3NQAt U q μ r qa qtop) (X : ℕ) :
    ∑ dd ∈ Finset.range (U.L+1), nikBad X U.n A.j (h2q3sExt ρ) (h2q3sExt A.w)
        (fun i => μ (qa+U.n+i)) dd =
      ∑ dd ∈ Finset.range (U.L+1), h2q3sBad h2q3sG0 X 0 0 U.n A.j 1 1 (h2q3sExt ρ) (h2q3sExt A.w)
        (h2q3sExt (fun d => h2Q3Mask (U.shell q d))) dd := by
  refine Finset.sum_congr rfl fun dd hdd => ?_
  have hd : dd < U.L+1 := Finset.mem_range.mp hdd
  unfold nikBad
  have hm : nikMkSum (fun i => μ (qa+U.n+i)) dd U.n = h2Q3Mask (U.shell q ⟨dd, hd⟩) :=
    nikMask_eq_mask _ _ _ fun j => by
      rw [hQ.2.2 j ⟨dd, hd⟩]
  unfold h2q3sBad
  simp only [hm]
  have e : h2q3sExt (fun d => h2Q3Mask (U.shell q d)) dd = h2Q3Mask (U.shell q ⟨dd, hd⟩) := by
    simp [h2q3sExt, hd]
  rw [e]

theorem nikQcSum_eq_code {n : ℕ} (q : Word n) (μ : ℕ → ℤ) (qa : ℕ)
    (h : ∀ j : Fin n, μ (qa+j.val) = (h2QLetter (q j) : ℤ)) :
    nikQcSum (fun i => (μ (qa+i)).toNat) n = h2Q3WordCode q := by
  unfold nikQcSum h2Q3WordCode
  rw [← Fin.sum_univ_eq_sum_range (fun i => (μ (qa+i)).toNat * 5^i) n]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h j]; simp

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersIncKRoute` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `incid`, I1 `iroute`: the route test `route2(u, qa, p, qc, X)`

`1` iff the word of code `X` is routed (`RouteOK`), from the context at `u`, the query data at
`qa` (code `qc`) and the prefix index `p`.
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

/-- Registers `0 u, 1 qa, 2 p, 3 qc, 4 X, 5 n, 6 L, 7 catJ, 8 mask, 9 s0, 10 s1, 11 sh, 12 res`. -/
def h2q3nikRoute (c0 c1 sh : ℕ) : List Sm :=
  [.ld 5 (v 0), .ld 6 (v 0 +' k 2), .ld 7 (v 0 +' k 4), .ld 8 (v 7 +' v 2 *' (v 6 +' k 2)),
   .call c0 [v 4, k 0, v 8, k 0, v 5] 9, .call c1 [v 3, v 4, k 0, k 0, v 5] 10,
   .call sh [v 0, v 1, v 4] 11, .set 12 (k 1), .cset (.lt (k 0) (v 9)) 12 (k 0),
   .cset (.lt (k 0) (v 10)) 12 (k 0), .cset (.lt (k 0) (v 11)) 12 (k 0), .set 0 (v 12)]

/-- The shell count read from the memory. -/
def nikShVal (u qa X : ℕ) (μ : ℕ → ℤ) : ℕ :=
  ∑ dd ∈ Finset.range ((μ (u+2)).toNat+1), nikBad X (μ u).toNat (μ (u+3)).toNat
    (fun e => (μ (u+11+e)).toNat) (fun e => (μ (u+12+(μ (u+2)).toNat+e)).toNat)
    (fun i => μ (qa+(μ u).toNat+i)) dd

/-- The call oracles of `route2` (`n`, `L` fix the shell clock). -/
def nikErt (c0 c1 sh n L : ℕ) : SmEnv where
  O := fun p args μ =>
    if p = c0 then h2q3sS h2q3sG0 (args.getD 0 0) 0 (args.getD 2 0) 0 (args.getD 4 0)
    else if p = c1 then h2q3sS h2q3sG1 (args.getD 0 0) (args.getD 1 0) 0 0 (args.getD 4 0)
    else if p = sh then nikShVal (args.getD 0 0) (args.getD 1 0) (args.getD 2 0) μ else 0
  Mf := fun _ _ μ => μ
  Rf := fun _ _ r => r
  Tc := fun p _ => if p = sh then 1000*((n+1)*(L+2)) else 700*(n+1)

theorem NikShData.mono {μ : ℕ → ℤ} {r0 r1 : Set ℤ} {u n L lo : ℕ} {R W : ℕ → ℕ}
    (h : NikShData μ r0 u n L lo R W) (hr : r0 ⊆ r1) : NikShData μ r1 u n L lo R W :=
  ⟨h.hn, h.hL, h.hj, h.hR, h.hW, hr h.lu, hr h.lu2, hr h.lu3, fun dd hd => hr (h.lR dd hd),
    fun dd hd => hr (h.lW dd hd)⟩

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersIncKWIter2` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `incid`, I1 `iroute`: the main procedure (route test inlined: depth) and its loop invariant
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

/-- Registers `0 u,1 qa,2 sl,3 len,4 p,5 ws,6 out, 7 n, 8 qc, 9 5^n, 10 zero, 11 t, 12 code,
13 mark, 14 route, 15 ok, 16 k, 17..19 addresses, 21 L, 22 catJ, 23 mask, 24 s0, 25 s1, 26 shells`. -/
def h2q3nikMainPre (pQ pW pZ : ℕ) : List Sm :=
  [.ld 7 (v 0), .call pQ [v 1, v 7] 8, .call pW [v 7] 9, .call pZ [v 5, v 9] 10, .set 16 (k 0)]
/-- The inlined route test of the word of code `v 12`. -/
def h2q3nikBlk (c0 c1 sh : ℕ) : List Sm :=
  [.ld 21 (v 0 +' k 2), .ld 22 (v 0 +' k 4), .ld 23 (v 22 +' v 4 *' (v 21 +' k 2)),
   .call c0 [v 12, k 0, v 23, k 0, v 7] 24, .call c1 [v 8, v 12, k 0, k 0, v 7] 25,
   .call sh [v 0, v 1, v 12] 26, .set 14 (k 1), .cset (.lt (k 0) (v 24)) 14 (k 0),
   .cset (.lt (k 0) (v 25)) 14 (k 0), .cset (.lt (k 0) (v 26)) 14 (k 0)]
def h2q3nikMainHead : List Sm := [.ld 12 (v 2 +' v 11), .ld 13 (v 5 +' v 12)]
def h2q3nikMainRest : List Sm :=
  [.set 15 (v 14), .cset (.lt (k 0) (v 13)) 15 (k 0), .set 17 (v 6 +' v 16 *' k 2),
   .set 18 (v 17 +' k 1), .set 19 (v 5 +' v 12), .cset (.eq (v 15) (k 0)) 17 (v 19),
   .cset (.eq (v 15) (k 0)) 18 (v 19), .st (v 17) (v 4), .st (v 18) (v 12), .st (v 19) (k 1),
   .set 16 (v 16 +' v 15)]
def h2q3nikMainBody (c0 c1 sh : ℕ) : List Sm :=
  h2q3nikMainHead ++ h2q3nikBlk c0 c1 sh ++ h2q3nikMainRest
def h2q3nikMainPost : List Sm := [.set 0 (v 16)]
def h2q3nikMain (pQ pW pZ c0 c1 sh : ℕ) : Stmt :=
  smStmt (h2q3nikMainPre pQ pW pZ) ;; (Stmt.for 11 (v 3) (smStmt (h2q3nikMainBody c0 c1 sh)) ;;
    smStmt h2q3nikMainPost)

/-- The call oracles of the main procedure (`n`, `L` fix the shell clock). -/
def nikEmain (pQ pW pZ c0 c1 sh n L : ℕ) : SmEnv where
  O := fun p args μ =>
    if p = pQ then nikQcSum (fun i => (μ (args.getD 0 0+i)).toNat) (args.getD 1 0)
    else if p = pW then 5^(args.getD 0 0)
    else if p = pZ then args.getD 0 0
    else if p = c0 then h2q3sS h2q3sG0 (args.getD 0 0) 0 (args.getD 2 0) 0 (args.getD 4 0)
    else if p = c1 then h2q3sS h2q3sG1 (args.getD 0 0) (args.getD 1 0) 0 0 (args.getD 4 0)
    else if p = sh then nikShVal (args.getD 0 0) (args.getD 1 0) (args.getD 2 0) μ else 0
  Mf := fun p args μ => if p = pZ then m3zeroMem μ (args.getD 0 0) (args.getD 1 0) else μ
  Rf := fun p args r => if p = pZ then r ∪ m3cells (args.getD 0 0) (args.getD 1 0) else r
  Tc := fun p args => if p = pQ then 60*(args.getD 1 0)+60 else if p = pW then 30*(args.getD 0 0)+30
    else if p = pZ then 13*(args.getD 1 0)+6 else if p = sh then 1000*((n+1)*(L+2))
    else 700*(n+1)

/-- The six call addresses are pairwise distinct. -/
structure NikDis (pQ pW pZ c0 c1 sh : ℕ) : Prop where
  qw : pQ ≠ pW
  qz : pQ ≠ pZ
  q0 : pQ ≠ c0
  q1 : pQ ≠ c1
  qs : pQ ≠ sh
  wz : pW ≠ pZ
  w0 : pW ≠ c0
  w1 : pW ≠ c1
  ws : pW ≠ sh
  z0 : pZ ≠ c0
  z1 : pZ ≠ c1
  zs : pZ ≠ sh
  c01 : c0 ≠ c1
  c0s : c0 ≠ sh
  c1s : c1 ≠ sh

/-- The inlined route test computes `Rk` of the word of code `v 12` (and only touches `14`,
`20..26`). -/
def NikBlk {n : ℕ} (E : SmEnv) (c0 c1 sh u qa pp qc ws : ℕ) (μ : ℕ → ℤ) (r : Set ℤ) (S : List (Word n))
    (Rk : Word n → Prop) : Prop :=
  ∀ s : SlSt, s.ρ 0 = u → s.ρ 1 = qa → s.ρ 4 = pp → s.ρ 7 = n → s.ρ 8 = qc →
    (∀ z, z < ws → s.μ z = μ z) → r ⊆ s.r → ∀ ω ∈ S, s.ρ 12 = h2Q3WordCode ω →
    (smRun E (h2q3nikBlk c0 c1 sh) s).ρ 14 = (by classical exact if Rk ω then 1 else 0) ∧
    (∀ x, x ≠ 14 → (x < 20 ∨ 26 < x) → (smRun E (h2q3nikBlk c0 c1 sh) s).ρ x = s.ρ x) ∧
    (smRun E (h2q3nikBlk c0 c1 sh) s).μ = s.μ ∧ (smRun E (h2q3nikBlk c0 c1 sh) s).r = s.r

section

variable (pQ pW pZ c0 c1 sh nn LL : ℕ)

/-- The state after the prelude. -/
def nikMS0 (u qa sl len p ws out : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) : SlSt :=
  smRun (nikEmain pQ pW pZ c0 c1 sh nn LL) (h2q3nikMainPre pQ pW pZ) (m3init [u, qa, sl, len, p, ws, out] μ r0)

/-- The state after `j` loop rounds. -/
def nikMIt (pQ pW pZ c0 c1 sh nn LL : ℕ) (u qa sl len p ws out : ℕ) (μ : ℕ → ℤ)
    (r0 : Set ℤ) (j : ℕ) : SlSt :=
  smIter (nikEmain pQ pW pZ c0 c1 sh nn LL) (h2q3nikMainBody c0 c1 sh) 11
    (nikMS0 pQ pW pZ c0 c1 sh nn LL u qa sl len p ws out μ r0) j

theorem nikMain_pre (hd : NikDis pQ pW pZ c0 c1 sh) (u qa sl len p ws out n : ℕ)
    (μ : ℕ → ℤ) (r0 : Set ℤ) (hn : μ u = n) :
    let s := nikMS0 pQ pW pZ c0 c1 sh nn LL u qa sl len p ws out μ r0
    s.ρ 0 = u ∧ s.ρ 1 = qa ∧ s.ρ 2 = sl ∧ s.ρ 3 = len ∧ s.ρ 4 = p ∧ s.ρ 5 = ws ∧ s.ρ 6 = out ∧
    s.ρ 7 = n ∧ s.ρ 8 = nikQcSum (fun i => (μ (qa+i)).toNat) n ∧ s.ρ 9 = 5^n ∧ s.ρ 16 = 0 ∧
    s.μ = m3zeroMem μ ws (5^n) ∧ s.r = r0 ∪ m3cells ws (5^n) := by
  simp [nikMS0, h2q3nikMainPre, smRun, m3init, Sm.step, slEv, nikEmain, Function.update_apply, hn,
    hd.qw, hd.qz, hd.wz, hd.qw.symm, hd.qz.symm, hd.wz.symm]

open Classical in
theorem nikMain_iter (hd : NikDis pQ pW pZ c0 c1 sh) {n : ℕ} (S : List (Word n)) (Rk : Word n → Prop)
    (u qa sl p ws out : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (hn : μ u = n)
    (hcode : ∀ i (h : i < S.length), μ (sl+i) = (h2Q3WordCode (S[i]'h) : ℤ))
    (hsl : sl+S.length ≤ ws) (hdis : ws+5^n ≤ out)
    (hblk : NikBlk (nikEmain pQ pW pZ c0 c1 sh nn LL) c0 c1 sh u qa p
      (nikQcSum (fun i => (μ (qa+i)).toNat) n) ws μ r0 S Rk)
    (hinj : ∀ a b : Word n, h2Q3WordCode a = h2Q3WordCode b → a = b) :
    ∀ j ≤ S.length, ∀ s, s = nikMIt pQ pW pZ c0 c1 sh nn LL u qa sl S.length p ws out μ r0 j →
      s.ρ 0 = u ∧ s.ρ 1 = qa ∧ s.ρ 2 = sl ∧ s.ρ 3 = S.length ∧ s.ρ 4 = p ∧ s.ρ 5 = ws ∧
      s.ρ 6 = out ∧ s.ρ 7 = n ∧ s.ρ 8 = nikQcSum (fun i => (μ (qa+i)).toNat) n ∧
      s.ρ 9 = 5^n ∧ s.ρ 11 = j ∧ s.ρ 16 = (nikAcc S Rk j).length ∧
      s.μ = nikWMem μ S Rk ws out p j ∧ r0 ⊆ s.r ∧ m3cells ws (5^n) ⊆ s.r ∧
      ∀ z, out ≤ z → z < out + 2*(nikAcc S Rk j).length → ((z : ℕ) : ℤ) ∈ s.r := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h16, hm, hr⟩ :=
    nikMain_pre pQ pW pZ c0 c1 sh nn LL hd u qa sl S.length p ws out n μ r0 hn
  intro j
  induction j with
  | zero =>
    intro _ s hs
    rw [hs]
    simp only [nikMIt, smIter, nikAcc, List.length_nil]
    generalize nikMS0 pQ pW pZ c0 c1 sh nn LL u qa sl S.length p ws out μ r0 = s0 at *
    refine ⟨by simpa using h0, by simpa using h1, by simpa using h2, by simpa using h3,
      by simpa using h4, by simpa using h5, by simpa using h6, by simpa using h7,
      by simpa using h8, by simpa using h9, by simp, by simpa using h16, ?_, ?_, ?_, ?_⟩
    · have z0 : nikAcc S Rk 0 = [] := rfl
      simp only [hm]
      funext z
      simp [m3zeroMem, nikWMem, z0]
      split_ifs <;> first | rfl | omega
    · simp [hr]
    · simp [hr]
    · intro z _ hz; omega
  | succ j ih =>
    intro hj s1 hs1
    rw [hs1]
    have hjl : j < S.length := by omega
    obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g11, g16, gm, gr0, gr1, gr2⟩ := ih (by omega) _ rfl
    obtain ⟨ω, hω⟩ : ∃ ω, S[j]? = some ω := ⟨S[j], by simp [hjl]⟩
    have hωS : S[j] = ω := by simpa [hjl] using hω
    have hcj := hcode j hjl
    rw [hωS] at hcj
    have hlt := h2Q3S_code_lt ω
    have hωS' : ω ∈ S := List.mem_of_getElem? hω
    have hμc : (nikMIt pQ pW pZ c0 c1 sh nn LL u qa sl S.length p ws out μ r0 j).μ (sl+j) =
        (h2Q3WordCode ω : ℤ) := by
      rw [gm]; simp only [nikWMem]
      rw [if_neg (by omega), if_neg (by omega)]; exact hcj
    have hμm : (nikMIt pQ pW pZ c0 c1 sh nn LL u qa sl S.length p ws out μ r0 j).μ (ws+h2Q3WordCode ω) =
        if h2Q3WordCode ω ∈ (S.take j).map h2Q3WordCode then 1 else 0 := by
      rw [gm]; simp only [nikWMem]
      rw [if_pos ⟨by omega, by omega⟩]; simp
    have hmkiff : h2Q3WordCode ω ∈ (S.take j).map h2Q3WordCode ↔ ω ∈ S.take j := by
      constructor
      · intro h
        obtain ⟨ω', h1, h2⟩ := List.mem_map.mp h
        rw [← hinj _ _ h2]; exact h1
      · intro h; exact List.mem_map_of_mem h
    have hagree : ∀ z, z < ws → (nikMIt pQ pW pZ c0 c1 sh nn LL u qa sl S.length p ws out μ r0 j).μ z = μ z := by
      intro z hz
      rw [gm]; simp only [nikWMem]
      rw [if_neg (by omega), if_neg (by omega)]
    simp only [nikMIt, smIter] at *
    generalize nikMS0 pQ pW pZ c0 c1 sh nn LL u qa sl S.length p ws out μ r0 = s0 at *
    generalize smIter (nikEmain pQ pW pZ c0 c1 sh nn LL) (h2q3nikMainBody c0 c1 sh) 11 s0 j = s at *
    -- the head
    have hh : ∀ x, (smRun (nikEmain pQ pW pZ c0 c1 sh nn LL) h2q3nikMainHead s).ρ x =
        if x = 13 then (s.μ (ws + h2Q3WordCode ω)).toNat else if x = 12 then h2Q3WordCode ω else s.ρ x := by
      intro x
      simp [h2q3nikMainHead, smRun, Sm.step, slEv, Function.update_apply, g2, g5, g11, hμc]
    have hhm : (smRun (nikEmain pQ pW pZ c0 c1 sh nn LL) h2q3nikMainHead s).μ = s.μ := by
      simp [h2q3nikMainHead, smRun, Sm.step]
    have hhr : (smRun (nikEmain pQ pW pZ c0 c1 sh nn LL) h2q3nikMainHead s).r = s.r := by
      simp [h2q3nikMainHead, smRun, Sm.step]
    obtain ⟨b14, bo, bm, br⟩ := hblk _ (by rw [hh]; simp [g0]) (by rw [hh]; simp [g1])
      (by rw [hh]; simp [g4]) (by rw [hh]; simp [g7]) (by rw [hh]; simp [g8])
      (by rw [hhm]; exact hagree) (by rw [hhr]; exact gr0) ω hωS' (by rw [hh]; simp)
    simp only [h2q3nikMainBody, smRun_append]
    generalize smRun (nikEmain pQ pW pZ c0 c1 sh nn LL) (h2q3nikBlk c0 c1 sh)
      (smRun (nikEmain pQ pW pZ c0 c1 sh nn LL) h2q3nikMainHead s) = t at *
    have f : ∀ x, x ≠ 14 → (x < 20 ∨ 26 < x) → t.ρ x =
        if x = 13 then (s.μ (ws + h2Q3WordCode ω)).toNat else if x = 12 then h2Q3WordCode ω else s.ρ x := by
      intro x h1 h2; rw [bo x h1 h2, hh]
    have f0 := f 0 (by omega) (by omega)
    have f1 := f 1 (by omega) (by omega)
    have f2 := f 2 (by omega) (by omega)
    have f3 := f 3 (by omega) (by omega)
    have f4 := f 4 (by omega) (by omega)
    have f5 := f 5 (by omega) (by omega)
    have f6 := f 6 (by omega) (by omega)
    have f7 := f 7 (by omega) (by omega)
    have f8 := f 8 (by omega) (by omega)
    have f9 := f 9 (by omega) (by omega)
    have f11 := f 11 (by omega) (by omega)
    have f12 := f 12 (by omega) (by omega)
    have f13 := f 13 (by omega) (by omega)
    have f16 := f 16 (by omega) (by omega)
    simp only [if_true, if_false] at f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f11 f12 f13 f16
    norm_num at f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f11 f12 f13 f16
    by_cases hmk : h2Q3WordCode ω ∈ (S.take j).map h2Q3WordCode <;> by_cases hRk : Rk ω
    · have hsk : ω ∈ S.take j ∨ ¬ Rk ω := Or.inl (hmkiff.mp hmk)
      have hacc := nikAcc_skip S Rk j ω hω hsk
      simp only [hmk, hRk, if_true, if_false, ite_true, ite_false] at hμm b14
      simp [smRun, h2q3nikMainRest, Sm.step, slEv, Cn.b, Function.update_apply, f0, f1, f2, f3, f4, f5, f6, f7,
        f8, f9, f11, f12, f13, f16, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g11, g16, hμm, b14, bm, hhm, br, hhr]
      refine ⟨by rw [hacc], ?_, ?_, ?_, ?_⟩
      · rw [gm]; exact nikW_step_skip1 μ S Rk ws out p j ω hω hsk
      · exact gr0.trans (Set.subset_insert _ _)
      · exact gr1.trans (Set.subset_insert _ _)
      · intro z hz1 hz2
        rw [hacc] at hz2
        exact Or.inr (gr2 z hz1 hz2)
    · have hsk : ω ∈ S.take j ∨ ¬ Rk ω := Or.inl (hmkiff.mp hmk)
      have hacc := nikAcc_skip S Rk j ω hω hsk
      simp only [hmk, hRk, if_true, if_false, ite_true, ite_false] at hμm b14
      simp [smRun, h2q3nikMainRest, Sm.step, slEv, Cn.b, Function.update_apply, f0, f1, f2, f3, f4, f5, f6, f7,
        f8, f9, f11, f12, f13, f16, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g11, g16, hμm, b14, bm, hhm, br, hhr]
      refine ⟨by rw [hacc], ?_, ?_, ?_, ?_⟩
      · rw [gm]; exact nikW_step_skip1 μ S Rk ws out p j ω hω hsk
      · exact gr0.trans (Set.subset_insert _ _)
      · exact gr1.trans (Set.subset_insert _ _)
      · intro z hz1 hz2
        rw [hacc] at hz2
        exact Or.inr (gr2 z hz1 hz2)
    · have hnm : ω ∉ S.take j := fun h => hmk (hmkiff.mpr h)
      have hacc := nikAcc_emit S Rk j ω hω hnm hRk
      simp only [hmk, hRk, if_true, if_false, ite_true, ite_false] at hμm b14
      simp [smRun, h2q3nikMainRest, Sm.step, slEv, Cn.b, Function.update_apply, f0, f1, f2, f3, f4, f5, f6, f7,
        f8, f9, f11, f12, f13, f16, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g11, g16, hμm, b14, bm, hhm, br, hhr]
      have hm2 := nikW_step_emit μ S Rk ws out p j ω hω (fun h => hmk h) hRk hdis
      have e1 : out + (nikAcc S Rk j).length * 2 = out + 2 * (nikAcc S Rk j).length := by ring
      rw [e1]
      refine ⟨by rw [hacc]; simp, ?_, ?_, ?_, ?_⟩
      · rw [gm, ← hm2]
      · exact gr0.trans ((Set.subset_insert _ _).trans ((Set.subset_insert _ _).trans (Set.subset_insert _ _)))
      · exact gr1.trans ((Set.subset_insert _ _).trans ((Set.subset_insert _ _).trans (Set.subset_insert _ _)))
      · intro z hz1 hz2
        rw [hacc] at hz2
        simp only [List.length_append, List.length_singleton] at hz2
        by_cases hz3 : z < out + 2 * (nikAcc S Rk j).length
        · exact Or.inr (Or.inr (Or.inr (gr2 z hz1 hz3)))
        · have : z = out + 2 * (nikAcc S Rk j).length ∨ z = out + 2 * (nikAcc S Rk j).length + 1 := by omega
          rcases this with h | h
          · right; right; left; subst h; push_cast; ring
          · right; left; subst h; push_cast; ring
    · have hsk : ω ∈ S.take j ∨ ¬ Rk ω := Or.inr hRk
      have hacc := nikAcc_skip S Rk j ω hω hsk
      simp only [hmk, hRk, if_true, if_false, ite_true, ite_false] at hμm b14
      simp [smRun, h2q3nikMainRest, Sm.step, slEv, Cn.b, Function.update_apply, f0, f1, f2, f3, f4, f5, f6, f7,
        f8, f9, f11, f12, f13, f16, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g11, g16, hμm, b14, bm, hhm, br, hhr]
      refine ⟨by rw [hacc], ?_, ?_, ?_, ?_⟩
      · rw [gm]; exact nikW_step_skip1 μ S Rk ws out p j ω hω hsk
      · exact gr0.trans (Set.subset_insert _ _)
      · exact gr1.trans (Set.subset_insert _ _)
      · intro z hz1 hz2
        rw [hacc] at hz2
        exact Or.inr (gr2 z hz1 hz2)

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersIncKRouteRun` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `incid`, I1 `iroute`: `route2_imeets`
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

variable {lim : Limits} {P : Program} {B : ℕ}

/-- The shell count of the oracle is the shell sum of the samples. -/
theorem nikShVal_eq {μ : ℕ → ℤ} {r0 : Set ℤ} {u qa X n L lo : ℕ} {R W : ℕ → ℕ}
    (hD : NikShData μ r0 u n L lo R W) :
    nikShVal u qa X μ = ∑ dd ∈ Finset.range (L+1), nikBad X n lo R W (fun i => μ (qa+n+i)) dd := by
  have e1 : (μ (u+2)).toNat = L := by rw [hD.hL]; simp
  have e2 : (μ u).toNat = n := by rw [hD.hn]; simp
  have e3 : (μ (u+3)).toNat = lo := by rw [hD.hj]; simp
  unfold nikShVal
  rw [e1, e2, e3]
  refine Finset.sum_congr rfl fun dd hdd => ?_
  have hd : dd ≤ L := by have := Finset.mem_range.mp hdd; omega
  rw [nikBad_eq, nikBad_eq]
  have r1 : (μ (u+11+dd)).toNat = R dd := by rw [hD.hR dd hd]; simp
  have r2 : (μ (u+12+L+dd)).toNat = W dd := by rw [hD.hW dd hd]; simp
  rw [r1, r2]

theorem nikRoute_imeets {d p c0 c1 sh pSm : ℕ} {U : UnitSpec} {A : UnitAct U} {ρ : Fin (U.L+1) → ℕ}
    {μ : ℕ → ℤ} {r : Set ℤ} {u top qa qtop : ℕ} (pI : A.Pre) (q ω : Word U.n) (hS : Std lim) (hdep : d+3 ≤ lim.depth)
    (hword : ((h2Q3SUnitWord U.n U.L : ℕ) : ℤ) ≤ lim.word)
    (h01 : c0 ≠ c1) (h0s : c0 ≠ sh) (h1s : c1 ≠ sh) (hms : pSm ≠ c0)
    (hC : H2Q3SCtxAt U A ρ μ r u top) (hBnd : H2Q3SBnd U A ρ) (htop : top + 1 ≤ lim.space)
    (hq : H2Q3NQAt U q μ r qa qtop) (hqtop : qtop + 1 ≤ lim.space)
    (hp : P[p]? = some (smStmt (h2q3nikRoute c0 c1 sh)))
    (h0 : P[c0]? = some (h2q3sCntBody h2q3sT0)) (h1 : P[c1]? = some (h2q3sCntBody h2q3sT1))
    (hsm : P[pSm]? = some h2q3nikMask) (hsh : P[sh]? = some (h2q3nikShells pSm c0)) :
    IMeets lim P p d [(u : ℤ),(qa : ℤ),(pI.val : ℤ),(h2Q3WordCode q : ℤ),(h2Q3WordCode ω : ℤ)] μ r
      (3000*((U.n+1)*(U.L+2)))
      fun ret μ' r' => ret = (if A.RouteOK ρ pI q ω then 1 else 0) ∧ μ' = μ ∧ r ⊆ r' := by
  obtain ⟨w5, w2, wn, wbig, wn1, wL, w4⟩ := h2q3s_limFacts hword
  have hsp := hS.space_le
  have h100 := hS.const_le
  obtain ⟨catJ, mn, mh, mL, mj, mcat, hspan, htopc, hcell, hcat⟩ := h2q3sCtx_facts hC
  have hD := nikShData_of_ctx hC
  obtain ⟨pm, pr, ptop⟩ := hcat pI
  have hcq : h2Q3WordCode q < 5^U.n := h2Q3S_code_lt q
  have hcw : h2Q3WordCode ω < 5^U.n := h2Q3S_code_lt ω
  have hmE : h2Q3Mask (A.erased pI) < 2^U.n := h2Q3S_mask_lt _
  have hcnt0 : ∀ d', H2q3sCntAt lim P c0 h2q3sG0 d' U.n := fun d' =>
    h2q3sCntAt_of hS (h2q3sTerm0 hS) w5 w2 wn1 h0
  have hcnt1 : ∀ d', H2q3sCntAt lim P c1 h2q3sG1 d' U.n := fun d' =>
    h2q3sCntAt_of hS (h2q3sTerm1 hS) w5 w2 wn1 h1
  set B := lim.word.toNat with hBdef
  have hB0 : (B : ℤ) = lim.word := Int.toNat_of_nonneg (by omega)
  have hB : (B : ℤ) ≤ lim.word := hB0.le
  have hsB : lim.space ≤ B := by omega
  have hw : 5^(U.n+1) ≤ B := by omega
  suffices h : IMeets lim P p d ([u, qa, pI.val, h2Q3WordCode q, h2Q3WordCode ω].map (fun z : ℕ => (z : ℤ))) μ r
      (3000*((U.n+1)*(U.L+2)))
      fun ret μ' r' => ret = (if A.RouteOK ρ pI q ω then 1 else 0) ∧ μ' = μ ∧ r ⊆ r' from h
  refine IMeets.of_body hp ?_
  rw [← m3init_σ [u, qa, pI.val, h2Q3WordCode q, h2Q3WordCode ω] μ r]
  refine ((smIEnds (nikErt c0 c1 sh U.n U.L) hB (h2q3nikRoute c0 c1 sh)
    (m3init [u, qa, pI.val, h2Q3WordCode q, h2Q3WordCode ω] μ r) r (Set.Subset.refl _) ?_).mono ?_ ?_)
  · simp [smOk, h2q3nikRoute, Sm.ok, Sm.step, slRok, slEv, m3init, Function.update_apply, List.getD, nikErt, Cn.ok, Cn.b,
      mn, mL, mcat, pm, h01, h0s, h1s, h01.symm, h0s.symm, h1s.symm]
    have hCW : h2Q3SCtxW U.L = 11 + 3*(U.L+1) := rfl
    have hr0 : ∀ a, a < 11 + 3*(U.L+1) → ((u+a : ℕ) : ℤ) ∈ r := fun a ha => hspan a (by omega)
    have hqin := hq.1
    obtain ⟨hq1, hq2, hq3⟩ := hq.1
    have hqa : ∀ r1 : Set ℤ, r ⊆ r1 → ∀ i < U.n, qa+U.n+i < lim.space ∧ ((qa+U.n+i : ℕ) : ℤ) ∈ r1 := by
      intro r1 hr1 i hi
      refine ⟨by omega, hr1 ?_⟩
      have := hq3 ((U.n + i : ℕ) : ℤ) (by positivity) (by push_cast; omega)
      convert this using 1
      push_cast; ring
    have hRW : ∀ dd ≤ U.L, h2q3sExt ρ dd ≤ U.n ∧ h2q3sExt A.w dd ≤ U.n := by
      intro dd hdd
      have := hBnd ⟨dd, by omega⟩
      simpa [h2q3sExt, show dd < U.L+1 by omega] using this
    refine ⟨⟨by omega, hr0 0 (by omega)⟩, ⟨⟨by omega, by omega⟩, by omega, by exact_mod_cast hr0 2 (by omega)⟩,
      ⟨⟨by omega, by omega⟩, by omega, by exact_mod_cast hr0 4 (by omega)⟩,
      ⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega, by exact_mod_cast pr⟩,
      ⟨by omega, fun r1 hr1 => ?_⟩, ⟨by omega, fun r1 hr1 => ?_⟩, ⟨by omega, fun r1 hr1 => ?_⟩, by omega⟩
    · have := hcnt0 (d+1) μ r1 (h2Q3WordCode ω) 0 (h2Q3Mask (A.erased pI)) 0 hcw (by positivity) hmE
        (by positivity)
      simp only [Nat.cast_zero] at this
      refine this.mono le_rfl ?_
      rintro ret μ' r' ⟨a, b, c⟩
      exact ⟨a, b, c ▸ hr1⟩
    · have := hcnt1 (d+1) μ r1 (h2Q3WordCode q) (h2Q3WordCode ω) 0 0 hcq hcw (by positivity) (by positivity)
      simp only [Nat.cast_zero] at this
      refine this.mono le_rfl ?_
      rintro ret μ' r' ⟨a, b, c⟩
      exact ⟨a, b, c ▸ hr1⟩
    · have := nikShells_imeets (lim := lim) (P := P) (B := B) pSm c0 hms hB (d+1) u qa (h2Q3WordCode ω) U.n U.L A.j μ r1
        (h2q3sExt ρ) (h2q3sExt A.w) (hD.mono hr1) hsh hsm (hcnt0 (d+2)) (by omega) hcw hw hsB (by omega) hRW
        (hqa r1 hr1) (by omega) (by omega) (by omega)
      rw [← nikShVal_eq hD] at this
      refine this.mono le_rfl ?_
      rintro ret μ' r' ⟨a, b, c⟩
      exact ⟨a, b, hr1.trans c⟩
  · simp [smCost, h2q3nikRoute, Sm.cost, Expr.cost, Cn.cost, Sm.step, m3init, slEv, nikErt, Function.update_apply,
      List.getD, mn, mL, mcat, pm, h01, h0s, h1s, h01.symm, h0s.symm, h1s.symm]
    have hZ : 2*(U.n+1) ≤ (U.n+1)*(U.L+2) := by nlinarith
    omega
  · rintro σ' r' ⟨rfl, hr⟩
    have hiff := h2q3sRoute_iff A ρ pI q ω
    have hshv := (nikShVal_eq hD).trans (nikBadSum_eq (A := A) (ρ := ρ) q hq (h2Q3WordCode ω))
    refine ⟨?_, ?_, hr⟩
    · simp only [SlSt.σ, smRun, h2q3nikRoute, Sm.step, slEv, m3init, nikErt, Function.update_apply, List.getD]
      simp [slEv, Sm.step, Cn.b, Function.update_apply, h01, h0s, h1s, h01.symm, h0s.symm, h1s.symm, mn, mL, mcat, pm, hshv]
      generalize h2q3sS h2q3sG0 (h2Q3WordCode ω) 0 (h2Q3Mask (A.erased pI)) 0 U.n = a at hiff ⊢
      generalize h2q3sS h2q3sG1 (h2Q3WordCode q) (h2Q3WordCode ω) 0 0 U.n = b at hiff ⊢
      generalize ∑ dd ∈ Finset.range (U.L+1), h2q3sBad h2q3sG0 (h2Q3WordCode ω) 0 0 U.n A.j 1 1
        (h2q3sExt ρ) (h2q3sExt A.w) (h2q3sExt (fun d => h2Q3Mask (U.shell q d))) dd = c at hiff ⊢
      rcases Nat.eq_zero_or_pos a with rfl | ha <;> rcases Nat.eq_zero_or_pos b with rfl | hb <;>
        rcases Nat.eq_zero_or_pos c with rfl | hc <;> by_cases hR : A.RouteOK ρ pI q ω <;> simp_all <;> omega
    · simp only [SlSt.σ, smRun, h2q3nikRoute, Sm.step, nikErt]
      rfl

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersIncKBlk` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `incid`, I1 `iroute`: the inlined route test (`h2q3nikBlk`)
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

theorem nikStep_ρ_ne (E : SmEnv) (a : Sm) (s : SlSt) (x : ℕ) (h : a.dest ≠ some x) :
    (a.step E s).ρ x = s.ρ x := by
  cases a with
  | set y e => simp [Sm.dest] at h; simp [Sm.step, Function.update_apply, Ne.symm h]
  | ld y e => simp [Sm.dest] at h; simp [Sm.step, Function.update_apply, Ne.symm h]
  | st a e => simp [Sm.step]
  | stm1 a e => simp [Sm.step]
  | cset c y e =>
    simp [Sm.dest] at h
    simp only [Sm.step]
    split_ifs <;> simp [Function.update_apply, Ne.symm h]
  | call p args y => simp [Sm.dest] at h; simp [Sm.step, Function.update_apply, Ne.symm h]

theorem nikRun_ρ_ne (E : SmEnv) (x : ℕ) : ∀ (l : List Sm) (s : SlSt), (∀ a ∈ l, a.dest ≠ some x) →
    (smRun E l s).ρ x = s.ρ x
  | [], s, _ => rfl
  | a :: l, s, h => by
    rw [smRun, nikRun_ρ_ne E x l _ (fun b hb => h b (List.mem_cons_of_mem _ hb)),
      nikStep_ρ_ne E a s x (h a (List.mem_cons_self))]

section

variable {lim : Limits} {P : Program}

open Classical in
theorem nikBlk_run {d B pQ pW pZ c0 c1 sh pSm : ℕ} {U : UnitSpec} {A : UnitAct U} {ρ : Fin (U.L+1) → ℕ}
    {μ : ℕ → ℤ} {r : Set ℤ} {u top qa qtop ws : ℕ} (pI : A.Pre) (q ω : Word U.n) (hS : Std lim)
    (hdep : d+2 ≤ lim.depth) (hword : ((h2Q3SUnitWord U.n U.L : ℕ) : ℤ) ≤ lim.word)
    (hd : NikDis pQ pW pZ c0 c1 sh) (hms : pSm ≠ c0) (hB0 : (B : ℤ) = lim.word)
    (hC : H2Q3SCtxAt U A ρ μ r u top) (hBnd : H2Q3SBnd U A ρ) (htop : top + 1 ≤ lim.space)
    (hq : H2Q3NQAt U q μ r qa qtop) (hqtop : qtop + 1 ≤ lim.space) (htw : top ≤ ws) (hqw : qtop ≤ ws)
    (h0 : P[c0]? = some (h2q3sCntBody h2q3sT0)) (h1 : P[c1]? = some (h2q3sCntBody h2q3sT1))
    (hsm : P[pSm]? = some h2q3nikMask) (hsh : P[sh]? = some (h2q3nikShells pSm c0))
    (s : SlSt) (hs0 : s.ρ 0 = u) (hs1 : s.ρ 1 = qa) (hs4 : s.ρ 4 = pI.val) (hs7 : s.ρ 7 = U.n)
    (hs8 : s.ρ 8 = h2Q3WordCode q) (hs12 : s.ρ 12 = h2Q3WordCode ω)
    (hsm' : ∀ z, z < ws → s.μ z = μ z) (hsr : r ⊆ s.r) :
    smOk (nikEmain pQ pW pZ c0 c1 sh U.n U.L) lim P d B (h2q3nikBlk c0 c1 sh) s ∧
    (smRun (nikEmain pQ pW pZ c0 c1 sh U.n U.L) (h2q3nikBlk c0 c1 sh) s).ρ 14 =
      (if A.RouteOK ρ pI q ω then 1 else 0) ∧
    (∀ x, x ≠ 14 → (x < 20 ∨ 26 < x) →
      (smRun (nikEmain pQ pW pZ c0 c1 sh U.n U.L) (h2q3nikBlk c0 c1 sh) s).ρ x = s.ρ x) ∧
    (smRun (nikEmain pQ pW pZ c0 c1 sh U.n U.L) (h2q3nikBlk c0 c1 sh) s).μ = s.μ ∧
    (smRun (nikEmain pQ pW pZ c0 c1 sh U.n U.L) (h2q3nikBlk c0 c1 sh) s).r = s.r := by
  have hC' := nikCtx_xfer hC (fun z hz => hsm' z (by omega)) hsr
  have hq' := nikQ_xfer hq (fun z hz => hsm' z (by omega)) hsr
  obtain ⟨w5, w2, wn, wbig, wn1, wL, w4⟩ := h2q3s_limFacts hword
  have hsp := hS.space_le
  have h100 := hS.const_le
  obtain ⟨catJ, mn, mh, mL, mj, mcat, hspan, htopc, hcell, hcat⟩ := h2q3sCtx_facts hC'
  have hD := nikShData_of_ctx hC'
  obtain ⟨pm, pr, ptop⟩ := hcat pI
  have hcq : h2Q3WordCode q < 5^U.n := h2Q3S_code_lt q
  have hcw : h2Q3WordCode ω < 5^U.n := h2Q3S_code_lt ω
  have hmE : h2Q3Mask (A.erased pI) < 2^U.n := h2Q3S_mask_lt _
  have hcnt0 : ∀ d', H2q3sCntAt lim P c0 h2q3sG0 d' U.n := fun d' =>
    h2q3sCntAt_of hS (h2q3sTerm0 hS) w5 w2 wn1 h0
  have hcnt1 : ∀ d', H2q3sCntAt lim P c1 h2q3sG1 d' U.n := fun d' =>
    h2q3sCntAt_of hS (h2q3sTerm1 hS) w5 w2 wn1 h1
  have hB : (B : ℤ) ≤ lim.word := hB0.le
  have hsB : lim.space ≤ B := by omega
  have hw : 5^(U.n+1) ≤ B := by omega
  have hshv := (nikShVal_eq hD).trans (nikBadSum_eq (A := A) (ρ := ρ) q hq' (h2Q3WordCode ω))
  have hiff := h2q3sRoute_iff A ρ pI q ω
  have hCW : h2Q3SCtxW U.L = 11 + 3*(U.L+1) := rfl
  have hr0 : ∀ a, a < 11 + 3*(U.L+1) → ((u+a : ℕ) : ℤ) ∈ s.r := fun a ha => hspan a (by omega)
  obtain ⟨hq1, hq2, hq3⟩ := hq'.1
  have hqa : ∀ r1 : Set ℤ, s.r ⊆ r1 → ∀ i < U.n, qa+U.n+i < lim.space ∧ ((qa+U.n+i : ℕ) : ℤ) ∈ r1 := by
    intro r1 hr1 i hi
    refine ⟨by omega, hr1 ?_⟩
    have := hq3 ((U.n + i : ℕ) : ℤ) (by positivity) (by push_cast; omega)
    convert this using 1
    push_cast; ring
  have hRW : ∀ dd ≤ U.L, h2q3sExt ρ dd ≤ U.n ∧ h2q3sExt A.w dd ≤ U.n := by
    intro dd hdd
    have := hBnd ⟨dd, by omega⟩
    simpa [h2q3sExt, show dd < U.L+1 by omega] using this
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [smOk, h2q3nikBlk, Sm.ok, Sm.step, slRok, slEv, Function.update_apply, nikEmain, Cn.ok, Cn.b,
      hs0, hs1, hs4, hs7, hs8, hs12, mn, mL, mcat, pm, hd.c01, hd.c0s, hd.c1s, hd.c01.symm, hd.c0s.symm,
      hd.c1s.symm, hd.q0, hd.q1, hd.qs, hd.w0, hd.w1, hd.ws, hd.z0, hd.z1, hd.zs, hd.q0.symm, hd.q1.symm,
      hd.qs.symm, hd.w0.symm, hd.w1.symm, hd.ws.symm, hd.z0.symm, hd.z1.symm, hd.zs.symm]
    refine ⟨⟨⟨by omega, by omega⟩, by omega, by exact_mod_cast hr0 2 (by omega)⟩,
      ⟨⟨by omega, by omega⟩, by omega, by exact_mod_cast hr0 4 (by omega)⟩,
      ⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega, by exact_mod_cast pr⟩,
      ⟨by omega, fun r1 hr1 => ?_⟩, ⟨by omega, fun r1 hr1 => ?_⟩, ⟨by omega, fun r1 hr1 => ?_⟩, by omega⟩
    · have := hcnt0 (d+1) s.μ r1 (h2Q3WordCode ω) 0 (h2Q3Mask (A.erased pI)) 0 hcw (by positivity) hmE
        (by positivity)
      simp only [Nat.cast_zero] at this
      refine this.mono le_rfl ?_
      rintro ret μ' r' ⟨a, b, c⟩
      exact ⟨a, b, c ▸ hr1⟩
    · have := hcnt1 (d+1) s.μ r1 (h2Q3WordCode q) (h2Q3WordCode ω) 0 0 hcq hcw (by positivity) (by positivity)
      simp only [Nat.cast_zero] at this
      refine this.mono le_rfl ?_
      rintro ret μ' r' ⟨a, b, c⟩
      exact ⟨a, b, c ▸ hr1⟩
    · have := nikShells_imeets (lim := lim) (P := P) (B := B) pSm c0 hms hB (d+1) u qa (h2Q3WordCode ω) U.n U.L A.j
        s.μ r1 (h2q3sExt ρ) (h2q3sExt A.w) (hD.mono hr1) hsh hsm (hcnt0 (d+2)) (by omega) hcw hw hsB (by omega)
        hRW (hqa r1 hr1) (by omega) (by omega) (by omega)
      rw [← nikShVal_eq hD] at this
      refine this.mono le_rfl ?_
      rintro ret μ' r' ⟨a, b, c⟩
      exact ⟨a, b, hr1.trans c⟩
  · simp only [smRun, h2q3nikBlk, Sm.step, slEv, Function.update_apply, nikEmain]
    simp [slEv, Sm.step, Function.update_apply, hs0, hs1, hs4, hs7, hs8, hs12, mn, mL, mcat, pm, hshv, Cn.b, hd.c01, hd.c0s, hd.c1s, hd.c01.symm,
      hd.c0s.symm, hd.c1s.symm, hd.q0, hd.q1, hd.qs, hd.w0, hd.w1, hd.ws, hd.z0, hd.z1, hd.zs, hd.q0.symm,
      hd.q1.symm, hd.qs.symm, hd.w0.symm, hd.w1.symm, hd.ws.symm, hd.z0.symm, hd.z1.symm, hd.zs.symm]
    generalize h2q3sS h2q3sG0 (h2Q3WordCode ω) 0 (h2Q3Mask (A.erased pI)) 0 U.n = a at hiff ⊢
    generalize h2q3sS h2q3sG1 (h2Q3WordCode q) (h2Q3WordCode ω) 0 0 U.n = b at hiff ⊢
    generalize ∑ dd ∈ Finset.range (U.L+1), h2q3sBad h2q3sG0 (h2Q3WordCode ω) 0 0 U.n A.j 1 1
      (h2q3sExt ρ) (h2q3sExt A.w) (h2q3sExt (fun d => h2Q3Mask (U.shell q d))) dd = c at hiff ⊢
    clear * - hiff
    rcases Nat.eq_zero_or_pos a with rfl | ha <;> rcases Nat.eq_zero_or_pos b with rfl | hb <;>
      rcases Nat.eq_zero_or_pos c with rfl | hc <;> by_cases hR : A.RouteOK ρ pI q ω <;> simp_all <;> omega
  · intro x h14 hx
    have a1 : x ≠ 21 := by omega
    have a2 : x ≠ 22 := by omega
    have a3 : x ≠ 23 := by omega
    have a4 : x ≠ 24 := by omega
    have a5 : x ≠ 25 := by omega
    have a6 : x ≠ 26 := by omega
    refine nikRun_ρ_ne _ x _ _ ?_
    intro a ha
    simp only [h2q3nikBlk, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Sm.dest] <;> omega
  · simp [smRun, h2q3nikBlk, Sm.step, nikEmain, hd.z0.symm, hd.z1.symm, hd.zs.symm]
  · simp [smRun, h2q3nikBlk, Sm.step, nikEmain, hd.z0.symm, hd.z1.symm, hd.zs.symm]

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersIncKMain2` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `incid`, I1 `iroute`: `smOk` of the main procedure and `nikMain_imeets`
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

variable {lim : Limits} {P : Program} {B : ℕ} (pQ pW pZ c0 c1 sh nn LL : ℕ)

theorem nikMain2_pre_ok (hd : NikDis pQ pW pZ c0 c1 sh)
    (hB : (B : ℤ) ≤ lim.word) (d u qa sl len pp ws out n : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hn : μ u = n) (hu : u < lim.space ∧ ((u : ℕ) : ℤ) ∈ r0)
    (hpQ : P[pQ]? = some h2q3nikQc) (hpW : P[pW]? = some h2q3nikPow5)
    (hpZ : P[pZ]? = some h2q3m3Zero) (hdep : d < lim.depth)
    (hqd : ∀ i < n, 0 ≤ μ (qa+i) ∧ (μ (qa+i)).toNat ≤ 4 ∧ ((qa+i : ℕ) : ℤ) ∈ r0 ∧ qa+i < lim.space)
    (hw : 5^(n+1) ≤ B) (hqB : qa+n ≤ B) (hnW : (n : ℤ) ≤ lim.word) (hsB : lim.space ≤ B)
    (hz : ws+5^n ≤ lim.space) (hzW : ((5^n : ℕ) : ℤ) ≤ lim.word) :
    smOk (nikEmain pQ pW pZ c0 c1 sh nn LL) lim P d B (h2q3nikMainPre pQ pW pZ)
      (m3init [u, qa, sl, len, pp, ws, out] μ r0) := by
  have n0 : 0 ≤ μ u := by rw [hn]; positivity
  have hnB : n ≤ B := by
    have : (n : ℤ) ≤ B := by
      have := (Nat.le_succ n).trans_eq rfl
      exact_mod_cast (le_trans (Nat.lt_pow_self (by norm_num : 1 < 5)).le (le_trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n)) hw))
    exact_mod_cast this
  simp [smOk, h2q3nikMainPre, Sm.ok, Sm.step, slRok, slEv, m3init, Function.update_apply, List.getD, hn,
    nikEmain, hd.qw, hd.qz, hd.wz, hd.qw.symm, hd.qz.symm, hd.wz.symm]
  have hnB' : n < 5^(n+1) := lt_of_lt_of_le (Nat.lt_pow_self (by norm_num)) (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n))
  refine ⟨hu, ⟨hdep, fun r1 hr1 => ?_⟩, ⟨hdep, fun r1 hr1 => ?_⟩, hdep, fun r1 hr1 => ?_⟩
  · refine (nikQc_imeets (d := d+1) (nikEmain pQ pW pZ c0 c1 sh nn LL) hB hpQ qa n μ r1 hw hqB
      (fun i hi => ⟨(hqd i hi).1, (hqd i hi).2.1, hr1 (hqd i hi).2.2.1, (hqd i hi).2.2.2⟩) hnW).mono le_rfl ?_
    rintro ret μ' r' ⟨a, b, c⟩
    exact ⟨a, b, hr1.trans c⟩
  · refine (nikPow5_imeets (d := d+1) (nikEmain pQ pW pZ c0 c1 sh nn LL) hB hpW n μ r1 hw hnW).mono le_rfl ?_
    rintro ret μ' r' ⟨a, b, c⟩
    exact ⟨a, b, hr1.trans c⟩
  · refine (h2q3m3Zero_imeets (d := d+1) (nikEmain pQ pW pZ c0 c1 sh nn LL) hB hpZ ws (5^n) μ r1 hz hsB
      (by exact_mod_cast hzW)).mono le_rfl ?_
    rintro ret μ' r' ⟨a, b, c, e⟩
    exact ⟨a, b, hr1.trans c, e⟩


open Classical in
theorem nikAcc_len_le {n : ℕ} (S : List (Word n)) (Rk : Word n → Prop) :
    ∀ t, (nikAcc S Rk t).length ≤ t
  | 0 => by simp [nikAcc]
  | t+1 => by
    have ih := nikAcc_len_le S Rk t
    simp only [nikAcc]
    split
    · omega
    · split_ifs <;> simp <;> omega

theorem nikHead_run (E : SmEnv) (s : SlSt) (sl ws j : ℕ) (h2 : s.ρ 2 = sl) (h5 : s.ρ 5 = ws) (h11 : s.ρ 11 = j)
    (code : ℕ) (hc : s.μ (sl+j) = (code : ℤ)) (x : ℕ) :
    (smRun E h2q3nikMainHead s).ρ x =
      if x = 13 then (s.μ (ws + code)).toNat else if x = 12 then code else s.ρ x := by
  simp [h2q3nikMainHead, smRun, Sm.step, slEv, Function.update_apply, h2, h5, h11, hc]

theorem nikHead_mr (E : SmEnv) (s : SlSt) :
    (smRun E h2q3nikMainHead s).μ = s.μ ∧ (smRun E h2q3nikMainHead s).r = s.r := by
  simp [h2q3nikMainHead, smRun, Sm.step]

open Classical in
theorem nikMain2_body_ok {d : ℕ} (hd : NikDis pQ pW pZ c0 c1 sh) {n : ℕ} (S : List (Word n))
    (Rk : Word n → Prop) (u qa sl pp ws out : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (hn : μ u = n)
    (hcode : ∀ i (h : i < S.length), μ (sl+i) = (h2Q3WordCode (S[i]'h) : ℤ))
    (hsl : sl+S.length ≤ ws) (hdis : ws+5^n ≤ out)
    (hblk : NikBlk (nikEmain pQ pW pZ c0 c1 sh nn LL) c0 c1 sh u qa pp
      (nikQcSum (fun i => (μ (qa+i)).toNat) n) ws μ r0 S Rk)
    (hblkok : ∀ s : SlSt, s.ρ 0 = u → s.ρ 1 = qa → s.ρ 4 = pp → s.ρ 7 = n →
      s.ρ 8 = nikQcSum (fun i => (μ (qa+i)).toNat) n → (∀ z, z < ws → s.μ z = μ z) → r0 ⊆ s.r →
      ∀ ω ∈ S, s.ρ 12 = h2Q3WordCode ω →
      smOk (nikEmain pQ pW pZ c0 c1 sh nn LL) lim P d B (h2q3nikBlk c0 c1 sh) s)
    (hinj : ∀ a b : Word n, h2Q3WordCode a = h2Q3WordCode b → a = b)
    (hsd : ∀ i < S.length, ((sl+i : ℕ) : ℤ) ∈ r0) (hsp : out+2*S.length ≤ lim.space)
    (hsB : lim.space ≤ B) (hw : 5^(n+1) ≤ B) (hdep : d < lim.depth)
    (j : ℕ) (hj : j < S.length) :
    smOk (nikEmain pQ pW pZ c0 c1 sh nn LL) lim P d B (h2q3nikMainBody c0 c1 sh)
      (nikMIt pQ pW pZ c0 c1 sh nn LL u qa sl S.length pp ws out μ r0 j) := by
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g11, g16, gm, gr0, gr1, gr2⟩ :=
    nikMain_iter pQ pW pZ c0 c1 sh nn LL hd S Rk u qa sl pp ws out μ r0 hn hcode hsl hdis hblk hinj
      j hj.le _ rfl
  obtain ⟨ω, hω⟩ : ∃ ω, S[j]? = some ω := ⟨S[j], by simp [hj]⟩
  have hωS : S[j] = ω := by simpa [hj] using hω
  have hcj := hcode j hj
  rw [hωS] at hcj
  have hlt := h2Q3S_code_lt ω
  have hωS' : ω ∈ S := List.mem_of_getElem? hω
  have hμc : (nikMIt pQ pW pZ c0 c1 sh nn LL u qa sl S.length pp ws out μ r0 j).μ (sl+j) =
      (h2Q3WordCode ω : ℤ) := by
    rw [gm]; simp only [nikWMem]
    rw [if_neg (by omega), if_neg (by omega)]; exact hcj
  have hμm : (nikMIt pQ pW pZ c0 c1 sh nn LL u qa sl S.length pp ws out μ r0 j).μ (ws+h2Q3WordCode ω) =
      if h2Q3WordCode ω ∈ (S.take j).map h2Q3WordCode then 1 else 0 := by
    rw [gm]; simp only [nikWMem]
    rw [if_pos ⟨by omega, by omega⟩]; simp
  have hagree : ∀ z, z < ws → (nikMIt pQ pW pZ c0 c1 sh nn LL u qa sl S.length pp ws out μ r0 j).μ z = μ z := by
    intro z hz
    rw [gm]; simp only [nikWMem]
    rw [if_neg (by omega), if_neg (by omega)]
  have hacc : (nikAcc S Rk j).length ≤ j := nikAcc_len_le S Rk j
  simp only [nikMIt] at *
  generalize smIter (nikEmain pQ pW pZ c0 c1 sh nn LL) (h2q3nikMainBody c0 c1 sh) 11
    (nikMS0 pQ pW pZ c0 c1 sh nn LL u qa sl S.length pp ws out μ r0) j = s at *
  have hh := nikHead_run (nikEmain pQ pW pZ c0 c1 sh nn LL) s sl ws j g2 g5 g11 (h2Q3WordCode ω) hμc
  obtain ⟨hhm, hhr⟩ := nikHead_mr (nikEmain pQ pW pZ c0 c1 sh nn LL) s
  have hz1 : ws + h2Q3WordCode ω < lim.space := by omega
  have hmem1 : ((ws + h2Q3WordCode ω : ℕ) : ℤ) ∈ s.r := gr1 (show ((ws + h2Q3WordCode ω : ℕ) : ℤ) ∈ m3cells ws (5^n) from ⟨by push_cast; omega, by
    have : ws + h2Q3WordCode ω < ws + 5^n := by omega
    exact_mod_cast this⟩)
  have hmem0 : ((sl + j : ℕ) : ℤ) ∈ s.r := gr0 (hsd j hj)
  have hBok := hblkok _ (by rw [hh]; simp [g0]) (by rw [hh]; simp [g1]) (by rw [hh]; simp [g4])
    (by rw [hh]; simp [g7]) (by rw [hh]; simp [g8]) (by rw [hhm]; exact hagree) (by rw [hhr]; exact gr0)
    ω hωS' (by rw [hh]; simp)
  obtain ⟨b14, bo, bm, br⟩ := hblk _ (by rw [hh]; simp [g0]) (by rw [hh]; simp [g1])
    (by rw [hh]; simp [g4]) (by rw [hh]; simp [g7]) (by rw [hh]; simp [g8]) (by rw [hhm]; exact hagree)
    (by rw [hhr]; exact gr0) ω hωS' (by rw [hh]; simp)
  simp only [h2q3nikMainBody, smOk_append, smRun_append]
  refine ⟨⟨?_, hBok⟩, ?_⟩
  · simp [smOk, h2q3nikMainHead, Sm.ok, Sm.step, slRok, slEv, g2, g5, g11, hμc, hμm]
    refine ⟨⟨by omega, by omega, by exact_mod_cast hmem0⟩, by omega, hz1, by exact_mod_cast hmem1, by split_ifs <;> norm_num⟩
  · generalize smRun (nikEmain pQ pW pZ c0 c1 sh nn LL) (h2q3nikBlk c0 c1 sh)
      (smRun (nikEmain pQ pW pZ c0 c1 sh nn LL) h2q3nikMainHead s) = t at *
    have f : ∀ x, x ≠ 14 → (x < 20 ∨ 26 < x) → t.ρ x =
        if x = 13 then (s.μ (ws + h2Q3WordCode ω)).toNat else if x = 12 then h2Q3WordCode ω else s.ρ x := by
      intro x h1 h2; rw [bo x h1 h2, hh]
    have f5 := f 5 (by omega) (by omega)
    have f6 := f 6 (by omega) (by omega)
    have f4 := f 4 (by omega) (by omega)
    have f12 := f 12 (by omega) (by omega)
    have f13 := f 13 (by omega) (by omega)
    have f16 := f 16 (by omega) (by omega)
    simp only [if_true, if_false] at f4 f5 f6 f12 f13 f16
    norm_num at f4 f5 f6 f12 f13 f16
    rw [hμm] at f13
    by_cases hmk : h2Q3WordCode ω ∈ (S.take j).map h2Q3WordCode <;> by_cases hRk : Rk ω <;>
      simp only [hmk, hRk, if_true, if_false, ite_true, ite_false] at f13 b14 <;>
      simp [smOk, h2q3nikMainRest, Sm.ok, Sm.step, slRok, slEv, Cn.ok, Cn.b, Function.update_apply,
        f4, f5, f6, f12, f13, f16, g16, b14] <;> (try omega) <;> trace_state

theorem nikMain2_bcost (hd : NikDis pQ pW pZ c0 c1 sh) (s : SlSt) :
    smCost (nikEmain pQ pW pZ c0 c1 sh nn LL) (h2q3nikMainBody c0 c1 sh) s ≤
      250 + 3000*((nn+1)*(LL+2)) := by
  have hZ : 2*(nn+1) ≤ (nn+1)*(LL+2) := by nlinarith
  simp [smCost, h2q3nikMainBody, h2q3nikMainHead, h2q3nikBlk, h2q3nikMainRest, smCost_append', Sm.cost,
    Expr.cost, Cn.cost, nikEmain, hd.q0, hd.q1, hd.qs, hd.w0, hd.w1, hd.ws, hd.z0, hd.z1, hd.zs, hd.c01,
    hd.c0s, hd.c1s, hd.c01.symm, hd.c0s.symm, hd.c1s.symm, hd.q0.symm, hd.q1.symm, hd.qs.symm, hd.w0.symm,
    hd.w1.symm, hd.ws.symm, hd.z0.symm, hd.z1.symm, hd.zs.symm]
  omega

theorem nikMain2_pcost (hd : NikDis pQ pW pZ c0 c1 sh) (u qa sl len pp ws out n : ℕ)
    (μ : ℕ → ℤ) (r0 : Set ℤ) (hn : μ u = n) :
    smCost (nikEmain pQ pW pZ c0 c1 sh nn LL) (h2q3nikMainPre pQ pW pZ) (m3init [u, qa, sl, len, pp, ws, out] μ r0)
      ≤ 13*5^n + 90*n + 120 := by
  simp [smCost, h2q3nikMainPre, Sm.cost, Expr.cost, Sm.step, m3init, slEv, nikEmain, Function.update_apply,
    List.getD, hn, hd.qw, hd.qz, hd.wz, hd.qw.symm, hd.qz.symm, hd.wz.symm]
  omega

open Classical in
theorem nikMain2_imeets {d p : ℕ} (hd : NikDis pQ pW pZ c0 c1 sh) (hB : (B : ℤ) ≤ lim.word)
    (hp : P[p]? = some (h2q3nikMain pQ pW pZ c0 c1 sh))
    (hpQ : P[pQ]? = some h2q3nikQc) (hpW : P[pW]? = some h2q3nikPow5)
    (hpZ : P[pZ]? = some h2q3m3Zero) {n : ℕ} (S : List (Word n)) (Rk : Word n → Prop)
    (u qa sl pp ws out : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (hn : μ u = n)
    (hcode : ∀ i (h : i < S.length), μ (sl+i) = (h2Q3WordCode (S[i]'h) : ℤ))
    (hsl : sl+S.length ≤ ws) (hdis : ws+5^n ≤ out)
    (hblk : NikBlk (nikEmain pQ pW pZ c0 c1 sh nn LL) c0 c1 sh u qa pp
      (nikQcSum (fun i => (μ (qa+i)).toNat) n) ws μ r0 S Rk)
    (hblkok : ∀ s : SlSt, s.ρ 0 = u → s.ρ 1 = qa → s.ρ 4 = pp → s.ρ 7 = n →
      s.ρ 8 = nikQcSum (fun i => (μ (qa+i)).toNat) n → (∀ z, z < ws → s.μ z = μ z) → r0 ⊆ s.r →
      ∀ ω ∈ S, s.ρ 12 = h2Q3WordCode ω →
      smOk (nikEmain pQ pW pZ c0 c1 sh nn LL) lim P d B (h2q3nikBlk c0 c1 sh) s)
    (hinj : ∀ a b : Word n, h2Q3WordCode a = h2Q3WordCode b → a = b)
    (hu : u < lim.space ∧ ((u : ℕ) : ℤ) ∈ r0)
    (hqd : ∀ i < n, 0 ≤ μ (qa+i) ∧ (μ (qa+i)).toNat ≤ 4 ∧ ((qa+i : ℕ) : ℤ) ∈ r0 ∧ qa+i < lim.space)
    (hsd : ∀ i < S.length, ((sl+i : ℕ) : ℤ) ∈ r0) (hsp : out+2*S.length ≤ lim.space)
    (hsB : lim.space ≤ B) (hw : 5^(n+1) ≤ B) (hqB : qa+n ≤ B) (hdep : d < lim.depth)
    (hnW : (n : ℤ) ≤ lim.word) (hlW : (S.length : ℤ) ≤ lim.word)
    (hzW : ((5^n : ℕ) : ℤ) ≤ lim.word) :
    IMeets lim P p d [(u : ℤ),(qa : ℤ),(sl : ℤ),(S.length : ℤ),(pp : ℤ),(ws : ℤ),(out : ℤ)] μ r0
      (200*((S.length+5^n+1)*(n+1)) + S.length*(250 + 3000*((nn+1)*(LL+2))))
      fun ret μ' r' => ret = (((nikAcc S Rk S.length).length : ℕ) : ℤ) ∧
        μ' = nikWMem μ S Rk ws out pp S.length ∧ r0 ⊆ r' ∧ m3cells ws (5^n) ⊆ r' ∧
        ∀ z, out ≤ z → z < out + 2*(nikAcc S Rk S.length).length → ((z : ℕ) : ℤ) ∈ r' := by
  have hit := nikMain_iter pQ pW pZ c0 c1 sh nn LL hd S Rk u qa sl pp ws out μ r0 hn hcode
    hsl hdis hblk hinj
  have hz : ws+5^n ≤ lim.space := by omega
  refine (m3proc3_imeets (d := d) (nikEmain pQ pW pZ c0 c1 sh nn LL) hB (h2q3nikMainPre pQ pW pZ)
    h2q3nikMainPost (h2q3nikMainBody c0 c1 sh) 11 (v 3) S.length [u, qa, sl, S.length, pp, ws, out] μ r0 hp
    ?_ ?_ ?_ ?_ ?_ hlW).mono ?_ ?_
  · exact nikMain2_pre_ok pQ pW pZ c0 c1 sh nn LL hd hB d u qa sl S.length pp ws out n μ r0 hn hu hpQ hpW hpZ
      hdep hqd hw hqB hnW hsB hz hzW
  · intro a ha
    simp only [h2q3nikMainBody, h2q3nikMainHead, h2q3nikBlk, h2q3nikMainRest, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at ha
    rcases ha with ((h|h)|(h|h|h|h|h|h|h|h|h|h))|(h|h|h|h|h|h|h|h|h|h|h) <;> subst h <;> simp [Sm.dest]
  · intro j hj
    obtain ⟨g0, g1, g2, g3, -⟩ := hit j hj _ rfl
    exact ⟨trivial, g3⟩
  · intro j hj
    exact nikMain2_body_ok pQ pW pZ c0 c1 sh nn LL hd S Rk u qa sl pp ws out μ r0 hn hcode hsl
      hdis hblk hblkok hinj hsd hsp hsB hw hdep j hj
  · simp [smOk, h2q3nikMainPost, Sm.ok, slRok]
  · unfold m3cost
    have hc : ∑ j ∈ Finset.range S.length, ((v 3).cost + smCost (nikEmain pQ pW pZ c0 c1 sh nn LL)
        (h2q3nikMainBody c0 c1 sh) (smIter (nikEmain pQ pW pZ c0 c1 sh nn LL) (h2q3nikMainBody c0 c1 sh) 11
          (smRun (nikEmain pQ pW pZ c0 c1 sh nn LL) (h2q3nikMainPre pQ pW pZ)
            (m3init [u, qa, sl, S.length, pp, ws, out] μ r0)) j) + 7) ≤ S.length*(258+3000*((nn+1)*(LL+2))) := by
      calc _ ≤ ∑ j ∈ Finset.range S.length, (258+3000*((nn+1)*(LL+2))) := Finset.sum_le_sum fun j hj => by
            have := nikMain2_bcost pQ pW pZ c0 c1 sh nn LL hd (smIter (nikEmain pQ pW pZ c0 c1 sh nn LL)
              (h2q3nikMainBody c0 c1 sh) 11 (smRun (nikEmain pQ pW pZ c0 c1 sh nn LL) (h2q3nikMainPre pQ pW pZ)
              (m3init [u, qa, sl, S.length, pp, ws, out] μ r0)) j)
            have e : (v 3).cost = 1 := rfl
            rw [e]; omega
        _ = _ := by simp
    have hpre := nikMain2_pcost pQ pW pZ c0 c1 sh nn LL hd u qa sl S.length pp ws out n μ r0 hn
    have hpost : smCost (nikEmain pQ pW pZ c0 c1 sh nn LL) h2q3nikMainPost (smIter (nikEmain pQ pW pZ c0 c1 sh nn LL)
        (h2q3nikMainBody c0 c1 sh) 11 (smRun (nikEmain pQ pW pZ c0 c1 sh nn LL) (h2q3nikMainPre pQ pW pZ)
        (m3init [u, qa, sl, S.length, pp, ws, out] μ r0)) S.length) ≤ 10 := by
      simp [smCost, h2q3nikMainPost, Sm.cost, Expr.cost]
    have e : (v 3).cost = 1 := rfl
    rw [e] at hc ⊢
    have h5 : 1 ≤ 5^n := Nat.one_le_pow _ _ (by norm_num)
    nlinarith
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    unfold m3fin at h1 h2 h3
    generalize hs : smIter (nikEmain pQ pW pZ c0 c1 sh nn LL) (h2q3nikMainBody c0 c1 sh) 11
      (smRun (nikEmain pQ pW pZ c0 c1 sh nn LL) (h2q3nikMainPre pQ pW pZ)
        (m3init [u, qa, sl, S.length, pp, ws, out] μ r0)) S.length = s at h1 h2 h3
    obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g11, g16, gm, gr0, gr1, gr2⟩ :=
      hit S.length le_rfl s (by rw [← hs]; rfl)
    simp only [smRun, h2q3nikMainPost, Sm.step, slEv, Function.update_apply] at h1 h2 h3
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [h1]; simp [g16]
    · rw [h2]; exact gm
    · exact gr0.trans h3
    · exact gr1.trans h3
    · intro z hz1 hz2
      exact h3 (gr2 z hz1 hz2)


end
end
end Frontier
end APSPResearch
end

/-! ### merged from `FrontierH2_Q3_OwnersIncKAsm` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `incid`, I1 `iroute`: the library and its specification

**STATUS (newest): `h2q3ninc_i3_driver_done` PROVED (std axioms, bq-built) in `FrontierH2_Q3_OwnersIncKX1..KX11`
(prefix `nikd_`/`Nkd`; constant `cg+c2+600`; library `nikdLib A = [nikdBody A]`). Spec checked true (T>0 always, so
`hw2` is usable; word bounds follow from `space <= word`). Chain: `KX1` (program, layout `nikdInc/Ws/Out`), `KX2` (env, reads),
`KX3` (prelude + 5^S loop), `KX4` (layout block, `oglob` step), `KX5` (rows `NkdRow`, store block), `KX6` (round: ireq call),
`KX7` (loop, record block), `KX8` (`H2Q3NInc` postcondition), `KX9` (clock arithmetic), `KX10` (`nikd_spec`),
`KX11` (part and `_done`). All three incid parts (i1, i2, i3) are now proved.**

**STATUS (earlier): `h2q3ninc_i2_ireq_done` PROVED in `FrontierH2_Q3_OwnersIncKW11` (constant
`1000+(700+cd+3*c7a+c1+cp)+2*cp+cq`; library `nikIreqLib` = [ireq, icode, pow5]). Chain: `KRB..KRStep` (env, layout, unit
invariant), `KUA..KUJ` (unit step/loop), `KV1` (prelude, `NikEntry`), `KV2` (`nik_icode_front`: hdr store, cdig, valid),
`KV3..KV5` (count, prod call), `KV6` (`nik_icode_imeets`, cost `nikICost`), `KW0..KW3` (code loop: `NikLI`,
`nik_code_round`, `nik_code_loop`), `KW4` (record reads), `KW5` (prelude), `KW6/KW7` (hoisted qunit loop `NikQI`),
`KW8` (layout registers), `KW9` (`nik_ireq_imeets`, cost `nikReqCost`), `KW10` (`nik_reqcost_le`: clock <= K*h2Q3NIReqW),
`KW11` (assembly + `_done`). i3 (`driver`) was then done, see above.**

**Status note (incid natives): `h2q3ninc_i1_iroute_done` PROVED (file `KAsm`, constant 3500);
i2 (`ireq`) and i3 (`driver`) NOT started.**
Design change: the spec gives only `d+2 <= lim.depth`, so a chain main -> route2 -> shells -> smask
(4 procedures) does not fit. The route test is therefore INLINED into the main loop body
(`h2q3nikBlk`: loads, calls `cnt0`, `cnt1`, `shells` directly), giving main -> {cnt0, cnt1, shells}
and shells -> smask. The old route2 files (`KRoute`, `KRouteRun`, `KWIter`, `KMainRun`, `KMainFin`)
are superseded (still compile; `KRouteRun` supplies `nikShVal_eq`).
Files (all `FrontierH2_Q3_OwnersIncK*`): `Qc`, `For`, `Proc`, `Mask`, `MaskRun`, `Shell`,
`ShellRun`, `RMath` (qcode, generic loops, smask, shells loop, shell-count math); `Zero`, `Word`
(pow5, word-loop memory model `nikAcc`/`nikWMem`); `Xfer` (ctx/query data survive memory changes
above `top`); `WIter2` (main procedure `h2q3nikMain`, env `nikEmain`, `NikDis`, `NikBlk`, loop
invariant `nikMain_iter`); `Blk` (`nikBlk_run`: smOk + result of the inlined route test, via
`h2q3sRoute_iff`); `Main2` (`nikMain2_imeets`, cost `<= 200(len+5^n+1)(n+1)+len(250+3000(n+1)(L+2))`);
`Asm` (library `nikLib` = [main, qcode, smask, pow5, zero, cnt0, cnt1, shells], `nikIroute_core`,
`nikIroutePart`, `h2q3ninc_i1_iroute_done`).
**ireq (i2) design and progress (agent `h2q3nik_`, files `OwnersIncKR*`).** Built: `KRows` (pure rows of one code
from item lists: `nik_rows_spec`/`nik_rows_valid`), `KAcc` (`nik_acc`: rows of all codes, concatenated, are
Nodup, = `h2Q3NRte`, length = `h2Q3NRCnt`), `KRSm` (SlSt combinators `nikSeg`, `nikCallS`, `nikIteS`,
`nikLdP`, `nikAfter`).
Also built (scratch-compiled, listed in lakefile): `KRLay` (NikLay layout), `KRProg` (programs nikUBody/nikIcode/nikIreq), `KRB` (NikB/NikNum env), `KRUI` (NikUI loop invariant, `NikUI.congr`), `KRStep` (`nik_u_ctx`: ctx call effect; `nik_u_post`: invariant preserved after ctx+reset). NEXT: rest of the unit step (nikLdP/ite/iroute call -> NikUI (j+1)), forVar unit loop, icode IMeets, ireq IMeets, cost/word arithmetic, assembly; then driver.
Plan (spec checked, no counterexample found). Sub-procedure `icode(r0,g,z,ws,out,code,τ,tag,S,P5)` (depth: ctx/valid at
`d+2` need `d+6`, ok) = hdr store, `cdig`, `valid`, if valid: for f<F: `ctx(u,sc)`, `j=M[u+3]`, `p=M[pre+(z F+f)(L+1)+j]`
(`-1` none: tab=[0,0]) else `M[smpT+(τ NC+code)F+f]`=base, `[ptr,len]=M[base+2p]`, `iroute(u,qa_f,ptr,len,p,mk,ib_f)`,
tab_f=[ib_f,cnt]; then `prod(F,tab,hdr,3,2,out)`; returns rows. Fixed layout from `ws` (no running sums): dg=ws, u=dg+F(L+1),
sc=u+ctxW, qb=sc+S+L+8 (qa_f=qb+2S f), mk=qb+2SF (5^S cells), ib=mk+P5 (item list f at ib+f*cap, cap=2(P5+P5^2)),
tab=ib+F cap, hdr=tab+2F; end <= ws+h2Q3NIWs. `ireq`: read tau/tag/S via rd->geo->pickTab (`M[rd+3]`,`M[geo+5]`), dsc=`M[rd+2]`,
S=`M[dsc]`, reqTab=`M[dsc+5]`; P5=pow5(S) (`nikPow5_imeets`, needs `5^(S+1)<=word`, follows from UnitWord); hoisted loop
`qunit(r0,z,f,qb+2S f)` (cost once per request); loop code<NC: `icode`, out+=rows*(3+2F), cnt+=rows. Word bound for prod:
rows(4+2F)+F <= 2^F 25^S (4+2F)+F <= UnitWord (uses sum n_f = S, h2q3nsm_base_facts). Use `IEnds.forVar` with relational
invariants (`FrontierL2_Build_BankAlloc`), calls via `nikCallS`.
Older TODO: `ireq` (i2: needs `H2Q3NProdL` word bound, `iroute` spec at `d+1`, cdig/valid/ctx/qunit
calls; note the same depth budget: ireq has `d+6`, so iroute at `d+1` gets `d+3 <= depth`), then
`driver` (i3: templates `OwnersGrpKDrv*`).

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

/-- The library: main, qcode, smask, pow5, zero, cnt0, cnt1, shells at offsets `0..7`. -/
def nikLib (b : ℕ) : Program :=
  [h2q3nikMain (b+1) (b+3) (b+4) (b+5) (b+6) (b+7), h2q3nikQc, h2q3nikMask, h2q3nikPow5, h2q3m3Zero,
   h2q3sCntBody h2q3sT0, h2q3sCntBody h2q3sT1, h2q3nikShells (b+2) (b+5)]

theorem nikUnitWord_mono {n s : ℕ} (L : ℕ) (h : n ≤ s) : h2Q3SUnitWord n L ≤ h2Q3SUnitWord s L := by
  unfold h2Q3SUnitWord
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem nikCost_arith (len P5 n L : ℕ) :
    200*((len+P5+1)*(n+1)) + len*(250 + 3000*((n+1)*(L+2))) ≤ 3500*((len+P5+1)*(n+1)*(L+2)) := by
  have hX1 : len*(n+1) ≤ (len+P5+1)*(n+1) := Nat.mul_le_mul_right _ (by omega)
  generalize (len+P5+1)*(n+1) = X at hX1 ⊢
  have hX2 : len ≤ X := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hX1
  have e1 : len*(250 + 3000*((n+1)*(L+2))) = 250*len + 3000*(len*(n+1)*(L+2)) := by ring
  have e3 : len*(n+1)*(L+2) ≤ X*(L+2) := Nat.mul_le_mul_right _ hX1
  have e2 : X*2 ≤ X*(L+2) := Nat.mul_le_mul_left _ (by omega)
  rw [e1]
  have : X*(L+2) ≤ X*(L+2) := le_rfl
  nlinarith

open Classical in
theorem nikIroute_core {P : Program} {b : ℕ}
    (hmain : P[b]? = some (h2q3nikMain (b+1) (b+3) (b+4) (b+5) (b+6) (b+7)))
    (hQc : P[b+1]? = some h2q3nikQc) (hMask : P[b+2]? = some h2q3nikMask)
    (hPow : P[b+3]? = some h2q3nikPow5) (hZ : P[b+4]? = some h2q3m3Zero)
    (hc0 : P[b+5]? = some (h2q3sCntBody h2q3sT0)) (hc1 : P[b+6]? = some (h2q3sCntBody h2q3sT1))
    (hsh : P[b+7]? = some (h2q3nikShells (b+2) (b+5)))
    (lim : Limits) (d : ℕ) (U : UnitSpec) (Ac : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (p : Ac.Pre)
    (q : Word U.n) (S : List (Word U.n)) (μ : ℕ → ℤ) (r : Set ℤ)
    (u top qa qtop sl ws out sites : ℕ)
    (hC : H2Q3SCtxAt U Ac ρ μ r u top) (hBnd : H2Q3SBnd U Ac ρ) (hQ : H2Q3NQAt U q μ r qa qtop)
    (hseg : Seg μ sl (S.map fun ω => (h2Q3WordCode ω : ℤ)))
    (hspan : oracleLightDenseSpan r sl S.length) (htw : top ≤ ws) (hqw : qtop ≤ ws)
    (hsl : sl+S.length ≤ ws) (hws : ws+5^sites ≤ out) (hsites : U.n ≤ sites)
    (hout : out+2*S.length ≤ lim.space) (hS : Std lim) (hd : d+2 ≤ lim.depth)
    (hword : ((h2Q3SUnitWord sites U.L : ℕ) : ℤ) ≤ lim.word) :
    IMeets lim P b d
      [(u : ℤ),(qa : ℤ),(sl : ℤ),(S.length : ℤ),(p.val : ℤ),(ws : ℤ),(out : ℤ)] μ r
      (3500*((S.length+5^U.n+1)*(U.n+1)*(U.L+2)))
      (fun ret μ' r' => ∃ l : List (Word U.n), ret = (l.length : ℤ) ∧ l.Nodup ∧
        (∀ ω, ω ∈ l ↔ ω ∈ S ∧ Ac.RouteOK ρ p q ω) ∧
        SameOn (fun y => (y < ws ∨ ws+5^sites ≤ y) ∧ (y < out ∨ out+2*l.length ≤ y)) μ μ' ∧
        r ⊆ r' ∧ oracleLightDenseSpan r' out (2*l.length) ∧
        Seg μ' out (l.flatMap fun ω => [(p.val : ℤ),(h2Q3WordCode ω : ℤ)])) := by
  have hword' : ((h2Q3SUnitWord U.n U.L : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast nikUnitWord_mono U.L hsites) hword
  obtain ⟨w5, w2, wn, wbig, wn1, wL, w4⟩ := h2q3s_limFacts hword'
  have hsp := hS.space_le
  have h100 := hS.const_le
  obtain ⟨catJ, mn, mh, mL, mj, mcat, hspan', htopc, hcell, hcat⟩ := h2q3sCtx_facts hC
  have hp5 : 5^U.n ≤ 5^sites := Nat.pow_le_pow_right (by norm_num) hsites
  have hp1 : 1 ≤ 5^U.n := Nat.one_le_pow _ _ (by norm_num)
  obtain ⟨hq1, hq2, hq3⟩ := hQ.1
  have hq2 := hQ.2.1
  obtain ⟨hq1, hq1', hq3⟩ := hQ.1
  have hp1' : 1 ≤ 5^sites := Nat.one_le_pow _ _ (by norm_num)
  have hCW : h2Q3SCtxW U.L = 11 + 3*(U.L+1) := rfl
  have hspace : out ≤ lim.space := by omega
  have htop1 : top + 1 ≤ lim.space := by omega
  have hqtop1 : qtop + 1 ≤ lim.space := by omega
  set B := lim.word.toNat with hBdef
  have hB0 : (B : ℤ) = lim.word := Int.toNat_of_nonneg (by omega)
  have hB : (B : ℤ) ≤ lim.word := hB0.le
  have hsB : lim.space ≤ B := by omega
  have hw : 5^(U.n+1) ≤ B := by omega
  have hdis : NikDis (b+1) (b+3) (b+4) (b+5) (b+6) (b+7) :=
    ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega⟩
  have hqc : nikQcSum (fun i => (μ (qa+i)).toNat) U.n = h2Q3WordCode q := nikQcSum_eq_code q μ qa hq2
  have hinj : ∀ a c : Word U.n, h2Q3WordCode a = h2Q3WordCode c → a = c := fun a c h => h2q3s2a_code_inj a c h
  have hblkrun : ∀ (s : SlSt), s.ρ 0 = u → s.ρ 1 = qa → s.ρ 4 = p.val → s.ρ 7 = U.n →
      s.ρ 8 = nikQcSum (fun i => (μ (qa+i)).toNat) U.n → (∀ z, z < ws → s.μ z = μ z) → r ⊆ s.r →
      ∀ ω ∈ S, s.ρ 12 = h2Q3WordCode ω →
      smOk (nikEmain (b+1) (b+3) (b+4) (b+5) (b+6) (b+7) U.n U.L) lim P d B (h2q3nikBlk (b+5) (b+6) (b+7)) s ∧
      (smRun (nikEmain (b+1) (b+3) (b+4) (b+5) (b+6) (b+7) U.n U.L) (h2q3nikBlk (b+5) (b+6) (b+7)) s).ρ 14 =
        (if Ac.RouteOK ρ p q ω then 1 else 0) ∧
      (∀ x, x ≠ 14 → (x < 20 ∨ 26 < x) →
        (smRun (nikEmain (b+1) (b+3) (b+4) (b+5) (b+6) (b+7) U.n U.L) (h2q3nikBlk (b+5) (b+6) (b+7)) s).ρ x
          = s.ρ x) ∧
      (smRun (nikEmain (b+1) (b+3) (b+4) (b+5) (b+6) (b+7) U.n U.L) (h2q3nikBlk (b+5) (b+6) (b+7)) s).μ = s.μ ∧
      (smRun (nikEmain (b+1) (b+3) (b+4) (b+5) (b+6) (b+7) U.n U.L) (h2q3nikBlk (b+5) (b+6) (b+7)) s).r = s.r := by
    intro s hs0 hs1 hs4 hs7 hs8 hsm hsr ω hω hs12
    rw [hqc] at hs8
    exact nikBlk_run (d := d) (B := B) (pQ := b+1) (pW := b+3) (pZ := b+4) (c0 := b+5) (c1 := b+6) (sh := b+7)
      (pSm := b+2) p q ω hS hd hword' hdis (by omega) hB0 hC hBnd htop1 hQ hqtop1 htw hqw hc0 hc1 hMask hsh s
      hs0 hs1 hs4 hs7 hs8 hs12 hsm hsr
  have hblk : NikBlk (nikEmain (b+1) (b+3) (b+4) (b+5) (b+6) (b+7) U.n U.L) (b+5) (b+6) (b+7) u qa p.val
      (nikQcSum (fun i => (μ (qa+i)).toNat) U.n) ws μ r S (fun ω => Ac.RouteOK ρ p q ω) := by
    intro s hs0 hs1 hs4 hs7 hs8 hsm hsr ω hω hs12
    obtain ⟨-, a, b', c, e⟩ := hblkrun s hs0 hs1 hs4 hs7 hs8 hsm hsr ω hω hs12
    exact ⟨by rw [a]; congr, b', c, e⟩
  have hcode : ∀ i (h : i < S.length), μ (sl+i) = (h2Q3WordCode (S[i]'h) : ℤ) := by
    intro i h
    have := hseg i (by simpa using h)
    simpa using this
  have hu : u < lim.space ∧ ((u : ℕ) : ℤ) ∈ r := by
    refine ⟨by omega, ?_⟩
    have := hspan' 0 (by omega)
    simpa using this
  have hqd : ∀ i < U.n, 0 ≤ μ (qa+i) ∧ (μ (qa+i)).toNat ≤ 4 ∧ ((qa+i : ℕ) : ℤ) ∈ r ∧ qa+i < lim.space := by
    intro i hi
    have e := hq2 ⟨i, hi⟩
    simp only at e
    have hl := h2q3s_letter_le (q ⟨i, hi⟩)
    refine ⟨by rw [e]; positivity, by rw [e]; simp; omega, ?_, by omega⟩
    have := hq3 (i : ℤ) (by positivity) (by push_cast; omega)
    simpa using this
  have hsd : ∀ i < S.length, ((sl+i : ℕ) : ℤ) ∈ r := by
    intro i hi
    have := hspan (i : ℤ) (by positivity) (by exact_mod_cast hi)
    simpa using this
  have hlW' : (S.length : ℤ) ≤ lim.word := by
    have : S.length ≤ lim.space := by omega
    exact le_trans (by exact_mod_cast this) hsp
  have hn5 : 5^U.n ≤ 5^(U.n+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hmain' := nikMain2_imeets (lim := lim) (P := P) (B := B) (b+1) (b+3) (b+4) (b+5) (b+6) (b+7) U.n U.L
    (d := d) (p := b) hdis hB hmain hQc hPow hZ S (fun ω => Ac.RouteOK ρ p q ω) u qa sl p.val ws out μ r mn
    hcode hsl (by omega) hblk (fun s a1 a2 a3 a4 a5 a6 a7 ω hω a8 => (by
      have := (hblkrun s a1 a2 a3 a4 a5 a6 a7 ω hω a8).1; exact this)) hinj hu hqd hsd (by omega) hsB hw
    (by omega) (by omega) wn1 hlW' (le_trans (by exact_mod_cast hn5) w5)
  refine hmain'.mono ?_ ?_
  · exact nikCost_arith S.length (5^U.n) U.n U.L
  · rintro ret μ' r' ⟨h1, h2, h3, h4, h5⟩
    have hnd := nikAcc_nodup S (fun ω => Ac.RouteOK ρ p q ω) S.length
    refine ⟨nikAcc S (fun ω => Ac.RouteOK ρ p q ω) S.length, h1, hnd.1, ?_, ?_, h3, ?_, ?_⟩
    · intro ω
      constructor
      · intro h
        have := hnd.2 ω h
        rw [List.take_length] at this
        exact this
      · rintro ⟨h1', h2'⟩
        exact nikAcc_complete S _ S.length ω (by rw [List.take_length]; exact h1') h2'
    · intro y hy
      rw [h2]
      simp only [nikWMem]
      rw [if_neg (by omega), if_neg (by omega)]
    · intro i hi hi2
      have := h5 (out + i.toNat) (by omega) (by omega)
      have e : ((out + i.toNat : ℕ) : ℤ) = out + i := by omega
      rw [e] at this
      exact this
    · intro i hi
      rw [h2]
      simp only [nikWMem]
      have hlen : (List.flatMap (fun ω => [(p.val : ℤ),(h2Q3WordCode ω : ℤ)])
          (nikAcc S (fun ω => Ac.RouteOK ρ p q ω) S.length)).length =
          2*(nikAcc S (fun ω => Ac.RouteOK ρ p q ω) S.length).length := by
        simp [List.length_flatMap]; ring
      rw [hlen] at hi
      rw [if_neg (by omega), if_pos ⟨by omega, by omega⟩]
      simp only [nikItems, Nat.add_sub_cancel_left]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen]; exact hi)]
      simp

/-- (I1) assembled. -/
def nikIroutePart : H2Q3NIPart 1 (fun A _ => A.iroute) (fun _ _ => True) (H2Q3NIrouteSpec 3500) where
  lib A := nikLib A.iroute
  len := 8
  hlen A := rfl
  ent _ := 0
  spec A P base h hI _ := by
    have hb : A.iroute = base := by simpa using h 0
    rw [hb] at hI
    unfold H2Q3NIrouteSpec
    rw [hb]
    intro lim d U Ac ρ p q S μ r u top qa qtop sl ws out sites hC hBnd hQ hpref hseg hspan htw hqw hsl hws
      hsites hout hS hd hword
    have g : ∀ i (hi : i < 8), P[base+i]? = (nikLib base)[i]? := fun i hi => hI i (by simpa [nikLib] using hi)
    exact nikIroute_core (b := base) (by simpa [nikLib] using g 0 (by norm_num))
      (by simpa [nikLib] using g 1 (by norm_num)) (by simpa [nikLib] using g 2 (by norm_num))
      (by simpa [nikLib] using g 3 (by norm_num)) (by simpa [nikLib] using g 4 (by norm_num))
      (by simpa [nikLib] using g 5 (by norm_num)) (by simpa [nikLib] using g 6 (by norm_num))
      (by simpa [nikLib] using g 7 (by norm_num)) lim d U Ac ρ p q S μ r u top qa qtop sl ws out sites hC hBnd hQ
      hseg hspan htw hqw hsl hws hsites hout hS hd hword

theorem h2q3ninc_i1_iroute_done : type_of% @h2q3ninc_i1_iroute :=
  ⟨3500, ⟨nikIroutePart⟩⟩

end
end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2q3ninc_i1_iroute_done

end

/-! ### merged from `FrontierH2_Q3_OwnersIncKFacts` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `h2q3ninc_caps`: the facts of the samples record and the route count
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- The set of route descriptors of a request is finite. -/
theorem h2q3nik_rte_finite {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (o : H2Q3NObj C x hp) (z : Fin (h2QReqs x hp)) : {e | h2Q3NRte o z e}.Finite := by
  classical
  let g : ((c : (o.G.fam (o.tau z)).Cls) × (∀ f, (o.act (o.tau z) c f).Pre) ×
      (∀ f, Word ((o.G.fam (o.tau z)).U f).n)) → List ℤ := fun t =>
    h2Q3NDescW o.F (o.D.request z) (o.tau z).val (h2Q3ClsCode _ t.1)
      (fun f => ((t.2.1 f).val : ℤ)) (fun f => (h2Q3WordCode (t.2.2 f) : ℤ))
  refine (Set.finite_range g).subset ?_
  rintro e ⟨c, -, p, ω, he, -⟩
  exact ⟨⟨c, p, ω⟩, he.symm⟩

/-- The route counts of all requests sum to at most the polynomial. -/
theorem h2q3nik_rcnt_sum {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ}
    {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} (o : H2Q3NObj C x hp)
    (ho : o.Rec Q Nb M ε ps lim hn source plan b hb mem live) :
    (∑ z, h2Q3NRCnt o z) ≤ polyBound 64 32 [x.n] := by
  classical
  let ie : Fin (h2QReqs x hp) → List (List ℤ) := fun z => (h2q3nik_rte_finite o z).toFinset.toList
  have hie : ∀ z, (ie z).Nodup ∧ ∀ e, e ∈ ie z ↔ h2Q3NRte o z e := fun z =>
    ⟨Finset.nodup_toList _, fun e => by simp [ie]⟩
  have hl : ∀ z, h2Q3NRCnt o z = (ie z).length := fun z => by
    simp only [h2Q3NRCnt, ie, Finset.length_toList]
    rw [Set.ncard_eq_toFinset_card _ (h2q3nik_rte_finite o z)]
  simp only [hl]
  exact h2Q3N_routeCount_done C Q Nb M ε ps lim hn source plan b hb mem live o ho ie hie

/-- Atoms of the samples record. -/
theorem h2q3nik_atoms {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ}
    {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} (o : H2Q3NObj C x hp)
    (h : o.Rec Q Nb M ε ps lim hn source plan b hb mem live) :
    let S := h2QSites x hp
    let ℓ := C.g.sizes.length
    let W := h2Q3SW ℓ S
    0 < o.F ∧ o.F ≤ S ∧ 0 < o.T ∧ o.L+1 ≤ ℓ ∧ o.T ≤ x.n+S+1 ∧
    o.NC ≤ x.n+S+1 ∧ o.nmax+2 ≤ (x.n+2)*W ∧ (∀ τ f, ((o.G.fam τ).U f).n ≤ S) := by
  intro S ℓ W
  have hh := h
  obtain ⟨hF, hcap, hT, hsum, hLn⟩ := h2q3nsm_base_facts o h
  have hτ0 : Fin o.T := ⟨0, hT⟩
  have hLℓ : o.L+1 ≤ ℓ := by
    have := (hcap.2 hτ0).1
    rwa [(hLn hτ0).1] at this
  have hcap2 := (hcap.2 hτ0).2
  rw [(hLn hτ0).2, (hLn hτ0).1] at hcap2
  have hexp : 1 ≤ o.F*(o.L+1) := Nat.mul_pos hF (Nat.succ_pos _)
  have hpow : o.nmax+1 ≤ (o.nmax+1)^(o.F*(o.L+1)) := by
    calc o.nmax+1 = (o.nmax+1)^1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) hexp
  have hNC : o.NC = (o.nmax+1)^(o.F*(o.L+1)) := h.2.2.2.2.2.2.2.2
  have hT1 : o.T ≤ x.n+S+1 := by
    calc o.T = o.T*1 := (mul_one _).symm
      _ ≤ o.T*(o.nmax+1)^(o.F*(o.L+1)) := Nat.mul_le_mul_left _
          (Nat.one_le_pow _ _ (by omega))
      _ ≤ _ := hcap2
  have hnm : o.nmax+1 ≤ x.n+S+1 := by
    calc o.nmax+1 ≤ (o.nmax+1)^(o.F*(o.L+1)) := hpow
      _ ≤ o.T*(o.nmax+1)^(o.F*(o.L+1)) := Nat.le_mul_of_pos_left _ hT
      _ ≤ _ := hcap2
  have hNC1 : o.NC ≤ x.n+S+1 := by
    rw [hNC]
    calc _ ≤ o.T*(o.nmax+1)^(o.F*(o.L+1)) := Nat.le_mul_of_pos_left _ hT
      _ ≤ _ := hcap2
  have hW1 : S+1 ≤ W := by
    have h1 : S < 2^S := Nat.lt_two_pow_self
    have h2 : 2^S ≤ 128*(ℓ+2)*2^S := Nat.le_mul_of_pos_left _ (by omega : 0 < 128*(ℓ+2))
    show S+1 ≤ 128*(ℓ+2)*2^S
    omega
  refine ⟨hF, hcap.1, hT, hLℓ, hT1, hNC1, ?_, ?_⟩
  · calc o.nmax+2 ≤ x.n+S+2 := by omega
      _ ≤ (x.n+2)*(S+1) := by nlinarith
      _ ≤ (x.n+2)*W := Nat.mul_le_mul_left _ hW1
  · intro τ f
    have hs := hsum τ
    show _ ≤ h2QSites x hp
    rw [← hs]
    exact Finset.single_le_sum (f := fun f => ((o.G.fam τ).U f).n) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ f)

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersIncKReq` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `h2q3ninc_caps`: the per-request work bound
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- The scanned list length is at most `5^n+25^n`. -/
theorem h2q3nik_lam_le {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (o : H2Q3NObj C x hp) (hSG : ∀ τ c f p, (o.smp τ c f p).length ≤
      5^((o.G.fam τ).U f).n+5^((o.G.fam τ).U f).n*5^((o.G.fam τ).U f).n)
    (z : Fin (h2QReqs x hp)) (code : ℕ) (f : Fin o.F) :
    h2Q3NLam o z code f ≤ 5^((o.G.fam (o.tau z)).U f).n+
      5^((o.G.fam (o.tau z)).U f).n*5^((o.G.fam (o.tau z)).U f).n := by
  unfold h2Q3NLam
  split
  · split
    · exact Nat.zero_le _
    · exact hSG _ _ _ _
  · exact Nat.zero_le _

/-- The per-unit term of a code. -/
theorem h2q3nik_unit_le {a W S l : ℕ} (hW : 128 ≤ W) (hS : S+1 ≤ W) (hl : l ≤ W)
    (h5 : 25^S ≤ W^5) (haS : a ≤ S) (lam : ℕ) (hlam : lam ≤ 5^a+5^a*5^a) :
    (lam+5^a+1)*(S+1)*l ≤ 4*W^7 := by
  have ha : 25^a ≤ 25^S := Nat.pow_le_pow_right (by norm_num) haS
  have e : 5^a*5^a = 25^a := by rw [← mul_pow]; norm_num
  have h1 : 1 ≤ 5^a := Nat.one_le_pow _ _ (by norm_num)
  have h2 : 5^a ≤ 5^a*5^a := Nat.le_mul_of_pos_left _ h1
  have h3 : lam+5^a+1 ≤ 4*W^5 := by
    have : 1 ≤ 5^a*5^a := Nat.mul_pos h1 h1
    omega
  have h4 : l ≤ W := hl
  calc (lam+5^a+1)*(S+1)*l ≤ (4*W^5)*W*W := by gcongr
    _ = 4*W^7 := by ring

/-- The work of one request. -/
theorem h2q3nik_reqW_le {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (o : H2Q3NObj C x hp) (W ℓ n : ℕ) (hW : 128 ≤ W) (hS : h2QSites x hp+1 ≤ W)
    (hl : ℓ+2 ≤ W) (h2 : 2^(h2QSites x hp) ≤ W) (hF : o.F ≤ h2QSites x hp)
    (hL : o.L+1 ≤ ℓ) (hNC : o.NC ≤ n+h2QSites x hp+1) (hnx : n+h2QSites x hp+1 ≤ (n+2)*W)
    (hnm : o.nmax+2 ≤ (n+2)*W)
    (hnS : ∀ τ f, ((o.G.fam τ).U f).n ≤ h2QSites x hp)
    (hSG : ∀ τ c f p, (o.smp τ c f p).length ≤
      5^((o.G.fam τ).U f).n+5^((o.G.fam τ).U f).n*5^((o.G.fam τ).U f).n)
    (z : Fin (h2QReqs x hp)) :
    h2Q3NIReqW o z ≤ 7*((n+2)^2*W^9)+h2Q3NRCnt o z*(3+2*o.F) := by
  have h5 := h2q3nsm_two_pow5 h2
  have hctx := h2q3nsm_ctx_le hW hS hl hF hL hnm
  have hunit : ∀ code, ((o.F+1)*((o.F+1)*(o.L+2)*(o.nmax+2)+(h2QSites x hp+o.L+2)^3) +
      ∑ f, (h2Q3NLam o z code f+5^((o.G.fam (o.tau z)).U f).n+1)*(h2QSites x hp+1)*(o.L+2)) ≤
      5*((n+2)*W^8) := by
    intro code
    have h1 : ∑ f, (h2Q3NLam o z code f+5^((o.G.fam (o.tau z)).U f).n+1)*(h2QSites x hp+1)*
        (o.L+2) ≤ ∑ _f : Fin o.F, 4*W^7 :=
      Finset.sum_le_sum fun f _ => h2q3nik_unit_le hW hS (by omega) h5 (hnS _ f) _
        (h2q3nik_lam_le o hSG z code f)
    have h2' : ∑ _f : Fin o.F, 4*W^7 = o.F*(4*W^7) := by simp
    have h3 : o.F*(4*W^7) ≤ W*(4*W^7) := Nat.mul_le_mul_right _ (by omega)
    have h4 : W*(4*W^7) = 4*W^8 := by ring
    have h6 : W^8 ≤ (n+2)*W^8 := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hsum : (∑ code ∈ Finset.range o.NC, ((o.F+1)*((o.F+1)*(o.L+2)*(o.nmax+2)+
      (h2QSites x hp+o.L+2)^3) +
      ∑ f, (h2Q3NLam o z code f+5^((o.G.fam (o.tau z)).U f).n+1)*(h2QSites x hp+1)*(o.L+2))) ≤
      o.NC*(5*((n+2)*W^8)) := by
    calc _ ≤ ∑ _code ∈ Finset.range o.NC, 5*((n+2)*W^8) := Finset.sum_le_sum fun c _ => hunit c
      _ = _ := by simp
  have hNC2 : o.NC*(5*((n+2)*W^8)) ≤ ((n+2)*W)*(5*((n+2)*W^8)) :=
    Nat.mul_le_mul_right _ (hNC.trans hnx)
  have hX : ((n+2)*W)*(5*((n+2)*W^8)) = 5*((n+2)^2*W^9) := by ring
  have hl3 : (o.F+1)*(h2QSites x hp+1)*(o.nmax+2) ≤ W*W*((n+2)*W) := by
    have : o.F+1 ≤ W := by omega
    gcongr
  have hl4 : W*W*((n+2)*W) = (n+2)*W^3 := by ring
  have hl5 : (n+2)*W^3 ≤ (n+2)^2*W^9 := by
    have : W^3 ≤ W^9 := Nat.pow_le_pow_right (by omega) (by omega)
    calc (n+2)*W^3 ≤ (n+2)*W^9 := Nat.mul_le_mul_left _ this
      _ ≤ (n+2)*((n+2)*W^9) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
      _ = _ := by ring
  have hpos : 1 ≤ (n+2)^2*W^9 := Nat.one_le_iff_ne_zero.2 (by positivity)
  unfold h2Q3NIReqW
  omega

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersIncKCaps` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `h2q3ninc_caps`: the every-input caps
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem h2q3nik_ar1 (R P : ℕ) : R ≤ (R+1)*(P+1) := by nlinarith
theorem h2q3nik_ar2 (R P : ℕ) : P ≤ (R+1)*(P+1) := by nlinarith

theorem h2q3nik_iws (F S L W : ℕ) (hW : 128 ≤ W) (hS : S+1 ≤ W) (hl : L+1 ≤ W) (hF : F ≤ S)
    (h5 : 25^S ≤ W^5) : F*(L+1)+(11+3*(L+1))+(S+L+8)+F*(2*S)+F*(2*(5^S+25^S))+5^S+2*F+16 ≤
      16*W^6 := by
  have h55 : 5^S ≤ 25^S := Nat.pow_le_pow_left (by norm_num) _
  have a1 : F*(L+1) ≤ W*W := Nat.mul_le_mul (by omega) hl
  have a2 : F*(2*S) ≤ W*(2*W) := Nat.mul_le_mul (by omega) (by omega)
  have a3 : F*(2*(5^S+25^S)) ≤ W*(2*(2*W^5)) := Nat.mul_le_mul (by omega) (by omega)
  have b1 : W ≤ W*W := Nat.le_mul_of_pos_right _ (by omega)
  have b2 : W*W ≤ W^6 := by
    calc W*W = W^2 := (sq W).symm
      _ ≤ W^6 := Nat.pow_le_pow_right (by omega) (by omega)
  have b3 : W^5 ≤ W^6 := Nat.pow_le_pow_right (by omega) (by omega)
  have b4 : W*(2*(2*W^5)) = 4*W^6 := by ring
  have b5 : W*(2*W) = 2*(W*W) := by ring
  have b6 : 16 ≤ W*W := by nlinarith
  omega

theorem h2q3ninc_caps_done : type_of% @h2q3ninc_caps := by
  intro C Q Nb M ε ps
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = C.g.sizes.length := ⟨_, rfl⟩
  obtain ⟨OW, hOW⟩ : ∃ OW, OW = h2Q3SOwnW C := ⟨_, rfl⟩
  refine ⟨700+9*ℓ+OW+(ℓ+56)*(ℓ+40), 700+12*ℓ, ?_⟩
  intro lim x _ hp hn source plan b hb mem live o hRec
  have hat := h2q3nik_atoms o hRec
  dsimp only at hat
  rw [← hℓ] at hat
  obtain ⟨hF0, hFS, hT0, hL, hT1, hNC, hnm, hnS⟩ := hat
  have hsum := h2q3nik_rcnt_sum o hRec
  obtain ⟨-, -, -, -, -, -, -, hSG, -⟩ := hRec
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
  have h5 := h2q3nsm_two_pow5 h2
  have hnx : x.n+h2QSites x hp+1 ≤ (x.n+2)*W := by
    calc x.n+h2QSites x hp+1 ≤ (x.n+2)*(h2QSites x hp+1) := by nlinarith
      _ ≤ _ := Nat.mul_le_mul_left _ hS1
  have hreq := fun z => h2q3nik_reqW_le o W ℓ x.n hW1 hS1 hl h2 hFS hL hNC hnx hnm hnS
    (fun τ c f p => hSG.2.1 τ c f p) z
  -- the polynomial atoms
  have hQ := h2q3nsm_Q_pos (foldedScratchOracleTask.pars x)
  have pbn := h2q3nsm_pb_n x
  have pbR := h2q3nsm_pb_reqs x hp
  have pbP := h2q3nsm_pb_P x _ hsum
  have pbW : h2q3nsmPB ((foldedScratchOracleTask.pars x).map (·+1)).prod (ℓ+56) 12 W := by
    rw [hWd]; exact h2q3nsm_pb_W x hp ℓ
  obtain ⟨X, hXd⟩ : ∃ X, X = (x.n+2)^2*W^9 := ⟨_, rfl⟩
  have pbX : h2q3nsmPB ((foldedScratchOracleTask.pars x).map (·+1)).prod (2+9*(ℓ+56)) 110 X := by
    rw [hXd]; exact h2q3nsmPB_mono hQ (by omega) (by omega)
      (h2q3nsmPB_mul (h2q3nsmPB_pow 2 pbn) (h2q3nsmPB_pow 9 pbW))
  have hX1 : 1 ≤ X := by rw [hXd]; exact Nat.mul_pos (pow_pos (by omega) _) (pow_pos (by omega) _)
  have hWX : W ≤ X := by
    rw [hXd]
    calc W ≤ W^9 := by
          calc W = W^1 := (pow_one _).symm
            _ ≤ W^9 := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ (x.n+2)^2*W^9 := Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
  have hnW : (x.n+2)*W ≤ X := by
    rw [hXd]
    calc (x.n+2)*W ≤ (x.n+2)^2*W := Nat.mul_le_mul_right _ (by nlinarith)
      _ ≤ _ := Nat.mul_le_mul_left _ (by
        calc W = W^1 := (pow_one _).symm
          _ ≤ W^9 := Nat.pow_le_pow_right (by omega) (by omega))
  have hRn : h2QReqs x hp+1 ≥ 1 := by omega
  have hPn : (∑ z, h2Q3NRCnt o z)+1 ≥ 1 := by omega
  set R := h2QReqs x hp with hRd
  set P := ∑ z, h2Q3NRCnt o z with hPd
  have pbRPX := h2q3nsmPB_mul (h2q3nsmPB_mul pbR pbP) pbX
  have c64 : h2q3nsmPB ((foldedScratchOracleTask.pars x).map (·+1)).prod 6 0 64 :=
    h2q3nsmPB_const (by norm_num) hQ
  have pbAll := h2q3nsmPB_mul c64 pbRPX
  have hRPX : X ≤ (R+1)*(P+1)*X := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))
  have hbig : 1 ≤ (R+1)*(P+1)*X := hX1.trans hRPX
  have hs1 : 6+(9+65+(2+9*(ℓ+56))) ≤ 700+9*ℓ+OW+(ℓ+56)*(ℓ+40) := by nlinarith only [Nat.zero_le (ℓ*ℓ), Nat.zero_le ℓ]
  have hk1 : 0+(5+32+110) ≤ 700+12*ℓ := by omega
  have hwork : h2Q3NIncWork o ≤ 64*((R+1)*(P+1)*X) := by
    unfold h2Q3NIncWork
    have e1 : ∑ z, h2Q3NIReqW o z ≤ R*(7*X)+(3+2*o.F)*P := by
      calc ∑ z, h2Q3NIReqW o z ≤ ∑ z : Fin R, (7*X+h2Q3NRCnt o z*(3+2*o.F)) :=
            Finset.sum_le_sum fun z _ => by rw [hXd]; exact hreq z
        _ = R*(7*X)+(3+2*o.F)*P := by
            have hm : ∑ z, h2Q3NRCnt o z*(3+2*o.F) = P*(3+2*o.F) := (Finset.sum_mul _ _ _).symm
            rw [Finset.sum_add_distrib, hm]
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
            ring
    have e2 : o.T*(h2QSites x hp+o.F+1) ≤ 2*X := by
      have : o.T*(h2QSites x hp+o.F+1) ≤ ((x.n+2)*W)*(2*W) :=
        Nat.mul_le_mul (hT1.trans hnx) (by omega)
      have h3 : (x.n+2)*W*(2*W) = 2*(((x.n+2)*W)*W) := by ring
      have h4 : ((x.n+2)*W)*W ≤ X := by
        rw [hXd]
        calc ((x.n+2)*W)*W = (x.n+2)*W^2 := by ring
          _ ≤ (x.n+2)*((x.n+2)*W^9) := Nat.mul_le_mul_left _ (by
              calc W^2 ≤ W^9 := Nat.pow_le_pow_right (by omega) (by omega)
                _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega))
          _ = _ := by ring
      omega
    have e3 : (3+2*o.F)*P ≤ 3*W*P := Nat.mul_le_mul_right _ (by omega)
    have e4 : W*P ≤ X*P := Nat.mul_le_mul_right _ hWX
    have e5 : R*X ≤ (R+1)*(P+1)*X := Nat.mul_le_mul_right _ (h2q3nik_ar1 R P)
    have e6 : X*P ≤ (R+1)*(P+1)*X := by
      have := Nat.mul_le_mul_left X (h2q3nik_ar2 R P)
      linarith
    have e7 : R ≤ R*X := Nat.le_mul_of_pos_right _ hX1
    have e8 : R ≤ (R+1)*(P+1)*X := e7.trans (e5.trans' (by omega))
    linarith only [e1, e2, e3, e4, e5, e6, hbig, hRPX, e8, hRd]
  have hcells : h2Q3NIncCells o ≤ 64*((R+1)*(P+1)*X) := by
    have hiws : h2Q3NIWs o ≤ 16*X := by
      have h6 : W^6 ≤ X := by
        rw [hXd]
        calc W^6 ≤ W^9 := Nat.pow_le_pow_right (by omega) (by omega)
          _ ≤ _ := Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
      have := h2q3nik_iws o.F (h2QSites x hp) o.L W hW1 hS1 (by omega) hFS h5
      unfold h2Q3NIWs h2Q3SCtxW
      omega
    have hm : ∑ z, h2Q3NRCnt o z*(3+2*o.F) = P*(3+2*o.F) := (Finset.sum_mul _ _ _).symm
    have e3 : (3+2*o.F)*P ≤ 3*W*P := Nat.mul_le_mul_right _ (by omega)
    have e4 : W*P ≤ X*P := Nat.mul_le_mul_right _ hWX
    have e5 : X*P ≤ (R+1)*(P+1)*X := by
      have := Nat.mul_le_mul_left X (h2q3nik_ar2 R P)
      linarith
    have e6 : o.T*o.F ≤ X := by
      have : o.T*o.F ≤ ((x.n+2)*W)*W := Nat.mul_le_mul (hT1.trans hnx) (by omega)
      have h4 : ((x.n+2)*W)*W ≤ X := by
        rw [hXd]
        calc ((x.n+2)*W)*W = (x.n+2)*W^2 := by ring
          _ ≤ (x.n+2)*((x.n+2)*W^9) := Nat.mul_le_mul_left _ (by
              calc W^2 ≤ W^9 := Nat.pow_le_pow_right (by omega) (by omega)
                _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega))
          _ = _ := by ring
      omega
    have e8 : R ≤ (R+1)*(P+1)*X := (Nat.le_mul_of_pos_right _ hX1).trans
      (Nat.mul_le_mul_right _ (h2q3nik_ar1 R P))
    unfold h2Q3NIncCells
    rw [hm]
    linarith only [hiws, e3, e4, e5, e6, e8, hbig, hRPX, hRd]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact h2q3nsmPB_poly _ _ _ _ (h2q3nsmPB_mono hQ hs1 hk1 (h2q3nsmPB_le hwork pbAll))
  · exact h2q3nsmPB_poly _ _ _ _ (h2q3nsmPB_mono hQ hs1 hk1 (h2q3nsmPB_le hcells pbAll))
  · intro hT
    have hL1 : o.L+1 ≤ ℓ := hL
    let U₀ : UnitSpec := ⟨h2QSites x hp, 0, o.L, fun _ => 0, rfl, fun _ _ _ => le_rfl, le_rfl,
      Nat.zero_le _⟩
    have hw : h2Q3SUnitWord (h2QSites x hp) o.L ≤ W^(ℓ+23) := by
      rw [hWd]; exact h2Q3SW_word U₀ ℓ (h2QSites x hp) le_rfl hL1
    have hOW1 : h2Q3SOwnW C ≤ 2^OW := by
      rw [← hOW]; exact (Nat.lt_two_pow_self).le
    have pbO : h2q3nsmPB ((foldedScratchOracleTask.pars x).map (·+1)).prod OW 0
        (h2Q3SOwnW C) := by
      unfold h2q3nsmPB; simpa using hOW1
    have := h2q3nsmPB_mul pbO (h2q3nsmPB_pow (ℓ+23) pbW)
    refine h2q3nsmPB_poly _ _ _ _ (h2q3nsmPB_mono hQ ?_ ?_
      (h2q3nsmPB_le (Nat.mul_le_mul_left _ hw) this))
    · nlinarith only [Nat.zero_le ℓ, Nat.zero_le (ℓ*ℓ)]
    · nlinarith only [Nat.zero_le ℓ]
  · have h8 : x.n+h2QSites x hp+2 ≤ (x.n+2)*W := by
      calc x.n+h2QSites x hp+2 ≤ (x.n+2)*(h2QSites x hp+1) := by nlinarith only [Nat.zero_le (x.n*h2QSites x hp)]
        _ ≤ _ := Nat.mul_le_mul_left _ hS1
    have h6 : (x.n+h2QSites x hp+2)^2 ≤ ((x.n+2)*W)^2 := Nat.pow_le_pow_left h8 2
    have := h2q3nsmPB_pow 2 (h2q3nsmPB_mul pbn pbW)
    refine h2q3nsmPB_poly _ _ _ _ (h2q3nsmPB_mono hQ ?_ ?_ (h2q3nsmPB_le h6 this))
    · nlinarith only [Nat.zero_le ℓ, Nat.zero_le (ℓ*ℓ)]
    · nlinarith only [Nat.zero_le ℓ]

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2q3ninc_caps_done

end

/-! ### merged from `FrontierH2_Q3_OwnersIncMcostFacts` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `h2q3ninc_cost`: the regular-set facts of an incid object, and the route count link
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem h2q3nic_facts {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ}
    {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} (hH : H2Q3NHyp C Q M ε) (o : H2Q3NObj C x hp)
    (hRec : o.Rec Q Nb M ε ps lim hn source plan b hb mem live)
    (hreg : h2Regular (max Q.N (max Nb M.N)) (foldedScratchOracleTask.pars x)) :
    o.F = Q.F ∧ o.G.Sized ∧ (∀ τ, UnitMatches C (o.G.fam τ) o.D.anchor) ∧
    @Fintype.card o.D.I o.D.fin ≤ h2QSites x hp ∧
    (∀ hreq : ∀ z, o.D.request z < o.D.tags,
      H2MInventory M (h2Q3Owner C o.G o.sel o.smp hreq o.entC)) := by
  have hregQ : h2Regular Q.N (foldedScratchOracleTask.pars x) :=
    h2Regular_mono (le_max_left _ _) hreg
  have hregNb : h2Regular Nb (foldedScratchOracleTask.pars x) :=
    h2Regular_mono (le_trans (le_max_left _ _) (le_max_right _ _)) hreg
  obtain ⟨-, -, -, hB, -, hPol, -, hSmp, -⟩ := hRec
  obtain ⟨-, hD, -, -⟩ := hB
  obtain ⟨-, hNat, -, -, hReg⟩ := hD
  obtain ⟨hF, hS, hNh, hUM, hPack⟩ := hReg hregQ
  refine ⟨hF, hS, hUM, ?_, fun hreq => ?_⟩
  · obtain ⟨ra, fra, dsc, geo, e, -⟩ := hNat
    have := @Fintype.card_congr _ _ o.D.fin _ e
    simp only [Fintype.card_fin] at this
    omega
  · exact h2q3nsc_inv_aux hH o.G hF hS hNh hUM hPack o.sel o.entC o.smp hPol hSmp hregNb hreq

theorem h2q3nic_link {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ}
    {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} (o : H2Q3NObj C x hp)
    (hRec : o.Rec Q Nb M ε ps lim hn source plan b hb mem live) :
    ∃ hreq : ∀ z, o.D.request z < o.D.tags,
      ∀ z, h2Q3NRCnt o z ≤
        ((h2Q3Owner C o.G o.sel o.smp hreq o.entC).route z).card := by
  classical
  obtain ⟨hreq, hsmp⟩ := h2q3nmr_ho_facts C Q Nb M ε ps lim hn source plan b hb mem live o hRec
  refine ⟨hreq, fun z => ?_⟩
  set S := ownerSys C o.G o.sel o.smp hreq with hS
  have hex : ∀ e, h2Q3NRte o z e →
      ∃ g ∈ S.route z, h2q3nmrDesc C o.G o.sel o.smp hreq g = e := by
    intro e he
    obtain ⟨c, hv, p, ω, hed, hf⟩ := he
    have hω : ∀ f, ω f ∈ (o.smp (o.tau z) c f (p f)).toFinset :=
      fun f => List.mem_toFinset.2 (hf f).2.1
    refine ⟨h2q3nmrMk C o.G o.sel o.smp hreq (o.tau z) c hv
      (h2q3nmrU C o.G o.sel o.smp (o.tau z) c p ω hω) ⟨o.D.request z, hreq z⟩, ?_, ?_⟩
    · exact (h2q3nmr_route_mk C o.G o.sel o.smp hreq z _ _ _ _ _).2
        ⟨rfl, rfl, fun f => ⟨p f, ω f, hω f, rfl, (hf f).1, (hf f).2.2⟩⟩
    · rw [h2q3nmr_desc_mk]; exact hed.symm
  have hsub : {e | h2Q3NRte o z e} ⊆
      ((S.route z).image (h2q3nmrDesc C o.G o.sel o.smp hreq) : Set (List ℤ)) := by
    intro e he
    obtain ⟨g, hg, hge⟩ := hex e he
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨g, hg, hge⟩)
  calc h2Q3NRCnt o z = {e | h2Q3NRte o z e}.ncard := rfl
    _ ≤ ((S.route z).image (h2q3nmrDesc C o.G o.sel o.smp hreq) : Set (List ℤ)).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = ((S.route z).image (h2q3nmrDesc C o.G o.sel o.smp hreq)).card := Set.ncard_coe_finset _
    _ ≤ (S.route z).card := Finset.card_image_le
    _ = _ := (Finset.card_map _).symm

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersIncMcostWork` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `h2q3ninc_cost`: the per-request work is polylog times `Dm^δ`, plus the route count
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- The constant of the per-request bound. -/
def h2q3nicB (C : MixCert) (e0 : ℕ) : ℝ :=
  11^e0*(12*((C.g.sizes.length : ℝ)+1)^3+
    4*(676*((2 : ℝ)^(3*(|(C.g.c : ℝ)|+2)))^2)*((C.g.sizes.length : ℝ)+1))+23

theorem h2q3nic_lam4 (lam a : ℕ) (h : lam ≤ 5^a+5^a*5^a) : lam+5^a+1 ≤ 4*25^a := by
  have e : 5^a*5^a = 25^a := by rw [← mul_pow]; norm_num
  have h1 : 5^a ≤ 25^a := Nat.pow_le_pow_left (by norm_num) _
  have h2 : 1 ≤ 25^a := Nat.one_le_pow _ _ (by norm_num)
  omega

/-- One code of one request. -/
theorem h2q3nic_code {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (o : H2Q3NObj C x hp) (z : Fin (h2QReqs x hp)) (code : ℕ)
    (hSG : ∀ τ c f p, (o.smp τ c f p).length ≤
      5^((o.G.fam τ).U f).n+5^((o.G.fam τ).U f).n*5^((o.G.fam τ).U f).n)
    (Y a X : ℝ) (hY1 : 1 ≤ Y) (ha : 0 ≤ a) (hX : 0 ≤ X) (hSY : (h2QSites x hp : ℝ)+1 ≤ Y)
    (hLa : (o.L : ℝ)+2 ≤ a) (hFY : (o.F : ℝ) ≤ Y)
    (hunit : ∀ τ f, (25 : ℝ)^((o.G.fam τ).U f).n ≤ X) :
    ((∑ f, (h2Q3NLam o z code f+5^((o.G.fam (o.tau z)).U f).n+1)*(h2QSites x hp+1)*(o.L+2) : ℕ) : ℝ)
      ≤ Y*(4*X*Y*a) := by
  generalize hSd : h2QSites x hp = S at hSY ⊢
  push_cast
  have hterm : ∀ f : Fin o.F, (((h2Q3NLam o z code f : ℕ) : ℝ)+(5 : ℝ)^((o.G.fam (o.tau z)).U f).n+1)*
      ((S : ℝ)+1)*((o.L : ℝ)+2) ≤ 4*X*Y*a := by
    intro f
    have hl := h2q3nik_lam_le o hSG z code f
    have h4 := h2q3nic_lam4 _ _ hl
    have h4' : (((h2Q3NLam o z code f : ℕ) : ℝ)+(5 : ℝ)^((o.G.fam (o.tau z)).U f).n+1) ≤
        4*(25 : ℝ)^((o.G.fam (o.tau z)).U f).n := by exact_mod_cast h4
    have hb : (((h2Q3NLam o z code f : ℕ) : ℝ)+(5 : ℝ)^((o.G.fam (o.tau z)).U f).n+1) ≤ 4*X :=
      h4'.trans (by have := hunit (o.tau z) f; linarith)
    have hpos : (0 : ℝ) ≤ 4*X := by linarith
    have hs0 : (0 : ℝ) ≤ (S : ℝ)+1 := by positivity
    exact mul_le_mul (mul_le_mul hb hSY hs0 hpos) hLa (by positivity) (by positivity)
  calc _ ≤ ∑ _f : Fin o.F, 4*X*Y*a := Finset.sum_le_sum fun f _ => hterm f
    _ = (o.F : ℝ)*(4*X*Y*a) := by simp
    _ ≤ Y*(4*X*Y*a) := mul_le_mul_of_nonneg_right hFY (by positivity)

theorem h2q3nic_tail (F S nm : ℕ) (Y D : ℝ) (hY1 : 1 ≤ Y) (hD1 : 1 ≤ D) (hFY : (F : ℝ) ≤ Y)
    (hSY : (S : ℝ)+1 ≤ Y) (hnm : (nm : ℝ)+2 ≤ 11*Y) :
    (((F+1)*(S+1)*(nm+2)+1 : ℕ) : ℝ) ≤ 23*(Y^6*D) := by
  have h1 : ((F : ℝ)+1)*((S : ℝ)+1)*((nm : ℝ)+2) ≤ (Y+1)*Y*(11*Y) :=
    mul_le_mul (mul_le_mul (by linarith) hSY (by positivity) (by positivity)) hnm
      (by positivity) (by positivity)
  have h2 : (Y+1)*Y*(11*Y) ≤ 22*Y^3 := by nlinarith [mul_le_mul_of_nonneg_left hY1 (sq_nonneg Y)]
  have h3 : Y^3 ≤ Y^6*D := by
    calc Y^3 ≤ Y^6 := pow_le_pow_right₀ hY1 (by norm_num)
      _ = Y^6*1 := (mul_one _).symm
      _ ≤ Y^6*D := mul_le_mul_of_nonneg_left hD1 (by positivity)
  have h4 : (1 : ℝ) ≤ Y^6*D := by
    have : 1 ≤ Y^6 := one_le_pow₀ hY1
    nlinarith
  push_cast
  nlinarith

/-- The work of one request. -/
theorem h2q3nic_reqW {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (o : H2Q3NObj C x hp) (z : Fin (h2QReqs x hp)) (e0 : ℕ)
    (hSG : ∀ τ c f p, (o.smp τ c f p).length ≤
      5^((o.G.fam τ).U f).n+5^((o.G.fam τ).U f).n*5^((o.G.fam τ).U f).n)
    (Y a Xc D : ℝ) (hY1 : 1 ≤ Y) (ha1 : 1 ≤ a) (hD1 : 1 ≤ D) (hXc : 0 ≤ Xc)
    (hSY : (h2QSites x hp : ℝ)+1 ≤ Y) (hLa : (o.L : ℝ)+2 ≤ a) (hFY : (o.F : ℝ) ≤ Y)
    (hunit : ∀ τ f, (25 : ℝ)^((o.G.fam τ).U f).n ≤ Xc*Y^4*D)
    (hNC : (o.NC : ℝ) ≤ (11*Y)^e0) (hctx : ((h2Q3NCtxW o : ℕ) : ℝ) ≤ 12*a^3*Y^4)
    (hnm : (o.nmax : ℝ)+2 ≤ 11*Y) :
    (h2Q3NIReqW o z : ℝ) ≤ (11^e0*(12*a^3+4*Xc*a)+23)*Y^(e0+6)*D +
      (h2Q3NRCnt o z : ℝ)*(3+2*o.F) := by
  have hY0 : 0 ≤ Y := by linarith
  have hX0 : 0 ≤ Xc*Y^4*D := by positivity
  have hcode : ∀ code, (((h2Q3NCtxW o+∑ f, (h2Q3NLam o z code f+
      5^((o.G.fam (o.tau z)).U f).n+1)*(h2QSites x hp+1)*(o.L+2) : ℕ)) : ℝ) ≤
      12*a^3*Y^4+Y*(4*(Xc*Y^4*D)*Y*a) := by
    intro code
    rw [Nat.cast_add]
    exact add_le_add hctx (h2q3nic_code o z code hSG Y a _ hY1 (by linarith) hX0 hSY hLa hFY hunit)
  have hP : 12*a^3*Y^4+Y*(4*(Xc*Y^4*D)*Y*a) ≤ (12*a^3+4*Xc*a)*(Y^6*D) := by
    have h1 : Y^4 ≤ Y^6*D := by
      calc Y^4 ≤ Y^6 := pow_le_pow_right₀ hY1 (by norm_num)
        _ = Y^6*1 := (mul_one _).symm
        _ ≤ Y^6*D := mul_le_mul_of_nonneg_left hD1 (by positivity)
    have e : Y*(4*(Xc*Y^4*D)*Y*a) = 4*Xc*a*(Y^6*D) := by ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ 12*a^3)]
  have hSum : ((∑ code ∈ Finset.range o.NC, (h2Q3NCtxW o+∑ f, (h2Q3NLam o z code f+
      5^((o.G.fam (o.tau z)).U f).n+1)*(h2QSites x hp+1)*(o.L+2)) : ℕ) : ℝ) ≤
      (11*Y)^e0*((12*a^3+4*Xc*a)*(Y^6*D)) := by
    rw [Nat.cast_sum]
    calc _ ≤ ∑ _code ∈ Finset.range o.NC, (12*a^3+4*Xc*a)*(Y^6*D) :=
          Finset.sum_le_sum fun code _ => (hcode code).trans hP
      _ = (o.NC : ℝ)*((12*a^3+4*Xc*a)*(Y^6*D)) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hNC (by positivity)
  have hT := h2q3nic_tail o.F (h2QSites x hp) o.nmax Y D hY1 hD1 hFY hSY hnm
  have hsplit : h2Q3NIReqW o z = (∑ code ∈ Finset.range o.NC, (h2Q3NCtxW o+∑ f, (h2Q3NLam o z code f+
      5^((o.G.fam (o.tau z)).U f).n+1)*(h2QSites x hp+1)*(o.L+2)))+
      h2Q3NRCnt o z*(3+2*o.F)+((o.F+1)*(h2QSites x hp+1)*(o.nmax+2)+1) := by
    unfold h2Q3NIReqW h2Q3NCtxW
    ring
  have e : (11*Y)^e0*((12*a^3+4*Xc*a)*(Y^6*D)) = 11^e0*(12*a^3+4*Xc*a)*Y^(e0+6)*D := by
    rw [mul_pow, pow_add]; ring
  have hY6 : Y^6 ≤ Y^(e0+6) := pow_le_pow_right₀ hY1 (by omega)
  have hz : 23*(Y^6*D) ≤ 23*(Y^(e0+6)*D) := by
    have := mul_le_mul_of_nonneg_right hY6 (by linarith : (0:ℝ) ≤ D)
    linarith
  have hB : (11^e0*(12*a^3+4*Xc*a)+23)*Y^(e0+6)*D =
      11^e0*(12*a^3+4*Xc*a)*Y^(e0+6)*D+23*(Y^(e0+6)*D) := by ring
  have hc3 : (((3+2*o.F : ℕ)) : ℝ) = 3+2*(o.F : ℝ) := by push_cast; ring
  rw [hsplit, Nat.cast_add, Nat.cast_add, Nat.cast_mul, hc3, hB]
  linarith

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersIncMcostMain` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Proof of `h2q3ninc_cost`
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem h2q3nic_cast1 (a S : ℕ) (h : a+2 ≤ 11*(S+1)) : (a : ℝ)+2 ≤ 11*((S : ℝ)+1) := by
  exact_mod_cast h

theorem h2q3nic_cast2 (a S e : ℕ) (h : a ≤ (11*(S+1))^e) : (a : ℝ) ≤ (11*((S : ℝ)+1))^e := by
  exact_mod_cast h

theorem h2q3nic_asm (A T S F Rn : ℕ) (Bq K24 W c3 P : ℝ) (hBq : 0 ≤ Bq) (hK : 0 ≤ K24)
    (hA : (A : ℝ) ≤ Bq*((Rn : ℝ)*W)+c3*P) (hT : (T : ℝ)*((S : ℝ)+F+1) ≤ 2*K24*W)
    (hR1 : 1 ≤ (Rn : ℝ)) (hW1 : 1 ≤ W) :
    ((A+T*(S+F+1)+Rn+1 : ℕ) : ℝ) ≤ (Bq+2*K24+2)*((Rn : ℝ)*W)+c3*P := by
  push_cast
  have h1 : (Rn : ℝ) ≤ (Rn : ℝ)*W := by nl_lite
  have h2 : W ≤ (Rn : ℝ)*W := by nl_lite
  have h3 : 2*K24*W ≤ 2*K24*((Rn : ℝ)*W) := mul_le_mul_of_nonneg_left h2 (by first | pos_lite | positivity)
  nl_lite

set_option maxHeartbeats 1600000 in
theorem h2q3ninc_cost_done : type_of% @h2q3ninc_cost := by
  intro C Q Nb M ε ps hH
  obtain ⟨Kabs, Nabs, habs⟩ := h2q3nic_absorb (Q.F*C.g.sizes.length+Q.F+7)
  obtain ⟨KB, hKB⟩ := h2q3ngkc_env M
  set e0 : ℕ := Q.F*C.g.sizes.length with he0
  set Bq : ℝ := h2q3nicB C e0 with hBq
  refine ⟨⌈(Bq+2*24^Q.F+2)*Kabs⌉₊+(3+2*Q.F)*KB,
    max 2 (max Nabs (max Q.N (max Nb M.N))), ?_⟩
  intro lim x _ hp hn source plan b hb mem live o hRec hreg
  have hregA : h2Regular Nabs (foldedScratchOracleTask.pars x) := h2Regular_mono (by omega) hreg
  have hreg' : h2Regular (max Q.N (max Nb M.N)) (foldedScratchOracleTask.pars x) :=
    h2Regular_mono (by omega) hreg
  have hregM : h2Regular M.N (foldedScratchOracleTask.pars x) := h2Regular_mono (by omega) hreg
  have hreg0 : h2Regular 0 (foldedScratchOracleTask.pars x) := h2Regular_mono (Nat.zero_le _) hreg
  have hreg2 : h2Regular (max 0 2) (foldedScratchOracleTask.pars x) :=
    h2Regular_mono (by omega) hreg
  have hR1 := h2q3nsc_reqs_pos x hp 0 hreg2
  obtain ⟨hFQ, hSz, hUM, hcard, hInv⟩ := h2q3nic_facts hH o hRec hreg'
  obtain ⟨hreq, hlink⟩ := h2q3nic_link o hRec
  have hat := h2q3nik_atoms o hRec
  dsimp only at hat
  obtain ⟨hF0, hFS, hT0, hL, hT1, hNC1, hnm1, hnS⟩ := hat
  obtain ⟨-, hε0, hε1, hFε⟩ := hH.2.2
  rw [← hFQ] at hFε
  have hSG : ∀ τ c f p, (o.smp τ c f p).length ≤
      5^((o.G.fam τ).U f).n+5^((o.G.fam τ).U f).n*5^((o.G.fam τ).U f).n := by
    obtain ⟨-, -, -, -, -, -, -, hSG, -⟩ := hRec
    exact fun τ c f p => hSG.2.1 τ c f p
  have hNCe : o.NC = (o.nmax+1)^(o.F*(o.L+1)) := hRec.2.2.2.2.2.2.2.2
  have hm2 := h2q3nsc_two_m_le x hp
  have hτ0 : Fin o.T := ⟨0, hT0⟩
  obtain ⟨-, -, -, -, hLn⟩ := h2q3nsm_base_facts o hRec
  have hnmax : o.nmax+2 ≤ 11*(h2QSites x hp+1) := by
    have h1 := hSz.2.2.2 hτ0
    have h2 := hSz.2.1 hτ0
    rw [h2] at h1
    have := (hLn hτ0).2
    omega
  -- real atoms
  set Y : ℝ := (h2QSites x hp : ℝ)+1 with hY
  set a : ℝ := (C.g.sizes.length : ℝ)+1 with ha
  set Xc : ℝ := 676*((2 : ℝ)^(3*(|(C.g.c : ℝ)|+2)))^2 with hXc
  set D : ℝ := h2q3nicD x hp with hD
  have hY1 : 1 ≤ Y := by
    have : (0 : ℝ) ≤ h2QSites x hp := Nat.cast_nonneg _
    linarith
  have ha1 : 1 ≤ a := by
    have : (0 : ℝ) ≤ C.g.sizes.length := Nat.cast_nonneg _
    linarith
  have hD1 : 1 ≤ D := Real.one_le_rpow (one_le_pow₀ (by norm_num)) (by first | pos_lite | positivity)
  have hXc0 : 0 ≤ Xc := by positivity
  have hm1 : ((mid x hp : ℝ)+1) ≤ Y := by
    have : (mid x hp : ℝ) ≤ h2QSites x hp := by exact_mod_cast (by omega : mid x hp ≤ h2QSites x hp)
    linarith
  have hFY : (o.F : ℝ) ≤ Y := by
    have : (o.F : ℝ) ≤ h2QSites x hp := by exact_mod_cast hFS
    linarith
  have hunit : ∀ τ f, (25 : ℝ)^((o.G.fam τ).U f).n ≤ Xc*Y^4*D := fun τ f =>
    h2q3nsc_unit' o.G hSz hUM hε1 hFε Y hm1 hFY τ f
  have hLa : (o.L : ℝ)+2 ≤ a := by
    have : (o.L : ℝ)+1 ≤ C.g.sizes.length := by exact_mod_cast hL
    linarith
  have hctx := h2q3nsc_ctx_bound o C.g.sizes.length hFS hL hnmax
  have hnm : (o.nmax : ℝ)+2 ≤ 11*Y := by
    exact h2q3nic_cast1 _ _ hnmax
  have hNC : (o.NC : ℝ) ≤ (11*Y)^e0 := by
    have h1 : o.NC ≤ (11*(h2QSites x hp+1))^(o.F*(o.L+1)) := by
      rw [hNCe]; exact Nat.pow_le_pow_left (by omega) _
    have h2 : (11*(h2QSites x hp+1))^(o.F*(o.L+1)) ≤ (11*(h2QSites x hp+1))^e0 := by
      refine Nat.pow_le_pow_right (by omega) ?_
      rw [he0, ← hFQ]
      exact Nat.mul_le_mul_left _ hL
    exact h2q3nic_cast2 _ _ _ (h1.trans h2)
  have hreqW := fun z => h2q3nic_reqW o z e0 hSG Y a Xc D hY1 ha1 hD1 hXc0 (le_refl _) hLa hFY
    hunit hNC hctx hnm
  have hFQr : (o.F : ℝ) = Q.F := by exact_mod_cast hFQ
  have hBq' : Bq = 11^e0*(12*a^3+4*Xc*a)+23 := rfl
  have hsum' : ((∑ z, h2Q3NRCnt o z : ℕ) : ℝ) ≤ M.rowC*(x.n : ℝ)^(savedHighSparseIncidenceExponent
        (h2Phase (foldedScratchOracleTask.pars x)) M.rate) := by
    have hI := (hInv hreq hregM).2.2
    have : ∑ z, h2Q3NRCnt o z ≤ ∑ z, ((h2Q3Owner C o.G o.sel o.smp hreq o.entC).route z).card :=
      Finset.sum_le_sum fun z _ => hlink z
    exact (Nat.cast_le.mpr this).trans hI
  have hB := hKB x hreg0 (∑ z, h2Q3NRCnt o z) hsum'
  set E : ℝ := (h2Env (foldedScratchOracleTask.pars x) : ℝ) with hE
  have hE0 : 0 ≤ E := Nat.cast_nonneg _
  have hP : ((∑ z, h2Q3NRCnt o z : ℕ) : ℝ) ≤ KB*(E+1) := by
    have hlog : (1 : ℝ) ≤ (Nat.log 2 x.n : ℕ)+1 := by
      have : (0 : ℝ) ≤ (Nat.log 2 x.n : ℕ) := Nat.cast_nonneg _
      linarith
    have h0 : (0 : ℝ) ≤ ((∑ z, h2Q3NRCnt o z : ℕ) : ℝ) := Nat.cast_nonneg _
    have hB' : ((∑ z, h2Q3NRCnt o z : ℕ) : ℝ)*(((Nat.log 2 x.n : ℕ) : ℝ)+1) ≤ KB*(E+1) := by
      exact_mod_cast hB
    calc ((∑ z, h2Q3NRCnt o z : ℕ) : ℝ) = ((∑ z, h2Q3NRCnt o z : ℕ) : ℝ)*1 := (mul_one _).symm
      _ ≤ ((∑ z, h2Q3NRCnt o z : ℕ) : ℝ)*(((Nat.log 2 x.n : ℕ) : ℝ)+1) := mul_le_mul_of_nonneg_left hlog h0
      _ ≤ _ := hB'
  -- the request count
  have hR : h2QReqs x hp = x.len*(h2QSites x hp+1) := by
    unfold h2QReqs h2QSites runs
    congr 1
    omega
  have hRr : ((h2QReqs x hp : ℕ) : ℝ) = (x.len : ℝ)*Y := by
    rw [hR, Nat.cast_mul, Nat.cast_succ, hY]
  have hR1r : (1 : ℝ) ≤ (h2QReqs x hp : ℕ) := by exact_mod_cast hR1
  have hsumR : ((∑ z, h2Q3NIReqW o z : ℕ) : ℝ) ≤
      ((h2QReqs x hp : ℕ) : ℝ)*(Bq*Y^(e0+6)*D)+(3+2*Q.F)*((∑ z, h2Q3NRCnt o z : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    have hPs : (∑ z, (h2Q3NRCnt o z : ℝ)) = ((∑ z, h2Q3NRCnt o z : ℕ) : ℝ) :=
      (Nat.cast_sum _ _).symm
    calc (∑ z, (h2Q3NIReqW o z : ℝ)) ≤ ∑ z : Fin (h2QReqs x hp),
          (Bq*Y^(e0+6)*D+(h2Q3NRCnt o z : ℝ)*(3+2*Q.F)) :=
          Finset.sum_le_sum fun z _ => by
            have := hreqW z; rw [hFQr] at this; rw [hBq']; exact this
      _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul (f := fun z => (h2Q3NRCnt o z : ℝ)), hPs]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  -- the other terms
  have hTb := h2Q3_T_le o.G hSz hcard
  have hT24 : (o.T : ℝ) ≤ (24*Y)^Q.F := by
    rw [hFQ] at hTb
    exact hTb.trans (pow_le_pow_left₀ (by first | pos_lite | positivity) (by linarith) _)
  set G : ℕ := e0+Q.F+6 with hG
  set W : ℝ := Y^G*D with hW
  have hW1 : 1 ≤ W := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hY1) hD1
  have hY6 : Y^(e0+6) ≤ Y^G := pow_le_pow_right₀ hY1 (by omega)
  have hTS : (o.T : ℝ)*((h2QSites x hp : ℝ)+o.F+1) ≤ 2*24^Q.F*W := by
    have h1 : (h2QSites x hp : ℝ)+o.F+1 ≤ 2*Y := by
      have : (o.F : ℝ) ≤ h2QSites x hp := by exact_mod_cast hFS
      rw [hY]; linarith
    have h2 : (o.T : ℝ)*((h2QSites x hp : ℝ)+o.F+1) ≤ (24*Y)^Q.F*(2*Y) :=
      mul_le_mul hT24 h1 (by first | pos_lite | positivity) (by first | pos_lite | positivity)
    have h3 : (24*Y)^Q.F*(2*Y) = 2*24^Q.F*Y^(Q.F+1) := by rw [mul_pow]; ring
    have h4 : Y^(Q.F+1) ≤ Y^G := pow_le_pow_right₀ hY1 (by omega)
    have h5 : Y^(Q.F+1) ≤ W := by
      calc Y^(Q.F+1) ≤ Y^G := h4
        _ = Y^G*1 := (mul_one _).symm
        _ ≤ Y^G*D := mul_le_mul_of_nonneg_left hD1 (by first | pos_lite | positivity)
    rw [h3] at h2
    linarith [mul_le_mul_of_nonneg_left h5 (by positivity : (0:ℝ) ≤ 2*24^Q.F)]
  have habs' := habs x hp hregA
  have hZc : ((h2QReqs x hp : ℕ) : ℝ)*W ≤ Kabs*(E+1) := by
    have e : ((h2QReqs x hp : ℕ) : ℝ)*W = (x.len : ℝ)*(Y^(Q.F*C.g.sizes.length+Q.F+7)*D) := by
      rw [hRr, hW, hG, he0]; ring
    rw [e]
    exact habs'
  have hBq0 : 0 ≤ Bq := by rw [hBq']; positivity
  have hB1 : ((h2QReqs x hp : ℕ) : ℝ)*(Bq*Y^(e0+6)*D) ≤ Bq*(((h2QReqs x hp : ℕ) : ℝ)*W) := by
    have : Y^(e0+6)*D ≤ W := mul_le_mul_of_nonneg_right hY6 (by linarith)
    linarith [mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ ((h2QReqs x hp : ℕ) : ℝ)*Bq)]
  have hmain := h2q3nic_asm (∑ z, h2Q3NIReqW o z) o.T (h2QSites x hp) o.F (h2QReqs x hp) Bq
    (24^Q.F) W (3+2*Q.F) ((∑ z, h2Q3NRCnt o z : ℕ) : ℝ) hBq0 (by first | pos_lite | positivity)
    (hsumR.trans (by linarith [hB1])) hTS hR1r hW1
  have hK : (Bq+2*24^Q.F+2)*Kabs ≤ (⌈(Bq+2*24^Q.F+2)*Kabs⌉₊ : ℝ) := Nat.le_ceil _
  have hBn0 : 0 ≤ Bq+2*24^Q.F+2 := by positivity
  refine (Nat.cast_le (α := ℝ)).mp ?_
  refine hmain.trans ?_
  have h1 : (Bq+2*24^Q.F+2)*(((h2QReqs x hp : ℕ) : ℝ)*W) ≤ (Bq+2*24^Q.F+2)*(Kabs*(E+1)) :=
    mul_le_mul_of_nonneg_left hZc hBn0
  have h2 : (3+2*(Q.F : ℝ))*((∑ z, h2Q3NRCnt o z : ℕ) : ℝ) ≤ (3+2*(Q.F : ℝ))*(KB*(E+1)) :=
    mul_le_mul_of_nonneg_left hP (by first | pos_lite | positivity)
  have h3 : (Bq+2*24^Q.F+2)*Kabs*(E+1) ≤ (⌈(Bq+2*24^Q.F+2)*Kabs⌉₊ : ℝ)*(E+1) :=
    mul_le_mul_of_nonneg_right hK (by linarith)
  have hcast : (((⌈(Bq+2*24^Q.F+2)*Kabs⌉₊+(3+2*Q.F)*KB)*
      (h2Env (foldedScratchOracleTask.pars x)+1) : ℕ) : ℝ) =
      ((⌈(Bq+2*24^Q.F+2)*Kabs⌉₊ : ℝ)+(3+2*(Q.F : ℝ))*KB)*(E+1) := by
    rw [hE]; push_cast; ring
  rw [hcast]
  linarith [h1, h2, h3]

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2q3ninc_cost_done

end

/-! ### merged from `FrontierH2_Q3_OwnersLibP0` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners library `prod` (h2q3nlp_): the program and counter arithmetic

Registers: `0 F, 1 tab, 2 hdr, 3 hl, 4 iw, 5 out`; `6 z` (some unit empty), `7 R` (rows),
`8 u, 9 cnt` (unit scan), `10 W = hl+F*iw`, `11 k, 12 s, 13 jc` (header copy),
`15 jf, 16 f, 17 ptr, 18 cnt, 19 inner, 20 w, 21 col, 22 a, 23 b, 24 kk` (columns).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

/-- The count of unit `u` into register 9. -/
def h2q3nlpLdCnt : Stmt := .set 9 (M (v 1 +' (v 8 *' k 2) +' k 1))

def h2q3nlpZero : Stmt :=
  Stmt.for 8 (v 0) (h2q3nlpLdCnt ;; .ite (v 9 =' k 0) (.set 6 (k 1)) .skip)

def h2q3nlpMul : Stmt := Stmt.for 8 (v 0) (h2q3nlpLdCnt ;; .set 7 (v 7 *' v 9))

def h2q3nlpHdr : Stmt :=
  Stmt.for 11 (v 7) (.set 12 (v 5 +' (v 11 *' v 10)) ;; h2q3sCopy 2 12 3 13)

/-- The counter update after storing one cell. -/
def h2q3nlpCtr : Stmt :=
  .set 23 (v 23 +' k 1) ;;
    .ite (v 23 =' v 19) (.set 23 (k 0) ;; .set 22 (v 22 +' k 1) ;;
      .ite (v 22 =' v 18) (.set 22 (k 0)) .skip) .skip

def h2q3nlpKk : Stmt :=
  Stmt.for 24 (v 7) (.store (v 5 +' (v 24 *' v 10) +' v 21) (M (v 17 +' (v 22 *' v 4) +' v 20)) ;;
    h2q3nlpCtr)

def h2q3nlpW : Stmt :=
  Stmt.for 20 (v 4) (.set 21 (v 3 +' (v 16 *' v 4) +' v 20) ;; .set 22 (k 0) ;; .set 23 (k 0) ;;
    h2q3nlpKk)

def h2q3nlpF : Stmt :=
  Stmt.for 15 (v 0) (.set 16 (v 0 -' (v 15 +' k 1)) ;; .set 17 (M (v 1 +' (v 16 *' k 2))) ;;
    .set 18 (M (v 1 +' (v 16 *' k 2) +' k 1)) ;; h2q3nlpW ;; .set 19 (v 19 *' v 18))

def h2q3nlpBody : Stmt :=
  .set 6 (k 0) ;; h2q3nlpZero ;; .set 7 (k 1 -' v 6) ;; h2q3nlpMul ;;
    .ite (v 6 =' k 0) (.set 10 (v 3 +' (v 0 *' v 4)) ;; h2q3nlpHdr ;; .set 19 (k 1) ;; h2q3nlpF)
      .skip ;;
    .set 0 (v 7)

theorem h2q3nlp_cnt_succ (j n : ℕ) (hn : 0 < n) :
    ((j % n + 1 = n → (j+1) % n = 0 ∧ (j+1) / n = j / n + 1) ∧
     (j % n + 1 ≠ n → (j+1) % n = j % n + 1 ∧ (j+1) / n = j / n)) := by
  have hm : j % n < n := Nat.mod_lt _ hn
  have hd := Nat.div_add_mod j n
  constructor
  · intro h
    have e : j + 1 = n * (j / n + 1) := by rw [Nat.mul_add]; omega
    rw [e, Nat.mul_mod_right, Nat.mul_div_cancel_left _ hn]
    exact ⟨rfl, rfl⟩
  · intro h
    have e : j + 1 = (j % n + 1) + n * (j / n) := by omega
    have hlt : j % n + 1 < n := by omega
    rw [e, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hn, Nat.mod_eq_of_lt hlt,
      Nat.div_eq_of_lt hlt]
    exact ⟨rfl, by simp⟩

theorem h2q3nlp_mod_succ (x n : ℕ) (hn : 0 < n) :
    (x % n + 1 = n → (x+1) % n = 0) ∧ (x % n + 1 ≠ n → (x+1) % n = x % n + 1) := by
  have := h2q3nlp_cnt_succ x n hn
  exact ⟨fun h => (this.1 h).1, fun h => (this.2 h).1⟩

theorem h2q3nlp_addr_inj {k k' c c' W : ℕ} (h : k*W+c = k'*W+c') (hc : c < W) (hc' : c' < W) :
    k = k' ∧ c = c' := by
  have h1 : (k*W+c) / W = k := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hc]; rfl
  have h2 : (k'*W+c') / W = k' := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hc']; rfl
  have hk : k = k' := by rw [← h1, ← h2, h]
  subst hk
  exact ⟨rfl, by omega⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersLibP1` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners library `prod` (h2q3nlp_): the innermost loop (one column, all rows)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

section KK

variable {lim : Limits} {P : Program} {d : ℕ}

def h2q3nlpKkI (R W out ptr cnt inner col : ℕ) (Vw : ℕ → ℤ) (σ0 : State) (r0 : Set ℤ) (j : ℕ)
    (σ : State) (r : Set ℤ) : Prop :=
  (∀ x, x ≠ 22 → x ≠ 23 → x ≠ 24 → σ.loc x = σ0.loc x) ∧
  σ.loc 22 = ((j / inner % cnt : ℕ) : ℤ) ∧ σ.loc 23 = ((j % inner : ℕ) : ℤ) ∧ r0 ⊆ r ∧
  (∀ k < j, σ.mem (out+k*W+col) = Vw (k/inner % cnt) ∧ ((out+k*W+col : ℕ) : ℤ) ∈ r) ∧
  (∀ y, (∀ k < j, y ≠ out+k*W+col) → σ.mem y = σ0.mem y)

theorem h2q3nlp_kkI_upd {R W out ptr cnt inner col : ℕ} {Vw : ℕ → ℤ} {σ0 : State} {r0 : Set ℤ}
    {j : ℕ} {σ : State} {r : Set ℤ} (h24 : σ.loc 24 = j)
    (h : (∀ x, x ≠ 22 → x ≠ 23 → x ≠ 24 → σ.loc x = σ0.loc x) ∧
      σ.loc 22 = (((j+1) / inner % cnt : ℕ) : ℤ) ∧ σ.loc 23 = (((j+1) % inner : ℕ) : ℤ) ∧ r0 ⊆ r ∧
      (∀ k < j+1, σ.mem (out+k*W+col) = Vw (k/inner % cnt) ∧ ((out+k*W+col : ℕ) : ℤ) ∈ r) ∧
      (∀ y, (∀ k < j+1, y ≠ out+k*W+col) → σ.mem y = σ0.mem y)) :
    σ.loc 24 = j ∧ h2q3nlpKkI R W out ptr cnt inner col Vw σ0 r0 (j+1)
      { σ with loc := Function.update σ.loc 24 ((j : ℤ)+1) } r := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h24, ?_, ?_, ?_, h4, h5, h6⟩
  · intro x hx1 hx2 hx3
    simp only [Function.update_apply, if_neg hx3]; exact h1 x hx1 hx2 hx3
  · simp only [Function.update_apply]; rw [if_neg (by omega)]; exact h2
  · simp only [Function.update_apply]; rw [if_neg (by omega)]; exact h3


set_option maxHeartbeats 1000000 in
theorem h2q3nlp_kk_round (hS : Std lim) {R W out ptr cnt inner iw col w : ℕ} {Vw : ℕ → ℤ}
    {σ0 : State} {r0 : Set ℤ}
    (l4 : σ0.loc 4 = iw) (l5 : σ0.loc 5 = out) (l7 : σ0.loc 7 = R) (l10 : σ0.loc 10 = W)
    (l17 : σ0.loc 17 = ptr) (l18 : σ0.loc 18 = cnt) (l19 : σ0.loc 19 = inner)
    (l20 : σ0.loc 20 = w) (l21 : σ0.loc 21 = col)
    (hinner : 0 < inner) (hcnt : 0 < cnt) (hcw : col < W) (hiR : inner ≤ R) (hcR : cnt ≤ R)
    (hRw : (R : ℤ) ≤ lim.word) (hsp : out + R*W ≤ lim.space)
    (hsrc : ∀ a < cnt, ptr + a*iw + w < out ∧ ((ptr+a*iw+w : ℕ) : ℤ) ∈ r0 ∧
      σ0.mem (ptr+a*iw+w) = Vw a)
    {j : ℕ} {σ : State} {r : Set ℤ} (hj : j < R) (hl : σ.loc 24 = j)
    (hI : h2q3nlpKkI R W out ptr cnt inner col Vw σ0 r0 j σ r) :
    IEnds lim P d (.store (v 5 +' (v 24 *' v 10) +' v 21) (M (v 17 +' (v 22 *' v 4) +' v 20)) ;;
      h2q3nlpCtr) σ r 50 fun σ' r' => σ'.loc 24 = j ∧
        h2q3nlpKkI R W out ptr cnt inner col Vw σ0 r0 (j+1)
          { σ' with loc := Function.update σ'.loc 24 ((j : ℤ)+1) } r' := by
  obtain ⟨hloc, h22, h23, hr, hA, hB⟩ := hI
  have hw100 := hS.const_le
  have hsw := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  have m4 : σ.loc 4 = iw := by rw [hloc 4 (by omega) (by omega) (by omega)]; exact l4
  have m5 : σ.loc 5 = out := by rw [hloc 5 (by omega) (by omega) (by omega)]; exact l5
  have m10 : σ.loc 10 = W := by rw [hloc 10 (by omega) (by omega) (by omega)]; exact l10
  have m17 : σ.loc 17 = ptr := by rw [hloc 17 (by omega) (by omega) (by omega)]; exact l17
  have m18 : σ.loc 18 = cnt := by rw [hloc 18 (by omega) (by omega) (by omega)]; exact l18
  have m19 : σ.loc 19 = inner := by rw [hloc 19 (by omega) (by omega) (by omega)]; exact l19
  have m20 : σ.loc 20 = w := by rw [hloc 20 (by omega) (by omega) (by omega)]; exact l20
  have m21 : σ.loc 21 = col := by rw [hloc 21 (by omega) (by omega) (by omega)]; exact l21
  set a := j / inner % cnt with ha
  have halt : a < cnt := Nat.mod_lt _ hcnt
  obtain ⟨hs1, hs2, hs3⟩ := hsrc a halt
  have hjW : j*W + W ≤ R*W := by nlinarith
  have hadr : out + j*W + col < lim.space := by nlinarith
  have hmsrc : σ.mem (ptr+a*iw+w) = Vw a := by
    rw [hB _ (fun k hk => by have : k*W ≤ j*W := Nat.mul_le_mul_right _ (by omega); omega)]
    exact hs3
  have pa : IPR lim σ r (v 5 +' (v 24 *' v 10) +' v 21) ((out+j*W+col : ℕ) : ℤ) :=
    IPR.addN (IPR.addN (IPR.var m5) (IPR.mulN (IPR.var hl) (IPR.var m10)
      (cS _ (by nlinarith))) (cS _ (by omega))) (IPR.var m21) (cS _ (by omega))
  have pe : IPR lim σ r (M (v 17 +' (v 22 *' v 4) +' v 20)) (Vw a) :=
    IPR.load (IPR.addN (IPR.addN (IPR.var m17) (IPR.mulN (IPR.var h22) (IPR.var m4)
      (cS _ (by omega))) (cS _ (by omega))) (IPR.var m20) (cS _ (by omega))) (by omega) hmsrc
      (hr hs2)
  refine IEnds.storeI pa pe hadr (by simp [Expr.cost]) fun σ1 sl sv sm => ?_
  have cR : ∀ x : ℕ, x ≤ R → (x : ℤ) ≤ lim.word := fun x hx => le_trans (by exact_mod_cast hx) hRw
  have hA1 : ∀ k < j+1, σ1.mem (out+k*W+col) = Vw (k/inner % cnt) ∧
      ((out+k*W+col : ℕ) : ℤ) ∈ insert ((out+j*W+col : ℕ) : ℤ) r := by
    intro k hk
    by_cases hkj : k = j
    · subst hkj; exact ⟨sv, Set.mem_insert _ _⟩
    · have hne : out+k*W+col ≠ out+j*W+col := fun h =>
        hkj (h2q3nlp_addr_inj (by omega) hcw hcw).1
      obtain ⟨h1, h2⟩ := hA k (by omega)
      exact ⟨by rw [sm _ hne]; exact h1, Set.mem_insert_of_mem _ h2⟩
  have hB1 : ∀ y, (∀ k < j+1, y ≠ out+k*W+col) → σ1.mem y = σ0.mem y := by
    intro y hy
    rw [sm y (hy j (by omega))]; exact hB y (fun k hk => hy k (by omega))
  have hr1 : r0 ⊆ insert ((out+j*W+col : ℕ) : ℤ) r := hr.trans (Set.subset_insert _ _)
  have g22 : σ1.loc 22 = ((a : ℕ) : ℤ) := by rw [sl]; exact h22
  have g23 : σ1.loc 23 = ((j % inner : ℕ) : ℤ) := by rw [sl]; exact h23
  have g19 : σ1.loc 19 = inner := by rw [sl]; exact m19
  have g18 : σ1.loc 18 = cnt := by rw [sl]; exact m18
  have g24 : σ1.loc 24 = j := by rw [sl]; exact hl
  have gl : ∀ x, x ≠ 22 → x ≠ 23 → x ≠ 24 → σ1.loc x = σ0.loc x := fun x h1 h2 h3 => by
    rw [sl]; exact hloc x h1 h2 h3
  have hb1 : j % inner < inner := Nat.mod_lt _ hinner
  have hcs := h2q3nlp_cnt_succ j inner hinner
  have hms := h2q3nlp_mod_succ (j/inner) cnt hcnt
  unfold h2q3nlpCtr
  refine IEnds.setI (IPR.addN (IPR.var g23) (IPR.const (n := 1) (by omega)) (cR _ (by omega)))
    (by simp [Expr.cost]) fun σ2 e23 f2 m2 => ?_
  have k19 : σ2.loc 19 = inner := by rw [f2 19 (by omega)]; exact g19
  have k18 : σ2.loc 18 = cnt := by rw [f2 18 (by omega)]; exact g18
  have k22 : σ2.loc 22 = ((a : ℕ) : ℤ) := by rw [f2 22 (by omega)]; exact g22
  have k24 : σ2.loc 24 = j := by rw [f2 24 (by omega)]; exact g24
  have kl : ∀ x, x ≠ 22 → x ≠ 23 → x ≠ 24 → σ2.loc x = σ0.loc x := fun x h1 h2 h3 => by
    rw [f2 x h2]; exact gl x h1 h2 h3
  refine IEnds.iteL (ICR.eq (IPR.var e23) (IPR.var k19)) (fun ht => ?_) (fun ht => ?_)
    (by simp [Expr.cost, Cond.cost])
  · have ht' : j % inner + 1 = inner := by exact_mod_cast ht
    refine IEnds.setI (IPR.const (n := 0) (by omega)) (by simp [Expr.cost]) fun σ3 e23 f3 m3 => ?_
    have k22 : σ3.loc 22 = ((a : ℕ) : ℤ) := by rw [f3 22 (by omega)]; exact k22
    have k18 : σ3.loc 18 = cnt := by rw [f3 18 (by omega)]; exact k18
    have k24 : σ3.loc 24 = j := by rw [f3 24 (by omega)]; exact k24
    have kl : ∀ x, x ≠ 22 → x ≠ 23 → x ≠ 24 → σ3.loc x = σ0.loc x := fun x h1 h2 h3 => by
      rw [f3 x h2]; exact kl x h1 h2 h3
    refine IEnds.setI (IPR.addN (IPR.var k22) (IPR.const (n := 1) (by omega)) (cR _ (by omega)))
      (by simp [Expr.cost]) fun σ4 e22 f4 m4' => ?_
    have k18 : σ4.loc 18 = cnt := by rw [f4 18 (by omega)]; exact k18
    have k23 : σ4.loc 23 = ((0 : ℕ) : ℤ) := by rw [f4 23 (by omega)]; exact e23
    have k24 : σ4.loc 24 = j := by rw [f4 24 (by omega)]; exact k24
    have kl : ∀ x, x ≠ 22 → x ≠ 23 → x ≠ 24 → σ4.loc x = σ0.loc x := fun x h1 h2 h3 => by
      rw [f4 x h1]; exact kl x h1 h2 h3
    have hmem : σ4.mem = σ1.mem := by rw [m4', m3, m2]
    refine IEnds.iteL (ICR.eq (IPR.var e22) (IPR.var k18)) (fun ht2 => ?_) (fun ht2 => ?_)
      (by simp [Expr.cost, Cond.cost])
    · have ht2' : a + 1 = cnt := by exact_mod_cast ht2
      refine IEnds.setLP (IPR.const (n := 0) (by omega)) (by simp [Expr.cost]) fun σ5 e22 f5 m5' => ?_
      have hmem : σ5.mem = σ1.mem := by rw [m5', m4', m3, m2]
      refine h2q3nlp_kkI_upd (by rw [f5 24 (by omega)]; exact k24) ⟨?_, ?_, ?_, hr1, ?_, ?_⟩
      · intro x h1 h2 h3; rw [f5 x h1]; exact kl x h1 h2 h3
      · rw [e22, (hcs.1 ht').2, hms.1 ht2']
      · rw [f5 23 (by omega), k23, (hcs.1 ht').1]
      · intro k hk; rw [hmem]; exact hA1 k hk
      · intro y hy; rw [hmem]; exact hB1 y hy
    · have ht2' : a + 1 ≠ cnt := fun h => ht2 (by exact_mod_cast h)
      refine IEnds.skip (h2q3nlp_kkI_upd k24 ⟨kl, ?_, ?_, hr1, ?_, ?_⟩)
      · rw [e22, (hcs.1 ht').2, hms.2 ht2']
      · rw [k23, (hcs.1 ht').1]
      · intro k hk; rw [hmem]; exact hA1 k hk
      · intro y hy; rw [hmem]; exact hB1 y hy
  · have ht' : j % inner + 1 ≠ inner := fun h => ht (by exact_mod_cast h)
    have hmem : σ2.mem = σ1.mem := m2
    refine IEnds.skip (h2q3nlp_kkI_upd k24 ⟨kl, ?_, ?_, hr1, ?_, ?_⟩)
    · rw [k22, (hcs.2 ht').2]
    · rw [e23, (hcs.2 ht').1]
    · intro k hk; rw [hmem]; exact hA1 k hk
    · intro y hy; rw [hmem]; exact hB1 y hy

theorem h2q3nlp_kk (hS : Std lim) {R W out ptr cnt inner iw col w : ℕ} {Vw : ℕ → ℤ}
    {σ : State} {r : Set ℤ}
    (l4 : σ.loc 4 = iw) (l5 : σ.loc 5 = out) (l7 : σ.loc 7 = R) (l10 : σ.loc 10 = W)
    (l17 : σ.loc 17 = ptr) (l18 : σ.loc 18 = cnt) (l19 : σ.loc 19 = inner)
    (l20 : σ.loc 20 = w) (l21 : σ.loc 21 = col) (l22 : σ.loc 22 = 0) (l23 : σ.loc 23 = 0)
    (hinner : 0 < inner) (hcnt : 0 < cnt) (hcw : col < W) (hiR : inner ≤ R) (hcR : cnt ≤ R)
    (hRw : (R : ℤ) ≤ lim.word) (hsp : out + R*W ≤ lim.space)
    (hsrc : ∀ a < cnt, ptr + a*iw + w < out ∧ ((ptr+a*iw+w : ℕ) : ℤ) ∈ r ∧
      σ.mem (ptr+a*iw+w) = Vw a) :
    IEnds lim P d h2q3nlpKk σ r (60*R+20) fun σ' r' =>
      (∀ x, x ≠ 22 → x ≠ 23 → x ≠ 24 → σ'.loc x = σ.loc x) ∧ r ⊆ r' ∧
      (∀ k < R, σ'.mem (out+k*W+col) = Vw (k/inner % cnt) ∧ ((out+k*W+col : ℕ) : ℤ) ∈ r') ∧
      (∀ y, (∀ k < R, y ≠ out+k*W+col) → σ'.mem y = σ.mem y) := by
  unfold h2q3nlpKk
  refine IEnds.for (fun j σ1 r1 => h2q3nlpKkI R W out ptr cnt inner col Vw σ r j σ1 r1) R 50
    ?_ ?_ ?_ ?_ hRw (by simp [Expr.cost]; omega)
  · refine ⟨fun x h1 h2 h3 => ?_, ?_, ?_, subset_rfl, fun k hk => by omega, fun y _ => rfl⟩
    · simp only [Function.update_apply, if_neg h3]
    · simp only [Function.update_apply]; rw [if_neg (by omega), l22]; simp
    · simp only [Function.update_apply]; rw [if_neg (by omega), l23]; simp
  · intro j σ1 r1 hj hl hI
    exact h2q3nlp_kk_round hS l4 l5 l7 l10 l17 l18 l19 l20 l21 hinner hcnt hcw hiR hcR hRw hsp
      hsrc hj hl hI
  · intro σ1 r1 hl hI
    obtain ⟨h1, -, -, h4, h5, h6⟩ := hI
    exact ⟨h1, h4, h5, h6⟩
  · intro j σ1 r1 hj hl hI
    have : σ1.loc 7 = R := by rw [hI.1 7 (by omega) (by omega) (by omega)]; exact l7
    exact ⟨trivial, by simpa [Expr.val] using this, trivial⟩

end KK

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersLibP2` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners library `prod` (h2q3nlp_): the column loop (all columns of one unit)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

section WW

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The invariant of the column loop after `j` columns of unit `f`. -/
def h2q3nlpWI (R W out cnt inner iw hl f : ℕ) (Vm : ℕ → ℕ → ℤ) (σ0 : State) (r0 : Set ℤ)
    (j : ℕ) (σ : State) (r : Set ℤ) : Prop :=
  (∀ x, x ≠ 20 → x ≠ 21 → x ≠ 22 → x ≠ 23 → x ≠ 24 → σ.loc x = σ0.loc x) ∧ r0 ⊆ r ∧
  (∀ k < R, ∀ w < j, σ.mem (out+k*W+(hl+f*iw+w)) = Vm (k/inner % cnt) w ∧
    ((out+k*W+(hl+f*iw+w) : ℕ) : ℤ) ∈ r) ∧
  (∀ y, (∀ k < R, ∀ w < j, y ≠ out+k*W+(hl+f*iw+w)) → σ.mem y = σ0.mem y)

set_option maxHeartbeats 1000000 in
theorem h2q3nlp_w_round (hS : Std lim) {R W out ptr cnt inner iw hl f F : ℕ} {Vm : ℕ → ℕ → ℤ}
    {σ0 : State} {r0 : Set ℤ}
    (l3 : σ0.loc 3 = hl) (l4 : σ0.loc 4 = iw) (l5 : σ0.loc 5 = out) (l7 : σ0.loc 7 = R)
    (l10 : σ0.loc 10 = W) (l16 : σ0.loc 16 = f) (l17 : σ0.loc 17 = ptr) (l18 : σ0.loc 18 = cnt)
    (l19 : σ0.loc 19 = inner) (hf : f < F) (hW : W = hl + F*iw)
    (hinner : 0 < inner) (hcnt : 0 < cnt) (hiR : inner ≤ R) (hcR : cnt ≤ R)
    (hRw : (R : ℤ) ≤ lim.word) (hsp : out + R*W ≤ lim.space)
    (hsrc : ∀ a < cnt, ∀ w < iw, ptr + a*iw + w < out ∧ ((ptr+a*iw+w : ℕ) : ℤ) ∈ r0 ∧
      σ0.mem (ptr+a*iw+w) = Vm a w)
    {j : ℕ} {σ : State} {r : Set ℤ} (hj : j < iw) (hl20 : σ.loc 20 = j)
    (hI : h2q3nlpWI R W out cnt inner iw hl f Vm σ0 r0 j σ r) :
    IEnds lim P d (.set 21 (v 3 +' (v 16 *' v 4) +' v 20) ;; .set 22 (k 0) ;; .set 23 (k 0) ;;
      h2q3nlpKk) σ r (60*R+80) fun σ' r' => σ'.loc 20 = j ∧
        h2q3nlpWI R W out cnt inner iw hl f Vm σ0 r0 (j+1)
          { σ' with loc := Function.update σ'.loc 20 ((j : ℤ)+1) } r' := by
  obtain ⟨hloc, hr, hA, hB⟩ := hI
  have hsw := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  have hR1 : 1 ≤ R := le_trans hcnt hcR
  have hWR : W ≤ R*W := Nat.le_mul_of_pos_left _ hR1
  have hfi : (f+1)*iw ≤ F*iw := Nat.mul_le_mul_right _ hf
  have hcol : hl + f*iw + j < W := by nlinarith
  have m3 : σ.loc 3 = hl := by rw [hloc 3 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact l3
  have m4 : σ.loc 4 = iw := by rw [hloc 4 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact l4
  have m16 : σ.loc 16 = f := by rw [hloc 16 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact l16
  refine IEnds.setI (IPR.addN (IPR.addN (IPR.var m3) (IPR.mulN (IPR.var m16) (IPR.var m4)
    (cS _ (by nlinarith))) (cS _ (by nlinarith))) (IPR.var hl20) (cS _ (by nlinarith)))
    (by simp [Expr.cost]) fun σ1 e21 f1 m1 => ?_
  refine IEnds.setI (IPR.const (n := 0) (by have := hS.const_le; omega)) (by simp [Expr.cost])
    fun σ2 e22 f2 m2 => ?_
  refine IEnds.setI (IPR.const (n := 0) (by have := hS.const_le; omega)) (by simp [Expr.cost])
    fun σ3 e23 f3 m3' => ?_
  have hmem : σ3.mem = σ.mem := by rw [m3', m2, m1]
  have gl : ∀ x, x ≠ 20 → x ≠ 21 → x ≠ 22 → x ≠ 23 → σ3.loc x = σ.loc x := fun x h1 h2 h3 h4 => by
    rw [f3 x h4, f2 x h3, f1 x h2]
  have g21 : σ3.loc 21 = ((hl+f*iw+j : ℕ) : ℤ) := by rw [f3 21 (by omega), f2 21 (by omega), e21]
  have gl20 : σ3.loc 20 = j := by rw [f3 20 (by omega), f2 20 (by omega), f1 20 (by omega)]; exact hl20
  have g22 : σ3.loc 22 = 0 := by rw [f3 22 (by omega)]; simpa using e22
  have g23 : σ3.loc 23 = 0 := by simpa using e23
  have hB0 : ∀ a < cnt, σ.mem (ptr+a*iw+j) = Vm a j := fun a ha => by
    obtain ⟨h1, h2, h3⟩ := hsrc a ha j hj
    rw [hB _ (fun k hk w hw => by
      have : k*W ≤ R*W := Nat.mul_le_mul_right _ hk.le
      omega)]
    exact h3
  have hkk := h2q3nlp_kk (P := P) (d := d) (σ := σ3) (r := r) (R := R) (W := W) (out := out) (ptr := ptr)
    (cnt := cnt) (inner := inner) (iw := iw) (col := hl+f*iw+j) (w := j) (Vw := fun a => Vm a j)
    hS (by rw [gl 4 (by omega) (by omega) (by omega) (by omega)]; exact m4)
    (by rw [gl 5 (by omega) (by omega) (by omega) (by omega), hloc 5 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact l5)
    (by rw [gl 7 (by omega) (by omega) (by omega) (by omega), hloc 7 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact l7)
    (by rw [gl 10 (by omega) (by omega) (by omega) (by omega), hloc 10 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact l10)
    (by rw [gl 17 (by omega) (by omega) (by omega) (by omega), hloc 17 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact l17)
    (by rw [gl 18 (by omega) (by omega) (by omega) (by omega), hloc 18 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact l18)
    (by rw [gl 19 (by omega) (by omega) (by omega) (by omega), hloc 19 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact l19)
    gl20 g21 g22 g23
    hinner hcnt hcol hiR hcR hRw hsp
    (fun a ha => by
      obtain ⟨h1, h2, h3⟩ := hsrc a ha j hj
      exact ⟨h1, hr h2, by rw [hmem]; exact hB0 a ha⟩)
  refine hkk.mono (by simp [Expr.cost]) ?_
  rintro σ' r' ⟨k1, k2, k3, k4⟩
  have hcw : ∀ w < iw, hl + f*iw + w < W := fun w hw => by nlinarith
  have hne : ∀ k < R, ∀ k' < R, ∀ w < j, out+k*W+(hl+f*iw+w) ≠ out+k'*W+(hl+f*iw+j) :=
    fun k hk k' hk' w hw h => by
      have := (h2q3nlp_addr_inj (k := k) (k' := k') (c := hl+f*iw+w) (c' := hl+f*iw+j) (W := W) (by omega) (hcw w (by omega)) (hcw j hj)).2
      omega
  refine ⟨by rw [k1 20 (by omega) (by omega) (by omega)]; exact gl20, ?_, hr.trans k2, ?_, ?_⟩
  · intro x h1 h2 h3 h4 h5
    simp only [Function.update_apply, if_neg h1]
    rw [k1 x h3 h4 h5, gl x h1 h2 h3 h4]; exact hloc x h1 h2 h3 h4 h5
  · intro k hk w hw
    by_cases hwj : w = j
    · subst hwj; exact k3 k hk
    · obtain ⟨a1, a2⟩ := hA k hk w (by omega)
      refine ⟨?_, k2 a2⟩
      show σ'.mem _ = _
      rw [k4 _ (fun k' hk' => hne k hk k' hk' w (by omega)), hmem]; exact a1
  · intro y hy
    show σ'.mem y = _
    rw [k4 y (fun k hk => hy k hk j (by omega)), hmem]
    exact hB y (fun k hk w hw => hy k hk w (by omega))


theorem h2q3nlp_w (hS : Std lim) {R W out ptr cnt inner iw hl f F : ℕ} {Vm : ℕ → ℕ → ℤ}
    {σ : State} {r : Set ℤ}
    (l3 : σ.loc 3 = hl) (l4 : σ.loc 4 = iw) (l5 : σ.loc 5 = out) (l7 : σ.loc 7 = R)
    (l10 : σ.loc 10 = W) (l16 : σ.loc 16 = f) (l17 : σ.loc 17 = ptr) (l18 : σ.loc 18 = cnt)
    (l19 : σ.loc 19 = inner) (hf : f < F) (hW : W = hl + F*iw)
    (hinner : 0 < inner) (hcnt : 0 < cnt) (hiR : inner ≤ R) (hcR : cnt ≤ R)
    (hRw : (R : ℤ) ≤ lim.word) (hsp : out + R*W ≤ lim.space)
    (hsrc : ∀ a < cnt, ∀ w < iw, ptr + a*iw + w < out ∧ ((ptr+a*iw+w : ℕ) : ℤ) ∈ r ∧
      σ.mem (ptr+a*iw+w) = Vm a w) :
    IEnds lim P d h2q3nlpW σ r ((60*R+90)*iw+10) fun σ' r' =>
      (∀ x, x ≠ 20 → x ≠ 21 → x ≠ 22 → x ≠ 23 → x ≠ 24 → σ'.loc x = σ.loc x) ∧ r ⊆ r' ∧
      (∀ k < R, ∀ w < iw, σ'.mem (out+k*W+(hl+f*iw+w)) = Vm (k/inner % cnt) w ∧
        ((out+k*W+(hl+f*iw+w) : ℕ) : ℤ) ∈ r') ∧
      (∀ y, (∀ k < R, ∀ w < iw, y ≠ out+k*W+(hl+f*iw+w)) → σ'.mem y = σ.mem y) := by
  have hiw : (iw : ℤ) ≤ lim.word := by
    have hsw := hS.space_le
    have hR1 : 1 ≤ R := le_trans hcnt hcR
    have : iw ≤ R*W := by
      have : (f+1)*iw ≤ F*iw := Nat.mul_le_mul_right _ hf
      have : W ≤ R*W := Nat.le_mul_of_pos_left _ hR1
      nlinarith
    have : iw ≤ lim.space := by omega
    exact le_trans (by exact_mod_cast this) hsw
  unfold h2q3nlpW
  refine IEnds.for (fun j σ1 r1 => h2q3nlpWI R W out cnt inner iw hl f Vm σ r j σ1 r1) iw
    (60*R+80) ?_ ?_ ?_ ?_ hiw (by simp [Expr.cost]; nlinarith)
  · refine ⟨fun x h1 h2 h3 h4 h5 => ?_, subset_rfl, fun k hk w hw => by omega, fun y _ => rfl⟩
    simp only [Function.update_apply, if_neg h1]
  · intro j σ1 r1 hj hl20 hI
    refine h2q3nlp_w_round hS l3 l4 l5 l7 l10 l16 l17 l18 l19 hf hW hinner hcnt hiR hcR hRw hsp
      hsrc hj hl20 hI
  · intro σ1 r1 hl hI
    exact hI
  · intro j σ1 r1 hj hl hI
    have : σ1.loc 4 = iw := by rw [hI.1 4 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact l4
    exact ⟨trivial, by simpa [Expr.val] using this, trivial⟩

end WW

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersLibP3` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners library `prod` (h2q3nlp_): the unit loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

section FF

variable {lim : Limits} {P : Program} {d : ℕ}

/-- Word `w` of item `a` of unit `f`. -/
def h2q3nlpV (ls : List (List (List ℤ))) (f a w : ℕ) : ℤ :=
  (((ls.getD f []).getD a [])[w]?).getD 0

/-- The data of the column phase. -/
structure h2q3nlpEnv (lim : Limits) (σ : State) (r : Set ℤ) (ls : List (List (List ℤ)))
    (F tab hl iw out W R : ℕ) (ptrf : ℕ → ℕ) : Prop where
  l0 : σ.loc 0 = F
  l1 : σ.loc 1 = tab
  l3 : σ.loc 3 = hl
  l4 : σ.loc 4 = iw
  l5 : σ.loc 5 = out
  l7 : σ.loc 7 = R
  l10 : σ.loc 10 = W
  hF : ls.length = F
  hW : W = hl + F*iw
  hR : R = h2q3nlkRs ls
  hRpos : 0 < R
  hRw : (R : ℤ) ≤ lim.word
  hFw : (F : ℤ) ≤ lim.word
  hsp : out + R*W ≤ lim.space
  tabm : ∀ f < F, σ.mem (tab+f*2) = ptrf f ∧ σ.mem (tab+f*2+1) = (ls.getD f []).length ∧
    ((tab+f*2 : ℕ) : ℤ) ∈ r ∧ ((tab+f*2+1 : ℕ) : ℤ) ∈ r ∧ tab+f*2+1 < out
  srcm : ∀ f < F, ∀ a < (ls.getD f []).length, ∀ w < iw, ptrf f + a*iw + w < out ∧
    ((ptrf f + a*iw + w : ℕ) : ℤ) ∈ r ∧ σ.mem (ptrf f + a*iw + w) = h2q3nlpV ls f a w

theorem h2q3nlp_rs_pos {ls : List (List (List ℤ))} (h : 0 < h2q3nlkRs ls) :
    ∀ l ∈ ls, 0 < l.length := by
  intro l hl
  rcases Nat.eq_zero_or_pos l.length with h0 | h0
  · exfalso
    have : (0 : ℕ) ∈ ls.map List.length := List.mem_map.2 ⟨l, hl, h0⟩
    have := List.prod_eq_zero this
    simp only [h2q3nlkRs] at h; omega
  · exact h0

/-- The sizes in a round: `inner = Rs(drop (f+1))`, `cnt = len f`. -/
theorem h2q3nlp_sizes {ls : List (List (List ℤ))} (hR : 0 < h2q3nlkRs ls) {f : ℕ}
    (hf : f < ls.length) :
    0 < h2q3nlkRs (ls.drop (f+1)) ∧ 0 < (ls.getD f []).length ∧
    h2q3nlkRs (ls.drop (f+1)) * (ls.getD f []).length ≤ h2q3nlkRs ls ∧
    h2q3nlkRs (ls.drop f) = h2q3nlkRs (ls.drop (f+1)) * (ls.getD f []).length := by
  obtain ⟨q, hq, hd⟩ := h2q3nlk_rs_split ls f hf
  have hpos := h2q3nlp_rs_pos hR
  have hl : 0 < ls[f].length := hpos _ (List.getElem_mem hf)
  have hg : ls.getD f [] = ls[f] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hf]
  have hin : 0 < h2q3nlkRs (ls.drop (f+1)) := by
    rcases Nat.eq_zero_or_pos (h2q3nlkRs (ls.drop (f+1))) with h0 | h0
    · rw [h0] at hq; omega
    · exact h0
  have hq0 : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h0 | h0
    · rw [h0] at hq; simp at hq; omega
    · exact h0
  have hlq : ls[f].length ≤ q := Nat.le_of_dvd hq0 hd
  refine ⟨hin, by rw [hg]; exact hl, ?_, ?_⟩
  · rw [hg, hq]; exact Nat.mul_le_mul_left _ hlq
  · rw [hg, List.drop_eq_getElem_cons hf, h2q3nlk_rs_cons, Nat.mul_comm]


theorem h2q3nlp_cell_ne {out k k' c c' W : ℕ} (hc : c < W) (hc' : c' < W) (h : c ≠ c') :
    out+k*W+c ≠ out+k'*W+c' := fun he => h (h2q3nlp_addr_inj (k := k) (k' := k') (c := c) (c' := c') (W := W) (by omega) hc hc').2

theorem h2q3nlp_col_ne {hl iw f f' w w' : ℕ} (hf : f ≠ f') (hw : w < iw) (hw' : w' < iw) :
    hl + f*iw + w ≠ hl + f'*iw + w' := by
  rcases Nat.lt_or_gt_of_ne hf with h | h
  · have : (f+1)*iw ≤ f'*iw := Nat.mul_le_mul_right _ h
    nlinarith
  · have : (f'+1)*iw ≤ f*iw := Nat.mul_le_mul_right _ h
    nlinarith

/-- The invariant of the unit loop after `j` units (the last `j` units are done). -/
def h2q3nlpFI (ls : List (List (List ℤ))) (F hl iw out W R : ℕ) (σ0 : State) (r0 : Set ℤ)
    (j : ℕ) (σ : State) (r : Set ℤ) : Prop :=
  (∀ x, x < 15 → σ.loc x = σ0.loc x) ∧ σ.loc 19 = ((h2q3nlkRs (ls.drop (F-j)) : ℕ) : ℤ) ∧
  r0 ⊆ r ∧
  (∀ k < R, ∀ f', F-j ≤ f' → f' < F → ∀ w < iw,
    σ.mem (out+k*W+(hl+f'*iw+w)) =
      h2q3nlpV ls f' (k / h2q3nlkRs (ls.drop (f'+1)) % (ls.getD f' []).length) w ∧
    ((out+k*W+(hl+f'*iw+w) : ℕ) : ℤ) ∈ r) ∧
  (∀ y, (∀ k < R, ∀ f', F-j ≤ f' → f' < F → ∀ w < iw, y ≠ out+k*W+(hl+f'*iw+w)) →
    σ.mem y = σ0.mem y)

theorem h2q3nlpFI_zero {ls F hl iw out W R σ0 r0} {σ : State} (h : ∀ x, x < 15 → σ.loc x = σ0.loc x)
    (hF : ls.length = F) (h19 : σ.loc 19 = 1) (hm : σ.mem = σ0.mem) :
    h2q3nlpFI ls F hl iw out W R σ0 r0 0 σ r0 := by
  refine ⟨h, ?_, subset_rfl, fun k hk f' h1 h2 => by omega, fun y _ => by rw [hm]⟩
  rw [h19, Nat.sub_zero, List.drop_eq_nil_of_le (by omega)]
  simp [h2q3nlkRs]


set_option maxHeartbeats 2000000 in
theorem h2q3nlp_f_round (hS : Std lim) {ls : List (List (List ℤ))} {F tab hl iw out W R : ℕ}
    {ptrf : ℕ → ℕ} {σ0 : State} {r0 : Set ℤ} (E : h2q3nlpEnv lim σ0 r0 ls F tab hl iw out W R ptrf)
    {j : ℕ} {σ : State} {r : Set ℤ} (hj : j < F) (hl15 : σ.loc 15 = j)
    (hI : h2q3nlpFI ls F hl iw out W R σ0 r0 j σ r) :
    IEnds lim P d (.set 16 (v 0 -' (v 15 +' k 1)) ;; .set 17 (M (v 1 +' (v 16 *' k 2))) ;;
      .set 18 (M (v 1 +' (v 16 *' k 2) +' k 1)) ;; h2q3nlpW ;; .set 19 (v 19 *' v 18)) σ r
      ((60*R+90)*iw+60) fun σ' r' => σ'.loc 15 = j ∧
        h2q3nlpFI ls F hl iw out W R σ0 r0 (j+1)
          { σ' with loc := Function.update σ'.loc 15 ((j : ℤ)+1) } r' := by
  obtain ⟨hlx, h19, hr, hA, hB⟩ := hI
  have hsw := hS.space_le
  have hw100 := hS.const_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  set f := F - (j+1) with hfdef
  have hf : f < F := by omega
  have hFj : F - j = f + 1 := by omega
  have hfl : f < ls.length := by rw [E.hF]; exact hf
  obtain ⟨hin, hcn, hic, hdrop⟩ := h2q3nlp_sizes (E.hR ▸ E.hRpos) hfl
  rw [← E.hR] at hic
  have hR1 := E.hRpos
  have hRw := E.hRw
  have hicw : ((h2q3nlkRs (ls.drop (f+1)) * (ls.getD f []).length : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast hic) hRw
  have hsp0 := E.hsp
  have hlt : ∀ y, y < out → σ.mem y = σ0.mem y := fun y hy => hB y (fun k hk f' _ _ w _ => by
    have := Nat.zero_le (k*W); omega)
  have m0 : σ.loc 0 = F := by rw [hlx 0 (by omega)]; exact E.l0
  have m1 : σ.loc 1 = tab := by rw [hlx 1 (by omega)]; exact E.l1
  have m3 : σ.loc 3 = hl := by rw [hlx 3 (by omega)]; exact E.l3
  have m4 : σ.loc 4 = iw := by rw [hlx 4 (by omega)]; exact E.l4
  have m5 : σ.loc 5 = out := by rw [hlx 5 (by omega)]; exact E.l5
  have m7 : σ.loc 7 = R := by rw [hlx 7 (by omega)]; exact E.l7
  have m10 : σ.loc 10 = W := by rw [hlx 10 (by omega)]; exact E.l10
  obtain ⟨t1, t2, t3, t4, t5⟩ := E.tabm f hf
  have hsp := E.hsp
  have hFw := E.hFw
  have p15 : IPR lim σ r (v 15 +' k 1) (((j+1 : ℕ)) : ℤ) :=
    IPR.addN (IPR.var hl15) (IPR.const (n := 1) (by omega))
      (le_trans (by exact_mod_cast Nat.succ_le_of_lt hj) hFw)
  refine IEnds.setI (IPR.subN (IPR.var m0) p15 (by omega) hFw) (by simp [Expr.cost])
    fun σ1 e16 f1 mm1 => ?_
  have c1 : σ1.loc 1 = tab := by rw [f1 1 (by omega)]; exact m1
  refine IEnds.setI (IPR.load (w := ((ptrf f : ℕ) : ℤ)) (IPR.addN (IPR.var c1) (IPR.mulN (IPR.var e16)
    (IPR.const (n := 2) (by omega)) (cS _ (by omega))) (cS _ (by omega))) (by omega)
    (by rw [mm1, hlt _ (by omega)]; exact t1) (hr t3)) (by simp [Expr.cost])
    fun σ2 e17 f2 mm2 => ?_
  have c1' : σ2.loc 1 = tab := by rw [f2 1 (by omega)]; exact c1
  have c16 : σ2.loc 16 = ((f : ℕ) : ℤ) := by rw [f2 16 (by omega)]; exact e16
  refine IEnds.setI (IPR.load (w := (((ls.getD f []).length : ℕ) : ℤ)) (IPR.addN (IPR.addN (IPR.var c1') (IPR.mulN (IPR.var c16)
    (IPR.const (n := 2) (by omega)) (cS _ (by omega))) (cS _ (by omega)))
    (IPR.const (n := 1) (by omega)) (cS _ (by omega))) (by omega)
    (by rw [mm2, mm1, hlt _ (by omega)]; exact t2) (hr t4)) (by simp [Expr.cost])
    fun σ3 e18 f3 mm3 => ?_
  have g : ∀ x, x ≠ 16 → x ≠ 17 → x ≠ 18 → σ3.loc x = σ.loc x := fun x h1 h2 h3 => by
    rw [f3 x h3, f2 x h2, f1 x h1]
  have c17 : σ3.loc 17 = ((ptrf f : ℕ) : ℤ) := by rw [f3 17 (by omega)]; exact e17
  have mem3 : σ3.mem = σ.mem := by rw [mm3, mm2, mm1]
  have hcol : ∀ f' w, f' < F → w < iw → hl + f'*iw + w < W := fun f' w hf' hw => by
    have := Nat.mul_le_mul_right iw (Nat.succ_le_of_lt hf'); rw [E.hW]; nlinarith
  have hWq := h2q3nlp_w (P := P) (d := d) hS (σ := σ3) (r := r) (R := R) (W := W) (out := out)
    (ptr := ptrf f) (cnt := (ls.getD f []).length) (inner := h2q3nlkRs (ls.drop (f+1))) (iw := iw)
    (hl := hl) (f := f) (F := F) (Vm := h2q3nlpV ls f)
    (by rw [g 3 (by omega) (by omega) (by omega)]; exact m3)
    (by rw [g 4 (by omega) (by omega) (by omega)]; exact m4)
    (by rw [g 5 (by omega) (by omega) (by omega)]; exact m5)
    (by rw [g 7 (by omega) (by omega) (by omega)]; exact m7)
    (by rw [g 10 (by omega) (by omega) (by omega)]; exact m10)
    (by rw [f3 16 (by omega), f2 16 (by omega)]; exact e16) c17 (by simpa using e18)
    (by rw [g 19 (by omega) (by omega) (by omega), h19, hFj]) hf E.hW hin hcn
    (le_trans (Nat.le_mul_of_pos_right _ hcn) hic) (le_trans (Nat.le_mul_of_pos_left _ hin) hic)
    hRw hsp0 (fun a ha w hw => by
      obtain ⟨s1, s2, s3⟩ := E.srcm f hf a ha w hw
      exact ⟨s1, hr s2, by rw [mem3, hlt _ s1]; exact s3⟩)
  refine IEnds.thenI ((60*R+90)*iw+10) (hWq.mono (by omega) (fun _ _ h => h)) (by
    simp [Expr.cost]) ?_
  rintro σ4 r4 ⟨w1, w2, w3, w4⟩
  have c19 : σ4.loc 19 = ((h2q3nlkRs (ls.drop (f+1)) : ℕ) : ℤ) := by
    rw [w1 19 (by omega) (by omega) (by omega) (by omega) (by omega),
      g 19 (by omega) (by omega) (by omega), h19, hFj]
  have c18 : σ4.loc 18 = (((ls.getD f []).length : ℕ) : ℤ) := by
    rw [w1 18 (by omega) (by omega) (by omega) (by omega) (by omega)]; simpa using e18
  refine IEnds.setLP (IPR.mulN (IPR.var c19) (IPR.var c18) hicw) (by simp [Expr.cost])
    fun σ5 e19 f5 mm5 => ?_
  have k15 : σ5.loc 15 = j := by
    rw [f5 15 (by omega), w1 15 (by omega) (by omega) (by omega) (by omega) (by omega),
      g 15 (by omega) (by omega) (by omega)]; exact hl15
  have kx : ∀ x, x < 15 → σ5.loc x = σ0.loc x := fun x hx => by
    rw [f5 x (by omega), w1 x (by omega) (by omega) (by omega) (by omega) (by omega),
      g x (by omega) (by omega) (by omega)]; exact hlx x hx
  have kmem : σ5.mem = σ4.mem := mm5
  refine ⟨k15, fun x hx => ?_, ?_, hr.trans w2, ?_, ?_⟩
  · simp only [Function.update_apply, if_neg (show x ≠ 15 by omega)]; exact kx x hx
  · simp only [Function.update_apply, if_neg (show 19 ≠ 15 by omega)]
    rw [e19, hdrop]
  · intro k hk f' hf1 hf2 w hw
    show σ5.mem _ = _ ∧ _
    rw [kmem]
    by_cases hff : f' = f
    · subst hff; exact w3 k hk w hw
    · obtain ⟨a1, a2⟩ := hA k hk f' (by omega) hf2 w hw
      refine ⟨?_, w2 a2⟩
      rw [w4 _ (fun k' hk' w' hw' => h2q3nlp_cell_ne (hcol f' w hf2 hw) (hcol f w' hf hw')
        (h2q3nlp_col_ne hff hw hw')), mem3]; exact a1
  · intro y hy
    show σ5.mem y = _
    rw [kmem, w4 y (fun k' hk' w' hw' => hy k' hk' f le_rfl hf w' hw'), mem3]
    exact hB y (fun k hk f' hf1 hf2 w hw => hy k hk f' (by omega) hf2 w hw)

theorem h2q3nlp_floop (hS : Std lim) {ls : List (List (List ℤ))} {F tab hl iw out W R : ℕ}
    {ptrf : ℕ → ℕ} {σ : State} {r : Set ℤ} (E : h2q3nlpEnv lim σ r ls F tab hl iw out W R ptrf)
    (l19 : σ.loc 19 = 1) :
    IEnds lim P d h2q3nlpF σ r (F*((60*R+90)*iw+70)+10) fun σ' r' =>
      (∀ x, x < 15 → σ'.loc x = σ.loc x) ∧ r ⊆ r' ∧
      (∀ k < R, ∀ f < F, ∀ w < iw,
        σ'.mem (out+k*W+(hl+f*iw+w)) =
          h2q3nlpV ls f (k / h2q3nlkRs (ls.drop (f+1)) % (ls.getD f []).length) w ∧
        ((out+k*W+(hl+f*iw+w) : ℕ) : ℤ) ∈ r') ∧
      (∀ y, (∀ k < R, ∀ f < F, ∀ w < iw, y ≠ out+k*W+(hl+f*iw+w)) → σ'.mem y = σ.mem y) := by
  unfold h2q3nlpF
  refine IEnds.for (fun j σ1 r1 => h2q3nlpFI ls F hl iw out W R σ r j σ1 r1) F
    ((60*R+90)*iw+60) ?_ ?_ ?_ ?_ (by exact_mod_cast E.hFw) (by simp [Expr.cost]; nlinarith)
  · refine h2q3nlpFI_zero (fun x hx => ?_) E.hF (by simp only [Function.update_apply]; rw [if_neg (by omega)]; exact l19) rfl
    simp only [Function.update_apply, if_neg (show x ≠ 15 by omega)]
  · intro j σ1 r1 hj hl15 hI
    exact h2q3nlp_f_round hS E hj hl15 hI
  · intro σ1 r1 hl15 hI
    obtain ⟨h1, -, h3, h4, h5⟩ := hI
    refine ⟨h1, h3, fun k hk f hf w hw => h4 k hk f (by omega) hf w hw, fun y hy => h5 y ?_⟩
    exact fun k hk f hf1 hf2 w hw => hy k hk f hf2 w hw
  · intro j σ1 r1 hj hl15 hI
    have : σ1.loc 0 = F := by rw [hI.1 0 (by omega)]; exact E.l0
    exact ⟨trivial, by simpa [Expr.val] using this, trivial⟩

end FF

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersLibP6` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners library `prod` (h2q3nlp_): list math of the final rows
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

section LL

/-- The value that cell `idx` of row `k` of the product must hold. -/
def h2q3nlpCell (hw : List ℤ) (ls : List (List (List ℤ))) (k idx : ℕ) : ℤ :=
  ((hw ++ h2q3nlkRow ls k)[idx]?).getD 0

theorem h2q3nlp_getD_ofFn {F : ℕ} (items : Fin F → List (List ℤ)) {f : ℕ} (hf : f < F) :
    (List.ofFn items).getD f [] = items ⟨f, hf⟩ := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hf]

theorem h2q3nlp_cell_hdr {hw : List ℤ} {ls : List (List (List ℤ))} {k idx : ℕ}
    (h : idx < hw.length) : h2q3nlpCell hw ls k idx = (hw[idx]?).getD 0 := by
  unfold h2q3nlpCell
  rw [List.getElem?_append_left h]

theorem h2q3nlp_cell_col {hw : List ℤ} {ls : List (List (List ℤ))} {k f w iw : ℕ}
    (hits : ∀ l ∈ ls, ∀ it ∈ l, it.length = iw) (hpos : ∀ l ∈ ls, 0 < l.length)
    (hk : k < h2q3nlkRs ls) (hf : f < ls.length) (hw' : w < iw) :
    h2q3nlpCell hw ls k (hw.length + f*iw + w) =
      h2q3nlpV ls f (k / h2q3nlkRs (ls.drop (f+1)) % (ls.getD f []).length) w := by
  unfold h2q3nlpCell h2q3nlpV
  rw [Nat.add_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    h2q3nlk_row_cell iw ls k f w hits hpos hk hf hw']
  have : ls.getD f [] = ls[f] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hf]
  rw [this]

theorem h2q3nlp_final_seg {hw : List ℤ} {ls : List (List (List ℤ))} {iw out : ℕ} {ν : ℕ → ℤ}
    (hits : ∀ l ∈ ls, ∀ it ∈ l, it.length = iw) (hpos : ∀ l ∈ ls, 0 < l.length)
    (hcells : ∀ k < h2q3nlkRs ls, ∀ idx < hw.length + ls.length*iw,
      ν (out + k*(hw.length + ls.length*iw) + idx) = h2q3nlpCell hw ls k idx) :
    Seg ν out (h2Q3NProd hw ls).flatten := by
  rw [h2q3nlk_prod_hdr]
  have hrow : ∀ q : ℕ, q < h2q3nlkRs ls → ((h2Q3NProd [] ls).map (hw ++ ·))[q]? =
      some (hw ++ h2q3nlkRow ls q) := fun q hq => by
    rw [List.getElem?_map, h2q3nlk_prod_get ls q hq]; rfl
  have hlen : ∀ row ∈ (h2Q3NProd [] ls).map (hw ++ ·), row.length = hw.length + ls.length*iw := by
    intro row hrw
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hrw
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 ha
    have hk' : k < h2q3nlkRs ls := by rw [← h2q3nlk_prod_len]; exact hk
    have := h2q3nlk_prod_get ls k hk'
    rw [List.getElem?_eq_getElem hk] at this
    rw [Option.some.inj this, List.length_append, h2q3nlk_row_len iw ls k hits hpos hk']
  rw [h2q3s_rows_iff hlen]
  intro i hi
  have hi' : i < h2q3nlkRs ls := by
    simpa [List.length_map, h2q3nlk_prod_len] using hi
  have hg := hrow i hi'
  rw [List.getElem?_eq_getElem hi] at hg
  rw [Option.some.inj hg]
  intro idx hidx
  have hl : (hw ++ h2q3nlkRow ls i).length = hw.length + ls.length*iw := by
    rw [List.length_append, h2q3nlk_row_len iw ls i hits hpos hi']
  have := hcells i hi' idx (by omega)
  unfold h2q3nlpCell at this
  rw [List.getElem?_eq_getElem hidx, Option.getD_some] at this
  rw [← this]

end LL

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersLibP7` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners library `prod` (h2q3nlp_): preparation
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

section PP

def h2q3nlpPtr {F : ℕ} (ptr : Fin F → ℕ) (f : ℕ) : ℕ := if h : f < F then ptr ⟨f, h⟩ else 0

theorem h2q3nlp_flat_get {iw w : ℕ} (hw : w < iw) : ∀ (l : List (List ℤ)) (a : ℕ),
    (∀ it ∈ l, it.length = iw) → a < l.length → l.flatten[a*iw+w]? = l[a]?.bind (·[w]?)
  | [], a, _, ha => by simp at ha
  | x :: l, a, h, ha => by
    have hx : x.length = iw := h x (by simp)
    cases a with
    | zero =>
      simp only [List.flatten_cons, Nat.zero_mul, Nat.zero_add]
      rw [List.getElem?_append_left (by omega)]; simp
    | succ a =>
      simp only [List.flatten_cons]
      rw [show (a+1)*iw+w = x.length + (a*iw+w) by rw [hx]; ring,
        List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
      rw [h2q3nlp_flat_get hw l a (fun it hi => h it (by simp [hi])) (by simpa using ha)]
      simp

theorem h2q3nlp_tabm {F tab out : ℕ} (items : Fin F → List (List ℤ)) (ptr : Fin F → ℕ)
    {μ : ℕ → ℤ} {r : Set ℤ}
    (hseg : ∀ f : Fin F, Seg μ (tab+2*f.val) [(ptr f : ℤ), ((items f).length : ℤ)])
    (hdt : oracleLightDenseSpan r tab (2*F)) (htab : tab+2*F ≤ out) :
    ∀ f < F, μ (tab+f*2) = h2q3nlpPtr ptr f ∧
      μ (tab+f*2+1) = (((List.ofFn items).getD f []).length : ℕ) ∧
      ((tab+f*2 : ℕ) : ℤ) ∈ r ∧ ((tab+f*2+1 : ℕ) : ℤ) ∈ r ∧ tab+f*2+1 < out := by
  intro f hf
  have h := hseg ⟨f, hf⟩
  have h0 := h 0 (by simp)
  have h1 := h 1 (by simp)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.add_zero] at h0 h1
  have hg := h2q3nlp_getD_ofFn items hf
  have hdt' : oracleLightDenseSpan r (tab : ℕ) ((2*F : ℕ)) := by push_cast; exact hdt
  refine ⟨?_, ?_, ?_, ?_, by omega⟩
  · rw [show tab+f*2 = tab+2*f by ring, h0]; simp [h2q3nlpPtr, hf]
  · rw [hg, show tab+f*2+1 = tab+2*f+1 by ring, h1]
  · have := h2q3m6_span_mem hdt' (f*2) (by omega); exact this
  · have := h2q3m6_span_mem hdt' (f*2+1) (by omega); rwa [← Nat.add_assoc] at this

theorem h2q3nlp_srcm {F iw out : ℕ} (items : Fin F → List (List ℤ)) (ptr : Fin F → ℕ)
    {μ : ℕ → ℤ} {r : Set ℤ} (hitl : ∀ f, ∀ it ∈ items f, it.length = iw)
    (hptr : ∀ f : Fin F, Seg μ (ptr f) (items f).flatten ∧
      oracleLightDenseSpan r (ptr f) ((items f).length*iw) ∧ ptr f+(items f).length*iw ≤ out) :
    ∀ f < F, ∀ a < ((List.ofFn items).getD f []).length, ∀ w < iw,
      h2q3nlpPtr ptr f + a*iw + w < out ∧ ((h2q3nlpPtr ptr f + a*iw + w : ℕ) : ℤ) ∈ r ∧
      μ (h2q3nlpPtr ptr f + a*iw + w) = h2q3nlpV (List.ofFn items) f a w := by
  intro f hf a ha w hw
  have hg := h2q3nlp_getD_ofFn items hf
  rw [hg] at ha
  obtain ⟨h1, h2, h3⟩ := hptr ⟨f, hf⟩
  have hp : h2q3nlpPtr ptr f = ptr ⟨f, hf⟩ := by simp [h2q3nlpPtr, hf]
  rw [hp]
  have hlt : a*iw+w < (items ⟨f, hf⟩).length*iw := by
    have : (a+1)*iw ≤ (items ⟨f, hf⟩).length*iw := Nat.mul_le_mul_right _ ha
    nlinarith
  refine ⟨by omega, ?_, ?_⟩
  · have h2' : oracleLightDenseSpan r (ptr ⟨f, hf⟩ : ℕ) (((items ⟨f, hf⟩).length*iw : ℕ)) := by
      push_cast; exact h2
    have := h2q3m6_span_mem h2' (a*iw+w) hlt; rwa [← Nat.add_assoc] at this
  · have hfl := h2q3nlp_flat_get hw (items ⟨f, hf⟩) a (hitl _) ha
    have hit_len : w < (items ⟨f, hf⟩)[a].length := by
      rw [hitl _ _ (List.getElem_mem ha)]; exact hw
    have hfl' : (items ⟨f, hf⟩).flatten[a*iw+w]? = some ((items ⟨f, hf⟩)[a][w]) := by
      rw [hfl, List.getElem?_eq_getElem ha]; simp [List.getElem?_eq_getElem hit_len]
    obtain ⟨hlen, heq⟩ := List.getElem?_eq_some_iff.1 hfl'
    have := h1 (a*iw+w) hlen
    rw [← Nat.add_assoc] at this
    rw [this, heq]
    unfold h2q3nlpV
    rw [hg]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hit_len]

end PP

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersLibP8` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners library `prod` (h2q3nlp_): assembling the final memory
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

section QQ

theorem h2q3nlp_cells {hw : List ℤ} {ls : List (List (List ℤ))} {F hl iw out W R hdr : ℕ}
    {μ ν : ℕ → ℤ} {r' : Set ℤ} (hwl : hw.length = hl) (hF : ls.length = F) (hW : W = hl + F*iw)
    (hR : R = h2q3nlkRs ls) (hits : ∀ l ∈ ls, ∀ it ∈ l, it.length = iw)
    (hpos : ∀ l ∈ ls, 0 < l.length) (hsh : Seg μ hdr hw)
    (hH : ∀ k < R, ∀ i < hl, ν (out+k*W+i) = μ (hdr+i) ∧ ((out+k*W+i : ℕ) : ℤ) ∈ r')
    (hC : ∀ k < R, ∀ f < F, ∀ w < iw, ν (out+k*W+(hl+f*iw+w)) =
      h2q3nlpV ls f (k / h2q3nlkRs (ls.drop (f+1)) % (ls.getD f []).length) w ∧
      ((out+k*W+(hl+f*iw+w) : ℕ) : ℤ) ∈ r') :
    ∀ k < R, ∀ idx < W, ν (out+k*W+idx) = h2q3nlpCell hw ls k idx ∧
      ((out+k*W+idx : ℕ) : ℤ) ∈ r' := by
  intro k hk idx hidx
  by_cases hh : idx < hl
  · obtain ⟨a1, a2⟩ := hH k hk idx hh
    refine ⟨?_, a2⟩
    rw [a1, h2q3nlp_cell_hdr (by omega), hsh idx (by omega)]
    simp [List.getElem?_eq_getElem (show idx < hw.length by omega)]
  · have hiw : 0 < iw := by
      rcases Nat.eq_zero_or_pos iw with h0 | h0
      · subst h0; simp at hW; omega
      · exact h0
    have hc : idx - hl < F*iw := by omega
    have hf : (idx - hl) / iw < F := (Nat.div_lt_iff_lt_mul hiw).2 hc
    have hw' : (idx - hl) % iw < iw := Nat.mod_lt _ hiw
    have hidx' : idx = hl + (idx-hl)/iw*iw + (idx-hl)%iw := by
      have := Nat.div_add_mod (idx-hl) iw
      rw [Nat.mul_comm] at this; omega
    obtain ⟨a1, a2⟩ := hC k hk _ hf _ hw'
    have hcc := h2q3nlp_cell_col (hw := hw) (k := k) (f := (idx - hl) / iw) (w := (idx - hl) % iw)
      hits hpos (by rw [← hR]; exact hk) (by omega) hw'
    rw [hwl, ← hidx'] at hcc
    rw [← hidx'] at a1 a2
    exact ⟨by rw [a1, hcc], a2⟩

theorem h2q3nlp_final {hw : List ℤ} {ls : List (List (List ℤ))} {F hl iw out W R : ℕ}
    {μ ν : ℕ → ℤ} {r' : Set ℤ} (hwl : hw.length = hl) (hF : ls.length = F) (hW : W = hl + F*iw)
    (hR : R = h2q3nlkRs ls) (hits : ∀ l ∈ ls, ∀ it ∈ l, it.length = iw)
    (hpos : ∀ l ∈ ls, 0 < l.length)
    (hcells : ∀ k < R, ∀ idx < W, ν (out+k*W+idx) = h2q3nlpCell hw ls k idx ∧
      ((out+k*W+idx : ℕ) : ℤ) ∈ r')
    (hfr : ∀ y, (y < out ∨ out + R*W ≤ y) → ν y = μ y) :
    SameOutside μ ν out (R*W) ∧ oracleLightDenseSpan r' out (R*W) ∧
      Seg ν out (h2Q3NProd hw ls).flatten := by
  refine ⟨fun y hy => hfr y hy, ?_, ?_⟩
  · refine h2q3m6_span_of (fun i hi => ?_)
    have hWp : 0 < W := by
      rcases Nat.eq_zero_or_pos W with h0 | h0
      · subst h0; simp at hi
      · exact h0
    have hk : i / W < R := (Nat.div_lt_iff_lt_mul hWp).2 hi
    have := (hcells (i / W) hk (i % W) (Nat.mod_lt _ hWp)).2
    have e : out + i / W * W + i % W = out + i := by
      have := Nat.div_add_mod i W
      rw [Nat.mul_comm] at this; omega
    rwa [e] at this
  · refine h2q3nlp_final_seg (iw := iw) hits hpos (fun k hk idx hidx => ?_)
    have e : hw.length + ls.length*iw = W := by rw [hwl, hF, hW]
    rw [e] at hidx ⊢
    exact (hcells k (by rw [hR]; exact hk) idx hidx).1

end QQ

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersLibP4` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners library `prod` (h2q3nlp_): zero test, product and header loops
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

section ZZ

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3nlp_rs_take_succ {ls : List (List (List ℤ))} {j : ℕ} (hj : j < ls.length) :
    h2q3nlkRs (ls.take (j+1)) = h2q3nlkRs (ls.take j) * (ls.getD j []).length := by
  have : ls.getD j [] = ls[j] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  unfold h2q3nlkRs
  rw [this, List.take_succ, List.getElem?_eq_getElem hj]
  simp only [Option.toList_some, List.map_append, List.prod_append, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, Nat.mul_one]

/-- The unit counts as seen from memory. -/
def h2q3nlpCnts (σ : State) (r : Set ℤ) (ls : List (List (List ℤ))) (F tab : ℕ) (lim : Limits) :
    Prop :=
  ∀ f < F, σ.mem (tab+f*2+1) = (ls.getD f []).length ∧ ((tab+f*2+1 : ℕ) : ℤ) ∈ r ∧
    tab+f*2+1 < lim.space

/-- The load of the count of unit `u` (registers `1`, `8`). -/
theorem h2q3nlp_ldcnt {σ : State} {r : Set ℤ} {tab u c T : ℕ} {Q : State → Set ℤ → Prop}
    (hS : Std lim) (l1 : σ.loc 1 = tab) (l8 : σ.loc 8 = u) (hm : σ.mem (tab+u*2+1) = c)
    (hl : ((tab+u*2+1 : ℕ) : ℤ) ∈ r) (hsp : tab+u*2+1 < lim.space) (hT : 16 ≤ T)
    (h : ∀ σ' : State, σ'.loc 9 = c → (∀ y, y ≠ 9 → σ'.loc y = σ.loc y) → σ'.mem = σ.mem →
      Q σ' r) :
    IEnds lim P d h2q3nlpLdCnt σ r T Q := by
  have hsw := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  have hw100 := hS.const_le
  unfold h2q3nlpLdCnt
  refine IEnds.setLP (IPR.load (w := (c : ℤ)) (IPR.addN (IPR.addN (IPR.var l1) (IPR.mulN (IPR.var l8)
    (IPR.const (n := 2) (by omega)) (cS (u*2) (by omega))) (cS (tab+u*2) (by omega)))
    (IPR.const (n := 1) (by omega)) (cS (tab+u*2+1) (by omega))) hsp hm hl) (by simp [Expr.cost]; omega) ?_
  exact h

def h2q3nlpZI (ls : List (List (List ℤ))) (σ0 : State) (r0 : Set ℤ) (j : ℕ) (σ : State)
    (r : Set ℤ) : Prop :=
  (∀ x, x ≠ 6 → x ≠ 8 → x ≠ 9 → σ.loc x = σ0.loc x) ∧ σ.mem = σ0.mem ∧ r = r0 ∧
  ((σ.loc 6 = 0 ∧ ∀ f < j, 0 < (ls.getD f []).length) ∨
    (σ.loc 6 = 1 ∧ ∃ f < j, (ls.getD f []).length = 0))

theorem h2q3nlp_zero_round (hS : Std lim) {ls : List (List (List ℤ))} {F tab : ℕ}
    {σ0 : State} {r0 : Set ℤ} (l1 : σ0.loc 1 = tab) (hc : h2q3nlpCnts σ0 r0 ls F tab lim)
    {j : ℕ} {σ : State} {r : Set ℤ} (hj : j < F) (hl8 : σ.loc 8 = j)
    (hI : h2q3nlpZI ls σ0 r0 j σ r) :
    IEnds lim P d (h2q3nlpLdCnt ;; .ite (v 9 =' k 0) (.set 6 (k 1)) .skip) σ r 40
      fun σ' r' => σ'.loc 8 = j ∧
        h2q3nlpZI ls σ0 r0 (j+1) { σ' with loc := Function.update σ'.loc 8 ((j : ℤ)+1) } r' := by
  obtain ⟨hlx, hmem, hr, hz⟩ := hI
  obtain ⟨c1, c2, c3⟩ := hc j hj
  have m1 : σ.loc 1 = tab := by rw [hlx 1 (by omega) (by omega) (by omega)]; exact l1
  have hw100 := hS.const_le
  refine IEnds.thenI 20 (h2q3nlp_ldcnt (Q := fun σ' r' => (σ'.loc 9 = ((ls.getD j []).length : ℕ) ∧
      (∀ y, y ≠ 9 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem) ∧ r' = r) hS m1 hl8
      (by rw [hmem]; exact c1) (by rw [hr]; exact c2) c3 (by omega)
      fun σ' e9 f9 mm9 => ⟨⟨e9, f9, mm9⟩, rfl⟩) (by omega) ?_
  rintro σ1 r1 ⟨⟨e9, f9, mm9⟩, rfl⟩
  refine IEnds.iteL (ICR.eq (IPR.var e9) (IPR.const (n := 0) (by omega))) (fun ht => ?_)
    (fun ht => ?_) (by simp [Cond.cost, Expr.cost])
  · have h0 : (ls.getD j []).length = 0 := by exact_mod_cast ht
    refine IEnds.setLP (IPR.const (n := 1) (by omega)) (by simp [Expr.cost]) fun σ2 e6 f6 mm6 => ?_
    refine ⟨by rw [f6 8 (by omega), f9 8 (by omega)]; exact hl8, fun x h6 h8 h9 => ?_, ?_, hr,
      Or.inr ⟨?_, j, by omega, h0⟩⟩
    · simp only [Function.update_apply, if_neg h8]
      rw [f6 x h6, f9 x h9]; exact hlx x h6 h8 h9
    · show σ2.mem = _
      rw [mm6, mm9, hmem]
    · simp only [Function.update_apply, if_neg (show 6 ≠ 8 by omega)]; simpa using e6
  · have h0 : (ls.getD j []).length ≠ 0 := fun h => ht (by exact_mod_cast h)
    refine IEnds.skip ⟨by rw [f9 8 (by omega)]; exact hl8, fun x h6 h8 h9 => ?_, ?_, hr, ?_⟩
    · simp only [Function.update_apply, if_neg h8]
      rw [f9 x h9]; exact hlx x h6 h8 h9
    · show σ1.mem = _
      rw [mm9, hmem]
    · simp only [Function.update_apply, if_neg (show 6 ≠ 8 by omega)]
      rw [f9 6 (by omega)]
      rcases hz with ⟨h1, h2⟩ | ⟨h1, f, hf, h2⟩
      · exact Or.inl ⟨h1, fun f hf => by
          by_cases hfj : f = j
          · subst hfj; omega
          · exact h2 f (by omega)⟩
      · exact Or.inr ⟨h1, f, by omega, h2⟩

theorem h2q3nlp_zero (hS : Std lim) {ls : List (List (List ℤ))} {F tab : ℕ} {σ : State}
    {r : Set ℤ} (l0 : σ.loc 0 = F) (l1 : σ.loc 1 = tab) (l6 : σ.loc 6 = 0)
    (hFw : (F : ℤ) ≤ lim.word) (hc : h2q3nlpCnts σ r ls F tab lim) :
    IEnds lim P d h2q3nlpZero σ r (50*F+10) fun σ' r' => h2q3nlpZI ls σ r F σ' r' := by
  unfold h2q3nlpZero
  refine IEnds.for (fun j σ1 r1 => h2q3nlpZI ls σ r j σ1 r1) F 40 ?_ ?_ ?_ ?_ hFw
    (by simp [Expr.cost]; omega)
  · refine ⟨fun x h6 h8 h9 => ?_, rfl, rfl, Or.inl ⟨?_, fun f hf => by omega⟩⟩
    · simp only [Function.update_apply, if_neg h8]
    · simp only [Function.update_apply, if_neg (show 6 ≠ 8 by omega)]; exact l6
  · intro j σ1 r1 hj hl8 hI
    exact h2q3nlp_zero_round hS l1 hc hj hl8 hI
  · intro σ1 r1 hl8 hI
    exact hI
  · intro j σ1 r1 hj hl8 hI
    have : σ1.loc 0 = F := by rw [hI.1 0 (by omega) (by omega) (by omega)]; exact l0
    exact ⟨trivial, by simpa [Expr.val] using this, trivial⟩

/-- The product loop: `R := R * cnt_u`. -/
theorem h2q3nlp_mul_round (hS : Std lim) {ls : List (List (List ℤ))} {F tab R0 : ℕ}
    {σ0 : State} {r0 : Set ℤ} (l1 : σ0.loc 1 = tab) (hc : h2q3nlpCnts σ0 r0 ls F tab lim)
    (hbd : ∀ j ≤ F, ((R0 * h2q3nlkRs (ls.take j) : ℕ) : ℤ) ≤ lim.word) (hF : ls.length = F)
    {j : ℕ} {σ : State} {r : Set ℤ} (hj : j < F) (hl8 : σ.loc 8 = j)
    (hI : (∀ x, x ≠ 7 → x ≠ 8 → x ≠ 9 → σ.loc x = σ0.loc x) ∧ σ.mem = σ0.mem ∧ r = r0 ∧
      σ.loc 7 = ((R0 * h2q3nlkRs (ls.take j) : ℕ) : ℤ)) :
    IEnds lim P d (h2q3nlpLdCnt ;; .set 7 (v 7 *' v 9)) σ r 40
      fun σ' r' => σ'.loc 8 = j ∧
        ((∀ x, x ≠ 7 → x ≠ 8 → x ≠ 9 → { σ' with loc := Function.update σ'.loc 8 ((j : ℤ)+1) }.loc x = σ0.loc x) ∧
          { σ' with loc := Function.update σ'.loc 8 ((j : ℤ)+1) }.mem = σ0.mem ∧ r' = r0 ∧
          { σ' with loc := Function.update σ'.loc 8 ((j : ℤ)+1) }.loc 7 =
            ((R0 * h2q3nlkRs (ls.take (j+1)) : ℕ) : ℤ)) := by
  obtain ⟨hlx, hmem, hr, h7⟩ := hI
  obtain ⟨c1, c2, c3⟩ := hc j hj
  have m1 : σ.loc 1 = tab := by rw [hlx 1 (by omega) (by omega) (by omega)]; exact l1
  have hw100 := hS.const_le
  have hrs := h2q3nlp_rs_take_succ (ls := ls) (j := j) (by omega)
  refine IEnds.thenI 20 (h2q3nlp_ldcnt (Q := fun σ' r' => (σ'.loc 9 = ((ls.getD j []).length : ℕ) ∧
      (∀ y, y ≠ 9 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem) ∧ r' = r) hS m1 hl8
      (by rw [hmem]; exact c1) (by rw [hr]; exact c2) c3 (by omega)
      fun σ' e9 f9 mm9 => ⟨⟨e9, f9, mm9⟩, rfl⟩) (by omega) ?_
  rintro σ1 r1 ⟨⟨e9, f9, mm9⟩, rfl⟩
  have k7 : σ1.loc 7 = ((R0 * h2q3nlkRs (ls.take j) : ℕ) : ℤ) := by rw [f9 7 (by omega)]; exact h7
  have hp : R0 * h2q3nlkRs (ls.take j) * (ls.getD j []).length =
      R0 * h2q3nlkRs (ls.take (j+1)) := by rw [hrs]; ring
  refine IEnds.setLP (IPR.mulN (IPR.var k7) (IPR.var e9) (by rw [hp]; exact hbd (j+1) (by omega)))
    (by simp [Expr.cost]) fun σ2 e7 f7 mm7 => ?_
  refine ⟨by rw [f7 8 (by omega), f9 8 (by omega)]; exact hl8, fun x h7' h8 h9 => ?_, ?_, hr, ?_⟩
  · simp only [Function.update_apply, if_neg h8]
    rw [f7 x h7', f9 x h9]; exact hlx x h7' h8 h9
  · show σ2.mem = _
    rw [mm7, mm9, hmem]
  · simp only [Function.update_apply, if_neg (show 7 ≠ 8 by omega)]
    rw [e7, hp]

theorem h2q3nlp_mul (hS : Std lim) {ls : List (List (List ℤ))} {F tab R0 : ℕ} {σ : State}
    {r : Set ℤ} (l0 : σ.loc 0 = F) (l1 : σ.loc 1 = tab) (l7 : σ.loc 7 = R0) (hF : ls.length = F)
    (hFw : (F : ℤ) ≤ lim.word) (hc : h2q3nlpCnts σ r ls F tab lim)
    (hbd : ∀ j ≤ F, ((R0 * h2q3nlkRs (ls.take j) : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d h2q3nlpMul σ r (50*F+10) fun σ' r' =>
      (∀ x, x ≠ 7 → x ≠ 8 → x ≠ 9 → σ'.loc x = σ.loc x) ∧ σ'.mem = σ.mem ∧ r' = r ∧
        σ'.loc 7 = ((R0 * h2q3nlkRs ls : ℕ) : ℤ) := by
  unfold h2q3nlpMul
  refine IEnds.for (fun j σ1 r1 => (∀ x, x ≠ 7 → x ≠ 8 → x ≠ 9 → σ1.loc x = σ.loc x) ∧
      σ1.mem = σ.mem ∧ r1 = r ∧ σ1.loc 7 = ((R0 * h2q3nlkRs (ls.take j) : ℕ) : ℤ)) F 40
    ?_ ?_ ?_ ?_ hFw (by simp [Expr.cost]; omega)
  · refine ⟨fun x h7 h8 h9 => ?_, rfl, rfl, ?_⟩
    · simp only [Function.update_apply, if_neg h8]
    · simp only [Function.update_apply, if_neg (show 7 ≠ 8 by omega), l7]
      simp [h2q3nlkRs]
  · intro j σ1 r1 hj hl8 hI
    exact h2q3nlp_mul_round hS l1 hc hbd hF hj hl8 hI
  · intro σ1 r1 hl8 hI
    obtain ⟨h1, h2, h3, h4⟩ := hI
    refine ⟨h1, h2, h3, ?_⟩
    rw [h4, List.take_of_length_le (by omega)]
  · intro j σ1 r1 hj hl8 hI
    have : σ1.loc 0 = F := by rw [hI.1 0 (by omega) (by omega) (by omega)]; exact l0
    exact ⟨trivial, by simpa [Expr.val] using this, trivial⟩

end ZZ

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersLibP5` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners library `prod` (h2q3nlp_): the header loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

section HH

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The invariant of the header loop after `j` rows. -/
def h2q3nlpHI (R W out hdr hl : ℕ) (σ0 : State) (r0 : Set ℤ) (j : ℕ) (σ : State) (r : Set ℤ) :
    Prop :=
  (∀ x, x ≠ 11 → x ≠ 12 → x ≠ 13 → σ.loc x = σ0.loc x) ∧ r0 ⊆ r ∧
  (∀ k < j, ∀ i < hl, σ.mem (out+k*W+i) = σ0.mem (hdr+i) ∧ ((out+k*W+i : ℕ) : ℤ) ∈ r) ∧
  (∀ y, (∀ k < j, ∀ i < hl, y ≠ out+k*W+i) → σ.mem y = σ0.mem y)

set_option maxHeartbeats 1000000 in
theorem h2q3nlp_hdr_round (hS : Std lim) {R W out hdr hl : ℕ} {σ0 : State} {r0 : Set ℤ}
    (l2 : σ0.loc 2 = hdr) (l3 : σ0.loc 3 = hl) (l5 : σ0.loc 5 = out) (l10 : σ0.loc 10 = W)
    (hhl : hl ≤ W) (hh : hdr + hl ≤ out) (hsp : out + R*W ≤ lim.space)
    (hsrc : ∀ i < hl, ((hdr+i : ℕ) : ℤ) ∈ r0)
    {j : ℕ} {σ : State} {r : Set ℤ} (hj : j < R) (hl11 : σ.loc 11 = j)
    (hI : h2q3nlpHI R W out hdr hl σ0 r0 j σ r) :
    IEnds lim P d (.set 12 (v 5 +' (v 11 *' v 10)) ;; h2q3sCopy 2 12 3 13) σ r (40*hl+50)
      fun σ' r' => σ'.loc 11 = j ∧
        h2q3nlpHI R W out hdr hl σ0 r0 (j+1)
          { σ' with loc := Function.update σ'.loc 11 ((j : ℤ)+1) } r' := by
  obtain ⟨hlx, hr, hA, hB⟩ := hI
  have hsw := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  have hjW : j*W + W ≤ R*W := by nlinarith
  have m2 : σ.loc 2 = hdr := by rw [hlx 2 (by omega) (by omega) (by omega)]; exact l2
  have m3 : σ.loc 3 = hl := by rw [hlx 3 (by omega) (by omega) (by omega)]; exact l3
  have m5 : σ.loc 5 = out := by rw [hlx 5 (by omega) (by omega) (by omega)]; exact l5
  have m10 : σ.loc 10 = W := by rw [hlx 10 (by omega) (by omega) (by omega)]; exact l10
  have hlt : ∀ y, y < out → σ.mem y = σ0.mem y := fun y hy => hB y (fun k hk i hi => by
    have := Nat.zero_le (k*W); omega)
  refine IEnds.setI (IPR.addN (IPR.var m5) (IPR.mulN (IPR.var hl11) (IPR.var m10)
    (cS (j*W) (by omega))) (cS (out+j*W) (by omega))) (by simp [Expr.cost])
    fun σ2 e12 f2 mm2 => ?_
  have c2 : σ2.loc 2 = hdr := by rw [f2 2 (by omega)]; exact m2
  have c3 : σ2.loc 3 = hl := by rw [f2 3 (by omega)]; exact m3
  have c13 : σ2.loc 13 ≠ 0 ∨ True := Or.inr trivial
  refine (h2q3s_copy (P := P) (d := d) (σ := σ2) (r := r) (sr := 2) (dr := 12) (nr := 3) (jr := 13)
    (S := hdr) (D := out+j*W) (n := hl) hS c2 e12 c3 (by omega) (by omega) (by omega)
    (fun i hi => ⟨by omega, hr (hsrc i hi)⟩) (Or.inl (by omega)) (by omega)).mono
    (by simp [Expr.cost]) ?_
  rintro σ' r' ⟨k1, k2, k3, k4, k5⟩
  have hmem : ∀ i < hl, σ2.mem (hdr+i) = σ0.mem (hdr+i) := fun i hi => by
    rw [mm2, hlt _ (by omega)]
  refine ⟨by rw [k1 11 (by omega), f2 11 (by omega)]; exact hl11, fun x h1 h2 h3 => ?_, hr.trans k4, ?_, ?_⟩
  · simp only [Function.update_apply, if_neg h1]
    rw [k1 x h3, f2 x h2]; exact hlx x h1 h2 h3
  · intro k hk i hi
    show σ'.mem _ = _ ∧ _
    by_cases hkj : k = j
    · subst hkj; rw [k2 i hi, hmem i hi]; exact ⟨rfl, k5 i hi⟩
    · obtain ⟨a1, a2⟩ := hA k (by omega) i hi
      have hkW : (k+1)*W ≤ j*W := Nat.mul_le_mul_right _ (by omega)
      refine ⟨?_, k4 a2⟩
      rw [k3 _ (Or.inl (by nlinarith)), mm2]; exact a1
  · intro y hy
    show σ'.mem y = _
    have hout : y < out+j*W ∨ out+j*W+hl ≤ y := by
      by_contra hcon
      exact hy j (by omega) (y - (out+j*W)) (by omega) (by omega)
    rw [k3 y hout, mm2]
    exact hB y (fun k hk i hi => hy k (by omega) i hi)

theorem h2q3nlp_hdr (hS : Std lim) {R W out hdr hl : ℕ} {σ : State} {r : Set ℤ}
    (l2 : σ.loc 2 = hdr) (l3 : σ.loc 3 = hl) (l5 : σ.loc 5 = out) (l7 : σ.loc 7 = R)
    (l10 : σ.loc 10 = W) (hhl : hl ≤ W) (hh : hdr + hl ≤ out) (hsp : out + R*W ≤ lim.space)
    (hRw : (R : ℤ) ≤ lim.word) (hsrc : ∀ i < hl, ((hdr+i : ℕ) : ℤ) ∈ r) :
    IEnds lim P d h2q3nlpHdr σ r (R*(40*hl+60)+10) fun σ' r' =>
      h2q3nlpHI R W out hdr hl σ r R σ' r' := by
  unfold h2q3nlpHdr
  refine IEnds.for (fun j σ1 r1 => h2q3nlpHI R W out hdr hl σ r j σ1 r1) R (40*hl+50)
    ?_ ?_ ?_ ?_ hRw (by simp [Expr.cost]; nlinarith)
  · refine ⟨fun x h1 h2 h3 => ?_, subset_rfl, fun k hk => by omega, fun y _ => rfl⟩
    simp only [Function.update_apply, if_neg h1]
  · intro j σ1 r1 hj hl11 hI
    exact h2q3nlp_hdr_round hS l2 l3 l5 l10 hhl hh hsp hsrc hj hl11 hI
  · intro σ1 r1 hl11 hI
    exact hI
  · intro j σ1 r1 hj hl11 hI
    have : σ1.loc 7 = R := by rw [hI.1 7 (by omega) (by omega) (by omega)]; exact l7
    exact ⟨trivial, by simpa [Expr.val] using this, trivial⟩

end HH

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersLibP9` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners library `prod` (h2q3nlp_): the columns stage
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

section AA

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 2000000 in
theorem h2q3nlp_arun (hS : Std lim) {hw : List ℤ} {ls : List (List (List ℤ))}
    {F tab hdr hl iw out W R : ℕ} {ptrf : ℕ → ℕ} {μ : ℕ → ℤ} {r : Set ℤ} {σ : State}
    (l0 : σ.loc 0 = F) (l1 : σ.loc 1 = tab) (l2 : σ.loc 2 = hdr) (l3 : σ.loc 3 = hl)
    (l4 : σ.loc 4 = iw) (l5 : σ.loc 5 = out) (l7 : σ.loc 7 = R) (hm : σ.mem = μ)
    (hwl : hw.length = hl) (hF : ls.length = F) (hW : W = hl + F*iw) (hR : R = h2q3nlkRs ls)
    (hRpos : 0 < R) (hits : ∀ l ∈ ls, ∀ it ∈ l, it.length = iw) (hpos : ∀ l ∈ ls, 0 < l.length)
    (hsh : Seg μ hdr hw) (hdl : ∀ i < hl, ((hdr+i : ℕ) : ℤ) ∈ r) (hhh : hdr + hl ≤ out)
    (hsp : out + R*W ≤ lim.space) (hRw : (R : ℤ) ≤ lim.word) (hFw : (F : ℤ) ≤ lim.word)
    (tabm : ∀ f < F, μ (tab+f*2) = ptrf f ∧ μ (tab+f*2+1) = (ls.getD f []).length ∧
      ((tab+f*2 : ℕ) : ℤ) ∈ r ∧ ((tab+f*2+1 : ℕ) : ℤ) ∈ r ∧ tab+f*2+1 < out)
    (srcm : ∀ f < F, ∀ a < (ls.getD f []).length, ∀ w < iw, ptrf f + a*iw + w < out ∧
      ((ptrf f + a*iw + w : ℕ) : ℤ) ∈ r ∧ μ (ptrf f + a*iw + w) = h2q3nlpV ls f a w) :
    IEnds lim P d (.set 10 (v 3 +' (v 0 *' v 4)) ;; h2q3nlpHdr ;; .set 19 (k 1) ;; h2q3nlpF) σ r
      ((R*(40*hl+60)+10) + (F*((60*R+90)*iw+70)+10) + 60) fun σ' r' =>
      σ'.loc 7 = R ∧ SameOutside μ σ'.mem out (R*W) ∧ r ⊆ r' ∧ oracleLightDenseSpan r' out (R*W) ∧
        Seg σ'.mem out (h2Q3NProd hw ls).flatten := by
  have hsw := hS.space_le
  have hw100 := hS.const_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  have hWR : W ≤ R*W := Nat.le_mul_of_pos_left _ hRpos
  have hFiw : F*iw ≤ W := by omega
  have hhlW : hl ≤ W := by omega
  refine IEnds.setI (IPR.addN (IPR.var l3) (IPR.mulN (IPR.var l0) (IPR.var l4)
    (cS (F*iw) (by omega))) (cS (hl + F*iw) (by omega))) (by simp [Expr.cost])
    fun σ1 e10 f1 m1 => ?_
  have c2 : σ1.loc 2 = hdr := by rw [f1 2 (by omega)]; exact l2
  have c3 : σ1.loc 3 = hl := by rw [f1 3 (by omega)]; exact l3
  have c5 : σ1.loc 5 = out := by rw [f1 5 (by omega)]; exact l5
  have c7 : σ1.loc 7 = R := by rw [f1 7 (by omega)]; exact l7
  have c10 : σ1.loc 10 = W := by rw [e10, hW]
  refine IEnds.thenI (R*(40*hl+60)+10) (h2q3nlp_hdr (P := P) (d := d) hS (σ := σ1) (r := r)
    c2 c3 c5 c7 c10 hhlW hhh hsp hRw hdl) (by simp [Expr.cost]; omega) ?_
  rintro σ2 r2 ⟨h1, h2, hH, hB⟩
  have hlt : ∀ y, y < out → σ2.mem y = μ y := fun y hy => by
    rw [hB y (fun k hk i hi => by have := Nat.zero_le (k*W); omega), m1, hm]
  have hH' : ∀ k < R, ∀ i < hl, σ2.mem (out+k*W+i) = μ (hdr+i) ∧
      ((out+k*W+i : ℕ) : ℤ) ∈ r2 := fun k hk i hi => by
    obtain ⟨a1, a2⟩ := hH k hk i hi
    exact ⟨by rw [a1, m1, hm], a2⟩
  refine IEnds.setI (IPR.const (n := 1) (by omega)) (by simp [Expr.cost]; omega) fun σ3 e19 f3 m3 => ?_
  have g : ∀ x, x ≠ 10 → x ≠ 11 → x ≠ 12 → x ≠ 13 → x ≠ 19 → σ3.loc x = σ.loc x :=
    fun x a b c' dd e => by rw [f3 x e, h1 x b c' dd, f1 x a]
  have E : h2q3nlpEnv lim σ3 r2 ls F tab hl iw out W R ptrf :=
    { l0 := by rw [g 0 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact l0
      l1 := by rw [g 1 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact l1
      l3 := by rw [g 3 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact l3
      l4 := by rw [g 4 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact l4
      l5 := by rw [g 5 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact l5
      l7 := by rw [g 7 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact l7
      l10 := by rw [f3 10 (by omega), h1 10 (by omega) (by omega) (by omega)]; exact c10
      hF := hF, hW := hW, hR := hR, hRpos := hRpos, hRw := hRw, hFw := hFw, hsp := hsp
      tabm := fun f hf => by
        obtain ⟨t1, t2, t3, t4, t5⟩ := tabm f hf
        exact ⟨by rw [m3, hlt _ (by omega)]; exact t1, by rw [m3, hlt _ (by omega)]; exact t2,
          h2 t3, h2 t4, t5⟩
      srcm := fun f hf a ha w hw => by
        obtain ⟨s1, s2, s3⟩ := srcm f hf a ha w hw
        exact ⟨s1, h2 s2, by rw [m3, hlt _ s1]; exact s3⟩ }
  refine (h2q3nlp_floop hS E e19).mono (by simp [Expr.cost]; omega) ?_
  rintro σ4 r4 ⟨q1, q2, q3, q4⟩
  have hcol : ∀ f w, f < F → w < iw → hl + f*iw + w < W := fun f w hf hw => by
    have := Nat.mul_le_mul_right iw (Nat.succ_le_of_lt hf); rw [hW]; nlinarith
  have hH4 : ∀ k < R, ∀ i < hl, σ4.mem (out+k*W+i) = μ (hdr+i) ∧
      ((out+k*W+i : ℕ) : ℤ) ∈ r4 := fun k hk i hi => by
    obtain ⟨a1, a2⟩ := hH' k hk i hi
    refine ⟨?_, q2 a2⟩
    rw [q4 _ (fun k' hk' f' hf' w' hw' => h2q3nlp_cell_ne (by omega) (hcol f' w' hf' hw')
      (by have := Nat.zero_le (f'*iw); omega)), m3]
    exact a1
  have hfr : ∀ y, (y < out ∨ out + R*W ≤ y) → σ4.mem y = μ y := fun y hy => by
    rw [q4 y (fun k' hk' f' hf' w' hw' => by
      have : k'*W + W ≤ R*W := by nlinarith
      have := hcol f' w' hf' hw'
      omega), m3, hB y (fun k hk i hi => by
        have : k*W + W ≤ R*W := by nlinarith
        omega), m1, hm]
  have hcells := h2q3nlp_cells (hw := hw) (ls := ls) (μ := μ) (ν := σ4.mem) (r' := r4) hwl hF hW hR hits
    hpos hsh hH4 q3
  obtain ⟨z1, z2, z3⟩ := h2q3nlp_final (hw := hw) (ls := ls) (μ := μ) (ν := σ4.mem) (r' := r4) hwl hF hW hR hits
    hpos hcells hfr
  refine ⟨by rw [q1 7 (by omega), g 7 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact l7,
    z1, h2.trans q2 |> fun h => ?_, z2, z3⟩
  exact fun x hx => q2 (h2 hx)

end AA

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersLibP10` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners library `prod` (h2q3nlp_): the nonempty case
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

section CC

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3nlp_rs_take_le {ls : List (List (List ℤ))} (h : 0 < h2q3nlkRs ls) (j : ℕ) :
    h2q3nlkRs (ls.take j) ≤ h2q3nlkRs ls := by
  have e : h2q3nlkRs ls = h2q3nlkRs (ls.take j) * h2q3nlkRs (ls.drop j) := by
    conv_lhs => rw [← List.take_append_drop j ls]
    simp [h2q3nlkRs, List.prod_append]
  have hd : 0 < h2q3nlkRs (ls.drop j) := by
    rcases Nat.eq_zero_or_pos (h2q3nlkRs (ls.drop j)) with h0 | h0
    · rw [h0] at e; omega
    · exact h0
  rw [e]; exact Nat.le_mul_of_pos_right _ hd

set_option maxHeartbeats 2000000 in
theorem h2q3nlp_case0 (hS : Std lim) {hw : List ℤ} {ls : List (List (List ℤ))}
    {F tab hdr hl iw out W R : ℕ} {ptrf : ℕ → ℕ} {μ : ℕ → ℤ} {r : Set ℤ} {σ : State} {T : ℕ}
    (l0 : σ.loc 0 = F) (l1 : σ.loc 1 = tab) (l2 : σ.loc 2 = hdr) (l3 : σ.loc 3 = hl)
    (l4 : σ.loc 4 = iw) (l5 : σ.loc 5 = out) (l6 : σ.loc 6 = 0) (hm : σ.mem = μ)
    (hwl : hw.length = hl) (hF : ls.length = F) (hW : W = hl + F*iw) (hR : R = h2q3nlkRs ls)
    (hRpos : 0 < R) (hits : ∀ l ∈ ls, ∀ it ∈ l, it.length = iw) (hpos : ∀ l ∈ ls, 0 < l.length)
    (hsh : Seg μ hdr hw) (hdl : ∀ i < hl, ((hdr+i : ℕ) : ℤ) ∈ r) (hhh : hdr + hl ≤ out)
    (hsp : out + R*W ≤ lim.space) (hRw : (R : ℤ) ≤ lim.word) (hFw : (F : ℤ) ≤ lim.word)
    (tabm : ∀ f < F, μ (tab+f*2) = ptrf f ∧ μ (tab+f*2+1) = (ls.getD f []).length ∧
      ((tab+f*2 : ℕ) : ℤ) ∈ r ∧ ((tab+f*2+1 : ℕ) : ℤ) ∈ r ∧ tab+f*2+1 < out)
    (srcm : ∀ f < F, ∀ a < (ls.getD f []).length, ∀ w < iw, ptrf f + a*iw + w < out ∧
      ((ptrf f + a*iw + w : ℕ) : ℤ) ∈ r ∧ μ (ptrf f + a*iw + w) = h2q3nlpV ls f a w)
    (hT : (50*F+10) + ((R*(40*hl+60)+10) + (F*((60*R+90)*iw+70)+10) + 60) + 100 ≤ T) :
    IEnds lim P d (.set 7 (k 1 -' v 6) ;; h2q3nlpMul ;;
      .ite (v 6 =' k 0) (.set 10 (v 3 +' (v 0 *' v 4)) ;; h2q3nlpHdr ;; .set 19 (k 1) ;; h2q3nlpF)
        .skip ;; .set 0 (v 7)) σ r T fun σ' r' =>
      σ'.loc 0 = R ∧ SameOutside μ σ'.mem out (R*W) ∧ r ⊆ r' ∧ oracleLightDenseSpan r' out (R*W) ∧
        Seg σ'.mem out (h2Q3NProd hw ls).flatten := by
  have hsw := hS.space_le
  have hw100 := hS.const_le
  refine IEnds.setI (IPR.sub (IPR.const (n := 1) (by omega)) (IPR.var l6) (by norm_num; omega))
    (by simp [Expr.cost]; omega) fun σ3 e7 f3 m3 => ?_
  have e7' : σ3.loc 7 = ((1 : ℕ) : ℤ) := by simpa using e7
  have c0 : σ3.loc 0 = F := by rw [f3 0 (by omega)]; exact l0
  have c1 : σ3.loc 1 = tab := by rw [f3 1 (by omega)]; exact l1
  have hcn : h2q3nlpCnts σ3 r ls F tab lim := fun f hf => by
    obtain ⟨t1, t2, t3, t4, t5⟩ := tabm f hf
    exact ⟨by rw [m3, hm]; exact t2, t4, by omega⟩
  have hRle : ∀ j, h2q3nlkRs (ls.take j) ≤ R := fun j => by
    rw [hR]; exact h2q3nlp_rs_take_le (hR ▸ hRpos) j
  refine IEnds.thenI (50*F+10) (h2q3nlp_mul (P := P) (d := d) hS (σ := σ3) (r := r) (R0 := 1)
    c0 c1 e7' hF hFw hcn (fun j hj => by
      rw [Nat.one_mul]; exact le_trans (by exact_mod_cast hRle j) hRw)) (by simp [Expr.cost]; omega) ?_
  rintro σ4 r4 ⟨k1, k2, k3, k4⟩
  subst k3
  have hm4 : σ4.mem = μ := by rw [k2, m3, hm]
  have g : ∀ x, x ≠ 7 → x ≠ 8 → x ≠ 9 → σ4.loc x = σ.loc x := fun x a b c' => by
    rw [k1 x a b c', f3 x a]
  have e6 : σ4.loc 6 = 0 := by rw [g 6 (by omega) (by omega) (by omega)]; exact l6
  have k4' : σ4.loc 7 = R := by rw [k4, ← hR, Nat.one_mul]
  refine IEnds.iteI (Q₁ := fun σ' r' => σ'.loc 7 = (R : ℤ) ∧ SameOutside μ σ'.mem out (R*W) ∧
      r4 ⊆ r' ∧ oracleLightDenseSpan r' out (R*W) ∧ Seg σ'.mem out (h2Q3NProd hw ls).flatten)
    ((R*(40*hl+60)+10) + (F*((60*R+90)*iw+70)+10) + 60)
    (ICR.eq (IPR.var e6) (IPR.const (n := 0) (by omega))) (fun _ => ?_) (fun ht => ?_)
    (by simp [Cond.cost, Expr.cost]; omega) ?_
  · exact h2q3nlp_arun (P := P) (d := d) hS (σ := σ4) (r := r4) (ptrf := ptrf)
      (by rw [g 0 (by omega) (by omega) (by omega)]; exact l0)
      (by rw [g 1 (by omega) (by omega) (by omega)]; exact l1)
      (by rw [g 2 (by omega) (by omega) (by omega)]; exact l2)
      (by rw [g 3 (by omega) (by omega) (by omega)]; exact l3)
      (by rw [g 4 (by omega) (by omega) (by omega)]; exact l4)
      (by rw [g 5 (by omega) (by omega) (by omega)]; exact l5) k4' hm4 hwl hF hW hR hRpos hits hpos
      hsh hdl hhh hsp hRw hFw tabm srcm
  · exact absurd rfl ht
  · rintro σ5 r5 ⟨q1, q2, q3, q4, q5⟩
    refine IEnds.setLP (IPR.var q1) (by simp [Expr.cost]; omega) fun σ6 e0 f6 m6 => ?_
    refine ⟨e0, ?_, q3, q4, ?_⟩
    · rw [m6]; exact q2
    · rw [m6]; exact q5

end CC

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersLibP11` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners library `prod` (h2q3nlp_): the empty case
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

section DD

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3nlp_prod_nil {hw : List ℤ} {ls : List (List (List ℤ))} (h : h2q3nlkRs ls = 0) :
    h2Q3NProd hw ls = [] := by
  rw [h2q3nlk_prod_hdr]
  have := h2q3nlk_prod_len ls
  rw [h] at this
  rw [List.length_eq_zero_iff.1 this]; rfl

theorem h2q3nlp_case1 (hS : Std lim) {hw : List ℤ} {ls : List (List (List ℤ))}
    {F tab out R : ℕ} {μ : ℕ → ℤ} {r : Set ℤ} {σ : State} {T : ℕ} {W : ℕ}
    (l0 : σ.loc 0 = F) (l1 : σ.loc 1 = tab) (l6 : σ.loc 6 = 1) (hm : σ.mem = μ)
    (hF : ls.length = F) (hFw : (F : ℤ) ≤ lim.word) (hR : R = h2q3nlkRs ls) (hR0 : R = 0)
    (hcn : h2q3nlpCnts σ r ls F tab lim) (hT : (50*F+10) + 100 ≤ T) :
    IEnds lim P d (.set 7 (k 1 -' v 6) ;; h2q3nlpMul ;;
      .ite (v 6 =' k 0) (.set 10 (v 3 +' (v 0 *' v 4)) ;; h2q3nlpHdr ;; .set 19 (k 1) ;; h2q3nlpF)
        .skip ;; .set 0 (v 7)) σ r T fun σ' r' =>
      σ'.loc 0 = R ∧ SameOutside μ σ'.mem out (R*W) ∧ r ⊆ r' ∧ oracleLightDenseSpan r' out (R*W) ∧
        Seg σ'.mem out (h2Q3NProd hw ls).flatten := by
  have hw100 := hS.const_le
  refine IEnds.setI (IPR.sub (IPR.const (n := 1) (by omega)) (IPR.var l6)
    (by norm_num; omega)) (by simp [Expr.cost]; omega) fun σ3 e7 f3 m3 => ?_
  have e7' : σ3.loc 7 = ((0 : ℕ) : ℤ) := by rw [e7]; simp
  have c0 : σ3.loc 0 = F := by rw [f3 0 (by omega)]; exact l0
  have c1 : σ3.loc 1 = tab := by rw [f3 1 (by omega)]; exact l1
  have hcn3 : h2q3nlpCnts σ3 r ls F tab lim := fun f hf => by
    obtain ⟨a, b, c⟩ := hcn f hf
    exact ⟨by rw [m3]; exact a, b, c⟩
  refine IEnds.thenI (50*F+10) (h2q3nlp_mul (P := P) (d := d) hS (σ := σ3) (r := r) (R0 := 0)
    c0 c1 e7' hF hFw hcn3 (fun j hj => by simp; omega)) (by simp [Expr.cost]; omega) ?_
  rintro σ4 r4 ⟨k1, k2, k3, k4⟩
  subst k3
  have hm4 : σ4.mem = μ := by rw [k2, m3, hm]
  have e6 : σ4.loc 6 = 1 := by rw [k1 6 (by omega) (by omega) (by omega), f3 6 (by omega)]; exact l6
  have k4' : σ4.loc 7 = ((0 : ℕ) : ℤ) := by rw [k4]; simp
  have hnil := h2q3nlp_prod_nil (hw := hw) (hR ▸ hR0)
  have hQ : σ4.loc 7 = (R : ℤ) ∧ SameOutside μ σ4.mem out (R*W) ∧ r4 ⊆ r4 ∧
      oracleLightDenseSpan r4 out (R*W) ∧ Seg σ4.mem out (h2Q3NProd hw ls).flatten := by
    subst hR0
    refine ⟨by simpa using k4', fun y _ => by rw [hm4], subset_rfl, fun i h0 hi => by simp at hi; omega, ?_⟩
    rw [hnil]; intro i hi; simp at hi
  refine IEnds.iteI (Q₁ := fun σ' r' => σ'.loc 7 = (R : ℤ) ∧ SameOutside μ σ'.mem out (R*W) ∧
      r4 ⊆ r' ∧ oracleLightDenseSpan r' out (R*W) ∧ Seg σ'.mem out (h2Q3NProd hw ls).flatten)
    10 (ICR.eq (IPR.var e6) (IPR.const (n := 0) (by omega))) (fun ht => ?_) (fun ht => ?_)
    (by simp [Cond.cost, Expr.cost]; omega) ?_
  · exact absurd ht (by norm_num)
  · exact IEnds.skip hQ
  · rintro σ5 r5 ⟨q1, q2, q3, q4, q5⟩
    refine IEnds.setLP (IPR.var q1) (by simp [Expr.cost]; omega) fun σ6 e0 f6 m6 => ?_
    refine ⟨e0, ?_, q3, q4, ?_⟩
    · rw [m6]; exact q2
    · rw [m6]; exact q5

end DD

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersLibP12` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners library `prod` (h2q3nlp_): the top level and the leaf

Status: `h2q3nlib_prod_done` proved (no sorry, no axiom beyond the standard ones). Time constant 300.
Files: `OwnersLibP0` (program `h2q3nlpBody`, counter arithmetic), `P1` (innermost loop: one column,
all rows), `P2` (columns of one unit), `P3` (unit loop, `h2q3nlpEnv`), `P4` (zero test and product
loops), `P5` (header loop), `P6` (list math of the final rows), `P7` (memory facts from the spec),
`P8` (assembling the final memory), `P9` (nonempty stage `arun`), `P10` (nonempty case),
`P11` (empty case), `P12` (this file: budget, `h2q3nlp_main`, leaf, `_done`).
Program: zero flag loop, `R := (1 - z)`, product loop, then (if `z = 0`) `W`, header loop, and
the column-major loops (units descending so `inner` grows by multiplication; counters a, b, kk).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

section MM

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3nlp_budget0 (R F hl iw : ℕ) (hR : 1 ≤ R) :
    2*(50*F+10) + 20 + ((R*(40*hl+60)+10) + (F*((60*R+90)*iw+70)+10) + 60) + 100 ≤
      300*(R*(hl+F*iw+1)+F+1) := by
  have h1 : F*iw ≤ R*(F*iw) := Nat.le_mul_of_pos_left _ hR
  have h2 : F ≤ R*F := Nat.le_mul_of_pos_left _ hR
  nlinarith

theorem h2q3nlp_rs_zero {ls : List (List (List ℤ))} {f : ℕ} (hf : f < ls.length)
    (h : (ls.getD f []).length = 0) : h2q3nlkRs ls = 0 := by
  have hg : ls.getD f [] = ls[f] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hf]
  rw [hg] at h
  have : (0 : ℕ) ∈ ls.map List.length := List.mem_map.2 ⟨ls[f], List.getElem_mem hf, h⟩
  exact List.prod_eq_zero this

theorem h2q3nlp_rs_pos' {ls : List (List (List ℤ))} (h : ∀ l ∈ ls, 0 < l.length) :
    0 < h2q3nlkRs ls := by
  unfold h2q3nlkRs
  exact List.prod_pos (fun a ha => by
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 ha
    exact h l hl)

set_option maxHeartbeats 4000000 in
theorem h2q3nlp_main (p : ℕ) (P : Program) (hP : P[p]? = some h2q3nlpBody) :
    H2Q3NProdL 300 p P := by
  intro lim d F tab hdr hl iw out hw items ptr μ r hS hd hwl hitl hptr hdt htab hseg hdh hhh hsp
    hword
  refine IMeets.of_body hP ?_
  have hsw := hS.space_le
  have hw100 := hS.const_le
  have hF : (List.ofFn items).length = F := by simp
  have hRs : h2q3nlkRs (List.ofFn items) = ∏ f, (items f).length := by
    unfold h2q3nlkRs
    rw [List.map_ofFn, List.prod_ofFn]
    rfl
  have hits : ∀ l ∈ List.ofFn items, ∀ it ∈ l, it.length = iw := fun l hl it hit => by
    obtain ⟨f, rfl⟩ := List.mem_ofFn.1 hl
    exact hitl f it hit
  have tabm := h2q3nlp_tabm items ptr (fun f => (hptr f).1) hdt htab
  have srcm := h2q3nlp_srcm items ptr hitl (fun f => ⟨(hptr f).2.1, (hptr f).2.2.1, (hptr f).2.2.2⟩)
  have hdl : ∀ i < hl, ((hdr+i : ℕ) : ℤ) ∈ r := fun i hi => h2q3m6_span_mem hdh i hi
  generalize hRv : (∏ f, (items f).length) = Rv at *
  generalize hls : List.ofFn items = ls at *
  have hRle : Rv ≤ Rv*(hl+F*iw+1) := Nat.le_mul_of_pos_right _ (by omega)
  have hRw : (Rv : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : Rv ≤ Rv*(hl+F*iw+1)+F)) hword
  have hFw : (F : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : F ≤ Rv*(hl+F*iw+1)+F)) hword
  unfold h2q3nlpBody
  refine IEnds.setI (IPR.const (n := 0) (by omega)) (by simp [Expr.cost]; omega) fun σ1 e6 f1 m1 => ?_
  have l0 : σ1.loc 0 = F := by rw [f1 0 (by omega)]; rfl
  have l1 : σ1.loc 1 = tab := by rw [f1 1 (by omega)]; rfl
  have l2 : σ1.loc 2 = hdr := by rw [f1 2 (by omega)]; rfl
  have l3 : σ1.loc 3 = hl := by rw [f1 3 (by omega)]; rfl
  have l4 : σ1.loc 4 = iw := by rw [f1 4 (by omega)]; rfl
  have l5 : σ1.loc 5 = out := by rw [f1 5 (by omega)]; rfl
  have e6' : σ1.loc 6 = 0 := by simpa using e6
  have hm1 : σ1.mem = μ := m1
  have hcn : h2q3nlpCnts σ1 r ls F tab lim := fun f hf => by
    obtain ⟨t1, t2, t3, t4, t5⟩ := tabm f hf
    exact ⟨by rw [hm1]; exact t2, t4, by omega⟩
  refine IEnds.thenI (50*F+10) (h2q3nlp_zero (P := P) (d := d) hS l0 l1 e6' hFw hcn)
    (by simp [Expr.cost]; omega) ?_
  rintro σ2 r2 ⟨z1, z2, z3, z4⟩
  subst z3
  have hm2 : σ2.mem = μ := by rw [z2, hm1]
  have g : ∀ x, x ≠ 6 → x ≠ 8 → x ≠ 9 → σ2.loc x = σ1.loc x := z1
  rcases z4 with ⟨hz0, hall⟩ | ⟨hz1, f0, hf0, hlen0⟩
  · have hpos : ∀ l ∈ ls, 0 < l.length := fun l hl => by
      obtain ⟨f, hf, rfl⟩ := List.mem_iff_getElem.1 hl
      have := hall f (by omega)
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hf] using this
    have hRpos : 0 < Rv := hRs ▸ h2q3nlp_rs_pos' hpos
    refine (h2q3nlp_case0 (P := P) (d := d) hS (σ := σ2) (r := r2) (R := Rv) (W := hl+F*iw)
      (ptrf := h2q3nlpPtr ptr) (hw := hw) (ls := ls)
      (by rw [g 0 (by omega) (by omega) (by omega)]; exact l0)
      (by rw [g 1 (by omega) (by omega) (by omega)]; exact l1)
      (by rw [g 2 (by omega) (by omega) (by omega)]; exact l2)
      (by rw [g 3 (by omega) (by omega) (by omega)]; exact l3)
      (by rw [g 4 (by omega) (by omega) (by omega)]; exact l4)
      (by rw [g 5 (by omega) (by omega) (by omega)]; exact l5) hz0 hm2 hwl hF rfl hRs.symm hRpos
      hits hpos hseg hdl hhh hsp hRw hFw tabm srcm ?_)
    simp only [Expr.cost]
    have := h2q3nlp_budget0 Rv F hl iw hRpos
    omega
  · have hz : Rv = 0 := hRs ▸ h2q3nlp_rs_zero (by omega) hlen0
    have hcn2 : h2q3nlpCnts σ2 r2 ls F tab lim := fun f hf => by
      obtain ⟨a, b, c⟩ := hcn f hf
      exact ⟨by rw [z2]; exact a, b, c⟩
    refine (h2q3nlp_case1 (P := P) (d := d) hS (σ := σ2) (r := r2) (R := Rv) (W := hl+F*iw)
      (hw := hw) (ls := ls)
      (by rw [g 0 (by omega) (by omega) (by omega)]; exact l0)
      (by rw [g 1 (by omega) (by omega) (by omega)]; exact l1) hz1 hm2 hF hFw hRs.symm hz hcn2 ?_)
    simp only [Expr.cost]
    omega

def h2q3nlpLeaf : H2Q3NLeaf (H2Q3NProdL 300) where
  lib := [h2q3nlpBody]
  ent := 0
  spec P base hI := by
    have hP : P[base+0]? = some h2q3nlpBody := by simpa using hI 0 (by simp)
    exact h2q3nlp_main (base+0) P hP

/-- (leaf, M) The product writer. -/
theorem h2q3nlib_prod_done : type_of% @h2q3nlib_prod :=
  ⟨300, ⟨h2q3nlpLeaf⟩⟩

end MM

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2q3nlib_prod_done

end

/-! ### merged from `FrontierH2_Q3_OwnersSelK3` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S3 `qunit`: the part
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5
  APSP.PriceCertificate

noncomputable section

theorem h2q3ns3_seg_get {mem : ℕ → ℤ} {a : ℕ} {l : List ℤ} (h : Seg mem a l) (i : ℕ)
    (hi : i < l.length) : mem (a+i) = l[i] := h i hi

set_option maxHeartbeats 4000000 in
theorem h2q3ns3_iends (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) {lim : Limits} {P : Program} {d : ℕ} {x : OracleInst} [NeZero x.p]
    {hp : 0 < x.p} (o : H2Q3NObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ) (z : Fin (h2QReqs x hp))
    (f : Fin o.F) (qa : ℕ) (hEnv : H2Q3NEnv C Q Nb M ε ps lim o mem live) (hS : Std lim)
    (hfr : o.fr₀ ≤ qa) (hsp : qa+2*h2QSites x hp ≤ lim.space) :
    IEnds lim P d h2q3ns3Leaf ⟨frame [(o.r₀ : ℤ),(z.val : ℤ),(f.val : ℤ),(qa : ℤ)], mem⟩ live
      (250*((h2QSites x hp+1)*(o.nmax+2)))
      (fun σ' r' => SameOutside mem σ'.mem qa (2*h2QSites x hp) ∧ live ⊆ r' ∧
        H2Q3NQAt ((o.G.fam (o.tau z)).U f) (o.G.qword (o.tau z) (o.D.query z) f) σ'.mem r'
          qa (qa+2*h2QSites x hp)) := by
  obtain ⟨hn, source, plan, b, hb, hRo⟩ := hEnv
  obtain ⟨hSeg0, hDense0, hr0fr, hBase, hPolAt, -, -, -, hNC⟩ := hRo
  obtain ⟨hfrd, hDA, hLn, hCat, hSh⟩ := hBase
  obtain ⟨hF0, hNat, -, -, -⟩ := hDA
  obtain ⟨ra, fra, dsc, geo, e, hSegR, hDenseR, -, hrdfr, -, hDNat, hGeo⟩ := hNat
  obtain ⟨nG, siteTab, capTab, reqTab, jobTab, qwTab, widTab, eG, hDSeg, hDDense, hDle, -, -, -, -,
    -, hqwMem, -, -, -, -, -, -, -, -, -, -, -, hqwle, hqwDense⟩ := hDNat
  obtain ⟨L', nmax', partTab, pickTab, unitTab, hGSeg, hGDense, hGle, hGfam, hGpart, hGrows,
    hGunit, hGpick, hGp1, hGp2, hGk1, hGk2, hGu1, hGu2⟩ := hGeo
  obtain ⟨hShle, hShDense, -, -, hShAt⟩ := hSh
  have hSs : ∀ i, i < 9 → ((dsc+i : ℕ) : ℤ) ∈ live := fun i hi => h2q3m6_span_mem hDDense i hi
  have hSg : ∀ i, i < 7 → ((geo+i : ℕ) : ℤ) ∈ live := fun i hi => h2q3m6_span_mem hGDense i hi
  have hreq : z.val < h2QReqs x hp := z.isLt
  have hfF : f.val < o.F := f.isLt
  obtain ⟨τ0, hτ0⟩ : ∃ τ0 : Fin o.T, τ0 = o.G.pick (o.D.query z) := ⟨_, rfl⟩
  have hτm : mem (pickTab+z.val) = (τ0.val : ℤ) := by rw [hτ0]; exact hGpick z
  have hnm : nmax' = o.nmax := by
    have := ((hGfam τ0).2).symm.trans (hLn τ0).2
    exact this
  have hnmf : (o.G.fam τ0).nmax = o.nmax := (hLn τ0).2
  have hnle : ((o.G.fam τ0).U f).n ≤ o.nmax := hnmf ▸ (o.G.fam τ0).hn f
  obtain ⟨hrowlen, hrowj⟩ := hGrows τ0 f
  have hS_eq : h2q3ns3Sites mem (partTab+τ0.val*h2QSites x hp) f.val (h2QSites x hp) =
      h2MUnitSites (h2QSites x hp) (fun i => mem (partTab+τ0.val*h2QSites x hp+i)) f.val := rfl
  rw [← hS_eq] at hrowlen
  have hSlen : (h2q3ns3Sites mem (partTab+τ0.val*h2QSites x hp) f.val (h2QSites x hp)).length ≤
      h2QSites x hp := h2q3ns3_sites_len _ _ _ _
  have hrf : h2QReqs x hp*o.F ≥ z.val*o.F + f.val + 1 := by nlinarith
  have hAm : (z.val*o.F+f.val)*o.nmax + o.nmax ≤ h2QReqs x hp*o.F*o.nmax := by
    have := Nat.mul_le_mul_right o.nmax hrf
    nlinarith
  have hzs : (z.val+1)*h2QSites x hp ≤ h2QReqs x hp*h2QSites x hp :=
    Nat.mul_le_mul_right _ hreq
  have hts : (τ0.val+1)*h2QSites x hp ≤ o.T*h2QSites x hp := Nat.mul_le_mul_right _ τ0.isLt
  have hrowF : ∀ i < h2QSites x hp, partTab+τ0.val*h2QSites x hp+i < lim.space ∧
      ((partTab+τ0.val*h2QSites x hp+i : ℕ) : ℤ) ∈ live := fun i hi => by
    have hlt := h2q3_idx_lt τ0.isLt hi
    refine ⟨by omega, ?_⟩
    have := h2q3m6_span_mem hGp2 (τ0.val*h2QSites x hp+i) hlt
    rwa [← Nat.add_assoc] at this
  have hqwF : ∀ i < h2QSites x hp, qwTab+z.val*h2QSites x hp+i < lim.space ∧
      ((qwTab+z.val*h2QSites x hp+i : ℕ) : ℤ) ∈ live := fun i hi => by
    have hlt := h2q3_idx_lt hreq hi
    refine ⟨by omega, ?_⟩
    have := h2q3m6_span_mem hqwDense.1 (z.val*h2QSites x hp+i) hlt
    rwa [← Nat.add_assoc] at this
  have hts' : τ0.val*h2QSites x hp+h2QSites x hp ≤ o.T*h2QSites x hp := by
    have := hts; rw [Nat.succ_mul] at this; exact this
  have hzs' : z.val*h2QSites x hp+h2QSites x hp ≤ h2QReqs x hp*h2QSites x hp := by
    have := hzs; rw [Nat.succ_mul] at this; exact this
  have hdis1 : partTab+τ0.val*h2QSites x hp+h2QSites x hp ≤ qa := by omega
  have hdis2 : qwTab+z.val*h2QSites x hp+h2QSites x hp ≤ qa := by omega
  have hshF : ∀ j < (h2q3ns3Sites mem (partTab+τ0.val*h2QSites x hp) f.val (h2QSites x hp)).length,
      o.sh+(z.val*o.F+f.val)*o.nmax+j < lim.space ∧
      ((o.sh+(z.val*o.F+f.val)*o.nmax+j : ℕ) : ℤ) ∈ live := fun j hj => by
    have hjn : j < o.nmax := by omega
    refine ⟨by omega, ?_⟩
    have hlt : (z.val*o.F+f.val)*o.nmax+j < h2QReqs x hp*o.F*o.nmax := by omega
    have := h2q3m6_span_mem hShDense _ hlt
    rwa [← Nat.add_assoc] at this
  have hdis3 : o.sh+(z.val*o.F+f.val)*o.nmax+
      (h2q3ns3Sites mem (partTab+τ0.val*h2QSites x hp) f.val (h2QSites x hp)).length ≤ qa := by
    omega
  have hee : (z.val*o.F+f.val)*o.nmax = z.val*o.nmax*o.F+f.val*o.nmax := by ring
  have hzn : z.val*o.nmax ≤ z.val*o.nmax*o.F := Nat.le_mul_of_pos_right _ hF0
  have hbig : z.val*o.nmax ≤ lim.space ∧ z.val*o.nmax*o.F ≤ lim.space ∧ f.val*o.nmax ≤ lim.space ∧
      o.sh+(z.val*o.nmax*o.F+f.val*o.nmax) ≤ lim.space := by
    refine ⟨by omega, by omega, by omega, by omega⟩
  have hE := h2q3ns3_runE (P := P) (d := d) (z := z.val) (f := f.val)
    (qa := qa) (r0 := o.r₀) (rd := o.rd) (sh := o.sh) (dsc := dsc) (geo := geo)
    (sites := h2QSites x hp) (qwTab := qwTab) (partTab := partTab) (pickTab := pickTab)
    (nmax := o.nmax) (F := o.F) (τ := τ0.val) (μ := mem) (r := live) hS
    (by simpa using h2q3ns3_seg_get hSeg0 1 (by simp))
    (by simpa using h2q3ns3_seg_get hSeg0 3 (by simp))
    (by simpa using h2q3ns3_seg_get hSegR 2 (by simp))
    (by simpa using h2q3ns3_seg_get hSegR 3 (by simp))
    (by simpa using h2q3ns3_seg_get hDSeg 0 (by simp))
    (by simpa using h2q3ns3_seg_get hDSeg 7 (by simp))
    (by simpa using h2q3ns3_seg_get hGSeg 4 (by simp))
    (by simpa using h2q3ns3_seg_get hGSeg 5 (by simp))
    (by rw [← hnm]; simpa using h2q3ns3_seg_get hGSeg 3 (by simp))
    (by simpa using h2q3ns3_seg_get hGSeg 0 (by simp))
    (by exact_mod_cast hτm)
    (h2q3m6_span_mem hDense0 1 (by norm_num))
    (h2q3m6_span_mem hDense0 3 (by norm_num)) (h2q3m6_span_mem hDenseR 2 (by norm_num))
    (h2q3m6_span_mem hDenseR 3 (by norm_num)) (by simpa using hSs 0 (by norm_num))
    (hSs 7 (by norm_num)) (hSg 4 (by norm_num))
    (hSg 5 (by norm_num)) (hSg 3 (by norm_num))
    (by simpa using hSg 0 (by norm_num))
    (h2q3m6_span_mem hGk2 z.val hreq)
    (by omega) (by omega)
    hrowF hqwF hdis1 hdis2 hshF hdis3 hbig
  refine hE.mono le_rfl ?_
  rintro σ' r' ⟨hout, hr, hlet, hsh', hdense⟩
  subst hτ0
  rw [hrowlen] at hlet hsh' hdense
  have hn2 : ((o.G.fam (o.tau z)).U f).n ≤ h2QSites x hp := hrowlen ▸ hSlen
  refine ⟨fun y hy => hout y hy, hr, ⟨Nat.zero_le _, by omega,
    h2q3m6_span_of fun c hc => hdense c hc⟩, fun j => ?_, fun j dd => ?_⟩
  · obtain ⟨i, hi1, hi2, -⟩ := hrowj j
    rw [hi2 (o.D.query z)]
    have := hqwMem z (e.symm i)
    rw [Equiv.apply_symm_apply] at this
    rw [hlet j.val j.isLt, ← this]
    have hi1' : (h2q3ns3Sites mem (partTab+(o.G.pick (o.D.query z)).val*h2QSites x hp) f.val
        (h2QSites x hp))[j.val]? = some i.val := hi1
    have hg : (h2q3ns3Sites mem (partTab+(o.G.pick (o.D.query z)).val*h2QSites x hp) f.val
        (h2QSites x hp)).getD j.val 0 = i.val := by
      rw [List.getD_eq_getElem?_getD, hi1']; rfl
    rw [hg]
  · have := (hShAt z f).1 j dd
    rw [hsh' j.val j.isLt]
    exact this

/-- The select body: `r₀ := M[r₁+1]`, then the leaf. -/
def h2q3ns3Body : Stmt := .set 0 (M (v 0 +' k 1)) ;; h2q3ns3Leaf

theorem h2q3ns3_leaf_spec (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) (pr : ℕ) (P : Program) (hP : P[pr]? = some h2q3ns3Leaf) :
    H2Q3NQunitL C Q Nb M ε ps 250 pr P := by
  intro lim d x _ hp o mem live z f qa hEnv hS hd hfr hsp
  exact IMeets.of_body hP (h2q3ns3_iends C Q Nb M ε ps o mem live z f qa hEnv hS hfr hsp)

theorem h2q3ns3_spec (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) (A : H2Q3NSAddr) (P : Program)
    (hP : P[A.qunit]? = some h2q3ns3Body) : H2Q3NQunitSpec C Q Nb M ε ps 260 A P := by
  intro lim d x _ hp k mem live z f qa hEnv hS hd hfr hsp
  rcases k with ⟨o, ng, gdT, rOff, grp, gd, rl, rPtr, r₁, fr₁⟩
  obtain ⟨hn, source, plan, b, hb, hRec⟩ := hEnv
  obtain ⟨hRo, hr0r1, hSegK, hDenseK, hr1fr, -⟩ := hRec
  have hEnvO : H2Q3NEnv C Q Nb M ε ps lim o mem live := ⟨hn, source, plan, b, hb, hRo⟩
  have hm : mem (r₁+1) = (o.r₀ : ℤ) := by simpa using h2q3ns3_seg_get hSegK 1 (by simp)
  have hl : ((r₁+1 : ℕ) : ℤ) ∈ live := h2q3m6_span_mem hDenseK 1 (by norm_num)
  dsimp only at hr0r1 hr1fr hfr hsp ⊢
  have hX : 2 ≤ (h2QSites x hp+1)*(o.nmax+2) := by nlinarith [Nat.zero_le (h2QSites x hp), Nat.zero_le o.nmax]
  refine IMeets.of_body hP ?_
  unfold h2q3ns3Body
  refine h2q3m1_ld (a := r₁) hS (by simp [frame]) (by omega) hm hl (by omega) ?_
  have e : ({ (⟨frame [(r₁ : ℤ),(z.val : ℤ),(f.val : ℤ),(qa : ℤ)], mem⟩ : State) with
      loc := Function.update (frame [(r₁ : ℤ),(z.val : ℤ),(f.val : ℤ),(qa : ℤ)]) 0 (o.r₀ : ℤ) } :
      State) = ⟨frame [(o.r₀ : ℤ),(z.val : ℤ),(f.val : ℤ),(qa : ℤ)], mem⟩ := by
    show State.mk _ mem = State.mk _ mem
    congr 1
    funext i
    rcases i with _ | _ | _ | i <;> simp [frame, Function.update_apply]
  simp only [e]
  exact (h2q3ns3_iends C Q Nb M ε ps o mem live z f qa hEnvO hS (by omega) hsp).mono
    (by omega) (fun _ _ h => h)

def h2q3ns3Part (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage) :
    H2Q3NSPart 1 (fun A _ => A.qunit) (fun _ _ => True) (H2Q3NQunitSpec C Q Nb M ε ps 260) where
  lib _ := [h2q3ns3Body]
  len := 1
  hlen _ := rfl
  ent := ![0]
  spec := by
    intro A P base hown hinst _
    have hA : A.qunit = base := by simpa using hown 0
    have hP : P[A.qunit]? = some h2q3ns3Body := by
      rw [hA]; simpa using hinst 0 (by simp)
    exact h2q3ns3_spec C Q Nb M ε ps A P hP

/-- (S3, S) -/
theorem h2q3nsel_s3_qunit_done : type_of% @h2q3nsel_s3_qunit :=
  fun C Q Nb M ε ps => ⟨260, ⟨h2q3ns3Part C Q Nb M ε ps⟩⟩

def h2q3ns3LeafPart (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) : H2Q3NLeaf (H2Q3NQunitL C Q Nb M ε ps 250) where
  lib := [h2q3ns3Leaf]
  ent := 0
  spec P base hI := by
    have hP : P[base+0]? = some h2q3ns3Leaf := by simpa using hI 0 (by simp)
    exact h2q3ns3_leaf_spec C Q Nb M ε ps (base+0) P hP

/-- (leaf, S) -/
theorem h2q3nlib_qunit_done : type_of% @h2q3nlib_qunit :=
  fun C Q Nb M ε ps => ⟨250, ⟨h2q3ns3LeafPart C Q Nb M ε ps⟩⟩

end

end Frontier
end APSPResearch


#print axioms APSPResearch.Frontier.h2q3nsel_s3_qunit_done
#print axioms APSPResearch.Frontier.h2q3nlib_qunit_done

end

/-! ### merged from `FrontierH2_Q3_SamplesP4Env` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P4 (`sets`): the environment, written blocks, and the append loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

/-- The fixed data of one `sets` call. -/
structure H2q4SP where
  U : UnitSpec
  Ac : UnitAct U
  ρ : Fin (U.L+1) → ℕ
  μ0 : ℕ → ℤ
  u : ℕ
  top : ℕ
  wi : ℕ
  s : ℕ
  p : Ac.Pre

/-- Static facts. -/
structure H2q4SFix (E : H2q4SP) (lim : Limits) (d : ℕ) : Prop where
  ulim : H2Q3SUnitLim E.U lim d 3
  bnd : H2Q3SBnd E.U E.Ac E.ρ
  top : E.top ≤ E.wi
  wi : E.wi + 5^E.U.n*(E.U.L+3) ≤ E.s
  sp : E.s + h2Q3SWsCells E.U.n ≤ lim.space

/-- The invariant environment: the registers `0..6`, the context, the word table, and the memory
outside the workspace. -/
structure H2q4SEnv (E : H2q4SP) (σ : State) (r : Set ℤ) : Prop where
  l0 : σ.loc 0 = E.u
  l1 : σ.loc 1 = E.wi
  l2 : σ.loc 2 = E.p.val
  l3 : σ.loc 3 = E.s
  l4 : σ.loc 4 = E.U.n
  l5 : σ.loc 5 = E.U.L + 3
  l6 : σ.loc 6 = ((5^E.U.n : ℕ) : ℤ)
  ctx : H2Q3SCtxAt E.U E.Ac E.ρ σ.mem r E.u E.top
  wit : H2Q3SWiAt E.U E.Ac σ.mem r E.wi
  out : ∀ z, (z < E.s ∨ E.s + h2Q3SWsCells E.U.n ≤ z) → σ.mem z = E.μ0 z

theorem H2q4SEnv.step {E : H2q4SP} {σ σ' : State} {r r' : Set ℤ} (h : H2q4SEnv E σ r) (htop : E.top ≤ E.s)
    (hwi : E.wi + 5^E.U.n*(E.U.L+3) ≤ E.s) (hl : ∀ y < 7, σ'.loc y = σ.loc y)
    (hm : ∀ z, (z < E.s ∨ E.s + h2Q3SWsCells E.U.n ≤ z) → σ'.mem z = σ.mem z) (hr : r ⊆ r') :
    H2q4SEnv E σ' r' where
  l0 := by rw [hl 0 (by omega)]; exact h.l0
  l1 := by rw [hl 1 (by omega)]; exact h.l1
  l2 := by rw [hl 2 (by omega)]; exact h.l2
  l3 := by rw [hl 3 (by omega)]; exact h.l3
  l4 := by rw [hl 4 (by omega)]; exact h.l4
  l5 := by rw [hl 5 (by omega)]; exact h.l5
  l6 := by rw [hl 6 (by omega)]; exact h.l6
  ctx := h2q3s4_ctx_trans h.ctx (fun z hz => hm z (Or.inl (by omega))) hr
  wit := h2q3s4_wi_trans h.wit (fun z hz => hm z (Or.inl (by omega))) hr
  out := fun z hz => by rw [hm z hz]; exact h.out z hz

theorem H2q4SFix.htop {E : H2q4SP} {lim : Limits} {d : ℕ} (h : H2q4SFix E lim d) :
    E.top ≤ E.s := le_trans h.top (by have := h.wi; omega)

theorem H2q4SEnv.upd {E : H2q4SP} {σ σ' : State} {r r' : Set ℤ} {lim : Limits} {d : ℕ}
    (h : H2q4SEnv E σ r) (hF : H2q4SFix E lim d) (y : ℕ) (v : ℤ) (hy : 7 ≤ y)
    (hl : σ'.loc = Function.update σ.loc y v) (hm : σ'.mem = σ.mem) (hr : r ⊆ r') :
    H2q4SEnv E σ' r' :=
  h.step hF.htop hF.wi (fun z hz => by rw [hl]; simp [Function.update_of_ne (show z ≠ y by omega)])
    (fun z _ => by rw [hm]) hr

/-- The block `l` was written at address `a` (and nothing else). -/
def h2q4Wrote (σ σ' : State) (r r' : Set ℤ) (a : ℕ) (l : List ℤ) : Prop :=
  Seg σ'.mem a l ∧ (∀ z, (z < a ∨ a + l.length ≤ z) → σ'.mem z = σ.mem z) ∧ r ⊆ r' ∧
  oracleLightDenseSpan r' a l.length

theorem h2q4Wrote.refl (σ : State) (r : Set ℤ) (a : ℕ) : h2q4Wrote σ σ r r a [] :=
  ⟨fun i hi => by simp at hi, fun _ _ => rfl, subset_rfl, fun i h1 h2 => by simp at h2; omega⟩

theorem h2q4Wrote.snoc {σ σ' σ'' : State} {r r' r'' : Set ℤ} {a : ℕ} {l : List ℤ} {x : ℤ}
    (h1 : h2q4Wrote σ σ' r r' a l) (h2 : h2q4Wrote σ' σ'' r' r'' (a+l.length) [x]) :
    h2q4Wrote σ σ'' r r'' a (l ++ [x]) := by
  obtain ⟨s1, f1, r1, p1⟩ := h1
  obtain ⟨s2, f2, r2, p2⟩ := h2
  refine ⟨fun i hi => ?_, fun z hz => ?_, r1.trans r2, fun i hi0 hi1 => ?_⟩
  · by_cases hl : i < l.length
    · rw [List.getElem_append_left hl, ← s1 i hl]
      exact (f2 (a+i) (Or.inl (by omega)))
    · have : i = l.length := by simp at hi; omega
      subst this
      simp only [List.getElem_append_right (le_refl _), Nat.sub_self]
      simpa using s2 0 (by simp)
  · simp at hz
    rw [f2 z (by simp; omega), f1 z (by omega)]
  · simp at hi1
    by_cases hl : i < l.length
    · exact r2 (p1 i hi0 (by exact_mod_cast hl))
    · have : i = l.length := by omega
      subst this
      simpa using p2 0 le_rfl (by simp)

theorem h2q4Wrote.append {σ σ' σ'' : State} {r r' r'' : Set ℤ} {a : ℕ} {l m : List ℤ}
    (h1 : h2q4Wrote σ σ' r r' a l) (h2 : h2q4Wrote σ' σ'' r' r'' (a+l.length) m) :
    h2q4Wrote σ σ'' r r'' a (l ++ m) := by
  obtain ⟨s1, f1, r1, p1⟩ := h1
  obtain ⟨s2, f2, r2, p2⟩ := h2
  refine ⟨fun i hi => ?_, fun z hz => ?_, r1.trans r2, fun i hi0 hi1 => ?_⟩
  · by_cases hl : i < l.length
    · rw [List.getElem_append_left hl, ← s1 i hl]
      exact (f2 (a+i) (Or.inl (by omega)))
    · rw [List.getElem_append_right (by omega)]
      have := s2 (i - l.length) (by simp at hi; omega)
      have e : a + l.length + (i - l.length) = a + i := by omega
      rw [e] at this
      exact this
  · simp at hz
    rw [f2 z (by omega), f1 z (by omega)]
  · simp at hi1
    by_cases hl : i < l.length
    · exact r2 (p1 i hi0 (by exact_mod_cast hl))
    · have := p2 (i - l.length) (by omega) (by omega)
      have e : ((a + l.length : ℕ) : ℤ) + (i - l.length) = a + i := by push_cast; ring
      rw [e] at this
      exact this

theorem h2q4Wrote.congr {σ σ' σ1 σ2 : State} {r r' : Set ℤ} {a : ℕ} {F : List ℤ}
    (h : h2q4Wrote σ σ' r r' a F) (h1 : σ1.mem = σ.mem) (h2 : σ2.mem = σ'.mem) :
    h2q4Wrote σ1 σ2 r r' a F :=
  ⟨by simpa [h2] using h.1, fun z hz => by rw [h2, h.2.1 z hz, h1], h.2.2⟩

/-- A single stored word. -/
theorem h2q4Wrote.single {σ σ' : State} {r r' : Set ℤ} {a : ℕ} {x : ℤ}
    (hm : σ'.mem = Function.update σ.mem a x) (hr : r' = insert (a : ℤ) r) :
    h2q4Wrote σ σ' r r' a [x] := by
  subst hr
  refine ⟨fun i hi => ?_, fun z hz => ?_, fun z hz => Set.mem_insert_of_mem _ hz, fun i h1 h2 => ?_⟩
  · simp at hi; subst hi; simp [hm]
  · simp at hz
    rw [hm, Function.update_of_ne (by omega)]
  · simp at h2
    have : i = 0 := by omega
    subst this; simp

/-- The mid-loop state of a block-appending loop: everything written so far is in `F`. -/
def h2q4Filled (σ : State) (r : Set ℤ) (a : ℕ) (F : List ℤ) : Prop :=
  Seg σ.mem a F ∧ oracleLightDenseSpan r a F.length

theorem h2q4Filled.step {σ σ' : State} {r r' : Set ℤ} {a : ℕ} {F l : List ℤ} (h : h2q4Filled σ r a F)
    (hw : h2q4Wrote σ σ' r r' (a+F.length) l) : h2q4Filled σ' r' a (F ++ l) := by
  obtain ⟨s1, p1⟩ := h
  obtain ⟨s2, f2, r2, p2⟩ := hw
  refine ⟨fun i hi => ?_, fun i hi0 hi1 => ?_⟩
  · by_cases hl : i < F.length
    · rw [List.getElem_append_left hl, ← s1 i hl]
      exact f2 (a+i) (Or.inl (by omega))
    · rw [List.getElem_append_right (by omega)]
      have := s2 (i - F.length) (by simp at hi; omega)
      have e : a + F.length + (i - F.length) = a + i := by omega
      rw [e] at this
      exact this
  · simp at hi1
    by_cases hl : i < F.length
    · exact r2 (p1 i hi0 (by exact_mod_cast hl))
    · have := p2 (i - F.length) (by omega) (by omega)
      have e : ((a + F.length : ℕ) : ℤ) + (i - F.length) = a + i := by push_cast; ring
      rw [e] at this
      exact this

theorem h2q4Filled.nil (σ : State) (r : Set ℤ) (a : ℕ) : h2q4Filled σ r a [] :=
  ⟨fun i hi => by simp at hi, fun i h1 h2 => by simp at h2; omega⟩

theorem h2q4Wrote.filled {σ σ' : State} {r r' : Set ℤ} {a : ℕ} {F : List ℤ}
    (h : h2q4Wrote σ σ' r r' a F) : h2q4Filled σ' r' a F := ⟨h.1, h.2.2.2⟩

theorem h2q4Wrote.mono_r {σ σ' : State} {r r2 r' : Set ℤ} {a : ℕ} {l : List ℤ}
    (h : h2q4Wrote σ σ' r2 r' a l) (hr : r ⊆ r2) : h2q4Wrote σ σ' r r' a l :=
  ⟨h.1, h.2.1, hr.trans h.2.2.1, h.2.2.2⟩

theorem h2q4Wrote.of_mem {σ σ' : State} {r r' : Set ℤ} {a : ℕ} {l : List ℤ}
    (h : h2q4Wrote σ σ' r r' a l) {σ0 : State} (hm : σ0.mem = σ.mem) :
    h2q4Wrote σ0 σ' r r' a l :=
  ⟨h.1, fun z hz => by rw [h.2.1 z hz, hm], h.2.2⟩

theorem h2q4Filled.frame {σ σ' : State} {r r' : Set ℤ} {a : ℕ} {F : List ℤ}
    (h : h2q4Filled σ r a F) (hm : ∀ z, a ≤ z → z < a + F.length → σ'.mem z = σ.mem z)
    (hr : r ⊆ r') : h2q4Filled σ' r' a F :=
  ⟨fun i hi => by rw [hm (a+i) (by omega) (by omega)]; exact h.1 i hi,
    fun i h1 h2 => hr (h.2 i h1 h2)⟩

/-- The regions already built. -/
def h2q4RegsOK (σ : State) (r : Set ℤ) (regs : List (ℕ × List ℤ)) : Prop :=
  ∀ x ∈ regs, h2q4Filled σ r x.1 x.2

theorem h2q4RegsOK.frame {σ σ' : State} {r r' : Set ℤ} {regs : List (ℕ × List ℤ)} {w : ℕ}
    {l : List ℤ} (h : h2q4RegsOK σ r regs) (hw : h2q4Wrote σ σ' r r' w l)
    (hb : ∀ x ∈ regs, x.1 + x.2.length ≤ w) : h2q4RegsOK σ' r' regs := fun x hx =>
  (h x hx).frame (fun z _ hz => hw.2.1 z (Or.inl (by have := hb x hx; omega))) hw.2.2.1

theorem h2q4RegsOK.same {σ σ' : State} {r r' : Set ℤ} {regs : List (ℕ × List ℤ)}
    (h : h2q4RegsOK σ r regs) (hm : σ'.mem = σ.mem) (hr : r ⊆ r') : h2q4RegsOK σ' r' regs :=
  fun x hx => (h x hx).frame (fun z _ _ => by rw [hm]) hr

/-- Calls with an arbitrary state. -/
theorem IEnds.callThenP4 {lim : Limits} {P : Program} {d : ℕ} {σ : State} {r : Set ℤ} {T p x : ℕ}
    {args : List Expr} {vals : List ℤ} {T' : ℕ} {R : ℤ → (ℕ → ℤ) → Set ℤ → Prop} {s : Stmt}
    {Q : State → Set ℤ → Prop} (hp : IMeets lim P p (d+1) vals σ.mem r T' R)
    (ha : ∀ e ∈ args, e.Safe lim σ) (hv : args.map (·.val σ) = vals)
    (hra : ∀ e ∈ args, OracleNativeExpressionReads σ r e) (hd : d < lim.depth)
    (hT : (args.map Expr.cost).sum+2+T' ≤ T)
    (h : ∀ ret μ' r', R ret μ' r' →
      IEnds lim P d s ⟨Function.update σ.loc x ret, μ'⟩ r' (T-((args.map Expr.cost).sum+2+T')) Q) :
    IEnds lim P d (.call p args x ;; s) σ r T Q :=
  IEnds.seq _ (IEnds.call (Q := fun σ' r' => ∃ ret μ', R ret μ' r' ∧
      σ' = ⟨Function.update σ.loc x ret, μ'⟩) hp ha hv hra hd le_rfl
    (fun ret μ' r' hR => ⟨ret, μ', hR, rfl⟩)) (by
      rintro _ r' ⟨ret, μ', hR, rfl⟩
      exact h ret μ' r' hR) hT

/-- Stores with an arbitrary state. -/
theorem IEnds.storeThenP4 {lim : Limits} {P : Program} {d : ℕ} {σ : State} {r : Set ℤ} {T : ℕ}
    {a e : Expr} {s : Stmt} {Q : State → Set ℤ → Prop} (ha : a.Safe lim σ) (he : e.Safe lim σ)
    (hA : lim.Addr (a.val σ)) (hra : OracleNativeExpressionReads σ r a)
    (hre : OracleNativeExpressionReads σ r e) (hT : a.cost+e.cost+1 ≤ T)
    (h : IEnds lim P d s { σ with mem := Function.update σ.mem (a.val σ).toNat (e.val σ) }
      (insert (a.val σ) r) (T-(a.cost+e.cost+1)) Q) :
    IEnds lim P d (.store a e ;; s) σ r T Q :=
  IEnds.seq _ (IEnds.store (Q := fun σ' r' => σ' = ⟨σ.loc,
      Function.update σ.mem (a.val σ).toNat (e.val σ)⟩ ∧ r' = insert (a.val σ) r) ha he hA hra hre
    le_rfl ⟨rfl, rfl⟩) (by rintro _ _ ⟨rfl, rfl⟩; exact h) hT

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP4Loop` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P4 (`sets`): the block-appending loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

/-- Everything appended by the first `j` rounds. -/
def h2q4AppF (f : ℕ → List ℤ) (j : ℕ) : List ℤ := (List.range j).flatMap f

theorem h2q4AppF_zero (f : ℕ → List ℤ) : h2q4AppF f 0 = [] := by simp [h2q4AppF]

theorem h2q4AppF_succ (f : ℕ → List ℤ) (j : ℕ) : h2q4AppF f (j+1) = h2q4AppF f j ++ f j := by
  simp [h2q4AppF, List.range_succ]

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q4AppF_len_le (f : ℕ → List ℤ) {j K : ℕ} (h : j ≤ K) :
    (h2q4AppF f j).length ≤ (h2q4AppF f K).length := by
  induction K, h using Nat.le_induction with
  | base => exact le_rfl
  | succ K _ ih => rw [h2q4AppF_succ]; simp; omega

theorem h2q4AppendLoop {σ : State} {r : Set ℤ} {E : H2q4SP} {i hr ar : ℕ} {body : Stmt} (hS : H2q4SEnv E σ r)
    (K : ℕ) (f : ℕ → List ℤ) (a B : ℕ) (hB : a + (h2q4AppF f K).length ≤ B) (Pre : ℕ → State → Set ℤ → Prop) (Tb : ℕ)
    (hK : (K : ℤ) ≤ lim.word) (hi7 : 7 ≤ i) (hir : hr ≠ i) (hia : ar ≠ i)
    (htop : E.top ≤ E.s) (hwi : E.wi + 5^E.U.n*(E.U.L+3) ≤ E.s)
    (hPi : ∀ j σ r v, Pre j σ r → Pre j ⟨Function.update σ.loc i v, σ.mem⟩ r)
    (hP0 : Pre 0 σ r) (hhr : σ.loc hr = K) (har : σ.loc ar = a)
    (hbody : ∀ j σ r, j < K → H2q4SEnv E σ r → Pre j σ r → σ.loc i = j → σ.loc hr = K →
      σ.loc ar = ((a + (h2q4AppF f j).length : ℕ) : ℤ) →
      a + (h2q4AppF f j).length + (f j).length ≤ B →
      IEnds lim P d body σ r Tb fun σ' r' => σ'.loc i = j ∧ H2q4SEnv E σ' r' ∧ Pre (j+1) σ' r' ∧
        σ'.loc hr = K ∧ σ'.loc ar = ((a + (h2q4AppF f j).length + (f j).length : ℕ) : ℤ) ∧
        h2q4Wrote σ σ' r r' (a + (h2q4AppF f j).length) (f j)) :
    IEnds lim P d (Stmt.for i (v hr) body) σ r (K*(Tb+8)+6) fun σ' r' =>
      H2q4SEnv E σ' r' ∧ Pre K σ' r' ∧ σ'.loc hr = K ∧
      σ'.loc ar = ((a + (h2q4AppF f K).length : ℕ) : ℤ) ∧ h2q4Wrote σ σ' r r' a (h2q4AppF f K) := by
  have hSi : ∀ σ' r' v, H2q4SEnv E σ' r' → H2q4SEnv E ⟨Function.update σ'.loc i v, σ'.mem⟩ r' := by
    intro σ' r' v h
    refine h.step htop hwi (fun y hy => ?_) (fun _ _ => rfl) subset_rfl
    simp [Function.update_of_ne (show y ≠ i by omega)]
  have hTT : K*((v hr).cost+Tb+7)+(v hr).cost+5 ≤ K*(Tb+8)+6 := by
    have : (v hr).cost = 1 := rfl
    rw [this]; nlinarith
  refine IEnds.for (i := i) (hi := v hr) (body := body)
    (fun j σ' r' => H2q4SEnv E σ' r' ∧ Pre j σ' r' ∧ σ'.loc hr = K ∧
      σ'.loc ar = ((a + (h2q4AppF f j).length : ℕ) : ℤ) ∧ h2q4Wrote σ σ' r r' a (h2q4AppF f j)) K Tb
    ⟨hSi σ r 0 hS, hPi 0 σ r 0 hP0, by simp [Function.update_of_ne hir, hhr],
      by simp [Function.update_of_ne hia, har, h2q4AppF_zero],
      by rw [h2q4AppF_zero]; exact h2q4Wrote.congr (σ2 := ⟨Function.update σ.loc i 0, σ.mem⟩) (h2q4Wrote.refl σ r a) rfl rfl⟩
    ?_ ?_ ?_ hK hTT
  · rintro j σ' r' hj hc ⟨h1, h2, h3, h4, h5⟩
    refine (hbody j σ' r' hj h1 h2 hc h3 h4 (by have := h2q4AppF_len_le f (show j+1 ≤ K from hj); rw [h2q4AppF_succ] at this; simp at this; omega)).mono le_rfl ?_
    rintro σ'' r'' ⟨c1, c2, c3, c4, c5, c6⟩
    refine ⟨c1, hSi _ _ _ c2, hPi _ _ _ _ c3, by simp [Function.update_of_ne hir, c4],
      by simp [Function.update_of_ne hia, c5, h2q4AppF_succ]; ring, ?_⟩
    rw [h2q4AppF_succ]
    exact h5.append c6
  · rintro σ' r' hc ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, h3, h4, h5⟩
  · rintro j σ' r' hj hc ⟨h1, h2, h3, h4, h5⟩
    refine ⟨trivial, by simpa [Expr.val] using h3, reads_reg rfl⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP4Call` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P4 (`sets`): the callee wrappers (registers in, flag out)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ} {A : H2Q3SAddr}

theorem h2q4_preds {c2 : ℕ} (hQ : H2Q3SPredSpec c2 A P) {E : H2q4SP} {σ : State} {r : Set ℤ}
    (hF : H2q4SFix E lim d) (hS : H2q4SEnv E σ r) :
    (∀ (p : E.Ac.Pre) (ω : Word E.U.n),
      IMeets lim P A.shaped (d+1) [(E.u : ℤ),(E.wi : ℤ),(p.val : ℤ),h2Q3SC ω] σ.mem r
        (c2*((E.U.n+1)*(E.U.L+2)))
        (fun ret μ' r' => ret = (if E.Ac.ShapedW E.ρ p ω then 1 else 0) ∧ μ' = σ.mem ∧ r ⊆ r')) ∧
    (∀ q b : Word E.U.n,
      IMeets lim P A.inc (d+1) [(E.u : ℤ),(E.wi : ℤ),h2Q3SC q,h2Q3SC b] σ.mem r
        (c2*((E.U.n+1)*(E.U.L+2)))
        (fun ret μ' r' => ret = (if E.U.Inc E.ρ q b then 1 else 0) ∧ μ' = σ.mem ∧ r ⊆ r')) ∧
    (∀ (p : E.Ac.Pre) (q b ω : Word E.U.n),
      IMeets lim P A.elig (d+1) [(E.u : ℤ),(E.wi : ℤ),(p.val : ℤ),h2Q3SC q,h2Q3SC b,h2Q3SC ω]
        σ.mem r (c2*((E.U.n+1)*(E.U.L+2)))
        (fun ret μ' r' => ret = (if E.Ac.Eligible p q (E.Ac.rawKey p b).1 ω then 1 else 0) ∧
          μ' = σ.mem ∧ r ⊆ r')) ∧
    (∀ (p : E.Ac.Pre) (ω k : Word E.U.n),
      IMeets lim P A.keyFits (d+1) [(E.u : ℤ),(E.wi : ℤ),(p.val : ℤ),h2Q3SC ω,h2Q3SC k] σ.mem r
        (c2*((E.U.n+1)*(E.U.L+2)))
        (fun ret μ' r' => ret = (if E.Ac.KeyFits E.ρ p ω (k, E.Ac.canonKey E.ρ) then 1 else 0) ∧
          μ' = σ.mem ∧ r ⊆ r')) ∧
    (∀ (p : E.Ac.Pre) (q ω : Word E.U.n),
      IMeets lim P A.route (d+1) [(E.u : ℤ),(E.wi : ℤ),(p.val : ℤ),h2Q3SC q,h2Q3SC ω] σ.mem r
        (c2*((E.U.n+1)*(E.U.L+2)))
        (fun ret μ' r' => ret = (if E.Ac.RouteOK E.ρ p q ω then 1 else 0) ∧ μ' = σ.mem ∧
          r ⊆ r')) := by
  have h1 := hF.ulim.1
  have h2 := hF.ulim.2.1
  have h3 := hF.ulim.2.2
  have h4 := hF.wi
  have h5 := hF.sp
  exact hQ lim (d+1) E.U E.Ac E.ρ σ.mem r E.u E.top E.wi ⟨h1, by omega, h3⟩ hS.ctx hF.bnd hS.wit hF.top
    (by omega)

theorem h2q4_pow_word (n L : ℕ) : ((5^(n+1) : ℕ) : ℤ) ≤ ((h2Q3SUnitWord n L : ℕ) : ℤ) := by
  unfold h2Q3SUnitWord
  have h1 : 1 ≤ (n+2)^(L+8) := Nat.one_le_pow _ _ (by omega)
  have h2 : 5^(n+1) ≤ 2^(14*n+10) := by
    calc 5^(n+1) ≤ 8^(n+1) := Nat.pow_le_pow_left (by norm_num) _
      _ = 2^(3*(n+1)) := by rw [pow_mul]; norm_num
      _ ≤ 2^(14*n+10) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have : 5^(n+1) ≤ (n+2)^(L+8) * 2^(14*n+10) := le_trans h2 (Nat.le_mul_of_pos_left _ h1)
  exact_mod_cast this

theorem h2q4_call_rank {c1 : ℕ} (hR : H2Q3SRankSpec c1 A P) {E : H2q4SP} {σ : State}
    {r : Set ℤ} (hF : H2q4SFix E lim d) (hS : H2q4SEnv E σ r) (kr x j : ℕ)
    (hk : σ.loc kr = j) (hj : j < 5^E.U.n) :
    IEnds lim P d (.call A.rank [v 4, v kr] x) σ r (4 + c1*(E.U.n+1)) fun σ' r' =>
      σ'.loc = Function.update σ.loc x (h2Q3RankCode E.U.n j : ℕ) ∧ σ'.mem = σ.mem ∧ r ⊆ r' := by
  have h1 := hF.ulim.1
  have h2 := hF.ulim.2.1
  have h3 := hF.ulim.2.2
  have hw := le_trans (h2q4_pow_word E.U.n E.U.L) h3
  have hp := hR lim (d+1) E.U.n j σ.mem r h1 (by omega) hw hj
  refine IEnds.call (vals := [(E.U.n : ℤ), (j : ℤ)]) hp ?_ ?_ ?_ (by omega)
    (by simp [Expr.cost]) ?_
  · intro e he; simp at he; rcases he with rfl | rfl <;> trivial
  · simp [Expr.val, hS.l4, hk]
  · intro e he; simp at he; rcases he with rfl | rfl <;> exact reads_reg rfl
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    subst h1 h2
    exact ⟨rfl, rfl, h3⟩


theorem h2q4_call_shaped {c2 : ℕ} (hQ : H2Q3SPredSpec c2 A P) {E : H2q4SP} {σ : State}
    {r : Set ℤ} (hF : H2q4SFix E lim d) (hS : H2q4SEnv E σ r) (wr x : ℕ) (ω : Word E.U.n)
    (hw : σ.loc wr = h2Q3SC ω) :
    IEnds lim P d (.call A.shaped [v 0, v 1, v 2, v wr] x) σ r
      (6 + c2*((E.U.n+1)*(E.U.L+2))) fun σ' r' =>
      σ'.loc = Function.update σ.loc x (if E.Ac.ShapedW E.ρ E.p ω then 1 else 0) ∧
        σ'.mem = σ.mem ∧ r ⊆ r' := by
  have h2 := hF.ulim.2.1
  refine IEnds.call (vals := [(E.u : ℤ),(E.wi : ℤ),(E.p.val : ℤ),h2Q3SC ω])
    (((h2q4_preds hQ hF hS).1 E.p ω).mono le_rfl fun _ _ _ h => h) ?_ ?_ ?_ (by omega)
    (by simp [Expr.cost]) ?_
  · intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl <;> trivial
  · simp [Expr.val, hS.l0, hS.l1, hS.l2, hw]
  · intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl <;> exact reads_reg rfl
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    subst h1 h2
    exact ⟨rfl, rfl, h3⟩

theorem h2q4_call_inc {c2 : ℕ} (hQ : H2Q3SPredSpec c2 A P) {E : H2q4SP} {σ : State}
    {r : Set ℤ} (hF : H2q4SFix E lim d) (hS : H2q4SEnv E σ r) (qr br x : ℕ) (q b : Word E.U.n)
    (hq : σ.loc qr = h2Q3SC q) (hb : σ.loc br = h2Q3SC b) :
    IEnds lim P d (.call A.inc [v 0, v 1, v qr, v br] x) σ r
      (6 + c2*((E.U.n+1)*(E.U.L+2))) fun σ' r' =>
      σ'.loc = Function.update σ.loc x (if E.U.Inc E.ρ q b then 1 else 0) ∧
        σ'.mem = σ.mem ∧ r ⊆ r' := by
  have h2 := hF.ulim.2.1
  refine IEnds.call (vals := [(E.u : ℤ),(E.wi : ℤ),h2Q3SC q,h2Q3SC b])
    (((h2q4_preds hQ hF hS).2.1 q b).mono le_rfl fun _ _ _ h => h) ?_ ?_ ?_ (by omega)
    (by simp [Expr.cost]) ?_
  · intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl <;> trivial
  · simp [Expr.val, hS.l0, hS.l1, hq, hb]
  · intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl <;> exact reads_reg rfl
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    subst h1 h2
    exact ⟨rfl, rfl, h3⟩

theorem h2q4_call_elig {c2 : ℕ} (hQ : H2Q3SPredSpec c2 A P) {E : H2q4SP} {σ : State}
    {r : Set ℤ} (hF : H2q4SFix E lim d) (hS : H2q4SEnv E σ r) (qr br wr x : ℕ)
    (q b ω : Word E.U.n) (hq : σ.loc qr = h2Q3SC q) (hb : σ.loc br = h2Q3SC b)
    (hw : σ.loc wr = h2Q3SC ω) :
    IEnds lim P d (.call A.elig [v 0, v 1, v 2, v qr, v br, v wr] x) σ r
      (8 + c2*((E.U.n+1)*(E.U.L+2))) fun σ' r' =>
      σ'.loc = Function.update σ.loc x
        (if E.Ac.Eligible E.p q (E.Ac.rawKey E.p b).1 ω then 1 else 0) ∧
        σ'.mem = σ.mem ∧ r ⊆ r' := by
  have h2 := hF.ulim.2.1
  refine IEnds.call (vals := [(E.u : ℤ),(E.wi : ℤ),(E.p.val : ℤ),h2Q3SC q,h2Q3SC b,h2Q3SC ω])
    (((h2q4_preds hQ hF hS).2.2.1 E.p q b ω).mono le_rfl fun _ _ _ h => h) ?_ ?_ ?_ (by omega)
    (by simp [Expr.cost]) ?_
  · intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
  · simp [Expr.val, hS.l0, hS.l1, hS.l2, hq, hb, hw]
  · intro e he; simp at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> exact reads_reg rfl
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    subst h1 h2
    exact ⟨rfl, rfl, h3⟩

theorem h2q4_call_keyFits {c2 : ℕ} (hQ : H2Q3SPredSpec c2 A P) {E : H2q4SP} {σ : State}
    {r : Set ℤ} (hF : H2q4SFix E lim d) (hS : H2q4SEnv E σ r) (wr kr x : ℕ)
    (ω k : Word E.U.n) (hw : σ.loc wr = h2Q3SC ω) (hk : σ.loc kr = h2Q3SC k) :
    IEnds lim P d (.call A.keyFits [v 0, v 1, v 2, v wr, v kr] x) σ r
      (7 + c2*((E.U.n+1)*(E.U.L+2))) fun σ' r' =>
      σ'.loc = Function.update σ.loc x
        (if E.Ac.KeyFits E.ρ E.p ω (k, E.Ac.canonKey E.ρ) then 1 else 0) ∧
        σ'.mem = σ.mem ∧ r ⊆ r' := by
  have h2 := hF.ulim.2.1
  refine IEnds.call (vals := [(E.u : ℤ),(E.wi : ℤ),(E.p.val : ℤ),h2Q3SC ω,h2Q3SC k])
    (((h2q4_preds hQ hF hS).2.2.2.1 E.p ω k).mono le_rfl fun _ _ _ h => h) ?_ ?_ ?_ (by omega)
    (by simp [Expr.cost]) ?_
  · intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> trivial
  · simp [Expr.val, hS.l0, hS.l1, hS.l2, hw, hk]
  · intro e he; simp at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> exact reads_reg rfl
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    subst h1 h2
    exact ⟨rfl, rfl, h3⟩

theorem h2q4_call_route {c2 : ℕ} (hQ : H2Q3SPredSpec c2 A P) {E : H2q4SP} {σ : State}
    {r : Set ℤ} (hF : H2q4SFix E lim d) (hS : H2q4SEnv E σ r) (qr wr x : ℕ)
    (q ω : Word E.U.n) (hq : σ.loc qr = h2Q3SC q) (hw : σ.loc wr = h2Q3SC ω) :
    IEnds lim P d (.call A.route [v 0, v 1, v 2, v qr, v wr] x) σ r
      (7 + c2*((E.U.n+1)*(E.U.L+2))) fun σ' r' =>
      σ'.loc = Function.update σ.loc x (if E.Ac.RouteOK E.ρ E.p q ω then 1 else 0) ∧
        σ'.mem = σ.mem ∧ r ⊆ r' := by
  have h2 := hF.ulim.2.1
  refine IEnds.call (vals := [(E.u : ℤ),(E.wi : ℤ),(E.p.val : ℤ),h2Q3SC q,h2Q3SC ω])
    (((h2q4_preds hQ hF hS).2.2.2.2 E.p q ω).mono le_rfl fun _ _ _ h => h) ?_ ?_ ?_ (by omega)
    (by simp [Expr.cost]) ?_
  · intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> trivial
  · simp [Expr.val, hS.l0, hS.l1, hS.l2, hq, hw]
  · intro e he; simp at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> exact reads_reg rfl
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    subst h1 h2
    exact ⟨rfl, rfl, h3⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP4Cnt` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P4 (`sets`): the counting loop over the candidates
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

/-- The counting body: load the candidate, run the predicate call `C`, add its flag. -/
def h2q4CntBody (C : Stmt) : Stmt :=
  .set 9 (M (v 12 +' v 8)) ;; C ;; .set 29 (v 29 +' v 10)

def h2q4CntLoop (C : Stmt) : Stmt := Stmt.for 8 (v 13) (h2q4CntBody C)

theorem h2q4_count_take {α : Type} (ws : List α) (f : α → Bool) (j : ℕ) (hj : j < ws.length) :
    (ws.take (j+1)).countP f = (ws.take j).countP f + (if f ws[j] then 1 else 0) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.countP_append]
  by_cases h : f ws[j] = true <;> simp [h, List.countP_cons]

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q4CntLoop_iends {σ : State} {r : Set ℤ} {E : H2q4SP} {C : Stmt} (hS : H2q4SEnv E σ r)
    (hF : H2q4SFix E lim d) (ws : List (Word E.U.n)) (cp : ℕ) (f : Word E.U.n → Bool)
    (X : (ℕ → ℤ) → Prop) (Tc c0 : ℕ)
    (hws : h2q4Filled σ r cp (ws.map h2Q3SC)) (hsp : cp + ws.length ≤ lim.space)
    (h12 : σ.loc 12 = cp) (h13 : σ.loc 13 = ws.length) (h29 : σ.loc 29 = c0) (hX : X σ.loc)
    (hXs : ∀ l, X l → ∀ y, (y = 8 ∨ y = 9 ∨ y = 10 ∨ y = 29) → ∀ z, X (Function.update l y z))
    (hcw : ((c0 + ws.length : ℕ) : ℤ) ≤ lim.word)
    (hC : ∀ ω ∈ ws, ∀ (σ' : State) (r' : Set ℤ), H2q4SEnv E σ' r' → X σ'.loc →
      σ'.loc 9 = h2Q3SC ω → IEnds lim P d C σ' r' Tc fun σ'' r'' =>
        σ''.loc = Function.update σ'.loc 10 (if f ω then 1 else 0) ∧ σ''.mem = σ'.mem ∧ r' ⊆ r'') :
    IEnds lim P d (h2q4CntLoop C) σ r (ws.length*(Tc+28)+6) fun σ' r' =>
      H2q4SEnv E σ' r' ∧ σ'.loc 29 = ((c0 + ws.countP f : ℕ) : ℤ) ∧
      (∀ y, y ≠ 8 → y ≠ 9 → y ≠ 10 → y ≠ 29 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r ⊆ r' := by
  have h100 := hF.ulim.1.const_le
  have hsw := hF.ulim.1.space_le
  have htop : E.top ≤ E.s := le_trans hF.top (by have := hF.wi; omega)
  have hwi := hF.wi
  have hlw : ((ws.length : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (by omega : ws.length ≤ c0 + ws.length)) hcw
  have hSi : ∀ (σ' : State) r' v, H2q4SEnv E σ' r' → H2q4SEnv E ⟨Function.update σ'.loc 8 v, σ'.mem⟩ r' := by
    intro σ' r' v h
    refine h.step htop hwi (fun y hy => ?_) (fun _ _ => rfl) subset_rfl
    simp [Function.update_of_ne (show y ≠ 8 by omega)]
  have hTT : ws.length*((v 13).cost+(Tc+20)+7)+(v 13).cost+5 ≤ ws.length*(Tc+28)+6 := by
    have : (v 13).cost = 1 := rfl
    rw [this]; nlinarith
  refine IEnds.for (i := 8) (hi := v 13) (body := h2q4CntBody C)
    (fun j σ' r' => H2q4SEnv E σ' r' ∧ X σ'.loc ∧ σ'.loc 12 = cp ∧ σ'.loc 13 = ws.length ∧
      σ'.loc 29 = ((c0 + (ws.take j).countP f : ℕ) : ℤ) ∧
      (∀ y, y ≠ 8 → y ≠ 9 → y ≠ 10 → y ≠ 29 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r ⊆ r')
    ws.length (Tc+20) ⟨hSi σ r 0 hS, hXs _ hX 8 (by simp) 0, by simp [h12], by simp [h13],
      by simp [h29], fun y h8 _ _ _ => by simp [Function.update_of_ne h8], rfl, subset_rfl⟩ ?_ ?_ ?_ hlw
    hTT
  · rintro j σ' r' hj hc ⟨a1, aX, a12, a13, a29, aF, am, ar⟩
    have hjw : j < ws.length := hj
    set ω := ws[j] with hω
    have hcode : σ'.mem (cp + j) = h2Q3SC ω := by
      have := hws.1 j (by simpa using hjw)
      rw [am]; simpa [hω] using this
    have hlive : ((cp + j : ℕ) : ℤ) ∈ r' := by
      have := hws.2 j (by omega) (by simpa using hjw)
      exact ar (by simpa using this)
    have hcpj : cp + j < lim.space := by omega
    have htn : ((cp : ℤ) + (j : ℤ)).toNat = cp + j := by omega
    have hmem : ω ∈ ws := List.getElem_mem hjw
    unfold h2q4CntBody
    refine IEnds.setAtThen' (h2Q3SC ω) ?_ ?_ ?_ (by simp [Expr.cost]) ?_
    · simp only [Expr.Safe, Expr.val, Op.eval, a12, hc, Limits.Addr]
      exact ⟨⟨trivial, trivial, by rw [abs_le]; constructor <;> omega⟩, by omega, by omega⟩
    · simp only [Expr.val, Op.eval, a12, hc, htn]
      exact hcode
    · simp only [OracleNativeExpressionReads, Expr.val, Op.eval, a12, hc, htn]
      refine ⟨⟨trivial, trivial⟩, ?_⟩
      push_cast at hlive; exact hlive
    · have hS9 : H2q4SEnv E ⟨Function.update σ'.loc 9 (h2Q3SC ω), σ'.mem⟩ r' := by
        refine a1.step htop hwi (fun y hy => ?_) (fun _ _ => rfl) subset_rfl
        simp [Function.update_of_ne (show y ≠ 9 by omega)]
      refine IEnds.seq Tc (hC ω hmem _ r' hS9 (hXs _ aX 9 (by simp) _) (by simp)) ?_
        (by simp [Expr.cost])
      rintro σ3 r3 ⟨hl, hm, hr⟩
      have hl29 : σ3.loc 29 = σ'.loc 29 := by rw [hl]; simp
      have hl10 : σ3.loc 10 = if f ω then 1 else 0 := by rw [hl]; simp
      have hlt : σ3.loc 29 + σ3.loc 10 = ((c0 + (ws.take (j+1)).countP f : ℕ) : ℤ) := by
        rw [hl29, hl10, a29, h2q4_count_take ws f j hjw]
        split_ifs <;> simp <;> ring
      have hbnd : ((c0 + (ws.take (j+1)).countP f : ℕ) : ℤ) ≤ lim.word := by
        have h1 : (ws.take (j+1)).countP f ≤ ws.length :=
          le_trans List.countP_le_length (by simp)
        have h2 : c0 + (ws.take (j+1)).countP f ≤ c0 + ws.length := by omega
        exact le_trans (by exact_mod_cast h2) hcw
      refine IEnds.set ?_ (reads_reg rfl) (by simp [Expr.cost]) ?_
      · simp only [Expr.Safe, Expr.val, Op.eval]
        refine ⟨trivial, trivial, ?_⟩
        rw [hlt, abs_of_nonneg (by positivity)]; exact hbnd
      · have hv : (v 29 +' v 10 : Expr).val σ3 = ((c0 + (ws.take (j+1)).countP f : ℕ) : ℤ) := by
          simp only [Expr.val, Op.eval]; exact hlt
        simp only [hv]
        have hl' : ∀ y, y ≠ 9 → y ≠ 10 → σ3.loc y = σ'.loc y := fun y h9 h10 => by
          rw [hl]; simp [Function.update_of_ne h9, Function.update_of_ne h10]
        have hm' : σ3.mem = σ'.mem := hm
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [Function.update_apply, hl' 8 (by omega) (by omega), hc]
        · refine a1.step htop hwi (fun y hy => ?_) (fun z _ => by simp [hm']) (hr)
          simp [Function.update_apply, hl' y (by omega) (by omega), show y ≠ 8 by omega,
            show y ≠ 29 by omega]
        · rw [hl]
          exact hXs _ (hXs _ (hXs _ (hXs _ aX 9 (by simp) _) 10 (by simp) _) 29 (by simp) _) 8
            (by simp) _
        · simp [Function.update_apply, hl' 12 (by omega) (by omega), a12]
        · simp [Function.update_apply, hl' 13 (by omega) (by omega), a13]
        · simp
        · intro y h8 h9 h10 h29
          simp [Function.update_apply, h8, h29, hl' y h9 h10, aF y h8 h9 h10 h29]
        · simp [hm', am]
        · exact ar.trans hr
  · rintro σ' r' hc ⟨a1, aX, a12, a13, a29, aF, am, ar⟩
    refine ⟨a1, ?_, fun y h8 h9 h10 h29' => aF y h8 h9 h10 h29', am, ar⟩
    rw [a29, List.take_of_length_le (le_of_eq rfl)]
  · rintro j σ' r' hj hc ⟨a1, aX, a12, a13, a29, aF, am, ar⟩
    exact ⟨trivial, by simpa [Expr.val] using a13, reads_reg rfl⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP4Code` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P4 (`sets`): the program

Frame `[u, wi, p, s | n, L+3, N=5^n | i, j, code, flag, AD, candP, nC, rteP, covP, nR, q, -, nP, Z,
hitP, kxP, rxP, crP, krP, rrP, accP, b, cnt]` (registers `0..29`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

/-- `n`, `L+3`, `N = 5^n`. -/
def h2q4Setup : Stmt :=
  .set 4 (M (v 0)) ;; .set 5 (M (v 0 +' k 2) +' k 3) ;; .set 7 (k 1) ;;
  Stmt.for 8 (v 4) (.set 7 (v 7 *' k 5)) ;; .set 6 (v 7)

/-- Phase 1: the candidates. -/
def h2q4Body1 (A : H2Q3SAddr) : Stmt :=
  .call A.rank [v 4, v 8] 9 ;; .call A.shaped [v 0, v 1, v 2, v 9] 10 ;;
  .ite (v 10 =' k 0) .skip (.store (v 11) (v 9) ;; .set 11 (v 11 +' k 1))

def h2q4Phase1 (A : H2Q3SAddr) : Stmt :=
  .set 11 (v 3 +' k 14) ;; .set 12 (v 11) ;; Stmt.for 8 (v 6) (h2q4Body1 A) ;;
  .set 13 (v 11 -' v 12) ;; .set 14 (v 11)

/-- Phase 2: the routes. -/
def h2q4Body2 (A : H2Q3SAddr) : Stmt :=
  .call A.rank [v 4, v 8] 9 ;; .set 10 (M (v 1 +' v 9 *' v 5)) ;;
  .ite (v 10 =' v 2) (.store (v 11) (v 9) ;; .set 11 (v 11 +' k 1)) .skip

def h2q4Phase2 (A : H2Q3SAddr) : Stmt :=
  Stmt.for 8 (v 6) (h2q4Body2 A) ;; .set 16 (v 11 -' v 14) ;; .set 15 (v 11)

/-- Phase 3: the cover pairs. -/
def h2q4Body3i (A : H2Q3SAddr) : Stmt :=
  .call A.rank [v 4, v 8] 9 ;; .call A.inc [v 0, v 1, v 17, v 9] 10 ;;
  .ite (v 10 =' k 0) .skip
    (.store (v 11) (v 17) ;; .store (v 11 +' k 1) (v 9) ;; .set 11 (v 11 +' k 2) ;;
      .set 19 (v 19 +' k 1))

def h2q4Body3o (A : H2Q3SAddr) : Stmt :=
  .set 17 (M (v 14 +' v 7)) ;; Stmt.for 8 (v 6) (h2q4Body3i A)

def h2q4Phase3 (A : H2Q3SAddr) : Stmt :=
  .set 19 (k 0) ;; Stmt.for 7 (v 16) (h2q4Body3o A)

/-- Phase 3c: a second copy of the routes, after the pair words. -/
def h2q4Phase3c : Stmt :=
  .set 20 (v 11) ;; Stmt.for 7 (v 16) (.set 17 (M (v 14 +' v 7)) ;; .store (v 11) (v 17) ;; .set 11 (v 11 +' k 1))

/-- A run of `v hr` zero words appended at `v 11`. -/
def h2q4Zero (hr : ℕ) : Stmt :=
  Stmt.for 7 (v hr) (.store (v 11) (k 0) ;; .set 11 (v 11 +' k 1))

/-- Phase 4: the hit flags (all zero), then the pointer of the cover counts. -/
def h2q4Phase4 : Stmt :=
  .set 21 (v 11) ;; h2q4Zero 19 ;; .set 22 (v 11)

/-- Phase 5: the counts over the candidates. -/
def h2q4Row5a (A : H2Q3SAddr) : Stmt :=
  .set 17 (M (v 15 +' v 7 +' v 7)) ;; .set 28 (M (v 15 +' v 7 +' v 7 +' k 1)) ;; .set 29 (k 0) ;;
  h2q4CntLoop (.call A.elig [v 0, v 1, v 2, v 17, v 28, v 9] 10) ;;
  .store (v 11) (v 29) ;; .set 11 (v 11 +' k 1)

def h2q4Row5b (A : H2Q3SAddr) : Stmt :=
  .call A.rank [v 4, v 7] 28 ;; .set 29 (k 0) ;;
  h2q4CntLoop (.call A.keyFits [v 0, v 1, v 2, v 9, v 28] 10) ;;
  .store (v 11) (v 29) ;; .set 11 (v 11 +' k 1)

def h2q4Row5c (A : H2Q3SAddr) : Stmt :=
  .set 17 (M (v 14 +' v 7)) ;; .set 29 (k 0) ;;
  h2q4CntLoop (.call A.route [v 0, v 1, v 2, v 17, v 9] 10) ;;
  .store (v 11) (v 29) ;; .set 11 (v 11 +' k 1)

def h2q4Phase5a (A : H2Q3SAddr) : Stmt :=
  Stmt.for 7 (v 19) (h2q4Row5a A) ;; .set 23 (v 11) ;; h2q4Zero 6 ;; .set 24 (v 11)

def h2q4Phase5b (A : H2Q3SAddr) : Stmt :=
  Stmt.for 7 (v 6) (h2q4Row5b A) ;; .set 25 (v 11) ;; h2q4Zero 16 ;; .set 26 (v 11)

def h2q4Phase5c (A : H2Q3SAddr) : Stmt :=
  Stmt.for 7 (v 16) (h2q4Row5c A) ;; .set 27 (v 11)

def h2q4Phase5 (A : H2Q3SAddr) : Stmt :=
  h2q4Phase5a A ;; h2q4Phase5b A ;; h2q4Phase5c A

/-- The header stores: register `y` at `s+j` for each `y` in the list. -/
def h2q4Hdr : List ℕ → ℕ → Stmt
  | [], _ => .skip
  | y :: ys, j => .store (v 3 +' k j) (v y) ;; h2q4Hdr ys (j+1)

/-- The header. -/
def h2q4Header : Stmt :=
  .set 18 (k 0) ;; h2q4Hdr [12, 13, 15, 19, 20, 16, 21, 22, 23, 24, 25, 26, 27, 18] 0

def h2q4Body (A : H2Q3SAddr) : Stmt :=
  h2q4Setup ;; h2q4Phase1 A ;; h2q4Phase2 A ;; h2q4Phase3 A ;; h2q4Phase3c ;; (h2q4Phase4 ;; h2q4Phase5 A) ;;
  h2q4Header

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP4Pure` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P4 (`sets`): the pure lists of the workspace
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

/-- The cover pairs of a route `q`: the bases `b` with `Inc ρ q b`. -/
def h2q4PairF {U : UnitSpec} (ρ : Fin (U.L+1) → ℕ) (q : Word U.n) : List (Word U.n × Word U.n) :=
  (allWords U.n).filterMap fun b => if U.Inc ρ q b then some (q, b) else none

theorem h2q4_flatMap_filter {α β : Type} (l : List α) (P : α → Prop) [DecidablePred P]
    (g : α → List β) :
    l.flatMap (fun q => if P q then g q else []) = (l.filter fun q => decide (P q)).flatMap g := by
  induction l with
  | nil => simp
  | cons a t ih =>
    by_cases h : P a <;> simp [List.flatMap_cons, List.filter_cons, h, ih]

theorem h2q4_covPairs_eq {U : UnitSpec} (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (p : A.Pre) :
    h2Q3SCovPairs A ρ p = (h2Q3SRoutes A p).flatMap (h2q4PairF ρ) := by
  unfold h2Q3SCovPairs h2Q3SRoutes
  rw [← h2q4_flatMap_filter (allWords U.n) (fun q => A.prefixIdx q = some p) (h2q4PairF ρ)]
  refine List.flatMap_congr fun q _ => ?_
  unfold h2q4PairF
  by_cases h : A.prefixIdx q = some p
  · simp [h]
  · simp [h]

theorem h2q4_pairF_length {U : UnitSpec} (ρ : Fin (U.L+1) → ℕ) (q : Word U.n) :
    (h2q4PairF ρ q).length ≤ 5^U.n := by
  unfold h2q4PairF
  exact le_trans (List.length_filterMap_le _ _) (by simp [length_allWords])

theorem h2q4_length_flatMap_le {α β : Type} (l : List α) (g : α → List β) (m : ℕ)
    (h : ∀ a ∈ l, (g a).length ≤ m) : (l.flatMap g).length ≤ l.length * m := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have := h a (by simp)
    have := ih (fun x hx => h x (by simp [hx]))
    nlinarith

theorem h2q4_routes_len {U : UnitSpec} (A : UnitAct U) (p : A.Pre) :
    (h2Q3SRoutes A p).length ≤ 5^U.n := by
  unfold h2Q3SRoutes
  exact le_trans (List.length_filter_le _ _) (by simp [length_allWords])

theorem h2q4_cands_len {U : UnitSpec} (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (p : A.Pre) :
    (A.cands ρ p).length ≤ 5^U.n := by
  unfold UnitAct.cands
  exact le_trans (List.length_filter_le _ _) (by simp [length_allWords])

theorem h2q4_pairs_len {U : UnitSpec} (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (p : A.Pre) :
    (h2Q3SCovPairs A ρ p).length ≤ 5^U.n * 5^U.n := by
  rw [h2q4_covPairs_eq]
  refine le_trans (h2q4_length_flatMap_le _ _ (5^U.n) fun q _ => h2q4_pairF_length ρ q) ?_
  exact Nat.mul_le_mul_right _ (h2q4_routes_len A p)

/-- The workspace is large enough for all the regions. -/
theorem h2q4_cells (n nC nR nP : ℕ) (hC : nC ≤ 5^n) (hR : nR ≤ 5^n) (hP : nP ≤ 5^n*5^n) :
    14 + nC + nR + 2*nP + nP + nP + 5^n + 5^n + nR + nR + (nC + nP) ≤ h2Q3SWsCells n := by
  unfold h2Q3SWsCells
  have h25 : (25:ℕ)^n = 5^n*5^n := by rw [← mul_pow]; norm_num
  have h1 : 1 ≤ 5^n := Nat.one_le_pow _ _ (by norm_num)
  rw [h25]
  nlinarith

theorem h2q4_filter_map_ite {α β : Type} (l : List ℕ) (w : ℕ → α) (P : α → Prop) [DecidablePred P]
    (g : α → β) :
    ((l.map w).filter fun x => decide (P x)).map g =
      l.flatMap (fun k => if P (w k) then [g (w k)] else []) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    by_cases h : P (w a) <;> simp [List.flatMap_cons, List.filter_cons, h, ih]

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP4Setup` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P4 (`sets`): the setup (`n`, `L+3`, `5^n`)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

theorem h2q4_L_word (n L : ℕ) : L + 3 ≤ h2Q3SUnitWord n L := by
  unfold h2Q3SUnitWord
  have h1 : L + 8 < 2^(L+8) := Nat.lt_two_pow_self
  have h2 : 2^(L+8) ≤ (n+2)^(L+8) := Nat.pow_le_pow_left (by omega) _
  have h3 : 1 ≤ 2^(14*n+10) := Nat.one_le_pow _ _ (by norm_num)
  nlinarith

theorem h2q4_n_word (n L : ℕ) : n ≤ h2Q3SUnitWord n L := by
  have h1 : n < 5^(n+1) := lt_of_lt_of_le (Nat.lt_pow_self (by norm_num : 1 < 5)) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have := h2q4_pow_word n L
  omega

theorem h2q4_ctx_n {U : UnitSpec} {A : UnitAct U} {ρ : Fin (U.L+1) → ℕ} {mem : ℕ → ℤ}
    {r : Set ℤ} {u top : ℕ} (h : H2Q3SCtxAt U A ρ mem r u top) :
    mem u = U.n ∧ (u : ℤ) ∈ r ∧ u < top := by
  obtain ⟨catJ, catL, hs, hin, -⟩ := h
  have hw : 0 < h2Q3SCtxW U.L := by unfold h2Q3SCtxW; omega
  refine ⟨?_, ?_, by have := hin.2.1; omega⟩
  · have := hs 0 (by simp [h2Q3SCtxWords]); simpa [h2Q3SCtxWords] using this
  · have := hin.2.2 0 le_rfl (by exact_mod_cast hw); simpa using this

theorem h2q4_ctx_L {U : UnitSpec} {A : UnitAct U} {ρ : Fin (U.L+1) → ℕ} {mem : ℕ → ℤ}
    {r : Set ℤ} {u top : ℕ} (h : H2Q3SCtxAt U A ρ mem r u top) :
    mem (u+2) = U.L ∧ ((u+2 : ℕ) : ℤ) ∈ r ∧ u+2 < top := by
  obtain ⟨catJ, catL, hs, hin, -⟩ := h
  have hw : 2 < h2Q3SCtxW U.L := by unfold h2Q3SCtxW; omega
  refine ⟨?_, ?_, by have := hin.2.1; omega⟩
  · have := hs 2 (by simp [h2Q3SCtxWords]); simpa [h2Q3SCtxWords] using this
  · have := hin.2.2 2 (by omega) (by exact_mod_cast hw); simpa using this

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q4Pow_iends {σ : State} {r : Set ℤ} {n : ℕ} (hS : Std lim)
    (hw : (((5^n : ℕ)) : ℤ) ≤ lim.word) (hn : (n : ℤ) ≤ lim.word)
    (l4 : σ.loc 4 = n) (l7 : σ.loc 7 = 1) :
    IEnds lim P d (Stmt.for 8 (v 4) (.set 7 (v 7 *' k 5))) σ r (12*n+6) fun σ' r' =>
      σ'.loc 7 = ((5^n : ℕ) : ℤ) ∧ (∀ y, y ≠ 7 → y ≠ 8 → σ'.loc y = σ.loc y) ∧
      σ'.mem = σ.mem ∧ r' = r := by
  have h100 := hS.const_le
  refine IEnds.for (i := 8) (hi := v 4)
    (fun j σ' r' => σ'.loc 4 = n ∧ σ'.loc 7 = ((5^j : ℕ) : ℤ) ∧
      (∀ y, y ≠ 7 → y ≠ 8 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r) n 4
    ⟨by simpa using l4, by simpa using l7, fun y h7 h8 => by simp [Function.update_of_ne h8], rfl, rfl⟩
    ?_ ?_ ?_ hn (by simp [Expr.cost]; omega)
  · rintro j σ' r' hj hc ⟨a4, a7, aF, am, rfl⟩
    have h5 : (5^(j+1) : ℕ) ≤ 5^n := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h5w : (((5^(j+1) : ℕ)) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h5) hw
    have hsafe : (v 7 *' k 5).Safe lim σ' := by
      simp only [Expr.Safe, Expr.val, Op.eval, a7]
      refine ⟨trivial, by omega, ?_⟩
      have : ((5^j : ℕ) : ℤ) * ((5 : ℕ) : ℤ) = ((5^(j+1) : ℕ) : ℤ) := by push_cast; ring
      rw [this, abs_of_nonneg (Int.natCast_nonneg _)]; exact h5w
    refine IEnds.set hsafe (reads_reg rfl) (by simp [Expr.cost]) ?_
    refine ⟨by simp [hc], ?_, ?_, ?_, ?_, rfl⟩
    · simp [a4]
    · simp [Expr.val, Op.eval, a7, pow_succ]
    · intro y h7 h8; simp [Function.update_apply, h7, h8, aF y h7 h8]
    · simpa using am
  · rintro σ' r' hc ⟨a4, a7, aF, am, rfl⟩
    exact ⟨a7, aF, am, rfl⟩
  · rintro j σ' r' hj hc ⟨a4, a7, aF, am, rfl⟩
    exact ⟨trivial, by simpa [Expr.val] using a4, reads_reg rfl⟩

theorem h2q4Setup_iends {E : H2q4SP} {σ : State} {r : Set ℤ} (hF : H2q4SFix E lim d)
    (h0 : σ.loc 0 = E.u) (h1 : σ.loc 1 = E.wi) (h2 : σ.loc 2 = E.p.val) (h3 : σ.loc 3 = E.s)
    (hctx : H2Q3SCtxAt E.U E.Ac E.ρ σ.mem r E.u E.top) (hwit : H2Q3SWiAt E.U E.Ac σ.mem r E.wi)
    (hout : ∀ z, (z < E.s ∨ E.s + h2Q3SWsCells E.U.n ≤ z) → σ.mem z = E.μ0 z) :
    IEnds lim P d h2q4Setup σ r (12*E.U.n+100) fun σ' r' => H2q4SEnv E σ' r' := by
  have hS := hF.ulim.1
  have h100 := hS.const_le
  have hsw := hS.space_le
  have hword := hF.ulim.2.2
  have hn := h2q4_n_word E.U.n E.U.L
  have hL := h2q4_L_word E.U.n E.U.L
  have hpw := h2q4_pow_word E.U.n E.U.L
  have h5 : 5^E.U.n ≤ 5^(E.U.n+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hwi := hF.wi
  have hsp := hF.sp
  have htop := hF.top
  obtain ⟨cn, cnr, cnt⟩ := h2q4_ctx_n hctx
  obtain ⟨cL, cLr, cLt⟩ := h2q4_ctx_L hctx
  unfold h2q4Setup
  refine IEnds.setAtThen' (E.U.n : ℤ) ?_ ?_ ?_ (by simp [Expr.cost]) ?_
  · simp only [Expr.Safe, Expr.val, h0, Limits.Addr]
    refine ⟨trivial, by omega, by omega⟩
  · simp [Expr.val, h0, cn]
  · simp only [OracleNativeExpressionReads, Expr.val, h0]
    exact ⟨trivial, by simpa using cnr⟩
  refine IEnds.setAtThen' ((E.U.L + 3 : ℕ) : ℤ) ?_ ?_ ?_ (by simp [Expr.cost]) ?_
  · have e : ((E.u : ℤ) + ((2:ℕ):ℤ)).toNat = E.u+2 := by omega
    have hm : σ.mem ((E.u : ℤ) + ((2:ℕ):ℤ)).toNat = E.U.L := by rw [e]; exact cL
    simp only [Expr.Safe, Expr.val, Op.eval, h0, Function.update_of_ne (show 0 ≠ 4 by omega),
      Limits.Addr]
    refine ⟨⟨⟨trivial, by omega, by rw [abs_le]; constructor <;> omega⟩, by omega, by omega⟩,
      by omega, ?_⟩
    simp only [Nat.cast_ofNat] at hm ⊢
    rw [hm, abs_le]; constructor <;> omega
  · have e : ((E.u : ℤ) + ((2:ℕ):ℤ)).toNat = E.u+2 := by omega
    have hm : σ.mem ((E.u : ℤ) + ((2:ℕ):ℤ)).toNat = E.U.L := by rw [e]; exact cL
    simp only [Expr.val, Op.eval, h0, Function.update_of_ne (show 0 ≠ 4 by omega)]
    simp only [Nat.cast_ofNat] at hm ⊢
    rw [hm]; push_cast; ring
  · simp only [OracleNativeExpressionReads, Expr.val, Op.eval, h0,
      Function.update_of_ne (show 0 ≠ 4 by omega)]
    refine ⟨⟨⟨trivial, trivial⟩, ?_⟩, trivial⟩
    simpa using cLr
  refine IEnds.setAtThen' 1 (by simp [Expr.Safe]; omega) (by simp [Expr.val])
    (reads_reg rfl) (by simp [Expr.cost]) ?_
  refine IEnds.seq (12*E.U.n+6) (h2q4Pow_iends (σ := ⟨Function.update (Function.update
    (Function.update σ.loc 4 E.U.n) 5 ((E.U.L+3 : ℕ) : ℤ)) 7 1, σ.mem⟩) (r := r) (n := E.U.n) hS
    (le_trans (by exact_mod_cast h5) (le_trans hpw hword)) (le_trans (by exact_mod_cast hn) hword)
    (by simp) (by simp)) ?_ (by simp [Expr.cost])
  rintro σ1 r1 ⟨b7, bF, bm, rfl⟩
  refine IEnds.set (by simp [Expr.Safe]) (reads_reg rfl) (by simp [Expr.cost]) ?_
  have hm' : σ1.mem = σ.mem := bm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [bF 0 (by omega) (by omega), h0]
  · simp [bF 1 (by omega) (by omega), h1]
  · simp [bF 2 (by omega) (by omega), h2]
  · simp [bF 3 (by omega) (by omega), h3]
  · simp [bF 4 (by omega) (by omega)]
  · simp [bF 5 (by omega) (by omega)]
  · simp [Expr.val, b7]
  · simpa [hm'] using hctx
  · simpa [hm'] using hwit
  · intro z hz; simpa [hm'] using hout z hz

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersSelK4G3` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S4 `utest`: the spec hypotheses give the machine hypotheses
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

/-- The hypotheses of the `utest` spec. -/
structure NskSpec (lim : Limits) (d : ℕ) (U : UnitSpec) (Ac : UnitAct U) (ρ : Fin (U.L+1) → ℕ)
    (S : Ac.Sample) (p : Ac.Pre) (q ω : Word U.n) (κ : UnitAct.RawKey U) (μ : ℕ → ℤ) (r : Set ℤ)
    (u qa sl kp top ws : ℕ) : Prop where
  ulim : H2Q3SUnitLim U lim d 2
  ctx : H2Q3SCtxAt U Ac ρ μ r u top
  bnd : H2Q3SBnd U Ac ρ
  qd : H2Q3NQAt U q μ r qa top
  smpSeg : Seg μ sl ((S p).map h2Q3SC)
  smpIn : H2Q3SIn r 0 top sl (S p).length
  kSeg : Seg μ kp (h2Q3RawKeyWords U κ)
  kIn : H2Q3SIn r 0 top kp 2
  hp : Ac.prefixIdx q = some p
  hf : Ac.KeyFits ρ p ω κ
  top_ws : top ≤ ws
  ws_sp : ws + h2Q3NUtestWs U.n ≤ lim.space

/-- The parameters of `main`. -/
def nskPOf {U : UnitSpec} {Ac : UnitAct U} (S : Ac.Sample) (p : Ac.Pre) (ω : Word U.n)
    (u qa sl kp ws : ℕ) : NskP :=
  ⟨u, qa, sl, (S p).length, h2Q3WordCode ω, kp, ws, U.n, U.h, U.L+1, Ac.j⟩

theorem nsk_pow_word (n L j : ℕ) (hj : j ≤ L) : (n+1)^j ≤ h2Q3SUnitWord n L := by
  unfold h2Q3SUnitWord
  have h1 : (n+1)^j ≤ (n+2)^(L+8) :=
    (Nat.pow_le_pow_left (by omega) j).trans (Nat.pow_le_pow_right (by omega) (by omega))
  exact h1.trans (Nat.le_mul_of_pos_right _ (by positivity))

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersSelK4G4` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S4 `utest`: the machine hypotheses from the spec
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

variable {lim : Limits} {d : ℕ} {U : UnitSpec} {Ac : UnitAct U} {ρ : Fin (U.L+1) → ℕ}
  {S : Ac.Sample} {p : Ac.Pre} {q ω : Word U.n} {κ : UnitAct.RawKey U} {μ : ℕ → ℤ} {r : Set ℤ}
  {u qa sl kp top ws : ℕ}

theorem nskMC_of_spec (hs : NskSpec lim d U Ac ρ S p q ω κ μ r u qa sl kp top ws) :
    NskMC lim lim.word.toNat (nskPOf S p ω u qa sl kp ws) μ r := by
  obtain ⟨catJ, c0, c1, c2, c3, -, clive, ctop, crw, -⟩ := h2q3sCtx_facts hs.ctx
  obtain ⟨hS, hdep, hword⟩ := hs.ulim
  have hw := hS.const_le
  have hsw := hS.space_le
  have hlf := h2q3s_limFacts hword
  have hpw := h2q4_pow_word U.n U.L
  have hLw := h2q4_L_word U.n U.L
  have hn5 : U.n+1 ≤ 5^(U.n+1) := (Nat.lt_pow_self (by norm_num)).le
  have hkw := nsk_pow_word U.n U.L Ac.j Ac.hj
  have hhj := Ac.hj
  have hW : (h2Q3SUnitWord U.n U.L : ℤ) ≤ lim.word := hword
  have hqIn := hs.qd.1
  have hqL := hs.qd.2.1
  have hsmp := hs.smpSeg
  have hkseg := hs.kSeg
  have hctxW : h2Q3SCtxW U.L = 11+3*(U.L+1) := rfl
  have wsp := hs.ws_sp
  have tw := hs.top_ws
  unfold h2Q3NUtestWs at wsp
  have sn : ∀ i, ((u+i : ℕ) : ℤ) ∈ r → True := fun _ _ => trivial
  have rhoE : ∀ dd (hd : dd < U.L+1), μ (u+11+dd) = ρ ⟨dd, hd⟩ := fun dd hd => by
    have := (crw dd hd).1; rwa [show u+dd+11 = u+11+dd by ring] at this
  have wE : ∀ dd (hd : dd < U.L+1), μ (u+11+(U.L+1)+dd) = Ac.w ⟨dd, hd⟩ := fun dd hd => by
    have := (crw dd hd).2; rwa [show u+(U.L+12)+dd = u+11+(U.L+1)+dd by ring] at this
  have qIn : ∀ i < 2*U.n, ((qa+i : ℕ) : ℤ) ∈ r := fun i hi => by
    have := hqIn.2.2 (i : ℤ) (Int.natCast_nonneg i) (by exact_mod_cast hi)
    simpa using this
  have sIn : ∀ i < (S p).length, ((sl+i : ℕ) : ℤ) ∈ r := fun i hi => by
    have := hs.smpIn.2.2 (i : ℤ) (Int.natCast_nonneg i) (by exact_mod_cast hi)
    simpa using this
  have kIn : ∀ i < 2, ((kp+i : ℕ) : ℤ) ∈ r := fun i hi => by
    have := hs.kIn.2.2 (i : ℤ) (Int.natCast_nonneg i) (by exact_mod_cast hi)
    simpa using this
  have sget : ∀ i (hi : i < (S p).length), μ (sl+i) = h2Q3SC ((S p)[i]) := fun i hi => by
    rw [hsmp.get (by simpa using hi)]; simp
  have kget0 : μ kp = h2Q3SC κ.1 := by
    have := hkseg.get (i := 0) (by simp [h2Q3RawKeyWords]); simpa [h2Q3RawKeyWords, h2Q3SC] using this
  have kget1 : μ (kp+1) = ((∑ d : Fin (U.L+1), (κ.2 d).val*(U.n+1)^d.val : ℕ) : ℤ) := by
    have := hkseg.get (i := 1) (by simp [h2Q3RawKeyWords]); simpa [h2Q3RawKeyWords] using this
  dsimp only [nskPOf]
  refine ⟨hS, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  all_goals try dsimp only
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp [c0]
  · simp [c1]
  · rw [c2]; push_cast; ring
  · rw [c2]; positivity
  · simp [c3]
  · intro i hi; exact clive i (by omega)
  · refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · rw [rhoE i (by omega)]; positivity
    · have := clive (11+i) (by omega)
      simpa [add_assoc] using this
  · refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · rw [wE i (by omega)]; positivity
    · have := clive (11+(U.L+1)+i) (by omega)
      simpa [add_assoc] using this
  · intro dd hdd
    have := rhoE dd (by omega)
    simp only [nskRho]
    rw [this, Int.toNat_natCast]
    exact (hs.bnd ⟨dd, by omega⟩).1
  · refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · rw [hqL ⟨i, hi⟩]; positivity
    · exact qIn i (by omega)
  · intro i hi
    have := qIn (U.n+i) (by omega)
    simpa [add_assoc] using this
  · refine ⟨fun i hi => ?_, fun i hi => sIn i hi⟩
    · rw [sget i hi]; positivity
  · intro t ht
    rw [sget t ht, h2Q3SC, Int.toNat_natCast]
    exact h2q3m3_code_lt _
  · refine ⟨fun i hi => ?_, fun i hi => kIn i hi⟩
    · interval_cases i
      · simp only [add_zero]; rw [kget0]; positivity
      · rw [kget1]; positivity
  · rw [kget0, h2Q3SC, Int.toNat_natCast]
    exact h2q3m3_code_lt _
  · omega
  · omega
  · have := hs.qd.1.2.1; omega
  · have := hs.smpIn.2.1; omega
  · have := hs.kIn.2.1; omega
  · omega
  · omega

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersSelK4G5` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S4 `utest`: the arrays of `main` read as the unit data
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

variable {lim : Limits} {d : ℕ} {U : UnitSpec} {Ac : UnitAct U} {ρ : Fin (U.L+1) → ℕ}
  {S : Ac.Sample} {p : Ac.Pre} {q ω : Word U.n} {κ : UnitAct.RawKey U} {μ : ℕ → ℤ} {r : Set ℤ}
  {u qa sl kp top ws : ℕ}

theorem nsk_kcode (hs : NskSpec lim d U Ac ρ S p q ω κ μ r u qa sl kp top ws) :
    (μ kp).toNat = h2Q3WordCode κ.1 := by
  have h := hs.kSeg.get (i := 0) (by simp [h2Q3RawKeyWords])
  have : μ kp = h2Q3SC κ.1 := by simpa [h2Q3RawKeyWords, h2Q3SC] using h
  rw [this, h2Q3SC, Int.toNat_natCast]

theorem nsk_k2code (hs : NskSpec lim d U Ac ρ S p q ω κ μ r u qa sl kp top ws) :
    (μ (kp+1)).toNat = ∑ d : Fin (U.L+1), (κ.2 d).val*(U.n+1)^d.val := by
  have h := hs.kSeg.get (i := 1) (by simp [h2Q3RawKeyWords])
  have : μ (kp+1) = ((∑ d : Fin (U.L+1), (κ.2 d).val*(U.n+1)^d.val : ℕ) : ℤ) := by
    simpa [h2Q3RawKeyWords] using h
  rw [this, Int.toNat_natCast]

theorem nsk_qA (hs : NskSpec lim d U Ac ρ S p q ω κ μ r u qa sl kp top ws) (i : Fin U.n) :
    nskAt ((nskPOf S p ω u qa sl kp ws).mem3 μ) qa i = h2QLetter (q i) := by
  have h2 := hs.qd.1.2.1
  have h3 := hs.top_ws
  have := (nskPOf S p ω u qa sl kp ws).mem3_lo μ (qa+i) (by dsimp only [nskPOf]; omega)
  unfold nskAt
  rw [this, hs.qd.2.1 i]; simp

theorem nsk_kA (hs : NskSpec lim d U Ac ρ S p q ω κ μ r u qa sl kp top ws) (i : Fin U.n) :
    nskAt ((nskPOf S p ω u qa sl kp ws).mem3 μ) (nskPOf S p ω u qa sl kp ws).kl i =
      h2QLetter (κ.1 i) := by
  have := (nskPOf S p ω u qa sl kp ws).mem3_kl μ i i.2
  unfold nskAt
  rw [this, Int.toNat_natCast]
  have h2 := nskCode_digit κ.1 i
  rw [← h2, ← nsk_kcode hs]
  rfl

theorem nsk_scA (hs : NskSpec lim d U Ac ρ S p q ω κ μ r u qa sl kp top ws) (i : Fin U.n)
    (dd : Fin (U.L+1)) :
    i ∈ U.shell q dd ↔
      nskAt ((nskPOf S p ω u qa sl kp ws).mem3 μ) (nskPOf S p ω u qa sl kp ws).sc i = dd.val := by
  have h2 := hs.qd.1.2.1
  have h3 := hs.top_ws
  have hm := (nskPOf S p ω u qa sl kp ws).mem3_sc μ i i.2 (by dsimp only [nskPOf]; omega)
  have hq := hs.qd.2.2 i dd
  unfold nskAt
  rw [hm, Int.toNat_natCast]
  dsimp only [nskPOf] at hm ⊢
  rw [hq]
  unfold nskClamp
  have hd := dd.2
  constructor
  · intro h; rw [h]; simp
  · intro h
    split_ifs at h with hz
    · omega
    · omega

theorem nsk_scErased (hs : NskSpec lim d U Ac ρ S p q ω κ μ r u qa sl kp top ws) (i : Fin U.n) :
    i ∈ Ac.erased p ↔
      nskAt ((nskPOf S p ω u qa sl kp ws).mem3 μ) (nskPOf S p ω u qa sl kp ws).sc i < Ac.j := by
  rw [nsk_erased_iff Ac hs.hp i]
  constructor
  · rintro ⟨dd, hdd, hi⟩
    rw [(nsk_scA hs i dd).mp hi]; exact hdd
  · intro h
    have hj := Ac.hj
    refine ⟨⟨nskAt ((nskPOf S p ω u qa sl kp ws).mem3 μ) (nskPOf S p ω u qa sl kp ws).sc i, by omega⟩,
      h, ?_⟩
    exact (nsk_scA hs i _).mpr rfl

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersSelK4G6` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S4 `utest`: the counting flags as set cardinalities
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

theorem nskLetter_pos (a : Ltr) : 0 < h2QLetter a ↔ a ≠ none := by
  rcases a with _ | ⟨x, y⟩
  · simp [h2QLetter]
  · cases x <;> cases y <;> simp [h2QLetter]

section

variable {U : UnitSpec}

open Classical in
/-- The count of a shell: sites of shell `dd` where `x` is resolved (and `y` is not, if `mode ≠ 0`). -/
theorem nsk_cnt_shell (M : ℕ → ℤ) (sc x y mode : ℕ) (q : Word U.n) (wx wy : Word U.n)
    (hsc : ∀ (i : Fin U.n) (dd : Fin (U.L+1)), i ∈ U.shell q dd ↔ nskAt M sc i = dd.val)
    (hx : ∀ i : Fin U.n, nskAt M x i = h2QLetter (wx i))
    (hy : ∀ i : Fin U.n, nskAt M y i = h2QLetter (wy i)) (dd : Fin (U.L+1)) :
    nskCnt (nskCntFlag M sc x y mode dd.val) U.n =
      ((U.shell q dd).filter fun i => wx i ≠ none ∧ (mode ≠ 0 → wy i = none)).card := by
  rw [nskCnt_eq_card (fun i : Fin U.n => i ∈ U.shell q dd ∧ wx i ≠ none ∧ (mode ≠ 0 → wy i = none))]
  · congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]
  · intro i
    unfold nskCntFlag
    have e1 := hsc i dd
    have e2 := hx i
    have e3 := hy i
    simp only [e1.symm, e2, e3, ne_eq, nskLetter_zero]
    by_cases h1 : i ∈ U.shell q dd <;> by_cases h2 : wx i = none <;> by_cases h3 : mode = 0 <;>
      by_cases h4 : wy i = none <;> simp_all

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersSelK4G7` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S4 `utest`: the preamble checks decide `KeyInc`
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

variable {lim : Limits} {d : ℕ} {U : UnitSpec} {Ac : UnitAct U} {ρ : Fin (U.L+1) → ℕ}
  {S : Ac.Sample} {p : Ac.Pre} {q ω : Word U.n} {κ : UnitAct.RawKey U} {μ : ℕ → ℤ} {r : Set ℤ}
  {u qa sl kp top ws : ℕ}

open Classical in
theorem nsk_cz_eq (hs : NskSpec lim d U Ac ρ S p q ω κ μ r u qa sl kp top ws) :
    (nskPOf S p ω u qa sl kp ws).cz μ = (privSet q).card := by
  change nskCnt (nskCzFlag ((nskPOf S p ω u qa sl kp ws).mem3 μ) qa) U.n = _
  rw [nskCnt_eq_card (fun i : Fin U.n => q i = none)]
  · congr 1; ext i; simp [privSet]
  · intro i
    unfold nskCzFlag
    rw [nsk_qA hs i]
    simp only [nskLetter_zero]
    by_cases h : q i = none <;> simp [h]

theorem nsk_bad_iff (hs : NskSpec lim d U Ac ρ S p q ω κ μ r u qa sl kp top ws) :
    (nskPOf S p ω u qa sl kp ws).bad1 μ = 0 ↔
      ((∀ i ∉ Ac.erased p, ∀ l, q i = some l → κ.1 i = some l) ∧
        (∀ i ∈ Ac.erased p, κ.1 i = none)) := by
  classical
  change nskCnt (nskBadFlag ((nskPOf S p ω u qa sl kp ws).mem3 μ) (nskPOf S p ω u qa sl kp ws).sc qa
    (nskPOf S p ω u qa sl kp ws).kl Ac.j) U.n = 0 ↔ _
  rw [nskCnt_eq_zero (fun i : Fin U.n => nskBadP Ac.j
      (nskAt ((nskPOf S p ω u qa sl kp ws).mem3 μ) (nskPOf S p ω u qa sl kp ws).sc i)
      (nskAt ((nskPOf S p ω u qa sl kp ws).mem3 μ) qa i)
      (nskAt ((nskPOf S p ω u qa sl kp ws).mem3 μ) (nskPOf S p ω u qa sl kp ws).kl i))]
  · obtain ⟨fp, hfp⟩ := Ac.prefix_fullPath hs.hp
    have hsub := Ac.erased_sub_priv hs.hp hfp
    have hE := nsk_scErased hs
    have hq := nsk_qA hs
    have hk := nsk_kA hs
    have key : ∀ i : Fin U.n, nskBadP Ac.j
        (nskAt ((nskPOf S p ω u qa sl kp ws).mem3 μ) (nskPOf S p ω u qa sl kp ws).sc i)
        (nskAt ((nskPOf S p ω u qa sl kp ws).mem3 μ) qa i)
        (nskAt ((nskPOf S p ω u qa sl kp ws).mem3 μ) (nskPOf S p ω u qa sl kp ws).kl i) ↔
        ((i ∈ Ac.erased p ∧ κ.1 i ≠ none) ∨ (q i ≠ none ∧ κ.1 i ≠ q i)) := by
      intro i
      unfold nskBadP
      rw [hq i, hk i, ← hE i, nskLetter_pos, nskLetter_pos]
      refine or_congr Iff.rfl (and_congr Iff.rfl ?_)
      constructor
      · intro h h'; exact h (by rw [h'])
      · intro h h'; exact h (nskLetter_inj h')
    simp only [key]
    constructor
    · intro h
      refine ⟨fun i hi l hl => ?_, fun i hi => ?_⟩
      · have := h i
        push Not at this
        exact (this.2 (by simp [hl])).trans hl
      · have := h i
        push Not at this
        exact this.1 hi
    · rintro ⟨h1, h2⟩ i
      push Not
      refine ⟨fun hi => h2 i hi, fun hq' => ?_⟩
      obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp hq'
      have hni : i ∉ Ac.erased p := fun he => by
        have := hsub he
        simp [privSet] at this
        rw [this] at hl; simp at hl
      rw [hl]; exact (h1 i hni l hl).symm ▸ rfl
  · intro i
    unfold nskBadFlag
    by_cases h : nskBadP Ac.j
        (nskAt ((nskPOf S p ω u qa sl kp ws).mem3 μ) (nskPOf S p ω u qa sl kp ws).sc i)
        (nskAt ((nskPOf S p ω u qa sl kp ws).mem3 μ) qa i)
        (nskAt ((nskPOf S p ω u qa sl kp ws).mem3 μ) (nskPOf S p ω u qa sl kp ws).kl i) <;> simp [h]

theorem nsk_rhoA (hs : NskSpec lim d U Ac ρ S p q ω κ μ r u qa sl kp top ws) (dd : Fin (U.L+1)) :
    nskAt ((nskPOf S p ω u qa sl kp ws).mem3 μ) (u+11) dd = ρ dd := by
  obtain ⟨catJ, -, -, -, -, -, -, ctop, crw, -⟩ := h2q3sCtx_facts hs.ctx
  have h3 := hs.top_ws
  have hctxW : h2Q3SCtxW U.L = 11+3*(U.L+1) := rfl
  have := (nskPOf S p ω u qa sl kp ws).mem3_lo μ (u+11+dd) (by
    have := dd.2; dsimp only [nskPOf]; omega)
  unfold nskAt
  rw [show u+11+dd = u+dd+11 by ring] at this ⊢
  rw [this, (crw dd dd.2).1]
  simp

theorem nsk_chk_iff (hs : NskSpec lim d U Ac ρ S p q ω κ μ r u qa sl kp top ws) :
    (nskPOf S p ω u qa sl kp ws).chk1 μ = 0 ↔
      ∀ dd : Fin (U.L+1), Ac.j ≤ dd.val → resolvedIn (U.shell q dd) κ.1 = ρ dd := by
  classical
  change nskAcc (nskChkG ((nskPOf S p ω u qa sl kp ws).mem3 μ) (nskPOf S p ω u qa sl kp ws).sc
    (nskPOf S p ω u qa sl kp ws).kl (nskPOf S p ω u qa sl kp ws).kl 0 (u+11) Ac.j U.n) (U.L+1) = 0 ↔ _
  rw [nskAcc_eq_zero (fun dd => if Ac.j ≤ dd ∧ nskShellCnt ((nskPOf S p ω u qa sl kp ws).mem3 μ)
      (nskPOf S p ω u qa sl kp ws).sc (nskPOf S p ω u qa sl kp ws).kl (nskPOf S p ω u qa sl kp ws).kl 0
      U.n dd ≠ nskAt ((nskPOf S p ω u qa sl kp ws).mem3 μ) (u+11) dd then 1 else 0)
    (nskChkG ((nskPOf S p ω u qa sl kp ws).mem3 μ) (nskPOf S p ω u qa sl kp ws).sc
      (nskPOf S p ω u qa sl kp ws).kl (nskPOf S p ω u qa sl kp ws).kl 0 (u+11) Ac.j U.n)
    (fun dd acc => rfl)]
  have hc : ∀ dd : Fin (U.L+1), nskShellCnt ((nskPOf S p ω u qa sl kp ws).mem3 μ)
      (nskPOf S p ω u qa sl kp ws).sc (nskPOf S p ω u qa sl kp ws).kl (nskPOf S p ω u qa sl kp ws).kl 0
      U.n dd.val = resolvedIn (U.shell q dd) κ.1 := fun dd => by
    unfold nskShellCnt
    rw [nsk_cnt_shell (U := U) ((nskPOf S p ω u qa sl kp ws).mem3 μ)
      (nskPOf S p ω u qa sl kp ws).sc (nskPOf S p ω u qa sl kp ws).kl (nskPOf S p ω u qa sl kp ws).kl 0
      q κ.1 κ.1 (nsk_scA hs) (nsk_kA hs) (nsk_kA hs) dd]
    unfold resolvedIn
    congr 1; ext i; simp
  constructor
  · intro h dd hj
    have h1 := h dd.val dd.2
    rw [hc dd, nsk_rhoA hs dd] at h1
    by_contra hne
    simp [hj, hne] at h1
  · intro h dd hdd
    by_cases hj : Ac.j ≤ dd
    · have := h ⟨dd, hdd⟩ hj
      have h1 := hc ⟨dd, hdd⟩
      have h2 := nsk_rhoA hs ⟨dd, hdd⟩
      simp only [h1, h2, this] at *
      simp
    · simp [hj]

theorem nsk_ofDigits_range (b : ℕ) (f : ℕ → ℕ) : ∀ t,
    Nat.ofDigits b ((List.range t).map f) = ∑ e ∈ Finset.range t, f e * b^e
  | 0 => by simp
  | t+1 => by
    rw [List.range_succ, List.map_append, Nat.ofDigits_append, nsk_ofDigits_range b f t,
      Finset.sum_range_succ]
    simp [Nat.ofDigits, mul_comm]

theorem nsk_k2_eq (hs : NskSpec lim d U Ac ρ S p q ω κ μ r u qa sl kp top ws) :
    (nskPOf S p ω u qa sl kp ws).k2v μ = (μ (kp+1)).toNat := by
  change nskK2Val ((nskPOf S p ω u qa sl kp ws).mem3 μ) u Ac.j U.n = _
  rw [nsk_k2code hs, nskK2_val, nsk_ofDigits_range]
  have hj := Ac.hj
  have hf := hs.hf
  have hρ : ∀ e (h : e < U.L+1), nskRho ((nskPOf S p ω u qa sl kp ws).mem3 μ) u e = ρ ⟨e, h⟩ :=
    fun e h => nsk_rhoA hs ⟨e, h⟩
  symm
  calc ∑ dd : Fin (U.L+1), (κ.2 dd).val*(U.n+1)^dd.val
      = ∑ dd : Fin (U.L+1), (fun e => if e < Ac.j then
          nskRho ((nskPOf S p ω u qa sl kp ws).mem3 μ) u e * (U.n+1)^e else 0) dd.val := by
        refine Finset.sum_congr rfl fun dd _ => ?_
        by_cases hd : dd.val < Ac.j
        · simp only [hd, if_true]
          rw [hρ dd.val dd.2, hf.2.2.2.1 dd hd]
        · simp only [hd, if_false]
          rw [hf.2.2.2.2 dd (by omega)]; simp
    _ = ∑ e ∈ Finset.range (U.L+1), (if e < Ac.j then
          nskRho ((nskPOf S p ω u qa sl kp ws).mem3 μ) u e * (U.n+1)^e else 0) :=
        Fin.sum_univ_eq_sum_range (fun e => if e < Ac.j then
          nskRho ((nskPOf S p ω u qa sl kp ws).mem3 μ) u e * (U.n+1)^e else 0) (U.L+1)
    _ = ∑ e ∈ Finset.range Ac.j, nskRho ((nskPOf S p ω u qa sl kp ws).mem3 μ) u e * (U.n+1)^e := by
        rw [← Finset.sum_filter]
        congr 1
        ext e; simp; omega

theorem nsk_keyinc (hs : NskSpec lim d U Ac ρ S p q ω κ μ r u qa sl kp top ws) :
    ((nskPOf S p ω u qa sl kp ws).bad1 μ = 0 ∧ (nskPOf S p ω u qa sl kp ws).cz μ = U.h ∧
      (nskPOf S p ω u qa sl kp ws).k2v μ = (μ (kp+1)).toNat ∧
      (nskPOf S p ω u qa sl kp ws).chk1 μ = 0) ↔ Ac.KeyInc ρ p q κ := by
  obtain ⟨fp, hfp⟩ := Ac.prefix_fullPath hs.hp
  rw [nsk_bad_iff hs, nsk_cz_eq hs, nsk_chk_iff hs]
  unfold UnitAct.KeyInc
  constructor
  · rintro ⟨⟨h3, h4⟩, h1, -, h6⟩
    exact ⟨h1, by rw [hfp]; rfl, h3, h4, fun dd hd => hs.hf.2.2.2.1 dd hd, h6⟩
  · rintro ⟨h1, -, h3, h4, -, h6⟩
    exact ⟨⟨h3, h4⟩, h1, nsk_k2_eq hs, h6⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersSelK4G8` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S4 `utest`: the sample test is `Eligible`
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

variable {lim : Limits} {d : ℕ} {U : UnitSpec} {Ac : UnitAct U} {ρ : Fin (U.L+1) → ℕ}
  {S : Ac.Sample} {p : Ac.Pre} {q ω : Word U.n} {κ : UnitAct.RawKey U} {μ : ℕ → ℤ} {r : Set ℤ}
  {u qa sl kp top ws : ℕ}

theorem nsk_scM (hs : NskSpec lim d U Ac ρ S p q ω κ μ r u qa sl kp top ws) (c : ℕ) (i : Fin U.n) :
    nskAt (nskDecMem ((nskPOf S p ω u qa sl kp ws).mem3 μ) c (nskPOf S p ω u qa sl kp ws).od U.n U.n)
      (nskPOf S p ω u qa sl kp ws).sc i =
      nskAt ((nskPOf S p ω u qa sl kp ws).mem3 μ) (nskPOf S p ω u qa sl kp ws).sc i := by
  unfold nskAt
  rw [nskDecMem_out _ _ _ _ _ (Or.inl (by have := i.2; dsimp only [nskPOf, NskP.sc, NskP.od]; omega))]

theorem nsk_klM (hs : NskSpec lim d U Ac ρ S p q ω κ μ r u qa sl kp top ws) (c : ℕ) (i : Fin U.n) :
    nskAt (nskDecMem ((nskPOf S p ω u qa sl kp ws).mem3 μ) c (nskPOf S p ω u qa sl kp ws).od U.n U.n)
      (nskPOf S p ω u qa sl kp ws).kl i = h2QLetter (κ.1 i) := by
  rw [← nsk_kA hs i]
  unfold nskAt
  rw [nskDecMem_out _ _ _ _ _ (Or.inl (by have := i.2; dsimp only [nskPOf, NskP.kl, NskP.od]; omega))]

theorem nsk_odM (hs : NskSpec lim d U Ac ρ S p q ω κ μ r u qa sl kp top ws) (w : Word U.n)
    (i : Fin U.n) :
    nskAt (nskDecMem ((nskPOf S p ω u qa sl kp ws).mem3 μ) (h2Q3WordCode w)
      (nskPOf S p ω u qa sl kp ws).od U.n U.n) (nskPOf S p ω u qa sl kp ws).od i = h2QLetter (w i) := by
  unfold nskAt
  rw [nskDecMem_in _ _ _ _ _ i.2, Int.toNat_natCast]
  exact nskCode_digit w i

theorem nsk_wM (hs : NskSpec lim d U Ac ρ S p q ω κ μ r u qa sl kp top ws) (c : ℕ)
    (dd : Fin (U.L+1)) :
    nskAt (nskDecMem ((nskPOf S p ω u qa sl kp ws).mem3 μ) c (nskPOf S p ω u qa sl kp ws).od U.n U.n)
      (u+11+(U.L+1)) dd = Ac.w dd := by
  obtain ⟨catJ, -, -, -, -, -, -, ctop, crw, -⟩ := h2q3sCtx_facts hs.ctx
  have h3 := hs.top_ws
  have hctxW : h2Q3SCtxW U.L = 11+3*(U.L+1) := rfl
  have hlt : u+11+(U.L+1)+dd.val < (nskPOf S p ω u qa sl kp ws).od := by
    have := dd.2; dsimp only [nskPOf, NskP.od]; omega
  have hm := (nskPOf S p ω u qa sl kp ws).mem3_lo μ (u+11+(U.L+1)+dd) (by
    have := dd.2; dsimp only [nskPOf]; omega)
  unfold nskAt
  rw [nskDecMem_out _ _ _ _ _ (Or.inl hlt), hm]
  rw [show u+11+(U.L+1)+dd = u+(U.L+12)+dd by ring, (crw dd dd.2).2]
  simp

theorem nsk_el_iff (hs : NskSpec lim d U Ac ρ S p q ω κ μ r u qa sl kp top ws) (w : Word U.n) :
    (nskPOf S p ω u qa sl kp ws).el μ (h2Q3WordCode w) ↔ Ac.Eligible p q κ.1 w := by
  classical
  obtain ⟨fp, hfp⟩ := Ac.prefix_fullPath hs.hp
  have hsub := Ac.erased_sub_priv hs.hp hfp
  unfold NskP.el UnitAct.Eligible
  have hbad : nskCnt (nskBadFlag (nskDecMem ((nskPOf S p ω u qa sl kp ws).mem3 μ) (h2Q3WordCode w)
      (nskPOf S p ω u qa sl kp ws).od U.n U.n) (nskPOf S p ω u qa sl kp ws).sc
      (nskPOf S p ω u qa sl kp ws).kl (nskPOf S p ω u qa sl kp ws).od Ac.j) U.n = 0 ↔
      ((∀ i ∈ Ac.erased p, w i = none) ∧ (∀ i l, κ.1 i = some l → w i = some l)) := by
    rw [nskCnt_eq_zero (fun i : Fin U.n => nskBadP Ac.j
      (nskAt (nskDecMem ((nskPOf S p ω u qa sl kp ws).mem3 μ) (h2Q3WordCode w)
        (nskPOf S p ω u qa sl kp ws).od U.n U.n) (nskPOf S p ω u qa sl kp ws).sc i)
      (nskAt (nskDecMem ((nskPOf S p ω u qa sl kp ws).mem3 μ) (h2Q3WordCode w)
        (nskPOf S p ω u qa sl kp ws).od U.n U.n) (nskPOf S p ω u qa sl kp ws).kl i)
      (nskAt (nskDecMem ((nskPOf S p ω u qa sl kp ws).mem3 μ) (h2Q3WordCode w)
        (nskPOf S p ω u qa sl kp ws).od U.n U.n) (nskPOf S p ω u qa sl kp ws).od i))]
    · have key : ∀ i : Fin U.n, nskBadP Ac.j
          (nskAt (nskDecMem ((nskPOf S p ω u qa sl kp ws).mem3 μ) (h2Q3WordCode w)
            (nskPOf S p ω u qa sl kp ws).od U.n U.n) (nskPOf S p ω u qa sl kp ws).sc i)
          (nskAt (nskDecMem ((nskPOf S p ω u qa sl kp ws).mem3 μ) (h2Q3WordCode w)
            (nskPOf S p ω u qa sl kp ws).od U.n U.n) (nskPOf S p ω u qa sl kp ws).kl i)
          (nskAt (nskDecMem ((nskPOf S p ω u qa sl kp ws).mem3 μ) (h2Q3WordCode w)
            (nskPOf S p ω u qa sl kp ws).od U.n U.n) (nskPOf S p ω u qa sl kp ws).od i) ↔
          ((i ∈ Ac.erased p ∧ w i ≠ none) ∨ (κ.1 i ≠ none ∧ w i ≠ κ.1 i)) := by
        intro i
        unfold nskBadP
        rw [nsk_scM hs _ i, nsk_klM hs _ i, nsk_odM hs w i, ← nsk_scErased hs i,
          nskLetter_pos, nskLetter_pos]
        refine or_congr Iff.rfl (and_congr Iff.rfl ?_)
        constructor
        · intro h h'; exact h (by rw [h'])
        · intro h h'; exact h (nskLetter_inj h')
      simp only [key]
      constructor
      · intro h
        refine ⟨fun i hi => ?_, fun i l hl => ?_⟩
        · have := h i
          push Not at this
          by_contra hne
          exact absurd (this.1 hi) hne
        · have := h i
          push Not at this
          have := this.2 (by simp [hl])
          rw [hl] at this; exact this
      · rintro ⟨h1, h2⟩ i
        push Not
        refine ⟨fun hi => h1 i hi, fun hk => ?_⟩
        obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp hk
        rw [hl]; exact h2 i l hl
    · intro i
      unfold nskBadFlag
      by_cases h : nskBadP Ac.j
          (nskAt (nskDecMem ((nskPOf S p ω u qa sl kp ws).mem3 μ) (h2Q3WordCode w)
            (nskPOf S p ω u qa sl kp ws).od U.n U.n) (nskPOf S p ω u qa sl kp ws).sc i)
          (nskAt (nskDecMem ((nskPOf S p ω u qa sl kp ws).mem3 μ) (h2Q3WordCode w)
            (nskPOf S p ω u qa sl kp ws).od U.n U.n) (nskPOf S p ω u qa sl kp ws).kl i)
          (nskAt (nskDecMem ((nskPOf S p ω u qa sl kp ws).mem3 μ) (h2Q3WordCode w)
            (nskPOf S p ω u qa sl kp ws).od U.n U.n) (nskPOf S p ω u qa sl kp ws).od i) <;> simp [h]
  have hchk : nskAcc (nskChkG (nskDecMem ((nskPOf S p ω u qa sl kp ws).mem3 μ) (h2Q3WordCode w)
      (nskPOf S p ω u qa sl kp ws).od U.n U.n) (nskPOf S p ω u qa sl kp ws).sc
      (nskPOf S p ω u qa sl kp ws).od (nskPOf S p ω u qa sl kp ws).kl 1 (u+11+(U.L+1)) Ac.j U.n)
      (U.L+1) = 0 ↔ ∀ dd : Fin (U.L+1), Ac.j ≤ dd.val →
        ((U.shell q dd).filter fun i => κ.1 i = none ∧ w i ≠ none).card = Ac.w dd := by
    set M := nskDecMem ((nskPOf S p ω u qa sl kp ws).mem3 μ) (h2Q3WordCode w)
      (nskPOf S p ω u qa sl kp ws).od U.n U.n
    rw [nskAcc_eq_zero (fun dd => if Ac.j ≤ dd ∧ nskShellCnt M (nskPOf S p ω u qa sl kp ws).sc
        (nskPOf S p ω u qa sl kp ws).od (nskPOf S p ω u qa sl kp ws).kl 1 U.n dd ≠
        nskAt M (u+11+(U.L+1)) dd then 1 else 0)
      (nskChkG M (nskPOf S p ω u qa sl kp ws).sc (nskPOf S p ω u qa sl kp ws).od
        (nskPOf S p ω u qa sl kp ws).kl 1 (u+11+(U.L+1)) Ac.j U.n) (fun dd acc => rfl)]
    have hsc : ∀ (i : Fin U.n) (dd : Fin (U.L+1)), i ∈ U.shell q dd ↔
        nskAt M (nskPOf S p ω u qa sl kp ws).sc i = dd.val := fun i dd => by
      rw [nsk_scM hs _ i]; exact nsk_scA hs i dd
    have hc : ∀ dd : Fin (U.L+1), nskShellCnt M (nskPOf S p ω u qa sl kp ws).sc
        (nskPOf S p ω u qa sl kp ws).od (nskPOf S p ω u qa sl kp ws).kl 1 U.n dd.val =
        ((U.shell q dd).filter fun i => κ.1 i = none ∧ w i ≠ none).card := fun dd => by
      unfold nskShellCnt
      rw [nsk_cnt_shell (U := U) M (nskPOf S p ω u qa sl kp ws).sc (nskPOf S p ω u qa sl kp ws).od
        (nskPOf S p ω u qa sl kp ws).kl 1 q w κ.1 hsc (fun i => nsk_odM hs w i)
        (fun i => nsk_klM hs _ i) dd]
      congr 1; ext i; simp [and_comm]
    constructor
    · intro h dd hj
      have h1 := h dd.val dd.2
      rw [hc dd, nsk_wM hs (h2Q3WordCode w) dd] at h1
      by_contra hne
      simp [hj, hne] at h1
    · intro h dd hdd
      by_cases hj : Ac.j ≤ dd
      · have := h ⟨dd, hdd⟩ hj
        have h1 := hc ⟨dd, hdd⟩
        have h2 := nsk_wM hs (h2Q3WordCode w) ⟨dd, hdd⟩
        simp only [h1, h2, this, hj, true_and, ne_eq, not_true_eq_false, if_false]
        have h2' : nskAt M (u+11+(U.L+1)) dd = Ac.w ⟨dd, hdd⟩ := h2
        simp [h2']
      · simp [hj]
  refine (and_congr hbad hchk).trans ?_
  rw [and_assoc]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersSelK4G9` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S4 `utest`: the sample loop finds the first eligible owner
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

variable {lim : Limits} {d : ℕ} {U : UnitSpec} {Ac : UnitAct U} {ρ : Fin (U.L+1) → ℕ}
  {S : Ac.Sample} {p : Ac.Pre} {q ω : Word U.n} {κ : UnitAct.RawKey U} {μ : ℕ → ℤ} {r : Set ℤ}
  {u qa sl kp top ws : ℕ}

theorem nsk_smpA (hs : NskSpec lim d U Ac ρ S p q ω κ μ r u qa sl kp top ws) (t : ℕ)
    (ht : t < (S p).length) :
    ((nskPOf S p ω u qa sl kp ws).mem3 μ ((nskPOf S p ω u qa sl kp ws).sl + t)).toNat =
      h2Q3WordCode (S p)[t] := by
  have h2 := hs.smpIn.2.1
  have h3 := hs.top_ws
  have := (nskPOf S p ω u qa sl kp ws).mem3_lo μ (sl+t) (by dsimp only [nskPOf]; omega)
  dsimp only [nskPOf] at this ⊢
  rw [this, hs.smpSeg.get (by simpa using ht)]
  simp [h2Q3SC]

open Classical in
theorem nsk_loop (hs : NskSpec lim d U Ac ρ S p q ω κ μ r u qa sl kp top ws) :
    ∀ t ≤ (S p).length, (nskPOf S p ω u qa sl kp ws).loop μ t =
      match ((S p).take t).find? (fun x => decide (Ac.Eligible p q κ.1 x)) with
      | none => (0, 0)
      | some x => (1, if h2Q3WordCode x = h2Q3WordCode ω then 1 else 0)
  | 0, _ => by simp [NskP.loop]
  | t+1, ht => by
    have ih := nsk_loop hs t (by omega)
    have hc := nsk_smpA hs t (by omega)
    have he := nsk_el_iff hs ((S p)[t])
    rw [List.take_succ, List.getElem?_eq_getElem (by omega)]
    simp only [Option.toList_some, List.find?_append, NskP.loop, ih, hc]
    cases hf : ((S p).take t).find? (fun x => decide (Ac.Eligible p q κ.1 x)) with
    | some x => simp [hf]
    | none =>
      simp only [hf, Option.none_or]
      by_cases hel : Ac.Eligible p q κ.1 (S p)[t]
      · simp [hel, he.mpr hel, List.find?_cons]
        rfl
      · simp [hel, mt he.mp hel]

theorem nsk_res_iff (hs : NskSpec lim d U Ac ρ S p q ω κ μ r u qa sl kp top ws) :
    (nskPOf S p ω u qa sl kp ws).res μ = 1 ↔ h2Q3NUnitSel Ac ρ S p ω q κ := by
  have hk := nsk_keyinc hs
  have hl := nsk_loop hs (S p).length le_rfl
  rw [List.take_length] at hl
  have hk3 : ((nskPOf S p ω u qa sl kp ws).mem3 μ ((nskPOf S p ω u qa sl kp ws).kp + 1)).toNat =
      (μ (kp+1)).toNat := by
    have h2 := hs.kIn.2.1
    have h3 := hs.top_ws
    have := (nskPOf S p ω u qa sl kp ws).mem3_lo μ (kp+1) (by dsimp only [nskPOf]; omega)
    dsimp only [nskPOf] at this ⊢
    rw [this]
  have key : ∀ (P : Prop) [Decidable P], ((if P then 1 else 0 : ℕ) = 1 ↔ P) := fun P _ => by
    split_ifs <;> simp_all
  unfold NskP.res
  rw [key, hk3]
  have hfo : Ac.firstOwner S p q κ.1 = some ω ↔
      ((nskPOf S p ω u qa sl kp ws).loop μ (S p).length).2 = 1 := by
    have heq : Ac.firstOwner S p q κ.1 = (S p).find? (fun x => decide (Ac.Eligible p q κ.1 x)) := by
      unfold UnitAct.firstOwner; congr; funext x; congr
    rw [hl, heq]
    cases hf : (S p).find? (fun x => decide (Ac.Eligible p q κ.1 x)) with
    | none => simp [hf]
    | some x =>
      simp only [hf, Option.some.injEq, Option.isSome_some, true_and]
      constructor
      · intro h; simp [h]
      · intro h
        have : h2Q3WordCode x = h2Q3WordCode ω := by
          by_contra hne; simp [hne] at h
        exact h2q3s2a_code_inj _ _ this
  unfold h2Q3NUnitSel
  rw [hfo, ← hk]
  constructor
  · rintro ⟨a, b, c, d, e⟩; exact ⟨⟨a, b, c, d⟩, e⟩
  · rintro ⟨⟨a, b, c, d⟩, e⟩; exact ⟨a, b, c, d, e⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersSelK4Z` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S4 `utest`: the relocatable part

`h2q3nsel_s4_utest_done`. The part is the main body at the entry followed by the nine leaves.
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

/-- The library: `main`, `pow`, `ldc`, `cp`, `dec`, `cnt`, `chk`, `bad`, `cz`, `k2`. -/
def h2q3nskLib (b : ℕ) : Program :=
  [h2q3nskMain b, h2q3m3Pow, h2q3nskLdc, h2q3nskCp (b+2), h2q3nskDec, h2q3nskCnt,
    h2q3nskChk (b+5), h2q3nskBad, h2q3nskCz, h2q3nskK2]

theorem h2q3nsk_lib_inst {P : Program} {b : ℕ} (h : Installed P b (h2q3nskLib b)) :
    P[b]? = some (h2q3nskMain b) ∧ NskLib P b := by
  have g : ∀ i (hi : i < 10), P[b+i]? = (h2q3nskLib b)[i]? := fun i hi => h i (by simpa [h2q3nskLib] using hi)
  refine ⟨by simpa [h2q3nskLib] using g 0 (by norm_num), ?_⟩
  exact ⟨by simpa [h2q3nskLib] using g 1 (by norm_num), by simpa [h2q3nskLib] using g 2 (by norm_num),
    by simpa [h2q3nskLib] using g 3 (by norm_num), by simpa [h2q3nskLib] using g 4 (by norm_num),
    by simpa [h2q3nskLib] using g 5 (by norm_num), by simpa [h2q3nskLib] using g 6 (by norm_num),
    by simpa [h2q3nskLib] using g 7 (by norm_num), by simpa [h2q3nskLib] using g 8 (by norm_num),
    by simpa [h2q3nskLib] using g 9 (by norm_num)⟩

theorem h2q3nsk_spec (A : H2Q3NSAddr) (P : Program) (hP : P[A.utest]? = some (h2q3nskMain A.utest))
    (hl : NskLib P A.utest) : H2Q3NUtestSpec 700 A P := by
  intro lim d U Ac ρ S p q ω κ μ r u qa sl kp top ws hlim hctx hbnd hq hseg hsin hkseg hkin hpre hfit
    htop hsp
  have hs : NskSpec lim d U Ac ρ S p q ω κ μ r u qa sl kp top ws :=
    ⟨hlim, hctx, hbnd, hq, hseg, hsin, hkseg, hkin, hpre, hfit, htop, hsp⟩
  have hd : d+1 < lim.depth := by have := hlim.2.1; omega
  have hI := nskMain_imeets (a := nskPOf S p ω u qa sl kp ws) hl hP (nskMC_of_spec hs) hd
  refine hI.mono ?_ ?_
  · dsimp only [nskPOf]; apply le_of_eq; ring
  · intro ret μ' r' ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_, h3⟩
    · rw [h1]; have := nsk_res_iff hs; constructor
      · intro h; exact this.mp (by exact_mod_cast h)
      · intro h; exact_mod_cast this.mpr h
    · rw [h1]
      unfold NskP.res
      split_ifs <;> simp
    · intro z hz
      apply h2
      dsimp only [nskPOf]
      unfold h2Q3NUtestWs at hz
      omega

def h2q3nskPart : H2Q3NSPart 1 (fun A _ => A.utest) (fun _ _ => True) (H2Q3NUtestSpec 700) where
  lib A := h2q3nskLib A.utest
  len := 10
  hlen _ := rfl
  ent := ![0]
  spec := by
    intro A P base hown hinst _
    have hA : A.utest = base := by simpa using hown 0
    subst hA
    obtain ⟨h1, h2⟩ := h2q3nsk_lib_inst hinst
    exact h2q3nsk_spec A P h1 h2

/-- (S4, M) -/
theorem h2q3nsel_s4_utest_done : type_of% @h2q3nsel_s4_utest :=
  ⟨700, ⟨h2q3nskPart⟩⟩

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2q3nsel_s4_utest_done

end

/-! ### merged from `FrontierH2_Q3_SamplesP2bShaped` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P2b: the `shaped` predicate
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

/-- The mask load of the erased set of the prefix in register `2`, into register `12`. -/
def h2q3sMaskLd : Stmt := .set 12 (M (v 11 +' v 2 *' (v 9 +' k 2)))

/-- `shaped(u, wi, p, ω)`. -/
def h2q3sShapedBody (c0 c2 sm : ℕ) : Stmt :=
  h2q3sPre ;; h2q3sMaskLd ;; .set 18 (k 1) ;;
  .call c0 [v 3, v 13, v 12, v 13, v 7] 14 ;;
  .call c2 [v 3, v 13, v 13, v 13, v 7] 15 ;;
  .call sm [v 0, v 10, v 18, v 18] 16 ;;
  .set 17 (v 15 +' v 16) ;;
  h2q3sAndEq [(14, 13), (17, 8)]

section

variable {U : UnitSpec} {A : UnitAct U}

theorem h2q3sShaped_iff (ρ : Fin (U.L+1) → ℕ) (hb : H2Q3SBnd U A ρ) (p : A.Pre) (ω : Word U.n) :
    (h2q3sS h2q3sG0 (h2Q3WordCode ω) 0 (h2Q3Mask (A.erased p)) 0 U.n = 0 ∧
      h2q3sS h2q3sG2 (h2Q3WordCode ω) 0 0 0 U.n +
        ∑ dd ∈ Finset.range (U.L+1), h2q3sSumT A.j 1 1 (h2q3sExt ρ) (h2q3sExt A.w) dd = U.h) ↔
    A.ShapedW ρ p ω := by
  rw [h2q3sK0, h2q3sK2, Finset.sum_range (fun dd => h2q3sSumT A.j 1 1 (h2q3sExt ρ) (h2q3sExt A.w) dd)]
  unfold UnitAct.ShapedW
  have hsum : ∑ dd : Fin (U.L+1), h2q3sSumT A.j 1 1 (h2q3sExt ρ) (h2q3sExt A.w) dd.val =
      ∑ d : Fin (U.L+1), if A.j ≤ d.val then ρ d + A.w d else 0 := by
    refine Finset.sum_congr rfl fun d _ => ?_
    simp [h2q3sSumT, h2q3sExt, d.2]
  rw [hsum]
  have hcard : (ordSet ω).card + (privSet ω).card = U.n := by
    unfold ordSet privSet
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin U.n)))
      (fun i => ω i ≠ none)
    simpa using this
  have hh := U.hh
  have e1 : (Finset.univ.filter fun i => ω i = none) = privSet ω := rfl
  rw [e1]
  generalize (∑ d : Fin (U.L+1), if A.j ≤ d.val then ρ d + A.w d else 0) = S
  have e2 : (A.erased p).filter (fun i => ω i ≠ none) = ∅ ↔ ∀ i ∈ A.erased p, ω i = none := by
    rw [Finset.filter_eq_empty_iff]; simp
  rw [← e2, ← Finset.card_eq_zero]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩

end

theorem h2q3s_arith (nc S n L : ℕ) (h1 : nc ≤ n) (h2 : S ≤ 2*n*(L+1)) :
    nc + S ≤ 4*n*(L+1)+3 ∧ nc ≤ 4*n*(L+1)+3 ∧ S ≤ 4*n*(L+1)+3 := by
  have : n ≤ n*(L+1) := Nat.le_mul_of_pos_right _ (by omega)
  have e : 2*n*(L+1) = 2*(n*(L+1)) := by ring
  have e4 : 4*n*(L+1) = 4*(n*(L+1)) := by ring
  rw [e] at h2; rw [e4]; omega

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3sMaskLd_iends {σ : State} {r : Set ℤ} {catJ p L m : ℕ} (hS : Std lim)
    (l11 : σ.loc 11 = catJ) (l2 : σ.loc 2 = p) (l9 : σ.loc 9 = L)
    (hz : σ.mem (catJ + p*(L+2)) = m) (hr : ((catJ + p*(L+2) : ℕ) : ℤ) ∈ r)
    (hlt : catJ + p*(L+2) < lim.space) (hLw : (L : ℤ) + 2 ≤ lim.word) :
    IEnds lim P d h2q3sMaskLd σ r 20 fun σ' r' =>
      σ'.loc 12 = m ∧ (∀ y, y ≠ 12 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r := by
  have h100 := hS.const_le
  have hsp := hS.space_le
  have hq : (p : ℤ) * ((L : ℤ) + 2) = ((p*(L+2) : ℕ) : ℤ) := by push_cast; ring
  have hpp : p ≤ p*(L+2) := Nat.le_mul_of_pos_right _ (by omega)
  unfold h2q3sMaskLd
  refine IEnds.setLdLP2b (catJ + p*(L+2)) rfl ?_ ?_ hlt hr (by simp [Expr.cost]) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, l11, l2, l9, hq]
    refine ⟨trivial, ⟨trivial, ⟨trivial, ?_, ?_⟩, ?_⟩, ?_⟩ <;> (try rw [abs_le]) <;>
      push_cast <;> omega
  · simp only [Expr.val, Op.eval, l11, l2, l9, hq]; push_cast; ring
  · intro σ' a k m'
    exact ⟨by rw [a, hz], k, m', rfl⟩

end

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3sShaped_imeets {U : UnitSpec} {A : UnitAct U} {ρ : Fin (U.L+1) → ℕ} {μ : ℕ → ℤ}
    {r : Set ℤ} {u top wi rAddr c0 c2 sm : ℕ}
    (hU : H2Q3SUnitLim U lim d 2) (hC : H2Q3SCtxAt U A ρ μ r u top)
    (htop : top ≤ wi) (hwi : wi + 5^U.n*(U.L+3) ≤ lim.space) (hb : H2Q3SBnd U A ρ)
    (hR : P[rAddr]? = some (h2q3sShapedBody c0 c2 sm))
    (h0 : P[c0]? = some (h2q3sCntBody h2q3sT0)) (h2 : P[c2]? = some (h2q3sCntBody h2q3sT2))
    (hs : P[sm]? = some h2q3sSumBody) (p : A.Pre) (ω : Word U.n) :
    IMeets lim P rAddr d [(u : ℤ), (wi : ℤ), (p.val : ℤ), h2Q3SC ω] μ r
      (5000*((U.n+1)*(U.L+2)))
      (fun ret μ' r' => ret = (if A.ShapedW ρ p ω then 1 else 0) ∧ μ' = μ ∧ r ⊆ r') := by
  obtain ⟨hS, hdep, hword⟩ := hU
  obtain ⟨w5, w2, wn, wbig, wn1, wL, w4⟩ := h2q3s_limFacts hword
  have h100 := hS.const_le
  have hsp := hS.space_le
  obtain ⟨catJ, mn, mh, mL, mj, mcat, hspan, htopc, hcell, hcat⟩ := h2q3sCtx_facts hC
  obtain ⟨pm, pr, ptop⟩ := hcat p
  have hn0 : (0 : ℕ) < 5^U.n := by positivity
  have hn02 : (0 : ℕ) < 2^U.n := by positivity
  have hCW : h2Q3SCtxW U.L = 11 + 3*(U.L+1) := rfl
  have hu : u + 12 + U.L + U.L + 1 < lim.space := by
    have : 5^U.n*(U.L+3) ≥ 1 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  have hZ : 2 ≤ (U.n+1)*(U.L+2) := by nlinarith
  have hLZ : U.L + 2 ≤ (U.n+1)*(U.L+2) := Nat.le_mul_of_pos_left _ (by omega)
  have rspan : ∀ a, a < 11 + 3*(U.L+1) → ((u+a : ℕ) : ℤ) ∈ r := hspan
  have hcnt0 : ∀ d', H2q3sCntAt lim P c0 h2q3sG0 d' U.n := fun d' =>
    h2q3sCntAt_of hS (h2q3sTerm0 hS) w5 w2 wn1 h0
  have hcnt2 : ∀ d', H2q3sCntAt lim P c2 h2q3sG2 d' U.n := fun d' =>
    h2q3sCntAt_of hS (h2q3sTerm2 hS) w5 w2 wn1 h2
  have hcq' : h2Q3WordCode ω < 5^U.n := h2Q3S_code_lt ω
  have hmE : h2Q3Mask (A.erased p) < 2^U.n := h2Q3S_mask_lt _
  have hcw : ((h2Q3WordCode ω : ℕ) : ℤ) ≤ lim.word := by
    have : h2Q3WordCode ω ≤ 5^(U.n+1) := by
      have : 5^U.n ≤ 5^(U.n+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    exact le_trans (by exact_mod_cast this) w5
  have hmw : ((h2Q3Mask (A.erased p) : ℕ) : ℤ) ≤ lim.word := by
    have : h2Q3Mask (A.erased p) ≤ 2^(U.n+1) := by
      have : 2^U.n ≤ 2^(U.n+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    exact le_trans (by exact_mod_cast this) w2
  have hz0 : ((0 : ℕ) : ℤ) ≤ lim.word := by omega
  have hLw : (U.L : ℤ) + 2 ≤ lim.word := by
    push_cast at wL; omega
  have hjw : (A.j : ℤ) ≤ lim.word := by
    have := A.hj
    push_cast at wL
    omega
  have huw : (u : ℤ) ≤ lim.word := by
    have : u ≤ lim.space := by omega
    exact le_trans (by exact_mod_cast this) hS.space_le
  have hone : ((1 : ℕ) : ℤ) ≤ lim.word := by omega
  have hnZ : U.n + 1 ≤ (U.n+1)*(U.L+2) := Nat.le_mul_of_pos_right _ (by omega)
  generalize (U.n+1)*(U.L+2) = Z at hZ hLZ hnZ ⊢
  refine IMeets.of_body hR ?_
  unfold h2q3sShapedBody
  refine IEnds.seq _ (h2q3sPre_iends (σ := ⟨frame [(u : ℤ), (wi : ℤ), (p.val : ℤ), h2Q3SC ω], μ⟩)
    (r := r) (u := u) (n := U.n) (h := U.h) (L := U.L) (j := A.j) (catJ := catJ) hS
    (by simp [frame]) hu (by simpa using mn) (by simpa using mh) (by simpa using mL)
    (by simpa using mj) (by simpa using mcat) (by simpa using rspan 0 (by omega))
    (by simpa using rspan 1 (by omega)) (by simpa using rspan 2 (by omega))
    (by simpa using rspan 3 (by omega)) (by simpa using rspan 4 (by omega))) ?_ (by omega)
  rintro σ1 r1 ⟨f7, f8, f9, f10, f11, f13, kp, mp, hr1⟩
  subst r1
  have kq : ∀ y, y ≤ 6 → σ1.loc y = frame [(u : ℤ), (wi : ℤ), (p.val : ℤ), h2Q3SC ω] y := fun y hy =>
    kp y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have mm1 : σ1.mem = μ := mp
  have f0 : σ1.loc 0 = u := by rw [kq 0 (by norm_num)]; simp [frame]
  have f2 : σ1.loc 2 = p.val := by rw [kq 2 (by norm_num)]; simp [frame]
  have f3 : σ1.loc 3 = h2Q3WordCode ω := by rw [kq 3 (by norm_num)]; simp [frame, h2Q3SC]
  -- the mask load
  have hpz : p.val*(U.L+2) = p.val*(U.L+2) := rfl
  refine IEnds.seq _ (h2q3sMaskLd_iends (σ := σ1) (r := r) (catJ := catJ) (p := p.val) (L := U.L)
    (m := h2Q3Mask (A.erased p)) hS f11 f2 f9 (by rw [mm1]; exact pm) pr (by omega) hLw) ?_ (by omega)
  rintro σ2 r2 ⟨f12, k2, mm2, hr2⟩
  subst r2
  carry k2 [0, 2, 3, 7, 8, 9, 10, 11, 13]
  have mm2' : σ2.mem = μ := by rw [mm2, mm1]
  refine IEnds.setSP2b 1 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) (reads_reg rfl)
    (by simp [Expr.cost]; omega) ?_
  intro σ3 f18 k3 mm3
  carry k3 [0, 3, 7, 8, 10, 12, 13]
  have mm3' : σ3.mem = μ := by rw [mm3, mm2']
  -- call 1
  have hc1 := hcnt0 (d+1) μ r (h2Q3WordCode ω) 0 (h2Q3Mask (A.erased p)) 0 hcq' hn0 hmE hn02
  refine IEnds.callVP2b (x := 14) (regs := [3, 13, 12, 13, 7]) (by rw [mm3']; exact hc1)
    (by simp [f3, f13, f12, f7]) ?_ (by omega) (by simp; omega) ?_
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> (rw [abs_of_nonneg (Int.natCast_nonneg _)]; assumption)
  rintro ret μ' r' ⟨hret, hμ, hrr⟩
  subst μ' r'
  intro σ4 g14' k4 mm4
  have f14 := g14'.trans hret
  carry k4 [0, 3, 7, 8, 10, 13, 18]
  -- call 2
  have hc2 := hcnt2 (d+1) μ r (h2Q3WordCode ω) 0 0 0 hcq' hn0 hn02 hn02
  refine IEnds.callVP2b (x := 15) (regs := [3, 13, 13, 13, 7]) (by rw [mm4]; exact hc2)
    (by simp [f3, f13, f7]) ?_ (by omega) (by simp; omega) ?_
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> (rw [abs_of_nonneg (Int.natCast_nonneg _)]; assumption)
  rintro ret μ' r' ⟨hret, hμ, hrr⟩
  subst μ' r'
  intro σ5 g15' k5 mm5
  have f15 := g15'.trans hret
  carry k5 [0, 8, 10, 13, 18, 14]
  -- call 3
  have hc3 := h2q3sSum_imeets (addr := sm) (d := d+1) (u := u) (lo := A.j) (a1 := 1) (a2 := 1)
    (n := U.n) (L := U.L) (R := h2q3sExt ρ) (W := h2q3sExt A.w) hS hs le_rfl le_rfl wbig hu
    (h2q3sSumData_mk hb hC) mL (by simpa using rspan 2 (by omega))
  refine IEnds.callVP2b (x := 16) (regs := [0, 10, 18, 18]) (by rw [mm5]; exact hc3)
    (by simp [f0, f10, f18]) ?_ (by omega) (by simp; omega) ?_
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> (rw [abs_of_nonneg (Int.natCast_nonneg _)]; assumption)
  rintro ret μ' r' ⟨hret, hμ, hrr⟩
  subst μ' r'
  intro σ6 g16' k6 mm6
  have f16 := g16'.trans hret
  carry k6 [8, 13, 14, 15]
  have hSle := h2q3sSumSum_le A.j 1 1 U.n U.L (h2q3sExt ρ) (h2q3sExt A.w) le_rfl le_rfl
    (fun dd hdd => by
      obtain ⟨a, b, -⟩ := h2q3sSumData_mk hb hC dd hdd
      exact ⟨a, b⟩) (U.L+1) le_rfl
  have hnc : h2q3sS h2q3sG2 (h2Q3WordCode ω) 0 0 0 U.n ≤ U.n := by
    rw [h2q3sK2]; exact (Finset.card_filter_le _ _).trans (by simp)
  obtain ⟨hA1, hA2, hA3⟩ := h2q3s_arith _ _ U.n U.L hnc hSle
  have hsw : ((h2q3sS h2q3sG2 (h2Q3WordCode ω) 0 0 0 U.n +
      ∑ dd ∈ Finset.range (U.L+1), h2q3sSumT A.j 1 1 (h2q3sExt ρ) (h2q3sExt A.w) dd : ℕ) : ℤ)
      ≤ lim.word := le_trans (by exact_mod_cast hA1) w4
  have hncw : ((h2q3sS h2q3sG2 (h2Q3WordCode ω) 0 0 0 U.n : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast hA2) w4
  have hSw : ((∑ dd ∈ Finset.range (U.L+1), h2q3sSumT A.j 1 1 (h2q3sExt ρ) (h2q3sExt A.w) dd : ℕ) : ℤ)
      ≤ lim.word := le_trans (by exact_mod_cast hA3) w4
  refine IEnds.setSP2b (σ := σ6) (σ6.loc 15 + σ6.loc 16) ?_ rfl (reads_reg rfl)
    (by simp [Expr.cost]; omega) ?_
  · simp [Expr.Safe, Expr.val, Op.eval, f15, f16, abs_le]
    push_cast at hsw
    refine ⟨?_, hsw⟩
    have hw0 : (0 : ℤ) ≤ lim.word := by simpa using hz0
    have : (0 : ℤ) ≤ ((h2q3sS h2q3sG2 (h2Q3WordCode ω) 0 0 0 U.n : ℕ) : ℤ) +
      ∑ x ∈ Finset.range (U.L + 1), ((h2q3sSumT A.j 1 1 (h2q3sExt ρ) (h2q3sExt A.w) x : ℕ) : ℤ) := by
      positivity
    linarith
  intro σ7 f17 k7 mm7
  carry k7 [8, 13, 14]
  refine (h2q3sAndEq_iends hS [(14, 13), (17, 8)] (σ := σ7) (r := r)).mono
    (by simp [Expr.cost]; omega) ?_
  rintro σ' r' ⟨h0', -, hm, hr'⟩
  subst r'
  refine ⟨?_, ?_, subset_rfl⟩
  · rw [h0']
    have hiff := h2q3sShaped_iff ρ hb p ω
    refine if_congr ?_ rfl rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    rw [f17, f14, f13, f8, f15, f16, ← hiff]
    push_cast
    constructor
    · rintro ⟨a, b⟩; exact ⟨by exact_mod_cast a, by exact_mod_cast b⟩
    · rintro ⟨a, b⟩; exact ⟨by exact_mod_cast a, by exact_mod_cast b⟩
  · rw [hm, mm7, mm6]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP2bIff` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P2b: the predicates as counts
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

section

variable {U : UnitSpec} {A : UnitAct U}

theorem h2q3sBad_zero_iff' (gf : ℕ → ℕ → ℕ → ℕ → ℕ) (X Y M2 n lo a1 a2 : ℕ) (R W Mk : ℕ → ℕ)
    (dd : ℕ) : h2q3sBad gf X Y M2 n lo a1 a2 R W Mk dd = 0 ↔
      (lo ≤ dd → h2q3sS gf X Y (Mk dd) M2 n = a1 * R dd + a2 * W dd) := by
  unfold h2q3sBad
  generalize h2q3sS gf X Y (Mk dd) M2 n = c
  generalize a1 * R dd + a2 * W dd = e
  by_cases hj : lo ≤ dd <;> by_cases he : c = e <;> simp [hj, he]

theorem h2q3s_filter_zero_iff {n : ℕ} (s : Finset (Fin n)) (x : Word n) :
    (s.filter fun i => x i ≠ none).card = 0 ↔ ∀ i ∈ s, x i = none := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; simp

theorem h2q3s_desc_zero_iff {n : ℕ} (x y : Word n) :
    (Finset.univ.filter fun i => x i ≠ none ∧ y i ≠ x i).card = 0 ↔ MixDescends x y := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h i l hq
    by_contra hn
    refine h (Finset.mem_univ i) ⟨by simp [hq], ?_⟩
    intro heq; apply hn; rw [heq, hq]
  · intro h i _ ⟨h1, h2⟩
    obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp h1
    exact h2 (by rw [h i l hl, hl])

theorem h2q3sInc_iff (ρ : Fin (U.L+1) → ℕ) (q b : Word U.n) (fl : ℤ)
    (hfl : fl = if (U.fullPath q).isSome then 1 else 0) :
    ((h2q3sS h2q3sG2 (h2Q3WordCode q) 0 0 0 U.n = U.h ∧ fl = 1) ∧
      h2q3sS h2q3sG1 (h2Q3WordCode q) (h2Q3WordCode b) 0 0 U.n = 0 ∧
      ∑ dd ∈ Finset.range (U.L+1), h2q3sBad h2q3sG0 (h2Q3WordCode b) 0 0 U.n 0 1 0
        (h2q3sExt ρ) (h2q3sExt A.w) (h2q3sExt (fun d => h2Q3Mask (U.shell q d))) dd = 0) ↔
    U.Inc ρ q b := by
  rw [h2q3sK2, h2q3sK1, h2q3sBadSum_zero_iff]
  unfold UnitSpec.Inc
  have e1 : (Finset.univ.filter fun i => q i = none) = privSet q := rfl
  rw [e1, h2q3s_desc_zero_iff]
  have e2 : fl = 1 ↔ (U.fullPath q).isSome := by
    rw [hfl]; by_cases h : (U.fullPath q).isSome <;> simp [h]
  have e3 : (∀ dd, dd < U.L+1 → h2q3sBad h2q3sG0 (h2Q3WordCode b) 0 0 U.n 0 1 0
        (h2q3sExt ρ) (h2q3sExt A.w) (h2q3sExt (fun d => h2Q3Mask (U.shell q d))) dd = 0) ↔
      U.profileOf q b = ρ := by
    constructor
    · intro h
      funext d
      have := (h2q3sBad_zero_iff' _ _ _ _ _ _ _ _ _ _ _ _).mp (h d.val d.2) (Nat.zero_le _)
      have hd : d.val < U.L+1 := d.2
      simp only [h2q3sExt, hd, dite_true, Fin.eta, one_mul, zero_mul, add_zero] at this
      rw [h2q3sK0] at this
      exact this
    · intro h dd hdd
      rw [h2q3sBad_zero_iff']
      intro _
      simp only [h2q3sExt, hdd, dite_true, one_mul, zero_mul, add_zero]
      rw [h2q3sK0]
      have := congrFun h ⟨dd, hdd⟩
      exact this
  rw [e2, e3]
  tauto

theorem h2q3sElig_iff (ρ : Fin (U.L+1) → ℕ) (p : A.Pre) (q b ω : Word U.n) :
    (h2q3sS h2q3sG0 (h2Q3WordCode ω) 0 (h2Q3Mask (A.erased p)) 0 U.n = 0 ∧
      h2q3sS h2q3sG6 (h2Q3WordCode b) (h2Q3WordCode ω) 0 (h2Q3Mask (A.erased p)) U.n = 0 ∧
      ∑ dd ∈ Finset.range (U.L+1), h2q3sBad h2q3sG5 (h2Q3WordCode b) (h2Q3WordCode ω)
        (h2Q3Mask (A.erased p)) U.n A.j 0 1 (h2q3sExt ρ) (h2q3sExt A.w)
        (h2q3sExt (fun d => h2Q3Mask (U.shell q d))) dd = 0) ↔
    A.Eligible p q (A.rawKey p b).1 ω := by
  rw [h2q3sK0, h2q3sK6, h2q3sBadSum_zero_iff, h2q3s_filter_zero_iff]
  unfold UnitAct.Eligible UnitAct.rawKey
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    constructor
    · intro h i l hq
      by_cases hi : i ∈ A.erased p
      · simp [hi] at hq
      · by_contra hn
        simp only [hi, if_false] at hq
        refine h (Finset.mem_univ i) ⟨hi, by simp [hq], ?_⟩
        intro heq; apply hn; rw [heq, hq]
    · intro h i _ ⟨h1, h2, h3⟩
      obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp h2
      have := h i l (by simp [h1, hl])
      exact h3 (by rw [this, hl])
  · constructor
    · intro h d hd
      have := (h2q3sBad_zero_iff' _ _ _ _ _ _ _ _ _ _ _ _).mp (h d.val d.2) hd
      have hd' : d.val < U.L+1 := d.2
      simp only [h2q3sExt, hd', dite_true, Fin.eta, zero_mul, zero_add, one_mul] at this
      rw [h2q3sK5] at this
      rw [← this]
      congr 1
      ext i
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hs, hc⟩; refine ⟨hs, ?_, hc.2⟩; by_cases hi : i ∈ A.erased p <;> simp_all
      · rintro ⟨hs, hc, hw⟩; refine ⟨hs, ?_, hw⟩; by_cases hi : i ∈ A.erased p <;> simp_all
    · intro h dd hdd
      rw [h2q3sBad_zero_iff']
      intro hj
      simp only [h2q3sExt, hdd, dite_true, zero_mul, zero_add, one_mul]
      rw [h2q3sK5]
      rw [← h ⟨dd, hdd⟩ hj]
      congr 1
      ext i
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hs, hc, hw⟩; refine ⟨hs, ?_, hw⟩; by_cases hi : i ∈ A.erased p <;> simp_all
      · rintro ⟨hs, hc, hw⟩; refine ⟨hs, ?_, hw⟩; by_cases hi : i ∈ A.erased p <;> simp_all

theorem h2q3sKeyFits_iff (ρ : Fin (U.L+1) → ℕ) (hb : H2Q3SBnd U A ρ) (p : A.Pre) (ω k : Word U.n) :
    (h2q3sS h2q3sG0 (h2Q3WordCode k) 0 (h2Q3Mask (A.erased p)) 0 U.n = 0 ∧
      h2q3sS h2q3sG0 (h2Q3WordCode ω) 0 (h2Q3Mask (A.erased p)) 0 U.n = 0 ∧
      h2q3sS h2q3sG1 (h2Q3WordCode k) (h2Q3WordCode ω) 0 0 U.n = 0 ∧
      h2q3sS h2q3sG3 (h2Q3WordCode k) (h2Q3WordCode ω) 0 0 U.n =
        ∑ dd ∈ Finset.range (U.L+1), h2q3sSumT 0 0 1 (h2q3sExt ρ) (h2q3sExt A.w) dd) ↔
    A.KeyFits ρ p ω (k, A.canonKey ρ) := by
  rw [h2q3sK0, h2q3sK0, h2q3sK1, h2q3sK3, h2q3s_filter_zero_iff, h2q3s_filter_zero_iff,
    h2q3s_desc_zero_iff, Finset.sum_range (fun dd => h2q3sSumT 0 0 1 (h2q3sExt ρ) (h2q3sExt A.w) dd)]
  unfold UnitAct.KeyFits
  have hsum : ∑ dd : Fin (U.L+1), h2q3sSumT 0 0 1 (h2q3sExt ρ) (h2q3sExt A.w) dd.val =
      ∑ d : Fin (U.L+1), A.w d := by
    refine Finset.sum_congr rfl fun d _ => ?_
    simp [h2q3sSumT, h2q3sExt, d.2]
  rw [hsum]
  have hcan1 : ∀ d : Fin (U.L+1), d.val < A.j → ((A.canonKey ρ d : Fin (U.n+1)) : ℕ) = ρ d := by
    intro d hd
    simp only [UnitAct.canonKey, hd, if_true]
    exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le (hb d).1)
  have hcan2 : ∀ d : Fin (U.L+1), A.j ≤ d.val → A.canonKey ρ d = 0 := by
    intro d hd
    simp only [UnitAct.canonKey, show ¬ d.val < A.j by omega, if_false]
  simp only [MixDescends]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun i hi => ⟨h1 i hi, h2 i hi⟩, h3, ?_, fun d hd => hcan1 d hd, fun d hd => hcan2 d hd⟩
    exact h4
  · rintro ⟨h1, h3, h4, -, -⟩
    exact ⟨fun i hi => (h1 i hi).1, fun i hi => (h1 i hi).2, h3, h4⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP2bPreds` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P2b: the predicates `inc`, `elig`, `keyFits`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

/-- The flag load: `mem[wi + q (L+3) + 1]` for the code `q` in register `2`, into register `12`. -/
def h2q3sFlagLd : Stmt := .set 12 (M (v 1 +' v 2 *' (v 9 +' k 3) +' k 1))

/-- `inc(u, wi, q, b)`. -/
def h2q3sIncBody (c0 c1 c2 s0 : ℕ) : Stmt :=
  h2q3sPre ;; h2q3sFlagLd ;; .set 18 (k 1) ;;
  .call c2 [v 2, v 13, v 13, v 13, v 7] 14 ;;
  .call c1 [v 2, v 3, v 13, v 13, v 7] 15 ;;
  .call s0 [v 0, v 1, v 2, v 3, v 13, v 13, v 13, v 18, v 13] 16 ;;
  h2q3sAndEq [(14, 8), (12, 18), (15, 13), (16, 13)]

/-- `elig(u, wi, p, q, b, ω)`. -/
def h2q3sEligBody (c0 c5 c6 s5 : ℕ) : Stmt :=
  h2q3sPre ;; h2q3sMaskLd ;; .set 18 (k 1) ;;
  .call c0 [v 5, v 13, v 12, v 13, v 7] 14 ;;
  .call c6 [v 4, v 5, v 13, v 12, v 7] 15 ;;
  .call s5 [v 0, v 1, v 3, v 4, v 5, v 12, v 10, v 13, v 18] 16 ;;
  h2q3sAndEq [(14, 13), (15, 13), (16, 13)]

/-- `keyFits(u, wi, p, ω, k)`. -/
def h2q3sKeyBody (c0 c1 c3 sm : ℕ) : Stmt :=
  h2q3sPre ;; h2q3sMaskLd ;; .set 18 (k 1) ;;
  .call c0 [v 4, v 13, v 12, v 13, v 7] 14 ;;
  .call c0 [v 3, v 13, v 12, v 13, v 7] 15 ;;
  .call c1 [v 4, v 3, v 13, v 13, v 7] 16 ;;
  .call c3 [v 4, v 3, v 13, v 13, v 7] 17 ;;
  .call sm [v 0, v 13, v 13, v 18] 19 ;;
  h2q3sAndEq [(14, 13), (15, 13), (16, 13), (17, 19)]

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3sFlagLd_iends {σ : State} {r : Set ℤ} {wi q L : ℕ} {m : ℤ} (hS : Std lim)
    (l1 : σ.loc 1 = wi) (l2 : σ.loc 2 = q) (l9 : σ.loc 9 = L)
    (hz : σ.mem (wi + q*(L+3) + 1) = m) (hr : ((wi + q*(L+3) + 1 : ℕ) : ℤ) ∈ r)
    (hlt : wi + q*(L+3) + 1 < lim.space) (hLw : (L : ℤ) + 3 ≤ lim.word) :
    IEnds lim P d h2q3sFlagLd σ r 20 fun σ' r' =>
      σ'.loc 12 = m ∧ (∀ y, y ≠ 12 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r := by
  have h100 := hS.const_le
  have hsp := hS.space_le
  have hq : (q : ℤ) * ((L : ℤ) + 3) = ((q*(L+3) : ℕ) : ℤ) := by push_cast; ring
  have hpp : q ≤ q*(L+3) := Nat.le_mul_of_pos_right _ (by omega)
  unfold h2q3sFlagLd
  refine IEnds.setLdLP2b (wi + q*(L+3) + 1) rfl ?_ ?_ hlt hr (by simp [Expr.cost]) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, l1, l2, l9, hq]
    and_intros <;> (try trivial) <;> (try rw [abs_le]) <;> push_cast <;> omega
  · simp only [Expr.val, Op.eval, l1, l2, l9, hq]; push_cast; ring
  · intro σ' a k m'
    exact ⟨by rw [a, hz], k, m', rfl⟩


theorem h2q3sInc_imeets {U : UnitSpec} {A : UnitAct U} {ρ : Fin (U.L+1) → ℕ} {μ : ℕ → ℤ}
    {r : Set ℤ} {u top wi rAddr c0 c1 c2 s0 : ℕ}
    (hU : H2Q3SUnitLim U lim d 2) (hC : H2Q3SCtxAt U A ρ μ r u top)
    (hW : H2Q3SWiAt U A μ r wi) (htop : top ≤ wi) (hwi : wi + 5^U.n*(U.L+3) ≤ lim.space)
    (hb : H2Q3SBnd U A ρ)
    (hR : P[rAddr]? = some (h2q3sIncBody c0 c1 c2 s0))
    (h0 : P[c0]? = some (h2q3sCntBody h2q3sT0)) (h1 : P[c1]? = some (h2q3sCntBody h2q3sT1))
    (h2 : P[c2]? = some (h2q3sCntBody h2q3sT2))
    (hs0 : P[s0]? = some (h2q3sShellBody c0)) (q b : Word U.n) :
    IMeets lim P rAddr d [(u : ℤ), (wi : ℤ), h2Q3SC q, h2Q3SC b] μ r
      (5000*((U.n+1)*(U.L+2)))
      (fun ret μ' r' => ret = (if U.Inc ρ q b then 1 else 0) ∧ μ' = μ ∧ r ⊆ r') := by
  obtain ⟨hS, hdep, hword⟩ := hU
  obtain ⟨w5, w2, wn, wbig, wn1, wL, w4⟩ := h2q3s_limFacts hword
  have h100 := hS.const_le
  have hsp := hS.space_le
  obtain ⟨catJ, mn, mh, mL, mj, mcat, hspan, htopc, hcell, hcat⟩ := h2q3sCtx_facts hC
  have hn0 : (0 : ℕ) < 5^U.n := by positivity
  have hn02 : (0 : ℕ) < 2^U.n := by positivity
  have hCW : h2Q3SCtxW U.L = 11 + 3*(U.L+1) := rfl
  have hu : u + 12 + U.L + U.L + 1 < lim.space := by
    have : 5^U.n*(U.L+3) ≥ 1 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  have hZ : 2 ≤ (U.n+1)*(U.L+2) :=
    calc 2 = 1*2 := rfl
      _ ≤ _ := Nat.mul_le_mul (Nat.succ_pos U.n) (Nat.le_add_left 2 U.L)
  have hLZ : U.L + 2 ≤ (U.n+1)*(U.L+2) := Nat.le_mul_of_pos_left _ (by omega)
  have hnZ : U.n + 1 ≤ (U.n+1)*(U.L+2) := Nat.le_mul_of_pos_right _ (by omega)
  have e3 : 1000*(U.n+1)*(U.L+2) = 1000*((U.n+1)*(U.L+2)) := by ring
  have rspan : ∀ a, a < 11 + 3*(U.L+1) → ((u+a : ℕ) : ℤ) ∈ r := hspan
  have hcode : ∀ w : Word U.n, ((h2Q3WordCode w : ℕ) : ℤ) ≤ lim.word := fun w => by
    have : h2Q3WordCode w ≤ 5^(U.n+1) := by
      have h1 : 5^U.n ≤ 5^(U.n+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have := h2Q3S_code_lt w
      omega
    exact le_trans (by exact_mod_cast this) w5
  have hz0 : ((0 : ℕ) : ℤ) ≤ lim.word := by omega
  have hone : ((1 : ℕ) : ℤ) ≤ lim.word := by omega
  have hLw : (U.L : ℤ) + 2 ≤ lim.word := by omega
  have hLw3 : (U.L : ℤ) + 3 ≤ lim.word := by omega
  have hjw : (A.j : ℤ) ≤ lim.word := by
    have := A.hj
    push_cast at wL
    omega
  have huw : (u : ℤ) ≤ lim.word := by
    have : u ≤ lim.space := by omega
    exact le_trans (by exact_mod_cast this) hS.space_le
  have hwiw : (wi : ℤ) ≤ lim.word := by
    have : wi ≤ lim.space := by
      have : 5^U.n*(U.L+3) ≥ 1 := Nat.one_le_iff_ne_zero.mpr (by positivity)
      omega
    exact le_trans (by exact_mod_cast this) hS.space_le
  have hnw : (U.n : ℤ) ≤ lim.word := wn1
  have hcnt0 : ∀ d', H2q3sCntAt lim P c0 h2q3sG0 d' U.n := fun d' =>
    h2q3sCntAt_of hS (h2q3sTerm0 hS) w5 w2 wn1 h0
  have hcnt1 : ∀ d', H2q3sCntAt lim P c1 h2q3sG1 d' U.n := fun d' =>
    h2q3sCntAt_of hS (h2q3sTerm1 hS) w5 w2 wn1 h1
  have hcnt2 : ∀ d', H2q3sCntAt lim P c2 h2q3sG2 d' U.n := fun d' =>
    h2q3sCntAt_of hS (h2q3sTerm2 hS) w5 w2 wn1 h2
  obtain ⟨hfl, hflr, -⟩ := h2q3sWi_facts hW q
  have hcq : h2Q3WordCode q < 5^U.n := h2Q3S_code_lt q
  have hcb : h2Q3WordCode b < 5^U.n := h2Q3S_code_lt b
  have hE : wi + h2Q3WordCode q*(U.L+3) + U.L + 3 ≤ lim.space := by
    have h : (h2Q3WordCode q + 1)*(U.L+3) ≤ 5^U.n*(U.L+3) := Nat.mul_le_mul_right _ hcq
    rw [Nat.add_mul, Nat.one_mul] at h
    clear * - h hwi; omega
  generalize (U.n+1)*(U.L+2) = Z at hZ hLZ hnZ e3 ⊢
  refine IMeets.of_body hR ?_
  unfold h2q3sIncBody
  refine IEnds.seq _ (h2q3sPre_iends (σ := ⟨frame [(u : ℤ), (wi : ℤ), h2Q3SC q, h2Q3SC b], μ⟩)
    (r := r) (u := u) (n := U.n) (h := U.h) (L := U.L) (j := A.j) (catJ := catJ) hS
    (by simp [frame]) hu (by simpa using mn) (by simpa using mh) (by simpa using mL)
    (by simpa using mj) (by simpa using mcat) (by simpa using rspan 0 (by omega))
    (by simpa using rspan 1 (by omega)) (by simpa using rspan 2 (by omega))
    (by simpa using rspan 3 (by omega)) (by simpa using rspan 4 (by omega))) ?_ (by omega)
  rintro σ1 r1 ⟨f7, f8, f9, f10, f11, f13, kp, mp, hr1⟩
  subst r1
  have kq : ∀ y, y ≤ 6 → σ1.loc y = frame [(u : ℤ), (wi : ℤ), h2Q3SC q, h2Q3SC b] y := fun y hy =>
    kp y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have mm1 : σ1.mem = μ := mp
  have f0 : σ1.loc 0 = u := by rw [kq 0 (by norm_num)]; simp [frame]
  have f1 : σ1.loc 1 = wi := by rw [kq 1 (by norm_num)]; simp [frame]
  have f2 : σ1.loc 2 = h2Q3WordCode q := by rw [kq 2 (by norm_num)]; simp [frame, h2Q3SC]
  have f3 : σ1.loc 3 = h2Q3WordCode b := by rw [kq 3 (by norm_num)]; simp [frame, h2Q3SC]
  refine IEnds.seq _ (h2q3sFlagLd_iends (σ := σ1) (r := r) (wi := wi) (q := h2Q3WordCode q)
    (L := U.L) (m := if (U.fullPath q).isSome then 1 else 0) hS f1 f2 f9 (by rw [mm1]; exact hfl)
    hflr (by omega) hLw3) ?_ (by omega)
  rintro σ2 r2 ⟨f12, k2, mm2, hr2⟩
  subst r2
  carry k2 [0, 1, 2, 3, 7, 8, 9, 10, 11, 13]
  have mm2' : σ2.mem = μ := by rw [mm2, mm1]
  refine IEnds.setSP2b 1 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) (reads_reg rfl)
    (by simp [Expr.cost]; omega) ?_
  intro σ3 f18 k3 mm3
  carry k3 [0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 13]
  have mm3' : σ3.mem = μ := by rw [mm3, mm2']
  have hc14 := hcnt2 (d+1) μ r (h2Q3WordCode q) 0 0 0 hcq hn0 hn02 hn02
  refine IEnds.callVP2b (x := 14) (regs := [2, 13, 13, 13, 7]) (by rw [mm3']; exact hc14)
    (by simp [f2, f13, f7]) ?_ (by omega) (by simp; omega) ?_
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;>
      (rw [abs_of_nonneg (Int.natCast_nonneg _)]; first | assumption | exact hcode _)
  rintro ret μ' r' ⟨hret, hμ, hrr⟩
  subst μ' r'
  intro σ14 g14' k14 mm14
  have f14 := g14'.trans hret
  carry k14 [0, 1, 2, 3, 7, 8, 12, 13, 18]
  have hc15 := hcnt1 (d+1) μ r (h2Q3WordCode q) (h2Q3WordCode b) 0 0 hcq hcb hn02 hn02
  refine IEnds.callVP2b (x := 15) (regs := [2, 3, 13, 13, 7]) (by rw [mm14]; exact hc15)
    (by simp [f2, f3, f13, f7]) ?_ (by omega) (by simp; omega) ?_
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;>
      (rw [abs_of_nonneg (Int.natCast_nonneg _)]; first | assumption | exact hcode _)
  rintro ret μ' r' ⟨hret, hμ, hrr⟩
  subst μ' r'
  intro σ15 g15' k15 mm15
  have f15 := g15'.trans hret
  carry k15 [0, 1, 2, 3, 8, 12, 13, 18, 14]
  have hc16 := h2q3sShell_imeets (addr := s0) (cnt := c0) (gf := h2q3sG0) (u := u) (wi := wi)
    (qc := h2Q3WordCode q) (E := wi + h2Q3WordCode q*(U.L+3)) (X := h2Q3WordCode b) (Y := 0)
    (M2 := 0) (lo := 0) (a1 := 1) (a2 := 0) (n := U.n) (L := U.L) (d := d+1) (R := h2q3sExt ρ)
    (W := h2q3sExt A.w) (Mk := h2q3sExt (fun dd => h2Q3Mask (U.shell q dd))) hS hs0
    (hcnt0 (d+1+1)) (by omega) hcb hn0 hn02 (by norm_num) (by norm_num) wn rfl (by omega) hu
    (h2q3sShellData_mk q hb hC hW) mn mL (by simpa using rspan 0 (by omega))
    (by simpa using rspan 2 (by omega))
  refine IEnds.callVP2b (x := 16) (regs := [0, 1, 2, 3, 13, 13, 13, 18, 13])
    (by rw [mm15]; exact hc16) (by simp [f0, f1, f2, f3, f13, f18]) ?_ (by omega)
    (by simp; omega) ?_
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [abs_of_nonneg (Int.natCast_nonneg _)]; first | assumption | exact hcode _)
  rintro ret μ' r' ⟨hret, hμ, hrr⟩
  subst μ' r'
  intro σ16 g16' k16 mm16
  have f16 := g16'.trans hret
  carry k16 [8, 12, 13, 18, 14, 15]
  refine (h2q3sAndEq_iends hS [(14, 8), (12, 18), (15, 13), (16, 13)] (σ := σ16) (r := r)).mono
    (by simp [Expr.cost]; omega) ?_
  rintro σ' r' ⟨h0', -, hm, hr'⟩
  subst r'
  refine ⟨?_, ?_, subset_rfl⟩
  · rw [h0']
    have hiff := h2q3sInc_iff (A := A) ρ q b _ rfl
    refine if_congr ?_ rfl rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    rw [f14, f8, f12, f18, f15, f13, f16, ← hiff]
    simp only [Nat.cast_inj, Nat.cast_eq_zero]
    try tauto
  · rw [hm, mm16]

theorem h2q3sElig_imeets {U : UnitSpec} {A : UnitAct U} {ρ : Fin (U.L+1) → ℕ} {μ : ℕ → ℤ}
    {r : Set ℤ} {u top wi rAddr c0 c5 c6 s5 : ℕ}
    (hU : H2Q3SUnitLim U lim d 2) (hC : H2Q3SCtxAt U A ρ μ r u top)
    (hW : H2Q3SWiAt U A μ r wi) (htop : top ≤ wi) (hwi : wi + 5^U.n*(U.L+3) ≤ lim.space)
    (hb : H2Q3SBnd U A ρ)
    (hR : P[rAddr]? = some (h2q3sEligBody c0 c5 c6 s5))
    (h0 : P[c0]? = some (h2q3sCntBody h2q3sT0)) (h5 : P[c5]? = some (h2q3sCntBody h2q3sT5))
    (h6 : P[c6]? = some (h2q3sCntBody h2q3sT6))
    (hs5 : P[s5]? = some (h2q3sShellBody c5)) (p : A.Pre) (q b ω : Word U.n) :
    IMeets lim P rAddr d [(u : ℤ), (wi : ℤ), (p.val : ℤ), h2Q3SC q, h2Q3SC b, h2Q3SC ω] μ r
      (5000*((U.n+1)*(U.L+2)))
      (fun ret μ' r' => ret = (if A.Eligible p q (A.rawKey p b).1 ω then 1 else 0) ∧ μ' = μ ∧
        r ⊆ r') := by
  obtain ⟨hS, hdep, hword⟩ := hU
  obtain ⟨w5, w2, wn, wbig, wn1, wL, w4⟩ := h2q3s_limFacts hword
  have h100 := hS.const_le
  have hsp := hS.space_le
  obtain ⟨catJ, mn, mh, mL, mj, mcat, hspan, htopc, hcell, hcat⟩ := h2q3sCtx_facts hC
  have hn0 : (0 : ℕ) < 5^U.n := by positivity
  have hn02 : (0 : ℕ) < 2^U.n := by positivity
  have hCW : h2Q3SCtxW U.L = 11 + 3*(U.L+1) := rfl
  have hu : u + 12 + U.L + U.L + 1 < lim.space := by
    have : 5^U.n*(U.L+3) ≥ 1 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  have hZ : 2 ≤ (U.n+1)*(U.L+2) :=
    calc 2 = 1*2 := rfl
      _ ≤ _ := Nat.mul_le_mul (Nat.succ_pos U.n) (Nat.le_add_left 2 U.L)
  have hLZ : U.L + 2 ≤ (U.n+1)*(U.L+2) := Nat.le_mul_of_pos_left _ (by omega)
  have hnZ : U.n + 1 ≤ (U.n+1)*(U.L+2) := Nat.le_mul_of_pos_right _ (by omega)
  have e3 : 1000*(U.n+1)*(U.L+2) = 1000*((U.n+1)*(U.L+2)) := by ring
  have rspan : ∀ a, a < 11 + 3*(U.L+1) → ((u+a : ℕ) : ℤ) ∈ r := hspan
  have hcode : ∀ w : Word U.n, ((h2Q3WordCode w : ℕ) : ℤ) ≤ lim.word := fun w => by
    have : h2Q3WordCode w ≤ 5^(U.n+1) := by
      have h1 : 5^U.n ≤ 5^(U.n+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have := h2Q3S_code_lt w
      omega
    exact le_trans (by exact_mod_cast this) w5
  have hz0 : ((0 : ℕ) : ℤ) ≤ lim.word := by omega
  have hone : ((1 : ℕ) : ℤ) ≤ lim.word := by omega
  have hLw : (U.L : ℤ) + 2 ≤ lim.word := by omega
  have hLw3 : (U.L : ℤ) + 3 ≤ lim.word := by omega
  have hjw : (A.j : ℤ) ≤ lim.word := by
    have := A.hj
    push_cast at wL
    omega
  have huw : (u : ℤ) ≤ lim.word := by
    have : u ≤ lim.space := by omega
    exact le_trans (by exact_mod_cast this) hS.space_le
  have hwiw : (wi : ℤ) ≤ lim.word := by
    have : wi ≤ lim.space := by
      have : 5^U.n*(U.L+3) ≥ 1 := Nat.one_le_iff_ne_zero.mpr (by positivity)
      omega
    exact le_trans (by exact_mod_cast this) hS.space_le
  have hnw : (U.n : ℤ) ≤ lim.word := wn1
  have hcnt0 : ∀ d', H2q3sCntAt lim P c0 h2q3sG0 d' U.n := fun d' =>
    h2q3sCntAt_of hS (h2q3sTerm0 hS) w5 w2 wn1 h0
  have hcnt5 : ∀ d', H2q3sCntAt lim P c5 h2q3sG5 d' U.n := fun d' =>
    h2q3sCntAt_of hS (h2q3sTerm5 hS) w5 w2 wn1 h5
  have hcnt6 : ∀ d', H2q3sCntAt lim P c6 h2q3sG6 d' U.n := fun d' =>
    h2q3sCntAt_of hS (h2q3sTerm6 hS) w5 w2 wn1 h6
  have hcq : h2Q3WordCode q < 5^U.n := h2Q3S_code_lt q
  have hcb : h2Q3WordCode b < 5^U.n := h2Q3S_code_lt b
  have hco : h2Q3WordCode ω < 5^U.n := h2Q3S_code_lt ω
  have hmE : h2Q3Mask (A.erased p) < 2^U.n := h2Q3S_mask_lt _
  have hmw : ((h2Q3Mask (A.erased p) : ℕ) : ℤ) ≤ lim.word := by
    have : h2Q3Mask (A.erased p) ≤ 2^(U.n+1) := by
      have : 2^U.n ≤ 2^(U.n+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    exact le_trans (by exact_mod_cast this) w2
  have hE : wi + h2Q3WordCode q*(U.L+3) + U.L + 3 ≤ lim.space := by
    have h : (h2Q3WordCode q + 1)*(U.L+3) ≤ 5^U.n*(U.L+3) := Nat.mul_le_mul_right _ hcq
    rw [Nat.add_mul, Nat.one_mul] at h
    clear * - h hwi; omega
  generalize (U.n+1)*(U.L+2) = Z at hZ hLZ hnZ e3 ⊢
  refine IMeets.of_body hR ?_
  unfold h2q3sEligBody
  refine IEnds.seq _ (h2q3sPre_iends (σ := ⟨frame [(u : ℤ), (wi : ℤ), (p.val : ℤ), h2Q3SC q, h2Q3SC b, h2Q3SC ω], μ⟩)
    (r := r) (u := u) (n := U.n) (h := U.h) (L := U.L) (j := A.j) (catJ := catJ) hS
    (by simp [frame]) hu (by simpa using mn) (by simpa using mh) (by simpa using mL)
    (by simpa using mj) (by simpa using mcat) (by simpa using rspan 0 (by omega))
    (by simpa using rspan 1 (by omega)) (by simpa using rspan 2 (by omega))
    (by simpa using rspan 3 (by omega)) (by simpa using rspan 4 (by omega))) ?_ (by omega)
  rintro σ1 r1 ⟨f7, f8, f9, f10, f11, f13, kp, mp, hr1⟩
  subst r1
  have kq : ∀ y, y ≤ 6 → σ1.loc y = frame [(u : ℤ), (wi : ℤ), (p.val : ℤ), h2Q3SC q, h2Q3SC b, h2Q3SC ω] y := fun y hy =>
    kp y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have mm1 : σ1.mem = μ := mp
  have f0 : σ1.loc 0 = u := by rw [kq 0 (by norm_num)]; simp [frame]
  have f1 : σ1.loc 1 = wi := by rw [kq 1 (by norm_num)]; simp [frame]
  have f2 : σ1.loc 2 = p.val := by rw [kq 2 (by norm_num)]; simp [frame, h2Q3SC]
  have f3 : σ1.loc 3 = h2Q3WordCode q := by rw [kq 3 (by norm_num)]; simp [frame, h2Q3SC]
  have f4 : σ1.loc 4 = h2Q3WordCode b := by rw [kq 4 (by norm_num)]; simp [frame, h2Q3SC]
  have f5 : σ1.loc 5 = h2Q3WordCode ω := by rw [kq 5 (by norm_num)]; simp [frame, h2Q3SC]
  obtain ⟨pm, pr, ptop⟩ := hcat p
  refine IEnds.seq _ (h2q3sMaskLd_iends (σ := σ1) (r := r) (catJ := catJ) (p := p.val) (L := U.L)
    (m := h2Q3Mask (A.erased p)) hS f11 f2 f9 (by rw [mm1]; exact pm) pr (by omega) hLw) ?_ (by omega)
  rintro σ2 r2 ⟨f12, k2, mm2, hr2⟩
  subst r2
  carry k2 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13]
  have mm2' : σ2.mem = μ := by rw [mm2, mm1]
  refine IEnds.setSP2b 1 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) (reads_reg rfl)
    (by simp [Expr.cost]; omega) ?_
  intro σ3 f18 k3 mm3
  carry k3 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 12]
  have mm3' : σ3.mem = μ := by rw [mm3, mm2']
  have hc14 := hcnt0 (d+1) μ r (h2Q3WordCode ω) 0 (h2Q3Mask (A.erased p)) 0 hco hn0 hmE hn02
  refine IEnds.callVP2b (x := 14) (regs := [5, 13, 12, 13, 7]) (by rw [mm3']; exact hc14)
    (by simp [f5, f13, f12, f7]) ?_ (by omega) (by simp; omega) ?_
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;>
      (rw [abs_of_nonneg (Int.natCast_nonneg _)]; first | assumption | exact hcode _)
  rintro ret μ' r' ⟨hret, hμ, hrr⟩
  subst μ' r'
  intro σ14 g14' k14 mm14
  have f14 := g14'.trans hret
  carry k14 [0, 1, 3, 4, 5, 10, 12, 13, 18, 7]
  have hc15 := hcnt6 (d+1) μ r (h2Q3WordCode b) (h2Q3WordCode ω) 0 (h2Q3Mask (A.erased p)) hcb hco hn02 hmE
  refine IEnds.callVP2b (x := 15) (regs := [4, 5, 13, 12, 7]) (by rw [mm14]; exact hc15)
    (by simp [f4, f5, f13, f12, f7]) ?_ (by omega) (by simp; omega) ?_
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;>
      (rw [abs_of_nonneg (Int.natCast_nonneg _)]; first | assumption | exact hcode _)
  rintro ret μ' r' ⟨hret, hμ, hrr⟩
  subst μ' r'
  intro σ15 g15' k15 mm15
  have f15 := g15'.trans hret
  carry k15 [0, 1, 3, 4, 5, 10, 12, 13, 18, 14]
  have hc16 := h2q3sShell_imeets (addr := s5) (cnt := c5) (gf := h2q3sG5) (u := u) (wi := wi)
    (qc := h2Q3WordCode q) (E := wi + h2Q3WordCode q*(U.L+3)) (X := h2Q3WordCode b)
    (Y := h2Q3WordCode ω) (M2 := h2Q3Mask (A.erased p)) (lo := A.j) (a1 := 0) (a2 := 1)
    (n := U.n) (L := U.L) (d := d+1) (R := h2q3sExt ρ)
    (W := h2q3sExt A.w) (Mk := h2q3sExt (fun dd => h2Q3Mask (U.shell q dd))) hS hs5
    (hcnt5 (d+1+1)) (by omega) hcb hco hmE (by norm_num) (by norm_num) wn rfl (by omega) hu
    (h2q3sShellData_mk q hb hC hW) mn mL (by simpa using rspan 0 (by omega))
    (by simpa using rspan 2 (by omega))
  refine IEnds.callVP2b (x := 16) (regs := [0, 1, 3, 4, 5, 12, 10, 13, 18])
    (by rw [mm15]; exact hc16) (by simp [f0, f1, f3, f4, f5, f12, f10, f13, f18]) ?_ (by omega)
    (by simp; omega) ?_
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [abs_of_nonneg (Int.natCast_nonneg _)]; first | assumption | exact hcode _ | exact hmw)
  rintro ret μ' r' ⟨hret, hμ, hrr⟩
  subst μ' r'
  intro σ16 g16' k16 mm16
  have f16 := g16'.trans hret
  carry k16 [13, 14, 15]
  refine (h2q3sAndEq_iends hS [(14, 13), (15, 13), (16, 13)] (σ := σ16) (r := r)).mono
    (by simp [Expr.cost]; omega) ?_
  rintro σ' r' ⟨h0', -, hm, hr'⟩
  subst r'
  refine ⟨?_, ?_, subset_rfl⟩
  · rw [h0']
    have hiff := h2q3sElig_iff (A := A) ρ p q b ω
    refine if_congr ?_ rfl rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    rw [f14, f13, f15, f16, ← hiff]
    simp only [Nat.cast_inj, Nat.cast_eq_zero]
    try tauto
  · rw [hm, mm16]

theorem h2q3sKey_imeets {U : UnitSpec} {A : UnitAct U} {ρ : Fin (U.L+1) → ℕ} {μ : ℕ → ℤ}
    {r : Set ℤ} {u top wi rAddr c0 c1 c3 sm : ℕ}
    (hU : H2Q3SUnitLim U lim d 2) (hC : H2Q3SCtxAt U A ρ μ r u top)
    (htop : top ≤ wi) (hwi : wi + 5^U.n*(U.L+3) ≤ lim.space)
    (hb : H2Q3SBnd U A ρ)
    (hR : P[rAddr]? = some (h2q3sKeyBody c0 c1 c3 sm))
    (h0 : P[c0]? = some (h2q3sCntBody h2q3sT0)) (h1 : P[c1]? = some (h2q3sCntBody h2q3sT1))
    (h3 : P[c3]? = some (h2q3sCntBody h2q3sT3)) (hs : P[sm]? = some h2q3sSumBody)
    (p : A.Pre) (ω k : Word U.n) :
    IMeets lim P rAddr d [(u : ℤ), (wi : ℤ), (p.val : ℤ), h2Q3SC ω, h2Q3SC k] μ r
      (5000*((U.n+1)*(U.L+2)))
      (fun ret μ' r' => ret = (if A.KeyFits ρ p ω (k, A.canonKey ρ) then 1 else 0) ∧ μ' = μ ∧
        r ⊆ r') := by
  obtain ⟨hS, hdep, hword⟩ := hU
  obtain ⟨w5, w2, wn, wbig, wn1, wL, w4⟩ := h2q3s_limFacts hword
  have h100 := hS.const_le
  have hsp := hS.space_le
  obtain ⟨catJ, mn, mh, mL, mj, mcat, hspan, htopc, hcell, hcat⟩ := h2q3sCtx_facts hC
  have hn0 : (0 : ℕ) < 5^U.n := by positivity
  have hn02 : (0 : ℕ) < 2^U.n := by positivity
  have hCW : h2Q3SCtxW U.L = 11 + 3*(U.L+1) := rfl
  have hu : u + 12 + U.L + U.L + 1 < lim.space := by
    have : 5^U.n*(U.L+3) ≥ 1 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  have hZ : 2 ≤ (U.n+1)*(U.L+2) :=
    calc 2 = 1*2 := rfl
      _ ≤ _ := Nat.mul_le_mul (Nat.succ_pos U.n) (Nat.le_add_left 2 U.L)
  have hLZ : U.L + 2 ≤ (U.n+1)*(U.L+2) := Nat.le_mul_of_pos_left _ (by omega)
  have hnZ : U.n + 1 ≤ (U.n+1)*(U.L+2) := Nat.le_mul_of_pos_right _ (by omega)
  have e3 : 1000*(U.n+1)*(U.L+2) = 1000*((U.n+1)*(U.L+2)) := by ring
  have rspan : ∀ a, a < 11 + 3*(U.L+1) → ((u+a : ℕ) : ℤ) ∈ r := hspan
  have hcode : ∀ w : Word U.n, ((h2Q3WordCode w : ℕ) : ℤ) ≤ lim.word := fun w => by
    have : h2Q3WordCode w ≤ 5^(U.n+1) := by
      have h1 : 5^U.n ≤ 5^(U.n+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have := h2Q3S_code_lt w
      omega
    exact le_trans (by exact_mod_cast this) w5
  have hz0 : ((0 : ℕ) : ℤ) ≤ lim.word := by omega
  have hone : ((1 : ℕ) : ℤ) ≤ lim.word := by omega
  have hLw : (U.L : ℤ) + 2 ≤ lim.word := by omega
  have hLw3 : (U.L : ℤ) + 3 ≤ lim.word := by omega
  have hjw : (A.j : ℤ) ≤ lim.word := by
    have := A.hj
    push_cast at wL
    omega
  have huw : (u : ℤ) ≤ lim.word := by
    have : u ≤ lim.space := by omega
    exact le_trans (by exact_mod_cast this) hS.space_le
  have hwiw : (wi : ℤ) ≤ lim.word := by
    have : wi ≤ lim.space := by
      have : 5^U.n*(U.L+3) ≥ 1 := Nat.one_le_iff_ne_zero.mpr (by positivity)
      omega
    exact le_trans (by exact_mod_cast this) hS.space_le
  have hnw : (U.n : ℤ) ≤ lim.word := wn1
  have hcnt0 : ∀ d', H2q3sCntAt lim P c0 h2q3sG0 d' U.n := fun d' =>
    h2q3sCntAt_of hS (h2q3sTerm0 hS) w5 w2 wn1 h0
  have hcnt1 : ∀ d', H2q3sCntAt lim P c1 h2q3sG1 d' U.n := fun d' =>
    h2q3sCntAt_of hS (h2q3sTerm1 hS) w5 w2 wn1 h1
  have hcnt3 : ∀ d', H2q3sCntAt lim P c3 h2q3sG3 d' U.n := fun d' =>
    h2q3sCntAt_of hS (h2q3sTerm3 hS) w5 w2 wn1 h3
  have hco : h2Q3WordCode ω < 5^U.n := h2Q3S_code_lt ω
  have hck : h2Q3WordCode k < 5^U.n := h2Q3S_code_lt k
  have hmE : h2Q3Mask (A.erased p) < 2^U.n := h2Q3S_mask_lt _
  have hmw : ((h2Q3Mask (A.erased p) : ℕ) : ℤ) ≤ lim.word := by
    have : h2Q3Mask (A.erased p) ≤ 2^(U.n+1) := by
      have : 2^U.n ≤ 2^(U.n+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    exact le_trans (by exact_mod_cast this) w2
  generalize (U.n+1)*(U.L+2) = Z at hZ hLZ hnZ e3 ⊢
  refine IMeets.of_body hR ?_
  unfold h2q3sKeyBody
  refine IEnds.seq _ (h2q3sPre_iends (σ := ⟨frame [(u : ℤ), (wi : ℤ), (p.val : ℤ), h2Q3SC ω, h2Q3SC k], μ⟩)
    (r := r) (u := u) (n := U.n) (h := U.h) (L := U.L) (j := A.j) (catJ := catJ) hS
    (by simp [frame]) hu (by simpa using mn) (by simpa using mh) (by simpa using mL)
    (by simpa using mj) (by simpa using mcat) (by simpa using rspan 0 (by omega))
    (by simpa using rspan 1 (by omega)) (by simpa using rspan 2 (by omega))
    (by simpa using rspan 3 (by omega)) (by simpa using rspan 4 (by omega))) ?_ (by omega)
  rintro σ1 r1 ⟨f7, f8, f9, f10, f11, f13, kp, mp, hr1⟩
  subst r1
  have kq : ∀ y, y ≤ 6 → σ1.loc y = frame [(u : ℤ), (wi : ℤ), (p.val : ℤ), h2Q3SC ω, h2Q3SC k] y := fun y hy =>
    kp y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have mm1 : σ1.mem = μ := mp
  have f0 : σ1.loc 0 = u := by rw [kq 0 (by norm_num)]; simp [frame]
  have f1 : σ1.loc 1 = wi := by rw [kq 1 (by norm_num)]; simp [frame]
  have f2 : σ1.loc 2 = p.val := by rw [kq 2 (by norm_num)]; simp [frame, h2Q3SC]
  have f3 : σ1.loc 3 = h2Q3WordCode ω := by rw [kq 3 (by norm_num)]; simp [frame, h2Q3SC]
  have f4 : σ1.loc 4 = h2Q3WordCode k := by rw [kq 4 (by norm_num)]; simp [frame, h2Q3SC]
  obtain ⟨pm, pr, ptop⟩ := hcat p
  refine IEnds.seq _ (h2q3sMaskLd_iends (σ := σ1) (r := r) (catJ := catJ) (p := p.val) (L := U.L)
    (m := h2Q3Mask (A.erased p)) hS f11 f2 f9 (by rw [mm1]; exact pm) pr (by omega) hLw) ?_ (by omega)
  rintro σ2 r2 ⟨f12, k2, mm2, hr2⟩
  subst r2
  carry k2 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 13]
  have mm2' : σ2.mem = μ := by rw [mm2, mm1]
  refine IEnds.setSP2b 1 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) (reads_reg rfl)
    (by simp [Expr.cost]; omega) ?_
  intro σ3 f18 k3 mm3
  carry k3 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 13, 12]
  have mm3' : σ3.mem = μ := by rw [mm3, mm2']
  have hc14 := hcnt0 (d+1) μ r (h2Q3WordCode k) 0 (h2Q3Mask (A.erased p)) 0 hck hn0 hmE hn02
  refine IEnds.callVP2b (x := 14) (regs := [4, 13, 12, 13, 7]) (by rw [mm3']; exact hc14)
    (by simp [f4, f13, f12, f7]) ?_ (by omega) (by simp; omega) ?_
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;>
      (rw [abs_of_nonneg (Int.natCast_nonneg _)]; first | assumption | exact hcode _)
  rintro ret μ' r' ⟨hret, hμ, hrr⟩
  subst μ' r'
  intro σ14 g14' k14 mm14
  have f14 := g14'.trans hret
  carry k14 [0, 3, 4, 7, 12, 13, 18]
  have hc15 := hcnt0 (d+1) μ r (h2Q3WordCode ω) 0 (h2Q3Mask (A.erased p)) 0 hco hn0 hmE hn02
  refine IEnds.callVP2b (x := 15) (regs := [3, 13, 12, 13, 7]) (by rw [mm14]; exact hc15)
    (by simp [f3, f13, f12, f7]) ?_ (by omega) (by simp; omega) ?_
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;>
      (rw [abs_of_nonneg (Int.natCast_nonneg _)]; first | assumption | exact hcode _)
  rintro ret μ' r' ⟨hret, hμ, hrr⟩
  subst μ' r'
  intro σ15 g15' k15 mm15
  have f15 := g15'.trans hret
  carry k15 [0, 3, 4, 7, 13, 18, 14]
  have hc16 := hcnt1 (d+1) μ r (h2Q3WordCode k) (h2Q3WordCode ω) 0 0 hck hco hn02 hn02
  refine IEnds.callVP2b (x := 16) (regs := [4, 3, 13, 13, 7]) (by rw [mm15]; exact hc16)
    (by simp [f4, f3, f13, f7]) ?_ (by omega) (by simp; omega) ?_
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;>
      (rw [abs_of_nonneg (Int.natCast_nonneg _)]; first | assumption | exact hcode _)
  rintro ret μ' r' ⟨hret, hμ, hrr⟩
  subst μ' r'
  intro σ16 g16' k16 mm16
  have f16 := g16'.trans hret
  carry k16 [0, 3, 4, 7, 13, 18, 14, 15]
  have hc17 := hcnt3 (d+1) μ r (h2Q3WordCode k) (h2Q3WordCode ω) 0 0 hck hco hn02 hn02
  refine IEnds.callVP2b (x := 17) (regs := [4, 3, 13, 13, 7]) (by rw [mm16]; exact hc17)
    (by simp [f4, f3, f13, f7]) ?_ (by omega) (by simp; omega) ?_
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;>
      (rw [abs_of_nonneg (Int.natCast_nonneg _)]; first | assumption | exact hcode _)
  rintro ret μ' r' ⟨hret, hμ, hrr⟩
  subst μ' r'
  intro σ17 g17' k17 mm17
  have f17 := g17'.trans hret
  carry k17 [0, 13, 18, 14, 15, 16]
  have hc19 := h2q3sSum_imeets (addr := sm) (d := d+1) (u := u) (lo := 0) (a1 := 0) (a2 := 1)
    (n := U.n) (L := U.L) (R := h2q3sExt ρ) (W := h2q3sExt A.w) hS hs (by norm_num) le_rfl wbig hu
    (h2q3sSumData_mk hb hC) mL (by simpa using rspan 2 (by omega))
  refine IEnds.callVP2b (x := 19) (regs := [0, 13, 13, 18])
    (by rw [mm17]; exact hc19) (by simp [f0, f13, f18]) ?_ (by omega)
    (by simp; omega) ?_
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;>
      (rw [abs_of_nonneg (Int.natCast_nonneg _)]; first | assumption | exact hcode _ | exact hmw)
  rintro ret μ' r' ⟨hret, hμ, hrr⟩
  subst μ' r'
  intro σ19 g19' k19 mm19
  have f19 := g19'.trans hret
  carry k19 [13, 14, 15, 16, 17]
  refine (h2q3sAndEq_iends hS [(14, 13), (15, 13), (16, 13), (17, 19)] (σ := σ19) (r := r)).mono
    (by simp [Expr.cost]; omega) ?_
  rintro σ' r' ⟨h0', -, hm, hr'⟩
  subst r'
  refine ⟨?_, ?_, subset_rfl⟩
  · rw [h0']
    have hiff := h2q3sKeyFits_iff (A := A) ρ hb p ω k
    refine if_congr ?_ rfl rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    rw [f14, f13, f15, f16, f17, f19, ← hiff]
    simp only [Nat.cast_inj, Nat.cast_eq_zero]
    try tauto
  · rw [hm, mm19]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP2bPred` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P2b: the part `h2Q3S_p2b_pred`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

/-- The library, relative to the address `a` of its first procedure. -/
def h2q3sPredLib (a : ℕ) : Program :=
  [h2q3sShapedBody (a+5) (a+7) (a+11), h2q3sIncBody (a+5) (a+6) (a+7) (a+12),
   h2q3sEligBody (a+5) (a+9) (a+10) (a+13), h2q3sKeyBody (a+5) (a+6) (a+8) (a+11),
   h2q3sRouteBody (a+5) (a+6) (a+12),
   h2q3sCntBody h2q3sT0, h2q3sCntBody h2q3sT1, h2q3sCntBody h2q3sT2, h2q3sCntBody h2q3sT3,
   h2q3sCntBody h2q3sT5, h2q3sCntBody h2q3sT6, h2q3sSumBody,
   h2q3sShellBody (a+5), h2q3sShellBody (a+9)]

def h2q3sPredPart : H2Q3SPart 5 (fun A => ![A.shaped, A.inc, A.elig, A.keyFits, A.route])
    (fun _ _ => True) (H2Q3SPredSpec 5000) where
  lib := fun A => h2q3sPredLib A.shaped
  len := 14
  hlen := fun _ => rfl
  ent := fun i => i.val
  spec := by
    intro A P base hown hinst _ lim d U Ac ρ μ r u top wi hU hC hB hW htop hwi
    have o0 : A.shaped = base := by simpa using hown 0
    have o1 : A.inc = base + 1 := by simpa using hown 1
    have o2 : A.elig = base + 2 := by simpa using hown 2
    have o3 : A.keyFits = base + 3 := by simpa using hown 3
    have o4 : A.route = base + 4 := by simpa using hown 4
    have hP : ∀ k, k < 14 → P[A.shaped + k]? = (h2q3sPredLib A.shaped)[k]? := by
      intro k hk
      have h := hinst k (by simpa [h2q3sPredLib] using hk)
      rw [← o0] at h
      exact h
    have p0 := hP 0 (by norm_num)
    have p1 := hP 1 (by norm_num)
    have p2 := hP 2 (by norm_num)
    have p3 := hP 3 (by norm_num)
    have p4 := hP 4 (by norm_num)
    have q0 := hP 5 (by norm_num)
    have q1 := hP 6 (by norm_num)
    have q2 := hP 7 (by norm_num)
    have q3 := hP 8 (by norm_num)
    have q5 := hP 9 (by norm_num)
    have q6 := hP 10 (by norm_num)
    have qs := hP 11 (by norm_num)
    have s0 := hP 12 (by norm_num)
    have s5 := hP 13 (by norm_num)
    simp only [h2q3sPredLib, List.getElem?_cons_zero, List.getElem?_cons_succ] at p0 p1 p2 p3 p4 q0 q1 q2 q3 q5 q6 qs s0 s5
    have e1 : A.inc = A.shaped + 1 := by rw [o1, o0]
    have e2 : A.elig = A.shaped + 2 := by rw [o2, o0]
    have e3 : A.keyFits = A.shaped + 3 := by rw [o3, o0]
    have e4 : A.route = A.shaped + 4 := by rw [o4, o0]
    rw [e1, e2, e3, e4]
    refine ⟨fun p ω => ?_, fun q b => ?_, fun p q b ω => ?_, fun p ω k => ?_, fun p q ω => ?_⟩
    · exact h2q3sShaped_imeets hU hC htop hwi hB (by simpa using p0) (by simpa using q0)
        (by simpa using q2) (by simpa using qs) p ω
    · exact h2q3sInc_imeets hU hC hW htop hwi hB (by simpa using p1) (by simpa using q0)
        (by simpa using q1) (by simpa using q2) (by simpa using s0) q b
    · exact h2q3sElig_imeets hU hC hW htop hwi hB (by simpa using p2) (by simpa using q0)
        (by simpa using q5) (by simpa using q6) (by simpa using s5) p q b ω
    · exact h2q3sKey_imeets hU hC htop hwi hB (by simpa using p3) (by simpa using q0)
        (by simpa using q1) (by simpa using q3) (by simpa using qs) p ω k
    · exact h2q3sRoute_imeets hU hC hW htop hwi hB (by simpa using p4) (by simpa using q0)
        (by simpa using q1) (by simpa using s0) p q ω

/-- (P2b, M/L) The five unit predicates. -/
theorem h2Q3S_p2b_pred_done : type_of% @h2Q3S_p2b_pred :=
  ⟨5000, ⟨h2q3sPredPart⟩⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP3Cov` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P3 (`num`): `covHat`

Frame `[K, b, u, i, v, q]`. `v := 2^b`, then `u` times `v := ⌊(v(K-1)+K-1)/K⌋` by `div`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

def h2q3sCovRound (pDiv : ℕ) : Stmt :=
  .call pDiv [v 4 *' (v 0 -' k 1) +' (v 0 -' k 1), v 0, v 1 +' k 2] 5 ;; .set 4 (v 5)

def h2q3sCovPre : Stmt := .set 4 (k 1) ;; Stmt.for 3 (v 1) (.set 4 (v 4 *' k 2))

def h2q3sCovBody (pDiv : ℕ) : Stmt :=
  h2q3sCovPre ;;
  Stmt.for 3 (v 2) (h2q3sCovRound pDiv) ;;
  .set 0 (v 4)

theorem h2q3s_mulUp_cov_eq (v K : ℕ) (hK : 1 ≤ K) :
    Greedy.mulUp v (K-1) K = (v*(K-1)+(K-1))/K := by
  unfold Greedy.mulUp
  have : v*(K-1)+K-1 = v*(K-1)+(K-1) := by omega
  rw [this]

theorem h2q3s_mulUp_le (v K : ℕ) (hK : 1 ≤ K) : Greedy.mulUp v (K-1) K ≤ v := by
  rw [h2q3s_mulUp_cov_eq v K hK]
  apply Nat.lt_succ_iff.mp
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  obtain ⟨k, rfl⟩ : ∃ k, K = k+1 := ⟨K-1, by omega⟩
  simp only [Nat.add_sub_cancel]
  nlinarith

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3sCovPow_iends {σ : State} {r : Set ℤ} {K b u : ℕ} (hS : Std lim)
    (hw : (((2^b : ℕ)) : ℤ) ≤ lim.word) (hb : (b : ℤ) ≤ lim.word)
    (l0 : σ.loc 0 = K) (l1 : σ.loc 1 = b) (l2 : σ.loc 2 = u) :
    IEnds lim P d h2q3sCovPre σ r (12*b+8)
      fun σ' r' => σ'.loc 4 = ((2^b : ℕ) : ℤ) ∧ σ'.loc 0 = K ∧ σ'.loc 1 = b ∧ σ'.loc 2 = u ∧
        σ'.mem = σ.mem ∧ r' = r := by
  have h100 := hS.const_le
  unfold h2q3sCovPre
  refine IEnds.setAtThen' 1 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) (reads_reg rfl)
    (by simp [Expr.cost] <;> omega) ?_
  refine IEnds.mono (T := 12*b+6) ?_ (by simp [Expr.cost] <;> omega) (fun _ _ h => h)
  refine IEnds.for (i := 3) (hi := v 1)
    (fun j σ' r' => σ'.loc 0 = K ∧ σ'.loc 1 = b ∧ σ'.loc 2 = u ∧ σ'.loc 4 = ((2^j : ℕ) : ℤ) ∧
      σ'.mem = σ.mem ∧ r' = r) b 4 ⟨by simpa using l0, by simpa using l1, by simpa using l2,
      by simp, rfl, rfl⟩ ?_ ?_ ?_ hb (by simp [Expr.cost] <;> omega)
  · rintro j σ' r' hj hc ⟨a0, a1, a2, a4, am, rfl⟩
    have h5 : 2^(j+1) ≤ 2^b := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h5w : ((2^(j+1) : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h5) hw
    have hsafe : (v 4 *' k 2).Safe lim σ' := by
      simp only [Expr.Safe, Expr.val, Op.eval, a4]
      refine ⟨trivial, by omega, ?_⟩
      have : ((2^j : ℕ) : ℤ) * ((2 : ℕ) : ℤ) = ((2^(j+1) : ℕ) : ℤ) := by push_cast; ring
      rw [this, abs_of_nonneg (Int.natCast_nonneg _)]; exact h5w
    refine IEnds.set hsafe (reads_reg rfl) (by simp [Expr.cost]) ?_
    refine ⟨by simp [hc], by simp [a0], by simp [a1], by simp [a2], ?_, by simpa using am, rfl⟩
    simp [Expr.val, Op.eval, a4, pow_succ]
  · rintro σ' r' hc ⟨a0, a1, a2, a4, am, rfl⟩
    exact ⟨a4, a0, a1, a2, am, rfl⟩
  · rintro j σ' r' hj hc ⟨a0, a1, a2, -, am, rfl⟩
    exact ⟨trivial, by simpa [Expr.val] using a1, reads_reg rfl⟩

/-- The `j`-th iterate of the fixed-point decay. -/
def h2q3sCovIt (K b j : ℕ) : ℕ := (fun v => Greedy.mulUp v (K-1) K)^[j] (2^b)

theorem h2q3sCovIt_le (K b : ℕ) (hK : 1 ≤ K) : ∀ j, h2q3sCovIt K b j ≤ 2^b := by
  intro j
  induction j with
  | zero => simp [h2q3sCovIt]
  | succ j ih =>
    unfold h2q3sCovIt at *
    rw [Function.iterate_succ_apply']
    exact (h2q3s_mulUp_le _ K hK).trans ih

theorem h2q3sCovLoop_iends {σ : State} {r : Set ℤ} {K b u pDiv : ℕ} (hS : Std lim) (hK : 1 ≤ K)
    (hP : P[pDiv]? = some h2q3sDivBody) (hd : d < lim.depth)
    (hw : (((2^(b+3)*(K+2)+u : ℕ)) : ℤ) ≤ lim.word)
    (l0 : σ.loc 0 = K) (l1 : σ.loc 1 = b) (l2 : σ.loc 2 = u) (l4 : σ.loc 4 = ((2^b : ℕ) : ℤ)) :
    IEnds lim P d (Stmt.for 3 (v 2) (h2q3sCovRound pDiv)) σ r (u*(40*b+148)+6) fun σ' r' =>
      σ'.loc 4 = ((h2q3sCovIt K b u : ℕ) : ℤ) ∧ σ'.mem = σ.mem ∧ r' = r := by
  have h100 := hS.const_le
  have hb2 : 2^(b+2) ≥ 1 := Nat.one_le_two_pow
  have hKw : K*2^(b+2)*2 ≤ 2^(b+3)*(K+2) := by
    have : 2^(b+3) = 2^(b+2)*2 := by ring
    rw [this]; nlinarith
  have hWw : ((2*(K*2^(b+2)) : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (by nlinarith [hKw] : 2*(K*2^(b+2)) ≤ 2^(b+3)*(K+2)+u)) hw
  have hbw : (b : ℤ) + 2 ≤ lim.word := by
    have h1 : b+2 < 2^(b+2) := Nat.lt_two_pow_self
    have h2 : 2^(b+2) ≤ 2^(b+3)*(K+2) := by
      have : 2^(b+3) = 2^(b+2)*2 := by ring
      rw [this]; nlinarith
    have h3 : ((b+2 : ℕ) : ℤ) ≤ lim.word :=
      le_trans (by exact_mod_cast (by omega : b+2 ≤ 2^(b+3)*(K+2)+u)) hw
    push_cast at h3; exact h3
  have huw : (u : ℤ) ≤ lim.word := by
    have : ((u : ℕ) : ℤ) ≤ ((2^(b+3)*(K+2)+u : ℕ) : ℤ) := by exact_mod_cast Nat.le_add_left _ _
    exact le_trans this hw
  refine IEnds.for (i := 3) (hi := v 2)
    (fun j σ' r' => σ'.loc 0 = K ∧ σ'.loc 1 = b ∧ σ'.loc 2 = u ∧
      σ'.loc 4 = ((h2q3sCovIt K b j : ℕ) : ℤ) ∧ σ'.mem = σ.mem ∧ r' = r) u (40*b+140)
    ⟨by simpa using l0, by simpa using l1, by simpa using l2, by simpa [h2q3sCovIt] using l4,
      rfl, rfl⟩ ?_ ?_ ?_ huw (by simp [Expr.cost] <;> nlinarith)
  · rintro j σ' r' hj hc ⟨a0, a1, a2, a4, am, rfl⟩
    have hle := h2q3sCovIt_le K b hK j
    set vc := h2q3sCovIt K b j with hvc
    have hN : vc*(K-1)+(K-1) < K*2^(b+2) := by
      obtain ⟨k0, rfl⟩ : ∃ k0, K = k0+1 := ⟨K-1, by omega⟩
      simp only [Nat.add_sub_cancel]
      have h4 : 2^(b+2) = 2^b*4 := by ring
      rw [h4]
      nlinarith [Nat.one_le_two_pow (n := b)]
    have hNw : ((vc*(K-1)+(K-1) : ℕ) : ℤ) ≤ lim.word := by
      have h1 : ((vc*(K-1)+(K-1) : ℕ) : ℤ) ≤ ((K*2^(b+2) : ℕ) : ℤ) := by exact_mod_cast hN.le
      have h2 : ((K*2^(b+2) : ℕ) : ℤ) ≤ ((2*(K*2^(b+2)) : ℕ) : ℤ) := by
        exact_mod_cast (by omega : K*2^(b+2) ≤ 2*(K*2^(b+2)))
      exact h1.trans (h2.trans hWw)
    have hKw0 : (K : ℤ) ≤ lim.word := by
      have h2 : ((K : ℕ) : ℤ) ≤ ((2*(K*2^(b+2)) : ℕ) : ℤ) := by
        exact_mod_cast (by nlinarith [Nat.one_le_two_pow (n := b+2)] : K ≤ 2*(K*2^(b+2)))
      exact h2.trans hWw
    have hcast : (((vc*(K-1)+(K-1) : ℕ)) : ℤ) = σ'.loc 4 * (σ'.loc 0 - 1) + (σ'.loc 0 - 1) := by
      rw [a4, a0]; push_cast [Nat.cast_sub hK]; ring
    have hdiv : IMeets lim P pDiv (d+1) [((vc*(K-1)+(K-1) : ℕ) : ℤ), (K : ℤ), ((b+2 : ℕ) : ℤ)]
        σ'.mem r' (40*(b+2+1)) (fun ret μ' r'' => ret = (((vc*(K-1)+(K-1))/K : ℕ) : ℤ) ∧
          μ' = σ'.mem ∧ r'' = r') := by
      refine ⟨_, hP, ?_⟩
      refine (h2q3sDiv_iends (P := P) (d := d+1) (σ := ⟨frame [((vc*(K-1)+(K-1) : ℕ) : ℤ), (K : ℤ),
        ((b+2 : ℕ) : ℤ)], σ'.mem⟩) (r := r') (N := vc*(K-1)+(K-1)) (D := K) (m := b+2) hS hK hN hWw
        (by push_cast; linarith) (by simp [frame]) (by simp [frame]) (by simp [frame])).mono le_rfl ?_
      rintro σ1 r1 ⟨h1, h2, h3⟩
      exact ⟨h1, h2, h3⟩
    have hp1 : σ'.loc 4 * ((K-1 : ℕ) : ℤ) = ((vc*(K-1) : ℕ) : ℤ) := by
      rw [a4]; push_cast; ring
    have hp2 : σ'.loc 0 - 1 = ((K-1 : ℕ) : ℤ) := by rw [a0]; push_cast [Nat.cast_sub hK]; ring
    have hle1 : ((vc*(K-1) : ℕ) : ℤ) ≤ lim.word := by
      refine le_trans ?_ hNw; exact_mod_cast Nat.le_add_right _ _
    have hle2 : ((K-1 : ℕ) : ℤ) ≤ lim.word := by
      refine le_trans ?_ hNw; exact_mod_cast Nat.le_add_left _ _
    have hbw' : ((b+2 : ℕ) : ℤ) ≤ lim.word := by push_cast; exact hbw
    unfold h2q3sCovRound
    refine IEnds.seq (40*b+135) (Q₁ := fun σ1 r1 =>
      σ1.loc 5 = (((vc*(K-1)+(K-1))/K : ℕ) : ℤ) ∧ (∀ y, y ≠ 5 → σ1.loc y = σ'.loc y) ∧
        σ1.mem = σ'.mem ∧ r1 = r') ?_ ?_ (by omega)
    · refine IEnds.call (x := 5) hdiv ?_ ?_ ?_ hd (by simp [Expr.cost]; omega) ?_
      · intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl
        · simp only [Expr.Safe, Expr.val, Op.eval, Nat.cast_one, hp1, hp2]
          refine ⟨⟨trivial, ⟨trivial, by omega, ?_⟩, ?_⟩, ⟨trivial, by omega, ?_⟩, ?_⟩
          all_goals first
            | (rw [abs_of_nonneg (by positivity)]; assumption)
            | (rw [← Nat.cast_add, abs_of_nonneg (by positivity)]; exact hNw)
        · trivial
        · simp only [Expr.Safe, Expr.val, Op.eval, a1]
          refine ⟨trivial, by omega, ?_⟩
          rw [abs_of_nonneg (by positivity)]; push_cast at hbw' ⊢; linarith
      · simp only [List.map_cons, List.map_nil, Expr.val, Op.eval, Nat.cast_one, hp1, hp2, a0, a1]
        push_cast [Nat.cast_sub hK]
        rw [a4]
      · intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl <;> exact reads_reg rfl
      · intro ret μ' r'' ⟨h1, h2, h3⟩
        refine ⟨by simp [h1], fun y hy => by simp [Function.update_apply, hy], by simpa using h2, h3⟩
    · rintro σ1 r1 ⟨q1, k1, m1, rfl⟩
      refine IEnds.set (by simp [Expr.Safe]) (reads_reg rfl) (by simp [Expr.cost]) ?_
      have hit : h2q3sCovIt K b (j+1) = (vc*(K-1)+(K-1))/K := by
        rw [hvc]; unfold h2q3sCovIt
        rw [Function.iterate_succ_apply', h2q3s_mulUp_cov_eq _ K hK]
      refine ⟨by simp [k1 3 (by omega), hc], by simp [k1 0 (by omega), a0],
        by simp [k1 1 (by omega), a1], by simp [k1 2 (by omega), a2], ?_, by simp [m1, am], rfl⟩
      simp [Expr.val, q1, hit]
  · rintro σ' r' hc ⟨a0, a1, a2, a4, am, rfl⟩
    exact ⟨a4, am, rfl⟩
  · rintro j σ' r' hj hc ⟨a0, a1, a2, -, am, rfl⟩
    exact ⟨trivial, by simpa [Expr.val] using a2, reads_reg rfl⟩


theorem h2q3sCovBody_iends {σ : State} {r : Set ℤ} {K b u pDiv : ℕ} (hS : Std lim) (hK : 1 ≤ K)
    (hP : P[pDiv]? = some h2q3sDivBody) (hd : d < lim.depth)
    (hw : (((2^(b+3)*(K+2)+u : ℕ)) : ℤ) ≤ lim.word)
    (l0 : σ.loc 0 = K) (l1 : σ.loc 1 = b) (l2 : σ.loc 2 = u) :
    IEnds lim P d (h2q3sCovBody pDiv) σ r (200*((u+1)*(b+1))) fun σ' r' =>
      σ'.loc 0 = ((Greedy.covHat K b u : ℕ) : ℤ) ∧ σ'.mem = σ.mem ∧ r' = r := by
  have h100 := hS.const_le
  have h2b : 2^b ≤ 2^(b+3)*(K+2)+u := by
    have : 2^(b+3) = 2^b*8 := by ring
    rw [this]; nlinarith [Nat.one_le_two_pow (n := b)]
  have hbl : b ≤ 2^b := (Nat.lt_two_pow_self).le
  have hw2 : (((2^b : ℕ)) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h2b) hw
  have hb : (b : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hbl) hw2
  have e1 : 200*((u+1)*(b+1)) = 200*(u*b)+200*u+200*b+200 := by ring
  have e2 : u*(40*b+148)+6 = 40*(u*b)+148*u+6 := by ring
  unfold h2q3sCovBody
  refine IEnds.seq (12*b+8) (h2q3sCovPow_iends hS hw2 hb l0 l1 l2) ?_ (by omega)
  rintro σ1 r1 ⟨b4, b0, b1, b2, bm, rfl⟩
  refine IEnds.seq (u*(40*b+148)+6) (h2q3sCovLoop_iends (σ := σ1) hS hK hP hd hw b0 b1 b2 b4) ?_
    (by omega)
  rintro σ2 r2 ⟨c4, cm, rfl⟩
  refine IEnds.set (by simp [Expr.Safe]) (reads_reg rfl) (by simp [Expr.cost] <;> omega) ?_
  refine ⟨by simp [Expr.val, c4, h2q3sCovIt, Greedy.covHat], by simp [cm, bm], rfl⟩


end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP3CapMath` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P3 (`num`): the arithmetic of `powF` and `capHat`
-/

namespace APSPResearch
namespace Frontier

open APSPResearch.Mix

noncomputable section

theorem h2q3s_mulUp_pow_eq (v K : ℕ) (hK : 1 ≤ K) :
    Greedy.mulUp v (K+1) K = (v*(K+1)+(K-1))/K := by
  unfold Greedy.mulUp
  congr 1
  omega

theorem h2q3s_shrUp_one (v : ℕ) : Greedy.shrUp v 1 = (v+1)/2 := by
  unfold Greedy.shrUp; norm_num

/-- `m' = ⌈m (K+1)/K⌉ ≤ 2m` for `m ≥ 1`. -/
theorem h2q3s_mp_le (m K : ℕ) (hm : 1 ≤ m) (hK : 1 ≤ K) : (m*(K+1)+(K-1))/K ≤ 2*m := by
  apply Nat.div_le_of_le_mul
  obtain ⟨k0, rfl⟩ : ∃ k0, K = k0+1 := ⟨K-1, by omega⟩
  simp only [Nat.add_sub_cancel]
  obtain ⟨m0, rfl⟩ : ∃ m0, m = m0+1 := ⟨m-1, by omega⟩
  nlinarith

theorem h2q3s_powF_step (K b j : ℕ) (hK : 1 ≤ K) :
    Greedy.powF K b (j+1) =
      if 2^(b+1) ≤ ((Greedy.powF K b j).1*(K+1)+(K-1))/K then
        ((((Greedy.powF K b j).1*(K+1)+(K-1))/K+1)/2, (Greedy.powF K b j).2+1)
      else (((Greedy.powF K b j).1*(K+1)+(K-1))/K, (Greedy.powF K b j).2) := by
  show (let me := Greedy.powF K b j
        let m' := Greedy.mulUp me.1 (K+1) K
        if 2^(b+1) ≤ m' then (Greedy.shrUp m' 1, me.2+1) else (m', me.2)) = _
  simp only [h2q3s_mulUp_pow_eq _ K hK, h2q3s_shrUp_one]

theorem h2q3s_powF_bd (K b : ℕ) (hK : 1 ≤ K) :
    ∀ j, 2^b ≤ (Greedy.powF K b j).1 ∧ (Greedy.powF K b j).1 < 2^(b+1) := by
  intro j
  induction j with
  | zero => simp [Greedy.powF, pow_succ]
  | succ j ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [h2q3s_powF_step K b j hK]
    have hpos : 1 ≤ (Greedy.powF K b j).1 := le_trans Nat.one_le_two_pow h1
    have hle := h2q3s_mp_le _ K hpos hK
    have hge : (Greedy.powF K b j).1 ≤ ((Greedy.powF K b j).1*(K+1)+(K-1))/K := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      nlinarith
    split_ifs with hbig
    · have hp : 2^(b+1) = 2^b*2 := by ring
      have hq : 2^(b+2) = 2^(b+1)*2 := by ring
      constructor <;> omega
    · constructor
      · omega
      · omega

theorem h2q3s_powF_e_le (K b : ℕ) (hK : 1 ≤ K) : ∀ j, (Greedy.powF K b j).2 ≤ j := by
  intro j
  induction j with
  | zero => simp [Greedy.powF]
  | succ j ih =>
    rw [h2q3s_powF_step K b j hK]
    split_ifs <;> simp <;> omega


theorem h2q3s_ceil_one (m D : ℕ) (hm : 1 ≤ m) (hD : m ≤ D) : (m+D-1)/D = 1 := by
  apply Nat.div_eq_of_lt_le <;> omega

theorem h2q3s_ceil_le (m b s : ℕ) (hm : m < 2^(b+1)) (hs : 1 ≤ s) :
    (m+2^s-1)/2^s ≤ 2^b := by
  have h2 : 2 ≤ 2^s := by
    calc 2 = 2^1 := by norm_num
      _ ≤ 2^s := Nat.pow_le_pow_right (by norm_num) hs
  have hp : 2^(b+1) = 2^b*2 := by ring
  have h3 : 2^b*2 ≤ 2^b*2^s := Nat.mul_le_mul_left _ h2
  have h4 := mul_comm (2^s) (2^b)
  rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
  omega

theorem h2q3s_cap_eq (K b X u t : ℕ) (hK : 1 ≤ K) (ht : ¬ t ≤ X + (Greedy.powF K b u).2) :
    Greedy.capHat K b X u t =
      ((Greedy.powF K b u).1 + 2^(min (t-(X+(Greedy.powF K b u).2)) (b+2)) - 1) /
        2^(min (t-(X+(Greedy.powF K b u).2)) (b+2)) := by
  obtain ⟨h1, h2⟩ := h2q3s_powF_bd K b hK u
  unfold Greedy.capHat
  rw [if_neg ht]
  set m := (Greedy.powF K b u).1
  set e := (Greedy.powF K b u).2
  have hm1 : 1 ≤ m := le_trans Nat.one_le_two_pow h1
  have hs : 1 ≤ t - (X+e) := by omega
  unfold Greedy.shrUp
  by_cases hsb : t - (X+e) ≤ b+2
  · rw [min_eq_left hsb]
    exact min_eq_right (h2q3s_ceil_le m b _ h2 hs)
  · have hmin : min (t-(X+e)) (b+2) = b+2 := min_eq_right (by omega)
    rw [hmin]
    have hp : 2^(b+2) = 2^(b+1)*2 := by ring
    have hbs : 2^(b+2) ≤ 2^(t-(X+e)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e1 : (m + 2^(b+2) - 1)/2^(b+2) = 1 := h2q3s_ceil_one (m + 0) (2^(b+2)) hm1 (by omega)
    have e2 : (m + 2^(t-(X+e)) - 1)/2^(t-(X+e)) = 1 :=
      h2q3s_ceil_one m (2^(t-(X+e))) hm1 (by omega)
    rw [e1, e2]
    exact min_eq_right Nat.one_le_two_pow


end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP3bMath` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P3b (`consts`): the pure arithmetic

The counts of `UnitAct` as folds over `range (L+1)` of natural-number functions, and the size
bounds that keep every intermediate value in a word.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

/-! ## Shell data as functions on `ℕ` -/

/-- The size of shell `i` from the sizes. -/
def h2q3bSh (h L : ℕ) (Sz : ℕ → ℕ) (i : ℕ) : ℕ := if i < L then Sz (i+1) - Sz i else h - Sz L

/-- The profile as a function on `ℕ`. -/
def h2q3bRf {U : UnitSpec} (ρ : Fin (U.L+1) → ℕ) (i : ℕ) : ℕ :=
  if h : i < U.L+1 then ρ ⟨i, h⟩ else 0

/-- The owner additions as a function on `ℕ`. -/
def h2q3bWf {U : UnitSpec} (A : UnitAct U) (i : ℕ) : ℕ :=
  if h : i < U.L+1 then A.w ⟨i, h⟩ else 0

/-- Visible terms. -/
def h2q3bTP (j : ℕ) (Sh Rf : ℕ → ℕ) (i : ℕ) : ℕ := if j ≤ i then Sh i - Rf i else 0
def h2q3bTE (j : ℕ) (Sh Rf Wf : ℕ → ℕ) (i : ℕ) : ℕ :=
  if j ≤ i then (Sh i - Rf i).choose (Wf i) else 1
def h2q3bTC (j : ℕ) (Sh Rf Wf : ℕ → ℕ) (i : ℕ) : ℕ :=
  if j ≤ i then (Sh i).choose (Rf i + Wf i) else 1
def h2q3bTS (j : ℕ) (Rf Wf : ℕ → ℕ) (i : ℕ) : ℕ := if j ≤ i then Rf i + Wf i else 0

theorem h2q3bSh_shellSize (U : UnitSpec) (d : Fin (U.L+1)) :
    U.shellSize d = h2q3bSh U.h U.L U.sizes d.val := rfl

/-- The shells add up to `h`. -/
theorem h2q3bSh_sum (h L : ℕ) (Sz : ℕ → ℕ) (h0 : Sz 0 = 0) (hm : Monotone Sz) (hL : Sz L ≤ h) :
    ∑ i ∈ Finset.range (L+1), h2q3bSh h L Sz i = h := by
  have key : ∀ m, m ≤ L → ∑ i ∈ Finset.range m, h2q3bSh h L Sz i = Sz m := by
    intro m
    induction m with
    | zero => intro _; simp [h0]
    | succ m ih =>
      intro hm'
      rw [Finset.sum_range_succ, ih (by omega)]
      have : h2q3bSh h L Sz m = Sz (m+1) - Sz m := by unfold h2q3bSh; rw [if_pos (by omega)]
      rw [this]
      have := hm (show m ≤ m+1 by omega)
      omega
  rw [Finset.sum_range_succ, key L le_rfl]
  have : h2q3bSh h L Sz L = h - Sz L := by unfold h2q3bSh; rw [if_neg (lt_irrefl _)]
  rw [this]; omega

theorem h2q3bSh_le (h L : ℕ) (Sz : ℕ → ℕ) (h0 : Sz 0 = 0) (hm : Monotone Sz) (hL : Sz L ≤ h)
    (i : ℕ) (hi : i < L+1) : h2q3bSh h L Sz i ≤ h := by
  have hs := h2q3bSh_sum h L Sz h0 hm hL
  exact (Finset.single_le_sum (f := h2q3bSh h L Sz) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr hi)).trans_eq hs

/-! ## The counts as folds -/

section Fold

variable {U : UnitSpec} (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ)

theorem h2q3b_wsum : A.wsum = ∑ i ∈ Finset.range (U.L+1), h2q3bWf A i := by
  unfold UnitAct.wsum
  rw [← Fin.sum_univ_eq_sum_range (fun i => h2q3bWf A i)]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp [h2q3bWf, d.isLt]

theorem h2q3b_pout : A.pout ρ = ∑ i ∈ Finset.range (U.L+1),
    h2q3bTP A.j (h2q3bSh U.h U.L U.sizes) (h2q3bRf ρ) i := by
  unfold UnitAct.pout
  rw [← Fin.sum_univ_eq_sum_range (fun i => h2q3bTP A.j (h2q3bSh U.h U.L U.sizes) (h2q3bRf ρ) i)]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp [h2q3bTP, h2q3bRf, d.isLt, h2q3bSh_shellSize]

theorem h2q3b_elig : A.eligCount ρ =
    (∏ i ∈ Finset.range (U.L+1), h2q3bTE A.j (h2q3bSh U.h U.L U.sizes) (h2q3bRf ρ)
      (h2q3bWf A) i) * 4^(∑ i ∈ Finset.range (U.L+1), h2q3bWf A i) := by
  unfold UnitAct.eligCount
  rw [h2q3b_wsum]
  congr 1
  rw [← Fin.prod_univ_eq_prod_range (fun i => h2q3bTE A.j (h2q3bSh U.h U.L U.sizes)
    (h2q3bRf ρ) (h2q3bWf A) i)]
  refine Finset.prod_congr rfl fun d _ => ?_
  simp [h2q3bTE, h2q3bRf, h2q3bWf, d.isLt, h2q3bSh_shellSize]

theorem h2q3b_above : A.aboveCount ρ =
    (∑ i ∈ Finset.range (U.L+1), h2q3bTP A.j (h2q3bSh U.h U.L U.sizes) (h2q3bRf ρ) i).choose
      (∑ i ∈ Finset.range (U.L+1), h2q3bWf A i) *
    4^(∑ i ∈ Finset.range (U.L+1), h2q3bWf A i) := by
  unfold UnitAct.aboveCount
  rw [h2q3b_wsum, h2q3b_pout]

theorem h2q3b_compat : A.compatCount ρ =
    (∏ i ∈ Finset.range (U.L+1), h2q3bTC A.j (h2q3bSh U.h U.L U.sizes) (h2q3bRf ρ)
      (h2q3bWf A) i) *
    4^(∑ i ∈ Finset.range (U.L+1), h2q3bTS A.j (h2q3bRf ρ) (h2q3bWf A) i) := by
  unfold UnitAct.compatCount
  congr 1
  · rw [← Fin.prod_univ_eq_prod_range (fun i => h2q3bTC A.j (h2q3bSh U.h U.L U.sizes)
      (h2q3bRf ρ) (h2q3bWf A) i)]
    refine Finset.prod_congr rfl fun d _ => ?_
    simp [h2q3bTC, h2q3bRf, h2q3bWf, d.isLt, h2q3bSh_shellSize]
  · congr 1
    rw [← Fin.sum_univ_eq_sum_range (fun i => h2q3bTS A.j (h2q3bRf ρ) (h2q3bWf A) i)]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp [h2q3bTS, h2q3bRf, h2q3bWf, d.isLt]

theorem h2q3bWf_lt (j : ℕ) (hw : ∀ d : Fin (U.L+1), d.val < A.j → A.w d = 0) (i : ℕ)
    (hi : i < A.j) : h2q3bWf A i = 0 := by
  unfold h2q3bWf
  split_ifs with h
  · exact hw ⟨i, h⟩ hi
  · rfl

end Fold

/-! ## Bounds on the folds -/

section Bounds

variable (j L h : ℕ) (Sh Rf Wf : ℕ → ℕ)

theorem h2q3bTP_le (i : ℕ) : h2q3bTP j Sh Rf i ≤ Sh i := by
  unfold h2q3bTP; split_ifs <;> omega

theorem h2q3bTE_le (i : ℕ) : h2q3bTE j Sh Rf Wf i ≤ 2^(Sh i) := by
  unfold h2q3bTE
  split_ifs
  · exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  · exact Nat.one_le_two_pow

theorem h2q3bTC_le (i : ℕ) : h2q3bTC j Sh Rf Wf i ≤ 2^(Sh i) := by
  unfold h2q3bTC
  split_ifs
  · exact Nat.choose_le_two_pow _ _
  · exact Nat.one_le_two_pow

theorem h2q3bSum_prefix (T : ℕ → ℕ) (m k : ℕ) (hk : k ≤ m) :
    ∑ i ∈ Finset.range k, T i ≤ ∑ i ∈ Finset.range m, T i :=
  Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr hk)

/-- A prefix product of binomial terms is at most `2^h`. -/
theorem h2q3bProd_le (T : ℕ → ℕ) (hT : ∀ i, T i ≤ 2^(Sh i))
    (hsum : ∑ i ∈ Finset.range (L+1), Sh i = h) (k : ℕ) (hk : k ≤ L+1) :
    ∏ i ∈ Finset.range k, T i ≤ 2^h := by
  calc ∏ i ∈ Finset.range k, T i ≤ ∏ i ∈ Finset.range k, 2^(Sh i) :=
        Finset.prod_le_prod' (fun i _ => hT i)
    _ = 2^(∑ i ∈ Finset.range k, Sh i) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ 2^h := Nat.pow_le_pow_right (by norm_num) (hsum ▸ h2q3bSum_prefix Sh (L+1) k hk)

/-- A prefix sum of visible terms is at most `h`. -/
theorem h2q3bSumP_le (T : ℕ → ℕ) (hT : ∀ i, T i ≤ Sh i)
    (hsum : ∑ i ∈ Finset.range (L+1), Sh i = h) (k : ℕ) (hk : k ≤ L+1) :
    ∑ i ∈ Finset.range k, T i ≤ h := by
  calc ∑ i ∈ Finset.range k, T i ≤ ∑ i ∈ Finset.range k, Sh i := Finset.sum_le_sum fun i _ => hT i
    _ ≤ h := hsum ▸ h2q3bSum_prefix Sh (L+1) k hk

/-- A nonzero product of binomials has every factor nonzero, so `w ≤ s - ρ` on visible shells. -/
theorem h2q3bTE_pos {i : ℕ} (hi : j ≤ i) (hne : h2q3bTE j Sh Rf Wf i ≠ 0) :
    Wf i ≤ Sh i - Rf i := by
  unfold h2q3bTE at hne
  rw [if_pos hi] at hne
  by_contra hlt
  exact hne (Nat.choose_eq_zero_of_lt (by omega))

theorem h2q3bTC_pos {i : ℕ} (hi : j ≤ i) (hne : h2q3bTC j Sh Rf Wf i ≠ 0) :
    Rf i + Wf i ≤ Sh i := by
  unfold h2q3bTC at hne
  rw [if_pos hi] at hne
  by_contra hlt
  exact hne (Nat.choose_eq_zero_of_lt (by omega))

/-- If the product of the `E` terms is nonzero, `Σ w ≤ h`. -/
theorem h2q3bWsum_le_of_E (hW0 : ∀ i, i < j → Wf i = 0)
    (hsum : ∑ i ∈ Finset.range (L+1), Sh i = h)
    (hne : ∏ i ∈ Finset.range (L+1), h2q3bTE j Sh Rf Wf i ≠ 0) :
    ∑ i ∈ Finset.range (L+1), Wf i ≤ h := by
  have hall : ∀ i ∈ Finset.range (L+1), h2q3bTE j Sh Rf Wf i ≠ 0 := fun i hi h0 =>
    hne (Finset.prod_eq_zero hi h0)
  calc ∑ i ∈ Finset.range (L+1), Wf i ≤ ∑ i ∈ Finset.range (L+1), Sh i := by
        refine Finset.sum_le_sum fun i hi => ?_
        by_cases hij : j ≤ i
        · have := h2q3bTE_pos j Sh Rf Wf hij (hall i hi); omega
        · rw [hW0 i (by omega)]; exact Nat.zero_le _
    _ = h := hsum

theorem h2q3bSrw_le_of_C (hsum : ∑ i ∈ Finset.range (L+1), Sh i = h)
    (hne : ∏ i ∈ Finset.range (L+1), h2q3bTC j Sh Rf Wf i ≠ 0) :
    ∑ i ∈ Finset.range (L+1), h2q3bTS j Rf Wf i ≤ h := by
  have hall : ∀ i ∈ Finset.range (L+1), h2q3bTC j Sh Rf Wf i ≠ 0 := fun i hi h0 =>
    hne (Finset.prod_eq_zero hi h0)
  calc ∑ i ∈ Finset.range (L+1), h2q3bTS j Rf Wf i ≤ ∑ i ∈ Finset.range (L+1), Sh i := by
        refine Finset.sum_le_sum fun i hi => ?_
        unfold h2q3bTS
        split_ifs with hij
        · exact h2q3bTC_pos j Sh Rf Wf hij (hall i hi)
        · exact Nat.zero_le _
    _ = h := hsum

end Bounds

/-! ## Word bounds -/

/-- `n+1 ≤ 2^n`. -/
theorem h2q3b_succ_le_pow (n : ℕ) : n+1 ≤ 2^n := Nat.succ_le_of_lt Nat.lt_two_pow_self

theorem h2q3b_eight_le (n : ℕ) : 8^n ≤ (n+2)^8*2^(14*n+10) := by
  have : 8^n = 2^(3*n) := by rw [pow_mul]; norm_num
  rw [this]
  calc 2^(3*n) ≤ 2^(14*n+10) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = 1*2^(14*n+10) := (one_mul _).symm
    _ ≤ (n+2)^8*2^(14*n+10) := Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ (by omega))

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP3bNum` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P3b (`consts`): the size bounds of the final terms
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

theorem h2q3bNum_mul4 {a b h : ℕ} (ha : a ≤ 2^h) (hb : b ≤ h) : a*4^b ≤ 8^h := by
  have h1 : 4^b ≤ 4^h := Nat.pow_le_pow_right (by norm_num) hb
  have h2 : 8^h = 2^h*4^h := by rw [← mul_pow]; norm_num
  rw [h2]; exact Nat.mul_le_mul ha h1

theorem h2q3bNum_eight_le (h n : ℕ) (hn : h ≤ n) : 8^h ≤ 8^n := Nat.pow_le_pow_right (by norm_num) hn

/-- `8^n ≤ Λ · 2^(14n+10)`, the word bound. -/
theorem h2q3bNum_word8 (n L : ℕ) : 8^n ≤ (n+2)^(L+8)*2^(14*n+10) := by
  have : 8^n = 2^(3*n) := by rw [pow_mul]; norm_num
  rw [this]
  calc 2^(3*n) ≤ 2^(14*n+10) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = 1*2^(14*n+10) := (one_mul _).symm
    _ ≤ (n+2)^(L+8)*2^(14*n+10) := Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ (by omega))

/-- `Λ ≤ 2^((n+1)(L+8))`. -/
theorem h2q3bNum_lam_le (n L : ℕ) : (n+2)^(L+8) ≤ 2^((n+1)*(L+8)) := by
  have h1 : n+2 ≤ 2^(n+1) := by
    have := Nat.lt_two_pow_self (n := n+1); omega
  calc (n+2)^(L+8) ≤ (2^(n+1))^(L+8) := Nat.pow_le_pow_left h1 _
    _ = 2^((n+1)*(L+8)) := by rw [← pow_mul]

/-- The numerator of `tK`/`tR` is below `2^M`. -/
theorem h2q3bNum_num_lt (n L X : ℕ) (hX : X ≤ 2*8^n) :
    (n+2)^(L+8)*X < 2^((n+1)*(L+8)+3*n+2) := by
  have h1 := h2q3bNum_lam_le n L
  have h8 : 8^n = 2^(3*n) := by rw [pow_mul]; norm_num
  have h2 : (n+2)^(L+8)*X ≤ 2^((n+1)*(L+8)) * (2*2^(3*n)) := by
    rw [h8] at hX; exact Nat.mul_le_mul h1 hX
  have h3 : 2^((n+1)*(L+8)) * (2*2^(3*n)) = 2^((n+1)*(L+8)+3*n+1) := by
    rw [pow_add, pow_add, pow_succ]; ring
  have h4 : 2^((n+1)*(L+8)+3*n+1) < 2^((n+1)*(L+8)+3*n+2) :=
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  omega

/-- `4·numerator ≤ word`. -/
theorem h2q3bNum_num4 (n L X : ℕ) (hX : X ≤ 2*8^n) :
    4*((n+2)^(L+8)*X) ≤ (n+2)^(L+8)*2^(14*n+10) := by
  have h8 : 8^n = 2^(3*n) := by rw [pow_mul]; norm_num
  rw [h8] at hX
  have : 4*X ≤ 2^(14*n+10) := by
    calc 4*X ≤ 4*(2*2^(3*n)) := by omega
      _ = 2^(3*n+3) := by rw [pow_add]; ring
      _ ≤ 2^(14*n+10) := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc 4*((n+2)^(L+8)*X) = (n+2)^(L+8)*(4*X) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ this

/-- Word bound for dividing by `4n+2` with `m = 3n`. -/
theorem h2q3bNum_div3 (n L : ℕ) : 2*((4*n+2)*2^(3*n)) ≤ (n+2)^(L+8)*2^(14*n+10) := by
  have h1 : 4*n+2 ≤ 2^(2*n+3) := by
    have := Nat.lt_two_pow_self (n := n); have : 2^(2*n+3) = 8*2^(2*n) := by ring
    have h2 : n ≤ 2^(2*n) := le_trans (Nat.lt_two_pow_self (n := n)).le (Nat.pow_le_pow_right (by norm_num) (by omega))
    have := Nat.one_le_two_pow (n := 2*n)
    omega
  calc 2*((4*n+2)*2^(3*n)) ≤ 2*(2^(2*n+3)*2^(3*n)) := by
        have := Nat.mul_le_mul_right (2^(3*n)) h1; omega
    _ = 2^(5*n+4) := by rw [← pow_add, show 2*n+3+3*n = 5*n+3 by ring]; rw [pow_succ]; ring
    _ ≤ 2^(14*n+10) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = 1*2^(14*n+10) := (one_mul _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ (by omega))

/-- `3n < ` word, `2n(L+1)+3 ≤` word, `(n+1)4^n·2 ≤` word. -/
theorem h2q3bNum_binom (n L : ℕ) : 2*((n+1)*4^n) ≤ (n+2)^(L+8)*2^(14*n+10) := by
  have h1 : n+1 ≤ 2^n := h2q3b_succ_le_pow n
  have h2 : 4^n = 2^(2*n) := by rw [pow_mul]; norm_num
  calc 2*((n+1)*4^n) ≤ 2*(2^n*2^(2*n)) := by
        have := Nat.mul_le_mul_right (4^n) h1; rw [h2] at this ⊢; omega
    _ = 2^(3*n+1) := by rw [← pow_add, pow_succ]; ring_nf
    _ ≤ 2^(14*n+10) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = 1*2^(14*n+10) := (one_mul _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ (by omega))

theorem h2q3bNum_lln (n L : ℕ) : 2*n*(L+1)+3 ≤ (n+2)^(L+8)*2^(14*n+10) := by
  have h1 : L+1 ≤ (n+2)^(L+8) := by
    have a : L+1 < 2^(L+1) := Nat.lt_two_pow_self
    have b : 2^(L+1) ≤ (n+2)^(L+1) := Nat.pow_le_pow_left (by omega) _
    have c : (n+2)^(L+1) ≤ (n+2)^(L+8) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have h2 : 2*n+3 ≤ 2^(14*n+10) := by
    have := Nat.lt_two_pow_self (n := 14*n+10); omega
  calc 2*n*(L+1)+3 ≤ (2*n+3)*(L+1) := by nlinarith
    _ ≤ 2^(14*n+10)*(n+2)^(L+8) := Nat.mul_le_mul h2 h1
    _ = _ := mul_comm _ _

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecMathBase` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, vec cells, math: the key words of the directory
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The directory record fixes `m`, `dk`; its keys have witnesses and are pairwise distinct. -/
theorem l2bkv_dir {M k : ℕ} {D : List (L2WJob M k)} {mem : ℕ → ℤ} {live : Set ℤ}
    {e₀ d₁ f₁ m dk rk : ℕ} (hDir : L2WBDirAt D mem live d₁ e₀ f₁)
    (hSeg : Seg mem d₁ [(f₁ : ℤ),(m : ℤ),(dk : ℤ),(rk : ℤ)]) :
    (∀ i < m, ∃ (jw : Fin D.length) (vw : ℕ), vw < D[jw].cols.length ∧
      Seg mem (dk+15*i) (l2wbColKey D[jw] vw ++ [(jw.val : ℤ),(vw : ℤ)])) ∧
    (∀ i < m, ∀ i' < m, ∀ (jw jw' : Fin D.length) (vw vw' : ℕ),
      Seg mem (dk+15*i) (l2wbColKey D[jw] vw ++ [(jw.val : ℤ),(vw : ℤ)]) →
      Seg mem (dk+15*i') (l2wbColKey D[jw'] vw' ++ [(jw'.val : ℤ),(vw' : ℤ)]) →
      l2wbColKey D[jw] vw = l2wbColKey D[jw'] vw' → i = i') := by
  obtain ⟨m',dk',rk',hs,-,-,-,-,-,-,-,-,-,h1,h2,-⟩ := hDir
  have e1 : (m' : ℤ) = (m : ℤ) := by
    have a := hs 1 (by simp)
    have b := hSeg 1 (by simp)
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at a b
    exact a.symm.trans b
  have e2 : (dk' : ℤ) = (dk : ℤ) := by
    have a := hs 2 (by simp)
    have b := hSeg 2 (by simp)
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at a b
    exact a.symm.trans b
  have e1' : m' = m := by exact_mod_cast e1
  have e2' : dk' = dk := by exact_mod_cast e2
  subst e1' e2'
  exact ⟨h1,h2⟩

/-- The words of a key in the directory. -/
theorem l2bkv_words {M k : ℕ} {mem : ℕ → ℤ} {a : ℕ} {J : L2WJob M k} {v : ℕ} {ex : List ℤ}
    (hS : Seg mem a (l2wbColKey J v ++ ex)) :
    mem a = (J.grp.bandL : ℤ) ∧ mem (a+1) = (J.grp.bandR : ℤ) ∧
      mem (a+2) = (siteMask J.grp.blockL : ℤ) ∧ mem (a+3) = (siteMask J.grp.blockR : ℤ) ∧
      mem (a+4) = (J.grp.run : ℤ) ∧ mem (a+5) = (if J.grp.side then 1 else 0) ∧
      mem (a+7) = (J.grp.rem : ℤ) ∧ mem (a+10) = ((J.cols.getD v (0,0,0)).1 : ℤ) ∧
      mem (a+11) = ((J.cols.getD v (0,0,0)).2.1 : ℤ) := by
  have h : ∀ t (ht : t < 12), mem (a+t) = (l2wbColKey J v ++ ex)[t]'(by
      simp only [l2wbColKey, l2wGroupWords, List.length_append, List.length_cons, List.length_nil]
      omega) := fun t ht => hS t _
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [l2wbColKey, l2wGroupWords] using h 0 (by omega)
  · simpa [l2wbColKey, l2wGroupWords] using h 1 (by omega)
  · simpa [l2wbColKey, l2wGroupWords] using h 2 (by omega)
  · simpa [l2wbColKey, l2wGroupWords] using h 3 (by omega)
  · simpa [l2wbColKey, l2wGroupWords] using h 4 (by omega)
  · simpa [l2wbColKey, l2wGroupWords] using h 5 (by omega)
  · simpa [l2wbColKey, l2wGroupWords] using h 7 (by omega)
  · simpa [l2wbColKey, l2wGroupWords] using h 10 (by omega)
  · simpa [l2wbColKey, l2wGroupWords] using h 11 (by omega)

end

end Frontier
end APSPResearch

end

-- ported by pkg/scripts/port.py

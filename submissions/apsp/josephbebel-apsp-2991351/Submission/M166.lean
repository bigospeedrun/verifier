import Submission.M100
import Submission.M127
import Submission.M128
import Submission.M129
import Submission.M131
import Submission.M132
import Submission.M133
import Submission.M134
import Submission.M135
import Submission.M136
import Submission.M137
import Submission.M138
import Submission.M139
import Submission.M140
import Submission.M141
import Submission.M144
import Submission.M145
import Submission.M146
import Submission.M147
import Submission.M148
import Submission.M149
import Submission.M150
import Submission.M151
import Submission.M152
import Submission.M153
import Submission.M155
import Submission.M157
import Submission.M158
import Submission.M159
import Submission.M160
import Submission.M161
import Submission.M162
import Submission.M163
import Submission.M164
import Submission.M167
import Submission.M4
import Submission.M41
import Submission.M44
import Submission.M6
import Submission.M85
import Submission.M86
import Submission.M88
import Submission.M90
import Submission.M91
import Submission.M92
import Submission.M93
import Submission.M96
import Submission.M97
import Submission.M98
import Submission.M99

set_option autoImplicit true
set_option maxHeartbeats 800000

/-! ### merged from `FrontierH2_Q3_OwnerShellsX5ReqRowSem` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5, `req`: the row pass computes the unit size and private mask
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

theorem osx5r_pm_eq (μ : ℕ → ℤ) (qw : ℕ) (l : List ℕ) {n : ℕ} (hl : l.length = n) (q : Word n)
    (h : ∀ j : Fin n, μ (qw+l.getD j.val 0) = 0 ↔ q j = none) :
    osx5rPM μ qw l = h2Q3Mask (privSet q) := by
  subst hl
  unfold osx5rPM h2Q3Mask privSet
  rw [Finset.sum_filter, ← Fin.sum_univ_eq_sum_range (fun j => if μ (qw+l.getD j 0) = 0 then 2^j else 0)]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : q j = none
  · rw [if_pos ((h j).2 hj), if_pos (by simpa using hj)]
  · rw [if_neg (fun h0 => hj ((h j).1 h0)), if_neg (by simpa using hj)]

theorem osx5r_rowSem (μ : ℕ → ℤ) (row qw f S n : ℕ) (q : Word n)
    (hl : (h2MUnitSites S (fun i => μ (row+i)) f).length = n)
    (h : ∀ j : Fin n, μ (qw+(h2MUnitSites S (fun i => μ (row+i)) f).getD j.val 0) = 0 ↔ q j = none) :
    osx5Row μ row qw f S = (n, h2Q3Mask (privSet q)) := by
  rw [osx5r_row_eq, hl, osx5r_pm_eq μ qw _ hl q h]

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX5ReqRun` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5, `req`: the program meets its loop specification
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

variable {p : OSX5RP} {lim : Limits} {mem : ℕ → ℤ} {live : Set ℤ} {T R e : ℕ}
  {U : Fin p.F → UnitSpec} {q : ∀ f, Word (U f).n} {r₀ dsc geo partTab pickTab qwTab : ℕ}

theorem osx5r_run {P : Program} {d A : ℕ} (W : OSX5RW p lim mem live T R e U q) (b1 b2 c1 c2 : ℕ)
    (hb : b2 ≠ b1) (H : OSX5RH lim mem live p r₀ dsc geo partTab pickTab qwTab)
    (hp : P[A]? = some (osx5rS b1 b2)) (hd : d+4 ≤ lim.depth) (hF1 : osx5RowFn.Spec c1 P b1)
    (hF2 : osx5UnitFn.Spec c2 P b2) :
    IMeets lim P A d ([r₀, p.z, p.cat, p.sh, p.pre, p.ws].map (fun z : ℕ => (z : ℤ))) mem live
      ((400+c1+c2)*((∑ f : Fin p.F, h2Q3OSReqW (U f).n p.L)+(p.S+1)*(p.F+1)+
        (p.F+1)*(p.nmax+p.L+2)))
      (fun _ μ' r' => μ' = (p.run (mem, live) p.F).1 ∧ (p.run (mem, live) p.F).2 ⊆ r') := by
  have hBw : (lim.word.toNat : ℤ) ≤ lim.word := by
    have := W.std.2; omega
  have hF : p.F ≤ lim.word.toNat := by have := W.hFS; have := W.hsp; have := W.hB; omega
  have hit : ∀ j, osx5rI p r₀ mem live (smIter (osx5rEnv b1 b2 c1 c2) (osx5rBody b1 b2) 20
      (smRun (osx5rEnv b1 b2 c1 c2) osx5rPre (m3init [r₀, p.z, p.cat, p.sh, p.pre, p.ws] mem live)) j) j :=
    osx5r_I_iter b1 b2 c1 c2 hb H
  have hmain := m3proc3_imeets (d := d) (osx5rEnv b1 b2 c1 c2) hBw osx5rPre [] (osx5rBody b1 b2) 20
    (v 10) p.F [r₀, p.z, p.cat, p.sh, p.pre, p.ws] mem live hp ?_
    (by simp [osx5rBody, Sm.dest]) ?_ ?_ ?_ (by omega)
  rotate_left
  · exact W.pre_ok _ H
  · intro j hj
    have h10 := (hit j).2.2.2.2.2.2.2.1
    refine ⟨?_, ?_⟩
    · simp only [slRok, slEv, v]
    · simp only [slEv, v]; rw [h10]
  · intro j hj
    exact osx5r_body_ok W b1 b2 c1 c2 hb (by omega) hF1 hF2 j hj _ (hit j) (W.inv_run j hj.le)
  · simp [smOk, Sm.ok]
  refine hmain.mono ?_ ?_
  · exact osx5r_cost W b1 b2 c1 c2 hb H
  · rintro ret μ' r' ⟨-, h1, h2⟩
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hm, hr⟩ := hit p.F
    simp only [m3fin, smRun] at h1 h2
    exact ⟨by rw [h1, hm], by rw [← hr]; exact h2⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX5ReqMkH` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5, `req`: the header cells from the dictionary record
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem osx5r_ds_mem {r : Set ℤ} {a n : ℕ} (h : oracleLightDenseSpan r a n) {i : ℕ} (hi : i < n) :
    ((a+i : ℕ) : ℤ) ∈ r := by
  have := h i (by omega) (by omega)
  simpa using this

theorem osx5r_ds_of {r : Set ℤ} {a n : ℕ} (h : ∀ i < n, ((a+i : ℕ) : ℤ) ∈ r) :
    oracleLightDenseSpan r a n := by
  intro i h0 h1
  have := h i.toNat (by omega)
  have e : ((a+i.toNat : ℕ) : ℤ) = a+i := by push_cast; omega
  rwa [e] at this

theorem osx5r_mkH {lim : Limits} {mem : ℕ → ℤ} {live : Set ℤ} {p : OSX5RP}
    {r₀ dsc geo partTab pickTab qwTab fr ra nG siteTab capTab anch reqTab jobTab widTab unitTab T R : ℕ}
    (hlt : r₀+4 ≤ lim.space)
    (hsR : Seg mem r₀ [(fr : ℤ),(ra : ℤ),(dsc : ℤ),(geo : ℤ)]) (hdR : oracleLightDenseSpan live r₀ 4)
    (hsD : Seg mem dsc [(p.S : ℤ),(nG : ℤ),(siteTab : ℤ),(capTab : ℤ),(anch : ℤ),(reqTab : ℤ),
      (jobTab : ℤ),(qwTab : ℤ),(widTab : ℤ)])
    (hdD : oracleLightDenseSpan live dsc 9) (hD9 : dsc+9 ≤ r₀)
    (hsG : Seg mem geo [(p.F : ℤ),(T : ℤ),(p.L : ℤ),(p.nmax : ℤ),(partTab : ℤ),(pickTab : ℤ),(unitTab : ℤ)])
    (hdG : oracleLightDenseSpan live geo 7) (hG7 : geo+7 ≤ r₀)
    (hpick : mem (pickTab+p.z) = (p.τ : ℤ)) (hdP : oracleLightDenseSpan live pickTab R)
    (hzR : p.z < R) (hP : pickTab+R ≤ r₀)
    (hrowA : p.rowA = partTab+p.τ*p.S) (hqwA : p.qwA = qwTab+p.z*p.S) :
    OSX5RH lim mem live p r₀ dsc geo partTab pickTab qwTab := by
  have c2 : mem (r₀+2) = (dsc : ℤ) := by simpa using hsR 2 (by simp)
  have c3 : mem (r₀+3) = (geo : ℤ) := by simpa using hsR 3 (by simp)
  have d0 : mem dsc = (p.S : ℤ) := by simpa using hsD 0 (by simp)
  have d7 : mem (dsc+7) = (qwTab : ℤ) := by simpa using hsD 7 (by simp)
  have g0 : mem geo = (p.F : ℤ) := by simpa using hsG 0 (by simp)
  have g2 : mem (geo+2) = (p.L : ℤ) := by simpa using hsG 2 (by simp)
  have g3 : mem (geo+3) = (p.nmax : ℤ) := by simpa using hsG 3 (by simp)
  have g4 : mem (geo+4) = (partTab : ℤ) := by simpa using hsG 4 (by simp)
  have g5 : mem (geo+5) = (pickTab : ℤ) := by simpa using hsG 5 (by simp)
  have l2 := osx5r_ds_mem (n := 4) hdR (i := 2) (by omega)
  have l3 := osx5r_ds_mem (n := 4) hdR (i := 3) (by omega)
  have m0 := osx5r_ds_mem (n := 9) hdD (i := 0) (by omega)
  have m7 := osx5r_ds_mem (n := 9) hdD (i := 7) (by omega)
  have n0 := osx5r_ds_mem (n := 7) hdG (i := 0) (by omega)
  have n2 := osx5r_ds_mem (n := 7) hdG (i := 2) (by omega)
  have n3 := osx5r_ds_mem (n := 7) hdG (i := 3) (by omega)
  have n4 := osx5r_ds_mem (n := 7) hdG (i := 4) (by omega)
  have n5 := osx5r_ds_mem (n := 7) hdG (i := 5) (by omega)
  have lp := osx5r_ds_mem hdP hzR
  refine ⟨⟨by omega, l2, c2⟩, ⟨by omega, l3, c3⟩, ⟨by omega, by simpa using m0, d0⟩,
    ⟨by omega, m7, d7⟩, ⟨by omega, by simpa using n0, g0⟩, ⟨by omega, n2, g2⟩, ⟨by omega, n3, g3⟩,
    ⟨by omega, n4, g4⟩, ⟨by omega, n5, g5⟩, ⟨by omega, lp, hpick⟩, hrowA, hqwA⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX5ReqArith` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5, `req`: the word bounds of the units from `h2Q3OSWord`
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

noncomputable section

theorem osx5r_pow16 (S : ℕ) (hS : 1 ≤ S) : 8*2^S ≤ 16^S := by
  have : 16^S = 2^S*8^S := by rw [← mul_pow]; norm_num
  rw [this]
  have : 8 ≤ 8^S := by
    calc 8 = 8^1 := by norm_num
      _ ≤ 8^S := Nat.pow_le_pow_right (by norm_num) hS
  nlinarith [Nat.zero_le (2^S)]

theorem osx5r_wordarith (S a n nmax L w : ℕ) (hS : 1 ≤ S) (ha : 1 ≤ a) (hn : n ≤ S)
    (hnm : nmax ≤ a+S) (hw1 : 16^S + (a+S+2)^2 ≤ w) (hL : 4*L ≤ w) :
    2^n*2+n+nmax+L+16 ≤ w ∧ 2^S*2+S+16 ≤ w := by
  have h1 := osx5r_pow16 S hS
  have h2 : 2^n ≤ 2^S := Nat.pow_le_pow_right (by norm_num) hn
  have h3 : S+1 ≤ 2^S := Nat.lt_two_pow_self
  have h4 : (a+S+2)^2 = (a+S+2)*(a+S+2) := by ring
  constructor
  · nlinarith
  · nlinarith

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX5ReqMkU` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5, `req`: the catalog facts of a unit from `H2Q3OCatAt`
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem osx5r_catU {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (L : ℕ) (mem : ℕ → ℤ) (live : Set ℤ)
    (cat e : ℕ) (h : H2Q3OCatAt G L mem live cat e) (τ : Fin T) (f : Fin F)
    (hL : ((G.fam τ).U f).L = L) :
    OSX5RU live mem ((G.fam τ).U f) (cat+(τ.val*F+f.val)*(L+1)*2) e := by
  obtain ⟨h1, h2, h3⟩ := h
  have hb : (τ.val*F+f.val+1)*((L+1)*2) ≤ T*F*((L+1)*2) := by
    apply Nat.mul_le_mul_right
    have h1 : τ.val+1 ≤ T := τ.isLt
    have h2 := f.isLt
    have : (τ.val+1)*F ≤ T*F := Nat.mul_le_mul_right _ h1
    nlinarith
  have hb' : (τ.val*F+f.val)*(L+1)*2+2*(L+1) ≤ T*F*(L+1)*2 := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hL]; omega
  · rw [hL]
    apply osx5r_ds_of
    intro i hi
    have := osx5r_ds_mem (n := T*F*(L+1)*2) (by simpa using h2) (i := (τ.val*F+f.val)*(L+1)*2+i) (by linarith)
    have e1 : cat+((τ.val*F+f.val)*(L+1)*2+i) = cat+(τ.val*F+f.val)*(L+1)*2+i := by ring
    rwa [e1] at this
  · rintro ⟨tv, htv⟩
    simp only [Fin.val_mk]
    have htv' : tv < L+1 := by rw [← hL]; exact htv
    obtain ⟨ptr, s1, s2, s3, s4⟩ := h3 τ f ⟨tv, htv'⟩
    have e1 : cat+((τ.val*F+f.val)*(L+1)+tv)*2 = cat+(τ.val*F+f.val)*(L+1)*2+2*tv := by ring
    rw [e1] at s1
    refine ⟨ptr, s1, ?_, ?_, ?_⟩
    · rw [hL]; exact s2
    · rw [hL]; exact s3
    · rw [hL]; exact s4

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX5ReqMkR` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5, `req`: the row and query-word cells from the geometry and the descriptor
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem osx5r_letter_zero (a : Option (Bool × Bool)) : h2QLetter a = 0 ↔ a = none := by
  rcases a with _ | ⟨a, b⟩ <;> simp [h2QLetter] <;> split_ifs <;> omega

theorem osx5r_letter_le (a : Option (Bool × Bool)) : h2QLetter a ≤ 4 := by
  rcases a with _ | ⟨a, b⟩ <;> simp [h2QLetter] <;> split_ifs <;> omega

theorem osx5r_rowD {lim : Limits} {mem : ℕ → ℤ} {live : Set ℤ} {S F T partTab r₀ τ : ℕ} (hτ : τ < T)
    (hF : F ≤ S) (hsp : r₀ ≤ lim.space)
    (h1 : ∀ (τ : Fin T) (i : Fin S), ∃ f : Fin F, mem (partTab+τ.val*S+i.val) = (f.val : ℤ))
    (hd : oracleLightDenseSpan live partTab (T*S)) (hb : partTab+T*S ≤ r₀) :
    osx5Rd lim mem live (partTab+τ*S) S (S+4) := by
  intro i hi
  have hts : (τ+1)*S ≤ T*S := Nat.mul_le_mul_right _ hτ
  have e1 : partTab+τ*S+i = partTab+(τ*S+i) := by ring
  obtain ⟨f, hf⟩ := h1 ⟨τ, hτ⟩ ⟨i, hi⟩
  have hfl := f.isLt
  refine ⟨by nlinarith, ?_, ?_, ?_⟩
  · rw [e1]; exact osx5r_ds_mem (n := T*S) (by simpa using hd) (by nlinarith)
  · simp only at hf; rw [hf]; positivity
  · simp only at hf; rw [hf]; exact_mod_cast (by omega : f.val ≤ S+4)

theorem osx5r_qwD {lim : Limits} {mem : ℕ → ℤ} {live : Set ℤ} {S R qwTab r₀ z : ℕ} (hz : z < R)
    (hsp : r₀ ≤ lim.space) (hv : ∀ i < S, 0 ≤ mem (qwTab+z*S+i) ∧ mem (qwTab+z*S+i) ≤ 4)
    (hd : oracleLightDenseSpan live qwTab (R*S)) (hb : qwTab+R*S ≤ r₀) :
    osx5Rd lim mem live (qwTab+z*S) S (S+4) := by
  intro i hi
  have hts : (z+1)*S ≤ R*S := Nat.mul_le_mul_right _ hz
  have e1 : qwTab+z*S+i = qwTab+(z*S+i) := by ring
  obtain ⟨a, b⟩ := hv i hi
  refine ⟨by nlinarith, ?_, a, by omega⟩
  rw [e1]; exact osx5r_ds_mem (n := R*S) (by simpa using hd) (by nlinarith)

theorem osx5r_mkRowSem {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (e : D.I ≃ Fin (h2QSites x hp))
    (mem : ℕ → ℤ) (partTab qwTab : ℕ) (z : Fin (h2QReqs x hp)) (τ : Fin T) (f : Fin F)
    (hu : (h2MUnitSites (h2QSites x hp) (fun i => mem (partTab+τ.val*h2QSites x hp+i)) f.val).length =
        ((G.fam τ).U f).n ∧
      ∀ j : Fin ((G.fam τ).U f).n, ∃ i : Fin (h2QSites x hp),
        (h2MUnitSites (h2QSites x hp) (fun i => mem (partTab+τ.val*h2QSites x hp+i)) f.val)[j.val]? =
          some i.val ∧
        (∀ w, G.qword τ w f j = w (e.symm i)) ∧ ∀ β, G.bw τ β f j = β.val (e.symm i))
    (hqw : ∀ i, mem (qwTab+z.val*h2QSites x hp+(e i).val) = (h2QLetter (D.query z i) : ℤ)) :
    osx5Row mem (partTab+τ.val*h2QSites x hp) (qwTab+z.val*h2QSites x hp) f.val (h2QSites x hp) =
      (((G.fam τ).U f).n, h2Q3Mask (privSet (G.qword τ (D.query z) f))) := by
  obtain ⟨hl, hj⟩ := hu
  refine osx5r_rowSem mem _ _ f.val _ _ _ hl fun j => ?_
  obtain ⟨i, hi, hq, -⟩ := hj j
  have hg : (h2MUnitSites (h2QSites x hp) (fun i => mem (partTab+τ.val*h2QSites x hp+i)) f.val).getD j.val 0 =
      i.val := by
    simp [List.getD_eq_getElem?_getD, hi]
  rw [hg, hq]
  have := hqw (e.symm i)
  rw [Equiv.apply_symm_apply] at this
  rw [this]
  constructor
  · intro h0
    have : h2QLetter (D.query z (e.symm i)) = 0 := by exact_mod_cast h0
    exact (osx5r_letter_zero _).1 this
  · intro h0
    have := (osx5r_letter_zero (D.query z (e.symm i))).2 h0
    exact_mod_cast this

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX5ReqMk` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5, `req`: the loop data from the input record
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem osx5r_L4 {lim : Limits} (hstd : Std lim) (S L ws : ℕ) (h : ws+4*(S+L+2) ≤ lim.space) :
    4*L ≤ lim.word.toNat := by
  have := hstd.1; omega

/-- The loop parameters of request `z`. -/
def osx5rP {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3OSObj C x hp)
    (z : Fin (h2QReqs x hp)) (ws cat sh pre partTab qwTab : ℕ) : OSX5RP :=
  ⟨h2QSites x hp, partTab+(o.tau z).val*h2QSites x hp, qwTab+z.val*h2QSites x hp, o.F, o.L, o.nmax,
    ws, cat, sh, pre, z.val, (o.tau z).val⟩

theorem osx5r_word_toNat {lim : Limits} {k : ℕ} (h : ((k : ℕ) : ℤ) ≤ lim.word) : k ≤ lim.word.toNat := by
  omega

theorem osx5r_mk {C : MixCert} {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {x : OracleInst}
    [NeZero x.p] {hp : 0 < x.p} (o : H2Q3OSObj C x hp) (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp)
    (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
    (cat sh pre ws e : ℕ) (z : Fin (h2QReqs x hp))
    (hRec : o.Rec Q ps lim hn source plan b hb mem live) (hcat : H2Q3OCatAt o.G o.L mem live cat e)
    (h1 : o.fr₀ ≤ cat) (h2 : e ≤ sh) (h3 : sh+h2QReqs x hp*o.F*o.nmax ≤ pre)
    (h4 : pre+h2QReqs x hp*o.F*(o.L+1) ≤ ws) (h5 : ws+h2Q3OSReqWs o ≤ lim.space) (hstd : Std lim)
    (hw : ((h2Q3OSWord x hp : ℕ) : ℤ) ≤ lim.word) :
    ∃ dsc geo partTab pickTab qwTab : ℕ,
      OSX5RH lim mem live (osx5rP o z ws cat sh pre partTab qwTab) o.r₀ dsc geo partTab pickTab qwTab ∧
      OSX5RW (osx5rP o z ws cat sh pre partTab qwTab) lim mem live o.T (h2QReqs x hp) e
        (fun f => o.U (o.tau z) f) (fun f => o.G.qword (o.tau z) (o.D.query z) f) := by
  obtain ⟨⟨hF0, ⟨ra, fra, dsc, geo, e0, hsR, hdR, hfra, hrf, -, hDN, hGM⟩, hcap, -, -⟩, hLn⟩ := hRec
  obtain ⟨nG, siteTab, capTab, reqTab, jobTab, qwTab, widTab, eG, hsD, hdD, hD9, hmono, hpos, hsite,
    hcapv, hreq, hqw, hwid, hs1, hs1d, hc1, hc1d, hr1, hr1d, hj1, hj1d, hw1, hw1d, hq1, hq1d, hnG, -⟩ := hDN
  obtain ⟨L', nmax', partTab, pickTab, unitTab, hsG, hdG, hG7, hLn', hrow1, hunit, -, hpick, hpt, hdPt,
    hpk, hdPk, -, -⟩ := hGM
  have hL' : L' = o.L := by
    have := (hLn' (o.tau z)).1; have := (hLn (o.tau z)).1; omega
  have hn' : nmax' = o.nmax := by
    have := (hLn' (o.tau z)).2; have := (hLn (o.tau z)).2; omega
  subst hL' hn'
  have hc1' := hcat.1
  have h5' : ws+4*(h2QSites x hp+o.L+2) ≤ lim.space := h5
  have hlt : o.r₀+4 ≤ lim.space := by omega
  refine ⟨dsc, geo, partTab, pickTab, qwTab, ?_, ?_⟩
  · exact osx5r_mkH hlt hsR hdR hsD hdD hD9 hsG hdG hG7 (hpick z) hdPk z.isLt hpk rfl rfl
  · have hFS : o.F ≤ h2QSites x hp := hcap.1
    have hz := z.isLt
    have hτ := (o.tau z).isLt
    have hpt' : (o.tau z).val*h2QSites x hp+h2QSites x hp ≤ o.T*h2QSites x hp := by
      have : ((o.tau z).val+1)*h2QSites x hp ≤ o.T*h2QSites x hp := Nat.mul_le_mul_right _ hτ
      rwa [Nat.add_mul, one_mul] at this
    have hqz : z.val*h2QSites x hp+h2QSites x hp ≤ h2QReqs x hp*h2QSites x hp := by
      have : (z.val+1)*h2QSites x hp ≤ h2QReqs x hp*h2QSites x hp := Nat.mul_le_mul_right _ hz
      rwa [Nat.add_mul, one_mul] at this
    have hwN : ∀ k, ((k : ℕ) : ℤ) ≤ lim.word → k ≤ lim.word.toNat := fun k h => osx5r_word_toNat h
    have hw' : 16^(h2QSites x hp)+(x.n+h2QSites x hp+2)^2 ≤ lim.word.toNat := hwN _ hw
    have hnm : o.nmax ≤ x.n+h2QSites x hp := by
      have hc := (hcap.2 (o.tau z)).2
      rw [(hLn (o.tau z)).2] at hc
      have hT : 1 ≤ o.T := by omega
      have hk : o.F*(o.L+1) ≠ 0 := by
        have := hF0; positivity
      have h6 := Nat.le_self_pow hk (o.nmax+1)
      have h7 : (o.nmax+1)^(o.F*(o.L+1)) ≤ o.T*(o.nmax+1)^(o.F*(o.L+1)) := Nat.le_mul_of_pos_left _ hT
      rw [(hLn (o.tau z)).1] at hc
      omega
    have hS1 : 1 ≤ h2QSites x hp := by omega
    have hL4 : 4*o.L ≤ lim.word.toNat := osx5r_L4 hstd _ _ ws h5'

    have hunS : ∀ f : Fin o.F, ((o.G.fam (o.tau z)).U f).n ≤ h2QSites x hp := fun f => by
      rw [← (hunit (o.tau z) f).1]
      exact (List.length_filter_le _ _).trans (by simp)
    have hUL : ∀ f : Fin o.F, ((o.G.fam (o.tau z)).U f).L = o.L := fun f => by
      rw [(o.G.fam (o.tau z)).hL f]; exact (hLn (o.tau z)).1
    have hr0 := hrf
    have hpt1 : partTab+o.T*h2QSites x hp ≤ o.r₀ := hpt
    have hq1' : qwTab+h2QReqs x hp*h2QSites x hp ≤ o.r₀ := hq1
    refine ⟨hstd, hF0, hFS, hz, hτ, h5', hcat.1, h2, h3, h4, ?_, ?_, ?_, ?_, hUL, ?_, ?_, ?_, ?_, ?_⟩
    · show partTab+(o.tau z).val*h2QSites x hp+h2QSites x hp ≤ sh
      omega
    · show qwTab+z.val*h2QSites x hp+h2QSites x hp ≤ sh
      omega
    · exact osx5r_rowD hτ hFS (by omega) hrow1 hdPt hpt1
    · refine osx5r_qwD hz (by omega) (fun i hi => ?_) hq1d hq1'
      have := hqw z (e0.symm ⟨i, hi⟩)
      rw [Equiv.apply_symm_apply] at this
      simp only at this
      rw [this]
      exact ⟨by positivity, by exact_mod_cast osx5r_letter_le _⟩
    · exact fun f => ⟨hunS f, by
        have := (o.G.fam (o.tau z)).hn f
        rwa [(hLn (o.tau z)).2] at this⟩
    · exact fun f => osx5r_mkRowSem o.G e0 mem partTab qwTab z (o.tau z) f (hunit (o.tau z) f) (hqw z)
    · exact fun f => osx5r_catU o.G o.L mem live cat e hcat (o.tau z) f (hUL f)
    · have := (osx5r_wordarith (h2QSites x hp) x.n 0 o.nmax o.L _ hS1 hn (by omega) hnm hw' hL4).2
      show ((2^h2QSites x hp*2+h2QSites x hp+16 : ℕ) : ℤ) ≤ lim.word
      omega
    · intro f
      have := (osx5r_wordarith (h2QSites x hp) x.n _ o.nmax o.L _ hS1 hn (hunS f) hnm hw' hL4).1
      show ((2^((o.G.fam (o.tau z)).U f).n*2+((o.G.fam (o.tau z)).U f).n+o.nmax+o.L+16 : ℕ) : ℤ) ≤ lim.word
      omega


end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX5ReqPost` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5, `req`: the postcondition from the loop invariant
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem osx5r_dense_blocks {r : Set ℤ} {base F m : ℕ} (hm : ∀ f < F, ∀ k < m, ((base+f*m+k : ℕ) : ℤ) ∈ r) :
    oracleLightDenseSpan r base (F*m) := by
  apply osx5r_ds_of
  intro i hi
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp at hi
    · exact h
  have h1 : i/m < F := by
    exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hi)
  have h2 : i%m < m := Nat.mod_lt _ hm0
  have := hm (i/m) h1 (i%m) h2
  have e : base+i/m*m+i%m = base+i := by
    have := Nat.div_add_mod i m
    nlinarith
  rwa [e] at this

theorem osx5r_post {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3OSObj C x hp)
    (z : Fin (h2QReqs x hp)) (ws cat sh pre partTab qwTab e : ℕ) {lim : Limits} {mem μ' : ℕ → ℤ}
    {live : Set ℤ} {r' : Set ℤ}
    (W : OSX5RW (osx5rP o z ws cat sh pre partTab qwTab) lim mem live o.T (h2QReqs x hp) e
      (fun f => o.U (o.tau z) f) (fun f => o.G.qword (o.tau z) (o.D.query z) f))
    (hμ : μ' = ((osx5rP o z ws cat sh pre partTab qwTab).run (mem, live) o.F).1)
    (hr : ((osx5rP o z ws cat sh pre partTab qwTab).run (mem, live) o.F).2 ⊆ r') :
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
            h2Q3Prefix (o.U (o.tau z) f) t.val (o.G.qword (o.tau z) (o.D.query z) f) := by
  have hI := W.inv_run o.F le_rfl
  obtain ⟨hI1, hI2, hI3⟩ := hI
  have hF := W.hFS
  have e1 : sh+(z.val+1)*o.F*o.nmax = sh+(z.val*o.F+0)*o.nmax+o.F*o.nmax := by ring
  have e2 : pre+(z.val+1)*o.F*(o.L+1) = pre+(z.val*o.F+0)*(o.L+1)+o.F*(o.L+1) := by ring
  have e3 : sh+z.val*o.F*o.nmax = sh+(z.val*o.F+0)*o.nmax := by ring
  have e4 : pre+z.val*o.F*(o.L+1) = pre+(z.val*o.F+0)*(o.L+1) := by ring
  refine ⟨?_, hI2.trans hr |>.trans' (Set.Subset.refl _) |> fun h => ?_, ?_, ?_, fun f => ?_⟩
  · intro y ⟨k1, k2, k3⟩
    rw [hμ]
    apply hI1 y
    · unfold h2Q3OSReqWs at k1; show ¬ (ws ≤ y ∧ y < ws+o.L+6); omega
    · show ¬ (sh+(z.val*o.F+0)*o.nmax ≤ y ∧ y < sh+(z.val*o.F+0)*o.nmax+o.F*o.nmax); omega
    · show ¬ (pre+(z.val*o.F+0)*(o.L+1) ≤ y ∧ y < pre+(z.val*o.F+0)*(o.L+1)+o.F*(o.L+1)); omega
  · exact hI2.trans hr
  · apply osx5r_dense_blocks
    intro f hf k hk
    have := (hI3 f hf hf).1 k hk
    have e5 : sh+z.val*o.F*o.nmax+f*o.nmax+k = (osx5rP o z ws cat sh pre partTab qwTab).shS f+k := by
      unfold OSX5RP.shS osx5rP; simp only; ring
    rw [e5]; exact hr this
  · apply osx5r_dense_blocks
    intro f hf k hk
    have := (hI3 f hf hf).2.1 k hk
    have e5 : pre+z.val*o.F*(o.L+1)+f*(o.L+1)+k = (osx5rP o z ws cat sh pre partTab qwTab).preS f+k := by
      unfold OSX5RP.preS osx5rP; simp only; ring
    rw [e5]; exact hr this
  · obtain ⟨-, -, hs, hpf⟩ := hI3 f.val f.isLt f.isLt
    refine ⟨fun j ε => ?_, fun t => ?_⟩
    · rw [hμ]; exact hs j ε
    · rw [hμ]
      have hL := W.hUL ⟨f.val, f.isLt⟩
      have ht := t.isLt
      exact hpf ⟨t.val, lt_of_lt_of_eq ht (congrArg (· + 1) hL.symm)⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX5ReqDone` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5, `req`: the leaf `osx5_req`

Status: proved, no sorry.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem osx5_req_done : type_of% @osx5_req := by
  intro C Q ps c1 c2
  refine ⟨osx5rS, 400+c1+c2, ?_⟩
  intro A P b1 b2 hp hne hF1 hF2 lim d x _ hpx o hn source plan b hb mem live cat sh pre ws e z
    hRec hcat h1 h2 h3 h4 h5 hstd hd hw
  obtain ⟨dsc, geo, partTab, pickTab, qwTab, H, W⟩ :=
    osx5r_mk o hn source plan b hb mem live cat sh pre ws e z hRec hcat h1 h2 h3 h4 h5 hstd hw
  have hrun := osx5r_run W b1 b2 c1 c2 (Ne.symm hne) H hp hd hF1 hF2
  refine hrun.mono ?_ ?_
  · change (400+c1+c2)*((∑ f : Fin o.F, h2Q3OSReqW (o.U (o.tau z) f).n o.L)+
        (h2QSites x hpx+1)*(o.F+1)+(o.F+1)*(o.nmax+o.L+2)) ≤
      (400+c1+c2)*(h2Q3OSReqWz o z+(o.F+1)*(o.nmax+o.L+2))
    unfold h2Q3OSReqWz
    apply le_of_eq
    ring
  · intro ret μ' r' ⟨hμ, hr⟩
    exact osx5r_post o z ws cat sh pre partTab qwTab e W hμ hr

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX5Done` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5: `h2q3os_x5_sreq`

Status: every leaf is proved (`osx5_{row,sub,eq,dec,fill,find,scan,sha,pre,unit,req}_done`).
-/

namespace APSPResearch
namespace Frontier

theorem h2q3os_x5_sreq_done : type_of% @h2q3os_x5_sreq :=
  osx5_sreq_final osx5_row_done osx5_sub_done osx5_eq_done osx5_dec_done osx5_fill_done
    osx5_find_done osx5_scan_done osx5_sha_done osx5_pre_done osx5_unit_done osx5_req_done

#print axioms h2q3os_x5_sreq_done

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM11MatchB` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg M11 `driver`: leaves `m11d_match`, `m11d_step` (prefix `m11m_`)

Part B: the records below a key, the scan hypotheses.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {Mn : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

/-- The descriptor pointer of record `t` (any `t`). -/
def m11m_dp (o : H2Q3MObj C x hp) (t : ℕ) : ℕ := if h : t < o.ng then o.descPtr ⟨t, h⟩ else 0

/-- The records of key exactly `j`. -/
def m11m_Run (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (j : ℕ) : Finset (Fin o.ng) :=
  Finset.univ.filter fun s : Fin o.ng => h2q3m11S o mem j ≤ s.val ∧ s.val < h2q3m11S o mem (j+1)

theorem m11m_Lo_succ (o : H2Q3MObj C x hp) (mem : ℕ → ℤ)
    (hk : ∀ (j : ℕ) (s : Fin o.ng), s ∈ h2q3m11Lo o mem j ↔ s.val < h2q3m11S o mem j) (j : ℕ) :
    h2q3m11S o mem j ≤ h2q3m11S o mem (j+1) ∧ h2q3m11S o mem (j+1) ≤ o.ng ∧
    h2q3m11Lo o mem (j+1) = h2q3m11Lo o mem j ∪ m11m_Run o mem j ∧
    h2q3m11Tot o mem (j+1) = h2q3m11Tot o mem j +
      ∑ s ∈ m11m_Run o mem j, o.O.keys (o.gs s)*o.D.cols ∧
    h2q3m11Tot o mem (j+1) ≤ ∑ s, o.O.keys (o.gs s)*o.D.cols := by
  have hsub : h2q3m11Lo o mem j ⊆ h2q3m11Lo o mem (j+1) := by
    intro s hs
    simp only [h2q3m11Lo, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    omega
  have h1 : h2q3m11S o mem j ≤ h2q3m11S o mem (j+1) := Finset.card_le_card hsub
  have h2 : h2q3m11S o mem (j+1) ≤ o.ng := by
    have := Finset.card_le_univ (h2q3m11Lo o mem (j+1)); simpa [h2q3m11S] using this
  have hU : h2q3m11Lo o mem (j+1) = h2q3m11Lo o mem j ∪ m11m_Run o mem j := by
    ext s
    simp only [Finset.mem_union, m11m_Run, Finset.mem_filter, Finset.mem_univ, true_and, hk]
    omega
  have hD : Disjoint (h2q3m11Lo o mem j) (m11m_Run o mem j) := by
    rw [Finset.disjoint_left]
    intro s h3 h4
    simp only [m11m_Run, Finset.mem_filter, Finset.mem_univ, true_and, hk] at h3 h4
    omega
  have hT : h2q3m11Tot o mem (j+1) = h2q3m11Tot o mem j +
      ∑ s ∈ m11m_Run o mem j, o.O.keys (o.gs s)*o.D.cols := by
    unfold h2q3m11Tot; rw [hU, Finset.sum_union hD]
  refine ⟨h1, h2, hU, hT, ?_⟩
  unfold h2q3m11Tot
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- No record of key `j`: the cursor and the total do not move. -/
theorem m11m_Lo_stay (o : H2Q3MObj C x hp) (mem : ℕ → ℤ)
    (hk : ∀ (j : ℕ) (s : Fin o.ng), s ∈ h2q3m11Lo o mem j ↔ s.val < h2q3m11S o mem j) (j : ℕ)
    (h : ¬ h2q3m11S o mem j < h2q3m11S o mem (j+1)) :
    h2q3m11S o mem (j+1) = h2q3m11S o mem j ∧ h2q3m11Tot o mem (j+1) = h2q3m11Tot o mem j := by
  obtain ⟨h1, -, -, hT, -⟩ := m11m_Lo_succ o mem hk j
  have e : h2q3m11S o mem (j+1) = h2q3m11S o mem j := by omega
  refine ⟨e, ?_⟩
  rw [hT]
  have : m11m_Run o mem j = ∅ := by
    ext s; simp only [m11m_Run, Finset.mem_filter, Finset.mem_univ, true_and]
    simp; omega
  rw [this]; simp

theorem m11m_run_card (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (j : ℕ) :
    ∑ s ∈ Finset.univ.filter (fun s : Fin o.ng => h2q3m11S o mem j ≤ s.val ∧
      s.val < h2q3m11S o mem (j+1)), o.O.keys (o.gs s)*o.D.cols =
    ∑ s ∈ m11m_Run o mem j, o.O.keys (o.gs s)*o.D.cols := rfl

theorem m11m_dp_lt (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ)
    (hE : H2Q3MEnv C Q Nb Mn ε ps lim o mem live) (t : ℕ) (ht : t < o.ng) :
    m11m_dp o t+1 < o.r₀ := by
  obtain ⟨hn, source, plan, b, hb', hRec⟩ := hE
  obtain ⟨-, -, hr11, -, -, -, -, -, hR, -⟩ := hRec
  obtain ⟨-, hg5, hgd, -, -, -, -, hrec, -⟩ := hR
  obtain ⟨-, hd1, -⟩ := hrec ⟨t, ht⟩
  have hdp : m11m_dp o t = o.descPtr ⟨t, ht⟩ := by simp [m11m_dp, ht]
  rw [hdp]; omega

/-- The scan hypotheses (group records and descriptors are read-only below `fr₀`). -/
theorem m11m_scanhyp (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ)
    (hE : H2Q3MEnv C Q Nb Mn ε ps lim o mem live) (hfr : o.fr₀ ≤ lim.space) (σ : State)
    (r : Set ℤ) (hl : live ⊆ r) (hb : ∀ y < o.fr₀, σ.mem y = mem y) :
    o.grp+5*o.ng ≤ lim.space ∧ ∀ t < o.ng, σ.mem (o.grp+5*t+3) = ((m11m_dp o t : ℕ) : ℤ) ∧
      ((o.grp+5*t+3 : ℕ) : ℤ) ∈ r ∧ m11m_dp o t+1 < lim.space ∧
      ((m11m_dp o t : ℕ) : ℤ) ∈ r ∧ ((m11m_dp o t+1 : ℕ) : ℤ) ∈ r := by
  obtain ⟨hn, source, plan, b, hb', hRec⟩ := hE
  obtain ⟨-, -, hr11, -, -, -, -, -, hR, -⟩ := hRec
  obtain ⟨-, hg5, hgd, -, -, -, -, hrec, -⟩ := hR
  refine ⟨by omega, fun t ht => ?_⟩
  obtain ⟨hseg, hd1, hd2, -⟩ := hrec ⟨t, ht⟩
  have hdp : m11m_dp o t = o.descPtr ⟨t, ht⟩ := by simp [m11m_dp, ht]
  rw [hdp]
  have h3 : o.grp+5*t+3 < o.fr₀ := by omega
  refine ⟨?_, hl ?_, by omega, hl ?_, hl ?_⟩
  · rw [hb _ h3]
    simpa using hseg 3 (by simp)
  · have := hgd (t*5+3 : ℕ) (by positivity) (by push_cast; omega)
    convert this using 1; push_cast; ring
  · have := hd2 0 le_rfl (by omega)
    simpa using this
  · have := hd2 1 (by norm_num) (by omega)
    push_cast; convert this using 1

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM11MatchC` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg M11 `driver`: leaves `m11d_match`, `m11d_step` (prefix `m11m_`)

Part C: the `ctx` loop over the units.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {Mn : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

/-- The body of the `ctx` loop. -/
def m11mCtxBody (ctx : ℕ) : Stmt :=
  .set 42 (v 17 +' (v 41 *' ((v 9 *' k 3) +' k 14))) ;;
    .call ctx [v 2, v 36, v 37, v 41, v 42, v 19, v 21] 45

/-- The round invariant of the `ctx` loop. -/
def M11mCI (o : H2Q3MObj C x hp) (τ : Fin o.T) (code : ℕ) (σ0 : State) (r0 : Set ℤ) (j : ℕ)
    (σ : State) (r : Set ℤ) : Prop :=
  (∀ y, y ≠ 41 → y ≠ 42 → y ≠ 45 → σ.loc y = σ0.loc y) ∧ r0 ⊆ r ∧
  (∀ z, (z < h2q3m11Us o ∨ (h2q3m11Us o+j*h2Q3SCtxW (o.G.fam τ).L ≤ z ∧ z < h2q3m11W o)) →
    σ.mem z = σ0.mem z) ∧
  ∀ f : Fin o.F, f.val < j →
    H2Q3SCtxAt ((o.G.fam τ).U f) ((o.G.fam τ).uact (selPolicy C (o.sel τ))
      (h2Q3ClsOf (o.G.fam τ) code) f) ((o.G.fam τ).clsρ (h2Q3ClsOf (o.G.fam τ) code) f) σ.mem r
      (h2q3m11Us o+f.val*h2Q3SCtxW (o.G.fam τ).L)
      (h2q3m11Us o+f.val*h2Q3SCtxW (o.G.fam τ).L+h2Q3SCtxW (o.G.fam τ).L) ∧
    H2Q3SBnd ((o.G.fam τ).U f) ((o.G.fam τ).uact (selPolicy C (o.sel τ))
      (h2Q3ClsOf (o.G.fam τ) code) f) ((o.G.fam τ).clsρ (h2Q3ClsOf (o.G.fam τ) code) f)

/-- Addresses below `W` fit the word. -/
theorem m11m_addr (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ)
    (hH : H2q3m11Hyp C Q Nb Mn ε ps lim o mem live) (hT : 0 < o.T) :
    h2q3m11W o+3 ≤ lim.space ∧ ((lim.space : ℕ) : ℤ) ≤ lim.word := by
  obtain ⟨hE, hS, hcells, -⟩ := hH
  obtain ⟨hl, -⟩ := m11d_lay_done C Q Nb Mn ε ps lim o mem live hE hT
  exact ⟨by omega, hS.space_le⟩

theorem m11m_ws_ge {F : ℕ} (fam : Mix.UnitFam F) (pol : fam.Policy) (smp : fam.Smp pol)
    (cl : fam.Cls) (count : ℕ) (f : Fin F) :
    (fam.U f).n+(fam.U f).L+8 ≤ h2Q3MWs fam pol smp cl count := by
  unfold h2Q3MWs
  have := Finset.single_le_sum (s := Finset.univ) (f := fun f : Fin F =>
    h2Q3SCtxW fam.L+((fam.U f).n+(fam.U f).L+8)+8+
    ((fam.U f).catalog (fam.uact pol cl f).j).length*(5^(fam.U f).n+h2Q3MDin fam cl f)+
    h2Q3MScr (fam.U f).n fam.L) (fun _ _ => Nat.zero_le _) (Finset.mem_univ f)
  omega

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM11MatchD` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg M11 `driver`: leaves `m11d_match`, `m11d_step` (prefix `m11m_`)

Part D: the `ctx` loop over the units.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {Mn : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

/-- The digit buffer is the digits of the class of `code`. -/
theorem m11m_dig (o : H2Q3MObj C x hp) (τ : Fin o.T) (code : ℕ) (μ : ℕ → ℤ) (r : Set ℤ)
    (hL : (o.G.fam τ).L = o.L) (hnm : (o.G.fam τ).nmax = o.nmax)
    (hdig : ∀ e < h2q3m11K o, μ (h2q3m11DG o+e) = ((code/(o.nmax+1)^e % (o.nmax+1) : ℕ) : ℤ) ∧
      ((h2q3m11DG o+e : ℕ) : ℤ) ∈ r) :
    (∀ (f : Fin o.F) (d : Fin ((o.G.fam τ).L+1)),
      μ (h2q3m11DG o+f.val*((o.G.fam τ).L+1)+d.val) = ((h2Q3ClsOf (o.G.fam τ) code f d : ℕ) : ℤ)) ∧
    H2Q3SIn r 0 (h2q3m11Gp o) (h2q3m11DG o) (o.F*((o.G.fam τ).L+1)) := by
  refine ⟨fun f d => ?_, Nat.zero_le _, ?_, ?_⟩
  · have hd := d.isLt
    have he : f.val*((o.G.fam τ).L+1)+d.val < h2q3m11K o := by
      unfold h2q3m11K; rw [← hL]
      have := f.isLt
      nlinarith
    have := (hdig _ he).1
    rw [← add_assoc] at this
    rw [this]
    simp only [h2Q3ClsOf, Fin.val_mk, hL, hnm]
  · unfold h2q3m11Gp h2q3m11K; rw [hL]
  · intro i h0 hi
    lift i to ℕ using h0
    have hi' : i < h2q3m11K o := by
      unfold h2q3m11K; rw [← hL]; exact_mod_cast hi
    have := (hdig i hi').2
    push_cast at this ⊢
    exact this

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM11MatchE` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg M11 `driver`: leaves `m11d_match`, `m11d_step` (prefix `m11m_`)

Part E: the `ctx` loop (`for 41 < F`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {Mn : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

set_option maxHeartbeats 4000000 in
theorem m11m_ctxloop (A : H2Q3MAddr) (P : Program) (c7a : ℕ) (d : ℕ)
    (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ) (τ : Fin o.T) (code : ℕ) (σ : State)
    (r : Set ℤ) (hcls : H2Q3SClassSpec C c7a A.toS P)
    (hH : H2q3m11Hyp C Q Nb Mn ε ps lim o mem live) (hd : d+6 ≤ lim.depth)
    (hcode : code < o.NC) (hv : (o.G.fam τ).ValidCls o.D.anchor (h2Q3ClsOf (o.G.fam τ) code))
    (g36 : σ.loc 36 = (τ.val : ℤ)) (g37 : σ.loc 37 = (code : ℤ))
    (hSt : H2q3m11St o mem live (τ.val*o.NC+code) code σ r) :
    IEnds lim P d (Stmt.for 41 (v 7) (m11mCtxBody A.ctx)) σ r
      ((∑ f : Fin o.F, (c7a*h2q3m11CtxC o τ f+40))+10)
      fun σ' r' => (∀ y, y ≠ 41 → y ≠ 42 → y ≠ 45 → σ'.loc y = σ.loc y) ∧ r ⊆ r' ∧
        (∀ z, (z < h2q3m11Us o ∨ (h2q3m11A0 o ≤ z ∧ z < h2q3m11W o)) → σ'.mem z = σ.mem z) ∧
        H2Q3MUnits (o.G.fam τ) (selPolicy C (o.sel τ)) (h2Q3ClsOf (o.G.fam τ) code) σ'.mem r'
          (h2q3m11Us o) (h2q3m11A0 o) := by
  have hS := hH.2.1
  have hE := hH.1
  have hT : 0 < o.T := by have := τ.isLt; omega
  obtain ⟨hW3, hspw⟩ := m11m_addr o mem live hH hT
  obtain ⟨hL, hnm, hw1, hw2, hn, hw3⟩ := m11m_static o mem live hH τ
  have hlay2 := (m11d_lay_done C Q Nb Mn ε ps lim o mem live hE hT).2 τ (h2Q3ClsOf (o.G.fam τ) code)
  have hcells := hH.2.2.1
  have hcw : h2Q3SCtxW (o.G.fam τ).L = o.L*3+14 := by rw [hL, nsr_ctxW_eq]; ring
  have hA0 : h2q3m11A0 o = h2q3m11Us o+o.F*(o.L*3+14) := by
    unfold h2q3m11A0; rw [nsr_ctxW_eq]; ring_nf
  have hUsA : h2q3m11Us o+o.F*(o.L*3+14) ≤ h2q3m11W o := by
    unfold h2q3m11W; omega
  have hGU : h2q3m11Gp o ≤ h2q3m11Us o := by unfold h2q3m11Us; omega
  have cS : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hspw
  have hw := hS.const_le
  obtain ⟨⟨g1, g2, g7, g8, g9, g10, g11, g12, g13, g15, g16, g17, g18, g21, g35⟩, h19, h38, h39,
    hbel, hlive, hglob, hdig, -⟩ := hSt
  obtain ⟨hdg, hdin⟩ := m11m_dig o τ code σ.mem r hL hnm hdig
  have hFlt : o.F ≤ lim.space := by
    have : o.F*(o.L*3+14) ≥ o.F := Nat.le_mul_of_pos_right _ (by omega)
    omega
  set b : ℕ → ℕ := fun j => if h : j < o.F then c7a*h2q3m11CtxC o τ ⟨j, h⟩+30 else 0 with hb
  have hsumB : (∑ j ∈ Finset.range o.F, (1+b j+7))+1+5 ≤ (∑ f : Fin o.F, (c7a*h2q3m11CtxC o τ f+40))+10 := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => 1+b j+7)]
    have : ∑ f : Fin o.F, (1+b f.val+7) ≤ ∑ f : Fin o.F, (c7a*h2q3m11CtxC o τ f+40) :=
      Finset.sum_le_sum fun f _ => by simp only [hb, f.isLt, dite_true, Fin.eta]; omega
    omega
  refine H2QS.IEnds.forSum (lim := lim) (P := P) (d := d)
    (fun j σ' r' => M11mCI o τ code σ r j σ' r') o.F b ?_ ?_ ?_ ?_ (cS _ hFlt) ?_
  · exact ⟨fun y h1 _ _ => by simp [Function.update_apply, h1], subset_rfl, fun z _ => rfl,
      fun f hf => absurd hf (by omega)⟩
  · intro j σ' r' hj hl41 ⟨i1, i2, i3, i4⟩
    have l2 : σ'.loc 2 = (o.fr₀ : ℤ) := by rw [i1 2 (by decide) (by decide) (by decide)]; exact g2
    have l9 : σ'.loc 9 = (o.L : ℤ) := by rw [i1 9 (by decide) (by decide) (by decide)]; exact g9
    have l17 : σ'.loc 17 = (h2q3m11Us o : ℤ) := by
      rw [i1 17 (by decide) (by decide) (by decide)]; exact g17
    have l19 : σ'.loc 19 = (h2q3m11W o : ℤ) := by
      rw [i1 19 (by decide) (by decide) (by decide)]; exact h19
    have l21 : σ'.loc 21 = (h2q3m11DG o : ℤ) := by
      rw [i1 21 (by decide) (by decide) (by decide)]; exact g21
    have l36 : σ'.loc 36 = (τ.val : ℤ) := by
      rw [i1 36 (by decide) (by decide) (by decide)]; exact g36
    have l37 : σ'.loc 37 = (code : ℤ) := by
      rw [i1 37 (by decide) (by decide) (by decide)]; exact g37
    have hjc : j*(o.L*3+14)+(o.L*3+14) ≤ o.F*(o.L*3+14) := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
    have hcwp : 3 ≤ o.L*3+14 := by omega
    have hL3 : o.L*3 ≤ lim.space := by omega
    have hjs : j*(o.L*3+14) ≤ lim.space := by omega
    have hcws : o.L*3+14 ≤ lim.space := by omega
    have hus : h2q3m11Us o+j*(o.L*3+14) ≤ lim.space := by omega
    have hip : H2q3s5.IPR lim σ' r' (v 17 +' (v 41 *' ((v 9 *' k 3) +' k 14)))
        ((h2q3m11Us o+j*(o.L*3+14) : ℕ) : ℤ) :=
      H2q3s5.IPR.addN (H2q3s5.IPR.var l17) (H2q3s5.IPR.mulN (H2q3s5.IPR.var hl41)
        (H2q3s5.IPR.addN (H2q3s5.IPR.mulN (H2q3s5.IPR.var l9) (H2q3s5.IPR.const (n := 3)
          (by omega)) (cS _ hL3)) (H2q3s5.IPR.const (n := 14) (by omega)) (cS _ hcws))
        (cS _ hjs)) (cS _ hus)
    have hbj : b j = c7a*h2q3m11CtxC o τ ⟨j, hj⟩+30 := by simp [hb, hj]
    unfold m11mCtxBody
    refine H2q3s5.IEnds.setI hip (by rw [hbj]; simp [Expr.cost]) fun σ1 a1 o1 m1 => ?_
    have hDG : h2q3m11DG o ≤ h2q3m11Gp o := by unfold h2q3m11Gp; omega
    have hg : H2Q3SGlobAt C o.G o.sel o.NC σ'.mem r' o.fr₀ (h2q3m11Gp o) :=
      h2q3s7c_globAt_frame C hglob (fun z hz => i3 z (Or.inl (by omega))) i2 hDG
    have hdgs : ∀ (f : Fin o.F) (e : Fin ((o.G.fam τ).L+1)),
        h2q3m11DG o+f.val*((o.G.fam τ).L+1)+e.val < h2q3m11Gp o := by
      intro f e
      have h1 := f.isLt; have h2 := e.isLt; have h3 := hdin.2.1
      have h4 : (f.val+1)*((o.G.fam τ).L+1) ≤ o.F*((o.G.fam τ).L+1) := Nat.mul_le_mul_right _ h1
      rw [Nat.add_mul, Nat.one_mul] at h4
      omega
    have hdg' : ∀ (f : Fin o.F) (e : Fin ((o.G.fam τ).L+1)),
        σ'.mem (h2q3m11DG o+f.val*((o.G.fam τ).L+1)+e.val) =
          ((h2Q3ClsOf (o.G.fam τ) code f e : ℕ) : ℤ) := fun f e => by
      rw [i3 _ (Or.inl (by have := hdgs f e; omega))]; exact hdg f e
    have hspec := hcls lim (d+1) o.D o.hc o.G o.sel o.NC σ'.mem r' o.fr₀ (h2q3m11Gp o) τ code
      (h2q3m11DG o) hg (by omega) hcode hdg' (h2q3s7c_in_mono hdin i2 le_rfl) hS (by omega) hw1 hw2
      hn hw3
    have hws := m11m_ws_ge (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ)
      (h2Q3ClsOf (o.G.fam τ) code) o.D.count ⟨j, hj⟩
    have hI := hspec.2 hv ⟨j, hj⟩ (h2q3m11Us o+j*(o.L*3+14)) (h2q3m11W o) (by omega)
      (by rw [hcw]; omega) (by omega)
    have k2 : σ1.loc 2 = (o.fr₀ : ℤ) := by rw [o1 2 (by decide)]; exact l2
    have k36 : σ1.loc 36 = (τ.val : ℤ) := by rw [o1 36 (by decide)]; exact l36
    have k37 : σ1.loc 37 = (code : ℤ) := by rw [o1 37 (by decide)]; exact l37
    have k41 : σ1.loc 41 = (j : ℤ) := by rw [o1 41 (by decide)]; exact hl41
    have k19 : σ1.loc 19 = (h2q3m11W o : ℤ) := by rw [o1 19 (by decide)]; exact l19
    have k21 : σ1.loc 21 = (h2q3m11DG o : ℤ) := by rw [o1 21 (by decide)]; exact l21
    have hargs := H2q3s5.IPR.args (lim := lim) (σ := σ1) (r := r') (es := [v 2, v 36, v 37, v 41,
        v 42, v 19, v 21]) (zs := [(o.fr₀ : ℤ), (τ.val : ℤ), (code : ℤ), (j : ℤ),
        ((h2q3m11Us o+j*(o.L*3+14) : ℕ) : ℤ), (h2q3m11W o : ℤ), (h2q3m11DG o : ℤ)])
      (.cons (H2q3s5.IPR.var k2) (.cons (H2q3s5.IPR.var k36) (.cons (H2q3s5.IPR.var k37)
        (.cons (H2q3s5.IPR.var k41) (.cons (H2q3s5.IPR.var a1) (.cons (H2q3s5.IPR.var k19)
        (.cons (H2q3s5.IPR.var k21) .nil)))))))
    have hI' := hI
    rw [← m1] at hI'
    refine IEnds.call hI' hargs.1 hargs.2.1 hargs.2.2 (by omega)
      (by rw [hbj]; unfold h2q3m11CtxC; simp [Expr.cost]; omega) ?_
    rintro ret μ' r'' ⟨s1, s2, s3, s4⟩
    have s3' := s1
    refine ⟨by simp [Function.update_apply, k41], ?_⟩
    unfold M11mCI
    refine ⟨fun y h41 h42 h45 => ?_, i2.trans s2, fun z hz => ?_, fun f hf => ?_⟩
    · simp only [Function.update_apply, h41, h42, h45, ite_false]
      rw [o1 y h42]; exact i1 y h41 h42 h45
    · rw [hcw, Nat.add_mul, one_mul] at hz
      have hz' : (z < h2q3m11Us o+j*(o.L*3+14) ∨
          h2q3m11Us o+j*(o.L*3+14)+h2Q3SCtxW (o.G.fam τ).L ≤ z) ∧
          (z < h2q3m11W o ∨ h2q3m11W o+(((o.G.fam τ).U ⟨j, hj⟩).n+((o.G.fam τ).U ⟨j, hj⟩).L+8) ≤ z) := by
        rw [hcw]; omega
      show μ' z = σ.mem z
      rw [s3' z hz', m1]
      exact i3 z (by rw [hcw]; omega)
    · by_cases hfj : f.val < j
      · obtain ⟨c1, c2⟩ := i4 f hfj
        refine ⟨nsr_ctxAt_frame c1 (fun z hz => ?_) s2 le_rfl, c2⟩
        have hfc : (f.val+1)*(o.L*3+14) ≤ j*(o.L*3+14) := Nat.mul_le_mul_right _ hfj
        rw [Nat.add_mul, one_mul] at hfc
        rw [hcw] at hz
        show μ' z = σ'.mem z
        have q1 : z < h2q3m11Us o+j*(o.L*3+14) := by omega
        have q2 : z < h2q3m11W o := by omega
        rw [s3' z ⟨Or.inl q1, Or.inl q2⟩, m1]
      · have hfe : f = ⟨j, hj⟩ := Fin.ext (by show f.val = j; omega)
        subst hfe
        rw [hcw] at s3 ⊢
        exact ⟨s3, s4⟩
  · intro σ' r' h41 ⟨i1, i2, i3, i4⟩
    refine ⟨i1, i2, fun z hz => i3 z (by rw [hcw, ← hA0]; exact hz), fun f => ?_⟩
    have hf := f.isLt
    have h1 : (f.val+1)*(o.L*3+14) ≤ o.F*(o.L*3+14) := Nat.mul_le_mul_right _ hf
    rw [Nat.add_mul, one_mul] at h1
    obtain ⟨c1, c2⟩ := i4 f hf
    refine ⟨nsr_ctxAt_frame c1 (fun _ _ => rfl) subset_rfl ?_, c2⟩
    rw [hA0]; simp only [hcw]; omega
  · intro j σ' r' hj h41 ⟨i1, i2, i3, i4⟩
    exact H2q3s5.IPR.var (lim := lim) (r := r') (σ := σ')
      (by rw [i1 7 (by decide) (by decide) (by decide)]; exact g7)
  · simp only [Expr.cost]; omega

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM11MatchG` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg M11 `driver`: leaves `m11d_match`, `m11d_step` (prefix `m11m_`)

Part G: frames of the loop state `H2q3m11Mem` (old records and globals persist).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {Mn : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

open Classical in
/-- A finished record persists when its cells (and its values) are kept and the live set grows. -/
theorem m11m_done_frame (o : H2Q3MObj C x hp) (mem μ μ' : ℕ → ℤ) (r r' : Set ℤ) (hi hi' : ℕ)
    (vp : Fin o.ng → ℕ) (s : Fin o.ng) (hd : H2q3m11Done o mem μ r hi vp s)
    (hrec : ∀ y, h2q3m11Gp o+4*s.val ≤ y → y < h2q3m11Gp o+4*s.val+4 → μ' y = μ y)
    (hval : ∀ y, h2q3m11A0 o ≤ y → y < hi → μ' y = μ y) (hr : r ⊆ r') (hh : hi ≤ hi') :
    H2q3m11Done o mem μ' r' hi' vp s := by
  obtain ⟨d1, d2, d3, d4⟩ := hd
  refine ⟨d1.congr fun i hi => hrec _ (by omega) (by simp at hi; omega), h2q3_dense_mono hr d2,
    h2q3s7c_in_mono d3 hr hh, fun k cc => ?_⟩
  have hlt : (o.slot (o.gs s) k).val*o.D.cols+cc.val < o.O.keys (o.gs s)*o.D.cols :=
    h2q3_idx_lt (o.slot (o.gs s) k).isLt cc.isLt
  have h3 := d3.1
  have h4 := d3.2.1
  rw [add_assoc, hval _ (by omega) (by omega), ← add_assoc]
  exact d4 k cc

open Classical in
/-- The loop memory persists when the old records, values and globals are kept (digits given). -/
theorem m11m_mem_gen (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ) (j dc dc' : ℕ)
    (μ μ' : ℕ → ℤ) (r r' : Set ℤ) (hm : H2q3m11Mem o mem live j dc μ r) (hr : r ⊆ r')
    (hg : ∀ y < h2q3m11DG o, μ' y = μ y)
    (hdig : ∀ e < h2q3m11K o, μ' (h2q3m11DG o+e) = ((dc'/(o.nmax+1)^e % (o.nmax+1) : ℕ) : ℤ) ∧
      ((h2q3m11DG o+e : ℕ) : ℤ) ∈ r')
    (hrec : ∀ s ∈ h2q3m11Lo o mem j, ∀ y, h2q3m11Gp o+4*s.val ≤ y → y < h2q3m11Gp o+4*s.val+4 →
      μ' y = μ y)
    (hval : ∀ y, h2q3m11A0 o ≤ y → y < h2q3m11A0 o+h2q3m11Tot o mem j → μ' y = μ y) :
    H2q3m11Mem o mem live j dc' μ' r' := by
  obtain ⟨m1, m2, m3, m4, vp, m5⟩ := hm
  have hDGf : o.fr₀ ≤ h2q3m11DG o := by unfold h2q3m11DG; omega
  refine ⟨fun y hy => by rw [hg y (by omega)]; exact m1 y hy, m2.trans hr,
    h2q3s7c_globAt_frame C m3 (fun z hz => hg z hz) hr le_rfl, hdig, vp, fun s hs => ?_⟩
  exact m11m_done_frame o mem μ μ' r r' _ _ vp s (m5 s hs) (hrec s hs) hval hr le_rfl

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM11MatchH` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg M11 `driver`: leaves `m11d_match`, `m11d_step` (prefix `m11m_`)

Part H: the loop memory after the `run` call (key `j` done).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {Mn : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

/-- The facts of the class run that the loop memory needs (the `R` of `H2Q3MRunSpec`). -/
def M11mRunOut (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (j Ws : ℕ) (μ μ' : ℕ → ℤ) (r' : Set ℤ)
    (vpn : Fin o.ng → ℕ) : Prop :=
  SameOn (fun y => (y < h2q3m11A0 o+h2q3m11Tot o mem j ∨ h2q3m11W o+Ws ≤ y) ∧
    ∀ s : Fin o.ng, h2q3m11S o mem j ≤ s.val → s.val < h2q3m11S o mem (j+1) →
      (y < h2q3m11Gp o+4*s.val ∨ h2q3m11Gp o+4*s.val+4 ≤ y)) μ μ' ∧
  ∀ s : Fin o.ng, h2q3m11S o mem j ≤ s.val → s.val < h2q3m11S o mem (j+1) →
    Seg μ' (h2q3m11Gp o+4*s.val) [(o.O.tag (o.gs s) : ℤ),(o.O.entry (o.gs s) : ℤ),
      (o.O.keys (o.gs s) : ℤ),(vpn s : ℤ)] ∧ oracleLightDenseSpan r' (h2q3m11Gp o+4*s.val) 4 ∧
    h2q3m11A0 o+h2q3m11Tot o mem j ≤ vpn s ∧
    H2Q3SIn r' 0 (h2q3m11A0 o+h2q3m11Tot o mem j+∑ s' ∈ Finset.univ.filter
      (fun s' : Fin o.ng => h2q3m11S o mem j ≤ s'.val ∧ s'.val < h2q3m11S o mem (j+1)),
      o.O.keys (o.gs s')*o.D.cols) (vpn s) (o.O.keys (o.gs s)*o.D.cols) ∧
    (∀ s' : Fin o.ng, s < s' → s'.val < h2q3m11S o mem (j+1) →
      vpn s+o.O.keys (o.gs s)*o.D.cols ≤ vpn s') ∧
    ∀ (k : o.O.K (o.gs s)) (cc : Fin o.D.cols),
      μ' (vpn s+(o.slot (o.gs s) k).val*o.D.cols+cc.val) =
        alignedCompressedOwnerValue o.O.copied o.O.key
          (fun β => μ' (o.D.cell (o.O.tag (o.gs s)) (o.D.rank β).val cc.val)) (o.gs s) k

open Classical in
theorem m11m_mem_run (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ) (j dc Ws : ℕ)
    (μ μ' : ℕ → ℤ) (r r' : Set ℤ) (hm : H2q3m11Mem o mem live j dc μ r) (hr : r ⊆ r')
    (hk : ∀ (j : ℕ) (s : Fin o.ng), s ∈ h2q3m11Lo o mem j ↔ s.val < h2q3m11S o mem j)
    (vpn : Fin o.ng → ℕ) (hout : M11mRunOut o mem j Ws μ μ' r' vpn)
    (hcell : ∀ (s : Fin o.ng) (β : o.D.Base) (cc : Fin o.D.cols),
      μ' (o.D.cell (o.O.tag (o.gs s)) (o.D.rank β).val cc.val) =
        mem (o.D.cell (o.O.tag (o.gs s)) (o.D.rank β).val cc.val)) :
    H2q3m11Mem o mem live (j+1) dc μ' r' := by
  obtain ⟨hso, hout⟩ := hout
  obtain ⟨hS1, -, hLU, hT, hTle⟩ := m11m_Lo_succ o mem hk j
  obtain ⟨m1, m2, m3, m4, vp, m5⟩ := hm
  have hDGf : o.fr₀ ≤ h2q3m11DG o := by unfold h2q3m11DG; omega
  have hDGG : h2q3m11DG o+h2q3m11K o = h2q3m11Gp o := rfl
  have hGU : h2q3m11Gp o+4*o.ng = h2q3m11Us o := rfl
  have hUA : h2q3m11Us o ≤ h2q3m11A0 o := by unfold h2q3m11A0; omega
  have hSame : ∀ y, y < h2q3m11A0 o+h2q3m11Tot o mem j →
      (∀ s : Fin o.ng, h2q3m11S o mem j ≤ s.val → s.val < h2q3m11S o mem (j+1) →
        (y < h2q3m11Gp o+4*s.val ∨ h2q3m11Gp o+4*s.val+4 ≤ y)) → μ' y = μ y :=
    fun y h1 h2 => hso y ⟨Or.inl h1, h2⟩
  have hlow : ∀ y, y < h2q3m11Gp o → μ' y = μ y := fun y hy => hSame y (by omega) (fun s _ _ =>
    Or.inl (by omega))
  obtain ⟨vp', hv1, hv2⟩ : ∃ vp' : Fin o.ng → ℕ,
      (∀ s : Fin o.ng, (h2q3m11S o mem j ≤ s.val ∧ s.val < h2q3m11S o mem (j+1)) → vp' s = vpn s) ∧
      (∀ s : Fin o.ng, ¬ (h2q3m11S o mem j ≤ s.val ∧ s.val < h2q3m11S o mem (j+1)) → vp' s = vp s) :=
    ⟨fun s => if h : (h2q3m11S o mem j ≤ s.val ∧ s.val < h2q3m11S o mem (j+1)) then vpn s else vp s,
      fun s h => by simp [h], fun s h => by simp [h]⟩
  refine ⟨fun y hy => by rw [hlow y (by unfold h2q3m11Gp h2q3m11DG; omega)]; exact m1 y hy,
    m2.trans hr, h2q3s7c_globAt_frame C m3 (fun z hz => hlow z (by omega)) hr le_rfl,
    fun e he => ?_, vp', fun s hs => ?_⟩
  · obtain ⟨d1, d2⟩ := m4 e he
    refine ⟨by rw [hlow _ (by omega)]; exact d1, hr d2⟩
  · rw [hLU] at hs
    rcases Finset.mem_union.1 hs with hs | hs
    · have hsl : s.val < h2q3m11S o mem j := (hk j s).1 hs
      have hno : ¬ (h2q3m11S o mem j ≤ s.val ∧ s.val < h2q3m11S o mem (j+1)) := by omega
      have := m11m_done_frame o mem μ μ' r r' _ (h2q3m11A0 o+h2q3m11Tot o mem (j+1)) vp s (m5 s hs)
        (fun y h1 h2 => hSame y (by have := s.isLt; omega) (fun s' a b => Or.inl (by omega)))
        (fun y h1 h2 => hSame y h2 (fun s' a b => Or.inr (by
          have := s'.isLt; omega))) hr (by omega)
      unfold H2q3m11Done at this ⊢
      rw [hv2 s hno]
      exact this
    · have hsr : h2q3m11S o mem j ≤ s.val ∧ s.val < h2q3m11S o mem (j+1) := by
        simp only [m11m_Run, Finset.mem_filter, Finset.mem_univ, true_and] at hs; exact hs
      unfold H2q3m11Done
      rw [hv1 s hsr]
      obtain ⟨o1, o2, o3, o4, o5, o6⟩ := hout s hsr.1 hsr.2
      refine ⟨o1, o2, ⟨by omega, ?_, ?_⟩, fun k cc => ?_⟩
      · have := o4.2.1
        have e := m11m_run_card o mem j
        rw [hT]; omega
      · exact o4.2.2
      · rw [o6 k cc]
        congr 1
        funext β
        exact hcell s β cc
  all_goals sorry

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM11MatchI` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg M11 `driver`: leaves `m11d_match`, `m11d_step` (prefix `m11m_`)

Part I: the key facts used by the composition.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {Mn : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

/-- Records `t ≥ S j` have key `j` iff `t < S (j+1)`. -/
theorem m11m_key_iff (o : H2Q3MObj C x hp) (mem : ℕ → ℤ)
    (hk : ∀ (j : ℕ) (s : Fin o.ng), s ∈ h2q3m11Lo o mem j ↔ s.val < h2q3m11S o mem j) (j : ℕ)
    (t : Fin o.ng) (ht : h2q3m11S o mem j ≤ t.val) :
    h2q3m11Key o mem t = j ↔ t.val < h2q3m11S o mem (j+1) := by
  have h1 := hk j t
  have h2 := hk (j+1) t
  simp only [h2q3m11Lo, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  omega

/-- The class of the key `j = τ·NC+code`, when it has records. -/
theorem m11m_keyfacts (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ)
    (hE : H2Q3MEnv C Q Nb Mn ε ps lim o mem live) (τ : Fin o.T) (code : ℕ) (hc : code < o.NC)
    (hlt : h2q3m11S o mem (τ.val*o.NC+code) < h2q3m11S o mem (τ.val*o.NC+code+1)) :
    h2q3m11S o mem (τ.val*o.NC+code+1) ≤ o.ng ∧
    (o.G.fam τ).ValidCls o.D.anchor (h2Q3ClsOf (o.G.fam τ) code) ∧
    h2Q3ClsCode (o.G.fam τ) (h2Q3ClsOf (o.G.fam τ) code) = code ∧
    (∀ t : Fin o.ng, h2q3m11S o mem (τ.val*o.NC+code) ≤ t.val →
      t.val < h2q3m11S o mem (τ.val*o.NC+code+1) →
      mem (o.descPtr t) = (τ.val : ℤ) ∧ mem (o.descPtr t+1) = (code : ℤ)) ∧
    (∀ t : ℕ, ∀ ht : t < o.ng, h2q3m11S o mem (τ.val*o.NC+code) < t →
      ((mem (m11m_dp o t) = (τ.val : ℤ) ∧ mem (m11m_dp o t+1) = (code : ℤ)) ↔
        t < h2q3m11S o mem (τ.val*o.NC+code+1))) := by
  obtain ⟨-, hk, hd, hv⟩ := m11d_keys_done C Q Nb Mn ε ps lim o mem live hE
  have hle : h2q3m11S o mem (τ.val*o.NC+code+1) ≤ o.ng := by
    have := Finset.card_le_univ (h2q3m11Lo o mem (τ.val*o.NC+code+1)); simpa [h2q3m11S] using this
  have hs0 : h2q3m11S o mem (τ.val*o.NC+code) < o.ng := by omega
  have hkey0 := (m11m_key_iff o mem hk (τ.val*o.NC+code) ⟨_, hs0⟩ le_rfl).2 hlt
  obtain ⟨hv1, hv2⟩ := hv τ code ⟨_, hs0⟩ hc hkey0
  refine ⟨hle, hv1, hv2, fun t h1 h2 => ?_, fun t ht h1 => ?_⟩
  · exact (hd τ code t hc).1 ((m11m_key_iff o mem hk _ t h1).2 h2)
  · have hdp : m11m_dp o t = o.descPtr ⟨t, ht⟩ := by simp [m11m_dp, ht]
    rw [hdp, ← hd τ code ⟨t, ht⟩ hc]
    exact m11m_key_iff o mem hk _ ⟨t, ht⟩ (Nat.le_of_lt h1)

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM11MatchJ` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg M11 `driver`: leaves `m11d_match`, `m11d_step` (prefix `m11m_`)

Part J: registers and totals.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {Mn : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

/-- The registers that the blocks leave alone. -/
def M11mKeep (σ σ' : State) : Prop :=
  ∀ y, y ≠ 28 → y ≠ 30 → y ≠ 38 → y ≠ 39 → y ≠ 40 → y ≠ 41 → y ≠ 42 → y ≠ 43 → y ≠ 44 → y ≠ 45 →
    σ'.loc y = σ.loc y

theorem m11m_regs_of (o : H2Q3MObj C x hp) {σ σ' : State} (h : H2q3m11Regs o σ)
    (hs : M11mKeep σ σ') : H2q3m11Regs o σ' := by
  obtain ⟨g1, g2, g7, g8, g9, g10, g11, g12, g13, g15, g16, g17, g18, g21, g35⟩ := h
  have k : ∀ y, y ≠ 28 → y ≠ 30 → y ≠ 38 → y ≠ 39 → y ≠ 40 → y ≠ 41 → y ≠ 42 → y ≠ 43 →
      y ≠ 44 → y ≠ 45 → σ'.loc y = σ.loc y := hs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [k 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]; exact g1
  · rw [k 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]; exact g2
  · rw [k 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]; exact g7
  · rw [k 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]; exact g8
  · rw [k 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]; exact g9
  · rw [k 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]; exact g10
  · rw [k 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]; exact g11
  · rw [k 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]; exact g12
  · rw [k 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]; exact g13
  · rw [k 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]; exact g15
  · rw [k 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]; exact g16
  · rw [k 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]; exact g17
  · rw [k 18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]; exact g18
  · rw [k 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]; exact g21
  · rw [k 35 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]; exact g35

theorem m11m_keep_loc {σ σ' : State} (hs : M11mKeep σ σ') (y : ℕ) (h : y = 19 ∨ y = 36 ∨ y = 37) :
    σ'.loc y = σ.loc y := by
  rcases h with rfl | rfl | rfl <;>
  exact hs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

theorem m11m_Tot_le (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (j : ℕ) :
    h2q3m11Tot o mem j ≤ ∑ s, o.O.keys (o.gs s)*o.D.cols :=
  Finset.sum_le_sum_of_subset (Finset.subset_univ _)

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM11MatchK` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg M11 `driver`: leaf `m11d_match` (prefix `m11m_`)

The composition: `ctx` loop, scan, `run`, cursor.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

set_option maxHeartbeats 4000000 in
theorem m11d_match_done : type_of% @m11d_match := by
  intro C Q Nb Mn ε ps A P c7a c10 lim d x _ hp o mem live τ code σ r hCl hR hH hd hcode g36 g37
    hSt hlt
  have hE := hH.1
  have hS := hH.2.1
  have hcells := hH.2.2.1
  have hT : 0 < o.T := by have := τ.isLt; omega
  obtain ⟨hWs3, hspw⟩ := m11m_addr o mem live hH hT
  obtain ⟨hL, hnm, hw1, hw2, hn', hw3⟩ := m11m_static o mem live hH τ
  obtain ⟨hle, hv, hcc, hdesc, hrun⟩ := m11m_keyfacts o mem live hE τ code hcode hlt
  obtain ⟨-, hk, -, -⟩ := m11d_keys_done C Q Nb Mn ε ps lim o mem live hE
  obtain ⟨hn, source, plan, b, hb, hRec⟩ := id hE
  have hr11 : o.r₀+11 ≤ o.fr₀ := hRec.2.2.1
  have hSt0 := hSt
  obtain ⟨hReg, h19, h38, h39, hMem⟩ := hSt0
  have hReg0 := hReg
  obtain ⟨g1, g2, g7, g8, g9, g10, g11, g12, g13, g15, g16, g17, g18, g21, g35⟩ := hReg0
  have hlay2 := (m11d_lay_done C Q Nb Mn ε ps lim o mem live hE hT).2 τ (h2Q3ClsOf (o.G.fam τ) code)
  have hUA : h2q3m11Us o ≤ h2q3m11A0 o := by unfold h2q3m11A0; omega
  have hAW : h2q3m11A0 o+h2q3m11Tot o mem (τ.val*o.NC+code) ≤ h2q3m11W o := by
    have := m11m_Tot_le o mem (τ.val*o.NC+code); unfold h2q3m11W; omega
  have hGU : h2q3m11Gp o+4*o.ng = h2q3m11Us o := rfl
  have hDGf : o.fr₀ ≤ h2q3m11Gp o := by unfold h2q3m11Gp h2q3m11DG; omega
  have hDGK : h2q3m11DG o+h2q3m11K o = h2q3m11Gp o := rfl
  have hDGU : h2q3m11DG o ≤ h2q3m11Us o := by omega
  unfold h2q3m11Match
  have hTcl := m11m_ctxloop A P c7a d o mem live τ code σ r hCl hH hd hcode hv g36 g37 hSt
  refine IEnds.seq _ hTcl ?_ (by unfold h2q3m11MatchT; omega)
  rintro σ1 r1 ⟨l1, hr1, hm1, hU⟩
  have hbel1 : ∀ y < o.fr₀, σ1.mem y = mem y := fun y hy => by
    rw [hm1 y (Or.inl (by omega))]; exact hMem.1 y hy
  have hMem1 : H2q3m11Mem o mem live (τ.val*o.NC+code) code σ1.mem r1 := by
    refine m11m_mem_gen o mem live _ code code σ.mem σ1.mem r r1 hMem hr1
      (fun y hy => hm1 y (Or.inl (by omega))) (fun e he => ?_)
      (fun s _ y h1 h2 => hm1 y (Or.inl (by have := s.isLt; omega)))
      (fun y h1 h2 => hm1 y (Or.inr ⟨h1, by omega⟩))
    obtain ⟨d1, d2⟩ := hMem.2.2.2.1 e he
    exact ⟨by rw [hm1 _ (Or.inl (by omega))]; exact d1, hr1 d2⟩
  have k1 : ∀ y, y ≠ 41 → y ≠ 42 → y ≠ 45 → σ1.loc y = σ.loc y := l1
  have g11' : σ1.loc 11 = (o.ng : ℤ) := by rw [k1 11 (by decide) (by decide) (by decide)]; exact g11
  have g12' : σ1.loc 12 = (o.grp : ℤ) := by rw [k1 12 (by decide) (by decide) (by decide)]; exact g12
  have g36' : σ1.loc 36 = (τ.val : ℤ) := by rw [k1 36 (by decide) (by decide) (by decide)]; exact g36
  have g37' : σ1.loc 37 = (code : ℤ) := by rw [k1 37 (by decide) (by decide) (by decide)]; exact g37
  have g38' : σ1.loc 38 = (h2q3m11S o mem (τ.val*o.NC+code) : ℤ) := by
    rw [k1 38 (by decide) (by decide) (by decide)]; exact h38
  obtain ⟨hsp, hrec⟩ := m11m_scanhyp o mem live hE (by omega) σ1 r1 (hMem.2.1.trans hr1) hbel1
  have hscan := m11d_scan_done lim P d σ1 r1 o.ng o.grp (h2q3m11S o mem (τ.val*o.NC+code))
    (h2q3m11S o mem (τ.val*o.NC+code+1)) (τ.val : ℤ) (code : ℤ) (m11m_dp o) hS g11' g12' g36' g37'
    g38' hsp hrec hlt hle (fun t h1 h2 => by
      have e1 := hbel1 (m11m_dp o t) (by have := m11m_dp_lt o mem live hE t h2; omega)
      have e2 := hbel1 (m11m_dp o t+1) (by have := m11m_dp_lt o mem live hE t h2; omega)
      rw [e1, e2]; exact hrun t h2 h1)
  refine IEnds.seq _ hscan ?_ (by unfold h2q3m11MatchT; omega)
  rintro σ2 r2 ⟨hm2, hr2, h40, hl2⟩
  subst hr2
  have hbel2 : ∀ y < o.fr₀, σ2.mem y = mem y := fun y hy => by rw [hm2]; exact hbel1 y hy
  have hlive2 : live ⊆ r2 := hMem.2.1.trans hr1
  have hfr := m11d_frame_done C Q Nb Mn ε ps lim x hp hn source plan b hb o mem σ2.mem live r2
    hRec hbel2 hlive2
  have hE2 : H2Q3MEnv C Q Nb Mn ε ps lim o σ2.mem r2 := ⟨hn, source, plan, b, hb, hfr.1⟩
  have hBW2 := hfr.2.1 hH.2.2.2.2.1
  have hdescs : ∀ s : Fin o.ng, h2q3m11S o mem (τ.val*o.NC+code) ≤ s.val →
      s.val < h2q3m11S o mem (τ.val*o.NC+code+1) →
      σ2.mem (o.descPtr s) = (τ.val : ℤ) ∧
        σ2.mem (o.descPtr s+1) = (h2Q3ClsCode (o.G.fam τ) (h2Q3ClsOf (o.G.fam τ) code) : ℤ) := by
    intro s h1 h2
    have hdl := m11m_dp_lt o mem live hE s.val s.isLt
    have hdp : m11m_dp o s.val = o.descPtr s := by simp [m11m_dp, s.isLt]
    rw [hdp] at hdl
    obtain ⟨e1, e2⟩ := hdesc s h1 h2
    rw [hbel2 _ (by omega), hbel2 _ (by omega), hcc, e1, e2]; exact ⟨rfl, rfl⟩
  have hU2 : H2Q3MUnits (o.G.fam τ) (selPolicy C (o.sel τ)) (h2Q3ClsOf (o.G.fam τ) code) σ2.mem
      r2 (h2q3m11Us o) (h2q3m11A0 o) := by rw [hm2]; exact hU
  obtain ⟨hS1, hle2, hLU, hTt, hTle⟩ := m11m_Lo_succ o mem hk (τ.val*o.NC+code)
  have e := m11m_run_card o mem (τ.val*o.NC+code)
  have hRunC := hR lim (d+1) o σ2.mem r2 τ (h2Q3ClsOf (o.G.fam τ) code)
    (h2q3m11S o mem (τ.val*o.NC+code)) (h2q3m11S o mem (τ.val*o.NC+code+1)) (h2q3m11Us o)
    (h2q3m11A0 o) (h2q3m11Gp o) (h2q3m11A0 o+h2q3m11Tot o mem (τ.val*o.NC+code)) (h2q3m11W o)
    hE2 hS (by omega) hv (le_of_lt hlt) hle hdescs hU2
    hDGf (by omega) (by omega) (by unfold h2q3m11W at hAW ⊢; omega)
    (by omega) hH.2.2.2.1 (by rw [← hL]; exact hw1) hBW2
  have hl2' : ∀ y, y ≠ 40 → y ≠ 43 → y ≠ 44 → σ2.loc y = σ1.loc y := hl2
  have f2 : ∀ y, y ≠ 40 → y ≠ 43 → y ≠ 44 → y ≠ 41 → y ≠ 42 → y ≠ 45 → σ2.loc y = σ.loc y :=
    fun y a b c d e f => by rw [hl2' y a b c, k1 y d e f]
  have a1 : σ2.loc 1 = (o.r₀ : ℤ) := by
    rw [f2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact g1
  have a38 : σ2.loc 38 = (h2q3m11S o mem (τ.val*o.NC+code) : ℤ) := by
    rw [f2 38 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h38
  have a17 : σ2.loc 17 = (h2q3m11Us o : ℤ) := by
    rw [f2 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact g17
  have a16 : σ2.loc 16 = (h2q3m11Gp o : ℤ) := by
    rw [f2 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact g16
  have a39 : σ2.loc 39 = ((h2q3m11A0 o+h2q3m11Tot o mem (τ.val*o.NC+code) : ℕ) : ℤ) := by
    rw [f2 39 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h39
  have a19 : σ2.loc 19 = (h2q3m11W o : ℤ) := by
    rw [f2 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h19
  refine H2q3s5.IEnds.callI hRunC (.cons (H2q3s5.IPR.var a1) (.cons (H2q3s5.IPR.var a38)
    (.cons (H2q3s5.IPR.var h40) (.cons (H2q3s5.IPR.var a17) (.cons (H2q3s5.IPR.var a16)
    (.cons (H2q3s5.IPR.var a39) (.cons (H2q3s5.IPR.var a19) .nil))))))) (by omega) ?_ ?_
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]
    unfold h2q3m11MatchT h2q3m11RunB
    omega
  rintro ret μ' r' ⟨vpn, hret, hso, hlive', hall⟩ σ3 l39 lk hm3
  have hK3 : ∀ y, y ≠ 39 → σ3.loc y = σ2.loc y := lk
  refine H2q3s5.IEnds.setL (H2q3s5.IPR.var (σ := σ3) (r := r') (x := 40) (z := (h2q3m11S o mem
    (τ.val*o.NC+code+1) : ℤ)) (by rw [hK3 40 (by decide)]; exact h40)) ?_ ?_
  · simp only [Expr.cost]
    unfold h2q3m11MatchT h2q3m11RunB
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]
    omega
  intro σ4 l38 lk4 hm4
  have hK : M11mKeep σ σ4 := fun y a b c d' e' f' g' h' i' j' => by
    rw [lk4 y c, hK3 y d', hl2' y e' h' i', k1 y f' g' j']
  refine ⟨by rw [m11m_keep_loc hK 36 (by simp)]; exact g36,
    by rw [m11m_keep_loc hK 37 (by simp)]; exact g37,
    m11m_regs_of o hReg hK, by rw [m11m_keep_loc hK 19 (by simp)]; exact h19, l38, ?_, ?_⟩
  · rw [lk4 39 (by decide), l39, hret, hTt, ← e]
    push_cast; ring
  · rw [hm4, hm3]
    have hs0 : ∀ y, y < o.fr₀ → μ' y = mem y := fun y hy => by
      rw [hso y ⟨Or.inl (by omega), fun s _ _ => Or.inl (by omega)⟩]; exact hbel2 y hy
    have hfr' := m11d_frame_done C Q Nb Mn ε ps lim x hp hn source plan b hb o mem μ' live r' hRec
      hs0 (hlive2.trans hlive')
    exact m11m_mem_run o mem live _ code (h2Q3MWs (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ)
      (h2Q3ClsOf (o.G.fam τ) code) o.D.count) σ1.mem μ' r2 r' hMem1 hlive' hk vpn
      ⟨by rw [← hm2]; exact hso, hall⟩ (fun s β cc => hfr'.2.2 s β cc)

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM11StepA` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg M11 `driver`: leaf `m11d_step` (prefix `m11m_`)

Part A: the loop state under register changes and when the key has no records.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {Mn : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

/-- The loop state only reads the registers `0 … 39` outside the temporaries. -/
theorem m11m_st_of_loc (o : H2Q3MObj C x hp) {mem : ℕ → ℤ} {live : Set ℤ} {j dc : ℕ} {σ σ' : State}
    {r : Set ℤ} (h : H2q3m11St o mem live j dc σ r)
    (hl : ∀ y, y ≠ 28 → y ≠ 30 → y ≠ 40 → y ≠ 41 → y ≠ 42 → y ≠ 43 → y ≠ 44 → y ≠ 45 →
      σ'.loc y = σ.loc y) (hm : σ'.mem = σ.mem) : H2q3m11St o mem live j dc σ' r := by
  obtain ⟨hR, h19, h38, h39, hM⟩ := h
  refine ⟨m11m_regs_of o hR (fun y a b c d e f g h i j' => hl y a b e f g h i j'), ?_, ?_, ?_, ?_⟩
  · rw [hl 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)]; exact h19
  · rw [hl 38 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)]; exact h38
  · rw [hl 39 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)]; exact h39
  · rw [hm]; exact hM

/-- The record at `S j` is of key `j` iff the descriptor test passes. -/
theorem m11m_hit_iff (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ)
    (hE : H2Q3MEnv C Q Nb Mn ε ps lim o mem live) (τ : Fin o.T) (code : ℕ) (hc : code < o.NC) :
    h2q3m11S o mem (τ.val*o.NC+code) < h2q3m11S o mem (τ.val*o.NC+code+1) ↔
      (h2q3m11S o mem (τ.val*o.NC+code) < o.ng ∧
        mem (m11m_dp o (h2q3m11S o mem (τ.val*o.NC+code))) = (τ.val : ℤ) ∧
        mem (m11m_dp o (h2q3m11S o mem (τ.val*o.NC+code))+1) = (code : ℤ)) := by
  obtain ⟨-, hk, hd, -⟩ := m11d_keys_done C Q Nb Mn ε ps lim o mem live hE
  have hle : h2q3m11S o mem (τ.val*o.NC+code+1) ≤ o.ng := by
    have := Finset.card_le_univ (h2q3m11Lo o mem (τ.val*o.NC+code+1)); simpa [h2q3m11S] using this
  constructor
  · intro hlt
    have hs0 : h2q3m11S o mem (τ.val*o.NC+code) < o.ng := by omega
    refine ⟨hs0, ?_⟩
    have hdp : m11m_dp o (h2q3m11S o mem (τ.val*o.NC+code)) =
        o.descPtr ⟨h2q3m11S o mem (τ.val*o.NC+code), hs0⟩ := by simp [m11m_dp, hs0]
    rw [hdp]
    exact (hd τ code ⟨_, hs0⟩ hc).1 ((m11m_key_iff o mem hk _ ⟨_, hs0⟩ le_rfl).2 hlt)
  · rintro ⟨hs0, e1, e2⟩
    have hdp : m11m_dp o (h2q3m11S o mem (τ.val*o.NC+code)) =
        o.descPtr ⟨h2q3m11S o mem (τ.val*o.NC+code), hs0⟩ := by simp [m11m_dp, hs0]
    rw [hdp] at e1 e2
    exact (m11m_key_iff o mem hk _ ⟨_, hs0⟩ le_rfl).1 ((hd τ code ⟨_, hs0⟩ hc).2 ⟨e1, e2⟩)

/-- No record of key `j`: the state at `j+1` is the state at `j`. -/
theorem m11m_st_stay (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ)
    (hk : ∀ (j : ℕ) (s : Fin o.ng), s ∈ h2q3m11Lo o mem j ↔ s.val < h2q3m11S o mem j) (j dc : ℕ)
    (σ : State) (r : Set ℤ) (h : H2q3m11St o mem live j dc σ r)
    (hn : ¬ h2q3m11S o mem j < h2q3m11S o mem (j+1)) : H2q3m11St o mem live (j+1) dc σ r := by
  obtain ⟨e1, e2⟩ := m11m_Lo_stay o mem hk j hn
  obtain ⟨-, -, hLU, -, -⟩ := m11m_Lo_succ o mem hk j
  have hR : m11m_Run o mem j = ∅ := by
    ext s; simp only [m11m_Run, Finset.mem_filter, Finset.mem_univ, true_and]
    simp; omega
  have hL : h2q3m11Lo o mem (j+1) = h2q3m11Lo o mem j := by rw [hLU, hR]; simp
  obtain ⟨hR0, h19, h38, h39, hM⟩ := h
  refine ⟨hR0, h19, by rw [e1]; exact h38, by rw [e2]; exact h39, ?_⟩
  unfold H2q3m11Mem at hM ⊢
  rw [hL, e2]; exact hM

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM11StepB` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg M11 `driver`: leaf `m11d_step` (prefix `m11m_`)

Part B: the match test of `h2q3m11Step` on registers (abstract in the record `s` and the
descriptor pointer `d`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The match test of the step. -/
def m11mTest (m : Stmt) : Stmt :=
  .ite (v 38 <' v 11)
    (.set 43 (M ((v 12 +' (k 5 *' v 38)) +' k 3)) ;;
      .ite (M (v 43) =' v 36) (.ite (M (v 43 +' k 1) =' v 37) m .skip) .skip)
    .skip

/-- The facts the test reads. -/
structure M11mTestIn (lim : Limits) (σ : State) (r : Set ℤ) (s ng grp dp : ℕ) (τc code : ℤ) :
    Prop where
  g11 : σ.loc 11 = (ng : ℤ)
  g12 : σ.loc 12 = (grp : ℤ)
  g36 : σ.loc 36 = τc
  g37 : σ.loc 37 = code
  g38 : σ.loc 38 = (s : ℤ)
  hsp : grp+5*ng+3 ≤ lim.space
  hrec : s < ng → σ.mem (grp+5*s+3) = (dp : ℤ) ∧ ((grp+5*s+3 : ℕ) : ℤ) ∈ r ∧ dp+1 < lim.space ∧
    ((dp : ℕ) : ℤ) ∈ r ∧ ((dp+1 : ℕ) : ℤ) ∈ r

theorem m11m_test_miss {m : Stmt} {σ : State} {r : Set ℤ} {s ng grp dp : ℕ} {τc code : ℤ}
    (hS : Std lim) (hi : M11mTestIn lim σ r s ng grp dp τc code)
    (hmiss : ¬ (s < ng ∧ σ.mem dp = τc ∧ σ.mem (dp+1) = code)) :
    IEnds lim P d (m11mTest m) σ r 50 fun σ' r' =>
      σ'.mem = σ.mem ∧ r' = r ∧ ∀ y, y ≠ 43 → σ'.loc y = σ.loc y := by
  have hw := hS.const_le
  have hspw := hS.space_le
  have hsp := hi.hsp
  have cS : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hspw
  have hsk : ∀ T, IEnds lim P d (.skip : Stmt) σ r T fun σ' r' =>
      σ'.mem = σ.mem ∧ r' = r ∧ ∀ y, y ≠ 43 → σ'.loc y = σ.loc y :=
    fun T => IEnds.skip ⟨rfl, rfl, fun _ _ => rfl⟩
  have c1 := H2q3s5.ICR.lt (lim := lim) (r := r) (H2q3s5.IPR.var hi.g38) (H2q3s5.IPR.var hi.g11)
  unfold m11mTest
  refine H2q3s5.IEnds.iteL c1 (fun h => ?_) (fun h => (hsk _)) (by simp [Cond.cost, Expr.cost])
  have hs : s < ng := by exact_mod_cast h
  obtain ⟨hm, hl, hd1, hdl, hd1l⟩ := hi.hrec hs
  refine H2q3s5.IEnds.setI (z := (dp : ℤ)) (H2q3s5.IPR.load (H2q3s5.IPR.addN
    (H2q3s5.IPR.addN (H2q3s5.IPR.var hi.g12) (H2q3s5.IPR.mulN (H2q3s5.IPR.const (n := 5) (by omega))
      (H2q3s5.IPR.var hi.g38) (cS _ (by omega))) (cS _ (by omega)))
    (H2q3s5.IPR.const (n := 3) (by omega)) (cS _ (by omega))) (by omega) hm hl)
    (by simp [Expr.cost]) fun σ1 a1 o1 m1 => ?_
  have k36 : σ1.loc 36 = τc := by rw [o1 36 (by decide)]; exact hi.g36
  have k37 : σ1.loc 37 = code := by rw [o1 37 (by decide)]; exact hi.g37
  have hq : ∀ T, IEnds lim P d (.skip : Stmt) σ1 r T fun σ' r' =>
      σ'.mem = σ.mem ∧ r' = r ∧ ∀ y, y ≠ 43 → σ'.loc y = σ.loc y :=
    fun T => IEnds.skip ⟨by rw [m1], rfl, fun y hy => by rw [o1 y hy]⟩
  have l1 : H2q3s5.IPR lim σ1 r (M (v 43)) (σ.mem dp) :=
    H2q3s5.IPR.load (H2q3s5.IPR.var a1) (by omega) (by rw [m1]) hdl
  have c2 := H2q3s5.ICR.eq l1 (H2q3s5.IPR.var k36)
  refine H2q3s5.IEnds.iteL c2 (fun h2 => ?_) (fun _ => hq _) (by simp [Cond.cost, Expr.cost])
  have l3 : H2q3s5.IPR lim σ1 r (M (v 43 +' k 1)) (σ.mem (dp+1)) :=
    H2q3s5.IPR.load (H2q3s5.IPR.addN (H2q3s5.IPR.var a1) (H2q3s5.IPR.const (n := 1) (by omega))
      (cS _ (by omega))) (by omega) (by rw [m1]) hd1l
  have c3 := H2q3s5.ICR.eq l3 (H2q3s5.IPR.var k37)
  exact H2q3s5.IEnds.iteL c3 (fun h3 => absurd ⟨hs, h2, h3⟩ hmiss) (fun _ => hq _)
    (by simp [Cond.cost, Expr.cost])

theorem m11m_test_hit {m : Stmt} {σ : State} {r : Set ℤ} {s ng grp dp : ℕ} {τc code : ℤ}
    {T : ℕ} {Qm : State → Set ℤ → Prop}
    (hS : Std lim) (hi : M11mTestIn lim σ r s ng grp dp τc code)
    (hs : s < ng) (h2 : σ.mem dp = τc) (h3 : σ.mem (dp+1) = code)
    (hm : ∀ σ1 : State, σ1.loc 43 = (dp : ℤ) → (∀ y, y ≠ 43 → σ1.loc y = σ.loc y) →
      σ1.mem = σ.mem → IEnds lim P d m σ1 r T Qm) :
    IEnds lim P d (m11mTest m) σ r (T+50) Qm := by
  have hw := hS.const_le
  have hspw := hS.space_le
  have hsp := hi.hsp
  have cS : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hspw
  have c1 := H2q3s5.ICR.lt (lim := lim) (r := r) (H2q3s5.IPR.var hi.g38) (H2q3s5.IPR.var hi.g11)
  unfold m11mTest
  refine H2q3s5.IEnds.iteL c1 (fun h => ?_) (fun h => absurd (by exact_mod_cast hs) h)
    (by simp [Cond.cost, Expr.cost])
  obtain ⟨hm0, hl, hd1, hdl, hd1l⟩ := hi.hrec hs
  refine H2q3s5.IEnds.setI (z := (dp : ℤ)) (H2q3s5.IPR.load (H2q3s5.IPR.addN
    (H2q3s5.IPR.addN (H2q3s5.IPR.var hi.g12) (H2q3s5.IPR.mulN (H2q3s5.IPR.const (n := 5) (by omega))
      (H2q3s5.IPR.var hi.g38) (cS _ (by omega))) (cS _ (by omega)))
    (H2q3s5.IPR.const (n := 3) (by omega)) (cS _ (by omega))) (by omega) hm0 hl)
    (by simp [Expr.cost]) fun σ1 a1 o1 m1 => ?_
  have k36 : σ1.loc 36 = τc := by rw [o1 36 (by decide)]; exact hi.g36
  have k37 : σ1.loc 37 = code := by rw [o1 37 (by decide)]; exact hi.g37
  have l1 : H2q3s5.IPR lim σ1 r (M (v 43)) (σ.mem dp) :=
    H2q3s5.IPR.load (H2q3s5.IPR.var a1) (by omega) (by rw [m1]) hdl
  have c2 := H2q3s5.ICR.eq l1 (H2q3s5.IPR.var k36)
  refine H2q3s5.IEnds.iteL c2 (fun _ => ?_) (fun h => absurd h2 h) (by simp [Cond.cost, Expr.cost])
  have l3 : H2q3s5.IPR lim σ1 r (M (v 43 +' k 1)) (σ.mem (dp+1)) :=
    H2q3s5.IPR.load (H2q3s5.IPR.addN (H2q3s5.IPR.var a1) (H2q3s5.IPR.const (n := 1) (by omega))
      (cS _ (by omega))) (by omega) (by rw [m1]) hd1l
  have c3 := H2q3s5.ICR.eq l3 (H2q3s5.IPR.var k37)
  refine H2q3s5.IEnds.iteL c3 (fun _ => ?_) (fun h => absurd h3 h) (by simp [Cond.cost, Expr.cost])
  exact (hm σ1 a1 o1 m1).mono (by simp [Cond.cost, Expr.cost]) fun _ _ h => h

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM11StepC` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg M11 `driver`: leaf `m11d_step` (prefix `m11m_`)

Part C: the odometer tail.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {Mn : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {P : Program} {d : ℕ}

theorem m11m_nmax_w (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ)
    (hH : H2q3m11Hyp C Q Nb Mn ε ps lim o mem live) (hT : 0 < o.T) {j dc : ℕ} {σ : State}
    {r : Set ℤ} (hSt : H2q3m11St o mem live j dc σ r) : (o.nmax : ℤ) ≤ lim.word := by
  obtain ⟨hE, hS, hcells, -⟩ := hH
  have hspw := hS.space_le
  have hNC : o.NC = (o.nmax+1)^(o.F*(o.L+1)) := by
    obtain ⟨hn, source, plan, b, hb, hRec⟩ := hE
    exact hRec.2.2.2.2.2.2.2.2.2
  have hF0 : 0 < o.F := by
    obtain ⟨hn, source, plan, b, hb, hRec⟩ := hE
    obtain ⟨-, -, -, hbase, -⟩ := hRec
    obtain ⟨-, hDict, -⟩ := hbase
    exact hDict.1
  have hFC : 10+o.T*o.F ≤ h2Q3MFillCells o.G C o.sel o.smp o.O o.ng := by
    unfold h2Q3MFillCells; omega
  have hNCs : o.NC ≤ lim.space := by
    obtain ⟨-, -, -, -, -, -, hG, -⟩ := hSt
    obtain ⟨L, nmax, unitTab, nTab, cat, polTab, -, hgIn, -, -, -, -, -, -, -, -, hpolIn⟩ := hG
    have h1 : o.NC ≤ o.T*o.NC*o.F*2 := by
      have : 1 ≤ o.T*o.F*2 := by have := Nat.mul_pos hT hF0; omega
      calc o.NC = o.NC*1 := (mul_one _).symm
        _ ≤ o.NC*(o.T*o.F*2) := Nat.mul_le_mul_left _ this
        _ = o.T*o.NC*o.F*2 := by ring
    have h2 := hpolIn.2.1
    have h3 : h2q3m11DG o ≤ lim.space := by unfold h2q3m11DG; omega
    omega
  have hle : o.nmax+1 ≤ o.NC := by
    rw [hNC]; exact Nat.le_self_pow (Nat.pos_iff_ne_zero.mp (Nat.mul_pos hF0 (Nat.succ_pos o.L))) _
  exact le_trans (by exact_mod_cast (show o.nmax ≤ lim.space by omega)) hspw

/-- The odometer tail after the match test. -/
theorem m11m_tail (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ)
    (hH : H2q3m11Hyp C Q Nb Mn ε ps lim o mem live) (hT : 0 < o.T) (j code : ℕ)
    (σ : State) (r : Set ℤ) (hSt : H2q3m11St o mem live j code σ r) :
    IEnds lim P d (.set 30 (k 1) ;; Stmt.for 28 (v 35) h2q3s7cOdoStep) σ r
      (40*h2q3m11K o+10) fun σ' r' => (∀ y, y ≠ 28 → y ≠ 30 → σ'.loc y = σ.loc y) ∧
        H2q3m11St o mem live j (code+1) σ' r' := by
  have hS := hH.2.1
  have hcells := hH.2.2.1
  obtain ⟨hn, source, plan, b, hb, hRec⟩ := id hH.1
  have hnw := m11m_nmax_w o mem live hH hT hSt
  obtain ⟨hW3, -⟩ := m11d_lay_done C Q Nb Mn ε ps lim o mem live hH.1 hT
  obtain ⟨hReg, h19, h38, h39, hMem⟩ := id hSt
  obtain ⟨g1, g2, g7, g8, g9, g10, g11, g12, g13, g15, g16, g17, g18, g21, g35⟩ := id hReg
  have hDGK : h2q3m11DG o+h2q3m11K o = h2q3m11Gp o := rfl
  have hGU : h2q3m11Gp o+4*o.ng = h2q3m11Us o := rfl
  have hUA : h2q3m11Us o ≤ h2q3m11A0 o := by unfold h2q3m11A0; omega
  have hAW : h2q3m11A0 o ≤ h2q3m11W o := by unfold h2q3m11W; omega
  have hmem := hMem
  obtain ⟨m1, m2, m3, m4, vp, m5⟩ := hmem
  refine (H2q3s5.h2q3s7c_odo (lim := lim) (P := P) (d := d) hS g15 g21 g35 (by omega) hnw m4).mono
    le_rfl ?_
  rintro σ' r' ⟨hl, hr, hdig, hz⟩
  refine ⟨fun y a b => hl y a b, ?_⟩
  have hK : M11mKeep σ σ' := fun y a b c e f g h i j' k' => hl y a b
  refine ⟨m11m_regs_of o hReg hK, ?_, ?_, ?_, ?_⟩
  · rw [hl 19 (by decide) (by decide)]; exact h19
  · rw [hl 38 (by decide) (by decide)]; exact h38
  · rw [hl 39 (by decide) (by decide)]; exact h39
  · exact m11m_mem_gen o mem live j code (code+1) σ.mem σ'.mem r r' hMem hr
      (fun z hz' => hz z (Or.inl hz')) hdig
      (fun s _ y h1 h2 => hz y (Or.inr (by have := s.isLt; omega)))
      (fun y h1 h2 => hz y (Or.inr (by omega)))

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM11StepD` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg M11 `driver`: leaf `m11d_step` (prefix `m11m_`)

The composition: match test, `match`, odometer.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

set_option maxHeartbeats 4000000 in
theorem m11d_step_done : type_of% @m11d_step := by
  intro C Q Nb Mn ε ps A P c7a c10 lim d x _ hp o mem live τ code σ r hCl hR hH hd hcode g36 g37
    hSt
  have hE := hH.1
  have hS := hH.2.1
  have hcells := hH.2.2.1
  have hT : 0 < o.T := by have := τ.isLt; omega
  obtain ⟨-, hk, -, -⟩ := m11d_keys_done C Q Nb Mn ε ps lim o mem live hE
  obtain ⟨hn, source, plan, b, hb, hRec⟩ := id hE
  have hr11 : o.r₀+11 ≤ o.fr₀ := hRec.2.2.1
  have hgr : o.grp+5*o.ng+3 ≤ lim.space := by
    obtain ⟨-, -, -, -, -, -, -, -, hR9, -⟩ := hRec
    have := hR9.2.1
    omega
  obtain ⟨hReg, h19, h38, h39, hMem⟩ := id hSt
  obtain ⟨g1, g2, g7, g8, g9, g10, g11, g12, g13, g15, g16, g17, g18, g21, g35⟩ := id hReg
  obtain ⟨hsp, hrec⟩ := m11m_scanhyp o mem live hE (by omega) σ r hMem.2.1 hMem.1
  have hin : M11mTestIn lim σ r (h2q3m11S o mem (τ.val*o.NC+code)) o.ng o.grp
      (m11m_dp o (h2q3m11S o mem (τ.val*o.NC+code))) (τ.val : ℤ) (code : ℤ) :=
    ⟨g11, g12, g36, g37, h38, hgr, fun h => hrec _ h⟩
  have hiff := m11m_hit_iff o mem live hE τ code hcode
  have hStepT : h2q3m11StepT o mem c7a c10 τ code =
      40*h2q3m11K o+60+(if h2q3m11S o mem (τ.val*o.NC+code) <
        h2q3m11S o mem (τ.val*o.NC+code+1) then h2q3m11MatchT o mem c7a c10 τ code else 0) := rfl
  unfold h2q3m11Step
  by_cases hlt : h2q3m11S o mem (τ.val*o.NC+code) < h2q3m11S o mem (τ.val*o.NC+code+1)
  · obtain ⟨hs, e1, e2⟩ := hiff.1 hlt
    have hd1 := m11m_dp_lt o mem live hE _ hs
    rw [← hMem.1 _ (by omega)] at e1
    rw [← hMem.1 _ (by omega)] at e2
    rw [hStepT, if_pos hlt]
    refine IEnds.seq (h2q3m11MatchT o mem c7a c10 τ code+50)
      (m11m_test_hit (Qm := fun σ' r' => σ'.loc 36 = (τ.val : ℤ) ∧ σ'.loc 37 = (code : ℤ) ∧
        H2q3m11St o mem live (τ.val*o.NC+code+1) code σ' r') hS hin hs e1 e2
      (fun σ1 l43 lk m1 => ?_)) ?_ (by omega)
    · have hl : ∀ y, y ≠ 28 → y ≠ 30 → y ≠ 40 → y ≠ 41 → y ≠ 42 → y ≠ 43 → y ≠ 44 → y ≠ 45 →
          σ1.loc y = σ.loc y := fun y _ _ _ _ _ h _ _ => lk y h
      exact m11d_match_done C Q Nb Mn ε ps A P c7a c10 lim d o mem live τ code σ1 r hCl hR hH
        hd hcode (by rw [lk 36 (by decide)]; exact g36) (by rw [lk 37 (by decide)]; exact g37)
        (m11m_st_of_loc o hSt hl m1) hlt
    · rintro σ' r' ⟨l36, l37, hSt'⟩
      refine (m11m_tail (P := P) (d := d) o mem live hH hT _ _ σ' r' hSt').mono (by omega) ?_
      rintro σ'' r'' ⟨hl, hSt''⟩
      exact ⟨by rw [hl 36 (by decide) (by decide)]; exact l36,
        by rw [hl 37 (by decide) (by decide)]; exact l37, hSt''⟩
  · have hmiss : ¬ (h2q3m11S o mem (τ.val*o.NC+code) < o.ng ∧
        σ.mem (m11m_dp o (h2q3m11S o mem (τ.val*o.NC+code))) = (τ.val : ℤ) ∧
        σ.mem (m11m_dp o (h2q3m11S o mem (τ.val*o.NC+code))+1) = (code : ℤ)) := by
      intro ⟨a, b', c'⟩
      have hd1 := m11m_dp_lt o mem live hE _ a
      rw [hMem.1 _ (by omega)] at b'
      rw [hMem.1 _ (by omega)] at c'
      exact hlt (hiff.2 ⟨a, b', c'⟩)
    rw [hStepT, if_neg hlt]
    refine IEnds.seq 50 (m11m_test_miss (P := P) (d := d) (m := h2q3m11Match A.ctx A.run) hS hin hmiss)
      ?_ (by omega)
    rintro σ' r' ⟨m1, rfl, hl⟩
    have hl' : ∀ y, y ≠ 28 → y ≠ 30 → y ≠ 40 → y ≠ 41 → y ≠ 42 → y ≠ 43 → y ≠ 44 → y ≠ 45 →
        σ'.loc y = σ.loc y := fun y _ _ _ _ _ h _ _ => hl y h
    have hSt1 := m11m_st_stay o mem live hk _ _ σ' r' (m11m_st_of_loc o hSt hl' m1) hlt
    refine (m11m_tail (P := P) (d := d) o mem live hH hT _ _ σ' r' hSt1).mono (by omega) ?_
    rintro σ'' r'' ⟨hl2, hSt''⟩
    exact ⟨by rw [hl2 36 (by decide) (by decide), hl 36 (by decide)]; exact g36,
      by rw [hl2 37 (by decide) (by decide), hl 37 (by decide)]; exact g37, hSt''⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX6UStep` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, shells X6: one `scat` call of the unit loop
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

theorem osx6_Ws_mono {a b : ℕ} (h : a ≤ b) : h2Q3OSWs a ≤ h2Q3OSWs b := by
  unfold h2Q3OSWs
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (Nat.pow_le_pow_right (by norm_num) h)

theorem osx6_cap_mono {a b : ℕ} (h : a ≤ b) : (a+2)*2^a ≤ (b+2)*2^b :=
  Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by norm_num) h)

section

variable {C : MixCert} {Q : H2MDictReq} {ps : PlanStage} {x : OracleInst} [NeZero x.p]
  {hp : 0 < x.p}

/-- The space needed by the call of unit `k`. -/
theorem osx6_ucap (o : H2Q3OSObj C x hp) {lim : Limits}
    (hspc : o.fr₀+h2Q3OSCells o ≤ lim.space) (τ : Fin o.T) (f : Fin o.F)
    (hn : (o.U τ f).n ≤ h2QSites x hp) {e : ℕ}
    (hehi : e ≤ o.fr₀+h2Q3OSWs (h2QSites x hp)+o.T*o.F*((o.L+1)*2)+
      osx6Pre o (τ.val*o.F+f.val)) :
    e+h2Q3OSCatCellsU (o.U τ f)+((o.U τ f).n+2)*2^(o.U τ f).n ≤ lim.space := by
  have h1 := osx6Pre_succ o τ f
  have h2 : osx6Pre o (τ.val*o.F+f.val+1) ≤ osx6Pre o (o.T*o.F) :=
    osx6Pre_mono o (by have := h2q3_idx_lt τ.isLt f.isLt; omega)
  rw [osx6Pre_total] at h2
  have h3 := osx6_cap_mono hn
  have h4 : o.T*o.F*((o.L+1)*2) = o.T*o.F*(o.L+1)*2 := by ring
  unfold h2Q3OSCells at hspc
  omega

theorem osx6_a_cnt {cat k k' TF L1 e : ℕ} (hk : k+1 ≤ k') (hk' : k' < TF)
    (he : cat+TF*L1 ≤ e) (hL : 0 < L1) :
    cat+k'*L1 < e ∧ cat+k*L1+L1 ≤ cat+k'*L1 ∧ cat ≤ cat+k'*L1 := by
  have h1 : (k'+1)*L1 ≤ TF*L1 := Nat.mul_le_mul_right _ hk'
  have h2 : (k+1)*L1 ≤ k'*L1 := Nat.mul_le_mul_right _ hk
  refine ⟨by nlinarith, by nlinarith, by omega⟩

theorem osx6_a_old {cat k k' TF Lp t i e : ℕ} (hk : k'+1 ≤ k) (hk' : k < TF) (ht : t < Lp) (hi : i < 2)
    (he : cat+TF*(Lp*2) ≤ e) :
    cat+(k'*Lp+t)*2+i < cat+k*(Lp*2) ∧ cat ≤ cat+(k'*Lp+t)*2+i ∧ cat+(k'*Lp+t)*2+i < e := by
  have h1 : (k'+1)*(Lp*2) ≤ k*(Lp*2) := Nat.mul_le_mul_right _ hk
  have h2 : k*(Lp*2) ≤ TF*(Lp*2) := Nat.mul_le_mul_right _ hk'.le
  have h3 : (k'*Lp+t)*2+i < (k'+1)*(Lp*2) := by nlinarith
  refine ⟨by omega, by omega, by omega⟩

theorem osx6_a_ptr {cat k TF Lp ptr y e : ℕ} (hk : k < TF) (hp : cat+TF*Lp*2 ≤ ptr) (hy : ptr ≤ y)
    (hye : y < e) :
    cat+k*(Lp*2)+Lp*2 ≤ y ∧ cat ≤ y ∧ y < e := by
  have h1 : (k+1)*(Lp*2) ≤ TF*(Lp*2) := Nat.mul_le_mul_right _ hk
  have h2 : TF*Lp*2 = TF*(Lp*2) := by ring
  refine ⟨by nlinarith, by omega, hye⟩

/-- Positions: the unit words, the count cells and the catalogs are below/above the `scat` regions. -/
theorem osx6_ucall {c4 : ℕ} {A : H2Q3OSAddr} {P : Program} (hscat : H2Q3OSCatSpec c4 A P)
    {lim : Limits} (d : ℕ) (o : H2Q3OSObj C x hp) {μin μ : ℕ → ℤ} {live live0 r : Set ℤ}
    {ra ctx dsc geo pt ut : ℕ} (hf : OSX6Facts o μin live0 ra ctx dsc geo pt ut) (hl0 : live0 ⊆ live)
    (hS : Std lim) (hd : d+6 ≤ lim.depth) (hw : ((h2Q3OSWord x hp : ℕ) : ℤ) ≤ lim.word)
    (hspc : o.fr₀+h2Q3OSCells o ≤ lim.space) (nS : ∀ τ f, (o.U τ f).n ≤ h2QSites x hp)
    (hunit : ∀ τ f, (o.U τ f).L = o.L) {e : ℕ} (τ : Fin o.T) (f : Fin o.F)
    (hI : OSX6Inv o μin μ live r (o.fr₀+h2Q3OSWs (h2QSites x hp)) e (τ.val*o.F+f.val)) :
    IMeets lim P A.scat d [(((o.U τ f).n : ℕ) : ℤ),(((o.U τ f).L : ℕ) : ℤ),
      ((ut+(τ.val*o.F+f.val)*(o.L+2) : ℕ) : ℤ),(o.fr₀ : ℤ),
      ((o.fr₀+h2Q3OSWs (h2QSites x hp)+(τ.val*o.F+f.val)*((o.L+1)*2) : ℕ) : ℤ),(e : ℤ)] μ r
      (c4*h2Q3OSCatW (o.U τ f).n (o.U τ f).L)
      (fun ret μ' r' => ∃ e' : ℕ, ret = (e' : ℤ) ∧
        OSX6Inv o μin μ' live r' (o.fr₀+h2Q3OSWs (h2QSites x hp)) e' (τ.val*o.F+f.val+1)) := by
  set S := h2QSites x hp with hSdef
  set cat := o.fr₀+h2Q3OSWs S with hcat
  have hkT : (τ.val*o.F+f.val) < o.T*o.F := h2q3_idx_lt τ.isLt f.isLt
  have hUL := hunit τ f
  have hn := nS τ f
  have hWs := osx6_Ws_mono hn
  have hr0 := hf.rfr
  have hutb := hf.utb
  have hu1 : ((τ.val*o.F+f.val)+1)*(o.L+2) ≤ o.T*o.F*(o.L+2) := Nat.mul_le_mul_right _ hkT
  have hu : ut+(τ.val*o.F+f.val)*(o.L+2)+(o.L+2) ≤ o.fr₀ := by
    have : ((τ.val*o.F+f.val)+1)*(o.L+2) = (τ.val*o.F+f.val)*(o.L+2)+(o.L+2) := by ring
    omega
  have hk1 : ((τ.val*o.F+f.val)+1)*((o.L+1)*2) ≤ o.T*o.F*((o.L+1)*2) := Nat.mul_le_mul_right _ hkT
  have hk2 : ((τ.val*o.F+f.val)+1)*((o.L+1)*2) = (τ.val*o.F+f.val)*((o.L+1)*2)+(o.L+1)*2 := by ring
  have hws : o.fr₀+h2Q3OSWs (o.U τ f).n ≤ cat+(τ.val*o.F+f.val)*((o.L+1)*2) := by omega
  have hidx : cat+(τ.val*o.F+f.val)*((o.L+1)*2)+2*((o.U τ f).L+1) ≤ e := by
    have := hI.elo
    rw [hUL]
    omega
  have hcap := osx6_ucap o hspc τ f hn hI.ehi
  have hwU : (((16^(o.U τ f).n : ℕ)) : ℤ) ≤ lim.word := by
    refine le_trans ?_ hw
    exact_mod_cast le_trans (Nat.pow_le_pow_right (by norm_num) hn) (by unfold h2Q3OSWord; exact Nat.le_add_right _ _)
  have hSeg : Seg μ (ut+(τ.val*o.F+f.val)*(o.L+2)) (((o.U τ f).h : ℤ) :: (List.range ((o.U τ f).L+1)).map
      fun t => (((o.U τ f).sizes t : ℕ) : ℤ)) := by
    refine (hf.unitSeg τ f).congr fun i hi => ?_
    refine hI.below _ ?_
    simp only [List.length_cons, List.length_map, List.length_range] at hi
    have := hUL; rw [hUL] at hi
    omega
  have hspan : oracleLightDenseSpan r (ut+(τ.val*o.F+f.val)*(o.L+2)) ((o.U τ f).L+2) := by
    rw [hUL]; exact h2q3_dense_mono (hl0.trans hI.live) (hf.unitD τ f)
  have hsc := hscat lim d (o.U τ f) μ r (ut+(τ.val*o.F+f.val)*(o.L+2)) o.fr₀ (cat+(τ.val*o.F+f.val)*((o.L+1)*2)) e hSeg
    hspan (by rw [hUL]; omega) hws hidx hcap hS hd hwU
  refine hsc.mono le_rfl ?_
  rintro ret μ' r' ⟨e', hret, helo, hehi, hsame, hr, hdidx, hcatl⟩
  refine ⟨e', hret, ?_⟩
  have hL1pos : 0 < (o.L+1)*2 := by omega
  have hkeep : ∀ y, y < e → (y < o.fr₀ ∨ cat ≤ y) →
      (y < cat+(τ.val*o.F+f.val)*((o.L+1)*2) ∨ cat+(τ.val*o.F+f.val)*((o.L+1)*2)+(o.L+1)*2 ≤ y) →
      μ' y = μ y := by
    intro y hy h1 h2
    refine hsame y ⟨?_, ?_, ?_⟩
    · rcases h1 with h | h
      · exact Or.inl h
      · exact Or.inr (by clear * - h hcat hWs; omega)
    · rcases h2 with h | h
      · exact Or.inl h
      · exact Or.inr (by rw [hUL]; clear * - h; omega)
    · exact Or.inl hy
  have helo' := hI.elo
  have hWse : o.fr₀ ≤ cat := by clear * - hcat; omega
  have hTF := hI.elo
  refine ⟨fun y hy => ?_, fun τ' f' hk' => ?_, fun τ' f' hk' => ⟨?_, fun t => ?_⟩, le_trans hI.elo helo, ?_,
    hI.live.trans hr⟩
  · rw [hkeep y (by clear * - hy hWse helo'; omega) (Or.inl hy) (Or.inl (by clear * - hy hWse; omega))]
    exact hI.below y hy
  · have hkt : τ'.val*o.F+f'.val < o.T*o.F := h2q3_idx_lt τ'.isLt f'.isLt
    obtain ⟨c1, c2, c3⟩ := osx6_a_cnt hk' hkt hI.elo hL1pos
    rw [hkeep _ c1 (Or.inr c3) (Or.inr c2)]
    exact hI.cnt τ' f' (by omega)
  · by_cases hlt : τ'.val*o.F+f'.val < τ.val*o.F+f.val
    · exact h2q3_dense_mono hr (hI.done τ' f' hlt).1
    · have hτf : τ'.val*o.F+f'.val = τ.val*o.F+f.val := by omega
      obtain ⟨h1, h2⟩ := osx6_idx_unique hτf f'.isLt f.isLt
      have e1 : τ' = τ := Fin.ext h1
      have e2 : f' = f := Fin.ext h2
      subst e1 e2
      simp only [hUL] at hdidx
      have h6 : (2:ℤ)*((o.L:ℤ)+1) = ((o.L:ℤ)+1)*2 := by ring
      rw [h6] at hdidx; exact hdidx
  · by_cases hlt : τ'.val*o.F+f'.val < τ.val*o.F+f.val
    · obtain ⟨ptr, p1, p2, p3, p4, p5⟩ := (hI.done τ' f' hlt).2 t
      have hm5 : o.T*o.F*(o.L+1)*2 = o.T*o.F*((o.L+1)*2) := by ring
      have hTe : cat+o.T*o.F*((o.L+1)*2) ≤ e := hI.elo
      refine ⟨ptr, p1.congr fun i hi => ?_, p2.congr fun i hi => ?_, p3, by omega,
        h2q3_dense_mono hr p5⟩
      · simp only [List.length_cons, List.length_nil] at hi
        obtain ⟨a1, a2, a3⟩ := osx6_a_old (Nat.succ_le_of_lt hlt) hkT t.isLt (by omega : i < 2) hTe
        exact hkeep _ a3 (Or.inr a2) (Or.inl a1)
      · simp only [List.length_flatMap] at hi
        have hw1 : (fun hh : Hist (o.U τ' f').n => (h2Q3HistWords o.L hh).length) = fun _ => o.L+2 := by
          funext hh; simp [h2Q3HistWords]
        rw [hw1, List.map_const', List.sum_replicate, smul_eq_mul] at hi
        have hi' : ptr+i < e := by rw [Nat.mul_comm] at hi; omega
        obtain ⟨a1, a2, a3⟩ := osx6_a_ptr hkT (by rw [← hm5] at hTe; omega : cat+o.T*o.F*(o.L+1)*2 ≤ ptr)
          (Nat.le_add_right ptr _) hi'
        exact hkeep _ a3 (Or.inr a2) (Or.inr a1)
    · have hτf : τ'.val*o.F+f'.val = τ.val*o.F+f.val := by omega
      obtain ⟨h1, h2⟩ := osx6_idx_unique hτf f'.isLt f.isLt
      have e1 : τ' = τ := Fin.ext h1
      have e2 : f' = f := Fin.ext h2
      subst e1 e2
      obtain ⟨ptr, p1, p2, p3, p4, p5⟩ := hcatl ⟨t.val, by rw [hUL]; exact t.isLt⟩
      simp only [hUL, Fin.val_mk] at p2 p4 p5
      have hm5 : o.T*o.F*(o.L+1)*2 = o.T*o.F*((o.L+1)*2) := by ring
      refine ⟨ptr, ?_, p2, by clear * - p3 hm5 helo'; omega, p4, p5⟩
      have : cat+((τ'.val*o.F+f'.val)*(o.L+1)+t.val)*2 = cat+(τ'.val*o.F+f'.val)*((o.L+1)*2)+2*t.val := by ring
      rw [this]; exact p1
  · have h1 := osx6Pre_succ o τ f
    have h3 := hI.ehi
    clear * - h1 hehi h3
    omega

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX6ULoop` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, shells X6: the unit loop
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

/-- `units(cat, L1, L, ut, ws, TF, out0)`: `scat` for every unit; returns the end of the catalogs. -/
def osx6UBody (scat : ℕ) : Stmt :=
  Stmt.for 7 (v 5) (.call scat [M (v 0 +' v 7 *' v 1), v 2, v 3 +' v 7 *' (v 2 +' k 2), v 4,
    v 0 +' v 7 *' v 1, v 6] 6) ;; .set 0 (v 6)

section

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

theorem osx6_list6 {lim : Limits} {σ : State} {r : Set ℤ} {a1 a2 a3 a4 a5 a6 : Expr}
    {z1 z2 z3 z4 z5 z6 : ℤ} (h1 : ESR lim σ r a1 z1) (h2 : ESR lim σ r a2 z2)
    (h3 : ESR lim σ r a3 z3) (h4 : ESR lim σ r a4 z4) (h5 : ESR lim σ r a5 z5)
    (h6 : ESR lim σ r a6 z6) :
    (∀ e ∈ [a1,a2,a3,a4,a5,a6], e.Safe lim σ) ∧
      [a1,a2,a3,a4,a5,a6].map (·.val σ) = [z1,z2,z3,z4,z5,z6] ∧
      ∀ e ∈ [a1,a2,a3,a4,a5,a6], OracleNativeExpressionReads σ r e := by
  refine ⟨fun e he => ?_, by simp [h1.2.1, h2.2.1, h3.2.1, h4.2.1, h5.2.1, h6.2.1], fun e he => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl
    exacts [h1.1, h2.1, h3.1, h4.1, h5.1, h6.1]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl
    exacts [h1.2.2, h2.2.2, h3.2.2, h4.2.2, h5.2.2, h6.2.2]

theorem osx6_u_sp (o : H2Q3OSObj C x hp) {lim : Limits}
    (hspc : o.fr₀+h2Q3OSCells o ≤ lim.space) :
    o.fr₀+h2Q3OSWs (h2QSites x hp)+o.T*o.F*((o.L+1)*2) ≤ lim.space := by
  have h4 : o.T*o.F*((o.L+1)*2) = o.T*o.F*(o.L+1)*2 := by ring
  unfold h2Q3OSCells at hspc
  omega

theorem osx6_u_meets {c4 : ℕ} {A : H2Q3OSAddr} {P : Program} {p : ℕ} {lim : Limits} {d : ℕ}
    (hscat : H2Q3OSCatSpec c4 A P) (hpp : P[p]? = some (osx6UBody A.scat))
    (o : H2Q3OSObj C x hp) {μin μ : ℕ → ℤ} {live0 r : Set ℤ} {ra ctx dsc geo pt ut : ℕ}
    (hf : OSX6Facts o μin live0 ra ctx dsc geo pt ut) (hl0 : live0 ⊆ r)
    (hS : Std lim) (hd : d+7 ≤ lim.depth) (hw : ((h2Q3OSWord x hp : ℕ) : ℤ) ≤ lim.word)
    (hspc : o.fr₀+h2Q3OSCells o ≤ lim.space) (nS : ∀ τ f, (o.U τ f).n ≤ h2QSites x hp)
    (hunit : ∀ τ f, (o.U τ f).L = o.L)
    (hbel : ∀ y < o.fr₀, μ y = μin y)
    (hcnt : ∀ (τ : Fin o.T) (f : Fin o.F),
      μ (o.fr₀+h2Q3OSWs (h2QSites x hp)+(τ.val*o.F+f.val)*((o.L+1)*2)) = (((o.U τ f).n : ℕ) : ℤ))
    (hcl : ∀ (τ : Fin o.T) (f : Fin o.F),
      ((o.fr₀+h2Q3OSWs (h2QSites x hp)+(τ.val*o.F+f.val)*((o.L+1)*2) : ℕ) : ℤ) ∈ r) :
    IMeets lim P p d [((o.fr₀+h2Q3OSWs (h2QSites x hp) : ℕ) : ℤ),(((o.L+1)*2 : ℕ) : ℤ),(o.L : ℤ),
      (ut : ℤ),(o.fr₀ : ℤ),((o.T*o.F : ℕ) : ℤ),
      ((o.fr₀+h2Q3OSWs (h2QSites x hp)+o.T*o.F*((o.L+1)*2) : ℕ) : ℤ)] μ r
      (c4*(∑ τ : Fin o.T, ∑ f : Fin o.F, h2Q3OSCatW (o.U τ f).n (o.U τ f).L)+38*(o.T*o.F)+10)
      (fun ret μ' r' => ∃ e : ℕ, ret = (e : ℤ) ∧
        OSX6Inv o μin μ' r r' (o.fr₀+h2Q3OSWs (h2QSites x hp)) e (o.T*o.F)) := by
  have hw0 := hS.space_le
  refine IMeets.of_body hpp ?_
  unfold osx6UBody
  set S := h2QSites x hp with hSdef
  set cat := o.fr₀+h2Q3OSWs S with hcat
  have hB : ∀ m : ℕ, m ≤ lim.space → (m : ℤ) ≤ lim.word := fun m hm => le_trans (by exact_mod_cast hm) hw0
  have hcsp := osx6_u_sp o hspc
  have hutb := hf.utb
  have hr4 := hf.rfr
  have hTFw : ((o.T*o.F : ℕ) : ℤ) ≤ lim.word := hB _ (by
    have : o.T*o.F ≤ o.T*o.F*((o.L+1)*2) := Nat.le_mul_of_pos_right _ (by omega)
    omega)
  have hTFL : o.T*o.F*(o.L+2) ≤ o.r₀ := by omega
  refine IEnds.seq (c4*(∑ τ : Fin o.T, ∑ f : Fin o.F, h2Q3OSCatW (o.U τ f).n (o.U τ f).L)+
      38*(o.T*o.F)+8) (IEnds.forSum (i := 7) (hi := v 5) (lim := lim) (P := P) (d := d)
    (σ := ⟨frame [(cat : ℤ),(((o.L+1)*2 : ℕ) : ℤ),(o.L : ℤ),(ut : ℤ),(o.fr₀ : ℤ),
      ((o.T*o.F : ℕ) : ℤ),((cat+o.T*o.F*((o.L+1)*2) : ℕ) : ℤ)], μ⟩) (r := r)
    (Q := fun σ' r' => ∃ e : ℕ, σ'.loc 6 = e ∧ OSX6Inv o μin σ'.mem r r' cat e (o.T*o.F))
    (fun j σ' r' => σ'.loc 0 = cat ∧ σ'.loc 1 = ((o.L+1)*2 : ℕ) ∧ σ'.loc 2 = o.L ∧ σ'.loc 3 = ut ∧
      σ'.loc 4 = o.fr₀ ∧ σ'.loc 5 = ((o.T*o.F : ℕ) : ℤ) ∧
      ∃ e : ℕ, σ'.loc 6 = e ∧ OSX6Inv o μin σ'.mem r r' cat e j)
    (o.T*o.F) (fun j => c4*osx6W o (fun U => h2Q3OSCatW U.n U.L) j+30) ?_ ?_ ?_ ?_ hTFw ?_) ?_ ?_
  · refine ⟨by simp [frame], by simp [frame], by simp [frame], by simp [frame], by simp [frame],
      by simp [frame], cat+o.T*o.F*((o.L+1)*2), by simp [frame], ?_⟩
    refine ⟨hbel, fun τ f _ => hcnt τ f, fun τ f h => absurd h (by omega), le_rfl, ?_, subset_rfl⟩
    simp [osx6Pre]
  · rintro j σ r' hj hl ⟨l0, l1, l2, l3, l4, l5, e, l6, hI⟩
    obtain ⟨τ, f, hk⟩ := osx6_decomp o hj
    subst hk
    have hpm := osx6_ucall hscat (d+1) o hf hl0 hS (by omega) hw hspc nS hunit (e := e) τ f hI
    have hcl' := fun (τ : Fin o.T) (f : Fin o.F) => (hI.live) (hcl τ f)
    have hTFj : τ.val*o.F+f.val < o.T*o.F := hj
    have hj1 : (τ.val*o.F+f.val)*((o.L+1)*2) < o.T*o.F*((o.L+1)*2) :=
      Nat.mul_lt_mul_of_pos_right hj (by omega)
    have hj2 : (τ.val*o.F+f.val)*(o.L+2) ≤ o.T*o.F*(o.L+2) := Nat.mul_le_mul_right _ hj.le
    have hP1 : (τ.val*o.F+f.val)*((o.L+1)*2) ≤ lim.space :=
      le_trans hj1.le (le_trans (Nat.le_add_left _ _) hcsp)
    have hP2 : cat+(τ.val*o.F+f.val)*((o.L+1)*2) < lim.space :=
      lt_of_lt_of_le (Nat.add_lt_add_left hj1 _) hcsp
    have hjs : τ.val*o.F+f.val ≤ lim.space := by
      have : o.T*o.F ≤ o.T*o.F*((o.L+1)*2) := Nat.le_mul_of_pos_right _ (by omega)
      have h3 : o.T*o.F*((o.L+1)*2) ≤ lim.space := le_trans (Nat.le_add_left _ _) hcsp
      exact le_trans hj.le (le_trans this h3)
    have ea : ESR lim σ r' (v 0 +' v 7 *' v 1) ((cat+(τ.val*o.F+f.val)*((o.L+1)*2) : ℕ) : ℤ) :=
      ESR.addN (ESR.var l0) (ESR.mulN (ESR.var hl) (ESR.var l1) (hB _ hP1)) (hB _ hP2.le)
    have e1 : ESR lim σ r' (M (v 0 +' v 7 *' v 1)) (((o.U τ f).n : ℕ) : ℤ) :=
      ESR.load ea hP2 (hI.cnt τ f le_rfl) (hcl' τ f)
    have e2 : ESR lim σ r' (v 2) (((o.U τ f).L : ℕ) : ℤ) := ESR.var (by rw [l2, hunit]) 
    have hq1 : (τ.val*o.F+f.val+1)*(o.L+2) ≤ o.T*o.F*(o.L+2) := Nat.mul_le_mul_right _ hj
    have hq2 : (τ.val*o.F+f.val+1)*(o.L+2) = (τ.val*o.F+f.val)*(o.L+2)+(o.L+2) := by ring
    have hfs : o.fr₀ ≤ lim.space := by clear * - hcsp; omega
    have hq3 : (τ.val*o.F+f.val)*(o.L+2) ≤ lim.space := by clear * - hq1 hq2 hutb hr4 hfs; omega
    have hq4 : o.L+2 ≤ lim.space := by clear * - hq1 hq2 hutb hr4 hfs; omega
    have hq5 : ut+(τ.val*o.F+f.val)*(o.L+2) ≤ lim.space := by clear * - hq1 hq2 hutb hr4 hfs; omega
    have hc2 : ((2:ℕ):ℤ) ≤ lim.word := by have := hS.const_le; norm_num; omega
    have e3 : ESR lim σ r' (v 3 +' v 7 *' (v 2 +' k 2))
        ((ut+(τ.val*o.F+f.val)*(o.L+2) : ℕ) : ℤ) :=
      ESR.addN (ESR.var l3) (ESR.mulN (ESR.var hl)
        (ESR.addN (ESR.var l2) (ESR.const hc2) (hB _ hq4)) (hB _ hq3)) (hB _ hq5)
    have e4 : ESR lim σ r' (v 4) (o.fr₀ : ℤ) := ESR.var l4
    have e6 : ESR lim σ r' (v 6) (e : ℤ) := ESR.var l6
    obtain ⟨s1, s2, s3⟩ := osx6_list6 e1 e2 e3 e4 ea e6
    refine IEnds.call (args := [M (v 0 +' v 7 *' v 1), v 2, v 3 +' v 7 *' (v 2 +' k 2), v 4,
      v 0 +' v 7 *' v 1, v 6]) hpm s1 s2 s3 (by omega) ?_ ?_
    · have hW := osx6W_pair o (fun U => h2Q3OSCatW U.n U.L) τ f
      rw [hW]
      simp [Expr.cost]
      omega
    · rintro ret μ' r'' ⟨e', hret, hI'⟩
      refine ⟨by simpa [Function.update_apply] using hl, ?_⟩
      refine ⟨by simpa [Function.update_apply] using l0, by simpa [Function.update_apply] using l1,
        by simpa [Function.update_apply] using l2, by simpa [Function.update_apply] using l3,
        by simpa [Function.update_apply] using l4, by simpa [Function.update_apply] using l5,
        e', by simp [Function.update_apply, hret], hI'⟩
  · rintro σ r' hl ⟨-, -, -, -, -, -, e, l6, hI⟩
    exact ⟨e, l6, hI⟩
  · rintro j σ r' hj hl ⟨l0, l1, l2, l3, l4, l5, e, l6, hI⟩
    exact ⟨trivial, by simpa [Expr.val] using l5, trivial⟩
  · have hj : ∀ j, ((v 5).cost+(c4*osx6W o (fun U => h2Q3OSCatW U.n U.L) j+30)+7) =
        c4*osx6W o (fun U => h2Q3OSCatW U.n U.L) j+38 := fun j => by simp [Expr.cost]; omega
    rw [Finset.sum_congr rfl (fun j _ => hj j), Finset.sum_add_distrib, ← Finset.mul_sum, osx6W_sum]
    simp [Expr.cost]
    nlinarith
  · rintro σ' r' ⟨e, l6, hI⟩
    refine IEnds.ngkSetLV (e : ℤ) (by simp [Expr.val, l6]) (by simp [Expr.Safe]) (by simp [OracleNativeExpressionReads]) (by simp [Expr.cost]) ?_
    exact ⟨e, by simp, hI⟩
  · omega

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX6RLoop` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, shells X6: the request loop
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

/-- `reqs(r₀, cat, sh, pre, ws, R)`: `sreq` for every request. -/
def osx6RBody (sreq : ℕ) : Stmt :=
  Stmt.for 6 (v 5) (.call sreq [v 0, v 6, v 1, v 2, v 3, v 4] 7)

section

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

/-- The slices of the requests below `z` are written. -/
def OSX6RDone (o : H2Q3OSObj C x hp) (μ : ℕ → ℤ) (r : Set ℤ) (sh pre z : ℕ) : Prop :=
  ∀ q : Fin (h2QReqs x hp), q.val < z →
    oracleLightDenseSpan r (sh+q.val*o.F*o.nmax) (o.F*o.nmax) ∧
    oracleLightDenseSpan r (pre+q.val*o.F*(o.L+1)) (o.F*(o.L+1)) ∧
    ∀ f : Fin o.F,
      (∀ (j : Fin (o.U (o.tau q) f).n) (e : Fin ((o.U (o.tau q) f).L+1)),
        j ∈ (o.U (o.tau q) f).shell (o.G.qword (o.tau q) (o.D.query q) f) e ↔
          μ (sh+(q.val*o.F+f.val)*o.nmax+j.val) = (e.val : ℤ)) ∧
      ∀ t : Fin (o.L+1), μ (pre+(q.val*o.F+f.val)*(o.L+1)+t.val) =
        h2Q3Prefix (o.U (o.tau q) f) t.val (o.G.qword (o.tau q) (o.D.query q) f)

theorem osx6_slice_lt {q z F m f j : ℕ} (hz : q < z) (hf : f < F) (hj : j < m) :
    (q*F+f)*m+j < z*F*m := by
  have h1 : (q*F+f+1)*m ≤ z*F*m := Nat.mul_le_mul_right _ (by nlinarith)
  nlinarith

theorem osx6_mulle {j R F m : ℕ} (h : j+1 ≤ R) : (j+1)*F*m ≤ R*F*m :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)

/-- The request-count function `j ↦ work of request j`. -/
def osx6Wz (o : H2Q3OSObj C x hp) (j : ℕ) : ℕ :=
  if h : j < h2QReqs x hp then h2Q3OSReqWz o ⟨j, h⟩ else 0

theorem osx6Wz_sum (o : H2Q3OSObj C x hp) :
    ∑ j ∈ Finset.range (h2QReqs x hp), osx6Wz o j = ∑ z : Fin (h2QReqs x hp), h2Q3OSReqWz o z := by
  rw [← Fin.sum_univ_eq_sum_range (fun j => osx6Wz o j) (h2QReqs x hp)]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp [osx6Wz]

theorem osx6_rec_frame {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem mem' : ℕ → ℤ} {live live' : Set ℤ}
    (o : H2Q3OSObj C x hp) (h : o.Rec Q ps lim hn source plan b hb mem live)
    (hSame : ∀ z < o.fr₀, mem' z = mem z) (hLive : live ⊆ live') :
    o.Rec Q ps lim hn source plan b hb mem' live' :=
  ⟨h2q3s7c_dicted_frame h.1 hSame hLive, h.2⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX6RMain` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, shells X6: the request loop, the run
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

variable {C : MixCert} {Q : H2MDictReq} {ps : PlanStage} {x : OracleInst} [NeZero x.p]
  {hp : 0 < x.p}

theorem osx6_r_meets {c5 : ℕ} {A : H2Q3OSAddr} {P : Program} {p : ℕ} {lim : Limits} {d : ℕ}
    (hsreq : H2Q3OSReqSpec C Q ps c5 A P) (hpp : P[p]? = some (osx6RBody A.sreq))
    (o : H2Q3OSObj C x hp) (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length) {μ : ℕ → ℤ} {live r : Set ℤ}
    (cat sh pre ws e : ℕ)
    (hRec : o.Rec Q ps lim hn source plan b hb μ live) (hl0 : live ⊆ r)
    (hCat : H2Q3OCatAt o.G o.L μ r cat e) (hfr : o.fr₀ ≤ cat) (he : e ≤ sh)
    (hpre : sh+h2QReqs x hp*o.F*o.nmax ≤ pre) (hws : pre+h2QReqs x hp*o.F*(o.L+1) ≤ ws)
    (hsp : ws+h2Q3OSReqWs o ≤ lim.space) (hS : Std lim) (hd : d+5 ≤ lim.depth)
    (hw : ((h2Q3OSWord x hp : ℕ) : ℤ) ≤ lim.word) (hRw : h2QReqs x hp ≤ lim.space) :
    IMeets lim P p d [(o.r₀ : ℤ),(cat : ℤ),(sh : ℤ),(pre : ℤ),(ws : ℤ),((h2QReqs x hp : ℕ) : ℤ)]
      μ r (c5*(∑ z : Fin (h2QReqs x hp), h2Q3OSReqWz o z+
        h2QReqs x hp*((o.F+1)*(o.nmax+o.L+2)))+38*h2QReqs x hp+10)
      (fun _ μ' r' => (∀ y < sh, μ' y = μ y) ∧ r ⊆ r' ∧ OSX6RDone o μ' r' sh pre (h2QReqs x hp)) := by
  have hw0 := hS.space_le
  refine IMeets.of_body hpp ?_
  unfold osx6RBody
  set R := h2QReqs x hp with hRdef
  have hRw' : (R : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hRw) hw0
  have hK : ((h2Q3OSReqWz o) = h2Q3OSReqWz o) := rfl
  refine IEnds.mono (IEnds.forSum (i := 6) (hi := v 5) (lim := lim) (P := P) (d := d)
    (σ := ⟨frame [(o.r₀ : ℤ),(cat : ℤ),(sh : ℤ),(pre : ℤ),(ws : ℤ),(R : ℤ)], μ⟩) (r := r)
    (T := ∑ j ∈ Finset.range R, ((v 5).cost+(c5*(osx6Wz o j+(o.F+1)*(o.nmax+o.L+2))+30)+7)+(v 5).cost+5)
    (Q := fun σ' r' => (∀ y < sh, σ'.mem y = μ y) ∧ r ⊆ r' ∧ OSX6RDone o σ'.mem r' sh pre R)
    (fun j σ' r' => σ'.loc 0 = o.r₀ ∧ σ'.loc 1 = cat ∧ σ'.loc 2 = sh ∧ σ'.loc 3 = pre ∧
      σ'.loc 4 = ws ∧ σ'.loc 5 = (R : ℤ) ∧ (∀ y < sh, σ'.mem y = μ y) ∧ r ⊆ r' ∧
      OSX6RDone o σ'.mem r' sh pre j)
    R (fun j => c5*(osx6Wz o j+(o.F+1)*(o.nmax+o.L+2))+30) ?_ ?_ ?_ ?_ hRw' le_rfl) ?_ ?_
  · refine ⟨by simp [frame], by simp [frame], by simp [frame], by simp [frame], by simp [frame],
      by simp [frame], fun y _ => rfl, subset_rfl, fun q hq => absurd hq (by omega)⟩
  · rintro j σ r' hj hl ⟨l0, l1, l2, l3, l4, l5, im, ir, hD⟩
    have hbel : ∀ y < o.fr₀, σ.mem y = μ y := fun y hy => im y (by have := hCat.1; clear * - hy hfr this he; omega)
    have hRec' := osx6_rec_frame o hRec hbel (hl0.trans ir)
    have hCat' := h2q3s7c_catAt_frame hCat (fun y hy => im y (lt_of_lt_of_le hy he)) ir le_rfl
    have hpm := hsreq lim (d+1) o hn source plan b hb σ.mem r' cat sh pre ws e ⟨j, hj⟩ hRec' hCat'
      hfr he hpre hws hsp hS (by omega) hw
    obtain ⟨s1, s2, s3⟩ := osx6_list6 (lim := lim) (σ := σ) (r := r') (ESR.var l0) (ESR.var hl)
      (ESR.var l1) (ESR.var l2) (ESR.var l3) (ESR.var l4)
    refine IEnds.call (args := [v 0, v 6, v 1, v 2, v 3, v 4]) hpm s1 s2 s3 (by omega) ?_ ?_
    · have hW : osx6Wz o j = h2Q3OSReqWz o ⟨j, hj⟩ := by unfold osx6Wz; rw [dif_pos hj]
      rw [hW]; simp [Expr.cost]; omega
    · rintro ret μ' r'' ⟨hsame, hlv, hd1, hd2, hf⟩
      dsimp only at hsame hd1 hd2 hf
      refine ⟨by simpa [Function.update_apply] using hl, ?_⟩
      refine ⟨by simpa [Function.update_apply] using l0, by simpa [Function.update_apply] using l1,
        by simpa [Function.update_apply] using l2, by simpa [Function.update_apply] using l3,
        by simpa [Function.update_apply] using l4, by simpa [Function.update_apply] using l5,
        fun y hy => ?_, ir.trans hlv, fun q hq => ?_⟩
      · show μ' y = μ y
        have hRF : j*o.F*o.nmax ≤ R*o.F*o.nmax := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hj.le)
        rw [hsame y ⟨Or.inl (by omega), Or.inl (by omega), Or.inl (by omega)⟩]
        exact im y hy
      · have hRF : j*o.F*o.nmax ≤ R*o.F*o.nmax := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hj.le)
        have hRF2 : j*o.F*(o.L+1) ≤ R*o.F*(o.L+1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hj.le)
        have hRF3 : (j+1)*o.F*o.nmax ≤ R*o.F*o.nmax := osx6_mulle hj
        by_cases hqj : q.val < j
        · obtain ⟨d1, d2, hF⟩ := hD q hqj
          refine ⟨h2q3_dense_mono hlv d1, h2q3_dense_mono hlv d2, fun f => ⟨fun jj ee => ?_, fun t => ?_⟩⟩
          · have hjj : jj.val < o.nmax := lt_of_lt_of_le jj.isLt (by
              have := (o.G.fam (o.tau q)).hn f
              rw [(hRec.2 (o.tau q)).2] at this; exact this)
            have hlt := osx6_slice_lt hqj f.isLt hjj
            have hk := hsame (sh+(q.val*o.F+f.val)*o.nmax+jj.val) ⟨Or.inl (by clear * - hlt hRF hpre hws; omega),
              Or.inl (by clear * - hlt; omega), Or.inl (by clear * - hlt hRF hpre; omega)⟩
            dsimp only
            rw [hk]
            exact (hF f).1 jj ee
          · have hlt := osx6_slice_lt hqj f.isLt t.isLt
            have hk := hsame (pre+(q.val*o.F+f.val)*(o.L+1)+t.val) ⟨Or.inl (by clear * - hlt hRF2 hws; omega),
              Or.inr (by clear * - hlt hRF3 hpre; omega), Or.inl (by clear * - hlt; omega)⟩
            dsimp only
            rw [hk]
            exact (hF f).2 t
        · have : q = ⟨j, hj⟩ := Fin.ext (by simp only []; omega)
          subst this
          exact ⟨hd1, hd2, fun f => ⟨(hf f).1, (hf f).2⟩⟩
  · rintro σ r' hl ⟨-, -, -, -, -, -, im, ir, hD⟩
    exact ⟨im, ir, hD⟩
  · rintro j σ r' hj hl ⟨l0, l1, l2, l3, l4, l5, im, ir, hD⟩
    exact ⟨trivial, by simpa [Expr.val] using l5, trivial⟩
  · have hj : ∀ j, ((v 5).cost+(c5*(osx6Wz o j+(o.F+1)*(o.nmax+o.L+2))+30)+7) =
        c5*(osx6Wz o j+(o.F+1)*(o.nmax+o.L+2))+38 := fun j => by simp [Expr.cost]; omega
    rw [Finset.sum_congr rfl (fun j _ => hj j), Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_add_distrib, osx6Wz_sum]
    simp [Expr.cost]
    rw [hRdef]
    nlinarith
  · exact fun _ _ h => h

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX6Fin` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, shells X6: the record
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

/-- The record `[rec+5, r₀, cat, sh, pre]` at `rec` (`25`), returned in `0`. -/
def osx6FinBody : Stmt :=
  .store (v 25) (v 25 +' k 5) ;; .store (v 25 +' k 1) (v 1) ;; .store (v 25 +' k 2) (v 16) ;;
  .store (v 25 +' k 3) (v 22) ;; .store (v 25 +' k 4) (v 23) ;; .set 0 (v 25)

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem osx6_fin_run {σ : State} {r : Set ℤ} {rc r0 cat sh pre : ℕ} (hS : Std lim)
    (h25 : σ.loc 25 = rc) (h1 : σ.loc 1 = r0) (h16 : σ.loc 16 = cat) (h22 : σ.loc 22 = sh)
    (h23 : σ.loc 23 = pre) (hsp : rc+5 ≤ lim.space) :
    IEnds lim P d osx6FinBody σ r 200 fun σ' r' =>
      σ'.loc 0 = rc ∧ (∀ y, (y < rc ∨ rc+5 ≤ y) → σ'.mem y = σ.mem y) ∧
      Seg σ'.mem rc [((rc+5 : ℕ) : ℤ),(r0 : ℤ),(cat : ℤ),(sh : ℤ),(pre : ℤ)] ∧
      r ⊆ r' ∧ ∀ i < 5, ((rc+i : ℕ) : ℤ) ∈ r' := by
  have hw := hS.space_le
  have hc := hS.const_le
  unfold osx6FinBody
  have s1 : ((rc+5 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hsp) hw
  push_cast at s1
  refine IEnds.ngkStoreV rc ((rc+5 : ℕ) : ℤ) (by simp [Expr.val, h25]) (by simp [Expr.val, Op.eval, h25])
    (by ngk_side [h25]) (by ngk_side [h25]) (by omega) (by ngk_side [h25]) (by ngk_side [h25]) (by ngk_side [h25]) ?_
  refine IEnds.ngkStoreV (rc+1) (r0 : ℤ) (by simp [Expr.val, Op.eval, Function.update_apply, h25]) (by simp [Expr.val, Function.update_apply, h1])
    (by ngk_side [h25]) (by ngk_side [h1]) (by omega) (by ngk_side [h25]) (by ngk_side [h1]) (by ngk_side [h25]) ?_
  refine IEnds.ngkStoreV (rc+2) (cat : ℤ) (by simp [Expr.val, Op.eval, Function.update_apply, h25]) (by simp [Expr.val, Function.update_apply, h16])
    (by ngk_side [h25]) (by ngk_side [h16]) (by omega) (by ngk_side [h25]) (by ngk_side [h16]) (by ngk_side [h25]) ?_
  refine IEnds.ngkStoreV (rc+3) (sh : ℤ) (by simp [Expr.val, Op.eval, Function.update_apply, h25]) (by simp [Expr.val, Function.update_apply, h22])
    (by ngk_side [h25]) (by ngk_side [h22]) (by omega) (by ngk_side [h25]) (by ngk_side [h22]) (by ngk_side [h25]) ?_
  refine IEnds.ngkStoreV (rc+4) (pre : ℤ) (by simp [Expr.val, Op.eval, Function.update_apply, h25]) (by simp [Expr.val, Function.update_apply, h23])
    (by ngk_side [h25]) (by ngk_side [h23]) (by omega) (by ngk_side [h25]) (by ngk_side [h23]) (by ngk_side [h25]) ?_
  refine IEnds.ngkSetLV (rc : ℤ) (by simp [Expr.val, Function.update_apply, h25]) (by ngk_side []) (by ngk_side []) (by ngk_side []) ?_
  refine ⟨by simp, fun y hy => ?_, fun i hi => ?_, ?_, fun i hi => ?_⟩
  · simp only [Function.update_apply]
    split_ifs <;> first | omega | rfl
  · have hi5 : i < 5 := by simpa using hi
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

/-! ### merged from `FrontierH2_Q3_OwnerShellsX6Post` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, shells X6: the loop invariants give the stage predicates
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

/-- Dense blocks `[base+q·m, base+(q+1)·m)` for `q < z` are a dense span. -/
theorem osx6_dense_blocks {r : Set ℤ} {base m z : ℕ}
    (h : ∀ q < z, oracleLightDenseSpan r ((base : ℤ)+(q : ℤ)*(m : ℤ)) (m : ℤ)) :
    oracleLightDenseSpan r (base : ℤ) ((z : ℤ)*(m : ℤ)) := by
  intro i hi0 hi
  have hi' : i.toNat < m*z := by
    have : (i.toNat : ℤ) < (z : ℤ)*(m : ℤ) := by rw [Int.toNat_of_nonneg hi0]; exact hi
    have h5 : i.toNat < z*m := by exact_mod_cast this
    rwa [Nat.mul_comm] at h5
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0] at hi'; simp at hi'
    · exact h0
  have hq : i.toNat / m < z := (Nat.div_lt_iff_lt_mul hm).mpr (by rwa [Nat.mul_comm] at hi')
  have := h _ hq (((i.toNat % m : ℕ)) : ℤ) (by positivity) (by exact_mod_cast Nat.mod_lt _ hm)
  have h3 : (m:ℤ)*((i.toNat/m : ℕ):ℤ)+((i.toNat%m : ℕ):ℤ) = (i.toNat : ℤ) := by
    exact_mod_cast Nat.div_add_mod i.toNat m
  have h2 : (i.toNat : ℤ) = i := Int.toNat_of_nonneg hi0
  have e : (base:ℤ)+((i.toNat/m : ℕ):ℤ)*(m:ℤ)+((i.toNat%m : ℕ):ℤ) = (base:ℤ)+i := by
    linarith
  rw [e] at this
  exact this

section

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

theorem osx6_catAt (o : H2Q3OSObj C x hp) {μin μ : ℕ → ℤ} {live r : Set ℤ} {cat e : ℕ}
    (h : OSX6Inv o μin μ live r cat e (o.T*o.F)) :
    H2Q3OCatAt o.G o.L μ r cat e := by
  refine ⟨by have := h.elo; rw [Nat.mul_assoc]; exact this, ?_, fun τ f t => ?_⟩
  · have := osx6_dense_blocks (r := r) (base := cat) (m := (o.L+1)*2) (z := o.T*o.F) (fun q hq => by
      obtain ⟨τ, f, rfl⟩ := osx6_decomp o hq
      have := (h.done τ f hq).1
      convert this using 2 <;> push_cast <;> ring)
    convert this using 1; push_cast; ring
  · obtain ⟨hτ, hf⟩ := h.done τ f (h2q3_idx_lt τ.isLt f.isLt)
    obtain ⟨ptr, s1, s2, s3, s4, s5⟩ := hf t
    exact ⟨ptr, s1, s2, s4, s5⟩

theorem osx6_shellAt (o : H2Q3OSObj C x hp) {μ : ℕ → ℤ} {r : Set ℤ} {sh pre fr : ℕ}
    (hfam : ∀ τ, (o.G.fam τ).L = o.L ∧ (o.G.fam τ).nmax = o.nmax)
    (hsh : sh+h2QReqs x hp*o.F*o.nmax ≤ fr) (hpre : pre+h2QReqs x hp*o.F*(o.L+1) ≤ fr)
    (h : OSX6RDone o μ r sh pre (h2QReqs x hp)) :
    H2Q3OShellAt o.G o.L o.nmax μ r sh pre fr := by
  refine ⟨hsh, ?_, hpre, ?_, fun z f => ?_⟩
  · have := osx6_dense_blocks (r := r) (base := sh) (m := o.F*o.nmax) (z := h2QReqs x hp) (fun q hq => by
      have := (h ⟨q, hq⟩ hq).1
      convert this using 2 <;> push_cast <;> ring)
    convert this using 1; push_cast; ring
  · have := osx6_dense_blocks (r := r) (base := pre) (m := o.F*(o.L+1)) (z := h2QReqs x hp) (fun q hq => by
      have := (h ⟨q, hq⟩ hq).2.1
      convert this using 2 <;> push_cast <;> ring)
    convert this using 1; push_cast; ring
  · exact (h z z.isLt).2.2 f

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX6Rd` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, shells X6: the driver's reads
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

/-- The reads: `ra, ctx, R, dsc, S, geo, F, T, L, nmax, pt, ut` into `3..14`. -/
def osx6RdBody : Stmt :=
  .set 3 (M (v 1 +' k 1)) ;; .set 4 (M (v 3 +' k 1)) ;;
  .set 5 (M (v 4 +' k 10) -' M (v 4 +' k 9)) ;; .set 6 (M (v 1 +' k 2)) ;; .set 7 (M (v 6)) ;;
  .set 8 (M (v 1 +' k 3)) ;; .set 9 (M (v 8)) ;; .set 10 (M (v 8 +' k 1)) ;;
  .set 11 (M (v 8 +' k 2)) ;; .set 12 (M (v 8 +' k 3)) ;; .set 13 (M (v 8 +' k 4)) ;;
  .set 14 (M (v 8 +' k 6))

section

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
variable {lim : Limits} {P : Program} {d : ℕ}

theorem osx6_ldsub {σ : State} {x A c c' : ℕ} (hx : σ.loc x = A) :
    (M (v x +' k c) -' M (v x +' k c')).val σ = σ.mem (A+c)-σ.mem (A+c') := by
  simp only [Expr.val, Op.eval, hx]
  rw [← Nat.cast_add, ← Nat.cast_add, Int.toNat_natCast, Int.toNat_natCast]

set_option maxHeartbeats 4000000 in
theorem osx6_rd_run (o : H2Q3OSObj C x hp) {σ : State} {r live : Set ℤ} {ra ctx dsc geo pt ut : ℕ}
    (hS : Std lim) (hf : OSX6Facts o σ.mem live ra ctx dsc geo pt ut) (hl : live ⊆ r)
    (h1 : σ.loc 1 = o.r₀) (hfr : o.fr₀+16 ≤ lim.space)
    (hRw : ((h2QReqs x hp : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d osx6RdBody σ r 300 fun σ' r' =>
      (∀ i, i < 3 → σ'.loc i = σ.loc i) ∧ σ'.mem = σ.mem ∧ r' = r ∧ σ'.loc 3 = ra ∧
      σ'.loc 4 = ctx ∧ σ'.loc 5 = (h2QReqs x hp : ℤ) ∧ σ'.loc 6 = dsc ∧
      σ'.loc 7 = (h2QSites x hp : ℤ) ∧ σ'.loc 8 = geo ∧ σ'.loc 9 = o.F ∧ σ'.loc 10 = o.T ∧
      σ'.loc 11 = o.L ∧ σ'.loc 12 = o.nmax ∧ σ'.loc 13 = pt ∧ σ'.loc 14 = ut := by
  have hw := hS.space_le
  have hc := hS.const_le
  obtain ⟨m1, m2, m3, rl, rfr, a1, al, c9, c10, cR, d0, dl, g0, g1, g2, g3, g4, g6, gl, lt1, lt2,
    lt3, lt4, -⟩ := hf
  have l1 := hl (rl 1 (by omega))
  have l2 := hl (rl 2 (by omega))
  have l3 := hl (rl 3 (by omega))
  have al' := hl al
  have c9' := hl c9
  have c10' := hl c10
  have dl' := hl dl
  have gl' : ∀ i < 7, ((geo+i : ℕ) : ℤ) ∈ r := fun i hi => hl (gl i hi)
  have n0 := gl' 0 (by omega)
  have n1 := gl' 1 (by omega)
  have n2 := gl' 2 (by omega)
  have n3 := gl' 3 (by omega)
  have n4 := gl' 4 (by omega)
  have n6 := gl' 6 (by omega)
  simp only [Nat.add_zero] at n0
  have hR0 : (0:ℤ) ≤ (h2QReqs x hp : ℤ) := Int.natCast_nonneg _
  have t9 : ((ctx:ℤ)+9).toNat = ctx+9 := by omega
  have t10 : ((ctx:ℤ)+10).toNat = ctx+10 := by omega
  have cR1 : σ.mem (ctx+9) ≤ σ.mem (ctx+10)+lim.word := by omega
  have cR2 : σ.mem (ctx+10) ≤ lim.word+σ.mem (ctx+9) := by omega
  unfold osx6RdBody
  refine IEnds.ngkSetV (ra : ℤ) (by rw [ngk_ldval (A := o.r₀) h1]; exact m1)
    (by ngk_side [h1]) (by ngk_side [h1, l1]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (ctx : ℤ) (by rw [ngk_ldval (A := ra) (by simp [Function.update_apply])]; exact a1)
    (by ngk_side []) (by ngk_side [al']) (by ngk_side []) ?_
  refine IEnds.ngkSetV ((h2QReqs x hp : ℕ) : ℤ)
    (by rw [osx6_ldsub (A := ctx) (by simp [Function.update_apply])]; exact cR)
    (by simp [Limits.Addr, abs_le, -abs_mul, Expr.Safe, Expr.val, Op.eval, Function.update_apply, Expr.cost, t9, t10]
        refine ⟨⟨⟨by omega, by omega, by omega⟩, by omega, by omega⟩, ⟨⟨by omega, by omega, by omega⟩, by omega, by omega⟩, cR1, cR2⟩)
    (by simp [OracleNativeExpressionReads, Expr.val, Op.eval, Function.update_apply]; exact ⟨c10', c9'⟩)
    (by ngk_side []) ?_
  refine IEnds.ngkSetV (dsc : ℤ) (by rw [ngk_ldval (A := o.r₀) (by simp [Function.update_apply, h1])]; exact m2)
    (by ngk_side [h1]) (by ngk_side [h1, l2]) (by ngk_side []) ?_
  refine IEnds.ngkSetV ((h2QSites x hp : ℕ) : ℤ) (by rw [ngk_ldval0 (A := dsc) (by simp [Function.update_apply])]; exact d0)
    (by ngk_side []) (by ngk_side [dl']) (by ngk_side []) ?_
  refine IEnds.ngkSetV (geo : ℤ) (by rw [ngk_ldval (A := o.r₀) (by simp [Function.update_apply, h1])]; exact m3)
    (by ngk_side [h1]) (by ngk_side [h1, l3]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (o.F : ℤ) (by rw [ngk_ldval0 (A := geo) (by simp [Function.update_apply])]; exact g0)
    (by ngk_side []) (by ngk_side [n0]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (o.T : ℤ) (by rw [ngk_ldval (A := geo) (by simp [Function.update_apply])]; exact g1)
    (by ngk_side []) (by ngk_side [n1]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (o.L : ℤ) (by rw [ngk_ldval (A := geo) (by simp [Function.update_apply])]; exact g2)
    (by ngk_side []) (by ngk_side [n2]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (o.nmax : ℤ) (by rw [ngk_ldval (A := geo) (by simp [Function.update_apply])]; exact g3)
    (by ngk_side []) (by ngk_side [n3]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (pt : ℤ) (by rw [ngk_ldval (A := geo) (by simp [Function.update_apply])]; exact g4)
    (by ngk_side []) (by ngk_side [n4]) (by ngk_side []) ?_
  refine IEnds.ngkSetLV (ut : ℤ) (by rw [ngk_ldval (A := geo) (by simp [Function.update_apply])]; exact g6)
    (by ngk_side []) (by ngk_side [n6]) (by ngk_side []) ?_
  refine ⟨fun i hi => ?_, rfl, rfl, ?_⟩
  · have h3 : i ≠ 3 := by omega
    have h4 : i ≠ 4 := by omega
    have h5 : i ≠ 5 := by omega
    have h6 : i ≠ 6 := by omega
    have h7 : i ≠ 7 := by omega
    have h8 : i ≠ 8 := by omega
    have h9 : i ≠ 9 := by omega
    have h10 : i ≠ 10 := by omega
    have h11 : i ≠ 11 := by omega
    have h12 : i ≠ 12 := by omega
    have h13 : i ≠ 13 := by omega
    have h14 : i ≠ 14 := by omega
    simp only [Function.update_apply, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, if_false]
  all_goals simp [Function.update_apply]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX6PhA` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, shells X6: the layout, phase A (`4^S` and the catalog base)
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

/-- `cat = fr₀ + 16(S+2)·4^S`, `TF`, `(L+1)·2`, the end of the index. -/
def osx6Lay1 : Stmt :=
  .set 16 (v 2 +' (k 16 *' (v 7 +' k 2)) *' v 15) ;; .set 17 (v 10 *' v 9) ;;
  .set 18 ((v 11 +' k 1) *' k 2) ;; .set 19 (v 16 +' v 17 *' v 18)

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem osx6_pha_run {σ : State} {r : Set ℤ} {pp F T L S fr : ℕ}
    (hS : Std lim) (hpp : P[pp]? = some h2q3opx2PowBody)
    (hd : d < lim.depth) (l2 : σ.loc 2 = fr) (l7 : σ.loc 7 = S) (l9 : σ.loc 9 = F)
    (l10 : σ.loc 10 = T) (l11 : σ.loc 11 = L)
    (hB : ((4^S : ℕ) : ℤ) ≤ lim.word)
    (hSp : S+2 ≤ lim.space) (hcat : fr+16*(S+2)*4^S+T*F*((L+1)*2) ≤ lim.space)
    (hTF : T*F ≤ lim.space) (hL : (L+1)*2 ≤ lim.space) :
    IEnds lim P d (.call pp [k 4, v 7] 15 ;; osx6Lay1) σ r (14*S+300) fun σ' r' =>
      r ⊆ r' ∧ σ'.mem = σ.mem ∧ (∀ i, i < 15 → σ'.loc i = σ.loc i) ∧
      σ'.loc 15 = ((4^S : ℕ) : ℤ) ∧ σ'.loc 16 = ((fr+16*(S+2)*4^S : ℕ) : ℤ) ∧
      σ'.loc 17 = ((T*F : ℕ) : ℤ) ∧ σ'.loc 18 = (((L+1)*2 : ℕ) : ℤ) ∧
      σ'.loc 19 = ((fr+16*(S+2)*4^S+T*F*((L+1)*2) : ℕ) : ℤ) := by
  have hw := hS.space_le
  have hc := hS.const_le
  have hBs : ∀ m : ℕ, m ≤ lim.space → (m : ℤ) ≤ lim.word := fun m hm => le_trans (by exact_mod_cast hm) hw
  have hSw : (S : ℤ) ≤ lim.word := hBs S (by omega)
  have h4 : (4 : ℤ) ≤ lim.word := by omega
  have hB1 : 1 ≤ 4 := by norm_num
  have hpow := h2q3opx2_pow_meets (d := d+1) hpp hS 4 S σ.mem r (by simpa using hB) (by omega) (by exact_mod_cast h4) hSw
  have a1 : ESR lim σ r (k 4) (4 : ℕ) := ESR.const (by exact_mod_cast h4)
  have a2 : ESR lim σ r (v 7) (S : ℤ) := ESR.var l7
  obtain ⟨s1, s2, s3⟩ : (∀ e ∈ [k 4, v 7], e.Safe lim σ) ∧ [k 4, v 7].map (·.val σ) = [(4:ℤ), (S:ℤ)] ∧
      ∀ e ∈ [k 4, v 7], OracleNativeExpressionReads σ r e := by
    refine ⟨fun e he => ?_, by simp [Expr.val, l7], fun e he => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl|rfl
      exacts [a1.1, a2.1]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl|rfl
      exacts [a1.2.2, a2.2.2]
  refine IEnds.callThen (T' := 14*S+40) (args := [k 4, v 7]) hpow s1 (by simpa using s2) s3 hd (by simp [Expr.cost]; omega) ?_
  rintro ret μ' r' ⟨hret, hμ, hr⟩
  unfold osx6Lay1
  subst hμ
  have hM : ∀ m : ℕ, m ≤ lim.space → (m : ℤ) ≤ lim.word := hBs
  have c16 : (16:ℤ) ≤ lim.word := by omega
  have c2 : (2:ℤ) ≤ lim.word := by omega
  have c1 : (1:ℤ) ≤ lim.word := by omega
  have h4S : 1 ≤ 4^S := Nat.one_le_pow _ _ (by norm_num)
  have hm1 : 16*(S+2) ≤ 16*(S+2)*4^S := Nat.le_mul_of_pos_right _ h4S
  have hP1 : 16*(S+2) ≤ lim.space := by omega
  have hP2 : 16*(S+2)*4^S ≤ lim.space := by omega
  have hP3 : fr+16*(S+2)*4^S ≤ lim.space := by omega
  have hTF1 : T*F ≤ T*F*((L+1)*2) := Nat.le_mul_of_pos_right _ (by omega)
  have e1 : ESR lim ⟨Function.update σ.loc 15 ret, σ.mem⟩ r' (v 2 +' (k 16 *' (v 7 +' k 2)) *' v 15)
      ((fr+16*(S+2)*4^S : ℕ) : ℤ) :=
    ESR.addN (ESR.var (by simp [Function.update_apply, l2])) (ESR.mulN (ESR.mulN (ESR.const (by exact_mod_cast c16))
      (ESR.addN (ESR.var (by simp [Function.update_apply, l7])) (ESR.const (by exact_mod_cast c2)) (hM _ (by omega)))
      (hM _ hP1)) (ESR.var (by simp [Function.update_apply, hret])) (hM _ hP2)) (hM _ hP3)
  refine IEnds.setThen _ e1.1 e1.2.1 e1.2.2 (by simp [Expr.cost]; omega) ?_
  have f1 : ((T*F : ℕ) : ℤ) ≤ lim.word := hM _ hTF
  have f2 : (T:ℤ)*(F:ℤ) ≤ lim.word := by exact_mod_cast f1
  have f3 : (((L+1)*2 : ℕ) : ℤ) ≤ lim.word := hM _ hL
  have f4 : ((L:ℤ)+1)*2 ≤ lim.word := by exact_mod_cast f3
  have f5 : (L:ℤ)+1 ≤ lim.word := by push_cast at f3; omega
  have f6 : ((T*F*((L+1)*2) : ℕ) : ℤ) ≤ lim.word := hM _ (by omega)
  have f7 : (T:ℤ)*(F:ℤ)*(((L:ℤ)+1)*2) ≤ lim.word := by exact_mod_cast f6
  have f8 : ((fr+16*(S+2)*4^S+T*F*((L+1)*2) : ℕ) : ℤ) ≤ lim.word := hM _ hcat
  have f9 : (fr:ℤ)+16*((S:ℤ)+2)*4^S ≤ lim.word := by exact_mod_cast hM _ hP3
  have f10 : (fr:ℤ)+16*((S:ℤ)+2)*4^S+(T:ℤ)*(F:ℤ)*(((L:ℤ)+1)*2) ≤ lim.word := by exact_mod_cast f8
  have g1 : (0:ℤ) ≤ (T:ℤ)*(F:ℤ)*(((L:ℤ)+1)*2) := by positivity
  have g2 : (0:ℤ) ≤ (fr:ℤ)+16*((S:ℤ)+2)*4^S+(T:ℤ)*(F:ℤ)*(((L:ℤ)+1)*2) := by positivity
  refine IEnds.ngkSetV ((T*F : ℕ) : ℤ) (by simp [Expr.val, Op.eval, Function.update_apply, l10, l9])
    (by ngk_side [l10, l9, f2]) (by ngk_side []) (by ngk_side []) ?_
  refine IEnds.ngkSetV (((L+1)*2 : ℕ) : ℤ) (by simp [Expr.val, Op.eval, Function.update_apply, l11])
    (by ngk_side [l11, f4, f5]) (by ngk_side []) (by ngk_side []) ?_
  refine IEnds.ngkSetLV ((fr+16*(S+2)*4^S+T*F*((L+1)*2) : ℕ) : ℤ)
    (by simp [Expr.val, Op.eval, Function.update_apply, l10, l9, l11]) 
    (by simp [Limits.Addr, abs_le, -abs_mul, Expr.Safe, Expr.val, Op.eval, Function.update_apply, Expr.cost, f7, f9, f10, f2, f4, l10, l9, l11]; exact ⟨by linarith [g1, hc], by linarith [g2, hc]⟩) (by ngk_side []) (by ngk_side []) ?_
  refine ⟨hr, rfl, fun i hi => ?_, ?_⟩
  · simp only [Function.update_apply]
    split_ifs <;> first | omega | rfl
  all_goals simp [Function.update_apply, hret]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX6Brg` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, shells X6: the counting bridge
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

theorem osx6_cnt_eq (S f : ℕ) (row : ℕ → ℤ) (c : ℕ → ℕ) (h : ∀ i < S, row i = (c i : ℤ)) :
    (h2MUnitSites S row f).length = osx6Cnt c S f := by
  unfold h2MUnitSites osx6Cnt
  rw [← List.countP_eq_length_filter]
  refine List.countP_congr fun i hi => ?_
  have hi' : i < S := List.mem_range.mp hi
  simp [h i hi']

section

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

/-- The partition-row inputs of `cn`, and its counts are the unit sizes. -/
theorem osx6_rows (o : H2Q3OSObj C x hp) {μ μ' : ℕ → ℤ} {live r : Set ℤ} {ra ctx dsc geo pt ut : ℕ}
    (hf : OSX6Facts o μ live ra ctx dsc geo pt ut) (hl : live ⊆ r)
    (hsame : ∀ y < o.r₀, μ' y = μ y) :
    ∃ c : ℕ → ℕ → ℕ, (∀ τ < o.T, ∀ i < h2QSites x hp, μ' (pt+τ*h2QSites x hp+i) = (c τ i : ℤ) ∧
        c τ i < o.F ∧ ((pt+τ*h2QSites x hp+i : ℕ) : ℤ) ∈ r) ∧
      ∀ (τ : Fin o.T) (f : Fin o.F), osx6Cnt (c τ) (h2QSites x hp) f = (o.U τ f).n := by
  classical
  refine ⟨fun τ i => (μ (pt+τ*h2QSites x hp+i)).toNat, fun τ hτ i hi => ?_, fun τ f => ?_⟩
  · obtain ⟨f, hf1⟩ := hf.rowF ⟨τ, hτ⟩ ⟨i, hi⟩
    have hb : pt+τ*h2QSites x hp+i < o.r₀ := by
      have := hf.ptb
      have : τ*h2QSites x hp+h2QSites x hp ≤ o.T*h2QSites x hp := by nlinarith
      omega
    have e1 : μ' (pt+τ*h2QSites x hp+i) = μ (pt+τ*h2QSites x hp+i) := hsame _ hb
    simp only [] at hf1
    refine ⟨by rw [e1, hf1]; simp [hf1], by simp [hf1], ?_⟩
    have hd := hf.ptd (((τ*h2QSites x hp+i : ℕ)) : ℤ) (by positivity) (by
      have : τ*h2QSites x hp+i < o.T*h2QSites x hp := by
        have := h2q3_idx_lt hτ hi; nlinarith
      exact_mod_cast this)
    have := hl hd
    convert this using 2; push_cast; ring
  · rw [← hf.rowN τ f]
    symm
    refine osx6_cnt_eq _ _ _ _ fun i hi => ?_
    obtain ⟨g, hg⟩ := hf.rowF τ ⟨i, hi⟩
    simp only [] at hg
    rw [hg]; simp [hg]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX6PhB` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, shells X6: phase B (zero, count, units)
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

theorem osx6_list3 {lim : Limits} {σ : State} {r : Set ℤ} {a1 a2 a3 : Expr} {z1 z2 z3 : ℤ}
    (h1 : ESR lim σ r a1 z1) (h2 : ESR lim σ r a2 z2) (h3 : ESR lim σ r a3 z3) :
    (∀ e ∈ [a1,a2,a3], e.Safe lim σ) ∧ [a1,a2,a3].map (·.val σ) = [z1,z2,z3] ∧
      ∀ e ∈ [a1,a2,a3], OracleNativeExpressionReads σ r e := by
  refine ⟨fun e he => ?_, by simp [h1.2.1, h2.2.1, h3.2.1], fun e he => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl|rfl|rfl
    exacts [h1.1, h2.1, h3.1]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl|rfl|rfl
    exacts [h1.2.2, h2.2.2, h3.2.2]

theorem osx6_list7 {lim : Limits} {σ : State} {r : Set ℤ} {a1 a2 a3 a4 a5 a6 a7 : Expr}
    {z1 z2 z3 z4 z5 z6 z7 : ℤ} (h1 : ESR lim σ r a1 z1) (h2 : ESR lim σ r a2 z2)
    (h3 : ESR lim σ r a3 z3) (h4 : ESR lim σ r a4 z4) (h5 : ESR lim σ r a5 z5)
    (h6 : ESR lim σ r a6 z6) (h7 : ESR lim σ r a7 z7) :
    (∀ e ∈ [a1,a2,a3,a4,a5,a6,a7], e.Safe lim σ) ∧
      [a1,a2,a3,a4,a5,a6,a7].map (·.val σ) = [z1,z2,z3,z4,z5,z6,z7] ∧
      ∀ e ∈ [a1,a2,a3,a4,a5,a6,a7], OracleNativeExpressionReads σ r e := by
  refine ⟨fun e he => ?_, by simp [h1.2.1, h2.2.1, h3.2.1, h4.2.1, h5.2.1, h6.2.1, h7.2.1], fun e he => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    exacts [h1.1, h2.1, h3.1, h4.1, h5.1, h6.1, h7.1]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    exacts [h1.2.2, h2.2.2, h3.2.2, h4.2.2, h5.2.2, h6.2.2, h7.2.2]

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX6PhB2` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, shells X6: phase B, the three calls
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
variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 4000000 in
theorem osx6_phb_run {c4 : ℕ} {A : H2Q3OSAddr} (hscat : H2Q3OSCatSpec c4 A P)
    (o : H2Q3OSObj C x hp) {σ : State} {r live : Set ℤ} {ra ctx dsc geo pt ut pz pcn pcr pu : ℕ}
    (hz : P[pz]? = some osx6ZBody) (hcr : P[pcr]? = some osx6CrBody)
    (hcn : P[pcn]? = some (osx6CnBody pcr)) (hu : P[pu]? = some (osx6UBody A.scat))
    (hS : Std lim) (hf : OSX6Facts o σ.mem live ra ctx dsc geo pt ut) (hl : live ⊆ r)
    (hd : d+8 ≤ lim.depth) (hw : ((h2Q3OSWord x hp : ℕ) : ℤ) ≤ lim.word)
    (hspc : o.fr₀+h2Q3OSCells o ≤ lim.space) (hunit : ∀ τ f, (o.U τ f).L = o.L)
    (nS : ∀ τ f, (o.U τ f).n ≤ h2QSites x hp) (hT0 : 0 < o.T) (hF0 : 0 < o.F)
    (l2 : σ.loc 2 = o.fr₀) (l7 : σ.loc 7 = h2QSites x hp) (l9 : σ.loc 9 = o.F)
    (l10 : σ.loc 10 = o.T) (l11 : σ.loc 11 = o.L) (l13 : σ.loc 13 = pt) (l14 : σ.loc 14 = ut)
    (l16 : σ.loc 16 = ((o.fr₀+h2Q3OSWs (h2QSites x hp) : ℕ) : ℤ))
    (l17 : σ.loc 17 = ((o.T*o.F : ℕ) : ℤ)) (l18 : σ.loc 18 = (((o.L+1)*2 : ℕ) : ℤ))
    (l19 : σ.loc 19 = ((o.fr₀+h2Q3OSWs (h2QSites x hp)+o.T*o.F*((o.L+1)*2) : ℕ) : ℤ)) :
    IEnds lim P d (.call pz [v 16, v 18, v 17] 21 ;; .call pcn [v 16, v 13, v 10, v 7, v 9, v 18] 21 ;;
        .call pu [v 16, v 18, v 11, v 14, v 2, v 17, v 19] 20) σ r
      (54*(o.T*o.F)+o.T*(40*h2QSites x hp+30)+c4*(∑ τ : Fin o.T, ∑ f : Fin o.F,
        h2Q3OSCatW (o.U τ f).n (o.U τ f).L)+300)
      fun σ' r' => (∀ i, i < 20 → σ'.loc i = σ.loc i) ∧
        ∃ e : ℕ, σ'.loc 20 = e ∧ OSX6Inv o σ.mem σ'.mem live r' (o.fr₀+h2Q3OSWs (h2QSites x hp)) e
          (o.T*o.F) := by
  have hw0 := hS.space_le
  have hc := hS.const_le
  have hB : ∀ m : ℕ, m ≤ lim.space → (m : ℤ) ≤ lim.word := fun m hm => le_trans (by exact_mod_cast hm) hw0
  obtain ⟨cat, hcat⟩ : ∃ cat, cat = o.fr₀+h2Q3OSWs (h2QSites x hp) := ⟨_, rfl⟩
  have hcsp := osx6_u_sp o hspc
  have hr4 := hf.rfr
  have hutb := hf.utb
  have hL1 : 1 ≤ (o.L+1)*2 := by omega
  have hTF1 : o.T*o.F ≤ o.T*o.F*((o.L+1)*2) := Nat.le_mul_of_pos_right _ (by omega)
  have hcsp1 : cat+o.T*o.F*((o.L+1)*2)+1 ≤ lim.space := by
    have h4 : o.T*o.F*((o.L+1)*2) = o.T*o.F*(o.L+1)*2 := by ring
    unfold h2Q3OSCells at hspc
    omega
  have hcsp0 : cat+o.T*o.F*((o.L+1)*2) ≤ lim.space := by omega
  have hrfr : o.fr₀ ≤ cat := by omega
  have hTFs : o.T*o.F ≤ lim.space := by omega
  rw [← hcat] at l16 l19
  have hBn : ∀ m : ℕ, m ≤ lim.space → (m : ℤ) ≤ lim.word := hB
  -- the zero call
  obtain ⟨z1, z2, z3⟩ := osx6_list3 (lim := lim) (σ := σ) (r := r) (ESR.var l16) (ESR.var l18) (ESR.var l17)
  refine IEnds.callThen (T' := 16*(o.T*o.F)+10) (args := [v 16, v 18, v 17])
    (osx6_z_meets (d := d+1) hz hS cat ((o.L+1)*2) (o.T*o.F) σ.mem r hcsp1 hTFs) z1 z2 z3 (by omega)
    (by simp [Expr.cost]; omega) ?_
  rintro ret1 μ1 r1 ⟨zo, zz, zr, zl⟩
  have hsame1 : ∀ y < o.r₀, μ1 y = σ.mem y := fun y hy => zo y (fun j hj => by omega)
  have hl1 : live ⊆ r1 := hl.trans zr
  obtain ⟨c, hc1, hc2⟩ := osx6_rows o hf hl1 hsame1
  have hz1 : ∀ τ < o.T, ∀ k < o.F, μ1 (cat+(τ*o.F+k)*((o.L+1)*2)) = 0 :=
    fun τ hτ k hk => zz _ (h2q3_idx_lt hτ hk)
  have hlv1 : ∀ τ < o.T, ∀ k < o.F, ((cat+(τ*o.F+k)*((o.L+1)*2) : ℕ) : ℤ) ∈ r1 :=
    fun τ hτ k hk => zl _ (h2q3_idx_lt hτ hk)
  -- the count call
  have hptb := hf.ptb
  have hSp : h2QSites x hp+1 ≤ lim.space := by
    have h4S : 1 ≤ 4^(h2QSites x hp) := Nat.one_le_pow _ _ (by norm_num)
    have hm1 : 16*(h2QSites x hp+2) ≤ h2Q3OSWs (h2QSites x hp) := by
      unfold h2Q3OSWs; exact Nat.le_mul_of_pos_right _ h4S
    omega
  have hTs : o.T ≤ lim.space := by
    have : o.T ≤ o.T*o.F := Nat.le_mul_of_pos_right _ hF0
    omega
  have hcn' := osx6_cn_meets (d := d+1) hcn hcr hS (by omega) cat pt o.T (h2QSites x hp) o.F ((o.L+1)*2) c
    μ1 r1 hL1 hcsp0 (by omega) hSp hTs hc1 hz1 hlv1
  have V1 : ∀ (i : ℕ) (z : ℤ), (Function.update σ.loc 21 ret1) i = z →
      ESR lim ⟨Function.update σ.loc 21 ret1, μ1⟩ r1 (v i) z := fun i z h => ESR.var h
  obtain ⟨n1, n2, n3⟩ := osx6_list6 (V1 16 (cat : ℤ) (by simp [Function.update_apply, l16]))
    (V1 13 (pt : ℤ) (by simp [Function.update_apply, l13])) (V1 10 (o.T : ℤ) (by simp [Function.update_apply, l10]))
    (V1 7 (h2QSites x hp : ℤ) (by simp [Function.update_apply, l7])) (V1 9 (o.F : ℤ) (by simp [Function.update_apply, l9]))
    (V1 18 (((o.L+1)*2 : ℕ) : ℤ) (by simp [Function.update_apply, l18]))
  refine IEnds.callThen (T' := o.T*(40*h2QSites x hp+30)+10) (args := [v 16, v 13, v 10, v 7, v 9, v 18])
    hcn' n1 n2 n3 (by omega) (by simp [Expr.cost]; omega) ?_
  rintro ret2 μ2 r2 ⟨co, cc, cr⟩
  have hbel : ∀ y < o.fr₀, μ2 y = σ.mem y := fun y hy =>
    (co y (fun τ hτ k hk => Nat.ne_of_lt (by omega))).trans
      (zo y (fun j hj => Nat.ne_of_lt (by omega)))
  have hcnt : ∀ (τ : Fin o.T) (f : Fin o.F), μ2 (cat+(τ.val*o.F+f.val)*((o.L+1)*2)) = (((o.U τ f).n : ℕ) : ℤ) := by
    intro τ f
    rw [cc τ.val τ.isLt f.val f.isLt, hc2 τ f]
  have hcl : ∀ (τ : Fin o.T) (f : Fin o.F), ((cat+(τ.val*o.F+f.val)*((o.L+1)*2) : ℕ) : ℤ) ∈ r2 :=
    fun τ f => cr (hlv1 τ.val τ.isLt f.val f.isLt)
  have hcatd := hcat
  subst hcat
  have hpu := osx6_u_meets (d := d+1) hscat hu o hf (hl1.trans cr) hS (by omega) hw hspc nS hunit hbel hcnt hcl
  have V2 : ∀ (i : ℕ) (z : ℤ), (Function.update (Function.update σ.loc 21 ret1) 21 ret2) i = z →
      ESR lim ⟨Function.update (Function.update σ.loc 21 ret1) 21 ret2, μ2⟩ r2 (v i) z := fun i z h => ESR.var h
  obtain ⟨u1, u2, u3⟩ := osx6_list7 (V2 16 (((o.fr₀+h2Q3OSWs (h2QSites x hp) : ℕ)) : ℤ) (by simp [Function.update_apply, l16]))
    (V2 18 (((o.L+1)*2 : ℕ) : ℤ) (by simp [Function.update_apply, l18])) (V2 11 (o.L : ℤ) (by simp [Function.update_apply, l11]))
    (V2 14 (ut : ℤ) (by simp [Function.update_apply, l14])) (V2 2 (o.fr₀ : ℤ) (by simp [Function.update_apply, l2]))
    (V2 17 ((o.T*o.F : ℕ) : ℤ) (by simp [Function.update_apply, l17])) (V2 19 ((o.fr₀+h2Q3OSWs (h2QSites x hp)+o.T*o.F*((o.L+1)*2) : ℕ) : ℤ) (by simp [Function.update_apply, l19]))
  refine IEnds.call (args := [v 16, v 18, v 11, v 14, v 2, v 17, v 19]) hpu u1 u2 u3 (by omega)
    (by simp [Expr.cost]; omega) ?_
  rintro ret3 μ3 r3 ⟨e, hret, hI⟩
  refine ⟨fun i hi => ?_, e, by simp [hret], ?_⟩
  · simp only [Function.update_apply]
    split_ifs <;> first | omega | rfl
  · exact ⟨hI.below, hI.cnt, hI.done, hI.elo, hI.ehi, (hl1.trans cr).trans hI.live⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX6Lay` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, shells X6: the second layout step and the space bound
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

/-- `sh = e`, `pre`, `ws`, the record address. -/
def osx6Lay2 : Stmt :=
  .set 22 (v 20) ;; .set 23 (v 22 +' v 5 *' v 9 *' v 12) ;;
  .set 24 (v 23 +' v 5 *' v 9 *' (v 11 +' k 1)) ;; .set 25 (v 24 +' k 4 *' (v 7 +' v 11 +' k 2))

section

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

/-- The end of the record stays within the stage cells. -/
theorem osx6_rec_bound (o : H2Q3OSObj C x hp) {e : ℕ}
    (he : e ≤ o.fr₀+h2Q3OSWs (h2QSites x hp)+o.T*o.F*((o.L+1)*2)+osx6Pre o (o.T*o.F)) :
    e+h2QReqs x hp*o.F*o.nmax+h2QReqs x hp*o.F*(o.L+1)+h2Q3OSReqWs o+5 ≤
      o.fr₀+h2Q3OSCells o := by
  rw [osx6Pre_total] at he
  unfold h2Q3OSCells
  have h4 : o.T*o.F*((o.L+1)*2) = o.T*o.F*(o.L+1)*2 := by ring
  have h5 : h2QReqs x hp*o.F*(o.nmax+o.L+1) = h2QReqs x hp*o.F*o.nmax+h2QReqs x hp*o.F*(o.L+1) := by ring
  omega

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX6Lay2` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, shells X6: running the second layout step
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

variable {lim : Limits} {P : Program} {d : ℕ}

theorem osx6_setE {σ : State} {r : Set ℤ} {T x : ℕ} {e : Expr} {s : Stmt}
    {Q : State → Set ℤ → Prop} {z : ℤ} (h : ESR lim σ r e z) (hT : e.cost+1 ≤ T)
    (h2 : IEnds lim P d s { σ with loc := Function.update σ.loc x z } r (T-(e.cost+1)) Q) :
    IEnds lim P d (.set x e ;; s) σ r T Q :=
  IEnds.setThen z h.1 h.2.1 h.2.2 hT h2

theorem osx6_setEL {σ : State} {r : Set ℤ} {T x : ℕ} {e : Expr}
    {Q : State → Set ℤ → Prop} {z : ℤ} (h : ESR lim σ r e z) (hT : e.cost+1 ≤ T)
    (h2 : Q { σ with loc := Function.update σ.loc x z } r) :
    IEnds lim P d (.set x e) σ r T Q :=
  IEnds.ngkSetLV z h.2.1 h.1 h.2.2 hT h2

theorem osx6_lay2_run {σ : State} {r : Set ℤ} {R F L nmax S e : ℕ} (hS : Std lim)
    (l5 : σ.loc 5 = R) (l7 : σ.loc 7 = S) (l9 : σ.loc 9 = F) (l11 : σ.loc 11 = L)
    (l12 : σ.loc 12 = nmax) (l20 : σ.loc 20 = e)
    (hsp : e+R*F*nmax+R*F*(L+1)+4*(S+L+2) ≤ lim.space) :
    IEnds lim P d osx6Lay2 σ r 100 fun σ' r' =>
      (∀ i, i ≠ 22 → i ≠ 23 → i ≠ 24 → i ≠ 25 → σ'.loc i = σ.loc i) ∧ σ'.mem = σ.mem ∧ r' = r ∧
      σ'.loc 22 = (e : ℤ) ∧ σ'.loc 23 = ((e+R*F*nmax : ℕ) : ℤ) ∧
      σ'.loc 24 = ((e+R*F*nmax+R*F*(L+1) : ℕ) : ℤ) ∧
      σ'.loc 25 = ((e+R*F*nmax+R*F*(L+1)+4*(S+L+2) : ℕ) : ℤ) := by
  have hw := hS.space_le
  have hc := hS.const_le
  have hM : ∀ m : ℕ, m ≤ lim.space → (m : ℤ) ≤ lim.word := fun m hm => le_trans (by exact_mod_cast hm) hw
  have hRF : R*F ≤ R*F*(L+1) := Nat.le_mul_of_pos_right _ (by omega)
  have hRFn : R*F*nmax ≤ lim.space := by omega
  have hRFL : R*F*(L+1) ≤ lim.space := by omega
  have hRFs : R*F ≤ lim.space := by omega
  have c1 : (1:ℤ) ≤ lim.word := by omega
  have c2 : (2:ℤ) ≤ lim.word := by omega
  have c4 : (4:ℤ) ≤ lim.word := by omega
  unfold osx6Lay2
  refine osx6_setE (z := (e : ℤ)) (ESR.var l20) (by simp [Expr.cost]) ?_
  refine osx6_setE (z := ((e+R*F*nmax : ℕ) : ℤ)) (ESR.addN (ESR.var (by simp [Function.update_apply]))
    (ESR.mulN (ESR.mulN (ESR.var (by simp [Function.update_apply, l5])) (ESR.var (by simp [Function.update_apply, l9])) (hM _ hRFs))
      (ESR.var (by simp [Function.update_apply, l12])) (hM _ hRFn)) (hM _ (by omega))) (by simp [Expr.cost]) ?_
  refine osx6_setE (z := ((e+R*F*nmax+R*F*(L+1) : ℕ) : ℤ)) (ESR.addN (ESR.var (by simp [Function.update_apply]))
    (ESR.mulN (ESR.mulN (ESR.var (by simp [Function.update_apply, l5])) (ESR.var (by simp [Function.update_apply, l9])) (hM _ hRFs))
      (ESR.addN (ESR.var (by simp [Function.update_apply, l11])) (ESR.const c1) (hM _ (by omega))) (hM _ hRFL))
    (hM _ (by omega))) (by simp [Expr.cost]) ?_
  refine osx6_setEL (z := ((e+R*F*nmax+R*F*(L+1)+4*(S+L+2) : ℕ) : ℤ)) (ESR.addN (ESR.var (by simp [Function.update_apply]))
    (ESR.mulN (ESR.const c4) (ESR.addN (ESR.addN (ESR.var (by simp [Function.update_apply, l7])) (ESR.var (by simp [Function.update_apply, l11])) (hM _ (by omega)))
      (ESR.const c2) (hM _ (by omega))) (hM _ (by omega))) (hM _ (by omega))) (by simp [Expr.cost]) ?_
  refine ⟨fun i h22 h23 h24 h25 => ?_, rfl, rfl, ?_⟩
  · simp only [Function.update_apply]
    split_ifs <;> first | omega | rfl
  all_goals simp [Function.update_apply]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX6PhC` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, shells X6: phase C (requests, record, the stage predicate)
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

variable {C : MixCert} {Q : H2MDictReq} {ps : PlanStage} {x : OracleInst} [NeZero x.p]
  {hp : 0 < x.p} {lim : Limits} {P : Program} {d : ℕ}

theorem osx6_dense5 {r : Set ℤ} {rc : ℕ} (h : ∀ i < 5, ((rc+i : ℕ) : ℤ) ∈ r) :
    oracleLightDenseSpan r (rc : ℤ) 5 := by
  intro i hi0 hi
  have := h i.toNat (by omega)
  have e : ((rc+i.toNat : ℕ) : ℤ) = (rc : ℤ)+i := by push_cast; omega
  rwa [e] at this

/-- The tail of the driver: the stage predicate on the final memory. -/
def OSX6Tail (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) (lim : Limits) {x : OracleInst}
    [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length) (o : H2Q3OSObj C x hp) (μin : ℕ → ℤ)
    (σ' : State) (r' : Set ℤ) : Prop :=
  ∃ rec : ℕ, σ'.loc 0 = rec ∧ o.fr₀ ≤ rec ∧ rec+5 ≤ o.fr₀+h2Q3OSCells o ∧
    σ'.mem rec = ((rec+5 : ℕ) : ℤ) ∧ ((rec : ℕ) : ℤ) ∈ r' ∧ (∀ z < o.fr₀, σ'.mem z = μin z) ∧
    H2Q3OCat C Q ps lim x hp hn source plan b hb σ'.mem r' rec (rec+5)

theorem osx6_tail_of {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} (o : H2Q3OSObj C x hp)
    {μin μ μ2 μ3 : ℕ → ℤ} {live r r2 r3 : Set ℤ} {cat e pre ws rec : ℕ}
    (hRec : o.Rec Q ps lim hn source plan b hb μin live)
    (hI : OSX6Inv o μin μ live r cat e (o.T*o.F)) (hcat : cat = o.fr₀+h2Q3OSWs (h2QSites x hp))
    (hpre : pre = e+h2QReqs x hp*o.F*o.nmax) (hws : ws = pre+h2QReqs x hp*o.F*(o.L+1))
    (hrec : rec = ws+h2Q3OSReqWs o) (hrb : rec+5 ≤ o.fr₀+h2Q3OSCells o)
    (h2s : ∀ y < e, μ2 y = μ y) (h2r : r ⊆ r2) (h2d : OSX6RDone o μ2 r2 e pre (h2QReqs x hp))
    (h3s : ∀ y, (y < rec ∨ rec+5 ≤ y) → μ3 y = μ2 y)
    (h3g : Seg μ3 rec [((rec+5 : ℕ) : ℤ),(o.r₀ : ℤ),(cat : ℤ),(e : ℤ),(pre : ℤ)])
    (h3r : r2 ⊆ r3) (h3l : ∀ i < 5, ((rec+i : ℕ) : ℤ) ∈ r3) :
    o.fr₀ ≤ rec ∧ μ3 rec = ((rec+5 : ℕ) : ℤ) ∧ ((rec : ℕ) : ℤ) ∈ r3 ∧ (∀ z < o.fr₀, μ3 z = μin z) ∧
      H2Q3OCat C Q ps lim x hp hn source plan b hb μ3 r3 rec (rec+5) := by
  have hehi := hI.ehi
  rw [osx6Pre_total] at hehi
  have hbd := osx6_rec_bound o (e := e) (by rw [osx6Pre_total]; rw [hcat] at hehi; exact hehi)
  have hW : 0 ≤ h2Q3OSWs (h2QSites x hp) := Nat.zero_le _
  have he1 := hI.elo
  have hfr : o.fr₀ ≤ e := by omega
  have hrec1 : e+h2QReqs x hp*o.F*o.nmax+h2QReqs x hp*o.F*(o.L+1) ≤ rec := by omega
  have hrec0 : e ≤ rec := by omega
  have hrN : ∀ z < rec, μ3 z = μ2 z := fun z hz => h3s z (Or.inl hz)
  have hbl : ∀ z < o.fr₀, μ3 z = μin z := fun z hz => by
    rw [hrN z (by omega), h2s z (by omega)]; exact hI.below z hz
  have hrl : live ⊆ r3 := hI.live.trans (h2r.trans h3r)
  refine ⟨by omega, ?_, ?_, hbl, ?_⟩
  · have := h3g.get (i := 0) (by simp)
    simpa using this
  · have := h3l 0 (by omega)
    simpa using this
  refine ⟨o.r₀, o.fr₀, cat, e, pre, o.L, o.nmax, o.D, o.hc, o.F, o.T, o.G, h3g, osx6_dense5 h3l, le_rfl, ?_⟩
  refine ⟨by omega, h2q3s7c_dicted_frame hRec.1 hbl hrl, hRec.2, ?_, ?_⟩
  · have hc0 := osx6_catAt o hI
    exact h2q3s7c_catAt_frame hc0 (fun z hz => by rw [hrN z (by omega), h2s z hz]) (hI.live |> fun _ => (subset_trans (subset_rfl) (h2r.trans h3r))) hrec0
  · have hs0 := osx6_shellAt o (μ := μ2) (r := r2) (sh := e) (pre := pre) (fr := rec) hRec.2 (by omega) (by omega) h2d
    exact h2q3s7c_shellAt_frame hRec.2 hs0 (fun z hz => hrN z hz) h3r le_rfl

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX6PhC2` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, shells X6: phase C, the run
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

variable {C : MixCert} {Q : H2MDictReq} {ps : PlanStage} {x : OracleInst} [NeZero x.p]
  {hp : 0 < x.p} {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 4000000 in
theorem osx6_phc_run {c5 : ℕ} {A : H2Q3OSAddr} (hsreq : H2Q3OSReqSpec C Q ps c5 A P)
    {pr : ℕ} (hpr : P[pr]? = some (osx6RBody A.sreq)) {hn : 0 < x.n} {source : ℕ → ℤ}
    {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    (o : H2Q3OSObj C x hp) {μin : ℕ → ℤ} {σ : State} {live r : Set ℤ} {e : ℕ}
    (hS : Std lim) (hd : d+8 ≤ lim.depth) (hw : ((h2Q3OSWord x hp : ℕ) : ℤ) ≤ lim.word)
    (hspc : o.fr₀+h2Q3OSCells o ≤ lim.space) (hF0 : 0 < o.F)
    (hRec : o.Rec Q ps lim hn source plan b hb μin live)
    (hI : OSX6Inv o μin σ.mem live r (o.fr₀+h2Q3OSWs (h2QSites x hp)) e (o.T*o.F))
    (l1 : σ.loc 1 = o.r₀) (l5 : σ.loc 5 = (h2QReqs x hp : ℕ)) (l7 : σ.loc 7 = (h2QSites x hp : ℕ))
    (l9 : σ.loc 9 = o.F) (l11 : σ.loc 11 = o.L) (l12 : σ.loc 12 = o.nmax)
    (l16 : σ.loc 16 = ((o.fr₀+h2Q3OSWs (h2QSites x hp) : ℕ) : ℤ)) (l20 : σ.loc 20 = e) :
    IEnds lim P d (osx6Lay2 ;; .call pr [v 1, v 16, v 22, v 23, v 24, v 5] 21 ;; osx6FinBody) σ r
      (c5*(∑ z : Fin (h2QReqs x hp), h2Q3OSReqWz o z+
        h2QReqs x hp*((o.F+1)*(o.nmax+o.L+2)))+38*h2QReqs x hp+500)
      fun σ' r' => OSX6Tail C Q ps lim hn source plan b hb o μin σ' r' := by
  have hw0 := hS.space_le
  have hbd := osx6_rec_bound o (e := e) hI.ehi
  have hbd' : e+h2QReqs x hp*o.F*o.nmax+h2QReqs x hp*o.F*(o.L+1)+4*(h2QSites x hp+o.L+2) ≤ lim.space := by
    unfold h2Q3OSReqWs at hbd; omega
  refine IEnds.seq 100 (osx6_lay2_run (d := d) hS l5 l7 l9 l11 l12 l20 hbd') ?_ (by omega)
  rintro σ1 r1 ⟨hk, hm, hr, m22, m23, m24, m25⟩
  subst hr
  have hbd2 := hbd
  have hpre : e+(h2QReqs x hp)*o.F*o.nmax ≤ lim.space := by omega
  have hRs : (h2QReqs x hp) ≤ lim.space := by
    have : (h2QReqs x hp) ≤ (h2QReqs x hp)*o.F*(o.L+1) := by
      calc (h2QReqs x hp) = (h2QReqs x hp)*1*1 := by ring
        _ ≤ (h2QReqs x hp)*o.F*(o.L+1) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hF0) (by omega)
    omega
  have hRec1 : o.Rec Q ps lim hn source plan b hb σ.mem live := osx6_rec_frame o hRec hI.below subset_rfl
  have hCat := osx6_catAt o hI
  have hM : ∀ m : ℕ, m ≤ lim.space → (m : ℤ) ≤ lim.word := fun m hm => le_trans (by exact_mod_cast hm) hw0
  have hfr0 : o.fr₀ ≤ o.fr₀+h2Q3OSWs (h2QSites x hp) := Nat.le_add_right _ _
  have hreq := osx6_r_meets (d := d+1) hsreq hpr o hn source plan b hb (μ := σ.mem) (live := live)
    (o.fr₀+h2Q3OSWs (h2QSites x hp)) e (e+(h2QReqs x hp)*o.F*o.nmax) (e+(h2QReqs x hp)*o.F*o.nmax+(h2QReqs x hp)*o.F*(o.L+1)) e hRec1 hI.live hCat
    hfr0 le_rfl le_rfl le_rfl (by unfold h2Q3OSReqWs; omega) hS (by omega) hw (hRs)
  rw [← hm] at hreq
  have hrb := hbd2
  have V1 : ∀ (i : ℕ) (z : ℤ), σ1.loc i = z → ESR lim σ1 r1 (v i) z := fun i z h => ESR.var h
  obtain ⟨a1, a2, a3⟩ := osx6_list6 (V1 1 (o.r₀ : ℤ) (by rw [hk 1 (by omega) (by omega) (by omega) (by omega), l1]))
    (V1 16 (((o.fr₀+h2Q3OSWs (h2QSites x hp) : ℕ)) : ℤ) (by rw [hk 16 (by omega) (by omega) (by omega) (by omega), l16]))
    (V1 22 (e : ℤ) m22) (V1 23 _ m23) (V1 24 _ m24)
    (V1 5 ((h2QReqs x hp) : ℤ) (by rw [hk 5 (by omega) (by omega) (by omega) (by omega), l5]))
  refine IEnds.callThen (T' := c5*(∑ z : Fin (h2QReqs x hp), h2Q3OSReqWz o z+(h2QReqs x hp)*((o.F+1)*(o.nmax+o.L+2)))+38*(h2QReqs x hp)+10)
    (args := [v 1, v 16, v 22, v 23, v 24, v 5]) hreq a1 a2 a3 (by omega) (by simp [Expr.cost]; omega) ?_
  rintro ret μ2 r2 ⟨h2s, h2r, h2d⟩
  have hfin := osx6_fin_run (σ := ⟨Function.update σ1.loc 21 ret, μ2⟩) (r := r2) (rc := e+(h2QReqs x hp)*o.F*o.nmax+(h2QReqs x hp)*o.F*(o.L+1)+4*(h2QSites x hp+o.L+2))
    (r0 := o.r₀) (cat := o.fr₀+h2Q3OSWs (h2QSites x hp)) (sh := e) (pre := e+(h2QReqs x hp)*o.F*o.nmax) (lim := lim) (P := P) (d := d) hS
    (by simp [Function.update_apply, m25]) (by simp [Function.update_apply, hk 1 (by omega) (by omega) (by omega) (by omega), l1])
    (by simp [Function.update_apply, hk 16 (by omega) (by omega) (by omega) (by omega), l16])
    (by simp [Function.update_apply, m22]) (by simp [Function.update_apply, m23]) (by unfold h2Q3OSReqWs at hbd; omega)
  refine IEnds.mono hfin (by simp [Expr.cost]; omega) ?_
  rintro σ3 r3 ⟨f0, f1, f2, f3, f4⟩
  have ht := osx6_tail_of (Q := Q) (ps := ps) (hn := hn) (source := source) (plan := plan) (b := b) (hb := hb) o
    (μin := μin) (μ := σ.mem) (μ2 := μ2) (μ3 := σ3.mem) (live := live) (r2 := r2) (r3 := r3)
    (cat := o.fr₀+h2Q3OSWs (h2QSites x hp)) (e := e) (pre := e+(h2QReqs x hp)*o.F*o.nmax)
    (ws := e+(h2QReqs x hp)*o.F*o.nmax+(h2QReqs x hp)*o.F*(o.L+1)) (rec := e+(h2QReqs x hp)*o.F*o.nmax+(h2QReqs x hp)*o.F*(o.L+1)+4*(h2QSites x hp+o.L+2))
    hRec hI rfl rfl rfl (by unfold h2Q3OSReqWs; rfl) (by unfold h2Q3OSReqWs at hbd; omega) (by rw [← hm]; exact h2s) h2r h2d f1 f2 f3 f4
  obtain ⟨t1, t2, t3, t4, t5⟩ := ht
  exact ⟨_, f0, by omega, by unfold h2Q3OSReqWs at hbd; omega, t2, t3, t4, t5⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX6Time` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, shells X6: the time bound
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

theorem osx6_cnt_sum (c : ℕ → ℕ) (F : ℕ) (S : ℕ) (h : ∀ i < S, c i < F) :
    ∑ k ∈ Finset.range F, osx6Cnt c S k = S := by
  induction S with
  | zero => simp [osx6Cnt]
  | succ j ih =>
    have := ih (fun i hi => h i (by omega))
    simp only [osx6Cnt_succ, Finset.sum_add_distrib]
    rw [this]
    have hj := h j (by omega)
    rw [Finset.sum_ite_eq]
    simp [Finset.mem_range, hj]

theorem osx6_time (c4 c5 T F S L nmax R W1 W2 : ℕ) (hT : 0 < T) (hF : 0 < F)
    (hTS : T*S ≤ W1) :
    300+(14*S+300)+(54*(T*F)+T*(40*S+30)+c4*W1+300)+
      (c5*(W2+R*((F+1)*(nmax+L+2)))+38*R+500) ≤
    (c4+c5+2000)*(W1+W2+T*F*(L+2)+R*(F+1)*(nmax+L+2)+1+1) := by
  have h1 : S ≤ T*S := Nat.le_mul_of_pos_left _ hT
  have h2 : T*F ≤ T*F*(L+2) := Nat.le_mul_of_pos_right _ (by omega)
  have h3 : R ≤ R*(F+1)*(nmax+L+2) := by
    calc R = R*1*1 := by ring
      _ ≤ R*(F+1)*(nmax+L+2) := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
  have h4 : R*((F+1)*(nmax+L+2)) = R*(F+1)*(nmax+L+2) := by ring
  have h5 : T*(40*S+30) = 40*(T*S)+30*T := by ring
  have h6 : T ≤ T*F := Nat.le_mul_of_pos_right _ hF
  rw [h4, h5]
  nlinarith [Nat.zero_le (c4*W1), Nat.zero_le (c5*(W2+R*(F+1)*(nmax+L+2))), Nat.zero_le (c4*(W1+W2+T*F*(L+2)+R*(F+1)*(nmax+L+2)+1+1)),
    Nat.zero_le (c5*(W1+W2+T*F*(L+2)+R*(F+1)*(nmax+L+2)+1+1)), Nat.mul_le_mul_left c4 (show W1 ≤ W1+W2+T*F*(L+2)+R*(F+1)*(nmax+L+2)+1+1 by omega),
    Nat.mul_le_mul_left c5 (show W2+R*(F+1)*(nmax+L+2) ≤ W1+W2+T*F*(L+2)+R*(F+1)*(nmax+L+2)+1+1 by omega)]

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX6TS` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, shells X6: the unit sizes sum to the sites of every partition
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

theorem osx6_n_le_catW (n L : ℕ) : n ≤ h2Q3OSCatW n L := by
  unfold h2Q3OSCatW
  have h1 : n < 16^n := lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_left (by norm_num) n)
  have h2 : 1 ≤ (L+2)^2*(n+2)^(L+2) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  calc n ≤ 16^n := h1.le
    _ ≤ (L+2)^2*(n+2)^(L+2)*16^n := Nat.le_mul_of_pos_left _ h2

section

variable {C : MixCert} {Q : H2MDictReq} {ps : PlanStage} {x : OracleInst} [NeZero x.p]
  {hp : 0 < x.p} {lim : Limits} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length}

theorem osx6_TS (o : H2Q3OSObj C x hp) {μ : ℕ → ℤ} {live : Set ℤ} {ra ctx dsc geo pt ut : ℕ}
    (hf : OSX6Facts o μ live ra ctx dsc geo pt ut) :
    o.T*h2QSites x hp ≤ ∑ τ : Fin o.T, ∑ f : Fin o.F, h2Q3OSCatW (o.U τ f).n (o.U τ f).L := by
  obtain ⟨c, hc1, hc2⟩ := osx6_rows o hf (subset_refl live) (μ' := μ) (fun _ _ => rfl)
  have : ∀ τ : Fin o.T, h2QSites x hp ≤ ∑ f : Fin o.F, h2Q3OSCatW (o.U τ f).n (o.U τ f).L := by
    intro τ
    have hs := osx6_cnt_sum (c τ) o.F (h2QSites x hp) (fun i hi => (hc1 τ τ.isLt i hi).2.1)
    rw [← hs, ← Fin.sum_univ_eq_sum_range (fun k => osx6Cnt (c τ) (h2QSites x hp) k) o.F]
    exact Finset.sum_le_sum fun f _ => by rw [hc2 τ f]; exact osx6_n_le_catW _ _
  calc o.T*h2QSites x hp = ∑ τ : Fin o.T, h2QSites x hp := by simp
    _ ≤ _ := Finset.sum_le_sum fun τ _ => this τ

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX6Drv` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, shells X6: the driver body and its run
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

/-- The driver. Procedures at `A.driver+j`: `1` pow, `2` zero, `3` count step, `4` count,
`5` units, `6` requests. -/
def osx6DriverBody (A : H2Q3OSAddr) : Stmt :=
  osx6RdBody ;;
  (.call (A.driver+1) [k 4, v 7] 15 ;; osx6Lay1) ;;
  (.call (A.driver+2) [v 16, v 18, v 17] 21 ;;
    .call (A.driver+4) [v 16, v 13, v 10, v 7, v 9, v 18] 21 ;;
    .call (A.driver+5) [v 16, v 18, v 11, v 14, v 2, v 17, v 19] 20) ;;
  (osx6Lay2 ;; .call (A.driver+6) [v 1, v 16, v 22, v 23, v 24, v 5] 21 ;; osx6FinBody)

/-- The library of the part. -/
def osx6Lib (A : H2Q3OSAddr) : Program :=
  [osx6DriverBody A, h2q3opx2PowBody, osx6ZBody, osx6CrBody, osx6CnBody (A.driver+3),
    osx6UBody A.scat, osx6RBody A.sreq]

theorem osx6Lib_length (A : H2Q3OSAddr) : (osx6Lib A).length = 7 := rfl

section

variable {C : MixCert} {Q : H2MDictReq} {ps : PlanStage} {x : OracleInst} [NeZero x.p]
  {hp : 0 < x.p} {lim : Limits} {P : Program} {d : ℕ}

theorem osx6_hunit {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem : ℕ → ℤ} {live : Set ℤ}
    (o : H2Q3OSObj C x hp) (hRec : o.Rec Q ps lim hn source plan b hb mem live) :
    ∀ τ f, (o.U τ f).L = o.L := fun τ f =>
  ((o.G.fam τ).hL f).trans (hRec.2 τ).1

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX6Run` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, shells X6: the driver spec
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

variable {C : MixCert} {Q : H2MDictReq} {ps : PlanStage} {c4 c5 : ℕ}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem osx6_driver_spec (A : H2Q3OSAddr) (P : Program) (h4 : H2Q3OSCatSpec c4 A P)
    (h5 : H2Q3OSReqSpec C Q ps c5 A P)
    (hP : ∀ i < 7, P[A.driver+i]? = (osx6Lib A)[i]?) :
    H2Q3OSDriverSpec C Q ps (c4+c5+2000) A P := by
  intro lim d x _ hp hn source plan b hb mem live o hRec hS hd hspc hw
  refine ⟨osx6DriverBody A, by simpa [osx6Lib] using hP 0 (by omega), ?_⟩
  have hpw : P[A.driver+1]? = some h2q3opx2PowBody := by simpa [osx6Lib] using hP 1 (by omega)
  have hpz : P[A.driver+2]? = some osx6ZBody := by simpa [osx6Lib] using hP 2 (by omega)
  have hpc : P[A.driver+3]? = some osx6CrBody := by simpa [osx6Lib] using hP 3 (by omega)
  have hpn : P[A.driver+4]? = some (osx6CnBody (A.driver+3)) := by simpa [osx6Lib] using hP 4 (by omega)
  have hpu : P[A.driver+5]? = some (osx6UBody A.scat) := by simpa [osx6Lib] using hP 5 (by omega)
  have hpr : P[A.driver+6]? = some (osx6RBody A.sreq) := by simpa [osx6Lib] using hP 6 (by omega)
  obtain ⟨ra, ctx, dsc, geo, pt, ut, hf⟩ := osx6_facts o hRec
  obtain ⟨hF0, hFS, hT0, -, -, -, nS⟩ := h2q3osx_atoms o hRec
  have hunit := osx6_hunit o hRec
  have hw0 := hS.space_le
  have hcells : 16 ≤ h2Q3OSCells o := by unfold h2Q3OSCells; omega
  have hTS := osx6_TS o hf
  have htime := osx6_time c4 c5 o.T o.F (h2QSites x hp) o.L o.nmax (h2QReqs x hp)
    (∑ τ : Fin o.T, ∑ f : Fin o.F, h2Q3OSCatW (o.U τ f).n (o.U τ f).L)
    (∑ z : Fin (h2QReqs x hp), h2Q3OSReqWz o z) hT0 hF0 hTS
  have hRw : ((h2QReqs x hp : ℕ) : ℤ) ≤ lim.word := by
    have h1 : h2QReqs x hp ≤ h2QReqs x hp*o.F*(o.L+1) := by
      calc h2QReqs x hp = h2QReqs x hp*1*1 := by ring
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ hF0) (by omega)
    have h2 : h2QReqs x hp*o.F*(o.L+1) ≤ h2QReqs x hp*o.F*(o.nmax+o.L+1) :=
      Nat.mul_le_mul_left _ (by omega)
    unfold h2Q3OSCells at hspc
    exact le_trans (by exact_mod_cast (by omega : h2QReqs x hp ≤ lim.space)) hw0
  have hsp0 := osx6_u_sp o hspc
  have hWs : h2Q3OSWs (h2QSites x hp) = 16*(h2QSites x hp+2)*4^(h2QSites x hp) := rfl
  have hB4 : (((4^(h2QSites x hp) : ℕ)) : ℤ) ≤ lim.word := by
    refine le_trans ?_ hw
    unfold h2Q3OSWord
    have : 4^(h2QSites x hp) ≤ 16^(h2QSites x hp) := Nat.pow_le_pow_left (by norm_num) _
    exact_mod_cast le_trans this (Nat.le_add_right _ _)
  have h4S : 1 ≤ 4^(h2QSites x hp) := Nat.one_le_pow _ _ (by norm_num)
  have hm1 : 16*(h2QSites x hp+2) ≤ h2Q3OSWs (h2QSites x hp) := by
    rw [hWs]; exact Nat.le_mul_of_pos_right _ h4S
  have hTF1 : o.T*o.F ≤ o.T*o.F*((o.L+1)*2) := Nat.le_mul_of_pos_right _ (by omega)
  have hcatS : o.fr₀+16*(h2QSites x hp+2)*4^(h2QSites x hp)+o.T*o.F*((o.L+1)*2) ≤ lim.space := by
    have := hsp0; rw [hWs] at this; exact this
  have hSp : h2QSites x hp+2 ≤ lim.space := by omega
  have hTFp : 0 < o.T*o.F := Nat.mul_pos hT0 hF0
  have hL1s : (o.L+1)*2 ≤ o.T*o.F*((o.L+1)*2) := Nat.le_mul_of_pos_left _ hTFp
  have hTFs : o.T*o.F ≤ lim.space := by omega
  have hL1sp : (o.L+1)*2 ≤ lim.space := by omega
  have key : IEnds lim P d (osx6DriverBody A) ⟨frame [(b : ℤ),(o.r₀ : ℤ),(o.fr₀ : ℤ)], mem⟩ live
      (300+(14*h2QSites x hp+300)+(54*(o.T*o.F)+o.T*(40*h2QSites x hp+30)+c4*(∑ τ : Fin o.T, ∑ f : Fin o.F,
        h2Q3OSCatW (o.U τ f).n (o.U τ f).L)+300)+(c5*(∑ z : Fin (h2QReqs x hp), h2Q3OSReqWz o z+
        h2QReqs x hp*((o.F+1)*(o.nmax+o.L+2)))+38*h2QReqs x hp+500))
      (fun σ' r' => OSX6Tail C Q ps lim hn source plan b hb o mem σ' r') := by
    unfold osx6DriverBody
    refine IEnds.seq 300 (osx6_rd_run (d := d) o (σ := ⟨frame [(b : ℤ),(o.r₀ : ℤ),(o.fr₀ : ℤ)], mem⟩)
      (r := live) hS hf subset_rfl (by simp [frame]) (by omega) hRw) ?_ (by omega)
    rintro σ1 r1 ⟨k1, m1, rr1, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14⟩
    have l2 : σ1.loc 2 = o.fr₀ := by rw [k1 2 (by omega)]; simp [frame]
    have l1 : σ1.loc 1 = o.r₀ := by rw [k1 1 (by omega)]; simp [frame]
    refine IEnds.seq (14*h2QSites x hp+300) (osx6_pha_run (d := d) (pp := A.driver+1) hS hpw (by omega) l2 v7 v9 v10 v11
      hB4 hSp hcatS hTFs hL1sp) ?_ (by omega)
    rintro σ2 r2 ⟨hr2r, m2, k2, v15, v16, v17, v18, v19⟩
    have hr2 : live ⊆ r2 := by rw [← rr1] at *; exact hr2r
    have m21 : σ2.mem = mem := by rw [m2]; exact m1
    have hf2 : OSX6Facts o σ2.mem live ra ctx dsc geo pt ut := by rw [m21]; exact hf
    have g2 : ∀ i, i < 15 → σ2.loc i = σ1.loc i := k2
    have hW16 : σ2.loc 16 = ((o.fr₀+h2Q3OSWs (h2QSites x hp) : ℕ) : ℤ) := by rw [v16]; rfl
    have hW19 : σ2.loc 19 = ((o.fr₀+h2Q3OSWs (h2QSites x hp)+o.T*o.F*((o.L+1)*2) : ℕ) : ℤ) := by
      rw [v19]; rfl
    refine IEnds.seq (54*(o.T*o.F)+o.T*(40*h2QSites x hp+30)+c4*(∑ τ : Fin o.T, ∑ f : Fin o.F,
        h2Q3OSCatW (o.U τ f).n (o.U τ f).L)+300)
      (osx6_phb_run (d := d) h4 o hpz hpc hpn hpu hS hf2 hr2 hd hw hspc hunit nS hT0 hF0
        (by rw [g2 2 (by omega)]; exact l2) (by rw [g2 7 (by omega)]; exact v7)
        (by rw [g2 9 (by omega)]; exact v9) (by rw [g2 10 (by omega)]; exact v10)
        (by rw [g2 11 (by omega)]; exact v11) (by rw [g2 13 (by omega)]; exact v13)
        (by rw [g2 14 (by omega)]; exact v14) hW16 v17 v18 hW19) ?_ (by omega)
    rintro σ3 r3 ⟨k3, e, v20, hI⟩
    have hI' : OSX6Inv o mem σ3.mem live r3 (o.fr₀+h2Q3OSWs (h2QSites x hp)) e (o.T*o.F) := by
      rw [← m21]; exact hI
    have g3 : ∀ i, i < 15 → σ3.loc i = σ1.loc i := fun i hi => by rw [k3 i (by omega), g2 i hi]
    refine IEnds.mono (osx6_phc_run (d := d) h5 hpr o hS hd hw hspc hF0 hRec hI'
      (by rw [g3 1 (by omega)]; exact l1) (by rw [g3 5 (by omega)]; exact v5)
      (by rw [g3 7 (by omega)]; exact v7) (by rw [g3 9 (by omega)]; exact v9)
      (by rw [g3 11 (by omega)]; exact v11) (by rw [g3 12 (by omega)]; exact v12)
      (by rw [k3 16 (by omega), hW16]) v20) (by omega) (fun _ _ h => h)
  obtain ⟨σ', t, r', he, ht, rec, l0, hfr, hrb, hmem, hlive, hbel, hcat⟩ := key
  exact ⟨σ', t, r', rec, le_trans ht (by unfold h2Q3OSWork; simp only [hunit] at htime ⊢; exact htime), he, l0, hfr, hrb, hmem, hlive, hbel, hcat⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX6Done` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, shells X6: the driver part

STATUS: DONE. `h2q3os_x6_driver_done : type_of% @h2q3os_x6_driver` is proved (axioms: propext,
Classical.choice, Quot.sound), with `c = c4+c5+2000`. Library: `osx6Lib A` (7 procedures at
`A.driver+0..6`: driver, pow, zero, count step, count, units, requests). Modules
FrontierH2_Q3_OwnerShellsX6{Facts,Zero,Cnt,UDef,UStep,ULoop,RLoop,RMain,Fin,Post,Rd,PhA,Brg,PhB,
PhB2,Lay,Lay2,PhC,PhC2,Time,TS,Drv,Run,Done}, all in lakefile.toml. Fmt/Parts unchanged; the spec
was true (used `0 < T`, `0 < F` from `h2q3osx_atoms` for the time bound).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

theorem h2q3os_x6_driver_done : type_of% @h2q3os_x6_driver := by
  intro C Q ps c4 c5
  refine ⟨c4+c5+2000, ⟨⟨osx6Lib, 7, fun _ => rfl, fun _ => 0, ?_⟩⟩⟩
  intro A P base hown hInst hNeed
  have hb : A.driver = base := by simpa using hown 0
  subst hb
  exact osx6_driver_spec A P hNeed.1 hNeed.2 (fun i hi => hInst i (by rw [osx6Lib_length]; exact hi))

#print axioms h2q3os_x6_driver_done

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierAssemblyQ3` -/

section

/-! Top-level wiring of the Q3 route: `apsp_target_q3`. The Q3 plan stage comes from the R-chain
(`FrontierAsmR_*`, no `H2AnchorBridge`); every remaining stub that has a closed type-equal
`_final/_done/_of_parts` companion is replaced transitively by `subst_auto`. -/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The plan stage of `asm_planStage`, with its `pairC` bound (`frontierPStage` sets `planPairC`). -/
theorem asmQ_planStage : ∃ ps : PlanStage, ps.pairC ≤ planPairC := by
  obtain ⟨cw⟩ := frontierPC_assemble_done (frontierPC_locators_done) frontierPC_catalog
    frontierPC_tables frontierPC_greedy
  obtain ⟨pw⟩ := frontierP_paramWriter_done
  exact ⟨frontierPStage cw pw, le_refl _⟩

theorem asmQ_pairPass_raw (ps : PlanStage) (hpc : ps.pairC ≤ planPairC) : Nonempty (PairPass ps) :=
  let ⟨S⟩ := frontierH2C5B_prepareR_of_mix asmMixCert ps hpc
  let ⟨Cw,Nw,hW⟩ := frontierH2C5B_widthEnv
  frontierH2_pass (asmToPrep (S.toBuilder Cw Nw hW).toCore)

theorem asmQ_fullFold_raw : EndStatement.APSP.SolvedInTime fullFoldAPSPExponent := by
  obtain ⟨ps, hpc⟩ := asmQ_planStage
  obtain ⟨bank⟩ := asm_lowBank ps
  obtain ⟨lo⟩ := frontier_lowStage_of_bank_fixed
    (lowReadoutWordsFixed_of_stub frontier_lowReadoutWords_fixed) ps bank
  obtain ⟨pass⟩ := asmQ_pairPass_raw ps hpc
  obtain ⟨hi⟩ := frontier_highStage_of_pairPass_done ps pass
  obtain ⟨ds⟩ := frontier_descStage_done
  exact frontier_endpoint_withInput_done (core := core ps lo hi ds) (e := entries)
    (Region := ℕ) (Job := lo.Job) le_rfl
    (by simp [core,entries,stageLib,fixedCore])
    (core_get ps lo hi ds rfl) (core_get ps lo hi ds rfl) (core_get ps lo hi ds rfl)
    (core_get ps lo hi ds rfl) (core_get ps lo hi ds rfl) (core_get ps lo hi ds rfl)
    (core_get ps lo hi ds rfl)
    (frontier_slabStage_done ps lo hi ds) (frontier_slabNeed_poly_done ps lo hi ds)
    (asm_work ps lo hi ds)

subst_auto asmQ_fullFold_raw => asmQ_fullFold

theorem apsp_target_q3 : EndStatement.APSP.SolvedInTime (14956759739477/5000000000000 : ℚ) :=
  asmQ_fullFold

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.apsp_target_q3

end

-- ported by pkg/scripts/port.py

import Submission.M128
import Submission.M129
import Submission.M130
import Submission.M132
import Submission.M133
import Submission.M134
import Submission.M136
import Submission.M139
import Submission.M4
import Submission.M43
import Submission.M86
import Submission.M88
import Submission.M89
import Submission.M92
import Submission.M97
import Submission.M98

set_option autoImplicit true
set_option maxHeartbeats 800000

/-! ### merged from `FrontierH2_Q3_CsrJobsScatterStageB` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JB: the middle segments (pass 1, prefix loops)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp H2q3s5

noncomputable section

theorem h2q3cjsRegs_of_loc {y : H2cjsLay} {σ σ' : State}
    (h : ∀ x', x' < 25 → σ'.loc x' = σ.loc x') (hR : H2cjsRegs y σ) : H2cjsRegs y σ' := by
  obtain ⟨a2, a4, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24⟩ := hR
  exact ⟨(h 2 (by norm_num)).trans a2, (h 4 (by norm_num)).trans a4, (h 11 (by norm_num)).trans a11,
    (h 12 (by norm_num)).trans a12, (h 13 (by norm_num)).trans a13, (h 14 (by norm_num)).trans a14,
    (h 15 (by norm_num)).trans a15, (h 16 (by norm_num)).trans a16, (h 17 (by norm_num)).trans a17,
    (h 18 (by norm_num)).trans a18, (h 19 (by norm_num)).trans a19, (h 20 (by norm_num)).trans a20,
    (h 21 (by norm_num)).trans a21, (h 22 (by norm_num)).trans a22, (h 23 (by norm_num)).trans a23,
    (h 24 (by norm_num)).trans a24⟩

theorem h2q3cjs_lay_ord (y : H2cjsLay) :
    y.cn+y.L+1 = y.cz ∧ y.cz+y.q = y.cj ∧ y.cj+y.L+1 = y.rowB ∧ y.cn = y.fr ∧
    y.rowB+y.q = y.colB ∧ y.colB+y.c = y.S ∧ y.S+4*y.N = y.ct ∧ y.ct+3*(y.L+1) = y.qb ∧
    y.qb+y.N = y.rb2 ∧ y.rb2+2*y.N = y.zt ∧ y.zt+y.N = y.rcd ∧ y.rcd+4 = y.top := by
  simp only [H2cjsLay.cz, H2cjsLay.cj, H2cjsLay.rowB, H2cjsLay.colB, H2cjsLay.S,
    H2cjsLay.ct, H2cjsLay.qb, H2cjsLay.rb2, H2cjsLay.zt, H2cjsLay.rcd, H2cjsLay.top, H2cjsLay.cn]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | omega

/-- Facts about the stream table (pass 2's form). -/
def H2cjsSF (y : H2cjsLay) (Sq : List H2cjsEnt) (mem : ℕ → ℤ) (r : Set ℤ) : Prop :=
  ∀ k < y.N, ∀ e, Sq[k]? = some e →
    mem (y.S+4*k) = (e.1 : ℤ) ∧ mem (y.S+4*k+1) = (e.2.1 : ℤ) ∧
    mem (y.S+4*k+2) = (e.2.2.1 : ℤ) ∧ mem (y.S+4*k+3) = (e.2.2.2 : ℤ) ∧
    ∀ i < 4, ((y.S+4*k+i : ℕ) : ℤ) ∈ r

/-- Facts about the job table (pass 2's form). -/
def H2cjsCF (y : H2cjsLay) (Sq : List H2cjsEnt) (mem : ℕ → ℤ) (r : Set ℤ) : Prop :=
  ∀ j ≤ y.L, mem (y.ct+3*j) = (h2q3cjsCntJ Sq j : ℤ) ∧
    mem (y.ct+3*j+1) = ((y.qb+h2q3cjsPre (h2q3cjsCntJ Sq) j : ℕ) : ℤ) ∧
    mem (y.ct+3*j+2) = ((y.rb2+2*h2q3cjsPre (h2q3cjsCntJ Sq) j : ℕ) : ℤ) ∧
    ∀ i < 3, ((y.ct+3*j+i : ℕ) : ℤ) ∈ r

theorem H2cjsSF.mono {y : H2cjsLay} {Sq : List H2cjsEnt} {mem mem' : ℕ → ℤ} {r r' : Set ℤ}
    (h : H2cjsSF y Sq mem r) (hs : ∀ a, y.S ≤ a → a < y.S+4*y.N → mem' a = mem a) (hr : r ⊆ r') :
    H2cjsSF y Sq mem' r' := fun k hk e he => by
  obtain ⟨a, b, c, d, l⟩ := h k hk e he
  refine ⟨?_, ?_, ?_, ?_, fun i hi => hr (l i hi)⟩
  · rw [hs _ (by omega) (by omega)]; exact a
  · rw [hs _ (by omega) (by omega)]; exact b
  · rw [hs _ (by omega) (by omega)]; exact c
  · rw [hs _ (by omega) (by omega)]; exact d

theorem H2cjsCF.mono {y : H2cjsLay} {Sq : List H2cjsEnt} {mem mem' : ℕ → ℤ} {r r' : Set ℤ}
    (h : H2cjsCF y Sq mem r) (hs : ∀ a, y.ct ≤ a → a < y.ct+3*(y.L+1) → mem' a = mem a)
    (hr : r ⊆ r') : H2cjsCF y Sq mem' r' := fun j hj => by
  obtain ⟨a, b, c, l⟩ := h j hj
  refine ⟨?_, ?_, ?_, fun i hi => hr (l i hi)⟩
  · rw [hs _ (by omega) (by omega)]; exact a
  · rw [hs _ (by omega) (by omega)]; exact b
  · rw [hs _ (by omega) (by omega)]; exact c

theorem H2cjsArr.mono' {mem mem' : ℕ → ℤ} {r r' : Set ℤ} {a n : ℕ} {f : ℕ → ℕ}
    (h : H2cjsArr mem r a n f) (hs : ∀ i < n, mem' (a+i) = mem (a+i)) (hr : r ⊆ r') :
    H2cjsArr mem' r' a n f := fun i hi => ⟨by rw [hs i hi]; exact (h i hi).1, hr (h i hi).2⟩

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrJobsScatterStageC` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JB: pass 1 to the epilogue
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp H2q3s5

noncomputable section

/-- What the second half leaves (relative to the state `σ` before pass 1). -/
def H2cjsQB (y : H2cjsLay) (Sq : List H2cjsEnt) (σ σ' : State) (r r' : Set ℤ) (r0 : ℕ) : Prop :=
  σ'.loc 0 = (y.rcd : ℤ) ∧ (∀ z < y.fr, σ'.mem z = σ.mem z) ∧
  (∀ j ≤ y.L, σ'.mem (y.ct+3*j) = (h2q3cjsCntJ Sq j : ℤ) ∧
    σ'.mem (y.ct+3*j+1) = ((y.qb+h2q3cjsPre (h2q3cjsCntJ Sq) j : ℕ) : ℤ) ∧
    σ'.mem (y.ct+3*j+2) = ((y.rb2+2*h2q3cjsPre (h2q3cjsCntJ Sq) j : ℕ) : ℤ) ∧
    ∀ i < 3, ((y.ct+3*j+i : ℕ) : ℤ) ∈ r') ∧
  (∀ k < y.N, ∀ e, Sq[k]? = some e →
    σ'.mem (y.qb+h2q3cjsSlot Sq k) = (h2q3cjsCellK Sq k : ℤ) ∧
    σ'.mem (y.rb2+2*h2q3cjsSlot Sq k) = (e.2.2.1 : ℤ) ∧
    σ'.mem (y.rb2+2*h2q3cjsSlot Sq k+1) = (e.2.2.2 : ℤ)) ∧
  (∀ i < y.N, ((y.qb+i : ℕ) : ℤ) ∈ r') ∧ (∀ i < 2*y.N, ((y.rb2+i : ℕ) : ℤ) ∈ r') ∧
  (∀ z < y.q, ∀ t < h2q3cjsCntZ Sq z, σ'.mem (y.zt+h2q3cjsPre (h2q3cjsCntZ Sq) z+t) = (z : ℤ)) ∧
  (∀ c < y.N, ((y.zt+c : ℕ) : ℤ) ∈ r') ∧
  σ'.mem y.rcd = (y.top : ℤ) ∧ σ'.mem (y.rcd+1) = (r0 : ℤ) ∧ σ'.mem (y.rcd+2) = (y.ct : ℤ) ∧
  σ'.mem (y.rcd+3) = (y.zt : ℤ) ∧ (∀ i < 4, ((y.rcd+i : ℕ) : ℤ) ∈ r') ∧ r ⊆ r'

theorem h2q3cjs_pre_le (f : ℕ → ℕ) {a b : ℕ} (h : a ≤ b) : h2q3cjsPre f a ≤ h2q3cjsPre f b := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => rw [h2q3cjs_pre_succ]; omega

set_option maxHeartbeats 4000000 in
theorem h2q3cjs_partB {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (I : H2Q3CIn x hp) (M : H2MMenu)
    {lim : Limits} {P : Program} {d : ℕ} (y : H2cjsLay) (σ : State) (r : Set ℤ)
    (rowT jobTab jp gt r0 : ℕ) (hsw : (lim.space : ℤ) ≤ lim.word) (hR : H2cjsRegs y σ)
    (htop : y.top ≤ lim.space) (h1 : σ.loc 1 = (r0 : ℤ)) (h5 : σ.loc 5 = (jp : ℤ))
    (h6 : σ.loc 6 = (gt : ℤ)) (h8 : σ.loc 8 = (rowT : ℤ)) (h9 : σ.loc 9 = (I.ng : ℤ))
    (h10 : σ.loc 10 = (jobTab : ℤ)) (hSt : H2cjsStat I M σ.mem r y rowT jobTab jp gt)
    (hcn : H2cjsArr σ.mem r y.cn (y.L+1) (fun _ => 0))
    (hcz : H2cjsArr σ.mem r y.cz y.q (fun _ => 0))
    (hcj : H2cjsArr σ.mem r y.cj (y.L+1) (fun _ => 0))
    (hlen : (h2q3cjsSq I M).length = y.N)
    (hrng : ∀ e ∈ h2q3cjsSq I M, e.1 < y.q ∧ e.2.1 ≤ y.L) :
    IEnds lim P d (h2q3cjsPass1 ;; h2q3cjsPrefJ ;; h2q3cjsPrefZ ;; h2q3cjsPass2 ;; h2q3cjsEpilogue)
      σ r ((810*(I.ng+y.N+h2q3cjsBlkCost I M)+400) + (200*(y.L+1)+50) + (200*(y.q+y.N)+50) +
        (400*y.N+50) + 300)
      (fun σ' r' => H2cjsQB y (h2q3cjsSq I M) σ σ' r r' r0) := by
  set Sq := h2q3cjsSq I M with hSq
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12⟩ := h2q3cjs_lay_ord y
  have hJ : ∀ e ∈ Sq, (·.2.1 : H2cjsEnt → ℕ) e < y.L+1 := fun e he => by
    have := (hrng e he).2; simp only; omega
  have hZ : ∀ e ∈ Sq, (·.1 : H2cjsEnt → ℕ) e < y.q := fun e he => (hrng e he).1
  have hPJ : h2q3cjsPre (h2q3cjsCntJ Sq) (y.L+1) = y.N := by
    have : h2q3cjsCntJ Sq = h2q3cjsKc (·.2.1) Sq := funext (h2q3cjsCntJ_eq Sq)
    rw [this, h2q3cjsKc_total (g := (·.2.1)) (Sq := Sq) hJ, hlen]
  have hPZ : h2q3cjsPre (h2q3cjsCntZ Sq) y.q = y.N := by
    have : h2q3cjsCntZ Sq = h2q3cjsKc (·.1) Sq := funext (h2q3cjsCntZ_eq Sq)
    rw [this, h2q3cjsKc_total (g := (·.1)) (Sq := Sq) hZ, hlen]
  have hSt' : H2cjsStat I M σ.mem r y rowT jobTab jp gt := hSt
  refine IEnds.thenI (810*(I.ng+y.N+h2q3cjsBlkCost I M)+400)
    (h2q3cjsPass1_proof (h2q3cjsRec_proof h2q3cjsBlk_proof h2q3cjsInc_proof) I M lim P d y rowT
      jobTab jp gt σ r hsw hR htop h5 h6 h8 h9 h10 hSt hcn hcz) (by omega) ?_
  intro σ1 r1 ⟨a1, ⟨a2, a3, a4⟩, a5, a6⟩
  have hT1 : Sq.take y.N = Sq := List.take_of_length_le (by omega)
  rw [hT1] at a3 a4
  have hcnE : h2q3cjsCntJ Sq = fun j => h2q3cjsCntJ Sq j := rfl
  -- prefix over jobs
  refine IEnds.thenI (200*(y.L+1)+50)
    (h2q3cjsPrefJ_proof lim P d y (h2q3cjsCntJ Sq) σ1 r1 hsw
      (h2q3cjsRegs_of_loc a1 hR) htop a3 hPJ.le) (by omega) ?_
  intro σ2 r2 ⟨b1, b2, b3, b4, b5⟩
  have hR2 := h2q3cjsRegs_of_loc (σ := σ) (fun x' hx => (b1 x' hx).trans (a1 x' hx)) hR
  have hz2 : H2cjsArr σ2.mem r2 y.cz y.q (h2q3cjsCntZ Sq) := fun i hi => by
    obtain ⟨u, v⟩ := a4 i hi
    exact ⟨by rw [b2 _ (by omega)]; exact u, b5 v⟩
  refine IEnds.thenI (200*(y.q+y.N)+50)
    (h2q3cjsPrefZ_proof lim P d y (h2q3cjsCntZ Sq) σ2 r2 hsw hR2 htop hz2 hPZ) (by omega) ?_
  intro σ3 r3 ⟨c1, c2, c3, c4, c5, c6⟩
  have hR3 := h2q3cjsRegs_of_loc (σ := σ2) c1 hR2
  have s3 : ∀ a, y.S ≤ a → a < y.S+4*y.N → σ3.mem a = σ1.mem a := fun a h h' => by
    rw [c2 a (by omega) (by omega), b2 a (by omega)]
  have hS3 : ∀ k < y.N, ∀ e, Sq[k]? = some e →
      σ3.mem (y.S+4*k) = (e.1 : ℤ) ∧ σ3.mem (y.S+4*k+1) = (e.2.1 : ℤ) ∧
      σ3.mem (y.S+4*k+2) = (e.2.2.1 : ℤ) ∧ σ3.mem (y.S+4*k+3) = (e.2.2.2 : ℤ) ∧
      ∀ i < 4, ((y.S+4*k+i : ℕ) : ℤ) ∈ r3 := fun k hk e he => by
    obtain ⟨u1, u2, u3, u4, u5⟩ := a2 k hk e he
    refine ⟨?_, ?_, ?_, ?_, fun i hi => c6 (b5 (u5 i hi))⟩ <;>
      first | (rw [s3 _ (by omega) (by omega)]; assumption)
  have hC3 : ∀ j ≤ y.L, σ3.mem (y.ct+3*j) = (h2q3cjsCntJ Sq j : ℤ) ∧
      σ3.mem (y.ct+3*j+1) = ((y.qb+h2q3cjsPre (h2q3cjsCntJ Sq) j : ℕ) : ℤ) ∧
      σ3.mem (y.ct+3*j+2) = ((y.rb2+2*h2q3cjsPre (h2q3cjsCntJ Sq) j : ℕ) : ℤ) ∧
      ∀ i < 3, ((y.ct+3*j+i : ℕ) : ℤ) ∈ r3 := fun j hj => by
    obtain ⟨u1, u2, u3⟩ := b3 j hj
    refine ⟨?_, ?_, ?_, fun i hi => ?_⟩
    · rw [c2 _ (by omega) (by omega)]; exact u1
    · rw [c2 _ (by omega) (by omega)]; exact u2
    · rw [c2 _ (by omega) (by omega)]; exact u3
    · have h := b4 (3*j+i) (by omega)
      rw [← Nat.add_assoc] at h
      exact c6 h
  have hcj3 : H2cjsArr σ3.mem r3 y.cj (y.L+1) (fun _ => 0) := fun i hi => by
    obtain ⟨u, v⟩ := hcj i hi
    refine ⟨?_, c6 (b5 (a6 v))⟩
    rw [c2 _ (by omega) (by omega), b2 _ (by omega), a5 _ (by omega) (by omega)]; exact u
  refine IEnds.thenI (400*y.N+50)
    (h2q3cjsPass2_proof lim P d y Sq σ3 r3 hsw hR3 htop hlen hrng hS3 hC3 c3 hcj3) (by omega) ?_
  intro σ4 r4 ⟨d1, d2, d3, d4, d5, d6⟩
  have hR4 := h2q3cjsRegs_of_loc (σ := σ3) d1 hR3
  have l1 : σ4.loc 1 = (r0 : ℤ) := by
    rw [d1 1 (by norm_num), c1 1 (by norm_num), b1 1 (by norm_num), a1 1 (by norm_num)]; exact h1
  refine IEnds.mono (h2q3cjsEpi_proof lim P d σ4 r4 y r0 hsw hR4 htop l1) (by omega) ?_
  intro σ5 r5 ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩
  have f5 : ∀ a, a < y.rcd → σ5.mem a = σ4.mem a := fun a h => e3 a (Or.inl h)
  refine ⟨e1, fun z hz => ?_, fun j hj => ?_, fun k hk e he => ?_, fun i hi => e9 (d4 i hi),
    fun i hi => e9 (d5 i hi), fun z hz t ht => ?_, fun c hc => e9 (d6 (c5 c hc)), e4, e5, e6, e7, e8,
    fun u hu => e9 (d6 (c6 (b5 (a6 hu))))⟩
  · rw [f5 z (by omega), d2 z (by omega) (by omega) (by omega) (by omega),
      c2 z (by omega) (by omega), b2 z (by omega), a5 z (by omega) (by omega)]
  · obtain ⟨u1, u2, u3, u4⟩ := hC3 j hj
    have G : ∀ a, y.ct ≤ a → a < y.ct+3*(y.L+1) → σ5.mem a = σ4.mem a ∧ σ4.mem a = σ3.mem a :=
      fun a h h' => ⟨f5 a (by omega), d2 a (by omega) (by omega) (by omega) (by omega)⟩
    obtain ⟨g0, g0'⟩ := G (y.ct+3*j) (by omega) (by omega)
    obtain ⟨g1, g1'⟩ := G (y.ct+3*j+1) (by omega) (by omega)
    obtain ⟨g2, g2'⟩ := G (y.ct+3*j+2) (by omega) (by omega)
    exact ⟨by rw [g0, g0']; exact u1, by rw [g1, g1']; exact u2, by rw [g2, g2']; exact u3,
      fun i hi => e9 (d6 (u4 i hi))⟩
  · obtain ⟨u1, u2, u3⟩ := d3 k hk e he
    have hs : h2q3cjsSlot Sq k < y.N := by
      rw [h2q3cjsSlot_eq, ← hlen]; exact h2q3cjsSl_lt (g := (·.2.1)) (Sq := Sq) hJ he
    refine ⟨?_, ?_, ?_⟩
    · rw [f5 (y.qb+h2q3cjsSlot Sq k) (by omega)]; exact u1
    · rw [f5 (y.rb2+2*h2q3cjsSlot Sq k) (by omega)]; exact u2
    · rw [f5 (y.rb2+2*h2q3cjsSlot Sq k+1) (by omega)]; exact u3
  · have hlt : h2q3cjsPre (h2q3cjsCntZ Sq) z + t < y.N := by
      have h1 := h2q3cjs_pre_succ (h2q3cjsCntZ Sq) z
      have h2 := h2q3cjs_pre_le (h2q3cjsCntZ Sq) (show z+1 ≤ y.q by omega)
      omega
    have hh := c4 z hz t ht
    rw [f5 (y.zt+h2q3cjsPre (h2q3cjsCntZ Sq) z+t) (by omega),
      d2 (y.zt+h2q3cjsPre (h2q3cjsCntZ Sq) z+t) (by omega) (by omega) (by omega) (by omega)]
    exact hh

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrJobsScatterStageD` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JB: the run of the whole body
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp H2q3s5

noncomputable section

theorem h2q3cjs_sum_range (ng : ℕ) (g : Fin ng → ℕ) :
    ((List.range ng).map fun s => if h : s < ng then g ⟨s, h⟩ else 0).sum = ∑ s, g s := by
  have h1 : ((List.range ng).map fun s => if h : s < ng then g ⟨s, h⟩ else 0).sum
      = ∑ s ∈ Finset.range ng, (if h : s < ng then g ⟨s, h⟩ else 0) := rfl
  rw [h1, Finset.sum_range]
  simp

/-- The run of the body: everything the stage's `spec` needs, but the clock and the `Installed`. -/
theorem h2q3cjs_run (M : H2MMenu) (ps : PlanStage) {lim : Limits} {P : Program} {d : ℕ}
    {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
    {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} {r fr : ℕ} (I : H2Q3CIn x hp) (rr frr jp gt : ℕ)
    (hJA : H2cjsJAAt M ps lim x hp hn source plan b hb mem live r fr I rr frr jp gt)
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (htop : fr+(5*((h2q3cjJobs I M).length+1)+2*h2QReqs x hp+(if I.ng = 0 then 0 else I.D.cols)+
      8*(h2q3cjF I).length+4) ≤ lim.space) :
    ∃ (out : State) (t : ℕ) (live' : Set ℤ),
      t ≤ 2000*(I.ng+(h2q3cjJobs I M).length+h2QReqs x hp+(h2q3cjF I).length+
        h2q3cjsBlkCost I M+1) ∧
      OracleNativeInitializedExec lim P d h2q3cjsBody ⟨frame [(b : ℤ),(r : ℤ),(fr : ℤ)], mem⟩
        out t live live' ∧
      out.loc 0 = ((h2q3cjsLayOf I M fr).rcd : ℤ) ∧
      out.mem (h2q3cjsLayOf I M fr).rcd = ((h2q3cjsLayOf I M fr).top : ℤ) ∧
      ((h2q3cjsLayOf I M fr).rcd : ℤ) ∈ live' ∧ (∀ z < fr, out.mem z = mem z) ∧
      H2Q3CJB M ps lim x hp hn source plan b hb out.mem live' (h2q3cjsLayOf I M fr).rcd
        (h2q3cjsLayOf I M fr).top := by
  have hF := h2q3cjsFacts_proof M ps lim x hp hn source plan b hb mem live r fr I rr frr jp gt hJA
  obtain ⟨ro, rowT, rd, ra, ctx, dsc, jobTab, hPF, hS, hSt, hRng1, hRng2, hRW⟩ := hF
  obtain ⟨hlen, hrng⟩ := h2q3cjsRange_proof x hp I M hRng1 hRng2
  set y := h2q3cjsLayOf I M fr with hy
  have hytop : y.top = fr+(5*((h2q3cjJobs I M).length+1)+2*h2QReqs x hp+
      (if I.ng = 0 then 0 else I.D.cols)+8*(h2q3cjF I).length+4) := by
    simp only [hy, h2q3cjsLayOf, H2cjsLay.top, H2cjsLay.rcd, H2cjsLay.zt, H2cjsLay.rb2,
      H2cjsLay.qb, H2cjsLay.ct, H2cjsLay.S, H2cjsLay.colB, H2cjsLay.rowB, H2cjsLay.cj,
      H2cjsLay.cz]
    omega
  have htop' : y.top ≤ lim.space := by omega
  have hyfr : y.fr = fr := rfl
  have hfrsp : fr ≤ lim.space := by omega
  obtain ⟨hSegR, hSpanR, hfrr, hr5, hAt, hjp, hjpS, hgt, hgtS, hjobs⟩ := hJA
  have hlen' : (h2q3cjsSq I M).length = y.N := hlen
  have hrng' : ∀ e ∈ h2q3cjsSq I M, e.1 < y.q ∧ e.2.1 ≤ y.L := hrng
  set σ0 : State := ⟨frame [(b : ℤ),(r : ℤ),(fr : ℤ)], mem⟩ with hσ0
  have hσ1 : σ0.loc 1 = (r : ℤ) := by simp [hσ0, frame, Function.update_apply]
  have hσ2 : σ0.loc 2 = (fr : ℤ) := by simp [hσ0, frame, Function.update_apply]
  have hS' : ∀ a ∈ ({r+1, r+2, r+3, r+4, rr+1, rr+2, ro+1, ro+2, rd+1, rd+2, ra+1, ra+4, ctx+9,
      ctx+10, dsc+6} : Finset ℕ), a < lim.space := fun a ha => by
    have := hS a ha; omega
  have hStr := hSt.rowT_lt
  let f : ℕ → ℕ := fun s => if h : s < I.ng then (I.il ⟨s, h⟩).length else 0
  have hf : ∀ s < I.ng, σ0.mem (rowT+4*s+3) = (f s : ℤ) ∧ ((rowT+4*s+3 : ℕ) : ℤ) ∈ live ∧
      rowT+4*s+3 < lim.space := fun s hs => by
    obtain ⟨wp, ip, -, -, -, h3, -⟩ := hSt.rowT_val ⟨s, hs⟩
    refine ⟨?_, ?_, by omega⟩
    · simp only [f, dif_pos hs]; exact h3
    · have := hSt.rowT_live (4*s+3) (by omega); rwa [← Nat.add_assoc] at this
  have hsum : ((List.range I.ng).map f).sum = y.N := by
    have := h2q3cjs_sum_range I.ng (fun s => (I.il s).length)
    rw [show y.N = (h2q3cjF I).length from hSt.hN, h2q3ctk_F_length]; exact this
  have hyL : y.L = (h2q3cjJobs I M).length := rfl
  have hyq : y.q = h2QReqs x hp := rfl
  have hyN : y.N = (h2q3cjF I).length := rfl
  have hrunA : IEnds lim P d h2q3cjsBody σ0 live
      ((300+(60*I.ng+30)+300+(13*(2*y.L+2+y.q)+60)) +
        ((810*(I.ng+y.N+h2q3cjsBlkCost I M)+400) + (200*(y.L+1)+50) + (200*(y.q+y.N)+50) +
        (400*y.N+50) + 300))
      (fun σ' r' => ∃ σ4 r4, (∀ z < fr, σ4.mem z = mem z) ∧ live ⊆ r4 ∧
        H2cjsQB y (h2q3cjsSq I M) σ4 σ' r4 r' r) := by
    unfold h2q3cjsBody
    refine h2q3cjs_partA y σ0 live r rr jp gt ro rowT I.ng rd ra I.D.cols ctx dsc jobTab f hsw
      htop' hσ1 hσ2 hS' hPF rfl hf hsum (by omega) ?_
    intro σ4 r4 hQA
    obtain ⟨hR4, l1, l5, l6, l8, l9, l10, hm, hcn, hcz, hcj, hlr⟩ := hQA
    have hm' : ∀ z < y.fr, σ4.mem z = σ0.mem z := fun z hz => by
      rw [hm z, if_neg (by simp only [H2cjsLay.cn]; omega)]
    have hSt4 : H2cjsStat I M σ4.mem r4 y rowT jobTab jp gt := h2q3cjsStat_frame hSt hm' hlr
    refine (h2q3cjs_partB I M y σ4 r4 rowT jobTab jp gt r hsw hR4 htop' l1 l5 l6 l8 l9 l10 hSt4
      hcn hcz hcj hlen' hrng').mono (by omega) ?_
    intro σ' r' hQB
    exact ⟨σ4, r4, hm', hlr, hQB⟩
  obtain ⟨out, t, live', hex, ht, σ4, r4, hm4, hlr, QB⟩ := hrunA
  obtain ⟨q0, qf, qC, qS, qqb, qrb, qzt, qztl, qr0, qr1, qr2, qr3, qrl, qsub⟩ := QB
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12⟩ := h2q3cjs_lay_ord y
  have hsub : live ⊆ live' := hlr.trans qsub
  have hfr : ∀ z < fr, out.mem z = mem z := fun z hz => by rw [qf z hz, hm4 z hz]
  have htb : t ≤ 2000*(I.ng+(h2q3cjJobs I M).length+h2QReqs x hp+(h2q3cjF I).length+
      h2q3cjsBlkCost I M+1) := by
    refine ht.trans ?_
    rw [hyL, hyq, hyN]
    generalize (h2q3cjJobs I M).length = L'
    generalize h2QReqs x hp = q'
    generalize (h2q3cjF I).length = N'
    generalize h2q3cjsBlkCost I M = B'
    generalize I.ng = n'
    omega
  refine ⟨out, t, live', htb, hex, q0, qr0, ?_, hfr, ?_⟩
  · have := qrl 0 (by norm_num); simpa using this
  · refine ⟨I, r, fr, rr, frr, jp, gt, y.ct, y.zt, ?_⟩
    have hLr : (h2q3cjJobs I M).length = y.L := rfl
    have hsp : oracleLightDenseSpan live' (y.rcd : ℤ) 4 := by
      intro i h0 hi
      obtain ⟨t', rfl⟩ : ∃ t' : ℕ, i = t' := ⟨i.toNat, by omega⟩
      have : t' < 4 := by exact_mod_cast hi
      have := qrl t' this
      simpa using this
    refine ⟨?_, hsp, by omega, by omega, ?_, h2q3_dense_mono hsub hSpanR, hfrr, hr5, ?_, hjp,
      h2q3_dense_mono hsub hjpS, ?_, hgt, h2q3_dense_mono hsub hgtS, ?_, ?_⟩
    · intro i hi
      simp only [List.length_cons, List.length_nil] at hi
      interval_cases i
      · simpa using qr0
      · simpa using qr1
      · simpa using qr2
      · simpa using qr3
    · refine hSegR.congr fun i hi => ?_
      simp at hi
      exact (hfr (r+i) (by omega))
    · refine h2q3cjsAtFrame_proof M ps lim x hp hn source plan b hb mem out.mem live live' I rr frr
        hAt (fun z hz => hfr z (by omega)) hsub
    · intro j hj
      refine (hjobs j hj).1.congr fun i hi => ?_
      simp at hi
      exact (hfr (jp+3*j+i) (by omega))
    · intro j hj
      refine (hjobs j hj).2.congr fun i hi => ?_
      simp at hi
      exact (hfr (gt+4*j+i) (by omega))
    · exact h2q3cjsBridge_proof x hp I M y out.mem live' hLr.symm hyN hyq hRng1 hRng2 qC qS qqb qrb
        qzt qztl

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrJobsScatterDone` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JB: the stage and the filling of `frontierH2Q3CJ_scatter_of`
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

def h2q3cjsKK (M : H2MMenu) (ps : PlanStage) : ℕ := Classical.choose (h2q3cjsBounds_proof M ps)
def h2q3cjsNN (M : H2MMenu) (ps : PlanStage) : ℕ :=
  Classical.choose (Classical.choose_spec (h2q3cjsBounds_proof M ps))
def h2q3cjsGG (M : H2MMenu) (ps : PlanStage) : List ℕ → ℕ :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (h2q3cjsBounds_proof M ps)))

def h2q3cjsStage (M : H2MMenu) (ps : PlanStage) : H2QStage (H2Q3CJA M ps) (H2Q3CJB M ps) where
  lib := h2q3cjsLib
  entry := 0
  K := h2q3cjsKK M ps
  N := h2q3cjsNN M ps
  g := h2q3cjsGG M ps
  need := h2q3cjsNeed
  need_poly := h2q3cjsNeedPoly_proof
  spec base P hInst lim d x _ hp hn source plan b hb mem live r fr hPre hNeed := by
    have hB := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (h2q3cjsBounds_proof M ps)))
    obtain ⟨I, rr, frr, jp, gt, hJA⟩ := hPre
    have hAt := hJA.2.2.2.2.1
    obtain ⟨hcell, hclock⟩ := hB lim x hp hn source plan b hb mem live I rr frr hAt
    have hb0 : P[base+0]? = some h2q3cjsBody := by
      rw [hInst 0 (by simp [h2q3cjsLib])]; simp [h2q3cjsLib]
    have hJA' : H2cjsJAAt M ps lim x hp hn source plan b hb mem live r fr I rr frr jp gt := hJA
    have hc := hNeed.cells
    obtain ⟨out, t, live', ht, hex, q0, q1, q2, q3, q4⟩ := h2q3cjs_run M ps (P := P) (d := d) I rr frr
      jp gt hJA' hNeed.space (by omega)
    obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12⟩ :=
      h2q3cjs_lay_ord (h2q3cjsLayOf I M fr)
    have hyt : (h2q3cjsLayOf I M fr).top = fr+(5*((h2q3cjJobs I M).length+1)+2*h2QReqs x hp+
        (if I.ng = 0 then 0 else I.D.cols)+8*(h2q3cjF I).length+4) := by
      simp only [h2q3cjsLayOf, H2cjsLay.top, H2cjsLay.rcd, H2cjsLay.zt, H2cjsLay.rb2,
        H2cjsLay.qb, H2cjsLay.ct, H2cjsLay.S, H2cjsLay.colB, H2cjsLay.rowB, H2cjsLay.cj,
        H2cjsLay.cz]
      omega
    refine ⟨_, hb0, out, t, live', (h2q3cjsLayOf I M fr).rcd, (h2q3cjsLayOf I M fr).top,
      ht.trans hclock, hex, q0, ?_, ?_, ?_, q1, q2, q3, q4⟩
    · have : fr ≤ (h2q3cjsLayOf I M fr).cn := le_rfl
      omega
    · omega
    · omega

/-- (JB, native M) -/
theorem frontierH2Q3CJ_scatter_of_done : type_of% @frontierH2Q3CJ_scatter_of :=
  fun M ps _ => ⟨h2q3cjsStage M ps⟩

end
end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierH2Q3CJ_scatter_of_done

end

/-! ### merged from `FrontierH2_Q3_CsrJobsLayNeed` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JC (`layout`): the need of the stage

The constants `K, N, g, s, k` are chosen from `H2cjlBounds` for the clock multiplier `C`.
The need is `word = 4·P+1024`, `cells = P`, `depth = 4`, where `P = polyBound s k pars` bounds the
cells `5·#menu+22·#jobs+width+12` and `WQ` (which already has the factor 4).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable (M : H2MMenu) (W : ℕ) (ps : PlanStage) (C : ℕ)

/-- The clock constants of `H2cjlBounds` for the multiplier `C`. -/
def h2q3cjlcKK : ℕ := Classical.choose (h2q3cjlb_bounds_proof M W ps C)
def h2q3cjlcNN : ℕ := Classical.choose (Classical.choose_spec (h2q3cjlb_bounds_proof M W ps C))
def h2q3cjlcGG : List ℕ → ℕ :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (h2q3cjlb_bounds_proof M W ps C)))
def h2q3cjlcS : ℕ :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (h2q3cjlb_bounds_proof M W ps C))))
def h2q3cjlcK : ℕ :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (h2q3cjlb_bounds_proof M W ps C)))))

/-- The facts of `H2cjlBounds`, with the chosen constants. -/
theorem h2q3cjlc_spec :
    ∀ (lim : Limits) (x : OracleInst) [NeZero x.p]
    (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
    (I : H2Q3CIn x hp) (rr frr : ℕ),
    I.At M ps lim hn source plan b hb mem live rr frr →
    5*M.tiles.length+22*(h2q3cjJobs I M).length+h2q3cjWidth (h2q3cjShapes I M)+12 ≤
      polyBound (h2q3cjlcS M W ps C) (h2q3cjlcK M W ps C) (foldedScratchOracleTask.pars x) ∧
    h2q3cjlWQ M W I ≤ polyBound (h2q3cjlcS M W ps C) (h2q3cjlcK M W ps C) (foldedScratchOracleTask.pars x) ∧
    C*h2q3cjlTm M I ≤ h2Clock (h2q3cjlcKK M W ps C) (h2q3cjlcNN M W ps C) (h2q3cjlcGG M W ps C)
      (foldedScratchOracleTask.pars x) :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (h2q3cjlb_bounds_proof M W ps C)))))

/-- The need of the layout stage. -/
def h2q3cjlNeed (pars : List ℕ) : Need :=
  { word := 4*polyBound (h2q3cjlcS M W ps C) (h2q3cjlcK M W ps C) pars+1024,
    cells := polyBound (h2q3cjlcS M W ps C) (h2q3cjlcK M W ps C) pars,
    depth := 4 }

theorem h2q3cjlNeed_poly : PolyNeedN (h2q3cjlNeed M W ps C) := by
  refine ⟨h2q3cjlcS M W ps C+12, h2q3cjlcK M W ps C, fun pars => ?_⟩
  have e : polyBound (h2q3cjlcS M W ps C+12) (h2q3cjlcK M W ps C) pars =
      4096*polyBound (h2q3cjlcS M W ps C) (h2q3cjlcK M W ps C) pars := by
    unfold polyBound; rw [pow_add]; ring
  have hp := h2Q_polyBound_pos (h2q3cjlcS M W ps C) (h2q3cjlcK M W ps C) pars
  refine ⟨?_, ?_, ?_⟩ <;> simp only [h2q3cjlNeed] <;> omega

end

/-- What `Need.Ok` gives (natural-number form). -/
theorem h2q3cjlNeed_ok {M : H2MMenu} {W : ℕ} {ps : PlanStage} {C : ℕ} {pars : List ℕ}
    {lim : Limits} {fr d : ℕ} (h : (h2q3cjlNeed M W ps C pars).Ok lim fr d) :
    ((4*polyBound (h2q3cjlcS M W ps C) (h2q3cjlcK M W ps C) pars+1024 : ℕ) : ℤ) ≤ lim.word ∧
    fr+polyBound (h2q3cjlcS M W ps C) (h2q3cjlcK M W ps C) pars ≤ lim.space ∧
    (lim.space : ℤ) ≤ lim.word ∧ d+4 ≤ lim.depth :=
  ⟨h.word, h.cells, h.space, h.depth⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrJobsLayPost6` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JC (`layout`): the run of the stage
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 8000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The clock multiplier of the stage. -/
def h2q3cjlzC (M : H2MMenu) : ℕ := 5700+1100*(Nat.log 2 (h2q3cjlMenuSum M)+1)

/-- The library of the stage: the body, the arena procedure, the output index. -/
def h2q3cjlzLib (W : ℕ) (M : H2MMenu) (base : ℕ) : Program :=
  [h2q3cjlBody W M (base+1) (base+1+(h2q3cjaArena.lib (base+1)).length)] ++ h2q3cjaArena.lib (base+1) ++
    h2q3cjoOidx.lib (base+1+(h2q3cjaArena.lib (base+1)).length)

theorem h2q3cjlz_w_eq (W : ℕ) (x : OracleInst) [NeZero x.p] : h2q3cjW W x = W*(Nat.log 2 x.n+2) := by
  unfold h2q3cjW h2WMax
  rfl

theorem h2q3cjlz_tile_le {M : H2MMenu} {t : SelectorArenaMenuAction} (ht : t ∈ M.tiles) :
    t.rows+t.inner+t.cols+t.rank+t.formula.scale.toNat ≤ h2q3cjlMenuSum M := by
  unfold h2q3cjlMenuSum
  exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.2 ⟨t, ht, rfl⟩)

theorem h2q3cjlz_installed {P : Program} {base : ℕ} {W : ℕ} {M : H2MMenu}
    (h : Installed P base (h2q3cjlzLib W M base)) :
    P[base+0]? = some (h2q3cjlBody W M (base+1) (base+1+(h2q3cjaArena.lib (base+1)).length)) ∧
    Installed P (base+1) (h2q3cjaArena.lib (base+1)) ∧
    Installed P (base+1+(h2q3cjaArena.lib (base+1)).length)
      (h2q3cjoOidx.lib (base+1+(h2q3cjaArena.lib (base+1)).length)) := by
  refine ⟨?_,?_,?_⟩
  · have := h 0 (by simp [h2q3cjlzLib])
    rw [this]; simp [h2q3cjlzLib]
  · intro i hi
    have := h (1+i) (by simp [h2q3cjlzLib]; omega)
    rw [← Nat.add_assoc] at this
    rw [this,h2q3cjlzLib,List.append_assoc,List.getElem?_append_right (by simp)]
    simp only [List.length_singleton,Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left hi]
  · intro i hi
    have := h (1+(h2q3cjaArena.lib (base+1)).length+i) (by simp [h2q3cjlzLib]; omega)
    rw [show base+(1+(h2q3cjaArena.lib (base+1)).length+i) = base+1+(h2q3cjaArena.lib (base+1)).length+i by omega] at this
    rw [this,h2q3cjlzLib,List.getElem?_append_right (by simp; omega)]
    simp only [List.length_append,List.length_singleton]
    congr 1
    omega

theorem h2q3cjlz_spec (W : ℕ) (M : H2MMenu) (ps : PlanStage) (base : ℕ) (P : Program)
    (hInst : Installed P base (h2q3cjlzLib W M base))
    (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ)
    (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
    (r fr : ℕ) (hPre : H2Q3CJB M ps lim x hp hn source plan b hb mem live r fr)
    (hNeed : (h2q3cjlNeed M W ps (h2q3cjlzC M) (foldedScratchOracleTask.pars x)).Ok lim fr d) :
    ∃ body, P[base+0]? = some body ∧
      ∃ (out : State) (t : ℕ) (live' : Set ℤ) (r' fr' : ℕ),
        t ≤ h2Clock (h2q3cjlcKK M W ps (h2q3cjlzC M)) (h2q3cjlcNN M W ps (h2q3cjlzC M))
          (h2q3cjlcGG M W ps (h2q3cjlzC M)) (foldedScratchOracleTask.pars x) ∧
        OracleNativeInitializedExec lim P d body ⟨frame [(b : ℤ),(r : ℤ),(fr : ℤ)],mem⟩ out t live live' ∧
        out.loc 0 = (r' : ℤ) ∧ fr ≤ r' ∧ r' < fr' ∧
        fr' ≤ fr+(h2q3cjlNeed M W ps (h2q3cjlzC M) (foldedScratchOracleTask.pars x)).cells ∧
        out.mem r' = (fr' : ℤ) ∧ ((r' : ℕ) : ℤ) ∈ live' ∧ (∀ z < fr, out.mem z = mem z) ∧
        H2Q3CJC W M ps lim x hp hn source plan b hb out.mem live' r' fr' := by
  obtain ⟨hb0, hInstA, hInstO⟩ := h2q3cjlz_installed hInst
  obtain ⟨I, ra, fra, rr, frr, jp, gt, ct, zt, hSegR, hSpanR, hfra, hr4, hSegA, hSpanA, hfrr, hra5, hAt, hjp,
    hjpS, hjpSeg, hgt, hgtS, hgtSeg, hBAt⟩ := hPre
  obtain ⟨hwordN, hcellsN, hsw, hdepN⟩ := h2q3cjlNeed_ok hNeed
  obtain ⟨hc1, hWQ, hclock⟩ := h2q3cjlc_spec M W ps (h2q3cjlzC M) lim x hp hn source plan b hb mem live I rr frr hAt
  have hM := h2q3cjlb_menupos_proof M
  have hne : base+1 ≠ base+1+(h2q3cjaArena.lib (base+1)).length := by
    have : 0 < (h2q3cjaArena.lib (base+1)).length := by simp [h2q3cjaArena]
    omega
  have hL : (h2q3cjShapes I M).length = (h2q3cjJobs I M).length := by simp [h2q3cjShapes]
  generalize hPn : polyBound (h2q3cjlcS M W ps (h2q3cjlzC M)) (h2q3cjlcK M W ps (h2q3cjlzC M))
    (foldedScratchOracleTask.pars x) = Pn at hcellsN hwordN hc1 hWQ
  have hfrs : fr ≤ lim.space := by omega
  have hAr : ∀ (μ : ℕ → ℤ) (r' : Set ℤ) (rows inner cols rank dep sel : ℕ), 1 ≤ rows → 1 ≤ inner → 1 ≤ cols → 1 ≤ rank →
      (d+1)+1 ≤ lim.depth → (100:ℤ) ≤ lim.word →
      ((4*((⟨0,rows,inner,cols,rank,dep⟩ : SelectorTileArena).endAddress+
        rows+inner+cols+rank+dep+100) : ℕ) : ℤ) ≤ lim.word →
      IMeets lim P (base+1) (d+1) [(rows : ℤ),(inner : ℤ),(cols : ℤ),(rank : ℤ),(dep : ℤ),(sel : ℤ)] μ r' (1200*(dep+1))
        fun ret μ' live' =>
          ret = (if sel = 0 then (⟨0,rows,inner,cols,rank,dep⟩ : SelectorTileArena).endAddress+1
            else (⟨0,rows,inner,cols,rank,dep⟩ : SelectorTileArena).outputWork+
              selectorTraceOffset (rows*cols) rank dep : ℕ) ∧ μ' = μ ∧ live' = r' :=
    fun μ r' rows inner cols rank dep sel h1 h2 h3 h4 hd hw hbig =>
      h2q3cjaArena.spec (base+1) P hInstA lim (d+1) μ r' rows inner cols rank dep sel h1 h2 h3 h4 hd hw hbig
  have hOi : ∀ (μ : ℕ → ℤ) (r' : Set ℤ) (R Cc dep a b : ℕ), 1 ≤ R → 1 ≤ Cc → a < R^dep → b < Cc^dep →
      (d+1)+2 ≤ lim.depth → (100:ℤ) ≤ lim.word →
      ((4*(a+b+R+Cc+(R*Cc)^dep+dep+100) : ℕ) : ℤ) ≤ lim.word →
      IMeets lim P (base+1+(h2q3cjaArena.lib (base+1)).length) (d+1) [(R : ℤ),(Cc : ℤ),(dep : ℤ),(a : ℤ),(b : ℤ)] μ r'
        (500*(dep+1)*(Nat.log 2 (a+1)+Nat.log 2 (b+1)+2))
        fun ret μ' live' => ret = (h2q3cjOIdx R Cc dep a b : ℕ) ∧ μ' = μ ∧ live' = r' :=
    fun μ r' R Cc dep a b h1 h2 h3 h4 hd hw hbig =>
      h2q3cjoOidx.spec (base+1+(h2q3cjaArena.lib (base+1)).length) P hInstO lim (d+1) μ r' R Cc dep a b h1 h2 h3 h4 hd hw hbig
  have N := h2q3cjlz_num I W (pA := base+1) (pO := base+1+(h2q3cjaArena.lib (base+1)).length) (d := d) (P := P)
    (fr := fr) (lt := fr+5*M.tiles.length) (spc := fr+5*M.tiles.length+2*(h2q3cjJobs I M).length)
    (al0 := fr+5*M.tiles.length+2*(h2q3cjJobs I M).length+20*(h2q3cjJobs I M).length)
    (w := h2q3cjW W x) (stage := h2q3cjStage (h2q3cjShapes I M)) (bank := h2q3cjBank (h2q3cjShapes I M))
    (width := h2q3cjWidth (h2q3cjShapes I M)) (base := h2q3cjBase (h2q3cjShapes I M)) (Pn := Pn)
    hM hne hc1 hWQ hcellsN hsw hwordN hdepN hBAt hr4 hL rfl rfl rfl rfl rfl rfl rfl rfl hAr hOi
  have PM := h2q3cjlz_pre I hfrs hBAt hr4 (by omega) hgtS hgtSeg
  have hWe := h2q3cjlz_WQ_eq M W I
  have hHiG := h2q3cjlz_Hi_ge M (h2q3cjW W x) (h2q3cjShapes I M)
  have hch := h2q3cjlb_chain_proof M ps lim x hp hn source plan b hb mem live I rr frr hAt
  obtain ⟨da, ctx, E1⟩ := h2q3cjlz_pro1 I (B := fr+Pn) N.hB hfrs (by omega) (by omega) hSegR hSpanR hfra hr4 hSegA
    hSpanA hfrr hra5 hAt (hch)
  have hw := h2q3cjlz_w_eq W x
  have hW1 : W ≤ W*(Nat.log 2 x.n+2) := Nat.le_mul_of_pos_right _ (by omega)
  have hlog := Nat.log_le_self 2 x.n
  have hctf := hBAt.1
  have hMS5 := h2q3cjlz_menu_five hM
  have hlits : ∀ t ∈ M.tiles, t.rows ≤ fr+Pn ∧ t.inner ≤ fr+Pn ∧ t.cols ≤ fr+Pn ∧ t.rank ≤ fr+Pn ∧
      t.formula.scale.toNat ≤ fr+Pn := by
    intro t ht
    have := h2q3cjlz_tile_le ht
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
  have key := h2q3cjlBody_iends (lim := lim) (P := P) (d := d) (B := fr+Pn) (pA := base+1)
    (pO := base+1+(h2q3cjaArena.lib (base+1)).length) (O := h2q3cjlO (base+1) (base+1+(h2q3cjaArena.lib (base+1)).length))
    (Tc := h2q3cjlTc 1200 500 (base+1) (base+1+(h2q3cjaArena.lib (base+1)).length))
    (J := h2q3cjlJOf M (h2q3cjShapes I M) mem ct) (W := W) (b := b) (r := r) (fr := fr) (ra := ra) (ct := ct)
    (zt := zt) (rr := rr) (L := (h2q3cjJobs I M).length) (jp := jp) (gt := gt) (ro := I.ro) (rd := I.rd) (da := da)
    (ctx := ctx) (n := x.n) (wd := h2q3cjWidth (h2q3cjShapes I M)) (lt := fr+5*M.tiles.length)
    (spc := fr+5*M.tiles.length+2*(h2q3cjJobs I M).length)
    (al0 := fr+5*M.tiles.length+2*(h2q3cjJobs I M).length+20*(h2q3cjJobs I M).length)
    (w := h2q3cjW W x) (stage := h2q3cjStage (h2q3cjShapes I M)) (base := h2q3cjBase (h2q3cjShapes I M))
    (bank := h2q3cjBank (h2q3cjShapes I M)) (width := h2q3cjWidth (h2q3cjShapes I M)) (Mn := M)
    N PM E1 hn
    (by have : 2*x.n+2 ≤ 4*Pn+1024 := by omega
        exact le_trans (by exact_mod_cast this) hwordN)
    ⟨by omega, by omega, by omega⟩ (by omega) (by omega) hlits (by omega) N.hwidth (by omega) (by omega) (by omega)
    ⟨by omega, by omega⟩ hw rfl rfl (by omega) (by omega) rfl
  obtain ⟨σ', c, r', hex, hc, s0, sL, hProP, Inv, hσ, hr'⟩ := key
  have fin := h2q3cjlz_final I (pA := base+1) (pO := base+1+(h2q3cjaArena.lib (base+1)).length) (hne := hne)
    (s0 := s0) (sL := sL) (n := x.n) (wd := h2q3cjWidth (h2q3cjShapes I M)) (r := r) (fr := fr) (ra := ra)
    (fra := fra) (gt := gt) (ct := ct) (zt := zt) (jp := jp) (rr := rr) (frr := frr)
    (lt := fr+5*M.tiles.length) (spc := fr+5*M.tiles.length+2*(h2q3cjJobs I M).length)
    (al0 := fr+5*M.tiles.length+2*(h2q3cjJobs I M).length+20*(h2q3cjJobs I M).length)
    (w := h2q3cjW W x) (stage := h2q3cjStage (h2q3cjShapes I M)) (bank := h2q3cjBank (h2q3cjShapes I M))
    (width := h2q3cjWidth (h2q3cjShapes I M)) (base := h2q3cjBase (h2q3cjShapes I M))
    hAt (by omega) (by have := hjp; omega) hjpS hjpSeg hBAt hr4 hL rfl rfl rfl rfl rfl rfl rfl rfl rfl hProP Inv hw.symm
  obtain ⟨hpost, e0, hMf⟩ := fin
  subst hσ hr'
  have hCnt : ∀ jj < (h2q3cjJobs I M).length, True := fun _ _ => trivial
  have hMS := h2q3cjlz_menu_five hM
  have hlt2 : h2q3cjlMenuSum M < 2^(Nat.log 2 (h2q3cjlMenuSum M)+1) :=
    Nat.lt_pow_succ_log_self (by norm_num) _
  have hTa : ∀ vals : List ℕ, h2q3cjlTc 1200 500 (base+1) (base+1+(h2q3cjaArena.lib (base+1)).length) (base+1) vals =
      1200*(vals.getD 4 0+1) := fun vals => by simp [h2q3cjlTc]
  have hTo : ∀ vals : List ℕ, h2q3cjlTc 1200 500 (base+1) (base+1+(h2q3cjaArena.lib (base+1)).length)
      (base+1+(h2q3cjaArena.lib (base+1)).length) vals =
      500*(vals.getD 2 0+1)*(Nat.log 2 (vals.getD 3 0+1)+Nat.log 2 (vals.getD 4 0+1)+2) := fun vals => by
    unfold h2q3cjlTc; rw [if_neg hne.symm]
  have hjf : ∀ jj < (h2q3cjJobs I M).length, _ := fun jj hj =>
    h2q3cjlz_jobfacts2 I M mem ct (base+1) (base+1+(h2q3cjaArena.lib (base+1)).length) hne hM hj
  have hcost := h2q3cjl_body_cost_le (J := h2q3cjlJOf M (h2q3cjShapes I M) mem ct)
    (O := h2q3cjlO (base+1) (base+1+(h2q3cjaArena.lib (base+1)).length))
    (Tc := h2q3cjlTc 1200 500 (base+1) (base+1+(h2q3cjaArena.lib (base+1)).length))
    (pA := base+1) (pO := base+1+(h2q3cjaArena.lib (base+1)).length)
    (Lm := Nat.log 2 (h2q3cjlMenuSum M)+1) (L := (h2q3cjJobs I M).length) (n := x.n) (len := M.tiles.length)
    hTa hTo
    (fun jj hj => by
      obtain ⟨he, ⟨p1, p2, p3, p4, p5⟩, hMS', hT, hds, hd1⟩ := hjf jj hj
      omega)
    (fun jj hj => by
      obtain ⟨he, ⟨p1, p2, p3, p4, p5⟩, hMS', hT, hds, hd1⟩ := hjf jj hj
      omega)
    (fun jj hj => by
      obtain ⟨he, ⟨p1, p2, p3, p4, p5⟩, hMS', hT, hds, hd1⟩ := hjf jj hj
      omega)
    (fun jj hj i hi => (h2q3cjlz_AB I M hBAt hM hj hi).1)
    (fun jj hj i hi => (h2q3cjlz_AB I M hBAt hM hj hi).2)
    (fun jj hj => (hjf jj hj).2.2.2.2.2)
  have hsumTm : ∑ jj ∈ Finset.range (h2q3cjJobs I M).length, ((h2q3cjlJOf M (h2q3cjShapes I M) mem ct).c jj+1)*
      ((h2q3cjlJOf M (h2q3cjShapes I M) mem ct).d jj+1)^2 =
      ((h2q3cjShapes I M).map fun J => (J.c+1)*(J.d+1)^2).sum := by
    have := h2q3cjl_take_sum (fun J => (J.c+1)*(J.d+1)^2) (h2q3cjShapes I M) (h2q3cjShapes I M).length le_rfl
    rw [List.take_length] at this
    rw [hL] at this
    exact this.symm
  have hTm : h2q3cjlTm M I = Nat.log 2 x.n+1+(h2q3cjJobs I M).length+M.tiles.length+
      ∑ jj ∈ Finset.range (h2q3cjJobs I M).length, ((h2q3cjlJOf M (h2q3cjShapes I M) mem ct).c jj+1)*
        ((h2q3cjlJOf M (h2q3cjShapes I M) mem ct).d jj+1)^2 := by
    rw [hsumTm]; rfl
  have hclk : c ≤ h2Clock (h2q3cjlcKK M W ps (h2q3cjlzC M)) (h2q3cjlcNN M W ps (h2q3cjlzC M))
      (h2q3cjlcGG M W ps (h2q3cjlzC M)) (foldedScratchOracleTask.pars x) := by
    refine hc.trans (hcost.trans ?_)
    refine le_trans (le_of_eq ?_) hclock
    rw [hTm]
    unfold h2q3cjlzC
    ring
  have hrecE : fr+5*M.tiles.length+2*(h2q3cjJobs I M).length+20*(h2q3cjJobs I M).length+h2q3cjWidth (h2q3cjShapes I M) =
      fr+5*M.tiles.length+22*(h2q3cjJobs I M).length+h2q3cjWidth (h2q3cjShapes I M) := by omega
  refine ⟨_, hb0, _, c, _, fr+5*M.tiles.length+2*(h2q3cjJobs I M).length+20*(h2q3cjJobs I M).length+h2q3cjWidth (h2q3cjShapes I M),
    fr+5*M.tiles.length+2*(h2q3cjJobs I M).length+20*(h2q3cjJobs I M).length+h2q3cjWidth (h2q3cjShapes I M)+12,
    hclk, hex, ?_, by omega, by omega, ?_, ?_, ?_, hMf, ⟨I, rr, frr, jp, _, zt, _, hpost⟩⟩
  · show (((slRun _ h2q3cjlEpi sL).ρ 0 : ℕ) : ℤ) = _
    rw [e0]
  · simp only [h2q3cjlNeed]
    rw [hPn]
    omega
  · have := hpost.1 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at this
    exact this
  · have := h2q3cjlz_dense_at hpost.2.1 (i := 0) (by norm_num)
    simpa using this




end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrJobsLayDone` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JC (`layout`): the stage and the filling of `frontierH2Q3CJ_layout`
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

def h2q3cjlzStage (W : ℕ) (M : H2MMenu) (ps : PlanStage) : H2QStage (H2Q3CJB M ps) (H2Q3CJC W M ps) where
  lib := h2q3cjlzLib W M
  entry := 0
  K := h2q3cjlcKK M W ps (h2q3cjlzC M)
  N := h2q3cjlcNN M W ps (h2q3cjlzC M)
  g := h2q3cjlcGG M W ps (h2q3cjlzC M)
  need := h2q3cjlNeed M W ps (h2q3cjlzC M)
  need_poly := h2q3cjlNeed_poly M W ps (h2q3cjlzC M)
  spec base P hInst lim d x _ hp hn source plan b hb mem live r fr hPre hNeed :=
    h2q3cjlz_spec W M ps base P hInst lim d x hp hn source plan b hb mem live r fr hPre hNeed

/-- (JC, native L) -/
theorem frontierH2Q3CJ_layout_done : type_of% @frontierH2Q3CJ_layout :=
  fun W M ps => ⟨h2q3cjlzStage W M ps⟩

end
end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierH2Q3CJ_layout_done

end

/-! ### merged from `FrontierH2_Q3_CsrJobsFinal` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, closed

`frontierH2Q3C_jobs_final`: the composition of `FrontierH2_Q3_CsrJobs` from the proved parts
(`..._done`) and the proved tiles (`h2q3cj_tiles_final`).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- (jobs, closed) `frontierH2Q3C_jobs` from the proved parts. -/
theorem frontierH2Q3C_jobs_final : type_of% @frontierH2Q3C_jobs := fun M ps => by
  obtain ⟨W,s,k,R,hR,gC,hT⟩ := h2q3cj_tiles_final M ps
  obtain ⟨Dv⟩ := frontierH2Q3CJ_divmod_done
  obtain ⟨A⟩ := frontierH2Q3CJ_plan_of_done M ps Dv
  obtain ⟨B⟩ := frontierH2Q3CJ_scatter_of_done M ps Dv
  obtain ⟨C⟩ := frontierH2Q3CJ_layout_done W M ps
  exact ⟨W,s,k,R,hR,gC,⟨(A.seq (B.seq C)).withWord (h2q3ctWordNeed W) ⟨5+4*W,2*W,h2q3ctWordNeed_poly W⟩
    fun lim x _ hp hn source plan b hb mem live r fr hw h =>
      hT lim x hp hn source plan b hb mem live r fr hw h⟩⟩

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2q3cj_tiles_final
#print axioms APSPResearch.Frontier.frontierH2Q3C_jobs_final

end

/-! ### merged from `FrontierH2_Q3_CsrEmitFrame` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`: the frame lemma of `H2Q3CJW.At`

Writes at or above `fr` and a growing live set preserve `H2Q3CJW.At ... mem live r fr`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem h2q3ceh_planAt_frame {M : H2MMenu} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {D : H2ADict x hp} {O : H2MOwner D} {ng : ℕ} {gs : Fin ng → Fin O.groups}
    {il : Fin ng → List (Fin (h2QReqs x hp) × ℕ)} {T : H2QTiles} {sOf : Fin T.total → Fin ng}
    {rb cb : ℕ → ℕ} {mem mem' : ℕ → ℤ} {live live' : Set ℤ} {jp fr : ℕ}
    (h : H2Q3CPlanAt M O gs il T sOf rb cb mem live jp fr) (hSame : ∀ z < fr, mem' z = mem z)
    (hLive : live ⊆ live') : H2Q3CPlanAt M O gs il T sOf rb cb mem' live' jp fr := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h1, h2q3_dense_mono hLive h2, fun j => (h3 j).congr fun i hi =>
    hSame _ (by have := j.isLt; simp at hi; omega), h4⟩

theorem h2q3ceh_listsAt_frame {T : H2QTiles} {zl qPtr oPtr : ℕ → ℕ} {mem mem' : ℕ → ℤ}
    {live live' : Set ℤ} {lt zt spc fr : ℕ} (h : H2Q3CListsAt T zl qPtr oPtr mem live lt zt spc fr)
    (hSame : ∀ z < fr, mem' z = mem z) (hLive : live ⊆ live') :
    H2Q3CListsAt T zl qPtr oPtr mem' live' lt zt spc fr := by
  obtain ⟨a1, a2, a3, a4, ⟨a5, a5'⟩, a6, a7, a8⟩ := h
  refine ⟨a1, h2q3_dense_mono hLive a2, fun j hj => ?_, a4, ⟨h2q3_dense_mono hLive a5, fun c hc => ?_⟩,
    a6, h2q3_dense_mono hLive a7, fun j hj => (a8 j hj).congr fun i hi => hSame _ (by
      have hl : (h2QSpecWords (T.jobs j) (T.base+11*j) (T.action j)).length = 20 := by
        simp [h2QSpecWords, SelectorTileScheduledJob.dispatchRowArgs]
      have := Nat.mul_le_mul_left 20 (Nat.succ_le_of_lt hj)
      omega)⟩
  · obtain ⟨b1, b2, b3, b4, b5, b6⟩ := a3 j hj
    refine ⟨b1.congr fun i hi => hSame _ (by simp at hi; omega), fun i hi => ?_, b3,
      h2q3_dense_mono hLive b4, b5, h2q3_dense_mono hLive b6⟩
    obtain ⟨c1, c2⟩ := b2 i hi
    exact ⟨by rw [hSame _ (by omega), c1], by rw [hSame _ (by omega), c2]⟩
  · rw [hSame _ (by omega)]; exact a5' c hc

theorem h2q3ceh_compact_frame {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {hc : D.AnchorsCapped} {O : H2MOwner D} {ng : ℕ} {gs : Fin ng → Fin O.groups}
    {slot : ∀ g, O.K g ≃ Fin (O.keys g)} {valPtr : Fin ng → ℕ}
    {rw : Fin ng → List (Fin (h2QReqs x hp))} {il : Fin ng → List (Fin (h2QReqs x hp) × ℕ)}
    {T : H2QTiles} {sOf : Fin T.total → Fin ng} {rb cb : ℕ → ℕ} {cell : ℕ → ℕ → ℕ}
    {zl : ℕ → ℕ} {bank : ℕ} {mem mem' : ℕ → ℤ} {fr : ℕ}
    (h : H2Q3CCompact D hc O gs slot valPtr rw il T sOf rb cb cell zl bank mem)
    (hv : ∀ s, valPtr s+O.keys (gs s)*D.cols ≤ fr) (hSame : ∀ z < fr, mem' z = mem z) :
    H2Q3CCompact D hc O gs slot valPtr rw il T sOf rb cb cell zl bank mem' := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun j => ?_, h2⟩
  obtain ⟨a1, a2, a3, a4, a5, a7⟩ := h1 j
  refine ⟨a1, a2, a3, a4, a5, fun c v => ?_⟩
  rw [a7 c v]
  split_ifs with hh
  · obtain ⟨hk, hcol⟩ := hh
    have h3 := hv (sOf j)
    have h4 : (finFunctionFinEquiv c).val*D.cols+D.cols ≤ O.keys (gs (sOf j))*D.cols := by
      have := Nat.mul_le_mul_right D.cols (Nat.succ_le_of_lt hk)
      rw [Nat.succ_mul] at this; exact this
    refine (hSame _ ?_).symm
    generalize (finFunctionFinEquiv c).val*D.cols = pc at h4 ⊢
    omega
  · rfl

/-- `H2Q3CJW.At` is preserved by writes at or above `fr` and growth of the live set. -/
theorem h2q3ce_at_frame {W : ℕ} {R gC : List ℕ → ℕ} {M : H2MMenu} {ps : PlanStage} {lim : Limits}
    {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
    {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem mem' : ℕ → ℤ} {live live' : Set ℤ} {r fr : ℕ} {J : H2Q3CJW x hp}
    (h : J.At W R gC M ps lim hn source plan b hb mem live r fr)
    (hSame : ∀ z < fr, mem' z = mem z) (hLive : live ⊆ live') :
    J.At W R gC M ps lim hn source plan b hb mem' live' r fr := by
  obtain ⟨a1, a2, a3, a4, hI, hPlan, hComp, hLists, rest⟩ := h
  have hI' := hI
  obtain ⟨-, -, hfro, hrr3, hOwned, -⟩ := hI'
  obtain ⟨-, -, -, hro6, -, -, -, hTabs⟩ := hOwned
  have hv : ∀ s, J.I.valPtr s+J.I.O.keys (J.I.gs s)*J.I.D.cols ≤ fr := fun s => by
    have h1 : J.I.valPtr s+J.I.O.keys (J.I.gs s)*J.I.D.cols ≤ J.I.ro :=
      ((hTabs.2.2.2.2.2.2.2.1) s).2.1
    omega
  refine ⟨a1.congr fun i hi => hSame _ (by simp at hi; omega), h2q3_dense_mono hLive a2, a3, a4,
    h2q3cjp_at_frame J.I hI (fun z hz => hSame z (by omega)) hLive,
    h2q3ceh_planAt_frame hPlan (fun z hz => hSame z (by omega)) hLive,
    h2q3ceh_compact_frame hComp hv hSame,
    h2q3ceh_listsAt_frame hLists (fun z hz => hSame z (by omega)) hLive, rest⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrEmitBpanLoop` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`, EB (`B` panels): the job loop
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

/-- The raw facts about job `j` that the program reads. -/
def H2cebJ (lim : Limits) (mem : ℕ → ℤ) (L : Set ℤ) (fr jp spc grp Dc N : ℕ)
    (j s cb dep inn col keys vp : ℕ) : Prop :=
  mem (jp+3*j) = s ∧ mem (jp+3*j+2) = cb ∧ mem (spc+20*j+13) = dep ∧ mem (spc+20*j+15) = inn ∧
  mem (spc+20*j+16) = col ∧ mem (grp+4*s+2) = keys ∧ mem (grp+4*s+3) = vp ∧
  ((jp+3*j : ℕ) : ℤ) ∈ L ∧ ((jp+3*j+2 : ℕ) : ℤ) ∈ L ∧ ((spc+20*j+13 : ℕ) : ℤ) ∈ L ∧
  ((spc+20*j+15 : ℕ) : ℤ) ∈ L ∧ ((spc+20*j+16 : ℕ) : ℤ) ∈ L ∧ ((grp+4*s+2 : ℕ) : ℤ) ∈ L ∧
  ((grp+4*s+3 : ℕ) : ℤ) ∈ L ∧ jp+3*j+2 < fr ∧ spc+20*j+16 < fr ∧ grp+4*s+3 < fr ∧
  inn^dep ≤ N ∧ col^dep ≤ N ∧ (dep : ℤ) ≤ lim.word ∧ 1 ≤ col^dep ∧
  ((Dc*col^dep+col^dep : ℕ) : ℤ) ≤ lim.word ∧
  (∀ c < keys, ∀ x < Dc, vp+c*Dc+x < fr ∧ ((vp+c*Dc+x : ℕ) : ℤ) ∈ L)

/-- The sizes. -/
def h2cebSz (inn col dep : ℕ → ℕ) (j : ℕ) : ℕ := inn j^dep j*col j^dep j

def h2cebS (inn col dep : ℕ → ℕ) (j : ℕ) : ℕ := ∑ i ∈ Finset.range j, h2cebSz inn col dep i

theorem h2cebS_succ (inn col dep : ℕ → ℕ) (j : ℕ) :
    h2cebS inn col dep (j+1) = h2cebS inn col dep j+h2cebSz inn col dep j := by
  simp [h2cebS, Finset.sum_range_succ]

theorem h2cebS_mono (inn col dep : ℕ → ℕ) {a b : ℕ} (h : a ≤ b) :
    h2cebS inn col dep a ≤ h2cebS inn col dep b := by
  unfold h2cebS
  exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 h)

theorem h2ceb_cv_lt {c v Ii C : ℕ} (hc : c < Ii) (hv : v < C) : c*C+v < Ii*C := by
  have := Nat.mul_le_mul_right C (Nat.succ_le_of_lt hc)
  rw [Nat.succ_mul] at this
  omega

/-- The job loop. -/
theorem h2q3ceb_loop_iends {σ : State} {L : Set ℤ} {fr tot jp spc grp Dc N : ℕ}
    {s cb dep inn col keys vp : ℕ → ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hsp : 130 ≤ lim.space)
    (h2 : σ.loc 2 = fr) (h5 : σ.loc 5 = tot) (h6 : σ.loc 6 = jp) (h7 : σ.loc 7 = spc)
    (h8 : σ.loc 8 = grp) (h9 : σ.loc 9 = Dc) (h10 : σ.loc 10 = ((fr+tot : ℕ) : ℤ))
    (hN : 1 ≤ N) (hNw : (N : ℤ) ≤ lim.word)
    (hF : ∀ j < tot, H2cebJ lim σ.mem L fr jp spc grp Dc N j (s j) (cb j) (dep j) (inn j) (col j)
      (keys j) (vp j))
    (hst : fr+tot+h2cebS inn col dep tot ≤ lim.space) :
    IEnds lim P d (Stmt.for 12 (v 5) h2q3cebJob) σ L
      (30*(∑ j ∈ Finset.range tot, dep j)+140*h2cebS inn col dep tot+410*tot+10) fun σ' L' =>
      (∀ x, x < 10 → σ'.loc x = σ.loc x) ∧ σ'.loc 10 = ((fr+tot+h2cebS inn col dep tot : ℕ) : ℤ) ∧
      (∀ j < tot, σ'.mem (fr+j) = ((fr+tot+h2cebS inn col dep j : ℕ) : ℤ)) ∧
      (∀ j < tot, ∀ c < inn j^dep j, ∀ v < col j^dep j,
        σ'.mem (fr+tot+h2cebS inn col dep j+c*col j^dep j+v) =
          h2cebVal σ.mem Dc (h2cebClamp (cb j) (col j^dep j) Dc) (keys j) (vp j) c v) ∧
      (∀ w, (w < fr ∨ fr+tot+h2cebS inn col dep tot ≤ w) → σ'.mem w = σ.mem w) ∧
      (∀ j < tot, ((fr+j : ℕ) : ℤ) ∈ L') ∧
      (∀ j < tot, ∀ c < inn j^dep j, ∀ v < col j^dep j,
        ((fr+tot+h2cebS inn col dep j+c*col j^dep j+v : ℕ) : ℤ) ∈ L') ∧ L ⊆ L' := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  have hSmono : ∀ j, j ≤ tot → h2cebS inn col dep j ≤ h2cebS inn col dep tot := fun j hj => by
    unfold h2cebS
    exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 hj)
  have hsum : ∑ j ∈ Finset.range tot, ((v 5).cost+(30*dep j+140*h2cebSz inn col dep j+400)+7) =
      30*(∑ j ∈ Finset.range tot, dep j)+140*h2cebS inn col dep tot+408*tot := by
    have e : ∀ j, (v 5).cost+(30*dep j+140*h2cebSz inn col dep j+400)+7 =
        30*dep j+140*h2cebSz inn col dep j+408 := fun j => by simp [Expr.cost]; omega
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      smul_eq_mul]
    simp only [h2cebS]; ring
  refine IEnds.mono (T := ∑ j ∈ Finset.range tot, ((v 5).cost+(30*dep j+140*h2cebSz inn col dep j+400)+7)+(v 5).cost+5)
    (IEnds.forVar (i := 12) (hi := v 5) (body := h2q3cebJob)
    (I := fun j σ1 r1 => (∀ x, x < 10 → σ1.loc x = σ.loc x) ∧
      σ1.loc 10 = ((fr+tot+h2cebS inn col dep j : ℕ) : ℤ) ∧
      (∀ i < j, σ1.mem (fr+i) = ((fr+tot+h2cebS inn col dep i : ℕ) : ℤ)) ∧
      (∀ i < j, ∀ c < inn i^dep i, ∀ v < col i^dep i,
        σ1.mem (fr+tot+h2cebS inn col dep i+c*col i^dep i+v) =
          h2cebVal σ.mem Dc (h2cebClamp (cb i) (col i^dep i) Dc) (keys i) (vp i) c v) ∧
      (∀ w, (w < fr ∨ (fr+j ≤ w ∧ w < fr+tot) ∨ fr+tot+h2cebS inn col dep j ≤ w) →
        σ1.mem w = σ.mem w) ∧
      (∀ i < j, ((fr+i : ℕ) : ℤ) ∈ r1) ∧
      (∀ i < j, ∀ c < inn i^dep i, ∀ v < col i^dep i,
        ((fr+tot+h2cebS inn col dep i+c*col i^dep i+v : ℕ) : ℤ) ∈ r1) ∧ L ⊆ r1) tot
    (fun j => 30*dep j+140*h2cebSz inn col dep j+400) ?_ ?_ ?_ ?_ (hW tot (by omega)) le_rfl)
    (by rw [hsum]; simp [Expr.cost]; omega) (fun _ _ h => h)
  · refine ⟨fun x hx => by simp [Function.update_apply, show x ≠ 12 by omega], by simp [h2cebS, h10],
      fun i hi => by omega, fun i hi => by omega, fun w _ => rfl, fun i hi => by omega,
      fun i hi => by omega, subset_rfl⟩
  · rintro j σ1 r1 hj hj12 ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩
    obtain ⟨m1, m2, m3, m4, m5, m6, m7, l1, l2, l3, l4, l5, l6, l7, q1, q2, q3, hI, hC', hdw, hC, hDC,
      hval⟩ := hF j hj
    have hSj : h2cebS inn col dep (j+1) ≤ h2cebS inn col dep tot := hSmono _ hj
    rw [h2cebS_succ] at hSj
    have hfr : ∀ w < fr, σ1.mem w = σ.mem w := fun w hw => i5 w (Or.inl hw)
    refine IEnds.mono (h2q3ceb_job_iends (σ := σ1) (L := r1) (fr := fr) (jp := jp) (spc := spc)
      (grp := grp) (Dc := Dc) (pp := fr+tot+h2cebS inn col dep j) (j := j) (s := s j) (cb := cb j)
      (dep := dep j) (inn := inn j) (col := col j) (keys := keys j) (vp := vp j) (N := N) hsw hsp
      (by rw [i1 2 (by omega)]; exact h2) (by rw [i1 6 (by omega)]; exact h6)
      (by rw [i1 7 (by omega)]; exact h7) (by rw [i1 8 (by omega)]; exact h8)
      (by rw [i1 9 (by omega)]; exact h9) (by rw [i2]) hj12
      (by rw [hfr _ (by omega)]; exact m1) (by rw [hfr _ (by omega)]; exact m2)
      (by rw [hfr _ (by omega)]; exact m3) (by rw [hfr _ (by omega)]; exact m4)
      (by rw [hfr _ (by omega)]; exact m5) (by rw [hfr _ (by omega)]; exact m6)
      (by rw [hfr _ (by omega)]; exact m7) (i8 l1) (i8 l2) (i8 l3) (i8 l4) (i8 l5) (i8 l6) (i8 l7)
      (by omega) (by omega) (by omega) (by omega) hN hNw hI hC' hdw hC hDC
      (fun c hc x hx => ⟨(hval c hc x hx).1, i8 (hval c hc x hx).2⟩)
      (le_trans (by show fr+tot+h2cebS inn col dep j+h2cebSz inn col dep j ≤ fr+tot+h2cebS inn col dep tot; omega) hst)) le_rfl ?_
    rintro σ' r' ⟨o0, o1, o2, o3, o4, o5, o6, o7⟩
    refine ⟨by simpa using (o1 12 (Or.inr rfl)).trans hj12, ?_⟩
    have hmono : ∀ i, i < j → h2cebS inn col dep (i+1) ≤ h2cebS inn col dep j := fun i hi =>
      h2cebS_mono inn col dep hi
    refine ⟨fun x hx => ?_, ?_, fun i hi => ?_, fun i hi c hc v hv => ?_, fun w hw => ?_,
      fun i hi => ?_, fun i hi c hc v hv => ?_, i8.trans o7⟩
    · simp only [Function.update_apply]
      rw [if_neg (by omega), o1 x (Or.inl hx), i1 x hx]
    · simp only [Function.update_apply]
      rw [if_neg (by omega), o0, h2cebS_succ]; simp [h2cebSz]; ring
    · by_cases hij : i < j
      · show σ'.mem _ = _
        rw [o4 _ (by omega) (Or.inl (by omega))]; exact i3 i hij
      · obtain rfl : i = j := by omega
        exact o2
    · by_cases hij : i < j
      · show σ'.mem _ = _
        have h3 : c*col i^dep i+v < h2cebSz inn col dep i := h2ceb_cv_lt hc hv
        have h4 := hmono i hij
        rw [h2cebS_succ] at h4
        rw [o4 _ (by omega) (Or.inl (by omega))]; exact i4 i hij c hc v hv
      · obtain rfl : i = j := by omega
        show σ'.mem _ = _
        rw [o3 c hc v hv]
        exact h2ceb_val_congr hfr (fun hk hd => (hval c hk _ hd).1)
    · show σ'.mem w = _
      rw [h2cebS_succ] at hw
      have e : h2cebSz inn col dep j = inn j^dep j*col j^dep j := rfl
      rw [o4 w (by omega) (by rw [← e]; omega)]
      exact i5 w (by omega)
    · by_cases hij : i < j
      · exact o7 (i6 i hij)
      · obtain rfl : i = j := by omega
        exact o5
    · by_cases hij : i < j
      · exact o7 (i7 i hij c hc v hv)
      · obtain rfl : i = j := by omega
        exact o6 c hc v hv
  · rintro σ1 r1 h12 ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩
    exact ⟨i1, i2, i3, i4, fun w hw => i5 w (by omega), i6, i7, i8⟩
  · rintro j σ1 r1 hj h12 ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩
    refine ⟨trivial, ?_, trivial⟩
    simp [Expr.val, i1 5 (by norm_num), h5]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrEmitBpanRun` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`, EB (`B` panels): the whole run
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

/-- The postcondition of the `B` panels program on raw words. -/
def H2cebOut (mem : ℕ → ℤ) (L : Set ℤ) (fr tot rj ap Dc : ℕ) (cb dep inn col keys vp : ℕ → ℕ)
    (σ' : State) (L' : Set ℤ) : Prop :=
  σ'.loc 0 = ((fr+tot+h2cebS inn col dep tot : ℕ) : ℤ) ∧
  (∀ j < tot, σ'.mem (fr+j) = ((fr+tot+h2cebS inn col dep j : ℕ) : ℤ)) ∧
  (∀ j < tot, ∀ c < inn j^dep j, ∀ v < col j^dep j,
    σ'.mem (fr+tot+h2cebS inn col dep j+c*col j^dep j+v) =
      h2cebVal mem Dc (h2cebClamp (cb j) (col j^dep j) Dc) (keys j) (vp j) c v) ∧
  σ'.mem (fr+tot+h2cebS inn col dep tot) = ((fr+tot+h2cebS inn col dep tot+4 : ℕ) : ℤ) ∧
  σ'.mem (fr+tot+h2cebS inn col dep tot+1) = rj ∧
  σ'.mem (fr+tot+h2cebS inn col dep tot+2) = ap ∧
  σ'.mem (fr+tot+h2cebS inn col dep tot+3) = fr ∧
  (∀ w, w < fr → σ'.mem w = mem w) ∧
  (∀ j < tot, ((fr+j : ℕ) : ℤ) ∈ L') ∧
  (∀ j < tot, ∀ c < inn j^dep j, ∀ v < col j^dep j,
    ((fr+tot+h2cebS inn col dep j+c*col j^dep j+v : ℕ) : ℤ) ∈ L') ∧
  (∀ c < 4, ((fr+tot+h2cebS inn col dep tot+c : ℕ) : ℤ) ∈ L') ∧ L ⊆ L'

theorem h2q3ceb_run_iends {σ : State} {L : Set ℤ} {r fr rj ap tot jp spc rr ro grp rd ra Dc N : ℕ}
    {s cb dep inn col keys vp : ℕ → ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hsp : 130 ≤ lim.space)
    (h1 : σ.loc 1 = r) (h2 : σ.loc 2 = fr)
    (m1 : σ.mem (r+1) = rj) (m2 : σ.mem (r+2) = ap) (m3 : σ.mem (rj+7) = tot)
    (m4 : σ.mem (rj+2) = jp) (m5 : σ.mem (rj+5) = spc) (m6 : σ.mem (rj+1) = rr)
    (m7 : σ.mem (rr+1) = ro) (m8 : σ.mem (ro+3) = grp) (m9 : σ.mem (ro+1) = rd)
    (m10 : σ.mem (rd+1) = ra) (m11 : σ.mem (ra+4) = Dc)
    (l1 : ((r+1 : ℕ) : ℤ) ∈ L) (l2 : ((r+2 : ℕ) : ℤ) ∈ L) (l3 : ((rj+7 : ℕ) : ℤ) ∈ L)
    (l4 : ((rj+2 : ℕ) : ℤ) ∈ L) (l5 : ((rj+5 : ℕ) : ℤ) ∈ L) (l6 : ((rj+1 : ℕ) : ℤ) ∈ L)
    (l7 : ((rr+1 : ℕ) : ℤ) ∈ L) (l8 : ((ro+3 : ℕ) : ℤ) ∈ L) (l9 : ((ro+1 : ℕ) : ℤ) ∈ L)
    (l10 : ((rd+1 : ℕ) : ℤ) ∈ L) (l11 : ((ra+4 : ℕ) : ℤ) ∈ L)
    (a1 : r+2 < lim.space) (a2 : rj+7 < lim.space) (a3 : rr+1 < lim.space)
    (a4 : ro+3 < lim.space) (a5 : rd+1 < lim.space) (a6 : ra+4 < lim.space)
    (hN : 1 ≤ N) (hNw : (N : ℤ) ≤ lim.word)
    (hF : ∀ j < tot, H2cebJ lim σ.mem L fr jp spc grp Dc N j (s j) (cb j) (dep j) (inn j) (col j)
      (keys j) (vp j))
    (hst : fr+tot+h2cebS inn col dep tot+4 ≤ lim.space) :
    IEnds lim P d h2q3cebProg σ L
      (30*(∑ j ∈ Finset.range tot, dep j)+140*h2cebS inn col dep tot+410*tot+320)
      (H2cebOut σ.mem L fr tot rj ap Dc cb dep inn col keys vp) := by
  unfold h2q3cebProg
  refine IEnds.seq 200 (h2q3ceb_pre_iends hsw hsp h1 h2 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11
    l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 a1 a2 a3 a4 a5 a6 (by omega)) ?_ (by omega)
  rintro σ1 L1 ⟨e1, e2, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩
  subst e2
  refine IEnds.seq (30*(∑ j ∈ Finset.range tot, dep j)+140*h2cebS inn col dep tot+410*tot+10)
    (h2q3ceb_loop_iends (σ := σ1) (L := L1) (fr := fr) (tot := tot) (jp := jp) (spc := spc) (grp := grp)
      (Dc := Dc) (N := N) (s := s) (cb := cb) (dep := dep) (inn := inn) (col := col) (keys := keys)
      (vp := vp) hsw hsp g2 g5 g6 g7 g8 g9 g10 hN hNw (fun j hj => by rw [e1]; exact hF j hj)
      (by omega)) ?_ (by omega)
  rintro σ2 L2 ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩
  have k2 : σ2.loc 2 = fr := by rw [p1 2 (by norm_num)]; exact g2
  have k3 : σ2.loc 3 = rj := by rw [p1 3 (by norm_num)]; exact g3
  have k4 : σ2.loc 4 = ap := by rw [p1 4 (by norm_num)]; exact g4
  refine IEnds.mono (h2q3ceb_rec_iends (σ := σ2) (L := L2) (pp := fr+tot+h2cebS inn col dep tot)
    (rj := rj) (ap := ap) (fr := fr) hsw hsp k2 k3 k4 (by rw [p2]) (by omega)) (by omega) ?_
  rintro σ3 L3 ⟨t0, t1, t2, t3, t4, t5, t6, t7⟩
  have hs : ∀ w, w < fr → σ3.mem w = σ.mem w := fun w hw => by
    rw [t5 w (Or.inl (by omega)), p5 w (Or.inl hw), e1]
  have hsub : ∀ w, (w < fr+tot+h2cebS inn col dep tot ∨ True) → True := fun _ _ => trivial
  refine ⟨t0, fun j hj => ?_, fun j hj c hc v hv => ?_, t1, t2, t3, t4, hs, fun j hj => ?_,
    fun j hj c hc v hv => ?_, t6, fun y hy => t7 (p8 hy)⟩
  · have := h2cebS_mono inn col dep (show j+1 ≤ tot from hj)
    rw [h2cebS_succ] at this
    rw [t5 _ (Or.inl (by omega)), p3 j hj]
  · have h3 : c*col j^dep j+v < h2cebSz inn col dep j := h2ceb_cv_lt hc hv
    have := h2cebS_mono inn col dep (show j+1 ≤ tot from hj)
    rw [h2cebS_succ] at this
    rw [t5 _ (Or.inl (by omega)), p4 j hj c hc v hv, e1]
  · exact t7 (p6 j hj)
  · exact t7 (p7 j hj c hc v hv)

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrEmitBpanMath` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`, EB (`B` panels): the size bounds
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The right operand's cells lie in `[lo,hi)`, so a `B` panel has at most `hi-lo` cells. -/
theorem h2ceb_size_le {M : H2MMenu} {lim : Limits} {T : H2QTiles}
    (hPure : H2QTilePure M.tiles T lim) {j : ℕ} (hj : j < T.total) :
    ((T.jobs j).p.inner*(T.jobs j).p.cols)^(T.jobs j).p.depth ≤ T.hi-T.lo := by
  have hP := hPure.2.2.2.2.2.2.2.1 j hj
  have hfit := (T.jobs j).h
  have hS : 1 ≤ ((T.jobs j).p.inner*(T.jobs j).p.cols)^(T.jobs j).p.depth :=
    Nat.one_le_pow _ _ (Nat.mul_pos hfit.inner hfit.cols)
  have m1 := hP (T.jobs j).p.rightInput (Or.inl (Or.inr ⟨le_rfl, by
    show _ < _ + ((T.jobs j).p.inner*(T.jobs j).p.cols)^(T.jobs j).p.depth; omega⟩))
  have m2 := hP ((T.jobs j).p.rightInput+(((T.jobs j).p.inner*(T.jobs j).p.cols)^(T.jobs j).p.depth-1))
    (Or.inl (Or.inr ⟨by omega, by
    show _ < _ + ((T.jobs j).p.inner*(T.jobs j).p.cols)^(T.jobs j).p.depth; omega⟩))
  omega

theorem h2ceb_sum_le (T : H2QTiles) (f : ℕ → ℕ) (B : ℕ) (hf : ∀ j < T.total, f j ≤ B) :
    ∑ j ∈ Finset.range T.total, f j ≤ T.total*B := by
  calc ∑ j ∈ Finset.range T.total, f j ≤ ∑ j ∈ Finset.range T.total, B :=
        Finset.sum_le_sum fun j hj => hf j (Finset.mem_range.1 hj)
    _ = T.total*B := by simp

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrEmitBpanFacts` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`, EB (`B` panels): the raw facts of the jobs
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

def h2cebSF (J : H2Q3CJW x hp) (j : ℕ) : ℕ := if h : j < J.T.total then (J.sOf ⟨j, h⟩).val else 0
def h2cebKF (J : H2Q3CJW x hp) (j : ℕ) : ℕ :=
  if h : j < J.T.total then J.I.O.keys (J.I.gs (J.sOf ⟨j, h⟩)) else 0
def h2cebVF (J : H2Q3CJW x hp) (j : ℕ) : ℕ :=
  if h : j < J.T.total then J.I.valPtr (J.sOf ⟨j, h⟩) else 0
def h2cebDep (J : H2Q3CJW x hp) (j : ℕ) : ℕ := (J.T.jobs j).p.depth
def h2cebInn (J : H2Q3CJW x hp) (j : ℕ) : ℕ := (J.T.jobs j).p.inner
def h2cebCol (J : H2Q3CJW x hp) (j : ℕ) : ℕ := (J.T.jobs j).p.cols

/-- Spec word `13`, `15`, `16` of job `j`. -/
theorem h2ceb_spec_words {w : ℕ} (J : SelectorTileScheduledJob w) (row act : ℕ) :
    (h2QSpecWords J row act)[13]? = some (J.p.depth : ℤ) ∧
    (h2QSpecWords J row act)[15]? = some (J.p.inner : ℤ) ∧
    (h2QSpecWords J row act)[16]? = some (J.p.cols : ℤ) := by
  simp [h2QSpecWords, SelectorTileScheduledJob.dispatchRowArgs]

theorem h2ceb_live {L : Set ℤ} {a n : ℕ} (h : oracleLightDenseSpan L a n) {c : ℕ} (hc : c < n) :
    ((a+c : ℕ) : ℤ) ∈ L := by
  have := h c (by positivity) (by exact_mod_cast hc)
  simpa using this

theorem h2ceb_spec_mem {w : ℕ} {J : SelectorTileScheduledJob w} {row act a : ℕ} {μ : ℕ → ℤ}
    (h : Seg μ a (h2QSpecWords J row act)) :
    μ (a+13) = (J.p.depth : ℤ) ∧ μ (a+15) = (J.p.inner : ℤ) ∧ μ (a+16) = (J.p.cols : ℤ) := by
  have hl : (h2QSpecWords J row act).length = 20 := by
    simp [h2QSpecWords, SelectorTileScheduledJob.dispatchRowArgs]
  refine ⟨?_, ?_, ?_⟩
  · simpa [h2QSpecWords, SelectorTileScheduledJob.dispatchRowArgs] using h 13 (by omega)
  · simpa [h2QSpecWords, SelectorTileScheduledJob.dispatchRowArgs] using h 15 (by omega)
  · simpa [h2QSpecWords, SelectorTileScheduledJob.dispatchRowArgs] using h 16 (by omega)

/-- The raw facts of every job. `P'` bounds `R`, `Dc` and the panel sizes. -/
theorem h2ceb_facts {W : ℕ} {R gC : List ℕ → ℕ} {M : H2MMenu} {ps : PlanStage} {lim : Limits}
    {hn : 0 < x.n} {source : ℕ → ℤ}
    {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} {rj frj fr N : ℕ} {J : H2Q3CJW x hp}
    (hJ : J.At W R gC M ps lim hn source plan b hb mem live rj frj) (hrj : rj < fr)
    (hRN : R (foldedScratchOracleTask.pars x) ≤ N)
    (hDN : polyBound h2Q3VolK h2Q3VolK (foldedScratchOracleTask.pars x) ≤ N)
    (hNw : ((N*N+N : ℕ) : ℤ) ≤ lim.word) :
    ∀ j < J.T.total, H2cebJ lim mem live fr J.jp J.spc J.I.grp J.I.D.cols N j (h2cebSF J j)
      (J.cb j) (h2cebDep J j) (h2cebInn J j) (h2cebCol J j) (h2cebKF J j) (h2cebVF J j) := by
  intro j hj
  have hJ0 := hJ
  obtain ⟨hSegJ, hSpanJ, hfrr, hrj12, hI, hPlan, hComp, hLists, hPure, hLay, hCells, hRegion, -⟩ := hJ0
  obtain ⟨hlt1, hlt2, hltj, hz1, hFold, hs1, hs2, hs3⟩ := hLists
  have hrd := h2q3cjp_reads J.I hI
  obtain ⟨hPl1, hPl2, hPl3, -, -, -⟩ := hPlan
  obtain ⟨-, ⟨-, -, -, -, -, -, hro3⟩, -⟩ := hrd
  have hnums := h2q3cjp_nums J.I hI
  obtain ⟨-, hkpos, hsum, -⟩ := hnums
  obtain ⟨-, -, -, -, hOwned, -⟩ := hI
  obtain ⟨hSo, hdo, hfo, hrfo, hNat, hOF, hInv, hTabs⟩ := hOwned
  obtain ⟨hinj, hg1, hg2, -, -, -, -, hgs, -⟩ := hTabs
  have hs : J.sOf ⟨j, hj⟩ = J.sOf ⟨j, hj⟩ := rfl
  set sj := J.sOf ⟨j, hj⟩ with hsj
  obtain ⟨hseg, hvb, hvs, -⟩ := hgs sj
  have hsF : h2cebSF J j = sj.val := by simp [h2cebSF, hj, hsj]
  have hkF : h2cebKF J j = J.I.O.keys (J.I.gs sj) := by simp [h2cebKF, hj, hsj]
  have hvF : h2cebVF J j = J.I.valPtr sj := by simp [h2cebVF, hj, hsj]
  rw [hsF, hkF, hvF]
  have hsd := hs3 j hj
  have hspm := h2ceb_spec_mem hsd
  have hpm := hPl3 ⟨j, hj⟩
  have hfit := (J.T.jobs j).h
  have hsz := h2ceb_size_le hPure hj
  have hRg : J.T.hi-J.T.lo ≤ R (foldedScratchOracleTask.pars x) := by omega
  have hCpos : 1 ≤ (J.T.jobs j).p.cols^(J.T.jobs j).p.depth := Nat.one_le_pow _ _ hfit.cols
  have hI1 : (J.T.jobs j).p.inner^(J.T.jobs j).p.depth ≤ N := by
    have := Nat.pow_le_pow_left (Nat.le_mul_of_pos_right (J.T.jobs j).p.inner hfit.cols)
      (J.T.jobs j).p.depth
    omega
  have hC1 : (J.T.jobs j).p.cols^(J.T.jobs j).p.depth ≤ N := by
    have := Nat.pow_le_pow_left (Nat.le_mul_of_pos_left (J.T.jobs j).p.cols hfit.inner)
      (J.T.jobs j).p.depth
    omega
  have hDc : J.I.D.cols ≤ N := by
    have h1 := Finset.single_le_sum (f := fun s : Fin J.I.ng => J.I.O.keys (J.I.gs s)*J.I.D.cols)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ sj)
    have h2 := hkpos sj
    have h3 : J.I.D.cols ≤ J.I.O.keys (J.I.gs sj)*J.I.D.cols := Nat.le_mul_of_pos_left _ h2
    omega
  have hdep : ((J.T.jobs j).p.depth : ℤ) ≤ lim.word := by
    have hmem : ((J.T.jobs j).p.depth : ℤ) ∈ h2QSpecWords (J.T.jobs j) (J.T.base+11*j) (J.T.action j) := by
      simp [h2QSpecWords, SelectorTileScheduledJob.dispatchRowArgs]
    have hsg := hPure.2.2.2.2.2.1 j hj _ hmem
    have hwd := hPure.2.2.2.2.1
    obtain ⟨-, hlt⟩ := hsg
    have h2w : (2 : ℤ)^(J.T.w-1) ≤ (2 : ℤ)^J.T.w := pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
    have hX : (((2^J.T.w : ℕ)) : ℤ) = (2 : ℤ)^J.T.w := by push_cast; rfl
    rw [hX] at hwd
    have hsq : (0 : ℤ) ≤ ((2 : ℤ)^J.T.w)^2 := sq_nonneg _
    have h2p : (0 : ℤ) ≤ (2 : ℤ)^J.T.w := by positivity
    linarith
  have hjl : j < 3*J.T.total := by omega
  have e1 : mem (J.jp+3*j) = (sj.val : ℤ) := by simpa using hpm 0 (by simp)
  have e2 : mem (J.jp+3*j+2) = (J.cb j : ℤ) := by simpa using hpm 2 (by simp)
  have hg : mem (J.I.grp+4*sj.val+2) = (J.I.O.keys (J.I.gs sj) : ℤ) := by simpa using hseg 2 (by simp)
  have hg' : mem (J.I.grp+4*sj.val+3) = (J.I.valPtr sj : ℤ) := by simpa using hseg 3 (by simp)
  have hsl := sj.isLt
  have hbase : J.I.grp+4*J.I.ng ≤ J.I.ro := hg1
  refine ⟨e1, e2, hspm.1, hspm.2.1, hspm.2.2, hg, hg', ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    by omega, by omega, by omega, hI1, hC1, hdep, hCpos, ?_, ?_⟩
  · simpa using h2ceb_live hPl2 (c := 3*j) (by first | omega | (push_cast; omega) | linarith)
  · have := h2ceb_live hPl2 (c := 3*j+2) (by first | omega | (push_cast; omega) | linarith)
    simpa [Nat.add_assoc] using this
  · have := h2ceb_live hs2 (c := 20*j+13) (by first | omega | (push_cast; omega) | linarith)
    simpa [Nat.add_assoc] using this
  · have := h2ceb_live hs2 (c := 20*j+15) (by first | omega | (push_cast; omega) | linarith)
    simpa [Nat.add_assoc] using this
  · have := h2ceb_live hs2 (c := 20*j+16) (by first | omega | (push_cast; omega) | linarith)
    simpa [Nat.add_assoc] using this
  · have := h2ceb_live hg2 (c := 4*sj.val+2) (by first | omega | (push_cast; omega) | linarith)
    simpa [Nat.add_assoc] using this
  · have := h2ceb_live hg2 (c := 4*sj.val+3) (by first | omega | (push_cast; omega) | linarith)
    simpa [Nat.add_assoc] using this
  · exact le_trans (by exact_mod_cast Nat.add_le_add (Nat.mul_le_mul hDc hC1) hC1) hNw
  · intro c hc x hx
    have h3 := h2ceb_cv_lt hc hx
    refine ⟨by omega, ?_⟩
    have := h2ceb_live hvs (c := c*J.I.D.cols+x) h3
    simpa [Nat.add_assoc] using this

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrEmitHeaderLoop1` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`, EC (header): the `src` table loop (one round)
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

/-- Round `j` of the `src` loop: row `j` is `[mem[ap+j], mem[bp+j], mem[lt+2j], mem[lt+2j+1]]`. -/
theorem h2q3ceh_body1_iends {σ : State} {L : Set ℤ} {fr ap bp lt j : ℕ} {a b q o : ℤ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hsp : 130 ≤ lim.space)
    (h2 : σ.loc 2 = fr) (h4 : σ.loc 4 = ap) (h5 : σ.loc 5 = bp) (h7 : σ.loc 7 = lt)
    (h12 : σ.loc 12 = j)
    (ma : σ.mem (ap+j) = a) (mb : σ.mem (bp+j) = b) (mq : σ.mem (lt+2*j) = q)
    (mo : σ.mem (lt+2*j+1) = o)
    (la : ((ap+j : ℕ) : ℤ) ∈ L) (lb : ((bp+j : ℕ) : ℤ) ∈ L) (lq : ((lt+2*j : ℕ) : ℤ) ∈ L)
    (lo : ((lt+2*j+1 : ℕ) : ℤ) ∈ L)
    (ra : ap+j < fr) (rb : bp+j < fr) (rq : lt+2*j+1 < fr) (hdst : fr+4*j+3 < lim.space) :
    IEnds lim P d h2q3cehBody1 σ L 150 fun σ' L' =>
      (∀ x, x ≠ 13 → x ≠ 14 → x ≠ 15 → σ'.loc x = σ.loc x) ∧
      σ'.mem (fr+4*j) = a ∧ σ'.mem (fr+4*j+1) = b ∧ σ'.mem (fr+4*j+2) = q ∧
      σ'.mem (fr+4*j+3) = o ∧
      (∀ w, (w < fr+4*j ∨ fr+4*j+4 ≤ w) → σ'.mem w = σ.mem w) ∧
      (∀ c < 4, ((fr+4*j+c : ℕ) : ℤ) ∈ L') ∧ L ⊆ L' := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  have hK : ∀ c : ℕ, c ≤ 130 → (c : ℤ) ≤ lim.word := fun c hc =>
    le_trans (by exact_mod_cast le_trans hc hsp) hsw
  have e13 : ESR lim σ L (v 2 +' k 4 *' v 12) ((fr+4*j : ℕ) : ℤ) :=
    ESR.addN (ESR.var h2) (ESR.mulN (ESR.const (hK 4 (by omega))) (ESR.var h12) (hW _ (by omega)))
      (hW _ (by omega))
  unfold h2q3cehBody1
  have e15 : ESR lim σ L (v 7 +' k 2 *' v 12) ((lt+2*j : ℕ) : ℤ) :=
    ESR.addN (ESR.var h7) (ESR.mulN (ESR.const (hK 2 (by omega))) (ESR.var h12) (hW _ (by omega)))
      (hW _ (by omega))
  refine IEnds.hset e13 (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (σ := { σ with loc := Function.update σ.loc 13 ((fr+4*j : ℕ) : ℤ) })
    (ESR.mono (ESR.addN (ESR.var (by simpa using h7)) (ESR.mulN (ESR.const (hK 2 (by omega)))
      (ESR.var (by simpa using h12)) (hW _ (by omega))) (hW _ (by omega))) subset_rfl)
    (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (ESR.h2cLdR (by simpa using h4) (by simpa using h12) (by omega) hsw ma la)
    (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hstore (ESR.h2cAddK (x := 13) (c := 0) (A := fr+4*j) (by simp) (hK 0 (by omega)) (hW _ (by omega)))
    (ESR.var (z := a) (by simp)) (by omega) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (ESR.h2cLdR (by simpa using h5) (by simpa using h12) (by omega) hsw
    (by mlk)
    (Set.mem_insert_of_mem _ lb))
    (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hstore (ESR.h2cAddK (x := 13) (c := 1) (A := fr+4*j) (by simp) (hK 1 (by omega)) (hW _ (by omega)))
    (ESR.var (z := b) (by simp)) (by omega) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (ESR.h2cLdK (x := 15) (c := 0) (A := lt+2*j) (by simp) (hK 0 (by omega))
    (by omega) hsw (by mlk)
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ lq)))
    (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hstore (ESR.h2cAddK (x := 13) (c := 2) (A := fr+4*j) (by simp) (hK 2 (by omega))
    (hW _ (by omega))) (ESR.var (z := q) (by simp)) (by omega) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (ESR.h2cLdK (x := 15) (c := 1) (A := lt+2*j) (by simp) (hK 1 (by omega))
    (by omega) hsw (by mlk)
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ lo))))
    (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hstore_last (ESR.h2cAddK (x := 13) (c := 3) (A := fr+4*j) (by simp) (hK 3 (by omega))
    (hW _ (by omega))) (ESR.var (z := o) (by simp)) (by omega) (by simp [Expr.cost]) ?_
  refine ⟨fun x h13 h14 h15 => by simp [Function.update_apply, h13, h14, h15], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · intro w hw
    simp only [Function.update_apply]
    split_ifs <;> first | omega | rfl
  · intro c hc
    interval_cases c <;> simp
  · intro z hz
    simp [hz]

/-- The `src` loop. -/
theorem h2q3ceh_loop1_iends {σ : State} {L : Set ℤ} {fr ap bp lt tot : ℕ} {A B Q O : ℕ → ℤ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hsp : 130 ≤ lim.space)
    (h2 : σ.loc 2 = fr) (h4 : σ.loc 4 = ap) (h5 : σ.loc 5 = bp) (h6 : σ.loc 6 = tot)
    (h7 : σ.loc 7 = lt)
    (hm : ∀ j < tot, σ.mem (ap+j) = A j ∧ σ.mem (bp+j) = B j ∧ σ.mem (lt+2*j) = Q j ∧
      σ.mem (lt+2*j+1) = O j)
    (hl : ∀ j < tot, ((ap+j : ℕ) : ℤ) ∈ L ∧ ((bp+j : ℕ) : ℤ) ∈ L ∧ ((lt+2*j : ℕ) : ℤ) ∈ L ∧
      ((lt+2*j+1 : ℕ) : ℤ) ∈ L)
    (hr : ∀ j < tot, ap+j < fr ∧ bp+j < fr ∧ lt+2*j+1 < fr) (hdst : fr+4*tot ≤ lim.space) :
    IEnds lim P d (Stmt.for 12 (v 6) h2q3cehBody1) σ L (170*tot+50) fun σ' L' =>
      (∀ x, x ≠ 12 → x ≠ 13 → x ≠ 14 → x ≠ 15 → σ'.loc x = σ.loc x) ∧
      (∀ j < tot, σ'.mem (fr+4*j) = A j ∧ σ'.mem (fr+4*j+1) = B j ∧ σ'.mem (fr+4*j+2) = Q j ∧
        σ'.mem (fr+4*j+3) = O j) ∧
      (∀ w, (w < fr ∨ fr+4*tot ≤ w) → σ'.mem w = σ.mem w) ∧
      (∀ c < 4*tot, ((fr+c : ℕ) : ℤ) ∈ L') ∧ L ⊆ L' := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  refine IEnds.mono (T := ∑ j ∈ Finset.range tot, ((v 6).cost+150+7)+(v 6).cost+5)
    (IEnds.forVar (i := 12) (hi := v 6) (body := h2q3cehBody1)
    (I := fun j σ1 r1 => (∀ x, x ≠ 12 → x ≠ 13 → x ≠ 14 → x ≠ 15 → σ1.loc x = σ.loc x) ∧
      (∀ i < j, σ1.mem (fr+4*i) = A i ∧ σ1.mem (fr+4*i+1) = B i ∧ σ1.mem (fr+4*i+2) = Q i ∧
        σ1.mem (fr+4*i+3) = O i) ∧
      (∀ w, (w < fr ∨ fr+4*j ≤ w) → σ1.mem w = σ.mem w) ∧
      (∀ c < 4*j, ((fr+c : ℕ) : ℤ) ∈ r1) ∧ L ⊆ r1) tot (fun _ => 150) ?_ ?_ ?_ ?_ (hW tot (by omega)) le_rfl)
    (by simp [Expr.cost]; omega) (fun _ _ h => h)
  · refine ⟨fun x h12 h13 h14 h15 => by simp [Function.update_apply, h12], fun i hi => by omega,
      fun w hw => rfl, fun c hc => by omega, subset_rfl⟩
  · rintro j σ1 r1 hj hj12 ⟨i1, i2, i3, i4, i5⟩
    have hrj := hr j hj
    obtain ⟨ma, mb, mq, mo⟩ := hm j hj
    obtain ⟨la, lb, lq, lo⟩ := hl j hj
    have hs : ∀ y, y < fr → σ1.mem y = σ.mem y := fun y hy => i3 y (Or.inl hy)
    refine IEnds.mono (h2q3ceh_body1_iends (a := A j) (b := B j) (q := Q j) (o := O j) hsw hsp
      (by rw [i1 2 (by omega) (by omega) (by omega) (by omega)]; exact h2)
      (by rw [i1 4 (by omega) (by omega) (by omega) (by omega)]; exact h4)
      (by rw [i1 5 (by omega) (by omega) (by omega) (by omega)]; exact h5)
      (by rw [i1 7 (by omega) (by omega) (by omega) (by omega)]; exact h7) hj12
      (by rw [hs _ hrj.1]; exact ma) (by rw [hs _ hrj.2.1]; exact mb)
      (by rw [hs _ (by omega)]; exact mq) (by rw [hs _ hrj.2.2]; exact mo)
      (i5 la) (i5 lb) (i5 lq) (i5 lo) hrj.1 hrj.2.1 hrj.2.2 (by omega)) le_rfl ?_
    rintro σ' r' ⟨o1, o2, o3, o4, o5, o6, o7, o8⟩
    refine ⟨by simpa using (o1 12 (by omega) (by omega) (by omega)).trans hj12, ?_⟩
    refine ⟨fun x h12 h13 h14 h15 => ?_, fun i hi => ?_, fun w hw => ?_, fun c hc => ?_, ?_⟩
    · simp only [Function.update_apply]
      rw [if_neg h12, o1 x h13 h14 h15, i1 x h12 h13 h14 h15]
    · by_cases hij : i < j
      · obtain ⟨c1, c2, c3, c4⟩ := i2 i hij
        refine ⟨?_, ?_, ?_, ?_⟩
        · show σ'.mem _ = _; rw [o6 _ (by omega)]; exact c1
        · show σ'.mem _ = _; rw [o6 _ (by omega)]; exact c2
        · show σ'.mem _ = _; rw [o6 _ (by omega)]; exact c3
        · show σ'.mem _ = _; rw [o6 _ (by omega)]; exact c4
      · obtain rfl : i = j := by omega
        exact ⟨o2, o3, o4, o5⟩
    · show σ'.mem w = _
      rw [o6 w (by omega)]; exact i3 w (by omega)
    · by_cases hc' : c < 4*j
      · exact o8 (i4 c hc')
      · have := o7 (c-4*j) (by omega)
        have e : fr+4*j+(c-4*j) = fr+c := by omega
        rw [e] at this; exact this
    · exact i5.trans o8
  · rintro σ1 r1 h12 ⟨i1, i2, i3, i4, i5⟩
    exact ⟨i1, i2, fun w hw => i3 w hw, i4, i5⟩
  · rintro j σ1 r1 hj h12 ⟨i1, i2, i3, i4, i5⟩
    refine ⟨trivial, ?_, trivial⟩
    simp [Expr.val, i1 6 (by omega) (by omega) (by omega) (by omega), h6]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrEmitHeaderLoop2` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`, EC (header): the fold-table copy loop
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

/-- Round `c` of the fold copy: `mem[rec+10+c] := mem[zt+c]`. -/
theorem h2q3ceh_body2_iends {σ : State} {L : Set ℤ} {zt rec c : ℕ} {z : ℤ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hsp : 130 ≤ lim.space)
    (h8 : σ.loc 8 = zt) (h10 : σ.loc 10 = rec) (h16 : σ.loc 16 = c)
    (mz : σ.mem (zt+c) = z) (lz : ((zt+c : ℕ) : ℤ) ∈ L) (rz : zt+c < rec)
    (hdst : rec+10+c < lim.space) :
    IEnds lim P d h2q3cehBody2 σ L 60 fun σ' L' =>
      (∀ x, x ≠ 17 → σ'.loc x = σ.loc x) ∧
      σ'.mem (rec+10+c) = z ∧ (∀ w, w ≠ rec+10+c → σ'.mem w = σ.mem w) ∧
      ((rec+10+c : ℕ) : ℤ) ∈ L' ∧ L ⊆ L' := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  have hK : ∀ c : ℕ, c ≤ 130 → (c : ℤ) ≤ lim.word := fun c hc =>
    le_trans (by exact_mod_cast le_trans hc hsp) hsw
  unfold h2q3cehBody2
  refine IEnds.hset (ESR.h2cLdR h8 h16 (by omega) hsw mz lz) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hstore_last (A := rec+10+c) (z := z) ?_ (ESR.var (by simp)) (by omega)
    (by simp [Expr.cost]) ?_
  · exact ESR.addN (ESR.h2cAddK (x := 10) (c := 10) (A := rec) (by simpa using h10) (hK 10 (by omega))
      (hW _ (by omega))) (ESR.var (by simpa using h16)) (hW _ (by omega))
  · refine ⟨fun x hx => by simp [Function.update_apply, hx], by simp, fun w hw => ?_, ?_, ?_⟩
    · simp [Function.update_apply, hw]
    · simp
    · intro y hy; simp [hy]

/-- The fold copy loop. -/
theorem h2q3ceh_loop2_iends {σ : State} {L : Set ℤ} {zt rec wd : ℕ} {Z : ℕ → ℤ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hsp : 130 ≤ lim.space)
    (h8 : σ.loc 8 = zt) (h9 : σ.loc 9 = wd) (h10 : σ.loc 10 = rec)
    (hm : ∀ c < wd, σ.mem (zt+c) = Z c) (hl : ∀ c < wd, ((zt+c : ℕ) : ℤ) ∈ L)
    (hr : zt+wd ≤ rec) (hdst : rec+10+wd ≤ lim.space) :
    IEnds lim P d (Stmt.for 16 (v 9) h2q3cehBody2) σ L (80*wd+50) fun σ' L' =>
      (∀ x, x ≠ 16 → x ≠ 17 → σ'.loc x = σ.loc x) ∧
      (∀ c < wd, σ'.mem (rec+10+c) = Z c) ∧
      (∀ w, (w < rec+10 ∨ rec+10+wd ≤ w) → σ'.mem w = σ.mem w) ∧
      (∀ c < wd, ((rec+10+c : ℕ) : ℤ) ∈ L') ∧ L ⊆ L' := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  refine IEnds.mono (T := ∑ j ∈ Finset.range wd, ((v 9).cost+60+7)+(v 9).cost+5)
    (IEnds.forVar (i := 16) (hi := v 9) (body := h2q3cehBody2)
    (I := fun j σ1 r1 => (∀ x, x ≠ 16 → x ≠ 17 → σ1.loc x = σ.loc x) ∧
      (∀ i < j, σ1.mem (rec+10+i) = Z i) ∧
      (∀ w, (w < rec+10 ∨ rec+10+j ≤ w) → σ1.mem w = σ.mem w) ∧
      (∀ c < j, ((rec+10+c : ℕ) : ℤ) ∈ r1) ∧ L ⊆ r1) wd (fun _ => 60) ?_ ?_ ?_ ?_
    (hW wd (by omega)) le_rfl)
    (by simp [Expr.cost]; omega) (fun _ _ h => h)
  · refine ⟨fun x h16 h17 => by simp [Function.update_apply, h16], fun i hi => by omega,
      fun w hw => rfl, fun c hc => by omega, subset_rfl⟩
  · rintro j σ1 r1 hj hj16 ⟨i1, i2, i3, i4, i5⟩
    have hs : ∀ y, y < rec+10 → σ1.mem y = σ.mem y := fun y hy => i3 y (Or.inl hy)
    refine IEnds.mono (h2q3ceh_body2_iends (z := Z j) hsw hsp
      (by rw [i1 8 (by omega) (by omega)]; exact h8)
      (by rw [i1 10 (by omega) (by omega)]; exact h10) hj16
      (by rw [hs _ (by omega)]; exact hm j hj) (i5 (hl j hj)) (by omega) (by omega)) le_rfl ?_
    rintro σ' r' ⟨o1, o2, o3, o4, o5⟩
    refine ⟨by simpa using (o1 16 (by omega)).trans hj16, ?_⟩
    refine ⟨fun x h16 h17 => ?_, fun i hi => ?_, fun w hw => ?_, fun c hc => ?_, i5.trans o5⟩
    · simp only [Function.update_apply]
      rw [if_neg h16, o1 x h17, i1 x h16 h17]
    · by_cases hij : i < j
      · show σ'.mem _ = _; rw [o3 _ (by omega)]; exact i2 i hij
      · obtain rfl : i = j := by omega
        exact o2
    · show σ'.mem w = _
      rw [o3 w (by omega)]; exact i3 w (by omega)
    · by_cases hc' : c < j
      · exact o5 (i4 c hc')
      · obtain rfl : c = j := by omega
        exact o4
  · rintro σ1 r1 h16 ⟨i1, i2, i3, i4, i5⟩
    exact ⟨i1, i2, i3, i4, i5⟩
  · rintro j σ1 r1 hj h16 ⟨i1, i2, i3, i4, i5⟩
    refine ⟨trivial, ?_, trivial⟩
    simp [Expr.val, i1 9 (by omega) (by omega), h9]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrEmitHeaderRec` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`, EC (header): the record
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

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
/-- The record `[fr', fr, w, total, base, hi, stage, width, spc, org]` at `rec`, `fr' =
rec+width+129`. -/
theorem h2q3ceh_rec_iends {σ : State} {L : Set ℤ} {fr rj tot wd rec : ℕ} {wv bs hi stg spc : ℤ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hsp : 130 ≤ lim.space)
    (h2 : σ.loc 2 = fr) (h3 : σ.loc 3 = rj) (h6 : σ.loc 6 = tot) (h9 : σ.loc 9 = wd)
    (h10 : σ.loc 10 = rec)
    (m6 : σ.mem (rj+6) = wv) (m8 : σ.mem (rj+8) = bs) (m9 : σ.mem (rj+9) = hi)
    (m10 : σ.mem (rj+10) = stg) (m5 : σ.mem (rj+5) = spc)
    (l6 : ((rj+6 : ℕ) : ℤ) ∈ L) (l8 : ((rj+8 : ℕ) : ℤ) ∈ L) (l9 : ((rj+9 : ℕ) : ℤ) ∈ L)
    (l10 : ((rj+10 : ℕ) : ℤ) ∈ L) (l5 : ((rj+5 : ℕ) : ℤ) ∈ L)
    (hrj : rj+10 < rec) (hbig : 20*tot+(rec+wd+129)+9 ≤ lim.space) (hd : rec+10 ≤ lim.space) :
    IEnds lim P d h2q3cehRec σ L 300 fun σ' L' =>
      σ'.loc 0 = rec ∧
      σ'.mem rec = ((rec+wd+129 : ℕ) : ℤ) ∧ σ'.mem (rec+1) = fr ∧ σ'.mem (rec+2) = wv ∧
      σ'.mem (rec+3) = tot ∧ σ'.mem (rec+4) = bs ∧ σ'.mem (rec+5) = hi ∧
      σ'.mem (rec+6) = stg ∧ σ'.mem (rec+7) = wd ∧ σ'.mem (rec+8) = spc ∧
      σ'.mem (rec+9) = ((20*tot+(rec+wd+129)+9-128 : ℕ) : ℤ) ∧
      (∀ w, (w < rec ∨ rec+10 ≤ w) → σ'.mem w = σ.mem w) ∧
      (∀ c < 10, ((rec+c : ℕ) : ℤ) ∈ L') ∧ L ⊆ L' := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  have hK : ∀ c : ℕ, c ≤ 130 → (c : ℤ) ≤ lim.word := fun c hc =>
    le_trans (by exact_mod_cast le_trans hc hsp) hsw
  unfold h2q3cehRec
  have e18 : ESR lim σ L (v 10 +' v 9) ((rec+wd : ℕ) : ℤ) :=
    ESR.addN (ESR.var h10) (ESR.var h9) (hW _ (by omega))
  refine IEnds.hset e18 (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (z := ((rec+wd+129 : ℕ) : ℤ))
    (ESR.addN (ESR.var (by simp)) (ESR.const (hK 129 (by omega))) (hW _ (by omega)))
    (by simp [Expr.cost]) (by omega) ?_

  refine IEnds.hstore (ESR.h2cAddK (x := 10) (c := 0) (A := rec) (by simp [h10]) (hK 0 (by omega))
    (hW _ (by omega))) (ESR.var (z := ((rec+wd+129 : ℕ) : ℤ)) (by simp [h10])) (by omega) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hstore (ESR.h2cAddK (x := 10) (c := 1) (A := rec) (by simp [h10]) (hK 1 (by omega))
    (hW _ (by omega))) (ESR.var (z := (fr : ℤ)) (by simp [h2])) (by omega) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (ESR.h2cLdK (x := 3) (c := 6) (A := rj) (by simp [h3]) (hK 6 (by omega)) (by omega) hsw
    (by mlk) (by (repeat' apply Set.mem_insert_of_mem); exact l6)) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hstore (ESR.h2cAddK (x := 10) (c := 2) (A := rec) (by simp [h10]) (hK 2 (by omega))
    (hW _ (by omega))) (ESR.var (z := wv) (by simp [h2])) (by omega) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hstore (ESR.h2cAddK (x := 10) (c := 3) (A := rec) (by simp [h10]) (hK 3 (by omega))
    (hW _ (by omega))) (ESR.var (z := (tot : ℤ)) (by simp [h6])) (by omega) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (ESR.h2cLdK (x := 3) (c := 8) (A := rj) (by simp [h3]) (hK 8 (by omega)) (by omega) hsw
    (by mlk) (by (repeat' apply Set.mem_insert_of_mem); exact l8)) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hstore (ESR.h2cAddK (x := 10) (c := 4) (A := rec) (by simp [h10]) (hK 4 (by omega))
    (hW _ (by omega))) (ESR.var (z := bs) (by simp [h2])) (by omega) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (ESR.h2cLdK (x := 3) (c := 9) (A := rj) (by simp [h3]) (hK 9 (by omega)) (by omega) hsw
    (by mlk) (by (repeat' apply Set.mem_insert_of_mem); exact l9)) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hstore (ESR.h2cAddK (x := 10) (c := 5) (A := rec) (by simp [h10]) (hK 5 (by omega))
    (hW _ (by omega))) (ESR.var (z := hi) (by simp [h2])) (by omega) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (ESR.h2cLdK (x := 3) (c := 10) (A := rj) (by simp [h3]) (hK 10 (by omega)) (by omega) hsw
    (by mlk) (by (repeat' apply Set.mem_insert_of_mem); exact l10)) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hstore (ESR.h2cAddK (x := 10) (c := 6) (A := rec) (by simp [h10]) (hK 6 (by omega))
    (hW _ (by omega))) (ESR.var (z := stg) (by simp [h2])) (by omega) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hstore (ESR.h2cAddK (x := 10) (c := 7) (A := rec) (by simp [h10]) (hK 7 (by omega))
    (hW _ (by omega))) (ESR.var (z := (wd : ℤ)) (by simp [h9])) (by omega) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (ESR.h2cLdK (x := 3) (c := 5) (A := rj) (by simp [h3]) (hK 5 (by omega)) (by omega) hsw
    (by mlk) (by (repeat' apply Set.mem_insert_of_mem); exact l5)) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hstore (ESR.h2cAddK (x := 10) (c := 8) (A := rec) (by simp [h10]) (hK 8 (by omega))
    (hW _ (by omega))) (ESR.var (z := spc) (by simp [h2])) (by omega) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (z := ((20*tot : ℕ) : ℤ)) (ESR.mulN (ESR.const (hK 20 (by omega))) (ESR.var (by simp [h6]))
    (hW _ (by omega))) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (z := ((20*tot+(rec+wd+129) : ℕ) : ℤ)) (ESR.addN (ESR.var (by simp)) (ESR.var (by simp))
    (hW _ (by omega))) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (z := ((20*tot+(rec+wd+129)+9 : ℕ) : ℤ)) (ESR.addN (ESR.var (by simp))
    (ESR.const (hK 9 (by omega))) (hW _ (by omega))) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (z := ((20*tot+(rec+wd+129)+9-128 : ℕ) : ℤ)) (ESR.subN (ESR.var (by simp))
    (ESR.const (hK 128 (by omega))) (by omega) (hW _ (by omega))) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hstore (ESR.h2cAddK (x := 10) (c := 9) (A := rec) (by simp [h10]) (hK 9 (by omega))
    (hW _ (by omega))) (ESR.var (z := ((20*tot+(rec+wd+129)+9-128 : ℕ) : ℤ)) (by simp [h10])) (by omega) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset_last (z := (rec : ℤ)) (ESR.h2cAddK (x := 10) (c := 0) (A := rec) (by simp [h10])
    (hK 0 (by omega)) (hW _ (by omega))) (by simp [Expr.cost]) ?_
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun w hw => ?_, fun c hc => ?_, fun z hz => ?_⟩
  all_goals first
    | (simp [Function.update_apply]; done)
    | skip
  · simp only [Function.update_apply]
    split_ifs <;> first | omega | rfl
  · interval_cases c <;> simp
  · (repeat' apply Set.mem_insert_of_mem); exact hz

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrEmitHeaderRun` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`, EC (header): the whole run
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

/-- The postcondition of the header program on raw words. -/
def H2cehOut (mem : ℕ → ℤ) (L : Set ℤ) (fr tot wd : ℕ) (A B Q O Z : ℕ → ℤ)
    (wv bs hi stg spc : ℤ) (σ' : State) (L' : Set ℤ) : Prop :=
  σ'.loc 0 = ((fr+4*tot : ℕ) : ℤ) ∧
  (∀ j < tot, σ'.mem (fr+4*j) = A j ∧ σ'.mem (fr+4*j+1) = B j ∧ σ'.mem (fr+4*j+2) = Q j ∧
    σ'.mem (fr+4*j+3) = O j) ∧
  σ'.mem (fr+4*tot) = ((fr+4*tot+wd+129 : ℕ) : ℤ) ∧ σ'.mem (fr+4*tot+1) = fr ∧
  σ'.mem (fr+4*tot+2) = wv ∧ σ'.mem (fr+4*tot+3) = tot ∧ σ'.mem (fr+4*tot+4) = bs ∧
  σ'.mem (fr+4*tot+5) = hi ∧ σ'.mem (fr+4*tot+6) = stg ∧ σ'.mem (fr+4*tot+7) = wd ∧
  σ'.mem (fr+4*tot+8) = spc ∧
  σ'.mem (fr+4*tot+9) = ((20*tot+(fr+4*tot+wd+129)+9-128 : ℕ) : ℤ) ∧
  (∀ c < wd, σ'.mem (fr+4*tot+10+c) = Z c) ∧ (∀ w, w < fr → σ'.mem w = mem w) ∧
  (∀ c < 4*tot, ((fr+c : ℕ) : ℤ) ∈ L') ∧ (∀ c < 10+wd, ((fr+4*tot+c : ℕ) : ℤ) ∈ L') ∧ L ⊆ L'

theorem h2q3ceh_run_iends {σ : State} {L : Set ℤ} {r fr rj ap bp lt zt tot wd : ℕ}
    {A B Q O Z : ℕ → ℤ} {wv bs hi stg spc : ℤ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hsp : 130 ≤ lim.space)
    (h1 : σ.loc 1 = r) (h2 : σ.loc 2 = fr)
    (m1 : σ.mem (r+1) = rj) (m2 : σ.mem (r+2) = ap) (m3 : σ.mem (r+3) = bp)
    (m6 : σ.mem (rj+7) = tot) (m7 : σ.mem (rj+3) = lt) (m8 : σ.mem (rj+4) = zt)
    (m9 : σ.mem (rj+11) = wd) (mw : σ.mem (rj+6) = wv) (mb : σ.mem (rj+8) = bs)
    (mh : σ.mem (rj+9) = hi) (ms : σ.mem (rj+10) = stg) (mp : σ.mem (rj+5) = spc)
    (l1 : ((r+1 : ℕ) : ℤ) ∈ L) (l2 : ((r+2 : ℕ) : ℤ) ∈ L) (l3 : ((r+3 : ℕ) : ℤ) ∈ L)
    (l6 : ((rj+7 : ℕ) : ℤ) ∈ L) (l7 : ((rj+3 : ℕ) : ℤ) ∈ L) (l8 : ((rj+4 : ℕ) : ℤ) ∈ L)
    (l9 : ((rj+11 : ℕ) : ℤ) ∈ L) (lw : ((rj+6 : ℕ) : ℤ) ∈ L) (lb : ((rj+8 : ℕ) : ℤ) ∈ L)
    (lh : ((rj+9 : ℕ) : ℤ) ∈ L) (ls : ((rj+10 : ℕ) : ℤ) ∈ L) (lp : ((rj+5 : ℕ) : ℤ) ∈ L)
    (hm : ∀ j < tot, σ.mem (ap+j) = A j ∧ σ.mem (bp+j) = B j ∧ σ.mem (lt+2*j) = Q j ∧
      σ.mem (lt+2*j+1) = O j)
    (hl : ∀ j < tot, ((ap+j : ℕ) : ℤ) ∈ L ∧ ((bp+j : ℕ) : ℤ) ∈ L ∧ ((lt+2*j : ℕ) : ℤ) ∈ L ∧
      ((lt+2*j+1 : ℕ) : ℤ) ∈ L)
    (hr : ∀ j < tot, ap+j < fr ∧ bp+j < fr ∧ lt+2*j+1 < fr)
    (hzm : ∀ c < wd, σ.mem (zt+c) = Z c) (hzl : ∀ c < wd, ((zt+c : ℕ) : ℤ) ∈ L)
    (hzr : zt+wd ≤ fr) (hrj : rj+11 < fr) (hrf : r+3 < fr)
    (hbig : 20*tot+(fr+4*tot+wd+129)+9 ≤ lim.space) :
    IEnds lim P d h2q3cehProg σ L (170*tot+80*wd+600)
      (H2cehOut σ.mem L fr tot wd A B Q O Z wv bs hi stg spc) := by
  unfold h2q3cehProg
  refine IEnds.seq 100 (h2q3ceh_pre_iends hsw h1 h2 m1 m2 m3 m6 m7 m8 m9 l1 l2 l3 l6 l7 l8 l9
    (by omega) (by omega) (by omega) hsp) ?_ (by omega)
  rintro σ1 L1 ⟨e1, e2, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩
  subst L1
  refine IEnds.seq (170*tot+50) (h2q3ceh_loop1_iends (A := A) (B := B) (Q := Q) (O := O) hsw hsp g2 g4 g5
    g6 g7 (fun j hj => by rw [e1]; exact hm j hj) hl hr (by omega)) ?_ (by omega)
  rintro σ2 L2 ⟨p1, p2, p3, p4, p5⟩
  refine IEnds.seq (80*wd+50) (h2q3ceh_loop2_iends (Z := Z) hsw hsp (by rw [p1 8 (by omega) (by omega) (by omega) (by omega)]; exact g8)
    (by rw [p1 9 (by omega) (by omega) (by omega) (by omega)]; exact g9)
    (by rw [p1 10 (by omega) (by omega) (by omega) (by omega)]; rw [g10])
    (fun c hc => by rw [p3 _ (Or.inl (by omega)), e1]; exact hzm c hc)
    (fun c hc => p5 (hzl c hc)) (by omega) (by omega)) ?_ (by omega)
  rintro σ3 L3 ⟨q1, q2, q3, q4, q5⟩
  have k2 : σ3.loc 2 = fr := by
    rw [q1 2 (by omega) (by omega), p1 2 (by omega) (by omega) (by omega) (by omega)]; exact g2
  have k3 : σ3.loc 3 = rj := by
    rw [q1 3 (by omega) (by omega), p1 3 (by omega) (by omega) (by omega) (by omega)]; exact g3
  have k6 : σ3.loc 6 = tot := by
    rw [q1 6 (by omega) (by omega), p1 6 (by omega) (by omega) (by omega) (by omega)]; exact g6
  have k9 : σ3.loc 9 = wd := by
    rw [q1 9 (by omega) (by omega), p1 9 (by omega) (by omega) (by omega) (by omega)]; exact g9
  have k10 : σ3.loc 10 = ((fr+4*tot : ℕ) : ℤ) := by
    rw [q1 10 (by omega) (by omega), p1 10 (by omega) (by omega) (by omega) (by omega)]; exact g10
  have kmem : ∀ w, w < fr → σ3.mem w = σ.mem w := fun w hw => by
    rw [q3 w (Or.inl (by omega)), p3 w (Or.inl hw), e1]
  have klive : ∀ y, y ∈ L → y ∈ L3 := fun y hy => q5 (p5 hy)
  refine IEnds.mono (h2q3ceh_rec_iends (rec := fr+4*tot) (wv := wv) (bs := bs) (hi := hi) (stg := stg)
    (spc := spc) hsw hsp k2 k3 k6 k9 k10 (by rw [kmem _ (by omega)]; exact mw)
    (by rw [kmem _ (by omega)]; exact mb) (by rw [kmem _ (by omega)]; exact mh)
    (by rw [kmem _ (by omega)]; exact ms) (by rw [kmem _ (by omega)]; exact mp)
    (klive _ lw) (klive _ lb) (klive _ lh) (klive _ ls) (klive _ lp) (by omega) (by omega)
    (by omega)) (by omega) ?_
  rintro σ4 L4 ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t9', t10, t11, t12⟩
  have hs4 : ∀ w, w < fr+4*tot → σ4.mem w = σ.mem w ∨ True := fun _ _ => Or.inr trivial
  refine ⟨t0, fun j hj => ?_, t1, t2, t3, t4, t5, t6, t7, t8, t9, t9', fun c hc => ?_, fun w hw => ?_,
    fun c hc => ?_, fun c hc => ?_, fun y hy => t12 (klive y hy)⟩
  · obtain ⟨a1, a2, a3, a4⟩ := p2 j hj
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [t10 _ (Or.inl (by omega)), q3 _ (Or.inl (by omega))]; exact a1
    · rw [t10 _ (Or.inl (by omega)), q3 _ (Or.inl (by omega))]; exact a2
    · rw [t10 _ (Or.inl (by omega)), q3 _ (Or.inl (by omega))]; exact a3
    · rw [t10 _ (Or.inl (by omega)), q3 _ (Or.inl (by omega))]; exact a4
  · have := q2 c hc
    rw [t10 _ (Or.inr (by omega))]
    have e : fr+4*tot+10+c = fr+4*tot+10+c := rfl
    exact this
  · rw [t10 w (Or.inl (by omega)), kmem w hw]
  · exact t12 (q5 (p4 c hc))
  · by_cases hc' : c < 10
    · exact t11 c hc'
    · have := q4 (c-10) (by omega)
      have e : fr+4*tot+10+(c-10) = fr+4*tot+c := by omega
      rw [e] at this
      exact t12 this

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrEmitHeaderPost` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`, EC (header): the postcondition
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2q3ceh_span {L : Set ℤ} {a n : ℕ} (h : ∀ c < n, ((a+c : ℕ) : ℤ) ∈ L) :
    oracleLightDenseSpan L a n := by
  intro i h0 hi
  obtain ⟨c, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  have := h c (by exact_mod_cast hi)
  simpa using this

theorem h2q3ceh_seg4 {μ : ℕ → ℤ} {a : ℕ} {w x y z : ℤ} (h1 : μ a = w) (h2 : μ (a+1) = x)
    (h3 : μ (a+2) = y) (h4 : μ (a+3) = z) : Seg μ a [w, x, y, z] := by
  intro i hi
  simp only [List.length_cons, List.length_nil] at hi
  interval_cases i <;> simpa

theorem h2q3ceh_seg10 {μ : ℕ → ℤ} {a : ℕ} {l : List ℤ} (hl : l.length = 10)
    (h : ∀ i (hi : i < 10), μ (a+i) = l[i]'(by omega)) : Seg μ a l := by
  intro i hi
  exact h i (by omega)

/-- The header output is the `H2Q3CEC` postcondition. -/
theorem h2q3ceh_post {W : ℕ} {R gC : List ℕ → ℕ} {M : H2MMenu} {ps : PlanStage} {lim : Limits}
    {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
    {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} {r fr rj frj ap bp : ℕ} {J : H2Q3CJW x hp} {aP bP : ℕ → ℕ}
    (hfrj : frj ≤ r) (hrf : r+4 ≤ fr)
    (hJ : J.At W R gC M ps lim hn source plan b hb mem live rj frj)
    (hA : H2Q3CAPanels J.T mem live ap r aP) (hB : H2Q3CBPanels J.T mem live bp r bP)
    {out : State} {live' : Set ℤ}
    (hout : H2cehOut mem live fr J.T.total J.T.width (fun j => (aP j : ℤ)) (fun j => (bP j : ℤ))
      (fun j => (J.qPtr j : ℤ)) (fun j => (J.oPtr j : ℤ)) (fun c => (J.zl c : ℤ)) (J.T.w : ℤ)
      (J.T.base : ℤ) (J.T.hi : ℤ) (J.T.stage : ℤ) (J.spc : ℤ) out live') :
    H2Q3CEC W R gC M ps lim x hp hn source plan b hb out.mem live' (fr+4*J.T.total)
      (fr+4*J.T.total+J.T.width+129) := by
  obtain ⟨o0, osrc, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, ofold, ofr, olsrc, olrec, osub⟩ := hout
  have hSame : ∀ z < frj, out.mem z = mem z := fun z hz => ofr z (by omega)
  have hJ' := h2q3ce_at_frame hJ hSame osub
  obtain ⟨-, -, -, hrj12, -, hPlan, hComp, hLists, hPure, hLay, -⟩ := id hJ'
  obtain ⟨hlt1, hlt2, hltj, hzt, hFold, hspc, hspcS, hspcSeg⟩ := hLists
  have hlo : J.T.lo = 128 := hComp.2.2.1
  obtain ⟨hAt, hAs, hAj⟩ := hA
  obtain ⟨hBt, hBs, hBj⟩ := hB
  refine ⟨J, rj, frj, ?_, hJ', ?_, ?_, ?_⟩
  · exact le_trans hfrj (le_trans (by omega : r ≤ fr) (Nat.le_add_right _ _))
  · refine ⟨fr, J.spc, aP, bP, J.qPtr, J.oPtr, ?_, ?_, by omega, rfl, ?_, hPure, hspcSeg,
      by simp only [h2q3ceTiles]; omega, hspcS, fun j hj => (hComp.1 ⟨j, hj⟩).2.2.1, ?_, by simp only [h2q3ceTiles]; omega, ?_, ?_⟩
    · intro i hi
      simp only [List.length_cons, List.length_nil] at hi
      interval_cases i
      · simpa [h2q3ceTiles] using c0
      · simpa [h2q3ceTiles] using c1
      · simpa [h2q3ceTiles] using c2
      · simpa [h2q3ceTiles] using c3
      · simpa [h2q3ceTiles] using c4
      · simpa [h2q3ceTiles] using c5
      · simpa [h2q3ceTiles] using c6
      · simpa [h2q3ceTiles] using c7
      · simpa [h2q3ceTiles] using c8
      · have : 20*J.T.total+(fr+4*J.T.total+J.T.width+129)+9-128 =
          fr+4*J.T.total+J.T.width+129+9+20*J.T.total-J.T.lo := by omega
        simpa [h2q3ceTiles, this] using c9
    · exact h2q3ceh_span (L := live') (a := fr+4*J.T.total) (n := 10) fun c hc => olrec c (by omega)
    · simp [h2q3ceTiles, hlo]; omega
    · intro j hj
      obtain ⟨s1, s2, s3, s4⟩ := osrc j hj
      exact h2q3ceh_seg4 s1 s2 s3 s4
    · exact h2q3ceh_span (L := live') (a := fr) (n := 4*J.T.total) fun c hc => olsrc c hc
    · intro j hj
      dsimp only
      obtain ⟨-, a2, a3, a4⟩ := hAj j hj
      obtain ⟨-, b2, b3, b4⟩ := hBj j hj
      obtain ⟨-, b2', b3', b4', b5', b6'⟩ := hltj j hj
      refine ⟨fun u c => ?_, fun c v => ?_, b2', le_trans a2 (by omega), le_trans b2 (by omega), le_trans b3' (by omega),
        le_trans b5' (by omega),
        h2q3_dense_mono osub a3, h2q3_dense_mono osub b3, b4', b6'⟩
      · have h1 : aP j + h2QDenseIndex u c < r :=
          lt_of_lt_of_le (Nat.add_lt_add_left (H2QS.h2qs_dense_lt u c) _) a2
        rw [ofr _ (by omega)]; exact a4 u c
      · have h1 : bP j + h2QDenseIndex c v < r :=
          lt_of_lt_of_le (Nat.add_lt_add_left (H2QS.h2qs_dense_lt c v) _) b2
        rw [ofr _ (by omega)]; exact b4 c v
  · omega
  · refine ⟨h2q3ceh_span (L := live') (a := fr+4*J.T.total+10) (n := J.T.width) fun c hc => ?_, fun c hc => ?_⟩
    · have := olrec (10+c) (by omega)
      have e : fr+4*J.T.total+(10+c) = fr+4*J.T.total+10+c := by omega
      rw [e] at this; exact this
    · rw [ofold c hc]

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrEmitBpanPost` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`, EB (`B` panels): the postcondition
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2ceb_val_eq (mem : ℕ → ℤ) {Dc cb C keys vp c v : ℕ} (hC : 1 ≤ C) :
    h2cebVal mem Dc (h2cebClamp cb C Dc) keys vp c v =
      if c < keys ∧ cb*C+v < Dc then mem (vp+c*Dc+(cb*C+v)) else 0 := by
  unfold h2cebVal h2cebClamp
  by_cases h : cb < Dc
  · simp [h]
  · have : Dc ≤ cb*C := le_trans (not_lt.1 h) (Nat.le_mul_of_pos_right _ hC)
    have h1 : ¬ (Dc+v < Dc) := by omega
    have h2 : ¬ (cb*C+v < Dc) := by omega
    simp [h, h1, h2]

theorem h2ceb_apanels_frame {T : H2QTiles} {mem mem' : ℕ → ℤ} {live live' : Set ℤ} {ap r r' : ℕ}
    {aP : ℕ → ℕ} (hA : H2Q3CAPanels T mem live ap r aP) (hrr : r ≤ r')
    (hSame : ∀ z < r, mem' z = mem z) (hLive : live ⊆ live') :
    H2Q3CAPanels T mem' live' ap r' aP := by
  obtain ⟨hAt, hAs, hAj⟩ := hA
  refine ⟨by omega, h2q3_dense_mono hLive hAs, fun j hj => ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := hAj j hj
  refine ⟨by rw [hSame _ (by omega)]; exact a1, by omega, h2q3_dense_mono hLive a3, fun u c => ?_⟩
  have h1 : aP j + h2QDenseIndex u c < r :=
    lt_of_lt_of_le (Nat.add_lt_add_left (H2QS.h2qs_dense_lt u c) _) a2
  rw [hSame _ h1]; exact a4 u c

theorem h2ceb_idx_split {Ii C idx : ℕ} (hC : 1 ≤ C) (h : idx < Ii*C) :
    ∃ c < Ii, ∃ v < C, idx = c*C+v := by
  refine ⟨idx / C, ?_, idx % C, Nat.mod_lt _ hC, ?_⟩
  · exact (Nat.div_lt_iff_lt_mul hC).2 h
  · have := Nat.div_add_mod idx C
    rw [Nat.mul_comm] at this; omega

/-- The program's output is the `H2Q3CEB` postcondition. -/
theorem h2ceb_post {W : ℕ} {R gC : List ℕ → ℕ} {M : H2MMenu} {ps : PlanStage} {lim : Limits}
    {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
    {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} {r fr rj frj ap : ℕ} {J : H2Q3CJW x hp} {aP : ℕ → ℕ}
    (hfrj : frj ≤ r) (hrf : r+3 ≤ fr)
    (hJ : J.At W R gC M ps lim hn source plan b hb mem live rj frj)
    (hA : H2Q3CAPanels J.T mem live ap r aP) {out : State} {live' : Set ℤ}
    (hout : H2cebOut mem live fr J.T.total rj ap J.I.D.cols J.cb (h2cebDep J) (h2cebInn J)
      (h2cebCol J) (h2cebKF J) (h2cebVF J) out live') :
    H2Q3CEB W R gC M ps lim x hp hn source plan b hb out.mem live'
      (fr+J.T.total+h2cebS (h2cebInn J) (h2cebCol J) (h2cebDep J) J.T.total)
      (fr+J.T.total+h2cebS (h2cebInn J) (h2cebCol J) (h2cebDep J) J.T.total+4) := by
  obtain ⟨o0, otab, ofill, o1, o2, o3, o4, ofr, ol1, ol2, ol3, osub⟩ := hout
  simp only [h2cebInn, h2cebCol, h2cebDep] at ofill ol2
  have hSame : ∀ z < frj, out.mem z = mem z := fun z hz => ofr z (by omega)
  have hJ' := h2q3ce_at_frame hJ hSame osub
  have hJ0 := hJ
  obtain ⟨-, -, -, -, -, -, hComp, -⟩ := hJ0
  have hrr : r ≤ fr+J.T.total+h2cebS (h2cebInn J) (h2cebCol J) (h2cebDep J) J.T.total := by omega
  have hA' := h2ceb_apanels_frame hA hrr (fun z hz => ofr z (by omega)) osub
  refine ⟨J, rj, frj, ap, fr, aP, fun j => fr+J.T.total+h2cebS (h2cebInn J) (h2cebCol J) (h2cebDep J) j,
    ?_, ?_, by omega, le_rfl, hJ', hA', ?_⟩
  · exact h2q3ceh_seg4 o1 o2 o3 o4
  · exact h2q3ceh_span (L := live') (a := fr+J.T.total+h2cebS (h2cebInn J) (h2cebCol J) (h2cebDep J) J.T.total)
      (n := 4) fun c hc => ol3 c hc
  · refine ⟨by omega, h2q3ceh_span (L := live') (a := fr) (n := J.T.total) fun c hc => ol1 c hc, fun j hj => ?_⟩
    have hS1 := h2cebS_mono (h2cebInn J) (h2cebCol J) (h2cebDep J) (show j+1 ≤ J.T.total from hj)
    rw [h2cebS_succ] at hS1
    have hsz : ((J.T.jobs j).p.inner*(J.T.jobs j).p.cols)^(J.T.jobs j).p.depth =
        h2cebSz (h2cebInn J) (h2cebCol J) (h2cebDep J) j := mul_pow _ _ _
    have hCpos : 1 ≤ (J.T.jobs j).p.cols^(J.T.jobs j).p.depth :=
      Nat.one_le_pow _ _ (J.T.jobs j).h.cols
    refine ⟨otab j hj, by dsimp only; rw [hsz]; omega, ?_, fun c v => ?_⟩
    · have hspan := h2q3ceh_span (L := live') (a := fr+J.T.total+h2cebS (h2cebInn J) (h2cebCol J) (h2cebDep J) j)
        (n := ((J.T.jobs j).p.inner*(J.T.jobs j).p.cols)^(J.T.jobs j).p.depth) fun idx hidx => by
        rw [hsz] at hidx
        obtain ⟨c, hc, v, hv, rfl⟩ := h2ceb_idx_split hCpos hidx
        have := ol2 j hj c hc v hv
        simpa [Nat.add_assoc] using this
      simpa using hspan
    · have hci := (finFunctionFinEquiv c).isLt
      have hvi := (finFunctionFinEquiv v).isLt
      have hf := ofill j hj _ hci _ hvi
      obtain ⟨-, -, -, -, -, hB⟩ := hComp.1 ⟨j, hj⟩
      have hkF : h2cebKF J j = J.I.O.keys (J.I.gs (J.sOf ⟨j, hj⟩)) := by simp [h2cebKF, hj]
      have hvF : h2cebVF J j = J.I.valPtr (J.sOf ⟨j, hj⟩) := by simp [h2cebVF, hj]
      rw [hB c v]
      show out.mem (fr+J.T.total+h2cebS (h2cebInn J) (h2cebCol J) (h2cebDep J) j +
        ((finFunctionFinEquiv c).val*(J.T.jobs j).p.cols^(J.T.jobs j).p.depth+(finFunctionFinEquiv v).val)) = _
      rw [← Nat.add_assoc]
      rw [hf]
      rw [h2ceb_val_eq mem hCpos, hkF, hvF]

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrCostTiles` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' cost: per-job bounds for `h2Q3C_cost`

For one job of shape `(i, k, j, rank)` at depth `d = log_k keys+1`:
* `h2q3cc_job`: descriptor, panels `(ik)^d+(kj)^d`, runtime core fuel, arena span and descriptor
  time are at most `c·coeff(d)·k^W·keys^W` (`productCoreFuel_logRate`, `l2wa_span_le`);
* `h2q3cc_bits_le`: the division table's `bits ≤ w` (its top entry `divisor·2^(bits-1)` is a word).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem h2q3cc_divTable_mem (d k : ℕ) : d*2^k ∈ wordDivisionTable d (k+1) := by
  induction k generalizing d with
  | zero => simp [wordDivisionTable]
  | succ k ih =>
    rw [wordDivisionTable]
    refine List.mem_append_left _ ?_
    have := ih (2*d)
    rwa [show 2*d*2^k = d*2^(k+1) by ring] at this

/-- The division table's width is at most the word size. -/
theorem h2q3cc_bits_le {w : ℕ} (d : SelectorTileBatchReadDivisor w) : d.bits ≤ w := by
  rcases Nat.eq_zero_or_pos d.bits with h | h
  · omega
  have hmem := h2q3cc_divTable_mem d.divisor (d.bits-1)
  rw [show d.bits-1+1 = d.bits by omega] at hmem
  have h1 := d.tableFit _ hmem
  have h2 : 2^(d.bits-1) ≤ d.divisor*2^(d.bits-1) := Nat.le_mul_of_pos_left _ d.divisorPos
  have h3 : d.divisor*2^(d.bits-1) < 2^(w-1) := by exact_mod_cast h1
  have h4 : 2^(d.bits-1) < 2^(w-1) := lt_of_le_of_lt h2 h3
  have := (Nat.pow_lt_pow_iff_right (by norm_num)).1 h4
  omega

theorem h2q3cc_coeff_ge (i k j rank extra d : ℕ) :
    d+1 ≤ selectorArenaPreparedMachineCoeff i k j rank extra d := by
  unfold selectorArenaPreparedMachineCoeff
  have : d ≤ d*(94*i*k+60*i+105) := Nat.le_mul_of_pos_right _ (by omega)
  omega

theorem h2q3cc_coefLen {w : ℕ} (J : SelectorTileScheduledJob w) :
    (J.p.coefficientWords J.F).length =
      J.p.rank*(J.p.rows*J.p.inner)+J.p.rank*(J.p.inner*J.p.cols)+J.p.rows*J.p.cols*J.p.rank := by
  simp only [SelectorTileArena.coefficientWords,List.length_append,selectorArenaCoeffWords_length,
    SelectorTileArena.leftWidth,SelectorTileArena.rightWidth,SelectorTileArena.outWidth]

/-- The per-entry constant of the descriptor time. -/
def h2q3ccDescC (i k j rank : ℕ) : ℕ :=
  1300+selectorArenaMetadataTime+selectorJobDispatchRowTime+9*(rank*(i*k)+rank*(k*j)+i*j*rank)

/-- The per-job work besides the counts: descriptor, panels, core fuel, arena and descriptor
time. -/
def h2q3ccJobX {w : ℕ} (J : SelectorTileScheduledJob w) : ℕ :=
  J.descriptorFuel+(J.p.rows*J.p.inner)^J.p.depth+(J.p.inner*J.p.cols)^J.p.depth+
    J.p.runtimeCoreFuel J.h J.F+101+(J.p.endAddress+1-J.p.start)+h2QJobDescTime J

/-- **Per job.** `X ≤ (46+1000(rank+1)²+c)·coeff(d)·k^W·keys^W`. -/
theorem h2q3cc_job {w : ℕ} (J : SelectorTileScheduledJob w) {i k j r keys : ℕ}
    (hi : J.p.rows = i) (hk : J.p.inner = k) (hj : J.p.cols = j) (hr : J.p.rank = r)
    (hkeys : 0 < keys) (hk1 : 1 < k) (hd : J.p.depth = (Nat.log k keys).succ)
    (hL : i*k ≤ r) (hR : k*j ≤ r) (hO : i*j ≤ r) {W : ℝ} (hW : 0 ≤ W)
    (hRank : (r : ℝ) ≤ (k : ℝ)^W) :
    ((h2q3ccJobX J : ℕ) : ℝ) ≤
      ((46+1000*(r+1)^2+h2q3ccDescC i k j r : ℕ) : ℝ)*
        (selectorArenaPreparedMachineCoeff i k j r (selectorHighProductExtra i k j r 0)
          (Nat.log k keys).succ : ℝ)*(k : ℝ)^W*(keys : ℝ)^W := by
  set d := (Nat.log k keys).succ with hdd
  set cf := selectorArenaPreparedMachineCoeff i k j r (selectorHighProductExtra i k j r 0) d
  have hP : (k : ℝ)^W*(keys : ℝ)^W ≥ 1 := by
    have h1 : (1 : ℝ) ≤ (k : ℝ)^W := Real.one_le_rpow (by exact_mod_cast hk1.le) hW
    have h2 : (1 : ℝ) ≤ (keys : ℝ)^W := Real.one_le_rpow (by exact_mod_cast hkeys) hW
    nlinarith
  -- core part
  have hcore := J.productCoreFuel_logRate ((J.p.rows*J.p.inner)^J.p.depth)
    ((J.p.inner*J.p.cols)^J.p.depth) W (by rw [hd, hk]) hkeys
    (by rw [hi,hk,hr]; exact hL) (by rw [hk,hj,hr]; exact hR) (by rw [hi,hj,hr]; exact hO) hW
    (by rw [hr,hk]; exact hRank)
    (by rw [mul_pow]; omega)
    (by rw [mul_pow]; omega)
  rw [hi,hk,hj,hr,hd] at hcore
  -- arena span
  have hi0 : 0 < i := hi ▸ J.h.rows
  have hr1 : 1 ≤ r := le_trans (Nat.mul_pos hi0 (by omega)) hL
  have hSpan := l2wa_span_le J.p
    (by simp only [SelectorTileArena.leftWidth]; rw [hi,hk,hr]; exact hL)
    (by simp only [SelectorTileArena.rightWidth]; rw [hk,hj,hr]; exact hR)
    (by simp only [SelectorTileArena.outWidth]; rw [hi,hj,hr]; exact hO)
    (by rw [hr]; exact hr1)
  rw [hr,hd] at hSpan
  have hrd : ((r^d : ℕ) : ℝ) ≤ (k : ℝ)^W*(keys : ℝ)^W := h2q3cc_pow_le hk1 hkeys hW hRank
  have hcf : ((d+1 : ℕ) : ℝ) ≤ (cf : ℝ) := by exact_mod_cast h2q3cc_coeff_ge _ _ _ _ _ d
  have hspanR : (((J.p.endAddress+1-J.p.start : ℕ)) : ℝ) ≤
      ((1000*(r+1)^2 : ℕ) : ℝ)*((cf : ℝ)*((k : ℝ)^W*(keys : ℝ)^W)) := by
    have h1 : (((J.p.endAddress+1-J.p.start : ℕ)) : ℝ) ≤ ((1000*(r+1)^2 : ℕ) : ℝ)*(((d+1 : ℕ) : ℝ)*((r^d : ℕ) : ℝ)) := by
      exact_mod_cast hSpan
    refine h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul hcf hrd (by positivity) (by positivity))
      (by positivity))
  -- descriptor time
  have hdesc : h2QJobDescTime J ≤ h2q3ccDescC i k j r*(d+1) := by
    unfold h2QJobDescTime selectorArenaShapeTime h2q3ccDescC
    rw [h2q3cc_coefLen, hi, hk, hj, hr, hd]
    set Q := 9*(r*(i*k)+r*(k*j)+i*j*r)
    set C := 1300+selectorArenaMetadataTime+selectorJobDispatchRowTime+Q
    have h2 : 1300*d ≤ C*d := Nat.mul_le_mul_right d (by omega)
    have h3 : C*(d+1) = C*d+C := by ring
    omega
  have hdescR : ((h2QJobDescTime J : ℕ) : ℝ) ≤
      ((h2q3ccDescC i k j r : ℕ) : ℝ)*((cf : ℝ)*((k : ℝ)^W*(keys : ℝ)^W)) := by
    have h1 : ((h2QJobDescTime J : ℕ) : ℝ) ≤ ((h2q3ccDescC i k j r : ℕ) : ℝ)*((d+1 : ℕ) : ℝ) := by
      exact_mod_cast hdesc
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have : (0 : ℝ) ≤ cf := by positivity
    nlinarith
  unfold h2q3ccJobX
  have e1 : J.descriptorFuel+(J.p.rows*J.p.inner)^J.p.depth+(J.p.inner*J.p.cols)^J.p.depth+
      J.p.runtimeCoreFuel J.h J.F+101+(J.p.endAddress+1-J.p.start)+h2QJobDescTime J =
      (J.descriptorFuel+(J.p.rows*J.p.inner)^J.p.depth+(J.p.inner*J.p.cols)^J.p.depth+
      J.p.runtimeCoreFuel J.h J.F+101)+(J.p.endAddress+1-J.p.start)+h2QJobDescTime J := rfl
  rw [e1, Nat.cast_add, Nat.cast_add]
  have hcore' : ((J.descriptorFuel+(J.p.rows*J.p.inner)^J.p.depth+(J.p.inner*J.p.cols)^J.p.depth+
      J.p.runtimeCoreFuel J.h J.F+101 : ℕ) : ℝ) ≤ 46*(cf : ℝ)*(k : ℝ)^W*(keys : ℝ)^W := by
    simpa only [hi,hk,hj,hr,hd] using hcore
  push_cast at hspanR hdescR hcore' ⊢
  nlinarith

/-! ## Per-job pieces of the four clocks -/

theorem h2q3cc_X_ge {w : ℕ} (J : SelectorTileScheduledJob w) :
    J.p.runtimeCoreFuel J.h J.F+1101 ≤ h2q3ccJobX J ∧ h2QJobDescTime J ≤ h2q3ccJobX J ∧
      J.p.endAddress+1-J.p.start ≤ h2q3ccJobX J ∧ 1 ≤ h2q3ccJobX J := by
  unfold h2q3ccJobX h2QJobDescTime
  omega

theorem h2q3cc_charge_le {w : ℕ} (J : SelectorTileScheduledJob w) :
    selectorBatchDispatchCharge J.b.count J.fuel ≤ h2q3ccJobX J+(16*w+52)*J.b.count := by
  have hb := h2q3cc_bits_le J.d
  have hm : (16*J.d.bits+52)*J.b.count ≤ (16*w+52)*J.b.count := Nat.mul_le_mul_right _ (by omega)
  have hX := (h2q3cc_X_ge J).1
  unfold selectorBatchDispatchCharge SelectorTileScheduledJob.fuel
  split_ifs <;> omega

theorem h2q3cc_cells_le {w : ℕ} (J : SelectorTileScheduledJob w) :
    h2Q3CJobCells J ≤ h2q3ccJobX J+8*J.b.count+(w+64) := by
  have hb := h2q3cc_bits_le J.d
  have hX := (h2q3cc_X_ge J).2.2.1
  unfold h2Q3CJobCells
  omega

theorem h2q3cc_dense_le {w : ℕ} (J : SelectorTileScheduledJob w) :
    (J.p.rows*J.p.inner)^J.p.depth+(J.p.inner*J.p.cols)^J.p.depth+2*J.b.count+20 ≤
      h2q3ccJobX J+2*J.b.count+0 := by
  unfold h2q3ccJobX
  omega

theorem h2q3cc_sum3 (n : ℕ) (f X C : ℕ → ℕ) (a b : ℕ) (h : ∀ j < n, f j ≤ X j+a*C j+b) :
    ∑ j ∈ Finset.range n, f j ≤
      ∑ j ∈ Finset.range n, X j+a*∑ j ∈ Finset.range n, C j+b*n := by
  calc ∑ j ∈ Finset.range n, f j ≤ ∑ j ∈ Finset.range n, (X j+a*C j+b) :=
        Finset.sum_le_sum fun j hj => h j (Finset.mem_range.1 hj)
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
        simp [mul_comm]

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrCostMain` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' cost: `h2Q3C_cost`

Every job `j` of group `g` (entry `π`) has work `X_j ≤ fuel_g := ⌊F_π·Dm^δ·keys^W⌋`
(`h2q3cc_job`, the machine coefficient `≤ A_π·Dm^δ`), so `S = Σ_j X_j ≤ K₁·base`
(`h2q3c_denseBase`, `tiles_g = #{j | grpOf j = g}` from `H2Q3CJobs`). With
`cnt = Σ_j count_j = Σ_z |route z| ≤ ⌈rowC⌉·base`, `total ≤ S` and `w ≤ W·(log₂ n+2)`, every clock is
at most `200·Q+10` with `Q = S+(w+1)·(cnt+total+1) ≤ K'·(log₂ n+2)·base ≤ K'·K_L·env`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem h2q3cc_base_ge_one {N : ℕ} {x : OracleInst} [NeZero x.p]
    (hR : h2Regular N (foldedScratchOracleTask.pars x)) :
    1 ≤ h2q3ccBase (foldedScratchOracleTask.pars x) := by
  obtain ⟨hn2,-,-,hφ,-⟩ := h2q3cc_reg hR
  have hnx : parN (foldedScratchOracleTask.pars x) = x.n := rfl
  have hE := savedHighSparseRowsExponent_le_read _ hφ
  have hb : fullFoldWitnessBlockExponent < 1 := by unfold fullFoldWitnessBlockExponent; norm_num
  have hnR : (1 : ℝ) ≤ x.n := by exact_mod_cast (show 1 ≤ x.n by omega)
  unfold h2q3ccBase
  rw [hnx]
  have h1 := Real.one_le_rpow hnR (show 0 ≤ savedHighSparsePerTrialReadExponent
    (h2Phase (foldedScratchOracleTask.pars x)) by linarith)
  have h0 : (0 : ℝ) ≤ (x.n : ℝ)^(savedHighProductPerTrialStartupExponent
    (h2Phase (foldedScratchOracleTask.pars x))) := by positivity
  linarith

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- `h2Q3C_cost` with a fifth conjunct: the row blocks times `w+1` (the binary-search factor of
the `A` panels) fit the envelope. -/
theorem h2Q3C_cost5 (M : H2MMenu) (W : ℕ) : ∃ KB : ℕ,
    ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (D : H2ADict x hp) (O : H2MOwner D)
      (T : H2QTiles) (grpOf : Fin T.total → Fin O.groups),
      h2Regular M.N (foldedScratchOracleTask.pars x) → H2MInventory M O →
      H2Q3CJobs M O T grpOf → H2Q3CLay W T x hp →
      7+(∑ j ∈ Finset.range T.total, selectorBatchDispatchCharge (T.jobs j).b.count (T.jobs j).fuel) ≤
        KB*(h2Env (foldedScratchOracleTask.pars x)+1) ∧
      h2QTileTime T ≤ KB*(h2Env (foldedScratchOracleTask.pars x)+1) ∧
      h2QDenseTime T ≤ KB*(h2Env (foldedScratchOracleTask.pars x)+1) ∧
      T.width ≤ KB*(h2Env (foldedScratchOracleTask.pars x)+1) ∧
      (T.w+1)*(∑ j ∈ Finset.range T.total, (T.jobs j).p.rows^(T.jobs j).p.depth) ≤
        KB*(h2Env (foldedScratchOracleTask.pars x)+1) := by
  have hAx : ∀ π : Fin M.entries.length, ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : ℝ) (maxInner : ℕ), 1 ≤ D →
      0 < maxInner → (maxInner : ℝ) ≤ D^(M.entries.get π).base.Z →
      (selectorArenaPreparedMachineCoeff (M.entries.get π).base.i (M.entries.get π).base.k
        (M.entries.get π).base.j (M.entries.get π).base.rank
        (selectorHighProductExtra (M.entries.get π).base.i (M.entries.get π).base.k
          (M.entries.get π).base.j (M.entries.get π).base.rank 0)
        (Nat.log (M.entries.get π).base.k maxInner).succ : ℝ) ≤ C*D^(M.entries.get π).base.δ :=
    fun π => selectorArenaPreparedMachineCoeff_le_rpow _ _ _ _ _ _ _
      (M.entries.get π).base.hk (M.entries.get π).base.hZ (M.entries.get π).base.hδ
  choose A hA0 hA using hAx
  let Fπ : Fin M.entries.length → ℝ := fun π =>
    ((46+1000*((M.entries.get π).base.rank+1)^2+h2q3ccDescC (M.entries.get π).base.i
      (M.entries.get π).base.k (M.entries.get π).base.j (M.entries.get π).base.rank : ℕ) : ℝ)*
      A π*((M.entries.get π).base.k : ℝ)^(M.entries.get π).base.W
  have hFπ0 : ∀ π, 0 ≤ Fπ π := fun π => by have := hA0 π; positivity
  let F : ℕ → ℝ := fun i => if h : i < M.entries.length then Fπ ⟨i,h⟩ else 0
  have hF0 : ∀ i, 0 ≤ F i := by
    intro i; simp only [F]; split_ifs
    · exact hFπ0 _
    · exact le_rfl
  obtain ⟨K1,hK1,hD⟩ := h2q3c_denseBase M F hF0
  obtain ⟨KL,hKL⟩ := h2q3cc_logEnv
  set Kr : ℝ := (⌈M.rowC⌉₊ : ℝ) with hKr
  set K' : ℝ := K1+((W : ℝ)+1)*(Kr+K1+1) with hK'
  refine ⟨⌈200*K'*KL⌉₊+10, fun x _ hp D O T grpOf hReg hInv hJobs hLay => ?_⟩
  obtain ⟨hvalid,hEnt,-⟩ := hInv hReg
  obtain ⟨hShape,hCard,hCnt⟩ := hJobs
  obtain ⟨-,hw,hwidth,-,-,-,-,-,-,-,hreg⟩ := hLay
  set pars := foldedScratchOracleTask.pars x with hpars
  set Dm : ℝ := (2 : ℝ)^(2*mid x hp : ℕ) with hDm
  have hD1 : (1 : ℝ) ≤ Dm := one_le_pow₀ (by norm_num)
  let πg : Fin O.groups → Fin M.entries.length := fun g => ⟨O.entry g, hvalid g⟩
  let fu : Fin O.groups → ℕ := fun g =>
    ⌊Fπ (πg g)*Dm^(M.entries.get (πg g)).base.δ*(O.keys g : ℝ)^(M.entries.get (πg g)).base.W⌋₊
  -- per job: `X_j ≤ fuel_g`
  have hjob : ∀ j : Fin T.total, h2q3ccJobX (T.jobs j) ≤ fu (grpOf j) := by
    intro j
    obtain ⟨a, ha, -, hr, hi, hc, hk, hd⟩ := hShape j
    obtain ⟨t, ht, ti, tk, tj, tr, -, -⟩ := h2q3cc_tile M (πg (grpOf j))
    have hlt : O.entry (grpOf j) < M.tiles.length := (List.getElem?_eq_some_iff.mp ht).1
    have hen : h2Q3CEntry M O (grpOf j) = O.entry (grpOf j) := by
      unfold h2Q3CEntry; simp [hlt]
    rw [hen] at ha
    have hat : a = t := Option.some.inj (ha.symm.trans ht)
    subst hat
    obtain ⟨hkpos, hkcap⟩ := (hEnt (πg (grpOf j))).1 (grpOf j) rfl
    set e := M.entries.get (πg (grpOf j)) with he
    have h1 := h2q3cc_job (T.jobs j) (hr.trans ti) (hi.trans tk) (hc.trans tj) (hk.trans tr)
      hkpos e.base.hk (by rw [hd, tk]) e.base.hLeft e.base.hRight e.base.hOut e.base.hW
      e.base.hRank
    have h2 := hA (πg (grpOf j)) Dm (O.keys (grpOf j)) hD1 hkpos hkcap
    rw [← he] at h2
    apply Nat.le_floor
    refine h1.trans ?_
    have hkW : (0 : ℝ) ≤ (e.base.k : ℝ)^e.base.W := by positivity
    have hkeysW : (0 : ℝ) ≤ (O.keys (grpOf j) : ℝ)^e.base.W := by positivity
    calc _ ≤ ((46+1000*(e.base.rank+1)^2+h2q3ccDescC e.base.i e.base.k e.base.j e.base.rank : ℕ) : ℝ)*
          (A (πg (grpOf j))*Dm^e.base.δ)*(e.base.k : ℝ)^e.base.W*(O.keys (grpOf j) : ℝ)^e.base.W := by
          gcongr
      _ = _ := by simp only [Fπ, ← he]; ring
  -- `S ≤ K₁·base`
  set S := ∑ j ∈ Finset.range T.total, h2q3ccJobX (T.jobs j) with hSdef
  have hS : (S : ℝ) ≤ K1*h2q3ccBase pars := by
    have h1 : S = ∑ j : Fin T.total, h2q3ccJobX (T.jobs j) :=
      (Fin.sum_univ_eq_sum_range (fun j => h2q3ccJobX (T.jobs j)) _).symm
    have h2 : ∑ j : Fin T.total, h2q3ccJobX (T.jobs j) ≤
        ∑ g, (Finset.univ.filter (fun j : Fin T.total => grpOf j = g)).card*fu g := by
      rw [← Finset.sum_fiberwise Finset.univ grpOf]
      refine Finset.sum_le_sum fun g _ => ?_
      calc ∑ j ∈ Finset.univ.filter (fun j : Fin T.total => grpOf j = g), h2q3ccJobX (T.jobs j)
          ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin T.total => grpOf j = g), fu g :=
            Finset.sum_le_sum fun j hj => (Finset.mem_filter.1 hj).2 ▸ hjob j
        _ = _ := by rw [Finset.sum_const, smul_eq_mul]
    have h3 := hD x hp D O (fun g => (Finset.univ.filter (fun j : Fin T.total => grpOf j = g)).card)
      fu hReg hInv (fun g π hπ => by
        have e : πg g = π := Fin.ext hπ
        refine ⟨hCard g (M.entries.get π) (by rw [hπ]; simp), ?_⟩
        have hFe : F π.val = Fπ π := by simp [F, π.isLt]
        rw [hFe]
        have h0 : (0 : ℝ) ≤ Fπ π*Dm^(M.entries.get π).base.δ*
            (O.keys g : ℝ)^(M.entries.get π).base.W :=
          mul_nonneg (mul_nonneg (hFπ0 π) (Real.rpow_nonneg (by positivity) _))
            (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        show ((⌊Fπ (πg g)*Dm^(M.entries.get (πg g)).base.δ*
          (O.keys g : ℝ)^(M.entries.get (πg g)).base.W⌋₊ : ℕ) : ℝ) ≤ _
        rw [e]
        exact Nat.floor_le h0)
    rw [h1]
    exact (Nat.cast_le.2 h2).trans h3
  -- the counts
  set cnt := ∑ j ∈ Finset.range T.total, (T.jobs j).b.count with hcnt
  have hc : (cnt : ℝ) ≤ Kr*h2q3ccBase pars := by
    have := h2q3cc_incBase M O hReg hInv
    rw [← hCnt] at this
    exact this
  have htot : T.total ≤ S := by
    have := Finset.sum_le_sum (s := Finset.range T.total)
      (fun j _ => (h2q3cc_X_ge (T.jobs j)).2.2.2)
    simpa using this
  set w := T.w with hwdef
  -- the four clocks, in `ℕ`
  have hch := h2q3cc_sum3 T.total (fun j => selectorBatchDispatchCharge (T.jobs j).b.count
    (T.jobs j).fuel) (fun j => h2q3ccJobX (T.jobs j)) (fun j => (T.jobs j).b.count) (16*w+52) 0
    (fun j _ => by simpa using h2q3cc_charge_le (T.jobs j))
  have hce := h2q3cc_sum3 T.total (fun j => h2Q3CJobCells (T.jobs j))
    (fun j => h2q3ccJobX (T.jobs j)) (fun j => (T.jobs j).b.count) 8 (w+64)
    (fun j _ => h2q3cc_cells_le (T.jobs j))
  have hde := h2q3cc_sum3 T.total (fun j => h2QJobDescTime (T.jobs j))
    (fun j => h2q3ccJobX (T.jobs j)) (fun j => (T.jobs j).b.count) 0 0
    (fun j _ => by simpa using (h2q3cc_X_ge (T.jobs j)).2.1)
  have hdn := h2q3cc_sum3 T.total (fun j => ((T.jobs j).p.rows*(T.jobs j).p.inner)^(T.jobs j).p.depth+
      ((T.jobs j).p.inner*(T.jobs j).p.cols)^(T.jobs j).p.depth+2*(T.jobs j).b.count+20)
    (fun j => h2q3ccJobX (T.jobs j)) (fun j => (T.jobs j).b.count) 2 0
    (fun j _ => h2q3cc_dense_le (T.jobs j))
  simp only [← hSdef, ← hcnt] at hch hce hde hdn
  have hregion : T.hi-T.lo ≤ 2*cnt+(S+8*cnt+(w+64)*T.total) := by
    refine hreg.trans ?_
    unfold h2Q3CRegion
    rw [hwidth]
    exact Nat.add_le_add_left hce _
  set Q := S+(w+1)*(cnt+T.total+1) with hQ
  have eP : (w+1)*(cnt+T.total+1) = w*cnt+w*T.total+w+cnt+T.total+1 := by ring
  have e1 : (16*w+52)*cnt = 16*(w*cnt)+52*cnt := by ring
  have e2 : (w+64)*T.total = w*T.total+64*T.total := by ring
  have hQ1 : 7+∑ j ∈ Finset.range T.total,
      selectorBatchDispatchCharge (T.jobs j).b.count (T.jobs j).fuel ≤ 200*Q+10 := by omega
  have hQ2 : h2QTileTime T ≤ 200*Q+10 := by
    unfold h2QTileTime; omega
  have hQ3 : h2QDenseTime T ≤ 200*Q+10 := by
    unfold h2QDenseTime
    dsimp only
    omega
  have hQ4 : T.width ≤ 200*Q+10 := by rw [hwidth]; omega
  -- `Q ≤ K'·K_L·env`
  set L := Nat.log 2 (parN pars) with hL
  have hb1 := h2q3cc_base_ge_one hReg
  have hwL : w+1 ≤ (W+1)*(L+2) := by
    have h := hw
    unfold h2WMax at h
    have : (W+1)*(L+2) = W*(Nat.log 2 (parN pars)+2)+(L+2) := by rw [hL]; ring
    omega
  have hwL' : ((w+1 : ℕ) : ℝ) ≤ ((W : ℝ)+1)*((L+2 : ℕ) : ℝ) := by
    have := (Nat.cast_le (α := ℝ)).2 hwL; push_cast at this ⊢; exact this
  have hL1 : (1 : ℝ) ≤ ((L+2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ L+2 by omega)
  have hbase0 := h2q3cc_base_nonneg pars
  have hEnvL := hKL M.N pars hReg
  have hQr : (Q : ℝ) ≤ K'*KL*(h2Env pars : ℝ) := by
    have hsum : ((cnt+T.total+1 : ℕ) : ℝ) ≤ (Kr+K1+1)*h2q3ccBase pars := by
      have := (Nat.cast_le (α := ℝ)).2 htot
      push_cast; nlinarith
    have hprod : (((w+1)*(cnt+T.total+1) : ℕ) : ℝ) ≤
        (((W : ℝ)+1)*((L+2 : ℕ) : ℝ))*((Kr+K1+1)*h2q3ccBase pars) := by
      rw [Nat.cast_mul]
      exact mul_le_mul hwL' hsum (by positivity) (by positivity)
    have hK1L : K1*h2q3ccBase pars ≤ K1*(((L+2 : ℕ) : ℝ)*h2q3ccBase pars) := by
      have : h2q3ccBase pars ≤ ((L+2 : ℕ) : ℝ)*h2q3ccBase pars := by nlinarith
      exact mul_le_mul_of_nonneg_left this hK1
    have hQ' : (Q : ℝ) ≤ K'*(((L+2 : ℕ) : ℝ)*h2q3ccBase pars) := by
      rw [hQ, Nat.cast_add]
      have hW0 : (0 : ℝ) ≤ W := Nat.cast_nonneg _
      have hKr0 : (0 : ℝ) ≤ Kr := Nat.cast_nonneg _
      calc (S : ℝ)+(((w+1)*(cnt+T.total+1) : ℕ) : ℝ)
          ≤ K1*(((L+2 : ℕ) : ℝ)*h2q3ccBase pars)+
            (((W : ℝ)+1)*((L+2 : ℕ) : ℝ))*((Kr+K1+1)*h2q3ccBase pars) := by linarith
        _ = _ := by rw [hK']; ring
    have hK'0 : 0 ≤ K' := by rw [hK']; have : (0 : ℝ) ≤ Kr := Nat.cast_nonneg _; positivity
    calc (Q : ℝ) ≤ K'*(((L+2 : ℕ) : ℝ)*h2q3ccBase pars) := hQ'
      _ ≤ K'*((KL : ℝ)*(h2Env pars : ℝ)) := mul_le_mul_of_nonneg_left hEnvL hK'0
      _ = _ := by ring
  have hfin : 200*Q+10 ≤ (⌈200*K'*KL⌉₊+10)*(h2Env pars+1) := by
    have h1 : ((200*Q+10 : ℕ) : ℝ) ≤ (((⌈200*K'*KL⌉₊+10)*(h2Env pars+1) : ℕ) : ℝ) := by
      push_cast
      have hc := Nat.le_ceil (200*K'*KL)
      have he0 : (0 : ℝ) ≤ (h2Env pars : ℝ) := Nat.cast_nonneg _
      have hc0 : (0 : ℝ) ≤ (⌈200*K'*KL⌉₊ : ℝ) := Nat.cast_nonneg _
      have : 200*(Q : ℝ) ≤ (⌈200*K'*KL⌉₊ : ℝ)*(h2Env pars : ℝ) := by
        calc 200*(Q : ℝ) ≤ 200*K'*KL*(h2Env pars : ℝ) := by linarith
          _ ≤ _ := mul_le_mul_of_nonneg_right hc he0
      nlinarith
    exact_mod_cast h1
  have hinner : ∀ j : Fin T.total, 1 < (T.jobs j).p.inner := by
    intro j
    obtain ⟨a, ha, -, hr, hi, hc, hk, hd⟩ := hShape j
    obtain ⟨t, ht, ti, tk, tj, tr, -, -⟩ := h2q3cc_tile M (πg (grpOf j))
    have hlt : O.entry (grpOf j) < M.tiles.length := (List.getElem?_eq_some_iff.mp ht).1
    have hen : h2Q3CEntry M O (grpOf j) = O.entry (grpOf j) := by
      unfold h2Q3CEntry; simp [hlt]
    rw [hen] at ha
    have hat : a = t := Option.some.inj (ha.symm.trans ht)
    subst hat
    rw [hi, tk]
    exact (M.entries.get (πg (grpOf j))).base.hk
  have hRs : ∑ j ∈ Finset.range T.total, (T.jobs j).p.rows^(T.jobs j).p.depth ≤ S := by
    refine Finset.sum_le_sum fun j hj => ?_
    have hi : 1 < (T.jobs j).p.inner := hinner ⟨j, Finset.mem_range.1 hj⟩
    have : (T.jobs j).p.rows^(T.jobs j).p.depth ≤
        ((T.jobs j).p.rows*(T.jobs j).p.inner)^(T.jobs j).p.depth :=
      Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ (by omega)) _
    unfold h2q3ccJobX
    omega
  have h5 : (T.w+1)*(∑ j ∈ Finset.range T.total, (T.jobs j).p.rows^(T.jobs j).p.depth) ≤
      (⌈200*K'*KL⌉₊+10)*(h2Env pars+1) := by
    have hle : (T.w+1)*(∑ j ∈ Finset.range T.total, (T.jobs j).p.rows^(T.jobs j).p.depth) ≤
        (w+1)*S := Nat.mul_le_mul_left _ hRs
    have hK'0 : 0 ≤ K' := by rw [hK']; have : (0 : ℝ) ≤ Kr := Nat.cast_nonneg _; positivity
    have hr : (((w+1)*S : ℕ) : ℝ) ≤ K'*KL*(h2Env pars : ℝ) := by
      rw [Nat.cast_mul]
      have hW1 : (0 : ℝ) ≤ (W : ℝ)+1 := by positivity
      calc ((w+1 : ℕ) : ℝ)*(S : ℝ) ≤ (((W : ℝ)+1)*((L+2 : ℕ) : ℝ))*(K1*h2q3ccBase pars) :=
            mul_le_mul hwL' hS (Nat.cast_nonneg _) (by positivity)
        _ = (((W : ℝ)+1)*K1)*(((L+2 : ℕ) : ℝ)*h2q3ccBase pars) := by ring
        _ ≤ K'*((KL : ℝ)*(h2Env pars : ℝ)) := by
            refine mul_le_mul ?_ hEnvL (by positivity) hK'0
            rw [hK']
            have : (0 : ℝ) ≤ Kr := Nat.cast_nonneg _
            nlinarith [mul_nonneg hW1 this, mul_nonneg hW1 hK1]
        _ = _ := by ring
    have h1 : (((w+1)*S : ℕ) : ℝ) ≤ (((⌈200*K'*KL⌉₊+10)*(h2Env pars+1) : ℕ) : ℝ) := by
      push_cast
      have hc := Nat.le_ceil (200*K'*KL)
      have he0 : (0 : ℝ) ≤ (h2Env pars : ℝ) := Nat.cast_nonneg _
      have hc0 : (0 : ℝ) ≤ (⌈200*K'*KL⌉₊ : ℝ) := Nat.cast_nonneg _
      have hKL0 : (0 : ℝ) ≤ KL := Nat.cast_nonneg _
      have h0 : 0 ≤ K'*KL*(h2Env pars : ℝ) := by positivity
      have h2 : 200*K'*KL*(h2Env pars : ℝ) ≤ (⌈200*K'*KL⌉₊ : ℝ)*(h2Env pars : ℝ) :=
        mul_le_mul_of_nonneg_right hc he0
      have hr' := hr
      push_cast at hr'
      have h3 : (⌈200*K'*KL⌉₊ : ℝ)*(h2Env pars : ℝ) ≤
          ((⌈200*K'*KL⌉₊ : ℝ)+10)*((h2Env pars : ℝ)+1) := by nlinarith
      nlinarith
    exact hle.trans (by exact_mod_cast h1)
  exact ⟨hQ1.trans hfin, hQ2.trans hfin, hQ3.trans hfin, hQ4.trans hfin, h5⟩

theorem h2Q3C_cost_done : type_of% @h2Q3C_cost := by
  intro M W
  obtain ⟨KB, h⟩ := h2Q3C_cost5 M W
  exact ⟨KB, fun x _ hp D O T grpOf h1 h2 h3 h4 => by
    obtain ⟨a, b, c, d, -⟩ := h x hp D O T grpOf h1 h2 h3 h4
    exact ⟨a, b, c, d⟩⟩

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2Q3C_cost_done

end

/-! ### merged from `FrontierH2_Q3_CsrEmitBpanClock` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`, EB (`B` panels): the clock
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The depths, the `B` panel sizes and the job count are below the clocks of `d` and `c2`. -/
theorem h2ceb_sums (T : H2QTiles) :
    (∑ j ∈ Finset.range T.total, (T.jobs j).p.depth) ≤ h2QTileTime T ∧
    (∑ j ∈ Finset.range T.total, ((T.jobs j).p.inner*(T.jobs j).p.cols)^(T.jobs j).p.depth) ≤
      h2QDenseTime T := by
  constructor
  · unfold h2QTileTime
    have h : ∑ j ∈ Finset.range T.total, (T.jobs j).p.depth ≤
        ∑ j ∈ Finset.range T.total, h2QJobDescTime (T.jobs j) :=
      Finset.sum_le_sum fun j _ => by
        unfold h2QJobDescTime selectorArenaShapeTime
        omega
    omega
  · unfold h2QDenseTime
    have h : ∑ j ∈ Finset.range T.total, ((T.jobs j).p.inner*(T.jobs j).p.cols)^(T.jobs j).p.depth ≤
        ∑ j ∈ Finset.range T.total, (((T.jobs j).p.rows*(T.jobs j).p.inner)^(T.jobs j).p.depth+
          ((T.jobs j).p.inner*(T.jobs j).p.cols)^(T.jobs j).p.depth+2*(T.jobs j).b.count+20) :=
      Finset.sum_le_sum fun j _ => by omega
    exact le_trans h (Nat.le_add_left _ _)

/-- The clock of the `B` panels. -/
theorem h2ceb_clock {W : ℕ} {R gC : List ℕ → ℕ} {M : H2MMenu} {ps : PlanStage} {lim : Limits}
    {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
    {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} {r fr : ℕ} {J : H2Q3CJW x hp} {KB : ℕ}
    (hCost : ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (D : H2ADict x hp) (O : H2MOwner D)
      (T : H2QTiles) (grpOf : Fin T.total → Fin O.groups),
      h2Regular M.N (foldedScratchOracleTask.pars x) → H2MInventory M O →
      H2Q3CJobs M O T grpOf → H2Q3CLay W T x hp →
      7+(∑ j ∈ Finset.range T.total, selectorBatchDispatchCharge (T.jobs j).b.count (T.jobs j).fuel) ≤
        KB*(h2Env (foldedScratchOracleTask.pars x)+1) ∧
      h2QTileTime T ≤ KB*(h2Env (foldedScratchOracleTask.pars x)+1) ∧
      h2QDenseTime T ≤ KB*(h2Env (foldedScratchOracleTask.pars x)+1) ∧
      T.width ≤ KB*(h2Env (foldedScratchOracleTask.pars x)+1))
    (h : J.At W R gC M ps lim hn source plan b hb mem live r fr) {t : ℕ}
    (ht : t ≤ 30*(∑ j ∈ Finset.range J.T.total, h2cebDep J j)+
      140*h2cebS (h2cebInn J) (h2cebCol J) (h2cebDep J) J.T.total+410*J.T.total+320) :
    t ≤ h2Clock (400*KB+320) M.N (fun pars => 200*gC pars+320) (foldedScratchOracleTask.pars x) := by
  have hdg := h2q3ceh_dense_ge J.T
  obtain ⟨hs1, hs2⟩ := h2ceb_sums J.T
  have hS : h2cebS (h2cebInn J) (h2cebCol J) (h2cebDep J) J.T.total =
      ∑ j ∈ Finset.range J.T.total, ((J.T.jobs j).p.inner*(J.T.jobs j).p.cols)^(J.T.jobs j).p.depth := by
    unfold h2cebS h2cebSz
    refine Finset.sum_congr rfl fun j _ => ?_
    exact (mul_pow _ _ _).symm
  have hD : (∑ j ∈ Finset.range J.T.total, h2cebDep J j) =
      ∑ j ∈ Finset.range J.T.total, (J.T.jobs j).p.depth := rfl
  have hs1' : (∑ j ∈ Finset.range J.T.total, h2cebDep J j) ≤ h2QTileTime J.T := hD ▸ hs1
  have hs2' : h2cebS (h2cebInn J) (h2cebCol J) (h2cebDep J) J.T.total ≤ h2QDenseTime J.T := hS ▸ hs2
  clear hS hD hs1 hs2
  have h' := h
  obtain ⟨-, -, -, -, hI, hPlan, -, -, -, hLay, -, -, hOff⟩ := h'
  obtain ⟨-, -, -, -, hOwned, -⟩ := hI
  obtain ⟨-, -, -, -, -, -, hInv, -⟩ := hOwned
  obtain ⟨-, -, -, hJobs, -⟩ := hPlan
  unfold h2Clock
  by_cases hr : h2Regular M.N (foldedScratchOracleTask.pars x)
  · simp only [hr, ↓reduceIte]
    obtain ⟨-, c2, c3, -⟩ := hCost x hp J.I.D J.I.O J.T (fun j => J.I.gs (J.sOf j)) hr hInv hJobs hLay
    have hE : 1 ≤ h2Env (foldedScratchOracleTask.pars x)+1 := by omega
    generalize h2Env (foldedScratchOracleTask.pars x)+1 = E at c2 c3 hE ⊢
    have hx : (400*KB+320)*E = 400*(KB*E)+320*E := by ring
    rw [hx]
    clear hCost hOff hInv hJobs hLay
    omega
  · simp only [hr, ↓reduceIte]
    have h7 := hOff hr
    generalize (∑ j ∈ Finset.range J.T.total, selectorBatchDispatchCharge (J.T.jobs j).b.count (J.T.jobs j).fuel) = Q at h7
    clear hCost hOff hInv hJobs hLay
    generalize (400*KB+320)*(h2Env (foldedScratchOracleTask.pars x)+1) = Z
    have h9 : t ≤ 200*gC (foldedScratchOracleTask.pars x)+320 := by omega
    exact le_trans h9 (Nat.le_add_left _ _)

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrEmitHeaderStage` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`, EC (header): the stage `frontierH2Q3CE_header`
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2q3ceh_live {L : Set ℤ} {a n : ℕ} (h : oracleLightDenseSpan L a n) {c : ℕ} (hc : c < n) :
    ((a+c : ℕ) : ℤ) ∈ L := by
  have := h c (by positivity) (by exact_mod_cast hc)
  simpa using this

def h2q3cehKB (M : H2MMenu) (W : ℕ) : ℕ := Classical.choose (h2Q3C_cost_done M W)

def h2q3cehNeed (s k : ℕ) (pars : List ℕ) : Need :=
  { word := 0, cells := 25*polyBound s k pars+150, depth := 0 }

theorem h2q3cehNeed_poly (s k : ℕ) : PolyNeedN (h2q3cehNeed s k) := by
  refine ⟨s+8, k, fun pars => ?_⟩
  have e1 := h2Q_polyBound_succ s k pars
  have e2 : polyBound (s+2) k pars = 2*polyBound (s+1) k pars :=
    h2Q_polyBound_succ (s+1) k pars
  have e3 : polyBound (s+3) k pars = 2*polyBound (s+2) k pars :=
    h2Q_polyBound_succ (s+2) k pars
  have e4 : polyBound (s+4) k pars = 2*polyBound (s+3) k pars :=
    h2Q_polyBound_succ (s+3) k pars
  have e5 : polyBound (s+5) k pars = 2*polyBound (s+4) k pars :=
    h2Q_polyBound_succ (s+4) k pars
  have e6 : polyBound (s+6) k pars = 2*polyBound (s+5) k pars :=
    h2Q_polyBound_succ (s+5) k pars
  have e7 : polyBound (s+7) k pars = 2*polyBound (s+6) k pars :=
    h2Q_polyBound_succ (s+6) k pars
  have e8 : polyBound (s+8) k pars = 2*polyBound (s+7) k pars :=
    h2Q_polyBound_succ (s+7) k pars
  have hp := h2Q_polyBound_pos s k pars
  refine ⟨?_, ?_, ?_⟩
  · show 0 ≤ _; omega
  · show 25*polyBound s k pars+150 ≤ polyBound (s+8) k pars
    omega
  · show 0 ≤ _; omega

set_option maxHeartbeats 16000000 in
def h2q3cehStage (W : ℕ) (R gC : List ℕ → ℕ) (M : H2MMenu) (ps : PlanStage) (s k : ℕ)
    (hR : ∀ pars, R pars ≤ polyBound s k pars) :
    H2QStage (H2Q3CEB W R gC M ps) (H2Q3CEC W R gC M ps) where
  lib := fun _ => [h2q3cehProg]
  entry := 0
  K := 250*h2q3cehKB M W+600
  N := M.N
  g := fun pars => 250*gC pars+600
  need := h2q3cehNeed s k
  need_poly := h2q3cehNeed_poly s k
  spec base P hInst lim d x _ hp hn source plan b hb mem live r fr hPre hNeed := by
    obtain ⟨J, rj, frj, ap, bp, aP, bP, hSeg, hSpan, hfrj, hrf, hJ, hA, hB⟩ := hPre
    have hb0 : P[base+0]? = some h2q3cehProg := by
      rw [hInst 0 (by simp)]; simp
    have hcells : fr+(25*polyBound s k (foldedScratchOracleTask.pars x)+150) ≤ lim.space :=
      hNeed.cells
    have hsw : (lim.space : ℤ) ≤ lim.word := hNeed.space
    obtain ⟨hTot, hWid⟩ := h2q3ceh_sizes hJ
    have hRp := hR (foldedScratchOracleTask.pars x)
    have hJ0 := hJ
    obtain ⟨hSegJ, hSpanJ, hfrr, hrj12, hI, hPlan, hComp, hLists, -⟩ := hJ0
    obtain ⟨hlt1, hlt2, hltj, hz1, hFold, hs1, hs2, hs3⟩ := hLists
    have hA' := hA
    have hB' := hB
    obtain ⟨hAt, hAs, hAj⟩ := hA
    obtain ⟨hBt, hBs, hBj⟩ := hB
    have gJ : ∀ i (hi : i < 12), mem (rj+i) = ([(frj : ℤ), (J.rr : ℤ), (J.jp : ℤ), (J.lt : ℤ),
        (J.zt : ℤ), (J.spc : ℤ), (J.T.w : ℤ), (J.T.total : ℤ), (J.T.base : ℤ), (J.T.hi : ℤ),
        (J.T.stage : ℤ), (J.T.width : ℤ)] : List ℤ)[i]'(by simpa using hi) := fun i hi =>
      hSegJ i (by simpa using hi)
    have gR : ∀ i (hi : i < 4), mem (r+i) = ([(fr : ℤ), (rj : ℤ), (ap : ℤ), (bp : ℤ)] : List ℤ)[i]'(by simpa using hi) :=
      fun i hi => hSeg i (by simpa using hi)
    have r1 : mem (r+1) = rj := by simpa using gR 1 (by norm_num)
    have r2 : mem (r+2) = ap := by simpa using gR 2 (by norm_num)
    have r3 : mem (r+3) = bp := by simpa using gR 3 (by norm_num)
    have j3 : mem (rj+3) = J.lt := by simpa using gJ 3 (by norm_num)
    have j4 : mem (rj+4) = J.zt := by simpa using gJ 4 (by norm_num)
    have j5 : mem (rj+5) = J.spc := by simpa using gJ 5 (by norm_num)
    have j6 : mem (rj+6) = J.T.w := by simpa using gJ 6 (by norm_num)
    have j7 : mem (rj+7) = J.T.total := by simpa using gJ 7 (by norm_num)
    have j8 : mem (rj+8) = J.T.base := by simpa using gJ 8 (by norm_num)
    have j9 : mem (rj+9) = J.T.hi := by simpa using gJ 9 (by norm_num)
    have j10 : mem (rj+10) = J.T.stage := by simpa using gJ 10 (by norm_num)
    have j11 : mem (rj+11) = J.T.width := by simpa using gJ 11 (by norm_num)
    have q1 := h2q3ceh_live hSpan (c := 1) (by norm_num)
    have q2 := h2q3ceh_live hSpan (c := 2) (by norm_num)
    have q3 := h2q3ceh_live hSpan (c := 3) (by norm_num)
    have z : ∀ i, i < 12 → ((rj+i : ℕ) : ℤ) ∈ live := fun i hi => h2q3ceh_live hSpanJ hi
    have hz := hR (foldedScratchOracleTask.pars x)
    have hm : ∀ j < J.T.total, mem (ap+j) = (aP j : ℤ) ∧ mem (bp+j) = (bP j : ℤ) ∧
        mem (J.lt+2*j) = (J.qPtr j : ℤ) ∧ mem (J.lt+2*j+1) = (J.oPtr j : ℤ) := fun j hj => by
      obtain ⟨hq, -⟩ := hltj j hj
      refine ⟨(hAj j hj).1, (hBj j hj).1, ?_, ?_⟩
      · simpa using hq 0 (by simp)
      · simpa using hq 1 (by simp)
    have hl : ∀ j < J.T.total, ((ap+j : ℕ) : ℤ) ∈ live ∧ ((bp+j : ℕ) : ℤ) ∈ live ∧
        ((J.lt+2*j : ℕ) : ℤ) ∈ live ∧ ((J.lt+2*j+1 : ℕ) : ℤ) ∈ live := fun j hj =>
      ⟨h2q3ceh_live hAs hj, h2q3ceh_live hBs hj, h2q3ceh_live hlt2 (c := 2*j) (by linarith),
        by have := h2q3ceh_live hlt2 (c := 2*j+1) (by linarith); simpa [Nat.add_assoc] using this⟩
    have hr : ∀ j < J.T.total, ap+j < fr ∧ bp+j < fr ∧ J.lt+2*j+1 < fr := fun j hj =>
      ⟨by omega, by omega, by omega⟩
    have key := h2q3ceh_run_iends (P := P) (d := d) (σ := ⟨frame [(b : ℤ), (r : ℤ), (fr : ℤ)], mem⟩)
      (L := live) (r := r) (fr := fr) (rj := rj) (ap := ap) (bp := bp) (lt := J.lt) (zt := J.zt)
      (tot := J.T.total) (wd := J.T.width) (A := fun j => (aP j : ℤ)) (B := fun j => (bP j : ℤ))
      (Q := fun j => (J.qPtr j : ℤ)) (O := fun j => (J.oPtr j : ℤ)) (Z := fun c => (J.zl c : ℤ))
      (wv := J.T.w) (bs := J.T.base) (hi := J.T.hi) (stg := J.T.stage) (spc := J.spc)
      hsw (by omega) (by simp [frame]) (by simp [frame]) r1 r2 r3 j7 j3 j4 j11 j6 j8 j9 j10 j5
      q1 q2 q3 (z 7 (by norm_num)) (z 3 (by norm_num)) (z 4 (by norm_num)) (z 11 (by norm_num))
      (z 6 (by norm_num)) (z 8 (by norm_num)) (z 9 (by norm_num)) (z 10 (by norm_num))
      (z 5 (by norm_num)) hm hl hr (fun c hc => hFold.2 c hc) (fun c hc => h2q3ceh_live hFold.1 hc)
      (by omega) (by omega) (by omega) (by omega)
    obtain ⟨σ', t, L', hex, ht, hout⟩ := key
    have hT := h2q3ceh_clock (Classical.choose_spec (h2Q3C_cost_done M W)) hJ ht
    have hPost := h2q3ceh_post (aP := aP) (bP := bP) hfrj hrf hJ hA' hB' hout
    obtain ⟨o0, osrc, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, ofold, ofr, olsrc, olrec, osub⟩ := hout
    refine ⟨_, hb0, σ', t, L', fr+4*J.T.total, fr+4*J.T.total+J.T.width+129, hT, hex, o0,
      by omega, by omega, by show _ ≤ fr+(25*polyBound s k (foldedScratchOracleTask.pars x)+150); omega,
      ?_, ?_, fun z hz => ofr z hz, hPost⟩
    · simpa using c0
    · simpa using olrec 0 (by omega)

/-- (EC, native M) The header, proved. -/
theorem frontierH2Q3CE_header_done : type_of% @frontierH2Q3CE_header := fun W R gC M ps hR => by
  obtain ⟨s, k, hR⟩ := hR
  exact ⟨h2q3cehStage W R gC M ps s k hR⟩

#print axioms frontierH2Q3CE_header_done

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrEmitBpanStage` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`, EB (`B` panels): the stage `frontierH2Q3CE_bpanels`
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

def h2cebNeed (s k : ℕ) (pars : List ℕ) : Need :=
  { word := polyBound (s+h2Q3VolK) (k+h2Q3VolK) pars*polyBound (s+h2Q3VolK) (k+h2Q3VolK) pars+polyBound (s+h2Q3VolK) (k+h2Q3VolK) pars,
    cells := polyBound (s+h2Q3VolK) (k+h2Q3VolK) pars*polyBound (s+h2Q3VolK) (k+h2Q3VolK) pars+polyBound (s+h2Q3VolK) (k+h2Q3VolK) pars+10,
    depth := 0 }

theorem h2cebNeed_poly (s k : ℕ) : PolyNeedN (h2cebNeed s k) := by
  refine ⟨2+((s+h2Q3VolK)+(s+h2Q3VolK)), (k+h2Q3VolK)+(k+h2Q3VolK), fun pars => ?_⟩
  have hge := h2Q_polyBound_ge (s+h2Q3VolK) (k+h2Q3VolK) pars
  have hV : 64 ≤ h2Q3VolK := by unfold h2Q3VolK h2Q3ValK; norm_num
  have hm : polyBound (s+h2Q3VolK) (k+h2Q3VolK) pars*polyBound (s+h2Q3VolK) (k+h2Q3VolK) pars =
      polyBound ((s+h2Q3VolK)+(s+h2Q3VolK)) ((k+h2Q3VolK)+(k+h2Q3VolK)) pars := h2q3cjp_pb_mul _ _ _ _ _
  have hc : 2^2 * polyBound ((s+h2Q3VolK)+(s+h2Q3VolK)) ((k+h2Q3VolK)+(k+h2Q3VolK)) pars =
      polyBound (2+((s+h2Q3VolK)+(s+h2Q3VolK))) ((k+h2Q3VolK)+(k+h2Q3VolK)) pars := h2q3cjp_pb_const _ _ _ _
  have hP : 65 ≤ polyBound (s+h2Q3VolK) (k+h2Q3VolK) pars := by omega
  have h4 : polyBound (s+h2Q3VolK) (k+h2Q3VolK) pars ≤ polyBound (s+h2Q3VolK) (k+h2Q3VolK) pars*polyBound (s+h2Q3VolK) (k+h2Q3VolK) pars :=
    Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨?_, ?_, ?_⟩
  · show polyBound (s+h2Q3VolK) (k+h2Q3VolK) pars*polyBound (s+h2Q3VolK) (k+h2Q3VolK) pars+polyBound (s+h2Q3VolK) (k+h2Q3VolK) pars ≤ _
    rw [← hc]; omega
  · show polyBound (s+h2Q3VolK) (k+h2Q3VolK) pars*polyBound (s+h2Q3VolK) (k+h2Q3VolK) pars+polyBound (s+h2Q3VolK) (k+h2Q3VolK) pars+10 ≤ _
    rw [← hc]; omega
  · show 0 ≤ _; omega

set_option maxHeartbeats 16000000 in
def h2cebStage (W : ℕ) (R gC : List ℕ → ℕ) (M : H2MMenu) (ps : PlanStage) (s k : ℕ)
    (hR : ∀ pars, R pars ≤ polyBound s k pars) :
    H2QStage (H2Q3CEA W R gC M ps) (H2Q3CEB W R gC M ps) where
  lib := fun _ => [h2q3cebProg]
  entry := 0
  K := 400*h2q3cehKB M W+320
  N := M.N
  g := fun pars => 200*gC pars+320
  need := h2cebNeed s k
  need_poly := h2cebNeed_poly s k
  spec base P hInst lim d x _ hp hn source plan b hb mem live r fr hPre hNeed := by
    obtain ⟨J, rj, frj, ap, aP, hSeg, hSpan, hfrj, hrf, hJ, hA⟩ := hPre
    have hb0 : P[base+0]? = some h2q3cebProg := by
      rw [hInst 0 (by simp)]; simp
    have hcells : fr+(polyBound (s+h2Q3VolK) (k+h2Q3VolK) (foldedScratchOracleTask.pars x)*
        polyBound (s+h2Q3VolK) (k+h2Q3VolK) (foldedScratchOracleTask.pars x)+
        polyBound (s+h2Q3VolK) (k+h2Q3VolK) (foldedScratchOracleTask.pars x)+10) ≤ lim.space := hNeed.cells
    have hsw : (lim.space : ℤ) ≤ lim.word := hNeed.space
    have hword : ((polyBound (s+h2Q3VolK) (k+h2Q3VolK) (foldedScratchOracleTask.pars x)*
        polyBound (s+h2Q3VolK) (k+h2Q3VolK) (foldedScratchOracleTask.pars x)+
        polyBound (s+h2Q3VolK) (k+h2Q3VolK) (foldedScratchOracleTask.pars x) : ℕ) : ℤ) ≤ lim.word := hNeed.word
    have hV : 64 ≤ h2Q3VolK := by unfold h2Q3VolK h2Q3ValK; norm_num
    generalize hPd : polyBound (s+h2Q3VolK) (k+h2Q3VolK) (foldedScratchOracleTask.pars x) = Pd at hcells hword
    have hRP : R (foldedScratchOracleTask.pars x) ≤ Pd :=
      le_trans (hR _) (hPd ▸ polyBound_mono (by omega) (by omega) _)
    have hDN : polyBound h2Q3VolK h2Q3VolK (foldedScratchOracleTask.pars x) ≤ Pd :=
      hPd ▸ polyBound_mono (by omega) (by omega) _
    have hP65 : 64 < Pd := by
      rw [← hPd]; exact lt_of_le_of_lt (by omega) (h2Q_polyBound_ge _ _ _)
    have hJ0 := hJ
    obtain ⟨hSegJ, hSpanJ, hfrr, hrj12, hI, hPlan, hComp, hLists, hPure, hLay, hCells, hRegion, -⟩ := hJ0
    have hrjf : rj < fr := by omega
    have hrd := h2q3cjp_reads J.I hI
    obtain ⟨⟨rr1, rl1, -, -, rr2⟩, ⟨ro1, rol1, -, -, ro3, rol3, hro3⟩,
      ⟨ra, rd1, rdl1, rd2, ra4, ral4, ra5⟩, -⟩ := hrd
    have hPP : Pd ≤ Pd*Pd := Nat.le_mul_of_pos_left _ (by omega)
    have hRtot : J.T.total ≤ Pd := by omega
    have hRhl : J.T.hi-J.T.lo ≤ Pd := by omega
    have hSsz : h2cebS (h2cebInn J) (h2cebCol J) (h2cebDep J) J.T.total ≤ Pd*Pd := by
      have h1 : h2cebS (h2cebInn J) (h2cebCol J) (h2cebDep J) J.T.total ≤
          J.T.total*(J.T.hi-J.T.lo) := by
        unfold h2cebS
        refine h2ceb_sum_le J.T (h2cebSz (h2cebInn J) (h2cebCol J) (h2cebDep J)) _ fun j hj => ?_
        have := h2ceb_size_le hPure hj
        rw [mul_pow] at this
        exact this
      exact le_trans h1 (Nat.mul_le_mul hRtot hRhl)
    have hSeg1 : mem (r+1) = rj := by simpa using hSeg 1 (by simp)
    have hSeg2 : mem (r+2) = ap := by simpa using hSeg 2 (by simp)
    have j1 : mem (rj+1) = J.rr := by simpa using hSegJ 1 (by simp)
    have j2 : mem (rj+2) = J.jp := by simpa using hSegJ 2 (by simp)
    have j5 : mem (rj+5) = J.spc := by simpa using hSegJ 5 (by simp)
    have j7 : mem (rj+7) = J.T.total := by simpa using hSegJ 7 (by simp)
    have q1 := h2ceb_live hSpan (c := 1) (by norm_num)
    have q2 := h2ceb_live hSpan (c := 2) (by norm_num)
    have z1 := h2ceb_live hSpanJ (c := 1) (by norm_num)
    have z2 := h2ceb_live hSpanJ (c := 2) (by norm_num)
    have z5 := h2ceb_live hSpanJ (c := 5) (by norm_num)
    have z7 := h2ceb_live hSpanJ (c := 7) (by norm_num)
    have hF := h2ceb_facts hJ hrjf hRP hDN (by simpa using hword)
    have key := h2q3ceb_run_iends (P := P) (d := d) (σ := ⟨frame [(b : ℤ), (r : ℤ), (fr : ℤ)], mem⟩)
      (L := live) (r := r) (fr := fr) (rj := rj) (ap := ap) (tot := J.T.total) (jp := J.jp)
      (spc := J.spc) (rr := J.rr) (ro := J.I.ro) (grp := J.I.grp) (rd := J.I.rd) (ra := ra)
      (Dc := J.I.D.cols) (N := Pd) (cb := J.cb) (dep := h2cebDep J) (inn := h2cebInn J)
      (col := h2cebCol J) (keys := h2cebKF J) (vp := h2cebVF J) (s := h2cebSF J)
      hsw (by omega) (by simp [frame]) (by simp [frame]) hSeg1 hSeg2 j7 j2 j5 j1 rr1 ro3 ro1 rd1 ra4
      q1 q2 z7 z2 z5 z1 rl1 rol3 rol1 rdl1 ral4 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (le_trans (by exact_mod_cast Nat.le_add_left _ _) hword) hF (by omega)
    obtain ⟨σ', t, L', hex, ht, hout⟩ := key
    have hT := h2ceb_clock (Classical.choose_spec (h2Q3C_cost_done M W)) hJ ht
    have hPost := h2ceb_post hfrj hrf hJ hA hout
    obtain ⟨o0, otab, ofill, o1, o2, o3, o4, ofr, ol1, ol2, ol3, osub⟩ := hout
    refine ⟨_, hb0, σ', t, L', fr+J.T.total+h2cebS (h2cebInn J) (h2cebCol J) (h2cebDep J) J.T.total,
      fr+J.T.total+h2cebS (h2cebInn J) (h2cebCol J) (h2cebDep J) J.T.total+4, hT, hex, o0, by omega,
      by omega, by simp only [h2cebNeed]; rw [hPd]; omega, o1, by simpa using ol3 0 (by norm_num), fun z hz => ofr z hz, hPost⟩

/-- (EB, native M) The `B` panels, proved. -/
theorem frontierH2Q3CE_bpanels_done : type_of% @frontierH2Q3CE_bpanels := fun W R gC M ps hR => by
  obtain ⟨s, k, hR⟩ := hR
  exact ⟨h2cebStage W R gC M ps s k hR⟩

#print axioms frontierH2Q3CE_bpanels_done

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrEmitMathCbound` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit` math: `h2q3ce_cbound`
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem h2q3cem_one_or_zero {ι : Type*} (s : Finset ι) (P : ι → Prop) [DecidablePred P]
    (f : ι → ℤ) (hP : ∀ i ∈ s, ∀ i' ∈ s, P i → P i' → i = i') :
    ∑ i ∈ s, (if P i then f i else 0) = 0 ∨ ∃ i ∈ s, P i ∧ ∑ i ∈ s, (if P i then f i else 0) = f i := by
  by_cases h : ∃ i ∈ s, P i
  · obtain ⟨i0, hi0, hP0⟩ := h
    right
    refine ⟨i0, hi0, hP0, ?_⟩
    rw [Finset.sum_eq_single_of_mem i0 hi0]
    · simp [hP0]
    · intro i hi hne
      have : ¬ P i := fun hPi => hne (hP i hi i0 hi0 hPi hP0)
      simp [this]
  · left
    push_neg at h
    exact Finset.sum_eq_zero fun i hi => by simp [h i hi]

theorem h2q3cem_val_lt {w : ℕ} (J : SelectorTileScheduledJob w) (k : ℕ) (hk : k < J.b.count) :
    -(2 : ℤ)^(w-1) ≤ (J.A*J.B) (J.rows k) (J.cols k) ∧ (J.A*J.B) (J.rows k) (J.cols k) < (2 : ℤ)^(w-1) := by
  rw [← J.value k hk]
  have h1 := J.b.scaledWord k hk
  have h2 := J.d.divisorPos
  have h3 : (J.b.value k).natAbs ≤ ((J.d.divisor : ℤ)*J.b.value k).natAbs := by
    rw [Int.natAbs_mul]; simp only [Int.natAbs_natCast]
    exact Nat.le_mul_of_pos_left _ h2
  have h4 : ((J.b.value k).natAbs : ℤ) < (2 : ℤ)^(w-1) := lt_of_le_of_lt (by exact_mod_cast h3) h1
  constructor <;> omega

theorem h2q3ce_cbound_done : type_of% @h2q3ce_cbound := by
  intro W R gC M ps lim x _ hp hn source plan b hb mem live r fr J h
  obtain ⟨-, -, -, -, -, hPl, hCo, -, -, hLay, -⟩ := h
  obtain ⟨hJ, hInj, -⟩ := hCo
  have hlen : ∀ j (hj : j < J.T.total), (J.T.jobs j).b.count =
      (h2Q3CJobList J.I.D J.I.il J.T J.sOf J.rb J.cb ⟨j, hj⟩).length := fun j hj =>
    hPl.2.2.2.2.1 ⟨j, hj⟩
  have hbase : ∀ j < J.T.total, (J.T.jobs j).scatter.base = (J.T.stage : ℤ) := fun j hj =>
    (hJ ⟨j, hj⟩).1
  have hreq : ∀ j (hj : j < J.T.total), ∀ k < (J.T.jobs j).b.count,
      (J.T.jobs j).request k = (J.cell j k : ℤ) := fun j hj k hk =>
    ((hJ ⟨j, hj⟩).2.2.2.1 k (by rw [← hlen j hj]; exact hk)).2.2.1
  have hcell : ∀ j (hj : j < J.T.total), ∀ k < (J.T.jobs j).b.count, J.cell j k < J.T.width := fun j hj k hk =>
    ((hJ ⟨j, hj⟩).2.2.2.1 k (by rw [← hlen j hj]; exact hk)).2.2.2.1
  intro c hc
  unfold h2CTarget SelectorTileScheduledJob.contribution
  rw [Finset.sum_sigma']
  have key := h2q3cem_one_or_zero
    ((Finset.range J.T.total).sigma fun j => Finset.range (J.T.jobs j).b.count)
    (fun q : (_ : ℕ) × ℕ => ((J.T.stage : ℤ)+c) = (J.T.jobs q.1).scatter.base+(J.T.jobs q.1).request q.2)
    (fun q => ((J.T.jobs q.1).A*(J.T.jobs q.1).B) ((J.T.jobs q.1).rows q.2) ((J.T.jobs q.1).cols q.2))
    (by
      rintro ⟨j, k⟩ hq ⟨j', k'⟩ hq' h1 h2
      simp only [Finset.mem_sigma, Finset.mem_range] at hq hq'
      simp only at h1 h2
      rw [hbase j hq.1, hreq j hq.1 k hq.2] at h1
      rw [hbase j' hq'.1, hreq j' hq'.1 k' hq'.2] at h2
      have := hInj j hq.1 j' hq'.1 k hq.2 k' hq'.2 (by omega)
      obtain ⟨rfl, rfl⟩ := this
      rfl)
  rcases key with h0 | ⟨⟨j, k⟩, hq, -, hv⟩
  · rw [h0]
    have : (0:ℤ) < (2:ℤ)^(J.T.w-1) := by positivity
    constructor <;> omega
  · rw [hv]
    simp only [Finset.mem_sigma, Finset.mem_range] at hq
    exact h2q3cem_val_lt (J.T.jobs j) k hq.2

end
end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2q3ce_cbound_done

end

/-! ### merged from `FrontierH2_Q3_CsrEmitFinal` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`, closed but for the A panels

`frontierH2Q3C_emit_of_apanels`: `frontierH2Q3C_emit` from the proved B panels, header, cost bound
and anchor certificate, given the A-panels stage as a hypothesis (plug in the proved
`frontierH2Q3CE_apanels_done` later).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- (glue, proved) Format E2 with `jobs`' objects gives the emitted postcondition, with the proved
cost bound. -/
theorem h2q3ce_emitted_final {W : ℕ} {R gC : List ℕ → ℕ} {M : H2MMenu} {ps : PlanStage}
    (hOwn : H2Q3COwnerCons M ps) {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem : ℕ → ℤ} {live : Set ℤ} {r fr : ℕ}
    (h : H2Q3CEC W R gC M ps lim x hp hn source plan b hb mem live r fr) :
    H2Q3CEmitted W R gC M lim x hp hn source plan b hb mem live r fr := by
  obtain ⟨J,rj,frj,-,hJ,hIn,hFr,hTab⟩ := h
  have hJ' := hJ
  obtain ⟨-,-,-,-,hI,hPlan,-,-,-,hLay,hCells,hRegion,hOff⟩ := hJ'
  have hI' := hI
  obtain ⟨-,-,-,-,hOwned,-⟩ := hI'
  obtain ⟨-,-,-,-,-,-,hInv,-⟩ := hOwned
  obtain ⟨-,-,-,hJobs,-⟩ := hPlan
  obtain ⟨vjobs,hCert,hLink⟩ := h2q3ce_cert_done J hJ (hOwn lim x hp hn source plan b hb mem live
    J.rr J.frr J.I hI)
  exact ⟨h2q3ceTiles J.T fr,J.I.D,J.I.O,fun j => J.I.gs (J.sOf j),J.zl,vjobs,hIn,hLay,hCert,hLink,
    h2q3ce_cbound_done J hJ,hFr,hTab,hJobs,hInv,hCells,hRegion,hOff⟩

/-- (emit, closed but for the A panels) -/
theorem frontierH2Q3C_emit_of_apanels (hA : type_of% @frontierH2Q3CE_apanels) :
    type_of% @frontierH2Q3C_emit := fun W R gC M ps hR => by
  obtain ⟨A⟩ := hA W R gC M ps hR
  obtain ⟨B⟩ := frontierH2Q3CE_bpanels_done W R gC M ps hR
  obtain ⟨C⟩ := frontierH2Q3CE_header_done W R gC M ps hR
  exact ⟨(A.seq (B.seq C)).mapPost
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => h2q3ce_emitted_final (h2q3ce_ownerCons M ps) h⟩

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierH2Q3C_emit_of_apanels

end

/-! ### merged from `FrontierH2_Q3_CsrRowsSortBody` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `rows`, B2: the program and its run

Frame `[b, r, fr]`, `r = [fr_B, ro, N, T3]`.
```
v3 := M(r+2) (N) ; v4 := M(r+3) (T3) ; v5 := M(r+1) (ro) ; v6 := M(v5+2) (ng)
v7 := v3+v6+1 (nb) ; v8 := fr+5 (perm) ; v9 := v8+2·v3 (cnt) ; v10 := v9+v7+1 ; v11 := v4+1 (key)
M(fr..fr+4) := [v10, v5, v3, v4, v8]
radix(v3, v11, 3, v9, v7, v8, 0, 0, 2)      -- sorts the entries by digits [j, s]
v0 := fr
```
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

def h2q3crSortBody (pR : ℕ) : Stmt :=
  .set 3 (M (v 1 +' k 2)) ;; .set 4 (M (v 1 +' k 3)) ;; .set 5 (M (v 1 +' k 1)) ;;
  .set 6 (M (v 5 +' k 2)) ;; .set 7 (v 3 +' v 6 +' k 1) ;; .set 8 (v 2 +' k 5) ;;
  .set 9 (v 8 +' k 2 *' v 3) ;; .set 10 (v 9 +' v 7 +' k 1) ;; .set 11 (v 4 +' k 1) ;;
  .store (v 2) (v 10) ;; .store (v 2 +' k 1) (v 5) ;; .store (v 2 +' k 2) (v 3) ;;
  .store (v 2 +' k 3) (v 4) ;; .store (v 2 +' k 4) (v 8) ;;
  .call pR [v 3, v 11, k 3, v 9, v 7, v 8, k 0, k 0, k 2] 12 ;;
  .set 0 (v 2)

def h2q3crSortLib (base : ℕ) : Program :=
  [h2q3crSortBody (base+1), h2q3crRadixBody (base+2) (base+3), countSortBody, copyBody]

def h2q3crSortTime (n nb : ℕ) : ℕ := h2q3crRadixTime n 2 nb+400

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 16000000 in
theorem h2q3crSort_iends {pR pC pCp : ℕ} (hR : P[pR]? = some (h2q3crRadixBody pC pCp))
    (hC : P[pC]? = some countSortBody) (hCp : P[pCp]? = some copyBody)
    (hd : d+2 ≤ lim.depth) (hsw : (lim.space : ℤ) ≤ lim.word)
    {mem : ℕ → ℤ} {live : Set ℤ} {b r fr ro ng N T3 : ℕ} {dig : ℕ → ℕ → ℕ}
    (hroom : fr+5+2*N+(N+ng+1)+1 ≤ lim.space) (h2w : 3 ≤ lim.space)
    (hr3 : r+3 < fr) (hro : ro+2 < fr) (hkey : T3+3*N ≤ fr)
    (m1 : mem (r+1) = ro) (l1 : ((r+1 : ℕ) : ℤ) ∈ live)
    (m2 : mem (r+2) = N) (l2 : ((r+2 : ℕ) : ℤ) ∈ live)
    (m3 : mem (r+3) = T3) (l3 : ((r+3 : ℕ) : ℤ) ∈ live)
    (m4 : mem (ro+2) = ng) (l4 : ((ro+2 : ℕ) : ℤ) ∈ live)
    (hdig : ∀ i < N, ∀ t < 2, ((T3+1+i*3+t : ℕ) : ℤ) ∈ live ∧
      mem (T3+1+i*3+t) = (dig i t : ℤ) ∧ dig i t < N+ng+1) :
    IEnds lim P d (h2q3crSortBody pR) ⟨frame [(b : ℤ),(r : ℤ),(fr : ℤ)], mem⟩ live
      (h2q3crSortTime N (N+ng+1)) fun σ' r' =>
      σ'.loc 0 = fr ∧ live ⊆ r' ∧ (∀ z < fr, σ'.mem z = mem z) ∧
      σ'.mem fr = ((fr+5+2*N+(N+ng+1)+1 : ℕ) : ℤ) ∧ σ'.mem (fr+1) = ro ∧ σ'.mem (fr+2) = N ∧
      σ'.mem (fr+3) = T3 ∧ σ'.mem (fr+4) = ((fr+5 : ℕ) : ℤ) ∧
      ((fr : ℕ) : ℤ) ∈ r' ∧ ((fr+1 : ℕ) : ℤ) ∈ r' ∧ ((fr+2 : ℕ) : ℤ) ∈ r' ∧
      ((fr+3 : ℕ) : ℤ) ∈ r' ∧ ((fr+4 : ℕ) : ℤ) ∈ r' ∧
      (∃ π : List ℕ, π.Perm (List.range N) ∧ SegN σ'.mem (fr+5) π ∧
        (π.map (l2bkCode (fun i t => if t < 2 then dig i t else 0) (N+ng+1) 2)).Pairwise (· ≤ ·)) ∧
      OracleWalshInitializedRange r' ((fr+5 : ℕ) : ℤ) N := by
  have hW : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz =>
    le_trans (by exact_mod_cast hz) hsw
  have hTT : h2q3crSortTime N (N+ng+1) = h2q3crRadixTime N 2 (N+ng+1)+400 := rfl
  generalize hTR : h2q3crRadixTime N 2 (N+ng+1) = TR at hTT
  rw [hTT]
  unfold h2q3crSortBody
  refine IEnds.h2crLd (x := 3) (z := r+2) (w := (N : ℤ)) (by simp [Expr.val, Op.eval, frame, Function.update_apply])
    (by lp_side []) (by omega) m2 (by decide) l2 (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crLd (x := 4) (z := r+3) (w := (T3 : ℤ)) (by simp [Expr.val, Op.eval, frame, Function.update_apply]; try (push_cast; ring))
    (by lp_side []) (by omega) (by simpa [Function.update_apply] using m3) (by decide) l3 (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crLd (x := 5) (z := r+1) (w := (ro : ℤ)) (by simp [Expr.val, Op.eval, frame, Function.update_apply]; try (push_cast; ring))
    (by lp_side []) (by omega) (by simpa [Function.update_apply] using m1) (by decide) l1 (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crLd (x := 6) (z := ro+2) (w := (ng : ℤ)) (by simp [Expr.val, Op.eval, frame, Function.update_apply]; try (push_cast; ring))
    (by lp_side []) (by omega) (by simpa [Function.update_apply] using m4) (by decide) l4 (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crSetE (z := ((N+ng+1 : ℕ) : ℤ)) (ESR.addN (a := v 3 +' v 6) (b := k 1) (za := N+ng) (zb := 1)
    (ESR.addN (ESR.var (by simp [frame, Function.update_apply])) (ESR.var (by simp [frame, Function.update_apply]))
      (hW _ (by omega))) (ESR.const (by omega)) (hW _ (by omega)))
    (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crSetE (z := ((fr+5 : ℕ) : ℤ)) (ESR.addN (a := v 2) (b := k 5) (za := fr) (zb := 5)
    (ESR.var (by simp [frame, Function.update_apply])) (ESR.const (by omega)) (hW _ (by omega)))
    (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crSetE (z := ((fr+5+2*N : ℕ) : ℤ)) (ESR.addN (a := v 8) (b := k 2 *' v 3)
    (za := fr+5) (zb := 2*N) (ESR.var (by simp [frame, Function.update_apply])) (ESR.mulN (a := k 2) (b := v 3) (za := 2) (zb := N)
      (ESR.const (by omega)) (ESR.var (by simp [frame, Function.update_apply])) (hW _ (by omega))) (hW _ (by omega)))
    (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crSetE (z := ((fr+5+2*N+(N+ng+1)+1 : ℕ) : ℤ)) (ESR.addN (a := v 9 +' v 7) (b := k 1)
    (za := fr+5+2*N+(N+ng+1)) (zb := 1) (ESR.addN (za := fr+5+2*N) (zb := N+ng+1)
      (ESR.var (by simp [frame, Function.update_apply])) (ESR.var (by simp [frame, Function.update_apply]))
      (hW _ (by omega))) (ESR.const (by omega)) (hW _ (by omega)))
    (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crSetE (z := ((T3+1 : ℕ) : ℤ)) (ESR.addN (a := v 4) (b := k 1) (za := T3) (zb := 1)
    (ESR.var (by simp [frame, Function.update_apply])) (ESR.const (by omega)) (hW _ (by omega)))
    (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crStore (b := fr) (z := ((fr+5+2*N+(N+ng+1)+1 : ℕ) : ℤ)) (ESR.var (by simp [frame, Function.update_apply])) (ESR.var (by simp [frame, Function.update_apply]))
    (by omega) (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crStore (b := fr+1) (z := (ro : ℤ)) (ESR.addN (a := v 2) (b := k 1) (za := fr) (zb := 1)
    (ESR.var (by simp [frame, Function.update_apply])) (ESR.const (by omega)) (hW _ (by omega))) (ESR.var (by simp [frame, Function.update_apply]))
    (by omega) (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crStore (b := fr+2) (z := (N : ℤ)) (ESR.addN (a := v 2) (b := k 2) (za := fr)
    (zb := 2) (ESR.var (by simp [frame, Function.update_apply])) (ESR.const (by omega)) (hW _ (by omega))) (ESR.var (by simp [frame, Function.update_apply]))
    (by omega) (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crStore (b := fr+3) (z := (T3 : ℤ)) (ESR.addN (a := v 2) (b := k 3) (za := fr)
    (zb := 3) (ESR.var (by simp [frame, Function.update_apply])) (ESR.const (by omega)) (hW _ (by omega))) (ESR.var (by simp [frame, Function.update_apply]))
    (by omega) (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crStore (b := fr+4) (z := ((fr+5 : ℕ) : ℤ)) (ESR.addN (a := v 2) (b := k 4) (za := fr)
    (zb := 4) (ESR.var (by simp [frame, Function.update_apply])) (ESR.const (by omega)) (hW _ (by omega))) (ESR.var (by simp [frame, Function.update_apply]))
    (by omega) (by simp only [Expr.cost]; omega) ?_
  have hSame : ∀ z, z < fr → (Function.update (Function.update (Function.update (Function.update
      (Function.update mem fr ((fr+5+2*N+(N+ng+1)+1 : ℕ) : ℤ)) (fr+1) (ro : ℤ)) (fr+2) (N : ℤ))
      (fr+3) (T3 : ℤ)) (fr+4) ((fr+5 : ℕ) : ℤ)) z = mem z := by
    intro z hz
    simp only [Function.update_apply]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  refine IEnds.callG (vals := [(N : ℤ),((T3+1 : ℕ) : ℤ),((3 : ℕ) : ℤ),((fr+5+2*N : ℕ) : ℤ),
    ((N+ng+1 : ℕ) : ℤ),((fr+5 : ℕ) : ℤ),((0 : ℕ) : ℤ),((0 : ℕ) : ℤ),((2 : ℕ) : ℤ)])
    (T' := h2q3crRadixTime N 2 (N+ng+1))
    (R := H2crRadixPost N 2 (fr+5+2*N) (N+ng+1) (fr+5) dig
      (Function.update (Function.update (Function.update (Function.update
        (Function.update mem fr ((fr+5+2*N+(N+ng+1)+1 : ℕ) : ℤ)) (fr+1) (ro : ℤ)) (fr+2) (N : ℤ))
        (fr+3) (T3 : ℤ)) (fr+4) ((fr+5 : ℕ) : ℤ))
      (insert ((fr+4 : ℕ) : ℤ) (insert ((fr+3 : ℕ) : ℤ) (insert ((fr+2 : ℕ) : ℤ)
        (insert ((fr+1 : ℕ) : ℤ) (insert ((fr : ℕ) : ℤ) live)))))) ?_ ?_ (by omega) ?_ ?_
  · refine h2q3crRadix_imeets' (d := d+1) (p := pR) (pCount := pC) (pCopy := pCp) (np := 2) (n := N)
      (key := T3+1) (stride := 3) (cnt := fr+5+2*N) (nb := N+ng+1) (perm := fr+5) dig hR hC hCp
      (by omega) hsw (hW 2 (by omega)) (by omega) (hW 3 (by omega)) (by omega) (by omega) (by omega) ?_ ?_ ?_
    · intro i hi t ht
      obtain ⟨-, h1, -⟩ := hdig i hi t ht
      show (Function.update (Function.update (Function.update (Function.update (Function.update mem fr _) (fr+1) _) (fr+2) _) (fr+3) _) (fr+4) _) _ = _
      rw [hSame _ (by omega)]; exact h1
    · intro i hi t ht
      exact (hdig i hi t ht).2.2
    · intro i hi t ht
      obtain ⟨h0, -, -⟩ := hdig i hi t ht
      simp only [Set.mem_insert_iff]
      right; right; right; right; right; exact h0
  · simp only [List.forall₂_cons, List.Forall₂.nil, and_true]
    refine ⟨ESR.var (by simp [frame, Function.update_apply]), ESR.var (by simp [frame, Function.update_apply]),
      ESR.const (by omega), ESR.var (by simp [frame, Function.update_apply]),
      ESR.var (by simp [frame, Function.update_apply]), ESR.var (by simp [frame, Function.update_apply]),
      ESR.const (by omega), ESR.const (by omega), ESR.const (by omega)⟩
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]
    omega
  · intro ret μ' r' hRet σ' hl hy hm
    obtain ⟨-, hπ, y1, y2, y3, y4⟩ := hRet
    have e2 : σ'.loc 2 = fr := by rw [hy 2 (by norm_num)]; simp [frame, Function.update_apply]
    have hlive : live ⊆ r' := fun z hz => y3 (by
      simp only [Set.mem_insert_iff]; right; right; right; right; right; exact hz)
    have hpre : ∀ z < fr+5, μ' z = (Function.update (Function.update (Function.update (Function.update
        (Function.update mem fr ((fr+5+2*N+(N+ng+1)+1 : ℕ) : ℤ)) (fr+1) (ro : ℤ)) (fr+2) (N : ℤ))
        (fr+3) (T3 : ℤ)) (fr+4) ((fr+5 : ℕ) : ℤ)) z := fun z hz => y1 z hz
    refine IEnds.set trivial (reads_reg (by decide)) (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) ?_
    refine ⟨by simp [Expr.val, e2], hlive, fun z hz => ?_, ?_, ?_, ?_, ?_, ?_, y3 (by simp), y3 (by simp),
      y3 (by simp), y3 (by simp), y3 (by simp), ?_, ?_⟩
    · show σ'.mem z = mem z
      rw [hm, hpre z (by omega), hSame z hz]
    · show σ'.mem fr = _
      rw [hm, hpre fr (by omega)]; simp [Function.update_apply]
    · show σ'.mem (fr+1) = _
      rw [hm, hpre (fr+1) (by omega)]; simp [Function.update_apply]
    · show σ'.mem (fr+2) = _
      rw [hm, hpre (fr+2) (by omega)]; simp [Function.update_apply]
    · show σ'.mem (fr+3) = _
      rw [hm, hpre (fr+3) (by omega)]; simp [Function.update_apply]
    · show σ'.mem (fr+4) = _
      rw [hm, hpre (fr+4) (by omega)]; simp [Function.update_apply]
    · rw [hm] at *
      exact hπ
    · exact y4

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrRowsSortMath` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `rows`, B2: pure facts for the incidence sort
-/

namespace APSPResearch
namespace Frontier

open Light

noncomputable section

theorem h2q3crTab_get {n ng : ℕ} (F : List (Fin n × Fin ng)) (i : ℕ) (hi : i < F.length) :
    (h2q3crTab F)[3*i]? = some (F[i].1.val : ℤ) ∧ (h2q3crTab F)[3*i+1]? = some (i : ℤ) ∧
    (h2q3crTab F)[3*i+2]? = some (F[i].2.val : ℤ) := by
  induction F using List.reverseRecOn generalizing i with
  | nil => simp at hi
  | append_singleton F p ih =>
    rw [h2q3crTab_snoc]
    have hl := h2q3crTab_length F
    by_cases h : i < F.length
    · obtain ⟨a, b, c⟩ := ih i h
      have e : (F ++ [p])[i] = F[i] := List.getElem_append_left h
      rw [e]
      refine ⟨?_, ?_, ?_⟩
      · rw [List.getElem?_append_left (by omega)]; exact a
      · rw [List.getElem?_append_left (by omega)]; exact b
      · rw [List.getElem?_append_left (by omega)]; exact c
    · have hi' : i = F.length := by simp at hi; omega
      subst hi'
      have e : (F ++ [p])[F.length] = p := by simp
      rw [e]
      refine ⟨?_, ?_, ?_⟩
      · rw [List.getElem?_append_right (by omega)]; simp [hl]
      · rw [List.getElem?_append_right (by omega)]
        have : 3*F.length+1-(h2q3crTab F).length = 1 := by omega
        simp [this]
      · rw [List.getElem?_append_right (by omega)]
        have : 3*F.length+2-(h2q3crTab F).length = 2 := by omega
        simp [this]

theorem h2q3cr_ng_le {R ng : ℕ} (rl : Fin R → List (Fin ng)) (h : ∀ s : Fin ng, ∃ z, s ∈ rl z) :
    ng ≤ ∑ z, (rl z).length := by
  have h1 : (Finset.univ : Finset (Fin ng)) ⊆ Finset.univ.biUnion fun z => (rl z).toFinset := by
    intro s _
    obtain ⟨z, hz⟩ := h s
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset]
    exact ⟨z, hz⟩
  calc ng = (Finset.univ : Finset (Fin ng)).card := by simp
    _ ≤ (Finset.univ.biUnion fun z => (rl z).toFinset).card := Finset.card_le_card h1
    _ ≤ ∑ z, (rl z).toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ z, (rl z).length := Finset.sum_le_sum fun z _ => List.toFinset_card_le _

theorem h2q3cr_lex (π : List ℕ) (s : ℕ → ℕ) (nb : ℕ) (hj : ∀ j ∈ π, j < nb)
    (hs : ∀ j ∈ π, s j < nb) (h : (π.map fun j => j + s j*nb).Pairwise (· ≤ ·)) :
    (π.map fun j => (s j, j)).Pairwise (fun a b => a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)) := by
  rw [List.pairwise_map] at h ⊢
  refine h.imp_of_mem fun {a b} ha hb hab => ?_
  have h1 := hj a ha
  have h2 := hj b hb
  rcases lt_trichotomy (s a) (s b) with c | c | c
  · exact Or.inl c
  · right; refine ⟨c, ?_⟩; rw [c] at hab; omega
  · exfalso
    have : (s b+1)*nb ≤ s a*nb := Nat.mul_le_mul_right _ c
    nlinarith

theorem h2q3crCode_two (dig : ℕ → ℕ → ℕ) (nb j : ℕ) :
    l2bkCode (fun i t => if t < 2 then dig i t else 0) nb 2 j = dig j 0+dig j 1*nb := by
  simp [l2bkCode, Finset.sum_range_succ]

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrRowsSortStage` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `rows`, B2: the stage `frontierH2Q3CR_sortInc`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

set_option maxHeartbeats 8000000 in
theorem h2q3crSort_digits {R ng : ℕ} (F : List (Fin R × Fin ng)) {mem : ℕ → ℤ} {live : Set ℤ}
    {T3 N : ℕ} (hTseg : Seg mem T3 (h2q3crTab F)) (hTspan : oracleLightDenseSpan live T3 (3*N))
    (hN : N = F.length) :
    (∀ i < N, ∀ t < 2, ((T3+1+i*3+t : ℕ) : ℤ) ∈ live ∧
        mem (T3+1+i*3+t) = (((mem (T3+1+i*3+t)).toNat : ℕ) : ℤ) ∧
        (mem (T3+1+i*3+t)).toNat < N+ng+1) ∧
    (∀ j (hj : j < N), (mem (T3+1+j*3+0)).toNat = j ∧
        (mem (T3+1+j*3+1)).toNat = (F[j]?.map fun p => p.2.val).getD 0) := by
  have hlen := h2q3crTab_length F
  have hm : ∀ k (hk : k < (h2q3crTab F).length), mem (T3+k) = (h2q3crTab F)[k] :=
    fun k hk => hTseg k hk
  have hsl : ∀ k < 3*N, ((T3+k : ℕ) : ℤ) ∈ live := fun k hk => by
    have := hTspan k (by positivity) (by exact_mod_cast hk); push_cast; simpa using this
  have key : ∀ j (hj : j < N), mem (T3+(3*j+1)) = (j : ℤ) ∧ mem (T3+(3*j+2)) = ((F[j]'(by omega)).2.val : ℤ) := by
    intro j hj
    have hj' : j < F.length := by omega
    obtain ⟨g0, g1, g2⟩ := h2q3crTab_get F j hj'
    have hk1 : 3*j+1 < (h2q3crTab F).length := by omega
    have hk2 : 3*j+2 < (h2q3crTab F).length := by omega
    rw [List.getElem?_eq_getElem hk1] at g1
    rw [List.getElem?_eq_getElem hk2] at g2
    simp at g1 g2
    rw [hm _ hk1, hm _ hk2, g1, g2]
    exact ⟨rfl, rfl⟩
  refine ⟨fun i hi t ht => ?_, fun j hj => ?_⟩
  · obtain ⟨k1, k2⟩ := key i hi
    have hs : (F[i]'(by omega)).2.val < ng := (F[i]'(by omega)).2.isLt
    interval_cases t
    · have e : T3+1+i*3+0 = T3+(3*i+1) := by ring
      rw [e, k1]
      refine ⟨by have := hsl (3*i+1) (by omega); exact_mod_cast this, by simp, by simp; omega⟩
    · have e : T3+1+i*3+1 = T3+(3*i+2) := by ring
      rw [e, k2]
      refine ⟨by have := hsl (3*i+2) (by omega); exact_mod_cast this, by simp, by simp; omega⟩
  · obtain ⟨k1, k2⟩ := key j hj
    have e1 : T3+1+j*3+0 = T3+(3*j+1) := by ring
    have e2 : T3+1+j*3+1 = T3+(3*j+2) := by ring
    rw [e1, e2, k1, k2]
    simp [List.getElem?_eq_getElem (show j < F.length by omega)]

theorem h2q3cr_sizes {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {hc : D.AnchorsCapped} {O : H2MOwner D} {ng : ℕ} {gs : Fin ng → Fin O.groups}
    {slot : ∀ g, O.K g ≃ Fin (O.keys g)} {valPtr : Fin ng → ℕ}
    {rl : Fin (h2QReqs x hp) → List (Fin ng)} {sk : Fin (h2QReqs x hp) → Fin ng → List ℕ}
    {rPtr aPtr : Fin (h2QReqs x hp) → ℕ} {mem : ℕ → ℤ} {live : Set ℤ} {grp rOff aOff ro : ℕ}
    (hT : H2MTabsAt' hc O gs slot valPtr rl sk rPtr aPtr mem live grp rOff aOff ro)
    (L : List (Fin (h2QReqs x hp))) (hNd : L.Nodup) (hCo : ∀ z, z ∈ L) {N : ℕ}
    (hNN : N = (h2q3crFlat rl L).length) :
    N ≤ polyBound 64 32 (foldedScratchOracleTask.pars x) ∧ ng ≤ N := by
  have hflen : (h2q3crFlat rl L).length = ∑ z, (rl z).length := h2q3cr_flat_length rl L hNd hCo
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hrouted, hcap, -⟩ := hT
  exact ⟨by rw [hNN, hflen]; exact hcap.trans (h2Q3_polyBound_n_le 64 32 x), by rw [hNN, hflen]; exact h2q3cr_ng_le rl hrouted⟩

theorem h2q3cr_inc (M : H2MMenu) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {hc : D.AnchorsCapped} {O : H2MOwner D} {ng : ℕ} {gs : Fin ng → Fin O.groups}
    {slot : ∀ g, O.K g ≃ Fin (O.keys g)} {valPtr : Fin ng → ℕ}
    {rl : Fin (h2QReqs x hp) → List (Fin ng)} {sk : Fin (h2QReqs x hp) → Fin ng → List ℕ}
    {rPtr aPtr : Fin (h2QReqs x hp) → ℕ} {mem : ℕ → ℤ} {live : Set ℤ} {grp rOff aOff ro : ℕ}
    (hT : H2MTabsAt' hc O gs slot valPtr rl sk rPtr aPtr mem live grp rOff aOff ro)
    (L : List (Fin (h2QReqs x hp))) (hNd : L.Nodup) (hCo : ∀ z, z ∈ L) {N : ℕ}
    (hNN : N = (h2q3crFlat rl L).length)
    (hInv : H2MInventory M O) (hreg : h2Regular M.N (foldedScratchOracleTask.pars x)) :
    N ≤ h2q3crFlatC2 M*(h2Env (foldedScratchOracleTask.pars x)+1) := by
  have hflen : (h2q3crFlat rl L).length = ∑ z, (rl z).length := h2q3cr_flat_length rl L hNd hCo
  obtain ⟨hinj, -, -, -, -, -, -, -, hrt, -, -, -⟩ := hT
  have hnd' : ∀ z, (rl z).Nodup := fun z => (hrt z).2.2.2.2.1
  have hrr : ∀ z g, g ∈ O.route z ↔ ∃ s ∈ rl z, gs s = g := fun z g => (hrt z).2.2.2.2.2 g
  have hcard := h2q3cr_route_card hinj hnd' hrr
  have := Classical.choose_spec (h2Q3CR_incEnv M) x hp D O hreg hInv
  rw [hNN, hflen, ← hcard]
  exact this

def h2q3crSortK (M : H2MMenu) : ℕ := 424*h2q3crFlatC2 M+1006
def h2q3crSortG (pars : List ℕ) : ℕ := 424*polyBound 64 32 pars+1006

def h2q3crSortNeed (pars : List ℕ) : Need :=
  { word := 0, cells := 7+4*polyBound 64 32 pars, depth := 2 }

theorem h2q3crSortNeed_poly : PolyNeedN h2q3crSortNeed := by
  refine ⟨68, 32, fun pars => ?_⟩
  have e65 : polyBound 65 32 pars = 2*polyBound 64 32 pars := h2Q_polyBound_succ 64 32 pars
  have e66 : polyBound 66 32 pars = 2*polyBound 65 32 pars := h2Q_polyBound_succ 65 32 pars
  have e67 : polyBound 67 32 pars = 2*polyBound 66 32 pars := h2Q_polyBound_succ 66 32 pars
  have e68 : polyBound 68 32 pars = 2*polyBound 67 32 pars := h2Q_polyBound_succ 67 32 pars
  have hp := h2Q_polyBound_pos 64 32 pars
  have hg := h2Q_polyBound_ge 64 32 pars
  refine ⟨?_, ?_, ?_⟩
  · show 0 ≤ _; omega
  · show 7+4*polyBound 64 32 pars ≤ polyBound 68 32 pars
    omega
  · show 2 ≤ polyBound 68 32 pars
    omega

theorem h2q3crSort_clock (M : H2MMenu) {pars : List ℕ} {N' nb : ℕ} (hnb : nb ≤ 2*N'+1)
    (hcap : N' ≤ polyBound 64 32 pars)
    (hreg : h2Regular M.N pars → N' ≤ h2q3crFlatC2 M*(h2Env pars+1)) :
    h2q3crSortTime N' nb ≤ h2Clock (h2q3crSortK M) M.N h2q3crSortG pars := by
  unfold h2Clock h2q3crSortTime h2q3crRadixTime
  by_cases hr : h2Regular M.N pars
  · simp only [hr, ↓reduceIte]
    have h2 := hreg hr
    unfold h2q3crSortK
    nlinarith
  · simp only [hr, ↓reduceIte]
    unfold h2q3crSortG
    omega

set_option maxHeartbeats 32000000 in
def h2q3crSortStage (M : H2MMenu) (ps : PlanStage) :
    H2QStage (H2Q3CRB M ps) (H2Q3CRC M ps) where
  lib := h2q3crSortLib
  entry := 0
  K := h2q3crSortK M
  N := M.N
  g := h2q3crSortG
  need := h2q3crSortNeed
  need_poly := h2q3crSortNeed_poly
  spec base P hInst lim d x _ hp hn source plan b hb mem live r fr hPre hNeed := by
    obtain ⟨ro, fro, rd, frd, ng, grp, rOff, aOff, N, T3, D, hc, F, Tp, G, O, gs, slot, valPtr, rl,
      bl, rPtr, aPtr, L, hSegB, hSpanB, hfro, hrf, hOwn, hNd, hCo, hCt, hrouted, hnd, hNN, hTseg,
      hT3, hTspan⟩ := hPre
    have hOwn' := hOwn
    obtain ⟨hSo, hdo, hfo, hrfo, hNat, hOF, hInv, hTabs⟩ := hOwn'
    have hb0 : P[base+0]? = some (h2q3crSortBody (base+1)) := by
      rw [hInst 0 (by simp [h2q3crSortLib])]; simp [h2q3crSortLib]
    have hb1 : P[base+1]? = some (h2q3crRadixBody (base+2) (base+3)) := by
      rw [hInst 1 (by simp [h2q3crSortLib])]; simp [h2q3crSortLib]
    have hb2 : P[base+2]? = some countSortBody := by
      rw [hInst 2 (by simp [h2q3crSortLib])]; simp [h2q3crSortLib]
    have hb3 : P[base+3]? = some copyBody := by
      rw [hInst 3 (by simp [h2q3crSortLib])]; simp [h2q3crSortLib]
    obtain ⟨hNc, hng⟩ := h2q3cr_sizes hTabs L hNd hCo hNN
    have hcells : fr+(7+4*polyBound 64 32 (foldedScratchOracleTask.pars x)) ≤ lim.space := hNeed.cells
    have hsw : (lim.space : ℤ) ≤ lim.word := hNeed.space
    have hNd2 : d+2 ≤ lim.depth := hNeed.depth
    have e1 : mem (r+1) = ro := by have := hSegB 1 (by simp); simpa using this
    have e2 : mem (r+2) = N := by have := hSegB 2 (by simp); simpa using this
    have e3 : mem (r+3) = T3 := by have := hSegB 3 (by simp); simpa using this
    have e4 : mem (ro+2) = ng := by have := hSo 2 (by simp); simpa using this
    have lr1 : ((r+1 : ℕ) : ℤ) ∈ live := by
      have := hSpanB 1 (by norm_num) (by norm_num); push_cast; simpa using this
    have lr2 : ((r+2 : ℕ) : ℤ) ∈ live := by
      have := hSpanB 2 (by norm_num) (by norm_num); push_cast; simpa using this
    have lr3 : ((r+3 : ℕ) : ℤ) ∈ live := by
      have := hSpanB 3 (by norm_num) (by norm_num); push_cast; simpa using this
    have lro2 : ((ro+2 : ℕ) : ℤ) ∈ live := by
      have := hdo 2 (by norm_num) (by norm_num); push_cast; simpa using this
    obtain ⟨hdigf, hdigv⟩ := h2q3crSort_digits (h2q3crFlat rl L) hTseg hTspan hNN
    have key := h2q3crSort_iends (P := P) (d := d) (b := b) (r := r) (fr := fr) (ro := ro)
      (ng := ng) (N := N) (T3 := T3) (mem := mem) (live := live)
      (dig := fun i t => (mem (T3+1+i*3+t)).toNat) hb1 hb2 hb3 hNd2 hsw
      (by omega) (by omega) (by omega) (by omega) (by omega) e1 lr1 e2 lr2
      e3 lr3 e4 lro2 hdigf
    obtain ⟨σ', t, live', hex, ht, q0, qL, qM, q1, q2, q3, q4, q5, l0, l1', l2', l3', l4',
      ⟨π, hπ, hseg, hsort⟩, hrange⟩ := key
    have hT : t ≤ h2Clock (h2q3crSortK M) M.N h2q3crSortG (foldedScratchOracleTask.pars x) := by
      refine ht.trans (h2q3crSort_clock M (by omega) hNc (fun hreg => ?_))
      exact h2q3cr_inc M hTabs L hNd hCo hNN hInv hreg
    have hπlt : ∀ j ∈ π, j < N := fun j hj => List.mem_range.mp (hπ.mem_iff.mp hj)
    refine ⟨_, hb0, σ', t, live', fr, fr+5+2*N+(N+ng+1)+1, hT, hex, q0, le_rfl, by omega, ?_, q1, l0,
      qM, ?_⟩
    · show _ ≤ fr+(7+4*polyBound 64 32 (foldedScratchOracleTask.pars x))
      omega
    refine ⟨ro, fro, rd, frd, ng, grp, rOff, aOff, N, T3, fr+5, D, hc, F, Tp, G, O, gs, slot,
      valPtr, rl, bl, rPtr, aPtr, L, π, ?_, ?_, by omega, by omega, ?_, hNd, hCo, hCt, hrouted, hnd,
      hNN, ?_, by omega, ?_, hπ, hseg, by omega, ?_, ?_⟩
    · intro i hi
      simp only [List.length_cons, List.length_nil] at hi
      interval_cases i
      · simpa using q1
      · simpa using q2
      · simpa using q3
      · simpa using q4
      · simpa using q5
    · intro i h0 hi
      obtain ⟨t', rfl⟩ : ∃ t' : ℕ, i = t' := ⟨i.toNat, by omega⟩
      have : t' < 5 := by exact_mod_cast hi
      interval_cases t'
      · simpa using l0
      · simpa using l1'
      · simpa using l2'
      · simpa using l3'
      · simpa using l4'
    · exact H2MOwnedAt'.frame hOwn (fun z hz => qM z (by omega)) qL
    · intro i hi
      have hl := h2q3crTab_length (h2q3crFlat rl L)
      rw [qM (T3+i) (by omega)]
      exact hTseg i hi
    · intro i h0 hi
      exact qL (hTspan i h0 hi)
    · intro i h0 hi
      have := hrange i h0 hi
      simpa using this
    · have hcode : π.map (l2bkCode (fun i t => if t < 2 then (mem (T3+1+i*3+t)).toNat else 0)
          (N+ng+1) 2) = π.map fun j => j + (((h2q3crFlat rl L)[j]?.map fun p => p.2.val).getD 0)*(N+ng+1) := by
        refine List.map_congr_left fun j hj => ?_
        rw [h2q3crCode_two (fun i t => (mem (T3+1+i*3+t)).toNat)]
        obtain ⟨d0, d1⟩ := hdigv j (hπlt j hj)
        simp only [d0, d1]
      rw [hcode] at hsort
      refine h2q3cr_lex π _ (N+ng+1) (fun j hj => by have := hπlt j hj; omega) (fun j hj => ?_) hsort
      have := (hdigf j (hπlt j hj) 1 (by norm_num)).2.2
      rw [(hdigv j (hπlt j hj)).2] at this
      exact this

/-- (B2, native M) -/
theorem frontierH2Q3CR_sortInc_proof (M : H2MMenu) (ps : PlanStage) :
    Nonempty (H2QStage (H2Q3CRB M ps) (H2Q3CRC M ps)) := ⟨h2q3crSortStage M ps⟩

end
end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierH2Q3CR_sortInc_proof

end

/-! ### merged from `FrontierH2_Q3_CsrRowsScanSeq` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `rows`, B3: the sequences of the scan

For the sorted entries `k < N` with group `sq k` and word id `wq k`: the group start `gst`, the
row `row` and the block start `bst` of entry `k`, with their basic facts (`sq` is monotone).
-/

namespace APSPResearch
namespace Frontier

noncomputable section

section
variable (sq : ℕ → ℕ) (wq : ℕ → ℤ)

def h2q3crsGst : ℕ → ℕ
  | 0 => 0
  | k+1 => if sq (k+1) = sq k then h2q3crsGst k else k+1

def h2q3crsRow : ℕ → ℕ
  | 0 => 0
  | k+1 => if sq (k+1) ≠ sq k then 0 else if wq (k+1) ≠ wq k then h2q3crsRow k + 1 else h2q3crsRow k

def h2q3crsBst : ℕ → ℕ
  | 0 => 0
  | k+1 => if sq (k+1) ≠ sq k ∨ wq (k+1) ≠ wq k then k+1 else h2q3crsBst k

/-- Entry `k` opens a new group. -/
def h2q3crsNg (k : ℕ) : Prop := k = 0 ∨ sq k ≠ sq (k-1)
/-- Entry `k` opens a new block (row). -/
def h2q3crsBlk (k : ℕ) : Prop := h2q3crsNg sq k ∨ wq k ≠ wq (k-1)

end

section
variable {sq : ℕ → ℕ} {wq : ℕ → ℤ} {N : ℕ}


theorem h2q3crsGst_succ (k : ℕ) : h2q3crsGst sq (k+1) = if sq (k+1) = sq k then h2q3crsGst sq k else k+1 := rfl
theorem h2q3crsRow_succ (k : ℕ) : h2q3crsRow sq wq (k+1) = if sq (k+1) ≠ sq k then 0 else if wq (k+1) ≠ wq k then h2q3crsRow sq wq k + 1 else h2q3crsRow sq wq k := rfl
theorem h2q3crsBst_succ (k : ℕ) : h2q3crsBst sq wq (k+1) = if sq (k+1) ≠ sq k ∨ wq (k+1) ≠ wq k then k+1 else h2q3crsBst sq wq k := rfl

theorem h2q3crsNg_succ (k : ℕ) : h2q3crsNg sq (k+1) ↔ sq (k+1) ≠ sq k := by
  simp [h2q3crsNg]

theorem h2q3crsBlk_succ (k : ℕ) : h2q3crsBlk sq wq (k+1) ↔ sq (k+1) ≠ sq k ∨ wq (k+1) ≠ wq k := by
  simp [h2q3crsBlk, h2q3crsNg]

theorem h2q3crsGst_le (k : ℕ) : h2q3crsGst sq k ≤ k := by
  induction k with
  | zero => simp [h2q3crsGst]
  | succ k ih => simp only [h2q3crsGst_succ]; split_ifs <;> omega

theorem h2q3crsGst_sq (k : ℕ) : sq (h2q3crsGst sq k) = sq k := by
  induction k with
  | zero => simp [h2q3crsGst]
  | succ k ih => simp only [h2q3crsGst_succ]; split_ifs with h <;> simp [h, ih]

theorem h2q3crsRow_add (k : ℕ) : h2q3crsRow sq wq k + h2q3crsGst sq k ≤ k := by
  induction k with
  | zero => simp [h2q3crsRow, h2q3crsGst]
  | succ k ih => simp only [h2q3crsRow_succ, h2q3crsGst_succ]; split_ifs <;> omega

theorem h2q3crsBst_le (k : ℕ) : h2q3crsBst sq wq k ≤ k := by
  induction k with
  | zero => simp [h2q3crsBst]
  | succ k ih => simp only [h2q3crsBst_succ]; split_ifs <;> omega

theorem h2q3crsBst_props (k : ℕ) : sq (h2q3crsBst sq wq k) = sq k ∧ wq (h2q3crsBst sq wq k) = wq k ∧
    h2q3crsRow sq wq (h2q3crsBst sq wq k) = h2q3crsRow sq wq k ∧
    h2q3crsGst sq (h2q3crsBst sq wq k) = h2q3crsGst sq k ∧ h2q3crsBlk sq wq (h2q3crsBst sq wq k) := by
  induction k with
  | zero => simp [h2q3crsBst, h2q3crsBlk, h2q3crsNg]
  | succ k ih =>
    obtain ⟨a, b, c, d, e⟩ := ih
    simp only [h2q3crsBst_succ, h2q3crsRow_succ, h2q3crsGst_succ]
    by_cases h1 : sq (k+1) ≠ sq k
    · simp [h1, h2q3crsBlk, h2q3crsNg, h2q3crsRow_succ, h2q3crsGst_succ]
    · push Not at h1
      by_cases h2 : wq (k+1) ≠ wq k
      · simp [h1, h2, h2q3crsBlk, h2q3crsNg, h2q3crsRow_succ, h2q3crsGst_succ]
      · push Not at h2
        simp [h1, h2, a, b, c, d, e, h2q3crsRow_succ, h2q3crsGst_succ]

theorem h2q3crsGst_same (hm : ∀ i j, i ≤ j → j < N → sq i ≤ sq j) :
    ∀ k, k < N → ∀ a ≤ k, sq a = sq k → h2q3crsGst sq a = h2q3crsGst sq k := by
  intro k
  induction k with
  | zero => intro _ a ha _; obtain rfl : a = 0 := by omega
            rfl
  | succ k ih =>
    intro hk a ha hs
    by_cases hae : a = k+1
    · rw [hae]
    · have hak : a ≤ k := by omega
      by_cases h : sq (k+1) = sq k
      · have := ih (by omega) a hak (by rw [hs, h])
        rw [this]; simp only [h2q3crsGst_succ]; simp [h]
      · exfalso
        have h1 := hm a k hak (by omega)
        have h2 := hm k (k+1) (by omega) hk
        omega

theorem h2q3crsGst_min (hm : ∀ i j, i ≤ j → j < N → sq i ≤ sq j) :
    ∀ k, k < N → ∀ a ≤ k, sq a = sq k → h2q3crsGst sq k ≤ a := by
  intro k hk a ha hs
  rw [← h2q3crsGst_same hm k hk a ha hs]
  exact h2q3crsGst_le a

theorem h2q3crsRow_mono (hm : ∀ i j, i ≤ j → j < N → sq i ≤ sq j) :
    ∀ k, k < N → ∀ a ≤ k, sq a = sq k → h2q3crsRow sq wq a ≤ h2q3crsRow sq wq k := by
  intro k
  induction k with
  | zero => intro _ a ha _; obtain rfl : a = 0 := by omega
            exact le_rfl
  | succ k ih =>
    intro hk a ha hs
    by_cases hae : a = k+1
    · rw [hae]
    · have hak : a ≤ k := by omega
      by_cases h : sq (k+1) = sq k
      · have := ih (by omega) a hak (by rw [hs, h])
        simp only [h2q3crsRow_succ]; split_ifs <;> omega
      · exfalso
        have h1 := hm a k hak (by omega)
        have h2 := hm k (k+1) (by omega) hk
        omega

/-- Address `A i` of the row of entry `i` within the representatives table. -/
theorem h2q3crsA_lt (hm : ∀ i j, i ≤ j → j < N → sq i ≤ sq j) {i k : ℕ} (hik : i < k) (hk : k < N)
    (hb : h2q3crsBlk sq wq k) :
    h2q3crsGst sq i + h2q3crsRow sq wq i < h2q3crsGst sq k + h2q3crsRow sq wq k := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k'+1 := ⟨k-1, by omega⟩
  rw [h2q3crsBlk_succ] at hb
  have hi := h2q3crsRow_add (sq := sq) (wq := wq) i
  have hr := h2q3crsRow_add (sq := sq) (wq := wq) (k+1)
  have hgs := h2q3crsGst_sq (sq := sq) (k+1)
  have hmk := hm k (k+1) (by omega) hk
  by_cases hsi : sq i = sq (k+1)
  · have h : sq (k+1) = sq k := by
      have h1 := hm i k (by omega) (by omega)
      omega
    have e1 := h2q3crsGst_same hm (k+1) hk i (by omega) hsi
    have e2 := h2q3crsRow_mono (wq := wq) hm k (by omega) i (by omega) (by omega)
    have hw' : wq (k+1) ≠ wq k := by tauto
    have hg := h2q3crsGst_succ (sq := sq) k
    have hw := h2q3crsRow_succ (sq := sq) (wq := wq) k
    rw [if_pos h] at hg
    rw [if_neg (by simpa using h), if_pos hw'] at hw
    omega
  · have hik' := hm i (k+1) (by omega) hk
    have hlt : i < h2q3crsGst sq (k+1) := by
      by_contra hc
      have := hm (h2q3crsGst sq (k+1)) i (by omega) (by omega)
      omega
    omega

theorem h2q3crsRow_cover : ∀ k, ∀ p ≤ h2q3crsRow sq wq k, ∃ i ≤ k, sq i = sq k ∧
    h2q3crsRow sq wq i = p ∧ h2q3crsGst sq i = h2q3crsGst sq k := by
  intro k
  induction k with
  | zero => intro p hp; simp [h2q3crsRow] at hp; exact ⟨0, le_rfl, rfl, by simp [h2q3crsRow, hp], rfl⟩
  | succ k ih =>
    intro p hp
    simp only [h2q3crsRow_succ]at hp
    by_cases h1 : sq (k+1) ≠ sq k
    · simp only [h1, ne_eq, not_false_eq_true, ite_true] at hp
      refine ⟨k+1, le_rfl, rfl, ?_, rfl⟩
      simp only [h2q3crsRow_succ]; simp [h1]; omega
    · push Not at h1
      by_cases h2 : wq (k+1) ≠ wq k
      · simp only [h1, ne_eq, not_true_eq_false, ite_false, h2, not_false_eq_true, ite_true] at hp
        by_cases hpe : p = h2q3crsRow sq wq k + 1
        · refine ⟨k+1, le_rfl, rfl, ?_, rfl⟩
          simp only [h2q3crsRow_succ]; simp [h1, h2, hpe]
        · obtain ⟨i, hi, e1, e2, e3⟩ := ih p (by omega)
          refine ⟨i, by omega, by rw [e1, h1], e2, ?_⟩
          rw [e3]; simp only [h2q3crsGst_succ]; simp [h1]
      · push Not at h2
        simp only [h1, ne_eq, not_true_eq_false, ite_false, h2, not_true_eq_false, ite_false] at hp
        obtain ⟨i, hi, e1, e2, e3⟩ := ih p hp
        refine ⟨i, by omega, by rw [e1, h1], e2, ?_⟩
        rw [e3]; simp only [h2q3crsGst_succ]; simp [h1]

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrRowsScanMem` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `rows`, B3: the memory model of the scan

`h2q3crsMem` is the memory after `k` entries as the exact chain of updates the program performs
(group start, new block, tail). `H2q3crsInv` is what these updates establish.
-/

namespace APSPResearch
namespace Frontier

noncomputable section

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical

structure H2q3crsCfg where
  rowT : ℕ
  Wb : ℕ
  Ib : ℕ
  sq : ℕ → ℕ
  zq : ℕ → ℕ
  wq : ℕ → ℤ

namespace H2q3crsCfg
variable (c : H2q3crsCfg)

abbrev g (k : ℕ) : ℕ := h2q3crsGst c.sq k
abbrev r (k : ℕ) : ℕ := h2q3crsRow c.sq c.wq k
abbrev A (k : ℕ) : ℕ := c.g k + c.r k

/-- Group start stores. -/
def gStep (k : ℕ) (m : ℕ → ℤ) : ℕ → ℤ :=
  if h2q3crsNg c.sq k then
    Function.update (Function.update m (c.rowT+4*c.sq k) ((c.Wb+k : ℕ) : ℤ))
      (c.rowT+4*c.sq k+2) ((c.Ib+2*k : ℕ) : ℤ)
  else m

/-- New block store. -/
def nStep (k : ℕ) (m : ℕ → ℤ) : ℕ → ℤ :=
  if h2q3crsBlk c.sq c.wq k then Function.update m (c.Wb+c.A k) (c.zq k : ℤ) else m

/-- The tail stores. -/
def tStep (k : ℕ) (m : ℕ → ℤ) : ℕ → ℤ :=
  Function.update (Function.update (Function.update (Function.update m (c.Ib+2*k) (c.zq k : ℤ))
    (c.Ib+2*k+1) (c.r k : ℤ)) (c.rowT+4*c.sq k+1) ((c.r k+1 : ℕ) : ℤ))
    (c.rowT+4*c.sq k+3) ((k+1-c.g k : ℕ) : ℤ)

def step (k : ℕ) (m : ℕ → ℤ) : ℕ → ℤ := c.tStep k (c.nStep k (c.gStep k m))

def mem (m0 : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0 => m0
  | k+1 => c.step k (mem m0 k)

/-- What the first `k` steps establish. -/
def Inv (m : ℕ → ℤ) (k : ℕ) : Prop :=
  (∀ i < k, m (c.Ib+2*i) = (c.zq i : ℤ) ∧ m (c.Ib+2*i+1) = (c.r i : ℤ)) ∧
  (∀ i < k, m (c.Wb+c.A i) = (c.zq (h2q3crsBst c.sq c.wq i) : ℤ)) ∧
  (∀ i < k, (i+1 = k ∨ c.sq (i+1) ≠ c.sq i) →
    m (c.rowT+4*c.sq i) = ((c.Wb+c.g i : ℕ) : ℤ) ∧ m (c.rowT+4*c.sq i+1) = ((c.r i+1 : ℕ) : ℤ) ∧
    m (c.rowT+4*c.sq i+2) = ((c.Ib+2*c.g i : ℕ) : ℤ) ∧ m (c.rowT+4*c.sq i+3) = ((i+1-c.g i : ℕ) : ℤ))

theorem Inv_zero (m : ℕ → ℤ) : c.Inv m 0 := ⟨fun i hi => by omega, fun i hi => by omega,
  fun i hi => by omega⟩

variable {c} {ng N : ℕ}

theorem step_old {k : ℕ} {m : ℕ → ℤ} {x : ℕ} (h1 : h2q3crsNg c.sq k → x ≠ c.rowT+4*c.sq k)
    (h2 : x ≠ c.rowT+4*c.sq k+1) (h3 : h2q3crsNg c.sq k → x ≠ c.rowT+4*c.sq k+2) (h4 : x ≠ c.rowT+4*c.sq k+3)
    (h5 : h2q3crsBlk c.sq c.wq k → x ≠ c.Wb+c.A k) (h6 : x ≠ c.Ib+2*k) (h7 : x ≠ c.Ib+2*k+1) :
    c.step k m x = m x := by
  by_cases hn : h2q3crsNg c.sq k <;> by_cases hb : h2q3crsBlk c.sq c.wq k <;>
    simp only [step, tStep, nStep, gStep, hn, hb, ite_true, ite_false, Function.update_apply] <;>
    (try have h5' := h5 hb) <;> (try have h1' := h1 hn) <;> (try have h3' := h3 hn) <;>
    split_ifs <;> first | rfl | omega

theorem step_t1 (k : ℕ) (m : ℕ → ℤ) : c.step k m (c.rowT+4*c.sq k+1) = ((c.r k+1 : ℕ) : ℤ) := by
  unfold step tStep; simp only [Function.update_apply]
  split_ifs <;> first | rfl | omega

theorem step_t3 (k : ℕ) (m : ℕ → ℤ) : c.step k m (c.rowT+4*c.sq k+3) = ((k+1-c.g k : ℕ) : ℤ) := by
  unfold step tStep; simp only [Function.update_apply]
  split_ifs <;> first | rfl | omega

theorem step_i0 (k : ℕ) (m : ℕ → ℤ) (hb : c.Ib+2*k ≠ c.rowT+4*c.sq k+1)
    (hb' : c.Ib+2*k ≠ c.rowT+4*c.sq k+3) : c.step k m (c.Ib+2*k) = (c.zq k : ℤ) := by
  unfold step tStep; simp only [Function.update_apply]
  split_ifs <;> first | rfl | omega

theorem step_i1 (k : ℕ) (m : ℕ → ℤ) (hb : c.Ib+2*k+1 ≠ c.rowT+4*c.sq k+1)
    (hb' : c.Ib+2*k+1 ≠ c.rowT+4*c.sq k+3) : c.step k m (c.Ib+2*k+1) = (c.r k : ℤ) := by
  unfold step tStep; simp only [Function.update_apply]
  split_ifs <;> first | rfl | omega

theorem step_w {k : ℕ} (m : ℕ → ℤ) (hk : h2q3crsBlk c.sq c.wq k)
    (h1 : c.Wb+c.A k ≠ c.rowT+4*c.sq k+1) (h3 : c.Wb+c.A k ≠ c.rowT+4*c.sq k+3)
    (h6 : c.Wb+c.A k ≠ c.Ib+2*k) (h7 : c.Wb+c.A k ≠ c.Ib+2*k+1) :
    c.step k m (c.Wb+c.A k) = (c.zq k : ℤ) := by
  unfold step tStep nStep gStep
  simp only [Function.update_apply, if_pos hk]
  split_ifs <;> first | rfl | omega

theorem step_g {k : ℕ} (m : ℕ → ℤ) (hk : h2q3crsNg c.sq k)
    (h1 : c.rowT+4*c.sq k ≠ c.Ib+2*k) (h2 : c.rowT+4*c.sq k ≠ c.Ib+2*k+1)
    (h3 : c.rowT+4*c.sq k ≠ c.Wb+c.A k) (h4 : c.rowT+4*c.sq k+2 ≠ c.Ib+2*k)
    (h5 : c.rowT+4*c.sq k+2 ≠ c.Ib+2*k+1) (h6 : c.rowT+4*c.sq k+2 ≠ c.Wb+c.A k)
    (hA : c.A k = k) (hg : c.g k = k) :
    c.step k m (c.rowT+4*c.sq k) = ((c.Wb+c.g k : ℕ) : ℤ) ∧
    c.step k m (c.rowT+4*c.sq k+2) = ((c.Ib+2*c.g k : ℕ) : ℤ) := by
  have hb : h2q3crsBlk c.sq c.wq k := Or.inl hk
  unfold step tStep nStep gStep
  simp only [Function.update_apply, if_pos hk, if_pos hb]
  constructor <;> split_ifs <;> first | rfl | omega


theorem ng_eq {k : ℕ} (hk : h2q3crsNg c.sq k) : c.g k = k ∧ c.r k = 0 := by
  rcases k with _ | k
  · simp [H2q3crsCfg.g, H2q3crsCfg.r, h2q3crsGst, h2q3crsRow]
  · rw [h2q3crsNg_succ] at hk
    simp [H2q3crsCfg.g, H2q3crsCfg.r, h2q3crsGst_succ, h2q3crsRow_succ, hk]

theorem notblk {k : ℕ} (hk : ¬ h2q3crsBlk c.sq c.wq (k+1)) :
    c.sq (k+1) = c.sq k ∧ c.g (k+1) = c.g k ∧ c.r (k+1) = c.r k ∧
    h2q3crsBst c.sq c.wq (k+1) = h2q3crsBst c.sq c.wq k := by
  rw [h2q3crsBlk_succ] at hk
  push Not at hk
  simp [H2q3crsCfg.g, H2q3crsCfg.r, h2q3crsGst_succ, h2q3crsRow_succ, h2q3crsBst_succ, hk]

theorem blk_bst {k : ℕ} (hk : h2q3crsBlk c.sq c.wq k) : h2q3crsBst c.sq c.wq k = k := by
  rcases k with _ | k
  · simp [h2q3crsBst]
  · rw [h2q3crsBlk_succ] at hk
    simp [h2q3crsBst_succ, hk]

theorem ng_succ {k : ℕ} (hk : ¬ h2q3crsNg c.sq (k+1)) : c.sq (k+1) = c.sq k ∧ c.g (k+1) = c.g k := by
  rw [h2q3crsNg_succ] at hk
  push Not at hk
  simp [H2q3crsCfg.g, h2q3crsGst_succ, hk]

variable (hm : ∀ i j, i ≤ j → j < N → c.sq i ≤ c.sq j) (hsn : ∀ i < N, c.sq i < ng)
  (hRW : c.rowT+4*ng ≤ c.Wb) (hWI : c.Wb+N ≤ c.Ib)

include hm hsn hRW hWI in
theorem Inv_step {k : ℕ} (hk : k < N) {m : ℕ → ℤ} (h : c.Inv m k) : c.Inv (c.step k m) (k+1) := by
  obtain ⟨I1, I2, I3⟩ := h
  have hsk := hsn k hk
  have hAi : ∀ i, c.A i ≤ i := fun i => by
    have := h2q3crsRow_add (sq := c.sq) (wq := c.wq) i
    simp only [H2q3crsCfg.A, H2q3crsCfg.g, H2q3crsCfg.r]; omega
  have hAk' := hAi k
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi hc => ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · have o := I1 i hi
      have hAi' := hAi i
      refine ⟨?_, ?_⟩
      · rw [c.step_old (fun _ => by omega) (by omega) (fun _ => by omega) (by omega) (fun _ => by omega) (by omega) (by omega)]; exact o.1
      · rw [c.step_old (fun _ => by omega) (by omega) (fun _ => by omega) (by omega) (fun _ => by omega) (by omega) (by omega)]; exact o.2
    · exact ⟨c.step_i0 i m (by omega) (by omega), c.step_i1 i m (by omega) (by omega)⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · have o := I2 i hi
      have hAi' := hAi i
      rw [c.step_old (fun _ => by omega) (by omega) (fun _ => by omega) (by omega)
        (fun hb => by have := h2q3crsA_lt (wq := c.wq) hm hi hk hb; simp only [H2q3crsCfg.A, H2q3crsCfg.g, H2q3crsCfg.r]; omega)
        (by omega) (by omega)]
      exact o
    · by_cases hb : h2q3crsBlk c.sq c.wq i
      · rw [c.step_w m hb (by omega) (by omega) (by omega) (by omega), blk_bst hb]
      · rcases i with _ | i
        · exact absurd (Or.inl (Or.inl rfl)) hb
        · obtain ⟨e1, e2, e3, e4⟩ := notblk hb
          have eA : c.A (i+1) = c.A i := by simp only [H2q3crsCfg.A, H2q3crsCfg.g, H2q3crsCfg.r] at *; omega
          rw [c.step_old (fun _ => by omega) (by omega) (fun _ => by omega) (by omega) (fun hb' => absurd hb' hb) (by omega) (by omega)]
          rw [eA, e4]
          exact I2 i (by omega)
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · have hc' : c.sq (i+1) ≠ c.sq i := by
        rcases hc with hc | hc
        · omega
        · exact hc
      obtain ⟨o0, o1, o2, o3⟩ := I3 i hi (Or.inr hc')
      have h1 := hm i (i+1) (by omega) (by omega)
      have h2 := hm (i+1) k (by omega) hk
      have hsi := hsn i (by omega)
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [c.step_old (fun _ => by omega) (by omega) (fun _ => by omega) (by omega) (fun _ => by omega) (by omega) (by omega)]; exact o0
      · rw [c.step_old (fun _ => by omega) (by omega) (fun _ => by omega) (by omega) (fun _ => by omega) (by omega) (by omega)]; exact o1
      · rw [c.step_old (fun _ => by omega) (by omega) (fun _ => by omega) (by omega) (fun _ => by omega) (by omega) (by omega)]; exact o2
      · rw [c.step_old (fun _ => by omega) (by omega) (fun _ => by omega) (by omega) (fun _ => by omega) (by omega) (by omega)]; exact o3
    · refine ⟨?_, c.step_t1 i m, ?_, c.step_t3 i m⟩
      · by_cases hn : h2q3crsNg c.sq i
        · obtain ⟨hg, hr⟩ := ng_eq hn
          have hA : c.A i = i := by simp only [H2q3crsCfg.A]; omega
          exact (c.step_g m hn (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hA hg).1
        · rcases i with _ | i
          · exact absurd (Or.inl rfl) hn
          · obtain ⟨e1, e2⟩ := ng_succ hn
            obtain ⟨o0, -, -, -⟩ := I3 i (by omega) (Or.inl rfl)
            rw [c.step_old (fun h => absurd h hn) (by omega) (fun h => absurd h hn) (by omega) (fun _ => by omega) (by omega) (by omega)]
            rw [e1, e2]; exact o0
      · by_cases hn : h2q3crsNg c.sq i
        · obtain ⟨hg, hr⟩ := ng_eq hn
          have hA : c.A i = i := by simp only [H2q3crsCfg.A]; omega
          exact (c.step_g m hn (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hA hg).2
        · rcases i with _ | i
          · exact absurd (Or.inl rfl) hn
          · obtain ⟨e1, e2⟩ := ng_succ hn
            obtain ⟨-, -, o2, -⟩ := I3 i (by omega) (Or.inl rfl)
            rw [c.step_old (fun h => absurd h hn) (by omega) (fun h => absurd h hn) (by omega) (fun _ => by omega) (by omega) (by omega)]
            rw [e1, e2]; exact o2

include hm hsn hRW hWI in
theorem Inv_mem (m0 : ℕ → ℤ) : ∀ k ≤ N, c.Inv (c.mem m0 k) k := by
  intro k
  induction k with
  | zero => intro _; exact c.Inv_zero _
  | succ k ih => intro hk; exact Inv_step hm hsn hRW hWI (by omega) (ih (by omega))


/-- The cells the scan has written are in the reads set. -/
def TInv (r : Set ℤ) (k : ℕ) : Prop :=
  (∀ i < k, ((c.Ib+2*i : ℕ) : ℤ) ∈ r ∧ ((c.Ib+2*i+1 : ℕ) : ℤ) ∈ r) ∧
  (∀ i < k, ((c.Wb+c.A i : ℕ) : ℤ) ∈ r) ∧
  (∀ i < k, ∀ t < 4, ((c.rowT+4*c.sq i+t : ℕ) : ℤ) ∈ r)

theorem TInv_zero (r : Set ℤ) : c.TInv r 0 := ⟨fun i hi => by omega, fun i hi => by omega,
  fun i hi => by omega⟩

theorem TInv_step {k : ℕ} {r r' : Set ℤ} (h : c.TInv r k) (hr : r ⊆ r')
    (h1 : ((c.Ib+2*k : ℕ) : ℤ) ∈ r') (h2 : ((c.Ib+2*k+1 : ℕ) : ℤ) ∈ r')
    (h3 : h2q3crsBlk c.sq c.wq k → ((c.Wb+c.A k : ℕ) : ℤ) ∈ r')
    (h4 : ∀ t < 4, ((c.rowT+4*c.sq k+t : ℕ) : ℤ) ∈ r') : c.TInv r' (k+1) := by
  obtain ⟨T1, T2, T3⟩ := h
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact ⟨hr (T1 i hi).1, hr (T1 i hi).2⟩
    · exact ⟨h1, h2⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact hr (T2 i hi)
    · by_cases hb : h2q3crsBlk c.sq c.wq i
      · exact h3 hb
      · rcases i with _ | i
        · exact absurd (Or.inl (Or.inl rfl)) hb
        · obtain ⟨e1, e2, e3, e4⟩ := notblk hb
          have eA : c.A (i+1) = c.A i := by simp only [H2q3crsCfg.A, H2q3crsCfg.g, H2q3crsCfg.r] at *; omega
          rw [eA]; exact hr (T2 i (by omega))
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact fun t ht => hr (T3 i hi t ht)
    · exact h4

end H2q3crsCfg

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrRowsScanCode` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `rows`, B3: the scan program and its fragments

Frame `[b, r, fr]`, `r = [fr_C, ro, N, T3, permT]`. Registers: `3 N, 4 T3, 5 permT, 6 ro, 7 ng,
8 rd, 9 dsc, 10 widTab, 11 rowT, 12 Wb, 13 Ib, 14 rec`, loop `15 k`, `16 gs, 17 rows, 18 ps+1,
19 pw`, entry `20 j, 21 z, 22 s, 23 w, 24 s+1`.
```
for k < N: j := M(permT+k) ; z := M(T3+3j) ; s := M(T3+3j+2) ; w := M(widTab+z) ; s1 := s+1
  if s1 = ps1 then (if w = pw then skip else NB) else (G ; NB)
  tail
G  : gs := k ; rows := 0 ; ps1 := s1 ; M(rowT+4s) := Wb+k ; M(rowT+4s+2) := Ib+2k
NB : M(Wb+gs+rows) := z ; rows++
tail: M(Ib+2k) := z ; M(Ib+2k+1) := rows-1 ; M(rowT+4s+1) := rows ; M(rowT+4s+3) := k+1-gs ; pw := w
```
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

def h2q3crsNB : Stmt :=
  .store (v 12 +' v 16 +' v 17) (v 21) ;; .set 17 (v 17 +' k 1)

def h2q3crsG : Stmt :=
  .set 16 (v 15) ;; .set 17 (k 0) ;; .set 18 (v 24) ;;
  .store (v 11 +' k 4 *' v 22) (v 12 +' v 15) ;;
  .store (v 11 +' k 4 *' v 22 +' k 2) (v 13 +' k 2 *' v 15)

def h2q3crsTail : Stmt :=
  .store (v 13 +' k 2 *' v 15) (v 21) ;; .store (v 13 +' k 2 *' v 15 +' k 1) (v 17 -' k 1) ;;
  .store (v 11 +' k 4 *' v 22 +' k 1) (v 17) ;;
  .store (v 11 +' k 4 *' v 22 +' k 3) (v 15 +' k 1 -' v 16) ;; .set 19 (v 23)

def h2q3crsLoads : Stmt :=
  .set 20 (M (v 5 +' v 15)) ;; .set 21 (M (v 4 +' k 3 *' v 20)) ;;
  .set 22 (M (v 4 +' k 3 *' v 20 +' k 2)) ;; .set 23 (M (v 10 +' v 21)) ;; .set 24 (v 22 +' k 1)

def h2q3crsIte : Stmt :=
  .ite (v 24 =' v 18) (.ite (v 23 =' v 19) .skip h2q3crsNB) (h2q3crsG ;; h2q3crsNB)

def h2q3crsBody : Stmt := h2q3crsLoads ;; h2q3crsIte ;; h2q3crsTail

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem IEnds.h2crIteEq {σ : State} {r : Set ℤ} {T : ℕ} {a b : Expr} {s₁ s₂ : Stmt}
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

theorem h2q3crsNB_iends {σ : State} {r : Set ℤ} {Wb gs rows z : ℕ} (hsw : (lim.space : ℤ) ≤ lim.word)
    (h12 : σ.loc 12 = Wb) (h16 : σ.loc 16 = gs) (h17 : σ.loc 17 = rows) (h21 : σ.loc 21 = z)
    (hb : Wb+gs+rows < lim.space) :
    IEnds lim P d h2q3crsNB σ r 40 fun σ' r' =>
      σ' = ⟨Function.update σ.loc 17 ((rows+1 : ℕ) : ℤ),
        Function.update σ.mem (Wb+gs+rows) (z : ℤ)⟩ ∧ r' = insert ((Wb+gs+rows : ℕ) : ℤ) r := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  unfold h2q3crsNB
  refine IEnds.h2crStore (b := Wb+gs+rows) (z := (z : ℤ))
    (ESR.addN (a := v 12 +' v 16) (b := v 17) (za := Wb+gs) (zb := rows)
      (ESR.addN (ESR.var h12) (ESR.var h16) (hW _ (by omega))) (ESR.var h17) (hW _ (by omega)))
    (ESR.var h21) hb (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crSetLast (z := ((rows+1 : ℕ) : ℤ)) (ESR.addN (a := v 17) (b := k 1) (za := rows) (zb := 1)
    (ESR.var (by simpa using h17)) (ESR.const (by omega)) (hW _ (by omega))) (by simp only [Expr.cost]; omega) ?_
  exact ⟨rfl, rfl⟩


theorem IEnds.h2crStoreL {σ : State} {r : Set ℤ} {T : ℕ} {a e : Expr} {Q : State → Set ℤ → Prop}
    {b : ℕ} {z : ℤ} (ha : ESR lim σ r a (b : ℤ)) (he : ESR lim σ r e z) (hb : b < lim.space)
    (hT : a.cost+e.cost+1 ≤ T)
    (h : Q ⟨σ.loc, Function.update σ.mem b z⟩ (insert (b : ℤ) r)) :
    IEnds lim P d (.store a e) σ r T Q := by
  refine IEnds.store ha.1 he.1 ?_ ha.2.2 he.2.2 hT ?_
  · rw [ha.2.1]; exact ⟨Int.natCast_nonneg b, by exact_mod_cast hb⟩
  · rw [ha.2.1, he.2.1, Int.toNat_natCast]
    exact h

theorem h2q3crsG_iends {σ : State} {r : Set ℤ} {rowT Wb Ib kk s : ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (h11 : σ.loc 11 = rowT) (h12 : σ.loc 12 = Wb) (h13 : σ.loc 13 = Ib) (h15 : σ.loc 15 = kk)
    (h22 : σ.loc 22 = s) (h24 : σ.loc 24 = ((s+1 : ℕ) : ℤ))
    (h4 : 4 ≤ lim.space) (hb : rowT+4*s+2 < lim.space) (hb2 : Wb+kk < lim.space) (hb3 : Ib+2*kk < lim.space) :
    IEnds lim P d h2q3crsG σ r 60 fun σ' r' =>
      σ' = ⟨Function.update (Function.update (Function.update σ.loc 16 (kk : ℤ)) 17 0) 18 ((s+1 : ℕ) : ℤ),
        Function.update (Function.update σ.mem (rowT+4*s) ((Wb+kk : ℕ) : ℤ)) (rowT+4*s+2) ((Ib+2*kk : ℕ) : ℤ)⟩ ∧
      r' = insert ((rowT+4*s+2 : ℕ) : ℤ) (insert ((rowT+4*s : ℕ) : ℤ) r) := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  unfold h2q3crsG
  refine IEnds.h2crSetE (z := (kk : ℤ)) (ESR.var h15) (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crSetE (z := 0) (ESR.const (by omega)) (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crSetE (z := ((s+1 : ℕ) : ℤ)) (ESR.var (by simpa [Function.update_apply] using h24))
    (by simp only [Expr.cost]; omega) ?_
  have e11 : (Function.update (Function.update (Function.update σ.loc 16 (kk : ℤ)) 17 0) 18 ((s+1 : ℕ) : ℤ)) 11 = rowT := by
    simp [Function.update_apply, h11]
  have e12 : (Function.update (Function.update (Function.update σ.loc 16 (kk : ℤ)) 17 0) 18 ((s+1 : ℕ) : ℤ)) 12 = Wb := by
    simp [Function.update_apply, h12]
  have e13 : (Function.update (Function.update (Function.update σ.loc 16 (kk : ℤ)) 17 0) 18 ((s+1 : ℕ) : ℤ)) 13 = Ib := by
    simp [Function.update_apply, h13]
  have e15 : (Function.update (Function.update (Function.update σ.loc 16 (kk : ℤ)) 17 0) 18 ((s+1 : ℕ) : ℤ)) 15 = kk := by
    simp [Function.update_apply, h15]
  have e22 : (Function.update (Function.update (Function.update σ.loc 16 (kk : ℤ)) 17 0) 18 ((s+1 : ℕ) : ℤ)) 22 = s := by
    simp [Function.update_apply, h22]
  have a1 : ∀ (σ1 : State), σ1.loc 11 = rowT → σ1.loc 22 = s →
      ESR lim σ1 r (v 11 +' k 4 *' v 22) ((rowT+4*s : ℕ) : ℤ) := fun σ1 h1 h2 =>
    ESR.addN (ESR.var h1) (ESR.mulN (ESR.const (by omega)) (ESR.var h2) (hW _ (by omega))) (hW _ (by omega))
  refine IEnds.h2crStore (b := rowT+4*s) (z := ((Wb+kk : ℕ) : ℤ)) (a1 _ e11 e22)
    (ESR.addN (a := v 12) (b := v 15) (za := Wb) (zb := kk) (ESR.var e12) (ESR.var e15) (hW _ (by omega)))
    (by omega) (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crStoreL (b := rowT+4*s+2) (z := ((Ib+2*kk : ℕ) : ℤ))
    (ESR.addN (a := v 11 +' k 4 *' v 22) (b := k 2) (za := rowT+4*s) (zb := 2)
      (a1 _ (by simpa using e11) (by simpa using e22)) (ESR.const (by omega)) (hW _ (by omega)))
    (ESR.addN (a := v 13) (b := k 2 *' v 15) (za := Ib) (zb := 2*kk) (ESR.var (by simpa using e13))
      (ESR.mulN (a := k 2) (b := v 15) (za := 2) (zb := kk) (ESR.const (by omega)) (ESR.var (by simpa using e15))
        (hW _ (by omega))) (hW _ (by omega)))
    hb (by simp only [Expr.cost]; omega) ?_
  exact ⟨rfl, rfl⟩


theorem h2q3crsTail_iends {σ : State} {r : Set ℤ} {rowT Ib kk gs rr z s : ℕ} {w : ℤ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (h4 : 4 ≤ lim.space)
    (h11 : σ.loc 11 = rowT) (h13 : σ.loc 13 = Ib) (h15 : σ.loc 15 = kk) (h16 : σ.loc 16 = gs)
    (h17 : σ.loc 17 = ((rr+1 : ℕ) : ℤ)) (h21 : σ.loc 21 = z) (h22 : σ.loc 22 = s) (h23 : σ.loc 23 = w)
    (hgs : gs ≤ kk) (hr : rr+1 < lim.space) (hb : rowT+4*s+3 < lim.space) (hb2 : Ib+2*kk+1 < lim.space) :
    IEnds lim P d h2q3crsTail σ r 120 fun σ' r' =>
      σ' = ⟨Function.update σ.loc 19 w,
        Function.update (Function.update (Function.update (Function.update σ.mem (Ib+2*kk) (z : ℤ))
          (Ib+2*kk+1) (rr : ℤ)) (rowT+4*s+1) ((rr+1 : ℕ) : ℤ)) (rowT+4*s+3) ((kk+1-gs : ℕ) : ℤ)⟩ ∧
      r' = insert ((rowT+4*s+3 : ℕ) : ℤ) (insert ((rowT+4*s+1 : ℕ) : ℤ)
        (insert ((Ib+2*kk+1 : ℕ) : ℤ) (insert ((Ib+2*kk : ℕ) : ℤ) r))) := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  have a1 : ESR lim σ r (v 13 +' k 2 *' v 15) ((Ib+2*kk : ℕ) : ℤ) :=
    ESR.addN (ESR.var h13) (ESR.mulN (ESR.const (by omega)) (ESR.var h15) (hW _ (by omega))) (hW _ (by omega))
  have a2 : ESR lim σ r (v 13 +' k 2 *' v 15 +' k 1) ((Ib+2*kk+1 : ℕ) : ℤ) :=
    ESR.addN (a := v 13 +' k 2 *' v 15) (b := k 1) (za := Ib+2*kk) (zb := 1) a1 (ESR.const (by omega))
      (hW _ (by omega))
  have a3 : ESR lim σ r (v 11 +' k 4 *' v 22 +' k 1) ((rowT+4*s+1 : ℕ) : ℤ) :=
    ESR.addN (a := v 11 +' k 4 *' v 22) (b := k 1) (za := rowT+4*s) (zb := 1)
      (ESR.addN (ESR.var h11) (ESR.mulN (ESR.const (by omega)) (ESR.var h22) (hW _ (by omega)))
        (hW _ (by omega))) (ESR.const (by omega)) (hW _ (by omega))
  have a4 : ESR lim σ r (v 11 +' k 4 *' v 22 +' k 3) ((rowT+4*s+3 : ℕ) : ℤ) :=
    ESR.addN (a := v 11 +' k 4 *' v 22) (b := k 3) (za := rowT+4*s) (zb := 3)
      (ESR.addN (ESR.var h11) (ESR.mulN (ESR.const (by omega)) (ESR.var h22) (hW _ (by omega)))
        (hW _ (by omega))) (ESR.const (by omega)) (hW _ (by omega))
  have hmem : ∀ (x : ℕ) (v' : ℤ) (hx : x ≠ Ib+2*kk), (Function.update σ.mem (Ib+2*kk) v') x = σ.mem x :=
    fun x v' hx => by simp [Function.update_apply, hx]
  unfold h2q3crsTail
  refine IEnds.h2crStore (b := Ib+2*kk) (z := (z : ℤ)) a1 (ESR.var h21) (by omega)
    (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crStore (b := Ib+2*kk+1) (z := (rr : ℤ)) a2
    (ESR.h2crTo (ESR.subN (a := v 17) (b := k 1) (za := rr+1) (zb := 1) (ESR.var h17)
      (ESR.const (by omega)) (by omega) (hW _ (by omega))) (by simp)) (by omega)
    (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crStore (b := rowT+4*s+1) (z := ((rr+1 : ℕ) : ℤ)) a3 (ESR.var h17) (by omega)
    (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crStore (b := rowT+4*s+3) (z := ((kk+1-gs : ℕ) : ℤ)) a4
    (ESR.subN (a := v 15 +' k 1) (b := v 16) (za := kk+1) (zb := gs)
      (ESR.addN (a := v 15) (b := k 1) (za := kk) (zb := 1) (ESR.var h15) (ESR.const (by omega))
        (hW _ (by omega))) (ESR.var h16) (by omega) (hW _ (by omega)))
    (by omega) (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crSetLast (z := w) (ESR.var h23) (by simp only [Expr.cost]; omega) ?_
  exact ⟨rfl, rfl⟩


theorem h2q3crsLoads_iends {σ : State} {r : Set ℤ} {T3 permT widTab kk j z s : ℕ} {w : ℤ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (h3 : 3 ≤ lim.space)
    (h4 : σ.loc 4 = T3) (h5 : σ.loc 5 = permT) (h10 : σ.loc 10 = widTab) (h15 : σ.loc 15 = kk)
    (mP : σ.mem (permT+kk) = j) (lP : ((permT+kk : ℕ) : ℤ) ∈ r) (bP : permT+kk < lim.space)
    (mZ : σ.mem (T3+3*j) = z) (lZ : ((T3+3*j : ℕ) : ℤ) ∈ r) (bZ : T3+3*j < lim.space)
    (mS : σ.mem (T3+3*j+2) = s) (lS : ((T3+3*j+2 : ℕ) : ℤ) ∈ r) (bS : T3+3*j+2 < lim.space)
    (mW : σ.mem (widTab+z) = w) (lW : ((widTab+z : ℕ) : ℤ) ∈ r) (bW : widTab+z < lim.space)
    (bs : s+1 < lim.space) :
    IEnds lim P d h2q3crsLoads σ r 120 fun σ' r' =>
      σ' = ⟨Function.update (Function.update (Function.update (Function.update (Function.update σ.loc 20 (j : ℤ))
        21 (z : ℤ)) 22 (s : ℤ)) 23 w) 24 ((s+1 : ℕ) : ℤ), σ.mem⟩ ∧ r' = r := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  unfold h2q3crsLoads
  refine IEnds.h2crLdE (z := permT+kk) (w := (j : ℤ)) (a := v 5 +' v 15)
    (ESR.addN (ESR.var h5) (ESR.var h15) (hW _ (by omega))) bP mP (by decide) lP
    (by simp only [Expr.cost]; omega) ?_
  have e4 : (Function.update σ.loc 20 (j : ℤ)) 4 = T3 := by simp [Function.update_apply, h4]
  have e3 : ∀ (σ1 : State), σ1.loc 4 = T3 → σ1.loc 20 = j →
      ESR lim σ1 r (v 4 +' k 3 *' v 20) ((T3+3*j : ℕ) : ℤ) := fun σ1 h1 h2 =>
    ESR.addN (ESR.var h1) (ESR.mulN (ESR.const (by omega)) (ESR.var h2) (hW _ (by omega))) (hW _ (by omega))
  refine IEnds.h2crLdE (z := T3+3*j) (w := (z : ℤ)) (a := v 4 +' k 3 *' v 20)
    (e3 _ (by simp [Function.update_apply, h4]) (by simp)) bZ mZ (by decide) lZ
    (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crLdE (z := T3+3*j+2) (w := (s : ℤ)) (a := v 4 +' k 3 *' v 20 +' k 2)
    (ESR.addN (a := v 4 +' k 3 *' v 20) (b := k 2) (za := T3+3*j) (zb := 2)
      (e3 _ (by simp [Function.update_apply, h4]) (by simp [Function.update_apply])) (ESR.const (by omega))
      (hW _ (by omega))) bS mS (by decide) lS (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crLdE (z := widTab+z) (w := w) (a := v 10 +' v 21)
    (ESR.addN (ESR.var (by simp [Function.update_apply, h10])) (ESR.var (by simp [Function.update_apply]))
      (hW _ (by omega))) bW mW (by decide) lW (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crSetLast (z := ((s+1 : ℕ) : ℤ)) (ESR.addN (a := v 22) (b := k 1) (za := s) (zb := 1)
    (ESR.var (by simp [Function.update_apply])) (ESR.const (by omega)) (hW _ (by omega)))
    (by simp only [Expr.cost]; omega) ?_
  exact ⟨rfl, rfl⟩


theorem h2q3crsIte_iends {σ : State} {r : Set ℤ} {rowT Wb Ib kk gs rows z s : ℕ} {w pw ps1 : ℤ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (h4 : 4 ≤ lim.space)
    (h11 : σ.loc 11 = rowT) (h12 : σ.loc 12 = Wb) (h13 : σ.loc 13 = Ib) (h15 : σ.loc 15 = kk)
    (h16 : σ.loc 16 = gs) (h17 : σ.loc 17 = rows) (h18 : σ.loc 18 = ps1) (h19 : σ.loc 19 = pw)
    (h21 : σ.loc 21 = z) (h22 : σ.loc 22 = s) (h23 : σ.loc 23 = w)
    (h24 : σ.loc 24 = ((s+1 : ℕ) : ℤ))
    (hb : rowT+4*s+2 < lim.space) (hb2 : Wb+kk < lim.space) (hb3 : Ib+2*kk < lim.space)
    (hb4 : Wb+gs+rows < lim.space) :
    IEnds lim P d h2q3crsIte σ r 200 fun σ' r' =>
      (((s+1 : ℕ) : ℤ) ≠ ps1 →
        σ' = ⟨Function.update (Function.update (Function.update (Function.update σ.loc 16 (kk : ℤ)) 17 0)
          18 ((s+1 : ℕ) : ℤ)) 17 ((0+1 : ℕ) : ℤ),
          Function.update (Function.update (Function.update σ.mem (rowT+4*s) ((Wb+kk : ℕ) : ℤ))
            (rowT+4*s+2) ((Ib+2*kk : ℕ) : ℤ)) (Wb+kk+0) (z : ℤ)⟩ ∧
        r' = insert ((Wb+kk+0 : ℕ) : ℤ) (insert ((rowT+4*s+2 : ℕ) : ℤ) (insert ((rowT+4*s : ℕ) : ℤ) r))) ∧
      (((s+1 : ℕ) : ℤ) = ps1 → w ≠ pw →
        σ' = ⟨Function.update σ.loc 17 ((rows+1 : ℕ) : ℤ), Function.update σ.mem (Wb+gs+rows) (z : ℤ)⟩ ∧
        r' = insert ((Wb+gs+rows : ℕ) : ℤ) r) ∧
      (((s+1 : ℕ) : ℤ) = ps1 → w = pw → σ' = σ ∧ r' = r) := by
  unfold h2q3crsIte
  refine IEnds.h2crIteEq (za := ((s+1 : ℕ) : ℤ)) (zb := ps1) (ESR.var h24) (ESR.var h18)
    (fun heq => ?_) (fun hne => ?_) (by simp only [Expr.cost]; omega)
  · refine IEnds.h2crIteEq (za := w) (zb := pw) (ESR.var h23) (ESR.var h19) (fun hw => ?_)
      (fun hw => ?_) (by simp only [Expr.cost]; omega)
    · exact IEnds.skip ⟨fun h => absurd heq h, fun _ hne => absurd hw hne, fun _ _ => ⟨rfl, rfl⟩⟩
    · refine (h2q3crsNB_iends (P := P) (d := d) hsw h12 h16 h17 h21 hb4).mono (by simp only [Expr.cost]; omega) ?_
      rintro σ' r' ⟨e1, e2⟩
      exact ⟨fun h => absurd heq h, fun _ _ => ⟨e1, e2⟩, fun _ hh => absurd hh hw⟩
  · refine IEnds.seq 60 (h2q3crsG_iends (P := P) (d := d) hsw h11 h12 h13 h15 h22 h24 h4 hb hb2 hb3) ?_
      (by simp only [Expr.cost]; omega)
    rintro σ' r' ⟨e1, e2⟩
    subst e1 e2
    refine (h2q3crsNB_iends (P := P) (d := d) (Wb := Wb) (gs := kk) (rows := 0) (z := z) hsw (by simp [Function.update_apply, h12])
      (by simp [Function.update_apply]) (by simp [Function.update_apply]) (by simp [Function.update_apply, h21])
      (by omega)).mono (by simp only [Expr.cost]; omega) ?_
    rintro σ'' r'' ⟨e1, e2⟩
    refine ⟨fun _ => ⟨?_, ?_⟩, fun h => absurd h hne, fun h => absurd h hne⟩
    · rw [e1]
    · rw [e2]

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrRowsScanMid` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `rows`, B3: the state after the conditional group / block part
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace H2q3crsCfg
variable (c : H2q3crsCfg)

/-- The state `σ2` (and reads `r2`) after the group and block stores of entry `kk`. -/
def Mid (kk : ℕ) (σ1 σ2 : State) (r r2 : Set ℤ) : Prop :=
  σ2.mem = c.nStep kk (c.gStep kk σ1.mem) ∧ σ2.loc 16 = (c.g kk : ℤ) ∧
  σ2.loc 17 = ((c.r kk+1 : ℕ) : ℤ) ∧ σ2.loc 18 = ((c.sq kk+1 : ℕ) : ℤ) ∧
  (∀ x, x ≠ 16 → x ≠ 17 → x ≠ 18 → σ2.loc x = σ1.loc x) ∧ r ⊆ r2 ∧
  (h2q3crsNg c.sq kk → ((c.rowT+4*c.sq kk : ℕ) : ℤ) ∈ r2 ∧ ((c.rowT+4*c.sq kk+2 : ℕ) : ℤ) ∈ r2) ∧
  (h2q3crsBlk c.sq c.wq kk → ((c.Wb+c.A kk : ℕ) : ℤ) ∈ r2)

variable {c}

theorem blk_same {i : ℕ} (h1 : ¬ h2q3crsNg c.sq (i+1)) (h2 : h2q3crsBlk c.sq c.wq (i+1)) :
    c.r (i+1) = c.r i + 1 ∧ c.g (i+1) = c.g i ∧ c.sq (i+1) = c.sq i := by
  rw [h2q3crsNg_succ] at h1
  rw [h2q3crsBlk_succ] at h2
  push Not at h1
  have h3 : c.wq (i+1) ≠ c.wq i := by tauto
  simp [H2q3crsCfg.g, H2q3crsCfg.r, h2q3crsGst_succ, h2q3crsRow_succ, h1, h3]

theorem mid_ng {kk : ℕ} {σ1 σ2 : State} {r r2 : Set ℤ} (hng : h2q3crsNg c.sq kk)
    (hs : c.sq kk = s) (e1 : σ2 = ⟨Function.update (Function.update (Function.update
        (Function.update σ1.loc 16 (kk : ℤ)) 17 0) 18 ((s+1 : ℕ) : ℤ)) 17 ((0+1 : ℕ) : ℤ),
      Function.update (Function.update (Function.update σ1.mem (c.rowT+4*s) ((c.Wb+kk : ℕ) : ℤ))
        (c.rowT+4*s+2) ((c.Ib+2*kk : ℕ) : ℤ)) (c.Wb+kk+0) (c.zq kk : ℤ)⟩)
    (e2 : r2 = insert ((c.Wb+kk+0 : ℕ) : ℤ) (insert ((c.rowT+4*s+2 : ℕ) : ℤ)
      (insert ((c.rowT+4*s : ℕ) : ℤ) r))) : c.Mid kk σ1 σ2 r r2 := by
  obtain ⟨hg, hr⟩ := ng_eq hng
  have hA : c.A kk = kk := by simp only [H2q3crsCfg.A]; omega
  have hb : h2q3crsBlk c.sq c.wq kk := Or.inl hng
  subst e1 e2 hs
  refine ⟨?_, by simp [Function.update_apply, hg], by simp [Function.update_apply, hr],
    by simp [Function.update_apply], fun x h16 h17 h18 => by simp [Function.update_apply, h16, h17, h18], ?_, ?_, ?_⟩
  · simp only [nStep, gStep, hng, hb, ite_true, hA, Nat.add_zero]
  · intro y hy
    simp [hy]
  · intro _
    simp
  · intro _
    simp [hA]

theorem mid_blk {i : ℕ} {σ1 σ2 : State} {r r2 : Set ℤ} (hng : ¬ h2q3crsNg c.sq (i+1))
    (hb : h2q3crsBlk c.sq c.wq (i+1))
    (h16 : σ1.loc 16 = (c.g i : ℤ)) (h17 : σ1.loc 17 = ((c.r i+1 : ℕ) : ℤ)) (h18 : σ1.loc 18 = ((c.sq i+1 : ℕ) : ℤ))
    (e1 : σ2 = ⟨Function.update σ1.loc 17 ((c.r i+1+1 : ℕ) : ℤ),
      Function.update σ1.mem (c.Wb+c.g i+(c.r i+1)) (c.zq (i+1) : ℤ)⟩)
    (e2 : r2 = insert ((c.Wb+c.g i+(c.r i+1) : ℕ) : ℤ) r) : c.Mid (i+1) σ1 σ2 r r2 := by
  obtain ⟨hr, hg, hs⟩ := blk_same hng hb
  have hA : c.A (i+1) = c.g i + (c.r i+1) := by simp only [H2q3crsCfg.A]; omega
  subst e1 e2
  refine ⟨?_, by simp [Function.update_apply, hg, h16], by simp [Function.update_apply, hr],
    by simp [Function.update_apply, hs, h18], fun x h16 h17 h18 => by simp [Function.update_apply, h16, h17, h18], ?_, ?_, ?_⟩
  · simp only [nStep, gStep, hng, hb, ite_true, ite_false, hA, Nat.add_assoc]
  · intro y hy
    simp [hy]
  · intro h; exact absurd h hng
  · intro _
    simp only [Set.mem_insert_iff, hA]; left; push_cast; ring

theorem mid_same {i : ℕ} {σ1 σ2 : State} {r r2 : Set ℤ} (hng : ¬ h2q3crsNg c.sq (i+1))
    (hb : ¬ h2q3crsBlk c.sq c.wq (i+1))
    (h16 : σ1.loc 16 = (c.g i : ℤ)) (h17 : σ1.loc 17 = ((c.r i+1 : ℕ) : ℤ)) (h18 : σ1.loc 18 = ((c.sq i+1 : ℕ) : ℤ))
    (e1 : σ2 = σ1) (e2 : r2 = r) : c.Mid (i+1) σ1 σ2 r r2 := by
  obtain ⟨hs, hg, hr, -⟩ := notblk hb
  subst e1 e2
  refine ⟨?_, by simp [hg, h16], by simp [hr, h17], by simp [hs, h18], fun x _ _ _ => rfl, subset_rfl,
    fun h => absurd h hng, fun h => absurd h hb⟩
  simp only [nStep, gStep, hng, hb, ite_false]

end H2q3crsCfg

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrRowsScanLoop` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `rows`, B3: the loop invariant and one round
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- What the loop reads: the sorted entries as sequences. -/
structure H2q3crsData (lim : Limits) (c : H2q3crsCfg) (N ng T3 permT widTab : ℕ) (jq : ℕ → ℕ)
    (mem0 : ℕ → ℤ) (live : Set ℤ) : Prop where
  hsw : (lim.space : ℤ) ≤ lim.word
  h4 : 4 ≤ lim.space
  hm : ∀ i j, i ≤ j → j < N → c.sq i ≤ c.sq j
  hsn : ∀ i < N, c.sq i < ng
  hRW : c.rowT+4*ng ≤ c.Wb
  hWI : c.Wb+N ≤ c.Ib
  hroom : c.Ib+2*N+3 ≤ lim.space
  dP : ∀ k < N, mem0 (permT+k) = (jq k : ℤ) ∧ permT+k < c.rowT ∧ ((permT+k : ℕ) : ℤ) ∈ live
  dZ : ∀ k < N, mem0 (T3+3*jq k) = (c.zq k : ℤ) ∧ T3+3*jq k < c.rowT ∧ ((T3+3*jq k : ℕ) : ℤ) ∈ live
  dS : ∀ k < N, mem0 (T3+3*jq k+2) = (c.sq k : ℤ) ∧ T3+3*jq k+2 < c.rowT ∧ ((T3+3*jq k+2 : ℕ) : ℤ) ∈ live
  dW : ∀ k < N, mem0 (widTab+c.zq k) = c.wq k ∧ widTab+c.zq k < c.rowT ∧ ((widTab+c.zq k : ℕ) : ℤ) ∈ live

namespace H2q3crsCfg
variable (c : H2q3crsCfg)

theorem mem_lt (hRW : c.rowT ≤ c.Wb) (hWI : c.Wb ≤ c.Ib) (m0 : ℕ → ℤ) :
    ∀ k x, x < c.rowT → c.mem m0 k x = m0 x := by
  intro k
  induction k with
  | zero => intro x hx; rfl
  | succ k ih =>
    intro x hx
    show c.step k (c.mem m0 k) x = m0 x
    rw [c.step_old (fun _ => by omega) (by omega) (fun _ => by omega) (by omega) (fun _ => by omega)
      (by omega) (by omega)]
    exact ih x hx

/-- The loop invariant, before entry `kk`. -/
def LInv (mem0 : ℕ → ℤ) (live : Set ℤ) (cc : ℕ → ℤ) (kk : ℕ) (σ : State) (r : Set ℤ) : Prop :=
  (∀ x < 15, σ.loc x = cc x) ∧
  (kk = 0 → σ.loc 16 = 0 ∧ σ.loc 17 = 0 ∧ σ.loc 18 = 0) ∧
  (∀ i, kk = i+1 → σ.loc 16 = (c.g i : ℤ) ∧ σ.loc 17 = ((c.r i+1 : ℕ) : ℤ) ∧
    σ.loc 18 = ((c.sq i+1 : ℕ) : ℤ) ∧ σ.loc 19 = c.wq i) ∧
  σ.mem = c.mem mem0 kk ∧ live ⊆ r ∧ c.TInv r kk

end H2q3crsCfg

section

variable {lim : Limits} {P : Program} {d : ℕ} {c : H2q3crsCfg} {N ng T3 permT widTab : ℕ}
  {jq : ℕ → ℕ} {mem0 : ℕ → ℤ} {live : Set ℤ}

theorem h2q3crsRound (hD : H2q3crsData lim c N ng T3 permT widTab jq mem0 live)
    {cc : ℕ → ℤ} (hc4 : cc 4 = T3) (hc5 : cc 5 = permT) (hc10 : cc 10 = widTab)
    (hc11 : cc 11 = c.rowT) (hc12 : cc 12 = c.Wb) (hc13 : cc 13 = c.Ib) {kk : ℕ} (hk : kk < N)
    {σ : State} {r : Set ℤ} (hk15 : σ.loc 15 = kk) (hI : c.LInv mem0 live cc kk σ r) :
    IEnds lim P d h2q3crsBody σ r 450 fun σ' r' => σ'.loc 15 = kk ∧
      c.LInv mem0 live cc (kk+1) { σ' with loc := Function.update σ'.loc 15 ((kk : ℤ)+1) } r' := by
  obtain ⟨Lfix, Lz, Ls, Lmem, Llive, LT⟩ := hI
  have hsw := hD.hsw
  have hroom := hD.hroom
  have hRW := hD.hRW
  have hWI := hD.hWI
  have f4 : σ.loc 4 = T3 := by rw [Lfix 4 (by norm_num), hc4]
  have f5 : σ.loc 5 = permT := by rw [Lfix 5 (by norm_num), hc5]
  have f10 : σ.loc 10 = widTab := by rw [Lfix 10 (by norm_num), hc10]
  have f11 : σ.loc 11 = c.rowT := by rw [Lfix 11 (by norm_num), hc11]
  have f12 : σ.loc 12 = c.Wb := by rw [Lfix 12 (by norm_num), hc12]
  have f13 : σ.loc 13 = c.Ib := by rw [Lfix 13 (by norm_num), hc13]
  have mlt : ∀ x < c.rowT, σ.mem x = mem0 x := fun x hx => by
    rw [Lmem]; exact c.mem_lt (by omega) (by omega) mem0 kk x hx
  obtain ⟨mP, bP, lP⟩ := hD.dP kk hk
  obtain ⟨mZ, bZ, lZ⟩ := hD.dZ kk hk
  obtain ⟨mS, bS, lS⟩ := hD.dS kk hk
  obtain ⟨mW, bW, lW⟩ := hD.dW kk hk
  have hsk := hD.hsn kk hk
  have hgl := h2q3crsRow_add (sq := c.sq) (wq := c.wq) kk
  have hgk : c.g kk + c.r kk ≤ kk := by simp only [H2q3crsCfg.g, H2q3crsCfg.r]; omega
  have hgk2 : c.g kk ≤ kk := by omega
  unfold h2q3crsBody
  refine IEnds.seq 120 (h2q3crsLoads_iends (P := P) (d := d) (r := r) (T3 := T3) (permT := permT)
    (widTab := widTab) (kk := kk) (j := jq kk) (z := c.zq kk) (s := c.sq kk) (w := c.wq kk) hsw
    (by omega) f4 f5 f10 hk15 ((mlt _ bP).trans mP) (Llive lP) (by omega) ((mlt _ bZ).trans mZ)
    (Llive lZ) (by omega) ((mlt _ bS).trans mS) (Llive lS) (by omega) ((mlt _ bW).trans mW)
    (Llive lW) (by omega) (by omega)) ?_ (by omega)
  rintro σ1 r1 ⟨e1, e2⟩
  subst r1
  have hl : ∀ x, x < 20 → σ1.loc x = σ.loc x := fun x hx => by
    rw [e1]; simp only [Function.update_apply]; split_ifs <;> first | rfl | omega
  have l21 : σ1.loc 21 = (c.zq kk : ℤ) := by rw [e1]; simp [Function.update_apply]
  have l22 : σ1.loc 22 = (c.sq kk : ℤ) := by rw [e1]; simp [Function.update_apply]
  have l23 : σ1.loc 23 = c.wq kk := by rw [e1]; simp [Function.update_apply]
  have l24 : σ1.loc 24 = ((c.sq kk+1 : ℕ) : ℤ) := by rw [e1]; simp [Function.update_apply]
  have hm1 : σ1.mem = σ.mem := by rw [e1]
  have f15 := (hl 15 (by norm_num)).trans hk15
  obtain ⟨gs, rows, hg16, hg17, hgb⟩ : ∃ gs rows : ℕ, σ.loc 16 = gs ∧ σ.loc 17 = rows ∧ gs+rows ≤ kk := by
    by_cases h0 : kk = 0
    · exact ⟨0, 0, by simpa using (Lz h0).1, by simpa using (Lz h0).2.1, by omega⟩
    · obtain ⟨i, hi⟩ : ∃ i, kk = i+1 := ⟨kk-1, by omega⟩
      obtain ⟨a1, a2, -, -⟩ := Ls i hi
      have := h2q3crsRow_add (sq := c.sq) (wq := c.wq) i
      exact ⟨c.g i, c.r i+1, a1, by simpa using a2, by simp only [H2q3crsCfg.g, H2q3crsCfg.r]; omega⟩
  refine IEnds.seq 200 (h2q3crsIte_iends (P := P) (d := d) (r := r) (rowT := c.rowT) (Wb := c.Wb)
    (Ib := c.Ib) (kk := kk) (gs := gs) (rows := rows) (z := c.zq kk) (s := c.sq kk) (w := c.wq kk)
    (pw := σ.loc 19) (ps1 := σ.loc 18) hsw hD.h4 ((hl 11 (by norm_num)).trans f11)
    ((hl 12 (by norm_num)).trans f12) ((hl 13 (by norm_num)).trans f13) f15
    ((hl 16 (by norm_num)).trans hg16) ((hl 17 (by norm_num)).trans hg17) (hl 18 (by norm_num))
    (hl 19 (by norm_num)) l21 l22 l23 l24 (by omega) (by omega) (by omega) (by omega)) ?_ (by omega)
  rintro σ2 r2 ⟨qa, qb, qc⟩
  have hmid : c.Mid kk σ1 σ2 r r2 := by
    by_cases h0 : kk = 0
    · obtain ⟨z16, z17, z18⟩ := Lz h0
      have hng : h2q3crsNg c.sq kk := Or.inl h0
      have hq := qa (by rw [z18]; push_cast; omega)
      exact c.mid_ng (s := c.sq kk) hng rfl hq.1 hq.2
    · obtain ⟨i, hi⟩ : ∃ i, kk = i+1 := ⟨kk-1, by omega⟩
      obtain ⟨a16, a17, a18, a19⟩ := Ls i hi
      have b16 := (hl 16 (by norm_num)).trans a16
      have b17 := (hl 17 (by norm_num)).trans a17
      have b18 := (hl 18 (by norm_num)).trans a18
      have hgs : gs = c.g i := by have := hg16.symm.trans a16; exact_mod_cast this
      have hrs : rows = c.r i + 1 := by have := hg17.symm.trans a17; exact_mod_cast this
      subst hi
      subst hgs hrs
      by_cases hng : h2q3crsNg c.sq (i+1)
      · have hng' := hng
        rw [h2q3crsNg_succ] at hng'
        have hq := qa (by rw [a18]; intro h; exact hng' (by have := Nat.cast_injective h; omega))
        exact c.mid_ng (s := c.sq (i+1)) hng rfl hq.1 hq.2
      · have hs : c.sq (i+1) = c.sq i := by
          rw [h2q3crsNg_succ] at hng; push Not at hng; exact hng
        have hq : ((c.sq (i+1)+1 : ℕ) : ℤ) = σ.loc 18 := by rw [a18, hs]
        by_cases hb : h2q3crsBlk c.sq c.wq (i+1)
        · have hw : c.wq (i+1) ≠ σ.loc 19 := by
            rw [a19]
            have := hb; rw [h2q3crsBlk_succ] at this; tauto
          have hr := qb hq hw
          exact c.mid_blk hng hb b16 b17 b18 hr.1 hr.2
        · have hw : c.wq (i+1) = σ.loc 19 := by
            rw [a19]
            have := hb; rw [h2q3crsBlk_succ] at this; push Not at this; exact this.2
          have hr := qc hq hw
          exact c.mid_same hng hb b16 b17 b18 hr.1 hr.2
  obtain ⟨M1, M2, M3, M4, M5, M6, M7, M8⟩ := hmid
  have hx0 : ∀ x, x < 15 → σ2.loc x = cc x := fun x hx =>
    (M5 x (by omega) (by omega) (by omega)).trans ((hl x (by omega)).trans (Lfix x hx))
  have p15 : σ2.loc 15 = kk := (M5 15 (by norm_num) (by norm_num) (by norm_num)).trans f15
  have p11 : σ2.loc 11 = c.rowT := (hx0 11 (by norm_num)).trans hc11
  have p13 : σ2.loc 13 = c.Ib := (hx0 13 (by norm_num)).trans hc13
  have p21 : σ2.loc 21 = (c.zq kk : ℤ) := (M5 21 (by norm_num) (by norm_num) (by norm_num)).trans l21
  have p22 : σ2.loc 22 = (c.sq kk : ℤ) := (M5 22 (by norm_num) (by norm_num) (by norm_num)).trans l22
  have p23 : σ2.loc 23 = c.wq kk := (M5 23 (by norm_num) (by norm_num) (by norm_num)).trans l23
  refine (h2q3crsTail_iends (P := P) (d := d) (r := r2) (rowT := c.rowT) (Ib := c.Ib) (kk := kk)
    (gs := c.g kk) (rr := c.r kk) (z := c.zq kk) (s := c.sq kk) (w := c.wq kk) hsw hD.h4 p11 p13 p15 M2
    M3 p21 p22 p23 hgk2 (by omega) (by omega) (by omega)).mono (by norm_num) ?_
  rintro σ3 r3 ⟨e3, e4⟩
  subst e4
  have hin : ∀ y, y ∈ r2 → y ∈ insert ((c.rowT+4*c.sq kk+3 : ℕ) : ℤ) (insert ((c.rowT+4*c.sq kk+1 : ℕ) : ℤ)
      (insert ((c.Ib+2*kk+1 : ℕ) : ℤ) (insert ((c.Ib+2*kk : ℕ) : ℤ) r2))) := fun y hy =>
    Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hy)))
  refine ⟨?_, ?_⟩
  · rw [e3]
    show Function.update σ2.loc 19 (c.wq kk) 15 = kk
    simp [Function.update_apply, p15]
  · refine ⟨?_, fun h => absurd h (Nat.succ_ne_zero _), ?_, ?_, ?_, ?_⟩
    · intro x hx
      simp [e3, Function.update_apply, show x ≠ 15 by omega, show x ≠ 19 by omega, hx0 x hx]
    · intro i hi
      obtain rfl : i = kk := by omega
      simp [e3, Function.update_apply, M2, M3, M4]
    · have hmm : c.mem mem0 (kk+1) = c.step kk σ.mem := by rw [Lmem]; rfl
      rw [hmm]
      show σ3.mem = _
      rw [e3]
      simp only [H2q3crsCfg.step, H2q3crsCfg.tStep, M1, hm1]
    · intro y hy
      simp [M6 (Llive hy)]
    · refine c.TInv_step LT ?_ ?_ ?_ ?_ ?_
      · intro y hy; simp [M6 hy]
      · simp
      · simp
      · intro hb; exact hin _ (M8 hb)
      · intro t ht
        interval_cases t
        · by_cases hn : h2q3crsNg c.sq kk
          · exact hin _ (by simpa using (M7 hn).1)
          · have hk0 : kk ≠ 0 := fun h => hn (Or.inl h)
            obtain ⟨i, hi⟩ : ∃ i, kk = i+1 := ⟨kk-1, by omega⟩
            subst hi
            have hs := (c.ng_succ hn).1
            have h1 : ((c.rowT+4*c.sq (i+1) : ℕ) : ℤ) ∈ r := by
              rw [hs]; simpa using LT.2.2 i (by omega) 0 (by norm_num)
            exact hin _ (by simpa using M6 h1)
        · simp
        · by_cases hn : h2q3crsNg c.sq kk
          · exact hin _ (M7 hn).2
          · have hk0 : kk ≠ 0 := fun h => hn (Or.inl h)
            obtain ⟨i, hi⟩ : ∃ i, kk = i+1 := ⟨kk-1, by omega⟩
            subst hi
            have hs := (c.ng_succ hn).1
            have h1 : ((c.rowT+4*c.sq (i+1)+2 : ℕ) : ℤ) ∈ r := by
              rw [hs]; exact LT.2.2 i (by omega) 2 (by norm_num)
            exact hin _ (by simpa using M6 h1)
        · simp

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrRowsScanWid` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `rows`, B3: the word-id table
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

set_option maxHeartbeats 4000000 in
theorem h2q3crs_wid {M : H2MMenu} {ps : PlanStage} {x : OracleInst} [NeZero x.p]
    {hp : 0 < x.p} {D : H2ADict x hp} {hc : D.AnchorsCapped} {F T : ℕ} {G : H2MGeom D hc F T}
    {O : H2MOwner D} {ng : ℕ} {gs : Fin ng → Fin O.groups} {slot : ∀ g, O.K g ≃ Fin (O.keys g)}
    {valPtr : Fin ng → ℕ} {rl : Fin (h2QReqs x hp) → List (Fin ng)}
    {sk : Fin (h2QReqs x hp) → Fin ng → List ℕ} {rPtr aPtr : Fin (h2QReqs x hp) → ℕ}
    {lim : Limits} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem : ℕ → ℤ} {live : Set ℤ}
    {rd frd grp rOff aOff r fr : ℕ}
    (h : H2MOwnedAt' M ps D hc G O gs slot valPtr rl sk rPtr aPtr lim hn source plan b hb mem live
      rd frd grp rOff aOff r fr) :
    ∃ dsc widTab : ℕ, mem (r+1) = rd ∧ mem (rd+2) = dsc ∧ ((rd+2 : ℕ) : ℤ) ∈ live ∧
      mem (dsc+8) = widTab ∧ ((dsc+8 : ℕ) : ℤ) ∈ live ∧
      (∀ z z' : Fin (h2QReqs x hp), 0 ≤ mem (widTab+z.val) ∧
        (mem (widTab+z.val) = mem (widTab+z'.val) ↔ D.query z = D.query z')) ∧
      dsc+9 ≤ rd ∧ rd+4 ≤ r ∧ widTab+h2QReqs x hp ≤ r ∧ oracleLightDenseSpan live widTab (h2QReqs x hp) := by
  obtain ⟨hS, hd, hfr, hrf, hNat, -⟩ := h
  obtain ⟨ra, fra, dsc, geo, e, n1, n2, n3, n4, n5, n6, n7⟩ := hNat
  obtain ⟨nG, siteTab, capTab, reqTab, jobTab, qwTab, widTab, eG, d0, d1, d2, hmono, hpos, hsite,
    hcap, hreq, hqw, hwid, b1, e1, b2, e2, b3, e3, b4, e4, b5, e5, b6, e6, -⟩ := n6
  have sl : ∀ (a n : ℕ) (hs : oracleLightDenseSpan live a n) (i : ℕ), i < n →
      ((a+i : ℕ) : ℤ) ∈ live := fun a n hs i hi => by
    have := hs i (by positivity) (by exact_mod_cast hi); push_cast; exact this
  refine ⟨dsc, widTab, by simpa using hS 1 (by simp), by simpa using n1 2 (by simp), sl rd 4 n2 2 (by norm_num),
    by simpa using d0 8 (by simp), sl dsc 9 d1 8 (by norm_num), hwid, d2, by omega, by omega, e5⟩

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrRowsScanRun` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `rows`, B3: the loop over all entries
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

section

variable {lim : Limits} {P : Program} {d : ℕ} {c : H2q3crsCfg} {N ng T3 permT widTab : ℕ}
  {jq : ℕ → ℕ} {mem0 : ℕ → ℤ} {live : Set ℤ}

set_option maxHeartbeats 8000000 in
theorem h2q3crsLoop_iends (hD : H2q3crsData lim c N ng T3 permT widTab jq mem0 live)
    {cc : ℕ → ℤ} (hc3 : cc 3 = N) (hc4 : cc 4 = T3) (hc5 : cc 5 = permT) (hc10 : cc 10 = widTab)
    (hc11 : cc 11 = c.rowT) (hc12 : cc 12 = c.Wb) (hc13 : cc 13 = c.Ib)
    {σ : State} {r : Set ℤ} (hfix : ∀ x < 15, σ.loc x = cc x) (h16 : σ.loc 16 = 0)
    (h17 : σ.loc 17 = 0) (h18 : σ.loc 18 = 0) (hmem : σ.mem = mem0) (hlive : live ⊆ r) :
    IEnds lim P d (Stmt.for 15 (v 3) h2q3crsBody) σ r (458*N+6) fun σ' r' =>
      σ'.loc 15 = N ∧ c.LInv mem0 live cc N σ' r' := by
  refine IEnds.forVar (c.LInv mem0 live cc) N (fun _ => 450) ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨fun x hx => ?_, fun _ => ⟨by simpa using h16, by simpa using h17, by simpa using h18⟩,
      fun i hi => absurd hi (by omega), hmem, hlive, c.TInv_zero r⟩
    simp [Function.update_apply, show x ≠ 15 by omega, hfix x hx]
  · intro j σ1 r1 hj h15 hI
    exact h2q3crsRound hD hc4 hc5 hc10 hc11 hc12 hc13 hj h15 hI
  · intro σ1 r1 h15 hI
    exact ⟨h15, hI⟩
  · intro j σ1 r1 hj h15 hI
    have : σ1.loc 3 = N := (hI.1 3 (by norm_num)).trans hc3
    exact ⟨trivial, by simpa [Expr.val] using this, reads_reg (by decide)⟩
  · exact le_trans (by exact_mod_cast (show N ≤ lim.space by have := hD.hroom; omega)) hD.hsw
  · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, Expr.cost]
    omega

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrRowsScanProg` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `rows`, B3: the whole scan program and its run

Frame `[b, r, fr]`, `r = [fr_C, ro, N, T3, permT]`:
```
N := M(r+2) ; T3 := M(r+3) ; permT := M(r+4) ; ro := M(r+1) ; ng := M(ro+2) ;
rd := M(ro+1) ; dsc := M(rd+2) ; widTab := M(dsc+8)
rowT := fr ; Wb := rowT+4ng ; Ib := Wb+N ; rec := Ib+2N ; gs, rows, ps1, pw := 0
for k < N: body
M(rec..rec+2) := [rec+3, ro, rowT] ; v0 := rec
```
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- The prologue, followed by `s`. -/
def h2q3crsPro (s : Stmt) : Stmt :=
  .set 3 (M (v 1 +' k 2)) ;; .set 4 (M (v 1 +' k 3)) ;; .set 5 (M (v 1 +' k 4)) ;;
  .set 6 (M (v 1 +' k 1)) ;; .set 7 (M (v 6 +' k 2)) ;; .set 8 (M (v 6 +' k 1)) ;;
  .set 9 (M (v 8 +' k 2)) ;; .set 10 (M (v 9 +' k 8)) ;; .set 11 (v 2) ;;
  .set 12 (v 11 +' k 4 *' v 7) ;; .set 13 (v 12 +' v 3) ;; .set 14 (v 13 +' k 2 *' v 3) ;;
  .set 16 (k 0) ;; .set 17 (k 0) ;; .set 18 (k 0) ;; .set 19 (k 0) ;; s

def h2q3crsEpi : Stmt :=
  .store (v 14) (v 14 +' k 3) ;; .store (v 14 +' k 1) (v 6) ;; .store (v 14 +' k 2) (v 11) ;;
  .set 0 (v 14)

def h2q3crsProg : Stmt := h2q3crsPro (Stmt.for 15 (v 3) h2q3crsBody ;; h2q3crsEpi)

def h2q3crsTime (N : ℕ) : ℕ := 458*N+800

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3crsEpi_iends {σ : State} {r : Set ℤ} {rec ro fr : ℕ} (hsw : (lim.space : ℤ) ≤ lim.word)
    (h3 : 3 ≤ lim.space) (h14 : σ.loc 14 = rec) (h6 : σ.loc 6 = ro) (h11 : σ.loc 11 = fr)
    (hb : rec+2 < lim.space) :
    IEnds lim P d h2q3crsEpi σ r 60 fun σ' r' =>
      σ' = ⟨Function.update σ.loc 0 (rec : ℤ),
        Function.update (Function.update (Function.update σ.mem rec ((rec+3 : ℕ) : ℤ)) (rec+1) (ro : ℤ))
          (rec+2) (fr : ℤ)⟩ ∧
      r' = insert ((rec+2 : ℕ) : ℤ) (insert ((rec+1 : ℕ) : ℤ) (insert (rec : ℤ) r)) := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  unfold h2q3crsEpi
  refine IEnds.h2crStore (b := rec) (z := ((rec+3 : ℕ) : ℤ)) (ESR.var h14)
    (ESR.addN (a := v 14) (b := k 3) (za := rec) (zb := 3) (ESR.var h14) (ESR.const (by omega))
      (hW _ (by omega))) (by omega) (by simp only [Expr.cost]; omega) ?_
  have a1 : ESR lim ⟨σ.loc, Function.update σ.mem rec ((rec+3 : ℕ) : ℤ)⟩ (insert (rec : ℤ) r)
      (v 14 +' k 1) ((rec+1 : ℕ) : ℤ) :=
    ESR.addN (a := v 14) (b := k 1) (za := rec) (zb := 1) (ESR.var h14) (ESR.const (by omega)) (hW _ (by omega))
  refine IEnds.h2crStore (b := rec+1) (z := (ro : ℤ)) (by exact a1) (ESR.var h6) (by omega)
    (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crStore (b := rec+2) (z := (fr : ℤ))
    (ESR.addN (a := v 14) (b := k 2) (za := rec) (zb := 2) (ESR.var h14) (ESR.const (by omega))
      (hW _ (by omega))) (ESR.var h11) (by omega) (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crSetLast (z := (rec : ℤ)) (ESR.var h14) (by simp only [Expr.cost]; omega) ?_
  exact ⟨rfl, rfl⟩

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrRowsScanPro` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `rows`, B3: the prologue
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 8000000 in
theorem h2q3crsPro_iends {s : Stmt} {σ : State} {r : Set ℤ} {T : ℕ} {Q : State → Set ℤ → Prop}
    {rr fr ro N T3 permT ng rd dsc widTab : ℕ} (hsw : (lim.space : ℤ) ≤ lim.word)
    (h1 : σ.loc 1 = rr) (h2 : σ.loc 2 = fr)
    (m2 : σ.mem (rr+2) = N) (m3 : σ.mem (rr+3) = T3) (m4 : σ.mem (rr+4) = permT)
    (m1 : σ.mem (rr+1) = ro) (m7 : σ.mem (ro+2) = ng) (m8 : σ.mem (ro+1) = rd)
    (m9 : σ.mem (rd+2) = dsc) (m10 : σ.mem (dsc+8) = widTab)
    (l2 : ((rr+2 : ℕ) : ℤ) ∈ r) (l3 : ((rr+3 : ℕ) : ℤ) ∈ r) (l4 : ((rr+4 : ℕ) : ℤ) ∈ r)
    (l1 : ((rr+1 : ℕ) : ℤ) ∈ r) (l7 : ((ro+2 : ℕ) : ℤ) ∈ r) (l8 : ((ro+1 : ℕ) : ℤ) ∈ r)
    (l9 : ((rd+2 : ℕ) : ℤ) ∈ r) (l10 : ((dsc+8 : ℕ) : ℤ) ∈ r)
    (b : fr+4*ng+N+2*N+3 ≤ lim.space) (b2 : rr+4 < lim.space) (b3 : ro+2 < lim.space)
    (b4 : rd+2 < lim.space) (b5 : dsc+8 < lim.space)
    (hT : 300 ≤ T)
    (h : ∀ σ' : State, σ'.mem = σ.mem → σ'.loc 1 = rr → σ'.loc 2 = fr → σ'.loc 3 = N → σ'.loc 4 = T3 →
      σ'.loc 5 = permT → σ'.loc 6 = ro → σ'.loc 7 = ng → σ'.loc 10 = widTab → σ'.loc 11 = fr →
      σ'.loc 12 = ((fr+4*ng : ℕ) : ℤ) → σ'.loc 13 = ((fr+4*ng+N : ℕ) : ℤ) →
      σ'.loc 14 = ((fr+4*ng+N+2*N : ℕ) : ℤ) → σ'.loc 16 = 0 → σ'.loc 17 = 0 → σ'.loc 18 = 0 →
      σ'.loc 19 = 0 → IEnds lim P d s σ' r (T-300) Q) :
    IEnds lim P d (h2q3crsPro s) σ r T Q := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  have h1' : ((rr : ℕ) : ℤ) = σ.loc 1 := h1.symm
  unfold h2q3crsPro
  refine IEnds.h2crLdE (x := 3) (z := (rr+2)) (w := (N:ℤ))
    (ESR.addN (a := v 1) (b := k 2) (za := rr) (zb := 2) (ESR.var (by simp [Function.update_apply, h1, h2])) (ESR.const (by omega)) (hW _ (by omega)))
    (by omega) (by simpa using m2) (by decide) l2 (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crLdE (x := 4) (z := (rr+3)) (w := (T3:ℤ))
    (ESR.addN (a := v 1) (b := k 3) (za := rr) (zb := 3) (ESR.var (by simp [Function.update_apply, h1, h2])) (ESR.const (by omega)) (hW _ (by omega)))
    (by omega) (by simpa using m3) (by decide) l3 (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crLdE (x := 5) (z := (rr+4)) (w := (permT:ℤ))
    (ESR.addN (a := v 1) (b := k 4) (za := rr) (zb := 4) (ESR.var (by simp [Function.update_apply, h1, h2])) (ESR.const (by omega)) (hW _ (by omega)))
    (by omega) (by simpa using m4) (by decide) l4 (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crLdE (x := 6) (z := (rr+1)) (w := (ro:ℤ))
    (ESR.addN (a := v 1) (b := k 1) (za := rr) (zb := 1) (ESR.var (by simp [Function.update_apply, h1, h2])) (ESR.const (by omega)) (hW _ (by omega)))
    (by omega) (by simpa using m1) (by decide) l1 (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crLdE (x := 7) (z := (ro+2)) (w := (ng:ℤ))
    (ESR.addN (a := v 6) (b := k 2) (za := ro) (zb := 2) (ESR.var (by simp [Function.update_apply, h1, h2])) (ESR.const (by omega)) (hW _ (by omega)))
    (by omega) (by simpa using m7) (by decide) l7 (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crLdE (x := 8) (z := (ro+1)) (w := (rd:ℤ))
    (ESR.addN (a := v 6) (b := k 1) (za := ro) (zb := 1) (ESR.var (by simp [Function.update_apply, h1, h2])) (ESR.const (by omega)) (hW _ (by omega)))
    (by omega) (by simpa using m8) (by decide) l8 (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crLdE (x := 9) (z := (rd+2)) (w := (dsc:ℤ))
    (ESR.addN (a := v 8) (b := k 2) (za := rd) (zb := 2) (ESR.var (by simp [Function.update_apply, h1, h2])) (ESR.const (by omega)) (hW _ (by omega)))
    (by omega) (by simpa using m9) (by decide) l9 (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crLdE (x := 10) (z := (dsc+8)) (w := (widTab:ℤ))
    (ESR.addN (a := v 9) (b := k 8) (za := dsc) (zb := 8) (ESR.var (by simp [Function.update_apply, h1, h2])) (ESR.const (by omega)) (hW _ (by omega)))
    (by omega) (by simpa using m10) (by decide) l10 (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crSetE (x := 11) (z := (fr:ℤ)) (ESR.var (by simp [Function.update_apply, h1, h2])) (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crSetE (x := 12) (z := ((fr+4*ng : ℕ) : ℤ))
    (ESR.addN (a := v 11) (b := k 4 *' v 7) (za := fr) (zb := 4*ng) (ESR.var (by simp [Function.update_apply, h1, h2]))
      (ESR.mulN (ESR.const (by omega)) (ESR.var (by simp [Function.update_apply, h1, h2])) (hW _ (by omega))) (hW _ (by omega)))
    (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crSetE (x := 13) (z := ((fr+4*ng+N : ℕ) : ℤ))
    (ESR.addN (a := v 12) (b := v 3) (za := fr+4*ng) (zb := N) (ESR.var (by simp [Function.update_apply, h1, h2])) (ESR.var (by simp [Function.update_apply, h1, h2])) (hW _ (by omega)))
    (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crSetE (x := 14) (z := ((fr+4*ng+N+2*N : ℕ) : ℤ))
    (ESR.addN (a := v 13) (b := k 2 *' v 3) (za := fr+4*ng+N) (zb := 2*N) (ESR.var (by simp [Function.update_apply, h1, h2]))
      (ESR.mulN (ESR.const (by omega)) (ESR.var (by simp [Function.update_apply, h1, h2])) (hW _ (by omega))) (hW _ (by omega)))
    (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crSetE (x := 16) (z := 0) (ESR.const (by omega)) (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crSetE (x := 17) (z := 0) (ESR.const (by omega)) (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crSetE (x := 18) (z := 0) (ESR.const (by omega)) (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crSetE (x := 19) (z := 0) (ESR.const (by omega)) (by simp only [Expr.cost]; omega) ?_
  refine IEnds.mono (h _ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_ (fun _ _ q => q)
  all_goals first | (simp only [Expr.cost]; omega) | simp [Function.update_apply, h1, h2]

theorem H2q3crsCfg.TInv_mono {c : H2q3crsCfg} {r r' : Set ℤ} {k : ℕ} (h : c.TInv r k) (hr : r ⊆ r') :
    c.TInv r' k :=
  ⟨fun i hi => ⟨hr (h.1 i hi).1, hr (h.1 i hi).2⟩, fun i hi => hr (h.2.1 i hi),
    fun i hi t ht => hr (h.2.2 i hi t ht)⟩

set_option maxHeartbeats 16000000 in
theorem h2q3crsProg_iends {c : H2q3crsCfg} {N ng T3 permT widTab : ℕ} {jq : ℕ → ℕ}
    {mem : ℕ → ℤ} {live : Set ℤ} {b rr fr ro rd dsc : ℕ}
    (hD : H2q3crsData lim c N ng T3 permT widTab jq mem live)
    (hrow : c.rowT = fr) (hWb : c.Wb = fr+4*ng) (hIb : c.Ib = fr+4*ng+N)
    (m2 : mem (rr+2) = N) (m3 : mem (rr+3) = T3) (m4 : mem (rr+4) = permT)
    (m1 : mem (rr+1) = ro) (m7 : mem (ro+2) = ng) (m8 : mem (ro+1) = rd)
    (m9 : mem (rd+2) = dsc) (m10 : mem (dsc+8) = widTab)
    (l2 : ((rr+2 : ℕ) : ℤ) ∈ live) (l3 : ((rr+3 : ℕ) : ℤ) ∈ live) (l4 : ((rr+4 : ℕ) : ℤ) ∈ live)
    (l1 : ((rr+1 : ℕ) : ℤ) ∈ live) (l7 : ((ro+2 : ℕ) : ℤ) ∈ live) (l8 : ((ro+1 : ℕ) : ℤ) ∈ live)
    (l9 : ((rd+2 : ℕ) : ℤ) ∈ live) (l10 : ((dsc+8 : ℕ) : ℤ) ∈ live)
    (b2 : rr+4 < lim.space) (b3 : ro+2 < lim.space)
    (b4 : rd+2 < lim.space) (b5 : dsc+8 < lim.space) :
    IEnds lim P d h2q3crsProg ⟨frame [(b : ℤ),(rr : ℤ),(fr : ℤ)], mem⟩ live (h2q3crsTime N)
      fun σ' r' => σ'.loc 0 = ((fr+4*ng+N+2*N : ℕ) : ℤ) ∧
        σ'.mem = Function.update (Function.update (Function.update (c.mem mem N) (fr+4*ng+N+2*N)
          ((fr+4*ng+N+2*N+3 : ℕ) : ℤ)) (fr+4*ng+N+2*N+1) (ro : ℤ)) (fr+4*ng+N+2*N+2) (fr : ℤ) ∧
        live ⊆ r' ∧ c.TInv r' N ∧ ((fr+4*ng+N+2*N : ℕ) : ℤ) ∈ r' ∧
        ((fr+4*ng+N+2*N+1 : ℕ) : ℤ) ∈ r' ∧ ((fr+4*ng+N+2*N+2 : ℕ) : ℤ) ∈ r' := by
  have hroom := hD.hroom
  have hsw := hD.hsw
  have hroom' : fr+4*ng+N+2*N+3 ≤ lim.space := by rw [hIb] at hroom; omega
  refine h2q3crsPro_iends (σ := ⟨frame [(b : ℤ),(rr : ℤ),(fr : ℤ)], mem⟩) (rr := rr) (fr := fr) (ro := ro)
    (N := N) (T3 := T3) (permT := permT) (ng := ng) (rd := rd) (dsc := dsc) (widTab := widTab)
    hsw (by simp [frame, Function.update_apply]) (by simp [frame, Function.update_apply])
    m2 m3 m4 m1 m7 m8 m9 m10 l2 l3 l4 l1 l7 l8 l9 l10 hroom' b2 b3 b4 b5 (by unfold h2q3crsTime; omega) ?_
  intro σ1 hm h1 h2 e3 e4 e5 e6 e7 e10 e11 e12 e13 e14 e16 e17 e18 e19
  have hm' : σ1.mem = mem := hm
  refine IEnds.seq (458*N+6) (h2q3crsLoop_iends hD (cc := σ1.loc) (by simpa using e3) (by simpa using e4)
    (by simpa using e5) (by simpa using e10) (by rw [e11, hrow]) (by rw [e12, hWb]) (by rw [e13, hIb])
    (fun x _ => rfl) e16 e17 e18 (by rw [hm']) subset_rfl) ?_ (by unfold h2q3crsTime; omega)
  rintro σ2 r2 ⟨-, hL⟩
  have f6 : σ2.loc 6 = ro := (hL.1 6 (by norm_num)).trans e6
  have f11 : σ2.loc 11 = fr := (hL.1 11 (by norm_num)).trans e11
  have f14 : σ2.loc 14 = ((fr+4*ng+N+2*N : ℕ) : ℤ) := (hL.1 14 (by norm_num)).trans e14
  have hmem : σ2.mem = c.mem mem N := by rw [hL.2.2.2.1]
  refine IEnds.mono (h2q3crsEpi_iends (P := P) (d := d) (r := r2) hsw (by omega) f14 f6 f11 (by omega)) ?_ ?_
  · unfold h2q3crsTime; omega
  · rintro σ3 r3 ⟨e8, e9⟩
    subst e9
    refine ⟨?_, ?_, ?_, ?_, by simp, by simp, by simp⟩
    · rw [e8]; simp
    · rw [e8, hmem]
    · intro y hy
      simp [hL.2.2.2.2.1 hy]
    · exact H2q3crsCfg.TInv_mono hL.2.2.2.2.2 (fun y hy => by simp [hy])

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrRowsScanFacts` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `rows`, B3: pure facts about the groups

`rwf` is the representative of row `p`; the facts are about indices only.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

theorem h2q3crs_span {r : Set ℤ} {a n : ℕ} (h : ∀ t < n, ((a+t : ℕ) : ℤ) ∈ r) :
    oracleLightDenseSpan r (a : ℤ) (n : ℤ) := by
  intro i h0 h1
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, i = t := ⟨i.toNat, by omega⟩
  have := h t (by omega); push_cast at this; exact this

theorem h2q3crs_nodup_core {R N : ℕ} {α : Type*} (qry : Fin R → α) (zF : ℕ → Fin R)
    (c : H2q3crsCfg) (hm : ∀ i j, i ≤ j → j < N → c.sq i ≤ c.sq j)
    (hq : ∀ i j, i < N → j < N → (qry (zF i) = qry (zF j) ↔ c.wq i = c.wq j))
    (hLm : ∀ a b d, a ≤ b → b ≤ d → d < N → c.sq a = c.sq d → qry (zF a) = qry (zF d) →
      qry (zF b) = qry (zF a))
    {s n : ℕ} (rwf : ℕ → Fin R)
    (hrwf : ∀ p < n, ∃ i, i < N ∧ c.sq i = s ∧ c.r i = p ∧ rwf p = zF (h2q3crsBst c.sq c.wq i))
    {p q : ℕ} (hpq : p < q) (hq' : q < n) : qry (rwf p) ≠ qry (rwf q) := by
  intro heq
  obtain ⟨i, hiN, his, hir, hiw⟩ := hrwf p (by omega)
  obtain ⟨j, hjN, hjs, hjr, hjw⟩ := hrwf q hq'
  obtain ⟨a1, a2, a3, a4, a5⟩ := h2q3crsBst_props (sq := c.sq) (wq := c.wq) i
  obtain ⟨d1, d2, d3, d4, d5⟩ := h2q3crsBst_props (sq := c.sq) (wq := c.wq) j
  have ha := h2q3crsBst_le (sq := c.sq) (wq := c.wq) i
  have hd := h2q3crsBst_le (sq := c.sq) (wq := c.wq) j
  generalize h2q3crsBst c.sq c.wq i = a at *
  generalize h2q3crsBst c.sq c.wq j = d at *
  have ar : c.r a = p := by rw [← hir]; exact a3
  have dr : c.r d = q := by rw [← hjr]; exact d3
  have had : a < d := by
    by_contra hc
    have := h2q3crsRow_mono (wq := c.wq) hm a (by omega) d (by omega) (by omega)
    change c.r d ≤ c.r a at this
    omega
  obtain ⟨d', rfl⟩ : ∃ d', d = d'+1 := ⟨d-1, by omega⟩
  have hb := d5
  rw [h2q3crsBlk_succ] at hb
  have hs : c.sq (d'+1) = c.sq d' := by
    by_contra hne
    have : c.r (d'+1) = 0 := by
      show h2q3crsRow c.sq c.wq (d'+1) = 0
      simp [h2q3crsRow_succ, hne]
    omega
  have hw : c.wq (d'+1) ≠ c.wq d' := by tauto
  rw [hiw, hjw] at heq
  have h1 := hLm a d' (d'+1) (by omega) (by omega) (by omega) (by omega) heq
  have h2 : qry (zF d') = qry (zF (d'+1)) := h1.trans heq
  exact hw ((hq d' (d'+1) (by omega) (by omega)).mp h2).symm

theorem h2q3crs_nodup {R N : ℕ} {α : Type*} (qry : Fin R → α) (zF : ℕ → Fin R)
    (c : H2q3crsCfg) (hm : ∀ i j, i ≤ j → j < N → c.sq i ≤ c.sq j)
    (hq : ∀ i j, i < N → j < N → (qry (zF i) = qry (zF j) ↔ c.wq i = c.wq j))
    (hLm : ∀ a b d, a ≤ b → b ≤ d → d < N → c.sq a = c.sq d → qry (zF a) = qry (zF d) →
      qry (zF b) = qry (zF a))
    {s n : ℕ} (rwf : ℕ → Fin R)
    (hrwf : ∀ p < n, ∃ i, i < N ∧ c.sq i = s ∧ c.r i = p ∧ rwf p = zF (h2q3crsBst c.sq c.wq i)) :
    (((List.range n).map rwf).map qry).Nodup := by
  rw [List.map_map]
  refine List.Nodup.map_on ?_ (List.nodup_range)
  intro p hp q hq' heq
  rw [List.mem_range] at hp hq'
  rcases lt_trichotomy p q with h | h | h
  · exact absurd heq (h2q3crs_nodup_core qry zF c hm hq hLm rwf hrwf h hq')
  · exact h
  · exact absurd heq.symm (h2q3crs_nodup_core qry zF c hm hq hLm rwf hrwf h hp)

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrRowsScanGroup` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `rows`, B3: one group's output
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-- The representative of row `p`, read back from memory. -/
def h2q3crsRwf {R : ℕ} (zF : ℕ → Fin R) (m : ℕ → ℤ) (base p : ℕ) : Fin R :=
  if h : (m (base+p)).toNat < R then ⟨(m (base+p)).toNat, h⟩ else zF 0

def h2q3crsRw {R : ℕ} (zF : ℕ → Fin R) (m : ℕ → ℤ) (base n : ℕ) : List (Fin R) :=
  (List.range n).map (h2q3crsRwf zF m base)

def h2q3crsIl {R : ℕ} (zF : ℕ → Fin R) (c : H2q3crsCfg) (g n : ℕ) : List (Fin R × ℕ) :=
  (List.range n).map fun p => (zF (g+p), c.r (g+p))

theorem h2q3crs_rwf_val {R : ℕ} (zF : ℕ → Fin R) (m : ℕ → ℤ) (base p : ℕ) (z : Fin R)
    (h : m (base+p) = (z.val : ℤ)) : h2q3crsRwf zF m base p = z := by
  unfold h2q3crsRwf
  rw [h]
  simp

theorem h2q3crs_seg_pairs (m : ℕ → ℤ) (a : ℕ) (f g : ℕ → ℤ) : ∀ n : ℕ,
    (∀ p < n, m (a+2*p) = f p ∧ m (a+2*p+1) = g p) →
    Seg m a ((List.range n).flatMap fun p => [f p, g p]) := by
  intro n
  induction n with
  | zero => intro _ i hi; simp at hi
  | succ n ih =>
    intro h
    have hl : ((List.range n).flatMap fun p => [f p, g p]).length = 2*n := by
      clear ih h
      induction n with
      | zero => simp
      | succ n ih => rw [List.range_succ, List.flatMap_append]; simp [ih]; ring
    rw [List.range_succ, List.flatMap_append]
    refine h2q3cr_seg_append (ih fun p hp => h p (by omega)) (fun i hi => rfl) ?_
    intro i hi
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_cons,
      List.length_nil] at hi
    rw [hl]
    obtain ⟨h1, h2⟩ := h n (by omega)
    interval_cases i
    · simpa using h1
    · simpa using h2


section
variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp) {ng N : ℕ}
  (rl : Fin (h2QReqs x hp) → List (Fin ng)) (zF : ℕ → Fin (h2QReqs x hp)) (c : H2q3crsCfg)

/-- Cells of the representatives of group `s`, with the entry realising each row. -/
theorem h2q3crs_cells (hz : ∀ i, c.zq i = (zF i).val) {m : ℕ → ℤ} {r : Set ℤ} {ℓ s : ℕ}
    (hℓ : ℓ < N) (hℓs : c.sq ℓ = s) (hI : c.Inv m N) (hT : c.TInv r N) :
    ∀ p < c.r ℓ + 1, ∃ i, i < N ∧ c.sq i = s ∧ c.r i = p ∧ c.g i = c.g ℓ ∧
      h2q3crsRwf zF m (c.Wb + c.g ℓ) p = zF (h2q3crsBst c.sq c.wq i) ∧
      ((c.Wb + c.g ℓ + p : ℕ) : ℤ) ∈ r := by
  intro p hp
  obtain ⟨i, hi, e1, e2, e3⟩ := h2q3crsRow_cover (sq := c.sq) (wq := c.wq) ℓ p (by show p ≤ c.r ℓ; omega)
  have hbl := h2q3crsBst_le (sq := c.sq) (wq := c.wq) i
  have hA : c.Wb + c.g ℓ + p = c.Wb + c.A i := by
    simp only [H2q3crsCfg.A, H2q3crsCfg.g, H2q3crsCfg.r] at *; omega
  have hv := hI.2.1 i (by omega)
  refine ⟨i, by omega, by rw [e1, hℓs], e2, e3, ?_, ?_⟩
  · refine h2q3crs_rwf_val zF m _ _ _ ?_
    rw [hA, hv, hz]
  · rw [hA]; exact hT.2.1 i (by omega)

theorem h2q3crs_group (hz : ∀ i, c.zq i = (zF i).val)
    (hm : ∀ i j, i ≤ j → j < N → c.sq i ≤ c.sq j) (hsn : ∀ i < N, c.sq i < ng)
    (hRW : c.rowT+4*ng ≤ c.Wb) (hWI : c.Wb+N ≤ c.Ib)
    (hq : ∀ i j, i < N → j < N → (D.query (zF i) = D.query (zF j) ↔ c.wq i = c.wq j))
    (hdist : ∀ i j, i < N → j < N → c.sq i = c.sq j → zF i = zF j → i = j)
    (hLm : ∀ a b d, a ≤ b → b ≤ d → d < N → c.sq a = c.sq d → D.query (zF a) = D.query (zF d) →
      D.query (zF b) = D.query (zF a))
    {m : ℕ → ℤ} {r : Set ℤ} {rec : ℕ} (hI : c.Inv m N) (hT : c.TInv r N) (hrec : c.Ib+2*N ≤ rec)
    (s : Fin ng) {ℓ : ℕ} (hℓ : ℓ < N) (hℓs : c.sq ℓ = s.val) (hmax : ∀ j, j < N → c.sq j = s.val → j ≤ ℓ)
    (hmemb : ∀ z, s ∈ rl z ↔ ∃ i, i < N ∧ c.sq i = s.val ∧ zF i = z) :
    Seg m (c.rowT+4*s.val) [((c.Wb + c.g ℓ : ℕ) : ℤ),
        ((h2q3crsRw zF m (c.Wb + c.g ℓ) (c.r ℓ + 1)).length : ℤ), ((c.Ib+2*c.g ℓ : ℕ) : ℤ),
        ((h2q3crsIl zF c (c.g ℓ) (ℓ+1-c.g ℓ)).length : ℤ)] ∧
    Seg m (c.Wb + c.g ℓ) ((h2q3crsRw zF m (c.Wb + c.g ℓ) (c.r ℓ + 1)).map fun z => (z.val : ℤ)) ∧
    c.Wb + c.g ℓ + (h2q3crsRw zF m (c.Wb + c.g ℓ) (c.r ℓ + 1)).length ≤ rec ∧
    oracleLightDenseSpan r ((c.Wb + c.g ℓ : ℕ) : ℤ) (h2q3crsRw zF m (c.Wb + c.g ℓ) (c.r ℓ + 1)).length ∧
    Seg m (c.Ib+2*c.g ℓ) ((h2q3crsIl zF c (c.g ℓ) (ℓ+1-c.g ℓ)).flatMap fun p => [(p.1.val : ℤ), (p.2 : ℤ)]) ∧
    c.Ib+2*c.g ℓ + 2*(h2q3crsIl zF c (c.g ℓ) (ℓ+1-c.g ℓ)).length ≤ rec ∧
    oracleLightDenseSpan r ((c.Ib+2*c.g ℓ : ℕ) : ℤ) (2*(h2q3crsIl zF c (c.g ℓ) (ℓ+1-c.g ℓ)).length : ℕ) ∧
    ((h2q3crsRw zF m (c.Wb + c.g ℓ) (c.r ℓ + 1)).map D.query).Nodup ∧
    (h2q3crsIl zF c (c.g ℓ) (ℓ+1-c.g ℓ)).Nodup ∧
    (∀ z, s ∈ rl z ↔ ∃ i, (z, i) ∈ h2q3crsIl zF c (c.g ℓ) (ℓ+1-c.g ℓ)) ∧
    (∀ i < (h2q3crsRw zF m (c.Wb + c.g ℓ) (c.r ℓ + 1)).length,
      ∃ p ∈ h2q3crsIl zF c (c.g ℓ) (ℓ+1-c.g ℓ), p.2 = i) ∧
    ∀ p ∈ h2q3crsIl zF c (c.g ℓ) (ℓ+1-c.g ℓ), ∃ h : p.2 < (h2q3crsRw zF m (c.Wb + c.g ℓ) (c.r ℓ + 1)).length,
      D.query ((h2q3crsRw zF m (c.Wb + c.g ℓ) (c.r ℓ + 1)).get ⟨p.2, h⟩) = D.query p.1 ∧
        s ∈ rl ((h2q3crsRw zF m (c.Wb + c.g ℓ) (c.r ℓ + 1)).get ⟨p.2, h⟩) := by
  have hgl := h2q3crsRow_add (sq := c.sq) (wq := c.wq) ℓ
  have hgle : c.g ℓ + c.r ℓ ≤ ℓ := by
    simp only [H2q3crsCfg.g, H2q3crsCfg.r]; omega
  have hgs : c.sq (c.g ℓ) = c.sq ℓ := h2q3crsGst_sq (sq := c.sq) ℓ
  have hgmem : ∀ e, c.g ℓ ≤ e → e ≤ ℓ → c.sq e = s.val := fun e h1 h2 => by
    have a1 := hm (c.g ℓ) e h1 (by omega)
    have a2 := hm e ℓ h2 hℓ
    omega
  have hgmin : ∀ e, e < N → c.sq e = s.val → c.g ℓ ≤ e ∧ e ≤ ℓ := fun e he hs =>
    ⟨h2q3crsGst_min hm ℓ hℓ e (hmax e he hs) (by omega), hmax e he hs⟩
  have hcells := h2q3crs_cells zF c hz hℓ hℓs hI hT
  have hlen_rw : (h2q3crsRw zF m (c.Wb + c.g ℓ) (c.r ℓ + 1)).length = c.r ℓ + 1 := by
    simp [h2q3crsRw]
  have hlen_il : (h2q3crsIl zF c (c.g ℓ) (ℓ+1-c.g ℓ)).length = ℓ+1-c.g ℓ := by
    simp [h2q3crsIl]
  have hrwv : ∀ p < c.r ℓ + 1, m (c.Wb + c.g ℓ + p) = ((h2q3crsRwf zF m (c.Wb + c.g ℓ) p).val : ℤ) := by
    intro p hp
    obtain ⟨i, hiN, his, hir, hig, hw, hr⟩ := hcells p hp
    have hA : c.Wb + c.g ℓ + p = c.Wb + c.A i := by
      simp only [H2q3crsCfg.A, H2q3crsCfg.g, H2q3crsCfg.r] at *; omega
    rw [hw, hA, hI.2.1 i hiN, hz]
  have h3 := hI.2.2 ℓ hℓ (by
    by_cases h : ℓ + 1 = N
    · exact Or.inl h
    · right; intro h'; have := hmax (ℓ+1) (by omega) (by rw [h', hℓs]); omega)
  rw [hℓs] at h3
  obtain ⟨c0, c1, c2, c3⟩ := h3
  have hil_nd : ∀ p q, p < ℓ+1-c.g ℓ → q < ℓ+1-c.g ℓ → zF (c.g ℓ+p) = zF (c.g ℓ+q) → p = q := by
    intro p q hp hq' he
    have := hdist (c.g ℓ+p) (c.g ℓ+q) (by omega) (by omega)
      (by rw [hgmem _ (by omega) (by omega), hgmem _ (by omega) (by omega)]) he
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    rw [hlen_rw, hlen_il]
    interval_cases i
    · simpa using c0
    · simpa using c1
    · simpa using c2
    · simpa using c3
  · intro i hi
    simp only [h2q3crsRw, List.map_map, List.length_map, List.length_range] at hi
    simp only [h2q3crsRw, List.map_map, List.getElem_map, List.getElem_range, Function.comp]
    exact hrwv i hi
  · rw [hlen_rw]; omega
  · refine h2q3crs_span (a := c.Wb + c.g ℓ) (n := (h2q3crsRw zF m (c.Wb + c.g ℓ) (c.r ℓ + 1)).length) ?_
    intro t ht
    rw [hlen_rw] at ht
    exact (hcells t ht).choose_spec.2.2.2.2.2
  · have e : (h2q3crsIl zF c (c.g ℓ) (ℓ+1-c.g ℓ)).flatMap (fun p => [(p.1.val : ℤ), (p.2 : ℤ)]) =
        (List.range (ℓ+1-c.g ℓ)).flatMap fun p => [((zF (c.g ℓ+p)).val : ℤ), ((c.r (c.g ℓ+p) : ℕ) : ℤ)] := by
      simp [h2q3crsIl, List.flatMap_map]
    rw [e]
    refine h2q3crs_seg_pairs m _ _ _ _ fun p hp => ?_
    have := hI.1 (c.g ℓ+p) (by omega)
    rw [show c.Ib+2*c.g ℓ+2*p = c.Ib+2*(c.g ℓ+p) by ring, this.1.trans (by rw [hz])]
    exact ⟨rfl, this.2⟩
  · rw [hlen_il]; omega
  · refine h2q3crs_span (a := c.Ib+2*c.g ℓ) (n := 2*(h2q3crsIl zF c (c.g ℓ) (ℓ+1-c.g ℓ)).length) ?_
    intro t ht
    rw [hlen_il] at ht
    obtain ⟨p, hp⟩ : ∃ p, t = 2*p ∨ t = 2*p+1 := ⟨t/2, by omega⟩
    rcases hp with rfl | rfl
    · rw [show c.Ib+2*c.g ℓ+2*p = c.Ib+2*(c.g ℓ+p) by ring]
      exact (hT.1 (c.g ℓ+p) (by omega)).1
    · rw [show c.Ib+2*c.g ℓ+(2*p+1) = c.Ib+2*(c.g ℓ+p)+1 by ring]
      exact (hT.1 (c.g ℓ+p) (by omega)).2
  · exact h2q3crs_nodup D.query zF c hm hq hLm (s := s.val) (n := c.r ℓ + 1)
      (h2q3crsRwf zF m (c.Wb + c.g ℓ)) fun p hp => by
        obtain ⟨i, hiN, his, hir, hig, hw, hr⟩ := hcells p hp
        exact ⟨i, hiN, his, hir, hw⟩
  · refine List.Nodup.map_on ?_ List.nodup_range
    intro p hp q hq' he
    rw [List.mem_range] at hp hq'
    exact hil_nd p q hp hq' (congrArg Prod.fst he)
  · intro z
    rw [hmemb z]
    constructor
    · rintro ⟨e, he, hes, hez⟩
      obtain ⟨h1, h2⟩ := hgmin e he hes
      refine ⟨c.r e, ?_⟩
      simp only [h2q3crsIl, List.mem_map, List.mem_range]
      refine ⟨e - c.g ℓ, by omega, ?_⟩
      rw [show c.g ℓ + (e - c.g ℓ) = e by omega, hez]
    · rintro ⟨i, hi⟩
      simp only [h2q3crsIl, List.mem_map, List.mem_range] at hi
      obtain ⟨p, hp, hpe⟩ := hi
      have := congrArg Prod.fst hpe
      simp only at this
      exact ⟨c.g ℓ + p, by omega, hgmem _ (by omega) (by omega), this⟩
  · intro i hi
    rw [hlen_rw] at hi
    obtain ⟨e, heN, hes, her, heg, -, -⟩ := hcells i hi
    have h1 : c.g ℓ ≤ e := by
      have := h2q3crsGst_le (sq := c.sq) e
      change c.g e ≤ e at this
      omega
    have h2 := hmax e heN hes
    refine ⟨(zF e, c.r e), ?_, her⟩
    simp only [h2q3crsIl, List.mem_map, List.mem_range]
    exact ⟨e - c.g ℓ, by omega, by rw [show c.g ℓ + (e - c.g ℓ) = e by omega]⟩
  · intro p hp
    simp only [h2q3crsIl, List.mem_map, List.mem_range] at hp
    obtain ⟨q, hq', rfl⟩ := hp
    have heN : c.g ℓ + q < N := by omega
    have hes := hgmem (c.g ℓ + q) (by omega) (by omega)
    have hrow := h2q3crsRow_mono (wq := c.wq) hm ℓ hℓ (c.g ℓ + q) (by omega) (by rw [hes, hℓs])
    have hgg : c.g (c.g ℓ + q) = c.g ℓ :=
      h2q3crsGst_same hm ℓ hℓ (c.g ℓ + q) (by omega) (by rw [hes, hℓs])
    have hh : c.r (c.g ℓ + q) < (h2q3crsRw zF m (c.Wb + c.g ℓ) (c.r ℓ + 1)).length := by
      rw [hlen_rw]; change c.r (c.g ℓ + q) ≤ c.r ℓ at hrow; omega
    refine ⟨hh, ?_⟩
    obtain ⟨b1, b2, b3, b4, b5⟩ := h2q3crsBst_props (sq := c.sq) (wq := c.wq) (c.g ℓ + q)
    have hbl := h2q3crsBst_le (sq := c.sq) (wq := c.wq) (c.g ℓ + q)
    have hget : (h2q3crsRw zF m (c.Wb + c.g ℓ) (c.r ℓ + 1)).get ⟨c.r (c.g ℓ + q), hh⟩ =
        zF (h2q3crsBst c.sq c.wq (c.g ℓ + q)) := by
      simp only [h2q3crsRw, List.get_eq_getElem, List.getElem_map, List.getElem_range]
      refine h2q3crs_rwf_val zF m _ _ _ ?_
      have hA : c.Wb + c.g ℓ + c.r (c.g ℓ + q) = c.Wb + c.A (c.g ℓ + q) := by
        simp only [H2q3crsCfg.A]; omega
      rw [hA, hI.2.1 _ heN, hz]
    rw [hget]
    refine ⟨(hq _ _ (by omega) heN).mpr (by simpa using b2), (hmemb _).mpr ⟨_, by omega, by rw [b1, hes], rfl⟩⟩

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrRowsScanFinal` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `rows`, B3: the finished scan gives `H2Q3CRowsAt'`
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

theorem h2q3crs_final {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp) {ng N : ℕ}
    (rl : Fin (h2QReqs x hp) → List (Fin ng)) (zF : ℕ → Fin (h2QReqs x hp)) (c : H2q3crsCfg)
    (hz : ∀ i, c.zq i = (zF i).val)
    (hm : ∀ i j, i ≤ j → j < N → c.sq i ≤ c.sq j) (hsn : ∀ i < N, c.sq i < ng)
    (hRW : c.rowT+4*ng ≤ c.Wb) (hWI : c.Wb+N ≤ c.Ib)
    (hcov : ∀ s : Fin ng, ∃ i, i < N ∧ c.sq i = s.val)
    (hq : ∀ i j, i < N → j < N → (D.query (zF i) = D.query (zF j) ↔ c.wq i = c.wq j))
    (hdist : ∀ i j, i < N → j < N → c.sq i = c.sq j → zF i = zF j → i = j)
    (hmemb : ∀ (s : Fin ng) z, s ∈ rl z ↔ ∃ i, i < N ∧ c.sq i = s.val ∧ zF i = z)
    (hLm : ∀ a b d, a ≤ b → b ≤ d → d < N → c.sq a = c.sq d → D.query (zF a) = D.query (zF d) →
      D.query (zF b) = D.query (zF a))
    {m : ℕ → ℤ} {r : Set ℤ} {rec : ℕ} (hI : c.Inv m N) (hT : c.TInv r N) (hrec : c.Ib+2*N ≤ rec) :
    ∃ (rw : Fin ng → List (Fin (h2QReqs x hp))) (il : Fin ng → List (Fin (h2QReqs x hp) × ℕ))
      (wPtr iPtr : Fin ng → ℕ), H2Q3CRowsAt' D rl rw il wPtr iPtr m r c.rowT rec := by
  let ℓ : Fin ng → ℕ := fun s => Nat.findGreatest (fun i => c.sq i = s.val) (N-1)
  have hℓ : ∀ s, ℓ s < N ∧ c.sq (ℓ s) = s.val ∧ ∀ j, j < N → c.sq j = s.val → j ≤ ℓ s := by
    intro s
    obtain ⟨i, hi, his⟩ := hcov s
    refine ⟨?_, Nat.findGreatest_spec (P := fun i => c.sq i = s.val) (m := i) (by omega) his, fun j hj hjs =>
      Nat.le_findGreatest (by omega) hjs⟩
    have := Nat.findGreatest_le (P := fun i => c.sq i = s.val) (N-1)
    show Nat.findGreatest (fun i => c.sq i = s.val) (N-1) < N
    omega
  refine ⟨fun s => h2q3crsRw zF m (c.Wb + c.g (ℓ s)) (c.r (ℓ s) + 1),
    fun s => h2q3crsIl zF c (c.g (ℓ s)) (ℓ s + 1 - c.g (ℓ s)), fun s => c.Wb + c.g (ℓ s),
    fun s => c.Ib + 2*c.g (ℓ s), ?_, ?_, fun s => ?_⟩
  · omega
  · have := h2q3crs_span (r := r) (a := c.rowT) (n := 4*ng) ?_
    · simpa using this
    · intro t ht
      have hs : t/4 < ng := by omega
      obtain ⟨i, hi, his⟩ := hcov ⟨t/4, hs⟩
      have := hT.2.2 i hi (t%4) (by omega)
      rw [his] at this
      rwa [show c.rowT + 4*(t/4) + t%4 = c.rowT + t by omega] at this
  · obtain ⟨h1, h2, h3⟩ := hℓ s
    exact h2q3crs_group D rl zF c hz hm hsn hRW hWI hq hdist hLm hI hT hrec s h1 h2 h3 (hmemb s)

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrRowsScanBridge` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `rows`, B3: from the sorted entries `π` of the flat list to the scan's sequences
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

section
variable {R ng : ℕ}

/-- Entry `k` in sorted order: `(request, group)`. -/
def h2q3crsE (F : List (Fin R × Fin ng)) (π : List ℕ) (zdef : Fin R) (k : ℕ) : Fin R × ℕ :=
  match F[π.getD k 0]? with
  | some p => (p.1, p.2.val)
  | none => (zdef, 0)

theorem h2q3crs_flat_get {rl : Fin R → List (Fin ng)} {a : Fin R} (L : List (Fin R)) {j : ℕ}
    {p : Fin R × Fin ng} (h : (h2q3crFlat rl (a :: L))[j]? = some p) :
    (j < (rl a).length ∧ p.1 = a) ∨ ((rl a).length ≤ j ∧ (h2q3crFlat rl L)[j - (rl a).length]? = some p) := by
  unfold h2q3crFlat at *
  rw [List.flatMap_cons] at h
  by_cases hj : j < (rl a).length
  · left
    rw [List.getElem?_append_left (by simpa using hj)] at h
    simp only [List.getElem?_map, Option.map_eq_some_iff] at h
    obtain ⟨s, -, rfl⟩ := h
    exact ⟨hj, rfl⟩
  · right
    refine ⟨by omega, ?_⟩
    rw [List.getElem?_append_right (by simpa using by omega)] at h
    simpa using h

theorem h2q3crs_flat_pos {rl : Fin R → List (Fin ng)} : ∀ (L : List (Fin R)) {j1 j2 j3 : ℕ}
    {p1 p2 p3 : Fin R × Fin ng}, j1 ≤ j2 → j2 ≤ j3 →
    (h2q3crFlat rl L)[j1]? = some p1 → (h2q3crFlat rl L)[j2]? = some p2 →
    (h2q3crFlat rl L)[j3]? = some p3 →
    ∃ i1 i2 i3 : ℕ, i1 ≤ i2 ∧ i2 ≤ i3 ∧ L[i1]? = some p1.1 ∧ L[i2]? = some p2.1 ∧
      L[i3]? = some p3.1 := by
  intro L
  induction L with
  | nil => intro j1 j2 j3 p1 p2 p3 _ _ h; simp [h2q3crFlat] at h
  | cons a t ih =>
    intro j1 j2 j3 p1 p2 p3 h12 h23 e1 e2 e3
    rcases h2q3crs_flat_get t e1 with ⟨l1, r1⟩ | ⟨l1, r1⟩ <;>
    rcases h2q3crs_flat_get t e2 with ⟨l2, r2⟩ | ⟨l2, r2⟩ <;>
    rcases h2q3crs_flat_get t e3 with ⟨l3, r3⟩ | ⟨l3, r3⟩
    · exact ⟨0, 0, 0, le_rfl, le_rfl, by simp [r1], by simp [r2], by simp [r3]⟩
    · obtain ⟨i1, i2, i3, -, -, -, -, h3⟩ := ih (j1 := j3 - (rl a).length) (j2 := j3 - (rl a).length)
        (j3 := j3 - (rl a).length) le_rfl le_rfl r3 r3 r3
      exact ⟨0, 0, i3+1, by omega, by omega, by simp [r1], by simp [r2], by simpa using h3⟩
    · omega
    · obtain ⟨i1, i2, i3, h12', h23', -, h2, h3⟩ := ih (j1 := j2 - (rl a).length)
        (j2 := j2 - (rl a).length) (j3 := j3 - (rl a).length) le_rfl (by omega) r2 r2 r3
      exact ⟨0, i2+1, i3+1, by omega, by omega, by simp [r1], by simpa using h2, by simpa using h3⟩
    all_goals first | omega | skip
    · obtain ⟨i1, i2, i3, h12', h23', h1, h2, h3⟩ := ih (j1 := j1 - (rl a).length)
        (j2 := j2 - (rl a).length) (j3 := j3 - (rl a).length) (by omega) (by omega) r1 r2 r3
      exact ⟨i1+1, i2+1, i3+1, by omega, by omega, by simpa using h1, by simpa using h2, by simpa using h3⟩

theorem h2q3crFlat_nodup (rl : Fin R → List (Fin ng)) (L : List (Fin R)) (hL : L.Nodup)
    (hnd : ∀ z, (rl z).Nodup) : (h2q3crFlat rl L).Nodup := by
  unfold h2q3crFlat
  rw [List.nodup_flatMap]
  refine ⟨fun z _ => (hnd z).map (fun a b h => by simpa using h), ?_⟩
  refine List.Pairwise.imp_of_mem ?_ (List.nodup_iff_pairwise_ne.mp hL |> fun h => h)
  intro a b _ _ hab
  show List.Disjoint _ _
  rw [List.disjoint_left]
  intro q hqa hqb
  simp only [List.mem_map] at hqa hqb
  obtain ⟨s, -, rfl⟩ := hqa
  obtain ⟨s', -, h⟩ := hqb
  exact hab (by simpa using (congrArg Prod.fst h).symm)

theorem h2q3crFlat_mem (rl : Fin R → List (Fin ng)) (L : List (Fin R)) (z : Fin R) (s : Fin ng)
    (hz : z ∈ L) : s ∈ rl z ↔ (z, s) ∈ h2q3crFlat rl L := by
  unfold h2q3crFlat
  simp only [List.mem_flatMap, List.mem_map]
  constructor
  · intro h; exact ⟨z, hz, s, h, rfl⟩
  · rintro ⟨z', -, s', hs', he⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact hs'


theorem h2q3crs_bridge {N : ℕ} {α : Type*} (qry : Fin R → α) (rl : Fin R → List (Fin ng))
    (L : List (Fin R)) (π : List ℕ) (zdef : Fin R) (hNd : L.Nodup) (hCo : ∀ z, z ∈ L)
    (hCt : ∀ (i j k : ℕ) (a c d : Fin R), i ≤ j → j ≤ k → L[i]? = some a → L[j]? = some c →
      L[k]? = some d → qry a = qry d → qry c = qry a)
    (hrouted : ∀ s : Fin ng, ∃ z, s ∈ rl z) (hnd : ∀ z, (rl z).Nodup)
    (hN : N = (h2q3crFlat rl L).length) (hperm : π.Perm (List.range N))
    (hsort : (π.map fun j => (((h2q3crFlat rl L)[j]?.map fun p => p.2.val).getD 0, j)).Pairwise
      (fun a b => a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2))) :
    (∀ i j, i ≤ j → j < N → (h2q3crsE (h2q3crFlat rl L) π zdef i).2 ≤ (h2q3crsE (h2q3crFlat rl L) π zdef j).2) ∧
    (∀ i, i < N → (h2q3crsE (h2q3crFlat rl L) π zdef i).2 < ng) ∧
    (∀ s : Fin ng, ∃ i, i < N ∧ (h2q3crsE (h2q3crFlat rl L) π zdef i).2 = s.val) ∧
    (∀ i j, i < N → j < N → (h2q3crsE (h2q3crFlat rl L) π zdef i).2 = (h2q3crsE (h2q3crFlat rl L) π zdef j).2 →
      (h2q3crsE (h2q3crFlat rl L) π zdef i).1 = (h2q3crsE (h2q3crFlat rl L) π zdef j).1 → i = j) ∧
    (∀ (s : Fin ng) z, s ∈ rl z ↔ ∃ i, i < N ∧ (h2q3crsE (h2q3crFlat rl L) π zdef i).2 = s.val ∧
      (h2q3crsE (h2q3crFlat rl L) π zdef i).1 = z) ∧
    (∀ a b d, a ≤ b → b ≤ d → d < N → (h2q3crsE (h2q3crFlat rl L) π zdef a).2 = (h2q3crsE (h2q3crFlat rl L) π zdef d).2 →
      qry (h2q3crsE (h2q3crFlat rl L) π zdef a).1 = qry (h2q3crsE (h2q3crFlat rl L) π zdef d).1 →
      qry (h2q3crsE (h2q3crFlat rl L) π zdef b).1 = qry (h2q3crsE (h2q3crFlat rl L) π zdef a).1) := by
  set F := h2q3crFlat rl L with hF
  have hπl : π.length = N := by simpa using hperm.length_eq
  have hπnd : π.Nodup := hperm.nodup_iff.mpr (List.nodup_range)
  have hFnd : F.Nodup := h2q3crFlat_nodup rl L hNd hnd
  have hjq : ∀ k (hk : k < N), π.getD k 0 < N ∧ π.getD k 0 = π[k]'(by omega) := by
    intro k hk
    have h1 : π.getD k 0 = π[k]'(by omega) := by simp [List.getD_eq_getElem?_getD, hk, hπl]
    refine ⟨?_, h1⟩
    rw [h1]
    exact List.mem_range.mp (hperm.mem_iff.mp (List.getElem_mem _))
  have hE : ∀ k, k < N → ∃ p, F[π.getD k 0]? = some p ∧ h2q3crsE F π zdef k = (p.1, p.2.val) := by
    intro k hk
    obtain ⟨h1, -⟩ := hjq k hk
    have : (π.getD k 0) < F.length := by omega
    refine ⟨F[π.getD k 0], List.getElem?_eq_getElem this, ?_⟩
    simp only [h2q3crsE, List.getElem?_eq_getElem this]
  have hS : ∀ i j, i < j → j < N → (h2q3crsE F π zdef i).2 < (h2q3crsE F π zdef j).2 ∨
      ((h2q3crsE F π zdef i).2 = (h2q3crsE F π zdef j).2 ∧ π.getD i 0 ≤ π.getD j 0) := by
    intro i j hij hj
    have := List.pairwise_iff_getElem.mp hsort i j (by simpa [hπl] using (by omega : i < N))
      (by simpa [hπl] using hj) hij
    simp only [List.getElem_map] at this
    obtain ⟨-, e1⟩ := hjq i (by omega)
    obtain ⟨-, e2⟩ := hjq j hj
    obtain ⟨p, hp, hEp⟩ := hE i (by omega)
    obtain ⟨q, hq, hEq⟩ := hE j hj
    have g1 : π[i]'(by omega) = π.getD i 0 := e1.symm
    have g2 : π[j]'(by omega) = π.getD j 0 := e2.symm
    rw [g1, g2, hp, hq] at this
    simp only [Option.map_some, Option.getD_some] at this
    rw [hEp, hEq]
    exact this
  have hm : ∀ i j, i ≤ j → j < N → (h2q3crsE F π zdef i).2 ≤ (h2q3crsE F π zdef j).2 := by
    intro i j hij hj
    rcases hij.lt_or_eq with h | rfl
    · rcases hS i j h hj with h | h
      · exact h.le
      · exact h.1.le
    · exact le_rfl
  have hfind : ∀ (z : Fin R) (s : Fin ng), (z, s) ∈ F → ∃ i, i < N ∧ (h2q3crsE F π zdef i).2 = s.val ∧
      (h2q3crsE F π zdef i).1 = z := by
    intro z s hmem
    obtain ⟨j, hj, hjF⟩ := List.mem_iff_getElem.mp hmem
    have hjN : j < N := by omega
    have : j ∈ π := hperm.mem_iff.mpr (List.mem_range.mpr hjN)
    obtain ⟨k, hk, hkj⟩ := List.mem_iff_getElem.mp this
    have hkN : k < N := by omega
    refine ⟨k, hkN, ?_⟩
    obtain ⟨p, hp, hEp⟩ := hE k hkN
    obtain ⟨-, e1⟩ := hjq k hkN
    rw [← e1] at hkj
    rw [hkj, List.getElem?_eq_getElem hj, hjF] at hp
    obtain rfl := Option.some.inj hp
    rw [hEp]
    exact ⟨rfl, rfl⟩
  refine ⟨hm, fun i hi => ?_, fun s => ?_, fun i j hi hj h1 h2 => ?_, fun s z => ?_, fun a b d hab hbd hd hs hq => ?_⟩
  · obtain ⟨p, -, hEp⟩ := hE i hi
    rw [hEp]; exact p.2.isLt
  · obtain ⟨z, hz⟩ := hrouted s
    obtain ⟨i, hi, e2, -⟩ := hfind z s ((h2q3crFlat_mem rl L z s (hCo z)).mp hz)
    exact ⟨i, hi, e2⟩
  · obtain ⟨p, hp, hEp⟩ := hE i hi
    obtain ⟨q, hq, hEq⟩ := hE j hj
    rw [hEp, hEq] at h1 h2
    have hpq : p = q := Prod.ext h2 (Fin.ext h1)
    subst hpq
    have : π.getD i 0 = π.getD j 0 := by
      have a1 := hjq i hi
      have a2 := hjq j hj
      have hlen : π.getD i 0 < F.length := by omega
      have hlen2 : π.getD j 0 < F.length := by omega
      rw [List.getElem?_eq_getElem hlen] at hp
      rw [List.getElem?_eq_getElem hlen2] at hq
      exact (hFnd.getElem_inj_iff).mp (by rw [Option.some.inj hp, Option.some.inj hq])
    have e1 : π[i]'(by omega) = π[j]'(by omega) := by
      rw [← (hjq i hi).2, ← (hjq j hj).2]; exact this
    exact hπnd.getElem_inj_iff.mp e1
  · constructor
    · intro h
      exact hfind z s ((h2q3crFlat_mem rl L z s (hCo z)).mp h)
    · rintro ⟨i, hi, e2, e1⟩
      obtain ⟨p, hp, hEp⟩ := hE i hi
      rw [hEp] at e1 e2
      simp only at e1 e2
      have hmem : (z, s) ∈ F := by
        have : p = (z, s) := Prod.ext e1 (Fin.ext e2)
        rw [← this]
        exact List.mem_of_getElem? hp
      exact (h2q3crFlat_mem rl L z s (hCo z)).mpr hmem
  · have hsb := hm a b hab (by omega)
    have hsb' := hm b d hbd hd
    have hjab : π.getD a 0 ≤ π.getD b 0 := by
      rcases hab.lt_or_eq with h | rfl
      · rcases hS a b h (by omega) with h | h
        · omega
        · exact h.2
      · exact le_rfl
    have hjbd : π.getD b 0 ≤ π.getD d 0 := by
      rcases hbd.lt_or_eq with h | rfl
      · rcases hS b d h hd with h | h
        · omega
        · exact h.2
      · exact le_rfl
    obtain ⟨p1, hp1, hE1⟩ := hE a (by omega)
    obtain ⟨p2, hp2, hE2⟩ := hE b (by omega)
    obtain ⟨p3, hp3, hE3⟩ := hE d hd
    obtain ⟨i1, i2, i3, hi12, hi23, l1, l2, l3⟩ := h2q3crs_flat_pos (rl := rl) L hjab hjbd hp1 hp2 hp3
    rw [hE1, hE3] at hq
    rw [hE1, hE2]
    exact hCt i1 i2 i3 p1.1 p2.1 p3.1 hi12 hi23 l1 l2 l3 hq

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrRowsScanData` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `rows`, B3: the configuration of the scan and its data
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- The configuration of the scan. -/
def h2q3crsCfgOf {R ng : ℕ} (F : List (Fin R × Fin ng)) (π : List ℕ) (zdef : Fin R) (wid : ℕ → ℤ)
    (fr N : ℕ) : H2q3crsCfg where
  rowT := fr
  Wb := fr+4*ng
  Ib := fr+4*ng+N
  sq := fun k => (h2q3crsE F π zdef k).2
  zq := fun k => (h2q3crsE F π zdef k).1.val
  wq := fun k => wid (h2q3crsE F π zdef k).1.val

/-- Rows facts only mention cells below `rec`, so they transfer along agreement there. -/
theorem h2q3crs_rowsAt_congr {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp) {ng : ℕ}
    (rl : Fin (h2QReqs x hp) → List (Fin ng)) (rw : Fin ng → List (Fin (h2QReqs x hp)))
    (il : Fin ng → List (Fin (h2QReqs x hp) × ℕ)) (wPtr iPtr : Fin ng → ℕ) {m m' : ℕ → ℤ}
    {live : Set ℤ} {rowT rec : ℕ} (h : H2Q3CRowsAt' D rl rw il wPtr iPtr m live rowT rec)
    (hm : ∀ z < rec, m' z = m z) : H2Q3CRowsAt' D rl rw il wPtr iPtr m' live rowT rec := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, fun s => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, rest⟩ := h3 s
  have hs := s.isLt
  refine ⟨fun i hi => ?_, fun i hi => ?_, a3, a4, fun i hi => ?_, a6, a7, rest⟩
  · rw [hm _ (by simp at hi; omega)]; exact a1 i hi
  · rw [hm _ (by simp at hi; omega)]; exact a2 i hi
  · rw [hm _ (by simp at hi; omega)]; exact a5 i hi

theorem h2q3crs_sl {live : Set ℤ} {a n : ℕ} (hs : oracleLightDenseSpan live (a : ℤ) (n : ℤ)) {i : ℕ}
    (hi : i < n) : ((a+i : ℕ) : ℤ) ∈ live := by
  have := hs i (by positivity) (by exact_mod_cast hi); push_cast; exact this

set_option maxHeartbeats 4000000 in
theorem h2q3crs_data {R ng : ℕ} (rl : Fin R → List (Fin ng)) (L : List (Fin R))
    (π : List ℕ) (zdef : Fin R) (hperm : π.Perm (List.range (h2q3crFlat rl L).length))
    {lim : Limits} {mem : ℕ → ℤ} {live : Set ℤ} {fr T3 permT widTab : ℕ}
    (hTseg : Seg mem T3 (h2q3crTab (h2q3crFlat rl L))) (hT3 : T3+3*(h2q3crFlat rl L).length ≤ fr)
    (hTspan : oracleLightDenseSpan live (T3 : ℤ) ((3*(h2q3crFlat rl L).length : ℕ) : ℤ))
    (hseg : SegN mem permT π) (hpe : permT+(h2q3crFlat rl L).length ≤ fr)
    (hpspan : oracleLightDenseSpan live (permT : ℤ) ((h2q3crFlat rl L).length : ℕ))
    (hwb : widTab+R ≤ fr) (hwspan : oracleLightDenseSpan live (widTab : ℤ) (R : ℕ))
    (hsw : (lim.space : ℤ) ≤ lim.word) (h4 : 4 ≤ lim.space)
    (hm : ∀ i j, i ≤ j → j < (h2q3crFlat rl L).length →
      (h2q3crsE (h2q3crFlat rl L) π zdef i).2 ≤ (h2q3crsE (h2q3crFlat rl L) π zdef j).2)
    (hsn : ∀ i, i < (h2q3crFlat rl L).length → (h2q3crsE (h2q3crFlat rl L) π zdef i).2 < ng)
    (hroom : fr+4*ng+(h2q3crFlat rl L).length+2*(h2q3crFlat rl L).length+3 ≤ lim.space) :
    H2q3crsData lim (h2q3crsCfgOf (h2q3crFlat rl L) π zdef (fun z => mem (widTab+z)) fr (h2q3crFlat rl L).length)
      (h2q3crFlat rl L).length ng T3 permT widTab (fun k => π.getD k 0) mem live := by
  set F := h2q3crFlat rl L with hF
  set N := F.length with hN
  have hπl : π.length = N := by simpa using hperm.length_eq
  have hjq : ∀ k (hk : k < N), π.getD k 0 < N ∧ π.getD k 0 = π[k]'(by omega) := by
    intro k hk
    have h1 : π.getD k 0 = π[k]'(by omega) := by simp [List.getD_eq_getElem?_getD, hk, hπl]
    refine ⟨?_, h1⟩
    rw [h1]
    exact List.mem_range.mp (hperm.mem_iff.mp (List.getElem_mem _))
  have hE : ∀ k, k < N → ∃ p, F[π.getD k 0]? = some p ∧ h2q3crsE F π zdef k = (p.1, p.2.val) := by
    intro k hk
    obtain ⟨h1, -⟩ := hjq k hk
    have : (π.getD k 0) < F.length := by omega
    refine ⟨F[π.getD k 0], List.getElem?_eq_getElem this, ?_⟩
    simp only [h2q3crsE, List.getElem?_eq_getElem this]
  refine ⟨hsw, h4, hm, hsn, le_refl _, by simp [h2q3crsCfgOf], by simpa [h2q3crsCfgOf] using hroom,
    fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · obtain ⟨h1, h2⟩ := hjq k hk
    refine ⟨?_, show permT+k < fr by omega, ?_⟩
    · have := hseg k (by simp [hπl]; omega); rw [h2]; simpa using this
    · exact h2q3crs_sl hpspan (by omega)
  · obtain ⟨h1, h2⟩ := hjq k hk
    obtain ⟨p, hp, hEk⟩ := hE k hk
    have hlen := h2q3crTab_length F
    have := (h2q3crTab_get F (π.getD k 0) (by omega)).1
    have hg : F[π.getD k 0] = p := by
      have := List.getElem?_eq_getElem (l := F) (i := π.getD k 0) (by omega)
      rw [hp] at this; exact (Option.some.inj this).symm
    refine ⟨?_, show T3+3*π.getD k 0 < fr by omega, h2q3crs_sl hTspan (by omega)⟩
    obtain ⟨hlt, hv⟩ := List.getElem?_eq_some_iff.mp this
    have h0 := hTseg (3*π.getD k 0) hlt
    rw [hv, hg] at h0
    show mem (T3+3*π.getD k 0) = (((h2q3crsE F π zdef k).1.val : ℕ) : ℤ)
    rw [hEk]; exact h0
  · obtain ⟨h1, h2⟩ := hjq k hk
    obtain ⟨p, hp, hEk⟩ := hE k hk
    have hlen := h2q3crTab_length F
    have := (h2q3crTab_get F (π.getD k 0) (by omega)).2.2
    have hg : F[π.getD k 0] = p := by
      have := List.getElem?_eq_getElem (l := F) (i := π.getD k 0) (by omega)
      rw [hp] at this; exact (Option.some.inj this).symm
    refine ⟨?_, show T3+3*π.getD k 0+2 < fr by omega, by have := h2q3crs_sl hTspan (i := 3*π.getD k 0+2) (by omega); rwa [← Nat.add_assoc] at this⟩
    obtain ⟨hlt, hv⟩ := List.getElem?_eq_some_iff.mp this
    have h0 := hTseg (3*π.getD k 0+2) hlt
    rw [hv, hg] at h0
    show mem (T3+3*π.getD k 0+2) = (((h2q3crsE F π zdef k).2 : ℕ) : ℤ)
    rw [hEk]; exact h0
  · obtain ⟨p, hp, hEk⟩ := hE k hk
    have hz := p.1.isLt
    refine ⟨by simp [h2q3crsCfgOf, hEk], by simp [h2q3crsCfgOf, hEk]; omega, ?_⟩
    simpa [h2q3crsCfgOf, hEk] using h2q3crs_sl hwspan (i := p.1.val) hz

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrRowsScanStage` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `rows`, B3: the stage `frontierH2Q3CR_scan`
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

def h2q3crsLib (base : ℕ) : Program := [h2q3crsProg]

def h2q3crsClK (M : H2MMenu) : ℕ := 458*h2q3crFlatC2 M+800
def h2q3crsClG (pars : List ℕ) : ℕ := 458*polyBound 64 32 pars+800

def h2q3crsNeed (pars : List ℕ) : Need :=
  { word := 0, cells := 4+7*polyBound 64 32 pars, depth := 0 }

theorem h2q3crsNeed_poly : PolyNeedN h2q3crsNeed := by
  refine ⟨67, 32, fun pars => ?_⟩
  have e65 : polyBound 65 32 pars = 2*polyBound 64 32 pars := h2Q_polyBound_succ 64 32 pars
  have e66 : polyBound 66 32 pars = 2*polyBound 65 32 pars := h2Q_polyBound_succ 65 32 pars
  have e67 : polyBound 67 32 pars = 2*polyBound 66 32 pars := h2Q_polyBound_succ 66 32 pars
  have hp := h2Q_polyBound_pos 64 32 pars
  have hg := h2Q_polyBound_ge 64 32 pars
  refine ⟨?_, ?_, ?_⟩
  · show 0 ≤ _; omega
  · show 4+7*polyBound 64 32 pars ≤ polyBound 67 32 pars
    omega
  · show 0 ≤ _; omega

theorem h2q3crs_clock (M : H2MMenu) {pars : List ℕ} {N' : ℕ}
    (hcap : N' ≤ polyBound 64 32 pars)
    (hreg : h2Regular M.N pars → N' ≤ h2q3crFlatC2 M*(h2Env pars+1)) :
    h2q3crsTime N' ≤ h2Clock (h2q3crsClK M) M.N h2q3crsClG pars := by
  unfold h2Clock h2q3crsTime
  by_cases hr : h2Regular M.N pars
  · simp only [hr, ↓reduceIte]
    have h2 := hreg hr
    unfold h2q3crsClK
    nlinarith
  · simp only [hr, ↓reduceIte]
    unfold h2q3crsClG
    omega

set_option maxHeartbeats 32000000 in
def h2q3crScanStage (M : H2MMenu) (ps : PlanStage) :
    H2QStage (H2Q3CRC M ps) (H2Q3CRows M ps) where
  lib := h2q3crsLib
  entry := 0
  K := h2q3crsClK M
  N := M.N
  g := h2q3crsClG
  need := h2q3crsNeed
  need_poly := h2q3crsNeed_poly
  spec base P hInst lim d x _ hp hn source plan b hb mem live r fr hPre hNeed := by
    obtain ⟨ro, fro, rd, frd, ng, grp, rOff, aOff, N, T3, permT, D, hc, F, Tp, G, O, gs, slot, valPtr, rl,
      bl, rPtr, aPtr, L, π, hSeg, hSpan, hfro, hrf, hOwn, hNd, hCo, hCt, hrouted, hnd, hNN, hTseg,
      hT3, hTspan, hπ, hπseg, hpe, hpspan, hsort⟩ := hPre
    have hb0 : P[base+0]? = some h2q3crsProg := by
      rw [hInst 0 (by simp [h2q3crsLib])]; simp [h2q3crsLib]
    have hOwn' := hOwn
    obtain ⟨hSo, hdo, hfo, hrfo, hNat, hOF, hInv, hTabs⟩ := hOwn'
    obtain ⟨hNc, hng⟩ := h2q3cr_sizes hTabs L hNd hCo hNN
    have hcells : fr+(4+7*polyBound 64 32 (foldedScratchOracleTask.pars x)) ≤ lim.space := hNeed.cells
    have hsw : (lim.space : ℤ) ≤ lim.word := hNeed.space
    have hpos := h2Q_polyBound_pos 64 32 (foldedScratchOracleTask.pars x)
    have sl : ∀ (a n : ℕ), oracleLightDenseSpan live (a : ℤ) (n : ℤ) → ∀ i < n, ((a+i : ℕ) : ℤ) ∈ live :=
      fun a n hs i hi => h2q3crs_sl hs hi
    have m1 : mem (r+1) = ro := by have := hSeg 1 (by simp); simpa using this
    have m2 : mem (r+2) = N := by have := hSeg 2 (by simp); simpa using this
    have m3 : mem (r+3) = T3 := by have := hSeg 3 (by simp); simpa using this
    have m4 : mem (r+4) = permT := by have := hSeg 4 (by simp); simpa using this
    have m7 : mem (ro+2) = ng := by have := hSo 2 (by simp); simpa using this
    have l1 := sl r 5 hSpan 1 (by norm_num)
    have l2 := sl r 5 hSpan 2 (by norm_num)
    have l3 := sl r 5 hSpan 3 (by norm_num)
    have l4 := sl r 5 hSpan 4 (by norm_num)
    have l7 := sl ro 6 hdo 2 (by norm_num)
    have l8 := sl ro 6 hdo 1 (by norm_num)
    obtain ⟨dsc, widTab, m8, m9, l9, m10, l10, hw, hdsc9, hrd4, hwb, hwspan⟩ := h2q3crs_wid hOwn
    have hh4 : 4 ≤ lim.space := by omega
    subst hNN
    have hroom : fr+4*ng+(h2q3crFlat rl L).length+2*(h2q3crFlat rl L).length+3 ≤ lim.space := by omega
    obtain ⟨c, hD, hrow, hWb, hIb, hFin⟩ : ∃ c : H2q3crsCfg,
        H2q3crsData lim c (h2q3crFlat rl L).length ng T3 permT widTab (fun k => π.getD k 0) mem live ∧
        c.rowT = fr ∧ c.Wb = fr+4*ng ∧ c.Ib = fr+4*ng+(h2q3crFlat rl L).length ∧
        ∀ r', c.TInv r' (h2q3crFlat rl L).length → ∃ (rw : Fin ng → List (Fin (h2QReqs x hp)))
          (il : Fin ng → List (Fin (h2QReqs x hp) × ℕ)) (wPtr iPtr : Fin ng → ℕ),
          H2Q3CRowsAt' D rl rw il wPtr iPtr (c.mem mem (h2q3crFlat rl L).length) r' fr
            (fr+4*ng+(h2q3crFlat rl L).length+2*(h2q3crFlat rl L).length) := by
      by_cases hN0 : (h2q3crFlat rl L).length = 0
      · have hng0 : ng = 0 := by omega
        subst hng0
        refine ⟨⟨fr, fr+4*0, fr+4*0+(h2q3crFlat rl L).length, fun _ => 0, fun _ => 0, fun _ => 0⟩,
          ⟨hsw, hh4, fun i j _ hj => by omega, fun i hi => by omega, le_refl _, le_refl _, by simpa using hroom,
            fun k hk => by omega, fun k hk => by omega, fun k hk => by omega, fun k hk => by omega⟩,
          rfl, rfl, rfl, fun r' _ => ⟨fun s => s.elim0, fun s => s.elim0, fun s => s.elim0, fun s => s.elim0,
            by omega, fun i h0 h1 => by omega, fun s => s.elim0⟩⟩
      · obtain ⟨p0, hp0⟩ : ∃ p0, (h2q3crFlat rl L)[0]? = some p0 :=
          ⟨_, List.getElem?_eq_getElem (by omega)⟩
        let zdef : Fin (h2QReqs x hp) := p0.1
        obtain ⟨bm, bsn, bcov, bdist, bmemb, bLm⟩ := h2q3crs_bridge D.query rl L π zdef hNd hCo hCt hrouted
          hnd rfl hπ hsort
        have hwb' : widTab+h2QReqs x hp ≤ fr := by omega
        have hD := h2q3crs_data rl L π zdef hπ hTseg hT3 (by simpa using hTspan) hπseg hpe
          (by simpa using hpspan) hwb' (by simpa using hwspan) hsw hh4 bm bsn hroom
        refine ⟨_, hD, rfl, rfl, rfl, fun r' hT => ?_⟩
        refine h2q3crs_final D rl (fun i => (h2q3crsE (h2q3crFlat rl L) π zdef i).1)
          (h2q3crsCfgOf (h2q3crFlat rl L) π zdef (fun z => mem (widTab+z)) fr (h2q3crFlat rl L).length)
          (fun i => rfl) bm bsn le_rfl le_rfl bcov (fun i j hi hj => ?_) bdist bmemb bLm
          (H2q3crsCfg.Inv_mem bm bsn le_rfl le_rfl mem _ le_rfl) hT (le_refl _)
        exact ((hw (h2q3crsE (h2q3crFlat rl L) π zdef i).1 (h2q3crsE (h2q3crFlat rl L) π zdef j).1).2).symm
    have key := h2q3crsProg_iends (P := P) (d := d) (b := b) (rr := r) (fr := fr) (ro := ro) (rd := rd)
      (dsc := dsc) hD hrow hWb hIb m2 m3 m4 m1 m7 m8 m9 m10 l2 l3 l4 l1 l7 l8 l9 l10 (by omega)
      (by omega) (by omega) (by omega)
    obtain ⟨σ', t, live', hex, ht, q0, q1, q2, q3, q4, q5, q6⟩ := key
    have hT : t ≤ h2Clock (h2q3crsClK M) M.N h2q3crsClG (foldedScratchOracleTask.pars x) :=
      ht.trans (h2q3crs_clock M hNc (fun hreg => h2q3cr_inc M hTabs L hNd hCo rfl hInv hreg))
    obtain ⟨rw, il, wPtr, iPtr, hRows⟩ := hFin live' q3
    have hlt : ∀ z < fr, σ'.mem z = mem z := by
      intro z hz
      rw [q1]
      simp only [Function.update_apply]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      exact H2q3crsCfg.mem_lt c (by omega) (by omega) mem _ z (by omega)
    refine ⟨_, hb0, σ', t, live', fr+4*ng+(h2q3crFlat rl L).length+2*(h2q3crFlat rl L).length,
      fr+4*ng+(h2q3crFlat rl L).length+2*(h2q3crFlat rl L).length+3, hT, hex, q0, by omega, by omega,
      (by show _ ≤ fr+(4+7*polyBound 64 32 (foldedScratchOracleTask.pars x)); omega), ?_, q4, hlt, ?_⟩
    · rw [q1]; simp
    refine ⟨ro, fro, rd, frd, ng, grp, rOff, aOff, fr, D, hc, F, Tp, G, O, gs, slot, valPtr, rl, bl,
      rPtr, aPtr, rw, il, wPtr, iPtr, ?_, ?_, by omega, by omega, ?_, ?_⟩
    · intro i hi
      simp only [List.length_cons, List.length_nil] at hi
      interval_cases i
      · rw [q1]; simp
      · rw [q1]; simp
      · rw [q1]; simp
    · intro i h0 hi
      obtain ⟨t', rfl⟩ : ∃ t' : ℕ, i = t' := ⟨i.toNat, by omega⟩
      have : t' < 3 := by exact_mod_cast hi
      interval_cases t'
      · simpa using q4
      · simpa using q5
      · simpa using q6
    · exact H2MOwnedAt'.frame hOwn (fun z hz => hlt z (by omega)) q2
    · refine h2q3crs_rowsAt_congr D rl rw il wPtr iPtr hRows (fun z hz => ?_)
      rw [q1]
      simp only [Function.update_apply]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-- (B3, native M) -/
theorem frontierH2Q3CR_scan_done (M : H2MMenu) (ps : PlanStage) :
    Nonempty (H2QStage (H2Q3CRC M ps) (H2Q3CRows M ps)) := ⟨h2q3crScanStage M ps⟩

end
end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierH2Q3CR_scan_done

end

/-! ### merged from `FrontierH2_Q3_CsrRows` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `rows`: sub-skeleton of `frontierH2Q3C_rows`

The stub is true (checked): `H2Q3CRowsAt'` is satisfiable for every owner, with `rw s` one
representative request per distinct query word among the requests routed to `s`, and `il s` every
routed request with its row. Word ids (`widTab`) are only equal-iff-equal and unbounded, so rows
cannot be bucketed by id: stage A orders the requests so equal queries are adjacent, then stage B
inverts the route lists in that order (counting pass, then scatter pass with a per-group
`(last id, row count)`), so equal queries are consecutive inside every group list.

| part | stage | size |
|---|---|---|
| `frontierH2Q3CR_order` | `H2MOwned' → H2Q3CRA`: radix sort of requests on the letter codes `qwTab` (see `BKVecSort*`), emits `L` | M |
| `frontierH2Q3CR_invert` | `H2Q3CRA → H2Q3CRows`: count by group, prefix sums, scatter in order of `L` | M |
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem frontierH2Q3CR_invert_proof (M : H2MMenu) (ps : PlanStage) :
    Nonempty (H2QStage (H2Q3CRA M ps) (H2Q3CRows M ps)) := by
  obtain ⟨S1⟩ := frontierH2Q3CR_flat_proof M ps
  obtain ⟨S2⟩ := frontierH2Q3CR_sortInc_proof M ps
  obtain ⟨S3⟩ := frontierH2Q3CR_scan_done M ps
  exact ⟨S1.seq (S2.seq S3)⟩

theorem frontierH2Q3C_rows_of_parts (M : H2MMenu) (ps : PlanStage) :
    Nonempty (H2QStage (H2MOwned' M ps) (H2Q3CRows M ps)) := by
  obtain ⟨A⟩ := frontierH2Q3CR_order_proof M ps
  obtain ⟨B⟩ := frontierH2Q3CR_invert_proof M ps
  exact ⟨A.seq B⟩

theorem frontierH2Q3C_rows_done : type_of% @frontierH2Q3C_rows := frontierH2Q3C_rows_of_parts

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierH2Q3C_rows_done

end

/-! ### merged from `FrontierH2_Q3_CsrEmitApanTabs` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`, EA (`A` panels): the raw facts of one real row
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

/-- Slot `c` is selected by the representative `z` for the group record `s`. -/
def h2ceaSel (J : H2Q3CJW x hp) (s : Fin J.I.ng) (z : Fin (h2QReqs x hp)) (c : ℕ) : Prop :=
  ∃ β ∈ J.I.D.anchors J.I.hc z, J.I.O.owner z β = J.I.gs s ∧
    (J.I.slot (J.I.gs s) (J.I.O.key (J.I.gs s) β)).val = c

/-- Every route list is shorter than `T.width`. -/
theorem h2cea_rl_le {W : ℕ} {R gC : List ℕ → ℕ} {M : H2MMenu} {ps : PlanStage} {lim : Limits}
    {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem : ℕ → ℤ} {live : Set ℤ} {rj fr : ℕ}
    {J : H2Q3CJW x hp} (hJ : J.At W R gC M ps lim hn source plan b hb mem live rj fr) (z) :
    (J.I.rl z).length < 2^J.T.w := by
  classical
  obtain ⟨-, -, -, -, hI, hPlan, -, -, -, hLay, -, -, -⟩ := hJ
  obtain ⟨-, -, -, hJobs, -⟩ := hPlan
  obtain ⟨-, -, -, -, hOwned, -⟩ := hI
  obtain ⟨hSo, hdo, hfo, hrfo, hNat, hOF, hInv, hTabs⟩ := hOwned
  obtain ⟨hinj, hg1, hg2, -, -, -, -, hgs, hrt, -⟩ := hTabs
  obtain ⟨-, -, hwid, -, hSW, -⟩ := hLay
  obtain ⟨-, -, hsum⟩ := hJobs
  have hz := hrt z
  obtain ⟨-, -, -, -, hnd, hroute⟩ := hz
  have h1 : (J.I.rl z).length ≤ (J.I.O.route z).card := by
    rw [← List.toFinset_card_of_nodup hnd]
    refine Finset.card_le_card_of_injOn J.I.gs (fun s hs => ?_) (fun a _ b _ h => hinj h)
    exact (hroute _).2 ⟨s, by simpa using hs, rfl⟩
  have h2 : (J.I.O.route z).card ≤ ∑ z', (J.I.O.route z').card :=
    Finset.single_le_sum (f := fun z' => (J.I.O.route z').card) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ z)
  have h3 : (2 : ℕ)^(J.T.w-1) ≤ 2^J.T.w := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
  have h4 : ((J.T.width : ℕ) : ℤ) < ((2^(J.T.w-1) : ℕ) : ℤ) := by push_cast; linarith
  have h5 : J.T.width < 2^(J.T.w-1) := by exact_mod_cast h4
  have h6 : J.T.width = ∑ z', (J.I.O.route z').card := hwid.trans hsum
  omega

/-- The memory facts of one real row (a representative `z` of the group record `s`). -/
theorem h2cea_real {W : ℕ} {R gC : List ℕ → ℕ} {M : H2MMenu} {ps : PlanStage} {lim : Limits}
    {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem : ℕ → ℤ} {live : Set ℤ} {rj fr : ℕ}
    {J : H2Q3CJW x hp} (hJ : J.At W R gC M ps lim hn source plan b hb mem live rj fr)
    (hfs : fr ≤ lim.space) (s : Fin J.I.ng) (rbR u Ii : ℕ) (hu : rbR+u < (J.I.rw s).length)
    (hkI : J.I.O.keys (J.I.gs s) ≤ Ii) :
    ∀ (mem' : ℕ → ℤ) (L' : Set ℤ), (∀ a < fr, mem' a = mem a) → live ⊆ L' →
      ∃ D : H2cRealData mem' L' lim fr (J.I.wPtr s) rbR u J.I.rOff J.I.aOff J.T.w s.val Ii,
        D.kl ≤ Ii ∧ ∀ q, h2ceaSel J s ((J.I.rw s).get ⟨rbR+u, hu⟩) q ↔ ∃ i < D.kl, D.kv i = q := by
  intro mem' L' hm hL
  have hlenlt := h2cea_rl_le hJ
  have hJ0 := hJ
  obtain ⟨-, -, hfrr, hrj12, hI, hPlan, -, -, -, hLay, -, -, -⟩ := hJ0
  have hjob := h2q3ctb_job_lt J.I hI
  obtain ⟨hS, hd, hfro, hrr, hOwned, hRows⟩ := hI
  obtain ⟨hSo, hdo, hfo, hrfo, hNat, hOF, hInv, hTabs⟩ := hOwned
  obtain ⟨hinj, hg1, hg2, hrO1, hrO2, haO1, haO2, hgs, hrt, hat, hsurj, hsumrl, hsknd, hsumk, hkpos,
    hQ, hval⟩ := hTabs
  obtain ⟨hr1, hr2, hrs⟩ := hRows
  set z := (J.I.rw s).get ⟨rbR+u, hu⟩ with hzdef
  have hc0 : 0 < J.I.D.cols := lt_of_le_of_lt (Nat.zero_le _) (hjob z)
  obtain ⟨-, hwseg, hwb, hwsp, -, -, -, hqnd, -, -, hsurjrl, hlast⟩ := hrs s
  obtain ⟨hs1, hs2, hs3, hs4, hnd, hroute⟩ := hrt z
  obtain ⟨ha1, ha2, ha3, hpw, hsk, hkt⟩ := hat z
  have hsz : s ∈ J.I.rl z := by
    obtain ⟨p, hp', hpi⟩ := hsurjrl (rbR+u) hu
    obtain ⟨h, -, h3⟩ := hlast p hp'
    have : (J.I.rw s).get ⟨p.2, h⟩ = z := by rw [hzdef]; congr 2
    rwa [this] at h3
  obtain ⟨t, ht, hts⟩ := List.getElem_of_mem hsz
  obtain ⟨kp, e1, e2, e3, e4, e5⟩ := hkt ⟨t, ht⟩
  have hgt : (J.I.rl z).get ⟨t, ht⟩ = s := hts
  rw [hgt] at e2 e3 e4 e5
  have hl : ∀ l : List ℕ, (List.map (fun k => k) (do let a ← l; pure (a:ℤ))) =
      l.map (fun k : ℕ => (k:ℤ)) := by
    intro l; induction l <;> simp_all
  rw [hl] at e3
  have hzl : z.val < h2QReqs x hp := z.isLt
  have hfrb : J.I.ro + 6 ≤ J.I.fro := hrfo
  have hbnd : J.I.ro < fr := by omega
  have hL' : ∀ y, ((y : ℕ) : ℤ) ∈ live → ((y : ℕ) : ℤ) ∈ L' := fun y h => hL h
  have hkn : ∀ q, q ∈ J.I.sk z s ↔ h2ceaSel J s z q := fun q => by
    rw [hsk hc0 s q]
    unfold h2ceaSel
    exact exists_congr fun β => and_congr_right fun _ => and_congr_left' ⟨fun h => h.symm, fun h => h.symm⟩
  have hkI' : ∀ q ∈ J.I.sk z s, q < Ii := fun q hq => by
    obtain ⟨β, -, -, hb2⟩ := (hkn q).1 hq
    rw [← hb2]
    exact lt_of_lt_of_le (J.I.slot (J.I.gs s) (J.I.O.key (J.I.gs s) β)).isLt hkI
  have hlenI : (J.I.sk z s).length ≤ Ii := by
    rw [← List.toFinset_card_of_nodup (hsknd z s)]
    calc (J.I.sk z s).toFinset.card ≤ (Finset.range Ii).card :=
          Finset.card_le_card fun q hq => Finset.mem_range.2 (hkI' q (by simpa using hq))
      _ = Ii := Finset.card_range _
  have hlst : ∀ i (hi : i < (J.I.rl z).length), ((J.I.rl z).map fun s => s.val).getD i 0 =
      ((J.I.rl z)[i]).val := fun i hi => by simp [List.getD_eq_getElem?_getD, hi]
  have hkv : ∀ i (hi : i < (J.I.sk z s).length), (J.I.sk z s).getD i 0 = (J.I.sk z s)[i] :=
    fun i hi => by simp [List.getD_eq_getElem?_getD, hi]
  have hc1 : 2*z.val < 2*h2QReqs x hp := by linarith
  have hc2 : 2*z.val+1 < 2*h2QReqs x hp := by linarith
  have hc3 : 2*t < 2*(J.I.rl z).length := by linarith
  have hc4 : 2*t+1 < 2*(J.I.rl z).length := by linarith
  have hrO2' : oracleLightDenseSpan live J.I.rOff (2*h2QReqs x hp) := by push_cast; exact hrO2
  have haO2' : oracleLightDenseSpan live J.I.aOff (2*h2QReqs x hp) := by push_cast; exact haO2
  have ha3' : oracleLightDenseSpan live (J.I.aPtr z) (2*(J.I.rl z).length) := by push_cast; exact ha3
  have hrrl : (J.I.rl z).length < 2^J.T.w := hlenlt z
  have hnrb : J.I.wPtr s + (rbR+u) < fr := by omega
  have hseg2 : ∀ i (hi : i < (J.I.rl z).length), mem' (J.I.rPtr z+i) = ((J.I.rl z)[i].val : ℤ) := fun i hi => by
    rw [hm _ (by omega)]
    have := hs2 i (by rw [List.length_map]; exact hi)
    rwa [List.getElem_map] at this
  have hmo : ∀ i (hi : i < (J.I.rl z).length), ∀ j (hj : j < (J.I.rl z).length), i < j →
      (J.I.rl z)[i].val < (J.I.rl z)[j].val := fun i hi j hj hij => by
    have := List.pairwise_iff_getElem.1 hpw i j hi hj hij
    exact this
  have hkseg : ∀ q (hq : q < (J.I.sk z s).length), mem' (kp+q) = (((J.I.sk z s)[q] : ℕ) : ℤ) := fun q hq => by
    rw [hm _ (by omega)]
    have := e3 q (by rw [List.length_map]; exact hq)
    rwa [List.getElem_map] at this
  obtain ⟨lstF, hlstF⟩ : ∃ f : ℕ → ℕ, f = fun i => ((J.I.rl z).map fun s => s.val).getD i 0 := ⟨_, rfl⟩
  obtain ⟨kvF, hkvF⟩ : ∃ f : ℕ → ℕ, f = fun q => (J.I.sk z s).getD q 0 := ⟨_, rfl⟩
  refine ⟨⟨z.val, J.I.rPtr z, (J.I.rl z).length, J.I.aPtr z, t, kp, (J.I.sk z s).length, lstF, kvF,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ht, ?_, hlenlt z, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hlenI, fun q => ?_⟩
  · rw [hm _ (by omega), Nat.add_assoc]
    have := hwseg (rbR+u) (by rw [List.length_map]; exact hu)
    rw [List.getElem_map] at this
    simpa [hzdef] using this
  · rw [Nat.add_assoc]; exact hL (h2ceb_live hwsp (c := rbR+u) (by omega))
  · omega
  · rw [hm (J.I.rOff+2*z.val) (by omega)]; simpa using hs1 0 (by simp)
  · exact hL (by simpa using h2ceb_live hrO2' (c := 2*z.val) hc1)
  · rw [hm (J.I.rOff+2*z.val+1) (by omega)]; simpa using hs1 1 (by simp)
  · exact hL (by simpa [Nat.add_assoc] using h2ceb_live hrO2' (c := 2*z.val+1) hc2)
  · rw [hm (J.I.aOff+2*z.val) (by omega)]; simpa using ha1 0 (by simp)
  · exact hL (by simpa using h2ceb_live haO2' (c := 2*z.val) hc1)
  · omega
  · omega
  · intro i hi; subst hlstF; beta_reduce; rw [hlst i hi]; exact hseg2 i hi
  · intro i hi; exact hL (h2ceb_live hs4 (c := i) hi)
  · omega
  · intro i hi j hj hij; subst hlstF; beta_reduce; rw [hlst i hi, hlst j hj]; exact hmo i hi j hj hij
  · subst hlstF; beta_reduce; rw [hlst t ht]; exact congrArg Fin.val hts
  · rw [hm (J.I.aPtr z+2*t) (by omega)]; simpa using e1
  · exact hL (by simpa using h2ceb_live ha3' (c := 2*t) hc3)
  · rw [hm (J.I.aPtr z+2*t+1) (by omega)]; simpa using e2
  · exact hL (by simpa [Nat.add_assoc] using h2ceb_live ha3' (c := 2*t+1) hc4)
  · omega
  · intro q hq; subst hkvF; beta_reduce; rw [hkv q hq]; exact hkseg q hq
  · intro q hq; exact hL (h2ceb_live e5 (c := q) hq)
  · omega
  · intro q hq; subst hkvF; beta_reduce; rw [hkv q hq]; exact hkI' _ (List.getElem_mem hq)
  · omega
  · omega
  · omega
  · omega
  · omega
  · subst hkvF
    rw [← hkn q, List.mem_iff_getElem]
    constructor
    · rintro ⟨i, hi, h⟩
      exact ⟨i, hi, by show (J.I.sk z s).getD i 0 = q; rw [hkv i hi]; exact h⟩
    · rintro ⟨i, hi, h⟩
      have h' : (J.I.sk z s).getD i 0 = q := h
      rw [hkv i hi] at h'
      exact ⟨i, hi, h'⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrEmitApanShape` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`, EA (`A` panels): the shape facts of the jobs
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- Every job has `1 < inner`, `1 ≤ rows` and depth `log_inner keys + 1`. -/
theorem h2q3cea_shape {M : H2MMenu} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {D : H2ADict x hp} {O : H2MOwner D} {T : H2QTiles} {grpOf : Fin T.total → Fin O.groups}
    (h : H2Q3CJobs M O T grpOf) (j : Fin T.total) :
    1 < (T.jobs j).p.inner ∧ 1 ≤ (T.jobs j).p.rows ∧
      (T.jobs j).p.depth = (Nat.log (T.jobs j).p.inner (O.keys (grpOf j))).succ := by
  obtain ⟨a, ha, -, hr, hi, -, -, hd⟩ := h.1 j
  have hlt : h2Q3CEntry M O (grpOf j) < M.tiles.length := (List.getElem?_eq_some_iff.mp ha).1
  have hlen : M.entries.length = M.tiles.length := (List.forall₂_iff_get.mp M.hTiles).1
  obtain ⟨t, ht, ti, tk, tj, tr, trr, -⟩ := h2q3cc_tile M ⟨h2Q3CEntry M O (grpOf j), by omega⟩
  have hat : a = t := Option.some.inj (ha.symm.trans ht)
  subst hat
  have hk := (M.entries.get ⟨h2Q3CEntry M O (grpOf j), by omega⟩).base.hk
  have hin : 1 < (T.jobs j).p.inner := by rw [hi, tk]; exact hk
  refine ⟨hin, ?_, by rw [hd, hi]⟩
  rw [hr]
  by_contra h0
  have h0' : a.rows = 0 := by omega
  rw [h0'] at trr
  have : (0 : ℝ) < ((a.inner : ℕ) : ℝ)^(M.entries.get ⟨h2Q3CEntry M O (grpOf j), by omega⟩).base.a :=
    Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < a.inner)) _
  rw [← trr] at this
  simp at this

/-- The left operand of a job fits the region: `(rows·inner)^depth ≤ hi-lo`. -/
theorem h2q3cea_sz_le {menu : List SelectorArenaMenuAction} {T : H2QTiles} {lim : Limits}
    (h : H2QTilePure menu T lim) {j : ℕ} (hj : j < T.total) :
    ((T.jobs j).p.rows*(T.jobs j).p.inner)^(T.jobs j).p.depth ≤ T.hi-T.lo := by
  obtain ⟨-, -, -, -, -, -, -, hprep, -⟩ := h
  have hlw : (T.jobs j).p.leftWidth = (T.jobs j).p.rows*(T.jobs j).p.inner := by
    simp [SelectorTileArena.leftWidth]
  set n := ((T.jobs j).p.rows*(T.jobs j).p.inner)^(T.jobs j).p.depth with hn
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · omega
  · have m1 := hprep j hj (T.jobs j).p.leftInput (Or.inl (Or.inl (Or.inr ⟨le_rfl, by rw [hlw]; omega⟩)))
    have m2 := hprep j hj ((T.jobs j).p.leftInput+n-1)
      (Or.inl (Or.inl (Or.inr ⟨by omega, by rw [hlw]; omega⟩)))
    omega

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrEmitApanJobs` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`, EA (`A` panels): the facts of every job (`H2cJobOK`)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

def h2ceaRows (J : H2Q3CJW x hp) (j : ℕ) : ℕ := (J.T.jobs j).p.rows
def h2ceaWp (J : H2Q3CJW x hp) (j : ℕ) : ℕ := if h : j < J.T.total then J.I.wPtr (J.sOf ⟨j, h⟩) else 0
def h2ceaNr (J : H2Q3CJW x hp) (j : ℕ) : ℕ :=
  if h : j < J.T.total then (J.I.rw (J.sOf ⟨j, h⟩)).length else 0

/-- The selected key slots of the panel row `u` of job `j`. -/
def h2ceaSset (J : H2Q3CJW x hp) (j u : ℕ) : Set ℕ :=
  {c | ∃ (h : j < J.T.total) (hu : J.rb j*(J.T.jobs j).p.rows^(J.T.jobs j).p.depth+u <
      (J.I.rw (J.sOf ⟨j, h⟩)).length),
    h2ceaSel J (J.sOf ⟨j, h⟩) ((J.I.rw (J.sOf ⟨j, h⟩)).get ⟨_, hu⟩) c}

/-- Spec word `14` of job `j`. -/
theorem h2cea_spec_rows {w : ℕ} {J : SelectorTileScheduledJob w} {row act a : ℕ} {μ : ℕ → ℤ}
    (h : Seg μ a (h2QSpecWords J row act)) : μ (a+14) = (J.p.rows : ℤ) := by
  have hl : (h2QSpecWords J row act).length = 20 := by
    simp [h2QSpecWords, SelectorTileScheduledJob.dispatchRowArgs]
  simpa [h2QSpecWords, SelectorTileScheduledJob.dispatchRowArgs] using h 14 (by omega)

/-- The facts of every job. `Pd` bounds `R`, the group volume and the panel sizes. -/
theorem h2cea_jobok {W : ℕ} {R gC : List ℕ → ℕ} {M : H2MMenu} {ps : PlanStage} {lim : Limits}
    {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem : ℕ → ℤ} {live : Set ℤ} {rj fr Pd : ℕ}
    {J : H2Q3CJW x hp} (hJ : J.At W R gC M ps lim hn source plan b hb mem live rj fr)
    (hfs : fr ≤ lim.space) (hRP : R (foldedScratchOracleTask.pars x) ≤ Pd)
    (hDN : polyBound h2Q3VolK h2Q3VolK (foldedScratchOracleTask.pars x) ≤ Pd) (hPdsp : Pd*Pd+Pd ≤ lim.space) :
    ∀ j < J.T.total, H2cJobOK mem live lim fr J.jp J.spc J.I.rowT J.T.w J.I.rOff J.I.aOff j
      (h2cebSF J j) (J.rb j) (h2cebDep J j) (h2ceaRows J j) (h2cebInn J j) (h2ceaWp J j)
      (h2ceaNr J j) (h2ceaSset J j) := by
  intro j hj
  have hJ0 := hJ
  obtain ⟨hSegJ, hSpanJ, hfrr, hrj12, hI, hPlan, hComp, hLists, hPure, hLay, hCells, hRegion, -⟩ := hJ0
  obtain ⟨hlt1, hlt2, hltj, hz1, hFold, hs1, hs2, hs3⟩ := hLists
  obtain ⟨hPl1, hPl2, hPl3, hJobsP, -, -⟩ := hPlan
  have hnums := h2q3cjp_nums J.I hI
  obtain ⟨-, hkpos, -, -, hsumrw, -⟩ := hnums
  have hI0 := hI
  obtain ⟨hS, hd, hfro, hrr, hOwned, hRows⟩ := hI0
  obtain ⟨hr1, hr2, hrs⟩ := hRows
  set sj := J.sOf ⟨j, hj⟩ with hsj
  obtain ⟨hshI, hshR, hshD⟩ := h2q3cea_shape hJobsP ⟨j, hj⟩
  have hsF : h2cebSF J j = sj.val := by simp [h2cebSF, hj, hsj]
  have hwF : h2ceaWp J j = J.I.wPtr sj := by simp [h2ceaWp, hj, hsj]
  have hnF : h2ceaNr J j = (J.I.rw sj).length := by simp [h2ceaNr, hj, hsj]
  have hsz := h2q3cea_sz_le hPure hj
  have hRg : J.T.hi-J.T.lo ≤ R (foldedScratchOracleTask.pars x) := by omega
  have hfit := (J.T.jobs j).h
  have hRle : (J.T.jobs j).p.rows^(J.T.jobs j).p.depth ≤ Pd := by
    have := Nat.pow_le_pow_left (Nat.le_mul_of_pos_right (J.T.jobs j).p.rows hfit.inner)
      (J.T.jobs j).p.depth
    omega
  have hIle : (J.T.jobs j).p.inner^(J.T.jobs j).p.depth ≤ Pd := by
    have := Nat.pow_le_pow_left (Nat.le_mul_of_pos_left (J.T.jobs j).p.inner hfit.rows)
      (J.T.jobs j).p.depth
    omega
  have hPl := hPl3 ⟨j, hj⟩
  have hpm := hPl
  have e1 : mem (J.jp+3*j) = (sj.val : ℤ) := by simpa using hPl 0 (by simp)
  have e2 : mem (J.jp+3*j+1) = (J.rb j : ℤ) := by simpa using hPl 1 (by simp)
  have hspm := h2ceb_spec_mem (hs3 j hj)
  have hspr := h2cea_spec_rows (hs3 j hj)
  have hrow := hrs sj
  have hw0 := hrow.1
  have hnr1 : mem (J.I.rowT+4*sj.val) = (J.I.wPtr sj : ℤ) := by simpa using hw0 0 (by simp)
  have hnr2 : mem (J.I.rowT+4*sj.val+1) = ((J.I.rw sj).length : ℤ) := by simpa using hw0 1 (by simp)
  have hsl := sj.isLt
  have hkeyI : J.I.O.keys (J.I.gs sj) ≤ (J.T.jobs j).p.inner^(J.T.jobs j).p.depth := by
    rw [hshD]
    exact (Nat.lt_pow_succ_log_self hshI _).le
  have hnrle : (J.I.rw sj).length ≤ Pd := by
    have := Finset.single_le_sum (f := fun s => (J.I.rw s).length) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ sj)
    have h2 := hsumrw
    omega
  have hdepI : (J.T.jobs j).p.depth ≤ (J.T.jobs j).p.inner^(J.T.jobs j).p.depth := by
    exact le_of_lt (Nat.lt_pow_self hshI)
  have hjp : J.jp+3*J.T.total ≤ rj := hPl1
  have hrr' : J.I.rowT+4*J.I.ng ≤ J.rr := hr1
  have hsp20 : J.spc+20*J.T.total ≤ rj := hs1
  have hPl2' : oracleLightDenseSpan live J.jp ((3*J.T.total : ℕ) : ℤ) := by push_cast; exact hPl2
  have hs2' : oracleLightDenseSpan live J.spc ((20*J.T.total : ℕ) : ℤ) := by push_cast; exact hs2
  have hr2' : oracleLightDenseSpan live J.I.rowT ((4*J.I.ng : ℕ) : ℤ) := by push_cast; exact hr2
  have hPd0 : Pd ≤ Pd*Pd+Pd := Nat.le_add_left _ _
  refine ⟨by rw [hsF]; exact e1, e2, by simpa [h2cebDep] using hspm.1, hspr,
    by simpa [h2cebInn] using hspm.2.1, by rw [hsF, hwF]; exact hnr1, by rw [hsF, hnF]; exact hnr2,
    by simpa using h2ceb_live hPl2' (c := 3*j) (by omega),
    by simpa [Nat.add_assoc] using h2ceb_live hPl2' (c := 3*j+1) (by omega),
    by simpa [Nat.add_assoc] using h2ceb_live hs2' (c := 20*j+13) (by omega),
    by simpa [Nat.add_assoc] using h2ceb_live hs2' (c := 20*j+14) (by omega),
    by simpa [Nat.add_assoc] using h2ceb_live hs2' (c := 20*j+15) (by omega),
    by rw [hsF]; simpa using h2ceb_live hr2' (c := 4*sj.val) (by omega),
    by rw [hsF]; simpa [Nat.add_assoc] using h2ceb_live hr2' (c := 4*sj.val+1) (by omega),
    by omega, by omega, by rw [hsF]; omega, by rw [hsF]; omega,
    by simp only [h2ceaRows, h2cebDep]; exact Nat.one_le_pow _ _ hshR,
    by simp only [h2cebInn, h2cebDep]; exact Nat.one_le_pow _ _ (lt_trans Nat.zero_lt_one hshI),
    by simp only [h2cebDep]; omega, by rw [hnF]; omega,
    by
      simp only [h2ceaRows, h2cebDep]
      rw [hnF]
      have := Nat.mul_le_mul hnrle hRle
      omega,
    fun u q hq => by
      obtain ⟨h, hu, β, hβ, -, hb2⟩ := hq
      rw [← hb2]; exact lt_of_lt_of_le (Fin.isLt _) hkeyI,
    fun u hu hb mem' L' hm hL => ?_⟩
  rw [hsF, hwF]
  have hb' : J.rb j*(J.T.jobs j).p.rows^(J.T.jobs j).p.depth+u < (J.I.rw sj).length := by
    rw [← hnF]; exact hb
  obtain ⟨D, hkl, hiff⟩ := h2cea_real hJ hfs sj _ u _ hb' hkeyI mem' L' hm hL
  refine ⟨D, hkl, fun q => ?_⟩
  rw [← hiff q]
  exact ⟨fun ⟨h, hu', hs⟩ => hs, fun hs => ⟨hj, hb', hs⟩⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrEmitApanPost` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`, EA (`A` panels): the postcondition
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2cea_seg3 {μ : ℕ → ℤ} {a : ℕ} {w x y : ℤ} (h1 : μ a = w) (h2 : μ (a+1) = x)
    (h3 : μ (a+2) = y) : Seg μ a [w, x, y] := by
  intro i hi
  simp only [List.length_cons, List.length_nil] at hi
  interval_cases i <;> simpa

section

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

open Classical in
/-- The panel value is the job's `A` entry. -/
theorem h2cea_val_eq {W : ℕ} {R gC : List ℕ → ℕ} {M : H2MMenu} {ps : PlanStage} {lim : Limits}
    {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem : ℕ → ℤ} {live : Set ℤ} {rj fr : ℕ}
    {J : H2Q3CJW x hp} (hJ : J.At W R gC M ps lim hn source plan b hb mem live rj fr)
    {j : ℕ} (hj : j < J.T.total) (u : ℕ) (c : ℕ) :
    (if J.rb j*(J.T.jobs j).p.rows^(J.T.jobs j).p.depth+u < h2ceaNr J j ∧ c ∈ h2ceaSset J j u
      then (1 : ℤ) else 0) =
    if h : J.rb j*(J.T.jobs j).p.rows^(J.T.jobs j).p.depth+u < (J.I.rw (J.sOf ⟨j, hj⟩)).length then
      if c < J.I.O.keys (J.I.gs (J.sOf ⟨j, hj⟩)) ∧
        ∃ β ∈ J.I.D.anchors J.I.hc ((J.I.rw (J.sOf ⟨j, hj⟩)).get ⟨_, h⟩),
          J.I.O.owner ((J.I.rw (J.sOf ⟨j, hj⟩)).get ⟨_, h⟩) β = J.I.gs (J.sOf ⟨j, hj⟩) ∧
          ((J.I.slot (J.I.gs (J.sOf ⟨j, hj⟩))) (J.I.O.key (J.I.gs (J.sOf ⟨j, hj⟩)) β)).val = c
      then 1 else 0
    else 0 := by
  classical
  have hnF : h2ceaNr J j = (J.I.rw (J.sOf ⟨j, hj⟩)).length := by simp [h2ceaNr, hj]
  rw [hnF]
  by_cases h : J.rb j*(J.T.jobs j).p.rows^(J.T.jobs j).p.depth+u < (J.I.rw (J.sOf ⟨j, hj⟩)).length
  · rw [dif_pos h]
    have hiff : c ∈ h2ceaSset J j u ↔ (c < J.I.O.keys (J.I.gs (J.sOf ⟨j, hj⟩)) ∧
        ∃ β ∈ J.I.D.anchors J.I.hc ((J.I.rw (J.sOf ⟨j, hj⟩)).get ⟨_, h⟩),
          J.I.O.owner ((J.I.rw (J.sOf ⟨j, hj⟩)).get ⟨_, h⟩) β = J.I.gs (J.sOf ⟨j, hj⟩) ∧
          ((J.I.slot (J.I.gs (J.sOf ⟨j, hj⟩))) (J.I.O.key (J.I.gs (J.sOf ⟨j, hj⟩)) β)).val = c) := by
      constructor
      · rintro ⟨h1, h2, β, hβ, ho, hs⟩
        exact ⟨by rw [← hs]; exact Fin.isLt _, β, hβ, ho, hs⟩
      · rintro ⟨-, β, hβ, ho, hs⟩
        exact ⟨hj, h, β, hβ, ho, hs⟩
    by_cases h2 : c ∈ h2ceaSset J j u
    · rw [if_pos ⟨h, h2⟩, if_pos (hiff.1 h2)]
    · rw [if_neg (fun h' => h2 h'.2), if_neg (fun h' => h2 (hiff.2 h'))]
  · rw [dif_neg h, if_neg (fun h' => h h'.1)]

/-- The program's output is the `H2Q3CEA` postcondition. -/
theorem h2cea_post {W : ℕ} {R gC : List ℕ → ℕ} {M : H2MMenu} {ps : PlanStage} {lim : Limits}
    {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem : ℕ → ℤ} {live : Set ℤ} {r fr : ℕ}
    {J : H2Q3CJW x hp} (hJ : J.At W R gC M ps lim hn source plan b hb mem live r fr)
    {out : State} {live' : Set ℤ}
    (hout : H2ceaOut mem live fr J.T.total r J.T.w J.rb (h2cebDep J) (h2ceaRows J) (h2cebInn J)
      (h2ceaNr J) (h2ceaSset J) out live') :
    H2Q3CEA W R gC M ps lim x hp hn source plan b hb out.mem live'
      (h2ceaPp (fr+J.T.total+J.T.w) (fun i => (h2ceaRows J i^h2cebDep J i)*(h2cebInn J i^h2cebDep J i))
        J.T.total)
      (h2ceaPp (fr+J.T.total+J.T.w) (fun i => (h2ceaRows J i^h2cebDep J i)*(h2cebInn J i^h2cebDep J i))
        J.T.total+3) := by
  obtain ⟨o0, otab, ofill, oa, ob, oc, ofr, ol1, ol2, ol3, osub⟩ := hout
  set sz : ℕ → ℕ := fun i => (h2ceaRows J i^h2cebDep J i)*(h2cebInn J i^h2cebDep J i) with hsz
  set pp := h2ceaPp (fr+J.T.total+J.T.w) sz J.T.total with hpp
  have hJ0 := hJ
  obtain ⟨-, -, hfrr, hrj12, hI, hPlan, hComp, -⟩ := hJ0
  have hJ' := h2q3ce_at_frame hJ ofr osub
  have hge : fr+J.T.total+J.T.w ≤ pp := by
    rw [hpp]; unfold h2ceaPp; omega
  refine ⟨J, r, fr, fr, h2ceaPp (fr+J.T.total+J.T.w) sz, h2cea_seg3 oa ob oc, ?_, by omega, by omega,
    hJ', by omega, ?_, fun j hj => ?_⟩
  · exact h2q3ceh_span (L := live') (a := pp) (n := 3) fun c hc => ol3 c hc
  · exact h2q3ceh_span (L := live') (a := fr) (n := J.T.total) fun c hc => ol1 c hc
  · have hle := h2cea_pp_le (fr+J.T.total+J.T.w) sz (show j+1 ≤ J.T.total from hj)
    have hsz' : ((J.T.jobs j).p.rows*(J.T.jobs j).p.inner)^(J.T.jobs j).p.depth = sz j := mul_pow _ _ _
    refine ⟨otab j hj, by rw [hsz']; omega, ?_, fun u c => ?_⟩
    · have := h2q3ceh_span (L := live') (a := h2ceaPp (fr+J.T.total+J.T.w) sz j)
        (n := ((J.T.jobs j).p.rows*(J.T.jobs j).p.inner)^(J.T.jobs j).p.depth)
        fun c hc => ol2 j hj c (by have := hsz'; simp only [hsz] at this; omega)
      push_cast at this
      exact this
    · have hu := (finFunctionFinEquiv u).isLt
      have hc := (finFunctionFinEquiv c).isLt
      have hf := ofill j hj _ hu _ hc
      obtain ⟨-, -, -, -, hA, -⟩ := hComp.1 ⟨j, hj⟩
      rw [hA u c]
      unfold h2QDenseIndex
      rw [← Nat.add_assoc]
      exact hf.trans (h2cea_val_eq hJ hj _ _)

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrEmitApanClock` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`, EA (`A` panels): the clock
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2cea_sum_expand (tot w : ℕ) (dep R I : ℕ → ℕ) :
    ∑ j ∈ Finset.range tot, (30*dep j+20*(R j*I j)+R j*(120*w+40*I j+320)+620) =
      30*∑ j ∈ Finset.range tot, dep j+60*∑ j ∈ Finset.range tot, (R j*I j)+
        (120*w+320)*∑ j ∈ Finset.range tot, R j+620*tot := by
  induction tot with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; simp only [Finset.sum_range_succ]; ring

/-- The depths and the `A` panel sizes are below the clocks of `d` and `c2`. -/
theorem h2cea_sums (T : H2QTiles) :
    (∑ j ∈ Finset.range T.total, (T.jobs j).p.depth) ≤ h2QTileTime T ∧
    (∑ j ∈ Finset.range T.total, ((T.jobs j).p.rows^(T.jobs j).p.depth*
      (T.jobs j).p.inner^(T.jobs j).p.depth)) ≤ h2QDenseTime T := by
  refine ⟨(h2ceb_sums T).1, ?_⟩
  unfold h2QDenseTime
  have h : ∑ j ∈ Finset.range T.total, ((T.jobs j).p.rows^(T.jobs j).p.depth*
      (T.jobs j).p.inner^(T.jobs j).p.depth) ≤
      ∑ j ∈ Finset.range T.total, (((T.jobs j).p.rows*(T.jobs j).p.inner)^(T.jobs j).p.depth+
        ((T.jobs j).p.inner*(T.jobs j).p.cols)^(T.jobs j).p.depth+2*(T.jobs j).b.count+20) :=
    Finset.sum_le_sum fun j _ => by rw [← mul_pow]; omega
  exact le_trans h (Nat.le_add_left _ _)

/-- `w` is below the envelope (regular), by `w ≤ W·(log₂ n+2)` and `n² ≤ env`. -/
theorem h2cea_w_le_env {W : ℕ} {x : OracleInst} [NeZero x.p] (hn : 0 < x.n) {w : ℕ}
    (hw : w ≤ h2WMax W (foldedScratchOracleTask.pars x)) :
    w ≤ 3*W*h2Env (foldedScratchOracleTask.pars x) := by
  have hN : parN (foldedScratchOracleTask.pars x) = x.n := rfl
  have h1 := h2EnvU_le (foldedScratchOracleTask.pars x)
  have h2 : h2EnvU (foldedScratchOracleTask.pars x) ≥ x.n := by
    unfold h2EnvU; rw [hN]
    calc x.n ≤ x.n^2 := by nlinarith
      _ ≤ x.n^2*(Nat.log 2 (parU (foldedScratchOracleTask.pars x)+1)+1) := Nat.le_mul_of_pos_right _ (by omega)
  have h3 : Nat.log 2 x.n ≤ x.n := Nat.log_le_self _ _
  unfold h2WMax at hw
  rw [hN] at hw
  calc w ≤ W*(Nat.log 2 x.n+2) := hw
    _ ≤ W*(3*x.n) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ W*(3*h2Env (foldedScratchOracleTask.pars x)) := Nat.mul_le_mul_left _ (by omega)
    _ = 3*W*h2Env (foldedScratchOracleTask.pars x) := by ring

set_option maxRecDepth 20000 in
/-- The clock of the `A` panels. -/
theorem h2cea_clock {W : ℕ} {R gC : List ℕ → ℕ} {M : H2MMenu} {ps : PlanStage} {lim : Limits}
    {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
    {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} {r fr : ℕ} {J : H2Q3CJW x hp} {KB : ℕ}
    (hCost : ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (D : H2ADict x hp) (O : H2MOwner D)
      (T : H2QTiles) (grpOf : Fin T.total → Fin O.groups),
      h2Regular M.N (foldedScratchOracleTask.pars x) → H2MInventory M O →
      H2Q3CJobs M O T grpOf → H2Q3CLay W T x hp →
      7+(∑ j ∈ Finset.range T.total, selectorBatchDispatchCharge (T.jobs j).b.count (T.jobs j).fuel) ≤
        KB*(h2Env (foldedScratchOracleTask.pars x)+1) ∧
      h2QTileTime T ≤ KB*(h2Env (foldedScratchOracleTask.pars x)+1) ∧
      h2QDenseTime T ≤ KB*(h2Env (foldedScratchOracleTask.pars x)+1) ∧
      T.width ≤ KB*(h2Env (foldedScratchOracleTask.pars x)+1) ∧
      (T.w+1)*(∑ j ∈ Finset.range T.total, (T.jobs j).p.rows^(T.jobs j).p.depth) ≤
        KB*(h2Env (foldedScratchOracleTask.pars x)+1))
    (h : J.At W R gC M ps lim hn source plan b hb mem live r fr) {t : ℕ}
    (ht : t ≤ ∑ j ∈ Finset.range J.T.total, (30*h2cebDep J j+
      20*((h2ceaRows J j^h2cebDep J j)*(h2cebInn J j^h2cebDep J j))+
      (h2ceaRows J j^h2cebDep J j)*(120*J.T.w+40*(h2cebInn J j^h2cebDep J j)+320)+620)+40*J.T.w+400) :
    t ≤ h2Clock (500*KB+120*W+400) M.N
      (fun pars => 710*gC pars+320*gC pars*(R pars+1)*(h2WMax W pars+1)+40*h2WMax W pars+400)
      (foldedScratchOracleTask.pars x) := by
  rw [h2cea_sum_expand] at ht
  have hdg := h2q3ceh_dense_ge J.T
  obtain ⟨hs1, hs2⟩ := h2cea_sums J.T
  have hs1' : (∑ j ∈ Finset.range J.T.total, h2cebDep J j) ≤ h2QTileTime J.T := hs1
  have hs2' : (∑ j ∈ Finset.range J.T.total, (h2ceaRows J j^h2cebDep J j)*(h2cebInn J j^h2cebDep J j)) ≤
      h2QDenseTime J.T := hs2
  have hSR : (∑ j ∈ Finset.range J.T.total, (h2ceaRows J j^h2cebDep J j)) =
      ∑ j ∈ Finset.range J.T.total, (J.T.jobs j).p.rows^(J.T.jobs j).p.depth := rfl
  have h' := h
  obtain ⟨-, -, -, -, hI, hPlan, -, -, hPure, hLay, hCells, hRegion, hOff⟩ := h'
  obtain ⟨-, -, -, -, hOwned, -⟩ := hI
  obtain ⟨-, -, -, -, -, -, hInv, -⟩ := hOwned
  obtain ⟨-, -, -, hJobs, -⟩ := hPlan
  have hwle : J.T.w ≤ h2WMax W (foldedScratchOracleTask.pars x) := hLay.2.1
  unfold h2Clock
  by_cases hr : h2Regular M.N (foldedScratchOracleTask.pars x)
  · simp only [hr, ↓reduceIte]
    obtain ⟨-, c2, c3, -, c5⟩ := hCost x hp J.I.D J.I.O J.T (fun j => J.I.gs (J.sOf j)) hr hInv hJobs hLay
    have hww := h2cea_w_le_env (W := W) hn hwle
    rw [hSR] at ht
    clear hCost hOff hInv hJobs hLay hCells hRegion hwle hSR
    generalize ∑ j ∈ Finset.range J.T.total, (J.T.jobs j).p.rows^(J.T.jobs j).p.depth = SR at ht c5
    generalize h2Env (foldedScratchOracleTask.pars x) = En at c2 c3 c5 hww ⊢
    have hx : (500*KB+120*W+400)*(En+1) = 500*(KB*(En+1))+120*(W*En)+120*W+400*(En+1) := by ring
    have h6 : (120*J.T.w+320)*SR ≤ 320*((J.T.w+1)*SR) := by nlinarith [Nat.zero_le (J.T.w*SR)]
    have h7 : 3*W*En = 3*(W*En) := by ring
    rw [hx]
    omega
  · simp only [hr, ↓reduceIte]
    have h7 := hOff hr
    have hRj : ∀ j ∈ Finset.range J.T.total, (J.T.jobs j).p.rows^(J.T.jobs j).p.depth ≤
        R (foldedScratchOracleTask.pars x) := fun j hj => by
      have hj' := Finset.mem_range.1 hj
      have hfit := (J.T.jobs j).h
      have h1 := Nat.pow_le_pow_left (Nat.le_mul_of_pos_right (J.T.jobs j).p.rows hfit.inner)
        (J.T.jobs j).p.depth
      have h2 := h2q3cea_sz_le hPure hj'
      omega
    have hSR2 : (∑ j ∈ Finset.range J.T.total, (J.T.jobs j).p.rows^(J.T.jobs j).p.depth) ≤
        J.T.total*R (foldedScratchOracleTask.pars x) := by
      calc _ ≤ ∑ j ∈ Finset.range J.T.total, R (foldedScratchOracleTask.pars x) :=
            Finset.sum_le_sum hRj
        _ = _ := by simp
    rw [hSR] at ht
    clear hCost hOff hInv hJobs hLay hCells hRegion hSR hPure
    generalize ∑ j ∈ Finset.range J.T.total, (J.T.jobs j).p.rows^(J.T.jobs j).p.depth = SR at ht hSR2
    generalize ∑ j ∈ Finset.range J.T.total, selectorBatchDispatchCharge (J.T.jobs j).b.count (J.T.jobs j).fuel = Q at h7
    generalize gC (foldedScratchOracleTask.pars x) = G at h7 ⊢
    generalize R (foldedScratchOracleTask.pars x) = Rp at hSR2 ⊢
    generalize h2WMax W (foldedScratchOracleTask.pars x) = Wm at hwle ⊢
    have hT : J.T.total ≤ G := by omega
    have hA : 120*J.T.w+320 ≤ 320*(Wm+1) := by omega
    have hB : SR ≤ G*Rp := le_trans hSR2 (Nat.mul_le_mul_right _ hT)
    have hC := Nat.mul_le_mul hA hB
    have hD : 320*(Wm+1)*(G*Rp)+320*(Wm+1)*G = 320*G*(Rp+1)*(Wm+1) := by ring
    generalize (120*J.T.w+320)*SR = Y at ht hC
    generalize 320*(Wm+1)*(G*Rp) = Z at hC hD
    generalize 320*(Wm+1)*G = Z' at hD
    generalize 320*G*(Rp+1)*(Wm+1) = Z'' at hD ⊢
    omega

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrEmitApanBound` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`, EA (`A` panels): the size bounds
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- `w ≤ W·(log₂ n+2)` is polynomial. -/
theorem h2cea_w_le_pb {W : ℕ} {x : OracleInst} [NeZero x.p] {w : ℕ}
    (hw : w ≤ h2WMax W (foldedScratchOracleTask.pars x)) :
    w ≤ polyBound (W+2) 1 (foldedScratchOracleTask.pars x) := by
  have hN : parN (foldedScratchOracleTask.pars x) = x.n := rfl
  obtain ⟨u, hu⟩ : ∃ u, foldedScratchOracleTask.pars x = [x.n, u, x.s, x.p] := ⟨_, rfl⟩
  unfold h2WMax at hw
  rw [hN] at hw
  rw [hu]
  unfold polyBound
  simp only [List.map_cons, List.prod_cons, List.map_nil, List.prod_nil, pow_one]
  have h3 : Nat.log 2 x.n ≤ x.n := Nat.log_le_self _ _
  have hW : W ≤ 2^W := Nat.lt_two_pow_self.le
  have hpr : x.n+1 ≤ (x.n+1)*((u+1)*((x.s+1)*((x.p+1)*1))) := by
    apply Nat.le_mul_of_pos_right; positivity
  calc w ≤ W*(Nat.log 2 x.n+2) := hw
    _ ≤ 2^W*(2*(x.n+1)) := Nat.mul_le_mul hW (by omega)
    _ ≤ 2^(W+2)*((x.n+1)*((u+1)*((x.s+1)*((x.p+1)*1)))) := by
        rw [pow_add]
        have := Nat.mul_le_mul_left (2^W*4) hpr
        nlinarith [Nat.zero_le (2^W*x.n)]

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrEmitApanStage` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`, EA (`A` panels): the stage `frontierH2Q3CE_apanels`
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

def h2ceaKB (M : H2MMenu) (W : ℕ) : ℕ := Classical.choose (h2Q3C_cost5 M W)

def h2ceaNeed (s k : ℕ) (pars : List ℕ) : Need :=
  { word := polyBound (s+h2Q3VolK) (k+h2Q3VolK) pars*polyBound (s+h2Q3VolK) (k+h2Q3VolK) pars+polyBound (s+h2Q3VolK) (k+h2Q3VolK) pars,
    cells := polyBound (s+h2Q3VolK) (k+h2Q3VolK) pars*polyBound (s+h2Q3VolK) (k+h2Q3VolK) pars+
      3*polyBound (s+h2Q3VolK) (k+h2Q3VolK) pars+10,
    depth := 0 }

theorem h2ceaNeed_poly (s k : ℕ) : PolyNeedN (h2ceaNeed s k) := by
  refine ⟨2+((s+h2Q3VolK)+(s+h2Q3VolK)), (k+h2Q3VolK)+(k+h2Q3VolK), fun pars => ?_⟩
  have hge := h2Q_polyBound_ge (s+h2Q3VolK) (k+h2Q3VolK) pars
  have hV : 64 ≤ h2Q3VolK := by unfold h2Q3VolK h2Q3ValK; norm_num
  have hm : polyBound (s+h2Q3VolK) (k+h2Q3VolK) pars*polyBound (s+h2Q3VolK) (k+h2Q3VolK) pars =
      polyBound ((s+h2Q3VolK)+(s+h2Q3VolK)) ((k+h2Q3VolK)+(k+h2Q3VolK)) pars := h2q3cjp_pb_mul _ _ _ _ _
  have hc : 2^2 * polyBound ((s+h2Q3VolK)+(s+h2Q3VolK)) ((k+h2Q3VolK)+(k+h2Q3VolK)) pars =
      polyBound (2+((s+h2Q3VolK)+(s+h2Q3VolK))) ((k+h2Q3VolK)+(k+h2Q3VolK)) pars := h2q3cjp_pb_const _ _ _ _
  have hP : 65 ≤ polyBound (s+h2Q3VolK) (k+h2Q3VolK) pars := by omega
  have h4 : polyBound (s+h2Q3VolK) (k+h2Q3VolK) pars ≤ polyBound (s+h2Q3VolK) (k+h2Q3VolK) pars*polyBound (s+h2Q3VolK) (k+h2Q3VolK) pars :=
    Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨?_, ?_, ?_⟩
  · show polyBound (s+h2Q3VolK) (k+h2Q3VolK) pars*polyBound (s+h2Q3VolK) (k+h2Q3VolK) pars+polyBound (s+h2Q3VolK) (k+h2Q3VolK) pars ≤ _
    rw [← hc]; omega
  · show polyBound (s+h2Q3VolK) (k+h2Q3VolK) pars*polyBound (s+h2Q3VolK) (k+h2Q3VolK) pars+
      3*polyBound (s+h2Q3VolK) (k+h2Q3VolK) pars+10 ≤ _
    rw [← hc]
    have : 3*polyBound (s+h2Q3VolK) (k+h2Q3VolK) pars+10 ≤ 3*(polyBound (s+h2Q3VolK) (k+h2Q3VolK) pars*polyBound (s+h2Q3VolK) (k+h2Q3VolK) pars) := by
      nlinarith
    omega
  · show 0 ≤ _; omega

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
def h2ceaStage (W : ℕ) (R gC : List ℕ → ℕ) (M : H2MMenu) (ps : PlanStage) (s k : ℕ)
    (hR : ∀ pars, R pars ≤ polyBound s k pars) :
    H2QStage (H2Q3CJobsP W R gC M ps) (H2Q3CEA W R gC M ps) where
  lib := fun _ => [h2q3ceaProg]
  entry := 0
  K := 500*h2ceaKB M W+120*W+400
  N := M.N
  g := fun pars => 710*gC pars+320*gC pars*(R pars+1)*(h2WMax W pars+1)+40*h2WMax W pars+400
  need := h2ceaNeed (s+W) k
  need_poly := h2ceaNeed_poly (s+W) k
  spec base P hInst lim d x _ hp hn source plan b hb mem live r fr hPre hNeed := by
    obtain ⟨J, hJ⟩ := H2Q3CJobsP.toW hPre
    have hb0 : P[base+0]? = some h2q3ceaProg := by
      rw [hInst 0 (by simp)]; simp
    have hcells : fr+(polyBound (s+W+h2Q3VolK) (k+h2Q3VolK) (foldedScratchOracleTask.pars x)*
        polyBound (s+W+h2Q3VolK) (k+h2Q3VolK) (foldedScratchOracleTask.pars x)+
        3*polyBound (s+W+h2Q3VolK) (k+h2Q3VolK) (foldedScratchOracleTask.pars x)+10) ≤ lim.space := hNeed.cells
    have hsw : (lim.space : ℤ) ≤ lim.word := hNeed.space
    have hV : 64 ≤ h2Q3VolK := by unfold h2Q3VolK h2Q3ValK; norm_num
    generalize hPd : polyBound (s+W+h2Q3VolK) (k+h2Q3VolK) (foldedScratchOracleTask.pars x) = Pd at hcells
    have hRP : R (foldedScratchOracleTask.pars x) ≤ Pd :=
      le_trans (hR _) (hPd ▸ polyBound_mono (by omega) (by omega) _)
    have hDN : polyBound h2Q3VolK h2Q3VolK (foldedScratchOracleTask.pars x) ≤ Pd :=
      hPd ▸ polyBound_mono (by omega) (by omega) _
    have hP65 : 64 < Pd := by
      rw [← hPd]; exact lt_of_le_of_lt (by omega) (h2Q_polyBound_ge (s+W+h2Q3VolK) (k+h2Q3VolK) _)
    have hJ0 := hJ
    obtain ⟨hSegJ, hSpanJ, hfrr, hrj12, hI, hPlan, hComp, hLists, hPure, hLay, hCells, hRegion, -⟩ := hJ0
    have hwle : J.T.w ≤ h2WMax W (foldedScratchOracleTask.pars x) := hLay.2.1
    have hw12 : 12 ≤ J.T.w := hLay.1
    have hwPd : J.T.w ≤ Pd :=
      le_trans (h2cea_w_le_pb hwle) (hPd ▸ polyBound_mono (by omega) (by omega) _)
    obtain ⟨hTot, -⟩ := h2q3ceh_sizes hJ
    have hPP : Pd ≤ Pd*Pd := Nat.le_mul_of_pos_left _ (by omega)
    have hRtot : J.T.total ≤ Pd := by omega
    have hRhl : J.T.hi-J.T.lo ≤ Pd := by omega
    have hSsz : ∑ i ∈ Finset.range J.T.total, (h2ceaRows J i^h2cebDep J i)*(h2cebInn J i^h2cebDep J i) ≤
        Pd*Pd := by
      have h1 : ∑ i ∈ Finset.range J.T.total, (h2ceaRows J i^h2cebDep J i)*(h2cebInn J i^h2cebDep J i) ≤
          J.T.total*(J.T.hi-J.T.lo) := by
        refine h2ceb_sum_le J.T (fun i => (h2ceaRows J i^h2cebDep J i)*(h2cebInn J i^h2cebDep J i)) _
          fun j hj => ?_
        have := h2q3cea_sz_le hPure hj
        rw [mul_pow] at this
        exact this
      exact le_trans h1 (Nat.mul_le_mul hRtot hRhl)
    have hrd := h2q3cjp_reads J.I hI
    obtain ⟨⟨rr1, rl1, rr2, rl2, rr3⟩, -⟩ := hrd
    have hI0 := hI
    obtain ⟨hS, hd, hfro, hrr, hOwned, hRows⟩ := hI0
    obtain ⟨hSo, hdo, hfo, hrfo, -⟩ := hOwned
    have hSeg : ∀ i (hi : i < 12), mem (r+i) = ([(fr : ℤ), (J.rr : ℤ), (J.jp : ℤ), (J.lt : ℤ),
        (J.zt : ℤ), (J.spc : ℤ), (J.T.w : ℤ), (J.T.total : ℤ), (J.T.base : ℤ), (J.T.hi : ℤ),
        (J.T.stage : ℤ), (J.T.width : ℤ)] : List ℤ)[i]'(by simpa using hi) := fun i hi =>
      hSegJ i (by simpa using hi)
    have j1 : mem (r+1) = J.rr := by simpa using hSeg 1 (by norm_num)
    have j2 : mem (r+2) = J.jp := by simpa using hSeg 2 (by norm_num)
    have j5 : mem (r+5) = J.spc := by simpa using hSeg 5 (by norm_num)
    have j6 : mem (r+6) = J.T.w := by simpa using hSeg 6 (by norm_num)
    have j7 : mem (r+7) = J.T.total := by simpa using hSeg 7 (by norm_num)
    have o4 : mem (J.I.ro+4) = J.I.rOff := by simpa using hSo 4 (by simp)
    have o5 : mem (J.I.ro+5) = J.I.aOff := by simpa using hSo 5 (by simp)
    have z : ∀ i, i < 12 → ((r+i : ℕ) : ℤ) ∈ live := fun i hi => h2q3ceh_live hSpanJ hi
    have zo : ∀ i, i < 6 → ((J.I.ro+i : ℕ) : ℤ) ∈ live := fun i hi => h2q3ceh_live hdo hi
    have hok := h2cea_jobok hJ (by omega) hRP hDN (by omega)
    have hword : ((2^(J.T.w+1) : ℕ) : ℤ) ≤ lim.word := by
      have h4 := hPure.2.2.2.2.1
      have : (2^(J.T.w+1) : ℕ) = 2*2^J.T.w := by ring
      rw [this]
      push_cast at h4 ⊢
      nlinarith [pow_pos (show (0:ℤ) < 2 by norm_num) J.T.w]
    have hge : fr+J.T.total+J.T.w ≤ h2ceaPp (fr+J.T.total+J.T.w)
        (fun i => (h2ceaRows J i^h2cebDep J i)*(h2cebInn J i^h2cebDep J i)) J.T.total := by
      unfold h2ceaPp; beta_reduce; omega
    have hle : h2ceaPp (fr+J.T.total+J.T.w)
        (fun i => (h2ceaRows J i^h2cebDep J i)*(h2cebInn J i^h2cebDep J i)) J.T.total ≤
        fr+J.T.total+J.T.w+Pd*Pd := by
      unfold h2ceaPp; beta_reduce; omega
    have key := h2q3cea_run_iends (P := P) (d := d) (σ := ⟨frame [(b : ℤ), (r : ℤ), (fr : ℤ)], mem⟩)
      (L := live) (r := r) (fr := fr) (rr := J.rr) (jp := J.jp) (spc := J.spc) (total := J.T.total)
      (w := J.T.w) (ro := J.I.ro) (rowT := J.I.rowT) (rOff := J.I.rOff) (aOff := J.I.aOff)
      (sv := h2cebSF J) (rbv := J.rb) (depv := h2cebDep J) (rowsv := h2ceaRows J)
      (innerv := h2cebInn J) (wptrv := h2ceaWp J) (nrv := h2ceaNr J) (Sset := h2ceaSset J)
      hsw (by nlinarith) (by simp [frame]) (by simp [frame]) j1 j2 j5 j7 j6 rr1 rr2 o4 o5
      (z 1 (by norm_num)) (z 2 (by norm_num)) (z 5 (by norm_num)) (z 7 (by norm_num))
      (z 6 (by norm_num)) rl1 rl2 (zo 4 (by norm_num)) (zo 5 (by norm_num))
      (by omega) (by omega) (by omega) hword (by omega) (fun j hj => hok j hj) (by unfold h2ceaPp at hle; beta_reduce at hle; omega) (by omega)
    obtain ⟨σ', t, L', hex, ht, hout⟩ := key
    have hT := h2cea_clock (Classical.choose_spec (h2Q3C_cost5 M W)) hJ ht
    have hPost := h2cea_post hJ hout
    obtain ⟨o0, otab, ofill, oa, ob, oc, ofr, ol1, ol2, ol3, osub⟩ := hout
    refine ⟨_, hb0, σ', t, L', _, _, hT, hex, o0, by omega, by omega,
      by simp only [h2ceaNeed]; rw [hPd]; omega, oa, by simpa using ol3 0 (by norm_num),
      fun z hz => ofr z hz, hPost⟩

/-- (EA, native M–L) The `A` panels, proved. -/
theorem frontierH2Q3CE_apanels_done : type_of% @frontierH2Q3CE_apanels := fun W R gC M ps hR => by
  obtain ⟨s, k, hR⟩ := hR
  exact ⟨h2ceaStage W R gC M ps s k hR⟩

#print axioms frontierH2Q3CE_apanels_done

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrFinal` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `csr`, from the closed parts

`FrontierH2_Q3_Csr` cannot import the closed parts (they import it), so the composition
`frontierH2Q3_csr_of_parts` is restated here: `frontierH2Q3_csr_of_apanels` takes the A-panels
stage as its only hypothesis.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- (composition, closed but for the A panels) c1'. -/
theorem frontierH2Q3_csr_of_apanels (hA : type_of% @frontierH2Q3CE_apanels) :
    type_of% @frontierH2Q3_csr := fun ps M => by
  obtain ⟨W,s,k,R,hR,gC,⟨S₂⟩⟩ := frontierH2Q3C_jobs_final M ps
  obtain ⟨KB,hCost⟩ := h2Q3C_cost_done M W
  obtain ⟨S₁⟩ := frontierH2Q3C_rows_done M ps
  obtain ⟨S₃⟩ := frontierH2Q3C_emit_of_apanels hA W R gC M ps ⟨s,k,hR⟩
  exact ⟨h2Q3CBudget M KB W s k R gC hR,rfl,⟨(S₁.seq (S₂.seq S₃)).mapPost
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => h2Q3C_densed hCost h⟩⟩

/-- c1', with the A panels closed. -/
theorem frontierH2Q3_csr_done : type_of% @frontierH2Q3_csr :=
  frontierH2Q3_csr_of_apanels frontierH2Q3CE_apanels_done

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierH2Q3_csr_of_apanels

#print axioms APSPResearch.Frontier.frontierH2Q3_csr_done

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aFillCnt` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
STATUS (fill helpers, prefix `h2q3k1f_`; all confirmed by bq.sh, no sorry):
* DONE `h2Q3K1a2_fCrop_done` (FillCropDone; Cnt, NS, Crop), `h2Q3K1a2_fAddr_done` (FillAddrDone; Par,
  Addr), `h2Q3K1a2_fScan_done` (FillScanDone; Scan, ScanRun, ScanMath).
* `FillNS`: `IMeets.exact` keeps the live set exactly for store-free procedures (needed because the
  Addr/Crop specs say `r' = live`; the Sm framework only gives `⊆`).
* TODO `h2Q3K1a2_fPrep` (needs the `H2Q3KWordsAt` pointer route r₀→rw→r₁→ctx, `PlanStored`,
  powTable, division of site masks) and `h2Q3K1a2_fTop` (odometer over 12^L; per word scan, three
  addr, band read, crop). Not started. Helper procs use libs `[proc, callee]` at `A.aN`, `A.aN+1`.
-/

/-!
# H2 / Q3, bank F1a, `fill`: the counting loop `cnt(rp, L, sp, tg)` (shared by `fCrop`)

`cnt` returns `Σ_{i<L} [mem[sp+i] = tg] · mem[rp+i]`, read only. Registers `0 rp, 1 L, 2 sp, 3 tg,
4 i, 5 acc, 6 bit, 7 dig`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

def h2q3k1fCntBody : List Sm :=
  [.ld 6 (v 0 +' v 4), .ld 7 (v 2 +' v 4), .cset (.eq (v 7) (v 3)) 5 (v 5 +' v 6)]

def h2q3k1fCnt : Stmt :=
  smStmt [.set 5 (k 0)] ;; (Stmt.for 4 (v 1) (smStmt h2q3k1fCntBody) ;; smStmt [.set 0 (v 5)])

/-- The count over the first `j` positions. -/
def h2q3k1fCntSum (μ : ℕ → ℤ) (rp sp tg j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range j, if (μ (sp+i)).toNat = tg then (μ (rp+i)).toNat else 0

theorem h2q3k1fCntSum_le (μ : ℕ → ℤ) (rp sp tg j : ℕ) (h : ∀ i < j, (μ (rp+i)).toNat ≤ 1) :
    h2q3k1fCntSum μ rp sp tg j ≤ j := by
  unfold h2q3k1fCntSum
  calc _ ≤ ∑ i ∈ Finset.range j, 1 := Finset.sum_le_sum fun i hi => by
        have := h i (Finset.mem_range.1 hi); split_ifs <;> omega
    _ = j := by simp

section

variable {lim : Limits} {P : Program} {d : ℕ} (E : SmEnv)

theorem h2q3k1fCnt_iter (rp L sp tg : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hr : ∀ i < L, ((rp+i : ℕ) : ℤ) ∈ r0) (hs : ∀ i < L, ((sp+i : ℕ) : ℤ) ∈ r0) :
    ∀ j ≤ L, (smIter E h2q3k1fCntBody 4 (smRun E [.set 5 (k 0)] (m3init [rp, L, sp, tg] μ r0)) j).ρ 0 = rp ∧
      (smIter E h2q3k1fCntBody 4 (smRun E [.set 5 (k 0)] (m3init [rp, L, sp, tg] μ r0)) j).ρ 1 = L ∧
      (smIter E h2q3k1fCntBody 4 (smRun E [.set 5 (k 0)] (m3init [rp, L, sp, tg] μ r0)) j).ρ 2 = sp ∧
      (smIter E h2q3k1fCntBody 4 (smRun E [.set 5 (k 0)] (m3init [rp, L, sp, tg] μ r0)) j).ρ 3 = tg ∧
      (smIter E h2q3k1fCntBody 4 (smRun E [.set 5 (k 0)] (m3init [rp, L, sp, tg] μ r0)) j).ρ 4 = j ∧
      (smIter E h2q3k1fCntBody 4 (smRun E [.set 5 (k 0)] (m3init [rp, L, sp, tg] μ r0)) j).ρ 5 =
        h2q3k1fCntSum μ rp sp tg j ∧
      (smIter E h2q3k1fCntBody 4 (smRun E [.set 5 (k 0)] (m3init [rp, L, sp, tg] μ r0)) j).μ = μ ∧
      (smIter E h2q3k1fCntBody 4 (smRun E [.set 5 (k 0)] (m3init [rp, L, sp, tg] μ r0)) j).r = r0 := by
  intro j
  induction j with
  | zero =>
    intro _
    simp [smIter, smRun, m3init, Sm.step, slEv, Function.update_apply, h2q3k1fCntSum]
  | succ j ih =>
    intro hj
    obtain ⟨h0, h1, h2, h3, h4, h5, hm, hr'⟩ := ih (by omega)
    simp only [smIter]
    generalize smIter E h2q3k1fCntBody 4 (smRun E [.set 5 (k 0)] (m3init [rp, L, sp, tg] μ r0)) j = s at *
    by_cases hc : (μ (sp+j)).toNat = tg
    · simp [smRun, h2q3k1fCntBody, Sm.step, slEv, Function.update_apply, h0, h1, h2, h3, h4, h5,
        hm, hr', Cn.b, h2q3k1fCntSum, Finset.sum_range_succ, hc]
    · simp [smRun, h2q3k1fCntBody, Sm.step, slEv, Function.update_apply, h0, h1, h2, h3, h4, h5,
        hm, hr', Cn.b, h2q3k1fCntSum, Finset.sum_range_succ, hc]

theorem h2q3k1fCnt_cost (s0 : SlSt) (n : ℕ) :
    m3cost E [.set 5 (k 0)] h2q3k1fCntBody [.set 0 (v 5)] 4 (v 1) n s0 = 26*n+10 := by
  unfold m3cost
  simp [smCost, Sm.cost, Expr.cost, h2q3k1fCntBody, Finset.sum_const, Cn.cost]
  omega

theorem h2q3k1fCnt_imeets (E : SmEnv) {p B : ℕ} (hB : (B : ℤ) ≤ lim.word) (hp : P[p]? = some h2q3k1fCnt)
    (rp L sp tg : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hrp : rp+L ≤ B) (hsp : sp+L ≤ B) (hLB : L ≤ B) (hk : 0 ≤ B)
    (hrs : rp+L ≤ lim.space) (hss : sp+L ≤ lim.space)
    (hr : ∀ i < L, ((rp+i : ℕ) : ℤ) ∈ r0) (hs : ∀ i < L, ((sp+i : ℕ) : ℤ) ∈ r0)
    (hb : ∀ i < L, 0 ≤ μ (rp+i) ∧ (μ (rp+i)).toNat ≤ 1) (hd : ∀ i < L, 0 ≤ μ (sp+i)) :
    IMeets lim P p d [(rp : ℤ),(L : ℤ),(sp : ℤ),(tg : ℤ)] μ r0 (26*L+10)
      fun ret μ' r' => ret = ((h2q3k1fCntSum μ rp sp tg L : ℕ) : ℤ) ∧ μ' = μ ∧ r0 ⊆ r' := by
  have hit := h2q3k1fCnt_iter E rp L sp tg μ r0 hr hs
  have hle := h2q3k1fCntSum_le μ rp sp tg
  refine (m3proc3_imeets (d := d) E hB [.set 5 (k 0)] [.set 0 (v 5)] h2q3k1fCntBody 4 (v 1) L
    [rp, L, sp, tg] μ r0 hp ?_ ?_ ?_ ?_ ?_ ?_).mono (by rw [h2q3k1fCnt_cost]) ?_
  · simp [smOk, Sm.ok, slRok, Expr.cost]
  · simp [h2q3k1fCntBody, Sm.dest]
  · intro j hj
    obtain ⟨h0, h1, -⟩ := hit j hj
    simp only [slRok, slEv, h1]; exact ⟨trivial, trivial⟩
  · intro j hj
    obtain ⟨h0, h1, h2, h3, h4, h5, hm, hr'⟩ := hit j hj.le
    generalize smIter E h2q3k1fCntBody 4 (smRun E [.set 5 (k 0)] (m3init [rp, L, sp, tg] μ r0)) j = s at *
    have e1 := hb j hj
    have e2 := hd j hj
    have hsum := hle j (fun i hi => (hb i (by omega)).2)
    simp only [h2q3k1fCntBody, smOk, Sm.ok, Sm.step, slRok, slEv, h0, h2, h4, h5, hm, hr', Cn.ok,
      Function.update_apply, Cn.b]
    simp only [show (7:ℕ) ≠ 6 by omega, show (3:ℕ) ≠ 6 by omega, show (5:ℕ) ≠ 6 by omega,
      show (6:ℕ) ≠ 7 by omega, show (3:ℕ) ≠ 7 by omega, show (5:ℕ) ≠ 7 by omega, ↓reduceIte,
      Int.toNat_natCast, h3]
    have e3 : sp+j ≤ B := by omega
    simp only [Nat.reduceEqDiff, ↓reduceIte]
    and_intros
    all_goals try first | trivial | omega | exact hr j hj | exact hs j hj | exact e1.1 | exact e2
    intro _; and_intros <;> first | trivial | omega
  · simp [smOk, Sm.ok, slRok, slEv, Function.update_apply, hit L le_rfl |>.2.2.2.2.2.1, Sm.step]
  · have := m3_ofnat_le hB; exact le_trans (by exact_mod_cast hLB) hB
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    obtain ⟨-, -, -, -, -, h5, hm, hr'⟩ := hit L le_rfl
    simp only [m3fin] at h1 h2 h3
    generalize smIter E h2q3k1fCntBody 4 (smRun E [.set 5 (k 0)] (m3init [rp, L, sp, tg] μ r0)) L = s at *
    simp only [smRun, Sm.step, slEv, Function.update_apply, ite_true] at h1 h2 h3
    refine ⟨by rw [h1, h5], by rw [h2, hm], hr' ▸ h3⟩

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aFillCrop` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill`: the crop test (code and loop invariants)

`crop(rg, nR, L, st)`: registers `0 rg, 1 nR, 2 L, 3 st, 4 r, 5 ok, 6 rp, 7 cn, 8 co, 9 capN,
10 capO, 11 st+L, 12 L+2`. Row `r` is at `rp = rg+r*(L+2)`; two `cnt` calls (library slot `b+1`)
count the rare sites of the normal digits (`= 3`) and the opposite digits (`= 2`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

def h2q3k1fCropPre : List Sm := [.set 5 (k 1), .set 11 (v 3 +' v 2), .set 12 (v 2 +' k 2)]

def h2q3k1fCropBody (b : ℕ) : List Sm :=
  [.set 6 (v 0 +' (v 4 *' v 12)), .call (b+1) [v 6, v 2, v 3, k 3] 7,
   .call (b+1) [v 6, v 2, v 11, k 2] 8, .ld 9 (v 6 +' v 2), .ld 10 ((v 6 +' v 2) +' k 1),
   .cset (.lt (v 9) (v 7)) 5 (k 0), .cset (.lt (v 10) (v 8)) 5 (k 0)]

def h2q3k1fCrop (b : ℕ) : Stmt :=
  smStmt h2q3k1fCropPre ;; (Stmt.for 4 (v 1) (smStmt (h2q3k1fCropBody b)) ;; smStmt [.set 0 (v 5)])

def h2q3k1fCropLib (b : ℕ) : Program := [h2q3k1fCrop b, h2q3k1fCnt]

/-- The oracle of the `cnt` calls. -/
def h2q3k1fE : SmEnv where
  O _ args μ := h2q3k1fCntSum μ (args.getD 0 0) (args.getD 2 0) (args.getD 3 0) (args.getD 1 0)
  Mf _ _ μ := μ
  Rf _ _ r := r
  Tc _ args := 26*(args.getD 1 0)+10

/-- Row `r` of the regions at `rg`: the rare counts and caps. -/
def h2q3k1fRowOk (μ : ℕ → ℤ) (rg L st r : ℕ) : Prop :=
  h2q3k1fCntSum μ (rg+r*(L+2)) st 3 L ≤ (μ (rg+r*(L+2)+L)).toNat ∧
  h2q3k1fCntSum μ (rg+r*(L+2)) (st+L) 2 L ≤ (μ (rg+r*(L+2)+L+1)).toNat

theorem h2q3k1fAll_succ (P : ℕ → Prop) (j : ℕ) : (∀ r < j+1, P r) ↔ (∀ r < j, P r) ∧ P j :=
  ⟨fun h => ⟨fun r hr => h r (by omega), h j (by omega)⟩, fun h r hr => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hr with h1 | h1
    · exact h.1 r h1
    · exact h1 ▸ h.2⟩

section

/-- The `ok` register after `j` rows. -/
def h2q3k1fOkVal (μ : ℕ → ℤ) (rg L st : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => if h2q3k1fCntSum μ (rg+j*(L+2)) st 3 L ≤ (μ (rg+j*(L+2)+L)).toNat ∧
      h2q3k1fCntSum μ (rg+j*(L+2)) (st+L) 2 L ≤ (μ (rg+j*(L+2)+L+1)).toNat then
      h2q3k1fOkVal μ rg L st j else 0

theorem h2q3k1fOkVal_le (μ : ℕ → ℤ) (rg L st j : ℕ) : h2q3k1fOkVal μ rg L st j ≤ 1 := by
  induction j with
  | zero => simp [h2q3k1fOkVal]
  | succ j ih =>
    unfold h2q3k1fOkVal
    split_ifs
    · exact ih
    · omega

theorem h2q3k1fOkVal_eq (μ : ℕ → ℤ) (rg L st j : ℕ) :
    h2q3k1fOkVal μ rg L st j = 1 ↔ ∀ r < j, h2q3k1fRowOk μ rg L st r := by
  induction j with
  | zero => simp [h2q3k1fOkVal]
  | succ j ih =>
    rw [h2q3k1fAll_succ, ← ih]
    show (if _ then h2q3k1fOkVal μ rg L st j else 0) = 1 ↔ _
    split_ifs with h
    · simp [h2q3k1fRowOk, h]
    · simp [h2q3k1fRowOk, h]

variable (b : ℕ)

theorem h2q3k1fCrop_iter (rg nR L st : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) :
    ∀ j ≤ nR, (smIter h2q3k1fE (h2q3k1fCropBody b) 4 (smRun h2q3k1fE h2q3k1fCropPre (m3init [rg, nR, L, st] μ r0)) j).ρ 0 = rg ∧
      (smIter h2q3k1fE (h2q3k1fCropBody b) 4 (smRun h2q3k1fE h2q3k1fCropPre (m3init [rg, nR, L, st] μ r0)) j).ρ 1 = nR ∧
      (smIter h2q3k1fE (h2q3k1fCropBody b) 4 (smRun h2q3k1fE h2q3k1fCropPre (m3init [rg, nR, L, st] μ r0)) j).ρ 2 = L ∧
      (smIter h2q3k1fE (h2q3k1fCropBody b) 4 (smRun h2q3k1fE h2q3k1fCropPre (m3init [rg, nR, L, st] μ r0)) j).ρ 3 = st ∧
      (smIter h2q3k1fE (h2q3k1fCropBody b) 4 (smRun h2q3k1fE h2q3k1fCropPre (m3init [rg, nR, L, st] μ r0)) j).ρ 4 = j ∧
      (smIter h2q3k1fE (h2q3k1fCropBody b) 4 (smRun h2q3k1fE h2q3k1fCropPre (m3init [rg, nR, L, st] μ r0)) j).ρ 5 =
        h2q3k1fOkVal μ rg L st j ∧
      (smIter h2q3k1fE (h2q3k1fCropBody b) 4 (smRun h2q3k1fE h2q3k1fCropPre (m3init [rg, nR, L, st] μ r0)) j).ρ 11 = st+L ∧
      (smIter h2q3k1fE (h2q3k1fCropBody b) 4 (smRun h2q3k1fE h2q3k1fCropPre (m3init [rg, nR, L, st] μ r0)) j).ρ 12 = L+2 ∧
      (smIter h2q3k1fE (h2q3k1fCropBody b) 4 (smRun h2q3k1fE h2q3k1fCropPre (m3init [rg, nR, L, st] μ r0)) j).μ = μ ∧
      (smIter h2q3k1fE (h2q3k1fCropBody b) 4 (smRun h2q3k1fE h2q3k1fCropPre (m3init [rg, nR, L, st] μ r0)) j).r = r0 := by
  intro j
  induction j with
  | zero =>
    intro _
    simp [smIter, smRun, m3init, Sm.step, slEv, Function.update_apply, h2q3k1fCropPre, h2q3k1fOkVal]
  | succ j ih =>
    intro hj
    obtain ⟨h0, h1, h2, h3, h4, h5, h11, h12, hm, hr'⟩ := ih (by omega)
    simp only [smIter]
    generalize smIter h2q3k1fE (h2q3k1fCropBody b) 4 (smRun h2q3k1fE h2q3k1fCropPre (m3init [rg, nR, L, st] μ r0)) j = s at *
    by_cases hN : (μ (rg + j * (L + 2) + L)).toNat < h2q3k1fCntSum μ (rg + j * (L + 2)) st 3 L <;>
    by_cases hO : (μ (rg + j * (L + 2) + L + 1)).toNat < h2q3k1fCntSum μ (rg + j * (L + 2)) (st+L) 2 L <;>
    simp [smRun, h2q3k1fCropBody, Sm.step, slEv, Function.update_apply, h0, h1, h2, h3, h4, h5,
      h11, h12, hm, hr', Cn.b, h2q3k1fE, List.map, hN, hO, h2q3k1fOkVal]

theorem h2q3k1fCrop_bodycost (rg nR L st : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (j : ℕ) (hj : j ≤ nR) :
    smCost h2q3k1fE (h2q3k1fCropBody b)
      (smIter h2q3k1fE (h2q3k1fCropBody b) 4 (smRun h2q3k1fE h2q3k1fCropPre (m3init [rg, nR, L, st] μ r0)) j) =
      52*L+62 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h11, h12, hm, hr'⟩ := h2q3k1fCrop_iter b rg nR L st μ r0 j hj
  generalize smIter h2q3k1fE (h2q3k1fCropBody b) 4 (smRun h2q3k1fE h2q3k1fCropPre (m3init [rg, nR, L, st] μ r0)) j = s at *
  simp [smCost, Sm.cost, Expr.cost, h2q3k1fCropBody, Cn.cost, Sm.step, slEv, h2q3k1fE, Function.update_apply, h2]
  omega

theorem h2q3k1fCrop_cost (rg nR L st : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) :
    m3cost h2q3k1fE h2q3k1fCropPre (h2q3k1fCropBody b) [.set 0 (v 5)] 4 (v 1) nR
      (m3init [rg, nR, L, st] μ r0) ≤ nR*(52*L+70)+24 := by
  unfold m3cost
  have : ∑ j ∈ Finset.range nR, (Expr.cost (v 1) + smCost h2q3k1fE (h2q3k1fCropBody b)
      (smIter h2q3k1fE (h2q3k1fCropBody b) 4 (smRun h2q3k1fE h2q3k1fCropPre (m3init [rg, nR, L, st] μ r0)) j) + 7) =
      ∑ j ∈ Finset.range nR, (52*L+70) := Finset.sum_congr rfl fun j hj => by
    rw [h2q3k1fCrop_bodycost b rg nR L st μ r0 j (Finset.mem_range.1 hj).le]
    simp [Expr.cost]; omega
  rw [this]
  simp [smCost, Sm.cost, Expr.cost, h2q3k1fCropPre, Sm.step, slEv, Finset.sum_const]
  omega

theorem h2q3k1fCrop_ok {lim : Limits} {P : Program} {d B : ℕ} (hB : (B : ℤ) ≤ lim.word) (hq : P[b+1]? = some h2q3k1fCnt)
    (hd : d < lim.depth) (rg nR L st : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hsp : rg+nR*(L+2) ≤ lim.space) (hss : st+2*L ≤ lim.space) (hsB : lim.space ≤ B)
    (hLB : L+2 ≤ B) (h100 : 100 ≤ B)
    (hr : ∀ i < nR*(L+2), ((rg+i : ℕ) : ℤ) ∈ r0) (hs : ∀ i < 2*L, ((st+i : ℕ) : ℤ) ∈ r0)
    (hbit : ∀ r < nR, ∀ i < L, 0 ≤ μ (rg+r*(L+2)+i) ∧ (μ (rg+r*(L+2)+i)).toNat ≤ 1)
    (hcap : ∀ r < nR, 0 ≤ μ (rg+r*(L+2)+L) ∧ 0 ≤ μ (rg+r*(L+2)+L+1))
    (hdig : ∀ i < 2*L, 0 ≤ μ (st+i)) :
    ∀ j < nR, smOk h2q3k1fE lim P d B (h2q3k1fCropBody b)
      (smIter h2q3k1fE (h2q3k1fCropBody b) 4 (smRun h2q3k1fE h2q3k1fCropPre (m3init [rg, nR, L, st] μ r0)) j) := by
  intro j hj
  obtain ⟨h0, h1, h2, h3, h4, h5, h11, h12, hm, hr'⟩ := h2q3k1fCrop_iter b rg nR L st μ r0 j hj.le
  generalize smIter h2q3k1fE (h2q3k1fCropBody b) 4 (smRun h2q3k1fE h2q3k1fCropPre (m3init [rg, nR, L, st] μ r0)) j = s at *
  have hrj : j*(L+2) + (L+2) ≤ nR*(L+2) := by nlinarith
  simp only [smOk, h2q3k1fCropBody, Sm.ok, Sm.step, slRok, slEv, Function.update_apply, h0, h1, h2, h3, h4, h5,
    h11, h12, hm, hr', Cn.b, h2q3k1fE, List.map, Nat.reduceEqDiff, ↓reduceIte, Cn.ok,
    List.getD_cons_zero, List.getD_cons_succ]
  have e1 := hrj
  have hrow : ∀ i < L+2, ((rg+j*(L+2)+i : ℕ) : ℤ) ∈ r0 := fun i hi => by
    have := hr (j*(L+2)+i) (by omega)
    rwa [← Nat.add_assoc] at this
  have hbj : ∀ i < L, 0 ≤ μ (rg+j*(L+2)+i) ∧ (μ (rg+j*(L+2)+i)).toNat ≤ 1 := hbit j hj
  have hcj := hcap j hj
  and_intros
  all_goals try first | trivial | omega
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> simp [slRok, Function.update_apply, h2, h3, h11] <;> omega
  · intro r1 hr1
    refine (h2q3k1fCnt_imeets h2q3k1fE hB hq (rg+j*(L+2)) L st 3 μ r1 (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (fun i hi => hr1 (hrow i (by omega)))
      (fun i hi => hr1 (by have := hs i (by omega); exact this)) hbj (fun i hi => hdig i (by omega))).mono
      (by omega) ?_
    rintro ret μ' r' ⟨a, b, c⟩
    exact ⟨a, b, hr1 |>.trans c⟩
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> simp [slRok, Function.update_apply, h2, h3, h11] <;> omega
  · intro r1 hr1
    refine (h2q3k1fCnt_imeets h2q3k1fE hB hq (rg+j*(L+2)) L (st+L) 2 μ r1 (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (fun i hi => hr1 (hrow i (by omega)))
      (fun i hi => hr1 (by have := hs (L+i) (by omega); rwa [← Nat.add_assoc] at this)) hbj
      (fun i hi => by have := hdig (L+i) (by omega); rwa [← Nat.add_assoc] at this)).mono
      (by omega) ?_
    rintro ret μ' r' ⟨a, b, c⟩
    exact ⟨a, b, hr1 |>.trans c⟩
  · exact hrow L (by omega)
  · exact hrow (L+1) (by omega)

theorem h2q3k1fCrop_imeets {lim : Limits} {P : Program} {d B p : ℕ} (hB : (B : ℤ) ≤ lim.word)
    (hp : P[p]? = some (h2q3k1fCrop p)) (hq : P[p+1]? = some h2q3k1fCnt)
    (hd : d < lim.depth) (rg nR L st : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hsp : rg+nR*(L+2) ≤ lim.space) (hss : st+2*L ≤ lim.space) (hsB : lim.space ≤ B)
    (hLB : L+2 ≤ B) (h100 : 100 ≤ B)
    (hr : ∀ i < nR*(L+2), ((rg+i : ℕ) : ℤ) ∈ r0) (hs : ∀ i < 2*L, ((st+i : ℕ) : ℤ) ∈ r0)
    (hbit : ∀ r < nR, ∀ i < L, 0 ≤ μ (rg+r*(L+2)+i) ∧ (μ (rg+r*(L+2)+i)).toNat ≤ 1)
    (hcap : ∀ r < nR, 0 ≤ μ (rg+r*(L+2)+L) ∧ 0 ≤ μ (rg+r*(L+2)+L+1))
    (hdig : ∀ i < 2*L, 0 ≤ μ (st+i)) :
    IMeets lim P p d [(rg : ℤ),(nR : ℤ),(L : ℤ),(st : ℤ)] μ r0 (130*((nR+1)*(L+1)))
      fun ret μ' r' => ret = ((h2q3k1fOkVal μ rg L st nR : ℕ) : ℤ) ∧ μ' = μ ∧ r0 ⊆ r' := by
  have hit := h2q3k1fCrop_iter p rg nR L st μ r0
  have hok := h2q3k1fCrop_ok p hB hq hd rg nR L st μ r0 hsp hss hsB hLB h100 hr hs hbit hcap hdig
  refine (m3proc3_imeets (d := d) h2q3k1fE hB h2q3k1fCropPre [.set 0 (v 5)] (h2q3k1fCropBody p) 4 (v 1)
    nR [rg, nR, L, st] μ r0 hp ?_ ?_ ?_ hok ?_ ?_).mono ?_ ?_
  · simp [smOk, h2q3k1fCropPre, Sm.ok, slRok, Sm.step, slEv, m3init]
    omega
  · simp [h2q3k1fCropBody, Sm.dest]
  · intro j hj
    obtain ⟨-, h1, -⟩ := hit j hj
    simp only [slRok, slEv, h1]; exact ⟨trivial, trivial⟩
  · simp [smOk, Sm.ok, slRok]
  · have : nR ≤ B := by nlinarith
    exact le_trans (by exact_mod_cast this) hB
  · have := h2q3k1fCrop_cost p rg nR L st μ r0
    refine this.trans ?_
    nlinarith [Nat.zero_le (nR*L)]
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    obtain ⟨-, -, -, -, -, h5, -, -, hm, hr'⟩ := hit nR le_rfl
    simp only [m3fin] at h1 h2 h3
    generalize smIter h2q3k1fE (h2q3k1fCropBody p) 4 (smRun h2q3k1fE h2q3k1fCropPre (m3init [rg, nR, L, st] μ r0)) nR = s at *
    simp only [smRun, Sm.step, slEv, Function.update_apply, ite_true] at h1 h2 h3
    exact ⟨by rw [h1, h5], by rw [h2, hm], hr' ▸ h3⟩

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aFillNS` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill`: read-only procedures keep the live set exactly

`H2q3k1fNS P f s`: the statement `s` has no store, and every call reaches (within `f` nested calls)
only store-free bodies. An initialized run of such a statement ends with the same live set
(`IMeets.exact`). Used for the read-only helpers whose spec says `r' = live`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

inductive H2q3k1fNS (P : Program) : ℕ → Stmt → Prop
  | skip {f : ℕ} : H2q3k1fNS P f .skip
  | set {f x : ℕ} {e : Expr} : H2q3k1fNS P f (.set x e)
  | seq {f : ℕ} {s t : Stmt} : H2q3k1fNS P f s → H2q3k1fNS P f t → H2q3k1fNS P f (.seq s t)
  | ite {f : ℕ} {c : Cond} {s t : Stmt} : H2q3k1fNS P f s → H2q3k1fNS P f t → H2q3k1fNS P f (.ite c s t)
  | while {f : ℕ} {c : Cond} {s : Stmt} : H2q3k1fNS P f s → H2q3k1fNS P f (.while c s)
  | call {f p x : ℕ} {args : List Expr} :
      (∀ body, P[p]? = some body → H2q3k1fNS P f body) → H2q3k1fNS P (f+1) (.call p args x)

section

variable {P : Program}

theorem H2q3k1fNS.store_inv {f : ℕ} {a e : Expr} (h : H2q3k1fNS P f (.store a e)) : False := by
  cases h

theorem H2q3k1fNS.seq_inv {f : ℕ} {s t : Stmt} (h : H2q3k1fNS P f (.seq s t)) :
    H2q3k1fNS P f s ∧ H2q3k1fNS P f t := by
  cases h with | seq a b => exact ⟨a, b⟩

theorem H2q3k1fNS.ite_inv {f : ℕ} {c : Cond} {s t : Stmt} (h : H2q3k1fNS P f (.ite c s t)) :
    H2q3k1fNS P f s ∧ H2q3k1fNS P f t := by
  cases h with | ite a b => exact ⟨a, b⟩

theorem H2q3k1fNS.while_inv {f : ℕ} {c : Cond} {s : Stmt} (h : H2q3k1fNS P f (.while c s)) :
    H2q3k1fNS P f s := by
  cases h with | «while» a => exact a

theorem H2q3k1fNS.call_inv {f p x : ℕ} {args : List Expr} (h : H2q3k1fNS P f (.call p args x)) :
    ∃ f', f = f'+1 ∧ ∀ body, P[p]? = some body → H2q3k1fNS P f' body := by
  cases h with | call a => exact ⟨_, rfl, a⟩

theorem h2q3k1f_exec_live {lim : Limits} {d t : ℕ} {s : Stmt} {σ σ' : State} {r r' : Set ℤ}
    (h : OracleNativeInitializedExec lim P d s σ σ' t r r') :
    H2q3k1fNS P (lim.depth - d) s → r' = r := by
  induction h with
  | skip => intro _; rfl
  | set => intro _; rfl
  | store => intro h; exact h.store_inv.elim
  | seq _ _ ih1 ih2 =>
    intro h
    obtain ⟨a, b⟩ := h.seq_inv
    rw [ih2 b, ih1 a]
  | iteTrue _ _ _ _ ih => intro h; exact ih h.ite_inv.1
  | iteFalse _ _ _ _ ih => intro h; exact ih h.ite_inv.2
  | whileFalse => intro _; rfl
  | whileTrue _ _ _ _ _ ih1 ih2 =>
    intro h
    have a := h.while_inv
    rw [ih2 h, ih1 a]
  | call hs hr hp hd _ ih =>
    intro h
    obtain ⟨f', hf, hb⟩ := h.call_inv
    exact ih (by rw [show _ - (_+1) = f' by omega]; exact hb _ hp)

end

theorem H2q3k1fNS.mono {P : Program} {f : ℕ} {s : Stmt} (h : H2q3k1fNS P f s) :
    ∀ g, f ≤ g → H2q3k1fNS P g s := by
  induction h with
  | skip => intro g _; exact .skip
  | set => intro g _; exact .set
  | seq _ _ ih1 ih2 => intro g hg; exact .seq (ih1 g hg) (ih2 g hg)
  | ite _ _ ih1 ih2 => intro g hg; exact .ite (ih1 g hg) (ih2 g hg)
  | «while» _ ih => intro g hg; exact .while (ih g hg)
  | @call f p x args hb ih =>
    intro g hg
    obtain ⟨g', rfl⟩ : ∃ g', g = g'+1 := ⟨g-1, by omega⟩
    exact .call fun body hp => ih body hp g' (by omega)

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem IMeets.exact {p : ℕ} {vals : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {T : ℕ}
    {R : ℤ → (ℕ → ℤ) → Set ℤ → Prop} (h : IMeets lim P p d vals μ r T R)
    (hn : ∀ body, P[p]? = some body → H2q3k1fNS P (lim.depth - d) body) :
    IMeets lim P p d vals μ r T fun ret μ' r' => R ret μ' r' ∧ r' = r := by
  obtain ⟨body, hb, σ', c, r', he, hc, hq⟩ := h
  exact ⟨body, hb, σ', c, r', he, hc, hq, h2q3k1f_exec_live he (hn body hb)⟩

/-- Straight-line blocks without stores. -/
def Sm.ns (P : Program) (f : ℕ) : Sm → Prop
  | .set _ _ => True
  | .ld _ _ => True
  | .st _ _ => False
  | .stm1 _ _ => False
  | .cset _ _ _ => True
  | .call p _ _ => ∃ f', f = f'+1 ∧ ∀ body, P[p]? = some body → H2q3k1fNS P f' body

theorem smStmt_ns (f : ℕ) : ∀ l : List Sm, (∀ a ∈ l, a.ns P f) → H2q3k1fNS P f (smStmt l)
  | [], _ => .skip
  | a :: l, h => by
    refine .seq ?_ (smStmt_ns f l fun b hb => h b (by simp [hb]))
    have := h a (by simp)
    cases a with
    | set => exact .set
    | ld => exact .set
    | st => exact this.elim
    | stm1 => exact this.elim
    | cset => exact .ite .set .skip
    | call p args x =>
      obtain ⟨f', rfl, hb⟩ := this
      exact .call hb

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aFillCropDone` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill`: the crop helper `h2Q3K1a2_fCrop_done`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false

noncomputable section

theorem h2q3k1fCnt_ns (P : Program) (f : ℕ) : H2q3k1fNS P f h2q3k1fCnt := by
  unfold h2q3k1fCnt
  refine .seq (smStmt_ns f _ fun a ha => by simp at ha; subst ha; trivial) (.seq ?_ (smStmt_ns f _ fun a ha => by simp at ha; subst ha; trivial))
  refine .seq .set (.while (.seq (smStmt_ns f _ fun a ha => ?_) .set))
  simp [h2q3k1fCntBody] at ha
  rcases ha with rfl | rfl | rfl <;> trivial

theorem h2q3k1fCrop_ns (P : Program) (b f : ℕ) (hq : P[b+1]? = some h2q3k1fCnt) :
    H2q3k1fNS P (f+1) (h2q3k1fCrop b) := by
  unfold h2q3k1fCrop
  refine .seq (smStmt_ns _ _ fun a ha => ?_) (.seq ?_ (smStmt_ns _ _ fun a ha => by simp at ha; subst ha; trivial))
  · simp [h2q3k1fCropPre] at ha
    rcases ha with rfl | rfl | rfl <;> trivial
  · refine .seq .set (.while (.seq (smStmt_ns _ _ fun a ha => ?_) .set))
    simp [h2q3k1fCropBody] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | trivial | exact ⟨f, rfl, fun body hb => by
      rw [hq] at hb; cases hb; exact h2q3k1fCnt_ns P f⟩

/-- The rare count of a row. -/
theorem h2q3k1f_cnt_card {L : ℕ} (μ : ℕ → ℤ) (rp sp tg : ℕ) (dg : Fin L → ℕ) (S : Finset (Fin L))
    (hd : ∀ t : Fin L, (μ (sp+t.val)).toNat = dg t)
    (hb : ∀ t : Fin L, μ (rp+t.val) = if t ∈ S then 1 else 0) :
    h2q3k1fCntSum μ rp sp tg L = (Finset.univ.filter fun t : Fin L => dg t = tg ∧ t ∈ S).card := by
  unfold h2q3k1fCntSum
  rw [← Fin.sum_univ_eq_sum_range (fun i => if (μ (sp+i)).toNat = tg then (μ (rp+i)).toNat else 0) L,
    Finset.card_filter]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [hd t, hb t]
  by_cases h1 : dg t = tg <;> by_cases h2 : t ∈ S <;> simp [h1, h2]

theorem h2q3k1fCrop_spec (A : H2Q3K1a2Addr) (P : Program) (hp : P[A.a3]? = some (h2q3k1fCrop A.a3))
    (hq : P[A.a3+1]? = some h2q3k1fCnt) : H2Q3K1a2CropSpec 130 A P := by
  intro lim d L nR rg st sites capN capO u mem live hS hd hw hRows hWord hsp hss
  have hsw := hS.space_le
  have h100 := hS.const_le
  obtain ⟨hR1, hR2⟩ := hRows
  obtain ⟨hW1, hW2⟩ := hWord
  set B := lim.word.toNat with hBdef
  have hBw : (B : ℤ) = lim.word := Int.toNat_of_nonneg (by omega)
  have hsB : lim.space ≤ B := by omega
  have hLB : L+2 ≤ B := by omega
  have hB100 : 100 ≤ B := by omega
  have hdig : ∀ i < 2*L, 0 ≤ mem (st+i) := by
    intro i hi
    by_cases h : i < L
    · have := (hW1 ⟨i, h⟩).1; simp only at this; rw [this]; positivity
    · have := (hW1 ⟨i-L, by omega⟩).2; simp only at this
      rw [show st+i = st+L+(i-L) by omega, this]; positivity
  have hm := h2q3k1fCrop_imeets (lim := lim) (P := P) (d := d) (B := B) (p := A.a3) hBw.le hp hq
    (by omega) rg nR L st mem live hsp hss hsB hLB hB100
    (fun i hi => by
      have := hR2 i (by positivity) (by exact_mod_cast hi)
      simpa using this)
    (fun i hi => by
      have := hW2 i (by positivity) (by exact_mod_cast hi)
      simpa using this)
    (fun r hr i hi => by
      have := (hR1 r hr).1 ⟨i, hi⟩
      simp only at this; rw [this]; split_ifs <;> simp)
    (fun r hr => by
      have h1 := (hR1 r hr).2.1
      have h2 := (hR1 r hr).2.2
      rw [h1, h2]; exact ⟨by positivity, by positivity⟩)
    hdig
  have hx := IMeets.exact hm (fun body hb => by
    rw [hp] at hb; cases hb
    have : lim.depth - d = (lim.depth - d - 1)+1 := by omega
    rw [this]; exact h2q3k1fCrop_ns P A.a3 _ hq)
  refine (hx.mono (by nlinarith [Nat.zero_le (nR*L)]) ?_)
  rintro ret μ' r' ⟨⟨h1, h2, h3⟩, h4⟩
  refine ⟨?_, h2, h4⟩
  rw [h1]
  have hrow : ∀ r < nR, h2q3k1fRowOk mem rg L st r ↔
      ((alignedNormalRare u.1 ∩ sites r).card ≤ capN r ∧
        (alignedOppositeRare u.2 ∩ sites r).card ≤ capO r) := by
    intro r hr
    have hc := hR1 r hr
    unfold h2q3k1fRowOk
    have e1 : h2q3k1fCntSum mem (rg+r*(L+2)) st 3 L = (alignedNormalRare u.1 ∩ sites r).card := by
      rw [h2q3k1f_cnt_card mem _ st 3 (fun t => (u.1 t).val) (sites r)
        (fun t => by have := (hW1 t).1; rw [this]; simp)
        (fun t => by have := hc.1 t; simpa [Nat.add_assoc] using this)]
      congr 1; ext t
      simp [alignedNormalRare, Fin.ext_iff, and_comm]
    have e2 : h2q3k1fCntSum mem (rg+r*(L+2)) (st+L) 2 L = (alignedOppositeRare u.2 ∩ sites r).card := by
      rw [h2q3k1f_cnt_card mem _ (st+L) 2 (fun t => (u.2 t).val) (sites r)
        (fun t => by have := (hW1 t).2; rw [this]; simp)
        (fun t => by have := hc.1 t; simpa [Nat.add_assoc] using this)]
      congr 1; ext t
      simp [alignedOppositeRare, Fin.ext_iff, and_comm]
    rw [e1, e2, hc.2.1, hc.2.2]
    simp
  have hle := h2q3k1fOkVal_le mem rg L st nR
  have hq' := h2q3k1fOkVal_eq mem rg L st nR
  unfold h2q3k1a2CropOk
  by_cases hc : ∀ r < nR, (alignedNormalRare u.1 ∩ sites r).card ≤ capN r ∧
      (alignedOppositeRare u.2 ∩ sites r).card ≤ capO r
  · have : h2q3k1fOkVal mem rg L st nR = 1 := hq'.2 fun r hr => (hrow r hr).2 (hc r hr)
    simp [this]; exact hc
  · have : h2q3k1fOkVal mem rg L st nR ≠ 1 := fun h => hc fun r hr => (hrow r hr).1 (hq'.1 h r hr)
    have h0 : h2q3k1fOkVal mem rg L st nR = 0 := by omega
    simp [h0, hc]

/-- (F-3, proved) -/
theorem h2Q3K1a2_fCrop_done : type_of% @h2Q3K1a2_fCrop :=
  ⟨130, ⟨{ lib := fun A => h2q3k1fCropLib A.a3
           len := 2
           hlen := fun _ => rfl
           ent := ![0]
           spec := fun A P base hown hinst _ => by
             have h0 : A.a3 = base := by simpa using hown 0
             have e0 := hinst 0 (by simp [h2q3k1fCropLib])
             have e1 := hinst 1 (by simp [h2q3k1fCropLib])
             simp only [h2q3k1fCropLib, Nat.add_zero] at e0 e1
             subst h0
             exact h2q3k1fCrop_spec A P (by simpa using e0) (by simpa using e1) }⟩⟩

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomK5Tcm2` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 4000000 in
theorem h5_big {dv tc : ℕ} (hne : tc ≠ dv) (hdv : P[dv]? = some h2q3sDivBody) (hS : Std lim)
    (n F off M mS S : ℕ) (μ : ℕ → ℤ) (live : Set ℤ) (hd : d+4+F ≤ lim.depth) (hF : 2 ≤ F)
    (hn1 : 1 ≤ n) (hnS : n ≤ S) (hS1 : S < 2^mS) (hS2 : 2^mS ≤ 2*(S+1))
    (hsp : M+8*off+8*F ≤ lim.space)
    (hw : ((8*(h2q3gTc n F+1)*(S+1)*(F+1) : ℕ) : ℤ) ≤ lim.word) (hIH : H5IH lim P tc F) :
    IEnds lim P d (h5Big dv tc) ⟨frame [(n : ℤ),(F : ℤ),(off : ℤ),(M : ℤ),(mS : ℤ)], μ⟩ live
      (h2q3gkV (h5Y mS n F) F - 8)
      fun σ' r' => σ'.loc 0 = ((h2q3gTc n F : ℕ) : ℤ) ∧ σ'.mem = h5Fill M n F off μ ∧
        h5Live M n F off live ⊆ r' := by
  have h100 := hS.const_le
  have hsw := hS.space_le
  obtain ⟨Bw, hBwdef⟩ : ∃ Bw, Bw = lim.word.toNat := ⟨_, rfl⟩
  have hwd0 : (0 : ℤ) ≤ lim.word := by linarith
  have hwB : (Bw : ℤ) ≤ lim.word := by rw [hBwdef]; exact le_of_eq (Int.toNat_of_nonneg hwd0)
  have hwn : 8*(h2q3gTc n F+1)*(S+1)*(F+1) ≤ Bw := by
    have : ((8*(h2q3gTc n F+1)*(S+1)*(F+1) : ℕ) : ℤ) ≤ Bw := by
      rw [hBwdef, Int.toNat_of_nonneg hwd0]; exact hw
    exact_mod_cast this
  have hspn : M+8*off+8*F ≤ Bw := by
    have : ((M+8*off+8*F : ℕ) : ℤ) ≤ Bw := by
      rw [hBwdef, Int.toNat_of_nonneg hwd0]; exact le_trans (by exact_mod_cast hsp) hsw
    exact_mod_cast this
  obtain ⟨hTe, hT1p, hT2p, hT1le, hT2le⟩ := h5_tc_facts (n := n) (F := F) hF hn1
  obtain ⟨g1, g2, g3⟩ := h5_prod_ge (h2q3gTc n F) S F
  set s0 : SlSt := ⟨fun x => if x = 0 then n else if x = 1 then F else if x = 2 then off
    else if x = 3 then M else if x = 4 then mS else 0, μ, live⟩ with hs0
  have hfr : (⟨frame [(n : ℤ),(F : ℤ),(off : ℤ),(M : ℤ),(mS : ℤ)], μ⟩ : State) = s0.σ := by
    simp only [SlSt.σ, hs0, State.mk.injEq, and_true]
    funext x; rcases x with _ | _ | _ | _ | _ | x <;> simp [frame]
  rw [hfr]
  have hw1 : ((2*F+2 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : 2*F+2 ≤ Bw)) hwB
  have hl1 := h2q3gkLog_iends (P := P) (d := d) s0 (pw := 5) (lg := 6) (t := 1) (N := F)
    (by omega) (by omega) (by omega) (by simp [hs0]) (by omega) hw1
  set s1 := h2q3gkLogSt s0 5 6 F with hs1
  have a0 : s1.ρ 0 = n := by simp [hs1, h2q3gkLogSt, hs0, Function.update_apply]
  have a1 : s1.ρ 1 = F := by simp [hs1, h2q3gkLogSt, hs0, Function.update_apply]
  have a2 : s1.ρ 2 = off := by simp [hs1, h2q3gkLogSt, hs0, Function.update_apply]
  have a3 : s1.ρ 3 = M := by simp [hs1, h2q3gkLogSt, hs0, Function.update_apply]
  have a4 : s1.ρ 4 = mS := by simp [hs1, h2q3gkLogSt, hs0, Function.update_apply]
  have a6 : s1.ρ 6 = Nat.log 2 F := by simp [hs1, h2q3gkLogSt]
  have m1 : s1.μ = μ := by simp [hs1, h2q3gkLogSt, hs0]
  have r1 : s1.r = live := by simp [hs1, h2q3gkLogSt, hs0]
  have hL1 : 2^Nat.log 2 F ≤ F := Nat.pow_log_le_self 2 (by omega)
  have hL2 : F < 2^(Nat.log 2 F+1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hLF : Nat.log 2 F < F := Nat.log_lt_self 2 (by omega)
  have hh1 : 1 ≤ F/2 := by omega
  have hhF : F/2 < F := by omega
  have hmS : mS < 2^mS := Nat.lt_two_pow_self
  have hwle : n*(F/2)/F ≤ n := by
    apply Nat.div_le_of_le_mul
    calc n*(F/2) ≤ n*F := Nat.mul_le_mul_left _ (Nat.div_le_self _ _)
      _ = F*n := Nat.mul_comm _ _
  have hq : n*(F/2) < F*2^mS := by
    have e1 : (F/2)*2 ≤ F := Nat.div_mul_le_self F 2
    have e2 : n*((F/2)*2) ≤ n*F := Nat.mul_le_mul_left _ e1
    have e4 : n*F < 2^mS*F := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    have e5 : n*((F/2)*2) = (n*(F/2))*2 := by ring
    have e6 : 2^mS*F = F*2^mS := Nat.mul_comm _ _
    omega
  have hSF : S*F ≤ 8*(h2q3gTc n F+1)*(S+1)*(F+1) := by
    have : S*F ≤ (S+1)*(F+1) := Nat.mul_le_mul (by omega) (by omega)
    calc S*F ≤ (S+1)*(F+1) := this
      _ ≤ (8*(h2q3gTc n F+1))*((S+1)*(F+1)) :=
          Nat.le_mul_of_pos_left _ (by omega) |>.trans' (le_of_eq (by ring))
      _ = 8*(h2q3gTc n F+1)*(S+1)*(F+1) := by ring
  have hfs : 4*(F*2^mS) ≤ Bw := by
    have h1 : F*2^mS ≤ F*(2*(S+1)) := Nat.mul_le_mul_left F hS2
    have h2 : 8*((S+1)*(F+1)) ≤ 8*(h2q3gTc n F+1)*(S+1)*(F+1) := by
      have : 1 ≤ h2q3gTc n F+1 := by omega
      calc 8*((S+1)*(F+1)) ≤ (8*(h2q3gTc n F+1))*((S+1)*(F+1)) := Nat.mul_le_mul_right _ (by omega)
        _ = 8*(h2q3gTc n F+1)*(S+1)*(F+1) := by ring
    have e : 4*(F*(2*(S+1)))+8*(S+1) = 8*((S+1)*(F+1)) := by ring
    omega
  have hnF : n*(F/2) ≤ Bw := by
    have : n*(F/2) ≤ S*F := Nat.mul_le_mul hnS (Nat.div_le_self _ _)
    omega
  have hok2 := h5_blk2 (d := d) (dv := dv) (tc := tc) (Bw := Bw) hne s1 hS hdv (by omega) hwB
    (by omega) (by rw [a6, a1]) (by rw [a1]; omega) (by omega) (by omega) (by rw [a6]; omega)
    (by rw [a0, a1, a4]; exact hq) (by rw [a1, a4]; omega) (by rw [a4]; omega)
    (by rw [a0, a1]; exact hnF) (by omega)
  have hr10 : s1.r = s0.r := by rw [r1]
  have hlogm : ∀ x y : ℕ, x ≤ y → Nat.log 2 (x+1) ≤ Nat.log 2 (y+1) := fun x y h =>
    Nat.log_mono_right (by omega)
  have hY1 : h5Y mS (n*(F/2)/F) (F/2) ≤ h5Y mS n F := by
    unfold h5Y; have := hlogm _ _ hT1le; omega
  have hY2 : h5Y mS (n-n*(F/2)/F) (F-F/2) ≤ h5Y mS n F := by
    unfold h5Y; have := hlogm _ _ hT2le; omega
  have hVs := h2q3gkV_step (Y := h5Y mS n F) hF
  have hm1 := h2q3gkV_mono hY1 (F/2)
  have hm2 := h2q3gkV_mono hY2 (F-F/2)
  have hlg1 := hlogm _ _ hT1le
  have hYdef : h5Y mS n F = mS + Nat.log 2 (h2q3gTc n F+1) := rfl
  have hcost2 : smCost (h5E dv tc) (h5L2 dv) s1 ≤ 40*Nat.log 2 F + 40*mS + 92 := by
    simp [smCost, Sm.cost, Expr.cost, h5E, h5L2, Sm.step, slEv, Function.update_apply, hne, hne.symm,
      a0, a1, a4, a6]
    omega
  refine IEnds.seq _ hl1 ?_ (by omega)
  rintro σ' r' ⟨rfl, hr0⟩
  refine IEnds.seq _ (smIEnds (h5E dv tc) hwB (h5L2 dv) s1 r' (by rw [hr10, hr0]) hok2) ?_ (by omega)
  rintro σ' r' ⟨rfl, hr'⟩
  set s2 := smRun (h5E dv tc) (h5L2 dv) s1 with hs2
  have b0 : s2.ρ 0 = n := by simp [hs2, smRun, Sm.step, slEv, h5E, h5L2, Function.update_apply, a0, a1, a6]
  have b1 : s2.ρ 1 = F := by simp [hs2, smRun, Sm.step, slEv, h5E, h5L2, Function.update_apply, a1]
  have b2 : s2.ρ 2 = off := by simp [hs2, smRun, Sm.step, slEv, h5E, h5L2, Function.update_apply, a2]
  have b3 : s2.ρ 3 = M := by simp [hs2, smRun, Sm.step, slEv, h5E, h5L2, Function.update_apply, a3]
  have b4 : s2.ρ 4 = mS := by simp [hs2, smRun, Sm.step, slEv, h5E, h5L2, Function.update_apply, a4]
  have b7 : s2.ρ 7 = F/2 := by
    simp [hs2, smRun, Sm.step, slEv, h5E, h5L2, Function.update_apply, a1, hne, hne.symm]
  have b8 : s2.ρ 8 = n*(F/2)/F := by
    simp [hs2, smRun, Sm.step, slEv, h5E, h5L2, Function.update_apply, a0, a1, hne, hne.symm]
  have b6' : True := trivial
  have m2 : s2.μ = μ := by simp [hs2, smRun, Sm.step, h5E, h5L2, hne.symm, m1]
  have hr2 : s2.r = live := by simp [hs2, smRun, Sm.step, h5E, h5L2, hne.symm, r1]
  have hlive2 : live ⊆ r' := hr2 ▸ hr'
  set s2' : SlSt := ⟨s2.ρ, s2.μ, r'⟩ with hs2'
  have hok3 := h5_blk3 (d := d) (dv := dv) (tc := tc) (Bw := Bw) (S := S) hne s2' hS
    (by simp only [hs2']; rw [b1]; exact hd) hwB (by simp only [hs2']; rw [b1]; exact hF)
    (by simp only [hs2']; rw [b0]; exact hn1) (by simp only [hs2']; rw [b0]; exact hnS)
    (by simp only [hs2']; rw [b4]; exact hS1) (by simp only [hs2']; rw [b4]; exact hS2)
    (by simp only [hs2']; rw [b7, b1]) (by simp only [hs2']; rw [b8, b0, b1])
    (by simp only [hs2']; rw [b3, b2, b1]; exact hsp)
    (by simp only [hs2']; rw [b0, b1]; exact hw)
    (by simp only [hs2']; rw [b3, b2, b1]; exact hspn)
    (by simp only [hs2']; rw [b0, b1]; exact hwn)
    (by simp only [hs2']; rw [b1]; exact hIH)
  have hcost3 : smCost (h5E dv tc) (h5L3 tc) s2' ≤ 30 + h2q3gkV (h5Y mS (n*(F/2)/F) (F/2)) (F/2) +
      h2q3gkV (h5Y mS (n-n*(F/2)/F) (F-F/2)) (F-F/2) := by
    simp [smCost, Sm.cost, Expr.cost, h5E, h5L3, Sm.step, slEv, Function.update_apply, hne, hne.symm,
      hs2', b0, b1, b2, b3, b4, b7, b8]
    omega
  refine IEnds.seq _ (smIEnds (h5E dv tc) hwB (h5L3 tc) s2' r' subset_rfl hok3) ?_ (by omega)
  rintro σ' r'' ⟨rfl, hr''⟩
  set s3 := smRun (h5E dv tc) (h5L3 tc) s2' with hs3
  have hw' : n*(F/2)/F = n*(F/2)/F := rfl
  have c0 : s3.ρ 0 = n := by
    simp [hs3, hs2', smRun, Sm.step, slEv, h5E, h5L3, Function.update_apply, b0, b1, b2, b3, b4, b7, b8, hne, hne.symm]
  have c1 : s3.ρ 1 = F := by
    simp [hs3, hs2', smRun, Sm.step, slEv, h5E, h5L3, Function.update_apply, b0, b1, b2, b3, b4, b7, b8, hne, hne.symm]
  have c2 : s3.ρ 2 = off := by
    simp [hs3, hs2', smRun, Sm.step, slEv, h5E, h5L3, Function.update_apply, b0, b1, b2, b3, b4, b7, b8, hne, hne.symm]
  have c3 : s3.ρ 3 = M := by
    simp [hs3, hs2', smRun, Sm.step, slEv, h5E, h5L3, Function.update_apply, b0, b1, b2, b3, b4, b7, b8, hne, hne.symm]
  have c7 : s3.ρ 7 = F/2 := by
    simp [hs3, hs2', smRun, Sm.step, slEv, h5E, h5L3, Function.update_apply, b0, b1, b2, b3, b4, b7, b8, hne, hne.symm]
  have c9 : s3.ρ 9 = h2q3gTc (n*(F/2)/F) (F/2) := by
    simp [hs3, hs2', smRun, Sm.step, slEv, h5E, h5L3, Function.update_apply, b0, b1, b2, b3, b4, b7, b8, hne, hne.symm]
  have c10 : s3.ρ 10 = h2q3gTc (n-n*(F/2)/F) (F-F/2) := by
    simp [hs3, hs2', smRun, Sm.step, slEv, h5E, h5L3, Function.update_apply, b0, b1, b2, b3, b4, b7, b8, hne, hne.symm]
  have c16 : s3.ρ 16 = h2q3gTc (n*(F/2)/F) (F/2) + 1 := by
    simp [hs3, hs2', smRun, Sm.step, slEv, h5E, h5L3, Function.update_apply, b0, b1, b2, b3, b4, b7, b8, hne, hne.symm]
  have cμ : s3.μ = h5Fill M (n-n*(F/2)/F) (F-F/2) (off+F/2) (h5Fill M (n*(F/2)/F) (F/2) off μ) := by
    simp [hs3, hs2', smRun, Sm.step, slEv, h5E, h5L3, Function.update_apply, b0, b1, b2, b3, b4, b7, b8, hne, hne.symm, m2]
  have cr : s3.r = h5Live M (n-n*(F/2)/F) (F-F/2) (off+F/2) (h5Live M (n*(F/2)/F) (F/2) off r') := by
    simp [hs3, hs2', smRun, Sm.step, slEv, h5E, h5L3, Function.update_apply, b0, b1, b2, b3, b4, b7, b8, hne, hne.symm]
  set s3' : SlSt := ⟨s3.ρ, s3.μ, r''⟩ with hs3'
  set T1 := h2q3gTc (n*(F/2)/F) (F/2) with hT1
  set T2 := h2q3gTc (n-n*(F/2)/F) (F-F/2) with hT2
  have hTB : h2q3gTc n F < Bw := by omega
  have hw2 : ((2*(T1+1)+2 : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (by omega : 2*(T1+1)+2 ≤ Bw)) hwB
  have hl2 := h2q3gkLog_iends (P := P) (d := d) s3' (pw := 11) (lg := 12) (t := 16) (N := T1+1)
    (by omega) (by omega) (by omega) (by simp only [hs3']; rw [c16]) (by omega) hw2
  refine IEnds.seq _ hl2 ?_ (by omega)
  rintro σ' r3 ⟨rfl, hr3⟩
  set s4 := h2q3gkLogSt s3' 11 12 (T1+1) with hs4
  have d0 : s4.ρ 0 = n := by simp [hs4, h2q3gkLogSt, hs3', c0, Function.update_apply]
  have d1 : s4.ρ 1 = F := by simp [hs4, h2q3gkLogSt, hs3', c1, Function.update_apply]
  have d2 : s4.ρ 2 = off := by simp [hs4, h2q3gkLogSt, hs3', c2, Function.update_apply]
  have d3 : s4.ρ 3 = M := by simp [hs4, h2q3gkLogSt, hs3', c3, Function.update_apply]
  have d7 : s4.ρ 7 = F/2 := by simp [hs4, h2q3gkLogSt, hs3', c7, Function.update_apply]
  have d9 : s4.ρ 9 = T1 := by simp [hs4, h2q3gkLogSt, hs3', c9, Function.update_apply]
  have d10 : s4.ρ 10 = T2 := by simp [hs4, h2q3gkLogSt, hs3', c10, Function.update_apply]
  have d12 : s4.ρ 12 = Nat.log 2 (T1+1) := by simp [hs4, h2q3gkLogSt]
  have dμ : s4.μ = s3.μ := by simp [hs4, h2q3gkLogSt, hs3']
  have dr : s4.r = r'' := by simp [hs4, h2q3gkLogSt, hs3']
  have hlogT : Nat.log 2 (T1+1) ≤ T1 := by
    have := Nat.log_lt_self 2 (show T1+1 ≠ 0 by omega); omega
  have hok5 := h5_blk5 (P := P) (d := d) (dv := dv) (tc := tc) (Bw := Bw) (S := S) s4 (by rw [d1]; exact hF)
    (by rw [d0]; exact hn1) hwB (by rw [d3, d2, d1]; exact hsp) (by rw [d3, d2, d1]; exact hspn)
    (by omega) (by rw [d7, d1]) (by rw [d0, d9, d10, ← hTe]; exact hTB) (by rw [d9]; exact hT1p)
    (by rw [d10]; exact hT2p) (by rw [d12, d9]; exact hlogT)
    (by rw [d0, d9, d10]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hT1p hT2p))
  have hcost5 : smCost (h5E dv tc) h5L5 s4 ≤ 40 := by
    simp [smCost, Sm.cost, Expr.cost, h5L5, Sm.step, slEv, Function.update_apply]
  refine ((smIEnds (h5E dv tc) hwB h5L5 s4 r3 (by rw [dr, hr3]) hok5)).mono (by omega) ?_
  rintro σ' r5 ⟨rfl, hr5⟩
  set s5 := smRun (h5E dv tc) h5L5 s4 with hs5
  have hb : 4*(2*off+F-1)+M = M+4*(2*off+F-1) := by omega
  have hnt : ¬ (n < 1 ∨ F < 2) := by omega
  have e0 : s5.ρ 0 = n*(T1*T2) := by
    simp [hs5, smRun, Sm.step, slEv, h5L5, Function.update_apply, d0, d9, d10]
  have e14 : s5.ρ 14 = M+4*(2*off+F-1) := by
    simp [hs5, smRun, Sm.step, slEv, h5L5, Function.update_apply, d1, d2, d3]; omega
  refine ⟨?_, ?_, ?_⟩
  · show ((s5.ρ 0 : ℕ) : ℤ) = _
    rw [e0, hTe]
  · show s5.μ = _
    rw [h5Fill_nt hnt]
    simp [hs5, smRun, Sm.step, slEv, h5L5, Function.update_apply, d0, d9, d10, d1, d2, d3, d7, d12, dμ, cμ, hb]
    rfl
  · have hr5' : s5.r = insert (((M+4*(2*off+F-1)+3 : ℕ)) : ℤ) (insert (((M+4*(2*off+F-1)+2 : ℕ)) : ℤ) (insert (((M+4*(2*off+F-1)+1 : ℕ)) : ℤ) (insert (((M+4*(2*off+F-1) : ℕ)) : ℤ) r''))) := by
      simp [hs5, smRun, Sm.step, slEv, h5L5, Function.update_apply, d0, d9, d10, d1, d2, d3, d7, d12, dr, hb]
    intro z hz
    apply hr5
    rw [hr5']
    rw [h5Live_nt hnt] at hz
    rcases hz with hz | ⟨k, hk, rfl⟩
    · have h1 : z ∈ s3.r := by
        rw [cr]
        exact h5Live_mono _ _ _ _ _ _ (h5Live_mono _ _ _ _ _ _ hlive2) hz
      exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _ (hr'' h1))))
    · interval_cases k <;> simp

theorem h5_meets {dv tc : ℕ} (hne : tc ≠ dv) (hdv : P[dv]? = some h2q3sDivBody)
    (htc : P[tc]? = some (h5Body dv tc)) (hS : Std lim) :
    ∀ (F : ℕ), 1 ≤ F → ∀ (n off M mS S d : ℕ) (μ : ℕ → ℤ) (live : Set ℤ), d+4+F ≤ lim.depth →
      n ≤ S → S < 2^mS → 2^mS ≤ 2*(S+1) → M+8*off+8*F ≤ lim.space →
      ((8*(h2q3gTc n F+1)*(S+1)*(F+1) : ℕ) : ℤ) ≤ lim.word →
      IMeets lim P tc d [(n : ℤ),(F : ℤ),(off : ℤ),(M : ℤ),(mS : ℤ)] μ live
        (h2q3gkV (h5Y mS n F) F)
        fun ret μ' r' => ret = ((h2q3gTc n F : ℕ) : ℤ) ∧ μ' = h5Fill M n F off μ ∧
          h5Live M n F off live ⊆ r' := by
  have h100 := hS.const_le
  intro F
  induction F using Nat.strong_induction_on with
  | _ F ih =>
    intro hF n off M mS S d μ live hd hnS hS1 hS2 hsp hw
    have hV : 40*(F+1) ≤ h2q3gkV (h5Y mS n F) F := by unfold h2q3gkV; omega
    refine IMeets.of_body htc ?_
    unfold h5Body
    refine IEnds.ite (by simp [Cond.Safe, Expr.Safe, frame]; linarith) ⟨reads_reg rfl, reads_reg rfl⟩
      ?_ ?_ (by simp [Cond.cost, Expr.cost]; omega)
    · intro hlt
      have hn : n < 1 := by
        simp [Cond.Holds, Expr.val, frame] at hlt; omega
      refine IEnds.set (by simp [Expr.Safe]; linarith) (reads_reg rfl) (by simp [Expr.cost]; omega) ?_
      refine ⟨?_, ?_, ?_⟩
      · simp [h5Tc_zero F hF, show n = 0 by omega]
      · simp [h5Fill_triv (Or.inl hn)]
      · rw [h5Live_triv (Or.inl hn)]
    · intro hge
      have hn : 1 ≤ n := by
        by_contra h; apply hge
        simp [Cond.Holds, Expr.val, frame]; omega
      refine IEnds.ite (by simp [Cond.Safe, Expr.Safe, frame]; linarith) ⟨reads_reg rfl, reads_reg rfl⟩
        ?_ ?_ (by simp [Cond.cost, Expr.cost]; omega)
      · intro hlt
        have hF1 : F = 1 := by
          simp [Cond.Holds, Expr.val, frame] at hlt; omega
        subst hF1
        refine IEnds.set (by simp [Expr.Safe]; linarith) (reads_reg rfl) (by simp [Expr.cost]; omega) ?_
        refine ⟨?_, ?_, ?_⟩
        · simp [h2q3gTc_one]
        · simp [h5Fill_triv (Or.inr (show 1 < 2 by norm_num))]
        · rw [h5Live_triv (Or.inr (show 1 < 2 by norm_num))]
      · intro hge2
        have hF2 : 2 ≤ F := by
          by_contra h; apply hge2
          simp [Cond.Holds, Expr.val, frame]; omega
        refine (h5_big hne hdv hS n F off M mS S μ live hd hF2 hn hnS hS1 hS2 hsp hw
          (fun F' hF' n' off' M' mS' S' d' μ' r' h1 hd' hn' hS1' hS2' hsp' hw' =>
            ih F' hF' h1 n' off' M' mS' S' d' μ' r' hd' hn' hS1' hS2' hsp' hw')).mono ?_ (fun _ _ h => h)
        simp [Cond.cost, Expr.cost]; omega

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomK5Walk1` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

/-- The numeric invariant of the walk of one site. -/
def H5Inv (S F0 T0 : ℕ) (a : H5W) : Prop :=
  a.pos < a.n ∧ a.n ≤ S ∧ 1 ≤ a.F ∧ a.off + a.F ≤ F0 ∧ a.τ < h2q3gTc a.n a.F ∧
    h2q3gTc a.n a.F ≤ T0

theorem h5_inv_step {S F0 T0 : ℕ} {a : H5W} (hF2 : 2 ≤ a.F) (h : H5Inv S F0 T0 a) :
    H5Inv S F0 T0 (h2q3gk5Step a) ∧ (h2q3gk5Step a).F < a.F := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hn1 : 1 ≤ a.n := by omega
  have hc := h5_tc_facts (n := a.n) (F := a.F) hF2 hn1
  obtain ⟨w, hw⟩ : ∃ w, w = a.n*(a.F/2)/a.F := ⟨_, rfl⟩
  obtain ⟨T1, hT1⟩ : ∃ T1, T1 = h2q3gTc w (a.F/2) := ⟨_, rfl⟩
  obtain ⟨T2, hT2⟩ : ∃ T2, T2 = h2q3gTc (a.n-w) (a.F-a.F/2) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = a.τ/(T1*T2) := ⟨_, rfl⟩
  obtain ⟨i1, hi1⟩ : ∃ i1, i1 = a.τ%(T1*T2)/T2 := ⟨_, rfl⟩
  obtain ⟨i2, hi2⟩ : ∃ i2, i2 = a.τ%T2 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = if s ≤ a.pos then a.pos - s else a.pos + a.n - s := ⟨_, rfl⟩
  rw [← hw] at hc
  rw [← hT1, ← hT2] at hc
  obtain ⟨hTe, hT1p, hT2p, hT1le, hT2le⟩ := hc
  have hwn : w ≤ a.n := by
    rw [hw]; exact Nat.div_le_of_le_mul (by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (Nat.div_le_self _ _))
  have hP : 0 < T1*T2 := Nat.mul_pos hT1p hT2p
  have hsn : s < a.n := by
    rw [hs]; rw [hTe] at h5
    exact (Nat.div_lt_iff_lt_mul hP).mpr (by linarith [Nat.mul_comm a.n (T1*T2)])
  have hqn : q < a.n := by rw [hq]; split_ifs <;> omega
  have hi1T : i1 < T1 := by
    rw [hi1, Nat.div_lt_iff_lt_mul hT2p]; exact Nat.mod_lt _ hP
  have hi2T : i2 < T2 := by rw [hi2]; exact Nat.mod_lt _ hT2p
  have hstep := h2q3gk5_step_eq (a := a) hF2 hw hT1 hT2 hs hi1 hi2 hq
  rw [hstep]
  by_cases hqw : q < w
  · rw [if_pos hqw]
    refine ⟨⟨hqw, hwn.trans h2, by dsimp only; omega, by dsimp only; omega, ?_, ?_⟩, by dsimp only; omega⟩
    · dsimp only; rw [← hT1]; exact hi1T
    · dsimp only; rw [← hT1]; omega
  · rw [if_neg hqw]
    refine ⟨⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, ?_, ?_⟩, by dsimp only; omega⟩
    · dsimp only; rw [← hT2]; exact hi2T
    · dsimp only; rw [← hT2]; omega

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomKCost2` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, geometry cost: `h2Q3G_cost`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

/-- The work, on instances with `V = mid+1`, against `R·V^k`. -/
theorem h2q3gkco_work_V (C : MixCert) (F₀ : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p)
    (hg : (x.s*x.p)^4 ≤ x.n) (hs : 1 ≤ x.s) (hp1 : 1 < x.p) :
    h2q3gWork C F₀ x hp ≤ 100002*((F₀+C.g.sizes.length+2)*(22*(mid x hp+1))^(F₀+1))^5*
      (h2QReqs x hp+1) := by
  obtain ⟨hsp0, hmid1, hmidn, hS22, hS2⟩ := h2q3gk4_nb x hp hg hs hp1
  obtain ⟨hmid1', hmidl⟩ := h2q3gk4_mid_le_log x hp hg hs hp1
  obtain ⟨hsb1, hsb2⟩ := h2q3gk4_sites_bounds x hp
  set V := mid x hp+1 with hV
  have hX : 1 ≤ 22*V := by omega
  obtain ⟨pF, pT, pL⟩ := h2q3gkco_plan C F₀ x.n (h2QSites x hp) (22*V) (by omega) hX
  set c := F₀+C.g.sizes.length+2 with hc
  set X := 22*V with hXd
  have hXp : 1 ≤ X^(F₀+1) := Nat.one_le_pow _ _ hX
  have hMa : X ≤ X^(F₀+1) := by
    calc X = X^1 := (pow_one X).symm
      _ ≤ X^(F₀+1) := Nat.pow_le_pow_right hX (by omega)
  have hMb : X^F₀ ≤ X^(F₀+1) := Nat.pow_le_pow_right hX (by omega)
  have hM1 : 1 ≤ c*X^(F₀+1) := Nat.mul_pos (by omega) (by omega)
  have hcM : c ≤ c*X^(F₀+1) := Nat.le_mul_of_pos_right _ (by omega)
  have hXM : X^(F₀+1) ≤ c*X^(F₀+1) := Nat.le_mul_of_pos_left _ (by omega)
  have hlog : Nat.log 2 x.n ≤ h2QReqs x hp := by
    have h1 := Nat.log_le_self 2 x.n
    have h2 : x.n ≤ x.len := by
      have := h2q3km_len_eq x
      have hbc : 0 < walshNativeBlockCount x.n x.s := by
        unfold walshNativeBlockCount; exact Nat.div_pos (by omega) (by omega)
      rw [this]
      calc x.n ≤ x.n*x.n := Nat.le_mul_self _
        _ ≤ walshNativeBlockCount x.n x.s*x.n*x.n := by
          rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ hbc
    have h3 : x.len ≤ h2QReqs x hp := Nat.le_mul_of_pos_right _ (by unfold runs; omega)
    omega
  unfold h2q3gWork
  dsimp only
  exact h2q3gkco_work F₀ (h2QSites x hp) (h2QReqs x hp) x.n (2*mid x hp) _ _ _ (c*X^(F₀+1)) hM1
    (by omega) (by omega) (by omega) (pT.trans hMb |>.trans hXM) (by omega) (by omega) hlog |>.trans
    (le_of_eq rfl)

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM10Main` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run` (M10) and `driver` (M11): status note

STATUS: neither stub is proved yet (no code written).

Done:
* `h2Q3MFillCells` now takes `sup (Ws + F*h2Q3SCtxW L)` (the driver needs room for the `F` unit
  contexts below the run workspace). `h2q3mm_Ws_le` is restated with `+ F*h2Q3SCtxW fam.L`
  and `h2q3mm_caps5` adapted. Rebuilt OK: MargFmt, MargParts, MargMathWs, MargMathCaps5,
  MargMathVolK, Marg and all MargM* modules except MargM4*/MargM8* (in progress, not built).
  `h2Q3M_caps_done` uses only propext, Classical.choice, Quot.sound.

Findings for M10 (`run`), from reading the specs:
* `din f = |h2Q3MProf|` is not in the unit context and `bidx` does not return it, so `run`
  must compute `h2q3m3N n (h - Σρ)` itself (reuse the M3 `Ntab` block and its `IMeets` lemma).
* `dout f` is the return value of `keyTab`; `cat f` is a context word; `kt` rows have width
  `5^n`, descriptor `tp+3f = [um f, cat f, dout f]`, `ktp+2f = [kt f, 5^n]`.
* bank `bank, tags, cols, count` are read from the dictionary record (`H2ADictAt`: `[fr,ctx,bank,tags,cols,count]`);
  agg stride is `cols`, `cb = bank + tag*(cols*count) + col`.
* kron must be re-fed with `dp := din` for every (tag, col); kpass overwrites `dp`.
* Plan: header/early-return block, group-record loop, layout, calls (bases, bidx, per-unit
  keyTab/umap, then per tag, column: agg, kron, per record copy), via `IEnds.callToThen`.
  Use the relational callee specs (not the deterministic `SmEnv` of M3Sm).
* M11 (`driver`): samples P7c (`SamplesP7c*`) is the template, ~2500 lines.
-/

end

-- ported by pkg/scripts/port.py

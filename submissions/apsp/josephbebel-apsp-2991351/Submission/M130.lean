import Submission.M128
import Submission.M129
import Submission.M133
import Submission.M32
import Submission.M37
import Submission.M4
import Submission.M85
import Submission.M89
import Submission.M90
import Submission.M94
import Submission.M96
import Submission.M99

set_option autoImplicit true
set_option maxHeartbeats 800000

/-! ### merged from `FrontierH2_C2L_Scatter` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# C2L / scatter: load coverage of `selectorMailboxScatter`

Mailbox reload (one load of cell 64), descriptor pops (loads of `[desc, desc+6)`), and the add
loop (loads at `ids+j`, `base+request j`, `values+j`, plus the two exit tests).
-/

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

theorem scatterMailbox_loads {w : ℕ} {P : List EndStatement.Instr} (pc : ℕ)
    (m : ℤ → BitVec w) (hw : 0 < w) (hfit : (64 : ℤ) < 2^(w-1))
    (hcode : CodeAt P pc selectorScatterMailbox) :
    OracleWordLoadsIn P {z | 0 ≤ z ∧ z < 128} 9 ⟨pc,m⟩ := by
  have hpos : (0 : ℤ) ≤ 2^(w-1) := by positivity
  have hdouble (x : ℤ) : BitVec.ofInt w x + BitVec.ofInt w x = BitVec.ofInt w (x+x) :=
    (BitVec.ofInt_add _ _).symm
  have h7 : effects (selectorScatterMailbox.take 7) m 20 = BitVec.ofInt w 64 := by
    simp only [selectorScatterMailbox, List.cons_append, List.nil_append, List.replicate,
      List.take, effects_cons, effects_nil, effect, Function.update_self, hdouble]
    rfl
  have := (runLoads_straight (S := {z : ℤ | 0 ≤ z ∧ z < 128}) selectorScatterMailbox pc m hcode
    (by simp [selectorScatterMailbox, Straight]) (fun k hk i j hij => ?_)).2
  · simpa using this
  · have hk' : k < 9 := by simpa using hk
    interval_cases k <;> simp [selectorScatterMailbox] at hij
    obtain ⟨rfl,rfl⟩ := hij
    rw [h7, BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]
    simp

theorem popWords_loads {w : ℕ} {P : List EndStatement.Instr} {S : Set ℤ} (regs : List ℤ)
    (pc : ℕ) (m : ℤ → BitVec w) (p : ℤ) (hcode : CodeAt P pc (selectorStackPopWords regs))
    (hw : 0 < w) (hp : 21+regs.length ≤ p) (hend : p < (2 : ℤ)^(w-1))
    (hptr : m 20 = BitVec.ofInt w p) (hone : m 1 = 1)
    (hregs : ∀ r ∈ regs, r ≠ 20 ∧ r ≠ 1)
    (hS : ∀ z : ℤ, p-regs.length ≤ z → z < p → z ∈ S) :
    OracleWordLoadsIn P S (2*regs.length) ⟨pc,m⟩ := by
  induction regs generalizing pc m p with
  | nil => exact OracleWordLoadsIn.zero _
  | cons r rs ih =>
    obtain ⟨⟨hr20,hr1⟩,hrs⟩ := List.forall_mem_cons.1 hregs
    have hcode' : CodeAt P pc ([.sub 20 20 1, .load r 20] ++ selectorStackPopWords rs) := by
      simpa [selectorStackPopWords, selectorStackPop, List.flatMap_cons] using hcode
    have hpos : (0 : ℤ) < 2^(w-1) := by positivity
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hp hS
    have hsub : BitVec.ofInt w p - 1 = BitVec.ofInt w (p-1) := by
      rw [BitVec.sub_eq_add_neg, ← show BitVec.ofInt w 1 = 1 from rfl, ← BitVec.ofInt_neg,
        ← BitVec.ofInt_add]
      congr 1
    have hget : (BitVec.ofInt w p - 1).toInt = p-1 := by
      rw [hsub, BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]
    have hPair := (runLoads_straight (P := P) (S := S) [.sub 20 20 1, .load r 20] pc m hcode'.left
      (by simp [Straight]) (fun k hk i j hij => ?_)).2
    · set m' := effects [EndStatement.Instr.sub 20 20 1, .load r 20] m with hm'
      have hSteps : Steps P 2 ⟨pc,m⟩ ⟨pc+2,m'⟩ :=
        steps_straight [.sub 20 20 1, .load r 20] pc m hcode'.left (by simp [Straight])
      have h20 : m' 20 = BitVec.ofInt w (p-1) := by
        simp [hm',effects,effect,Ne.symm hr20,hptr,hone]
        exact hsub
      have h1' : m' 1 = 1 := by
        simp [hm',effects,effect,Function.update_apply,Ne.symm hr1,hone]
      have hRest := ih (pc+2) m' (p-1) (by simpa using hcode'.right) (by omega) (by omega) h20 h1'
        hrs (fun z h1 h2 => hS z (by omega) (by omega))
      have hAll := (hPair).trans hSteps hRest
      simpa [selectorStackPopWords, selectorStackPop, List.flatMap_cons, Nat.mul_succ,
        Nat.add_comm] using hAll
    · have hk' : k < 2 := by simpa using hk
      interval_cases k <;> simp at hij
      obtain ⟨rfl,rfl⟩ := hij
      simp only [List.take, effects_cons, effects_nil, effect, Function.update_self, hptr, hone]
      rw [hget]
      exact hS _ (by omega) (by omega)

/-- The add loop. -/
theorem scatterLoop_loads {w : ℕ} {P : List EndStatement.Instr} {S : Set ℤ} (pc : ℕ)
    (hcode : CodeAt P pc (selectorScatterAddLoop pc)) (count : ℕ) (m : ℤ → BitVec w)
    (ids values base : ℤ) (request : ℕ → ℤ)
    (hw : 0 < w) (hcountFit : (count : ℤ) ≤ 2^(w-1))
    (hids : 46 ≤ ids) (hvalues : 46 ≤ values)
    (hiEnd : ids+count < 2^(w-1)) (hvEnd : values+count < 2^(w-1))
    (hrow : ∀ j < count, m (ids+j) = BitVec.ofInt w (request j))
    (haddr : ∀ j < count, 46 ≤ base+request j ∧ base+request j < 2^(w-1))
    (hapart : ∀ j < count, (base+request j < ids ∨ ids+count ≤ base+request j) ∧
      (base+request j < values ∨ values+count ≤ base+request j))
    (h10 : m 10 = BitVec.ofInt w ids) (h11 : m 11 = BitVec.ofInt w values)
    (h12 : m 12 = BitVec.ofInt w base) (h14 : m 14 = BitVec.ofInt w (-(count : ℤ)))
    (h15 : (m 15).toInt < 0) (h19 : m 19 = BitVec.ofInt w 1)
    (hS : ∀ j < count, ids+j ∈ S ∧ values+j ∈ S ∧ base+request j ∈ S) :
    OracleWordLoadsIn P S (11*count+2) ⟨pc,m⟩ := by
  have hc : CodeAt P pc ([.bltz 14 (pc+2)] ++ ([.bltz 15 (pc+12)] ++ (selectorScatterAddWord ++
      ([.add 10 10 19, .add 11 11 19, .add 14 14 19] ++ [.bltz 15 pc])))) := by
    simpa [selectorScatterAddLoop] using hcode
  have h0 : P.getD pc .reject = .bltz 14 (pc+2) := (hc.left).head
  have h1 : P.getD (pc+1) .reject = .bltz 15 (pc+12) := by
    simpa using hc.right.head
  have hW : CodeAt P (pc+2) selectorScatterAddWord := by
    simpa using hc.right.right.left
  have hA : CodeAt P (pc+8) [.add 10 10 19, .add 11 11 19, .add 14 14 19] := by
    have := hc.right.right.right.left
    simpa [selectorScatterAddWord, Nat.add_assoc] using this
  have hB : P.getD (pc+11) .reject = .bltz 15 pc := by
    have := (hc.right.right.right.right).head
    simpa [selectorScatterAddWord, Nat.add_assoc] using this
  have hpow : (0 : ℤ) < 2^(w-1) := by positivity
  let inv := fun (j : ℕ) (mem : ℤ → BitVec w) =>
    mem 10 = BitVec.ofInt w (ids+j) ∧ mem 11 = BitVec.ofInt w (values+j) ∧
    mem 12 = BitVec.ofInt w base ∧ mem 14 = BitVec.ofInt w ((j : ℤ)-count) ∧
    mem 15 = m 15 ∧ mem 19 = BitVec.ofInt w 1 ∧
    ∀ k < count, mem (ids+k) = BitVec.ofInt w (request k)
  have hinit : inv 0 m := by
    refine ⟨by simpa using h10, by simpa using h11, h12, by simpa using h14, rfl, h19, hrow⟩
  refine runLoads_iter (P := P) (S := S) (w := w) pc 11 count inv ?_ ?_ m hinit |>.elim
    (fun _ h => h.2) 
  · intro j hj mem hm
    obtain ⟨hm10,hm11,hm12,hm14,hm15,hm19,hmrow⟩ := hm
    obtain ⟨hS1,hS2,hS3⟩ := hS j hj
    obtain ⟨hl,hu⟩ := haddr j hj
    have hjc : (j : ℤ) < count := by exact_mod_cast hj
    have hcnt : (mem 14).toInt < 0 := by
      rw [hm14, BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]; omega
    have hc10 : (mem 10).toInt = ids+j := by
      rw [hm10, BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]
    have hc11 : (mem 11).toInt = values+j := by
      rw [hm11, BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]
    -- first test
    have R1 : RunLoads P S 1 ⟨pc,mem⟩ ⟨pc+2,mem⟩ := by
      refine (RunLoads.single (c := ⟨pc,mem⟩) (d := ⟨pc+2,mem⟩) ?_ ?_)
      · rw [step_bltz' h0]; simp [hcnt]
      · intro i j' h; simp only at h; rw [h0] at h; cases h
    -- the word
    have hreq : mem (ids+j) = BitVec.ofInt w (request j) := hmrow j hj
    have hbr : BitVec.ofInt w base + BitVec.ofInt w (request j) =
        BitVec.ofInt w (base+request j) := (BitVec.ofInt_add _ _).symm
    have R2 : RunLoads P S 6 ⟨pc+2,mem⟩ ⟨pc+2+6,effects selectorScatterAddWord mem⟩ := by
      have := runLoads_straight (P := P) (S := S) selectorScatterAddWord (pc+2) mem hW
        (by simp [selectorScatterAddWord, Straight]) (fun k hk i j' hij => ?_)
      · exact this
      · have hk' : k < 6 := by simpa [selectorScatterAddWord] using hk
        have e2 : effects (selectorScatterAddWord.take 2) mem 18 =
            BitVec.ofInt w (base+request j) := by
          simp [selectorScatterAddWord, effects, effect, hc10, hreq, hm12, hbr]
        have e3 : effects (selectorScatterAddWord.take 3) mem 11 = mem 11 := by
          simp [selectorScatterAddWord, effects, effect]
        interval_cases k <;> simp [selectorScatterAddWord] at hij <;> obtain ⟨rfl,rfl⟩ := hij
        · simp only [List.take, effects_nil, hc10]; exact hS1
        · rw [e2, BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]; exact hS3
        · rw [e3, hc11]; exact hS2
    have hadr : (BitVec.ofInt w (base+request j)).toInt = base+request j :=
      BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)
    have hframe : ∀ z : ℤ, z ≠ 16 → z ≠ 17 → z ≠ 18 → z ≠ base+request j →
        effects selectorScatterAddWord mem z = mem z := by
      intro z h16 h17 h18 hz
      simp [selectorScatterAddWord, effects, effect, Function.update_apply, hc10, hreq, hm12,
        hbr, hadr, h16, h17, h18, hz]
    generalize effects selectorScatterAddWord mem = mem2 at R2 hframe
    have hb46 : (46 : ℤ) ≤ base+request j := hl
    have f10 : mem2 10 = mem 10 := hframe 10 (by decide) (by decide) (by decide) (by omega)
    have f11 : mem2 11 = mem 11 := hframe 11 (by decide) (by decide) (by decide) (by omega)
    have f12 : mem2 12 = mem 12 := hframe 12 (by decide) (by decide) (by decide) (by omega)
    have f14 : mem2 14 = mem 14 := hframe 14 (by decide) (by decide) (by decide) (by omega)
    have f15 : mem2 15 = mem 15 := hframe 15 (by decide) (by decide) (by decide) (by omega)
    have f19 : mem2 19 = mem 19 := hframe 19 (by decide) (by decide) (by decide) (by omega)
    have fk (k : ℕ) (hk : k < count) : mem2 (ids+k) = mem (ids+k) :=
      hframe _ (by omega) (by omega) (by omega) (by
        have := (hapart j hj).1
        omega)
    have R3 : RunLoads P S 3 ⟨pc+8,mem2⟩
        ⟨pc+8+3,effects [.add 10 10 19, .add 11 11 19, .add 14 14 19] mem2⟩ := by
      have := runLoads_straight_noLoad (P := P) (S := S)
        [.add 10 10 19, .add 11 11 19, .add 14 14 19] (pc+8) mem2 hA (by simp [Straight])
        (by simp)
      exact this
    generalize hnext : effects [.add 10 10 19, .add 11 11 19, .add 14 14 19] mem2 = next at R3
    have hn10 : next 10 = mem2 10 + mem2 19 := by
      rw [← hnext]; simp [effects, effect, Function.update_apply]
    have hn11 : next 11 = mem2 11 + mem2 19 := by
      rw [← hnext]; simp [effects, effect, Function.update_apply]
    have hn14 : next 14 = mem2 14 + mem2 19 := by
      rw [← hnext]; simp [effects, effect, Function.update_apply]
    have hnf (z : ℤ) (h10 : z ≠ 10) (h11 : z ≠ 11) (h14 : z ≠ 14) : next z = mem2 z := by
      rw [← hnext]; simp [effects, effect, Function.update_apply, h10, h11, h14]
    have hn15 : (next 15).toInt < 0 := by
      rw [hnf 15 (by decide) (by decide) (by decide), f15, hm15]; exact h15
    have R4 : RunLoads P S 1 ⟨pc+8+3,next⟩ ⟨pc,next⟩ := by
      refine RunLoads.single (c := ⟨pc+8+3,next⟩) (d := ⟨pc,next⟩) ?_ ?_
      · rw [show pc+8+3 = pc+11 by omega, step_bltz' hB]; simp [hn15]
      · intro i j' h; simp only [show pc+8+3 = pc+11 by omega] at h; rw [hB] at h; cases h
    refine ⟨next,?_,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
      · rw [hn10, f10, f19, hm10, hm19, ← BitVec.ofInt_add]; push_cast; congr 1; ring
      · rw [hn11, f11, f19, hm11, hm19, ← BitVec.ofInt_add]; push_cast; congr 1; ring
      · rw [hnf 12 (by decide) (by decide) (by decide), f12, hm12]
      · rw [hn14, f14, f19, hm14, hm19, ← BitVec.ofInt_add]; push_cast; congr 1; ring
      · rw [hnf 15 (by decide) (by decide) (by decide), f15, hm15]
      · rw [hnf 19 (by decide) (by decide) (by decide), f19, hm19]
      · intro k hk
        rw [hnf _ (by omega) (by omega) (by omega), fk k hk, hmrow k hk]
    · have := (R1.trans R2 |>.trans R3 |>.trans R4)
      exact this
  · intro mem hm
    obtain ⟨hm10,hm11,hm12,hm14,hm15,hm19,hmrow⟩ := hm
    have hcnt : (mem 14).toInt = 0 := by
      rw [hm14]; simp
    refine ⟨⟨pc+12,mem⟩,?_⟩
    have R1 : RunLoads P S 1 ⟨pc,mem⟩ ⟨pc+1,mem⟩ := by
      refine RunLoads.single (c := ⟨pc,mem⟩) (d := ⟨pc+1,mem⟩) ?_ ?_
      · rw [step_bltz' h0]; simp [hcnt]
      · intro i j' h; simp only at h; rw [h0] at h; cases h
    have R2 : RunLoads P S 1 ⟨pc+1,mem⟩ ⟨pc+12,mem⟩ := by
      refine RunLoads.single (c := ⟨pc+1,mem⟩) (d := ⟨pc+12,mem⟩) ?_ ?_
      · rw [step_bltz' h1, if_pos (by rw [hm15]; exact h15)]
      · intro i j' h; simp only at h; rw [h1] at h; cases h
    exact R1.trans R2

theorem frontierH2_C2L_scatter_proof : H2C2LScatter := by
  intro w before after count m desc ids values base request value hw hcount hids hvalues hiEnd
    hvEnd hrow hval haddr hapart hdesc hend h64 hmail h0 h1 h2 h3 h4 h5
  set e := before.length with he
  set P := before ++ selectorMailboxScatter e ++ after with hP
  have hpow : (0 : ℤ) < 2^(w-1) := by positivity
  let S : Set ℤ := h2Low ∪ h2ScatterRegion desc ids values base count request
  have hSlow : h2Low ⊆ S := Set.subset_union_left
  have hc : CodeAt P e (selectorScatterMailbox ++ (selectorScatterLoadDescriptor ++
      selectorScatterAddLoop (e+21))) := by
    have hmid := codeAt_mid before (selectorMailboxScatter e) after
    have hE : selectorMailboxScatter e = selectorScatterMailbox ++ (selectorScatterLoadDescriptor ++
        selectorScatterAddLoop (e+21)) := by
      simp only [selectorMailboxScatter, selectorLoadAndScatter, Nat.add_assoc]
    rw [hE] at hmid
    exact hmid
  have hcM : CodeAt P e selectorScatterMailbox := hc.left
  have hcD : CodeAt P (e+9) selectorScatterLoadDescriptor := by
    simpa using hc.right.left
  have hcL : CodeAt P (e+21) (selectorScatterAddLoop (e+21)) := by
    have := hc.right.right
    simpa [selectorScatterLoadDescriptor, selectorStackPopWords, selectorScatterLoadRegisters,
      selectorStackPop, Nat.add_assoc] using this
  -- stage 1: the mailbox
  obtain ⟨mid,hs1,hptr,hone,hframe1⟩ := steps_of_segment (before := before)
    (seg := selectorScatterMailbox) (F := 9) (m := m)
    (Q := fun next => next 20 = BitVec.ofInt w (desc+6) ∧ next 1 = 1 ∧
      ∀ z : ℤ, z ≠ 20 → z ≠ 1 → next z = m z) (fun after' t => by
      obtain ⟨next,he',h1',h2',h3'⟩ :=
        selectorScatterMailbox_continue before after' t m (desc+6) hw h64 hmail
      exact ⟨next,he',h1',h2',h3'⟩)
  have hE : ∀ A : List EndStatement.Instr, ∀ B : List EndStatement.Instr,
      A = before ++ selectorScatterMailbox → B = selectorScatterLoadDescriptor ++
        selectorScatterAddLoop (e+21) ++ after → A ++ B = P := by
    intro A B hA hB
    subst hA hB
    simp [hP, selectorMailboxScatter, selectorLoadAndScatter, List.append_assoc, Nat.add_assoc]
  have hs1' : Steps P 9 ⟨e,m⟩ ⟨e+9,mid⟩ := by
    have := steps_append (selectorScatterLoadDescriptor ++ selectorScatterAddLoop (e+21) ++ after) hs1
    rw [hE _ _ rfl rfl] at this
    exact this
  have hmem1 (z : ℤ) (hz : z < 0 ∨ 46 ≤ z) : mid z = m z :=
    hframe1 z (by omega) (by omega)
  have hlen1 : (before ++ selectorScatterMailbox).length = e+9 := by simp [he]
  -- stage 2: the descriptor pops
  obtain ⟨mid2,hs2,hQ2⟩ := steps_of_segment (before := before ++ selectorScatterMailbox)
    (seg := selectorScatterLoadDescriptor) (F := 12) (m := mid)
    (Q := fun next => next 10 = BitVec.ofInt w ids ∧ next 11 = BitVec.ofInt w values ∧
      next 12 = BitVec.ofInt w base ∧ next 14 = BitVec.ofInt w (-(count : ℤ)) ∧
      next 15 = BitVec.ofInt w (-1) ∧ next 19 = BitVec.ofInt w 1 ∧
      ∀ z : ℤ, (z < 0 ∨ 46 ≤ z) → next z = mid z) (fun after' t => by
      obtain ⟨next,he',hh⟩ := selectorScatterLoadDescriptor_continue (before ++ selectorScatterMailbox)
        after' mid desc ids values base count t hw hdesc hend hptr hone
        ((hmem1 _ (by omega)).trans h0) ((hmem1 _ (by omega)).trans h1)
        ((hmem1 _ (by omega)).trans h2) ((hmem1 _ (by omega)).trans h3)
        ((hmem1 _ (by omega)).trans h4) ((hmem1 _ (by omega)).trans h5)
      exact ⟨next,he',hh⟩)
  obtain ⟨m10,m11,m12,m14,m15,m19,hframe2⟩ := hQ2
  have hs2' : Steps P 12 ⟨e+9,mid⟩ ⟨e+9+12,mid2⟩ := by
    have := steps_append (selectorScatterAddLoop (e+21) ++ after) hs2
    rw [show (before ++ selectorScatterMailbox ++ selectorScatterLoadDescriptor) ++
      (selectorScatterAddLoop (e+21) ++ after) = P by
        rw [← hE (before ++ selectorScatterMailbox) _ rfl rfl]; simp] at this
    simpa [hlen1, show selectorScatterLoadDescriptor.length = 12 from rfl] using this
  have hmem2 (z : ℤ) (hz : z < 0 ∨ 46 ≤ z) : mid2 z = m z := (hframe2 z hz).trans (hmem1 z hz)
  -- loads
  have L1 : OracleWordLoadsIn P S 9 ⟨e,m⟩ :=
    (scatterMailbox_loads e m hw (by omega) hcM).mono hSlow
  have L2 : OracleWordLoadsIn P S 12 ⟨e+9,mid⟩ := by
    have := popWords_loads (P := P) (S := S) selectorScatterLoadRegisters (e+9) mid (desc+6) hcD hw
      (by simp [selectorScatterLoadRegisters]; omega) hend hptr hone
      (by intro r hr; simp [selectorScatterLoadRegisters] at hr; omega)
      (fun z h1' h2' => Or.inr (Or.inl (Or.inl (Or.inl (by
        simp [selectorScatterLoadRegisters] at h1'
        constructor <;> omega)))))
    simpa [selectorScatterLoadRegisters, selectorStackPopWords] using this
  have hjump : (mid2 15).toInt < 0 := by
    rw [m15, BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]
    decide
  have L3 : OracleWordLoadsIn P S (11*count+2) ⟨e+21,mid2⟩ := by
    refine scatterLoop_loads (e+21) hcL count mid2 ids values base request hw hcount hids hvalues
      hiEnd hvEnd (fun j hj => (hmem2 _ (by omega)).trans (hrow j hj)) haddr hapart
      m10 m11 m12 m14 hjump m19 ?_
    intro j hj
    obtain ⟨hl,hu⟩ := haddr j hj
    refine ⟨?_,?_,?_⟩
    · exact Or.inr (Or.inl (Or.inl (Or.inr (by constructor <;> omega))))
    · exact Or.inr (Or.inl (Or.inr (by constructor <;> omega)))
    · exact Or.inr (Or.inr ⟨j,hj,rfl⟩)
  have hall := (L1.trans hs1' (L2.trans (hs2'.cast_pos (by omega)) L3))
  have hn : 9 + (12 + (11*count+2)) = 11*count+23 := by omega
  rw [hn] at hall
  exact hall

theorem frontierH2_C2L_scatter_done : type_of% @frontierH2_C2L_scatter :=
  frontierH2_C2L_scatter_proof

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierH2_C2L_scatter_done

end

/-! ### merged from `FrontierH2_Q3_CsrTilesPlan` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs` tiles: `h2q3ct_plan`

The job table and the job decision facts (`H2Q3CPlanAt`).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

section Plan

variable {W : ℕ} {M : H2MMenu} {ps : PlanStage} {lim : Limits} {x : OracleInst}
  [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem : ℕ → ℤ} {live : Set ℤ} {r fr : ℕ}
  {I : H2Q3CIn x hp} {rr frr jp lt zt spc : ℕ} {jobs : ℕ → SelectorTileScheduledJob (h2q3cjW W x)}

theorem h2q3ctp_job_p (j : ℕ) (hj : j < (h2q3cjJobs I M).length)
    (hJ : H2Q3CTJobAt I M (h2q3cjW W x) mem j (h2q3cjJobs I M)[j] (jobs j)) :
    (jobs j).p.rows = h2q3cjRows M (h2q3cjEntry I M (h2q3cjJobs I M)[j].1) ∧
    (jobs j).p.cols = h2q3cjCols M (h2q3cjEntry I M (h2q3cjJobs I M)[j].1) ∧
    (jobs j).p.depth = h2q3cjDepth I M (h2q3cjJobs I M)[j].1 ∧
    (jobs j).p.inner = h2q3cjInner M (h2q3cjEntry I M (h2q3cjJobs I M)[j].1) ∧
    (jobs j).p.rank = h2q3cjRank M (h2q3cjEntry I M (h2q3cjJobs I M)[j].1) := by
  obtain ⟨hpJ, -⟩ := hJ
  rw [hpJ]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem h2q3ctp_mem_jobs {q : Fin I.ng × ℕ × ℕ} (hq : q ∈ h2q3cjJobs I M) :
    q.2.1 < h2q3cjNR I M q.1 ∧ q.2.2 < h2q3cjNC I M q.1 := by
  unfold h2q3cjJobs at hq
  simp only [List.mem_flatMap, List.mem_map, List.mem_range, List.mem_finRange, true_and] at hq
  obtain ⟨s, rb, hrb, cb, hcb, rfl⟩ := hq
  exact ⟨hrb, hcb⟩

theorem h2q3ctp_entry
    (hC : H2Q3CTCtx I M (h2q3cjW W x) lim mem)
    (hJobs : ∀ j (hj : j < (h2q3cjJobs I M).length),
      H2Q3CTJobAt I M (h2q3cjW W x) mem j (h2q3cjJobs I M)[j] (jobs j))
    (j : ℕ) (hj : j < (h2q3cjJobs I M).length) :
    ∃ a, M.tiles[h2Q3CEntry M I.O (I.gs (h2q3cjJobs I M)[j].1)]? = some a ∧
      (((h2q3cjShapes I M)[j]?).map (·.e)).getD 0 = h2Q3CEntry M I.O (I.gs (h2q3cjJobs I M)[j].1) ∧
      (jobs j).p.rows = a.rows ∧ (jobs j).p.inner = a.inner ∧ (jobs j).p.cols = a.cols ∧
      (jobs j).p.rank = a.rank ∧
      (jobs j).p.depth = (Nat.log a.inner (I.O.keys (I.gs (h2q3cjJobs I M)[j].1))).succ := by
  have hget : (h2q3cjJobs I M)[j]? = some (h2q3cjJobs I M)[j] := List.getElem?_eq_getElem hj
  obtain ⟨-, -, -, -, hmenu⟩ := hC
  obtain ⟨⟨a, ha⟩, -⟩ := hmenu.2 j hj
  obtain ⟨hr, hc, hd, hi, hk⟩ := h2q3ctp_job_p j hj (hJobs j hj)
  have ha' : M.tiles[h2q3cjEntry I M (h2q3cjJobs I M)[j].1]? = some a := ha
  refine ⟨a, ha, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [h2q3cjShapes, hget, h2q3cjEntry]
  · rw [hr]; unfold h2q3cjRows; rw [ha']; rfl
  · rw [hi]; unfold h2q3cjInner; rw [ha']; rfl
  · rw [hc]; unfold h2q3cjCols; rw [ha']; rfl
  · rw [hk]; unfold h2q3cjRank; rw [ha']; rfl
  · rw [hd]; unfold h2q3cjDepth h2q3cjInner; rw [ha']; rfl

theorem h2q3ctp_tile_of_entry (M : H2MMenu) (n : ℕ) (e : H2MRate) (he : M.entries[n]? = some e) :
    ∃ t, M.tiles[n]? = some t ∧ (t.rows : ℝ) = (t.inner : ℝ)^e.base.a ∧
      (t.cols : ℝ) = (t.inner : ℝ)^e.base.b ∧ t.inner = e.base.k := by
  obtain ⟨hl, hg⟩ := List.forall₂_iff_get.mp M.hTiles
  have hn : n < M.entries.length := (List.getElem?_eq_some_iff.mp he).1
  have hn' : n < M.tiles.length := hl ▸ hn
  have h := hg n hn hn'
  have he' : M.entries[n] = e := by
    rw [List.getElem?_eq_getElem hn] at he; exact Option.some.inj he
  obtain ⟨-, h2, -, -, h5, h6⟩ := h
  refine ⟨M.tiles[n], List.getElem?_eq_getElem hn', ?_, ?_, ?_⟩
  · simpa [he'] using h5
  · simpa [he'] using h6
  · simpa [he'] using h2

theorem h2q3ctp_sum
    (hI : I.At M ps lim hn source plan b hb mem live rr frr)
    (hJobs : ∀ j (hj : j < (h2q3cjJobs I M).length),
      H2Q3CTJobAt I M (h2q3cjW W x) mem j (h2q3cjJobs I M)[j] (jobs j)) :
    ∑ j ∈ Finset.range (h2q3cjJobs I M).length, (jobs j).b.count = ∑ z, (I.O.route z).card := by
  have h1 := h2q3ctb_cnt_sum I M (h2q3ctb_row_lt I hI) (h2q3ctb_job_lt I hI)
  have h2 : (h2q3cjShapes I M).map (·.c) =
      (List.range (h2q3cjJobs I M).length).map fun j => (jobs j).b.count := by
    apply List.ext_getElem
    · simp [h2q3cjShapes]
    · intro i h1 h2
      simp only [List.getElem_map]
      have hi : i < (h2q3cjJobs I M).length := by simpa [h2q3cjShapes] using h1
      rw [List.getElem_range, (hJobs i hi).2.2.2.2.2.2.2.1]
      simp [h2q3cjShapes, h2q3ctSh]
  rw [h2, h2q3ctb_sum_range] at h1
  rw [h1, ← h2q3ctp_il_sum I hI]
  simp only [h2q3cjF, List.length_flatMap, List.length_map]
  rw [Fin.sum_univ_def]

theorem h2q3ctp_card
    (hI : I.At M ps lim hn source plan b hb mem live rr frr)
    (hJobs : ∀ j (hj : j < (h2q3cjJobs I M).length),
      H2Q3CTJobAt I M (h2q3cjW W x) mem j (h2q3cjJobs I M)[j] (jobs j))
    (g : Fin I.O.groups) (e : H2MRate) (he : M.entries[I.O.entry g]? = some e) :
    (Finset.univ.filter (fun j : Fin (h2q3cjJobs I M).length =>
        I.gs ((h2q3cjJobs I M)[j.val]).1 = g)).card ≤
      (I.O.rows g ⌈/⌉ ⌊(I.O.keys g : ℝ)^e.base.a⌋₊)*(I.D.cols ⌈/⌉ ⌊(I.O.keys g : ℝ)^e.base.b⌋₊) := by
  classical
  obtain ⟨hinj, hkeys, -⟩ := h2q3ctp_tabs I hI
  set F := Finset.univ.filter (fun j : Fin (h2q3cjJobs I M).length =>
        I.gs ((h2q3cjJobs I M)[j.val]).1 = g) with hF
  rcases F.eq_empty_or_nonempty with h0 | ⟨j0, hj0⟩
  · rw [h0]; simp
  have hj0' : I.gs ((h2q3cjJobs I M)[j0.val]).1 = g := (Finset.mem_filter.1 hj0).2
  set s0 := ((h2q3cjJobs I M)[j0.val]).1 with hs0
  have hall : ∀ j ∈ F, ((h2q3cjJobs I M)[j.val]).1 = s0 := fun j hj =>
    hinj ((Finset.mem_filter.1 hj).2.trans hj0'.symm)
  have hnd := h2q3ctc_jobs_nodup I M
  have h1 : F.card ≤ (Finset.range (h2q3cjNR I M s0) ×ˢ Finset.range (h2q3cjNC I M s0)).card := by
    apply Finset.card_le_card_of_injOn (fun j => (((h2q3cjJobs I M)[j.val]).2.1, ((h2q3cjJobs I M)[j.val]).2.2))
    · intro j hj
      have := h2q3ctp_mem_jobs (I := I) (M := M) (List.getElem_mem j.isLt)
      rw [hall j hj] at this
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range]
      exact this
    · intro j hj j' hj' heq
      have e1 := hall j hj
      have e2 := hall j' hj'
      have : (h2q3cjJobs I M)[j.val] = (h2q3cjJobs I M)[j'.val] := by
        apply Prod.ext (e1.trans e2.symm)
        exact Prod.ext (congrArg Prod.fst heq) (congrArg Prod.snd heq)
      exact Fin.ext ((hnd.getElem_inj_iff).1 this)
  rw [Finset.card_product, Finset.card_range, Finset.card_range] at h1
  refine h1.trans (Nat.mul_le_mul ?_ ?_)
  all_goals
    have hen : h2q3cjEntry I M s0 = I.O.entry g := by
      unfold h2q3cjEntry h2Q3CEntry
      have hgs : I.gs s0 = g := hj0'
      rw [hgs]
      have hlt : I.O.entry g < M.tiles.length := by
        obtain ⟨hl, -⟩ := List.forall₂_iff_get.mp M.hTiles
        rw [← hl]; exact (List.getElem?_eq_some_iff.mp he).1
      simp [hlt]
    obtain ⟨t, ht, hr, hc, hk⟩ := h2q3ctp_tile_of_entry M _ e he
    have hkpos : 0 < I.O.keys g := hj0' ▸ hkeys s0
    have hk1 : 1 < t.inner := by rw [hk]; exact e.base.hk
    have htile : M.tiles[h2q3cjEntry I M s0]? = some t := by rw [hen]; exact ht
    have hrows : h2q3cjRows M (h2q3cjEntry I M s0) = t.rows := by
      unfold h2q3cjRows; rw [htile]; rfl
    have hcols : h2q3cjCols M (h2q3cjEntry I M s0) = t.cols := by
      unfold h2q3cjCols; rw [htile]; rfl
    have hinn : h2q3cjInner M (h2q3cjEntry I M s0) = t.inner := by
      unfold h2q3cjInner; rw [htile]; rfl
    have hdep : h2q3cjDepth I M s0 = Nat.log t.inner (I.O.keys g) + 1 := by
      unfold h2q3cjDepth h2q3cjKeys; rw [hinn, hj0']
  · have hge := h2q3ctp_block_ge t.inner t.rows e.base.a e.base.ha hk1 hr (I.O.keys g)
    have hpos := h2q3ctp_floor_pos (I.O.keys g) hkpos e.base.a e.base.ha
    have hRR : h2q3cjR I M s0 = t.rows^(Nat.log t.inner (I.O.keys g) + 1) := by
      unfold h2q3cjR; rw [hrows, hdep]
    have hl := h2q3ctp_rw_le I hI s0
    rw [hj0'] at hl
    exact h2q3ctp_ceil_le hl hpos (hRR ▸ hge)
  · have hge := h2q3ctp_block_ge t.inner t.cols e.base.b e.base.hb hk1 hc (I.O.keys g)
    have hpos := h2q3ctp_floor_pos (I.O.keys g) hkpos e.base.b e.base.hb
    have hCC : h2q3cjC I M s0 = t.cols^(Nat.log t.inner (I.O.keys g) + 1) := by
      unfold h2q3cjC; rw [hcols, hdep]
    exact h2q3ctp_ceil_le le_rfl hpos (hCC ▸ hge)

theorem h2q3ctp_count
    (hI : I.At M ps lim hn source plan b hb mem live rr frr)
    (hJobs : ∀ j (hj : j < (h2q3cjJobs I M).length),
      H2Q3CTJobAt I M (h2q3cjW W x) mem j (h2q3cjJobs I M)[j] (jobs j))
    (j : ℕ) (hj : j < (h2q3cjJobs I M).length) :
    (jobs j).b.count = ((I.il (h2q3cjJobs I M)[j].1).filter fun p =>
      p.2/(jobs j).p.rows^(jobs j).p.depth = h2q3ctRb I M j ∧
        I.D.job p.1/(jobs j).p.cols^(jobs j).p.depth = h2q3ctCb I M j).length := by
  obtain ⟨hr, hc, hd, -, -⟩ := h2q3ctp_job_p j hj (hJobs j hj)
  have hR : (jobs j).p.rows^(jobs j).p.depth = h2q3cjR I M (h2q3cjJobs I M)[j].1 := by
    rw [hr, hd]; rfl
  have hC : (jobs j).p.cols^(jobs j).p.depth = h2q3cjC I M (h2q3cjJobs I M)[j].1 := by
    rw [hc, hd]; rfl
  have hcnt := (hJobs j hj).2.2.2.2.2.2.2.1
  have := h2q3ctc_list_get I M (h2q3ctb_row_lt I hI) (h2q3cjJobs I M)[j] _ _ rfl rfl
  rw [hcnt, hR, hC]
  simp only [h2q3ctRb, h2q3ctCb, List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some]
  rw [this]
  simp [h2q3ctSh, h2q3cjCnt]

theorem h2q3ctp_key
    (hJobs : ∀ j (hj : j < (h2q3cjJobs I M).length),
      H2Q3CTJobAt I M (h2q3cjW W x) mem j (h2q3cjJobs I M)[j] (jobs j))
    (j : ℕ) (hj : j < (h2q3cjJobs I M).length) (s : Fin I.ng) (p : Fin (h2QReqs x hp) × ℕ) :
    (((h2q3cjJobs I M)[j].1 = s ∧
      p.2/(jobs j).p.rows^(jobs j).p.depth = h2q3ctRb I M j ∧
      I.D.job p.1/(jobs j).p.cols^(jobs j).p.depth = h2q3ctCb I M j) ↔
    (h2q3cjJobs I M)[j] = (s, p.2/h2q3cjR I M s, I.D.job p.1/h2q3cjC I M s)) := by
  obtain ⟨hr, hc, hd, -, -⟩ := h2q3ctp_job_p j hj (hJobs j hj)
  have eR : (jobs j).p.rows^(jobs j).p.depth = h2q3cjR I M (h2q3cjJobs I M)[j].1 := by
    rw [hr, hd]; rfl
  have eC : (jobs j).p.cols^(jobs j).p.depth = h2q3cjC I M (h2q3cjJobs I M)[j].1 := by
    rw [hc, hd]; rfl
  simp only [h2q3ctRb, h2q3ctCb, List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some,
    eR, eC]
  generalize (h2q3cjJobs I M)[j] = q
  obtain ⟨s', rb, cb⟩ := q
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨rfl, h2, h3⟩
    exact ⟨rfl, h2.symm, h3.symm⟩
  · rintro ⟨rfl, h2, h3⟩
    exact ⟨rfl, h2.symm, h3.symm⟩

theorem h2q3ctp_main
    (h : H2Q3CTHyp W M ps lim x hp hn source plan b hb mem live r fr I rr frr jp lt zt spc jobs) :
    H2Q3CPlanAt M I.O I.gs I.il (h2q3ctTiles I M (h2q3cjW W x) jobs)
      (h2q3ctSOf I M (h2q3cjW W x) jobs) (h2q3ctRb I M) (h2q3ctCb I M) mem live jp r := by
  obtain ⟨hAt, hC, hJobs⟩ := h
  have hAt' := hAt
  obtain ⟨hSeg, hSpan, hfrr, hr6, hI, hjp, hjpS, hjpSeg, -⟩ := hAt'
  obtain ⟨hinj, hkeys, hrt⟩ := h2q3ctp_tabs I hI
  have hrowlt := h2q3ctb_row_lt I hI
  have hjoblt := h2q3ctb_job_lt I hI
  have hnd := h2q3ctc_jobs_nodup I M
  have hget : ∀ j (hj : j < (h2q3cjJobs I M).length), (h2q3cjJobs I M)[j]? = some (h2q3cjJobs I M)[j] :=
    fun j hj => List.getElem?_eq_getElem hj
  refine ⟨hjp, hjpS, ?_, ?_, ?_, ?_⟩
  · intro j
    have := hjpSeg j.val j.isLt
    simpa [h2q3ctSOf, h2q3ctRb, h2q3ctCb, hget j.val j.isLt] using this
  · refine ⟨?_, ?_, ?_⟩
    · intro j
      exact h2q3ctp_entry hC hJobs j.val j.isLt
    · intro g e he
      exact h2q3ctp_card hI hJobs g e he
    · exact h2q3ctp_sum hI hJobs
  · intro j
    exact h2q3ctp_count hI hJobs j.val j.isLt
  · intro s p hpm
    have hR := h2q3ctb_R_pos I M s
    have hC := h2q3ctb_C_pos I M s
    have hq : (s, p.2/h2q3cjR I M s, I.D.job p.1/h2q3cjC I M s) ∈ h2q3cjJobs I M :=
      List.mem_flatMap.2 ⟨s, List.mem_finRange _, List.mem_flatMap.2
        ⟨_, List.mem_range.2 (h2q3ctb_div_lt_ceil hR (hrowlt s p hpm)),
          List.mem_map.2 ⟨_, List.mem_range.2 (h2q3ctb_div_lt_ceil hC (hjoblt p.1)), rfl⟩⟩⟩
    obtain ⟨j0, hj0, hj0e⟩ := List.getElem_of_mem hq
    refine ⟨⟨j0, hj0⟩, (h2q3ctp_key hJobs j0 hj0 s p).2 hj0e, fun j hj => ?_⟩
    have := (h2q3ctp_key hJobs j.val j.isLt s p).1 hj
    exact Fin.ext ((hnd.getElem_inj_iff).1 (this.trans hj0e.symm))

end Plan

/-- (plan) -/
theorem h2q3ct_plan_done : type_of% @h2q3ct_plan := by
  intro W M ps lim x _ hp hn source plan b hb mem live r fr I rr frr jp lt zt spc jobs h
  exact h2q3ctp_main h

#print axioms h2q3ct_plan_done

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrTilesJobGen` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs` tiles: the generic placed job of a menu action

`h2q3ctjJob`: the port of `l2etJob` (`FrontierL2_Build_EmitTilesJob`) from the fixed action
`l2wAction` to any menu action `a`. The rows and columns of the entries are given as words
(`ru t % rows^d`, `cv t % cols^d`) instead of a full grid.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open scoped Matrix

noncomputable section

/-- Positive shape of a menu action. -/
structure H2Q3CTJPos (act : SelectorArenaMenuAction) : Prop where
  rows : 0 < act.rows
  inner : 0 < act.inner
  cols : 0 < act.cols
  rank : 0 < act.rank

/-- The arena of `a` at depth `d`, placed at `st`. -/
def h2q3ctjArena (act : SelectorArenaMenuAction) (st d : ℕ) : SelectorTileArena :=
  ⟨st,act.rows,act.inner,act.cols,act.rank,d⟩

/-- The divisor `scale^d`. -/
def h2q3ctjDiv (act : SelectorArenaMenuAction) (d : ℕ) : ℕ := act.formula.scale.toNat^d

theorem h2q3ctjDiv_pos (act : SelectorArenaMenuAction) (d : ℕ) : 0 < h2q3ctjDiv act d := by
  unfold h2q3ctjDiv
  have : 0 < act.formula.scale.toNat := by have := act.formula.scale_pos; omega
  positivity

variable {act : SelectorArenaMenuAction}

/-! ## Index maps and matrices -/

/-- The row word of entry `t` (base-`rows` digits of `ru t % rows^d`). -/
def h2q3ctjRow (act : SelectorArenaMenuAction) (hP : H2Q3CTJPos act) (d : ℕ) (ru : ℕ → ℕ) (t : ℕ) :
    Fin d → Fin act.rows :=
  finFunctionFinEquiv.symm ⟨ru t%act.rows^d,Nat.mod_lt _ (Nat.pow_pos hP.rows)⟩

/-- The column word of entry `t`. -/
def h2q3ctjCol (act : SelectorArenaMenuAction) (hP : H2Q3CTJPos act) (d : ℕ) (cv : ℕ → ℕ) (t : ℕ) :
    Fin d → Fin act.cols :=
  finFunctionFinEquiv.symm ⟨cv t%act.cols^d,Nat.mod_lt _ (Nat.pow_pos hP.cols)⟩

/-- The padded `A` matrix. -/
def h2q3ctjMA (act : SelectorArenaMenuAction) (d : ℕ) (A : ℕ → ℕ → ℤ) :
    Matrix (Fin d → Fin act.rows) (Fin d → Fin act.inner) ℤ :=
  fun u c => A (finFunctionFinEquiv u).val (finFunctionFinEquiv c).val

/-- The padded `B` matrix. -/
def h2q3ctjMB (act : SelectorArenaMenuAction) (d : ℕ) (B : ℕ → ℕ → ℤ) :
    Matrix (Fin d → Fin act.inner) (Fin d → Fin act.cols) ℤ :=
  fun c v => B (finFunctionFinEquiv c).val (finFunctionFinEquiv v).val

/-- The value of entry `t`. -/
def h2q3ctjVal (act : SelectorArenaMenuAction) (hP : H2Q3CTJPos act) (d : ℕ) (A B : ℕ → ℕ → ℤ)
    (ru cv : ℕ → ℕ) (t : ℕ) : ℤ :=
  (h2q3ctjMA act d A*h2q3ctjMB act d B) (h2q3ctjRow act hP d ru t) (h2q3ctjCol act hP d cv t)

/-- The gather source of entry `t` in the arena at `st`. -/
def h2q3ctjSrc (act : SelectorArenaMenuAction) (hP : H2Q3CTJPos act) (st d : ℕ) (ru cv : ℕ → ℕ)
    (t : ℕ) : ℕ :=
  selectorTraceAddress (act.rows*act.cols) act.rank d (h2q3ctjArena act st d).outputWork
    (finFunctionFinEquiv (fun s => finProdFinEquiv (h2q3ctjRow act hP d ru t s,h2q3ctjCol act hP d cv t s)))

/-! ## The hypotheses -/

/-- The hypotheses of the placed job: `c = nr·nc` entries, requests `R`, the stage, the offsets base
`ofs`, the ids `P`, `bits`, the arena at `P+c+6+bits` of depth `d`. -/
structure H2Q3CTJOk (act : SelectorArenaMenuAction) (hP : H2Q3CTJPos act) (w d c R stage ofs P bits : ℕ)
    (A B : ℕ → ℕ → ℤ) (ru cv tgt : ℕ → ℕ) : Prop where
  w3 : 3 ≤ w
  r128 : 128 ≤ R
  rs : R+2*c ≤ stage
  so : stage ≤ ofs
  op : ofs ≤ P
  tgtLt : ∀ i < c, ofs+tgt i < P
  top : ((h2q3ctjArena act (P+c+6+bits) d).endAddress : ℤ) < (2 : ℤ)^(w-1)
  div : bits = 0 ∨ h2q3ctjDiv act d*2^bits < 2^(w-1)
  val : ∀ t < c, (h2q3ctjVal act hP d A B ru cv t).natAbs < 2^bits

/-! ## Arena arithmetic -/

theorem h2q3ctj_arena_chain (act : SelectorArenaMenuAction) (st d : ℕ) :
    let p := h2q3ctjArena act st d
    st+2 ≤ p.metadata.start ∧ p.leftInput = p.metadata.start+51 ∧
      p.metadata.start+51 ≤ p.leftInput ∧ p.leftInput ≤ p.rightInput ∧ p.rightInput ≤ p.leftWork ∧
      p.leftWork ≤ p.outputWork ∧
      p.outputWork+selectorTraceSpace (p.rows*p.cols) p.rank p.depth ≤ p.endAddress := by
  intro p
  simp only [p,SelectorTileArena.endAddress,SelectorTileArena.records,SelectorTileArena.stack,
    SelectorTileArena.offset,SelectorTileArena.space,SelectorTileArena.power,
    SelectorTileArena.outputWork,SelectorTileArena.products,SelectorTileArena.rightWork,
    SelectorTileArena.leftWork,SelectorTileArena.rightInput,SelectorTileArena.leftInput,
    SelectorTileArena.metadata,SelectorTileMetadataLayout.limit,SelectorTileArena.outCoef,
    SelectorTileArena.rightCoef,SelectorTileArena.leftCoef,SelectorTileArena.outWidth,SelectorTileArena.leftWidth,SelectorTileArena.rightWidth,h2q3ctjArena]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> first | omega | rfl | simp

theorem h2q3ctj_src_bounds (hP : H2Q3CTJPos act) (st d : ℕ) (ru cv : ℕ → ℕ) (t : ℕ) :
    (h2q3ctjArena act st d).outputWork ≤ h2q3ctjSrc act hP st d ru cv t ∧
      h2q3ctjSrc act hP st d ru cv t < (h2q3ctjArena act st d).endAddress := by
  have h := selectorTraceAddress_mem (act.rows*act.cols) act.rank d
    (h2q3ctjArena act st d).outputWork
    (finFunctionFinEquiv (fun s => finProdFinEquiv (h2q3ctjRow act hP d ru t s,h2q3ctjCol act hP d cv t s)))
  obtain ⟨-,-,-,-,-,-,h7⟩ := h2q3ctj_arena_chain act st d
  have hp : 0 < act.rank^d := Nat.pow_pos hP.rank
  -- the trace space ends before the reserves
  have hE : (h2q3ctjArena act st d).outputWork+selectorTraceSpace (act.rows*act.cols)
      act.rank d < (h2q3ctjArena act st d).endAddress := by
    have : (h2q3ctjArena act st d).outputWork+selectorTraceSpace (act.rows*act.cols)
        act.rank d+act.rank ≤ (h2q3ctjArena act st d).endAddress := by
      simp only [SelectorTileArena.endAddress,SelectorTileArena.records,SelectorTileArena.stack,
        SelectorTileArena.offset,SelectorTileArena.space,SelectorTileArena.power,
        SelectorTileArena.outWidth,SelectorTileArena.leftWidth,SelectorTileArena.rightWidth,h2q3ctjArena]
      omega
    have := hP.rank
    omega
  exact ⟨h.1,by unfold h2q3ctjSrc; omega⟩


theorem h2q3ctj_arena_end (act : SelectorArenaMenuAction) (st d : ℕ) :
    (h2q3ctjArena act st d).endAddress = st+(h2q3ctjArena act 0 d).endAddress := by
  simp only [SelectorTileArena.endAddress,SelectorTileArena.records,SelectorTileArena.stack,
    SelectorTileArena.offset,SelectorTileArena.space,SelectorTileArena.power,
    SelectorTileArena.outputWork,SelectorTileArena.products,SelectorTileArena.rightWork,
    SelectorTileArena.leftWork,SelectorTileArena.rightInput,SelectorTileArena.leftInput,
    SelectorTileArena.metadata,SelectorTileMetadataLayout.limit,SelectorTileArena.outCoef,
    SelectorTileArena.rightCoef,SelectorTileArena.leftCoef,h2q3ctjArena,SelectorTileArena.reserve,SelectorTileArena.outWidth,SelectorTileArena.leftWidth,SelectorTileArena.rightWidth]
  omega

/-- Entries of the division table are below `divisor·2^bits`. -/
theorem h2q3ctj_wordDivisionTable_lt {d k e : ℕ} (hd : 0 < d) (he : e ∈ wordDivisionTable d k) :
    e < d*2^k := by
  induction k generalizing d with
  | zero => simp [wordDivisionTable] at he
  | succ k ih =>
    simp only [wordDivisionTable,List.mem_append,List.mem_singleton] at he
    rcases he with he | rfl
    · have := ih (by omega) he
      calc e < 2*d*2^k := this
        _ = d*2^(k+1) := by ring
    · have : 1 < 2^(k+1) := Nat.one_lt_two_pow (by omega)
      nlinarith

/-! ## The divisor, the batch and the scatter -/

section Build

variable {hP : H2Q3CTJPos act} {w d c R stage ofs P bits : ℕ} {A B : ℕ → ℕ → ℤ} {ru cv tgt : ℕ → ℕ}

theorem H2Q3CTJOk.lin (h : H2Q3CTJOk act hP w d c R stage ofs P bits A B ru cv tgt) :
    128 ≤ R ∧ R+2*c ≤ stage ∧ stage ≤ ofs ∧ ofs ≤ P := ⟨h.r128,h.rs,h.so,h.op⟩

theorem H2Q3CTJOk.endN (h : H2Q3CTJOk act hP w d c R stage ofs P bits A B ru cv tgt) :
    P+c+6+bits ≤ (h2q3ctjArena act (P+c+6+bits) d).endAddress ∧
      (h2q3ctjArena act (P+c+6+bits) d).endAddress < 2^(w-1) :=
  ⟨(h2q3ctjArena act (P+c+6+bits) d).start_le_endAddress,by exact_mod_cast h.top⟩

theorem H2Q3CTJOk.w0 (h : H2Q3CTJOk act hP w d c R stage ofs P bits A B ru cv tgt) : 0 < w := by
  have := h.w3; omega

theorem H2Q3CTJOk.tableTop (h : H2Q3CTJOk act hP w d c R stage ofs P bits A B ru cv tgt) :
    ((P+c+6 : ℕ) : ℤ)+(bits : ℤ) < (2 : ℤ)^(w-1) := by
  obtain ⟨h1,h2⟩ := h.endN
  have : P+c+6+bits < 2^(w-1) := by omega
  exact_mod_cast this

/-- The division descriptor: table at `P+c+6`. -/
def h2q3ctjDivisor (h : H2Q3CTJOk act hP w d c R stage ofs P bits A B ru cv tgt) : SelectorTileBatchReadDivisor w where
  table := ((P+c+6 : ℕ) : ℤ)
  divisor := h2q3ctjDiv act d
  bits := bits
  word := h.w0
  divisorPos := h2q3ctjDiv_pos act d
  tableLower := by obtain ⟨a,b,e,f⟩ := h.lin; exact_mod_cast (show 10 ≤ P+c+6 by omega)
  tableUpper := h.tableTop
  bitsFit := by
    obtain ⟨h1,h2⟩ := h.endN
    exact_mod_cast (show bits ≤ 2^(w-1) by omega)
  tableFit := by
    intro e he
    rcases h.div with h0 | h1
    · subst h0; simp [wordDivisionTable] at he
    · have := h2q3ctj_wordDivisionTable_lt (h2q3ctjDiv_pos act d) he
      have h2 : (e : ℤ) < ((2^(w-1) : ℕ) : ℤ) := by exact_mod_cast this.trans h1
      simpa using h2

theorem h2q3ctjDivisor_protected (h : H2Q3CTJOk act hP w d c R stage ofs P bits A B ru cv tgt) (z : ℤ)
    (h10 : 10 ≤ z) (hz : z < ((P+c+6 : ℕ) : ℤ) ∨ ((P+c+6+bits : ℕ) : ℤ) ≤ z) :
    (h2q3ctjDivisor h).Protected z := by
  refine ⟨h10,?_⟩
  change z < ((P+c+6 : ℕ) : ℤ) ∨ ((P+c+6 : ℕ) : ℤ)+(bits : ℤ) ≤ z
  push_cast at hz ⊢
  omega

theorem h2q3ctj_src_arena (h : H2Q3CTJOk act hP w d c R stage ofs P bits A B ru cv tgt) (t : ℕ) :
    P+c+6+bits+2 ≤ h2q3ctjSrc act hP (P+c+6+bits) d ru cv t ∧ h2q3ctjSrc act hP (P+c+6+bits) d ru cv t < 2^(w-1) := by
  obtain ⟨h1,-,h3,a,b,h6,-⟩ := h2q3ctj_arena_chain act (P+c+6+bits) d
  obtain ⟨s1,s2⟩ := h2q3ctj_src_bounds hP (P+c+6+bits) d ru cv t
  obtain ⟨e1,e2⟩ := h.endN
  have h0 : (h2q3ctjArena act (P+c+6+bits) d).metadata.start ≥ P+c+6+bits+2 := h1
  omega

/-- The batch: state `65`, requests `R`, results `R+c`. -/
def h2q3ctjBatch (h : H2Q3CTJOk act hP w d c R stage ofs P bits A B ru cv tgt) : SelectorTileBatch (h2q3ctjDivisor h) where
  state := 65
  requests := R
  results := ((R+c : ℕ) : ℤ)
  count := c
  source := fun t => (h2q3ctjSrc act hP (P+c+6+bits) d ru cv t : ℤ)
  value := h2q3ctjVal act hP d A B ru cv
  stateLower := by norm_num
  stateFrame := fun z h1 h2 => h2q3ctjDivisor_protected h z (by omega) (Or.inl (by
    obtain ⟨a,b,e,f⟩ := h.lin
    have : (77 : ℤ) ≤ ((P+c+6 : ℕ) : ℤ) := by exact_mod_cast (show 77 ≤ P+c+6 by omega)
    omega))
  requestLower := by have := h.r128; push_cast; omega
  resultLower := by push_cast; omega
  addressUpper := by
    obtain ⟨a,b,e,f⟩ := h.lin
    obtain ⟨h1,h2⟩ := h.endN
    exact_mod_cast (show R+c+c < 2^(w-1) by omega)
  requestFrame := fun j hj => by
    obtain ⟨a,b,e,f⟩ := h.lin
    exact h2q3ctjDivisor_protected h _ (by omega) (Or.inl (by
      exact_mod_cast (show R+j < P+c+6 by omega)))
  resultFrame := fun j hj => by
    obtain ⟨a,b,e,f⟩ := h.lin
    exact h2q3ctjDivisor_protected h _ (by push_cast; omega) (Or.inl (by
      exact_mod_cast (show R+c+j < P+c+6 by omega)))
  sourceFrame := fun j hj => by
    obtain ⟨s1,s2⟩ := h2q3ctj_src_arena h j
    obtain ⟨a,b,e,f⟩ := h.lin
    exact h2q3ctjDivisor_protected h _ (by omega) (Or.inr (by exact_mod_cast (show P+c+6+bits ≤ _ by omega)))
  sourceOutsideState := fun j hj => by
    obtain ⟨s1,s2⟩ := h2q3ctj_src_arena h j
    obtain ⟨a,b,e,f⟩ := h.lin
    right; exact_mod_cast (show 65+12 ≤ _ by omega)
  sourceOutsideResults := fun j hj => by
    obtain ⟨s1,s2⟩ := h2q3ctj_src_arena h j
    obtain ⟨a,b,e,f⟩ := h.lin
    right; exact_mod_cast (show R+c+c ≤ _ by omega)
  sourceWord := fun j hj => by
    obtain ⟨s1,s2⟩ := h2q3ctj_src_arena h j
    exact_mod_cast s2
  valueBits := h.val
  scaledWord := fun j hj => by
    have hv := h.val j hj
    rw [Int.natAbs_mul]
    simp only [Int.natAbs_natCast]
    rcases h.div with h0 | h1
    · subst h0
      have : (h2q3ctjVal act hP d A B ru cv j).natAbs = 0 := by simpa using hv
      rw [this]; simp
    · have : h2q3ctjDiv act d*(h2q3ctjVal act hP d A B ru cv j).natAbs < 2^(w-1) :=
        lt_of_le_of_lt (Nat.mul_le_mul_left _ hv.le) h1
      exact_mod_cast this

theorem h2q3ctjBatch_caller (h : H2Q3CTJOk act hP w d c R stage ofs P bits A B ru cv tgt) (z : ℤ)
    (hz : z = 64 ∨ (77 ≤ z ∧ z < 128) ∨ ((stage : ℤ) ≤ z ∧ z < ((P+c+6 : ℕ) : ℤ))) :
    (h2q3ctjBatch h).RuntimeCallerCell (P+c+6+bits) z := by
  obtain ⟨a,b,e,f⟩ := h.lin
  have hS : (128 : ℤ) ≤ (R : ℤ) := by exact_mod_cast a
  have hS2 : ((R+c : ℕ) : ℤ)+(c : ℤ) ≤ (stage : ℤ) := by exact_mod_cast (show R+c+c ≤ stage by omega)
  have hS3 : (stage : ℤ) ≤ ((P+c+6 : ℕ) : ℤ) := by exact_mod_cast (show stage ≤ P+c+6 by omega)
  have hS4 : ((P+c+6 : ℕ) : ℤ) ≤ ((P+c+6+bits : ℕ) : ℤ) := by exact_mod_cast (show P+c+6 ≤ P+c+6+bits by omega)
  have hS5 : (R : ℤ)+(c : ℤ) ≤ ((R+c : ℕ) : ℤ) := by push_cast; omega
  have hT : z < ((P+c+6 : ℕ) : ℤ) := by omega
  refine ⟨by omega,by omega,h2q3ctjDivisor_protected h z (by omega) (Or.inl hT),by omega,?_,?_⟩
  · change z < (R : ℤ) ∨ (R : ℤ)+(c : ℤ) ≤ z
    omega
  · change z < ((R+c : ℕ) : ℤ) ∨ ((R+c : ℕ) : ℤ)+(c : ℤ) ≤ z
    omega

/-- The scatter: descriptor at `P+c`, base `stage`, ids at `P`, requests the targets. -/
def h2q3ctjScatter (h : H2Q3CTJOk act hP w d c R stage ofs P bits A B ru cv tgt) :
    SelectorTileRuntimeScatter (h2q3ctjBatch h) (P+c+6+bits) (P : ℤ) (fun i => (tgt i : ℤ)) where
  desc := ((P+c : ℕ) : ℤ)
  base := stage
  mailbox := h2q3ctjBatch_caller h 64 (Or.inl rfl)
  descriptor := fun k hk => by
    obtain ⟨a,b,e,f⟩ := h.lin
    exact h2q3ctjBatch_caller h _ (Or.inr (Or.inr ⟨by
      exact_mod_cast (show stage ≤ P+c+k by omega),by exact_mod_cast (show P+c+k < P+c+6 by omega)⟩))
  idsProtected := fun k hk => by
    obtain ⟨a,b,e,f⟩ := h.lin
    change k < c at hk
    exact h2q3ctjBatch_caller h _ (Or.inr (Or.inr ⟨by
      exact_mod_cast (show stage ≤ P+k by omega),by exact_mod_cast (show P+k < P+c+6 by omega)⟩))
  targetProtected := fun k hk => by
    obtain ⟨a,b,e,f⟩ := h.lin
    change k < c at hk
    have := h.tgtLt k hk
    exact h2q3ctjBatch_caller h _ (Or.inr (Or.inr ⟨by omega,by
      exact_mod_cast (show stage+tgt k < P+c+6 by omega)⟩))
  apartIds := fun k hk => Or.inl (by
    obtain ⟨a,b,e,f⟩ := h.lin
    change k < c at hk
    have := h.tgtLt k hk
    change (stage : ℤ)+(tgt k : ℤ) < (P : ℤ)
    omega)

/-- The left packed input: the trace read words of `A`. -/
def h2q3ctjInL (st d : ℕ) (A B : ℕ → ℕ → ℤ) (a : ℕ) : ℤ :=
  if hh : (h2q3ctjArena act st d).leftInput ≤ a ∧
      a-(h2q3ctjArena act st d).leftInput < ((h2q3ctjArena act st d).leftWidth)^d then
    selectorTraceReadMatrices (h2q3ctjMA act d A) (h2q3ctjMB act d B)
      (Sum.inl (finFunctionFinEquiv.symm ⟨a-(h2q3ctjArena act st d).leftInput,hh.2⟩))
  else 0

/-- The right packed input: the trace read words of `B`. -/
def h2q3ctjInR (st d : ℕ) (A B : ℕ → ℕ → ℤ) (a : ℕ) : ℤ :=
  if hh : (h2q3ctjArena act st d).rightInput ≤ a ∧
      a-(h2q3ctjArena act st d).rightInput < ((h2q3ctjArena act st d).rightWidth)^d then
    selectorTraceReadMatrices (h2q3ctjMA act d A) (h2q3ctjMB act d B)
      (Sum.inr (finFunctionFinEquiv.symm ⟨a-(h2q3ctjArena act st d).rightInput,hh.2⟩))
  else 0

theorem h2q3ctj_fits (h : H2Q3CTJOk act hP w d c R stage ofs P bits A B ru cv tgt) :
    (h2q3ctjArena act (P+c+6+bits) d).Fits w :=
  ⟨h.w3,by obtain ⟨a,b,e,f⟩ := h.lin; change 46 ≤ P+c+6+bits; omega,
    hP.rows,hP.inner,hP.cols,hP.rank,h.top⟩

/-- The placed job. -/
def h2q3ctjJob (h : H2Q3CTJOk act hP w d c R stage ofs P bits A B ru cv tgt) : SelectorTileScheduledJob w where
  p := h2q3ctjArena act (P+c+6+bits) d
  h := h2q3ctj_fits h
  F := act.formula
  d := h2q3ctjDivisor h
  b := h2q3ctjBatch h
  inputL := h2q3ctjInL (P+c+6+bits) d A B
  inputR := h2q3ctjInR (P+c+6+bits) d A B
  A := h2q3ctjMA act d A
  B := h2q3ctjMB act d B
  rows := h2q3ctjRow act hP d ru
  cols := h2q3ctjCol act hP d cv
  ids := P
  offsets := ofs
  tile := 0
  request := fun i => (tgt i : ℤ)
  offset := fun t => (h2q3ctjSrc act hP (P+c+6+bits) d ru cv t : ℤ)
  state := rfl
  reqEnd := by
    obtain ⟨a,b,e,f⟩ := h.lin
    change (R : ℤ)+(c : ℤ) ≤ ((P+c+6+bits : ℕ) : ℤ)
    exact_mod_cast (show R+c ≤ P+c+6+bits by omega)
  arenaLower := by
    obtain ⟨a,b,e,f⟩ := h.lin
    change 81 ≤ P+c+6+bits; omega
  idsLower := by obtain ⟨a,b,e,f⟩ := h.lin; exact_mod_cast (show 81 ≤ P by omega)
  idsEnd := by
    obtain ⟨h1,h2⟩ := h.endN
    change (P : ℤ)+(c : ℤ) < _
    exact_mod_cast (show P+c < 2^(w-1) by omega)
  idsApart := Or.inr (by
    obtain ⟨a,b,e,f⟩ := h.lin
    change (R : ℤ)+(c : ℤ) ≤ P; exact_mod_cast (show R+c ≤ P by omega))
  offsetsAddr := fun j hj => by
    obtain ⟨a,b,e,f⟩ := h.lin
    obtain ⟨h1,h2⟩ := h.endN
    change j < c at hj
    have := h.tgtLt j hj
    refine ⟨by exact_mod_cast (show 81 ≤ ofs+tgt j by omega),
      by exact_mod_cast (show ofs+tgt j < 2^(w-1) by omega),Or.inr ?_⟩
    change (R : ℤ)+(c : ℤ) ≤ (ofs : ℤ)+(tgt j : ℤ)
    exact_mod_cast (show R+c ≤ ofs+tgt j by omega)
  gatherSource := fun j hj => by simp [h2q3ctjBatch]
  scale := by
    change ((h2q3ctjDiv act d : ℕ) : ℤ) = act.formula.scale^d
    unfold h2q3ctjDiv
    push_cast
    rw [Int.toNat_of_nonneg act.formula.scale_pos.le]
  source := fun a ha => rfl
  value := fun a ha => rfl
  packL := fun x => by
    simp only [h2q3ctjInL]
    rw [dite_cond_eq_true (eq_true ⟨Nat.le_add_right _ _,by rw [Nat.add_sub_cancel_left]; exact (finFunctionFinEquiv x).isLt⟩)]
    congr 2
    apply finFunctionFinEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact Fin.ext (Nat.add_sub_cancel_left _ _)
  packR := fun x => by
    simp only [h2q3ctjInR]
    rw [dite_cond_eq_true (eq_true ⟨Nat.le_add_right _ _,by rw [Nat.add_sub_cancel_left]; exact (finFunctionFinEquiv x).isLt⟩)]
    congr 2
    apply finFunctionFinEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact Fin.ext (Nat.add_sub_cancel_left _ _)
  scatter := h2q3ctjScatter h
  scatterLower := by
    obtain ⟨a,b,e,f⟩ := h.lin
    change (81 : ℤ) ≤ ((P+c : ℕ) : ℤ); exact_mod_cast (show 81 ≤ P+c by omega)
  controls := fun z h1 h2 => h2q3ctjBatch_caller h z (Or.inr (Or.inl ⟨h1,by omega⟩))
  targetsApart := fun j hj => Or.inr (by
    obtain ⟨a,b,e,f⟩ := h.lin
    change (80 : ℤ) < (stage : ℤ)+(tgt j : ℤ)
    have : (80 : ℤ) < (stage : ℤ) := by exact_mod_cast (show 80 < stage by omega)
    omega)

end Build

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrTilesJobMath` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs` tiles: arithmetic of the placed jobs (digits, trace addresses, values)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open scoped Matrix

noncomputable section

theorem h2q3ctj_digit (a R d s : ℕ) (hs : s < d) : a%R^d/R^s%R = a/R^s%R := by
  obtain ⟨e,rfl⟩ : ∃ e, d = s+1+e := ⟨d-s-1,by omega⟩
  have hp : R^(s+1+e) = R^s*(R*R^e) := by ring
  rw [hp,Nat.mod_mul_right_div_self,Nat.mod_mul_right_mod]

theorem h2q3ctj_src_eq (act : SelectorArenaMenuAction) (hP : H2Q3CTJPos act) (st d : ℕ)
    (ru cv : ℕ → ℕ) (t : ℕ) :
    h2q3ctjSrc act hP st d ru cv t = (h2q3ctjArena act st d).outputWork+
      selectorTraceOffset (act.rows*act.cols) act.rank d+
      h2q3cjOIdx act.rows act.cols d (ru t) (cv t) := by
  unfold h2q3ctjSrc selectorTraceAddress h2q3cjOIdx
  congr 1
  rw [finFunctionFinEquiv_apply,← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [finProdFinEquiv_apply_val]
  unfold h2q3ctjRow h2q3ctjCol
  rw [finFunctionFinEquiv_symm_apply_val,finFunctionFinEquiv_symm_apply_val]
  simp only
  rw [h2q3ctj_digit _ _ _ _ s.2,h2q3ctj_digit _ _ _ _ s.2]
  ring

theorem h2q3ctj_mul_eq (act : SelectorArenaMenuAction) (d : ℕ) (A B : ℕ → ℕ → ℤ)
    (u : Fin d → Fin act.rows) (v : Fin d → Fin act.cols) :
    (h2q3ctjMA act d A*h2q3ctjMB act d B) u v =
      ∑ c ∈ Finset.range (act.inner^d), A (finFunctionFinEquiv u).val c*B c (finFunctionFinEquiv v).val := by
  rw [Matrix.mul_apply]
  unfold h2q3ctjMA h2q3ctjMB
  rw [← Fin.sum_univ_eq_sum_range (fun c => A (finFunctionFinEquiv u).val c*B c (finFunctionFinEquiv v).val)
    (act.inner^d)]
  exact Fintype.sum_equiv finFunctionFinEquiv _ _ (fun c => rfl)

theorem h2q3ctj_row_val (act : SelectorArenaMenuAction) (hP : H2Q3CTJPos act) (d : ℕ) (ru : ℕ → ℕ)
    (t : ℕ) : (finFunctionFinEquiv (h2q3ctjRow act hP d ru t)).val = ru t%act.rows^d := by
  unfold h2q3ctjRow
  exact congrArg Fin.val (finFunctionFinEquiv.apply_symm_apply _)

theorem h2q3ctj_col_val (act : SelectorArenaMenuAction) (hP : H2Q3CTJPos act) (d : ℕ) (cv : ℕ → ℕ)
    (t : ℕ) : (finFunctionFinEquiv (h2q3ctjCol act hP d cv t)).val = cv t%act.cols^d := by
  unfold h2q3ctjCol
  exact congrArg Fin.val (finFunctionFinEquiv.apply_symm_apply _)

theorem h2q3ctj_div_lt (D w : ℕ) (hD : 0 < D) (hw : Nat.log 2 D+2 ≤ w) :
    D*2^(w-2-Nat.log 2 D) < 2^(w-1) := by
  have h1 : D < 2^(Nat.log 2 D+1) := Nat.lt_pow_succ_log_self (by norm_num) D
  calc D*2^(w-2-Nat.log 2 D) < 2^(Nat.log 2 D+1)*2^(w-2-Nat.log 2 D) :=
        Nat.mul_lt_mul_of_pos_right h1 (by positivity)
    _ = 2^(w-1) := by rw [← pow_add]; congr 1; omega

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrTilesJobMain` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs` tiles: the placed job `j`

`h2q3ctj_one`: the job `h2q3ctjJob` of the entry's action, from JC and the arithmetic facts
`H2Q3CTCtx`, satisfies `H2Q3CTJobAt`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open scoped Matrix

noncomputable section

theorem h2q3ctj_tile_pos (M : H2MMenu) (a : SelectorArenaMenuAction) (ha : a ∈ M.tiles) :
    H2Q3CTJPos a := by
  obtain ⟨h1, h2, h3⟩ := h2q3ctb_tile_pos M a ha
  obtain ⟨hl, hg⟩ := List.forall₂_iff_get.mp M.hTiles
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  have h := hg i (by omega) hi
  obtain ⟨e1, e2, e3, e4, -, -⟩ := h
  have hL := (M.entries.get ⟨i, by omega⟩).base.hLeft
  have : 0 < M.tiles[i].rows*M.tiles[i].inner := Nat.mul_pos h1 (by omega)
  simp only [List.get_eq_getElem] at e1 e2 e4
  refine ⟨h1, by omega, h2, ?_⟩
  rw [e1, e2] at this
  rw [e4]
  exact lt_of_lt_of_le this hL

section One

variable {W : ℕ} {M : H2MMenu} {ps : PlanStage} {lim : Limits} {x : OracleInst}
  [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem : ℕ → ℤ} {live : Set ℤ} {r fr : ℕ}
  {I : H2Q3CIn x hp} {rr frr jp lt zt spc : ℕ}

theorem h2q3ctj_cell_lt (hI : I.At M ps lim hn source plan b hb mem live rr frr)
    (q : Fin I.ng × ℕ × ℕ) (i : ℕ) (hi : i < (h2q3cjIdx I M q).length) :
    h2q3cjCellOf I M q i < (h2q3cjF I).length := by
  obtain ⟨t, -, ht, -, hcell, -⟩ := h2q3ctc_inc I M q i hi
  rw [hcell]
  exact (h2q3ctc_zl I _ (h2q3ctc_pos_lt I q.1 t ht)).1

theorem h2q3ctj_one (hAt : H2Q3CJCAt W M ps lim x hp hn source plan b hb mem live r fr I rr frr jp lt zt spc)
    (hC : H2Q3CTCtx I M (h2q3cjW W x) lim mem) (j : ℕ) (hj : j < (h2q3cjJobs I M).length) :
    ∃ J : SelectorTileScheduledJob (h2q3cjW W x),
      H2Q3CTJobAt I M (h2q3cjW W x) mem j (h2q3cjJobs I M)[j] J := by
  classical
  have hI : I.At M ps lim hn source plan b hb mem live rr frr := hAt.2.2.2.2.1
  obtain ⟨h12, -, -, hhi, hmenu⟩ := hC
  obtain ⟨⟨a, ha⟩, hlog, hval, -, -⟩ := hmenu.2 j hj
  obtain ⟨q, hq⟩ : ∃ q, q = (h2q3cjJobs I M)[j] := ⟨_, rfl⟩
  rw [← hq] at ha hlog hval ⊢
  have hjS : j < (h2q3cjShapes I M).length := by simpa [h2q3cjShapes] using hj
  have hSj : (h2q3cjShapes I M)[j] = ⟨h2q3cjEntry I M q.1, h2q3cjDepth I M q.1, h2q3cjCnt I M q⟩ := by
    simp [h2q3cjShapes, hq]
  have ha' : M.tiles[h2q3cjEntry I M q.1]? = some a := ha
  have hP := h2q3ctj_tile_pos M a (List.mem_of_getElem? ha')
  generalize hw : h2q3cjW W x = w at *
  set S := h2q3cjShapes I M with hS
  have hjS' : j < S.length := hjS
  set e := h2q3cjEntry I M q.1 with he
  set d := h2q3cjDepth I M q.1 with hd
  have hrowsE : h2q3cjRows M e = a.rows := by unfold h2q3cjRows; rw [ha']; rfl
  have hinnE : h2q3cjInner M e = a.inner := by unfold h2q3cjInner; rw [ha']; rfl
  have hcolsE : h2q3cjCols M e = a.cols := by unfold h2q3cjCols; rw [ha']; rfl
  have hrankE : h2q3cjRank M e = a.rank := by unfold h2q3cjRank; rw [ha']; rfl
  have hdivE : h2q3cjDiv M e d = h2q3ctjDiv a d := by
    unfold h2q3cjDiv h2q3cjScale h2q3ctjDiv; rw [ha']; rfl
  have hArena : ∀ st, h2q3cjArena M st e d = h2q3ctjArena a st d := by
    intro st; simp only [h2q3cjArena, h2q3ctjArena, hrowsE, hinnE, hcolsE, hrankE]
  have hR : h2q3cjR I M q.1 = a.rows^d := by unfold h2q3cjR; rw [hrowsE]
  have hCc : h2q3cjC I M q.1 = a.cols^d := by unfold h2q3cjC; rw [hcolsE]
  obtain ⟨hr128, hrs⟩ := h2q3ctjl_req S j hjS'
  obtain ⟨hsb, hbp, hbwp, hphi⟩ := h2q3ctjl_chain M w S j hjS'
  rw [hSj] at hrs hphi
  simp only at hrs hphi
  have hwidth : h2q3cjWidth S = (h2q3cjF I).length := by
    exact h2q3ctb_cnt_sum I M (h2q3ctb_row_lt I hI) (h2q3ctb_job_lt I hI)
  obtain ⟨ru, hru⟩ : ∃ ru : ℕ → ℕ, ru = fun t => ((h2q3cjInc I M q t).map fun p => p.2 % h2q3cjR I M q.1).getD 0 :=
    ⟨_, rfl⟩
  obtain ⟨cv, hcv⟩ : ∃ cv : ℕ → ℕ, cv = fun t => ((h2q3cjInc I M q t).map fun p => I.D.job p.1 % h2q3cjC I M q.1).getD 0 :=
    ⟨_, rfl⟩
  have hOk : H2Q3CTJOk a hP w d (h2q3cjCnt I M q) (h2q3cjReq S j) (h2q3cjStage S) (h2q3cjBank S)
      (h2q3cjP M w S j) (h2q3cjBits M w e d) (h2q3ctA I M q) (h2q3ctB I M mem q) ru cv
      (h2q3cjCellOf I M q) := by
    have hblk : h2q3cjBlk M w ⟨e,d,h2q3cjCnt I M q⟩ =
        h2q3cjCnt I M q+6+h2q3cjBits M w e d+((h2q3ctjArena a 0 d).endAddress+1) := by
      unfold h2q3cjBlk h2q3cjSpan; rw [hArena]
    have hRpos := h2q3ctb_R_pos I M q.1
    refine ⟨by omega, hr128, hrs, hsb, hbp, ?_, ?_, ?_, ?_⟩
    · intro i hi
      have hlt := h2q3ctj_cell_lt hI q i hi
      omega
    · rw [h2q3ctj_arena_end]
      have h5 : h2q3cjP M w S j+h2q3cjCnt I M q+6+h2q3cjBits M w e d+(h2q3ctjArena a 0 d).endAddress <
          2^(w-1) := by
        rw [hblk] at hphi
        omega
      exact_mod_cast h5
    · right
      have h6 := h2q3ctj_div_lt (h2q3ctjDiv a d) w (h2q3ctjDiv_pos a d) (by rw [← hdivE]; exact hlog)
      have : h2q3cjBits M w e d = w-2-Nat.log 2 (h2q3ctjDiv a d) := by
        unfold h2q3cjBits; rw [hdivE]
      rw [this]; exact h6
    · intro t ht
      obtain ⟨t', -, ht', hinc, -⟩ := h2q3ctc_inc I M q t ht
      have hru' : ru t = (I.il q.1)[t'].2 % h2q3cjR I M q.1 := by simp [hru, hinc]
      have hcv' : cv t = I.D.job (I.il q.1)[t'].1 % h2q3cjC I M q.1 := by simp [hcv, hinc]
      unfold h2q3ctjVal
      rw [h2q3ctj_mul_eq, h2q3ctj_row_val, h2q3ctj_col_val, hru', hcv', hR, hCc, Nat.mod_mod, Nat.mod_mod]
      have hCpos := h2q3ctb_C_pos I M q.1
      rw [← hR, ← hCc]
      have := hval ((I.il q.1)[t'].2 % h2q3cjR I M q.1) (Nat.mod_lt _ hRpos)
        (I.D.job (I.il q.1)[t'].1 % h2q3cjC I M q.1) (Nat.mod_lt _ hCpos)
      simp only [h2q3ctSh] at this
      rw [show h2q3cjInner M (h2q3cjEntry I M q.1) = a.inner from hinnE] at this
      exact this
  refine ⟨h2q3ctjJob hOk, ?_⟩
  refine ⟨(hArena _).symm, ⟨a, ha', rfl, rfl⟩, rfl, hdivE.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, ?_, fun u c => rfl, fun c v => rfl⟩
  intro i hi
  obtain ⟨t, -, ht, hinc, hcell, -⟩ := h2q3ctc_inc I M q i hi
  have hru' : ru i = (I.il q.1)[t].2 % h2q3cjR I M q.1 := by simp [hru, hinc]
  have hcv' : cv i = I.D.job (I.il q.1)[t].1 % h2q3cjC I M q.1 := by simp [hcv, hinc]
  refine ⟨rfl, _, hinc, ?_, ?_, ?_⟩
  · show ((h2q3ctjSrc a hP (h2q3cjP M w S j+h2q3cjCnt I M q+6+h2q3cjBits M w e d) d ru cv i : ℕ) : ℤ) = _
    rw [h2q3ctj_src_eq, hru', hcv']
    unfold h2q3cjOffW
    have hN : (h2q3ctjArena a (h2q3cjP M w S j+h2q3cjCnt I M q+6+h2q3cjBits M w e d) d).outputWork+
        selectorTraceOffset (a.rows*a.cols) a.rank d+
        h2q3cjOIdx a.rows a.cols d ((I.il q.1)[t].2 % h2q3cjR I M q.1)
          (I.D.job (I.il q.1)[t].1 % h2q3cjC I M q.1) =
        (h2q3cjArena M (h2q3cjP M w S j+h2q3cjCnt I M q+6+h2q3cjBits M w e d) e d).outputWork+
        selectorTraceOffset (h2q3cjRows M e*h2q3cjCols M e) (h2q3cjRank M e) d+
        h2q3cjOIdx (h2q3cjRows M e) (h2q3cjCols M e) d ((I.il q.1)[t].2 % h2q3cjR I M q.1)
          (I.D.job (I.il q.1)[t].1 % h2q3cjC I M q.1) := by
      rw [hArena, hrowsE, hcolsE, hrankE]
    exact_mod_cast hN
  · show (finFunctionFinEquiv (h2q3ctjRow a hP d ru i)).val = _
    rw [h2q3ctj_row_val, hru', hR, Nat.mod_mod]
  · show (finFunctionFinEquiv (h2q3ctjCol a hP d cv i)).val = _
    rw [h2q3ctj_col_val, hcv', hCc, Nat.mod_mod]

end One

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrTilesJob` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs` tiles: `h2q3ct_job`

The placed jobs, from `h2q3ctj_one` (one job per index below the plan length).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- A trivial `1×1×1` formula, for the junk job. -/
def h2q3ctjTrivialF : ScaledIntegerSelectorFormula 1 1 1 1 where
  formula := ⟨fun _ _ => 1, fun _ _ => 1, fun _ _ => 1⟩
  scale := 1
  scale_pos := by norm_num
  coeff := by decide

def h2q3ctjTrivial : SelectorArenaMenuAction := ⟨1,1,1,1,h2q3ctjTrivialF⟩

theorem h2q3ctjTrivial_pos : H2Q3CTJPos h2q3ctjTrivial := ⟨by decide, by decide, by decide, by decide⟩

/-- The junk job (every `j ≥ total`). -/
theorem h2q3ctj_junk {w : ℕ} (hw : 12 ≤ w) : Nonempty (SelectorTileScheduledJob w) := by
  have hE : (h2q3ctjArena h2q3ctjTrivial (128+0+6+0) 0).endAddress = 260 := by decide
  have h2 : 2^11 ≤ 2^(w-1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hOk : H2Q3CTJOk h2q3ctjTrivial h2q3ctjTrivial_pos w 0 0 128 128 128 128 0
      (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) := by
    refine ⟨by omega, le_rfl, by omega, le_rfl, le_rfl, fun i hi => by omega, ?_, Or.inl rfl,
      fun t ht => by omega⟩
    rw [hE]
    have : (260 : ℕ) < 2^(w-1) := by omega
    exact_mod_cast this
  exact ⟨h2q3ctjJob hOk⟩

/-- (job) -/
theorem h2q3ct_job_done : type_of% @h2q3ct_job := by
  intro W M ps lim x _ hp hn source plan b hb mem live r fr I rr frr jp lt zt spc h hC
  classical
  have hex : ∀ j, ∃ J : SelectorTileScheduledJob (h2q3cjW W x), ∀ hj : j < (h2q3cjJobs I M).length,
      H2Q3CTJobAt I M (h2q3cjW W x) mem j (h2q3cjJobs I M)[j] J := by
    intro j
    by_cases hj : j < (h2q3cjJobs I M).length
    · obtain ⟨J, hJ⟩ := h2q3ctj_one h hC j hj
      exact ⟨J, fun _ => hJ⟩
    · exact ⟨(h2q3ctj_junk hC.1).some, fun h => absurd h hj⟩
  choose jobs hjobs using hex
  exact ⟨jobs, hjobs⟩

#print axioms h2q3ct_job_done

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrTilesUCells` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs` tiles: the cells and words of one placed job

A job `J` whose fields are those of the raw layout (`h2q3ctuOk`: ids `P`, scatter descriptor
`P+c`, division table `P+c+6`, arena at `P+c+6+bits`, requests `Rq`, results `Rq+c`, offsets bank
`bank`, tile `0`, scatter base `stage`, requests the compact cells `cell i`). Every read, prepared,
descriptor, data and job cell is in the descriptor row, in `[P, P+c+6)`, a bank cell
`bank+cell i`, the batch arrays or the arena; the descriptor and spec words are signed.
(As `FrontierL2_Build_EmitTilesCells`, for a job given by its fields.)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem h2q3ctu_chain (p : SelectorTileArena) :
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

theorem h2q3ctu_traceOffset_le (a b n : ℕ) : selectorTraceOffset a b n ≤ selectorTraceSpace a b n := by
  cases n with
  | zero => simp [selectorTraceOffset]
  | succ n => simp only [selectorTraceOffset,selectorTraceSpace]; omega

set_option maxHeartbeats 2000000 in
/-- Every packed metadata word lies in `[-end, end]` (as `l2et_meta_bound`). -/
theorem h2q3ctu_meta_bound {w : ℕ} (p : SelectorTileArena) (h : p.Fits w) :
    ∀ z ∈ p.packedMetadata h, -(p.endAddress : ℤ) ≤ z ∧ z ≤ p.endAddress := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩ := h2q3ctu_chain p
  have eL : (p.leftPhase h).outputStart ≤ p.rightWork := by
    change p.leftWork+selectorTraceOffset p.rank p.leftWidth p.depth ≤
      p.leftWork+selectorTraceSpace p.rank p.leftWidth p.depth
    have := h2q3ctu_traceOffset_le p.rank p.leftWidth p.depth; omega
  have eR : (p.rightPhase h).outputStart ≤ p.products := by
    change p.rightWork+selectorTraceOffset p.rank p.rightWidth p.depth ≤
      p.rightWork+selectorTraceSpace p.rank p.rightWidth p.depth
    have := h2q3ctu_traceOffset_le p.rank p.rightWidth p.depth; omega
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

/-- The shape scalars of a fitting arena are below its end. -/
theorem h2q3ctu_shape_le {w : ℕ} (p : SelectorTileArena) (h : p.Fits w) :
    p.depth ≤ p.endAddress ∧ p.rows ≤ p.endAddress ∧ p.inner ≤ p.endAddress ∧
      p.cols ≤ p.endAddress ∧ p.rank ≤ p.endAddress ∧ p.start ≤ p.endAddress := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩ := h2q3ctu_chain p
  have hWid : p.leftWidth+p.rightWidth+p.outWidth+p.rank ≤ p.endAddress := by
    unfold SelectorTileArena.endAddress; omega
  have hDep : p.depth ≤ p.space := by unfold SelectorTileArena.space; omega
  have e1 : p.rows ≤ p.leftWidth := Nat.le_mul_of_pos_right _ h.inner
  have e2 : p.inner ≤ p.rightWidth := Nat.le_mul_of_pos_right _ h.cols
  have e3 : p.cols ≤ p.rightWidth := Nat.le_mul_of_pos_left _ h.inner
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩

/-- The fields of a job placed by the raw layout. -/
structure h2q3ctuOk {w : ℕ} (J : SelectorTileScheduledJob w) (P c bits Rq bank stage : ℕ)
    (cell : ℕ → ℕ) : Prop where
  st : J.p.start = P+c+6+bits
  tab : J.d.table = ((P+c+6 : ℕ) : ℤ)
  bits : J.d.bits = bits
  req : J.b.requests = (Rq : ℤ)
  res : J.b.results = ((Rq+c : ℕ) : ℤ)
  cnt : J.b.count = c
  ids : J.ids = (P : ℤ)
  ofs : J.offsets = (bank : ℤ)
  tile : J.tile = 0
  desc : J.scatter.desc = ((P+c : ℕ) : ℤ)
  sbase : J.scatter.base = (stage : ℤ)
  rq : ∀ i < c, J.request i = (cell i : ℤ)

section Cells

variable {w : ℕ} {J : SelectorTileScheduledJob w} {P c bits Rq bank stage : ℕ} {cell : ℕ → ℕ}

theorem h2q3ctu_rowWords_length : J.rowWords.length = 11 := by
  simp [SelectorTileScheduledJob.rowWords]

theorem h2q3ctu_scatterWords_length : J.scatterWords.length = 6 := by
  simp [SelectorTileScheduledJob.scatterWords]

/-- The gather source of a row is in the output trace of the arena. -/
theorem h2q3ctu_source (i : ℕ) (hi : i < J.b.count) :
    J.p.outputWork ≤ J.b.source i ∧ J.b.source i < J.p.endAddress := by
  have hs := J.source i hi
  have hm := selectorTraceAddress_mem (J.p.rows*J.p.cols) J.p.rank J.p.depth J.p.outputWork
    (finFunctionFinEquiv (fun s => finProdFinEquiv (J.rows i s,J.cols i s)))
  have hE : J.p.outputWork+selectorTraceSpace (J.p.rows*J.p.cols) J.p.rank J.p.depth ≤
      J.p.endAddress := by
    obtain ⟨-,-,-,-,-,-,-,-,-,-,h10,h11,h12,h13,h14,h15⟩ := h2q3ctu_chain J.p
    have : J.p.power = J.p.outputWork+selectorTraceSpace (J.p.rows*J.p.cols) J.p.rank J.p.depth := rfl
    omega
  rw [hs]
  exact ⟨by exact_mod_cast hm.1,by exact_mod_cast (show _ < J.p.endAddress by omega)⟩

theorem h2q3ctu_offset (H : h2q3ctuOk J P c bits Rq bank stage cell) (i : ℕ) (hi : i < c) :
    J.offset i = J.b.source i := by
  have := J.gatherSource i (by rw [H.cnt]; exact hi)
  rw [this, H.tile, zero_add]

/-- Read cells of the placed job. -/
theorem h2q3ctu_readCell (H : h2q3ctuOk J P c bits Rq bank stage cell) (row z : ℤ)
    (hz : J.ReadCell row z) :
    (row ≤ z ∧ z < row+11) ∨ ((P : ℤ) ≤ z ∧ z < (P : ℤ)+c+6) ∨
      (∃ i < c, z = (bank : ℤ)+(cell i : ℤ)) ∨ ((J.p.start : ℤ) ≤ z ∧ z < J.p.leftWork) := by
  obtain ⟨hMeta,hL,hR,hO,hIL,hIR⟩ := J.p.prepared_input_ranges J.h
  have hA (x : ℕ) (hx : J.p.start ≤ x ∧ x < J.p.leftWork) :
      (J.p.start : ℤ) ≤ (x : ℤ) ∧ (x : ℤ) < (J.p.leftWork : ℤ) :=
    ⟨by exact_mod_cast hx.1,by exact_mod_cast hx.2⟩
  cases hz with
  | descriptor i =>
    have hi : i.val < 11 := i.isLt.trans_le h2q3ctu_rowWords_length.le
    left; omega
  | metadata i => right; right; right; have := hA _ (hMeta i); push_cast at this ⊢; exact this
  | coefL i j => right; right; right; have := hA _ (hL i j); push_cast at this ⊢; exact this
  | coefR i j => right; right; right; have := hA _ (hR i j); push_cast at this ⊢; exact this
  | coefO i j => right; right; right; have := hA _ (hO i j); push_cast at this ⊢; exact this
  | inputL x hx => right; right; right; exact hA x (hIL x hx)
  | inputR x hx => right; right; right; exact hA x (hIR x hx)
  | ids j hj =>
    rw [H.cnt] at hj
    right; left; rw [H.ids]; omega
  | offsets j hj =>
    rw [H.cnt] at hj
    right; right; left; exact ⟨j,hj,by rw [H.ofs,H.rq j hj]⟩
  | scatter k =>
    have := k.isLt
    right; left; rw [H.desc]; push_cast; omega

/-- Prepared cells of the placed job. -/
theorem h2q3ctu_prepCell (H : h2q3ctuOk J P c bits Rq bank stage cell) (row z : ℕ)
    (hz : z ∈ h2PreparedCells J row) :
    (row ≤ z ∧ z < row+11) ∨ (P ≤ z ∧ z < P+c+6) ∨ (∃ i < c, z = bank+cell i) ∨
      (J.p.start ≤ z ∧ z < J.p.leftWork) := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,-⟩ := h2q3ctu_chain J.p
  have hML := J.p.packedMetadata_length J.h
  have hCE := J.p.coefficientWords_end J.F
  have hMS : J.p.leftInput = J.p.metadata.start+51 := rfl
  have hRI : J.p.rightInput = J.p.leftInput+J.p.leftWidth^J.p.depth := rfl
  have hLW : J.p.leftWork = J.p.rightInput+J.p.rightWidth^J.p.depth := rfl
  have hdesc : J.scatter.desc.toNat = P+c := by rw [H.desc]; simp
  simp only [h2PreparedCells,Set.mem_union,Set.mem_ofPred_eq,hML,h2q3ctu_rowWords_length,hdesc,
    h2q3ctu_scatterWords_length] at hz
  rcases hz with ((((((hz|hz)|hz)|hz)|hz)|hz)|hz)
  · left; omega
  · right; right; right; omega
  · right; right; right; omega
  · right; left; omega
  · right; right; right; omega
  · right; right; right; omega
  · obtain ⟨j,hj,hj'|hj'⟩ := hz
    · rw [H.cnt] at hj; rw [H.ids] at hj'
      right; left; omega
    · rw [H.cnt] at hj; rw [H.ofs,H.rq j hj] at hj'
      right; right; left; exact ⟨j,hj,by omega⟩

/-- Descriptor cells of the placed job. -/
theorem h2q3ctu_descCell (H : h2q3ctuOk J P c bits Rq bank stage cell) (row z : ℕ)
    (hz : z ∈ h2QDescCells J row) :
    (row ≤ z ∧ z < row+11) ∨ (P+c ≤ z ∧ z < P+c+6) ∨ (J.p.start ≤ z ∧ z < J.p.leftInput) := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,-⟩ := h2q3ctu_chain J.p
  have hML := J.p.packedMetadata_length J.h
  have hCE := J.p.coefficientWords_end J.F
  have hMS : J.p.leftInput = J.p.metadata.start+51 := rfl
  have hdesc : J.scatter.desc.toNat = P+c := by rw [H.desc]; simp
  simp only [h2QDescCells,Set.mem_union,Set.mem_ofPred_eq,hML,h2q3ctu_rowWords_length,hdesc,
    h2q3ctu_scatterWords_length] at hz
  rcases hz with (((hz|hz)|hz)|hz)
  · left; omega
  · right; right; omega
  · right; right; omega
  · right; left; omega

/-- Data cells of the placed job. -/
theorem h2q3ctu_dataCell (H : h2q3ctuOk J P c bits Rq bank stage cell) (z : ℕ)
    (hz : z ∈ h2QDataCells J) :
    (J.p.leftInput ≤ z ∧ z < J.p.leftWork) ∨ (P ≤ z ∧ z < P+c) ∨ (∃ i < c, z = bank+cell i) := by
  have hRI : J.p.rightInput = J.p.leftInput+J.p.leftWidth^J.p.depth := rfl
  have hLW : J.p.leftWork = J.p.rightInput+J.p.rightWidth^J.p.depth := rfl
  simp only [h2QDataCells,Set.mem_union,Set.mem_ofPred_eq] at hz
  rcases hz with ((hz|hz)|hz)
  · left; omega
  · left; omega
  · obtain ⟨j,hj,hj'|hj'⟩ := hz
    · rw [H.cnt] at hj; rw [H.ids] at hj'
      right; left; omega
    · rw [H.cnt] at hj; rw [H.ofs,H.rq j hj] at hj'
      right; right; exact ⟨j,hj,by omega⟩

/-- The job cells (`h2JobCells` clause) of the placed job. -/
theorem h2q3ctu_jobCell (H : h2q3ctuOk J P c bits Rq bank stage cell) (row z : ℤ)
    (hz : J.ReadCell row z ∨ ((J.p.start : ℤ) ≤ z ∧ z ≤ J.p.endAddress) ∨
      (J.b.state ≤ z ∧ 128 ≤ z ∧ z < J.b.results+J.b.count) ∨
      (J.d.table ≤ z ∧ z < J.d.table+J.d.bits) ∨ (∃ i < J.b.count, z = J.b.source i)) :
    (row ≤ z ∧ z < row+11) ∨ ((128 : ℤ) ≤ z ∧ z < (Rq : ℤ)+2*c) ∨
      (∃ i < c, z = (bank : ℤ)+(cell i : ℤ)) ∨ ((P : ℤ) ≤ z ∧ z ≤ (J.p.endAddress : ℤ)) := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩ := h2q3ctu_chain J.p
  have hst := H.st
  have r5 : (J.p.leftWork : ℤ) ≤ J.p.endAddress := by exact_mod_cast (show J.p.leftWork ≤ J.p.endAddress by omega)
  have r0 : (J.p.start : ℤ) ≤ J.p.endAddress := by exact_mod_cast (show J.p.start ≤ J.p.endAddress by omega)
  have hs' : (J.p.start : ℤ) = (P : ℤ)+c+6+bits := by rw [hst]; push_cast; ring
  rcases hz with hz|hz|hz|hz|hz
  · rcases h2q3ctu_readCell H row z hz with hz|hz|hz|hz
    · left; exact hz
    · right; right; right; omega
    · right; right; left; exact hz
    · right; right; right; omega
  · right; right; right; omega
  · right; left
    rw [J.state,H.res,H.cnt] at hz
    push_cast at hz; omega
  · right; right; right
    rw [H.tab,H.bits] at hz
    push_cast at hz; omega
  · right; right; right
    obtain ⟨i,hi,rfl⟩ := hz
    obtain ⟨s1,s2⟩ := h2q3ctu_source i hi
    have : (J.p.outputWork : ℤ) ≥ J.p.start := by exact_mod_cast (show J.p.start ≤ J.p.outputWork by omega)
    omega

/-- A cell outside the job's batch arrays, below its division table and from `55` on is a caller
cell of the job. -/
theorem h2q3ctu_caller (H : h2q3ctuOk J P c bits Rq bank stage cell) (h128 : 128 ≤ Rq)
    (hRs : Rq+2*c ≤ stage) (hsP : stage ≤ P) (z : ℤ)
    (hz : z = 64 ∨ (77 ≤ z ∧ z < 128) ∨ ((stage : ℤ) ≤ z ∧ z < ((P+c+6 : ℕ) : ℤ))) :
    J.b.RuntimeCallerCell J.p.start z := by
  have hst : (J.p.start : ℤ) = ((P+c+6 : ℕ) : ℤ)+bits := by rw [H.st]; push_cast; ring
  have hS : (128 : ℤ) ≤ (Rq : ℤ) := by exact_mod_cast h128
  have hS2 : (Rq : ℤ)+2*c ≤ (stage : ℤ) := by exact_mod_cast hRs
  have hS3 : (stage : ℤ) ≤ (P : ℤ) := by exact_mod_cast hsP
  have hb0 : (0 : ℤ) ≤ (bits : ℤ) := by positivity
  refine ⟨by omega,by omega,⟨by omega,?_⟩,by omega,?_,?_⟩
  · rw [H.tab]; left; omega
  · rw [H.req,H.cnt]; omega
  · rw [H.res,H.cnt]; push_cast; omega

/-- The descriptor words of the placed job are signed. -/
theorem h2q3ctu_descWords (H : h2q3ctuOk J P c bits Rq bank stage cell)
    (hDiv : (J.d.divisor : ℤ) < (2 : ℤ)^(w-1))
    (hR : Rq+2*c ≤ stage) (hS : stage ≤ bank) (hBk : bank ≤ P) (hCoef : ∀ z ∈ J.p.coefficientWords J.F, h2QSigned w z) :
    ∀ z ∈ h2QDescWords J, h2QSigned w z := by
  have hE : (J.p.endAddress : ℤ) < (2 : ℤ)^(w-1) := J.h.top
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩ := h2q3ctu_chain J.p
  have hms : (J.p.metadata.start : ℤ) ≤ J.p.endAddress := by
    exact_mod_cast (show J.p.metadata.start ≤ J.p.endAddress by omega)
  have hst := H.st
  have hP0 : (0 : ℤ) < (2 : ℤ)^(w-1) := by positivity
  have hEP : ((P : ℕ) : ℤ)+c+6+bits ≤ J.p.endAddress := by
    have := (h2q3ctu_shape_le J.p J.h).2.2.2.2.2
    rw [hst] at this; exact_mod_cast this
  have hDp : (0 : ℤ) < J.d.divisor := by exact_mod_cast J.d.divisorPos
  intro z hz
  simp only [h2QDescWords,List.mem_append] at hz
  rcases hz with ((hz|hz)|hz)|hz
  · simp only [SelectorTileScheduledJob.rowWords,selectorTileBatchRowWords,List.mem_cons,
      List.not_mem_nil,or_false,H.ids,H.ofs,H.tile,H.req,H.res,H.cnt,H.bits,H.tab,H.desc] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      refine ⟨?_,?_⟩ <;> push_cast <;> omega
  · have := h2q3ctu_meta_bound J.p J.h z hz
    exact ⟨by omega,by omega⟩
  · exact hCoef z hz
  · simp only [SelectorTileScheduledJob.scatterWords,List.mem_cons,List.not_mem_nil,or_false,
      H.ids,H.res,H.cnt,H.sbase] at hz
    have hsP : (stage : ℤ) ≤ P := by exact_mod_cast (show stage ≤ P by omega)
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl <;> refine ⟨?_,?_⟩ <;> push_cast <;> omega

end Cells

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrTilesUGlob` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs` tiles: the global raw layout

The order of the raw layout (`lo = 128`): the batch arrays of job `j` in `[Req j, Req j+2c_j)` below
`stage`, the staging window `[stage, base)`, the descriptor table `[base, bank)`, the offsets bank
`[bank, bank+width)`, the job blocks `[P j, P j+blk j)` in reverse job order, `hi`. A placed job
(`H2Q3CTJobAt`) has the fields of `h2q3ctuOk` for its block, and its compact cells are below
`width` and distinct over all jobs.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem h2q3ctu_arena_end (M : H2MMenu) (st e d : ℕ) :
    (h2q3cjArena M st e d).endAddress = st+(h2q3cjArena M 0 e d).endAddress := by
  simp only [SelectorTileArena.endAddress,SelectorTileArena.records,SelectorTileArena.stack,
    SelectorTileArena.offset,SelectorTileArena.space,SelectorTileArena.power,
    SelectorTileArena.outputWork,SelectorTileArena.products,SelectorTileArena.rightWork,
    SelectorTileArena.leftWork,SelectorTileArena.rightInput,SelectorTileArena.leftInput,
    SelectorTileArena.metadata,SelectorTileMetadataLayout.limit,SelectorTileArena.outCoef,
    SelectorTileArena.rightCoef,SelectorTileArena.leftCoef,h2q3cjArena,SelectorTileArena.reserve,
    SelectorTileArena.outWidth,SelectorTileArena.leftWidth,SelectorTileArena.rightWidth]
  omega

theorem h2q3ctu_drop_sum (l : List ℕ) (j : ℕ) (hj : j < l.length) :
    (l.drop j).sum = l[j]+(l.drop (j+1)).sum := by
  rw [List.drop_eq_getElem_cons hj, List.sum_cons]

theorem h2q3ctu_drop_mono (l : List ℕ) {i j : ℕ} (hij : i ≤ j) : (l.drop j).sum ≤ (l.drop i).sum := by
  obtain ⟨k,rfl⟩ : ∃ k, j = i+k := ⟨j-i,by omega⟩
  rw [← List.drop_drop]
  have := List.sum_take_add_sum_drop (l.drop i) k
  omega

theorem h2q3ctu_take_le (l : List ℕ) (j : ℕ) : (l.take j).sum ≤ l.sum := by
  have := List.sum_take_add_sum_drop l j; omega

theorem h2q3ctu_take_succ (l : List ℕ) (j : ℕ) (hj : j < l.length) :
    (l.take (j+1)).sum = (l.take j).sum+l[j] := by
  rw [List.sum_take_succ _ _ hj]

section Glob

variable (M : H2MMenu) (w : ℕ) (S : List H2Q3CJShape)

theorem h2q3ctu_glob :
    h2q3cjStage S = 128+2*h2q3cjWidth S ∧ h2q3cjBase S = h2q3cjStage S+h2q3cjWidth S ∧
    h2q3cjBank S = h2q3cjBase S+11*S.length ∧
    h2q3cjHi M w S = h2q3cjBank S+h2q3cjWidth S+(S.map (h2q3cjBlk M w)).sum := ⟨rfl,rfl,rfl,rfl⟩

theorem h2q3ctu_req (j : ℕ) (hj : j < S.length) :
    128 ≤ h2q3cjReq S j ∧ h2q3cjReq S j+2*S[j].c ≤ h2q3cjStage S := by
  have e := h2q3ctu_take_succ (S.map (·.c)) j (by simpa using hj)
  have l := h2q3ctu_take_le (S.map (·.c)) (j+1)
  simp only [List.getElem_map] at e
  unfold h2q3cjReq h2q3cjStage h2q3cjWidth
  rw [List.map_take]
  constructor
  · omega
  · omega

theorem h2q3ctu_P_ge (j : ℕ) : h2q3cjBank S+h2q3cjWidth S ≤ h2q3cjP M w S j := by
  unfold h2q3cjP; omega

theorem h2q3ctu_P_top (j : ℕ) (hj : j < S.length) :
    h2q3cjP M w S j+h2q3cjBlk M w S[j] = h2q3cjBank S+h2q3cjWidth S+
      ((S.map (h2q3cjBlk M w)).drop j).sum := by
  have e := h2q3ctu_drop_sum (S.map (h2q3cjBlk M w)) j (by simpa using hj)
  simp only [List.getElem_map] at e
  unfold h2q3cjP
  rw [List.map_drop, e]
  omega

theorem h2q3ctu_P_hi (j : ℕ) (hj : j < S.length) :
    h2q3cjP M w S j+h2q3cjBlk M w S[j] ≤ h2q3cjHi M w S := by
  rw [h2q3ctu_P_top M w S j hj]
  have := h2q3ctu_drop_mono (S.map (h2q3cjBlk M w)) (Nat.zero_le j)
  unfold h2q3cjHi
  simp only [List.drop_zero] at this
  omega

theorem h2q3ctu_P_order (i j : ℕ) (hij : i < j) (hj : j < S.length) :
    h2q3cjP M w S j+h2q3cjBlk M w S[j] ≤ h2q3cjP M w S i := by
  rw [h2q3ctu_P_top M w S j hj]
  have := h2q3ctu_drop_mono (S.map (h2q3cjBlk M w)) (show i+1 ≤ j by omega)
  unfold h2q3cjP
  rw [List.map_drop]
  omega

theorem h2q3ctu_end (j : ℕ) (J : H2Q3CJShape) :
    (h2q3cjArena M (h2q3cjSt M w S j J) J.e J.d).endAddress+1 = h2q3cjP M w S j+h2q3cjBlk M w J := by
  rw [h2q3ctu_arena_end]
  unfold h2q3cjSt h2q3cjBlk h2q3cjSpan
  omega

end Glob

section Placed

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {I : H2Q3CIn x hp} {M : H2MMenu}

theorem h2q3ctu_shape_get (j : ℕ) (hj : j < (h2q3cjJobs I M).length) :
    (h2q3cjShapes I M)[j]'(by simpa [h2q3cjShapes] using hj) =
      h2q3ctSh I M ((h2q3cjJobs I M)[j]) := by
  simp [h2q3cjShapes, h2q3ctSh]

theorem h2q3ctu_shapes_length : (h2q3cjShapes I M).length = (h2q3cjJobs I M).length := by
  simp [h2q3cjShapes]

/-- A placed job has the fields of its block. -/
theorem h2q3ctu_ok {w : ℕ} {mem : ℕ → ℤ} (j : ℕ) (q : Fin I.ng × ℕ × ℕ)
    {J : SelectorTileScheduledJob w} (hJ : H2Q3CTJobAt I M w mem j q J) :
    h2q3ctuOk J (h2q3cjP M w (h2q3cjShapes I M) j) (h2q3ctSh I M q).c
      (h2q3cjBits M w (h2q3ctSh I M q).e (h2q3ctSh I M q).d) (h2q3cjReq (h2q3cjShapes I M) j)
      (h2q3cjBank (h2q3cjShapes I M)) (h2q3cjStage (h2q3cjShapes I M)) (h2q3cjCellOf I M q) := by
  obtain ⟨hpJ,-,htab,-,hbits,hreq,hres,hcnt,hids,hoff,htile,hdesc,hscat,hrows,-⟩ := hJ
  exact ⟨by rw [hpJ]; rfl,htab,hbits,hreq,hres,hcnt,hids,hoff,htile,hdesc,hscat,
    fun i hi => (hrows i hi).1⟩

/-- The compact cells of a job are below the stream length. -/
theorem h2q3ctu_cell_lt (q : Fin I.ng × ℕ × ℕ) (i : ℕ) (hi : i < h2q3cjCnt I M q) :
    h2q3cjCellOf I M q i < (h2q3cjF I).length := by
  obtain ⟨t,-,ht,-,hc,-⟩ := h2q3ctc_inc I M q i hi
  rw [hc]
  exact (h2q3ctc_zl I _ (h2q3ctc_pos_lt I q.1 t ht)).1

end Placed

theorem h2q3ctu_sum_idx {α : Type*} (l : List α) (f : α → ℕ) (g : ℕ → ℕ)
    (hg : ∀ j (hj : j < l.length), g j = f l[j]) :
    (l.map f).sum = ∑ j ∈ Finset.range l.length, g j := by
  induction l generalizing g with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ',
      ih (fun j => g (j+1)) (fun j hj => by rw [hg (j+1) (by simp; omega)]; rfl), hg 0 (by simp)]
    simp only [List.getElem_cons_zero]
    ring

section Job

variable {W : ℕ} {M : H2MMenu} {ps : PlanStage} {lim : Limits} {x : OracleInst}
  [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem : ℕ → ℤ} {live : Set ℤ} {r fr : ℕ}
  {I : H2Q3CIn x hp} {rr frr jp lt zt spc : ℕ} {jobs : ℕ → SelectorTileScheduledJob (h2q3cjW W x)}

/-- The width is the stream length. -/
theorem h2q3ctu_width
    (h : H2Q3CTHyp W M ps lim x hp hn source plan b hb mem live r fr I rr frr jp lt zt spc jobs) :
    h2q3cjWidth (h2q3cjShapes I M) = (h2q3cjF I).length := by
  have hI := h.1.2.2.2.2.1
  exact h2q3ctb_cnt_sum I M (h2q3ctb_row_lt I hI) (h2q3ctb_job_lt I hI)

/-- The per-job facts of the raw layout. -/
theorem h2q3ctu_job
    (h : H2Q3CTHyp W M ps lim x hp hn source plan b hb mem live r fr I rr frr jp lt zt spc jobs)
    (j : ℕ) (hj : j < (h2q3cjJobs I M).length) :
    let S := h2q3cjShapes I M
    let w := h2q3cjW W x
    let Sh := h2q3ctSh I M ((h2q3cjJobs I M)[j])
    h2q3ctuOk (jobs j) (h2q3cjP M w S j) Sh.c (h2q3cjBits M w Sh.e Sh.d) (h2q3cjReq S j)
      (h2q3cjBank S) (h2q3cjStage S) (h2q3cjCellOf I M ((h2q3cjJobs I M)[j])) ∧
    128 ≤ h2q3cjReq S j ∧ h2q3cjReq S j+2*Sh.c ≤ h2q3cjStage S ∧
    h2q3cjBank S+h2q3cjWidth S ≤ h2q3cjP M w S j ∧ h2q3cjP M w S j+h2q3cjBlk M w Sh ≤ h2q3cjHi M w S ∧
    (jobs j).p.endAddress+1 = h2q3cjP M w S j+h2q3cjBlk M w Sh ∧
    (∀ i < Sh.c, h2q3cjCellOf I M ((h2q3cjJobs I M)[j]) i < h2q3cjWidth S) := by
  intro S w Sh
  have hJ := h.2.2 j hj
  have hS : S.length = (h2q3cjJobs I M).length := h2q3ctu_shapes_length
  have hj' : j < S.length := by omega
  have hg : S[j] = Sh := h2q3ctu_shape_get j hj
  have r1 := h2q3ctu_req S j hj'
  have r2 := h2q3ctu_P_hi M w S j hj'
  rw [hg] at r1 r2
  have hpJ := hJ.1
  refine ⟨h2q3ctu_ok j _ hJ,r1.1,r1.2,h2q3ctu_P_ge M w S j,r2,?_,?_⟩
  · rw [hpJ]; exact h2q3ctu_end M w S j Sh
  · intro i hi
    rw [h2q3ctu_width h]
    exact h2q3ctu_cell_lt _ i hi

theorem h2q3ctu_order
    (i j : ℕ) (hij : i < j) (hj : j < (h2q3cjJobs I M).length) :
    h2q3cjP M (h2q3cjW W x) (h2q3cjShapes I M) j+
      h2q3cjBlk M (h2q3cjW W x) (h2q3ctSh I M ((h2q3cjJobs I M)[j])) ≤
      h2q3cjP M (h2q3cjW W x) (h2q3cjShapes I M) i := by
  have hS : (h2q3cjShapes I M).length = (h2q3cjJobs I M).length := h2q3ctu_shapes_length
  have := h2q3ctu_P_order M (h2q3cjW W x) (h2q3cjShapes I M) i j hij (by omega)
  rwa [h2q3ctu_shape_get j hj] at this

end Job

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrTilesLay` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs` tiles: `h2q3ct_lay`

The code-level layout facts of the ghost tiles (as `L2ETCtx.lay`): every job cell and prepared
cell is in `[128, stage)` or `[base, hi)`, so outside the staging window `[stage, base)`; a job
reads only its block, which lies below the blocks of the earlier jobs; the region `hi−lo` is
`5·width+17·total+Σ(bits+span)`, below `h2Q3CRegion`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem h2q3ctl_y_notTracked {stage width : ℕ} {z : ℤ}
    (h : z < (stage : ℤ) ∨ (stage : ℤ)+width ≤ z) : z ∉ h2Tracked stage width := by
  rintro ⟨c,hc,rfl⟩
  have : ((c : ℕ) : ℤ) < width := by exact_mod_cast hc
  omega

section Lay

variable {W : ℕ} {M : H2MMenu} {ps : PlanStage} {lim : Limits} {x : OracleInst}
  [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem : ℕ → ℤ} {live : Set ℤ} {r fr : ℕ}
  {I : H2Q3CIn x hp} {rr frr jp lt zt spc : ℕ} {jobs : ℕ → SelectorTileScheduledJob (h2q3cjW W x)}

local notation "𝕊" => h2q3cjShapes I M
local notation "𝕨" => h2q3cjW W x
local notation "𝕃" => h2q3cjJobs I M

/-- The block of job `j` (`0` past the plan). -/
def h2q3ctl_yBlk (W : ℕ) (M : H2MMenu) (x : OracleInst) [NeZero x.p] {hp : 0 < x.p}
    (I : H2Q3CIn x hp) (j : ℕ) : ℕ :=
  if hj : j < (h2q3cjJobs I M).length then
    h2q3cjBlk M (h2q3cjW W x) (h2q3ctSh I M ((h2q3cjJobs I M)[j])) else 0

/-- Read cells of job `j` are in `[base, P j+blk j)`. -/
theorem h2q3ctl_y_readZone
    (h : H2Q3CTHyp W M ps lim x hp hn source plan b hb mem live r fr I rr frr jp lt zt spc jobs)
    (j : ℕ) (hj : j < (h2q3cjJobs I M).length) (z : ℤ)
    (hz : (jobs j).ReadCell (((h2q3cjBase (h2q3cjShapes I M) : ℕ) : ℤ)+11*(j : ℤ)) z) :
    ((h2q3cjBase (h2q3cjShapes I M) : ℕ) : ℤ) ≤ z ∧
      z < ((h2q3cjP M (h2q3cjW W x) (h2q3cjShapes I M) j+
        h2q3cjBlk M (h2q3cjW W x) (h2q3ctSh I M ((h2q3cjJobs I M)[j])) : ℕ) : ℤ) := by
  obtain ⟨H,f1,f2,f3,f4,f5,f6⟩ := h2q3ctu_job h j hj
  obtain ⟨g1,g2,g3,g4⟩ := h2q3ctu_glob M (h2q3cjW W x) (h2q3cjShapes I M)
  have hL : (h2q3cjShapes I M).length = (h2q3cjJobs I M).length := h2q3ctu_shapes_length
  obtain ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15⟩ := h2q3ctu_chain (jobs j).p
  have hst := H.st
  rcases h2q3ctu_readCell H _ z hz with hz|hz|⟨i,hi,rfl⟩|hz
  · push_cast at hz ⊢; omega
  · have hk : h2q3cjP M (h2q3cjW W x) (h2q3cjShapes I M) j+(h2q3ctSh I M ((h2q3cjJobs I M)[j])).c+6 ≤
        h2q3cjP M (h2q3cjW W x) (h2q3cjShapes I M) j+
          h2q3cjBlk M (h2q3cjW W x) (h2q3ctSh I M ((h2q3cjJobs I M)[j])) := by
      unfold h2q3cjBlk; omega
    have := (Nat.cast_le (α := ℤ)).2 hk
    push_cast at hz this ⊢; omega
  · have := f6 i hi; push_cast; omega
  · have hk : (jobs j).p.leftWork ≤ (jobs j).p.endAddress := by omega
    have := (Nat.cast_le (α := ℤ)).2 hk
    have f5' := congrArg (fun t : ℕ => (t : ℤ)) f5
    push_cast at hz this f5' ⊢; omega

theorem h2q3ctlay_main
    (h : H2Q3CTHyp W M ps lim x hp hn source plan b hb mem live r fr I rr frr jp lt zt spc jobs) :
    H2Q3CLay W (h2q3ctTiles I M (h2q3cjW W x) jobs) x hp := by
  have hC := h.2.1
  obtain ⟨hw12,hwn,-,hhi,-⟩ := hC
  have hL : (𝕊).length = (𝕃).length := h2q3ctu_shapes_length
  obtain ⟨g1,g2,g3,g4⟩ := h2q3ctu_glob M 𝕨 𝕊
  have hcnt : ∀ j (hj : j < (𝕃).length), (jobs j).b.count = (h2q3ctSh I M (𝕃)[j]).c :=
    fun j hj => (h2q3ctu_job h j hj).1.cnt
  have hwid : h2q3cjWidth 𝕊 = ∑ j ∈ Finset.range (𝕃).length, (jobs j).b.count := by
    rw [← hL]
    exact h2q3ctu_sum_idx 𝕊 (·.c) _ (fun j hj => by
      rw [hcnt j (by omega), h2q3ctu_shape_get j (by omega)])
  have hblk : ((𝕊).map (h2q3cjBlk M 𝕨)).sum = ∑ j ∈ Finset.range (𝕃).length,
      h2q3ctl_yBlk W M x I j := by
    rw [← hL]
    exact h2q3ctu_sum_idx 𝕊 _ _ (fun j hj => by
      rw [h2q3ctu_shape_get j (by omega)]
      simp [h2q3ctl_yBlk, show j < (𝕃).length by omega])
  have hhi' : h2q3cjHi M 𝕨 𝕊 < 2^(𝕨-1) := by omega
  have hP0 : (0 : ℤ) < (2 : ℤ)^(𝕨-1) := by positivity
  have hstage : 128 ≤ h2q3cjStage 𝕊 := by omega
  -- the zones of the jobs
  have hprep : ∀ j (hj : j < (𝕃).length), ∀ z ∈ h2PreparedCells (jobs j) (h2q3cjBase 𝕊+11*j),
      h2q3cjBase 𝕊 ≤ z ∧ z < h2q3cjHi M 𝕨 𝕊 := by
    intro j hj z hz
    obtain ⟨H,f1,f2,f3,f4,f5,f6⟩ := h2q3ctu_job h j hj
    obtain ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15⟩ := h2q3ctu_chain (jobs j).p
    have hst := H.st
    rcases h2q3ctu_prepCell H _ z hz with hz|hz|⟨i,hi,rfl⟩|hz
    · omega
    · unfold h2q3cjBlk at f4 f5; omega
    · have := f6 i hi; omega
    · omega
  have hjob : ∀ z ∈ h2JobCells jobs (𝕃).length (h2q3cjBase 𝕊),
      ((128 : ℤ) ≤ z ∧ z < h2q3cjStage 𝕊) ∨ (((h2q3cjBase 𝕊 : ℕ) : ℤ) ≤ z ∧ z < h2q3cjHi M 𝕨 𝕊) := by
    rintro z (⟨h1,h2⟩|⟨j,hj,hz⟩)
    · right; push_cast; omega
    · obtain ⟨H,f1,f2,f3,f4,f5,f6⟩ := h2q3ctu_job h j hj
      have f5' : ((jobs j).p.endAddress : ℤ)+1 = ((h2q3cjP M 𝕨 𝕊 j+h2q3cjBlk M 𝕨
          (h2q3ctSh I M (𝕃)[j]) : ℕ) : ℤ) := by exact_mod_cast f5
      rcases h2q3ctu_jobCell H _ z hz with hz|hz|⟨i,hi,rfl⟩|hz
      · right; push_cast at hz ⊢; omega
      · left; push_cast at hz ⊢; omega
      · right; have := f6 i hi; push_cast; omega
      · right; push_cast at hz f5' ⊢; omega
  refine ⟨hw12,le_rfl,hwid,hstage,?_,⟨hwn,by show 2*h2q3cjHi M 𝕨 𝕊+slabWidth x hp ≤ 2^(𝕨-1); omega⟩,
    ?_,?_,?_,?_,?_⟩
  · show ((h2q3cjStage 𝕊 : ℕ) : ℤ)+((h2q3cjWidth 𝕊 : ℕ) : ℤ) < (2 : ℤ)^(𝕨-1)
    exact_mod_cast (show h2q3cjStage 𝕊+h2q3cjWidth 𝕊 < 2^(𝕨-1) by omega)
  · intro z hz
    rcases hjob z hz with ⟨a,b⟩|⟨a,b⟩
    · exact ⟨a,h2q3ctl_y_notTracked (stage := h2q3cjStage 𝕊) (width := h2q3cjWidth 𝕊) (Or.inl b)⟩
    · exact ⟨by push_cast at a; omega,h2q3ctl_y_notTracked (stage := h2q3cjStage 𝕊) (width := h2q3cjWidth 𝕊) (Or.inr (by push_cast at a ⊢; omega))⟩
  · intro j hj z hz
    have := hprep j hj z hz
    refine ⟨by omega,h2q3ctl_y_notTracked (stage := h2q3cjStage 𝕊) (width := h2q3cjWidth 𝕊) (Or.inr ?_)⟩
    exact_mod_cast (show h2q3cjStage 𝕊+h2q3cjWidth 𝕊 ≤ z by omega)
  · intro j hj i hi
    change j < (𝕃).length at hj
    change i < (jobs j).b.count at hi
    change (jobs j).scatter.base+(jobs j).request i ∈ h2Tracked (h2q3cjStage 𝕊) (h2q3cjWidth 𝕊)
    obtain ⟨H,f1,f2,f3,f4,f5,f6⟩ := h2q3ctu_job h j hj
    rw [H.cnt] at hi
    refine ⟨h2q3cjCellOf I M (𝕃)[j] i,f6 i hi,?_⟩
    show (jobs j).scatter.base+(jobs j).request i = _
    rw [H.sbase,H.rq i hi]
  · refine ⟨?_,?_,?_,?_,?_,?_⟩
    · show (81 : ℤ) ≤ ((h2q3cjBase 𝕊 : ℕ) : ℤ)
      exact_mod_cast (show 81 ≤ h2q3cjBase 𝕊 by omega)
    · show ((h2q3cjBase 𝕊 : ℕ) : ℤ)+11*(((𝕃).length : ℕ) : ℤ) < (2 : ℤ)^(𝕨-1)
      exact_mod_cast (show h2q3cjBase 𝕊+11*(𝕃).length < 2^(𝕨-1) by omega)
    · intro j hj z hz
      have := h2q3ctl_y_readZone h j hj z hz
      have : (128 : ℤ) ≤ ((h2q3cjBase 𝕊 : ℕ) : ℤ) := by exact_mod_cast (show 128 ≤ h2q3cjBase 𝕊 by omega)
      omega
    · intro i j hij hj hc z hz
      have hR := h2q3ctl_y_readZone h j hj z hz
      have ho := h2q3ctu_order (W := W) (I := I) (M := M) i j hij hj
      obtain ⟨H,f1,f2,f3,f4,f5,f6⟩ := h2q3ctu_job h i (hij.trans hj)
      have hB : ((h2q3cjStage 𝕊 : ℕ) : ℤ)+((h2q3cjWidth 𝕊 : ℕ) : ℤ) ≤ ((h2q3cjBase 𝕊 : ℕ) : ℤ) := by
        exact_mod_cast (show h2q3cjStage 𝕊+h2q3cjWidth 𝕊 ≤ h2q3cjBase 𝕊 by omega)
      refine ⟨h2q3ctu_caller H f1 f2 (by omega) z (Or.inr (Or.inr ⟨by omega,?_⟩)),?_⟩
      · push_cast at hR ⊢; omega
      · intro k hk
        change k < (jobs i).b.count at hk
        change z ≠ (jobs i).scatter.base+(jobs i).request k
        rw [H.cnt] at hk
        have h6 := f6 k hk
        rw [H.sbase,H.rq k hk]
        have := (Nat.cast_lt (α := ℤ)).2 h6
        omega
    · rintro z ⟨c,hc,rfl⟩
      show (81 : ℤ) ≤ ((h2q3cjStage 𝕊 : ℕ) : ℤ)+(c : ℤ)
      have : (128 : ℤ) ≤ ((h2q3cjStage 𝕊 : ℕ) : ℤ) := by exact_mod_cast hstage
      omega
    · intro j hj hc z hz
      obtain ⟨c',hc',rfl⟩ := hz
      obtain ⟨H,f1,f2,f3,f4,f5,f6⟩ := h2q3ctu_job h j hj
      change c' < h2q3cjWidth 𝕊 at hc'
      change j < (𝕃).length at hj
      show (jobs j).b.RuntimeCallerCell (jobs j).p.start (((h2q3cjStage 𝕊 : ℕ) : ℤ)+(c' : ℤ))
      exact h2q3ctu_caller H f1 f2 (by omega) _ (Or.inr (Or.inr ⟨by omega,by push_cast; omega⟩))
  · show h2q3cjHi M 𝕨 𝕊-128 ≤ 2*h2q3cjWidth 𝕊+
      ∑ j ∈ Finset.range (𝕃).length, h2Q3CJobCells (jobs j)
    have hterm : ∀ j ∈ Finset.range (𝕃).length, h2Q3CJobCells (jobs j) =
        h2q3ctl_yBlk W M x I j+7*(jobs j).b.count+58 := by
      intro j hj
      rw [Finset.mem_range] at hj
      obtain ⟨H,f1,f2,f3,f4,f5,f6⟩ := h2q3ctu_job h j hj
      simp only [h2q3ctl_yBlk, dif_pos hj]
      unfold h2Q3CJobCells
      rw [H.bits,H.cnt,f5,H.st]
      unfold h2q3cjBlk
      omega
    rw [Finset.sum_congr rfl hterm,Finset.sum_add_distrib,Finset.sum_add_distrib,
      ← Finset.mul_sum,Finset.sum_const,Finset.card_range,smul_eq_mul,← hblk,← hwid]
    omega

end Lay

/-- (lay) -/
theorem h2q3ct_lay_done : type_of% @h2q3ct_lay := fun h => h2q3ctlay_main h

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2q3ct_lay_done

end

/-! ### merged from `FrontierH2_Q3_CsrTilesPureData` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs` tiles: data cells and spec words of a placed job

The data cells of a job (both packed operands, the ids and the offsets bank cells) are indexed by
`h2q3ctuCellT J`. If the cell addresses of all the jobs are injective, one memory satisfies every
job's `H2QDataReady` (as `FrontierL2_Build_EmitTilesData`). For a job with the fields of
`h2q3ctuOk`, a data cell is in its block `[P, end]` or is a bank cell `bank+cell i`; within a job
the addresses are injective when the cells are; the cell values and the spec words are signed.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The data cells of a job. -/
abbrev h2q3ctuCellT {w : ℕ} (J : SelectorTileScheduledJob w) : Type :=
  (Fin J.p.depth → Fin J.p.leftWidth) ⊕ (Fin J.p.depth → Fin J.p.rightWidth) ⊕
    Fin J.b.count ⊕ Fin J.b.count

/-- The address of a data cell. -/
def h2q3ctuAddr {w : ℕ} {J : SelectorTileScheduledJob w} : h2q3ctuCellT J → ℕ
  | .inl u => J.p.leftInput+(finFunctionFinEquiv u).val
  | .inr (.inl u) => J.p.rightInput+(finFunctionFinEquiv u).val
  | .inr (.inr (.inl i)) => (J.ids+i.val).toNat
  | .inr (.inr (.inr i)) => (J.offsets+J.request i.val).toNat

/-- The value of a data cell. -/
def h2q3ctuCV {w : ℕ} {J : SelectorTileScheduledJob w} : h2q3ctuCellT J → ℤ
  | .inl u => selectorTraceReadMatrices J.A J.B (Sum.inl u)
  | .inr (.inl u) => selectorTraceReadMatrices J.A J.B (Sum.inr u)
  | .inr (.inr (.inl i)) => J.request i.val
  | .inr (.inr (.inr i)) => J.offset i.val

open Classical in
/-- The memory of all data cells. -/
def h2q3ctuMu {w total : ℕ} (jobs : ℕ → SelectorTileScheduledJob w) (a : ℕ) : ℤ :=
  if h : ∃ s : (Σ j : Fin total, h2q3ctuCellT (jobs j)), h2q3ctuAddr s.2 = a then
    h2q3ctuCV (Classical.choose h).2
  else 0

theorem h2q3ctu_mu_ready {w total : ℕ} (jobs : ℕ → SelectorTileScheduledJob w)
    (hInj : ∀ s s' : (Σ j : Fin total, h2q3ctuCellT (jobs j)),
      h2q3ctuAddr s.2 = h2q3ctuAddr s'.2 → s = s')
    (j : ℕ) (hj : j < total) : H2QDataReady (jobs j) (h2q3ctuMu (total := total) jobs) := by
  have hM : ∀ s : (Σ j : Fin total, h2q3ctuCellT (jobs j)),
      h2q3ctuMu (total := total) jobs (h2q3ctuAddr s.2) = h2q3ctuCV s.2 := by
    intro s
    have h : ∃ s' : (Σ j : Fin total, h2q3ctuCellT (jobs j)), h2q3ctuAddr s'.2 = h2q3ctuAddr s.2 :=
      ⟨s,rfl⟩
    unfold h2q3ctuMu
    rw [dite_cond_eq_true (eq_true h), hInj _ _ (Classical.choose_spec h)]
  refine ⟨fun u => hM ⟨⟨j,hj⟩,.inl u⟩,fun u => hM ⟨⟨j,hj⟩,.inr (.inl u)⟩,
    fun i hi => hM ⟨⟨j,hj⟩,.inr (.inr (.inl ⟨i,hi⟩))⟩,
    fun i hi => hM ⟨⟨j,hj⟩,.inr (.inr (.inr ⟨i,hi⟩))⟩⟩

theorem h2q3ctu_mu_cases {w total : ℕ} (jobs : ℕ → SelectorTileScheduledJob w) (a : ℕ) :
    h2q3ctuMu (total := total) jobs a = 0 ∨
      ∃ s : (Σ j : Fin total, h2q3ctuCellT (jobs j)), h2q3ctuMu (total := total) jobs a = h2q3ctuCV s.2 := by
  unfold h2q3ctuMu
  split_ifs with h
  · exact Or.inr ⟨_,rfl⟩
  · exact Or.inl rfl

section Placed

variable {w : ℕ} {J : SelectorTileScheduledJob w} {P c bits Rq bank stage : ℕ} {cell : ℕ → ℕ}

/-- A data cell is in the block `[P, end]` or is a bank cell. -/
theorem h2q3ctu_cellAddr (H : h2q3ctuOk J P c bits Rq bank stage cell) (q : h2q3ctuCellT J) :
    (P ≤ h2q3ctuAddr q ∧ h2q3ctuAddr q ≤ J.p.endAddress) ∨
      ∃ i : Fin J.b.count, q = .inr (.inr (.inr i)) ∧ i.val < c ∧
        h2q3ctuAddr q = bank+cell i.val := by
  obtain ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15⟩ := h2q3ctu_chain J.p
  have hst := H.st
  have hRI : J.p.rightInput = J.p.leftInput+J.p.leftWidth^J.p.depth := rfl
  have hLW : J.p.leftWork = J.p.rightInput+J.p.rightWidth^J.p.depth := rfl
  rcases q with u | u | i | i
  · have hu := (finFunctionFinEquiv u).isLt
    left; show P ≤ J.p.leftInput+_ ∧ J.p.leftInput+_ ≤ _; omega
  · have hu := (finFunctionFinEquiv u).isLt
    left; show P ≤ J.p.rightInput+_ ∧ J.p.rightInput+_ ≤ _; omega
  · have hi : i.val < c := H.cnt ▸ i.isLt
    left; show P ≤ (J.ids+i.val).toNat ∧ (J.ids+i.val).toNat ≤ _
    rw [H.ids]; omega
  · have hi : i.val < c := H.cnt ▸ i.isLt
    right; refine ⟨i,rfl,hi,?_⟩
    show (J.offsets+J.request i.val).toNat = _
    rw [H.ofs,H.rq _ hi]; omega

/-- Within one job the data addresses are injective. -/
theorem h2q3ctu_cellInj (H : h2q3ctuOk J P c bits Rq bank stage cell) {width : ℕ}
    (hBk : bank+width ≤ P) (hW : ∀ i < c, cell i < width)
    (hinj : ∀ i < c, ∀ i' < c, cell i = cell i' → i = i') (q q' : h2q3ctuCellT J)
    (he : h2q3ctuAddr q = h2q3ctuAddr q') : q = q' := by
  obtain ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15⟩ := h2q3ctu_chain J.p
  have hst := H.st
  have hRI : J.p.rightInput = J.p.leftInput+J.p.leftWidth^J.p.depth := rfl
  have hLW : J.p.leftWork = J.p.rightInput+J.p.rightWidth^J.p.depth := rfl
  have hC := H.cnt
  have bL (u : Fin J.p.depth → Fin J.p.leftWidth) :
      (finFunctionFinEquiv u).val < J.p.leftWidth^J.p.depth := (finFunctionFinEquiv u).isLt
  have bR (u : Fin J.p.depth → Fin J.p.rightWidth) :
      (finFunctionFinEquiv u).val < J.p.rightWidth^J.p.depth := (finFunctionFinEquiv u).isLt
  have bI (i : Fin J.b.count) : i.val < c := hC ▸ i.isLt
  have bO (i : Fin J.b.count) : (J.offsets+J.request i.val).toNat = bank+cell i.val := by
    rw [H.ofs,H.rq _ (bI i)]; omega
  have bW (i : Fin J.b.count) : cell i.val < width := hW _ (bI i)
  rcases q with u | u | i | i <;> rcases q' with u' | u' | i' | i' <;>
    simp only [h2q3ctuAddr,H.ids,bO] at he
  · exact congrArg Sum.inl (finFunctionFinEquiv.injective (Fin.ext (by omega)))
  · exfalso; have := bL u; have := bR u'; omega
  · exfalso; have := bL u; have := bI i'; omega
  · exfalso; have := bL u; have := bW i'; omega
  · exfalso; have := bR u; have := bL u'; omega
  · exact congrArg (fun t => Sum.inr (Sum.inl t)) (finFunctionFinEquiv.injective (Fin.ext (by omega)))
  · exfalso; have := bR u; have := bI i'; omega
  · exfalso; have := bR u; have := bW i'; omega
  · exfalso; have := bI i; have := bL u'; omega
  · exfalso; have := bI i; have := bR u'; omega
  · exact congrArg (fun t => Sum.inr (Sum.inr (Sum.inl t))) (Fin.ext (by omega))
  · exfalso; have := bI i; have := bW i'; omega
  · exfalso; have := bW i; have := bL u'; omega
  · exfalso; have := bW i; have := bR u'; omega
  · exfalso; have := bW i; have := bI i'; omega
  · exact congrArg (fun t => Sum.inr (Sum.inr (Sum.inr t)))
      (Fin.ext (hinj _ (bI i) _ (bI i') (by omega)))

/-- The cell values are signed. -/
theorem h2q3ctu_cellVal (H : h2q3ctuOk J P c bits Rq bank stage cell)
    (hA : ∀ u k, h2QSigned w (J.A u k)) (hB : ∀ k v, h2QSigned w (J.B k v))
    (hcell : ∀ i < c, cell i < 2^(w-1)) (q : h2q3ctuCellT J) : h2QSigned w (h2q3ctuCV q) := by
  have hE : (J.p.endAddress : ℤ) < (2 : ℤ)^(w-1) := J.h.top
  have h4 : (0 : ℤ) ≤ (2 : ℤ)^(w-1) := by positivity
  rcases q with u | u | i | i
  · exact hA _ _
  · exact hB _ _
  · have hi : i.val < c := H.cnt ▸ i.isLt
    show h2QSigned w (J.request i.val)
    rw [H.rq _ hi]
    have h3 : ((cell i.val : ℕ) : ℤ) < (2 : ℤ)^(w-1) := by exact_mod_cast hcell _ hi
    constructor <;> omega
  · have hi := i.isLt
    have hi' : i.val < c := H.cnt ▸ hi
    show h2QSigned w (J.offset i.val)
    rw [h2q3ctu_offset H _ hi']
    obtain ⟨s1,s2⟩ := h2q3ctu_source i.val hi
    constructor <;> omega

/-- The spec words of the placed job are signed. -/
theorem h2q3ctu_specWords (H : h2q3ctuOk J P c bits Rq bank stage cell)
    (hDiv : (J.d.divisor : ℤ) < (2 : ℤ)^(w-1))
    (hR : Rq+2*c ≤ stage) (hS : stage ≤ bank) (hBk : bank ≤ P) (row act : ℕ)
    (hRow : row < 2^(w-1)) (hAct : act < 2^(w-1)) :
    ∀ z ∈ h2QSpecWords J row act, h2QSigned w z := by
  have hE : (J.p.endAddress : ℤ) < (2 : ℤ)^(w-1) := J.h.top
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩ := h2q3ctu_chain J.p
  obtain ⟨s1,s2,s3,s4,s5,s6⟩ := h2q3ctu_shape_le J.p J.h
  have hms : (J.p.metadata.start : ℤ) ≤ J.p.endAddress := by
    exact_mod_cast (show J.p.metadata.start ≤ J.p.endAddress by omega)
  have hst := H.st
  have hP0 : (0 : ℤ) < (2 : ℤ)^(w-1) := by positivity
  have hEP : ((P : ℕ) : ℤ)+c+6+bits ≤ J.p.endAddress := by
    rw [hst] at s6; exact_mod_cast s6
  have hDp : (0 : ℤ) < J.d.divisor := by exact_mod_cast J.d.divisorPos
  have hR' : ((row : ℕ) : ℤ) < (2 : ℤ)^(w-1) := by exact_mod_cast hRow
  have hA' : ((act : ℕ) : ℤ) < (2 : ℤ)^(w-1) := by exact_mod_cast hAct
  have hsP : (stage : ℤ) ≤ P := by exact_mod_cast (show stage ≤ P by omega)
  have hRq : (Rq : ℤ)+2*c ≤ stage := by exact_mod_cast hR
  have e1 : (J.p.start : ℤ) ≤ J.p.endAddress := by exact_mod_cast s6
  have e2 : (J.p.depth : ℤ) ≤ J.p.endAddress := by exact_mod_cast s1
  have e3 : (J.p.rows : ℤ) ≤ J.p.endAddress := by exact_mod_cast s2
  have e4 : (J.p.inner : ℤ) ≤ J.p.endAddress := by exact_mod_cast s3
  have e5 : (J.p.cols : ℤ) ≤ J.p.endAddress := by exact_mod_cast s4
  have e6 : (J.p.rank : ℤ) ≤ J.p.endAddress := by exact_mod_cast s5
  intro z hz
  simp only [h2QSpecWords,SelectorTileScheduledJob.dispatchRowArgs,List.mem_append,List.mem_cons,
    List.not_mem_nil,or_false,H.ids,H.ofs,H.tile,H.req,H.res,H.cnt,H.bits,H.tab,H.desc,
    H.sbase] at hz
  rcases hz with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)|(rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;>
    refine ⟨?_,?_⟩ <;> push_cast <;> omega

end Placed

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrTilesPure` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs` tiles: `h2q3ct_pure`

The pure tile facts of the ghost tiles (as `L2ETCtx.pure`): the region `[128, hi)` is below
`2^(w-1)`; spec and descriptor words are signed (the menu words and indices by `H2Q3CTCtx`); the
prepared and job cells are in `[128, hi)`; descriptor cells are pairwise disjoint and apart from
the data cells (job blocks are disjoint, the bank is below them); one memory holds every job's
data, since the data addresses are injective (the compact cells are distinct over all jobs).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

section Pure

variable {W : ℕ} {M : H2MMenu} {ps : PlanStage} {lim : Limits} {x : OracleInst}
  [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem : ℕ → ℤ} {live : Set ℤ} {r fr : ℕ}
  {I : H2Q3CIn x hp} {rr frr jp lt zt spc : ℕ} {jobs : ℕ → SelectorTileScheduledJob (h2q3cjW W x)}

local notation "𝕊" => h2q3cjShapes I M
local notation "𝕨" => h2q3cjW W x
local notation "𝕃" => h2q3cjJobs I M

/-- The descriptor cells of a job are in its row or its block. -/
theorem h2q3ctu_descZone
    (h : H2Q3CTHyp W M ps lim x hp hn source plan b hb mem live r fr I rr frr jp lt zt spc jobs)
    (j : ℕ) (hj : j < (𝕃).length) (z : ℕ) (hz : z ∈ h2QDescCells (jobs j) (h2q3cjBase 𝕊+11*j)) :
    (h2q3cjBase 𝕊+11*j ≤ z ∧ z < h2q3cjBase 𝕊+11*j+11) ∨
      (h2q3cjP M 𝕨 𝕊 j+(h2q3ctSh I M (𝕃)[j]).c ≤ z ∧ z < (jobs j).p.leftInput) := by
  obtain ⟨H,f1,f2,f3,f4,f5,f6⟩ := h2q3ctu_job h j hj
  have hst := H.st
  obtain ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15⟩ := h2q3ctu_chain (jobs j).p
  rcases h2q3ctu_descCell H _ z hz with hz|hz|hz
  · left; exact hz
  · right; omega
  · right; omega

/-- The block of job `j` ends below `P j+blk j`; data and descriptor cells of the block. -/
theorem h2q3ctu_blockTop
    (h : H2Q3CTHyp W M ps lim x hp hn source plan b hb mem live r fr I rr frr jp lt zt spc jobs)
    (j : ℕ) (hj : j < (𝕃).length) :
    (jobs j).p.leftInput ≤ (jobs j).p.leftWork ∧ (jobs j).p.leftWork ≤ (jobs j).p.endAddress ∧
      (jobs j).p.endAddress+1 = h2q3cjP M 𝕨 𝕊 j+h2q3cjBlk M 𝕨 (h2q3ctSh I M (𝕃)[j]) ∧
      (jobs j).p.start = h2q3cjP M 𝕨 𝕊 j+(h2q3ctSh I M (𝕃)[j]).c+6+
        h2q3cjBits M 𝕨 (h2q3ctSh I M (𝕃)[j]).e (h2q3ctSh I M (𝕃)[j]).d := by
  obtain ⟨H,f1,f2,f3,f4,f5,f6⟩ := h2q3ctu_job h j hj
  obtain ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15⟩ := h2q3ctu_chain (jobs j).p
  exact ⟨by omega,by omega,f5,H.st⟩

/-- The data addresses of all jobs are injective. -/
theorem h2q3ctu_inj
    (h : H2Q3CTHyp W M ps lim x hp hn source plan b hb mem live r fr I rr frr jp lt zt spc jobs) :
    ∀ s s' : (Σ j : Fin (𝕃).length, h2q3ctuCellT (jobs j)),
      h2q3ctuAddr s.2 = h2q3ctuAddr s'.2 → s = s' := by
  rintro ⟨j,q⟩ ⟨j',q'⟩ he
  simp only at he
  obtain ⟨H,f1,f2,f3,f4,f5,f6⟩ := h2q3ctu_job h j j.2
  obtain ⟨H',f1',f2',f3',f4',f5',f6'⟩ := h2q3ctu_job h j' j'.2
  have hjj : j = j' := by
    by_contra hne
    have hne' : j.val ≠ j'.val := fun e => hne (Fin.ext e)
    rcases h2q3ctu_cellAddr H q with C|⟨i,rfl,hi,C⟩ <;>
      rcases h2q3ctu_cellAddr H' q' with C'|⟨i',rfl,hi',C'⟩
    · rcases Nat.lt_or_gt_of_ne hne' with hlt|hlt
      · have := h2q3ctu_order (W := W) (I := I) (M := M) _ _ hlt j'.2; omega
      · have := h2q3ctu_order (W := W) (I := I) (M := M) _ _ hlt j.2; omega
    · have := f6' i' hi'; omega
    · have := f6 i hi; omega
    · have e : h2q3cjCellOf I M (𝕃)[j.val] i.val = h2q3cjCellOf I M (𝕃)[j'.val] i'.val := by omega
      obtain ⟨hq,-⟩ := h2q3ctc_inj I M _ _ _ _ hi hi' e
      exact hne' ((h2q3ctc_jobs_nodup I M).getElem_inj_iff.mp hq)
  subst hjj
  have hinj : ∀ i < (h2q3ctSh I M (𝕃)[j]).c, ∀ i' < (h2q3ctSh I M (𝕃)[j]).c,
      h2q3cjCellOf I M (𝕃)[j] i = h2q3cjCellOf I M (𝕃)[j] i' → i = i' :=
    fun i hi i' hi' e => (h2q3ctc_inj I M _ _ _ _ hi hi' e).2
  rw [h2q3ctu_cellInj H f3 f6 hinj q q' he]

theorem h2q3ctu_main
    (h : H2Q3CTHyp W M ps lim x hp hn source plan b hb mem live r fr I rr frr jp lt zt spc jobs) :
    H2QTilePure M.tiles (h2q3ctTiles I M (h2q3cjW W x) jobs) lim := by
  obtain ⟨hw12,hwn,hword,hhi,hmenu,hjobC⟩ := h.2.1
  have hL : (𝕊).length = (𝕃).length := h2q3ctu_shapes_length
  obtain ⟨g1,g2,g3,g4⟩ := h2q3ctu_glob M 𝕨 𝕊
  have hhi' : h2q3cjHi M 𝕨 𝕊 < 2^(𝕨-1) := by omega
  have hP0 : (0 : ℤ) < (2 : ℤ)^(𝕨-1) := by positivity
  have hP0' : 0 < 2^(𝕨-1) := by positivity
  have hBH : h2q3cjBank 𝕊+h2q3cjWidth 𝕊 ≤ h2q3cjHi M 𝕨 𝕊 := by omega
  -- per-job: divisor, menu entry
  have hdiv : ∀ j (hj : j < (𝕃).length), ((jobs j).d.divisor : ℤ) < (2 : ℤ)^(𝕨-1) := by
    intro j hj
    obtain ⟨-,hlog,-⟩ := hjobC j hj
    have hd := (h.2.2 j hj).2.2.2.1
    rw [hd]
    have h1 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num)
      (h2q3cjDiv M (h2q3ctSh I M (𝕃)[j]).e (h2q3ctSh I M (𝕃)[j]).d)
    have h2 : 2^(Nat.log 2 (h2q3cjDiv M (h2q3ctSh I M (𝕃)[j]).e (h2q3ctSh I M (𝕃)[j]).d)+1) ≤
        2^(𝕨-1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast h1.trans_le h2
  have hact : ∀ j (hj : j < (𝕃).length),
      (h2q3ctTiles I M 𝕨 jobs).action j = (h2q3ctSh I M (𝕃)[j]).e := by
    intro j hj
    show (((𝕊)[j]?).map (·.e)).getD 0 = _
    rw [List.getElem?_eq_getElem (by omega), h2q3ctu_shape_get j hj]
    rfl
  have hprep : ∀ j (hj : j < (𝕃).length), ∀ z ∈ h2PreparedCells (jobs j) (h2q3cjBase 𝕊+11*j),
      h2q3cjBase 𝕊 ≤ z ∧ z < h2q3cjHi M 𝕨 𝕊 := by
    intro j hj z hz
    obtain ⟨H,f1,f2,f3,f4,f5,f6⟩ := h2q3ctu_job h j hj
    obtain ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15⟩ := h2q3ctu_chain (jobs j).p
    have hst := H.st
    rcases h2q3ctu_prepCell H _ z hz with hz|hz|⟨i,hi,rfl⟩|hz
    · omega
    · unfold h2q3cjBlk at f4 f5; omega
    · have := f6 i hi; omega
    · omega
  refine ⟨le_rfl,?_,by show 1 < 𝕨; omega,?_,hword,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · show 128 ≤ h2q3cjHi M 𝕨 𝕊; omega
  · show h2q3cjHi M 𝕨 𝕊 ≤ 2^(𝕨-1); omega
  · -- spec words
    intro j hj z hz
    change j < (𝕃).length at hj
    obtain ⟨H,f1,f2,f3,f4,f5,f6⟩ := h2q3ctu_job h j hj
    obtain ⟨⟨a,ha⟩,-⟩ := hjobC j hj
    rw [hact j hj] at hz
    exact h2q3ctu_specWords H (hdiv j hj) f2 (by omega) (by omega) _ _
      (by show h2q3cjBase 𝕊+11*j < 2^(𝕨-1); omega) (hmenu _ _ ha).1 z hz
  · intro j hj
    change j < (𝕃).length at hj
    obtain ⟨-,⟨a,ha,hw,-⟩,-⟩ := h.2.2 j hj
    exact ⟨a,by rw [hact j hj]; exact ha,hw⟩
  · intro j hj z hz
    have := hprep j hj z hz
    exact ⟨by show 128 ≤ z; omega,this.2⟩
  · show ∀ z ∈ h2JobCells jobs (𝕃).length (h2q3cjBase 𝕊), ((128 : ℕ) : ℤ) ≤ z ∧
      z < ((h2q3cjHi M 𝕨 𝕊 : ℕ) : ℤ)
    rintro z (⟨h1,h2⟩|⟨j,hj,hz⟩)
    · push_cast at h1 h2
      show ((128 : ℕ) : ℤ) ≤ z ∧ z < ((h2q3cjHi M 𝕨 𝕊 : ℕ) : ℤ)
      constructor <;> push_cast <;> omega
    · obtain ⟨H,f1,f2,f3,f4,f5,f6⟩ := h2q3ctu_job h j hj
      have f5' : ((jobs j).p.endAddress : ℤ)+1 = ((h2q3cjP M 𝕨 𝕊 j+h2q3cjBlk M 𝕨
          (h2q3ctSh I M (𝕃)[j]) : ℕ) : ℤ) := by exact_mod_cast f5
      show ((128 : ℕ) : ℤ) ≤ z ∧ z < ((h2q3cjHi M 𝕨 𝕊 : ℕ) : ℤ)
      rcases h2q3ctu_jobCell H _ z hz with hz|hz|⟨i,hi,rfl⟩|hz
      · push_cast at hz ⊢; omega
      · push_cast at hz ⊢; omega
      · have := f6 i hi; push_cast; omega
      · push_cast at hz f5' ⊢; omega
  · intro i hi j hj hij
    change i < (𝕃).length at hi
    change j < (𝕃).length at hj
    rw [Set.disjoint_left]
    intro z hz1 hz2
    have A1 := h2q3ctu_descZone h i hi z hz1
    have A2 := h2q3ctu_descZone h j hj z hz2
    obtain ⟨b0,b1,b2,b3⟩ := h2q3ctu_blockTop h i hi
    obtain ⟨b0',b1',b2',b3'⟩ := h2q3ctu_blockTop h j hj
    have p1 := (h2q3ctu_job h i hi).2.2.2.1
    have p2 := (h2q3ctu_job h j hj).2.2.2.1
    rcases Nat.lt_or_gt_of_ne hij with hlt|hlt
    · have := h2q3ctu_order (W := W) (I := I) (M := M) _ _ hlt hj
      rcases A1 with A1|A1 <;> rcases A2 with A2|A2 <;> omega
    · have := h2q3ctu_order (W := W) (I := I) (M := M) _ _ hlt hi
      rcases A1 with A1|A1 <;> rcases A2 with A2|A2 <;> omega
  · intro i hi j hj
    change i < (𝕃).length at hi
    change j < (𝕃).length at hj
    rw [Set.disjoint_left]
    intro z hz1 hz2
    have A1 := h2q3ctu_descZone h i hi z hz1
    obtain ⟨H,f1,f2,f3,f4,f5,f6⟩ := h2q3ctu_job h j hj
    have A2 := h2q3ctu_dataCell H z hz2
    obtain ⟨b0,b1,b2,b3⟩ := h2q3ctu_blockTop h i hi
    obtain ⟨b0',b1',b2',b3'⟩ := h2q3ctu_blockTop h j hj
    have p1 := (h2q3ctu_job h i hi).2.2.2.1
    obtain ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15⟩ := h2q3ctu_chain (jobs j).p
    rcases lt_trichotomy i j with hlt|rfl|hlt
    · have := h2q3ctu_order (W := W) (I := I) (M := M) _ _ hlt hj
      rcases A2 with A2|A2|⟨t,ht,rfl⟩
      · rcases A1 with A1|A1 <;> omega
      · rcases A1 with A1|A1 <;> omega
      · have := f6 t ht; rcases A1 with A1|A1 <;> omega
    · rcases A2 with A2|A2|⟨t,ht,rfl⟩
      · rcases A1 with A1|A1 <;> omega
      · rcases A1 with A1|A1 <;> omega
      · have := f6 t ht; rcases A1 with A1|A1 <;> omega
    · have := h2q3ctu_order (W := W) (I := I) (M := M) _ _ hlt hi
      rcases A2 with A2|A2|⟨t,ht,rfl⟩
      · rcases A1 with A1|A1 <;> omega
      · rcases A1 with A1|A1 <;> omega
      · have := f6 t ht; rcases A1 with A1|A1 <;> omega
  · -- descriptor words
    intro j hj z hz
    change j < (𝕃).length at hj
    obtain ⟨H,f1,f2,f3,f4,f5,f6⟩ := h2q3ctu_job h j hj
    obtain ⟨-,⟨a,ha,hw,-⟩,-⟩ := h.2.2 j hj
    refine h2q3ctu_descWords H (hdiv j hj) f2 (by omega) (by omega) ?_ z hz
    rw [hw]; exact (hmenu _ _ ha).2
  · -- data consistency
    refine ⟨h2q3ctuMu (total := (𝕃).length) jobs,
      fun j hj => h2q3ctu_mu_ready jobs (h2q3ctu_inj h) j hj,fun a _ _ => ?_⟩
    rcases h2q3ctu_mu_cases (total := (𝕃).length) jobs a with e|⟨⟨j,q⟩,e⟩
    · rw [e]; constructor <;> simp
    · rw [e]
      obtain ⟨H,f1,f2,f3,f4,f5,f6⟩ := h2q3ctu_job h j j.2
      obtain ⟨-,-,-,hA,hB⟩ := hjobC j j.2
      obtain ⟨-,-,-,-,-,-,-,-,-,-,-,-,-,-,hJA,hJB⟩ := h.2.2 j j.2
      refine h2q3ctu_cellVal H (fun u k => ?_) (fun k v => ?_) (fun i hi => ?_) q
      · rw [hJA]; exact hA _ _
      · rw [hJB]; exact hB _ _
      · have := f6 i hi; omega
  · show h2q3cjBase 𝕊 < 2^(𝕨-1); omega
  · show h2q3cjStage 𝕊 ≤ 2^(𝕨-1); omega
  · intro j hj z h1 h2
    change j < (𝕃).length at hj
    change h2q3cjBase 𝕊+11*j ≤ z at h1
    change z < h2q3cjBase 𝕊+11*j+11 at h2
    obtain ⟨H,f1,f2,f3,f4,f5,f6⟩ := h2q3ctu_job h j hj
    obtain ⟨b0,b1,b2,b3⟩ := h2q3ctu_blockTop h j hj
    have hlc : (jobs j).p.start ≤ (jobs j).p.leftCoef := (h2q3ctu_chain (jobs j).p).1
    have hLe : 11*j+11 ≤ 11*(𝕊).length := by omega
    change (z < (jobs j).p.leftCoef ∨ (jobs j).p.metadata.start+51 ≤ z) ∧
      ((z : ℤ) < (jobs j).scatter.desc ∨ (jobs j).scatter.desc+6 ≤ z)
    refine ⟨Or.inl (by omega),Or.inl ?_⟩
    rw [H.desc]
    exact_mod_cast (show z < h2q3cjP M 𝕨 𝕊 j+(h2q3ctSh I M (𝕃)[j]).c by omega)

end Pure

/-- (pure) -/
theorem h2q3ct_pure_done : type_of% @h2q3ct_pure := fun h => h2q3ctu_main h

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2q3ct_pure_done

end

/-! ### merged from `FrontierH2_Q3_CsrTilesKSize` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs` tiles: the size of the plan

From caps `Σ_z |rl z| ≤ K`, `Σ_s keys·cols ≤ K` and `0 < keys` (and the rows' facts):
* the width (the stream length) is `≤ K` (an incidence `(z, i) ∈ il s` is determined by `z`);
* there are `≤ K²` jobs (`⌈|rw s|/R⌉ ≤ |rw s| ≤ |il s|`, `⌈cols/C⌉ ≤ cols ≤ K`);
* every job's group has `keys ≤ K` (a job needs a column), so its depth is `≤ log₂ K+1`;
* every arena span is `≤ (4Q)^(d+5)` for the menu constant `Q`, hence `≤ (4Q)^6·(K+1)^t`;
* `hi ≤ 128+5K+K²·(17+w+(4Q)^6·(K+1)^t)`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## Arena spans -/

theorem h2q3ctk_trace_le {a b Q : ℕ} (ha : a ≤ Q) (hb : b ≤ Q) (n : ℕ) :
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

theorem h2q3ctk_visit_le {a b Q : ℕ} (ha : a ≤ Q) (hb : b ≤ Q) (hQ : 1 ≤ Q) (n : ℕ) :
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

theorem h2q3ctk_arena_le (st R I C K Q d : ℕ) (hQ : 1 ≤ Q) (hK : K ≤ Q) (h1 : R*I ≤ Q)
    (h2 : I*C ≤ Q) (h3 : R*C ≤ Q) :
    (SelectorTileArena.mk st R I C K d).endAddress+1 ≤ st+(4*Q)^(d+5) := by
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
    (h2q3ctk_trace_le ha hb d).trans
      ((Nat.pow_le_pow_left (by omega) d).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  have hXQ : (4*Q)^(d+1) ≤ Q*(4*Q)^(d+1) := Nat.le_mul_of_pos_left _ hQ
  have hV : ∀ a ≤ Q, ∀ b ≤ Q, 6*(1+2*b)*SelectorBuildTask.visitFuel a b d ≤ 18*(Q*(4*Q)^(d+1)) :=
    fun a ha b hb => by
      have := h2q3ctk_visit_le ha hb hQ d
      calc 6*(1+2*b)*SelectorBuildTask.visitFuel a b d ≤ 6*(1+2*Q)*(4*Q)^(d+1) :=
            Nat.mul_le_mul (by omega) this
        _ = 6*(4*Q)^(d+1)+12*(Q*(4*Q)^(d+1)) := by ring
        _ ≤ _ := by omega
  have hd : d ≤ (4*Q)^(d+1) :=
    (Nat.lt_two_pow_self (n := d)).le.trans
      ((Nat.pow_le_pow_left (by omega) d).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  have hQQ : Q*Q ≤ Q*(4*Q)^(d+1) := Nat.mul_le_mul_left Q (by omega)
  have p1 : K*(R*I) ≤ Q*Q := Nat.mul_le_mul hK h1
  have p2 : K*(I*C) ≤ Q*Q := Nat.mul_le_mul hK h2
  have p3 : R*C*K ≤ Q*Q := Nat.mul_le_mul h3 hK
  have e1 := hpw (R*I) h1
  have e2 := hpw (I*C) h2
  have e3 := hpw K hK
  have s1 := hS K hK (R*I) h1
  have s2 := hS K hK (I*C) h2
  have s3 := hS (R*C) h3 K hK
  have v1 := hV K hK (R*I) h1
  have v2 := hV K hK (I*C) h2
  have v3 := hV (R*C) h3 K hK
  have hfin : 256*(Q*(4*Q)^(d+1)) ≤ (4*Q)^(d+5) := by
    have e : (4*Q)^(d+5) = (4*Q)^4*(4*Q)^(d+1) := by
      rw [← pow_add]; congr 1; omega
    have hq4 : Q ≤ Q^4 := Nat.le_self_pow (by norm_num) Q
    have e4 : (4*Q)^4 = 256*Q^4 := by ring
    rw [e, e4]
    calc 256*(Q*(4*Q)^(d+1)) = (256*Q)*(4*Q)^(d+1) := by ring
      _ ≤ (256*Q^4)*(4*Q)^(d+1) := Nat.mul_le_mul_right _ (by omega)
  omega

/-- The menu constant: bounds the rank and the three widths of every entry. -/
def h2q3ctkQ (M : H2MMenu) : ℕ :=
  4+(M.tiles.map fun a => a.rank+a.rows*a.inner+a.inner*a.cols+a.rows*a.cols).sum

theorem h2q3ctk_Q (M : H2MMenu) (e : ℕ) :
    h2q3cjRank M e+h2q3cjRows M e*h2q3cjInner M e+h2q3cjInner M e*h2q3cjCols M e+
      h2q3cjRows M e*h2q3cjCols M e ≤ h2q3ctkQ M := by
  unfold h2q3cjRank h2q3cjRows h2q3cjInner h2q3cjCols h2q3ctkQ
  cases h : M.tiles[e]? with
  | none => simp
  | some a =>
    simp only [Option.map_some, Option.getD_some]
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun a : SelectorArenaMenuAction =>
      a.rank+a.rows*a.inner+a.inner*a.cols+a.rows*a.cols) (List.mem_of_getElem? h))
    omega

theorem h2q3ctk_span (M : H2MMenu) (e d : ℕ) : h2q3cjSpan M e d ≤ (4*h2q3ctkQ M)^(d+5) := by
  have hQ := h2q3ctk_Q M e
  have := h2q3ctk_arena_le 0 (h2q3cjRows M e) (h2q3cjInner M e) (h2q3cjCols M e) (h2q3cjRank M e)
    (h2q3ctkQ M) d (by unfold h2q3ctkQ; omega) (by omega) (by omega) (by omega) (by omega)
  unfold h2q3cjSpan h2q3cjArena
  omega

/-- The exponent of the span bound. -/
def h2q3ctkT (M : H2MMenu) : ℕ := Nat.log 2 (4*h2q3ctkQ M)+1

/-- The span bound for keys `≤ K`. -/
def h2q3ctkSB (M : H2MMenu) (K : ℕ) : ℕ := (4*h2q3ctkQ M)^6*(K+1)^h2q3ctkT M

theorem h2q3ctk_pow_log (A K : ℕ) (hA : 1 ≤ A) :
    A^(Nat.log 2 K) ≤ (K+1)^(Nat.log 2 A+1) := by
  have h1 : A < 2^(Nat.log 2 A+1) := Nat.lt_pow_succ_log_self (by norm_num) A
  have h2 : 2^(Nat.log 2 K) ≤ K+1 := by
    rcases Nat.eq_zero_or_pos K with h | h
    · simp [h]
    · exact (Nat.pow_log_le_self 2 h.ne').trans (by omega)
  calc A^(Nat.log 2 K) ≤ (2^(Nat.log 2 A+1))^(Nat.log 2 K) := Nat.pow_le_pow_left h1.le _
    _ = (2^(Nat.log 2 K))^(Nat.log 2 A+1) := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ ≤ (K+1)^(Nat.log 2 A+1) := Nat.pow_le_pow_left h2 _

theorem h2q3ctk_span_K (M : H2MMenu) (e d K : ℕ) (hd : d ≤ Nat.log 2 K+1) :
    h2q3cjSpan M e d ≤ h2q3ctkSB M K := by
  have hQ1 : 1 ≤ 4*h2q3ctkQ M := by unfold h2q3ctkQ; omega
  refine (h2q3ctk_span M e d).trans ?_
  unfold h2q3ctkSB h2q3ctkT
  calc (4*h2q3ctkQ M)^(d+5) ≤ (4*h2q3ctkQ M)^(Nat.log 2 K+6) := Nat.pow_le_pow_right hQ1 (by omega)
    _ = (4*h2q3ctkQ M)^6*(4*h2q3ctkQ M)^(Nat.log 2 K) := by rw [← pow_add]; ring_nf
    _ ≤ _ := Nat.mul_le_mul_left _ (h2q3ctk_pow_log _ _ hQ1)

/-! ## The plan -/

theorem h2q3ctk_ceil_le {L C : ℕ} (hC : 0 < C) : (L+C-1)/C ≤ L := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp only [zero_add]; exact Nat.le_zero.2 (Nat.div_eq_of_lt (by omega))
  · apply Nat.div_le_of_le_mul
    obtain ⟨a, rfl⟩ : ∃ a, L = a+1 := ⟨L-1, by omega⟩
    obtain ⟨c, rfl⟩ : ∃ c, C = c+1 := ⟨C-1, by omega⟩
    have : a*c ≥ 0 := Nat.zero_le _
    rw [show (c+1)*(a+1) = a*c+a+c+1 by ring]
    omega

theorem h2q3ctk_log_le (b k : ℕ) : Nat.log b k ≤ Nat.log 2 k := by
  rcases Nat.lt_or_ge 1 b with hb | hb
  · exact Nat.log_anti_left (by norm_num) hb
  · rw [Nat.log_of_left_le_one hb]; omega

section Plan

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (I : H2Q3CIn x hp) (M : H2MMenu)

theorem h2q3ctk_mem_jobs {q : Fin I.ng × ℕ × ℕ} (hq : q ∈ h2q3cjJobs I M) :
    q.2.1 < h2q3cjNR I M q.1 ∧ q.2.2 < h2q3cjNC I M q.1 := by
  unfold h2q3cjJobs at hq
  simp only [List.mem_flatMap, List.mem_finRange, List.mem_range, List.mem_map, true_and] at hq
  obtain ⟨s, rb, hrb, cb, hcb, rfl⟩ := hq
  exact ⟨hrb, hcb⟩

theorem h2q3ctk_jobs_length :
    (h2q3cjJobs I M).length = ∑ s : Fin I.ng, h2q3cjNR I M s*h2q3cjNC I M s := by
  unfold h2q3cjJobs
  rw [List.length_flatMap]
  simp only [List.length_flatMap, List.length_map, List.length_range, List.map_const',
    List.sum_replicate, smul_eq_mul]
  rw [← Fin.sum_univ_def]


theorem h2q3ctk_rw_le (s : Fin I.ng) (hrep : ∀ i < (I.rw s).length, ∃ p ∈ I.il s, p.2 = i) :
    (I.rw s).length ≤ (I.il s).length := by
  classical
  have hsub : Finset.range (I.rw s).length ⊆ ((I.il s).map (·.2)).toFinset := by
    intro i hi
    obtain ⟨p, hp, rfl⟩ := hrep i (Finset.mem_range.1 hi)
    exact List.mem_toFinset.2 (List.mem_map_of_mem hp)
  have := Finset.card_le_card hsub
  rw [Finset.card_range] at this
  exact this.trans ((List.toFinset_card_le _).trans (by simp))

theorem h2q3ctk_il_le (s : Fin I.ng) (hq : ((I.rw s).map I.D.query).Nodup) (hnd : (I.il s).Nodup)
    (hiff : ∀ z, s ∈ I.rl z ↔ ∃ i, (z, i) ∈ I.il s)
    (hall : ∀ p ∈ I.il s, ∃ h : p.2 < (I.rw s).length,
      I.D.query ((I.rw s).get ⟨p.2, h⟩) = I.D.query p.1 ∧ s ∈ I.rl ((I.rw s).get ⟨p.2, h⟩)) :
    (I.il s).length ≤ (Finset.univ.filter fun z => s ∈ I.rl z).card := by
  classical
  have hmap : ((I.il s).map (·.1)).Nodup := by
    refine hnd.map_on fun p hp p' hp' he => ?_
    obtain ⟨h1, e1, -⟩ := hall p hp
    obtain ⟨h2, e2, -⟩ := hall p' hp'
    have he' : p.1 = p'.1 := he
    have : p.2 = p'.2 := by
      have hl : (I.rw s).map I.D.query = (I.rw s).map I.D.query := rfl
      have k := (hq.getElem_inj_iff (i := p.2) (j := p'.2) (hi := by simpa using h1)
        (hj := by simpa using h2)).1 (by simp only [List.getElem_map]; simp only [List.get_eq_getElem] at e1 e2; rw [e1, e2, he'])
      exact k
    exact Prod.ext he' this
  have hsub : ((I.il s).map (·.1)).toFinset ⊆ Finset.univ.filter fun z => s ∈ I.rl z := by
    intro z hz
    rw [List.mem_toFinset, List.mem_map] at hz
    obtain ⟨p, hp, rfl⟩ := hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hiff p.1).2 ⟨p.2, hp⟩
  have := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hmap, List.length_map] at this
  exact this

theorem h2q3ctk_F_length : (h2q3cjF I).length = ∑ s : Fin I.ng, (I.il s).length := by
  unfold h2q3cjF
  rw [List.length_flatMap]
  simp only [List.length_map]
  rw [← Fin.sum_univ_def]

theorem h2q3ctk_sum_filter :
    ∑ s : Fin I.ng, (Finset.univ.filter fun z => s ∈ I.rl z).card ≤ ∑ z, (I.rl z).length := by
  classical
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [← Finset.card_filter]
  have : (Finset.univ.filter fun s => s ∈ I.rl z) = (I.rl z).toFinset := by
    ext s; simp
  rw [this]
  exact List.toFinset_card_le _

/-- The rows' facts used by the size bounds. -/
structure h2q3ctkRows : Prop where
  rep : ∀ s, ∀ i < (I.rw s).length, ∃ p ∈ I.il s, p.2 = i
  q : ∀ s, ((I.rw s).map I.D.query).Nodup
  nd : ∀ s, (I.il s).Nodup
  iff : ∀ s z, s ∈ I.rl z ↔ ∃ i, (z, i) ∈ I.il s
  all : ∀ s, ∀ p ∈ I.il s, ∃ h : p.2 < (I.rw s).length,
      I.D.query ((I.rw s).get ⟨p.2, h⟩) = I.D.query p.1 ∧ s ∈ I.rl ((I.rw s).get ⟨p.2, h⟩)

theorem h2q3ctk_rows_of {M : H2MMenu} {ps : PlanStage} {lim : Limits} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} {rr frr : ℕ}
    (h : I.At M ps lim hn source plan b hb mem live rr frr) : h2q3ctkRows I := by
  obtain ⟨-, -, -, -, -, hR⟩ := h
  refine ⟨fun s => ?_, fun s => ?_, fun s => ?_, fun s z => ?_, fun s => ?_⟩
  · exact (hR.2.2 s).2.2.2.2.2.2.2.2.2.2.1
  · exact (hR.2.2 s).2.2.2.2.2.2.2.1
  · exact (hR.2.2 s).2.2.2.2.2.2.2.2.1
  · exact (hR.2.2 s).2.2.2.2.2.2.2.2.2.1 z
  · exact (hR.2.2 s).2.2.2.2.2.2.2.2.2.2.2

/-- The width is at most the incidence count. -/
theorem h2q3ctk_width_le (hR : h2q3ctkRows I) : (h2q3cjF I).length ≤ ∑ z, (I.rl z).length := by
  rw [h2q3ctk_F_length]
  exact (Finset.sum_le_sum fun s _ => h2q3ctk_il_le I s (hR.q s) (hR.nd s) (hR.iff s) (hR.all s)).trans
    (h2q3ctk_sum_filter I)

/-- The number of jobs. -/
theorem h2q3ctk_jobs_le (hR : h2q3ctkRows I) {K : ℕ} (hK : 0 < I.ng → I.D.cols ≤ K) :
    (h2q3cjJobs I M).length ≤ (h2q3cjF I).length*K := by
  rw [h2q3ctk_jobs_length, h2q3ctk_F_length, Finset.sum_mul]
  refine Finset.sum_le_sum fun s _ => Nat.mul_le_mul ?_ ?_
  · exact (h2q3ctk_ceil_le (h2q3ctb_R_pos I M s)).trans (h2q3ctk_rw_le I s (hR.rep s))
  · exact (h2q3ctk_ceil_le (h2q3ctb_C_pos I M s)).trans (hK (Fin.pos s))

/-- The keys of a job's group (a job needs a column). -/
theorem h2q3ctk_keys_le {K : ℕ} (hvol : ∑ s, I.O.keys (I.gs s)*I.D.cols ≤ K)
    {q : Fin I.ng × ℕ × ℕ} (hq : q ∈ h2q3cjJobs I M) : I.O.keys (I.gs q.1) ≤ K := by
  have hNC := (h2q3ctk_mem_jobs I M hq).2
  have hc : 0 < I.D.cols := by
    by_contra h0
    have : I.D.cols = 0 := by omega
    unfold h2q3cjNC at hNC
    rw [this, zero_add, Nat.div_eq_of_lt (by have := h2q3ctb_C_pos I M q.1; omega)] at hNC
    omega
  have := Finset.single_le_sum (f := fun s => I.O.keys (I.gs s)*I.D.cols) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ q.1)
  have h1 : I.O.keys (I.gs q.1) ≤ I.O.keys (I.gs q.1)*I.D.cols := Nat.le_mul_of_pos_right _ hc
  exact h1.trans (this.trans hvol)

theorem h2q3ctk_cols_le {K : ℕ} (hvol : ∑ s, I.O.keys (I.gs s)*I.D.cols ≤ K)
    (hpos : ∀ s, 0 < I.O.keys (I.gs s)) : 0 < I.ng → I.D.cols ≤ K := by
  intro hng
  have := Finset.single_le_sum (f := fun s => I.O.keys (I.gs s)*I.D.cols) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ (⟨0, hng⟩ : Fin I.ng))
  have h1 : I.D.cols ≤ I.O.keys (I.gs ⟨0, hng⟩)*I.D.cols := Nat.le_mul_of_pos_left _ (hpos ⟨0, hng⟩)
  exact h1.trans (this.trans hvol)

/-- The depth of a job's group. -/
theorem h2q3ctk_depth_le {K : ℕ} (hvol : ∑ s, I.O.keys (I.gs s)*I.D.cols ≤ K)
    {q : Fin I.ng × ℕ × ℕ} (hq : q ∈ h2q3cjJobs I M) : h2q3cjDepth I M q.1 ≤ Nat.log 2 K+1 := by
  unfold h2q3cjDepth
  have h1 := h2q3ctk_log_le (h2q3cjInner M (h2q3cjEntry I M q.1)) (h2q3cjKeys I q.1)
  have h2 : Nat.log 2 (h2q3cjKeys I q.1) ≤ Nat.log 2 K := Nat.log_mono_right (h2q3ctk_keys_le I M hvol hq)
  omega

end Plan

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrTilesKFuel` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs` tiles: the per-job clock bounds and polynomial combinators

* the core fuel of an arena with rank and widths `≤ Q` is at most a fixed expression in `Q` and
  `(4Q)^(depth+1)` (independent of the weights, by `selectorTransformFuel_le`);
* `h2q3ctkPB f`: `f n ≤ 2^s·(n+1)^k` for some `s, k`, closed under `+`, `·` and powers.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## Fuel -/

theorem h2q3ctk_rc_le {a b Q : ℕ} (ha : a ≤ Q) (hb : b ≤ Q) (hQ : 1 ≤ Q) (n : ℕ) :
    SelectorGeneratorConfig.recordCount a b n ≤ (4*Q)^(n+1) := by
  induction n with
  | zero => simp [SelectorGeneratorConfig.recordCount]; omega
  | succ n ih =>
    simp only [SelectorGeneratorConfig.recordCount]
    have h1 : b*SelectorGeneratorConfig.recordCount a b n ≤ Q*(4*Q)^(n+1) := Nat.mul_le_mul hb ih
    have h2 : a^(n+1) ≤ (4*Q)^(n+1) :=
      (Nat.pow_le_pow_left ha _).trans (Nat.pow_le_pow_left (by omega) _)
    have h3 : (1+2*b)*a^(n+1) ≤ (1+2*Q)*(4*Q)^(n+1) := Nat.mul_le_mul (by omega) h2
    have h4 : (1+2*Q)*(4*Q)^(n+1) = (4*Q)^(n+1)+2*(Q*(4*Q)^(n+1)) := by ring
    have h5 : (4*Q)^(n+1+1) = 4*(Q*(4*Q)^(n+1)) := by rw [pow_succ]; ring
    have h6 : (4*Q)^(n+1) ≤ Q*(4*Q)^(n+1) := Nat.le_mul_of_pos_left _ hQ
    rw [h5]
    omega

theorem h2q3ctk_tf_le {w a b Q : ℕ} (c : SelectorGeneratorConfig w a b)
    (wt : Fin a → Fin b → ℤ) (base ib st : ℕ) (ha : a ≤ Q) (hb : b ≤ Q) (hQ : 1 ≤ Q) :
    selectorTransformFuel c wt base ib st ≤
      15*c.depth+40+(29*Q+77)*(4*Q)^(c.depth+1)+26*(4*Q)^(c.depth+1) := by
  have h := selectorTransformFuel_le c wt base ib st
  have h1 : (29*b+77)*SelectorBuildTask.visitFuel a b c.depth ≤ (29*Q+77)*(4*Q)^(c.depth+1) :=
    Nat.mul_le_mul (by omega) (h2q3ctk_visit_le ha hb hQ _)
  have h2 := h2q3ctk_rc_le ha hb hQ c.depth
  omega

/-- The core fuel of an arena whose rank and widths are `≤ Q`. -/
theorem h2q3ctk_core {w Q : ℕ} (p : SelectorTileArena) (h : p.Fits w)
    (F : ScaledIntegerSelectorFormula p.rows p.inner p.cols p.rank) (hQ : 1 ≤ Q)
    (h1 : p.rank ≤ Q) (h2 : p.leftWidth ≤ Q) (h3 : p.rightWidth ≤ Q) (h4 : p.outWidth ≤ Q) :
    p.runtimeCoreFuel h F ≤
      3*(71+15*p.depth+(29*Q+77)*(4*Q)^(p.depth+1)+26*(4*Q)^(p.depth+1))+10*Q^p.depth+9 := by
  unfold SelectorTileArena.runtimeCoreFuel SelectorTilePhase.fuel
  have e1 := h2q3ctk_tf_le (p.leftConfig h)
    (fun t j => F.formula.leftWeight t (finProdFinEquiv.symm j)) (p.leftPhase h).base
    (p.leftPhase h).inputBase (p.leftPhase h).stride h1 h2 hQ
  have e2 := h2q3ctk_tf_le (p.rightConfig h)
    (fun t j => F.formula.rightWeight t (finProdFinEquiv.symm j)) (p.rightPhase h).base
    (p.rightPhase h).inputBase (p.rightPhase h).stride h1 h3 hQ
  have e3 := h2q3ctk_tf_le (p.outputConfig h)
    (fun j t => F.formula.outputWeight (finProdFinEquiv.symm j) t) (p.outputPhase h).base
    (p.outputPhase h).inputBase (p.outputPhase h).stride h4 h1 hQ
  have d1 : (p.leftConfig h).depth = p.depth := rfl
  have d2 : (p.rightConfig h).depth = p.depth := rfl
  have d3 : (p.outputConfig h).depth = p.depth := rfl
  rw [d1] at e1
  rw [d2] at e2
  rw [d3] at e3
  have e4 : p.rank^p.depth ≤ Q^p.depth := Nat.pow_le_pow_left h1 _
  omega

theorem h2q3ctk_coef_len (p : SelectorTileArena)
    (F : ScaledIntegerSelectorFormula p.rows p.inner p.cols p.rank) :
    (p.coefficientWords F).length = p.rank*p.leftWidth+p.rank*p.rightWidth+p.outWidth*p.rank := by
  simp [SelectorTileArena.coefficientWords, selectorArenaCoeffWords]
  ring

theorem h2q3ctk_charge_le (r f : ℕ) : selectorBatchDispatchCharge r f ≤ f+29 := by
  unfold selectorBatchDispatchCharge; split_ifs <;> omega

/-! ## Polynomial bounds in `n` -/

/-- `f n ≤ 2^s·(n+1)^k` for some `s, k`. -/
def h2q3ctkPB (f : ℕ → ℕ) : Prop := ∃ s k : ℕ, ∀ n, f n ≤ 2^s*(n+1)^k

theorem h2q3ctk_pb_const (c : ℕ) : h2q3ctkPB fun _ => c :=
  ⟨c, 0, fun _ => by simpa using (Nat.lt_two_pow_self (n := c)).le⟩

theorem h2q3ctk_pb_id : h2q3ctkPB fun n => n := ⟨0, 1, fun n => by simp⟩

theorem h2q3ctk_pb_le {f g : ℕ → ℕ} (h : ∀ n, f n ≤ g n) (hg : h2q3ctkPB g) : h2q3ctkPB f := by
  obtain ⟨s, k, hg⟩ := hg
  exact ⟨s, k, fun n => (h n).trans (hg n)⟩

theorem h2q3ctk_pb_add {f g : ℕ → ℕ} (hf : h2q3ctkPB f) (hg : h2q3ctkPB g) :
    h2q3ctkPB fun n => f n+g n := by
  obtain ⟨s, k, hf⟩ := hf
  obtain ⟨s', k', hg⟩ := hg
  refine ⟨max s s'+1, max k k', fun n => ?_⟩
  show f n+g n ≤ 2^(max s s'+1)*(n+1)^(max k k')
  have hA : ∀ a b, a ≤ max s s' → b ≤ max k k' → 2^a*(n+1)^b ≤ 2^(max s s')*(n+1)^(max k k') :=
    fun a b ha hb => Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) ha)
      (Nat.pow_le_pow_right (by omega) hb)
  have h1 := hA s k (le_max_left _ _) (le_max_left _ _)
  have h2 := hA s' k' (le_max_right _ _) (le_max_right _ _)
  have h3 := hf n
  have h4 := hg n
  have e : 2^(max s s'+1)*(n+1)^(max k k') = 2*(2^(max s s')*(n+1)^(max k k')) := by ring
  rw [e]
  omega

theorem h2q3ctk_pb_mul {f g : ℕ → ℕ} (hf : h2q3ctkPB f) (hg : h2q3ctkPB g) :
    h2q3ctkPB fun n => f n*g n := by
  obtain ⟨s, k, hf⟩ := hf
  obtain ⟨s', k', hg⟩ := hg
  refine ⟨s+s', k+k', fun n => ?_⟩
  calc f n*g n ≤ (2^s*(n+1)^k)*(2^s'*(n+1)^k') := Nat.mul_le_mul (hf n) (hg n)
    _ = 2^(s+s')*(n+1)^(k+k') := by ring

theorem h2q3ctk_pb_pow {f : ℕ → ℕ} (hf : h2q3ctkPB f) (c : ℕ) : h2q3ctkPB fun n => f n^c := by
  obtain ⟨s, k, hf⟩ := hf
  refine ⟨s*c, k*c, fun n => ?_⟩
  calc f n^c ≤ (2^s*(n+1)^k)^c := Nat.pow_le_pow_left (hf n) c
    _ = 2^(s*c)*(n+1)^(k*c) := by rw [mul_pow, ← pow_mul, ← pow_mul]

theorem h2q3ctk_pb_poly (s k : ℕ) : h2q3ctkPB fun n => polyBound s k [n] :=
  ⟨s, k, fun n => by simp [polyBound]⟩

theorem h2q3ctk_pb_w (W : ℕ) : h2q3ctkPB fun n => W*(Nat.log 2 n+2) :=
  h2q3ctk_pb_le (fun n => Nat.mul_le_mul_left W (show Nat.log 2 n+2 ≤ n+2 from
    Nat.add_le_add_right (Nat.log_le_self 2 n) 2))
    (h2q3ctk_pb_mul (h2q3ctk_pb_const W) (h2q3ctk_pb_add h2q3ctk_pb_id (h2q3ctk_pb_const 2)))

theorem h2q3ctk_pb_2w (W : ℕ) : h2q3ctkPB fun n => 2^(W*(Nat.log 2 n+2)) := by
  refine ⟨2*W, W, fun n => ?_⟩
  have h1 : 2^(Nat.log 2 n) ≤ n+1 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [h]
    · exact (Nat.pow_log_le_self 2 h.ne').trans (by omega)
  calc 2^(W*(Nat.log 2 n+2)) = (4*2^(Nat.log 2 n))^W := by
        rw [mul_comm, pow_mul]; congr 1; rw [pow_add]; ring
    _ ≤ (4*(n+1))^W := Nat.pow_le_pow_left (by omega) W
    _ = 2^(2*W)*(n+1)^W := by rw [mul_pow, pow_mul]; norm_num

theorem h2q3ctk_pb_poly_of {f : ℕ → ℕ} (hf : h2q3ctkPB f) :
    ∃ s k : ℕ, ∀ x : OracleInst, f x.n ≤ polyBound s k (foldedScratchOracleTask.pars x) := by
  obtain ⟨s, k, hf⟩ := hf
  exact ⟨s, k, fun x => (hf x.n).trans (by
    have := h2Q3_polyBound_n_le s k x
    simpa [polyBound] using this)⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrTilesKCaps` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs` tiles: `h2q3ct_caps`

With `K = polyBound h2Q3VolK h2Q3VolK [n]` (the volume cap of `H2MTabsAt'`; the incidence cap
`polyBound 64 32 [n]` is below it), `w = W·(log₂ n+2)`
and the span bound `SB = (4Q)^6·(K+1)^t` of the menu (`h2q3ctkSB`):
* width `≤ K`, jobs `≤ K²`, per job `c ≤ K`, `bits ≤ w`, `span ≤ SB`, depth `≤ log₂ K+1`;
* `hi−lo ≤ HB = 4K+K²·(K+17+w+SB)`;
* per job, the dispatch charge, the descriptor time and the dense term are bounded by fixed
  expressions in `K, w, SB` (the core fuel does not depend on the weights);
* everything is polynomial in `n`, so `R = polyBound s k` for suitable `s, k`; the clock `gC` is the
  explicit bound (on every input, regular or not).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## The bound functions of `n` -/

section Fns

variable (M : H2MMenu) (W : ℕ)

def h2q3ctkK (n : ℕ) : ℕ := polyBound h2Q3VolK h2Q3VolK [n]

/-- The incidence cap is below the volume cap. -/
theorem h2q3ctk_inc_le (n : ℕ) : polyBound 64 32 [n] ≤ h2q3ctkK n :=
  polyBound_mono (by unfold h2Q3VolK h2Q3ValK; norm_num) (by unfold h2Q3VolK h2Q3ValK; norm_num) _
def h2q3ctkW (n : ℕ) : ℕ := W*(Nat.log 2 n+2)
def h2q3ctkS (n : ℕ) : ℕ := h2q3ctkSB M (h2q3ctkK n)
def h2q3ctkHB (n : ℕ) : ℕ :=
  4*h2q3ctkK n+h2q3ctkK n*h2q3ctkK n*(h2q3ctkK n+17+h2q3ctkW W n+h2q3ctkS M n)
def h2q3ctkC1 (n : ℕ) : ℕ :=
  3*(71+15*h2q3ctkS M n+(29*h2q3ctkQ M+77)*h2q3ctkS M n+26*h2q3ctkS M n)+10*h2q3ctkS M n+9+
    (16*h2q3ctkW W n+52)*h2q3ctkK n+102
def h2q3ctkC2 (n : ℕ) : ℕ :=
  3*(35*h2q3ctkS M n+60)+selectorArenaMetadataTime+9*(3*(h2q3ctkQ M*h2q3ctkQ M))+
    selectorJobDispatchRowTime+1000
def h2q3ctkC3 (n : ℕ) : ℕ := 2*h2q3ctkS M n+2*h2q3ctkK n+20
def h2q3ctkCells (n : ℕ) : ℕ :=
  3*h2q3ctkHB M W n+2^h2q3ctkW W n+4*h2q3ctkW W n+64+(9+20*(h2q3ctkK n*h2q3ctkK n)+h2q3ctkHB M W n)
def h2q3ctkG (n : ℕ) : ℕ :=
  7+h2q3ctkK n*h2q3ctkK n*h2q3ctkC1 M W n+
    (h2q3ctkHB M W n+2+h2q3ctkW W n+h2q3ctkK n*h2q3ctkK n*h2q3ctkC2 M n)+
    (h2q3ctkHB M W n+1+h2q3ctkK n*h2q3ctkK n*h2q3ctkC3 M n)+h2q3ctkK n

theorem h2q3ctk_pbK : h2q3ctkPB h2q3ctkK := h2q3ctk_pb_poly _ _

theorem h2q3ctk_pbS : h2q3ctkPB (h2q3ctkS M) :=
  h2q3ctk_pb_mul (h2q3ctk_pb_const _)
    (h2q3ctk_pb_pow (h2q3ctk_pb_add h2q3ctk_pbK (h2q3ctk_pb_const 1)) _)

theorem h2q3ctk_pbHB : h2q3ctkPB (h2q3ctkHB M W) :=
  h2q3ctk_pb_add (h2q3ctk_pb_mul (h2q3ctk_pb_const 4) h2q3ctk_pbK)
    (h2q3ctk_pb_mul (h2q3ctk_pb_mul h2q3ctk_pbK h2q3ctk_pbK)
      (h2q3ctk_pb_add (h2q3ctk_pb_add (h2q3ctk_pb_add h2q3ctk_pbK (h2q3ctk_pb_const 17))
        (h2q3ctk_pb_w W)) (h2q3ctk_pbS M)))

theorem h2q3ctk_pbCells : h2q3ctkPB (h2q3ctkCells M W) :=
  h2q3ctk_pb_add (h2q3ctk_pb_add (h2q3ctk_pb_add (h2q3ctk_pb_add
    (h2q3ctk_pb_mul (h2q3ctk_pb_const 3) (h2q3ctk_pbHB M W)) (h2q3ctk_pb_2w W))
    (h2q3ctk_pb_mul (h2q3ctk_pb_const 4) (h2q3ctk_pb_w W))) (h2q3ctk_pb_const 64))
    (h2q3ctk_pb_add (h2q3ctk_pb_add (h2q3ctk_pb_const 9)
      (h2q3ctk_pb_mul (h2q3ctk_pb_const 20) (h2q3ctk_pb_mul h2q3ctk_pbK h2q3ctk_pbK)))
      (h2q3ctk_pbHB M W))

end Fns

theorem h2q3ctk_E_le (M : H2MMenu) (d K : ℕ) (hd : d ≤ Nat.log 2 K+1) :
    (4*h2q3ctkQ M)^(d+1) ≤ h2q3ctkSB M K := by
  have hQ1 : 1 ≤ 4*h2q3ctkQ M := by unfold h2q3ctkQ; omega
  unfold h2q3ctkSB h2q3ctkT
  calc (4*h2q3ctkQ M)^(d+1) ≤ (4*h2q3ctkQ M)^(Nat.log 2 K+6) := Nat.pow_le_pow_right hQ1 (by omega)
    _ = (4*h2q3ctkQ M)^6*(4*h2q3ctkQ M)^(Nat.log 2 K) := by rw [← pow_add]; ring_nf
    _ ≤ _ := Nat.mul_le_mul_left _ (h2q3ctk_pow_log _ _ hQ1)

/-! ## The bounds on a JC input -/

section Main

variable {W : ℕ} {M : H2MMenu} {ps : PlanStage} {lim : Limits} {x : OracleInst}
  [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem : ℕ → ℤ} {live : Set ℤ} {r fr : ℕ}
  {I : H2Q3CIn x hp} {rr frr jp lt zt spc : ℕ} {jobs : ℕ → SelectorTileScheduledJob (h2q3cjW W x)}

local notation "𝕊" => h2q3cjShapes I M
local notation "𝕨" => h2q3cjW W x
local notation "𝕃" => h2q3cjJobs I M
local notation "𝕂" => h2q3ctkK x.n

theorem h2q3ctk_w_eq : h2q3cjW W x = h2q3ctkW W x.n := rfl

theorem h2q3ctk_widthF
    (h : H2Q3CJCAt W M ps lim x hp hn source plan b hb mem live r fr I rr frr jp lt zt spc) :
    h2q3cjWidth 𝕊 = (h2q3cjF I).length := by
  have hI := h.2.2.2.2.1
  exact h2q3ctb_cnt_sum I M (h2q3ctb_row_lt I hI) (h2q3ctb_job_lt I hI)

/-- The caps of the owner tables, the rows' facts. -/
theorem h2q3ctk_tabs
    (h : H2Q3CJCAt W M ps lim x hp hn source plan b hb mem live r fr I rr frr jp lt zt spc) :
    h2q3ctkRows I ∧ (∑ z, (I.rl z).length) ≤ 𝕂 ∧ (∑ s, I.O.keys (I.gs s)*I.D.cols) ≤ 𝕂 ∧
      ∀ s, 0 < I.O.keys (I.gs s) := by
  have hI := h.2.2.2.2.1
  have hO := hI.2.2.2.2.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h12, -, h14, h15, -, -⟩ := hO.2.2.2.2.2.2.2
  exact ⟨h2q3ctk_rows_of I hI, h12.trans (h2q3ctk_inc_le _), h14, h15⟩

theorem h2q3ctk_width
    (h : H2Q3CJCAt W M ps lim x hp hn source plan b hb mem live r fr I rr frr jp lt zt spc) :
    h2q3cjWidth 𝕊 ≤ 𝕂 := by
  obtain ⟨hR, h1, -, -⟩ := h2q3ctk_tabs h
  rw [h2q3ctk_widthF h]
  exact (h2q3ctk_width_le I hR).trans h1

theorem h2q3ctk_total
    (h : H2Q3CJCAt W M ps lim x hp hn source plan b hb mem live r fr I rr frr jp lt zt spc) :
    (𝕃).length ≤ 𝕂*𝕂 := by
  obtain ⟨hR, h1, h2, h3⟩ := h2q3ctk_tabs h
  have := h2q3ctk_jobs_le I M hR (h2q3ctk_cols_le I hvol h3)
  have hw := h2q3ctk_width h
  rw [h2q3ctk_widthF h] at hw
  exact this.trans (Nat.mul_le_mul_right _ hw)
where hvol := (h2q3ctk_tabs h).2.2.1

theorem h2q3ctk_depth
    (h : H2Q3CJCAt W M ps lim x hp hn source plan b hb mem live r fr I rr frr jp lt zt spc)
    {q : Fin I.ng × ℕ × ℕ} (hq : q ∈ 𝕃) : h2q3cjDepth I M q.1 ≤ Nat.log 2 𝕂+1 :=
  h2q3ctk_depth_le I M (h2q3ctk_tabs h).2.2.1 hq

/-- A block of the raw layout. -/
theorem h2q3ctk_blk
    (h : H2Q3CJCAt W M ps lim x hp hn source plan b hb mem live r fr I rr frr jp lt zt spc)
    {sh : H2Q3CJShape} (hs : sh ∈ 𝕊) :
    h2q3cjBlk M 𝕨 sh ≤ 𝕂+6+h2q3ctkW W x.n+h2q3ctkS M x.n := by
  have hc : sh.c ≤ h2q3cjWidth 𝕊 := List.le_sum_of_mem (List.mem_map_of_mem hs)
  have hw := h2q3ctk_width h
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hs
  have hd := h2q3ctk_depth h hq
  have hsp := h2q3ctk_span_K M (h2q3cjEntry I M q.1) _ _ hd
  unfold h2q3cjBlk h2q3cjBits
  unfold h2q3ctkS
  rw [h2q3ctk_w_eq] at *
  simp only at hc ⊢
  omega

theorem h2q3ctk_hi
    (h : H2Q3CJCAt W M ps lim x hp hn source plan b hb mem live r fr I rr frr jp lt zt spc) :
    h2q3cjHi M 𝕨 𝕊-128 ≤ h2q3ctkHB M W x.n := by
  obtain ⟨g1, g2, g3, g4⟩ := h2q3ctu_glob (M := M) (w := 𝕨) 𝕊
  have hs : ((𝕊).map (h2q3cjBlk M 𝕨)).sum ≤ (𝕊).length*(𝕂+6+h2q3ctkW W x.n+h2q3ctkS M x.n) := by
    have := List.sum_le_card_nsmul ((𝕊).map (h2q3cjBlk M 𝕨)) (𝕂+6+h2q3ctkW W x.n+h2q3ctkS M x.n)
      (fun y hy => by
        obtain ⟨sh, hsh, rfl⟩ := List.mem_map.1 hy
        exact h2q3ctk_blk h hsh)
    simpa using this
  have hL : (𝕊).length = (𝕃).length := h2q3ctu_shapes_length
  have hT := h2q3ctk_total h
  have hw := h2q3ctk_width h
  set B := 𝕂+6+h2q3ctkW W x.n+h2q3ctkS M x.n
  have h1 : (𝕊).length*(11+B) ≤ 𝕂*𝕂*(𝕂+17+h2q3ctkW W x.n+h2q3ctkS M x.n) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h2 : (𝕊).length*(11+B) = 11*(𝕊).length+(𝕊).length*B := by ring
  unfold h2q3ctkHB
  omega

/-- The per-job clock terms. -/
theorem h2q3ctk_jobB
    (h : H2Q3CTHyp W M ps lim x hp hn source plan b hb mem live r fr I rr frr jp lt zt spc jobs)
    (j : ℕ) (hj : j < (𝕃).length) :
    selectorBatchDispatchCharge (jobs j).b.count (jobs j).fuel ≤ h2q3ctkC1 M W x.n ∧
      h2QJobDescTime (jobs j) ≤ h2q3ctkC2 M x.n ∧
      ((jobs j).p.rows*(jobs j).p.inner)^(jobs j).p.depth+
        ((jobs j).p.inner*(jobs j).p.cols)^(jobs j).p.depth+2*(jobs j).b.count+20 ≤
        h2q3ctkC3 M x.n := by
  have hJ := h.2.2 j hj
  have hpJ := hJ.1
  have hbits := hJ.2.2.2.2.1
  have hcnt := hJ.2.2.2.2.2.2.2.1
  have hq : (𝕃)[j] ∈ 𝕃 := List.getElem_mem hj
  have hd := h2q3ctk_depth h.1 hq
  have hS : (𝕊).length = (𝕃).length := h2q3ctu_shapes_length
  have hsh : (𝕊)[j]'(by omega) ∈ 𝕊 := List.getElem_mem _
  rw [h2q3ctu_shape_get j hj] at hsh
  have hc : (h2q3ctSh I M (𝕃)[j]).c ≤ h2q3cjWidth 𝕊 :=
    List.le_sum_of_mem (List.mem_map_of_mem hsh)
  have hw := h2q3ctk_width h.1
  have hQ := h2q3ctk_Q M (h2q3cjEntry I M ((𝕃)[j]).1)
  have hQ1 : 1 ≤ h2q3ctkQ M := by unfold h2q3ctkQ; omega
  have er : (jobs j).p.rank = h2q3cjRank M (h2q3cjEntry I M ((𝕃)[j]).1) := by rw [hpJ]; rfl
  have ero : (jobs j).p.rows = h2q3cjRows M (h2q3cjEntry I M ((𝕃)[j]).1) := by rw [hpJ]; rfl
  have ein : (jobs j).p.inner = h2q3cjInner M (h2q3cjEntry I M ((𝕃)[j]).1) := by rw [hpJ]; rfl
  have eco : (jobs j).p.cols = h2q3cjCols M (h2q3cjEntry I M ((𝕃)[j]).1) := by rw [hpJ]; rfl
  have ed : (jobs j).p.depth = h2q3cjDepth I M ((𝕃)[j]).1 := by rw [hpJ]; rfl
  rw [← ed] at hd
  have hE : (4*h2q3ctkQ M)^((jobs j).p.depth+1) ≤ h2q3ctkS M x.n := h2q3ctk_E_le M _ _ hd
  have hdE : (jobs j).p.depth ≤ (4*h2q3ctkQ M)^((jobs j).p.depth+1) :=
    (Nat.lt_two_pow_self (n := (jobs j).p.depth)).le.trans
      ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  have hQd : ∀ a ≤ h2q3ctkQ M, a^(jobs j).p.depth ≤ (4*h2q3ctkQ M)^((jobs j).p.depth+1) :=
    fun a ha => (Nat.pow_le_pow_left (show a ≤ 4*h2q3ctkQ M by omega) _).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  have hlw : (jobs j).p.leftWidth ≤ h2q3ctkQ M := by
    unfold SelectorTileArena.leftWidth; rw [ero, ein]; omega
  have hrw : (jobs j).p.rightWidth ≤ h2q3ctkQ M := by
    unfold SelectorTileArena.rightWidth; rw [ein, eco]; omega
  have how : (jobs j).p.outWidth ≤ h2q3ctkQ M := by
    unfold SelectorTileArena.outWidth; rw [ero, eco]; omega
  have hrk : (jobs j).p.rank ≤ h2q3ctkQ M := by rw [er]; omega
  have hcount : (jobs j).b.count ≤ 𝕂 := by rw [hcnt]; omega
  have hbw : (jobs j).d.bits ≤ h2q3ctkW W x.n := by
    rw [hbits, ← h2q3ctk_w_eq]; unfold h2q3cjBits; omega
  refine ⟨?_, ?_, ?_⟩
  · have hc1 := h2q3ctk_core (jobs j).p (jobs j).h (jobs j).F hQ1 hrk hlw hrw how
    have hc2 := hQd _ le_rfl
    have hc3 : (29*h2q3ctkQ M+77)*(4*h2q3ctkQ M)^((jobs j).p.depth+1) ≤
        (29*h2q3ctkQ M+77)*h2q3ctkS M x.n := Nat.mul_le_mul_left _ hE
    have hc4 : (16*(jobs j).d.bits+52)*(jobs j).b.count ≤ (16*h2q3ctkW W x.n+52)*𝕂 :=
      Nat.mul_le_mul (by omega) hcount
    have hch := h2q3ctk_charge_le (jobs j).b.count (jobs j).fuel
    have hf : (jobs j).fuel = (jobs j).p.runtimeCoreFuel (jobs j).h (jobs j).F+
        (16*(jobs j).d.bits+52)*(jobs j).b.count+73 := rfl
    unfold h2q3ctkC1
    omega
  · unfold h2QJobDescTime h2q3ctkC2
    rw [h2q3ctk_coef_len]
    have h1 : (jobs j).p.rank*(jobs j).p.leftWidth ≤ h2q3ctkQ M*h2q3ctkQ M := Nat.mul_le_mul hrk hlw
    have h2 : (jobs j).p.rank*(jobs j).p.rightWidth ≤ h2q3ctkQ M*h2q3ctkQ M := Nat.mul_le_mul hrk hrw
    have h3 : (jobs j).p.outWidth*(jobs j).p.rank ≤ h2q3ctkQ M*h2q3ctkQ M := Nat.mul_le_mul how hrk
    unfold selectorArenaShapeTime
    omega
  · have h1 := hQd _ (show (jobs j).p.rows*(jobs j).p.inner ≤ h2q3ctkQ M by
      have := hlw; unfold SelectorTileArena.leftWidth at this; exact this)
    have h2 := hQd _ (show (jobs j).p.inner*(jobs j).p.cols ≤ h2q3ctkQ M by
      have := hrw; unfold SelectorTileArena.rightWidth at this; exact this)
    unfold h2q3ctkC3
    omega

theorem h2q3ctk_sum {f : ℕ → ℕ} {L C B : ℕ} (hL : L ≤ B) (h : ∀ j < L, f j ≤ C) :
    ∑ j ∈ Finset.range L, f j ≤ B*C := by
  calc ∑ j ∈ Finset.range L, f j ≤ ∑ _j ∈ Finset.range L, C :=
        Finset.sum_le_sum fun j hj => h j (Finset.mem_range.1 hj)
    _ = L*C := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    _ ≤ B*C := Nat.mul_le_mul_right _ hL

/-- All the bounds. -/
theorem h2q3ctk_main
    (h : H2Q3CTHyp W M ps lim x hp hn source plan b hb mem live r fr I rr frr jp lt zt spc jobs) :
    let T := h2q3ctTiles I M (h2q3cjW W x) jobs
    h2QTileCells T+(9+20*T.total+(T.hi-T.lo)) ≤ h2q3ctkCells M W x.n ∧
      7+(∑ j ∈ Finset.range T.total, selectorBatchDispatchCharge (T.jobs j).b.count (T.jobs j).fuel)+
        h2QTileTime T+h2QDenseTime T+T.width ≤ h2q3ctkG M W x.n := by
  intro T
  have hH := h2q3ctk_hi h.1
  have hT := h2q3ctk_total h.1
  have hw := h2q3ctk_width h.1
  have hB := h2q3ctk_jobB h
  have eT : T.total = (𝕃).length := rfl
  have eH : T.hi-T.lo = h2q3cjHi M 𝕨 𝕊-128 := rfl
  have eW : T.w = h2q3ctkW W x.n := rfl
  have eWd : T.width = h2q3cjWidth 𝕊 := rfl
  have eJ : T.jobs = jobs := rfl
  have hKK : 20*(𝕃).length ≤ 20*(𝕂*𝕂) := Nat.mul_le_mul_left _ hT
  refine ⟨?_, ?_⟩
  · have eLo : T.lo = 128 := rfl
    have eHi : T.hi = h2q3cjHi M 𝕨 𝕊 := rfl
    have e2w : 2^T.w = 2^h2q3ctkW W x.n := rfl
    unfold h2QTileCells h2q3ctkCells
    omega
  · have s1 : ∑ j ∈ Finset.range T.total,
        selectorBatchDispatchCharge (T.jobs j).b.count (T.jobs j).fuel ≤
        h2q3ctkK x.n*h2q3ctkK x.n*h2q3ctkC1 M W x.n :=
      h2q3ctk_sum (f := fun j => selectorBatchDispatchCharge (jobs j).b.count (jobs j).fuel)
        hT fun j hj => (hB j hj).1
    have s2 : ∑ j ∈ Finset.range T.total, h2QJobDescTime (T.jobs j) ≤
        h2q3ctkK x.n*h2q3ctkK x.n*h2q3ctkC2 M x.n :=
      h2q3ctk_sum (f := fun j => h2QJobDescTime (jobs j)) hT fun j hj => (hB j hj).2.1
    have s3 : (∑ j ∈ Finset.range T.total, let J := T.jobs j
        ((J.p.rows*J.p.inner)^J.p.depth+(J.p.inner*J.p.cols)^J.p.depth+2*J.b.count+20)) ≤
        h2q3ctkK x.n*h2q3ctkK x.n*h2q3ctkC3 M x.n :=
      h2q3ctk_sum (f := fun j => ((jobs j).p.rows*(jobs j).p.inner)^(jobs j).p.depth+
        ((jobs j).p.inner*(jobs j).p.cols)^(jobs j).p.depth+2*(jobs j).b.count+20) hT
        fun j hj => (hB j hj).2.2
    unfold h2QTileTime h2QDenseTime h2q3ctkG
    omega

end Main

/-- (caps) The space cap and the off-regular clock. -/
theorem h2q3ct_caps_done : type_of% @h2q3ct_caps := by
  intro M ps W
  obtain ⟨s, k, hsk⟩ := h2q3ctk_pb_poly_of (h2q3ctk_pbCells M W)
  refine ⟨s, k, polyBound s k, fun _ => le_rfl, fun pars => h2q3ctkG M W (parN pars), ?_⟩
  intro lim x _ hp hn source plan b hb mem live r fr I rr frr jp lt zt spc jobs h
  obtain ⟨h1, h2⟩ := h2q3ctk_main h
  have h3 := hsk x
  refine ⟨by omega, by omega, fun _ => h2⟩

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2q3ct_caps_done

end

/-! ### merged from `FrontierH2_Q3_CsrTilesKCtx` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs` tiles: `h2q3ct_ctx`

The width constant `W` is chosen from the menu constant `Z` (indices, coefficient words, scales)
and two `n`-polynomials that do not depend on `W`: `A(n)` (the region, `hi+200 ≤ A·(w+1)`) and
`V(n) = SB·polyBound h2Q3ValK h2Q3ValK [n]` (the values `|Σ A·B| ≤ inner^d·max|B|`). With
`L = log₂ n` and `w = W·(L+2)`, every quantity `≤ 2^s(n+1)^k ≤ 2^(s+k(L+1))` sits below `2^(w-1)`
(minus the divisor bits `≤ Z·(2V+1+V·L)`, `V = h2Q3VolK`) once `W ≥ s+k+3V·Z+140`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The menu constant: indices, coefficient words and scales. -/
def h2q3ctkZ (M : H2MMenu) : ℕ :=
  2+M.tiles.length+(M.tiles.map fun a => (a.words.map Int.natAbs).sum+a.formula.scale.toNat).sum

theorem h2q3ctk_Z_word (M : H2MMenu) {e : ℕ} {a : SelectorArenaMenuAction} (ha : M.tiles[e]? = some a) :
    e < h2q3ctkZ M ∧ (∀ z ∈ a.words, z.natAbs < h2q3ctkZ M) ∧ a.formula.scale.toNat < h2q3ctkZ M := by
  have hm := List.mem_of_getElem? ha
  have he : e < M.tiles.length := (List.getElem?_eq_some_iff.1 ha).1
  have h1 := List.le_sum_of_mem (List.mem_map_of_mem
    (f := fun a : SelectorArenaMenuAction => (a.words.map Int.natAbs).sum+a.formula.scale.toNat) hm)
  unfold h2q3ctkZ
  refine ⟨by omega, fun z hz => ?_, by omega⟩
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := Int.natAbs) hz)
  omega

theorem h2q3ctk_scale_le (M : H2MMenu) (e : ℕ) : h2q3cjScale M e < h2q3ctkZ M := by
  unfold h2q3cjScale
  cases h : M.tiles[e]? with
  | none => simp only [Option.map_none, Option.getD_none]; unfold h2q3ctkZ; omega
  | some a => simpa using (h2q3ctk_Z_word M h).2.2

/-- The `W`-free region polynomial. -/
def h2q3ctkA (M : H2MMenu) (n : ℕ) : ℕ :=
  4*h2q3ctkK n+h2q3ctkK n*h2q3ctkK n*(h2q3ctkK n+18+h2q3ctkS M n)+328

/-- The value polynomial. -/
def h2q3ctkV (M : H2MMenu) (n : ℕ) : ℕ := h2q3ctkS M n*polyBound h2Q3ValK h2Q3ValK [n]

theorem h2q3ctk_pbA (M : H2MMenu) : h2q3ctkPB (h2q3ctkA M) :=
  h2q3ctk_pb_add (h2q3ctk_pb_add (h2q3ctk_pb_mul (h2q3ctk_pb_const 4) h2q3ctk_pbK)
    (h2q3ctk_pb_mul (h2q3ctk_pb_mul h2q3ctk_pbK h2q3ctk_pbK)
      (h2q3ctk_pb_add (h2q3ctk_pb_add h2q3ctk_pbK (h2q3ctk_pb_const 18)) (h2q3ctk_pbS M))))
    (h2q3ctk_pb_const 328)

theorem h2q3ctk_pbV (M : H2MMenu) : h2q3ctkPB (h2q3ctkV M) :=
  h2q3ctk_pb_mul (h2q3ctk_pbS M) (h2q3ctk_pb_poly _ _)

theorem h2q3ctk_HB_le (M : H2MMenu) (W n : ℕ) :
    h2q3ctkHB M W n+328 ≤ h2q3ctkA M n*(h2q3ctkW W n+1) := by
  unfold h2q3ctkHB h2q3ctkA
  set K := h2q3ctkK n
  set w := h2q3ctkW W n
  set S := h2q3ctkS M n
  have h1 : K*K*w ≤ (4*K+K*K*(K+18+S)+328)*w := Nat.mul_le_mul_right _ (by nlinarith)
  have e1 : K*K*(K+17+w+S) = K*K*(K+17+S)+K*K*w := by ring
  have e2 : (4*K+K*K*(K+18+S)+328)*(w+1) = 4*K+K*K*(K+17+S)+K*K+328+
      (4*K+K*K*(K+18+S)+328)*w := by ring
  omega

theorem h2q3ctk_exp {f : ℕ → ℕ} {s k : ℕ} (hf : ∀ n, f n ≤ 2^s*(n+1)^k) (n : ℕ) :
    f n ≤ 2^(s+k*(Nat.log 2 n+1)) := by
  have h1 : n+1 ≤ 2^(Nat.log 2 n+1) := Nat.lt_pow_succ_log_self (by norm_num) n
  calc f n ≤ 2^s*(n+1)^k := hf n
    _ ≤ 2^s*(2^(Nat.log 2 n+1))^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 k)
    _ = 2^(s+k*(Nat.log 2 n+1)) := by rw [← pow_mul, ← pow_add, mul_comm (Nat.log 2 n+1)]

theorem h2q3ctk_logK (n : ℕ) :
    Nat.log 2 (h2q3ctkK n) ≤ 2*h2Q3VolK+h2Q3VolK*Nat.log 2 n := by
  have h1 : h2q3ctkK n ≤ 2^(2*h2Q3VolK+h2Q3VolK*Nat.log 2 n) := by
    have := h2q3ctk_exp (f := h2q3ctkK) (s := h2Q3VolK) (k := h2Q3VolK)
      (fun n => by simp [h2q3ctkK, polyBound]) n
    refine this.trans (Nat.pow_le_pow_right (by norm_num) ?_)
    have e : h2Q3VolK*(Nat.log 2 n+1) = h2Q3VolK*Nat.log 2 n+h2Q3VolK := by ring
    omega
  calc Nat.log 2 (h2q3ctkK n) ≤ Nat.log 2 (2^(2*h2Q3VolK+h2Q3VolK*Nat.log 2 n)) :=
        Nat.log_mono_right h1
    _ = _ := Nat.log_pow (by norm_num) _

theorem h2q3ctk_signed {w : ℕ} {z : ℤ} (h : z.natAbs < 2^(w-1)) : h2QSigned w z := by
  unfold h2QSigned
  have h' : ((z.natAbs : ℕ) : ℤ) < ((2^(w-1) : ℕ) : ℤ) := by exact_mod_cast h
  rw [Int.natCast_natAbs] at h'
  push_cast at h'
  obtain ⟨h1, h2⟩ := abs_lt.mp h'
  exact ⟨h1.le, h2⟩

/-! ## The operands -/

section Ops

variable {W : ℕ} {M : H2MMenu} {ps : PlanStage} {lim : Limits} {x : OracleInst}
  [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem : ℕ → ℤ} {live : Set ℤ} {r fr : ℕ}
  {I : H2Q3CIn x hp} {rr frr jp lt zt spc : ℕ}

theorem h2q3ctk_A_abs (q : Fin I.ng × ℕ × ℕ) (u c : ℕ) : (h2q3ctA I M q u c).natAbs ≤ 1 := by
  unfold h2q3ctA; split_ifs <;> simp

theorem h2q3ctk_B_abs
    (h : H2Q3CJCAt W M ps lim x hp hn source plan b hb mem live r fr I rr frr jp lt zt spc)
    (q : Fin I.ng × ℕ × ℕ) (c v : ℕ) :
    (h2q3ctB I M mem q c v).natAbs ≤ polyBound h2Q3ValK h2Q3ValK [x.n] := by
  have hO := h.2.2.2.2.1.2.2.2.2.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hB⟩ := hO.2.2.2.2.2.2.2
  unfold h2q3ctB
  split_ifs with hc
  · exact hB q.1 ⟨c, hc.1⟩ ⟨_, hc.2⟩
  · simp



theorem h2q3ctk_entry (M : H2MMenu) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    (O : H2MOwner D) (g : Fin O.groups) : ∃ a, M.tiles[h2Q3CEntry M O g]? = some a := by
  have hl : 0 < M.tiles.length := by
    rw [← M.hTiles.length_eq]
    exact List.length_pos_of_ne_nil M.hNonempty
  unfold h2Q3CEntry
  split_ifs with h
  · exact ⟨_, List.getElem?_eq_getElem h⟩
  · exact ⟨_, List.getElem?_eq_getElem hl⟩

theorem h2q3ctk_sum_abs (m P : ℕ) (f g : ℕ → ℤ) (hf : ∀ c, (f c).natAbs ≤ 1)
    (hg : ∀ c, (g c).natAbs ≤ P) : (∑ c ∈ Finset.range m, f c*g c).natAbs ≤ m*P := by
  calc (∑ c ∈ Finset.range m, f c*g c).natAbs ≤ ∑ c ∈ Finset.range m, (f c*g c).natAbs :=
        Int.natAbs_sum_le _ _
    _ ≤ ∑ _c ∈ Finset.range m, P := Finset.sum_le_sum fun c _ => by
        rw [Int.natAbs_mul]; simpa using Nat.mul_le_mul (hf c) (hg c)
    _ = m*P := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

theorem h2q3ctk_log_div (M : H2MMenu) (e d : ℕ) :
    Nat.log 2 (h2q3cjDiv M e d) ≤ h2q3ctkZ M*d := by
  have h1 : h2q3cjDiv M e d ≤ 2^(h2q3ctkZ M*d) := by
    unfold h2q3cjDiv
    rw [pow_mul]
    exact Nat.pow_le_pow_left ((h2q3ctk_scale_le M e).le.trans (Nat.lt_two_pow_self).le) d
  calc Nat.log 2 (h2q3cjDiv M e d) ≤ Nat.log 2 (2^(h2q3ctkZ M*d)) := Nat.log_mono_right h1
    _ = _ := Nat.log_pow (by norm_num) _


theorem h2q3ctk_jobCtx
    (h : H2Q3CJCAt W M ps lim x hp hn source plan b hb mem live r fr I rr frr jp lt zt spc)
    (j : ℕ) (hj : j < (h2q3cjJobs I M).length) (L s2 k2 : ℕ) (hL : L = Nat.log 2 x.n)
    (hV : h2q3ctkV M x.n ≤ 2^(s2+k2*(L+1)))
    (hVe : s2+k2*(L+1)+h2q3ctkZ M*(2*h2Q3VolK+1+h2Q3VolK*L)+3 ≤ h2q3cjW W x) :
    let q := (h2q3cjJobs I M)[j]'hj; let Sh := h2q3ctSh I M q
    (∃ a, M.tiles[Sh.e]? = some a) ∧ Nat.log 2 (h2q3cjDiv M Sh.e Sh.d)+2 ≤ h2q3cjW W x ∧
    (∀ u < h2q3cjR I M q.1, ∀ v < h2q3cjC I M q.1,
      (∑ c ∈ Finset.range (h2q3cjInner M Sh.e^Sh.d),
        h2q3ctA I M q u c*h2q3ctB I M mem q c v).natAbs < 2^h2q3cjBits M (h2q3cjW W x) Sh.e Sh.d) ∧
    (∀ u c, h2QSigned (h2q3cjW W x) (h2q3ctA I M q u c)) ∧
    (∀ c v, h2QSigned (h2q3cjW W x) (h2q3ctB I M mem q c v)) := by
  intro q Sh
  have hq : q ∈ h2q3cjJobs I M := List.getElem_mem hj
  have hd : Sh.d ≤ Nat.log 2 (h2q3ctkK x.n)+1 := h2q3ctk_depth h hq
  have hlK := h2q3ctk_logK x.n
  rw [← hL] at hlK
  obtain ⟨a, ha⟩ : ∃ a, M.tiles[Sh.e]? = some a := h2q3ctk_entry M I.O (I.gs q.1)
  have hdiv : Nat.log 2 (h2q3cjDiv M Sh.e Sh.d) ≤ h2q3ctkZ M*Sh.d := h2q3ctk_log_div M _ _
  have hV1 : 64 ≤ h2Q3VolK := by unfold h2Q3VolK h2Q3ValK; norm_num
  have hZd : h2q3ctkZ M*Sh.d ≤ h2q3ctkZ M*(2*h2Q3VolK+1+h2Q3VolK*L) :=
    Nat.mul_le_mul_left _ (by omega)
  have hZ2 : 2 ≤ h2q3ctkZ M := by unfold h2q3ctkZ; omega
  have hZL : h2q3ctkZ M*2 ≤ h2q3ctkZ M*(2*h2Q3VolK+1+h2Q3VolK*L) :=
    Nat.mul_le_mul_left _ (by omega)
  have hdivw : Nat.log 2 (h2q3cjDiv M Sh.e Sh.d)+2 ≤ h2q3cjW W x := by omega
  have hPV : polyBound h2Q3ValK h2Q3ValK [x.n] ≤ h2q3ctkV M x.n := by
    unfold h2q3ctkV
    have : 0 < h2q3ctkS M x.n := by
      unfold h2q3ctkS h2q3ctkSB
      exact Nat.mul_pos (Nat.pow_pos (by unfold h2q3ctkQ; omega))
        (Nat.pow_pos (by omega))
    exact Nat.le_mul_of_pos_left _ this
  have hpos := h2q3ctb_tile_pos M a (List.mem_of_getElem? ha)
  have hinQ : h2q3cjInner M Sh.e ≤ h2q3ctkQ M := by
    have hQ := h2q3ctk_Q M Sh.e
    have er : h2q3cjRows M Sh.e = a.rows := by unfold h2q3cjRows; rw [ha]; rfl
    have : h2q3cjInner M Sh.e ≤ h2q3cjRows M Sh.e*h2q3cjInner M Sh.e :=
      Nat.le_mul_of_pos_left _ (by rw [er]; exact hpos.1)
    omega
  have hE := h2q3ctk_E_le M Sh.d _ hd
  have hQ1 : 1 ≤ 4*h2q3ctkQ M := by unfold h2q3ctkQ; omega
  have hin : h2q3cjInner M Sh.e^Sh.d ≤ h2q3ctkS M x.n :=
    ((Nat.pow_le_pow_left (show h2q3cjInner M Sh.e ≤ 4*h2q3ctkQ M by omega) Sh.d).trans
      (Nat.pow_le_pow_right hQ1 (by omega))).trans hE
  have hVw : 2^(s2+k2*(L+1)) < 2^(h2q3cjW W x-1) :=
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  refine ⟨⟨a, ha⟩, hdivw, ?_, fun u c => h2q3ctk_signed ?_, fun c v => h2q3ctk_signed ?_⟩
  · intro u _ v _
    have h1 := h2q3ctk_sum_abs (h2q3cjInner M Sh.e^Sh.d) (polyBound h2Q3ValK h2Q3ValK [x.n])
      (fun c => h2q3ctA I M q u c) (fun c => h2q3ctB I M mem q c v)
      (fun c => h2q3ctk_A_abs q u c) (fun c => h2q3ctk_B_abs h q c v)
    have h2 : h2q3cjInner M Sh.e^Sh.d*polyBound h2Q3ValK h2Q3ValK [x.n] ≤ h2q3ctkV M x.n :=
      Nat.mul_le_mul_right _ hin
    have h3 : 2^(s2+k2*(L+1)) < 2^h2q3cjBits M (h2q3cjW W x) Sh.e Sh.d :=
      Nat.pow_lt_pow_right (by norm_num) (by unfold h2q3cjBits; omega)
    exact lt_of_le_of_lt (h1.trans (h2.trans hV)) h3
  · have := h2q3ctk_A_abs (M := M) q u c
    have : 1 < 2^(h2q3cjW W x-1) := Nat.one_lt_two_pow (by omega)
    omega
  · have := h2q3ctk_B_abs h q c v
    omega

end Ops

/-- (proved) The slab is at most `89·n^4` under the input guard. -/
theorem h2q3ctk_slab_le {x : OracleInst} [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
    (hsp : (x.s*x.p)^4 ≤ x.n) : slabWidth x hp ≤ 89*x.n^4 := by
  rw [← h2WidthMax_eq x hp]
  unfold h2WidthMax
  set pars := foldedScratchOracleTask.pars x
  have eN : parN pars = x.n := rfl
  have eS : parS pars = x.s := rfl
  have eP : parP pars = x.p := rfl
  have hmid : h2Mid pars ≤ x.n := by
    unfold h2Mid
    rw [eS, eP]
    have h1 : x.s*x.p ≤ x.n := by
      rcases Nat.eq_zero_or_pos (x.s*x.p) with h0|h0
      · omega
      · exact (Nat.le_self_pow (by norm_num) _).trans hsp
    have h2 : Nat.clog 4 (x.s*x.p) ≤ x.s*x.p :=
      Nat.clog_le_of_le_pow (Nat.lt_pow_self (by norm_num)).le
    omega
  have hceil : ⌈(10107/1000 : ℝ)*((h2Mid pars : ℕ) : ℝ)⌉₊ ≤ 11*h2Mid pars := by
    apply Nat.ceil_le.mpr
    push_cast
    have : (0 : ℝ) ≤ h2Mid pars := by positivity
    linarith
  have hf : 2*(h2Mid pars+(⌈(10107/1000 : ℝ)*((h2Mid pars : ℕ) : ℝ)⌉₊-h2Mid pars))+1 ≤ 22*x.n+1 := by
    omega
  have hdiv : (parN pars+parS pars-1)/parS pars ≤ x.n := by
    rw [eN, eS]
    rcases Nat.eq_zero_or_pos x.s with h0|h0
    · rw [h0]; simp
    · apply Nat.div_le_of_le_mul
      obtain ⟨a,ha⟩ : ∃ a, x.s = a+1 := ⟨x.s-1,by omega⟩
      obtain ⟨c,hc⟩ : ∃ c, x.n = c+1 := ⟨x.n-1,by omega⟩
      rw [ha,hc,show c+1+(a+1)-1 = c+a+1 by omega]
      nlinarith [Nat.zero_le (a*c)]
  rw [eN] at hdiv ⊢
  calc (parN pars+parS pars-1)/parS pars*(x.n*x.n)*
        (2*(h2Mid pars+(⌈(10107/1000 : ℝ)*((h2Mid pars : ℕ) : ℝ)⌉₊-h2Mid pars))+1)
      ≤ (x.n*(x.n*x.n))*(22*x.n+1) := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by rw [eN]; exact hdiv)) hf
    _ ≤ 89*x.n^4 := by
        have : x.n^3 ≤ x.n^4 := Nat.pow_le_pow_right hn (by norm_num)
        have e : x.n*(x.n*x.n)*(22*x.n+1) = 22*x.n^4+x.n^3 := by ring
        omega

/-- (ctx) The width constant. -/
theorem h2q3ctk_ctx_main (M : H2MMenu) (ps : PlanStage) : ∃ W : ℕ,
    ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
      (mem : ℕ → ℤ) (live : Set ℤ) (r fr : ℕ) (I : H2Q3CIn x hp) (rr frr jp lt zt spc : ℕ),
      (h2q3ctWordNeed W (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word →
      H2Q3CJCAt W M ps lim x hp hn source plan b hb mem live r fr I rr frr jp lt zt spc →
      H2Q3CTCtx I M (h2q3cjW W x) lim mem := by
  obtain ⟨s1, k1, hA⟩ := h2q3ctk_pbA M
  obtain ⟨s2, k2, hV⟩ := h2q3ctk_pbV M
  refine ⟨s1+k1+s2+k2+3*h2Q3VolK*h2q3ctkZ M+140, ?_⟩
  intro lim x inst hp hn source plan b hb mem live r fr I rr frr jp lt zt spc hword h
  set Z := h2q3ctkZ M with hZ
  set W := s1+k1+s2+k2+3*h2Q3VolK*Z+140 with hW
  set L := Nat.log 2 x.n with hL
  have ew : h2q3cjW W x = W*(L+2) := rfl
  set w := h2q3cjW W x with hw
  have hZ1 : 1 ≤ Z := by rw [hZ]; unfold h2q3ctkZ; omega
  have hwW : 2*W ≤ w := by rw [ew]; nlinarith
  have hp2 : ∀ a, a ≤ w-1 → 2^a ≤ 2^(w-1) := fun a ha => Nat.pow_le_pow_right (by norm_num) ha
  -- the values
  have hVx := h2q3ctk_exp hV x.n
  have hAx := h2q3ctk_exp hA x.n
  rw [← hL] at hVx hAx
  have hV1 : 64 ≤ h2Q3VolK := by unfold h2Q3VolK h2Q3ValK; norm_num
  have hVZ : Z ≤ h2Q3VolK*Z := Nat.le_mul_of_pos_left _ (by omega)
  have e3 : 3*h2Q3VolK*Z = 3*(h2Q3VolK*Z) := by ring
  have hVe : s2+k2*(L+1)+Z*(2*h2Q3VolK+1+h2Q3VolK*L)+3 ≤ w := by
    have h1 := Nat.mul_le_mul_right (L+2) (show s2+k2+3*h2Q3VolK*Z+140 ≤ W by omega)
    have e1 : (s2+k2+3*h2Q3VolK*Z+140)*(L+2) =
        s2*(L+2)+k2*(L+1)+k2+3*(h2Q3VolK*Z*L)+6*(h2Q3VolK*Z)+140*(L+2) := by ring
    have e2 : Z*(2*h2Q3VolK+1+h2Q3VolK*L) = 2*(h2Q3VolK*Z)+Z+h2Q3VolK*Z*L := by ring
    have : s2 ≤ s2*(L+2) := Nat.le_mul_of_pos_right _ (by omega)
    rw [ew]; omega
  have h132 : 2*(2*x.n)^132 < 2^(w-1) := by
    have h1 : 2*x.n < 2^(L+2) := by
      have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) x.n
      rw [← hL] at this; rw [pow_succ]; omega
    have h2 : (2*x.n)^132 < (2^(L+2))^132 := Nat.pow_lt_pow_left h1 (by norm_num)
    have h3 : 132*(L+2)+1 ≤ w-1 := by
      have := Nat.mul_le_mul_right (L+2) (show 140 ≤ W by omega)
      rw [ew]; omega
    have h4 := hp2 _ h3
    rw [pow_succ] at h4
    rw [← pow_mul, mul_comm (L+2) 132] at h2
    omega
  have hHead : 2*h2q3cjHi M w (h2q3cjShapes I M)+slabWidth x hp+200 ≤ 2^(w-1) := by
    have hI : I.At M ps lim hn source plan b hb mem live rr frr := h.2.2.2.2.1
    have hOwn := hI.2.2.2.2.1
    obtain ⟨_,_,_,_,hNat,-⟩ := hOwn
    obtain ⟨_,_,_,_,_,_,_,_,_,hDA,-⟩ := hNat
    obtain ⟨ctx,_,_,_,hCtx,-⟩ := hDA
    obtain ⟨fr0,stop,hF,-⟩ := hCtx
    have hslab := h2q3ctk_slab_le hp hn hF.1.guard.2.2
    have h1 : h2q3cjHi M w (h2q3cjShapes I M)-128 ≤ h2q3ctkHB M W x.n := h2q3ctk_hi h
    have h2 := h2q3ctk_HB_le M W x.n
    have h3 : h2q3ctkW W x.n+1 ≤ (W+1)*(L+2) := by
      show W*(L+2)+1 ≤ _; nlinarith
    have h4 : (W+1)*(L+2) ≤ 2^W*2^(L+1) := Nat.mul_le_mul (Nat.lt_two_pow_self)
      (Nat.lt_two_pow_self (n := L+1))
    have h5 : h2q3ctkA M x.n*(h2q3ctkW W x.n+1) ≤ 2^(s1+k1*(L+1))*(2^W*2^(L+1)) :=
      Nat.mul_le_mul hAx (h3.trans h4)
    have h6 : s1+k1*(L+1)+(W+(L+1))+2 ≤ w-1 := by
      have h7 := Nat.mul_le_mul_right (L+1) (show s1+k1+5 ≤ W by omega)
      have e1 : (s1+k1+5)*(L+1) = s1*(L+1)+k1*(L+1)+5*(L+1) := by ring
      have e2 : W*(L+2) = W*(L+1)+W := by ring
      have : s1 ≤ s1*(L+1) := Nat.le_mul_of_pos_right _ (by omega)
      rw [ew]; omega
    have h8 : 2^(s1+k1*(L+1))*(2^W*2^(L+1))*2^2 ≤ 2^(w-1) := by
      rw [← pow_add, ← pow_add, ← pow_add]; exact hp2 _ h6
    have hn4 : 356*x.n^4 ≤ (2*x.n)^132 := by
      rw [mul_pow]
      have e1 : x.n^4 ≤ x.n^132 := Nat.pow_le_pow_right hn (by norm_num)
      have e2 : (356 : ℕ) ≤ 2^132 := by norm_num
      exact Nat.mul_le_mul e2 e1
    have h11 : 2^11 ≤ 2^(w-1) := hp2 _ (by omega)
    norm_num at h8 h11
    omega
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
  · -- 2(2n)^132 < 2^(w-1)
    have h1 : 2*x.n < 2^(L+2) := by
      have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) x.n
      rw [← hL] at this; rw [pow_succ]; omega
    have h2 : (2*x.n)^132 < (2^(L+2))^132 := Nat.pow_lt_pow_left h1 (by norm_num)
    have h3 : 132*(L+2)+1 ≤ w-1 := by
      have := Nat.mul_le_mul_right (L+2) (show 140 ≤ W by omega)
      rw [ew]; omega
    have h4 := hp2 _ h3
    rw [pow_succ] at h4
    rw [← pow_mul, mul_comm (L+2) 132] at h2
    have h5 : 2*(2*x.n)^132 < 2^(w-1) := by omega
    exact_mod_cast h5
  · -- the word size
    exact (h2q3ctWordNeed_ge W _).trans hword
  · -- the top of the region
    exact hHead
  · -- the menu
    intro e a ha
    obtain ⟨z1, z2, -⟩ := h2q3ctk_Z_word M ha
    have hZw : 2^Z ≤ 2^(w-1) := hp2 _ (by omega)
    have hZ2 : Z < 2^Z := Nat.lt_two_pow_self
    exact ⟨by omega, fun z hz => h2q3ctk_signed (by have := z2 z hz; omega)⟩
  · -- the jobs
    intro j hj
    exact h2q3ctk_jobCtx h j hj L s2 k2 hL hVx hVe

/-- (ctx) -/
theorem h2q3ct_ctx_done : type_of% @h2q3ct_ctx := h2q3ctk_ctx_main

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2q3ct_ctx_done

end

/-! ### merged from `FrontierH2_Q3_CsrTilesLists` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs` tiles: `h2q3ct_lists`

The request and offset lists, the fold table and the spec words of the placed jobs, from JC and
the placed jobs (`H2Q3CTJobAt`).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

section Lists

variable {W : ℕ} {M : H2MMenu} {ps : PlanStage} {lim : Limits} {x : OracleInst}
  [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem : ℕ → ℤ} {live : Set ℤ} {r fr : ℕ}
  {I : H2Q3CIn x hp} {rr frr jp lt zt spc : ℕ} {jobs : ℕ → SelectorTileScheduledJob (h2q3cjW W x)}

theorem h2q3ctl_shape_get (j : ℕ) (hj : j < (h2q3cjJobs I M).length) :
    (h2q3cjShapes I M)[j]'(by simpa [h2q3cjShapes] using hj) =
      h2q3ctSh I M ((h2q3cjJobs I M)[j]) := by
  simp [h2q3cjShapes, h2q3ctSh]

theorem h2q3ctl_spec (j : ℕ) (hj : j < (h2q3cjJobs I M).length)
    (J : SelectorTileScheduledJob (h2q3cjW W x))
    (hJ : H2Q3CTJobAt I M (h2q3cjW W x) mem j (h2q3cjJobs I M)[j] J) :
    h2QSpecWords J (h2q3cjBase (h2q3cjShapes I M)+11*j)
      ((((h2q3cjShapes I M)[j]?).map (·.e)).getD 0) =
    h2q3cjSpecWords M (h2q3cjW W x) (h2q3cjShapes I M) j
      ((h2q3cjShapes I M)[j]'(by simpa [h2q3cjShapes] using hj)) := by
  obtain ⟨hpJ, -, htab, hdiv, hbits, hreq, hres, hcnt, hids, hoff, htile, hdesc, hscat, -⟩ := hJ
  rw [h2q3ctl_shape_get j hj] at *
  have hS : (h2q3cjShapes I M)[j]? = some (h2q3ctSh I M ((h2q3cjJobs I M)[j])) := by
    rw [List.getElem?_eq_getElem (by simpa [h2q3cjShapes] using hj), h2q3ctl_shape_get j hj]
  rw [hS]
  simp only [h2QSpecWords, SelectorTileScheduledJob.dispatchRowArgs, h2q3cjSpecWords, hpJ,
    hids, hoff, htile, hreq, hres, hcnt, hdiv, hbits, hdesc, hscat, htab, Option.map_some,
    Option.getD_some]
  simp [h2q3cjArena, h2q3cjSt]
  trace_state

theorem h2q3ctl_main
    (h : H2Q3CTHyp W M ps lim x hp hn source plan b hb mem live r fr I rr frr jp lt zt spc jobs) :
    ∃ qPtr oPtr : ℕ → ℕ, H2Q3CListsAt (h2q3ctTiles I M (h2q3cjW W x) jobs) (h2q3cjZl I) qPtr oPtr
      mem live lt zt spc r := by
  obtain ⟨hAt, hC, hJobs⟩ := h
  have hAt' := hAt
  obtain ⟨hSeg, hSpan, hfrr, hr6, hI, hjp, hjpS, hjpSeg, hzt, hFold, hlt, hltS, hspc, hspcS, hPer⟩ :=
    hAt'
  have hex : ∀ j, ∃ qp op : ℕ, ∀ hj : j < (h2q3cjJobs I M).length,
      Seg mem (lt+2*j) [(qp : ℤ),(op : ℤ)] ∧ qp+(h2q3ctSh I M ((h2q3cjJobs I M)[j])).c ≤ r ∧
      oracleLightDenseSpan live qp (h2q3ctSh I M ((h2q3cjJobs I M)[j])).c ∧
      op+(h2q3ctSh I M ((h2q3cjJobs I M)[j])).c ≤ r ∧
      oracleLightDenseSpan live op (h2q3ctSh I M ((h2q3cjJobs I M)[j])).c ∧
      ∀ i < (h2q3ctSh I M ((h2q3cjJobs I M)[j])).c, mem (qp+i) = (jobs j).request i ∧
        mem (op+i) = (jobs j).offset i := by
    intro j
    by_cases hj : j < (h2q3cjJobs I M).length
    · obtain ⟨-, qp, op, hseg, hq1, hq2, ho1, ho2, hall⟩ := hPer j hj
      have hsh := h2q3ctl_shape_get (I := I) (M := M) j hj
      refine ⟨qp, op, fun _ => ⟨hseg, ?_, ?_, ?_, ?_, ?_⟩⟩
      · simpa [hsh] using hq1
      · simpa [hsh] using hq2
      · simpa [hsh] using ho1
      · simpa [hsh] using ho2
      · intro i hi
        obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hI2, -⟩ := hJobs j hj
        obtain ⟨hreq, p, hinc, hoffs, -⟩ := hI2 i hi
        obtain ⟨hm1, p', hinc', hm2⟩ := hall i (by rw [hsh]; exact hi)
        simp only [hsh] at hm2
        have hpp : p' = p := by rw [hinc] at hinc'; exact (Option.some.inj hinc').symm
        subst hpp
        refine ⟨?_, ?_⟩
        · rw [hm1, hreq]
        · rw [hm2, hoffs]
    · exact ⟨0, 0, fun h => absurd h hj⟩
  choose qp op hq using hex
  refine ⟨qp, op, ?_⟩
  have hw : h2q3cjWidth (h2q3cjShapes I M) = (h2q3cjF I).length :=
    h2q3ctb_cnt_sum I M (h2q3ctb_row_lt I hI) (h2q3ctb_job_lt I hI)
  refine ⟨hlt, hltS, fun j hj => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨hseg, hq1, hq2, ho1, ho2, hall⟩ := hq j hj
    have hc : ((h2q3ctTiles I M (h2q3cjW W x) jobs).jobs j).b.count = (h2q3ctSh I M ((h2q3cjJobs I M)[j])).c :=
      (hJobs j hj).2.2.2.2.2.2.2.1
    refine ⟨hseg, fun i hi => hall i (hc ▸ hi), ?_, ?_, ?_, ?_⟩ <;> rw [hc]
    · exact hq1
    · exact hq2
    · exact ho1
    · exact ho2
  · show zt+h2q3cjWidth (h2q3cjShapes I M) ≤ r
    rw [hw]; exact hzt
  · show H2QFoldAt mem live zt (h2q3cjWidth (h2q3cjShapes I M)) (h2q3cjZl I)
    rw [hw]; exact hFold
  · exact hspc
  · exact hspcS
  · intro j hj
    obtain ⟨hs, -⟩ := hPer j hj
    have := h2q3ctl_spec j hj (jobs j) (hJobs j hj)
    show Seg mem (spc+20*j) (h2QSpecWords (jobs j) (h2q3cjBase (h2q3cjShapes I M)+11*j) _)
    exact this ▸ hs

end Lists

/-- (lists) -/
theorem h2q3ct_lists_done : type_of% @h2q3ct_lists := by
  intro W M ps lim x _ hp hn source plan b hb mem live r fr I rr frr jp lt zt spc jobs h
  exact h2q3ctl_main h

#print axioms h2q3ct_lists_done

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrTilesFinal` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-! `h2q3cj_tiles_of_parts` with the proved parts. -/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- (composition) JC gives `H2Q3CJobsP` for the constants of the parts. -/
theorem h2q3cj_tiles_final (M : H2MMenu) (ps : PlanStage) :
    ∃ (W s k : ℕ) (R : List ℕ → ℕ) (_ : ∀ pars, R pars ≤ polyBound s k pars) (gC : List ℕ → ℕ),
      ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
        (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
        (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ) (r fr : ℕ),
        (h2q3ctWordNeed W (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word →
        H2Q3CJC W M ps lim x hp hn source plan b hb mem live r fr →
        H2Q3CJobsP W R gC M ps lim x hp hn source plan b hb mem live r fr := by
  obtain ⟨W, hW⟩ := h2q3ct_ctx_done M ps
  obtain ⟨s, k, R, hR, gC, hCap⟩ := h2q3ct_caps_done M ps W
  refine ⟨W, s, k, R, hR, gC, ?_⟩
  intro lim x _ hp hn source plan b hb mem live r fr hWd hJC
  obtain ⟨I, rr, frr, jp, lt, zt, spc, hAt⟩ := hJC
  have hC := hW lim x hp hn source plan b hb mem live r fr I rr frr jp lt zt spc hWd hAt
  obtain ⟨jobs, hJobs⟩ := h2q3ct_job_done hAt hC
  have hH : H2Q3CTHyp W M ps lim x hp hn source plan b hb mem live r fr I rr frr jp lt zt spc jobs :=
    ⟨hAt, hC, hJobs⟩
  obtain ⟨qPtr, oPtr, hL⟩ := h2q3ct_lists_done hH
  obtain ⟨hcells, hregion, hoff⟩ :=
    hCap lim x hp hn source plan b hb mem live r fr I rr frr jp lt zt spc jobs hH
  have hAt' := hAt
  obtain ⟨hSeg, hSpan, hfrr, hr6, hI, -⟩ := hAt'
  obtain ⟨hRS, hRSpan, hfro, hrr3, hOwned, hRows⟩ := hI
  exact ⟨rr, frr, I.ro, I.fro, I.rd, I.frd, I.ng, I.grp, I.rOff, I.aOff, I.rowT, jp, I.D, I.hc, I.F,
    I.Tp, I.G, I.O, I.gs, I.slot, I.valPtr, I.rl, I.sk, I.rPtr, I.aPtr, I.rw, I.il, I.wPtr, I.iPtr,
    h2q3ctTiles I M (h2q3cjW W x) jobs, h2q3ctSOf I M (h2q3cjW W x) jobs, h2q3ctRb I M,
    h2q3ctCb I M, lt, zt, spc, h2q3cjBank (h2q3cjShapes I M), h2q3ctCell I M, h2q3cjZl I, qPtr, oPtr,
    hSeg, hSpan, hfrr, hr6, hRS, hRSpan, hfro, hrr3, hOwned, hRows, h2q3ct_plan_done hH,
    h2q3ct_compact_done hH, hL, h2q3ct_pure_done hH, h2q3ct_lay_done hH, hcells, hregion, hoff⟩


#print axioms h2q3cj_tiles_final

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrJobsScatterMath` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JB: pure facts of the compact scatter

The job list is the concatenation over records of the grids (`h2q3cjsJobsOf`); the block of record
`s` starts at `h2q3cjsJb s`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

section Jobs

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (I : H2Q3CIn x hp) (M : H2MMenu)

/-- The jobs of record `s`. -/
def h2q3cjsJobsOf (s : Fin I.ng) : List (Fin I.ng × ℕ × ℕ) :=
  (List.range (h2q3cjNR I M s)).flatMap fun rb =>
    (List.range (h2q3cjNC I M s)).map fun cb => (s,rb,cb)

theorem h2q3cjsJobs_eq : h2q3cjJobs I M = (List.finRange I.ng).flatMap (h2q3cjsJobsOf I M) := rfl

/-- The grid of one record, row-major. -/
theorem h2q3cjsJobsOf_eq (s : Fin I.ng) :
    h2q3cjsJobsOf I M s = (List.range (h2q3cjNR I M s*h2q3cjNC I M s)).map
      fun t => (s,t/h2q3cjNC I M s,t%h2q3cjNC I M s) := by
  unfold h2q3cjsJobsOf
  generalize h2q3cjNC I M s = c
  generalize h2q3cjNR I M s = n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ih, Nat.succ_mul, List.range_add, List.map_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_map]
    congr 1
    refine List.map_congr_left fun cb hcb => ?_
    have hc : cb < c := List.mem_range.mp hcb
    have hc0 : 0 < c := by omega
    have h1 : (n*c+cb)/c = n := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hc0, Nat.div_eq_of_lt hc]; simp
    have h2 : (n*c+cb)%c = cb := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
    simp [h1, h2]

theorem h2q3cjsJobsOf_fst (s : Fin I.ng) (q : Fin I.ng × ℕ × ℕ) (h : q ∈ h2q3cjsJobsOf I M s) :
    q.1 = s := by
  unfold h2q3cjsJobsOf at h
  simp only [List.mem_flatMap, List.mem_map] at h
  obtain ⟨_, _, _, _, rfl⟩ := h
  rfl

/-- Start of the block of record `s` in the job list. -/
def h2q3cjsJb (s : Fin I.ng) : ℕ :=
  (((List.finRange I.ng).filter fun s' => s' < s).flatMap (h2q3cjsJobsOf I M)).length

/-- Record `s` has jobs. -/
def h2q3cjsHas (s : Fin I.ng) : Prop := 0 < h2q3cjNR I M s*h2q3cjNC I M s

theorem h2q3cjsFin_split (n : ℕ) (s : Fin n) :
    ∃ B : List (Fin n), List.finRange n = ((List.finRange n).filter fun s' => s' < s) ++ s :: B ∧
      ∀ s' ∈ B, s < s' := by
  have hm : s ∈ List.finRange n := List.mem_finRange s
  obtain ⟨A, B, hAB⟩ := List.append_of_mem hm
  have hp := List.pairwise_lt_finRange n
  rw [hAB] at hp
  have hA : ∀ a ∈ A, a < s := fun a ha =>
    (List.pairwise_append.mp hp).2.2 a ha s (by simp)
  have hB : ∀ b ∈ B, s < b := fun b hb => by
    have := (List.pairwise_append.mp hp).2.1
    simp only [List.pairwise_cons] at this
    exact this.1 b hb
  refine ⟨B, ?_, hB⟩
  have hf : (List.finRange n).filter (fun s' => decide (s' < s)) = A := by
    rw [hAB, List.filter_append, List.filter_cons]
    have e1 : A.filter (fun s' => decide (s' < s)) = A := List.filter_eq_self.mpr (by simpa using hA)
    have e2 : B.filter (fun s' => decide (s' < s)) = [] :=
      List.filter_eq_nil_iff.mpr (fun b hb => by have := hB b hb; simp; omega)
    simp [e1, e2]
  rw [hf]; exact hAB

theorem h2q3cjsJobs_split (s : Fin I.ng) :
    ∃ B : List (Fin I.ng × ℕ × ℕ), h2q3cjJobs I M =
      ((((List.finRange I.ng).filter fun s' => s' < s).flatMap (h2q3cjsJobsOf I M)) ++
        h2q3cjsJobsOf I M s) ++ B ∧ ∀ q ∈ B, s < q.1 := by
  obtain ⟨B, hB, hBs⟩ := h2q3cjsFin_split I.ng s
  refine ⟨B.flatMap (h2q3cjsJobsOf I M), ?_, ?_⟩
  · rw [h2q3cjsJobs_eq]
    conv_lhs => rw [hB]
    rw [List.flatMap_append, List.flatMap_cons]
    simp [List.append_assoc]
  · intro q hq
    obtain ⟨s', hs', hq'⟩ := List.mem_flatMap.mp hq
    have := h2q3cjsJobsOf_fst I M s' q hq'
    rw [this]; exact hBs s' hs'

theorem h2q3cjsJobs_pre (s : Fin I.ng) :
    ∀ q ∈ ((List.finRange I.ng).filter fun s' => s' < s).flatMap (h2q3cjsJobsOf I M), q.1 < s := by
  intro q hq
  obtain ⟨s', hs', hq'⟩ := List.mem_flatMap.mp hq
  rw [h2q3cjsJobsOf_fst I M s' q hq']
  simpa using (List.mem_filter.mp hs').2

theorem h2q3cjsJobs_get (s : Fin I.ng) {rb cb : ℕ} (hrb : rb < h2q3cjNR I M s)
    (hcb : cb < h2q3cjNC I M s) :
    (h2q3cjJobs I M)[h2q3cjsJb I M s+(rb*h2q3cjNC I M s+cb)]? = some (s,rb,cb) := by
  obtain ⟨B, hB, -⟩ := h2q3cjsJobs_split I M s
  rw [hB, List.getElem?_append_left (by
      rw [List.length_append, h2q3cjsJobsOf_eq, List.length_map, List.length_range]
      have : rb*h2q3cjNC I M s+cb < h2q3cjNR I M s*h2q3cjNC I M s := by
        calc rb*h2q3cjNC I M s+cb < rb*h2q3cjNC I M s+h2q3cjNC I M s := by omega
          _ = (rb+1)*h2q3cjNC I M s := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ hrb
      unfold h2q3cjsJb at *; omega),
    List.getElem?_append_right (by unfold h2q3cjsJb; omega)]
  rw [show h2q3cjsJb I M s+(rb*h2q3cjNC I M s+cb)-
      (((List.finRange I.ng).filter fun s' => s' < s).flatMap (h2q3cjsJobsOf I M)).length =
      rb*h2q3cjNC I M s+cb by unfold h2q3cjsJb; omega, h2q3cjsJobsOf_eq]
  have hc0 : 0 < h2q3cjNC I M s := by omega
  have hlt : rb*h2q3cjNC I M s+cb < h2q3cjNR I M s*h2q3cjNC I M s := by
    calc rb*h2q3cjNC I M s+cb < rb*h2q3cjNC I M s+h2q3cjNC I M s := by omega
      _ = (rb+1)*h2q3cjNC I M s := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hrb
  have h1 : (rb*h2q3cjNC I M s+cb)/h2q3cjNC I M s = rb := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hc0, Nat.div_eq_of_lt hcb]; simp
  have h2 : (rb*h2q3cjNC I M s+cb)%h2q3cjNC I M s = cb := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hcb]
  simp [List.getElem?_range hlt, h1, h2]

theorem h2q3cjsJobs_index (s : Fin I.ng) {j rb cb : ℕ}
    (h : (h2q3cjJobs I M)[j]? = some (s,rb,cb)) :
    rb < h2q3cjNR I M s ∧ cb < h2q3cjNC I M s ∧ j = h2q3cjsJb I M s+(rb*h2q3cjNC I M s+cb) := by
  obtain ⟨B, hB, hBs⟩ := h2q3cjsJobs_split I M s
  have hpre := h2q3cjsJobs_pre I M s
  set A := ((List.finRange I.ng).filter fun s' => s' < s).flatMap (h2q3cjsJobsOf I M) with hA
  have hAl : A.length = h2q3cjsJb I M s := rfl
  rw [hB] at h
  by_cases hj : j < A.length
  · rw [List.getElem?_append_left (by rw [List.length_append]; omega),
      List.getElem?_append_left hj] at h
    have := hpre _ (List.mem_of_getElem? h)
    simp at this
  by_cases hj2 : j < A.length+(h2q3cjsJobsOf I M s).length
  · rw [List.getElem?_append_left (by rw [List.length_append]; omega),
      List.getElem?_append_right (by omega)] at h
    rw [h2q3cjsJobsOf_eq] at h hj2
    simp only [List.length_map, List.length_range] at hj2
    have hlt : j-A.length < h2q3cjNR I M s*h2q3cjNC I M s := by omega
    rw [List.getElem?_map, List.getElem?_range hlt] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and] at h
    obtain ⟨h1, h2⟩ := h
    have hc0 : 0 < h2q3cjNC I M s := by
      rcases Nat.eq_zero_or_pos (h2q3cjNC I M s) with h0 | h0
      · rw [h0] at hlt; simp at hlt
      · exact h0
    have hd := Nat.div_add_mod (j-A.length) (h2q3cjNC I M s)
    have hm := Nat.mod_lt (j-A.length) hc0
    refine ⟨?_, ?_, ?_⟩
    · rw [← h1]; exact (Nat.div_lt_iff_lt_mul hc0).mpr hlt
    · rw [← h2]; exact hm
    · rw [h1, h2, Nat.mul_comm (h2q3cjNC I M s) rb] at hd
      omega
  · rw [List.getElem?_append_right (by rw [List.length_append]; omega)] at h
    have := hBs _ (List.mem_of_getElem? h)
    simp at this

/-! ### The stream -/

/-- The job index of the incidence `p` of record `s` (`L` if the record has no jobs). -/
def h2q3cjsJobOf (s : Fin I.ng) (p : Fin (h2QReqs x hp) × ℕ) : ℕ :=
  if 0 < h2q3cjNR I M s*h2q3cjNC I M s then
    h2q3cjsJb I M s+((p.2/h2q3cjR I M s)*h2q3cjNC I M s+I.D.job p.1/h2q3cjC I M s)
  else (h2q3cjJobs I M).length

/-- The table entry of an incidence: `(z, job, row mod R, job mod C)`. -/
def h2q3cjsEnt (s : Fin I.ng) (p : Fin (h2QReqs x hp) × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (p.1.val, h2q3cjsJobOf I M s p,
    if 0 < h2q3cjNR I M s*h2q3cjNC I M s then p.2%h2q3cjR I M s else 0,
    if 0 < h2q3cjNR I M s*h2q3cjNC I M s then I.D.job p.1%h2q3cjC I M s else 0)

/-- The table of the stream. -/
def h2q3cjsSq : List (ℕ × ℕ × ℕ × ℕ) :=
  (List.finRange I.ng).flatMap fun s => (I.il s).map (h2q3cjsEnt I M s)

theorem h2q3cjsSq_map_fst : (h2q3cjsSq I M).map (·.1) = h2q3cjF I := by
  unfold h2q3cjsSq h2q3cjF
  rw [List.map_flatMap]
  refine List.flatMap_congr fun s _ => ?_
  simp [List.map_map, Function.comp_def, h2q3cjsEnt]

theorem h2q3cjsSq_split (s : Fin I.ng) :
    ∃ B : List (Fin I.ng), (∀ s' ∈ B, s < s') ∧ h2q3cjsSq I M =
      ((((List.finRange I.ng).filter fun s' => s' < s).flatMap fun s' =>
        (I.il s').map (h2q3cjsEnt I M s')) ++ (I.il s).map (h2q3cjsEnt I M s)) ++
      B.flatMap (fun s' => (I.il s').map (h2q3cjsEnt I M s')) := by
  obtain ⟨B, hB, hBs⟩ := h2q3cjsFin_split I.ng s
  refine ⟨B, hBs, ?_⟩
  unfold h2q3cjsSq
  conv_lhs => rw [hB]
  rw [List.flatMap_append, List.flatMap_cons]
  simp [List.append_assoc]

theorem h2q3cjsPos_eq (s : Fin I.ng) :
    h2q3cjPos I s 0 = (((List.finRange I.ng).filter fun s' => s' < s).flatMap fun s' =>
        (I.il s').map (h2q3cjsEnt I M s')).length := by
  unfold h2q3cjPos
  rw [List.length_flatMap]
  simp [Function.comp_def]

theorem h2q3cjsSq_get (s : Fin I.ng) {t : ℕ} (ht : t < (I.il s).length) :
    (h2q3cjsSq I M)[h2q3cjPos I s t]? = some (h2q3cjsEnt I M s (I.il s)[t]) := by
  obtain ⟨B, -, hB⟩ := h2q3cjsSq_split I M s
  rw [hB]
  have h0 := h2q3cjsPos_eq I M s
  have : h2q3cjPos I s t = h2q3cjPos I s 0+t := by simp [h2q3cjPos]
  rw [this, h0]
  rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega)]
  simp [ht]

theorem h2q3cjs_ceil_lt {n a R : ℕ} (hR : 0 < R) (ha : a < n) : a/R < (n+R-1)/R := by
  rw [Nat.div_lt_iff_lt_mul hR]
  have h1 := Nat.div_add_mod (n+R-1) R
  have h2 := Nat.mod_lt (n+R-1) hR
  rw [Nat.mul_comm] at h1
  omega

theorem h2q3cjs_pos_of_ceil {n R : ℕ} (h : 0 < (n+R-1)/R) : 0 < R := by
  rcases Nat.eq_zero_or_pos R with h0 | h0
  · subst h0; simp at h
  · exact h0

theorem h2q3cjsEnt_valid {s : Fin I.ng} (hs : 0 < h2q3cjNR I M s*h2q3cjNC I M s)
    {p : Fin (h2QReqs x hp) × ℕ} (hrow : p.2 < (I.rw s).length) (hjob : I.D.job p.1 < I.D.cols) :
    p.2/h2q3cjR I M s < h2q3cjNR I M s ∧ I.D.job p.1/h2q3cjC I M s < h2q3cjNC I M s ∧
    (h2q3cjJobs I M)[h2q3cjsJobOf I M s p]? =
      some (s,p.2/h2q3cjR I M s,I.D.job p.1/h2q3cjC I M s) := by
  have hNR : 0 < h2q3cjNR I M s := Nat.pos_of_mul_pos_right hs
  have hNC : 0 < h2q3cjNC I M s := Nat.pos_of_mul_pos_left hs
  have hR : 0 < h2q3cjR I M s := h2q3cjs_pos_of_ceil hNR
  have hC : 0 < h2q3cjC I M s := h2q3cjs_pos_of_ceil hNC
  have h1 : p.2/h2q3cjR I M s < h2q3cjNR I M s := h2q3cjs_ceil_lt hR hrow
  have h2 : I.D.job p.1/h2q3cjC I M s < h2q3cjNC I M s := h2q3cjs_ceil_lt hC hjob
  refine ⟨h1, h2, ?_⟩
  unfold h2q3cjsJobOf
  rw [if_pos hs]
  exact h2q3cjsJobs_get I M s h1 h2

theorem h2q3cjsJobOf_eq_iff {s : Fin I.ng} {p : Fin (h2QReqs x hp) × ℕ}
    (hrow : p.2 < (I.rw s).length) (hjob : I.D.job p.1 < I.D.cols) {j : ℕ} {q : Fin I.ng × ℕ × ℕ}
    (hq : (h2q3cjJobs I M)[j]? = some q) :
    h2q3cjsJobOf I M s p = j ↔
      (s = q.1 ∧ p.2/h2q3cjR I M s = q.2.1 ∧ I.D.job p.1/h2q3cjC I M s = q.2.2) := by
  obtain ⟨q1, q2, q3⟩ := q
  by_cases hs : 0 < h2q3cjNR I M s*h2q3cjNC I M s
  · obtain ⟨v1, v2, v3⟩ := h2q3cjsEnt_valid I M hs hrow hjob
    constructor
    · intro h
      rw [h, hq] at v3
      simp only [Option.some.injEq, Prod.mk.injEq] at v3
      obtain ⟨a, b, c⟩ := v3
      exact ⟨a.symm, b.symm, c.symm⟩
    · rintro ⟨a, b, c⟩
      subst a
      obtain ⟨u1, u2, u3⟩ := h2q3cjsJobs_index I M s hq
      unfold h2q3cjsJobOf
      rw [if_pos hs]
      simp only at b c
      rw [b, c]; omega
  · have hnl : h2q3cjsJobOf I M s p = (h2q3cjJobs I M).length := by
      unfold h2q3cjsJobOf; rw [if_neg hs]
    have hj : j < (h2q3cjJobs I M).length := by
      by_contra hc
      rw [List.getElem?_eq_none (by omega)] at hq
      simp at hq
    constructor
    · intro h; omega
    · rintro ⟨a, b, c⟩
      subst a
      obtain ⟨u1, u2, u3⟩ := h2q3cjsJobs_index I M s hq
      exfalso; apply hs
      exact Nat.mul_pos (by omega) (by omega)

/-- The job index at stream position `k`. -/
def h2q3cjsJobAt (k : ℕ) : ℕ := ((h2q3cjsSq I M).getD k (0,0,0,0)).2.1

theorem h2q3cjsJobAt_get {s : Fin I.ng} {t : ℕ} (ht : t < (I.il s).length) :
    h2q3cjsJobAt I M (h2q3cjPos I s t) = h2q3cjsJobOf I M s (I.il s)[t] := by
  unfold h2q3cjsJobAt
  rw [List.getD_eq_getElem?_getD, h2q3cjsSq_get I M s ht]
  rfl

theorem h2q3cjs_occ
    (hrowA : ∀ s p, p ∈ I.il s → p.2 < (I.rw s).length) (hjobA : ∀ z, I.D.job z < I.D.cols)
    {j : ℕ} {q : Fin I.ng × ℕ × ℕ} (hq : (h2q3cjJobs I M)[j]? = some q) :
    (List.range (h2q3cjsSq I M).length).filter (fun k => decide (h2q3cjsJobAt I M k = j)) =
      (h2q3cjIdx I M q).map (h2q3cjPos I q.1) := by
  obtain ⟨B, hBs, hB⟩ := h2q3cjsSq_split I M q.1
  set SA := ((List.finRange I.ng).filter fun s' => s' < q.1).flatMap fun s' =>
    (I.il s').map (h2q3cjsEnt I M s') with hSA
  set SM := (I.il q.1).map (h2q3cjsEnt I M q.1) with hSM
  set SB := B.flatMap (fun s' => (I.il s').map (h2q3cjsEnt I M s')) with hSB
  have hA : SA.length = h2q3cjPos I q.1 0 := (h2q3cjsPos_eq I M q.1).symm
  have hMl : SM.length = (I.il q.1).length := by simp [hSM]
  have hother : ∀ (s' : Fin I.ng), s' ≠ q.1 → ∀ p ∈ I.il s', h2q3cjsJobOf I M s' p ≠ j := by
    intro s' hne p hp h
    have := (h2q3cjsJobOf_eq_iff I M (hrowA s' p hp) (hjobA p.1) hq).mp h
    exact hne this.1
  have hSAj : ∀ e ∈ SA, e.2.1 ≠ j := by
    intro e he
    obtain ⟨s', hs', he'⟩ := List.mem_flatMap.mp he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he'
    have : s' < q.1 := by simpa using (List.mem_filter.mp hs').2
    exact hother s' (ne_of_lt this) p hp
  have hSBj : ∀ e ∈ SB, e.2.1 ≠ j := by
    intro e he
    obtain ⟨s', hs', he'⟩ := List.mem_flatMap.mp he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he'
    exact hother s' (ne_of_gt (hBs s' hs')) p hp
  have hlen : (h2q3cjsSq I M).length = SA.length+SM.length+SB.length := by
    rw [hB]; simp; omega
  rw [hlen, List.range_add, List.range_add, List.filter_append, List.filter_append,
    List.filter_map, List.filter_map]
  have e1 : List.filter (fun k => decide (h2q3cjsJobAt I M k = j)) (List.range SA.length) = [] := by
    refine List.filter_eq_nil_iff.mpr fun k hk => ?_
    have hk' := List.mem_range.mp hk
    have : h2q3cjsJobAt I M k = (SA[k]'hk').2.1 := by
      unfold h2q3cjsJobAt
      rw [List.getD_eq_getElem?_getD, hB, List.getElem?_append_left (by simp; omega),
        List.getElem?_append_left hk', List.getElem?_eq_getElem hk']
      rfl
    simp only [this, decide_eq_true_eq]
    exact hSAj _ (List.getElem_mem hk')
  have e3 : List.filter ((fun k => decide (h2q3cjsJobAt I M k = j)) ∘ fun x => SA.length+SM.length+x)
      (List.range SB.length) = [] := by
    refine List.filter_eq_nil_iff.mpr fun k hk => ?_
    have hk' := List.mem_range.mp hk
    have : h2q3cjsJobAt I M (SA.length+SM.length+k) = (SB[k]'hk').2.1 := by
      unfold h2q3cjsJobAt
      rw [List.getD_eq_getElem?_getD, hB, List.getElem?_append_right (by simp)]
      simp only [List.length_append]
      rw [show SA.length+SM.length+k-(SA.length+SM.length) = k by omega,
        List.getElem?_eq_getElem hk']
      rfl
    simp only [Function.comp, this, decide_eq_true_eq]
    exact hSBj _ (List.getElem_mem hk')
  have e2 : List.filter ((fun k => decide (h2q3cjsJobAt I M k = j)) ∘ fun x => SA.length+x)
      (List.range SM.length) = h2q3cjIdx I M q := by
    unfold h2q3cjIdx
    rw [hMl]
    refine List.filter_congr fun t ht => ?_
    have ht' : t < (I.il q.1).length := List.mem_range.mp ht
    have hpt : SA.length+t = h2q3cjPos I q.1 t := by rw [hA]; simp [h2q3cjPos]
    simp only [Function.comp, hpt, h2q3cjsJobAt_get I M ht']
    have hp := List.getElem_mem ht'
    rw [List.getElem?_eq_getElem ht']
    simp only [Option.map_some, Option.getD_some]
    have := h2q3cjsJobOf_eq_iff I M (hrowA _ _ hp) (hjobA _) hq
    by_cases hc : h2q3cjsJobOf I M q.1 (I.il q.1)[t] = j
    · have := this.mp hc
      simp [hc, this.2.1, this.2.2]
    · have hn : ¬ ((I.il q.1)[t].2/h2q3cjR I M q.1 = q.2.1 ∧
          I.D.job (I.il q.1)[t].1/h2q3cjC I M q.1 = q.2.2) := fun h' => hc (this.mpr ⟨rfl, h'⟩)
      simp [hc, hn]
  rw [e1, e3, e2]
  simp only [List.nil_append, List.append_nil, List.map_nil]
  refine List.map_congr_left fun t _ => ?_
  rw [hA]; simp [h2q3cjPos]

end Jobs

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrJobsPlanJobs` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JA (`plan_of`): the job list as a union of prefixes

`JP n` is the list of jobs of the first `n` records; the job list is `JP ng`, and the jobs of record
`n` start at index `|JP n| = h2q3cjpPre n`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section Jobs

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (I : H2Q3CIn x hp) (M : H2MMenu)

def h2q3cjpJP (M : H2MMenu) (n : ℕ) : List (Fin I.ng × ℕ × ℕ) :=
  (List.range n).flatMap fun j => if h : j < I.ng then h2q3cjsJobsOf I M ⟨j,h⟩ else []

theorem h2q3cjpJP_succ (n : ℕ) :
    h2q3cjpJP I M (n+1) = h2q3cjpJP I M n ++ (if h : n < I.ng then h2q3cjsJobsOf I M ⟨n,h⟩ else []) := by
  simp [h2q3cjpJP, List.range_succ]

theorem h2q3cjpJP_len (n : ℕ) : (h2q3cjpJP I M n).length = h2q3cjpPre I M n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [h2q3cjpJP_succ, List.length_append, ih]
    unfold h2q3cjpPre
    rw [Finset.sum_range_succ]
    congr 1
    unfold h2q3cjpF
    split_ifs with h
    · rw [h2q3cjsJobsOf_eq]; simp [h2q3cjpNN]
    · rfl

theorem h2q3cjpJobs_eq : h2q3cjJobs I M = h2q3cjpJP I M I.ng := by
  rw [h2q3cjsJobs_eq]
  unfold h2q3cjpJP
  rw [← List.map_coe_finRange_eq_range, List.flatMap_map]
  refine List.flatMap_congr fun s _ => ?_
  simp [s.2]

theorem h2q3cjpJP_prefix {m k : ℕ} (h : m ≤ k) : h2q3cjpJP I M m <+: h2q3cjpJP I M k := by
  induction k, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ k hk ih =>
    rw [h2q3cjpJP_succ]
    exact ih.trans (List.prefix_append _ _)

theorem h2q3cjpJobs_getElem?_JP {m j : ℕ} (hm : m ≤ I.ng) (hj : j < (h2q3cjpJP I M m).length) :
    (h2q3cjJobs I M)[j]? = (h2q3cjpJP I M m)[j]? := by
  rw [h2q3cjpJobs_eq]
  obtain ⟨t, ht⟩ := h2q3cjpJP_prefix I M hm
  rw [← ht, List.getElem?_append_left hj]

theorem h2q3cjpJobs_new {n : ℕ} (hn : n < I.ng) {rb cb : ℕ} (hrb : rb < h2q3cjNR I M ⟨n,hn⟩)
    (hcb : cb < h2q3cjNC I M ⟨n,hn⟩) :
    (h2q3cjJobs I M)[h2q3cjpPre I M n+(rb*h2q3cjNC I M ⟨n,hn⟩+cb)]? = some (⟨n,hn⟩,rb,cb) := by
  have hc0 : 0 < h2q3cjNC I M ⟨n,hn⟩ := by omega
  have hlt : rb*h2q3cjNC I M ⟨n,hn⟩+cb < h2q3cjNR I M ⟨n,hn⟩*h2q3cjNC I M ⟨n,hn⟩ := by
    calc rb*h2q3cjNC I M ⟨n,hn⟩+cb < rb*h2q3cjNC I M ⟨n,hn⟩+h2q3cjNC I M ⟨n,hn⟩ := by omega
      _ = (rb+1)*h2q3cjNC I M ⟨n,hn⟩ := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hrb
  have hlen : (h2q3cjpJP I M (n+1)).length =
      h2q3cjpPre I M n+h2q3cjNR I M ⟨n,hn⟩*h2q3cjNC I M ⟨n,hn⟩ := by
    rw [h2q3cjpJP_len, h2q3cjpPre_succ I M hn]
  rw [h2q3cjpJobs_getElem?_JP I M (m := n+1) (by omega) (by omega), h2q3cjpJP_succ,
    List.getElem?_append_right (by rw [h2q3cjpJP_len]; omega)]
  simp only [dif_pos hn]
  rw [h2q3cjpJP_len, show h2q3cjpPre I M n+(rb*h2q3cjNC I M ⟨n,hn⟩+cb)-h2q3cjpPre I M n =
    rb*h2q3cjNC I M ⟨n,hn⟩+cb by omega, h2q3cjsJobsOf_eq]
  have h1 : (rb*h2q3cjNC I M ⟨n,hn⟩+cb)/h2q3cjNC I M ⟨n,hn⟩ = rb := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hc0, Nat.div_eq_of_lt hcb]; simp
  have h2 : (rb*h2q3cjNC I M ⟨n,hn⟩+cb)%h2q3cjNC I M ⟨n,hn⟩ = cb := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hcb]
  simp [List.getElem?_range hlt, h1, h2]

end Jobs

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrJobsPlanPass2` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JA (`plan_of`): pass 2 (the job table and the shape table)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2q3cjp_upd7 (μ : ℕ → ℤ) (a b : ℕ) (hab : a+3 ≤ b) (v0 v1 v2 w0 w1 w2 w3 : ℤ) :
    Seg (Function.update (Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update μ a v0) (a+1) v1) (a+2) v2) b w0) (b+1) w1) (b+2) w2)
      (b+3) w3) a [v0,v1,v2] ∧
    Seg (Function.update (Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update μ a v0) (a+1) v1) (a+2) v2) b w0) (b+1) w1) (b+2) w2)
      (b+3) w3) b [w0,w1,w2,w3] ∧
    ∀ x, (x < a ∨ (a+3 ≤ x ∧ x < b) ∨ b+4 ≤ x) →
      Function.update (Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update μ a v0) (a+1) v1) (a+2) v2) b w0) (b+1) w1) (b+2) w2)
      (b+3) w3 x = μ x := by
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun x hx => ?_⟩
  · simp only [List.length_cons, List.length_nil] at hi
    interval_cases i <;> simp [Function.update_apply] <;> omega
  · simp only [List.length_cons, List.length_nil] at hi
    interval_cases i <;> simp [Function.update_apply] <;> omega
  · simp only [Function.update_apply]
    split_ifs <;> first | rfl | omega

section Pass2

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (I : H2Q3CIn x hp) (M : H2MMenu)

def h2q3cjpJrow (q : Fin I.ng × ℕ × ℕ) : List ℤ := [(q.1.val : ℤ),(q.2.1 : ℤ),(q.2.2 : ℤ)]

def h2q3cjpGrow (q : Fin I.ng × ℕ × ℕ) : List ℤ :=
  [(h2q3cjEntry I M q.1 : ℤ),(h2q3cjDepth I M q.1 : ℤ),(h2q3cjR I M q.1 : ℤ),
    (h2q3cjC I M q.1 : ℤ)]

/-- The invariant of pass 2 after `n` jobs. `a1`, `a12`, `a13`, `a26`: the registers it passes
on. -/
def H2cjpInv2 (mem1 : ℕ → ℤ) (r1 : Set ℤ) (sh jp gt a1 a12 a13 a26 n : ℕ) (σ : State)
    (r : Set ℤ) : Prop :=
  σ.loc 11 = sh ∧ σ.loc 24 = jp ∧ σ.loc 25 = gt ∧ σ.loc 1 = a1 ∧ σ.loc 12 = a12 ∧
  σ.loc 13 = a13 ∧ σ.loc 26 = a26 ∧ σ.loc 27 = n ∧ r1 ⊆ r ∧ (∀ x < jp, σ.mem x = mem1 x) ∧
  (∀ j q, j < n → (h2q3cjJobs I M)[j]? = some q →
    Seg σ.mem (jp+3*j) (h2q3cjpJrow I q) ∧ Seg σ.mem (gt+4*j) (h2q3cjpGrow I M q)) ∧
  (∀ c < 3*n, ((jp+c : ℕ) : ℤ) ∈ r) ∧ (∀ c < 4*n, ((gt+c : ℕ) : ℤ) ∈ r)

set_option maxHeartbeats 16000000 in
theorem h2q3cjp_round_in {lim : Limits} {P : Program} {d : ℕ} {mem1 : ℕ → ℤ} {r1 : Set ℤ}
    {sh jp gt a1 a12 a13 a26 L n : ℕ} (hsw : (lim.space : ℤ) ≤ lim.word)
    (h100 : (100 : ℤ) ≤ lim.word) (hL : (h2q3cjJobs I M).length = L) (hjpgt : jp+3*L ≤ gt)
    (hroom : gt+4*L+5 ≤ lim.space) (hnL : n < L) {q : Fin I.ng × ℕ × ℕ}
    (hq : (h2q3cjJobs I M)[n]? = some q) {σ : State} {r : Set ℤ}
    (hI : H2cjpInv2 I M mem1 r1 sh jp gt a1 a12 a13 a26 n σ r)
    (h14 : σ.loc 14 = q.1.val) (h28 : σ.loc 28 = q.2.1) (h29 : σ.loc 29 = q.2.2)
    (h17 : σ.loc 17 = (h2q3cjEntry I M q.1 : ℕ)) (h18 : σ.loc 18 = (h2q3cjDepth I M q.1 : ℕ))
    (h19 : σ.loc 19 = (h2q3cjR I M q.1 : ℕ)) (h20 : σ.loc 20 = (h2q3cjC I M q.1 : ℕ)) :
    IEnds lim P d h2q3cjpInner σ r 120 fun σ' r' =>
      H2cjpInv2 I M mem1 r1 sh jp gt a1 a12 a13 a26 (n+1) σ' r' ∧ ∀ y, y ≠ 27 → σ'.loc y = σ.loc y := by
  obtain ⟨l11, l24, l25, l1, l12, l13, l26, l27, hr1, hfr, hjobs, hlj, hlg⟩ := hI
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  have hk : ∀ c : ℕ, c ≤ 100 → (c : ℤ) ≤ lim.word := fun c hc =>
    le_trans (by exact_mod_cast hc) h100
  have eIdx : ∀ (σ' : State) (r' : Set ℤ) (a i A J c o : ℕ), σ'.loc a = A → σ'.loc i = J →
      c ≤ 100 → o ≤ 100 → A+c*J+o ≤ lim.space →
      ESR lim σ' r' (v a +' k c *' v i +' k o) ((A+c*J+o : ℕ) : ℤ) :=
    fun σ' r' a i A J c o ha hi hc ho hb => ESR.cjpIdx c o ha hi (hk _ hc) (hk _ ho) (hW _ hb)
  have eIdx0 : ∀ (σ' : State) (r' : Set ℤ) (a i A J c : ℕ), σ'.loc a = A → σ'.loc i = J →
      c ≤ 100 → A+c*J ≤ lim.space → ESR lim σ' r' (v a +' k c *' v i) ((A+c*J : ℕ) : ℤ) :=
    fun σ' r' a i A J c ha hi hc hb => ESR.cjpIdx0 c ha hi (hk _ hc) (hW _ hb)
  have hn3 : 3*n+3 ≤ 3*L := by omega
  have hn4 : 4*n+4 ≤ 4*L := by omega
  unfold h2q3cjpInner
  -- the seven stores
  refine IEnds.h2crStore (b := jp+3*n) (z := (q.1.val : ℤ))
    (eIdx0 σ r 24 27 jp n 3 l24 l27 (by norm_num) (by omega)) (ESR.var h14) (by omega)
    (by tcost) ?_
  set σ1 : State := { σ with mem := Function.update σ.mem (jp+3*n) (q.1.val : ℤ) } with hσ1
  refine IEnds.h2crStore (b := jp+3*n+1) (z := (q.2.1 : ℤ))
    (eIdx σ1 _ 24 27 jp n 3 1 l24 l27 (by norm_num) (by norm_num) (by omega)) (ESR.var h28)
    (by omega) (by tcost) ?_
  set σ2 : State := { σ1 with mem := Function.update σ1.mem (jp+3*n+1) (q.2.1 : ℤ) } with hσ2
  refine IEnds.h2crStore (b := jp+3*n+2) (z := (q.2.2 : ℤ))
    (eIdx σ2 _ 24 27 jp n 3 2 l24 l27 (by norm_num) (by norm_num) (by omega)) (ESR.var h29)
    (by omega) (by tcost) ?_
  set σ3 : State := { σ2 with mem := Function.update σ2.mem (jp+3*n+2) (q.2.2 : ℤ) } with hσ3
  refine IEnds.h2crStore (b := gt+4*n) (z := (h2q3cjEntry I M q.1 : ℕ))
    (eIdx0 σ3 _ 25 27 gt n 4 l25 l27 (by norm_num) (by omega)) (ESR.var h17) (by omega)
    (by tcost) ?_
  set σ4 : State := { σ3 with mem := Function.update σ3.mem (gt+4*n) (h2q3cjEntry I M q.1 : ℕ) } with hσ4
  refine IEnds.h2crStore (b := gt+4*n+1) (z := (h2q3cjDepth I M q.1 : ℕ))
    (eIdx σ4 _ 25 27 gt n 4 1 l25 l27 (by norm_num) (by norm_num) (by omega)) (ESR.var h18)
    (by omega) (by tcost) ?_
  set σ5 : State := { σ4 with mem := Function.update σ4.mem (gt+4*n+1) (h2q3cjDepth I M q.1 : ℕ) } with hσ5
  refine IEnds.h2crStore (b := gt+4*n+2) (z := (h2q3cjR I M q.1 : ℕ))
    (eIdx σ5 _ 25 27 gt n 4 2 l25 l27 (by norm_num) (by norm_num) (by omega)) (ESR.var h19)
    (by omega) (by tcost) ?_
  set σ6 : State := { σ5 with mem := Function.update σ5.mem (gt+4*n+2) (h2q3cjR I M q.1 : ℕ) } with hσ6
  refine IEnds.h2crStore (b := gt+4*n+3) (z := (h2q3cjC I M q.1 : ℕ))
    (eIdx σ6 _ 25 27 gt n 4 3 l25 l27 (by norm_num) (by norm_num) (by omega)) (ESR.var h20)
    (by omega) (by tcost) ?_
  set σ7 : State := { σ6 with mem := Function.update σ6.mem (gt+4*n+3) (h2q3cjC I M q.1 : ℕ) } with hσ7
  have l27' : σ7.loc 27 = n := l27
  refine IEnds.h2crSetLast (z := ((n+1 : ℕ) : ℤ))
    (ESR.addN (a := v 27) (b := k 1) (za := n) (zb := 1) (ESR.var l27')
      (ESR.const (hk _ (by norm_num))) (hW _ (by omega))) (by tcost) ?_
  set r' : Set ℤ := insert ((gt+4*n+3 : ℕ) : ℤ) (insert ((gt+4*n+2 : ℕ) : ℤ)
    (insert ((gt+4*n+1 : ℕ) : ℤ) (insert ((gt+4*n : ℕ) : ℤ) (insert ((jp+3*n+2 : ℕ) : ℤ)
    (insert ((jp+3*n+1 : ℕ) : ℤ) (insert ((jp+3*n : ℕ) : ℤ) r)))))) with hr'
  have hsub : r ⊆ r' := fun z hz => by simp [hr', hz]
  obtain ⟨hS1, hS2, hout⟩ := h2q3cjp_upd7 σ.mem (jp+3*n) (gt+4*n) (by omega) (q.1.val : ℤ)
    (q.2.1 : ℤ) (q.2.2 : ℤ) (h2q3cjEntry I M q.1 : ℕ) (h2q3cjDepth I M q.1 : ℕ)
    (h2q3cjR I M q.1 : ℕ) (h2q3cjC I M q.1 : ℕ)
  have hmem : σ7.mem = Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update σ.mem (jp+3*n) (q.1.val : ℤ))
      (jp+3*n+1) (q.2.1 : ℤ)) (jp+3*n+2) (q.2.2 : ℤ)) (gt+4*n) (h2q3cjEntry I M q.1 : ℕ))
      (gt+4*n+1) (h2q3cjDepth I M q.1 : ℕ)) (gt+4*n+2) (h2q3cjR I M q.1 : ℕ))
      (gt+4*n+3) (h2q3cjC I M q.1 : ℕ) := rfl
  have hlocy : ∀ y, y ≠ 27 → ({ σ7 with loc := Function.update σ7.loc 27 ((n+1 : ℕ) : ℤ) } : State).loc y =
      σ.loc y := by
    intro y hy; simp [Function.update_apply, hy]; rfl
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hr1.trans hsub, ?_, ?_, ?_, ?_⟩, hlocy⟩
  · rw [hlocy 11 (by norm_num)]; exact l11
  · rw [hlocy 24 (by norm_num)]; exact l24
  · rw [hlocy 25 (by norm_num)]; exact l25
  · rw [hlocy 1 (by norm_num)]; exact l1
  · rw [hlocy 12 (by norm_num)]; exact l12
  · rw [hlocy 13 (by norm_num)]; exact l13
  · rw [hlocy 26 (by norm_num)]; exact l26
  · simp [Function.update_apply]
  · intro y hy
    show σ7.mem y = mem1 y
    rw [hmem, hout y (Or.inl (by omega))]
    exact hfr y hy
  · intro j q' hj hjq
    by_cases hjn : j < n
    · obtain ⟨b1, b2⟩ := hjobs j q' hjn hjq
      refine ⟨b1.congr fun i hi => ?_, b2.congr fun i hi => ?_⟩
      · have : i < 3 := by simpa [h2q3cjpJrow] using hi
        show σ7.mem _ = _
        rw [hmem, hout _ (Or.inl (by omega))]
      · have : i < 4 := by simpa [h2q3cjpGrow] using hi
        show σ7.mem _ = _
        rw [hmem, hout _ (Or.inr (Or.inl ⟨by omega, by omega⟩))]
    · have hjn' : j = n := by omega
      subst hjn'
      rw [hq] at hjq
      obtain rfl := Option.some.inj hjq
      exact ⟨hS1, hS2⟩
  · intro c hc
    by_cases hc3 : c < 3*n
    · exact hsub (hlj c hc3)
    · have : c = 3*n ∨ c = 3*n+1 ∨ c = 3*n+2 := by omega
      rcases this with rfl | rfl | rfl
      · simp [hr']
      · rw [show jp+(3*n+1) = jp+3*n+1 by omega]; simp [hr']
      · rw [show jp+(3*n+2) = jp+3*n+2 by omega]; simp [hr']
  · intro c hc
    by_cases hc4 : c < 4*n
    · exact hsub (hlg c hc4)
    · have : c = 4*n ∨ c = 4*n+1 ∨ c = 4*n+2 ∨ c = 4*n+3 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · simp [hr']
      · rw [show gt+(4*n+1) = gt+4*n+1 by omega]; simp [hr']
      · rw [show gt+(4*n+2) = gt+4*n+2 by omega]; simp [hr']
      · rw [show gt+(4*n+3) = gt+4*n+3 by omega]; simp [hr']

end Pass2

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrJobsPlanLoops2` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JA (`plan_of`): the grid loops of pass 2
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section Loops2

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (I : H2Q3CIn x hp) (M : H2MMenu)

theorem H2cjpInv2.updL {mem1 : ℕ → ℤ} {r1 : Set ℤ} {sh jp gt a1 a12 a13 a26 n : ℕ} {σ : State}
    {r : Set ℤ} {y : ℕ} (hy : y ≠ 11 ∧ y ≠ 24 ∧ y ≠ 25 ∧ y ≠ 1 ∧ y ≠ 12 ∧ y ≠ 13 ∧ y ≠ 26 ∧ y ≠ 27)
    (w : ℤ) (h : H2cjpInv2 I M mem1 r1 sh jp gt a1 a12 a13 a26 n σ r) :
    H2cjpInv2 I M mem1 r1 sh jp gt a1 a12 a13 a26 n
      { σ with loc := Function.update σ.loc y w } r := by
  obtain ⟨l11, l24, l25, l1, l12, l13, l26, l27, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨y1, y2, y3, y4, y5, y6, y7, y8⟩ := hy
  exact ⟨(Function.update_of_ne (by omega) _ _).trans l11,
    (Function.update_of_ne (by omega) _ _).trans l24,
    (Function.update_of_ne (by omega) _ _).trans l25,
    (Function.update_of_ne (by omega) _ _).trans l1,
    (Function.update_of_ne (by omega) _ _).trans l12,
    (Function.update_of_ne (by omega) _ _).trans l13,
    (Function.update_of_ne (by omega) _ _).trans l26,
    (Function.update_of_ne (by omega) _ _).trans l27, h1, h2, h3, h4, h5⟩

set_option maxHeartbeats 16000000 in
theorem h2q3cjp_loopC {lim : Limits} {P : Program} {d : ℕ} {mem1 : ℕ → ℤ} {r1 : Set ℤ}
    {sh jp gt a1 a12 a13 a26 L n0 NC : ℕ} (hsw : (lim.space : ℤ) ≤ lim.word)
    (h100 : (100 : ℤ) ≤ lim.word) (hL : (h2q3cjJobs I M).length = L) (hjpgt : jp+3*L ≤ gt)
    (hroom : gt+4*L+5 ≤ lim.space) (s : Fin I.ng) (rb : ℕ)
    (hjobs : ∀ cb < NC, (h2q3cjJobs I M)[n0+cb]? = some (s,rb,cb))
    (hNCw : (NC : ℤ) ≤ lim.word) {σ : State} {r : Set ℤ}
    (hI : H2cjpInv2 I M mem1 r1 sh jp gt a1 a12 a13 a26 n0 σ r)
    (h14 : σ.loc 14 = s.val) (h28 : σ.loc 28 = rb) (h16 : σ.loc 16 = NC)
    (h17 : σ.loc 17 = (h2q3cjEntry I M s : ℕ)) (h18 : σ.loc 18 = (h2q3cjDepth I M s : ℕ))
    (h19 : σ.loc 19 = (h2q3cjR I M s : ℕ)) (h20 : σ.loc 20 = (h2q3cjC I M s : ℕ)) :
    IEnds lim P d (Stmt.for 29 (v 16) h2q3cjpInner) σ r (128*NC+7) fun σ' r' =>
      H2cjpInv2 I M mem1 r1 sh jp gt a1 a12 a13 a26 (n0+NC) σ' r' ∧
        ∀ y, y ≠ 27 → y ≠ 29 → σ'.loc y = σ.loc y := by
  have hc0 : Expr.cost (v 16) = 1 := by simp [Expr.cost]
  refine IEnds.forVar (fun j σ' r' => H2cjpInv2 I M mem1 r1 sh jp gt a1 a12 a13 a26 (n0+j) σ' r' ∧
      ∀ y, y ≠ 27 → y ≠ 29 → σ'.loc y = σ.loc y) NC (fun _ => 120) ?_ ?_ ?_ ?_ hNCw ?_
  · refine ⟨H2cjpInv2.updL I M (by omega) _ hI, fun y h1 h2 => ?_⟩
    exact Function.update_of_ne h2 _ _
  · intro j σ1 r1' hj h29 ⟨hI1, hfr1⟩
    have e14 : σ1.loc 14 = s.val := (hfr1 14 (by norm_num) (by norm_num)).trans h14
    have e28 : σ1.loc 28 = rb := (hfr1 28 (by norm_num) (by norm_num)).trans h28
    have e17 : σ1.loc 17 = (h2q3cjEntry I M s : ℕ) := (hfr1 17 (by norm_num) (by norm_num)).trans h17
    have e18 : σ1.loc 18 = (h2q3cjDepth I M s : ℕ) := (hfr1 18 (by norm_num) (by norm_num)).trans h18
    have e19 : σ1.loc 19 = (h2q3cjR I M s : ℕ) := (hfr1 19 (by norm_num) (by norm_num)).trans h19
    have e20 : σ1.loc 20 = (h2q3cjC I M s : ℕ) := (hfr1 20 (by norm_num) (by norm_num)).trans h20
    have hq := hjobs j hj
    have hnL : n0+j < L := by
      rw [← hL]; exact (List.getElem?_eq_some_iff.mp hq).1
    have h2 := h2q3cjp_round_in (P := P) (d := d) I M hsw h100 hL hjpgt hroom hnL hq hI1 e14 e28
      (h29 : σ1.loc 29 = j) e17 e18 e19 e20
    refine h2.mono (by omega) ?_
    rintro σ' r' ⟨hI', hfr'⟩
    refine ⟨(hfr' 29 (by norm_num)).trans h29, ?_, fun y h1 h2' => ?_⟩
    · exact H2cjpInv2.updL I M (by omega) _ hI'
    · show Function.update σ'.loc 29 _ y = _
      rw [Function.update_of_ne h2', hfr' y h1]
      exact hfr1 y h1 h2'
  · intro σ1 r1' h29 ⟨hI1, hfr1⟩
    exact ⟨hI1, hfr1⟩
  · intro j σ1 r1' hj h29 ⟨hI1, hfr1⟩
    have : σ1.loc 16 = NC := (hfr1 16 (by norm_num) (by norm_num)).trans h16
    exact ⟨trivial, by simpa [Expr.val] using this, trivial⟩
  · rw [hc0]
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
    omega

set_option maxHeartbeats 16000000 in
theorem h2q3cjp_loopB {lim : Limits} {P : Program} {d : ℕ} {mem1 : ℕ → ℤ} {r1 : Set ℤ}
    {sh jp gt a1 a12 a13 a26 L n0 NR NC : ℕ} (hsw : (lim.space : ℤ) ≤ lim.word)
    (h100 : (100 : ℤ) ≤ lim.word) (hL : (h2q3cjJobs I M).length = L) (hjpgt : jp+3*L ≤ gt)
    (hroom : gt+4*L+5 ≤ lim.space) (s : Fin I.ng)
    (hjobs : ∀ rb < NR, ∀ cb < NC, (h2q3cjJobs I M)[n0+(rb*NC+cb)]? = some (s,rb,cb))
    (hNCw : (NC : ℤ) ≤ lim.word) (hNRw : (NR : ℤ) ≤ lim.word) {σ : State} {r : Set ℤ}
    (hI : H2cjpInv2 I M mem1 r1 sh jp gt a1 a12 a13 a26 n0 σ r)
    (h14 : σ.loc 14 = s.val) (h15 : σ.loc 15 = NR) (h16 : σ.loc 16 = NC)
    (h17 : σ.loc 17 = (h2q3cjEntry I M s : ℕ)) (h18 : σ.loc 18 = (h2q3cjDepth I M s : ℕ))
    (h19 : σ.loc 19 = (h2q3cjR I M s : ℕ)) (h20 : σ.loc 20 = (h2q3cjC I M s : ℕ)) :
    IEnds lim P d (Stmt.for 28 (v 15) (Stmt.for 29 (v 16) h2q3cjpInner)) σ r
      (NR*(128*NC+15)+6) fun σ' r' =>
      H2cjpInv2 I M mem1 r1 sh jp gt a1 a12 a13 a26 (n0+NR*NC) σ' r' ∧
        ∀ y, y ≠ 27 → y ≠ 28 → y ≠ 29 → σ'.loc y = σ.loc y := by
  have hc0 : Expr.cost (v 15) = 1 := by simp [Expr.cost]
  refine IEnds.forVar (fun i σ' r' => H2cjpInv2 I M mem1 r1 sh jp gt a1 a12 a13 a26 (n0+i*NC) σ' r' ∧
      ∀ y, y ≠ 27 → y ≠ 28 → y ≠ 29 → σ'.loc y = σ.loc y) NR (fun _ => 128*NC+7) ?_ ?_ ?_ ?_ hNRw ?_
  · refine ⟨?_, fun y h1 h2 h3 => Function.update_of_ne h2 _ _⟩
    simpa using H2cjpInv2.updL I M (by omega) _ hI
  · intro i σ1 r1' hi h28 ⟨hI1, hfr1⟩
    have e14 : σ1.loc 14 = s.val := (hfr1 14 (by norm_num) (by norm_num) (by norm_num)).trans h14
    have e16 : σ1.loc 16 = NC := (hfr1 16 (by norm_num) (by norm_num) (by norm_num)).trans h16
    have e17 : σ1.loc 17 = (h2q3cjEntry I M s : ℕ) :=
      (hfr1 17 (by norm_num) (by norm_num) (by norm_num)).trans h17
    have e18 : σ1.loc 18 = (h2q3cjDepth I M s : ℕ) :=
      (hfr1 18 (by norm_num) (by norm_num) (by norm_num)).trans h18
    have e19 : σ1.loc 19 = (h2q3cjR I M s : ℕ) :=
      (hfr1 19 (by norm_num) (by norm_num) (by norm_num)).trans h19
    have e20 : σ1.loc 20 = (h2q3cjC I M s : ℕ) :=
      (hfr1 20 (by norm_num) (by norm_num) (by norm_num)).trans h20
    have h2 := h2q3cjp_loopC (P := P) (d := d) I M hsw h100 hL hjpgt hroom s i
      (n0 := n0+i*NC) (fun cb hcb => by
        have := hjobs i hi cb hcb
        rwa [Nat.add_assoc])
      hNCw hI1 e14 h28 e16 e17 e18 e19 e20
    refine h2.mono (by omega) ?_
    rintro σ' r' ⟨hI', hfr'⟩
    refine ⟨(hfr' 28 (by norm_num) (by norm_num)).trans h28, ?_, fun y h1 h2' h3 => ?_⟩
    · have e : n0+(i+1)*NC = n0+i*NC+NC := by ring
      rw [e]
      exact H2cjpInv2.updL I M (by omega) _ hI'
    · show Function.update σ'.loc 28 _ y = _
      rw [Function.update_of_ne h2', hfr' y h1 h3]
      exact hfr1 y h1 h2' h3
  · intro σ1 r1' h28 ⟨hI1, hfr1⟩
    refine ⟨?_, hfr1⟩
    exact hI1
  · intro i σ1 r1' hi h28 ⟨hI1, hfr1⟩
    have : σ1.loc 15 = NR := (hfr1 15 (by norm_num) (by norm_num) (by norm_num)).trans h15
    exact ⟨trivial, by simpa [Expr.val] using this, trivial⟩
  · rw [hc0]
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
    have : NR*(1+(128*NC+7)+7) = NR*(128*NC+15) := by ring
    omega

end Loops2

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrJobsPlanRound2` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JA (`plan_of`): one record of pass 2
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section Round2

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (I : H2Q3CIn x hp) (M : H2MMenu)

set_option maxHeartbeats 16000000 in
theorem h2q3cjp_round2 {lim : Limits} {P : Program} {d : ℕ} {mem1 : ℕ → ℤ} {r1 : Set ℤ}
    {sh jp gt a1 a12 a13 a26 L : ℕ} (hsw : (lim.space : ℤ) ≤ lim.word)
    (h100 : (100 : ℤ) ≤ lim.word) (hL : (h2q3cjJobs I M).length = L) (hjpgt : jp+3*L ≤ gt)
    (hroom : gt+4*L+5 ≤ lim.space) {n : ℕ} (hn : n < I.ng) (hshjp : sh+6*n+6 ≤ jp)
    (hjp : jp ≤ lim.space)
    (hseg : Seg mem1 (sh+6*n) (h2q3cjpRow I M ⟨n,hn⟩))
    (hlv : ∀ c < 6, ((sh+6*n+c : ℕ) : ℤ) ∈ r1)
    (hNR : (h2q3cjNR I M ⟨n,hn⟩ : ℤ) ≤ lim.word) (hNC : (h2q3cjNC I M ⟨n,hn⟩ : ℤ) ≤ lim.word)
    {σ : State} {r : Set ℤ}
    (hI : H2cjpInv2 I M mem1 r1 sh jp gt a1 a12 a13 a26 (h2q3cjpPre I M n) σ r)
    (h14 : σ.loc 14 = n) :
    IEnds lim P d h2q3cjpP2Body σ r
      (128*(h2q3cjNR I M ⟨n,hn⟩*h2q3cjNC I M ⟨n,hn⟩)+15*h2q3cjNR I M ⟨n,hn⟩+100)
      fun σ' r' => σ'.loc 14 = n ∧
        H2cjpInv2 I M mem1 r1 sh jp gt a1 a12 a13 a26 (h2q3cjpPre I M (n+1)) σ' r' := by
  set s : Fin I.ng := ⟨n,hn⟩ with hs
  have hI' := hI
  obtain ⟨l11, l24, l25, l1, l12, l13, l26, l27, hr1, hfr, hjobs, hlj, hlg⟩ := hI'
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  have hk : ∀ c : ℕ, c ≤ 100 → (c : ℤ) ≤ lim.word := fun c hc =>
    le_trans (by exact_mod_cast hc) h100
  have hrw : ∀ c (h : c < 6), σ.mem (sh+6*n+c) = (h2q3cjpRow I M s)[c]'(by simpa [h2q3cjpRow] using h) :=
    fun c h => (hfr _ (by omega)).trans (hseg c (by simpa [h2q3cjpRow] using h))
  have m0 : σ.mem (sh+6*n) = (h2q3cjEntry I M s : ℕ) := by
    simpa [h2q3cjpRow] using hrw 0 (by norm_num)
  have m1 : σ.mem (sh+6*n+1) = (h2q3cjDepth I M s : ℕ) := by
    simpa [h2q3cjpRow] using hrw 1 (by norm_num)
  have m2 : σ.mem (sh+6*n+2) = (h2q3cjR I M s : ℕ) := by
    simpa [h2q3cjpRow] using hrw 2 (by norm_num)
  have m3 : σ.mem (sh+6*n+3) = (h2q3cjC I M s : ℕ) := by
    simpa [h2q3cjpRow] using hrw 3 (by norm_num)
  have m4 : σ.mem (sh+6*n+4) = (h2q3cjNR I M s : ℕ) := by
    simpa [h2q3cjpRow] using hrw 4 (by norm_num)
  have m5 : σ.mem (sh+6*n+5) = (h2q3cjNC I M s : ℕ) := by
    simpa [h2q3cjpRow] using hrw 5 (by norm_num)
  have rl : ∀ c < 6, ((sh+6*n+c : ℕ) : ℤ) ∈ r := fun c hc => hr1 (hlv c hc)
  -- step 30
  unfold h2q3cjpP2Body
  refine IEnds.h2crSetE (z := ((sh+6*n : ℕ) : ℤ))
    (ESR.cjpIdx0 6 l11 h14 (hk _ (by norm_num)) (hW _ (by omega))) (by tcost) ?_
  set σ1 : State := { σ with loc := Function.update σ.loc 30 ((sh+6*n : ℕ) : ℤ) } with hσ1
  have g30 : σ1.loc 30 = ((sh+6*n : ℕ) : ℤ) := by simp [hσ1]
  refine IEnds.h2crLdE (z := sh+6*n+4) (w := (h2q3cjNR I M s : ℕ))
    (ESR.cjpOff 4 g30 (hk _ (by norm_num)) (hW _ (by omega))) (by omega) m4 (by decide)
    (rl 4 (by norm_num)) (by tcost) ?_
  set σ2 : State := { σ1 with loc := Function.update σ1.loc 15 ((h2q3cjNR I M s : ℕ) : ℤ) } with hσ2
  have g30' : σ2.loc 30 = ((sh+6*n : ℕ) : ℤ) := by simp [hσ2, hσ1]
  refine IEnds.h2crLdE (z := sh+6*n+5) (w := (h2q3cjNC I M s : ℕ))
    (ESR.cjpOff 5 g30' (hk _ (by norm_num)) (hW _ (by omega))) (by omega) m5 (by decide)
    (rl 5 (by norm_num)) (by tcost) ?_
  set σ3 : State := { σ2 with loc := Function.update σ2.loc 16 ((h2q3cjNC I M s : ℕ) : ℤ) } with hσ3
  have g30'' : σ3.loc 30 = ((sh+6*n : ℕ) : ℤ) := by simp [hσ3, hσ2, hσ1]
  refine IEnds.h2crLdE (z := sh+6*n) (w := (h2q3cjEntry I M s : ℕ))
    (ESR.var g30'') (by omega) m0 (by decide) (by simpa using rl 0 (by norm_num))
    (by tcost) ?_
  set σ4 : State := { σ3 with loc := Function.update σ3.loc 17 ((h2q3cjEntry I M s : ℕ) : ℤ) } with hσ4
  have g4 : σ4.loc 30 = ((sh+6*n : ℕ) : ℤ) := by simp [hσ4, hσ3, hσ2, hσ1]
  refine IEnds.h2crLdE (z := sh+6*n+1) (w := (h2q3cjDepth I M s : ℕ))
    (ESR.cjpOff 1 g4 (hk _ (by norm_num)) (hW _ (by omega))) (by omega) m1 (by decide)
    (rl 1 (by norm_num)) (by tcost) ?_
  set σ5 : State := { σ4 with loc := Function.update σ4.loc 18 ((h2q3cjDepth I M s : ℕ) : ℤ) } with hσ5
  have g5 : σ5.loc 30 = ((sh+6*n : ℕ) : ℤ) := by simp [hσ5, hσ4, hσ3, hσ2, hσ1]
  refine IEnds.h2crLdE (z := sh+6*n+2) (w := (h2q3cjR I M s : ℕ))
    (ESR.cjpOff 2 g5 (hk _ (by norm_num)) (hW _ (by omega))) (by omega) m2 (by decide)
    (rl 2 (by norm_num)) (by tcost) ?_
  set σ6 : State := { σ5 with loc := Function.update σ5.loc 19 ((h2q3cjR I M s : ℕ) : ℤ) } with hσ6
  have g6 : σ6.loc 30 = ((sh+6*n : ℕ) : ℤ) := by simp [hσ6, hσ5, hσ4, hσ3, hσ2, hσ1]
  refine IEnds.h2crLdE (z := sh+6*n+3) (w := (h2q3cjC I M s : ℕ))
    (ESR.cjpOff 3 g6 (hk _ (by norm_num)) (hW _ (by omega))) (by omega) m3 (by decide)
    (rl 3 (by norm_num)) (by tcost) ?_
  set σ7 : State := { σ6 with loc := Function.update σ6.loc 20 ((h2q3cjC I M s : ℕ) : ℤ) } with hσ7
  have hlocs : ∀ y, y ≠ 30 → y ≠ 15 → y ≠ 16 → y ≠ 17 → y ≠ 18 → y ≠ 19 → y ≠ 20 →
      σ7.loc y = σ.loc y := by
    intro y h1 h2 h3 h4 h5 h6 h7
    simp [hσ7, hσ6, hσ5, hσ4, hσ3, hσ2, hσ1, Function.update_apply, h1, h2, h3, h4, h5, h6, h7]
  have hI7 : H2cjpInv2 I M mem1 r1 sh jp gt a1 a12 a13 a26 (h2q3cjpPre I M n) σ7 r := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hr1, hfr, hjobs, hlj, hlg⟩
    · exact (hlocs 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)).trans l11
    · exact (hlocs 24 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)).trans l24
    · exact (hlocs 25 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)).trans l25
    · exact (hlocs 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)).trans l1
    · exact (hlocs 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)).trans l12
    · exact (hlocs 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)).trans l13
    · exact (hlocs 26 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)).trans l26
    · exact (hlocs 27 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)).trans l27
  have b15 : σ7.loc 15 = (h2q3cjNR I M s : ℕ) := by
    simp [hσ7, hσ6, hσ5, hσ4, hσ3, hσ2, Function.update_apply]
  have b16 : σ7.loc 16 = (h2q3cjNC I M s : ℕ) := by
    simp [hσ7, hσ6, hσ5, hσ4, hσ3, Function.update_apply]
  have b17 : σ7.loc 17 = (h2q3cjEntry I M s : ℕ) := by
    simp [hσ7, hσ6, hσ5, hσ4, Function.update_apply]
  have b18 : σ7.loc 18 = (h2q3cjDepth I M s : ℕ) := by
    simp [hσ7, hσ6, hσ5, Function.update_apply]
  have b19 : σ7.loc 19 = (h2q3cjR I M s : ℕ) := by
    simp [hσ7, hσ6, Function.update_apply]
  have b20 : σ7.loc 20 = (h2q3cjC I M s : ℕ) := by simp [hσ7]
  have b14 : σ7.loc 14 = s.val := by
    rw [hlocs 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)]; exact h14
  have hB := h2q3cjp_loopB (P := P) (d := d) I M hsw h100 hL hjpgt hroom s
    (n0 := h2q3cjpPre I M n) (NR := h2q3cjNR I M s) (NC := h2q3cjNC I M s)
    (fun rb hrb cb hcb => h2q3cjpJobs_new I M hn hrb hcb) hNC hNR hI7 b14 b15 b16 b17 b18 b19 b20
  have hmul : h2q3cjNR I M s*(128*h2q3cjNC I M s+15) = 128*(h2q3cjNR I M s*h2q3cjNC I M s)+15*h2q3cjNR I M s := by ring
  refine hB.mono (by simp only [Expr.cost]; omega) ?_
  rintro σ' r' ⟨hI', hfr'⟩
  refine ⟨(hfr' 14 (by norm_num) (by norm_num) (by norm_num)).trans b14, ?_⟩
  rw [h2q3cjpPre_succ I M hn]
  exact hI'

set_option maxHeartbeats 16000000 in
theorem h2q3cjp_pass2 {lim : Limits} {P : Program} {d : ℕ} {mem1 : ℕ → ℤ} {r1 : Set ℤ}
    {sh jp gt a1 a12 m : ℕ} {a26 : ℕ} (hsw : (lim.space : ℤ) ≤ lim.word)
    (h100 : (100 : ℤ) ≤ lim.word) (hjpgt : jp+3*(h2q3cjJobs I M).length ≤ gt)
    (hroom : gt+4*(h2q3cjJobs I M).length+5 ≤ lim.space) (hm : m ≤ I.ng)
    (hshjp : sh+6*I.ng ≤ jp) (hjp : jp ≤ lim.space)
    (hseg : ∀ n (hn : n < I.ng), Seg mem1 (sh+6*n) (h2q3cjpRow I M ⟨n,hn⟩))
    (hlv : ∀ n < I.ng, ∀ c < 6, ((sh+6*n+c : ℕ) : ℤ) ∈ r1)
    (hNR : ∀ s : Fin I.ng, (h2q3cjNR I M s : ℤ) ≤ lim.word)
    (hNC : ∀ s : Fin I.ng, (h2q3cjNC I M s : ℤ) ≤ lim.word) {σ : State} {r : Set ℤ}
    (hI : H2cjpInv2 I M mem1 r1 sh jp gt a1 a12 m a26 0 σ r) :
    IEnds lim P d (Stmt.for 14 (v 13) h2q3cjpP2Body) σ r
      (128*h2q3cjpPre I M m+15*(∑ j ∈ Finset.range m, h2q3cjpF I (h2q3cjNR I M) j)+108*m+6)
      fun σ' r' => H2cjpInv2 I M mem1 r1 sh jp gt a1 a12 m a26 (h2q3cjpPre I M m) σ' r' := by
  have hc0 : Expr.cost (v 13) = 1 := by simp [Expr.cost]
  have hl13 : σ.loc 13 = m := hI.2.2.2.2.2.1
  have hmw : (m : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : m ≤ lim.space)) hsw
  refine IEnds.forVar (fun n σ' r' => H2cjpInv2 I M mem1 r1 sh jp gt a1 a12 m a26
      (h2q3cjpPre I M n) σ' r') m (fun j => 128*h2q3cjpF I (h2q3cjpNN I M) j+
      15*h2q3cjpF I (h2q3cjNR I M) j+100) ?_ ?_ ?_ ?_ hmw ?_
  · simpa [h2q3cjpPre] using H2cjpInv2.updL I M (by omega) _ hI
  · intro j σ1 r1' hj h14 hI1
    have hjn : j < I.ng := by omega
    have := h2q3cjp_round2 (P := P) (d := d) I M hsw h100 rfl hjpgt hroom hjn (by omega) hjp
      (hseg j hjn) (hlv j hjn) (hNR ⟨j,hjn⟩) (hNC ⟨j,hjn⟩) hI1 h14
    refine this.mono ?_ ?_
    · rw [h2q3cjpF_of_lt I _ hjn, h2q3cjpF_of_lt I _ hjn]
      simp [h2q3cjpNN]
    · rintro σ' r' ⟨h1, h2⟩
      exact ⟨h1, H2cjpInv2.updL I M (by omega) _ h2⟩
  · intro σ1 r1' h14 hI1
    exact hI1
  · intro j σ1 r1' hj h14 hI1
    have : σ1.loc 13 = m := hI1.2.2.2.2.2.1
    exact ⟨trivial, by simpa [Expr.val] using this, trivial⟩
  · rw [hc0]
    have e : ∑ j ∈ Finset.range m, (1+(128*h2q3cjpF I (h2q3cjpNN I M) j+
        15*h2q3cjpF I (h2q3cjNR I M) j+100)+7) =
        128*h2q3cjpPre I M m+15*(∑ j ∈ Finset.range m, h2q3cjpF I (h2q3cjNR I M) j)+108*m := by
      have : ∀ j, 1+(128*h2q3cjpF I (h2q3cjpNN I M) j+15*h2q3cjpF I (h2q3cjNR I M) j+100)+7 =
          108+128*h2q3cjpF I (h2q3cjpNN I M) j+15*h2q3cjpF I (h2q3cjNR I M) j := fun j => by ring
      simp only [this, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
        ← Finset.mul_sum, h2q3cjpPre]
      ring
    omega

end Round2

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrJobsPlanEpi` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JA (`plan_of`): the epilogue (the record)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section Epi

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (I : H2Q3CIn x hp) (M : H2MMenu)
  {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3cjp_upd5 (μ : ℕ → ℤ) (o : ℕ) (a b c d' e : ℤ) :
    Function.update (Function.update (Function.update (Function.update (Function.update
      μ o a) (o+1) b) (o+2) c) (o+3) d') (o+4) e o = a ∧
    Function.update (Function.update (Function.update (Function.update (Function.update
      μ o a) (o+1) b) (o+2) c) (o+3) d') (o+4) e (o+1) = b ∧
    Function.update (Function.update (Function.update (Function.update (Function.update
      μ o a) (o+1) b) (o+2) c) (o+3) d') (o+4) e (o+2) = c ∧
    Function.update (Function.update (Function.update (Function.update (Function.update
      μ o a) (o+1) b) (o+2) c) (o+3) d') (o+4) e (o+3) = d' ∧
    Function.update (Function.update (Function.update (Function.update (Function.update
      μ o a) (o+1) b) (o+2) c) (o+3) d') (o+4) e (o+4) = e ∧
    ∀ x, (x < o ∨ o+5 ≤ x) →
      Function.update (Function.update (Function.update (Function.update (Function.update
        μ o a) (o+1) b) (o+2) c) (o+3) d') (o+4) e x = μ x := by
  refine ⟨by simp [Function.update_apply], by simp [Function.update_apply],
    by simp [Function.update_apply], by simp [Function.update_apply],
    by simp [Function.update_apply], fun x hx => ?_⟩
  simp only [Function.update_apply]
  split_ifs <;> first | rfl | omega

set_option maxHeartbeats 16000000 in
theorem h2q3cjp_epi {σ : State} {r : Set ℤ} {rec rr L jp gt : ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hrec : rec+5 ≤ lim.space)
    (l1 : σ.loc 1 = rr) (l12 : σ.loc 12 = L) (l24 : σ.loc 24 = jp) (l25 : σ.loc 25 = gt)
    (l26 : σ.loc 26 = rec) (hrr : rr ≤ lim.space) (hL : L ≤ lim.space) (hjp : jp ≤ lim.space)
    (hgt : gt ≤ lim.space)
    (hk : (5 : ℤ) ≤ lim.word) (hk1 : (1 : ℤ) ≤ lim.word) (hk2 : (2 : ℤ) ≤ lim.word)
    (hk3 : (3 : ℤ) ≤ lim.word) (hk4 : (4 : ℤ) ≤ lim.word) :
    IEnds lim P d h2q3cjpEpi σ r 100 fun σ' r' =>
      σ'.loc 0 = rec ∧ σ'.mem rec = ((rec+5 : ℕ) : ℤ) ∧ σ'.mem (rec+1) = rr ∧
      σ'.mem (rec+2) = L ∧ σ'.mem (rec+3) = jp ∧ σ'.mem (rec+4) = gt ∧
      (∀ x, x < rec → σ'.mem x = σ.mem x) ∧ r ⊆ r' ∧ (∀ c < 5, ((rec+c : ℕ) : ℤ) ∈ r') ∧
      (∀ y, y ≠ 0 → σ'.loc y = σ.loc y) := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  unfold h2q3cjpEpi
  have a0 : ESR lim σ r (v 26) (rec : ℤ) := ESR.var l26
  refine IEnds.h2crStore (b := rec) (z := ((rec+5 : ℕ) : ℤ)) a0
    (ESR.addN (a := v 26) (b := k 5) (za := rec) (zb := 5) (ESR.var l26) (ESR.const hk)
      (hW _ hrec)) (by omega) (by tcost) ?_
  set σ1 : State := { σ with mem := Function.update σ.mem rec ((rec+5 : ℕ) : ℤ) } with hσ1
  refine IEnds.h2crStore (b := rec+1) (z := (rr : ℤ))
    (ESR.addN (a := v 26) (b := k 1) (za := rec) (zb := 1) (ESR.var l26) (ESR.const hk1)
      (hW _ (by omega))) (ESR.var l1) (by omega) (by tcost) ?_
  set σ2 : State := { σ1 with mem := Function.update σ1.mem (rec+1) (rr : ℤ) } with hσ2
  refine IEnds.h2crStore (b := rec+2) (z := (L : ℤ))
    (ESR.addN (a := v 26) (b := k 2) (za := rec) (zb := 2) (ESR.var l26) (ESR.const hk2)
      (hW _ (by omega))) (ESR.var l12) (by omega) (by tcost) ?_
  set σ3 : State := { σ2 with mem := Function.update σ2.mem (rec+2) (L : ℤ) } with hσ3
  refine IEnds.h2crStore (b := rec+3) (z := (jp : ℤ))
    (ESR.addN (a := v 26) (b := k 3) (za := rec) (zb := 3) (ESR.var l26) (ESR.const hk3)
      (hW _ (by omega))) (ESR.var l24) (by omega) (by tcost) ?_
  set σ4 : State := { σ3 with mem := Function.update σ3.mem (rec+3) (jp : ℤ) } with hσ4
  refine IEnds.h2crStore (b := rec+4) (z := (gt : ℤ))
    (ESR.addN (a := v 26) (b := k 4) (za := rec) (zb := 4) (ESR.var l26) (ESR.const hk4)
      (hW _ (by omega))) (ESR.var l25) (by omega) (by tcost) ?_
  set σ5 : State := { σ4 with mem := Function.update σ4.mem (rec+4) (gt : ℤ) } with hσ5
  refine IEnds.h2crSetLast (z := (rec : ℤ)) (ESR.var l26) (by tcost) ?_
  obtain ⟨u0, u1, u2, u3, u4, uo⟩ := h2q3cjp_upd5 σ.mem rec ((rec+5 : ℕ) : ℤ) (rr : ℤ) (L : ℤ)
    (jp : ℤ) (gt : ℤ)
  have hm : σ5.mem = Function.update (Function.update (Function.update (Function.update
      (Function.update σ.mem rec ((rec+5 : ℕ) : ℤ)) (rec+1) (rr : ℤ)) (rec+2) (L : ℤ))
      (rec+3) (jp : ℤ)) (rec+4) (gt : ℤ) := rfl
  refine ⟨by simp, by rw [hm]; exact u0, by rw [hm]; exact u1, by rw [hm]; exact u2,
    by rw [hm]; exact u3, by rw [hm]; exact u4, fun y hy => by rw [hm]; exact uo y (Or.inl hy),
    fun z hz => ?_, fun c hc => ?_, fun y hy => by
      show Function.update σ5.loc 0 _ y = _
      rw [Function.update_of_ne hy]⟩
  · simp [Set.mem_insert_iff, hz]
  · interval_cases c <;> simp

end Epi

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrJobsPlanTail` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JA (`plan_of`): the passes and the epilogue
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

def h2q3cjpTail (len pS pC : ℕ) : Stmt :=
  Stmt.for 14 (v 13) (h2q3cjpP1Body pS pC len) ;;
  .set 24 (v 11 +' k 6 *' v 13) ;; .set 25 (v 24 +' k 3 *' v 12) ;;
  .set 26 (v 25 +' k 4 *' v 12) ;; .set 27 (k 0) ;;
  Stmt.for 14 (v 13) h2q3cjpP2Body ;;
  h2q3cjpEpi

section Tail

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (I : H2Q3CIn x hp) (M : H2MMenu)
  {lim : Limits} {P : Program} {d pS pC : ℕ} {mem : ℕ → ℤ} {live : Set ℤ} {fr rowT grp cols sh : ℕ}

/-- What the plan establishes (the `H2Q3CJA` tables and rcord, with `ng'` rcords planned). -/
def H2cjpFin (mem : ℕ → ℤ) (live : Set ℤ) (fr rr sh ng' : ℕ) (σ' : State) (r' : Set ℤ) : Prop :=
  let L := (h2q3cjJobs I M).length
  let jp := sh+6*ng'
  let gt := jp+3*L
  let rc := gt+4*L
  σ'.loc 0 = rc ∧ σ'.mem rc = ((rc+5 : ℕ) : ℤ) ∧ σ'.mem (rc+1) = rr ∧ σ'.mem (rc+2) = L ∧
  σ'.mem (rc+3) = jp ∧ σ'.mem (rc+4) = gt ∧ (∀ z < fr, σ'.mem z = mem z) ∧ live ⊆ r' ∧
  (∀ c < 5, ((rc+c : ℕ) : ℤ) ∈ r') ∧ (∀ c < 3*L, ((jp+c : ℕ) : ℤ) ∈ r') ∧
  (∀ c < 4*L, ((gt+c : ℕ) : ℤ) ∈ r') ∧
  ∀ j (hj : j < L), Seg σ'.mem (jp+3*j) (h2q3cjpJrow I (h2q3cjJobs I M)[j]) ∧
    Seg σ'.mem (gt+4*j) (h2q3cjpGrow I M (h2q3cjJobs I M)[j])

/-- Zero rounds of a counting loop. -/
theorem h2q3cjp_for0 {σ : State} {r : Set ℤ} {i : ℕ} {body : Stmt} {Q : State → Set ℤ → Prop}
    (hw : (0 : ℤ) ≤ lim.word) (hi : i ≠ 13) (h13 : σ.loc 13 = 0) (hQ : Q { σ with loc := Function.update σ.loc i 0 } r) :
    IEnds lim P d (Stmt.for i (v 13) body) σ r 6 Q := by
  have hc0 : Expr.cost (v 13) = 1 := by simp [Expr.cost]
  refine IEnds.forVar (fun j σ' r' => σ' = { σ with loc := Function.update σ.loc i 0 } ∧ r' = r)
    0 (fun _ => 0) ⟨rfl, rfl⟩ ?_ ?_ ?_ (by exact_mod_cast hw) ?_
  · intro j σ1 r1 hj; omega
  · rintro σ1 r1 - ⟨rfl, rfl⟩; exact hQ
  · rintro j σ1 r1 hj - ⟨rfl, rfl⟩
    exact ⟨trivial, by simp [Expr.val, h13, Function.update_of_ne (Ne.symm hi)], trivial⟩
  · simp [hc0]

theorem h2q3cjp_nr_le (a R : ℕ) : (a+R-1)/R ≤ a+R := le_trans (Nat.div_le_self _ _) (by omega)

/-- Index arithmetic, kept out of the big context (`omega` there used >30 GB). -/
theorem h2q3cjp_ar1 {jp j L i : ℕ} (hj : j < L) (hi : i < 3) : jp+3*j+i < jp+3*L+4*L := by omega
theorem h2q3cjp_ar2 {jp j L i : ℕ} (hj : j < L) (hi : i < 4) :
    jp+3*L+4*j+i < jp+3*L+4*L := by omega

set_option maxHeartbeats 16000000 in
theorem h2q3cjp_tailA (E : H2cjpEnv I M lim P d pS pC mem live fr rowT grp cols sh)
    (hc : 0 < cols) {rr : ℕ} (hroomA : sh+6*I.ng+7*(h2q3cjJobs I M).length+5 ≤ lim.space)
    (hrr : rr ≤ lim.space) {σ : State} {r : Set ℤ}
    (hI : H2cjpInv1 I M mem live fr rowT grp cols sh I.ng 0 σ r) (l1 : σ.loc 1 = rr) :
    IEnds lim P d (h2q3cjpTail M.tiles.length pS pC) σ r
      (22*(∑ s : Fin I.ng, h2q3cjDepth I M s)+27*(∑ s : Fin I.ng, h2q3cjNR I M s)+
        12*(∑ s : Fin I.ng, h2q3cjNC I M s)+716*I.ng+128*(h2q3cjJobs I M).length+400)
      (H2cjpFin I M mem live fr rr sh I.ng) := by
  set L := (h2q3cjJobs I M).length with hLdef
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) E.hsw
  have hk : ∀ c : ℕ, c ≤ 100 → (c : ℤ) ≤ lim.word := fun c hc =>
    le_trans (by exact_mod_cast hc) E.h100
  unfold h2q3cjpTail
  refine IEnds.seq _ (h2q3cjp_pass1 I M E hI) ?_ (by omega)
  rintro σ1 r1 ⟨hfr1, hI1⟩
  have hI1' := hI1
  obtain ⟨l2, l4, l7, l9, l11, l13, l12, hlive, hmem, hmenu, hmenuL, hrows⟩ := hI1'
  have l12' : σ1.loc 12 = (L : ℤ) := by rw [l12, hLdef, h2q3cjpPre_ng]
  have hl1 : σ1.loc 1 = rr := (hfr1 1 (by norm_num) (by norm_num) (by norm_num)).trans l1
  have hjp : sh+6*I.ng ≤ lim.space := by omega
  -- set 24
  refine IEnds.h2crSetE (z := ((sh+6*I.ng : ℕ) : ℤ))
    (ESR.cjpIdx0 6 l11 l13 (hk _ (by norm_num)) (hW _ hjp)) (by tcost) ?_
  set σ2 : State := { σ1 with loc := Function.update σ1.loc 24 ((sh+6*I.ng : ℕ) : ℤ) } with hσ2
  have g24 : σ2.loc 24 = ((sh+6*I.ng : ℕ) : ℤ) := by simp [hσ2]
  have g12 : σ2.loc 12 = (L : ℤ) := by simp [hσ2, l12']
  refine IEnds.h2crSetE (z := ((sh+6*I.ng+3*L : ℕ) : ℤ))
    (ESR.cjpIdx0 3 g24 g12 (hk _ (by norm_num)) (hW _ (by omega))) (by tcost) ?_
  set σ3 : State := { σ2 with loc := Function.update σ2.loc 25 ((sh+6*I.ng+3*L : ℕ) : ℤ) } with hσ3
  have g25 : σ3.loc 25 = ((sh+6*I.ng+3*L : ℕ) : ℤ) := by simp [hσ3]
  have g12' : σ3.loc 12 = (L : ℤ) := by simp [hσ3, hσ2, l12']
  refine IEnds.h2crSetE (z := ((sh+6*I.ng+3*L+4*L : ℕ) : ℤ))
    (ESR.cjpIdx0 4 g25 g12' (hk _ (by norm_num)) (hW _ (by omega))) (by tcost) ?_
  set σ4 : State := { σ3 with loc := Function.update σ3.loc 26 ((sh+6*I.ng+3*L+4*L : ℕ) : ℤ) } with hσ4
  refine IEnds.h2crSetE (z := ((0 : ℕ) : ℤ)) (ESR.const (hk _ (by norm_num))) (by tcost) ?_
  set σ5 : State := { σ4 with loc := Function.update σ4.loc 27 ((0 : ℕ) : ℤ) } with hσ5
  have hmm : σ5.mem = σ1.mem := rfl
  have i11 : σ5.loc 11 = sh := by simp [hσ5, hσ4, hσ3, hσ2, l11]
  have i24 : σ5.loc 24 = ((sh+6*I.ng : ℕ) : ℤ) := by simp [hσ5, hσ4, hσ3, hσ2]
  have i25 : σ5.loc 25 = ((sh+6*I.ng+3*L : ℕ) : ℤ) := by simp [hσ5, hσ4, hσ3]
  have i1 : σ5.loc 1 = rr := by simp [hσ5, hσ4, hσ3, hσ2, hl1]
  have i12 : σ5.loc 12 = (L : ℤ) := by simp [hσ5, hσ4, hσ3, hσ2, l12']
  have i13 : σ5.loc 13 = I.ng := by simp [hσ5, hσ4, hσ3, hσ2, l13]
  have i26 : σ5.loc 26 = ((sh+6*I.ng+3*L+4*L : ℕ) : ℤ) := by simp [hσ5, hσ4]
  have i27 : σ5.loc 27 = ((0 : ℕ) : ℤ) := by simp [hσ5]
  have hInv2 : H2cjpInv2 I M σ5.mem r1 sh (sh+6*I.ng) (sh+6*I.ng+3*L) rr L I.ng
      (sh+6*I.ng+3*L+4*L) 0 σ5 r1 :=
    ⟨i11, i24, i25, i1, i12, i13, i26, i27, subset_rfl, fun _ _ => rfl,
      fun j q hj => absurd hj (by omega), fun c hc => by omega, fun c hc => by omega⟩
  have hNRw : ∀ s : Fin I.ng, (h2q3cjNR I M s : ℤ) ≤ lim.word := fun s => by
    refine le_trans ?_ (E.hwA s)
    have := h2q3cjp_nr_le (I.rw s).length (h2q3cjR I M s)
    unfold h2q3cjNR; exact_mod_cast this
  have hNCw : ∀ s : Fin I.ng, (h2q3cjNC I M s : ℤ) ≤ lim.word := fun s => by
    refine le_trans ?_ (E.hwB s)
    have := h2q3cjp_nr_le I.D.cols (h2q3cjC I M s)
    unfold h2q3cjNC; rw [E.hcols] at this ⊢; exact_mod_cast this
  have hp2 := h2q3cjp_pass2 (P := P) (d := d) I M (mem1 := σ5.mem) (r1 := r1) (sh := sh)
    (jp := sh+6*I.ng) (gt := sh+6*I.ng+3*L) (a1 := rr) (a12 := L) (m := I.ng)
    (a26 := sh+6*I.ng+3*L+4*L) E.hsw E.h100 (by omega) (by omega) le_rfl (by omega) hjp
    (fun n hn => (hrows ⟨n,hn⟩ hn).1) (fun n hn c hc => (hrows ⟨n,hn⟩ hn).2 c hc) hNRw hNCw hInv2
  have eS1 := h2q3cjpSumF I (h2q3cjNR I M)
  have eS2 := h2q3cjpPre_ng I M
  have eS3 : ∑ s : Fin I.ng, h2q3cjNR I M s ≤ ∑ s : Fin I.ng, h2q3cjNR I M s := le_rfl
  refine IEnds.seq _ hp2 ?_ (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)
  rintro σ6 r6 hI6
  have hI6' := hI6
  obtain ⟨m11, m24, m25, m1, m12, m13, m26, m27, hr16, hfr6, hjobs6, hlj6, hlg6⟩ := hI6'
  rw [h2q3cjpPre_ng] at hjobs6 hlj6 hlg6
  have hep := h2q3cjp_epi (P := P) (d := d) (σ := σ6) (r := r6) (rec := sh+6*I.ng+3*L+4*L)
    (rr := rr) (L := L) (jp := sh+6*I.ng) (gt := sh+6*I.ng+3*L) E.hsw (by omega) m1 m12
    m24 m25 m26 hrr (by omega) hjp (by omega) (hk _ (by norm_num)) (hk _ (by norm_num))
    (hk _ (by norm_num)) (hk _ (by norm_num)) (hk _ (by norm_num))
  refine hep.mono (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) ?_
  rintro σ7 r7 ⟨q0, q1, q2, q3, q4, q5, qM, qS, qL, -⟩
  have hfrx : fr ≤ sh := by rw [E.hsh]; exact Nat.le_add_right _ _
  have hf1 : fr ≤ sh+6*I.ng := Nat.le_trans hfrx (Nat.le_add_right _ _)
  have hf2 : fr ≤ sh+6*I.ng+3*L+4*L :=
    Nat.le_add_right_of_le (Nat.le_add_right_of_le hf1)
  refine ⟨q0, q1, q2, q3, q4, q5, fun z hz => ?_, ?_, qL, fun c hc => ?_, fun c hc => ?_, fun j hj => ?_⟩
  · rw [qM z (Nat.lt_of_lt_of_le hz hf2), hfr6 z (Nat.lt_of_lt_of_le hz hf1)]
    exact hmem z hz
  · exact hlive.trans (fun z hz => qS (hr16 hz))
  · exact qS (hlj6 c hc)
  · exact qS (hlg6 c hc)
  · obtain ⟨b1, b2⟩ := hjobs6 j _ hj (List.getElem?_eq_getElem hj)
    exact ⟨b1.congr fun i hi => qM _ (h2q3cjp_ar1 hj (by simpa [h2q3cjpJrow] using hi)),
      b2.congr fun i hi => qM _ (h2q3cjp_ar2 hj (by simpa [h2q3cjpGrow] using hi))⟩

theorem h2q3cjp_jobs_nil (h : I.D.cols = 0) : h2q3cjJobs I M = [] := by
  unfold h2q3cjJobs
  have : ∀ s, h2q3cjNC I M s = 0 := fun s => by
    unfold h2q3cjNC
    rw [h]
    rcases Nat.eq_zero_or_pos (h2q3cjC I M s) with h0 | h0
    · simp [h0]
    · exact Nat.div_eq_of_lt (by omega)
  simp [this]

set_option maxHeartbeats 16000000 in
theorem h2q3cjp_tailB (hsw : (lim.space : ℤ) ≤ lim.word) (h100 : (100 : ℤ) ≤ lim.word)
    (hc : I.D.cols = 0) {rr : ℕ} (hroomA : sh+5 ≤ lim.space) (hrr : rr ≤ lim.space)
    (hfrsh : fr ≤ sh) {σ : State} {r : Set ℤ}
    (hI : H2cjpInv1 I M mem live fr rowT grp cols sh 0 0 σ r) (l1 : σ.loc 1 = rr) :
    IEnds lim P d (h2q3cjpTail M.tiles.length pS pC) σ r 400
      (H2cjpFin I M mem live fr rr sh 0) := by
  have hL0 : (h2q3cjJobs I M).length = 0 := by rw [h2q3cjp_jobs_nil I M hc]; rfl
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  have hk : ∀ c : ℕ, c ≤ 100 → (c : ℤ) ≤ lim.word := fun c hc =>
    le_trans (by exact_mod_cast hc) h100
  obtain ⟨l2, l4, l7, l9, l11, l13, l12, hlive, hmem, hmenu, hmenuL, hrows⟩ := hI
  have l12' : σ.loc 12 = 0 := by rw [l12]; simp [h2q3cjpPre]
  unfold h2q3cjpTail
  refine IEnds.seq 6 (h2q3cjp_for0 (le_trans (by norm_num) h100) (by norm_num) l13
    (Q := fun σ' r' => σ' = { σ with loc := Function.update σ.loc 14 0 } ∧ r' = r)
    ⟨rfl, rfl⟩) ?_ (by omega)
  rintro σ1 r1 ⟨rfl, rfl⟩
  have e11 : ({ σ with loc := Function.update σ.loc 14 0 } : State).loc 11 = sh := by simp [l11]
  have e13 : ({ σ with loc := Function.update σ.loc 14 0 } : State).loc 13 = 0 := by simp [l13]
  refine IEnds.h2crSetE (z := ((sh+6*0 : ℕ) : ℤ))
    (ESR.cjpIdx0 6 e11 e13 (hk _ (by norm_num)) (hW _ (by omega))) (by tcost) ?_
  set σ2 : State := { ({ σ with loc := Function.update σ.loc 14 0 } : State) with loc := Function.update (Function.update σ.loc 14 0) 24 ((sh+6*0 : ℕ) : ℤ) } with hσ2
  have g24 : σ2.loc 24 = ((sh+6*0 : ℕ) : ℤ) := by simp [hσ2]
  have g12 : σ2.loc 12 = ((0 : ℕ) : ℤ) := by simp [hσ2, l12']
  refine IEnds.h2crSetE (z := ((sh+6*0+3*0 : ℕ) : ℤ))
    (ESR.cjpIdx0 3 g24 g12 (hk _ (by norm_num)) (hW _ (by omega))) (by tcost) ?_
  set σ3 : State := { σ2 with loc := Function.update σ2.loc 25 ((sh+6*0+3*0 : ℕ) : ℤ) } with hσ3
  have g25 : σ3.loc 25 = ((sh+6*0+3*0 : ℕ) : ℤ) := by simp [hσ3]
  have g12' : σ3.loc 12 = ((0 : ℕ) : ℤ) := by simp [hσ3, hσ2, l12']
  refine IEnds.h2crSetE (z := ((sh+6*0+3*0+4*0 : ℕ) : ℤ))
    (ESR.cjpIdx0 4 g25 g12' (hk _ (by norm_num)) (hW _ (by omega))) (by tcost) ?_
  set σ4 : State := { σ3 with loc := Function.update σ3.loc 26 ((sh+6*0+3*0+4*0 : ℕ) : ℤ) } with hσ4
  refine IEnds.h2crSetE (z := ((0 : ℕ) : ℤ)) (ESR.const (hk _ (by norm_num))) (by tcost) ?_
  set σ5 : State := { σ4 with loc := Function.update σ4.loc 27 ((0 : ℕ) : ℤ) } with hσ5
  have i13 : σ5.loc 13 = 0 := by simp [hσ5, hσ4, hσ3, hσ2, l13]
  refine IEnds.seq 6 (h2q3cjp_for0 (le_trans (by norm_num) h100) (by norm_num) i13
    (Q := fun σ' r' => σ' = { σ5 with loc := Function.update σ5.loc 14 0 } ∧ r' = r1)
    ⟨rfl, rfl⟩) ?_ (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)
  rintro σ6 r6 ⟨rfl, rfl⟩
  have m1 : ({ σ5 with loc := Function.update σ5.loc 14 0 } : State).loc 1 = rr := by
    simp [hσ5, hσ4, hσ3, hσ2, l1]
  have m12 : ({ σ5 with loc := Function.update σ5.loc 14 0 } : State).loc 12 = ((0 : ℕ) : ℤ) := by
    simp [hσ5, hσ4, hσ3, hσ2, l12']
  have m24 : ({ σ5 with loc := Function.update σ5.loc 14 0 } : State).loc 24 = ((sh+6*0 : ℕ) : ℤ) := by
    simp [hσ5, hσ4, hσ3, hσ2]
  have m25 : ({ σ5 with loc := Function.update σ5.loc 14 0 } : State).loc 25 = ((sh+6*0+3*0 : ℕ) : ℤ) := by
    simp [hσ5, hσ4, hσ3]
  have m26 : ({ σ5 with loc := Function.update σ5.loc 14 0 } : State).loc 26 = ((sh+6*0+3*0+4*0 : ℕ) : ℤ) := by
    simp [hσ5, hσ4]
  have hep := h2q3cjp_epi (P := P) (d := d) (r := r6) (rec := sh+6*0+3*0+4*0) (rr := rr) (L := 0)
    (jp := sh+6*0) (gt := sh+6*0+3*0) hsw (by omega) m1 m12 m24 m25 m26 hrr (by omega) (by omega)
    (by omega) (hk _ (by norm_num)) (hk _ (by norm_num)) (hk _ (by norm_num)) (hk _ (by norm_num))
    (hk _ (by norm_num))
  refine hep.mono (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) ?_
  rintro σ7 r7 ⟨q0, q1, q2, q3, q4, q5, qM, qS, qL, -⟩
  unfold H2cjpFin
  simp only [hL0]
  refine ⟨q0, q1, q2, q3, q4, q5, fun z hz => ?_, hlive.trans qS, qL, fun c hc => by omega,
    fun c hc => by omega, fun j hj => by omega⟩
  rw [qM z (by omega)]
  exact hmem z hz

end Tail

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrRowsFrame` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `rows`: frame lemma of `H2MOwnedAt'`

The owner tables only read cells below the record `r`, and the bank cells they read lie below `rd`
(the group tags are request tags, by routedness).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem H2MTabsAt'.frame {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {hc : D.AnchorsCapped} {O : H2MOwner D} {ng : ℕ} {gs : Fin ng → Fin O.groups}
    {slot : ∀ g, O.K g ≃ Fin (O.keys g)} {valPtr : Fin ng → ℕ}
    {rl : Fin (h2QReqs x hp) → List (Fin ng)} {sk : Fin (h2QReqs x hp) → Fin ng → List ℕ}
    {rPtr aPtr : Fin (h2QReqs x hp) → ℕ} {mem mem' : ℕ → ℤ} {live live' : Set ℤ}
    {grp rOff aOff fr : ℕ} (hOw : H2MOwnerFacts hc O)
    (hReq : ∀ z, D.request z < D.tags) (hBank : D.bank+D.tags*(D.cols*D.count) ≤ fr)
    (h : H2MTabsAt' hc O gs slot valPtr rl sk rPtr aPtr mem live grp rOff aOff fr)
    (hSame : ∀ z < fr, mem' z = mem z) (hLive : live ⊆ live') :
    H2MTabsAt' hc O gs slot valPtr rl sk rPtr aPtr mem' live' grp rOff aOff fr := by
  letI := D.fin
  letI := D.ord
  obtain ⟨hinj, g1, g2, r1, r2, a1, a2, hG, hR, hA, hAll, hInc, hBl, hKv, hKp, hOQ, hBv⟩ := h
  refine ⟨hinj, g1, h2q3_dense_mono hLive g2, r1, h2q3_dense_mono hLive r2, a1,
    h2q3_dense_mono hLive a2, fun s => ?_, fun z => ?_, fun z => ?_, hAll, hInc, hBl, hKv, hKp, hOQ,
    fun s k c => ?_⟩
  · obtain ⟨s1, s2, s3, s4⟩ := hG s
    refine ⟨s1.congr fun i hi => hSame _ (by simp at hi; omega), s2, h2q3_dense_mono hLive s3,
      fun k c => ?_⟩
    have hvk : (slot (gs s) k).val*D.cols+c.val < O.keys (gs s)*D.cols := by
      have := (slot (gs s) k).2
      have := c.2
      nlinarith
    rw [hSame _ (by omega), s4 k c]
    have ⟨z, hz⟩ := hAll s
    have hg : gs s ∈ O.route z := (hR z).2.2.2.2.2 _ |>.mpr ⟨s, hz, rfl⟩
    have htag : O.tag (gs s) = D.request z := ((hOw.2.2.2 z _ hg)).symm
    unfold alignedCompressedOwnerValue
    refine Finset.sum_congr rfl fun β _ => ?_
    have hcell : D.cell (O.tag (gs s)) (D.rank β).val c.val < fr := by
      have hc1 : O.tag (gs s) < D.tags := htag ▸ hReq z
      have hc2 : c.val < D.cols := c.2
      have hc3 : (D.rank β).val < D.count := (D.rank β).2
      unfold H2ADict.cell
      have e1 : D.cols*(D.rank β).val+c.val < D.cols*D.count := by nlinarith
      have e2 : (O.tag (gs s)+1)*(D.cols*D.count) ≤ D.tags*(D.cols*D.count) :=
        Nat.mul_le_mul_right _ hc1
      nlinarith
    exact (hSame _ hcell).symm
  · obtain ⟨t1, t2, t3, t4, t5, t6⟩ := hR z
    exact ⟨t1.congr fun i hi => hSame _ (by simp at hi; omega), t2.congr fun i hi => hSame _
      (by simp at hi; omega), t3, h2q3_dense_mono hLive t4, t5, t6⟩
  · obtain ⟨t1, t2, t3, t4, t5, t6⟩ := hA z
    refine ⟨t1.congr fun i hi => hSame _ (by simp at hi; omega), t2, h2q3_dense_mono hLive t3, t4,
      t5, fun t => ?_⟩
    have ht := t.2
    obtain ⟨kp, e1, e2, e3, e4, e5⟩ := t6 t
    generalize sk z ((rl z).get t) = L at e2 e3 e4 e5 ⊢
    exact ⟨kp, by rw [hSame _ (by omega)]; exact e1, by rw [hSame _ (by omega)]; exact e2,
      e3.congr fun i hi => hSame _ (by simp at hi; omega), e4, h2q3_dense_mono hLive e5⟩
  · have s2 := (hG s).2.1
    have hvk : k.val*D.cols+c.val < O.keys (gs s)*D.cols := by
      have := k.2
      have := c.2
      nlinarith
    rw [hSame _ (by omega)]
    exact hBv s k c


theorem H2MOwnedAt'.frame {M : H2MMenu} {ps : PlanStage} {x : OracleInst} [NeZero x.p]
    {hp : 0 < x.p} {D : H2ADict x hp} {hc : D.AnchorsCapped} {F T : ℕ} {G : H2MGeom D hc F T}
    {O : H2MOwner D} {ng : ℕ} {gs : Fin ng → Fin O.groups} {slot : ∀ g, O.K g ≃ Fin (O.keys g)}
    {valPtr : Fin ng → ℕ} {rl : Fin (h2QReqs x hp) → List (Fin ng)}
    {sk : Fin (h2QReqs x hp) → Fin ng → List ℕ} {rPtr aPtr : Fin (h2QReqs x hp) → ℕ}
    {lim : Limits} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem mem' : ℕ → ℤ} {live live' : Set ℤ}
    {rd frd grp rOff aOff r fr : ℕ}
    (h : H2MOwnedAt' M ps D hc G O gs slot valPtr rl sk rPtr aPtr lim hn source plan b hb mem live
      rd frd grp rOff aOff r fr)
    (hSame : ∀ z < fr, mem' z = mem z) (hLive : live ⊆ live') :
    H2MOwnedAt' M ps D hc G O gs slot valPtr rl sk rPtr aPtr lim hn source plan b hb mem' live'
      rd frd grp rOff aOff r fr := by
  obtain ⟨hS, hd, hfr, hrf, hNat, hOw, hInv, hT⟩ := h
  refine ⟨hS.congr fun i hi => hSame _ (by simp at hi; omega), h2q3_dense_mono hLive hd, hfr, hrf,
    ?_, hOw, hInv, ?_⟩
  · obtain ⟨ra, fra, dsc, geo, e, n1, n2, n3, n4, n5, n6, n7⟩ := hNat
    refine ⟨ra, fra, dsc, geo, e, n1.congr fun i hi => hSame _ (by simp at hi; omega),
      h2q3_dense_mono hLive n2, n3, n4, ?_, ?_, ?_⟩
    · exact H2ADictAt.frame n5 (fun z hz => hSame z (by omega)) hLive
    · exact H2ADictNat.frame n6 (fun z hz => hSame z (by omega)) hLive
    · exact H2MGeomAt.frame n7 (fun z hz => hSame z (by omega)) hLive
  · obtain ⟨ra, fra, dsc, geo, e, n1, n2, n3, n4, n5, n6, n7⟩ := hNat
    obtain ⟨ctx, -, -, -, -, -, hBk, -, hq, -⟩ := n5
    exact H2MTabsAt'.frame hOw (fun z => (hq z).1) (by omega) hT
      (fun z hz => hSame z (by omega)) hLive

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrJobsPlanFacts` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JA (`plan_of`): facts extracted from `I.At`

The memory chain the plan reads (`rr → ro → rd → ra → cols`, the owner tables, the rows' table), the
frame lemma of `I.At`, and the size facts (`Σ|rw s| ≤ polyBound`, `|rw s| ≤ rows`, ...).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem h2q3cjp_flat2_len {α : Type*} (l : List α) (f g : α → ℤ) :
    (l.flatMap fun p => [f p, g p]).length = 2*l.length := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [ih]; ring

theorem h2q3cjp_rowsAt_frame {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {ng : ℕ} {rl : Fin (h2QReqs x hp) → List (Fin ng)} {rw : Fin ng → List (Fin (h2QReqs x hp))}
    {il : Fin ng → List (Fin (h2QReqs x hp) × ℕ)} {wPtr iPtr : Fin ng → ℕ} {mem mem' : ℕ → ℤ}
    {live live' : Set ℤ} {rowT fr : ℕ}
    (h : H2Q3CRowsAt' D rl rw il wPtr iPtr mem live rowT fr) (hSame : ∀ z < fr, mem' z = mem z)
    (hLive : live ⊆ live') : H2Q3CRowsAt' D rl rw il wPtr iPtr mem' live' rowT fr := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2q3_dense_mono hLive h2, fun s => ?_⟩
  have hs := s.2
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := h3 s
  refine ⟨a1.congr fun i hi => hSame _ (by simp at hi; omega),
    a2.congr fun i hi => hSame _ (by simp at hi; omega), a3, h2q3_dense_mono hLive a4,
    a5.congr fun i hi => hSame _ (by rw [h2q3cjp_flat2_len] at hi; omega), a6,
    h2q3_dense_mono hLive a7, a8, a9, a10, a11, a12⟩

section Facts

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (I : H2Q3CIn x hp) {M : H2MMenu}
  {ps : PlanStage} {lim : Limits} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem mem' : ℕ → ℤ} {live live' : Set ℤ}
  {rr frr : ℕ}

theorem h2q3cjp_at_frame (h : I.At M ps lim hn source plan b hb mem live rr frr)
    (hSame : ∀ z < frr, mem' z = mem z) (hLive : live ⊆ live') :
    I.At M ps lim hn source plan b hb mem' live' rr frr := by
  obtain ⟨hS, hd, hfro, hrr, hOwn, hRows⟩ := h
  exact ⟨hS.congr fun i hi => hSame _ (by simp at hi; omega), h2q3_dense_mono hLive hd, hfro, hrr,
    H2MOwnedAt'.frame hOwn (fun z hz => hSame z (by omega)) hLive,
    h2q3cjp_rowsAt_frame hRows (fun z hz => hSame z (by omega)) hLive⟩

/-- The cells the plan reads, all below `frr` and live. -/
theorem h2q3cjp_reads (h : I.At M ps lim hn source plan b hb mem live rr frr) :
    (mem (rr+1) = I.ro ∧ ((rr+1 : ℕ) : ℤ) ∈ live ∧ mem (rr+2) = I.rowT ∧
      ((rr+2 : ℕ) : ℤ) ∈ live ∧ rr+2 < frr) ∧
    (mem (I.ro+1) = I.rd ∧ ((I.ro+1 : ℕ) : ℤ) ∈ live ∧ mem (I.ro+2) = I.ng ∧
      ((I.ro+2 : ℕ) : ℤ) ∈ live ∧ mem (I.ro+3) = I.grp ∧ ((I.ro+3 : ℕ) : ℤ) ∈ live ∧
      I.ro+3 < frr) ∧
    (∃ ra : ℕ, mem (I.rd+1) = ra ∧ ((I.rd+1 : ℕ) : ℤ) ∈ live ∧ I.rd+1 < frr ∧
      mem (ra+4) = I.D.cols ∧ ((ra+4 : ℕ) : ℤ) ∈ live ∧ ra+4 < frr) ∧
    (∀ s : Fin I.ng, mem (I.grp+4*s.val+1) = I.O.entry (I.gs s) ∧
      ((I.grp+4*s.val+1 : ℕ) : ℤ) ∈ live ∧ mem (I.grp+4*s.val+2) = I.O.keys (I.gs s) ∧
      ((I.grp+4*s.val+2 : ℕ) : ℤ) ∈ live ∧ I.grp+4*s.val+2 < frr) ∧
    (∀ s : Fin I.ng, mem (I.rowT+4*s.val+1) = (I.rw s).length ∧
      ((I.rowT+4*s.val+1 : ℕ) : ℤ) ∈ live ∧ I.rowT+4*s.val+1 < frr) := by
  obtain ⟨hS, hd, hfro, hrr, hOwn, hRows⟩ := h
  obtain ⟨hSo, hdo, hfo, hrfo, hNat, hOF, hInv, hTabs⟩ := hOwn
  obtain ⟨ra, fra, dsc, geo, e, hSd, hdd, hfra, hrd4, hA, -⟩ := hNat
  obtain ⟨ctx, hSa, hda, -, -, hbank, hbank2, -⟩ := hA
  obtain ⟨hinj, hg1, hg2, -, -, -, -, hgs, -⟩ := hTabs
  have hdg := hg2
  obtain ⟨hr1, hr2, hr3⟩ := hRows
  refine ⟨⟨?_, ?_, ?_, ?_, by omega⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, by omega⟩, ⟨ra, ?_, ?_, by omega, ?_, ?_, ?_⟩,
    fun s => ?_, fun s => ?_⟩
  · have := hS 1 (by simp); simpa using this
  · have := hd 1 (by norm_num) (by norm_num); push_cast; simpa using this
  · have := hS 2 (by simp); simpa using this
  · have := hd 2 (by norm_num) (by norm_num); push_cast; simpa using this
  · have := hSo 1 (by simp); simpa using this
  · have := hdo 1 (by norm_num) (by norm_num); push_cast; simpa using this
  · have := hSo 2 (by simp); simpa using this
  · have := hdo 2 (by norm_num) (by norm_num); push_cast; simpa using this
  · have := hSo 3 (by simp); simpa using this
  · have := hdo 3 (by norm_num) (by norm_num); push_cast; simpa using this
  · have := hSd 1 (by simp); simpa using this
  · have := hdd 1 (by norm_num) (by norm_num); push_cast; simpa using this
  · have := hSa 4 (by simp); simpa using this
  · have := hda 4 (by norm_num) (by norm_num); push_cast; simpa using this
  · omega
  · have hs := s.2
    have q1 := (hgs s).1
    refine ⟨?_, ?_, ?_, ?_, by omega⟩
    · have := q1 1 (by simp); simpa using this
    · have := hg2 (4*(s.val : ℤ)+1) (by omega) (by omega)
      have e : ((I.grp : ℤ)+(4*(s.val : ℤ)+1)) = ((I.grp+4*s.val+1 : ℕ) : ℤ) := by push_cast; ring
      rwa [e] at this
    · have := q1 2 (by simp); simpa using this
    · have := hg2 (4*(s.val : ℤ)+2) (by omega) (by omega)
      have e : ((I.grp : ℤ)+(4*(s.val : ℤ)+2)) = ((I.grp+4*s.val+2 : ℕ) : ℤ) := by push_cast; ring
      rwa [e] at this
  · have hs := s.2
    obtain ⟨q1, -⟩ := hr3 s
    refine ⟨?_, ?_, by omega⟩
    · have := q1 1 (by simp); simpa using this
    · have := hr2 (4*(s.val : ℤ)+1) (by omega) (by omega)
      have e : ((I.rowT : ℤ)+(4*(s.val : ℤ)+1)) = ((I.rowT+4*s.val+1 : ℕ) : ℤ) := by push_cast; ring
      rwa [e] at this


/-- The size facts of the plan. -/
theorem h2q3cjp_nums (h : I.At M ps lim hn source plan b hb mem live rr frr) :
    Function.Injective I.gs ∧ (∀ s, 0 < I.O.keys (I.gs s)) ∧
    (∑ s, I.O.keys (I.gs s)*I.D.cols ≤ polyBound h2Q3VolK h2Q3VolK (foldedScratchOracleTask.pars x)) ∧
    (∀ s, 0 < (I.rw s).length) ∧
    (∑ s, (I.rw s).length ≤ polyBound h2Q3VolK h2Q3VolK (foldedScratchOracleTask.pars x)) ∧
    (∀ s, (I.rw s).length ≤ I.O.rows (I.gs s)) := by
  classical
  obtain ⟨-, -, -, -, ⟨-, -, -, -, -, -, -, hT⟩, hR⟩ := h
  obtain ⟨hinj, -, -, -, -, -, -, -, hz, -, hrouted, hflat, -, hvol, hk, -⟩ := hT
  obtain ⟨-, -, hs⟩ := hR
  have hnd : ∀ s, (I.rw s).Nodup := fun s => List.Nodup.of_map _ (hs s).2.2.2.2.2.2.2.1
  have hsub : ∀ s, ∀ z ∈ I.rw s, s ∈ I.rl z := by
    intro s z hz'
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz'
    obtain ⟨p, hp, hpi⟩ := (hs s).2.2.2.2.2.2.2.2.2.2.1 i hi
    obtain ⟨h1, -, h3⟩ := (hs s).2.2.2.2.2.2.2.2.2.2.2 p hp
    subst hpi
    exact h3
  have hpos : ∀ s, 0 < (I.rw s).length := by
    intro s
    obtain ⟨z, hz'⟩ := hrouted s
    obtain ⟨i, hi⟩ := ((hs s).2.2.2.2.2.2.2.2.2.1 z).1 hz'
    exact lt_of_le_of_lt (Nat.zero_le _) ((hs s).2.2.2.2.2.2.2.2.2.2.2 _ hi).1
  have hcard : ∀ s, (I.rw s).length ≤ (Finset.univ.filter fun z => s ∈ I.rl z).card := by
    intro s
    rw [← List.toFinset_card_of_nodup (hnd s)]
    exact Finset.card_le_card fun z hz' => by simpa using hsub s z (by simpa using hz')
  refine ⟨hinj, hk, hvol.trans (h2Q3_polyBound_n_le _ _ x), hpos, ?_, ?_⟩
  · calc ∑ s, (I.rw s).length ≤ ∑ s, (Finset.univ.filter fun z => s ∈ I.rl z).card :=
          Finset.sum_le_sum fun s _ => hcard s
      _ = ∑ z, (I.rl z).length := by
          simp only [Finset.card_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [← List.toFinset_card_of_nodup (hz z).2.2.2.2.1]
          have e : (I.rl z).toFinset = Finset.univ.filter (fun s => s ∈ I.rl z) := by ext; simp
          rw [e, Finset.card_filter]
      _ ≤ _ := (hflat.trans (h2Q3_polyBound_n_le 64 32 x)).trans
          (polyBound_mono (by unfold h2Q3VolK h2Q3ValK; norm_num)
            (by unfold h2Q3VolK h2Q3ValK; norm_num) _)
  · intro s
    have hnd' : ((I.rw s).map I.D.query).Nodup := (hs s).2.2.2.2.2.2.2.1
    have hl : ((I.rw s).map I.D.query).length = (I.rw s).length := List.length_map _
    rw [← hl, ← List.toFinset_card_of_nodup hnd']
    unfold H2MOwner.rows
    refine Finset.card_le_card fun q hq => ?_
    simp only [List.mem_toFinset, List.mem_map] at hq
    obtain ⟨z, hz', rfl⟩ := hq
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨z, ((hz z).2.2.2.2.2 _).2 ⟨s, hsub s z hz', rfl⟩, rfl⟩

end Facts

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrJobsPlanCore` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JA (`plan_of`): the whole body from the frame
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section Core

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (I : H2Q3CIn x hp) (M : H2MMenu)
  {ps : PlanStage} {lim : Limits} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem : ℕ → ℤ} {live : Set ℤ}
  {P : Program} {d pS pC rr fr : ℕ}

/-- The numeric facts of the loops (`0 < cols`). -/
structure H2cjpNum (lim : Limits) : Prop where
  hkeysle : ∀ s : Fin I.ng, I.O.keys (I.gs s)+1 ≤ lim.space
  hwP : ∀ s : Fin I.ng,
    ((h2q3cjInner M (h2q3cjEntry I M s)*(I.O.keys (I.gs s)+1) : ℕ) : ℤ) ≤ lim.word
  hwR : ∀ s : Fin I.ng, ∀ j ≤ Nat.log (h2q3cjInner M (h2q3cjEntry I M s)) (I.O.keys (I.gs s)),
    ((h2q3cjRows M (h2q3cjEntry I M s)^(j+1) : ℕ) : ℤ) ≤ lim.word
  hwC : ∀ s : Fin I.ng, ∀ j ≤ Nat.log (h2q3cjInner M (h2q3cjEntry I M s)) (I.O.keys (I.gs s)),
    ((h2q3cjCols M (h2q3cjEntry I M s)^(j+1) : ℕ) : ℤ) ≤ lim.word
  hwA : ∀ s : Fin I.ng, (((I.rw s).length+h2q3cjR I M s : ℕ) : ℤ) ≤ lim.word
  hwB : ∀ s : Fin I.ng, ((I.D.cols+h2q3cjC I M s : ℕ) : ℤ) ≤ lim.word

macro "tcost2" : tactic =>
  `(tactic| (simp only [Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega))

set_option maxHeartbeats 32000000 in
theorem h2q3cjp_core (hAt : I.At M ps lim hn source plan b hb mem live rr fr)
    (hsw : (lim.space : ℤ) ≤ lim.word) (h100 : (100 : ℤ) ≤ lim.word) (hdep : d < lim.depth)
    (hS : P[pS]? = some h2q3cjpShapeBody) (hC : P[pC]? = some h2q3cjpCeilBody)
    (hmenuW : ∀ t ∈ M.tiles, (t.rows : ℤ) ≤ lim.word ∧ (t.inner : ℤ) ≤ lim.word ∧
      (t.cols : ℤ) ≤ lim.word)
    (hlen : 0 < M.tiles.length)
    (hroomA : fr+3*M.tiles.length+6*I.ng+7*(h2q3cjJobs I M).length+5 ≤ lim.space)
    (hNum : 0 < I.D.cols → H2cjpNum I M lim) :
    IEnds lim P d (h2q3cjpBody M pS pC) ⟨frame [(b : ℤ),(rr : ℤ),(fr : ℤ)], mem⟩ live
      (40*M.tiles.length+300+(if 0 < I.D.cols then (22*(∑ s : Fin I.ng, h2q3cjDepth I M s)+
        27*(∑ s : Fin I.ng, h2q3cjNR I M s)+12*(∑ s : Fin I.ng, h2q3cjNC I M s)+716*I.ng+
        128*(h2q3cjJobs I M).length+400) else 400))
      (H2cjpFin I M mem live fr rr (fr+3*M.tiles.length) (if 0 < I.D.cols then I.ng else 0)) := by
  have hAt' := hAt
  obtain ⟨⟨e1, lv1, e2, lv2, hlt1⟩, ⟨f1, lf1, f2, lf2, f3, lf3, hlt2⟩, ⟨ra, g1, lg1, hlt3, g2, lg2, hlt4⟩,
    hgrp, hrow⟩ := h2q3cjp_reads I hAt
  have hrf : rr+3 ≤ fr := hAt.2.2.2.1
  have hlenle : 3*M.tiles.length ≤ lim.space := by omega
  have hfrle : fr ≤ lim.space := by omega
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  have hk : ∀ c : ℕ, c ≤ 100 → (c : ℤ) ≤ lim.word := fun c hc =>
    le_trans (by exact_mod_cast hc) h100
  set σ0 : State := ⟨frame [(b : ℤ),(rr : ℤ),(fr : ℤ)], mem⟩ with hσ0
  have l1 : σ0.loc 1 = rr := by simp [hσ0, frame, Function.update]
  have l2 : σ0.loc 2 = fr := by simp [hσ0, frame, Function.update]
  unfold h2q3cjpBody
  -- 3: ro
  refine IEnds.h2crLdE (z := rr+1) (w := (I.ro : ℤ)) (ESR.cjpOff 1 l1 (hk _ (by norm_num))
    (hW _ (by omega))) (by omega) e1 (by decide) lv1 (by tcost) ?_
  set σ3 : State := { σ0 with loc := Function.update σ0.loc 3 (I.ro : ℤ) } with hσ3
  refine IEnds.h2crLdE (z := rr+2) (w := (I.rowT : ℤ)) (ESR.cjpOff (σ := σ3) 2
    (by simp [hσ3, l1]) (hk _ (by norm_num)) (hW _ (by omega))) (by omega) e2 (by decide) lv2
    (by tcost) ?_
  set σ4 : State := { σ3 with loc := Function.update σ3.loc 4 (I.rowT : ℤ) } with hσ4
  have k3 : σ4.loc 3 = (I.ro : ℤ) := by simp [hσ4, hσ3]
  refine IEnds.h2crLdE (z := I.ro+1) (w := (I.rd : ℤ)) (ESR.cjpOff (σ := σ4) 1 k3
    (hk _ (by norm_num)) (hW _ (by omega))) (by omega) f1 (by decide) lf1 (by tcost) ?_
  set σ5 : State := { σ4 with loc := Function.update σ4.loc 5 (I.rd : ℤ) } with hσ5
  have k5 : σ5.loc 5 = (I.rd : ℤ) := by simp [hσ5]
  refine IEnds.h2crLdE (z := I.rd+1) (w := (ra : ℤ)) (ESR.cjpOff (σ := σ5) 1 k5
    (hk _ (by norm_num)) (hW _ (by omega))) (by omega) g1 (by decide) lg1 (by tcost) ?_
  set σ6 : State := { σ5 with loc := Function.update σ5.loc 6 (ra : ℤ) } with hσ6
  have k6 : σ6.loc 6 = (ra : ℤ) := by simp [hσ6]
  refine IEnds.h2crLdE (z := ra+4) (w := (I.D.cols : ℤ)) (ESR.cjpOff (σ := σ6) 4 k6
    (hk _ (by norm_num)) (hW _ (by omega))) (by omega) g2 (by decide) lg2 (by tcost) ?_
  set σ7 : State := { σ6 with loc := Function.update σ6.loc 7 (I.D.cols : ℤ) } with hσ7
  have k3' : σ7.loc 3 = (I.ro : ℤ) := by simp [hσ7, hσ6, hσ5, hσ4, hσ3]
  refine IEnds.h2crLdE (z := I.ro+2) (w := (I.ng : ℤ)) (ESR.cjpOff (σ := σ7) 2 k3'
    (hk _ (by norm_num)) (hW _ (by omega))) (by omega) f2 (by decide) lf2 (by tcost) ?_
  set σ8 : State := { σ7 with loc := Function.update σ7.loc 8 (I.ng : ℤ) } with hσ8
  have k3'' : σ8.loc 3 = (I.ro : ℤ) := by simp [hσ8, hσ7, hσ6, hσ5, hσ4, hσ3]
  refine IEnds.h2crLdE (z := I.ro+3) (w := (I.grp : ℤ)) (ESR.cjpOff (σ := σ8) 3 k3''
    (hk _ (by norm_num)) (hW _ (by omega))) (by omega) f3 (by decide) lf3 (by tcost) ?_
  set σ9 : State := { σ8 with loc := Function.update σ8.loc 9 (I.grp : ℤ) } with hσ9
  have m2 : σ9.loc 2 = fr := by simp [hσ9, hσ8, hσ7, hσ6, hσ5, hσ4, hσ3, l2]
  -- the menu
  refine IEnds.seq (40*M.tiles.length+1) (h2q3cjp_menu_iends (lim := lim) (P := P) (d := d) hsw
    M.tiles 0 σ9 live m2 (by omega) hmenuW (le_trans (by norm_num) h100)) ?_ (by tcost)
  rintro σm rm ⟨hlocm, hsubm, hlowm, hhighm, hvalm, hlivem⟩
  have hl : ∀ y, σm.loc y = σ9.loc y := fun y => by rw [hlocm]
  have n2 : σm.loc 2 = fr := (hl 2).trans m2
  have n7 : σm.loc 7 = I.D.cols := by simp [hl, hσ9, hσ8, hσ7]
  have n8 : σm.loc 8 = I.ng := by simp [hl, hσ9, hσ8]
  -- 11
  refine IEnds.h2crSetE (z := ((fr+3*M.tiles.length : ℕ) : ℤ))
    (ESR.cjpOff (σ := σm) (3*M.tiles.length) n2 (hW _ hlenle) (hW _ (by omega))) (by tcost) ?_
  set σ11 : State := { σm with loc := Function.update σm.loc 11 ((fr+3*M.tiles.length : ℕ) : ℤ) } with hσ11
  refine IEnds.h2crSetE (z := ((0 : ℕ) : ℤ)) (ESR.const (hk _ (by norm_num))) (by tcost) ?_
  set σ12 : State := { σ11 with loc := Function.update σ11.loc 12 ((0 : ℕ) : ℤ) } with hσ12
  have o7 : σ12.loc 7 = I.D.cols := by simp [hσ12, hσ11, n7]
  have o8 : σ12.loc 8 = I.ng := by simp [hσ12, hσ11, n8]
  have p1 : σ12.loc 1 = rr := by simp [hσ12, hσ11, hl, hσ9, hσ8, hσ7, hσ6, hσ5, hσ4, hσ3, l1]
  have p4 : σ12.loc 4 = I.rowT := by simp [hσ12, hσ11, hl, hσ9, hσ8, hσ7, hσ6, hσ5, hσ4]
  have p9 : σ12.loc 9 = I.grp := by simp [hσ12, hσ11, hl, hσ9]
  have p2 : σ12.loc 2 = fr := by simp [hσ12, hσ11, n2]
  have p11 : σ12.loc 11 = ((fr+3*M.tiles.length : ℕ) : ℤ) := by simp [hσ12, hσ11]
  have p12 : σ12.loc 12 = ((0 : ℕ) : ℤ) := by simp [hσ12]
  have hKey : ∀ (z : ℕ), z = (if 0 < I.D.cols then I.ng else 0) → ∀ σ' : State,
      σ'.loc 13 = z → (∀ y, y ≠ 13 → σ'.loc y = σ12.loc y) → σ'.mem = σm.mem →
      H2cjpInv1 I M mem live fr I.rowT I.grp I.D.cols (fr+3*M.tiles.length)
        (if 0 < I.D.cols then I.ng else 0) 0 σ' rm ∧ σ'.loc 1 = rr := by
    intro z hz σ' h13 hy hmm
    refine ⟨⟨(hy 2 (by norm_num)).trans p2, (hy 4 (by norm_num)).trans p4,
      (hy 7 (by norm_num)).trans o7, (hy 9 (by norm_num)).trans p9,
      (hy 11 (by norm_num)).trans p11, by rw [h13, hz], ?_, hsubm, ?_, ?_, ?_, fun s hs => absurd hs (by omega)⟩,
      (hy 1 (by norm_num)).trans p1⟩
    · rw [hy 12 (by norm_num), p12]; simp [h2q3cjpPre]
    · intro x hx
      rw [hmm, hlowm x (by omega)]
    · intro e he
      have h := hvalm e he
      rw [hmm]
      simp only [Nat.zero_add] at h
      simp only [h2q3cjRows, h2q3cjInner, h2q3cjCols, List.getElem?_eq_getElem he, Option.map_some, Option.getD_some]
      exact h
    · intro c hc
      simpa using hlivem c hc
  -- the guard
  refine IEnds.seq _ (IEnds.ite (σ := σ12) (r := rm) (c := k 0 <' v 7)
    (s₁ := .set 13 (v 8)) (s₂ := .set 13 (k 0))
    (Q := fun σ' r' => H2cjpInv1 I M mem live fr I.rowT I.grp I.D.cols (fr+3*M.tiles.length)
      (if 0 < I.D.cols then I.ng else 0) 0 σ' r' ∧ σ'.loc 1 = rr) (T := 20) ?_ ?_ ?_ ?_ ?_) ?_ (by tcost)
  rotate_left 5
  · -- continuation
    rintro σa ra ⟨hInvA, hl1A⟩
    by_cases hc : 0 < I.D.cols
    · rw [if_pos hc] at hInvA
      have hN := hNum hc
      have E : H2cjpEnv I M lim P d pS pC mem live fr I.rowT I.grp I.D.cols
          (fr+3*M.tiles.length) :=
        { hsw := hsw, h100 := h100, hdep := hdep, hS := hS, hC := hC, hcols := rfl, hsh := rfl
          hlen := hlen, hroom := by omega
          hent := fun s => ⟨(hgrp s).1, (hgrp s).2.1, by have := (hgrp s).2.2.2.2; omega⟩
          hkey := fun s => ⟨(hgrp s).2.2.1, (hgrp s).2.2.2.1, (hgrp s).2.2.2.2⟩
          hcnt := fun s => hrow s
          hkeysle := hN.hkeysle, hwP := hN.hwP, hwR := hN.hwR, hwC := hN.hwC, hwA := hN.hwA
          hwB := hN.hwB, hL := by omega }
      have hT := h2q3cjp_tailA (P := P) (d := d) (pS := pS) (pC := pC) I M E hc (rr := rr)
        (by omega) (by omega) hInvA hl1A
      simp only [if_pos hc]
      exact hT.mono (by tcost) (fun _ _ h => h)
    · rw [if_neg hc] at hInvA
      have hc0 : I.D.cols = 0 := by omega
      have hT := h2q3cjp_tailB (P := P) (d := d) (pS := pS) (pC := pC) I M hsw h100 hc0 (rr := rr)
        (by omega) (by omega) (by omega) hInvA hl1A
      simp only [if_neg hc]
      exact hT.mono (by tcost) (fun _ _ h => h)
  · simp [Cond.Safe, Expr.Safe]; exact le_trans (by norm_num) h100
  · exact ⟨trivial, trivial⟩
  · intro hc
    have hc' : 0 < I.D.cols := by simpa [Cond.Holds, Expr.val, o7] using hc
    refine IEnds.h2crSetLast (z := (I.ng : ℤ)) (ESR.var o8) (by tcost2) ?_
    exact hKey (I.ng) (by rw [if_pos hc']) { σ12 with loc := Function.update σ12.loc 13 (I.ng : ℤ) } (by simp) (fun y hy => by simp [Function.update_apply, hy]) rfl
  · intro hc
    have hc' : ¬ 0 < I.D.cols := by simpa [Cond.Holds, Expr.val, o7] using hc
    refine IEnds.h2crSetLast (z := ((0 : ℕ) : ℤ)) (ESR.const (hk _ (by norm_num))) (by tcost2) ?_
    exact hKey 0 (by rw [if_neg hc']) { σ12 with loc := Function.update σ12.loc 13 ((0 : ℕ) : ℤ) } (by simp) (fun y hy => by simp [Function.update_apply, hy]) rfl
  · tcost2

end Core
end
end Frontier
end APSPResearch
end

/-! ### merged from `FrontierH2_Q3_CsrJobsPlanMath` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JA (`plan_of`): the size arithmetic (menu constants, word bound)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2q3cjp_menu_const_aux (es : List H2MRate) (ts : List SelectorArenaMenuAction)
    (h : List.Forall₂ (fun (e : H2MRate) (t : SelectorArenaMenuAction) =>
    t.rows = e.base.i ∧ t.inner = e.base.k ∧ t.cols = e.base.j ∧ t.rank = e.base.rank ∧
    (t.rows : ℝ) = (t.inner : ℝ)^e.base.a ∧ (t.cols : ℝ) = (t.inner : ℝ)^e.base.b) es ts) :
    ∃ Z A : ℕ, 1 ≤ Z ∧ ∀ t ∈ ts, 1 ≤ t.inner ∧ t.rows ≤ Z ∧ t.inner ≤ Z ∧ t.cols ≤ Z ∧
      t.rows ≤ t.inner^A ∧ t.cols ≤ t.inner^A := by
  induction h with
  | nil => exact ⟨1, 0, le_rfl, fun t ht => by simp at ht⟩
  | @cons e t es ts hr _ ih =>
    obtain ⟨Z, A, hZ, hall⟩ := ih
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hr
    have hk : 1 < e.base.k := e.base.hk
    have hin : 1 ≤ t.inner := by omega
    have hin' : (1 : ℝ) ≤ (t.inner : ℝ) := by exact_mod_cast hin
    have key : ∀ (a : ℝ) (n : ℕ), (n : ℝ) = (t.inner : ℝ)^a → n ≤ t.inner^⌈a⌉₊ := by
      intro a n hn
      have : (n : ℝ) ≤ ((t.inner^⌈a⌉₊ : ℕ) : ℝ) := by
        rw [hn]; push_cast
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hin' (Nat.le_ceil a)
      exact_mod_cast this
    have hr' := key _ _ h5
    have hc' := key _ _ h6
    refine ⟨Z+(t.rows+t.inner+t.cols), A+(⌈e.base.a⌉₊+⌈e.base.b⌉₊), by omega, fun u hu => ?_⟩
    rcases List.mem_cons.mp hu with rfl | hu
    · refine ⟨hin, by omega, by omega, by omega, hr'.trans (Nat.pow_le_pow_right hin (by omega)),
        hc'.trans (Nat.pow_le_pow_right hin (by omega))⟩
    · obtain ⟨a0, a1, a2, a3, a4, a5⟩ := hall u hu
      refine ⟨a0, by omega, by omega, by omega, a4.trans (Nat.pow_le_pow_right a0 (by omega)),
        a5.trans (Nat.pow_le_pow_right a0 (by omega))⟩

theorem h2q3cjp_menu_const (M : H2MMenu) : ∃ Z A : ℕ, 1 ≤ Z ∧ ∀ t ∈ M.tiles, t.rows ≤ Z ∧
    t.inner ≤ Z ∧ t.cols ≤ Z ∧ t.rows ≤ t.inner^A ∧ t.cols ≤ t.inner^A := by
  obtain ⟨Z, A, hZ, h⟩ := h2q3cjp_menu_const_aux M.entries M.tiles M.hTiles
  exact ⟨Z, A, hZ, fun t ht => (h t ht).2⟩

section Num

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (I : H2Q3CIn x hp) (M : H2MMenu)

theorem h2q3cjp_entry_tile (hlen : 0 < M.tiles.length) (s : Fin I.ng) :
    ∃ t ∈ M.tiles, h2q3cjRows M (h2q3cjEntry I M s) = t.rows ∧
      h2q3cjInner M (h2q3cjEntry I M s) = t.inner ∧ h2q3cjCols M (h2q3cjEntry I M s) = t.cols := by
  have hee : h2q3cjEntry I M s < M.tiles.length := by
    rcases h2q3cjp_entry_cases I M s with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2]; exact h1
    · rw [h2]; exact hlen
  refine ⟨M.tiles[h2q3cjEntry I M s], List.getElem_mem hee, ?_, ?_, ?_⟩ <;>
    simp [h2q3cjRows, h2q3cjInner, h2q3cjCols, List.getElem?_eq_getElem hee]

theorem h2q3cjp_pow_bound {Z A q : ℕ} (hlen : 0 < M.tiles.length)
    (hall : ∀ t ∈ M.tiles, t.rows ≤ Z ∧ t.inner ≤ Z ∧ t.cols ≤ Z ∧ t.rows ≤ t.inner^A ∧
      t.cols ≤ t.inner^A) (s : Fin I.ng) (hk0 : 0 < I.O.keys (I.gs s)) (hk : I.O.keys (I.gs s) ≤ q)
    {j : ℕ} (hj : j ≤ Nat.log (h2q3cjInner M (h2q3cjEntry I M s)) (I.O.keys (I.gs s))) :
    h2q3cjRows M (h2q3cjEntry I M s)^(j+1) ≤ Z*q^A ∧
      h2q3cjCols M (h2q3cjEntry I M s)^(j+1) ≤ Z*q^A := by
  obtain ⟨t, ht, e1, e2, e3⟩ := h2q3cjp_entry_tile I M hlen s
  obtain ⟨b1, b2, b3, b4, b5⟩ := hall t ht
  obtain ⟨-, -, hin⟩ := h2q3ctb_tile_pos M t ht
  rw [e2] at hj
  rw [e1, e3]
  have hp : t.inner^j ≤ q := by
    have h1 : t.inner^j ≤ t.inner^(Nat.log t.inner (I.O.keys (I.gs s))) :=
      Nat.pow_le_pow_right (by omega) hj
    have h2 := Nat.pow_log_le_self t.inner (show I.O.keys (I.gs s) ≠ 0 by omega)
    omega
  have hr : t.rows^j ≤ q^A := by
    calc t.rows^j ≤ (t.inner^A)^j := Nat.pow_le_pow_left b4 j
      _ = (t.inner^j)^A := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ q^A := Nat.pow_le_pow_left hp A
  have hc : t.cols^j ≤ q^A := by
    calc t.cols^j ≤ (t.inner^A)^j := Nat.pow_le_pow_left b5 j
      _ = (t.inner^j)^A := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ q^A := Nat.pow_le_pow_left hp A
  refine ⟨?_, ?_⟩
  · rw [pow_succ, mul_comm]; exact Nat.mul_le_mul b1 hr
  · rw [pow_succ, mul_comm]; exact Nat.mul_le_mul b3 hc

theorem h2q3cjp_num_of {lim : Limits} {Z A q : ℕ} (hZ : 1 ≤ Z) (hlen : 0 < M.tiles.length)
    (hall : ∀ t ∈ M.tiles, t.rows ≤ Z ∧ t.inner ≤ Z ∧ t.cols ≤ Z ∧ t.rows ≤ t.inner^A ∧
      t.cols ≤ t.inner^A)
    (hk0 : ∀ s : Fin I.ng, 0 < I.O.keys (I.gs s)) (hk : ∀ s : Fin I.ng, I.O.keys (I.gs s) ≤ q)
    (hrw : ∀ s : Fin I.ng, (I.rw s).length ≤ q) (hco : ∀ s : Fin I.ng, I.D.cols ≤ q)
    (hsp : q+1 ≤ lim.space) (hword : ((3*Z*(q+1)^(A+1)+100 : ℕ) : ℤ) ≤ lim.word) :
    H2cjpNum I M lim := by
  have hT1 : q+1 ≤ (q+1)^(A+1) := Nat.le_self_pow (by omega) (q+1)
  have hT2 : q^A ≤ (q+1)^(A+1) :=
    (Nat.pow_le_pow_left (Nat.le_succ q) A).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hW : ∀ n : ℕ, n ≤ 3*Z*(q+1)^(A+1)+100 → (n : ℤ) ≤ lim.word := fun n hn =>
    le_trans (by exact_mod_cast hn) hword
  have hTZ : (q+1)^(A+1) ≤ Z*(q+1)^(A+1) := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨fun s => by have := hk s; omega, fun s => ?_, fun s j hj => ?_, fun s j hj => ?_,
    fun s => ?_, fun s => ?_⟩
  · obtain ⟨t, ht, e1, e2, e3⟩ := h2q3cjp_entry_tile I M hlen s
    obtain ⟨b1, b2, b3, b4, b5⟩ := hall t ht
    apply hW
    rw [e2]
    have : t.inner*(I.O.keys (I.gs s)+1) ≤ Z*(q+1) := Nat.mul_le_mul b2 (by have := hk s; omega)
    have h2 : Z*(q+1) ≤ Z*(q+1)^(A+1) := Nat.mul_le_mul_left _ hT1
    linarith
  · apply hW
    have := (h2q3cjp_pow_bound I M hlen hall s (hk0 s) (hk s) hj).1
    have h2 : Z*q^A ≤ Z*(q+1)^(A+1) := Nat.mul_le_mul_left _ hT2
    linarith
  · apply hW
    have := (h2q3cjp_pow_bound I M hlen hall s (hk0 s) (hk s) hj).2
    have h2 : Z*q^A ≤ Z*(q+1)^(A+1) := Nat.mul_le_mul_left _ hT2
    linarith
  · apply hW
    have h1 := (h2q3cjp_pow_bound I M hlen hall s (hk0 s) (hk s) le_rfl).1
    have h2 : Z*q^A ≤ Z*(q+1)^(A+1) := Nat.mul_le_mul_left _ hT2
    have h3 := hrw s
    have hR : h2q3cjR I M s ≤ Z*q^A := h1
    linarith
  · apply hW
    have h1 := (h2q3cjp_pow_bound I M hlen hall s (hk0 s) (hk s) le_rfl).2
    have h2 : Z*q^A ≤ Z*(q+1)^(A+1) := Nat.mul_le_mul_left _ hT2
    have h3 := hco s
    have hC : h2q3cjC I M s ≤ Z*q^A := h1
    linarith

end Num

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrJobsPlanMath2` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JA (`plan_of`): the sizes of the plan and its clock
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section Sizes

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (I : H2Q3CIn x hp) (M : H2MMenu)

/-- The clock bound of the body. -/
def h2q3cjpT : ℕ :=
  40*M.tiles.length+300+(if 0 < I.D.cols then (22*(∑ s : Fin I.ng, h2q3cjDepth I M s)+
    27*(∑ s : Fin I.ng, h2q3cjNR I M s)+12*(∑ s : Fin I.ng, h2q3cjNC I M s)+716*I.ng+
    128*(h2q3cjJobs I M).length+400) else 400)

theorem h2q3cjp_nr_pos {a R : ℕ} (ha : 0 < a) (hR : 0 < R) : 0 < (a+R-1)/R :=
  Nat.div_pos (by omega) hR

theorem h2q3cjp_nr_le' {a R : ℕ} (ha : 0 < a) (hR : 0 < R) : (a+R-1)/R ≤ a := by
  apply Nat.div_le_of_le_mul
  rcases Nat.exists_eq_add_of_lt ha with ⟨a', rfl⟩
  rcases Nat.exists_eq_add_of_lt hR with ⟨R', rfl⟩
  simp only [zero_add] at *
  have e : a'+1+(R'+1)-1 = a'+R'+1 := by omega
  rw [e]
  nlinarith

theorem h2q3cjp_sizes (hlen : 0 < M.tiles.length) {q : ℕ} (hc : 0 < I.D.cols)
    (hrw0 : ∀ s : Fin I.ng, 0 < (I.rw s).length) (hsum : ∑ s : Fin I.ng, (I.rw s).length ≤ q)
    (hk0 : ∀ s : Fin I.ng, 0 < I.O.keys (I.gs s)) (hk : ∀ s : Fin I.ng, I.O.keys (I.gs s) ≤ q)
    (hcq : 0 < I.ng → I.D.cols ≤ q) :
    I.ng ≤ q ∧ (∑ s : Fin I.ng, h2q3cjNR I M s) ≤ q ∧
      (∑ s : Fin I.ng, h2q3cjNC I M s) ≤ q*q ∧ (h2q3cjJobs I M).length ≤ q*q ∧
      (∑ s : Fin I.ng, h2q3cjDepth I M s) ≤ q*(q+1) ∧
      (∑ s : Fin I.ng, h2q3cjNR I M s) ≤ (h2q3cjJobs I M).length ∧
      (∑ s : Fin I.ng, h2q3cjNC I M s) ≤ (h2q3cjJobs I M).length ∧
      I.ng ≤ ∑ s : Fin I.ng, h2q3cjDepth I M s := by
  have hRp := fun s => h2q3ctb_R_pos I M s
  have hCp := fun s => h2q3ctb_C_pos I M s
  have hNRp : ∀ s, 0 < h2q3cjNR I M s := fun s => h2q3cjp_nr_pos (hrw0 s) (hRp s)
  have hNCp : ∀ s, 0 < h2q3cjNC I M s := fun s => h2q3cjp_nr_pos hc (hCp s)
  have hNRle : ∀ s, h2q3cjNR I M s ≤ (I.rw s).length := fun s => h2q3cjp_nr_le' (hrw0 s) (hRp s)
  have hNCle : ∀ s, h2q3cjNC I M s ≤ I.D.cols := fun s => h2q3cjp_nr_le' hc (hCp s)
  have hng : I.ng ≤ q := by
    calc I.ng = ∑ s : Fin I.ng, 1 := by simp
      _ ≤ ∑ s : Fin I.ng, (I.rw s).length := Finset.sum_le_sum fun s _ => hrw0 s
      _ ≤ q := hsum
  have hL : (h2q3cjJobs I M).length = ∑ s : Fin I.ng, h2q3cjNR I M s * h2q3cjNC I M s := by
    rw [← h2q3cjpPre_ng I M, h2q3cjpPre, h2q3cjpSumF I (h2q3cjpNN I M)]
    rfl
  have hSNR : (∑ s : Fin I.ng, h2q3cjNR I M s) ≤ q :=
    (Finset.sum_le_sum fun s _ => hNRle s).trans hsum
  refine ⟨hng, hSNR, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc (∑ s : Fin I.ng, h2q3cjNC I M s) ≤ ∑ s : Fin I.ng, I.D.cols :=
          Finset.sum_le_sum fun s _ => hNCle s
      _ = I.ng*I.D.cols := by simp
      _ ≤ q*q := by
          rcases Nat.eq_zero_or_pos I.ng with h0 | h0
          · simp [h0]
          · exact Nat.mul_le_mul hng (hcq h0)
  · rw [hL]
    calc (∑ s : Fin I.ng, h2q3cjNR I M s * h2q3cjNC I M s)
        ≤ ∑ s : Fin I.ng, (I.rw s).length * I.D.cols :=
          Finset.sum_le_sum fun s _ => Nat.mul_le_mul (hNRle s) (hNCle s)
      _ = (∑ s : Fin I.ng, (I.rw s).length) * I.D.cols := by rw [Finset.sum_mul]
      _ ≤ q*q := by
          rcases Nat.eq_zero_or_pos I.ng with h0 | h0
          · have : (∑ s : Fin I.ng, (I.rw s).length) = 0 := by
              haveI : IsEmpty (Fin I.ng) := by rw [h0]; infer_instance
              simp
            rw [this]; simp
          · exact Nat.mul_le_mul hsum (hcq h0)
  · calc (∑ s : Fin I.ng, h2q3cjDepth I M s) ≤ ∑ s : Fin I.ng, (q+1) := by
          refine Finset.sum_le_sum fun s _ => ?_
          unfold h2q3cjDepth h2q3cjKeys
          have := Nat.log_le_self (h2q3cjInner M (h2q3cjEntry I M s)) (I.O.keys (I.gs s))
          have := hk s
          omega
      _ = I.ng*(q+1) := by simp
      _ ≤ q*(q+1) := Nat.mul_le_mul_right _ hng
  · rw [hL]
    exact Finset.sum_le_sum fun s _ => Nat.le_mul_of_pos_right _ (hNCp s)
  · rw [hL]
    exact Finset.sum_le_sum fun s _ => Nat.le_mul_of_pos_left _ (hNRp s)
  · calc I.ng = ∑ s : Fin I.ng, 1 := by simp
      _ ≤ ∑ s : Fin I.ng, h2q3cjDepth I M s := Finset.sum_le_sum fun s _ => by
          unfold h2q3cjDepth; omega

theorem h2q3cjp_T_poly {q : ℕ} (hlen : 0 < M.tiles.length)
    (h : 0 < I.D.cols → I.ng ≤ q ∧ (∑ s : Fin I.ng, h2q3cjNR I M s) ≤ q ∧
      (∑ s : Fin I.ng, h2q3cjNC I M s) ≤ q*q ∧ (h2q3cjJobs I M).length ≤ q*q ∧
      (∑ s : Fin I.ng, h2q3cjDepth I M s) ≤ q*(q+1)) :
    h2q3cjpT I M ≤ (40*M.tiles.length+1700)*(q+1)^2 := by
  unfold h2q3cjpT
  by_cases hc : 0 < I.D.cols
  · obtain ⟨a1, a2, a3, a4, a5⟩ := h hc
    simp only [if_pos hc]
    nlinarith [Nat.zero_le q, Nat.zero_le M.tiles.length]
  · simp only [if_neg hc]
    calc 40*M.tiles.length+300+400 ≤ 40*M.tiles.length+1700 := by omega
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by positivity)

theorem h2q3cjp_T_reg {K0 E : ℕ} (hlen : 0 < M.tiles.length)
    (h : 0 < I.D.cols → (∑ s : Fin I.ng, h2q3cjNR I M s) ≤ (h2q3cjJobs I M).length ∧
      (∑ s : Fin I.ng, h2q3cjNC I M s) ≤ (h2q3cjJobs I M).length ∧
      I.ng ≤ ∑ s : Fin I.ng, h2q3cjDepth I M s)
    (hjc : (h2q3cjJobs I M).length+∑ s : Fin I.ng, h2q3cjDepth I M s ≤ K0*(E+1)) :
    h2q3cjpT I M ≤ (40*M.tiles.length+700+738*K0)*(E+1) := by
  unfold h2q3cjpT
  by_cases hc : 0 < I.D.cols
  · obtain ⟨a1, a2, a3⟩ := h hc
    simp only [if_pos hc]
    nlinarith [Nat.zero_le E, Nat.zero_le M.tiles.length]
  · simp only [if_neg hc]
    nlinarith [Nat.zero_le E, Nat.zero_le M.tiles.length, Nat.zero_le K0]

end Sizes

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrJobsPlanNeed` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JA (`plan_of`): the need of the stage
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2q3cjp_pb_pow (s k m : ℕ) (pars : List ℕ) :
    polyBound s k pars ^ m = polyBound (s*m) (k*m) pars := by
  unfold polyBound; rw [mul_pow, ← pow_mul, ← pow_mul]

theorem h2q3cjp_pb_const (c s k : ℕ) (pars : List ℕ) :
    2^c * polyBound s k pars = polyBound (c+s) k pars := by
  unfold polyBound; ring

theorem h2q3cjp_pb_mul (s k s' k' : ℕ) (pars : List ℕ) :
    polyBound s k pars * polyBound s' k' pars = polyBound (s+s') (k+k') pars := by
  unfold polyBound; ring

def h2q3cjpZ (M : H2MMenu) : ℕ := Classical.choose (h2q3cjp_menu_const M)
def h2q3cjpA (M : H2MMenu) : ℕ := Classical.choose (Classical.choose_spec (h2q3cjp_menu_const M))
theorem h2q3cjp_menu_spec (M : H2MMenu) : 1 ≤ h2q3cjpZ M ∧ ∀ t ∈ M.tiles, t.rows ≤ h2q3cjpZ M ∧
    t.inner ≤ h2q3cjpZ M ∧ t.cols ≤ h2q3cjpZ M ∧ t.rows ≤ t.inner^(h2q3cjpA M) ∧
    t.cols ≤ t.inner^(h2q3cjpA M) :=
  Classical.choose_spec (Classical.choose_spec (h2q3cjp_menu_const M))

def h2q3cjpNeed (M : H2MMenu) (pars : List ℕ) : Need :=
  { word := 3*h2q3cjpZ M*(polyBound h2Q3VolK h2Q3VolK pars+1)^(h2q3cjpA M+1)+100,
    cells := 3*M.tiles.length+6*polyBound h2Q3VolK h2Q3VolK pars+7*(polyBound h2Q3VolK h2Q3VolK pars*polyBound h2Q3VolK h2Q3VolK pars)+5,
    depth := 1 }

theorem h2q3cjpNeed_poly (M : H2MMenu) : PolyNeedN (h2q3cjpNeed M) := by
  set a := h2q3cjpA M+1 with ha
  set z := 3*h2q3cjpZ M+100 with hz
  refine ⟨z+(h2Q3VolK+1)*a+(3*M.tiles.length+18)+(h2Q3VolK+h2Q3VolK), h2Q3VolK*a+(h2Q3VolK+h2Q3VolK), fun pars => ?_⟩
  have hq1 := h2Q_polyBound_pos h2Q3VolK h2Q3VolK pars
  have e65 : polyBound (h2Q3VolK+1) h2Q3VolK pars = 2*polyBound h2Q3VolK h2Q3VolK pars := h2Q_polyBound_succ h2Q3VolK h2Q3VolK pars
  refine ⟨?_, ?_, ?_⟩
  · show 3*h2q3cjpZ M*(polyBound h2Q3VolK h2Q3VolK pars+1)^a+100 ≤ _
    have h1 : (polyBound h2Q3VolK h2Q3VolK pars+1)^a ≤ polyBound ((h2Q3VolK+1)*a) (h2Q3VolK*a) pars := by
      rw [← h2q3cjp_pb_pow (h2Q3VolK+1) h2Q3VolK a pars]; exact Nat.pow_le_pow_left (by omega) a
    have h2 : 1 ≤ (polyBound h2Q3VolK h2Q3VolK pars+1)^a := Nat.one_le_pow _ _ (by omega)
    have h3 : 3*h2q3cjpZ M*(polyBound h2Q3VolK h2Q3VolK pars+1)^a+100 ≤ z*(polyBound h2Q3VolK h2Q3VolK pars+1)^a := by
      rw [hz]; nlinarith
    have h4 : z ≤ 2^z := Nat.le_of_lt Nat.lt_two_pow_self
    calc _ ≤ z*(polyBound h2Q3VolK h2Q3VolK pars+1)^a := h3
      _ ≤ 2^z*polyBound ((h2Q3VolK+1)*a) (h2Q3VolK*a) pars := Nat.mul_le_mul h4 h1
      _ = polyBound (z+(h2Q3VolK+1)*a) (h2Q3VolK*a) pars := h2q3cjp_pb_const _ _ _ _
      _ ≤ _ := polyBound_mono (by omega) (by omega) pars
  · show 3*M.tiles.length+6*polyBound h2Q3VolK h2Q3VolK pars+7*(polyBound h2Q3VolK h2Q3VolK pars*polyBound h2Q3VolK h2Q3VolK pars)+5 ≤ _
    have hqq : polyBound h2Q3VolK h2Q3VolK pars*polyBound h2Q3VolK h2Q3VolK pars = polyBound (h2Q3VolK+h2Q3VolK) (h2Q3VolK+h2Q3VolK) pars := by
      rw [h2q3cjp_pb_mul]
    have h1 : 3*M.tiles.length+6*polyBound h2Q3VolK h2Q3VolK pars+7*(polyBound h2Q3VolK h2Q3VolK pars*polyBound h2Q3VolK h2Q3VolK pars)+5
        ≤ (3*M.tiles.length+18)*(polyBound h2Q3VolK h2Q3VolK pars*polyBound h2Q3VolK h2Q3VolK pars) := by
      nlinarith [Nat.mul_le_mul hq1 hq1]
    have h4 : 3*M.tiles.length+18 ≤ 2^(3*M.tiles.length+18) := Nat.le_of_lt Nat.lt_two_pow_self
    calc _ ≤ _ := h1
      _ ≤ 2^(3*M.tiles.length+18)*polyBound (h2Q3VolK+h2Q3VolK) (h2Q3VolK+h2Q3VolK) pars := by rw [← hqq]; exact Nat.mul_le_mul h4 le_rfl
      _ = polyBound (3*M.tiles.length+18+(h2Q3VolK+h2Q3VolK)) (h2Q3VolK+h2Q3VolK) pars := h2q3cjp_pb_const _ _ _ _
      _ ≤ _ := polyBound_mono (by omega) (by omega) pars
  · show 1 ≤ _
    exact (h2Q_polyBound_pos 0 0 pars).trans (polyBound_mono (by omega) (by omega) pars)

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrJobsPlanStage` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JA (`plan_of`): the stage
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

def h2q3cjpK0 (M : H2MMenu) : ℕ := Classical.choose (h2q3cj_jobCount_done M)

def h2q3cjpK (M : H2MMenu) : ℕ := 40*M.tiles.length+700+738*h2q3cjpK0 M
def h2q3cjpG (M : H2MMenu) (pars : List ℕ) : ℕ :=
  (40*M.tiles.length+1700)*(polyBound h2Q3VolK h2Q3VolK pars+1)^2

def h2q3cjpLib (M : H2MMenu) (base : ℕ) : Program :=
  [h2q3cjpBody M (base+1) (base+2), h2q3cjpShapeBody, h2q3cjpCeilBody]

theorem h2q3cjp_span {r : Set ℤ} {a n : ℕ} (h : ∀ c < n, ((a+c : ℕ) : ℤ) ∈ r) :
    oracleLightDenseSpan r a n := by
  intro i h0 hi
  obtain ⟨c, rfl⟩ : ∃ c : ℕ, i = c := ⟨i.toNat, by omega⟩
  have := h c (by exact_mod_cast hi)
  simpa using this

theorem h2q3cjp_hlen (M : H2MMenu) : 0 < M.tiles.length := by
  have h1 := List.Forall₂.length_eq M.hTiles
  have h2 := M.hNonempty
  have : 0 < M.entries.length := List.length_pos_iff.mpr h2
  omega

theorem h2q3cjp_qfacts {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (I : H2Q3CIn x hp) {q : ℕ}
    (hk0 : ∀ s : Fin I.ng, 0 < I.O.keys (I.gs s))
    (hsumk : ∑ s : Fin I.ng, I.O.keys (I.gs s)*I.D.cols ≤ q)
    (hrw0 : ∀ s : Fin I.ng, 0 < (I.rw s).length) (hsumrw : ∑ s : Fin I.ng, (I.rw s).length ≤ q) :
    I.ng ≤ q ∧ (∀ s : Fin I.ng, (I.rw s).length ≤ q) ∧
      (0 < I.D.cols → ∀ s : Fin I.ng, I.O.keys (I.gs s) ≤ q ∧ I.D.cols ≤ q) := by
  refine ⟨?_, fun s => ?_, fun hc s => ?_⟩
  · calc I.ng = ∑ s : Fin I.ng, 1 := by simp
      _ ≤ ∑ s : Fin I.ng, (I.rw s).length := Finset.sum_le_sum fun s _ => hrw0 s
      _ ≤ q := hsumrw
  · exact (Finset.single_le_sum (f := fun s : Fin I.ng => (I.rw s).length) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ s)).trans hsumrw
  · have h := (Finset.single_le_sum (f := fun s : Fin I.ng => I.O.keys (I.gs s)*I.D.cols)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)).trans hsumk
    have := hk0 s
    exact ⟨le_trans (Nat.le_mul_of_pos_right _ hc) h, le_trans (Nat.le_mul_of_pos_left _ this) h⟩

theorem h2q3cjp_clock (M : H2MMenu) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (I : H2Q3CIn x hp) (hlen : 0 < M.tiles.length) (hinj : Function.Injective I.gs)
    (hInv : H2MInventory M I.O) (hrwle : ∀ s, (I.rw s).length ≤ I.O.rows (I.gs s))
    (hk0 : ∀ s : Fin I.ng, 0 < I.O.keys (I.gs s))
    (hsumk : ∑ s : Fin I.ng, I.O.keys (I.gs s)*I.D.cols ≤ polyBound h2Q3VolK h2Q3VolK (foldedScratchOracleTask.pars x))
    (hrw0 : ∀ s : Fin I.ng, 0 < (I.rw s).length)
    (hsumrw : ∑ s : Fin I.ng, (I.rw s).length ≤ polyBound h2Q3VolK h2Q3VolK (foldedScratchOracleTask.pars x)) :
    h2q3cjpT I M ≤ h2Clock (h2q3cjpK M) M.N (h2q3cjpG M) (foldedScratchOracleTask.pars x) := by
  obtain ⟨hngq, hrwq, hkc⟩ := h2q3cjp_qfacts I hk0 hsumk hrw0 hsumrw
  have hsz : 0 < I.D.cols → _ := fun hc => h2q3cjp_sizes I M hlen hc hrw0 hsumrw hk0
    (fun s => (hkc hc s).1) (fun h => (hkc hc ⟨0,h⟩).2)
  unfold h2Clock
  by_cases hr : h2Regular M.N (foldedScratchOracleTask.pars x)
  · simp only [hr, ↓reduceIte, Nat.add_zero]
    have hjc := Classical.choose_spec (h2q3cj_jobCount_done M) x hp I hr hInv hinj hrwle
    exact h2q3cjp_T_reg I M hlen (fun hc => ⟨(hsz hc).2.2.2.2.2.1, (hsz hc).2.2.2.2.2.2.1,
      (hsz hc).2.2.2.2.2.2.2⟩) hjc
  · simp only [hr, ↓reduceIte]
    have := h2q3cjp_T_poly I M hlen (fun hc => ⟨(hsz hc).1, (hsz hc).2.1, (hsz hc).2.2.1,
      (hsz hc).2.2.2.1, (hsz hc).2.2.2.2.1⟩)
    exact le_trans this (Nat.le_add_left _ _)

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrJobsPlanSpec` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JA (`plan_of`): the spec of the stage
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option maxHeartbeats 64000000 in
def h2q3cjpStage (M : H2MMenu) (ps : PlanStage) : H2QStage (H2Q3CRows M ps) (H2Q3CJA M ps) where
  lib := h2q3cjpLib M
  entry := 0
  K := h2q3cjpK M
  N := M.N
  g := h2q3cjpG M
  need := h2q3cjpNeed M
  need_poly := h2q3cjpNeed_poly M
  spec base P hInst lim d x _ hp hn source plan b hb mem live r fr hPre hNeed := by
    obtain ⟨ro, fro, rd, frd, ng, grp, rOff, aOff, rowT, D, hc, F, Tp, G, O, gs, slot, valPtr, rl,
      bl, rPtr, aPtr, rw, il, wPtr, iPtr, hSeg, hSpan, hfro, hrf, hOwn, hRows⟩ := hPre
    let I : H2Q3CIn x hp := ⟨ro, fro, rd, frd, ng, grp, rOff, aOff, rowT, D, hc, F, Tp, G, O, gs,
      slot, valPtr, rl, bl, rPtr, aPtr, rw, il, wPtr, iPtr⟩
    have hAt : I.At M ps lim hn source plan b hb mem live r fr :=
      ⟨hSeg, hSpan, hfro, hrf, hOwn, hRows⟩
    have hOwn' := hOwn
    obtain ⟨hSo, hdo, hfo, hrfo, hNat, hOF, hInv, hTabs⟩ := hOwn'
    obtain ⟨hZ, hall⟩ := h2q3cjp_menu_spec M
    obtain ⟨hinj, hk0, hsumk, hrw0, hsumrw, hrwle⟩ := h2q3cjp_nums I hAt
    obtain ⟨hngq, hrwq, hkc⟩ := h2q3cjp_qfacts I hk0 hsumk hrw0 hsumrw
    have hlen := h2q3cjp_hlen M
    have hword := hNeed.word
    have hcells := hNeed.cells
    have hsw := hNeed.space
    have hdep := hNeed.depth
    simp only [h2q3cjpNeed] at hword hcells hdep
    set q := polyBound h2Q3VolK h2Q3VolK (foldedScratchOracleTask.pars x) with hq
    have hT1 : 1 ≤ (q+1)^(h2q3cjpA M+1) := Nat.one_le_pow _ _ (by omega)
    have hW : ∀ n : ℕ, n ≤ 3*h2q3cjpZ M*(q+1)^(h2q3cjpA M+1)+100 → (n : ℤ) ≤ lim.word :=
      fun n hn => le_trans (by exact_mod_cast hn) hword
    have h100 : (100 : ℤ) ≤ lim.word := by
      have := hW 100 (by omega); exact_mod_cast this
    have hmenuW : ∀ t ∈ M.tiles, (t.rows : ℤ) ≤ lim.word ∧ (t.inner : ℤ) ≤ lim.word ∧
        (t.cols : ℤ) ≤ lim.word := by
      intro t ht
      obtain ⟨a1, a2, a3, -, -⟩ := hall t ht
      have hZT : h2q3cjpZ M ≤ 3*h2q3cjpZ M*(q+1)^(h2q3cjpA M+1) := by
        calc h2q3cjpZ M = h2q3cjpZ M*1 := by ring
          _ ≤ h2q3cjpZ M*(q+1)^(h2q3cjpA M+1) := Nat.mul_le_mul_left _ hT1
          _ ≤ _ := by nlinarith
      exact ⟨hW _ (by omega), hW _ (by omega), hW _ (by omega)⟩
    -- sizes of the plan
    have hLq : 0 < I.D.cols → (h2q3cjJobs I M).length ≤ q*q := fun hc' =>
      (h2q3cjp_sizes I M hlen hc' hrw0 hsumrw hk0 (fun s => (hkc hc' s).1)
        (fun h => (hkc hc' ⟨0,h⟩).2)).2.2.2.1
    have hL0 : ¬ 0 < I.D.cols → (h2q3cjJobs I M).length = 0 := fun hc' => by
      rw [h2q3cjp_jobs_nil I M (by omega)]; rfl
    have hfin : 6*I.ng+7*(h2q3cjJobs I M).length ≤ 6*q+7*(q*q) := by
      by_cases hc' : 0 < I.D.cols
      · have := hLq hc'; omega
      · have := hL0 hc'; omega
    have hroomA : fr+3*M.tiles.length+6*I.ng+7*(h2q3cjJobs I M).length+5 ≤ lim.space := by omega
    have hsp : q+1 ≤ lim.space := by omega
    have hNum : 0 < I.D.cols → H2cjpNum I M lim := fun hc' =>
      h2q3cjp_num_of I M hZ hlen hall hk0 (fun s => (hkc hc' s).1) hrwq (fun s => (hkc hc' s).2)
        hsp hword
    have hb0 : P[base+0]? = some (h2q3cjpBody M (base+1) (base+2)) := by
      rw [hInst 0 (by simp [h2q3cjpLib])]; simp [h2q3cjpLib]
    have hS : P[base+1]? = some h2q3cjpShapeBody := by
      rw [hInst 1 (by simp [h2q3cjpLib])]; simp [h2q3cjpLib]
    have hC : P[base+2]? = some h2q3cjpCeilBody := by
      rw [hInst 2 (by simp [h2q3cjpLib])]; simp [h2q3cjpLib]
    have hcore := h2q3cjp_core (P := P) (d := d) (pS := base+1) (pC := base+2) I M hAt hsw h100
      (by omega) hS hC hmenuW hlen hroomA hNum
    obtain ⟨out, t, live', hex, ht, hQ⟩ := hcore
    have hT : t ≤ h2Clock (h2q3cjpK M) M.N (h2q3cjpG M) (foldedScratchOracleTask.pars x) :=
      ht.trans (h2q3cjp_clock M I hlen hinj hInv hrwle hk0 hsumk hrw0 hsumrw)
    unfold H2cjpFin at hQ
    obtain ⟨q0, q1, q2, q3, q4, q5, qM, qS, qL, qJ, qG, qT⟩ := hQ
    have hng' : (if 0 < I.D.cols then I.ng else 0) ≤ I.ng := by split_ifs <;> omega
    refine ⟨_, hb0, out, t, live', _, _, hT, hex, q0, ?_, ?_, ?_, q1, ?_, qM, ?_⟩
    · omega
    · omega
    · show _ ≤ fr + (3*M.tiles.length+6*q+7*(q*q)+5)
      have h6 : 6*(if 0 < I.D.cols then I.ng else 0)+7*(h2q3cjJobs I M).length ≤ 6*q+7*(q*q) := by
        omega
      generalize (if 0 < I.D.cols then I.ng else 0) = n' at h6 ⊢
      omega
    · have := qL 0 (by norm_num); simpa using this
    · refine ⟨I, r, fr, fr+3*M.tiles.length+6*(if 0 < I.D.cols then I.ng else 0),
        fr+3*M.tiles.length+6*(if 0 < I.D.cols then I.ng else 0)+3*(h2q3cjJobs I M).length, ?_⟩
      refine ⟨?_, h2q3cjp_span qL, ?_, le_rfl, h2q3cjp_at_frame I hAt qM qS, ?_, h2q3cjp_span qJ,
        ?_, h2q3cjp_span qG, qT⟩
      · intro i hi
        simp only [List.length_cons, List.length_nil] at hi
        interval_cases i
        · simpa using q1
        · simpa using q2
        · simpa using q3
        · simpa using q4
        · simpa using q5
      · omega
      · omega
      · omega

theorem frontierH2Q3CJ_plan_proof (M : H2MMenu) (ps : PlanStage) (Dv : H2Q3CJDivmod) :
    Nonempty (H2QStage (H2Q3CRows M ps) (H2Q3CJA M ps)) := ⟨h2q3cjpStage M ps⟩

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrJobsPlanDone` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JA: the plan stage `frontierH2Q3CJ_plan_of`
-/

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

theorem frontierH2Q3CJ_plan_of_done : type_of% @frontierH2Q3CJ_plan_of :=
  fun M ps Dv => frontierH2Q3CJ_plan_proof M ps Dv

end
end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierH2Q3CJ_plan_of_done

end

/-! ### merged from `FrontierH2_Q3_CsrJobsScatterSpec` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JB: the contracts of the loops

The program is `h2q3cjsBody` (`FrontierH2_Q3_CsrJobsScatterCode`). Each loop of it has a contract
here, as a `Prop`-valued `abbrev` (`H2cjs*`), proved in its own file as
`theorem h2q3cjs*_proof : H2cjs* := ...`; the consumers take the claims they use as hypotheses, so
no `sorry` is needed anywhere.

Layout (`H2cjsLay`, from the frame pointer `fr`): `cn (L+1) | cz (q) | cj (L+1) | rowB (q) | colB (c) |
S (4N) | ct (3(L+1)) | qb (N) | rb2 (2N) | zt (N) | rcd (4)`, where `L` is the job count, `q = reqs`,
`c = cols`, `N` the stream length.

Registers `< 25` are the frame registers (`H2cjsRegs`); every loop leaves them alone (and registers
`≥ 25` are scratch).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-! ## Ghost data -/

/-- A stream entry `(z, job, row mod R, job mod C)`. -/
abbrev H2cjsEnt : Type := ℕ × ℕ × ℕ × ℕ

/-- Number of entries of the job `j`. -/
def h2q3cjsCntJ (Sq : List H2cjsEnt) (j : ℕ) : ℕ := (Sq.filter fun e => decide (e.2.1 = j)).length

/-- Number of entries of the request `z`. -/
def h2q3cjsCntZ (Sq : List H2cjsEnt) (z : ℕ) : ℕ := (Sq.filter fun e => decide (e.1 = z)).length

/-- Prefix sums `Σ_{j' < j} f j'` (job offsets, request cursors). -/
def h2q3cjsPre (f : ℕ → ℕ) (j : ℕ) : ℕ := ((List.range j).map f).sum

/-- The slot of stream position `k` in the job-major lists: `off(job k) + #earlier entries of job k`. -/
def h2q3cjsSlot (Sq : List H2cjsEnt) (k : ℕ) : ℕ :=
  h2q3cjsPre (h2q3cjsCntJ Sq) (Sq.getD k (0,0,0,0)).2.1 +
    ((Sq.take k).filter fun e => decide (e.2.1 = (Sq.getD k (0,0,0,0)).2.1)).length

/-- The compact cell of stream position `k`: `cur(z k) + #earlier entries of request z k`. -/
def h2q3cjsCellK (Sq : List H2cjsEnt) (k : ℕ) : ℕ :=
  h2q3cjsPre (h2q3cjsCntZ Sq) (Sq.getD k (0,0,0,0)).1 +
    ((Sq.take k).filter fun e => decide (e.1 = (Sq.getD k (0,0,0,0)).1)).length

/-- Array `a[0..n)` holds `f` and is live. -/
def H2cjsArr (mem : ℕ → ℤ) (r : Set ℤ) (a n : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ i < n, mem (a+i) = (f i : ℤ) ∧ ((a+i : ℕ) : ℤ) ∈ r

/-! ## The layout and the registers -/

structure H2cjsLay where
  fr : ℕ
  L : ℕ
  q : ℕ
  c : ℕ
  N : ℕ

namespace H2cjsLay
def cn (y : H2cjsLay) : ℕ := y.fr
def cz (y : H2cjsLay) : ℕ := y.fr+y.L+1
def cj (y : H2cjsLay) : ℕ := y.cz+y.q
def rowB (y : H2cjsLay) : ℕ := y.cj+y.L+1
def colB (y : H2cjsLay) : ℕ := y.rowB+y.q
def S (y : H2cjsLay) : ℕ := y.colB+y.c
def ct (y : H2cjsLay) : ℕ := y.S+4*y.N
def qb (y : H2cjsLay) : ℕ := y.ct+3*(y.L+1)
def rb2 (y : H2cjsLay) : ℕ := y.qb+y.N
def zt (y : H2cjsLay) : ℕ := y.rb2+2*y.N
def rcd (y : H2cjsLay) : ℕ := y.zt+y.N
def top (y : H2cjsLay) : ℕ := y.rcd+4
end H2cjsLay

/-- The frame registers hold the layout (`2 = fr`, `4 = L`, `11 = c`, `12 = q`, `13 = N`, `14..24`
the table addresses). -/
def H2cjsRegs (y : H2cjsLay) (σ : State) : Prop :=
  σ.loc 2 = (y.fr : ℤ) ∧ σ.loc 4 = (y.L : ℤ) ∧ σ.loc 11 = (y.c : ℤ) ∧ σ.loc 12 = (y.q : ℤ) ∧
  σ.loc 13 = (y.N : ℤ) ∧ σ.loc 14 = (y.cn : ℤ) ∧ σ.loc 15 = (y.cz : ℤ) ∧ σ.loc 16 = (y.cj : ℤ) ∧
  σ.loc 17 = (y.rowB : ℤ) ∧ σ.loc 18 = (y.colB : ℤ) ∧ σ.loc 19 = (y.S : ℤ) ∧
  σ.loc 20 = (y.ct : ℤ) ∧ σ.loc 21 = (y.qb : ℤ) ∧ σ.loc 22 = (y.rb2 : ℤ) ∧
  σ.loc 23 = (y.zt : ℤ) ∧ σ.loc 24 = (y.rcd : ℤ)

/-! ## Pass 1: the stream table -/

/-- The state of the pass-1 tables after the first `k` entries of `Sq`: `S[0..k)` holds them,
`cn[j]` and `cz[z]` count them. -/
def H2cjsP1 (y : H2cjsLay) (Sq : List H2cjsEnt) (k : ℕ) (mem : ℕ → ℤ) (r : Set ℤ) : Prop :=
  (∀ k' < k, ∀ e, Sq[k']? = some e →
    mem (y.S+4*k') = (e.1 : ℤ) ∧ mem (y.S+4*k'+1) = (e.2.1 : ℤ) ∧
    mem (y.S+4*k'+2) = (e.2.2.1 : ℤ) ∧ mem (y.S+4*k'+3) = (e.2.2.2 : ℤ) ∧
    ∀ i < 4, ((y.S+4*k'+i : ℕ) : ℤ) ∈ r) ∧
  H2cjsArr mem r y.cn (y.L+1) (h2q3cjsCntJ (Sq.take k)) ∧
  H2cjsArr mem r y.cz y.q (h2q3cjsCntZ (Sq.take k))

/-- The addresses pass 1 may write: `cn`, `cz`, `rowB`, `colB`, `S`. -/
def H2cjsP1Frame (y : H2cjsLay) (m m' : ℕ → ℤ) : Prop :=
  ∀ a, (a < y.cn ∨ y.cj ≤ a) → (a < y.rowB ∨ y.ct ≤ a) → m' a = m a

/-! ### Block table of a record: `arr[i] := i / R` by a wrapping counter -/

/-- `h2q3cjsBlkS arr n R q m i` (registers) writes `arr[i] = i/R` for `i < n`. -/
abbrev H2cjsBlk : Prop :=
  ∀ (lim : Limits) (P : Program) (d : ℕ) (arr n R q m i : ℕ) (a nv Rv : ℕ) (σ : State) (r : Set ℤ),
    (lim.space : ℤ) ≤ lim.word →
    σ.loc arr = (a : ℤ) → σ.loc n = (nv : ℤ) → σ.loc R = (Rv : ℤ) → 0 < Rv → a+nv ≤ lim.space →
    q ≠ m → q ≠ i → m ≠ i → q ≠ arr → q ≠ n → q ≠ R → m ≠ arr → m ≠ n → m ≠ R → i ≠ arr → i ≠ n →
    i ≠ R →
    IEnds lim P d (h2q3cjsBlkS arr n R q m i) σ r (40*nv+30) fun σ' r' =>
      (∀ x, x ≠ q → x ≠ m → x ≠ i → σ'.loc x = σ.loc x) ∧
      (∀ z, σ'.mem z = if a ≤ z ∧ z < a+nv then (((z-a)/Rv : ℕ) : ℤ) else σ.mem z) ∧
      (∀ j < nv, ((a+j : ℕ) : ℤ) ∈ r') ∧ r ⊆ r'

/-! ### The incidence loop -/

/-- The entry of an incidence: `(z, jb+rb·NC+cb, row-rb·R, job-cb·C)`, or `(z, L, 0, 0)` if the
record has no jobs. -/
def h2q3cjsEntOf (has : Bool) (L jb NC R C z row job rb cb : ℕ) : H2cjsEnt :=
  if has then (z, jb+rb*NC+cb, row-rb*R, job-cb*C) else (z, L, 0, 0)

/-- `for t < |il s|` of `h2q3cjsIncBody`: per incidence the entry goes to `S[k]` and counts. -/
abbrev H2cjsInc : Prop :=
  ∀ (lim : Limits) (P : Program) (d : ℕ) (y : H2cjsLay) (Sq : List H2cjsEnt) (σ : State)
    (r : Set ℤ) (has : Bool) (ip cnt k0 jobTab jb NC R C : ℕ) (zF rowF jobF rbF cbF : ℕ → ℕ),
    (lim.space : ℤ) ≤ lim.word → H2cjsRegs y σ → y.top ≤ lim.space →
    σ.loc 10 = (jobTab : ℤ) → σ.loc 27 = (ip : ℤ) → σ.loc 28 = (cnt : ℤ) →
    σ.loc 29 = (if has then 1 else 0) → σ.loc 31 = (R : ℤ) → σ.loc 32 = (C : ℤ) →
    σ.loc 34 = (NC : ℤ) → σ.loc 36 = (jb : ℤ) → σ.loc 47 = (k0 : ℤ) →
    Sq.length = y.N → k0+cnt ≤ y.N →
    (∀ t < cnt, Sq[k0+t]? = some (h2q3cjsEntOf has y.L jb NC R C (zF t) (rowF t) (jobF t) (rbF t) (cbF t))) →
    (∀ t < cnt, zF t < y.q ∧ (h2q3cjsEntOf has y.L jb NC R C (zF t) (rowF t) (jobF t) (rbF t) (cbF t)).2.1 ≤ y.L) →
    (∀ t < cnt, σ.mem (ip+2*t) = (zF t : ℤ) ∧ ((ip+2*t : ℕ) : ℤ) ∈ r ∧
      σ.mem (ip+2*t+1) = (rowF t : ℤ) ∧ ((ip+2*t+1 : ℕ) : ℤ) ∈ r ∧
      σ.mem (jobTab+zF t) = (jobF t : ℤ) ∧ ((jobTab+zF t : ℕ) : ℤ) ∈ r) →
    (∀ t < cnt, has = true →
      σ.mem (y.rowB+rowF t) = (rbF t : ℤ) ∧ ((y.rowB+rowF t : ℕ) : ℤ) ∈ r ∧
      σ.mem (y.colB+jobF t) = (cbF t : ℤ) ∧ ((y.colB+jobF t : ℕ) : ℤ) ∈ r ∧
      rbF t*R ≤ rowF t ∧ cbF t*C ≤ jobF t) →
    (∀ t < cnt, ip+2*t+1 < y.fr ∧ jobTab+zF t < y.fr) →
    (∀ t < cnt, has = true → rowF t < y.q ∧ jobF t < y.c) →
    H2cjsP1 y Sq k0 σ.mem r →
    IEnds lim P d (Stmt.for 40 (v 28) h2q3cjsIncBody) σ r (400*cnt+50) fun σ' r' =>
      (∀ x, (x < 40 ∨ 49 < x) → σ'.loc x = σ.loc x) ∧ σ'.loc 47 = ((k0+cnt : ℕ) : ℤ) ∧
      H2cjsP1 y Sq (k0+cnt) σ'.mem r' ∧ H2cjsP1Frame y σ.mem σ'.mem ∧ r ⊆ r'

/-! ### Pass 1 -/

section Pass1

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

/-- The static tables pass 1 reads (all below the frame pointer `fr`, live, with the contents of
the rows' format, the plan tables of JA and the dictionary's job column). -/
structure H2cjsStat (I : H2Q3CIn x hp) (M : H2MMenu) (mem : ℕ → ℤ) (r : Set ℤ) (y : H2cjsLay)
    (rowT jobTab jp gt : ℕ) : Prop where
  hL : y.L = (h2q3cjJobs I M).length
  hq : y.q = h2QReqs x hp
  hc : 0 < I.ng → y.c = I.D.cols
  hc0 : I.ng = 0 → y.c = 0
  hN : y.N = (h2q3cjF I).length
  rowT_lt : rowT+4*I.ng ≤ y.fr
  rowT_live : ∀ i < 4*I.ng, ((rowT+i : ℕ) : ℤ) ∈ r
  rowT_val : ∀ s : Fin I.ng, ∃ wp ip : ℕ,
    mem (rowT+4*s.val) = (wp : ℤ) ∧ mem (rowT+4*s.val+1) = ((I.rw s).length : ℤ) ∧
    mem (rowT+4*s.val+2) = (ip : ℤ) ∧ mem (rowT+4*s.val+3) = ((I.il s).length : ℤ) ∧
    ip+2*(I.il s).length ≤ y.fr ∧ (∀ i < 2*(I.il s).length, ((ip+i : ℕ) : ℤ) ∈ r) ∧
    ∀ t p, (I.il s)[t]? = some p → mem (ip+2*t) = (p.1.val : ℤ) ∧ mem (ip+2*t+1) = (p.2 : ℤ)
  job_lt : jobTab+h2QReqs x hp ≤ y.fr
  job_live : ∀ z < h2QReqs x hp, ((jobTab+z : ℕ) : ℤ) ∈ r
  job_val : ∀ z : Fin (h2QReqs x hp), mem (jobTab+z.val) = (I.D.job z : ℤ)
  jp_lt : jp+3*(h2q3cjJobs I M).length ≤ y.fr
  jp_live : ∀ i < 3*(h2q3cjJobs I M).length, ((jp+i : ℕ) : ℤ) ∈ r
  jp_val : ∀ j q, (h2q3cjJobs I M)[j]? = some q → mem (jp+3*j) = (q.1.val : ℤ)
  gt_lt : gt+4*(h2q3cjJobs I M).length ≤ y.fr
  gt_live : ∀ i < 4*(h2q3cjJobs I M).length, ((gt+i : ℕ) : ℤ) ∈ r
  gt_val : ∀ j q, (h2q3cjJobs I M)[j]? = some q →
    mem (gt+4*j+2) = (h2q3cjR I M q.1 : ℤ) ∧ mem (gt+4*j+3) = (h2q3cjC I M q.1 : ℤ)
  rowA : ∀ s, ∀ p ∈ I.il s, p.2 < (I.rw s).length
  jobA : ∀ z, I.D.job z < I.D.cols
  rwq : ∀ s, (I.rw s).length ≤ h2QReqs x hp

/-- The block-table work of pass 1: per record with jobs, `|rw s|+cols`. -/
def h2q3cjsBlkCost (I : H2Q3CIn x hp) (M : H2MMenu) : ℕ :=
  ∑ s : Fin I.ng, if 0 < h2q3cjNR I M s*h2q3cjNC I M s then (I.rw s).length+I.D.cols else 0

/-- One record of pass 1 (`h2q3cjsPass1Body`, loop variable `25 = s`). -/
abbrev H2cjsRec : Prop :=
  ∀ (I : H2Q3CIn x hp) (M : H2MMenu) (lim : Limits) (P : Program) (d : ℕ) (y : H2cjsLay)
    (rowT jobTab jp gt : ℕ) (σ : State) (r : Set ℤ) (s : Fin I.ng),
    (lim.space : ℤ) ≤ lim.word → H2cjsRegs y σ → y.top ≤ lim.space →
    σ.loc 5 = (jp : ℤ) → σ.loc 6 = (gt : ℤ) → σ.loc 8 = (rowT : ℤ) → σ.loc 10 = (jobTab : ℤ) →
    H2cjsStat I M σ.mem r y rowT jobTab jp gt →
    σ.loc 25 = (s.val : ℤ) → σ.loc 36 = (h2q3cjsJb I M s : ℤ) → σ.loc 47 = (h2q3cjPos I s 0 : ℤ) →
    H2cjsP1 y (h2q3cjsSq I M) (h2q3cjPos I s 0) σ.mem r →
    IEnds lim P d h2q3cjsPass1Body σ r
      (400*(1+(I.il s).length+(if 0 < h2q3cjNR I M s*h2q3cjNC I M s then
        (I.rw s).length+I.D.cols else 0))+400) fun σ' r' =>
      (∀ x', x' ≤ 25 → σ'.loc x' = σ.loc x') ∧
      σ'.loc 36 = ((h2q3cjsJb I M s+(if 0 < h2q3cjNR I M s*h2q3cjNC I M s then
        h2q3cjNR I M s*h2q3cjNC I M s else 0) : ℕ) : ℤ) ∧
      σ'.loc 47 = ((h2q3cjPos I s 0+(I.il s).length : ℕ) : ℤ) ∧
      H2cjsP1 y (h2q3cjsSq I M) (h2q3cjPos I s 0+(I.il s).length) σ'.mem r' ∧
      H2cjsP1Frame y σ.mem σ'.mem ∧ r ⊆ r'

/-- All of pass 1 (`h2q3cjsPass1`): the zeroed `cn`, `cz` (and `cj`) become the counts of the
stream table `h2q3cjsSq`. -/
abbrev H2cjsPass1 : Prop :=
  ∀ (I : H2Q3CIn x hp) (M : H2MMenu) (lim : Limits) (P : Program) (d : ℕ) (y : H2cjsLay)
    (rowT jobTab jp gt : ℕ) (σ : State) (r : Set ℤ),
    (lim.space : ℤ) ≤ lim.word → H2cjsRegs y σ → y.top ≤ lim.space →
    σ.loc 5 = (jp : ℤ) → σ.loc 6 = (gt : ℤ) → σ.loc 8 = (rowT : ℤ) → σ.loc 9 = (I.ng : ℤ) →
    σ.loc 10 = (jobTab : ℤ) →
    H2cjsStat I M σ.mem r y rowT jobTab jp gt →
    H2cjsArr σ.mem r y.cn (y.L+1) (fun _ => 0) → H2cjsArr σ.mem r y.cz y.q (fun _ => 0) →
    IEnds lim P d h2q3cjsPass1 σ r
      (810*(I.ng+y.N+h2q3cjsBlkCost I M)+400) fun σ' r' =>
      (∀ x', x' < 25 → σ'.loc x' = σ.loc x') ∧
      H2cjsP1 y (h2q3cjsSq I M) y.N σ'.mem r' ∧ H2cjsP1Frame y σ.mem σ'.mem ∧ r ⊆ r'

end Pass1

/-! ## The prefix loops and pass 2 (abstract in the stream table `Sq`) -/

/-- `h2q3cjsPrefJ`: `ct[j] = [f j, qb+off j, rb2+2·off j]` for `j ≤ L`, from `cn[j] = f j`. -/
abbrev H2cjsPrefJ : Prop :=
  ∀ (lim : Limits) (P : Program) (d : ℕ) (y : H2cjsLay) (f : ℕ → ℕ) (σ : State) (r : Set ℤ),
    (lim.space : ℤ) ≤ lim.word → H2cjsRegs y σ → y.top ≤ lim.space →
    H2cjsArr σ.mem r y.cn (y.L+1) f → h2q3cjsPre f (y.L+1) ≤ y.N →
    IEnds lim P d h2q3cjsPrefJ σ r (200*(y.L+1)+50) fun σ' r' =>
      (∀ x', x' < 25 → σ'.loc x' = σ.loc x') ∧
      (∀ a, (a < y.ct ∨ y.ct+3*(y.L+1) ≤ a) → σ'.mem a = σ.mem a) ∧
      (∀ j ≤ y.L, σ'.mem (y.ct+3*j) = (f j : ℤ) ∧
        σ'.mem (y.ct+3*j+1) = ((y.qb+h2q3cjsPre f j : ℕ) : ℤ) ∧
        σ'.mem (y.ct+3*j+2) = ((y.rb2+2*h2q3cjsPre f j : ℕ) : ℤ)) ∧
      (∀ i < 3*(y.L+1), ((y.ct+i : ℕ) : ℤ) ∈ r') ∧ r ⊆ r'

/-- `h2q3cjsPrefZ`: from `cz[z] = f z` (`Σ f = N`): `cz[z] := Σ_{z'<z} f z'` and the fold table
`zt[cur z + t] = z` (`t < f z`). -/
abbrev H2cjsPrefZ : Prop :=
  ∀ (lim : Limits) (P : Program) (d : ℕ) (y : H2cjsLay) (f : ℕ → ℕ) (σ : State) (r : Set ℤ),
    (lim.space : ℤ) ≤ lim.word → H2cjsRegs y σ → y.top ≤ lim.space →
    H2cjsArr σ.mem r y.cz y.q f → h2q3cjsPre f y.q = y.N →
    IEnds lim P d h2q3cjsPrefZ σ r (200*(y.q+y.N)+50) fun σ' r' =>
      (∀ x', x' < 25 → σ'.loc x' = σ.loc x') ∧
      (∀ a, (a < y.cz ∨ y.cz+y.q ≤ a) → (a < y.zt ∨ y.zt+y.N ≤ a) → σ'.mem a = σ.mem a) ∧
      H2cjsArr σ'.mem r' y.cz y.q (h2q3cjsPre f) ∧
      (∀ z < y.q, ∀ t < f z, σ'.mem (y.zt+h2q3cjsPre f z+t) = (z : ℤ)) ∧
      (∀ c < y.N, ((y.zt+c : ℕ) : ℤ) ∈ r') ∧ r ⊆ r'

/-- `h2q3cjsPass2`: with `cz = cursors`, `cj = 0`, the table `S = Sq` and `ct`, the job lists
`qb`, `rb2` get the cells and the `[row mod R, job mod C]` pairs in the job-major order. -/
abbrev H2cjsPass2 : Prop :=
  ∀ (lim : Limits) (P : Program) (d : ℕ) (y : H2cjsLay) (Sq : List H2cjsEnt) (σ : State)
    (r : Set ℤ),
    (lim.space : ℤ) ≤ lim.word → H2cjsRegs y σ → y.top ≤ lim.space → Sq.length = y.N →
    (∀ e ∈ Sq, e.1 < y.q ∧ e.2.1 ≤ y.L) →
    (∀ k < y.N, ∀ e, Sq[k]? = some e →
      σ.mem (y.S+4*k) = (e.1 : ℤ) ∧ σ.mem (y.S+4*k+1) = (e.2.1 : ℤ) ∧
      σ.mem (y.S+4*k+2) = (e.2.2.1 : ℤ) ∧ σ.mem (y.S+4*k+3) = (e.2.2.2 : ℤ) ∧
      ∀ i < 4, ((y.S+4*k+i : ℕ) : ℤ) ∈ r) →
    (∀ j ≤ y.L, σ.mem (y.ct+3*j) = (h2q3cjsCntJ Sq j : ℤ) ∧
      σ.mem (y.ct+3*j+1) = ((y.qb+h2q3cjsPre (h2q3cjsCntJ Sq) j : ℕ) : ℤ) ∧
      σ.mem (y.ct+3*j+2) = ((y.rb2+2*h2q3cjsPre (h2q3cjsCntJ Sq) j : ℕ) : ℤ) ∧
      ∀ i < 3, ((y.ct+3*j+i : ℕ) : ℤ) ∈ r) →
    H2cjsArr σ.mem r y.cz y.q (h2q3cjsPre (h2q3cjsCntZ Sq)) →
    H2cjsArr σ.mem r y.cj (y.L+1) (fun _ => 0) →
    IEnds lim P d h2q3cjsPass2 σ r (400*y.N+50) fun σ' r' =>
      (∀ x', x' < 25 → σ'.loc x' = σ.loc x') ∧
      (∀ a, (a < y.cz ∨ y.cz+y.q ≤ a) → (a < y.cj ∨ y.cj+y.L+1 ≤ a) →
        (a < y.qb ∨ y.qb+y.N ≤ a) → (a < y.rb2 ∨ y.rb2+2*y.N ≤ a) → σ'.mem a = σ.mem a) ∧
      (∀ k < y.N, ∀ e, Sq[k]? = some e →
        σ'.mem (y.qb+h2q3cjsSlot Sq k) = (h2q3cjsCellK Sq k : ℤ) ∧
        σ'.mem (y.rb2+2*h2q3cjsSlot Sq k) = (e.2.2.1 : ℤ) ∧
        σ'.mem (y.rb2+2*h2q3cjsSlot Sq k+1) = (e.2.2.2 : ℤ)) ∧
      (∀ i < y.N, ((y.qb+i : ℕ) : ℤ) ∈ r') ∧ (∀ i < 2*y.N, ((y.rb2+i : ℕ) : ℤ) ∈ r') ∧ r ⊆ r'

/-! ## The straight-line parts -/

/-- The memory facts the prologue reads (cell, value, live). -/
structure H2cjsProFacts (mem : ℕ → ℤ) (live : Set ℤ) (r rr L jp gt ro rowT ng rd ra cols ctx reqs dsc
    jobTab : ℕ) : Prop where
  a1 : mem (r+1) = (rr : ℤ) ∧ ((r+1 : ℕ) : ℤ) ∈ live
  a2 : mem (r+2) = (L : ℤ) ∧ ((r+2 : ℕ) : ℤ) ∈ live
  a3 : mem (r+3) = (jp : ℤ) ∧ ((r+3 : ℕ) : ℤ) ∈ live
  a4 : mem (r+4) = (gt : ℤ) ∧ ((r+4 : ℕ) : ℤ) ∈ live
  b1 : mem (rr+1) = (ro : ℤ) ∧ ((rr+1 : ℕ) : ℤ) ∈ live
  b2 : mem (rr+2) = (rowT : ℤ) ∧ ((rr+2 : ℕ) : ℤ) ∈ live
  c1 : mem (ro+2) = (ng : ℤ) ∧ ((ro+2 : ℕ) : ℤ) ∈ live
  c2 : mem (ro+1) = (rd : ℤ) ∧ ((ro+1 : ℕ) : ℤ) ∈ live
  d1 : mem (rd+1) = (ra : ℤ) ∧ ((rd+1 : ℕ) : ℤ) ∈ live
  d2 : mem (rd+2) = (dsc : ℤ) ∧ ((rd+2 : ℕ) : ℤ) ∈ live
  e1 : mem (ra+4) = (cols : ℤ) ∧ ((ra+4 : ℕ) : ℤ) ∈ live
  e2 : mem (ra+1) = (ctx : ℤ) ∧ ((ra+1 : ℕ) : ℤ) ∈ live
  f1 : mem (ctx+10)-mem (ctx+9) = (reqs : ℤ) ∧ ((ctx+9 : ℕ) : ℤ) ∈ live ∧ ((ctx+10 : ℕ) : ℤ) ∈ live
  g1 : mem (dsc+6) = (jobTab : ℤ) ∧ ((dsc+6 : ℕ) : ℤ) ∈ live

/-- `h2q3cjsPrologue`: loads the frame registers (`3 = rr`, `4 = L`, `5 = jp`, `6 = gt`, `7 = ro`,
`8 = rowT`, `9 = ng`, `10 = jobTab`, `11 = cols`, `12 = reqs`; scratch `25..28`). -/
abbrev H2cjsPro : Prop :=
  ∀ (lim : Limits) (P : Program) (d : ℕ) (σ : State) (live : Set ℤ) (r rr L jp gt ro rowT ng rd ra
    cols ctx reqs dsc jobTab : ℕ),
    (lim.space : ℤ) ≤ lim.word → σ.loc 1 = (r : ℤ) → (reqs : ℤ) ≤ lim.word →
    (∀ a ∈ ({r+1, r+2, r+3, r+4, rr+1, rr+2, ro+1, ro+2, rd+1, rd+2, ra+1, ra+4, ctx+9, ctx+10,
      dsc+6} : Finset ℕ), a < lim.space) →
    H2cjsProFacts σ.mem live r rr L jp gt ro rowT ng rd ra cols ctx reqs dsc jobTab →
    IEnds lim P d h2q3cjsPrologue σ live 300 fun σ' r' =>
      σ'.loc 3 = (rr : ℤ) ∧ σ'.loc 4 = (L : ℤ) ∧ σ'.loc 5 = (jp : ℤ) ∧ σ'.loc 6 = (gt : ℤ) ∧
      σ'.loc 7 = (ro : ℤ) ∧ σ'.loc 8 = (rowT : ℤ) ∧ σ'.loc 9 = (ng : ℤ) ∧
      σ'.loc 10 = (jobTab : ℤ) ∧ σ'.loc 11 = (if ng = 0 then 0 else (cols : ℤ)) ∧ σ'.loc 12 = (reqs : ℤ) ∧
      (∀ x', x' < 3 → σ'.loc x' = σ.loc x') ∧ σ'.mem = σ.mem ∧ r' = live

/-- `h2q3cjsNLoop`: `13 := Σ_s |il s|` from the rows table `M(rowT+4s+3)`. -/
abbrev H2cjsNLoop : Prop :=
  ∀ (lim : Limits) (P : Program) (d : ℕ) (σ : State) (r : Set ℤ) (rowT ng : ℕ) (f : ℕ → ℕ),
    (lim.space : ℤ) ≤ lim.word → σ.loc 8 = (rowT : ℤ) → σ.loc 9 = (ng : ℤ) →
    (∀ s < ng, σ.mem (rowT+4*s+3) = (f s : ℤ) ∧ ((rowT+4*s+3 : ℕ) : ℤ) ∈ r ∧
      rowT+4*s+3 < lim.space) →
    ((List.range ng).map f).sum ≤ lim.space →
    IEnds lim P d h2q3cjsNLoop σ r (60*ng+30) fun σ' r' =>
      σ'.loc 13 = (((List.range ng).map f).sum : ℕ) ∧
      (∀ x', x' ≠ 13 → x' ≠ 29 → σ'.loc x' = σ.loc x') ∧ σ'.mem = σ.mem ∧ r' = r

/-- `h2q3cjsLayout`: registers `14..24` from `2, 4, 11, 12, 13`. -/
abbrev H2cjsLayoutC : Prop :=
  ∀ (lim : Limits) (P : Program) (d : ℕ) (σ : State) (r : Set ℤ) (y : H2cjsLay),
    (lim.space : ℤ) ≤ lim.word → y.top ≤ lim.space → σ.loc 2 = (y.fr : ℤ) → σ.loc 4 = (y.L : ℤ) →
    σ.loc 11 = (y.c : ℤ) → σ.loc 12 = (y.q : ℤ) → σ.loc 13 = (y.N : ℤ) →
    IEnds lim P d h2q3cjsLayout σ r 300 fun σ' r' =>
      H2cjsRegs y σ' ∧ (∀ x', (x' < 14 ∨ 24 < x') → σ'.loc x' = σ.loc x') ∧ σ'.mem = σ.mem ∧
      r' = r

/-- `h2q3cjsFill`: zeroes `[cn, rowB)` (`cn`, `cz`, `cj`). -/
abbrev H2cjsZero : Prop :=
  ∀ (lim : Limits) (P : Program) (d : ℕ) (σ : State) (r : Set ℤ) (y : H2cjsLay),
    (lim.space : ℤ) ≤ lim.word → H2cjsRegs y σ → y.top ≤ lim.space →
    IEnds lim P d h2q3cjsFill σ r (13*(2*y.L+2+y.q)+60) fun σ' r' =>
      (∀ x', x' < 25 → σ'.loc x' = σ.loc x') ∧
      (∀ z, σ'.mem z = if y.cn ≤ z ∧ z < y.rowB then 0 else σ.mem z) ∧
      H2cjsArr σ'.mem r' y.cn (y.L+1) (fun _ => 0) ∧ H2cjsArr σ'.mem r' y.cz y.q (fun _ => 0) ∧
      H2cjsArr σ'.mem r' y.cj (y.L+1) (fun _ => 0) ∧ r ⊆ r'

/-- `h2q3cjsEpilogue`: the record `[top, r, ct, zt]` at `rcd`, `loc 0 := rcd`. -/
abbrev H2cjsEpi : Prop :=
  ∀ (lim : Limits) (P : Program) (d : ℕ) (σ : State) (r : Set ℤ) (y : H2cjsLay) (r0 : ℕ),
    (lim.space : ℤ) ≤ lim.word → H2cjsRegs y σ → y.top ≤ lim.space → σ.loc 1 = (r0 : ℤ) →
    IEnds lim P d h2q3cjsEpilogue σ r 300 fun σ' r' =>
      σ'.loc 0 = (y.rcd : ℤ) ∧ (∀ x', x' ≠ 0 → σ'.loc x' = σ.loc x') ∧
      (∀ a, (a < y.rcd ∨ y.top ≤ a) → σ'.mem a = σ.mem a) ∧
      σ'.mem y.rcd = (y.top : ℤ) ∧ σ'.mem (y.rcd+1) = (r0 : ℤ) ∧ σ'.mem (y.rcd+2) = (y.ct : ℤ) ∧
      σ'.mem (y.rcd+3) = (y.zt : ℤ) ∧ (∀ i < 4, ((y.rcd+i : ℕ) : ℤ) ∈ r') ∧ r ⊆ r'

/-! ## The bridge to the format `H2Q3CJBAt` -/

/-- From the abstract tables (pass 2, prefix loops) to `H2Q3CJBAt` for the stream table
`h2q3cjsSq I M`. -/
abbrev H2cjsBridge : Prop :=
  ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (I : H2Q3CIn x hp) (M : H2MMenu) (y : H2cjsLay)
    (mem : ℕ → ℤ) (r : Set ℤ),
    y.L = (h2q3cjJobs I M).length → y.N = (h2q3cjF I).length → y.q = h2QReqs x hp →
    (∀ s, ∀ p ∈ I.il s, p.2 < (I.rw s).length) → (∀ z, I.D.job z < I.D.cols) →
    (∀ j ≤ y.L, mem (y.ct+3*j) = (h2q3cjsCntJ (h2q3cjsSq I M) j : ℤ) ∧
      mem (y.ct+3*j+1) = ((y.qb+h2q3cjsPre (h2q3cjsCntJ (h2q3cjsSq I M)) j : ℕ) : ℤ) ∧
      mem (y.ct+3*j+2) = ((y.rb2+2*h2q3cjsPre (h2q3cjsCntJ (h2q3cjsSq I M)) j : ℕ) : ℤ) ∧
      ∀ i < 3, ((y.ct+3*j+i : ℕ) : ℤ) ∈ r) →
    (∀ k < y.N, ∀ e, (h2q3cjsSq I M)[k]? = some e →
      mem (y.qb+h2q3cjsSlot (h2q3cjsSq I M) k) = (h2q3cjsCellK (h2q3cjsSq I M) k : ℤ) ∧
      mem (y.rb2+2*h2q3cjsSlot (h2q3cjsSq I M) k) = (e.2.2.1 : ℤ) ∧
      mem (y.rb2+2*h2q3cjsSlot (h2q3cjsSq I M) k+1) = (e.2.2.2 : ℤ)) →
    (∀ i < y.N, ((y.qb+i : ℕ) : ℤ) ∈ r) → (∀ i < 2*y.N, ((y.rb2+i : ℕ) : ℤ) ∈ r) →
    (∀ z < y.q, ∀ t < h2q3cjsCntZ (h2q3cjsSq I M) z,
      mem (y.zt+h2q3cjsPre (h2q3cjsCntZ (h2q3cjsSq I M)) z+t) = (z : ℤ)) →
    (∀ c < y.N, ((y.zt+c : ℕ) : ℤ) ∈ r) →
    H2Q3CJBAt I M mem r y.ct y.zt y.rcd

/-- The entries of the stream table are in range (so pass 2 and the counts are safe). -/
abbrev H2cjsRange : Prop :=
  ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (I : H2Q3CIn x hp) (M : H2MMenu),
    (∀ s, ∀ p ∈ I.il s, p.2 < (I.rw s).length) → (∀ z, I.D.job z < I.D.cols) →
    (h2q3cjsSq I M).length = (h2q3cjF I).length ∧
    ∀ e ∈ h2q3cjsSq I M, e.1 < h2QReqs x hp ∧ e.2.1 ≤ (h2q3cjJobs I M).length

/-! ## Facts, frames, bounds -/

/-- The body of `H2Q3CJA`, for explicit objects. -/
def H2cjsJAAt (M : H2MMenu) (ps : PlanStage) (lim : Limits) (x : OracleInst) [NeZero x.p]
    (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ) (r fr : ℕ)
    (I : H2Q3CIn x hp) (rr frr jp gt : ℕ) : Prop :=
    let L := h2q3cjJobs I M
    Seg mem r [(fr : ℤ),(rr : ℤ),(L.length : ℤ),(jp : ℤ),(gt : ℤ)] ∧
    oracleLightDenseSpan live r 5 ∧ frr ≤ r ∧ r+5 ≤ fr ∧
    I.At M ps lim hn source plan b hb mem live rr frr ∧
    jp+3*L.length ≤ r ∧ oracleLightDenseSpan live jp (3*L.length) ∧
    gt+4*L.length ≤ r ∧ oracleLightDenseSpan live gt (4*L.length) ∧
    ∀ j (hj : j < L.length), let q := L[j]
      Seg mem (jp+3*j) [(q.1.val : ℤ),(q.2.1 : ℤ),(q.2.2 : ℤ)] ∧
      Seg mem (gt+4*j) [(h2q3cjEntry I M q.1 : ℤ),(h2q3cjDepth I M q.1 : ℤ),(h2q3cjR I M q.1 : ℤ),
        (h2q3cjC I M q.1 : ℤ)]

theorem H2cjsJAAt_iff (M : H2MMenu) (ps : PlanStage) (lim : Limits) (x : OracleInst)
    [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ) (r fr : ℕ) :
    H2Q3CJA M ps lim x hp hn source plan b hb mem live r fr ↔
      ∃ (I : H2Q3CIn x hp) (rr frr jp gt : ℕ),
        H2cjsJAAt M ps lim x hp hn source plan b hb mem live r fr I rr frr jp gt := Iff.rfl

/-- The layout of the stage for the plan of `I`, from the frame pointer `fr`. -/
def h2q3cjsLayOf {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (I : H2Q3CIn x hp) (M : H2MMenu)
    (fr : ℕ) : H2cjsLay :=
  ⟨fr,(h2q3cjJobs I M).length,h2QReqs x hp,if I.ng = 0 then 0 else I.D.cols,(h2q3cjF I).length⟩

/-- The static facts: the registers of the prologue and the tables of pass 1, from JA's state. -/
abbrev H2cjsFacts : Prop :=
  ∀ (M : H2MMenu) (ps : PlanStage) (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p)
    (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ) (r fr : ℕ)
    (I : H2Q3CIn x hp) (rr frr jp gt : ℕ),
    H2cjsJAAt M ps lim x hp hn source plan b hb mem live r fr I rr frr jp gt →
    ∃ ro rowT rd ra ctx dsc jobTab : ℕ,
      H2cjsProFacts mem live r rr (h2q3cjJobs I M).length jp gt ro rowT I.ng rd ra I.D.cols ctx
        (h2QReqs x hp) dsc jobTab ∧
      (∀ a ∈ ({r+1, r+2, r+3, r+4, rr+1, rr+2, ro+1, ro+2, rd+1, rd+2, ra+1, ra+4, ctx+9, ctx+10,
        dsc+6} : Finset ℕ), a < fr) ∧
      H2cjsStat I M mem live (h2q3cjsLayOf I M fr) rowT jobTab jp gt ∧
      (∀ s, ∀ p ∈ I.il s, p.2 < (I.rw s).length) ∧ (∀ z, I.D.job z < I.D.cols) ∧
      (∀ s, (I.rw s).length ≤ h2QReqs x hp)

/-- `I.At` is stable when the cells below `frr` stay and the live set grows. -/
abbrev H2cjsAtFrame : Prop :=
  ∀ (M : H2MMenu) (ps : PlanStage) (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p)
    (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem mem' : ℕ → ℤ) (live live' : Set ℤ)
    (I : H2Q3CIn x hp) (rr frr : ℕ),
    I.At M ps lim hn source plan b hb mem live rr frr → (∀ z < frr, mem' z = mem z) →
    live ⊆ live' → I.At M ps lim hn source plan b hb mem' live' rr frr

/-- The need of the stage. -/
def h2q3cjsNeed (pars : List ℕ) : Need :=
  { word := 0, cells := 20*polyBound (h2Q3VolK+h2Q3VolK) (h2Q3VolK+h2Q3VolK) pars+20, depth := 0 }

abbrev H2cjsNeedPoly : Prop := PolyNeedN h2q3cjsNeed

/-- The cells and the clock of the stage, for the plan of `I` (`I.At`): the cells
`5(L+1)+2q+c+8N+4` of the layout fit `h2q3cjsNeed`; the time `2000·(ng+L+q+N+blk+1)` fits the
regular clock (by `h2q3cj_jobCount`, `h2q3cj_blkEnv`, `h2Q3CR_incEnv`, `h2WidthMax ≤ C·(env+1)`)
and, off the regular set, `g pars` (from the caps of `H2MTabsAt'`). -/
abbrev H2cjsBounds (M : H2MMenu) (ps : PlanStage) : Prop :=
  ∃ (K Nn : ℕ) (g : List ℕ → ℕ), ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p)
    (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
    (I : H2Q3CIn x hp) (rr frr : ℕ),
    I.At M ps lim hn source plan b hb mem live rr frr →
    5*((h2q3cjJobs I M).length+1)+2*h2QReqs x hp+(if I.ng = 0 then 0 else I.D.cols)+8*(h2q3cjF I).length+4 ≤
      (h2q3cjsNeed (foldedScratchOracleTask.pars x)).cells ∧
    2000*(I.ng+(h2q3cjJobs I M).length+h2QReqs x hp+(h2q3cjF I).length+h2q3cjsBlkCost I M+1) ≤
      h2Clock K Nn g (foldedScratchOracleTask.pars x)

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrJobsScatterSeg` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JB: the straight-line parts (prologue, layout, epilogue, zeroing)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp H2q3s5

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- Safe evaluation of a register expression, by the given facts. -/
theorem h2q3cjs_esr {σ : State} {r : Set ℤ} {e : Expr} {z : ℤ} (hreg : oracleNativeRegisterExpr e = true)
    (hs : e.Safe lim σ) (hv : e.val σ = z) : ESR lim σ r e z :=
  ⟨hs, hv, reads_reg hreg⟩

theorem h2q3cjs_top_le (y : H2cjsLay) : y.fr+y.L+1+y.q+y.L+1+y.q+y.c+4*y.N+3*(y.L+1)+y.N+2*y.N+y.N+4 = y.top := by
  simp only [H2cjsLay.top, H2cjsLay.rcd, H2cjsLay.zt, H2cjsLay.rb2, H2cjsLay.qb, H2cjsLay.ct,
    H2cjsLay.S, H2cjsLay.colB, H2cjsLay.rowB, H2cjsLay.cj, H2cjsLay.cz, H2cjsLay.cn]
  try omega

set_option hygiene false in
macro "h2q3cjs_sf" : tactic =>
  `(tactic| (simp [Expr.Safe, Expr.val, Op.eval, Function.update_apply, Expr.cost, H2cjsLay.top,
    H2cjsLay.rcd, H2cjsLay.zt, H2cjsLay.rb2, H2cjsLay.qb, H2cjsLay.ct, H2cjsLay.S, H2cjsLay.colB,
    H2cjsLay.rowB, H2cjsLay.cj, H2cjsLay.cz, H2cjsLay.cn, h2, h4, h11, h12, h13, abs_le, hab] <;> omega))

set_option hygiene false in
macro "h2q3cjs_sl" : tactic =>
  `(tactic| (refine IEnds.setThen _ ?hs rfl (reads_reg (by decide)) (by simp [Expr.cost]) ?_; case hs => h2q3cjs_sf))

set_option maxHeartbeats 2000000 in
theorem h2q3cjsLayoutC_proof : H2cjsLayoutC := by
  intro lim P d σ r y hsw htop h2 h4 h11 h12 h13
  have hW : (y.top : ℤ) ≤ lim.word := le_trans (by exact_mod_cast htop) hsw
  have ht := h2q3cjs_top_le y
  have hW' : ((y.fr+y.L+1+y.q+y.L+1+y.q+y.c+4*y.N+3*(y.L+1)+y.N+2*y.N+y.N+4 : ℕ) : ℤ) ≤ lim.word := by
    rw [ht]; exact hW
  push_cast at hW'
  have hab : |(y.L:ℤ)+1| = y.L+1 := abs_of_nonneg (by positivity)
  unfold h2q3cjsLayout
  h2q3cjs_sl
  h2q3cjs_sl
  h2q3cjs_sl
  h2q3cjs_sl
  h2q3cjs_sl
  h2q3cjs_sl
  h2q3cjs_sl
  h2q3cjs_sl
  h2q3cjs_sl
  h2q3cjs_sl
  refine IEnds.set ?_ (reads_reg (by decide)) (by simp [Expr.cost]) ?_
  · h2q3cjs_sf
  · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?hb, rfl, rfl⟩
    case hb => intro x' hx; simp (disch := omega) only [Function.update_of_ne]
    all_goals simp [Expr.val, Op.eval, Function.update_apply, H2cjsLay.cn, H2cjsLay.cz, H2cjsLay.cj,
      H2cjsLay.rowB, H2cjsLay.colB, H2cjsLay.S, H2cjsLay.ct, H2cjsLay.qb, H2cjsLay.rb2,
      H2cjsLay.zt, H2cjsLay.rcd, h2, h4, h11, h12, h13]

theorem h2q3cjsEpi_proof : H2cjsEpi := by
  intro lim P d σ r y r0 hsw hregs htop h1
  obtain ⟨g2, g4, g11, g12, g13, g14, g15, g16, g17, g18, g19, g20, g21, g22, g23, g24⟩ := hregs
  have hW : (y.top : ℤ) ≤ lim.word := le_trans (by exact_mod_cast htop) hsw
  have ht : y.top = y.rcd+4 := rfl
  have hct : y.ct ≤ y.rcd := by simp only [H2cjsLay.rcd, H2cjsLay.zt, H2cjsLay.rb2, H2cjsLay.qb]; omega
  have hzt : y.zt ≤ y.rcd := by simp only [H2cjsLay.rcd]; omega
  unfold h2q3cjsEpilogue
  refine IEnds.storeI (b := y.rcd) (IPR.var g24) (IPR.addN (IPR.var g24) (IPR.const (n := 4) (by omega)) (by omega))
    (by omega) (by simp [Expr.cost]) ?_
  intro σ1 hl1 hm1 ho1
  have e1 : σ1.loc 24 = y.rcd := by rw [hl1]; exact g24
  refine IEnds.storeI (b := y.rcd+1) (IPR.addN (IPR.var e1) (IPR.const (n := 1) (by omega)) (by omega)) (IPR.var (z := r0) (by rw [hl1]; exact h1))
    (by omega) (by simp [Expr.cost]) ?_
  intro σ2 hl2 hm2 ho2
  have e2 : σ2.loc 24 = y.rcd := by rw [hl2]; exact e1
  refine IEnds.storeI (b := y.rcd+2) (IPR.addN (IPR.var e2) (IPR.const (n := 2) (by omega)) (by omega)) (IPR.var (z := y.ct) (by rw [hl2, hl1]; exact g20))
    (by omega) (by simp [Expr.cost]) ?_
  intro σ3 hl3 hm3 ho3
  have e3 : σ3.loc 24 = y.rcd := by rw [hl3]; exact e2
  refine IEnds.storeI (b := y.rcd+3) (IPR.addN (IPR.var e3) (IPR.const (n := 3) (by omega)) (by omega)) (IPR.var (z := y.zt) (by rw [hl3, hl2, hl1]; exact g23))
    (by omega) (by simp [Expr.cost]) ?_
  intro σ4 hl4 hm4 ho4
  have e4 : σ4.loc 24 = y.rcd := by rw [hl4]; exact e3
  refine IEnds.setL (IPR.var e4) (by simp [Expr.cost]) ?_
  intro σ5 h0 hl5 hm5
  refine ⟨h0, fun x' hx => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hl5 x' hx, hl4, hl3, hl2, hl1]
  · intro a ha
    rw [hm5, ho4 a (by omega), ho3 a (by omega), ho2 a (by omega), ho1 a (by omega)]
  · rw [hm5, ho4 _ (by omega), ho3 _ (by omega), ho2 _ (by omega), hm1]; simp [ht]
  · rw [hm5, ho4 _ (by omega), ho3 _ (by omega), hm2]
  · rw [hm5, ho4 _ (by omega), hm3]
  · rw [hm5, hm4]
  · intro i hi
    simp only [Set.mem_insert_iff]
    interval_cases i <;> simp
  · intro z hz
    simp only [Set.mem_insert_iff]; right; right; right; right; exact hz

theorem h2q3cjsPro_proof : H2cjsPro := by
  intro lim P d σ live r rr L jp gt ro rowT ng rd ra cols ctx reqs dsc jobTab hsw h1 hreqs hS hF
  obtain ⟨a1, a2, a3, a4, b1, b2, c1, c2, d1, d2, e1, e2, f1, g1⟩ := hF
  have s0 : r+1 < lim.space := hS _ (by simp)
  have s1 : r+2 < lim.space := hS _ (by simp)
  have s2 : r+3 < lim.space := hS _ (by simp)
  have s3 : r+4 < lim.space := hS _ (by simp)
  have s4 : rr+1 < lim.space := hS _ (by simp)
  have s5 : rr+2 < lim.space := hS _ (by simp)
  have s6 : ro+1 < lim.space := hS _ (by simp)
  have s7 : ro+2 < lim.space := hS _ (by simp)
  have s8 : rd+1 < lim.space := hS _ (by simp)
  have s9 : rd+2 < lim.space := hS _ (by simp)
  have s10 : ra+1 < lim.space := hS _ (by simp)
  have s11 : ra+4 < lim.space := hS _ (by simp)
  have s12 : ctx+9 < lim.space := hS _ (by simp)
  have s13 : ctx+10 < lim.space := hS _ (by simp)
  have s14 : dsc+6 < lim.space := hS _ (by simp)
  have p0_1 : σ.loc 1 = (r : ℤ) := h1
  have m0 : σ.mem = σ.mem := rfl
  have q0 : ∀ x' < 3, σ.loc x' = σ.loc x' := fun _ _ => rfl
  unfold h2q3cjsPrologue
  refine IEnds.setI (IPR.load (IPR.addN (IPR.var p0_1) (IPR.const (n := 1) (by omega)) (by omega)) s0 (w := (rr : ℤ)) (by rw [m0]; exact a1.1) a1.2) (by simp [Expr.cost]) ?_
  intro σ1 hv1 ho1 hm1
  have m1 : σ1.mem = σ.mem := by rw [hm1, m0]
  have q1 : ∀ x' < 3, σ1.loc x' = σ.loc x' := fun x' hx => (ho1 x' (by omega)).trans (q0 x' hx)
  have p1_1 : σ1.loc 1 = (r : ℤ) := (ho1 1 (by decide)).trans p0_1
  have p1_3 : σ1.loc 3 = (rr : ℤ) := hv1
  refine IEnds.setI (IPR.load (IPR.addN (IPR.var p1_1) (IPR.const (n := 2) (by omega)) (by omega)) s1 (w := (L : ℤ)) (by rw [m1]; exact a2.1) a2.2) (by simp [Expr.cost]) ?_
  intro σ2 hv2 ho2 hm2
  have m2 : σ2.mem = σ.mem := by rw [hm2, m1]
  have q2 : ∀ x' < 3, σ2.loc x' = σ.loc x' := fun x' hx => (ho2 x' (by omega)).trans (q1 x' hx)
  have p2_1 : σ2.loc 1 = (r : ℤ) := (ho2 1 (by decide)).trans p1_1
  have p2_3 : σ2.loc 3 = (rr : ℤ) := (ho2 3 (by decide)).trans p1_3
  have p2_4 : σ2.loc 4 = (L : ℤ) := hv2
  refine IEnds.setI (IPR.load (IPR.addN (IPR.var p2_1) (IPR.const (n := 3) (by omega)) (by omega)) s2 (w := (jp : ℤ)) (by rw [m2]; exact a3.1) a3.2) (by simp [Expr.cost]) ?_
  intro σ3 hv3 ho3 hm3
  have m3 : σ3.mem = σ.mem := by rw [hm3, m2]
  have q3 : ∀ x' < 3, σ3.loc x' = σ.loc x' := fun x' hx => (ho3 x' (by omega)).trans (q2 x' hx)
  have p3_1 : σ3.loc 1 = (r : ℤ) := (ho3 1 (by decide)).trans p2_1
  have p3_3 : σ3.loc 3 = (rr : ℤ) := (ho3 3 (by decide)).trans p2_3
  have p3_4 : σ3.loc 4 = (L : ℤ) := (ho3 4 (by decide)).trans p2_4
  have p3_5 : σ3.loc 5 = (jp : ℤ) := hv3
  refine IEnds.setI (IPR.load (IPR.addN (IPR.var p3_1) (IPR.const (n := 4) (by omega)) (by omega)) s3 (w := (gt : ℤ)) (by rw [m3]; exact a4.1) a4.2) (by simp [Expr.cost]) ?_
  intro σ4 hv4 ho4 hm4
  have m4 : σ4.mem = σ.mem := by rw [hm4, m3]
  have q4 : ∀ x' < 3, σ4.loc x' = σ.loc x' := fun x' hx => (ho4 x' (by omega)).trans (q3 x' hx)
  have p4_1 : σ4.loc 1 = (r : ℤ) := (ho4 1 (by decide)).trans p3_1
  have p4_3 : σ4.loc 3 = (rr : ℤ) := (ho4 3 (by decide)).trans p3_3
  have p4_4 : σ4.loc 4 = (L : ℤ) := (ho4 4 (by decide)).trans p3_4
  have p4_5 : σ4.loc 5 = (jp : ℤ) := (ho4 5 (by decide)).trans p3_5
  have p4_6 : σ4.loc 6 = (gt : ℤ) := hv4
  refine IEnds.setI (IPR.load (IPR.addN (IPR.var p4_3) (IPR.const (n := 1) (by omega)) (by omega)) s4 (w := (ro : ℤ)) (by rw [m4]; exact b1.1) b1.2) (by simp [Expr.cost]) ?_
  intro σ5 hv5 ho5 hm5
  have m5 : σ5.mem = σ.mem := by rw [hm5, m4]
  have q5 : ∀ x' < 3, σ5.loc x' = σ.loc x' := fun x' hx => (ho5 x' (by omega)).trans (q4 x' hx)
  have p5_1 : σ5.loc 1 = (r : ℤ) := (ho5 1 (by decide)).trans p4_1
  have p5_3 : σ5.loc 3 = (rr : ℤ) := (ho5 3 (by decide)).trans p4_3
  have p5_4 : σ5.loc 4 = (L : ℤ) := (ho5 4 (by decide)).trans p4_4
  have p5_5 : σ5.loc 5 = (jp : ℤ) := (ho5 5 (by decide)).trans p4_5
  have p5_6 : σ5.loc 6 = (gt : ℤ) := (ho5 6 (by decide)).trans p4_6
  have p5_7 : σ5.loc 7 = (ro : ℤ) := hv5
  refine IEnds.setI (IPR.load (IPR.addN (IPR.var p5_3) (IPR.const (n := 2) (by omega)) (by omega)) s5 (w := (rowT : ℤ)) (by rw [m5]; exact b2.1) b2.2) (by simp [Expr.cost]) ?_
  intro σ6 hv6 ho6 hm6
  have m6 : σ6.mem = σ.mem := by rw [hm6, m5]
  have q6 : ∀ x' < 3, σ6.loc x' = σ.loc x' := fun x' hx => (ho6 x' (by omega)).trans (q5 x' hx)
  have p6_1 : σ6.loc 1 = (r : ℤ) := (ho6 1 (by decide)).trans p5_1
  have p6_3 : σ6.loc 3 = (rr : ℤ) := (ho6 3 (by decide)).trans p5_3
  have p6_4 : σ6.loc 4 = (L : ℤ) := (ho6 4 (by decide)).trans p5_4
  have p6_5 : σ6.loc 5 = (jp : ℤ) := (ho6 5 (by decide)).trans p5_5
  have p6_6 : σ6.loc 6 = (gt : ℤ) := (ho6 6 (by decide)).trans p5_6
  have p6_7 : σ6.loc 7 = (ro : ℤ) := (ho6 7 (by decide)).trans p5_7
  have p6_8 : σ6.loc 8 = (rowT : ℤ) := hv6
  refine IEnds.setI (IPR.load (IPR.addN (IPR.var p6_7) (IPR.const (n := 2) (by omega)) (by omega)) s7 (w := (ng : ℤ)) (by rw [m6]; exact c1.1) c1.2) (by simp [Expr.cost]) ?_
  intro σ7 hv7 ho7 hm7
  have m7 : σ7.mem = σ.mem := by rw [hm7, m6]
  have q7 : ∀ x' < 3, σ7.loc x' = σ.loc x' := fun x' hx => (ho7 x' (by omega)).trans (q6 x' hx)
  have p7_1 : σ7.loc 1 = (r : ℤ) := (ho7 1 (by decide)).trans p6_1
  have p7_3 : σ7.loc 3 = (rr : ℤ) := (ho7 3 (by decide)).trans p6_3
  have p7_4 : σ7.loc 4 = (L : ℤ) := (ho7 4 (by decide)).trans p6_4
  have p7_5 : σ7.loc 5 = (jp : ℤ) := (ho7 5 (by decide)).trans p6_5
  have p7_6 : σ7.loc 6 = (gt : ℤ) := (ho7 6 (by decide)).trans p6_6
  have p7_7 : σ7.loc 7 = (ro : ℤ) := (ho7 7 (by decide)).trans p6_7
  have p7_8 : σ7.loc 8 = (rowT : ℤ) := (ho7 8 (by decide)).trans p6_8
  have p7_9 : σ7.loc 9 = (ng : ℤ) := hv7
  refine IEnds.setI (IPR.load (IPR.addN (IPR.var p7_7) (IPR.const (n := 1) (by omega)) (by omega)) s6 (w := (rd : ℤ)) (by rw [m7]; exact c2.1) c2.2) (by simp [Expr.cost]) ?_
  intro σ8 hv8 ho8 hm8
  have m8 : σ8.mem = σ.mem := by rw [hm8, m7]
  have q8 : ∀ x' < 3, σ8.loc x' = σ.loc x' := fun x' hx => (ho8 x' (by omega)).trans (q7 x' hx)
  have p8_1 : σ8.loc 1 = (r : ℤ) := (ho8 1 (by decide)).trans p7_1
  have p8_3 : σ8.loc 3 = (rr : ℤ) := (ho8 3 (by decide)).trans p7_3
  have p8_4 : σ8.loc 4 = (L : ℤ) := (ho8 4 (by decide)).trans p7_4
  have p8_5 : σ8.loc 5 = (jp : ℤ) := (ho8 5 (by decide)).trans p7_5
  have p8_6 : σ8.loc 6 = (gt : ℤ) := (ho8 6 (by decide)).trans p7_6
  have p8_7 : σ8.loc 7 = (ro : ℤ) := (ho8 7 (by decide)).trans p7_7
  have p8_8 : σ8.loc 8 = (rowT : ℤ) := (ho8 8 (by decide)).trans p7_8
  have p8_9 : σ8.loc 9 = (ng : ℤ) := (ho8 9 (by decide)).trans p7_9
  have p8_25 : σ8.loc 25 = (rd : ℤ) := hv8
  refine IEnds.setI (IPR.load (IPR.addN (IPR.var p8_25) (IPR.const (n := 1) (by omega)) (by omega)) s8 (w := (ra : ℤ)) (by rw [m8]; exact d1.1) d1.2) (by simp [Expr.cost]) ?_
  intro σ9 hv9 ho9 hm9
  have m9 : σ9.mem = σ.mem := by rw [hm9, m8]
  have q9 : ∀ x' < 3, σ9.loc x' = σ.loc x' := fun x' hx => (ho9 x' (by omega)).trans (q8 x' hx)
  have p9_1 : σ9.loc 1 = (r : ℤ) := (ho9 1 (by decide)).trans p8_1
  have p9_3 : σ9.loc 3 = (rr : ℤ) := (ho9 3 (by decide)).trans p8_3
  have p9_4 : σ9.loc 4 = (L : ℤ) := (ho9 4 (by decide)).trans p8_4
  have p9_5 : σ9.loc 5 = (jp : ℤ) := (ho9 5 (by decide)).trans p8_5
  have p9_6 : σ9.loc 6 = (gt : ℤ) := (ho9 6 (by decide)).trans p8_6
  have p9_7 : σ9.loc 7 = (ro : ℤ) := (ho9 7 (by decide)).trans p8_7
  have p9_8 : σ9.loc 8 = (rowT : ℤ) := (ho9 8 (by decide)).trans p8_8
  have p9_9 : σ9.loc 9 = (ng : ℤ) := (ho9 9 (by decide)).trans p8_9
  have p9_25 : σ9.loc 25 = (rd : ℤ) := (ho9 25 (by decide)).trans p8_25
  have p9_26 : σ9.loc 26 = (ra : ℤ) := hv9
  refine IEnds.setI (IPR.load (IPR.addN (IPR.var p9_26) (IPR.const (n := 4) (by omega)) (by omega)) s11 (w := (cols : ℤ)) (by rw [m9]; exact e1.1) e1.2) (by simp [Expr.cost]) ?_
  intro σ10 hv10 ho10 hm10
  have m10 : σ10.mem = σ.mem := by rw [hm10, m9]
  have q10 : ∀ x' < 3, σ10.loc x' = σ.loc x' := fun x' hx => (ho10 x' (by omega)).trans (q9 x' hx)
  have p10_1 : σ10.loc 1 = (r : ℤ) := (ho10 1 (by decide)).trans p9_1
  have p10_3 : σ10.loc 3 = (rr : ℤ) := (ho10 3 (by decide)).trans p9_3
  have p10_4 : σ10.loc 4 = (L : ℤ) := (ho10 4 (by decide)).trans p9_4
  have p10_5 : σ10.loc 5 = (jp : ℤ) := (ho10 5 (by decide)).trans p9_5
  have p10_6 : σ10.loc 6 = (gt : ℤ) := (ho10 6 (by decide)).trans p9_6
  have p10_7 : σ10.loc 7 = (ro : ℤ) := (ho10 7 (by decide)).trans p9_7
  have p10_8 : σ10.loc 8 = (rowT : ℤ) := (ho10 8 (by decide)).trans p9_8
  have p10_9 : σ10.loc 9 = (ng : ℤ) := (ho10 9 (by decide)).trans p9_9
  have p10_25 : σ10.loc 25 = (rd : ℤ) := (ho10 25 (by decide)).trans p9_25
  have p10_26 : σ10.loc 26 = (ra : ℤ) := (ho10 26 (by decide)).trans p9_26
  have p10_11 : σ10.loc 11 = (cols : ℤ) := hv10
  refine IEnds.setI (IPR.load (IPR.addN (IPR.var p10_26) (IPR.const (n := 1) (by omega)) (by omega)) s10 (w := (ctx : ℤ)) (by rw [m10]; exact e2.1) e2.2) (by simp [Expr.cost]) ?_
  intro σ11 hv11 ho11 hm11
  have m11 : σ11.mem = σ.mem := by rw [hm11, m10]
  have q11 : ∀ x' < 3, σ11.loc x' = σ.loc x' := fun x' hx => (ho11 x' (by omega)).trans (q10 x' hx)
  have p11_1 : σ11.loc 1 = (r : ℤ) := (ho11 1 (by decide)).trans p10_1
  have p11_3 : σ11.loc 3 = (rr : ℤ) := (ho11 3 (by decide)).trans p10_3
  have p11_4 : σ11.loc 4 = (L : ℤ) := (ho11 4 (by decide)).trans p10_4
  have p11_5 : σ11.loc 5 = (jp : ℤ) := (ho11 5 (by decide)).trans p10_5
  have p11_6 : σ11.loc 6 = (gt : ℤ) := (ho11 6 (by decide)).trans p10_6
  have p11_7 : σ11.loc 7 = (ro : ℤ) := (ho11 7 (by decide)).trans p10_7
  have p11_8 : σ11.loc 8 = (rowT : ℤ) := (ho11 8 (by decide)).trans p10_8
  have p11_9 : σ11.loc 9 = (ng : ℤ) := (ho11 9 (by decide)).trans p10_9
  have p11_25 : σ11.loc 25 = (rd : ℤ) := (ho11 25 (by decide)).trans p10_25
  have p11_26 : σ11.loc 26 = (ra : ℤ) := (ho11 26 (by decide)).trans p10_26
  have p11_11 : σ11.loc 11 = (cols : ℤ) := (ho11 11 (by decide)).trans p10_11
  have p11_27 : σ11.loc 27 = (ctx : ℤ) := hv11
  refine IEnds.setI (IPR.sub (IPR.load (IPR.addN (IPR.var p11_27) (IPR.const (n := 10) (by omega)) (by omega)) s13 (w := σ.mem (ctx+10)) (by rw [m11]) f1.2.2) (IPR.load (IPR.addN (IPR.var p11_27) (IPR.const (n := 9) (by omega)) (by omega)) s12 (w := σ.mem (ctx+9)) (by rw [m11]) f1.2.1) (by rw [f1.1, abs_of_nonneg (by positivity)]; exact hreqs)) (by simp [Expr.cost]) ?_
  intro σ12 hv12 ho12 hm12
  have m12 : σ12.mem = σ.mem := by rw [hm12, m11]
  have q12 : ∀ x' < 3, σ12.loc x' = σ.loc x' := fun x' hx => (ho12 x' (by omega)).trans (q11 x' hx)
  have p12_1 : σ12.loc 1 = (r : ℤ) := (ho12 1 (by decide)).trans p11_1
  have p12_3 : σ12.loc 3 = (rr : ℤ) := (ho12 3 (by decide)).trans p11_3
  have p12_4 : σ12.loc 4 = (L : ℤ) := (ho12 4 (by decide)).trans p11_4
  have p12_5 : σ12.loc 5 = (jp : ℤ) := (ho12 5 (by decide)).trans p11_5
  have p12_6 : σ12.loc 6 = (gt : ℤ) := (ho12 6 (by decide)).trans p11_6
  have p12_7 : σ12.loc 7 = (ro : ℤ) := (ho12 7 (by decide)).trans p11_7
  have p12_8 : σ12.loc 8 = (rowT : ℤ) := (ho12 8 (by decide)).trans p11_8
  have p12_9 : σ12.loc 9 = (ng : ℤ) := (ho12 9 (by decide)).trans p11_9
  have p12_25 : σ12.loc 25 = (rd : ℤ) := (ho12 25 (by decide)).trans p11_25
  have p12_26 : σ12.loc 26 = (ra : ℤ) := (ho12 26 (by decide)).trans p11_26
  have p12_11 : σ12.loc 11 = (cols : ℤ) := (ho12 11 (by decide)).trans p11_11
  have p12_27 : σ12.loc 27 = (ctx : ℤ) := (ho12 27 (by decide)).trans p11_27
  have p12_12 : σ12.loc 12 = (reqs : ℤ) := by rw [hv12]; exact f1.1
  refine IEnds.setI (IPR.load (IPR.addN (IPR.var p12_25) (IPR.const (n := 2) (by omega)) (by omega)) s9 (w := (dsc : ℤ)) (by rw [m12]; exact d2.1) d2.2) (by simp [Expr.cost]) ?_
  intro σ13 hv13 ho13 hm13
  have m13 : σ13.mem = σ.mem := by rw [hm13, m12]
  have q13 : ∀ x' < 3, σ13.loc x' = σ.loc x' := fun x' hx => (ho13 x' (by omega)).trans (q12 x' hx)
  have p13_1 : σ13.loc 1 = (r : ℤ) := (ho13 1 (by decide)).trans p12_1
  have p13_3 : σ13.loc 3 = (rr : ℤ) := (ho13 3 (by decide)).trans p12_3
  have p13_4 : σ13.loc 4 = (L : ℤ) := (ho13 4 (by decide)).trans p12_4
  have p13_5 : σ13.loc 5 = (jp : ℤ) := (ho13 5 (by decide)).trans p12_5
  have p13_6 : σ13.loc 6 = (gt : ℤ) := (ho13 6 (by decide)).trans p12_6
  have p13_7 : σ13.loc 7 = (ro : ℤ) := (ho13 7 (by decide)).trans p12_7
  have p13_8 : σ13.loc 8 = (rowT : ℤ) := (ho13 8 (by decide)).trans p12_8
  have p13_9 : σ13.loc 9 = (ng : ℤ) := (ho13 9 (by decide)).trans p12_9
  have p13_25 : σ13.loc 25 = (rd : ℤ) := (ho13 25 (by decide)).trans p12_25
  have p13_26 : σ13.loc 26 = (ra : ℤ) := (ho13 26 (by decide)).trans p12_26
  have p13_11 : σ13.loc 11 = (cols : ℤ) := (ho13 11 (by decide)).trans p12_11
  have p13_27 : σ13.loc 27 = (ctx : ℤ) := (ho13 27 (by decide)).trans p12_27
  have p13_12 : σ13.loc 12 = (reqs : ℤ) := (ho13 12 (by decide)).trans p12_12
  have p13_28 : σ13.loc 28 = (dsc : ℤ) := hv13
  refine IEnds.setI (IPR.load (IPR.addN (IPR.var p13_28) (IPR.const (n := 6) (by omega)) (by omega)) s14 (w := (jobTab : ℤ)) (by rw [m13]; exact g1.1) g1.2) (by simp [Expr.cost]) ?_
  intro σ14 hv14 ho14 hm14
  have m14 : σ14.mem = σ.mem := by rw [hm14, m13]
  have q14 : ∀ x' < 3, σ14.loc x' = σ.loc x' := fun x' hx => (ho14 x' (by omega)).trans (q13 x' hx)
  have p14_1 : σ14.loc 1 = (r : ℤ) := (ho14 1 (by decide)).trans p13_1
  have p14_3 : σ14.loc 3 = (rr : ℤ) := (ho14 3 (by decide)).trans p13_3
  have p14_4 : σ14.loc 4 = (L : ℤ) := (ho14 4 (by decide)).trans p13_4
  have p14_5 : σ14.loc 5 = (jp : ℤ) := (ho14 5 (by decide)).trans p13_5
  have p14_6 : σ14.loc 6 = (gt : ℤ) := (ho14 6 (by decide)).trans p13_6
  have p14_7 : σ14.loc 7 = (ro : ℤ) := (ho14 7 (by decide)).trans p13_7
  have p14_8 : σ14.loc 8 = (rowT : ℤ) := (ho14 8 (by decide)).trans p13_8
  have p14_9 : σ14.loc 9 = (ng : ℤ) := (ho14 9 (by decide)).trans p13_9
  have p14_25 : σ14.loc 25 = (rd : ℤ) := (ho14 25 (by decide)).trans p13_25
  have p14_26 : σ14.loc 26 = (ra : ℤ) := (ho14 26 (by decide)).trans p13_26
  have p14_11 : σ14.loc 11 = (cols : ℤ) := (ho14 11 (by decide)).trans p13_11
  have p14_27 : σ14.loc 27 = (ctx : ℤ) := (ho14 27 (by decide)).trans p13_27
  have p14_12 : σ14.loc 12 = (reqs : ℤ) := (ho14 12 (by decide)).trans p13_12
  have p14_28 : σ14.loc 28 = (dsc : ℤ) := (ho14 28 (by decide)).trans p13_28
  have p14_10 : σ14.loc 10 = (jobTab : ℤ) := hv14
  refine IEnds.iteL (ICR.lt (IPR.var p14_9) (IPR.const (n := 1) (by omega))) (fun ht => ?_) (fun ht => ?_) (by simp [Expr.cost])
  · refine IEnds.setL (IPR.const (n := 0) (by omega)) (by simp [Expr.cost]) ?_
    intro σ' hv ho hm
    have hng : ng = 0 := by omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ho 3 (by decide)]; exact p14_3
    · rw [ho 4 (by decide)]; exact p14_4
    · rw [ho 5 (by decide)]; exact p14_5
    · rw [ho 6 (by decide)]; exact p14_6
    · rw [ho 7 (by decide)]; exact p14_7
    · rw [ho 8 (by decide)]; exact p14_8
    · rw [ho 9 (by decide)]; exact p14_9
    · rw [ho 10 (by decide)]; exact p14_10
    · rw [hv]; simp [hng]
    · rw [ho 12 (by decide)]; exact p14_12
    · intro x' hx; rw [ho x' (by omega)]; exact q14 x' hx
    · rw [hm, m14]
    · rfl
  · refine IEnds.skip ⟨p14_3, p14_4, p14_5, p14_6, p14_7, p14_8, p14_9, p14_10, ?_, p14_12, q14, m14, rfl⟩
    rw [if_neg (by omega)]; exact p14_11


end
end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrJobsScatterSegLoops` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JB: the stream-length loop and the zeroing
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp H2q3s5

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3cjs_sum_mono (f : ℕ → ℕ) {a b : ℕ} (h : a ≤ b) :
    ((List.range a).map f).sum ≤ ((List.range b).map f).sum := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ b hb ih =>
    rw [List.range_succ, List.map_append, List.sum_append]; simp; omega

theorem h2q3cjsNLoop_proof : H2cjsNLoop := by
  intro lim P d σ r rowT ng f hsw h8 h9 hf hsum
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  have hng : ng ≤ lim.space := by
    rcases Nat.eq_zero_or_pos ng with h | h
    · omega
    · have := (hf (ng-1) (by omega)).2.2; omega
  have hk0 : (k 0).cost = 1 := by simp [k, Expr.cost]
  unfold h2q3cjsNLoop
  refine IEnds.setI (IPR.const (n := 0) (by omega)) (by simp [Expr.cost, k]) ?_
  intro σ1 hv1 ho1 hm1
  refine IEnds.mono (T := 60*ng+30-2) ?_ (by omega) (fun _ _ h => h)
  refine IEnds.forVar (fun j σ2 r2 => σ2.loc 13 = ((((List.range j).map f).sum : ℕ) : ℤ) ∧
      (∀ x, x ≠ 13 → x ≠ 29 → σ2.loc x = σ.loc x) ∧ σ2.mem = σ.mem ∧ r2 = r) ng (fun _ => 40)
    ?_ ?_ ?_ ?_ (hW ng hng) ?_
  · refine ⟨by simp [hv1], fun x hx1 hx2 => ?_, hm1, rfl⟩
    simp [Function.update_apply, hx1, hx2, ho1 x hx1]
  · intro j σ2 r2 hj h29 ⟨i13, iO, iM, iR⟩
    subst iR
    have e8 : σ2.loc 8 = rowT := by rw [iO 8 (by decide) (by decide)]; exact h8
    obtain ⟨fv, fl, fs⟩ := hf j hj
    have hsj : ((List.range (j+1)).map f).sum ≤ lim.space := by
      exact le_trans (h2q3cjs_sum_mono f (by omega)) hsum
    have hsj' : ((List.range j).map f).sum + f j ≤ lim.space := by
      rw [List.range_succ, List.map_append, List.sum_append] at hsj; simpa using hsj
    refine IEnds.setL (IPR.add (IPR.var i13) (IPR.load (IPR.addN (IPR.addN (IPR.var e8)
      (IPR.mulN (IPR.const (n := 4) (by omega)) (IPR.var h29) (by omega)) (by omega))
      (IPR.const (n := 3) (by omega)) (by omega)) (z := rowT+4*j+3) (w := (f j : ℤ)) (by omega)
      (by rw [iM]; exact fv) fl) ?_) (by simp [Expr.cost]) ?_
    · rw [abs_of_nonneg (by positivity)]
      push_cast at hsj' ⊢
      have := hW _ hsj'; push_cast at this; exact this
    · intro σ' hv ho hm
      refine ⟨by rw [ho 29 (by decide)]; exact h29, ?_, fun x hx1 hx2 => ?_, by rw [hm, iM], rfl⟩
      · change Function.update σ'.loc 29 ((j:ℤ)+1) 13 = _
        rw [Function.update_of_ne (by decide)]
        rw [hv, List.range_succ, List.map_append, List.sum_append]
        simp
      · change Function.update σ'.loc 29 ((j:ℤ)+1) x = _
        rw [Function.update_of_ne hx2]
        rw [ho x hx1, iO x hx1 hx2]
  · intro σ2 r2 h29 ⟨i13, iO, iM, iR⟩
    exact ⟨i13, fun x hx1 hx2 => by rw [iO x hx1 hx2], iM, iR⟩
  · intro j σ2 r2 hj h29 ⟨i13, iO, iM, iR⟩
    exact ⟨trivial, by simpa [Expr.val] using (by rw [iO 9 (by decide) (by decide)]; exact h9 : σ2.loc 9 = ng), reads_reg (by decide)⟩
  · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, Expr.cost, k] at *
    omega

theorem h2q3cjsZero_proof : H2cjsZero := by
  intro lim P d σ r y hsw hregs htop
  obtain ⟨g2, g4, g11, g12, g13, g14, g15, g16, g17, g18, g19, g20, g21, g22, g23, g24⟩ := hregs
  have hT : y.top ≤ lim.space := htop
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  have hrowB : y.rowB = y.cn+(2*y.L+2+y.q) := by
    simp only [H2cjsLay.rowB, H2cjsLay.cj, H2cjsLay.cz, H2cjsLay.cn]; omega
  have htop' : y.rowB ≤ y.top := by
    simp only [H2cjsLay.top, H2cjsLay.rcd, H2cjsLay.zt, H2cjsLay.rb2, H2cjsLay.qb, H2cjsLay.ct,
      H2cjsLay.S, H2cjsLay.colB, H2cjsLay.rowB, H2cjsLay.cj, H2cjsLay.cz, H2cjsLay.cn]; omega
  unfold h2q3cjsFill
  refine IEnds.setI (IPR.var g14) (by simp [Expr.cost]) ?_
  intro σ1 hv1 ho1 hm1
  refine IEnds.setI (IPR.subN (za := y.rowB) (zb := y.cn) (IPR.var ((ho1 17 (by decide)).trans g17))
    (IPR.var ((ho1 14 (by decide)).trans g14)) (by omega) (hW _ (by omega))) (by simp [Expr.cost]) ?_
  intro σ2 hv2 ho2 hm2
  have hn : σ2.loc 30 = ((2*y.L+2+y.q : ℕ) : ℤ) := by
    rw [hv2]; congr 1; omega
  have ha : σ2.loc 29 = (y.cn : ℤ) := by rw [ho2 29 (by decide), hv1]
  have := h2q3cjsFill_iends (lim := lim) (P := P) (d := d) (σ := σ2) (r := r) (a := y.cn)
    (n := 2*y.L+2+y.q) hsw ha hn (by omega)
  refine IEnds.mono this (by simp only [Expr.cost]; omega) ?_
  rintro σ' r' ⟨h1, h2, h3, h4⟩
  have hl : ∀ x', x' < 25 → σ'.loc x' = σ.loc x' := fun x' hx =>
    (h1 x' (by omega)).trans ((ho2 x' (by omega)).trans (ho1 x' (by omega)))
  refine ⟨hl, fun z => ?_, ?_, ?_, ?_, h4⟩
  · rw [h2 z, hm2, hm1, hrowB]
  · intro i hi; refine ⟨?_, h3 i (by omega)⟩
    rw [h2]; rw [if_pos (by omega)]; rfl
  · intro i hi; refine ⟨?_, ?_⟩
    · rw [h2]; rw [if_pos (by simp only [H2cjsLay.cz, H2cjsLay.cn] at *; omega)]; rfl
    · have := h3 (y.L+1+i) (by omega)
      convert this using 2
      simp only [H2cjsLay.cz, H2cjsLay.cj, H2cjsLay.cn]; omega
  · intro i hi; refine ⟨?_, ?_⟩
    · rw [h2]; rw [if_pos (by simp only [H2cjsLay.cz, H2cjsLay.cn, H2cjsLay.cj] at *; omega)]; rfl
    · have := h3 (y.L+1+y.q+i) (by omega)
      convert this using 2
      simp only [H2cjsLay.cz, H2cjsLay.cj, H2cjsLay.cn]; omega

end
end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrJobsScatterStageA` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JB: the first segments (prologue, stream length, layout, zeroing)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp H2q3s5

noncomputable section

/-- What the first four segments leave. -/
def H2cjsQA (y : H2cjsLay) (r0 jp gt rowT ng jobTab : ℕ) (σ0 : State) (live : Set ℤ)
    (σ : State) (r : Set ℤ) : Prop :=
  H2cjsRegs y σ ∧ σ.loc 1 = (r0 : ℤ) ∧ σ.loc 5 = (jp : ℤ) ∧ σ.loc 6 = (gt : ℤ) ∧
  σ.loc 8 = (rowT : ℤ) ∧ σ.loc 9 = (ng : ℤ) ∧ σ.loc 10 = (jobTab : ℤ) ∧
  (∀ z, σ.mem z = if y.cn ≤ z ∧ z < y.rowB then 0 else σ0.mem z) ∧
  H2cjsArr σ.mem r y.cn (y.L+1) (fun _ => 0) ∧ H2cjsArr σ.mem r y.cz y.q (fun _ => 0) ∧
  H2cjsArr σ.mem r y.cj (y.L+1) (fun _ => 0) ∧ live ⊆ r

theorem h2q3cjs_partA {lim : Limits} {P : Program} {d : ℕ} (y : H2cjsLay)
    (σ : State) (live : Set ℤ) (r0 rr jp gt ro rowT ng rd ra cols ctx dsc jobTab : ℕ)
    (f : ℕ → ℕ) (hsw : (lim.space : ℤ) ≤ lim.word) (htop : y.top ≤ lim.space)
    (hσ1 : σ.loc 1 = (r0 : ℤ)) (hσ2 : σ.loc 2 = (y.fr : ℤ))
    (hS : ∀ a ∈ ({r0+1, r0+2, r0+3, r0+4, rr+1, rr+2, ro+1, ro+2, rd+1, rd+2, ra+1, ra+4, ctx+9,
      ctx+10, dsc+6} : Finset ℕ), a < lim.space)
    (hPF : H2cjsProFacts σ.mem live r0 rr y.L jp gt ro rowT ng rd ra cols ctx y.q dsc jobTab)
    (hc : y.c = if ng = 0 then 0 else cols)
    (hf : ∀ s < ng, σ.mem (rowT+4*s+3) = (f s : ℤ) ∧ ((rowT+4*s+3 : ℕ) : ℤ) ∈ live ∧
      rowT+4*s+3 < lim.space)
    (hsum : ((List.range ng).map f).sum = y.N) {s : Stmt} {T : ℕ} {Q : State → Set ℤ → Prop}
    (hT : 300+(60*ng+30)+300+(13*(2*y.L+2+y.q)+60) ≤ T)
    (hrest : ∀ σ' r', H2cjsQA y r0 jp gt rowT ng jobTab σ live σ' r' →
      IEnds lim P d s σ' r' (T-(300+(60*ng+30)+300+(13*(2*y.L+2+y.q)+60))) Q) :
    IEnds lim P d (h2q3cjsPrologue ;; h2q3cjsNLoop ;; h2q3cjsLayout ;; h2q3cjsFill ;; s) σ live T Q := by
  have hq : (y.q : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by
    simp only [H2cjsLay.top, H2cjsLay.rcd, H2cjsLay.zt, H2cjsLay.rb2, H2cjsLay.qb, H2cjsLay.ct,
      H2cjsLay.S, H2cjsLay.colB, H2cjsLay.rowB, H2cjsLay.cj, H2cjsLay.cz, H2cjsLay.cn] at htop
    omega : y.q ≤ lim.space)) hsw
  have hsw' : (lim.space : ℤ) ≤ lim.word := hsw
  refine IEnds.thenI 300 (h2q3cjsPro_proof lim P d σ live r0 rr y.L jp gt ro rowT ng rd ra cols ctx
    y.q dsc jobTab hsw hσ1 hq hS hPF) (by omega) ?_
  intro σ1 r1 ⟨p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, pl, pm, pr⟩
  subst pr
  have hsum' : ((List.range ng).map f).sum ≤ lim.space := by
    rw [hsum]; simp only [H2cjsLay.top, H2cjsLay.rcd, H2cjsLay.zt, H2cjsLay.rb2, H2cjsLay.qb,
      H2cjsLay.ct, H2cjsLay.S, H2cjsLay.colB, H2cjsLay.rowB, H2cjsLay.cj, H2cjsLay.cz,
      H2cjsLay.cn] at htop; omega
  refine IEnds.thenI (60*ng+30) (h2q3cjsNLoop_proof lim P d σ1 r1 rowT ng f hsw p8 p9
    (by intro s hs; rw [pm]; exact hf s hs) hsum') (by omega) ?_
  intro σ2 r2 ⟨q13, qo, qm, qr⟩
  subst qr
  have e2 : σ2.loc 2 = (y.fr : ℤ) := by rw [qo 2 (by norm_num) (by norm_num), pl 2 (by norm_num), hσ2]
  have e4 : σ2.loc 4 = (y.L : ℤ) := by rw [qo 4 (by norm_num) (by norm_num)]; exact p4
  have e11 : σ2.loc 11 = (y.c : ℤ) := by
    rw [qo 11 (by norm_num) (by norm_num), p11, hc]; split_ifs <;> simp
  have e12 : σ2.loc 12 = (y.q : ℤ) := by rw [qo 12 (by norm_num) (by norm_num)]; exact p12
  have e13 : σ2.loc 13 = (y.N : ℤ) := by rw [q13, hsum]
  refine IEnds.thenI 300 (h2q3cjsLayoutC_proof lim P d σ2 r2 y hsw htop e2 e4 e11 e12 e13)
    (by omega) ?_
  intro σ3 r3 ⟨hR3, hl3, hm3, hr3⟩
  subst hr3
  have g3 : ∀ x', x' < 14 → σ3.loc x' = σ2.loc x' := fun x' hx => hl3 x' (Or.inl hx)
  have l5 : σ3.loc 5 = (jp : ℤ) := by rw [g3 5 (by norm_num), qo 5 (by norm_num) (by norm_num)]; exact p5
  have l6 : σ3.loc 6 = (gt : ℤ) := by rw [g3 6 (by norm_num), qo 6 (by norm_num) (by norm_num)]; exact p6
  have l8 : σ3.loc 8 = (rowT : ℤ) := by rw [g3 8 (by norm_num), qo 8 (by norm_num) (by norm_num)]; exact p8
  have l9 : σ3.loc 9 = (ng : ℤ) := by rw [g3 9 (by norm_num), qo 9 (by norm_num) (by norm_num)]; exact p9
  have l10 : σ3.loc 10 = (jobTab : ℤ) := by rw [g3 10 (by norm_num), qo 10 (by norm_num) (by norm_num)]; exact p10
  have l1 : σ3.loc 1 = (r0 : ℤ) := by
    rw [g3 1 (by norm_num), qo 1 (by norm_num) (by norm_num), pl 1 (by norm_num), hσ1]
  refine IEnds.thenI (13*(2*y.L+2+y.q)+60) (h2q3cjsZero_proof lim P d σ3 r3 y hsw hR3 htop)
    (by omega) ?_
  intro σ4 r4 ⟨z1, z2, z3, z4, z5, z6⟩
  refine hrest σ4 r4 ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, z3, z4, z5, z6⟩ |>.mono (by omega) (fun _ _ h => h)
  · obtain ⟨a2, a4, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24⟩ := hR3
    exact ⟨(z1 2 (by norm_num)).trans a2, (z1 4 (by norm_num)).trans a4, (z1 11 (by norm_num)).trans a11,
      (z1 12 (by norm_num)).trans a12, (z1 13 (by norm_num)).trans a13, (z1 14 (by norm_num)).trans a14,
      (z1 15 (by norm_num)).trans a15, (z1 16 (by norm_num)).trans a16, (z1 17 (by norm_num)).trans a17,
      (z1 18 (by norm_num)).trans a18, (z1 19 (by norm_num)).trans a19, (z1 20 (by norm_num)).trans a20,
      (z1 21 (by norm_num)).trans a21, (z1 22 (by norm_num)).trans a22, (z1 23 (by norm_num)).trans a23,
      (z1 24 (by norm_num)).trans a24⟩
  · exact (z1 1 (by norm_num)).trans l1
  · exact (z1 5 (by norm_num)).trans l5
  · exact (z1 6 (by norm_num)).trans l6
  · exact (z1 8 (by norm_num)).trans l8
  · exact (z1 9 (by norm_num)).trans l9
  · exact (z1 10 (by norm_num)).trans l10
  · intro z; rw [z2 z, hm3, qm, pm]

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrJobsScatterStat` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JB: the static tables are stable under writes above `fr`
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

theorem h2q3cjsStat_frame {I : H2Q3CIn x hp} {M : H2MMenu} {mem mem' : ℕ → ℤ} {r r' : Set ℤ}
    {y : H2cjsLay} {rowT jobTab jp gt : ℕ} (h : H2cjsStat I M mem r y rowT jobTab jp gt)
    (hSame : ∀ z < y.fr, mem' z = mem z) (hr : r ⊆ r') :
    H2cjsStat I M mem' r' y rowT jobTab jp gt := by
  have hq := h.hq
  refine ⟨h.hL, h.hq, h.hc, h.hc0, h.hN, h.rowT_lt, fun i hi => hr (h.rowT_live i hi), ?_,
    h.job_lt, fun z hz => hr (h.job_live z hz), ?_, h.jp_lt, fun i hi => hr (h.jp_live i hi), ?_,
    h.gt_lt, fun i hi => hr (h.gt_live i hi), ?_, h.rowA, h.jobA, h.rwq⟩
  · intro s
    obtain ⟨wp, ip, a, b, c, d, e, f, i⟩ := h.rowT_val s
    have hs := s.2
    have h1 := h.rowT_lt
    refine ⟨wp, ip, ?_, ?_, ?_, ?_, e, fun i hi => hr (f i hi), fun t p hp' => ?_⟩
    · rw [hSame _ (by omega)]; exact a
    · rw [hSame _ (by omega)]; exact b
    · rw [hSame _ (by omega)]; exact c
    · rw [hSame _ (by omega)]; exact d
    · obtain ⟨i1, i2⟩ := i t p hp'
      have ht : t < (I.il s).length := by
        by_contra hh; rw [List.getElem?_eq_none (by omega)] at hp'; simp at hp'
      rw [hSame _ (by omega), hSame _ (by omega)]; exact ⟨i1, i2⟩
  · intro z
    rw [hSame _ (by have := h.job_lt; have := z.2; omega)]; exact h.job_val z
  · intro j q hq'
    have hj : j < (h2q3cjJobs I M).length := by
      by_contra hh; rw [List.getElem?_eq_none (by omega)] at hq'; simp at hq'
    rw [hSame _ (by have := h.jp_lt; omega)]; exact h.jp_val j q hq'
  · intro j q hq'
    have hj : j < (h2q3cjJobs I M).length := by
      by_contra hh; rw [List.getElem?_eq_none (by omega)] at hq'; simp at hq'
    obtain ⟨u, v⟩ := h.gt_val j q hq'
    rw [hSame _ (by have := h.gt_lt; omega), hSame _ (by have := h.gt_lt; omega)]; exact ⟨u, v⟩

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrJobsScatterPass1Math` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JB, pass 1: prefix sums of the outer loop
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2q3cjs_filt_sum {n : ℕ} (f : Fin n → ℕ) (s : ℕ) :
    (((List.finRange n).filter fun s' => decide (s'.val < s)).map f).sum =
      ∑ i ∈ Finset.range (min s n), (if h : i < n then f ⟨i, h⟩ else 0) := by
  have h1 : ∀ (l : List (Fin n)), ((l.filter fun s' => decide (s'.val < s)).map f).sum =
      (l.map fun a => if a.val < s then f a else 0).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih => by_cases h : a.val < s <;> simp [h, ih]
  rw [h1, ← Fin.sum_univ_def]
  have h2 : ∀ a : Fin n, (if a.val < s then f a else 0) =
      (fun i => if i < s then (if h : i < n then f ⟨i, h⟩ else 0) else 0) a.val := by
    intro a; simp [a.isLt]
  rw [Finset.sum_congr rfl (fun a _ => h2 a), Fin.sum_univ_eq_sum_range
    (fun i => if i < s then (if h : i < n then f ⟨i, h⟩ else 0) else 0) n,
    ← Finset.sum_filter]
  apply Finset.sum_congr
  · ext i; simp; omega
  · intro i hi
    simp at hi
    have : i < n := by omega
    have : i < s := by omega
    simp [*]

section

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (I : H2Q3CIn x hp) (M : H2MMenu)

/-- Entries of the outer loop, by round number. -/
def h2q3cjsG1 (j : ℕ) : ℕ := if h : j < I.ng then (I.il ⟨j, h⟩).length else 0
def h2q3cjsG2 (j : ℕ) : ℕ := if h : j < I.ng then h2q3cjNR I M ⟨j, h⟩*h2q3cjNC I M ⟨j, h⟩ else 0
def h2q3cjsG3 (j : ℕ) : ℕ :=
  if h : j < I.ng then
    (if 0 < h2q3cjNR I M ⟨j, h⟩*h2q3cjNC I M ⟨j, h⟩ then (I.rw ⟨j, h⟩).length+I.D.cols else 0)
  else 0

theorem h2q3cjs_pos_eq (s : Fin I.ng) :
    h2q3cjPos I s 0 = ∑ i ∈ Finset.range s.val, h2q3cjsG1 I i := by
  unfold h2q3cjPos
  have := h2q3cjs_filt_sum (fun s' : Fin I.ng => (I.il s').length) s.val
  simp only [Fin.lt_def] at *
  rw [Nat.add_zero, this, min_eq_left s.isLt.le]
  rfl

theorem h2q3cjs_jb_eq (s : Fin I.ng) :
    h2q3cjsJb I M s = ∑ i ∈ Finset.range s.val, h2q3cjsG2 I M i := by
  unfold h2q3cjsJb
  rw [List.length_flatMap]
  have e : ∀ s' : Fin I.ng, (List.length ∘ h2q3cjsJobsOf I M) s' = h2q3cjNR I M s'*h2q3cjNC I M s' := by
    intro s'; simp [Function.comp, h2q3cjsJobsOf_eq]
  have := h2q3cjs_filt_sum (fun s' : Fin I.ng => h2q3cjNR I M s'*h2q3cjNC I M s') s.val
  have h3 : (((List.finRange I.ng).filter fun s' => s' < s).map
      (fun a => (h2q3cjsJobsOf I M a).length)) =
      ((List.finRange I.ng).filter fun s' => decide (s'.val < s.val)).map
        (fun s' : Fin I.ng => h2q3cjNR I M s'*h2q3cjNC I M s') := by
    simp only [Fin.lt_def]
    exact List.map_congr_left (fun a _ => by simpa using e a)
  rw [h3, this, min_eq_left s.isLt.le]
  rfl

theorem h2q3cjs_sumG1 : ∑ i ∈ Finset.range I.ng, h2q3cjsG1 I i = (h2q3cjF I).length := by
  unfold h2q3cjF
  rw [List.length_flatMap]
  have := h2q3cjs_filt_sum (fun s' : Fin I.ng => (I.il s').length) I.ng
  simp only [List.map_map, Function.comp_def, List.length_map]
  have h0 : ((List.finRange I.ng).filter fun s' => decide (s'.val < I.ng)) = List.finRange I.ng := by
    simp
  rw [h0, min_self] at this
  rw [this]; rfl

theorem h2q3cjs_sumG3 : ∑ i ∈ Finset.range I.ng, h2q3cjsG3 I M i = h2q3cjsBlkCost I M := by
  unfold h2q3cjsBlkCost
  rw [← Fin.sum_univ_eq_sum_range (fun i => h2q3cjsG3 I M i) I.ng]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp [h2q3cjsG3, s.isLt]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrJobsScatterPass1` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JB: pass 1, the loop over the records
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

/-- The static tables survive writes at or above the frame pointer. -/
theorem h2q3cjs_stat_mono {I : H2Q3CIn x hp} {M : H2MMenu} {mem mem' : ℕ → ℤ} {r r' : Set ℤ}
    {y : H2cjsLay} {rowT jobTab jp gt : ℕ} (h : H2cjsStat I M mem r y rowT jobTab jp gt)
    (hm : ∀ a < y.fr, mem' a = mem a) (hr : r ⊆ r') :
    H2cjsStat I M mem' r' y rowT jobTab jp gt := by
  refine ⟨h.hL, h.hq, h.hc, h.hc0, h.hN, h.rowT_lt, fun i hi => hr (h.rowT_live i hi), ?_,
    h.job_lt, fun z hz => hr (h.job_live z hz), ?_, h.jp_lt, fun i hi => hr (h.jp_live i hi), ?_,
    h.gt_lt, fun i hi => hr (h.gt_live i hi), ?_, h.rowA, h.jobA, h.rwq⟩
  · intro s
    obtain ⟨wp, ip, a, b, c, d, e, f, g⟩ := h.rowT_val s
    have hs := s.isLt
    have := h.rowT_lt
    refine ⟨wp, ip, ?_, ?_, ?_, ?_, e, fun i hi => hr (f i hi), ?_⟩
    · rw [hm _ (by omega)]; exact a
    · rw [hm _ (by omega)]; exact b
    · rw [hm _ (by omega)]; exact c
    · rw [hm _ (by omega)]; exact d
    · intro t p hg
      have ht := (List.getElem?_eq_some_iff.mp hg).1
      obtain ⟨g1, g2⟩ := g t p hg
      rw [hm _ (by omega), hm _ (by omega)]; exact ⟨g1, g2⟩
  · intro z
    have := z.isLt
    rw [hm _ (by have := h.job_lt; omega)]; exact h.job_val z
  · intro j q hq
    have ht := (List.getElem?_eq_some_iff.mp hq).1
    rw [hm _ (by have := h.jp_lt; omega)]; exact h.jp_val j q hq
  · intro j q hq
    have ht := (List.getElem?_eq_some_iff.mp hq).1
    have := h.gt_lt
    rw [hm _ (by omega), hm _ (by omega)]; exact h.gt_val j q hq

theorem h2q3cjsPass1_proof (hRec : @H2cjsRec x _ hp) : @H2cjsPass1 x _ hp := by
  intro I M lim P d y rowT jobTab jp gt σ0 r0 hsw hRegs htop h5 h6 h8 h9 h10 hStat hz1 hz2
  set Sq := h2q3cjsSq I M with hSq
  set b : ℕ → ℕ := fun j => 400*(1+h2q3cjsG1 I j+h2q3cjsG3 I M j)+400 with hb
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  have h0w : (0 : ℤ) ≤ lim.word := le_trans (by positivity) hsw
  have hfr : y.fr ≤ y.top := by
    simp only [H2cjsLay.top, H2cjsLay.rcd, H2cjsLay.zt, H2cjsLay.rb2, H2cjsLay.qb, H2cjsLay.ct,
      H2cjsLay.S, H2cjsLay.colB, H2cjsLay.rowB, H2cjsLay.cj, H2cjsLay.cz]; omega
  obtain ⟨R2, R4, R11, R12, R13, R14, R15, R16, R17, R18, R19, R20, R21, R22, R23, R24⟩ := hRegs
  let σ1 : State := { σ0 with loc := Function.update (Function.update σ0.loc 36 0) 47 0 }
  have σ1loc : ∀ x', x' < 25 → σ1.loc x' = σ0.loc x' := by
    intro x' hx; simp [σ1, Function.update_apply]; omega
  refine IEnds.seq 2 (IEnds.set (e := k 0) (x := 36) (by simpa using h0w) trivial (by simp)
    (Q := fun σ' r' => σ' = { σ0 with loc := Function.update σ0.loc 36 0 } ∧ r' = r0)
    ⟨by simp [Expr.val], rfl⟩) ?_ (by omega)
  rintro σa ra ⟨rfl, h2a⟩
  rw [h2a]
  refine IEnds.seq 2 (IEnds.set (e := k 0) (x := 47) (by simpa using h0w) trivial (by simp)
    (Q := fun σ' r' => σ' = σ1 ∧ r' = r0) ⟨by simp [Expr.val, σ1], rfl⟩) ?_ (by omega)
  rintro σb rb ⟨rfl, h2b⟩
  rw [h2b]
  have hRegs1 : H2cjsRegs y σ1 :=
    ⟨by rw [σ1loc 2 (by norm_num)]; exact R2, by rw [σ1loc 4 (by norm_num)]; exact R4,
     by rw [σ1loc 11 (by norm_num)]; exact R11, by rw [σ1loc 12 (by norm_num)]; exact R12,
     by rw [σ1loc 13 (by norm_num)]; exact R13, by rw [σ1loc 14 (by norm_num)]; exact R14,
     by rw [σ1loc 15 (by norm_num)]; exact R15, by rw [σ1loc 16 (by norm_num)]; exact R16,
     by rw [σ1loc 17 (by norm_num)]; exact R17, by rw [σ1loc 18 (by norm_num)]; exact R18,
     by rw [σ1loc 19 (by norm_num)]; exact R19, by rw [σ1loc 20 (by norm_num)]; exact R20,
     by rw [σ1loc 21 (by norm_num)]; exact R21, by rw [σ1loc 22 (by norm_num)]; exact R22,
     by rw [σ1loc 23 (by norm_num)]; exact R23, by rw [σ1loc 24 (by norm_num)]; exact R24⟩
  have σ1mem : σ1.mem = σ0.mem := rfl
  have hSqlen : Sq.length = y.N := by
    rw [hSq, hStat.hN, ← h2q3cjsSq_map_fst I M]; simp
  have hloop := IEnds.forVar (lim := lim) (P := P) (d := d) (σ := σ1) (r := r0) (i := 25)
    (hi := v 9) (body := h2q3cjsPass1Body)
    (T := 810*(I.ng+y.N+h2q3cjsBlkCost I M)+400-2-2)
    (Q := fun σ' r' => (∀ x', x' < 25 → σ'.loc x' = σ0.loc x') ∧
      H2cjsP1 y Sq y.N σ'.mem r' ∧ H2cjsP1Frame y σ0.mem σ'.mem ∧ r0 ⊆ r')
    (fun j σ r => (∀ x', x' < 25 → σ.loc x' = σ0.loc x') ∧
      σ.loc 36 = ((∑ i ∈ Finset.range j, h2q3cjsG2 I M i : ℕ) : ℤ) ∧
      σ.loc 47 = ((∑ i ∈ Finset.range j, h2q3cjsG1 I i : ℕ) : ℤ) ∧
      H2cjsP1 y Sq (∑ i ∈ Finset.range j, h2q3cjsG1 I i) σ.mem r ∧
      H2cjsP1Frame y σ0.mem σ.mem ∧ r0 ⊆ r) I.ng b ?_ ?_ ?_ ?_ (hW I.ng ?_) ?_
  · exact hloop.mono le_rfl (fun _ _ h => h)
  · -- start
    refine ⟨fun x' hx => ?_, ?_, ?_, ?_, fun a _ _ => rfl, subset_rfl⟩
    · simp only [Function.update_apply]
      rw [if_neg (by omega)]; exact σ1loc x' hx
    · simp [σ1, Function.update_apply]
    · simp [σ1, Function.update_apply]
    · refine ⟨fun k' hk => absurd hk (by simp), ?_, ?_⟩
      · intro i hi; simpa [h2q3cjsCntJ] using hz1 i hi
      · intro i hi; simpa [h2q3cjsCntZ] using hz2 i hi
  · -- round
    intro j σ r hj hj25 ⟨hl, h36, h47, hP1, hFr, hsub⟩
    let s : Fin I.ng := ⟨j, hj⟩
    have hpos := h2q3cjs_pos_eq I s
    have hjb := h2q3cjs_jb_eq I M s
    have hRg : H2cjsRegs y σ := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        first
        | (rw [hl 2 (by norm_num)]; exact R2) | (rw [hl 4 (by norm_num)]; exact R4)
        | (rw [hl 11 (by norm_num)]; exact R11) | (rw [hl 12 (by norm_num)]; exact R12)
        | (rw [hl 13 (by norm_num)]; exact R13) | (rw [hl 14 (by norm_num)]; exact R14)
        | (rw [hl 15 (by norm_num)]; exact R15) | (rw [hl 16 (by norm_num)]; exact R16)
        | (rw [hl 17 (by norm_num)]; exact R17) | (rw [hl 18 (by norm_num)]; exact R18)
        | (rw [hl 19 (by norm_num)]; exact R19) | (rw [hl 20 (by norm_num)]; exact R20)
        | (rw [hl 21 (by norm_num)]; exact R21) | (rw [hl 22 (by norm_num)]; exact R22)
        | (rw [hl 23 (by norm_num)]; exact R23) | (rw [hl 24 (by norm_num)]; exact R24)
    have hfrm : ∀ a < y.fr, σ.mem a = σ0.mem a := fun a ha =>
      hFr a (Or.inl (by simp only [H2cjsLay.cn]; omega))
        (Or.inl (by simp only [H2cjsLay.rowB, H2cjsLay.cj, H2cjsLay.cz]; omega))
    have hSt := h2q3cjs_stat_mono hStat hfrm hsub
    have hrec := hRec I M lim P d y rowT jobTab jp gt σ r s hsw hRg htop
      (by rw [hl 5 (by norm_num)]; exact h5) (by rw [hl 6 (by norm_num)]; exact h6)
      (by rw [hl 8 (by norm_num)]; exact h8) (by rw [hl 10 (by norm_num)]; exact h10) hSt
      (by rw [hj25]) (by rw [h36, hjb]) (by rw [h47, hpos])
      (by rw [hpos]; exact hP1)
    refine hrec.mono (le_of_eq (by simp [hb, h2q3cjsG1, h2q3cjsG3, hj, s])) ?_
    rintro σ' r' ⟨q1, q2, q3, q4, q5, q6⟩
    have e2 : h2q3cjsG2 I M j = h2q3cjNR I M s*h2q3cjNC I M s := by simp [h2q3cjsG2, hj, s]
    have e1 : h2q3cjsG1 I j = (I.il s).length := by simp [h2q3cjsG1, hj, s]
    have eJ : ∑ i ∈ Finset.range (j+1), h2q3cjsG2 I M i =
        h2q3cjsJb I M s+(if 0 < h2q3cjNR I M s*h2q3cjNC I M s then
          h2q3cjNR I M s*h2q3cjNC I M s else 0) := by
      rw [Finset.sum_range_succ, ← hjb, e2]
      split_ifs with h <;> omega
    have eP : ∑ i ∈ Finset.range (j+1), h2q3cjsG1 I i = h2q3cjPos I s 0+(I.il s).length := by
      rw [Finset.sum_range_succ, ← hpos, e1]
    refine ⟨by simpa using q1 25 le_rfl |>.trans hj25, fun x' hx => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Function.update_apply]
      rw [if_neg (by omega), q1 x' (by omega)]; exact hl x' hx
    · simp only [Function.update_apply]; rw [if_neg (by norm_num), q2, eJ]
    · simp only [Function.update_apply]; rw [if_neg (by norm_num), q3, eP]
    · rw [eP]; exact q4
    · intro a h1 h2; rw [q5 a h1 h2]; exact hFr a h1 h2
    · exact hsub.trans q6
  · -- done
    intro σ r h25 ⟨hl, h36, h47, hP1, hFr, hsub⟩
    refine ⟨hl, ?_, hFr, hsub⟩
    rw [h2q3cjs_sumG1, ← hStat.hN] at hP1; exact hP1
  · -- bound
    intro j σ r hj hj25 ⟨hl, h36, h47, hP1, hFr, hsub⟩
    refine ⟨trivial, ?_, reads_reg (by decide)⟩
    simp [Expr.val, hl 9 (by norm_num), h9]
  · have := hStat.rowT_lt; omega
  · have e : ∀ j, (v 9).cost+b j+7 = 808+400*h2q3cjsG1 I j+400*h2q3cjsG3 I M j := by
      intro j; simp only [hb, Expr.cost]; ring
    have hs : ∑ j ∈ Finset.range I.ng, ((v 9).cost+b j+7) = 808*I.ng+400*(h2q3cjF I).length+
        400*h2q3cjsBlkCost I M := by
      rw [Finset.sum_congr rfl (fun j _ => e j)]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
        smul_eq_mul, h2q3cjs_sumG1, h2q3cjs_sumG3]
      ring
    rw [hs]
    have hN := hStat.hN
    simp only [Expr.cost]
    omega

end

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2q3cjsPass1_proof

end

/-! ### merged from `FrontierH2_Q3_CsrJobsScatterBridgeMath` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JB: list facts of the bridge (counts, slots, cells, sorted stream) and the
range claim.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem h2q3cjs_filter_succ {α : Type} (l : List α) (proj : α → ℕ) (z : ℕ) :
    (l.filter fun e => decide (proj e < z+1)).length =
      (l.filter fun e => decide (proj e < z)).length +
        (l.filter fun e => decide (proj e = z)).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.filter_cons]
    by_cases h1 : proj a < z
    · have h2 : ¬ proj a = z := by omega
      simp [h1, h2, show proj a < z+1 by omega] at ih ⊢; omega
    · by_cases h2 : proj a = z
      · simp [h1, h2] at ih ⊢; omega
      · simp [h1, h2, show ¬ proj a < z+1 by omega] at ih ⊢; omega

/-- Prefix sums of per-value counts are counts below. -/
theorem h2q3cjs_sumcnt {α : Type} (l : List α) (proj : α → ℕ) (z : ℕ) :
    ((List.range z).map fun z' => (l.filter fun e => decide (proj e = z')).length).sum =
      (l.filter fun e => decide (proj e < z)).length := by
  induction z with
  | zero => simp
  | succ z ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, h2q3cjs_filter_succ]
    simp

theorem h2q3cjs_range_filter {α : Type} (d : α) (Q : α → Bool) (l : List α) :
    ((List.range l.length).filter fun k => Q (l.getD k d)).length = (l.filter Q).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map]
    by_cases h : Q a = true
    · simpa [h, Function.comp_def, List.getD_eq_getElem?_getD] using ih
    · simpa [h, Function.comp_def, List.getD_eq_getElem?_getD] using ih

theorem h2q3cjs_take_count {α : Type} (d : α) (Q : α → Bool) (l : List α) (k : ℕ)
    (hk : k ≤ l.length) :
    ((l.take k).filter Q).length = ((List.range k).filter fun k' => Q (l.getD k' d)).length := by
  have h := h2q3cjs_range_filter d Q (l.take k)
  have hl : (l.take k).length = k := by simp [hk]
  rw [hl] at h
  rw [← h]
  congr 1
  refine List.filter_congr fun k' hk' => ?_
  have : k' < k := List.mem_range.mp hk'
  simp [List.getD_eq_getElem?_getD, List.getElem?_take, this]

section Bridge

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (I : H2Q3CIn x hp) (M : H2MMenu)

theorem h2q3cjs_sq_len : (h2q3cjsSq I M).length = (h2q3cjF I).length := by
  rw [← h2q3cjsSq_map_fst I M, List.length_map]

theorem h2q3cjs_F_getD (k : ℕ) :
    (h2q3cjF I).getD k 0 = ((h2q3cjsSq I M).getD k (0,0,0,0)).1 := by
  rw [← h2q3cjsSq_map_fst I M]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (h2q3cjsSq I M)[k]? <;> simp

theorem h2q3cjs_pre_cntZ (z : ℕ) :
    h2q3cjsPre (h2q3cjsCntZ (h2q3cjsSq I M)) z = (h2q3cjF I).countP (fun a => decide (a < z)) := by
  unfold h2q3cjsPre h2q3cjsCntZ
  rw [h2q3cjs_sumcnt (h2q3cjsSq I M) (fun e => e.1) z, ← h2q3cjsSq_map_fst I M,
    List.countP_map, List.countP_eq_length_filter]
  rfl

theorem h2q3cjs_cntZ_eq (z : ℕ) :
    h2q3cjsCntZ (h2q3cjsSq I M) z = (h2q3cjF I).countP (fun a => decide (a = z)) := by
  unfold h2q3cjsCntZ
  rw [← h2q3cjsSq_map_fst I M, List.countP_map, List.countP_eq_length_filter]
  rfl

theorem h2q3cjs_cellK_eq (k : ℕ) : h2q3cjsCellK (h2q3cjsSq I M) k = h2q3cjCell I k := by
  unfold h2q3cjsCellK h2q3cjCell
  rw [h2q3cjs_pre_cntZ, ← h2q3cjs_F_getD, List.countP_eq_length_filter]
  simp only
  congr 1
  rw [← h2q3cjsSq_map_fst I M, ← List.map_take, List.filter_map, List.length_map]
  have := h2q3cjs_F_getD I M k
  rw [← h2q3cjsSq_map_fst I M] at this
  rw [this]
  simp [Function.comp_def]

end Bridge

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrJobsScatterBridgeSlot` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JB: range claim and the slot of the `i`-th entry of a job
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem h2q3cjsRange_proof : H2cjsRange := by
  intro x _ hp I M hrow hjob
  refine ⟨h2q3cjs_sq_len I M, ?_⟩
  intro e he
  unfold h2q3cjsSq at he
  obtain ⟨s, _, he⟩ := List.mem_flatMap.mp he
  obtain ⟨p, hpm, rfl⟩ := List.mem_map.mp he
  refine ⟨p.1.isLt, ?_⟩
  show h2q3cjsJobOf I M s p ≤ _
  by_cases hs : 0 < h2q3cjNR I M s*h2q3cjNC I M s
  · have h := (h2q3cjsEnt_valid I M hs (hrow s p hpm) (hjob p.1)).2.2
    have := (List.getElem?_eq_some_iff.mp h).1; omega
  · have : h2q3cjsJobOf I M s p = (h2q3cjJobs I M).length := by
      unfold h2q3cjsJobOf; rw [if_neg hs]
    omega

section Slot

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (I : H2Q3CIn x hp) (M : H2MMenu)

theorem h2q3cjs_slot_eq (hrow : ∀ s p, p ∈ I.il s → p.2 < (I.rw s).length)
    (hjob : ∀ z, I.D.job z < I.D.cols) {j : ℕ} {q : Fin I.ng × ℕ × ℕ}
    (hq : (h2q3cjJobs I M)[j]? = some q) (i : ℕ) (hi : i < (h2q3cjIdx I M q).length) :
    h2q3cjsSlot (h2q3cjsSq I M) (h2q3cjPos I q.1 (h2q3cjIdx I M q)[i]) =
      h2q3cjsPre (h2q3cjsCntJ (h2q3cjsSq I M)) j + i := by
  have hocc := h2q3cjs_occ I M hrow hjob hq
  set Sq := h2q3cjsSq I M with hSq
  set N := Sq.length with hN
  set P := (List.range N).filter (fun k => decide (h2q3cjsJobAt I M k = j)) with hP
  set k := h2q3cjPos I q.1 (h2q3cjIdx I M q)[i] with hk
  have hPi : P[i]? = some k := by
    rw [hocc, List.getElem?_map, List.getElem?_eq_getElem hi]; rfl
  have hkP : k ∈ P := List.mem_of_getElem? hPi
  have hkN : k < N := List.mem_range.mp (List.mem_filter.mp hkP).1
  have hkj : h2q3cjsJobAt I M k = j := by simpa using (List.mem_filter.mp hkP).2
  have hJ : (Sq.getD k (0,0,0,0)).2.1 = j := hkj
  have hcount : ((Sq.take k).filter fun e => decide (e.2.1 = (Sq.getD k (0,0,0,0)).2.1)).length = i := by
    rw [hJ]
    rw [h2q3cjs_take_count (0,0,0,0) (fun e => decide (e.2.1 = j)) Sq k hkN.le]
    set A := (List.range k).filter (fun k' => decide ((Sq.getD k' (0,0,0,0)).2.1 = j)) with hA
    have e1 : List.range N = List.range k ++ (List.range (N-k)).map (k+·) := by
      rw [← List.range_add]; congr 1; omega
    have hPA : P = A ++ ((List.range (N-k)).map (k+·)).filter
        (fun k' => decide (h2q3cjsJobAt I M k' = j)) := by
      rw [hP, e1, List.filter_append]; rfl
    obtain ⟨n', hn'⟩ : ∃ n', N-k = n'+1 := ⟨N-k-1, by omega⟩
    have hPm : P[A.length]? = some k := by
      rw [hPA, List.getElem?_append_right le_rfl, Nat.sub_self, hn', List.range_succ_eq_map,
        List.map_cons, List.filter_cons]
      simp [hkj]
    have hnd : P.Nodup := List.nodup_range.filter _
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have hl : A.length < P.length := by
        by_contra hh
        rw [List.getElem?_eq_none (by omega)] at hPm; simp at hPm
      exact (List.nodup_iff_getElem?_ne_getElem?.mp hnd A.length i h
        (by exact (List.getElem?_eq_some_iff.mp hPi).1)) (by rw [hPm, hPi])
    · have hl : i < P.length := (List.getElem?_eq_some_iff.mp hPi).1
      exact (List.nodup_iff_getElem?_ne_getElem?.mp hnd i A.length h
        (by by_contra hh; rw [List.getElem?_eq_none (by omega)] at hPm; simp at hPm))
        (by rw [hPm, hPi])
  unfold h2q3cjsSlot
  rw [hcount, hJ]

end Slot

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrJobsScatterRecMath` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JB: pure facts of one record (flag, `NR`, entries)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (I : H2Q3CIn x hp) (M : H2MMenu)

/-- The job at index `Jb s` belongs to `s` iff `s` has jobs. -/
theorem h2q3cjs_has_flag (s : Fin I.ng) :
    (∃ q, (h2q3cjJobs I M)[h2q3cjsJb I M s]? = some q ∧ q.1 = s) ↔
      0 < h2q3cjNR I M s*h2q3cjNC I M s := by
  constructor
  · rintro ⟨q, hq, hqs⟩
    obtain ⟨B, hB, hBs⟩ := h2q3cjsJobs_split I M s
    set A := ((List.finRange I.ng).filter fun s' => s' < s).flatMap (h2q3cjsJobsOf I M) with hA
    have hAl : A.length = h2q3cjsJb I M s := rfl
    by_contra hz
    have hJ : h2q3cjsJobsOf I M s = [] := by
      have : (h2q3cjsJobsOf I M s).length = 0 := by
        rw [h2q3cjsJobsOf_eq, List.length_map, List.length_range]; exact Nat.eq_zero_of_not_pos hz
      exact List.length_eq_zero_iff.mp this
    rw [hB, hJ, List.append_nil, List.getElem?_append_right (by omega)] at hq
    have := hBs q (List.mem_of_getElem? hq)
    rw [hqs] at this
    exact lt_irrefl _ this
  · intro h
    have hNR : 0 < h2q3cjNR I M s := Nat.pos_of_mul_pos_right h
    have hNC : 0 < h2q3cjNC I M s := Nat.pos_of_mul_pos_left h
    have := h2q3cjsJobs_get I M s hNR hNC
    exact ⟨_, by simpa using this, rfl⟩

theorem h2q3cjs_Jb_add_le (s : Fin I.ng) :
    h2q3cjsJb I M s+h2q3cjNR I M s*h2q3cjNC I M s ≤ (h2q3cjJobs I M).length := by
  obtain ⟨B, hB, -⟩ := h2q3cjsJobs_split I M s
  have := congrArg List.length hB
  rw [List.length_append, List.length_append, h2q3cjsJobsOf_eq, List.length_map,
    List.length_range] at this
  show _ ≤ _
  have h2 : (((List.finRange I.ng).filter fun s' => s' < s).flatMap (h2q3cjsJobsOf I M)).length =
    h2q3cjsJb I M s := rfl
  omega

/-- Nonempty record: `R`, `C`, `|rw s|`, `cols` are positive. -/
theorem h2q3cjs_has_pos (s : Fin I.ng) (h : 0 < h2q3cjNR I M s*h2q3cjNC I M s) :
    0 < h2q3cjR I M s ∧ 0 < h2q3cjC I M s ∧ 0 < (I.rw s).length ∧ 0 < I.D.cols := by
  have hNR : 0 < h2q3cjNR I M s := Nat.pos_of_mul_pos_right h
  have hNC : 0 < h2q3cjNC I M s := Nat.pos_of_mul_pos_left h
  have hR := h2q3cjs_pos_of_ceil hNR
  have hC := h2q3cjs_pos_of_ceil hNC
  refine ⟨hR, hC, ?_, ?_⟩
  · by_contra h0
    have : (I.rw s).length = 0 := by omega
    unfold h2q3cjNR at hNR
    rw [this] at hNR
    simp only [Nat.zero_add] at hNR
    have : (h2q3cjR I M s - 1)/h2q3cjR I M s = 0 := Nat.div_eq_of_lt (by omega)
    omega
  · by_contra h0
    have : I.D.cols = 0 := by omega
    unfold h2q3cjNC at hNC
    rw [this] at hNC
    simp only [Nat.zero_add] at hNC
    have : (h2q3cjC I M s - 1)/h2q3cjC I M s = 0 := Nat.div_eq_of_lt (by omega)
    omega

theorem h2q3cjs_pos_add_le (s : Fin I.ng) :
    h2q3cjPos I s 0+(I.il s).length ≤ (h2q3cjsSq I M).length := by
  obtain ⟨B, -, hB⟩ := h2q3cjsSq_split I M s
  have h0 := h2q3cjsPos_eq I M s
  rw [hB]
  simp only [List.length_append, List.length_map]
  omega

theorem h2q3cjs_Sq_len : (h2q3cjsSq I M).length = (h2q3cjF I).length := by
  rw [← h2q3cjsSq_map_fst I M, List.length_map]

theorem h2q3cjs_pos_succ (s : Fin I.ng) (t : ℕ) : h2q3cjPos I s t = h2q3cjPos I s 0+t := by
  simp [h2q3cjPos]

theorem h2q3cjs_NR_eq {n R : ℕ} (hn : 1 ≤ n) (hR : 1 ≤ R) : (n+R-1)/R = (n-1)/R+1 := by
  rw [show n+R-1 = (n-1)+R by omega, Nat.add_div_right _ hR]

theorem h2q3cjs_ent_has (s : Fin I.ng) (p : Fin (h2QReqs x hp) × ℕ)
    (hs : 0 < h2q3cjNR I M s*h2q3cjNC I M s) :
    h2q3cjsEnt I M s p = h2q3cjsEntOf true (h2q3cjJobs I M).length (h2q3cjsJb I M s)
      (h2q3cjNC I M s) (h2q3cjR I M s) (h2q3cjC I M s) p.1.val p.2 (I.D.job p.1)
      (p.2/h2q3cjR I M s) (I.D.job p.1/h2q3cjC I M s) := by
  unfold h2q3cjsEnt h2q3cjsEntOf h2q3cjsJobOf
  simp only [hs, if_true]
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_))
  · dsimp only; omega
  · dsimp only; rw [Nat.mod_eq_sub_mul_div, Nat.mul_comm]
  · dsimp only; rw [Nat.mod_eq_sub_mul_div, Nat.mul_comm]

theorem h2q3cjs_ent_no (s : Fin I.ng) (p : Fin (h2QReqs x hp) × ℕ)
    (hs : ¬ 0 < h2q3cjNR I M s*h2q3cjNC I M s) (z row job rb cb jb NC R C : ℕ) :
    h2q3cjsEnt I M s p = h2q3cjsEntOf false (h2q3cjJobs I M).length jb NC R C p.1.val p.2
      (I.D.job p.1) rb cb := by
  unfold h2q3cjsEnt h2q3cjsEntOf h2q3cjsJobOf
  simp [hs]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrRowsOrderMath` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `rows`, stage A: the pure order lemma

A list sorted by the radix code has equal digit vectors adjacent.
-/

namespace APSPResearch
namespace Frontier

theorem h2q3cr_contig {n np nb : ℕ} {dig : ℕ → ℕ → ℕ} (hdig : ∀ i < n, ∀ t < np, dig i t < nb)
    {π : List ℕ} (hπ : π.Perm (List.range n))
    (hs : (π.map (l2bkCode (fun i t => if t < np then dig i t else 0) nb np)).Pairwise (· ≤ ·))
    (i j k a c d : ℕ) (hij : i ≤ j) (hjk : j ≤ k) (ha : π[i]? = some a) (hc : π[j]? = some c)
    (hd : π[k]? = some d) (had : ∀ t < np, dig a t = dig d t) : ∀ t < np, dig c t = dig a t := by
  have hlt : ∀ x ∈ π, x < n := fun x hx => List.mem_range.mp (hπ.mem_iff.mp hx)
  have hlen : π.length = n := by rw [hπ.length_eq, List.length_range]
  have hi : i < π.length := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at ha; simp at ha
  have hj : j < π.length := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at hc; simp at hc
  have hk : k < π.length := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at hd; simp at hd
  have ea : π.getD i 0 = a := by rw [List.getD_eq_getElem _ _ hi]; simpa [hi] using ha
  have ec : π.getD j 0 = c := by rw [List.getD_eq_getElem _ _ hj]; simpa [hj] using hc
  have ed : π.getD k 0 = d := by rw [List.getD_eq_getElem _ _ hk]; simpa [hk] using hd
  have m1 := l2bk_pairwise_mono hs hij hj
  have m2 := l2bk_pairwise_mono hs hjk hk
  rw [ea, ec] at m1
  rw [ec, ed] at m2
  have haL : a < n := hlt a (List.mem_of_getElem? ha)
  have hcL : c < n := hlt c (List.mem_of_getElem? hc)
  have hdL : d < n := hlt d (List.mem_of_getElem? hd)
  have hfad : l2bkCode (fun i t => if t < np then dig i t else 0) nb np a =
      l2bkCode (fun i t => if t < np then dig i t else 0) nb np d := by
    unfold l2bkCode
    refine Finset.sum_congr rfl fun t ht => ?_
    have := Finset.mem_range.mp ht
    simp only [if_pos this, had t this]
  have hfc : l2bkCode (fun i t => if t < np then dig i t else 0) nb np c =
      l2bkCode (fun i t => if t < np then dig i t else 0) nb np a := by omega
  exact l2bkCode_inj (fun t ht => hdig c hcL t ht) (fun t ht => hdig a haL t ht) hfc

end Frontier
end APSPResearch

end

-- ported by pkg/scripts/port.py

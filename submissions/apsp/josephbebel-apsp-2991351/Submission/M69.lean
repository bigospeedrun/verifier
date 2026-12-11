import Submission.M32
import Submission.M39
import Submission.M4
import Submission.M43
import Submission.M44
import Submission.M45
import Submission.M68

set_option autoImplicit true
set_option maxHeartbeats 800000

/-! ### merged from `SelectorLowPrivateLayerRAM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Transform the next private coordinate for every untransformed prefix.
Each input block has four streams of transformed suffixes, and each
output block has three streams in the same suffix order. -/
def selectorLowPrivateLayerBody (pStage : ℕ) : Stmt :=
  .for 4 (v 3)
    (.call pStage [v 0 +' v 4 *' (k 4 *' v 2),v 1 +' v 4 *' (k 3 *' v 2),v 2] 5) ;;
  .set 0 (k 0)

def selectorLowPrivateLayerTime (blocks width : ℕ) : ℕ :=
  blocks*(selectorLowPrivateStageTime width+55)+25

theorem selectorLowPrivateLayer_meets {lim : Limits} {P : Program}
    {d entry pStage src dst width blocks B : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some (selectorLowPrivateLayerBody pStage))
    (hStage : P[pStage]? = some selectorLowPrivateStageBody)
    (hDepth : d < lim.depth)
    (hSrc : src+blocks*(4*width) ≤ lim.space) (hDst : dst+blocks*(3*width) ≤ lim.space)
    (hSep : Apart src (blocks*(4*width)) dst (blocks*(3*width)))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 4 ≤ lim.word)
    (hWidth : 0 < width) (hBlocks : 0 < blocks)
    (hWord : ((3*B : ℕ) : ℤ) ≤ lim.word)
    (hValue : ∀ z < blocks*(4*width), |μ (src+z)| ≤ (B : ℤ)) :
    Meets lim P entry d [src,dst,width,blocks] μ (selectorLowPrivateLayerTime blocks width)
      (fun ret out => ret = 0 ∧
        (∀ i < blocks, ∀ label : Option Bool, ∀ j < width,
          out (dst+i*(3*width)+selectorLowPrivateRow label*width+j) =
            ∑ a : Fin 4, selectorLowPrivateBasis label a * μ (src+i*(4*width)+a.val*width+j)) ∧
        SameOutside μ out dst (blocks*(3*width))) := by
  let inv (done : ℕ) (mem : ℕ → ℤ) := (∀ i < done, ∀ label : Option Bool, ∀ j < width,
          mem (dst+i*(3*width)+selectorLowPrivateRow label*width+j) =
            ∑ a : Fin 4, selectorLowPrivateBasis label a * μ (src+i*(4*width)+a.val*width+j)) ∧
    SameOutside μ mem dst (blocks*(3*width))
  have hCW : blocks ≤ blocks*(4*width) := Nat.le_mul_of_pos_right _ (by positivity)
  have hBlocksWord : (blocks : ℤ) ≤ lim.word := by omega
  have hScale (v : ℕ) (hv : v ≤ 4*width) : (v : ℤ) ≤ lim.word := by
    have h := (Nat.le_mul_of_pos_left (4*width) hBlocks)
    omega
  have hFourW := hScale (4*width) le_rfl
  have hThreeW := hScale (3*width) (by omega)
  have hW := hScale width (by omega)
  apply Meets.of_body he
  unfold selectorLowPrivateLayerBody selectorLowPrivateLayerTime
  refine Ends.next (blocks*(selectorLowPrivateStageTime width+55)+10)
    (Ends.forScratch [5] inv blocks (selectorLowPrivateStageTime width+45) ?_ ?_ ?_ ?_
      (by simp) (by simp) hBlocksWord ?_) ?_
  · exact ⟨fun _ h => (Nat.not_lt_zero _ h).elim,SameOutside.refl⟩
  · intro i loc mem hi hInv
    let src' := src+i*(4*width)
    let dst' := dst+i*(3*width)
    have hSrcStep : src'+4*width ≤ src+blocks*(4*width) := by
      have hh := Nat.mul_le_mul_right (4*width) (Nat.succ_le_of_lt hi)
      rw [Nat.succ_mul] at hh
      dsimp [src']; omega
    have hDstStep : dst'+3*width ≤ dst+blocks*(3*width) := by
      have hh := Nat.mul_le_mul_right (3*width) (Nat.succ_le_of_lt hi)
      rw [Nat.succ_mul] at hh
      dsimp [dst']; omega
    have hSep' : Apart src' (4*width) dst' (3*width) := by
      unfold Apart at *
      dsimp [src',dst'] at *
      omega
    have hInput (a j : ℕ) (ha : a < 4) (hj : j < width) :
        mem (src'+a*width+j) = μ (src'+a*width+j) := by
      apply hInv.2
      have hh := Nat.mul_le_mul_right width (Nat.succ_le_of_lt ha)
      rw [Nat.succ_mul] at hh
      unfold Outside
      unfold Apart at hSep
      dsimp [src'] at *
      omega
    have hV (a : ℕ) (ha : a < 4) (j : ℕ) (hj : j < width) :
        |mem (src'+a*width+j)| ≤ (B : ℤ) := by
      rw [hInput a j ha hj]
      have hh := Nat.mul_le_mul_right width (Nat.succ_le_of_lt ha)
      rw [Nat.succ_mul] at hh
      simpa only [src',Nat.add_assoc] using hValue (i*(4*width)+a*width+j) (by
        dsimp [src'] at hSrcStep
        omega)
    have hRun := selectorLowPrivateStage_basis_meets (d := d+1) hStage (hSrcStep.trans hSrc)
      (hDstStep.trans hDst) hSep' hSpace (by omega) hWord hV
    have hS0 : (src' : ℤ) ≤ lim.word := by have := hSrcStep.trans hSrc; omega
    have hD0 : (dst' : ℤ) ≤ lim.word := by have := hDstStep.trans hDst; omega
    have hS1 : (src : ℤ)+i*(4*(width : ℤ)) ≤ lim.word := by exact_mod_cast hS0
    have hD1 : (dst : ℤ)+i*(3*(width : ℤ)) ≤ lim.word := by exact_mod_cast hD0
    have hSP : 0 ≤ (i : ℤ)*(4*(width : ℤ)) := by positivity
    have hDP : 0 ≤ (i : ℤ)*(3*(width : ℤ)) := by positivity
    refine Ends.callTo hRun ?_ (by light_side [src',dst',Nat.cast_add,Nat.cast_mul]) hDepth (by light_time)
    intro ret out hOut
    dsimp only
    refine ⟨?_,?_⟩
    · intro q hq label j hj
      by_cases hqi : q = i
      · subst q
        exact (hOut.2.1 label j hj).trans (Finset.sum_congr rfl fun a _ => by
          rw [hInput a.val j a.isLt hj])
      · have hlt : q < i := by omega
        have hLabel : selectorLowPrivateRow label < 3 := by cases label with
          | none => decide
          | some b => cases b <;> decide
        have hRow := Nat.mul_le_mul_right width (Nat.succ_le_of_lt hLabel)
        have hNext := Nat.mul_le_mul_right (3*width) (Nat.succ_le_of_lt hlt)
        rw [Nat.succ_mul] at hRow hNext
        rw [hOut.2.2 _ (by unfold Outside; dsimp [dst']; omega)]
        exact hInv.1 q hlt label j hj
    · intro z hz
      have hz' := hz
      unfold Outside at hz'
      have hh : Outside dst' (3*width) z := by
        unfold Outside
        dsimp [dst'] at *
        omega
      exact (hOut.2.2 z hh).trans (hInv.2 z hz)
  · intro loc mem h
    exact Ends.setTo 0 ⟨rfl,h⟩ (by light_side) (by light_time)
  · intro
    light_side
  · simp only [Expr.cost]
    have hb := Nat.mul_le_mul_left blocks (show
      1+(selectorLowPrivateStageTime width+45)+7 ≤ selectorLowPrivateStageTime width+55 by omega)
    omega
  · light_time

/-- Complete layer schedule from the rightmost private coordinate to the
leftmost. The 25-step outer charge covers a fixed driver per layer. -/
def selectorLowPrivateLayersFuel (M : ℕ) : ℕ :=
  ∑ j ∈ Finset.range M,
    (selectorLowPrivateLayerTime (4^(M-(j+1))) (3^j)+25)

theorem selectorLowPrivateLayersFuel_le (M : ℕ) :
    selectorLowPrivateLayersFuel M ≤ 240*4^M := by
  have hPotential : selectorLowPrivateLayersFuel M + 240*3^M ≤ 240*4^M := by
    induction M with
    | zero => simp [selectorLowPrivateLayersFuel]
    | succ M ih =>
      have hStep : selectorLowPrivateLayersFuel (M+1) ≤
          4*selectorLowPrivateLayersFuel M+240*3^M := by
        unfold selectorLowPrivateLayersFuel
        rw [Finset.sum_range_succ,Finset.mul_sum]
        apply Nat.add_le_add
        · apply Finset.sum_le_sum
          intro j hj
          have hj' := Finset.mem_range.mp hj
          rw [show M+1-(j+1) = M-(j+1)+1 by omega,pow_succ]
          unfold selectorLowPrivateLayerTime
          rw [Nat.mul_comm (4^(M-(j+1))) 4,Nat.mul_assoc]
          rw [Nat.mul_add]
          omega
        · simp only [Nat.sub_self,pow_zero,selectorLowPrivateLayerTime,one_mul,
            selectorLowPrivateStageTime]
          have h : 0 < (3 : ℕ)^M := by positivity
          omega
      calc
        _ ≤ 4*selectorLowPrivateLayersFuel M+240*3^M+240*3^(M+1) :=
          Nat.add_le_add_right hStep _
        _ = 4*(selectorLowPrivateLayersFuel M+240*3^M) := by rw [pow_succ]; ring
        _ ≤ _ := by rw [pow_succ,Nat.mul_comm (4^M) 4,← Nat.mul_assoc,Nat.mul_comm 240 4,Nat.mul_assoc]
                    exact Nat.mul_le_mul_left 4 ih
  omega

end APSPResearch

end

/-! ### merged from `SelectorLowPrivateDriver` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- The two private arrays exchange roles after each layer. -/
def selectorLowPrivateBuffers (src dst : ℕ) : ℕ → ℕ × ℕ
  | 0 => (src,dst)
  | j+1 => (selectorLowPrivateBuffers src dst j).swap

theorem selectorLowPrivateBuffers_cases (src dst j : ℕ) :
    selectorLowPrivateBuffers src dst j = (src,dst) ∨
      selectorLowPrivateBuffers src dst j = (dst,src) := by
  induction j with
  | zero => exact Or.inl rfl
  | succ j ih =>
    rcases ih with h | h
    · exact Or.inr (by simp [selectorLowPrivateBuffers,h])
    · exact Or.inl (by simp [selectorLowPrivateBuffers,h])

/-- Starting with a width-one suffix, process the rightmost remaining
coordinate and swap the two buffers. The return value is the output base. -/
def selectorLowPrivateDriverBody (pLayer : ℕ) : Stmt :=
  .set 4 (k 1) ;;
  .while (k 0 <' v 3)
    (.set 3 (v 3 -' k 1) ;;
     .call pLayer [v 0,v 1,v 4,M (v 2 +' v 3)] 6 ;;
     .set 5 (v 0) ;;
     .set 0 (v 1) ;;
     .set 1 (v 5) ;;
     .set 4 (k 3 *' v 4))

def selectorLowPrivateDriverTime (dim : ℕ) : ℕ :=
  (∑ j ∈ Finset.range dim, (selectorLowPrivateLayerTime (4^(dim-(j+1))) (3^j)+45))+20

theorem selectorLowPrivateDriverTime_le (dim : ℕ) :
    selectorLowPrivateDriverTime dim ≤ 280*4^dim := by
  have h := selectorLowPrivateLayersFuel_le dim
  have hExact : selectorLowPrivateDriverTime dim = selectorLowPrivateLayersFuel dim+20*dim+20 := by
    unfold selectorLowPrivateDriverTime selectorLowPrivateLayersFuel
    simp_rw [show ∀ u : ℕ, u+45 = u+25+20 by omega,Finset.sum_add_distrib]
    simp [Nat.mul_comm]
  have hD : dim+1 ≤ 4^dim := by
    clear h hExact
    induction dim with
    | zero => decide
    | succ dim ih => rw [pow_succ]; omega
  omega

/-- Iterate the checked layers with an arbitrary table invariant. The
power-of-four list is protected throughout the driver. -/
theorem selectorLowPrivateDriver_meets {lim : Limits} {P : Program}
    {d entry pLayer src dst powers dim : ℕ} {μ : ℕ → ℤ}
    (I : ℕ → ℕ → (ℕ → ℤ) → Prop)
    (he : P[entry]? = some (selectorLowPrivateDriverBody pLayer))
    (hDepth : d < lim.depth)
    (hSrc : src+4^dim ≤ lim.space) (hDst : dst+4^dim ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 4 ≤ lim.word)
    (hPow : powers+dim ≤ lim.space)
    (hSeg : ∀ j < dim, μ (powers+j) = ((4^j : ℕ) : ℤ))
    (hStart : I 0 src μ)
    (hLayer : ∀ j < dim, ∀ mem,
      I j (selectorLowPrivateBuffers src dst j).1 mem →
      (∀ z, Outside src (4^dim) z → Outside dst (4^dim) z → mem z = μ z) →
      Meets lim P pLayer (d+1) [(selectorLowPrivateBuffers src dst j).1,
        (selectorLowPrivateBuffers src dst j).2,((3^j : ℕ) : ℤ),
        ((4^(dim-(j+1)) : ℕ) : ℤ)] mem (selectorLowPrivateLayerTime (4^(dim-(j+1))) (3^j))
        (fun ret out => ret = 0 ∧ I (j+1) (selectorLowPrivateBuffers src dst (j+1)).1 out ∧
          ∀ z, Outside src (4^dim) z → Outside dst (4^dim) z → out z = mem z))
    (hSrcPowers : Apart src (4^dim) powers dim) (hDstPowers : Apart dst (4^dim) powers dim) :
    Meets lim P entry d [src,dst,powers,dim] μ (selectorLowPrivateDriverTime dim)
      (fun ret out => ret = ((selectorLowPrivateBuffers src dst dim).1 : ℤ) ∧
        I dim (selectorLowPrivateBuffers src dst dim).1 out ∧
        ∀ z, Outside src (4^dim) z → Outside dst (4^dim) z → out z = μ z) := by
  let pair := selectorLowPrivateBuffers src dst
  let args (j : ℕ) (tmp : ℤ) : List ℤ :=
    [(pair j).1,(pair j).2,powers,(dim-j : ℕ),((3^j : ℕ) : ℤ),tmp,0]
  let Inv (j : ℕ) (σ : State) := ∃ (tmp : ℤ) (mem : ℕ → ℤ),
    σ = ⟨frame (args j tmp),mem⟩ ∧ I j (pair j).1 mem ∧
      ∀ z, Outside src (4^dim) z → Outside dst (4^dim) z → mem z = μ z
  let cost (j : ℕ) := selectorLowPrivateLayerTime (4^(dim-(j+1))) (3^j)+40
  let body :=
    .set 3 (v 3 -' k 1) ;;
     .call pLayer [v 0,v 1,v 4,M (v 2 +' v 3)] 6 ;;
     .set 5 (v 0) ;;
     .set 0 (v 1) ;;
     .set 1 (v 5) ;;
     .set 4 (k 3 *' v 4)
  have hCap : ((4^dim : ℕ) : ℤ) ≤ lim.word := by omega
  have hAddr (a : ℕ) (ha : a ≤ dim) : ((3^a : ℕ) : ℤ) ≤ lim.word := by
    have h : 3^a ≤ 4^dim :=
      (Nat.pow_le_pow_left (by decide : 3 ≤ 4) a).trans (Nat.pow_le_pow_right (by decide) ha)
    exact (Nat.cast_le.mpr h).trans hCap
  have hSrcWord : (src : ℤ) ≤ lim.word := (Nat.cast_le.mpr ((Nat.le_add_right ..).trans hSrc)).trans hSpace
  have hDstWord : (dst : ℤ) ≤ lim.word := (Nat.cast_le.mpr ((Nat.le_add_right ..).trans hDst)).trans hSpace
  have hDimWord : (dim : ℤ) ≤ lim.word := by omega
  have hPtr (j : ℕ) : ((pair j).1 : ℤ) ≤ lim.word ∧ ((pair j).2 : ℤ) ≤ lim.word := by
    rcases selectorLowPrivateBuffers_cases src dst j with h | h
    · change pair j = (src,dst) at h
      rw [h]
      exact ⟨hSrcWord,hDstWord⟩
    · change pair j = (dst,src) at h
      rw [h]
      exact ⟨hDstWord,hSrcWord⟩
  apply Meets.of_body he
  unfold selectorLowPrivateDriverBody
  have hInitialBudget : 20 ≤ selectorLowPrivateDriverTime dim := by
    unfold selectorLowPrivateDriverTime
    omega
  have hInitCost : (k 1).cost = 1 := rfl
  light_set (1 : ℤ)
  have hRun : Ends lim P d (.while (k 0 <' v 3) body)
      ⟨frame [src,dst,powers,dim,1],μ⟩ (selectorLowPrivateDriverTime dim-5) (Inv dim) := by
    refine (Ends.while (Q := Inv dim) Inv dim cost ?_ ?_ ?_).mono ?_ (fun _ h => h)
    · refine ⟨0,μ,?_,hStart,fun _ _ _ => rfl⟩
      change State.mk (frame [src,dst,powers,dim,1]) μ =
        State.mk (frame (([src,dst,powers,dim,1] : List ℤ) ++ [0,0])) μ
      exact congrArg (fun loc => State.mk loc μ) (frame_append_zeros [src,dst,powers,dim,1] 2).symm
    · intro j σ hj hInv
      obtain ⟨tmp,mem,rfl,hI,hFrame⟩ := hInv
      have hLeft : 0 < dim-j := by omega
      have hReadIdx : dim-(j+1) < dim := by omega
      have hLoc : ((powers : ℤ)+(dim-(j+1) : ℕ)).toNat = powers+(dim-(j+1)) := by omega
      have hRead : mem (powers+(dim-(j+1))) = ((4^(dim-(j+1)) : ℕ) : ℤ) := by
        rw [hFrame]
        · exact hSeg _ hReadIdx
        · unfold Apart at hSrcPowers; unfold Outside; omega
        · unfold Apart at hDstPowers; unfold Outside; omega
      have hMinus : ((dim-j : ℕ) : ℤ)-1 = ((dim-(j+1) : ℕ) : ℤ) := by omega
      have hPowAddr : (powers : ℤ)+(dim-(j+1) : ℕ) ≤ lim.word := by omega
      have hPowWord : ((4^(dim-(j+1)) : ℕ) : ℤ) ≤ lim.word :=
        (Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))).trans hCap
      obtain ⟨hP,hQ⟩ := hPtr j
      have hW := hAddr j (by omega)
      have hW' := hAddr (j+1) (by omega)
      have h3Pos : 0 ≤ (3 : ℤ)^j := by positivity
      have hWInt : (3 : ℤ)^(j+1) ≤ lim.word := by exact_mod_cast hW'
      have h3Mul : 3*(3 : ℤ)^j ≤ lim.word := by rw [mul_comm, ← pow_succ]; exact hWInt
      have hMul : (3 : ℤ)*((3^j : ℕ) : ℤ) = ((3^(j+1) : ℕ) : ℤ) := by
        rw [pow_succ,Nat.mul_comm,Nat.cast_mul]
        rfl
      refine ⟨by light_side [args],by light_side [args],?_⟩
      have hBodyFuel : 40 ≤ cost j := by dsimp [cost]; omega
      unfold body
      light_set (((dim-(j+1) : ℕ) : ℤ)) using args,hMinus
      have hCall := hLayer j hj mem hI hFrame
      change Meets lim P pLayer (d+1) [(pair j).1,(pair j).2,((3^j : ℕ) : ℤ),
        ((4^(dim-(j+1)) : ℕ) : ℤ)] mem _ _ at hCall
      light_call hCall using args,hLoc,hRead,cost with ret out hOut
      obtain ⟨rfl,hI',hOut⟩ := hOut
      have hRemain : 27 ≤ cost j-(4+(9+
          selectorLowPrivateLayerTime (4^(dim-(1+j))) (3^j))) := by
        simp only [cost,Nat.add_comm 1 j]
        omega
      light_set ((pair j).1 : ℤ) using args
      light_set ((pair j).2 : ℤ) using args
      light_set ((pair j).1 : ℤ) using args
      refine Ends.setTo (((3^(j+1) : ℕ) : ℤ)) ?_ (by light_side [args,hMul]) (by light_time [cost])
      refine ⟨(pair j).1,out,?_,hI',?_⟩
      · simp [args,pair,selectorLowPrivateBuffers,setLocal]
      · intro z hs hd
        exact (hOut z hs hd).trans (hFrame z hs hd)
    · intro σ hInv
      obtain ⟨tmp,mem,rfl,hI,hF⟩ := hInv
      exact ⟨by light_side [args],by light_side [args],⟨tmp,mem,rfl,hI,hF⟩⟩
    · unfold selectorLowPrivateDriverTime
      simp only [Cond.cost,Expr.cost]
      have hEach : ∑ j ∈ Finset.range dim, (1+1+1+1+cost j) ≤
          ∑ j ∈ Finset.range dim, (selectorLowPrivateLayerTime (4^(dim-(j+1))) (3^j)+45) := by
        apply Finset.sum_le_sum
        intro j _
        dsimp [cost]
        omega
      omega
  refine hRun.mono (by omega) ?_
  intro σ hInv
  obtain ⟨tmp,mem,rfl,hI,hFrame⟩ := hInv
  exact ⟨rfl,hI,hFrame⟩

end APSPResearch

end

/-! ### merged from `SelectorLowPrivateMixedRadix` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- The first letter is the most significant digit. -/
def selectorLowWordRank (b : ℕ) : (n : ℕ) → (Fin n → Fin b) ≃ Fin (b^n)
  | 0 => finFunctionFinEquiv
  | n+1 => (Fin.consEquiv (fun _ : Fin (n+1) => Fin b)).symm.trans
      ((Equiv.prodCongr (Equiv.refl (Fin b)) (selectorLowWordRank b n)).trans
      (finProdFinEquiv.trans (finCongr (pow_succ' b n).symm)))

@[simp] theorem selectorLowWordRank_zero {b : ℕ} (word : Fin 0 → Fin b) :
    (selectorLowWordRank b 0 word).val = 0 := by
  have h := (selectorLowWordRank b 0 word).isLt
  simp only [pow_zero] at h
  omega

@[simp] theorem selectorLowWordRank_cons {b n : ℕ} (a : Fin b) (word : Fin n → Fin b) :
    (selectorLowWordRank b (n+1) (Fin.cons a word)).val =
      a.val*b^n+(selectorLowWordRank b n word).val := by
  change (selectorLowWordRank b n (Fin.tail (Fin.cons (α := fun _ => Fin b) a word))).val+
    b^n*(Fin.cons (α := fun _ => Fin b) a word 0).val = _
  simp only [Fin.tail_cons,Fin.cons_zero]
  ring

theorem selectorLowWordRank_snoc {b n : ℕ} (a : Fin b) (word : Fin n → Fin b) :
    (selectorLowWordRank b (n+1) (Fin.snoc word a)).val =
      (selectorLowWordRank b n word).val*b+a.val := by
  induction n with
  | zero =>
    have he : Fin.snoc word a = Fin.cons (α := fun _ => Fin b) a word := by
      ext i
      refine Fin.lastCases ?_ (fun j => Fin.elim0 j) i
      rw [Fin.snoc_last]
      rfl
    rw [he,selectorLowWordRank_cons]
    simp
  | succ n ih =>
    generalize htail : Fin.tail word = tail
    have he : word = Fin.cons (word 0) tail := by rw [← htail,Fin.cons_self_tail]
    conv_lhs => rw [he, ← Fin.cons_snoc_eq_snoc_cons]
    rw [selectorLowWordRank_cons,ih tail,he,selectorLowWordRank_cons,pow_succ]
    simp only [Fin.cons_zero]
    ring

/-- RAM stream digits for the three private normal basis rows. -/
def selectorLowPrivateDigit : Option Bool ≃ Fin 3 where
  toFun label := ⟨selectorLowPrivateRow label,by
    cases label with
    | none => decide
    | some b => cases b <;> decide⟩
  invFun i := if i.val = 0 then none else some (i.val = 2)
  left_inv label := by cases label with
    | none => decide
    | some b => cases b <;> decide
  right_inv i := by fin_cases i <;> decide

def selectorLowPrivateMixedRank {r s : ℕ}
    (front : Fin r → Fin 4) (suffix : Fin s → Option Bool) : ℕ :=
  (selectorLowWordRank 4 r front).val * 3^s +
    (selectorLowWordRank 3 s (selectorLowPrivateDigit ∘ suffix)).val

def selectorLowPrivateMixedEquiv (r s : ℕ) :
    ((Fin r → Fin 4) × (Fin s → Option Bool)) ≃ Fin (4^r*3^s) :=
  (Equiv.prodCongr (selectorLowWordRank 4 r)
    ((Equiv.piCongrRight fun _ => selectorLowPrivateDigit).trans (selectorLowWordRank 3 s))).trans
      finProdFinEquiv

theorem selectorLowPrivateMixedEquiv_val {r s : ℕ}
    (front : Fin r → Fin 4) (suffix : Fin s → Option Bool) :
    (selectorLowPrivateMixedEquiv r s (front,suffix)).val =
      selectorLowPrivateMixedRank front suffix := by
  unfold selectorLowPrivateMixedEquiv selectorLowPrivateMixedRank
  change _ + 3^s * _ = _
  rw [Nat.mul_comm (3^s),Nat.add_comm]
  rfl

theorem selectorLowPrivateMixedRank_src {r s : ℕ}
    (front : Fin r → Fin 4) (suffix : Fin s → Option Bool) (a : Fin 4) :
    selectorLowPrivateMixedRank (Fin.snoc front a) suffix =
      (selectorLowWordRank 4 r front).val*(4*3^s)+a.val*3^s+
        (selectorLowWordRank 3 s (selectorLowPrivateDigit ∘ suffix)).val := by
  unfold selectorLowPrivateMixedRank
  rw [selectorLowWordRank_snoc]
  ring

theorem selectorLowPrivateMixedRank_dst {r s : ℕ}
    (front : Fin r → Fin 4) (suffix : Fin s → Option Bool) (label : Option Bool) :
    selectorLowPrivateMixedRank front (Fin.cons label suffix) =
      (selectorLowWordRank 4 r front).val*(3*3^s)+selectorLowPrivateRow label*3^s+
        (selectorLowWordRank 3 s (selectorLowPrivateDigit ∘ suffix)).val := by
  have he : selectorLowPrivateDigit ∘ Fin.cons (α := fun _ => Option Bool) label suffix =
      Fin.cons (selectorLowPrivateDigit label) (selectorLowPrivateDigit ∘ suffix) := by
    funext i
    exact Fin.cases (by simp) (fun j => by simp) i
  unfold selectorLowPrivateMixedRank
  rw [he,selectorLowWordRank_cons,pow_succ]
  change _ + (selectorLowPrivateRow label*3^s+_) = _
  ring

/-- All intermediate buffers read the same immutable base-four input. -/
noncomputable def selectorLowPrivateMixedValue {r s : ℕ} (raw : ℕ → ℤ)
    (front : Fin r → Fin 4) (suffix : Fin s → Option Bool) : ℤ :=
  ∑ word : Fin s → Fin 4, (∏ j, selectorLowPrivateBasis (suffix j) (word j)) *
    raw ((selectorLowWordRank 4 r front).val*4^s+(selectorLowWordRank 4 s word).val)

theorem selectorLowPrivateMixedValue_initial {r : ℕ} (raw : ℕ → ℤ)
    (front : Fin r → Fin 4) (suffix : Fin 0 → Option Bool) :
    selectorLowPrivateMixedValue raw front suffix = raw (selectorLowWordRank 4 r front).val := by
  simp [selectorLowPrivateMixedValue]

theorem selectorLowPrivateMixedValue_final {s : ℕ} (raw : ℕ → ℤ)
    (front : Fin 0 → Fin 4) (suffix : Fin s → Option Bool) :
    selectorLowPrivateMixedValue raw front suffix =
      lowWindowForward (fun _ => selectorLowPrivateBasis)
        (fun word => raw (selectorLowWordRank 4 s word).val) suffix := by
  simp [selectorLowPrivateMixedValue,lowWindowForward]

/-- Contract the next leading letter of the suffix at the exact runtime
layer dimensions: four-letter prefixes and three-letter suffixes. -/
theorem selectorLowPrivateMixedValue_step {r s : ℕ} (raw : ℕ → ℤ)
    (front : Fin r → Fin 4) (suffix : Fin s → Option Bool) (label : Option Bool) :
    selectorLowPrivateMixedValue raw front (Fin.cons label suffix) =
      ∑ a : Fin 4, selectorLowPrivateBasis label a *
        selectorLowPrivateMixedValue raw (Fin.snoc front a) suffix := by
  classical
  let e := Fin.consEquiv (fun _ : Fin (s+1) => Fin 4)
  unfold selectorLowPrivateMixedValue
  let f (word : Fin (s+1) → Fin 4) :=
    (∏ j, selectorLowPrivateBasis (Fin.cons (α := fun _ => Option Bool) label suffix j) (word j)) *
      raw ((selectorLowWordRank 4 r front).val*4^(s+1)+(selectorLowWordRank 4 (s+1) word).val)
  change ∑ word, f word = _
  rw [← Equiv.sum_comp e f, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro word _
  have hIndex : (selectorLowWordRank 4 r front).val*4^(s+1)+
      (selectorLowWordRank 4 (s+1) (Fin.cons a word)).val =
      (selectorLowWordRank 4 (r+1) (Fin.snoc front a)).val*4^s+(selectorLowWordRank 4 s word).val := by
    rw [selectorLowWordRank_cons,selectorLowWordRank_snoc,pow_succ]
    ring
  change f (Fin.cons a word) = _
  dsimp only [f]
  rw [Fin.prod_univ_succ,hIndex]
  simp only [Fin.cons_zero,Fin.cons_succ]
  ring

/-- The semantic invariant a ping-pong buffer carries after each layer. -/
def SelectorLowPrivateMixedLoaded (raw mem : ℕ → ℤ) (base r s : ℕ) : Prop :=
  ∀ (front : Fin r → Fin 4) (suffix : Fin s → Option Bool),
    mem (base+selectorLowPrivateMixedRank front suffix) =
      selectorLowPrivateMixedValue raw front suffix

theorem selectorLowPrivateMixedLoaded_initial {raw mem : ℕ → ℤ} {base r : ℕ}
    (hInput : ∀ i < 4^r, mem (base+i) = raw i) :
    SelectorLowPrivateMixedLoaded raw mem base r 0 := by
  intro front suffix
  rw [selectorLowPrivateMixedValue_initial]
  simpa only [selectorLowPrivateMixedRank,pow_zero,Nat.mul_one,selectorLowWordRank_zero,Nat.add_zero]
    using hInput _ (selectorLowWordRank 4 r front).isLt

theorem selectorLowPrivateMixedLoaded_final {raw mem : ℕ → ℤ} {base s : ℕ}
    (hInput : SelectorLowPrivateMixedLoaded raw mem base 0 s) (suffix : Fin s → Option Bool) :
    mem (base+(selectorLowWordRank 3 s (selectorLowPrivateDigit ∘ suffix)).val) =
      lowWindowForward (fun _ => selectorLowPrivateBasis)
        (fun word => raw (selectorLowWordRank 4 s word).val) suffix := by
  have h := hInput (fun i => Fin.elim0 i) suffix
  rw [selectorLowPrivateMixedValue_final] at h
  simpa only [selectorLowPrivateMixedRank,selectorLowWordRank_zero,Nat.zero_mul,Nat.zero_add] using h

/-- The numerical layer contract preserves the mixed-radix semantic
invariant across a change of buffer and one 4→3 coordinate conversion. -/
theorem selectorLowPrivateMixedLoaded_step {raw mem out : ℕ → ℤ} {src dst r s : ℕ}
    (hInput : SelectorLowPrivateMixedLoaded raw mem src (r+1) s)
    (hLayer : ∀ i < 4^r, ∀ label : Option Bool, ∀ j < 3^s,
      out (dst+i*(3*3^s)+selectorLowPrivateRow label*3^s+j) =
        ∑ a : Fin 4, selectorLowPrivateBasis label a *
          mem (src+i*(4*3^s)+a.val*3^s+j)) :
    SelectorLowPrivateMixedLoaded raw out dst r (s+1) := by
  intro front labels
  let label := labels 0
  let suffix := Fin.tail labels
  have he : Fin.cons label suffix = labels := Fin.cons_self_tail labels
  rw [← he,selectorLowPrivateMixedRank_dst,selectorLowPrivateMixedValue_step]
  simp only [← Nat.add_assoc]
  rw [hLayer _ (selectorLowWordRank 4 r front).isLt label _
    (selectorLowWordRank 3 s (selectorLowPrivateDigit ∘ suffix)).isLt]
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  have h := hInput (Fin.snoc front a) suffix
  rw [selectorLowPrivateMixedRank_src] at h
  simpa only [← Nat.add_assoc] using h

theorem selectorLowPrivateLayer_abs_le (label : Option Bool) (f : Fin 4 → ℤ) {B : ℤ}
    (h : ∀ j, |f j| ≤ B) :
    |∑ j : Fin 4, selectorLowPrivateBasis label j * f j| ≤ 3*B := by
  have h0 := abs_le.mp (h 0)
  have h1 := abs_le.mp (h 1)
  have h2 := abs_le.mp (h 2)
  have h3 := abs_le.mp (h 3)
  rw [abs_le,Fin.sum_univ_four]
  cases label with
  | none => norm_num [selectorLowPrivateBasis]; omega
  | some b => cases b <;> norm_num [selectorLowPrivateBasis] <;> omega

theorem selectorLowPrivateMixedValue_abs_le {r s : ℕ} (raw : ℕ → ℤ)
    (front : Fin r → Fin 4) (suffix : Fin s → Option Bool) {B : ℤ}
    (hRaw : ∀ i < 4^(r+s), |raw i| ≤ B) :
    |selectorLowPrivateMixedValue raw front suffix| ≤ (3 : ℤ)^s*B := by
  induction s generalizing r with
  | zero =>
    rw [selectorLowPrivateMixedValue_initial,pow_zero,one_mul]
    exact hRaw _ (by simpa using (selectorLowWordRank 4 r front).isLt)
  | succ s ih =>
    let tail := Fin.tail suffix
    let label := suffix 0
    have he : Fin.cons label tail = suffix := Fin.cons_self_tail suffix
    rw [← he,selectorLowPrivateMixedValue_step,pow_succ']
    calc
      _ ≤ 3*((3 : ℤ)^s*B) := selectorLowPrivateLayer_abs_le label _ (fun a =>
        ih (Fin.snoc front a) tail (fun i hi => hRaw i (by
          rwa [show r+(s+1) = r+1+s by omega])))
      _ = _ := by ring

/-- The layer's word bound holds for every numerical cell of the mixed
buffer, including cells addressed through the inverse rank map. -/
theorem selectorLowPrivateMixedLoaded_abs_le {raw mem : ℕ → ℤ} {base r s : ℕ} {B : ℤ}
    (hInput : SelectorLowPrivateMixedLoaded raw mem base r s)
    (hRaw : ∀ i < 4^(r+s), |raw i| ≤ B) (i : ℕ) (hi : i < 4^r*3^s) :
    |mem (base+i)| ≤ (3 : ℤ)^s*B := by
  let e := selectorLowPrivateMixedEquiv r s
  let pair := e.symm ⟨i,hi⟩
  have hRank : selectorLowPrivateMixedRank pair.1 pair.2 = i := by
    rw [← selectorLowPrivateMixedEquiv_val]
    exact congrArg Fin.val (e.apply_symm_apply ⟨i,hi⟩)
  rw [← hRank,hInput]
  exact selectorLowPrivateMixedValue_abs_le raw pair.1 pair.2 hRaw

end APSPResearch

end

/-! ### merged from `SelectorLowPrivateFullRAM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Generate the powers of four and pass the initialized table to the
shared transform. -/
def selectorLowPrivateInitBody (pPow pDriver : ℕ) : Stmt :=
  .call pPow [v 2,v 3,k 4] 4 ;;
  .call pDriver [v 0,v 1,v 2,v 3] 0

def selectorLowPrivateInitTime (dim : ℕ) : ℕ :=
  powTableTime dim+selectorLowPrivateDriverTime dim+35

/-- The ping-pong driver computes the entire shared private transform in
mixed-radix order, using only the two preallocated contiguous arrays. -/
theorem selectorLowPrivateFull_meets {lim : Limits} {P : Program}
    {d entry pLayer pStage src dst powers dim B : ℕ} {μ : ℕ → ℤ}
    (raw : ℕ → ℤ)
    (he : P[entry]? = some (selectorLowPrivateDriverBody pLayer))
    (hLayer : P[pLayer]? = some (selectorLowPrivateLayerBody pStage))
    (hStage : P[pStage]? = some selectorLowPrivateStageBody)
    (hDepth : d+1 < lim.depth)
    (hSrc : src+4^dim ≤ lim.space) (hDst : dst+4^dim ≤ lim.space)
    (hSep : Apart src (4^dim) dst (4^dim))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 4 ≤ lim.word)
    (hPow : powers+dim ≤ lim.space)
    (hSeg : ∀ j < dim, μ (powers+j) = ((4^j : ℕ) : ℤ))
    (hSrcPowers : Apart src (4^dim) powers dim) (hDstPowers : Apart dst (4^dim) powers dim)
    (hInput : ∀ i < 4^dim, μ (src+i) = raw i)
    (hRaw : ∀ i < 4^dim, |raw i| ≤ (B : ℤ))
    (hWord : ((3^dim*B : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P entry d [src,dst,powers,dim] μ (selectorLowPrivateDriverTime dim)
      (fun ret out => ret = ((selectorLowPrivateBuffers src dst dim).1 : ℤ) ∧
        (∀ suffix : Fin dim → Option Bool,
          out ((selectorLowPrivateBuffers src dst dim).1+
            (selectorLowWordRank 3 dim (selectorLowPrivateDigit ∘ suffix)).val) =
          lowWindowForward (fun _ => selectorLowPrivateBasis)
            (fun word => raw (selectorLowWordRank 4 dim word).val) suffix) ∧
        ∀ z, Outside src (4^dim) z → Outside dst (4^dim) z → out z = μ z) := by
  let I := fun j base mem => SelectorLowPrivateMixedLoaded raw mem base (dim-j) j
  have hInitial : I 0 src μ := by simpa [I] using selectorLowPrivateMixedLoaded_initial hInput
  refine (selectorLowPrivateDriver_meets I he (by omega) hSrc hDst hSpace hSmall hPow
    hSeg hInitial ?_ hSrcPowers hDstPowers).mono le_rfl ?_
  · intro j hj mem hI _
    let r := dim-(j+1)
    let pair := selectorLowPrivateBuffers src dst j
    have hR : dim-j = r+1 := by dsimp [r]; omega
    have hRJ : r+1+j = dim := by dsimp [r]; omega
    have hRJ' : r+(j+1) = dim := by omega
    have hTotal : 4^r*(4*3^j) = 4^(r+1)*3^j := by rw [pow_succ]; ring
    have hOutTotal : 4^r*(3*3^j) = 4^r*3^(j+1) := by rw [pow_succ]; ring
    have hGeom (a b : ℕ) (hab : a+b = dim) : 4^a*3^b ≤ 4^dim := by
      rw [← hab,pow_add]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 3 ≤ 4) _)
    have hSSize : 4^r*(4*3^j) ≤ 4^dim := hTotal.le.trans (hGeom (r+1) j hRJ)
    have hDSize : 4^r*(3*3^j) ≤ 4^dim := hOutTotal.le.trans (hGeom r (j+1) hRJ')
    have hBounds : pair.1+4^dim ≤ lim.space ∧ pair.2+4^dim ≤ lim.space ∧
        Apart pair.1 (4^dim) pair.2 (4^dim) := by
      rcases selectorLowPrivateBuffers_cases src dst j with h | h
      · change pair = (src,dst) at h
        rw [h]
        exact ⟨hSrc,hDst,hSep⟩
      · change pair = (dst,src) at h
        rw [h]
        exact ⟨hDst,hSrc,by unfold Apart at *; omega⟩
    have hSource : pair.1+4^r*(4*3^j) ≤ lim.space :=
      (Nat.add_le_add_left hSSize _).trans hBounds.1
    have hTarget : pair.2+4^r*(3*3^j) ≤ lim.space :=
      (Nat.add_le_add_left hDSize _).trans hBounds.2.1
    have hDisjoint : Apart pair.1 (4^r*(4*3^j)) pair.2 (4^r*(3*3^j)) := by
      have hh := hBounds.2.2
      unfold Apart at *
      omega
    have hIn : SelectorLowPrivateMixedLoaded raw mem pair.1 (r+1) j := by
      change SelectorLowPrivateMixedLoaded raw mem pair.1 (dim-j) j at hI
      rwa [hR] at hI
    have hData (i : ℕ) (hi : i < 4^r*(4*3^j)) :
        |mem (pair.1+i)| ≤ ((3^j*B : ℕ) : ℤ) := by
      rw [hTotal] at hi
      have hRaw' : ∀ i < 4^(r+1+j), |raw i| ≤ (B : ℤ) := by rwa [hRJ]
      simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using
        selectorLowPrivateMixedLoaded_abs_le hIn hRaw' i hi
    have hLayerWord : ((3*(3^j*B) : ℕ) : ℤ) ≤ lim.word := by
      have hN : 3*(3^j*B) ≤ 3^dim*B := by
        rw [show 3*(3^j*B) = 3^(j+1)*B by rw [pow_succ]; ring]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
      exact (Nat.cast_le.mpr hN).trans hWord
    refine (selectorLowPrivateLayer_meets (d := d+1) hLayer hStage (by omega)
      hSource hTarget hDisjoint hSpace hSmall (by positivity) (by positivity) hLayerWord hData).mono le_rfl ?_
    intro ret out hOut
    refine ⟨hOut.1,?_,?_⟩
    · change SelectorLowPrivateMixedLoaded raw out pair.2 r (j+1)
      exact selectorLowPrivateMixedLoaded_step hIn hOut.2.1
    · intro z h1 h2
      apply hOut.2.2
      have hz : Outside pair.2 (4^dim) z := by
        rcases selectorLowPrivateBuffers_cases src dst j with hp | hp
        · change pair = (src,dst) at hp
          simpa only [hp] using h2
        · change pair = (dst,src) at hp
          simpa only [hp] using h1
      unfold Outside at *
      omega
  · intro ret out ⟨hr,hI,hKeep⟩
    have hFinal : SelectorLowPrivateMixedLoaded raw out (selectorLowPrivateBuffers src dst dim).1 0 dim :=
      by simpa only [I,Nat.sub_self] using hI
    exact ⟨hr,selectorLowPrivateMixedLoaded_final hFinal,hKeep⟩

theorem selectorLowPrivateInit_meets {lim : Limits} {P : Program}
    {d entry pPow pDriver pLayer pStage src dst powers dim B : ℕ} {μ : ℕ → ℤ}
    (raw : ℕ → ℤ)
    (he : P[entry]? = some (selectorLowPrivateInitBody pPow pDriver))
    (hPowCode : P[pPow]? = some powTableBody)
    (hDriver : P[pDriver]? = some (selectorLowPrivateDriverBody pLayer))
    (hLayer : P[pLayer]? = some (selectorLowPrivateLayerBody pStage))
    (hStage : P[pStage]? = some selectorLowPrivateStageBody)
    (hDepth : d+2 < lim.depth)
    (hSrc : src+4^dim ≤ lim.space) (hDst : dst+4^dim ≤ lim.space)
    (hSep : Apart src (4^dim) dst (4^dim))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 4 ≤ lim.word)
    (hPow : powers+dim ≤ lim.space)
    (hSrcPowers : Apart src (4^dim) powers dim) (hDstPowers : Apart dst (4^dim) powers dim)
    (hInput : ∀ i < 4^dim, μ (src+i) = raw i)
    (hRaw : ∀ i < 4^dim, |raw i| ≤ (B : ℤ))
    (hWord : ((3^dim*B : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P entry d [src,dst,powers,dim] μ (selectorLowPrivateInitTime dim)
      (fun ret out => ret = ((selectorLowPrivateBuffers src dst dim).1 : ℤ) ∧
        (∀ suffix : Fin dim → Option Bool,
          out ((selectorLowPrivateBuffers src dst dim).1+
            (selectorLowWordRank 3 dim (selectorLowPrivateDigit ∘ suffix)).val) =
          lowWindowForward (fun _ => selectorLowPrivateBasis)
            (fun word => raw (selectorLowWordRank 4 dim word).val) suffix) ∧
        ∀ z, Outside src (4^dim) z → Outside dst (4^dim) z → Outside powers dim z → out z = μ z) := by
  have hCap : ((4^dim : ℕ) : ℤ) ≤ lim.word := by omega
  have hBound (j : ℕ) (hj : j ≤ dim) : ((4^j : ℕ) : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) hj)).trans hCap
  have hDim : (dim : ℤ) ≤ lim.word := by omega
  have hs : (src : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr ((Nat.le_add_right ..).trans hSrc)).trans hSpace
  have hd : (dst : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr ((Nat.le_add_right ..).trans hDst)).trans hSpace
  apply Meets.of_body he
  unfold selectorLowPrivateInitBody selectorLowPrivateInitTime
  refine Ends.callToThen (powTable_meets (d := d+1) (μ := μ) (b := 4)
    hPowCode hSpace hPow hBound) ?_ (by light_side) (by omega) (by light_time)
  rintro ret mid ⟨hSeg,hMid⟩
  have hInput' (i : ℕ) (hi : i < 4^dim) : mid (src+i) = raw i := by
    exact (hMid _ (by unfold Apart at hSrcPowers; unfold Outside; omega)).trans (hInput i hi)
  have hReads (j : ℕ) (hj : j < dim) : mid (powers+j) = ((4^j : ℕ) : ℤ) := by
    have hJ : j < (powList 4 dim).length := by simpa only [length_powList]
    simpa [powList] using hSeg.get hJ
  refine Ends.callTo (selectorLowPrivateFull_meets (d := d+1) raw hDriver hLayer hStage
    (by omega) hSrc hDst hSep hSpace hSmall hPow hReads hSrcPowers hDstPowers hInput' hRaw hWord)
    ?_ (by light_side) (by omega) (by light_time)
  intro result out ⟨hRet,hOut,hFrame⟩
  exact ⟨hRet,hOut,fun z ha hb hp => (hFrame z ha hb).trans (hMid z hp)⟩

theorem selectorLowPrivateInitTime_le (dim : ℕ) :
    selectorLowPrivateInitTime dim ≤ 400*4^dim := by
  have h := selectorLowPrivateDriverTime_le dim
  have hDim : dim+1 ≤ 4^dim := by
    clear h
    induction dim with
    | zero => decide
    | succ dim ih => rw [pow_succ]; omega
  unfold selectorLowPrivateInitTime powTableTime
  omega

theorem selectorLowPrivateInitTime_all_le (M k : ℕ) :
    2^M*12^k*selectorLowPrivateInitTime M ≤ 400*16^(M+k) := by
  calc
    _ ≤ 2^M*12^k*(400*4^M) := Nat.mul_le_mul_left _ (selectorLowPrivateInitTime_le M)
    _ = 400*(8^M*12^k) := by rw [show (8 : ℕ)^M = 2^M*4^M from mul_pow 2 4 M]; ring
    _ ≤ 400*(16^M*16^k) := by gcongr <;> decide
    _ = _ := by rw [pow_add]

end APSPResearch

end

/-! ### merged from `SelectorLowPrivateInputRAM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Populate the base-four raw input buffer in descriptor order, then
run the shared private transform on that buffer. -/
def selectorLowPrivateInputBody (pRead pTransform : ℕ) : Stmt :=
  .call pRead [v 5,v 1,k 1,v 0] 6 ;;
  .call pTransform [v 1,v 2,v 3,v 4] 0

def selectorLowPrivateInputTime (dim fuel : ℕ) : ℕ :=
  walshDenseSweepTime (4^dim) (walshWeightedReadJobTime fuel)+selectorLowPrivateInitTime dim+50

theorem selectorLowPrivateInput_meets {lim : Limits} {P : Program}
    {d entry pRead pTransform pJob pOperand pPow pDriver pLayer pStage
      descriptors src dst powers dim fr B fuel : ℕ} {μ : ℕ → ℤ}
    (raw : ℕ → ℤ)
    (he : P[entry]? = some (selectorLowPrivateInputBody pRead pTransform))
    (hRead : P[pRead]? = some (walshDenseSweepBody pJob))
    (hJob : P[pJob]? = some (walshWeightedReadJobBody pOperand))
    (hTransform : P[pTransform]? = some (selectorLowPrivateInitBody pPow pDriver))
    (hPowCode : P[pPow]? = some powTableBody)
    (hDriver : P[pDriver]? = some (selectorLowPrivateDriverBody pLayer))
    (hLayer : P[pLayer]? = some (selectorLowPrivateLayerBody pStage))
    (hStage : P[pStage]? = some selectorLowPrivateStageBody)
    (hDepth : d+3 < lim.depth)
    (hSrc : src+4^dim ≤ fr) (hDst : dst+4^dim ≤ fr) (hPow : powers+dim ≤ fr)
    (hDesc : descriptors+7*4^dim ≤ fr)
    (hSep : Apart src (4^dim) dst (4^dim))
    (hDescSep : Apart descriptors (7*4^dim) src (4^dim))
    (hSrcPow : Apart src (4^dim) powers dim) (hDstPow : Apart dst (4^dim) powers dim)
    (hFr : fr ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 7 ≤ lim.word)
    (hRaw : ∀ i < 4^dim, |raw i| ≤ (B : ℤ))
    (hWord : ((3^dim*B : ℕ) : ℤ) ≤ lim.word)
    (hOperand : ∀ i < 4^dim, ∀ mem,
      (∀ z < fr, Outside src (4^dim) z → mem z = μ z) →
      Meets lim P pOperand (d+3) ((List.range 7).map fun j => μ (descriptors+7*i+j))
        mem fuel (fun ret out => ret = raw i ∧ Kept mem out fr)) :
    Meets lim P entry d [descriptors,src,dst,powers,dim,((4^dim : ℕ) : ℤ)] μ
      (selectorLowPrivateInputTime dim fuel)
      (fun ret out => ret = ((selectorLowPrivateBuffers src dst dim).1 : ℤ) ∧
        (∀ suffix : Fin dim → Option Bool,
          out ((selectorLowPrivateBuffers src dst dim).1+
            (selectorLowWordRank 3 dim (selectorLowPrivateDigit ∘ suffix)).val) =
          lowWindowForward (fun _ => selectorLowPrivateBasis)
            (fun word => raw (selectorLowWordRank 4 dim word).val) suffix) ∧
        ∀ z < fr, Outside src (4^dim) z → Outside dst (4^dim) z → Outside powers dim z → out z = μ z) := by
  have hB : (B : ℤ) ≤ lim.word := by
    have h : B ≤ 3^dim*B := Nat.le_mul_of_pos_left _ (by positivity)
    exact (Nat.cast_le.mpr h).trans hWord
  have hV (i : ℕ) (hi : i < 4^dim) : |raw i| ≤ lim.word := (hRaw i hi).trans hB
  have hSrcW : (src : ℤ) ≤ lim.word := by omega
  have hDstW : (dst : ℤ) ≤ lim.word := by omega
  have hCountW : ((4^dim : ℕ) : ℤ) ≤ lim.word := by omega
  have hDimW : (dim : ℤ) ≤ lim.word := by omega
  have hDescW : (descriptors : ℤ) ≤ lim.word := by omega
  have hPowW : (powers : ℤ) ≤ lim.word := by omega
  have hReads := walshWeightedReadBatch_meets (d := d+1) raw hRead hJob (by omega)
    hSpace hFr (by omega) hDesc hSrc hDescSep hSmall hV hOperand
  apply Meets.of_body he
  unfold selectorLowPrivateInputBody selectorLowPrivateInputTime
  refine Ends.callToThen hReads ?_ (by light_side) (by omega) (by light_time)
  rintro ignored mid ⟨_,hIn,hSweepFrame⟩
  refine Ends.callTo (selectorLowPrivateInit_meets (d := d+1) raw hTransform hPowCode
    hDriver hLayer hStage (by omega) (hSrc.trans hFr) (hDst.trans hFr) hSep hSpace
    (by omega) (hPow.trans hFr) hSrcPow hDstPow hIn hRaw hWord) ?_ (by light_side) (by omega) (by light_time)
  intro ret out ⟨hRet,hValues,hFrame⟩
  exact ⟨hRet,hValues,fun z hz hs hd hp => (hFrame z hs hd hp).trans (hSweepFrame z hz hs)⟩

/-- Dense source materialization and the shared private transform can
both be charged to the same base-four source volume. -/
theorem selectorLowPrivateInputTime_le (dim fuel : ℕ) :
    selectorLowPrivateInputTime dim fuel ≤ 4^dim*(fuel+580) := by
  have hActive : 0 < (4 : ℕ)^dim := by positivity
  have hRead := walshWeightedReadBatchTime_le (fuel := fuel) hActive
  have hTransform := selectorLowPrivateInitTime_le dim
  unfold selectorLowPrivateInputTime
  have hEnd : 50 ≤ 4^dim*50 := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right 50 (Nat.succ_le_of_lt hActive)
  calc
    _ ≤ 4^dim*(fuel+130)+400*4^dim+4^dim*50 := by omega
    _ = _ := by ring

/-- Across all opposite private words and outer words, input materialization
and the private transform stay within the dense feature volume. The
per-operand descriptor and read fuel is retained explicitly. -/
theorem selectorLowPrivateInputTime_all_le (M k fuel : ℕ) :
    2^M*12^k*selectorLowPrivateInputTime M fuel ≤ 16^(M+k)*(fuel+580) := by
  calc
    _ ≤ 2^M*12^k*(4^M*(fuel+580)) :=
      Nat.mul_le_mul_left _ (selectorLowPrivateInputTime_le M fuel)
    _ = 8^M*12^k*(fuel+580) := by rw [show (8 : ℕ)^M = 2^M*4^M from mul_pow 2 4 M]; ring
    _ ≤ 16^M*16^k*(fuel+580) := by gcongr <;> decide
    _ = _ := by rw [pow_add]

end APSPResearch

end

/-! ### merged from `SelectorLowPrivateScatter` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Polynomial

def selectorLowPrivateChannelDegree {M : ℕ} (labels : Fin M → Option Bool) :
    (Fin M → Bool) × ℕ :=
  (fun i => (labels i).isNone,
    (Finset.univ.filter fun i => labels i = some true).card)

theorem selectorLowPrivateChannelDegree_bound {M : ℕ} (labels : Fin M → Option Bool) :
    (selectorLowPrivateChannelDegree labels).2 ≤ M :=
  by simpa [selectorLowPrivateChannelDegree] using
    (Finset.card_filter_le (s := (Finset.univ : Finset (Fin M))) (fun i => labels i = some true))

theorem selectorLowPrivateMarker_coeff {M : ℕ} (rare : Fin M → Bool)
    (labels : Fin M → Option Bool) (degree : ℕ) (value : ℤ) :
    ((∏ i, selectorLowPrivateMarker (rare i) (labels i)) * C value).coeff degree =
      if selectorLowPrivateChannelDegree labels = (rare,degree) then value else 0 := by
  classical
  rw [selectorLowPrivateMarker_prod]
  by_cases h : ∀ i, rare i = (labels i).isNone
  · have he : rare = (fun i => (labels i).isNone) := funext h
    simp [Prod.ext_iff,he,selectorLowPrivateChannelDegree,eq_comm]
  · have he : (selectorLowPrivateChannelDegree labels).1 ≠ rare :=
      fun he => h fun i => (congrFun he i).symm
    have hn : selectorLowPrivateChannelDegree labels ≠ (rare,degree) :=
      fun e => he (congrArg Prod.fst e)
    simp [h,hn]

/-- The intended packed scatter output is exactly the channel-root
coefficient, up to one opposite-channel scale shared by all cells. -/
theorem selectorLowChannelRoot_scatter_coeff {M k : ℕ} (right : Bool)
    (raw : AlignedRawHalf M k → ℤ) (channel : Finset (LowRunSite M))
    (outer : LowRunOuterLetters k) (degree : ℕ) :
    let normalRare := fun i : Fin M => decide ((if right then Sum.inr i else Sum.inl i) ∈ channel)
    let labels := fun j : Fin (3^M) => ((selectorLowPrivateMixedEquiv 0 M).symm
      (Fin.cast (by simp) j)).2
    let transform := lowWindowForward (fun _ => selectorLowPrivateBasis)
      (fun normal => raw (lowRunJoinOuter (normal,lowRunPrivateOpposite right channel) outer))
    (lowRunChannelRoot right raw channel outer).coeff degree =
      (2 : ℤ)^((Finset.univ : Finset (Fin M)).filter
        (fun i => (if right then Sum.inl i else Sum.inr i) ∉ channel)).card *
      ∑ j, if selectorLowPrivateChannelDegree (labels j) = (normalRare,degree)
        then transform (labels j) else 0 := by
  classical
  intro normalRare labels transform
  rw [selectorLowChannelRoot_pretransformed]
  simp only [coeff_C_mul, finsetSum_coeff, selectorLowPrivateMarker_coeff]
  congr 1
  let e : Fin (3^M) ≃ (Fin M → Option Bool) :=
    (finCongr (by simp)).trans ((selectorLowPrivateMixedEquiv 0 M).symm.trans
      (Equiv.uniqueProd (Fin M → Option Bool) (Fin 0 → Fin 4)))
  exact (Equiv.sum_comp e (fun l => if selectorLowPrivateChannelDegree l =
    (normalRare,degree) then transform l else 0)).symm

/-- Scatter accumulation of transformed coefficients. Each route is a single
zero-based output offset and may occur more than once. -/
def selectorLowPrivateScatterBody : Stmt :=
  .for 4 (v 2) (
    .store (v 3 +' M (v 1 +' v 4)) (M (v 3 +' M (v 1 +' v 4)) +' M (v 0 +' v 4))) ;;
  .set 0 (k 0)

def selectorLowPrivateScatterTime (len : ℕ) : ℕ := 60*len+20

theorem selectorLowPrivateScatter_meets
    {lim : Limits} {P : Program} {d entry src routes len dst capacity : ℕ} {μ : ℕ → ℤ}
    (rank : ℕ → ℕ) (z : ℕ → ℤ)
    (he : P[entry]? = some selectorLowPrivateScatterBody)
    (hspace : (lim.space : ℤ) ≤ lim.word)
    (hSrc : src+len ≤ lim.space) (hRoute : routes+len ≤ lim.space)
    (hDst : dst+capacity ≤ lim.space)
    (hSep : Apart src len dst capacity) (hRouteSep : Apart routes len dst capacity)
    (hread : ∀ j < len, rank j < capacity ∧ μ (routes+j) = (rank j : ℤ) ∧
      μ (src+j) = z j ∧ Int.natAbs (z j) ≤ lim.word)
    (hAcc : ∀ j ≤ len, ∀ i < capacity, Int.natAbs (μ (dst+i) +
      ∑ q ∈ Finset.range j, if rank q=i then z q else 0) ≤ lim.word) :
    Meets lim P entry d [src,routes,len,dst] μ (selectorLowPrivateScatterTime len) (fun _ mem =>
      (∀ i < capacity, mem (dst+i) = μ (dst+i) +
        ∑ q ∈ Finset.range len, if rank q=i then z q else 0) ∧
      SameOutside μ mem dst capacity) := by
  classical
  apply Meets.of_body he
  let Inv (j : ℕ) (mem : ℕ → ℤ) :=
    (∀ i < capacity, mem (dst+i) = μ (dst+i) +
        ∑ q ∈ Finset.range j, if rank q=i then z q else 0) ∧
      SameOutside μ mem dst capacity
  have hLen : (len : ℤ) ≤ lim.word := by omega
  unfold selectorLowPrivateScatterBody selectorLowPrivateScatterTime
  refine Ends.next (60*len+10) (Ends.forScratch [] Inv len 50
    ⟨by simp,SameOn.refl⟩ ?_ ?_ (by intros; light_side)
    (by decide) (by simp) hLen ?_) ?_
  · intro j loc mem hj hInv
    obtain ⟨hWritten,hKeep⟩ := hInv
    obtain ⟨hr,hRank,hVal,hZ⟩ := hread j hj
    have hRouteVal : mem ((routes : ℤ)+(j : ℤ)).toNat = (rank j : ℤ) := by
      rw [show ((routes : ℤ)+(j : ℤ)).toNat = routes+j by omega]
      rw [hKeep _ (by unfold Outside Apart at *; omega),hRank]
    have hSourceVal : mem ((src : ℤ)+(j : ℤ)).toNat = z j := by
      rw [show ((src : ℤ)+(j : ℤ)).toNat = src+j by omega]
      rw [hKeep _ (by unfold Outside Apart at *; omega),hVal]
    have hOld := hAcc j (by omega) (rank j) hr
    have hNew := hAcc (j+1) (by omega) (rank j) hr
    rw [Finset.sum_range_succ,if_pos rfl,← add_assoc,← hWritten _ hr] at hNew
    rw [← hWritten _ hr] at hOld
    have hRouteNat : mem (routes+j) = (rank j : ℤ) := by
      rw [← show ((routes : ℤ)+(j : ℤ)).toNat = routes+j by omega,hRouteVal]
    have hSourceNat : mem (src+j) = z j := by
      rw [← show ((src : ℤ)+(j : ℤ)).toNat = src+j by omega,hSourceVal]
    have hAddr : ((dst : ℤ)+(rank j : ℤ)).toNat = dst+rank j := by omega
    light_store (dst+rank j) (mem (dst+rank j)+z j) using hRouteVal,hRouteNat,hSourceVal,hSourceNat,hAddr
    refine ⟨?_,?_⟩
    · intro i hi
      dsimp only
      rw [Finset.sum_range_succ]
      by_cases h : rank j=i
      · subst i
        rw [Function.update_self,if_pos rfl,hWritten _ hi,add_assoc]
      · rw [Function.update_of_ne (by omega),hWritten _ hi,if_neg h,add_zero]
    · exact hKeep.write (by unfold Outside; omega) _
  · intro loc mem h
    exact Ends.setTo 0 h (by light_side) (by light_time)
  · simp only [Expr.cost]
    omega
  · light_time

end APSPResearch

end

/-! ### merged from `SelectorLowPrivateScatterRoutes` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- A rare first letter sets a new high channel bit, a common constant
sets neither field, and a common linear letter increments the degree. -/
def selectorLowPrivateRouteOffset (stride : ℕ) : (m : ℕ) → (Fin m → Option Bool) → ℕ
  | 0, _ => 0
  | m+1, word => selectorLowPrivateRouteOffset stride m (Fin.tail word) +
      match word 0 with
      | none => 2^m*stride
      | some false => 0
      | some true => 1

theorem selectorLowPrivateRouteOffset_cons (stride : ℕ) {m : ℕ}
    (a : Option Bool) (word : Fin m → Option Bool) :
    selectorLowPrivateRouteOffset stride (m+1) (Fin.cons a word) =
      selectorLowPrivateRouteOffset stride m word +
        match a with
        | none => 2^m*stride
        | some false => 0
        | some true => 1 := by
  simp [selectorLowPrivateRouteOffset]

def selectorLowPrivateChannelRank {m : ℕ} (rare : Fin m → Bool) : Fin (2^m) :=
  selectorLowWordRank 2 m (fun i => if rare i then 1 else 0)

theorem selectorLowPrivateRouteOffset_eq (stride m : ℕ) (word : Fin m → Option Bool) :
    selectorLowPrivateRouteOffset stride m word =
      (selectorLowPrivateChannelRank (selectorLowPrivateChannelDegree word).1).val*stride +
      (selectorLowPrivateChannelDegree word).2 := by
  classical
  induction m with
  | zero =>
    simp [selectorLowPrivateRouteOffset,selectorLowPrivateChannelRank,selectorLowPrivateChannelDegree]
  | succ m ih =>
    rw [← Fin.cons_self_tail word,selectorLowPrivateRouteOffset_cons,ih]
    have he (a : Option Bool) (w : Fin m → Option Bool) :
        (fun i : Fin (m+1) => if (Fin.cons (α := fun _ => Option Bool) a w i).isNone then (1 : Fin 2) else 0) =
          Fin.cons (if a.isNone then 1 else 0)
            (fun i : Fin m => if (w i).isNone then (1 : Fin 2) else 0) := by
      funext i
      exact Fin.cases (by simp) (fun j => by simp) i
    have hd (a : Option Bool) (w : Fin m → Option Bool) :
        (selectorLowPrivateChannelDegree (Fin.cons a w)).2 =
          (selectorLowPrivateChannelDegree w).2 + if a = some true then 1 else 0 := by
      unfold selectorLowPrivateChannelDegree
      have hLeft : (∑ i : Fin (m+1), if Fin.cons (α := fun _ => Option Bool) a w i = some true then 1 else 0 : ℕ) =
          (Finset.univ.filter fun i : Fin (m+1) => Fin.cons (α := fun _ => Option Bool) a w i = some true).card := by simp
      have hRight : (∑ i : Fin m, if w i = some true then 1 else 0 : ℕ) =
          (Finset.univ.filter fun i : Fin m => w i = some true).card := by simp
      dsimp only
      rw [← hLeft, ← hRight, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      omega
    rw [hd]
    unfold selectorLowPrivateChannelRank
    change _ = (selectorLowWordRank 2 (m+1)
      (fun i => if (Fin.cons (α := fun _ => Option Bool) (word 0) (Fin.tail word) i).isNone then 1 else 0)).val*stride + _
    rw [he,selectorLowWordRank_cons]
    cases h : word 0 with
    | none => simp [selectorLowPrivateChannelDegree]; ring
    | some b => cases b <;> simp [selectorLowPrivateChannelDegree,add_assoc]

theorem selectorLowPrivateRouteOffset_lt {stride m : ℕ} (hm : m < stride)
    (word : Fin m → Option Bool) :
    selectorLowPrivateRouteOffset stride m word < 2^m*stride := by
  rw [selectorLowPrivateRouteOffset_eq]
  have hd := selectorLowPrivateChannelDegree_bound word
  calc
    _ < (selectorLowPrivateChannelRank (selectorLowPrivateChannelDegree word).1).val *
        stride + stride := Nat.add_lt_add_left (hd.trans_lt hm) _
    _ = ((selectorLowPrivateChannelRank (selectorLowPrivateChannelDegree word).1).val+1) *
        stride := by rw [Nat.add_mul,one_mul]
    _ ≤ 2^m*stride := Nat.mul_le_mul_right _ (Fin.isLt _)

theorem selectorLowPrivateChannelRank_injective {m : ℕ} :
    Function.Injective (@selectorLowPrivateChannelRank m) := by
  intro a b he
  have hp := (selectorLowWordRank 2 m).injective he
  funext i
  have hi := congrFun hp i
  cases ha : a i <;> cases hb : b i <;> simp_all

theorem selectorLowPrivateRouteOffset_fiber {stride m : ℕ} (hm : m < stride)
    (word : Fin m → Option Bool) (channel : Fin m → Bool) (degree : ℕ)
    (hd : degree < stride) :
    selectorLowPrivateRouteOffset stride m word =
      (selectorLowPrivateChannelRank channel).val*stride+degree ↔
      selectorLowPrivateChannelDegree word = (channel,degree) := by
  rw [selectorLowPrivateRouteOffset_eq]
  constructor
  · intro h
    have hz : 0 < stride := by omega
    have hw := (selectorLowPrivateChannelDegree_bound word).trans_lt hm
    have hr := congrArg (fun n => n / stride) h
    have hdeg := congrArg (fun n => n % stride) h
    simp only [Nat.add_comm (_ * stride), Nat.add_mul_div_right _ _ hz,
      Nat.div_eq_of_lt hw, Nat.div_eq_of_lt hd, zero_add] at hr
    simp only [Nat.add_comm (_ * stride), Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt hd] at hdeg
    exact Prod.ext (selectorLowPrivateChannelRank_injective (Fin.ext hr)) hdeg
  · intro h
    simp [h]

/-- Build the next routing layer in three contiguous slabs. ABI
`[src,dst,count,channelBit]`. A full table can start at the one zero offset
and alternate disjoint work buffers. -/
def selectorLowPrivateRouteLayerBody : Stmt :=
  .for 4 (v 2) (
    .store (v 1 +' v 4) (M (v 0 +' v 4) +' v 3) ;;
    .store (v 1 +' v 2 +' v 4) (M (v 0 +' v 4)) ;;
    .store (v 1 +' v 2 +' v 2 +' v 4) (M (v 0 +' v 4) +' k 1)) ;;
  .set 0 (k 0)

def selectorLowPrivateRouteLayerTime (count : ℕ) : ℕ := 120*count+20

theorem selectorLowPrivateRouteLayer_meets
    {lim : Limits} {P : Program} {d entry src dst count channelBit : ℕ} {μ : ℕ → ℤ}
    (value : ℕ → ℕ)
    (he : P[entry]? = some selectorLowPrivateRouteLayerBody)
    (hspace : (lim.space : ℤ) ≤ lim.word) (hone : (1 : ℤ) ≤ lim.word)
    (hSrc : src+count ≤ lim.space) (hDst : dst+3*count ≤ lim.space)
    (hSep : Apart src count dst (3*count))
    (hRead : ∀ j < count, μ (src+j) = (value j : ℤ) ∧
      (value j : ℤ)+channelBit ≤ lim.word ∧ (value j : ℤ)+1 ≤ lim.word) :
    Meets lim P entry d [src,dst,count,channelBit] μ (selectorLowPrivateRouteLayerTime count)
      (fun _ mem => (∀ j < count,
        mem (dst+j) = (value j : ℤ)+channelBit ∧
        mem (dst+count+j) = (value j : ℤ) ∧
        mem (dst+2*count+j) = (value j : ℤ)+1) ∧
        SameOutside μ mem dst (3*count)) := by
  apply Meets.of_body he
  let Inv (j : ℕ) (mem : ℕ → ℤ) :=
    (∀ i < j, mem (dst+i) = (value i : ℤ)+channelBit ∧
        mem (dst+count+i) = (value i : ℤ) ∧
        mem (dst+2*count+i) = (value i : ℤ)+1) ∧
    SameOutside μ mem dst (3*count)
  have hCount : (count : ℤ) ≤ lim.word := by omega
  unfold selectorLowPrivateRouteLayerBody selectorLowPrivateRouteLayerTime
  refine Ends.next (120*count+10) (Ends.forScratch [] Inv count 110
    ⟨by simp,SameOn.refl⟩ ?_ ?_ (by intros; light_side)
    (by simp) (by simp) hCount ?_) ?_
  · intro j loc mem hj hInv
    obtain ⟨hWritten,hFrame⟩ := hInv
    obtain ⟨hValue,hValueBit,hValueOne⟩ := hRead j hj
    have hHere : mem (src+j) = (value j : ℤ) := by
      rw [hFrame _ (by unfold Outside Apart at *; omega),hValue]
    have hHereZ : mem ((src : ℤ)+(j : ℤ)).toNat = (value j : ℤ) := by
      rw [show ((src : ℤ)+(j : ℤ)).toNat = src+j by omega,hHere]
    light_store (dst+j) ((value j : ℤ)+channelBit) using hHere,hHereZ,Nat.cast_add
    light_store (dst+count+j) (value j : ℤ) using hHere,hHereZ,Nat.cast_add,Function.update_of_ne (show src+j ≠ dst+j by unfold Apart at hSep; omega)
    light_store (dst+2*count+j) ((value j : ℤ)+1) using hHere,hHereZ,Nat.cast_add,Function.update_of_ne (show src+j ≠ dst+j by unfold Apart at hSep; omega),Function.update_of_ne (show src+j ≠ dst+count+j by unfold Apart at hSep; omega)
    refine ⟨?_,?_⟩
    · intro i hi
      dsimp only
      by_cases hij : i = j
      · subst i
        simp [Function.update_of_ne (show dst+j ≠ dst+count+j by omega),
          Function.update_of_ne (show dst+j ≠ dst+2*count+j by omega),
          Function.update_of_ne (show dst+count+j ≠ dst+2*count+j by omega)]
      · have hi' : i<j := by omega
        obtain ⟨h1,h2,h3⟩ := hWritten i hi'
        constructor
        · rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega),
            Function.update_of_ne (by omega),h1]
        constructor
        · rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega),
            Function.update_of_ne (by omega),h2]
        · rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega),
            Function.update_of_ne (by omega),h3]
    · exact ((hFrame.write (by unfold Outside; omega) _).write
        (by unfold Outside; omega) _).write (by unfold Outside; omega) _
  · intro loc mem h
    exact Ends.setTo 0 h (by light_side) (by light_time)
  · simp only [Expr.cost]
    omega
  · light_time

theorem selectorLowPrivateRouteLayersTime_le (M : ℕ) :
    ∑ m ∈ Finset.range M, selectorLowPrivateRouteLayerTime (3^m) ≤ 70*3^M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ,pow_succ]
    have hp : 1 ≤ 3^M := Nat.one_le_pow _ _ (by decide)
    change (∑ m ∈ Finset.range M, selectorLowPrivateRouteLayerTime (3^m)) + (120*3^M+20) ≤ 70*(3^M*3)
    omega

/-- Address of a transformed cell after removing the empty base-four
prefix from the last transform layer. -/
def selectorLowPrivateLabelsAt (M : ℕ) (j : Fin (3^M)) : Fin M → Option Bool :=
  ((selectorLowPrivateMixedEquiv 0 M).symm (Fin.cast (by simp) j)).2

theorem selectorLowPrivateLabelsAt_cons (m : ℕ) (a : Option Bool) (j : Fin (3^m)) :
    selectorLowPrivateLabelsAt (m+1)
      ⟨selectorLowPrivateRow a * 3^m+j.val,by
        have ha := (selectorLowPrivateDigit a).isLt
        change selectorLowPrivateRow a < 3 at ha
        rw [pow_succ]
        calc
          _ < selectorLowPrivateRow a*3^m+3^m := Nat.add_lt_add_left j.isLt _
          _ = (selectorLowPrivateRow a+1)*3^m := by rw [Nat.add_mul,one_mul]
          _ ≤ 3^m*3 := by simpa only [Nat.mul_comm (3^m) 3] using Nat.mul_le_mul_right (3^m) (Nat.succ_le_of_lt ha)⟩ =
    Fin.cons a (selectorLowPrivateLabelsAt m j) := by
  let q := (selectorLowPrivateMixedEquiv 0 m).symm (Fin.cast (by simp) j)
  have hq : (selectorLowPrivateMixedRank q.1 q.2) = j.val := by
    rw [← selectorLowPrivateMixedEquiv_val]
    simp [q]
  have hv : (selectorLowPrivateMixedEquiv 0 (m+1) (q.1,Fin.cons a q.2)).val =
      selectorLowPrivateRow a*3^m+j.val := by
    rw [selectorLowPrivateMixedEquiv_val,selectorLowPrivateMixedRank_dst]
    simpa [selectorLowPrivateMixedRank] using congrArg (selectorLowPrivateRow a*3^m+·) hq
  unfold selectorLowPrivateLabelsAt
  have he : Fin.cast (by simp) (⟨selectorLowPrivateRow a*3^m+j.val,by
      have ha := (selectorLowPrivateDigit a).isLt
      change selectorLowPrivateRow a < 3 at ha
      rw [pow_succ]
      calc
        _ < selectorLowPrivateRow a*3^m+3^m := Nat.add_lt_add_left j.isLt _
        _ = (selectorLowPrivateRow a+1)*3^m := by rw [Nat.add_mul,one_mul]
        _ ≤ 3^m*3 := by simpa only [Nat.mul_comm (3^m) 3] using Nat.mul_le_mul_right (3^m) (Nat.succ_le_of_lt ha)⟩ : Fin (3^(m+1))) =
      selectorLowPrivateMixedEquiv 0 (m+1) (q.1,Fin.cons a q.2) := Fin.ext hv.symm
  rw [he,Equiv.symm_apply_apply]

/-- A bin of the private transform determines the channel-root coefficient
after multiplying by the scale of the shared opposite word. -/
theorem selectorLowPrivateChannelRoot_eq_bin {M k stride : ℕ}
    (right : Bool) (raw : AlignedRawHalf M k → ℤ) (outer : LowRunOuterLetters k)
    (channel : Finset (LowRunSite M)) (hm : M < stride)
    {degree : ℕ} (hd : degree < stride) (z : ℕ → ℤ)
    (hz : ∀ j : Fin (3^M), z j.val =
      lowWindowForward (fun _ => selectorLowPrivateBasis)
        (fun normal => raw (lowRunJoinOuter (normal,lowRunPrivateOpposite right channel) outer))
        (selectorLowPrivateLabelsAt M j)) :
    let rare := fun i : Fin M => decide ((if right then Sum.inr i else Sum.inl i) ∈ channel)
    let rank (j : ℕ) := if h : j < 3^M then
      selectorLowPrivateRouteOffset stride M (selectorLowPrivateLabelsAt M ⟨j,h⟩) else 0
    let offset := (selectorLowPrivateChannelRank rare).val*stride+degree
    (lowRunChannelRoot right raw channel outer).coeff degree =
      (2 : ℤ)^((Finset.univ : Finset (Fin M)).filter
        (fun i => (if right then Sum.inl i else Sum.inr i) ∉ channel)).card *
      ∑ q ∈ Finset.range (3^M), if rank q = offset then z q else 0 := by
  classical
  intro rare rank offset
  rw [selectorLowChannelRoot_scatter_coeff]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  rw [show rank j.val = selectorLowPrivateRouteOffset stride M (selectorLowPrivateLabelsAt M j)
    by simp [rank]]
  dsimp only [offset]
  have hf := selectorLowPrivateRouteOffset_fiber hm (selectorLowPrivateLabelsAt M j) rare degree hd
  by_cases hcj : selectorLowPrivateChannelDegree (selectorLowPrivateLabelsAt M j) = (rare,degree)
  · rw [if_pos (hf.mpr hcj),hz]
    exact if_pos hcj
  · rw [if_neg (fun h => hcj (hf.mp h))]
    exact if_neg hcj


/-- A scatter with authenticated route offsets yields the requested
channel-root coefficient for every channel with the fixed opposite word. -/
theorem selectorLowPrivateScatter_coeff_meets
    {lim : Limits} {P : Program} {d entry src routes dst M k stride : ℕ} {μ : ℕ → ℤ}
    (right : Bool) (raw : AlignedRawHalf M k → ℤ) (outer : LowRunOuterLetters k)
    (channel : Finset (LowRunSite M))
    (he : P[entry]? = some selectorLowPrivateScatterBody)
    (hm : M < stride)
    (hspace : (lim.space : ℤ) ≤ lim.word)
    (hSrc : src+3^M ≤ lim.space) (hRoute : routes+3^M ≤ lim.space)
    (hDst : dst+2^M*stride ≤ lim.space)
    (hSep : Apart src (3^M) dst (2^M*stride))
    (hRouteSep : Apart routes (3^M) dst (2^M*stride))
    (z : ℕ → ℤ)
    (hread : ∀ j : Fin (3^M), μ (routes+j.val) =
      selectorLowPrivateRouteOffset stride M (selectorLowPrivateLabelsAt M j) ∧
      μ (src+j.val) = z j.val ∧ Int.natAbs (z j.val) ≤ lim.word)
    (hz : ∀ j : Fin (3^M), z j.val =
      lowWindowForward (fun _ => selectorLowPrivateBasis)
        (fun normal => raw (lowRunJoinOuter (normal,lowRunPrivateOpposite right channel) outer))
        (selectorLowPrivateLabelsAt M j))
    (hzero : ∀ i < 2^M*stride, μ (dst+i) = 0)
    (hAcc : ∀ j ≤ 3^M, ∀ i < 2^M*stride, Int.natAbs
      (∑ q ∈ Finset.range j, if (if h : q < 3^M then
        selectorLowPrivateRouteOffset stride M (selectorLowPrivateLabelsAt M ⟨q,h⟩) else 0)=i
        then z q else 0) ≤ lim.word) :
    Meets lim P entry d [src,routes,((3^M : ℕ) : ℤ),dst] μ (selectorLowPrivateScatterTime (3^M))
      (fun _ mem => (∀ degree < stride,
        let normalRare := fun i : Fin M => decide ((if right then Sum.inr i else Sum.inl i) ∈ channel)
        (lowRunChannelRoot right raw channel outer).coeff degree =
        (2 : ℤ)^((Finset.univ : Finset (Fin M)).filter
          (fun i => (if right then Sum.inl i else Sum.inr i) ∉ channel)).card *
        mem (dst+(selectorLowPrivateChannelRank normalRare).val*stride+degree)) ∧
      SameOutside μ mem dst (2^M*stride)) := by
  classical
  let rank (j : ℕ) := if h : j < 3^M then
    selectorLowPrivateRouteOffset stride M (selectorLowPrivateLabelsAt M ⟨j,h⟩) else 0
  have hr (j : ℕ) (hj : j < 3^M) :
      rank j < 2^M*stride ∧ μ (routes+j) = (rank j : ℤ) ∧
      μ (src+j) = z j ∧ Int.natAbs (z j) ≤ lim.word := by
    simpa [rank,hj] using And.intro
      (selectorLowPrivateRouteOffset_lt hm (selectorLowPrivateLabelsAt M ⟨j,hj⟩)) (hread ⟨j,hj⟩)
  have hc (j : ℕ) (hj : j ≤ 3^M) (i : ℕ) (hi : i < 2^M*stride) :
      Int.natAbs (μ (dst+i) + ∑ q ∈ Finset.range j, if rank q=i then z q else 0) ≤ lim.word := by
    simpa [hzero i hi,rank] using hAcc j hj i hi
  refine (selectorLowPrivateScatter_meets rank z he hspace hSrc hRoute hDst hSep hRouteSep
    hr hc).mono le_rfl ?_
  intro _ mem h
  refine ⟨?_,h.2⟩
  intro degree hd rare
  let offset := (selectorLowPrivateChannelRank rare).val*stride+degree
  have ho : offset < 2^M*stride := by
    calc
      offset < (selectorLowPrivateChannelRank rare).val*stride+stride :=
        Nat.add_lt_add_left hd _
      _ = ((selectorLowPrivateChannelRank rare).val+1)*stride := by rw [Nat.add_mul,one_mul]
      _ ≤ 2^M*stride := Nat.mul_le_mul_right _ (Fin.isLt _)
  rw [selectorLowPrivateChannelRoot_eq_bin right raw outer channel hm hd z hz]
  have hmem : mem (dst+offset) = ∑ q ∈ Finset.range (3^M), if rank q=offset then z q else 0 := by
    simpa [hzero offset ho] using h.1 offset ho
  rw [show dst+(selectorLowPrivateChannelRank rare).val*stride+degree = dst+offset by
    simp [offset,add_assoc],hmem]

end APSPResearch

end

/-! ### merged from `SelectorLowPrivateRouteDriver` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Build the full route column from a single zero. Arguments are the two
work buffers, transform dimension, and channel stride. Returns the live base. -/
def selectorLowPrivateRouteDriverBody (pLayer : ℕ) : Stmt :=
  .store (v 0) (k 0) ;;
  .set 4 (k 1) ;;
  .set 5 (v 3) ;;
  .while (k 0 <' v 2)
    (.call pLayer [v 0,v 1,v 4,v 5] 7 ;;
     .set 6 (v 0) ;;
     .set 0 (v 1) ;;
     .set 1 (v 6) ;;
     .set 2 (v 2 -' k 1) ;;
     .set 4 (k 3 *' v 4) ;;
     .set 5 (k 2 *' v 5))

def selectorLowPrivateRouteDriverTime (dim : ℕ) : ℕ :=
  (∑ j ∈ Finset.range dim, (selectorLowPrivateRouteLayerTime (3^j)+60))+35

theorem selectorLowPrivateRouteDriverTime_le (dim : ℕ) :
    selectorLowPrivateRouteDriverTime dim ≤ 130*3^dim := by
  have h := selectorLowPrivateRouteLayersTime_le dim
  have hd : dim+1 ≤ 3^dim := by
    clear h
    induction dim with
    | zero => decide
    | succ _ ih => rw [pow_succ]; omega
  unfold selectorLowPrivateRouteDriverTime
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const,Finset.card_range,Nat.nsmul_eq_mul]
  omega

private def RouteLoaded (stride j base : ℕ) (mem : ℕ → ℤ) : Prop :=
  ∀ x : Fin (3^j), mem (base+x.val) =
    selectorLowPrivateRouteOffset stride j (selectorLowPrivateLabelsAt j x)

private theorem routeLoaded_step {stride j base : ℕ} {mem : ℕ → ℤ}
    (hOut : ∀ i : Fin (3^j),
      let n := (selectorLowPrivateRouteOffset stride j (selectorLowPrivateLabelsAt j i) : ℤ)
      mem (base+i.val) = n+(2^j*stride : ℕ) ∧
      mem (base+3^j+i.val) = n ∧ mem (base+2*3^j+i.val) = n+1) :
    RouteLoaded stride (j+1) base mem := by
  intro x
  have hpos : 0 < 3^j := by positivity
  have hq : x.val / 3^j < 3 := by
    rw [Nat.div_lt_iff_lt_mul hpos, Nat.mul_comm 3]
    simpa only [pow_succ] using x.isLt
  let q : Fin 3 := ⟨x.val / 3^j,hq⟩
  let r : Fin (3^j) := ⟨x.val % 3^j,Nat.mod_lt _ hpos⟩
  let a := selectorLowPrivateDigit.symm q
  have haq : selectorLowPrivateRow a = q.val :=
    congrArg Fin.val (selectorLowPrivateDigit.apply_symm_apply q)
  have hx : x.val = selectorLowPrivateRow a*3^j+r.val := by
    rw [haq]
    simpa [q,r,Nat.add_comm,Nat.mul_comm] using (Nat.mod_add_div x.val (3^j)).symm
  have hl : selectorLowPrivateLabelsAt (j+1) x =
      Fin.cons a (selectorLowPrivateLabelsAt j r) := by
    have hh := selectorLowPrivateLabelsAt_cons j a r
    convert hh using 2
    exact Fin.ext hx
  rw [hx,hl,selectorLowPrivateRouteOffset_cons]
  have hh := hOut r
  dsimp only at hh
  cases ha : a with
  | none => simpa [ha,selectorLowPrivateRow,Nat.cast_add,add_assoc] using hh.1
  | some b =>
    cases b
    · simpa [ha,selectorLowPrivateRow,add_assoc] using hh.2.1
    · simpa [ha,selectorLowPrivateRow,Nat.cast_add,add_assoc] using hh.2.2

theorem selectorLowPrivateRouteDriver_meets {lim : Limits} {P : Program}
    {d entry pLayer src dst dim stride : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some (selectorLowPrivateRouteDriverBody pLayer))
    (hLayer : P[pLayer]? = some selectorLowPrivateRouteLayerBody)
    (hDepth : d < lim.depth)
    (hSrc : src+3^dim ≤ lim.space) (hDst : dst+3^dim ≤ lim.space)
    (hSep : Apart src (3^dim) dst (3^dim))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (3 : ℤ) ≤ lim.word)
    (hStride : dim < stride)
    (hBound : ((2^dim*stride : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P entry d [src,dst,dim,stride] μ (selectorLowPrivateRouteDriverTime dim)
      (fun ret out => ret = ((selectorLowPrivateBuffers src dst dim).1 : ℤ) ∧
        (∀ x : Fin (3^dim), out ((selectorLowPrivateBuffers src dst dim).1+x.val) =
          selectorLowPrivateRouteOffset stride dim (selectorLowPrivateLabelsAt dim x)) ∧
        ∀ z, Outside src (3^dim) z → Outside dst (3^dim) z → out z = μ z) := by
  let pair := selectorLowPrivateBuffers src dst
  let args (j : ℕ) (tmp ret : ℤ) : List ℤ :=
    [(pair j).1,(pair j).2,(dim-j : ℕ),stride,((3^j : ℕ) : ℤ),
      ((2^j*stride : ℕ) : ℤ),tmp,ret]
  let Inv (j : ℕ) (σ : State) := ∃ (tmp ret : ℤ) (mem : ℕ → ℤ),
    σ = ⟨frame (args j tmp ret),mem⟩ ∧ RouteLoaded stride j (pair j).1 mem ∧
      ∀ z, Outside src (3^dim) z → Outside dst (3^dim) z → mem z = μ z
  let cost (j : ℕ) := selectorLowPrivateRouteLayerTime (3^j)+55
  let body :=
    .call pLayer [v 0,v 1,v 4,v 5] 7 ;;
     .set 6 (v 0) ;;
     .set 0 (v 1) ;;
     .set 1 (v 6) ;;
     .set 2 (v 2 -' k 1) ;;
     .set 4 (k 3 *' v 4) ;;
     .set 5 (k 2 *' v 5)
  have hGeom (j : ℕ) : (pair j).1+3^dim ≤ lim.space ∧ (pair j).2+3^dim ≤ lim.space ∧
      Apart (pair j).1 (3^dim) (pair j).2 (3^dim) := by
    rcases selectorLowPrivateBuffers_cases src dst j with hp | hp
    · change pair j = (src,dst) at hp
      rw [hp]
      exact ⟨hSrc,hDst,hSep⟩
    · change pair j = (dst,src) at hp
      rw [hp]
      exact ⟨hDst,hSrc,by unfold Apart at *; omega⟩
  have hBin (j : ℕ) (hj : j ≤ dim) : ((2^j*stride : ℕ) : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr (Nat.mul_le_mul_right stride (Nat.pow_le_pow_right (by decide) hj))).trans hBound
  have hSize (j : ℕ) (hj : j ≤ dim) : (3^j : ℕ) ≤ 3^dim :=
    Nat.pow_le_pow_right (by decide) hj
  have hTime : 35 ≤ selectorLowPrivateRouteDriverTime dim := by
    unfold selectorLowPrivateRouteDriverTime
    omega
  have hS : 0 < (3^dim : ℕ) := by positivity
  have hStrideWord : (stride : ℤ) ≤ lim.word := by
    simpa using hBin 0 (Nat.zero_le _)
  have hd : (dim : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorLowPrivateRouteDriverBody
  light_store src (0 : ℤ)
  light_set (1 : ℤ)
  light_set (stride : ℤ)
  have hRun : Ends lim P d (.while (k 0 <' v 2) body)
      ⟨frame [src,dst,dim,stride,1,stride],Function.update μ src 0⟩
      (selectorLowPrivateRouteDriverTime dim-20) (Inv dim) := by
    refine (Ends.while (Q := Inv dim) Inv dim cost ?_ ?_ ?_).mono ?_ (fun _ h => h)
    · refine ⟨0,0,Function.update μ src 0,?_,?_,?_⟩
      · rw [show args 0 0 0 = ([src,dst,dim,stride,1,stride] : List ℤ) ++ [0,0] by
          simp [args,pair,selectorLowPrivateBuffers]]
        exact congrArg (fun loc => State.mk loc (Function.update μ src 0))
          (frame_append_zeros [src,dst,dim,stride,1,stride] 2).symm
      · intro x
        simp [pair,selectorLowPrivateBuffers,selectorLowPrivateRouteOffset]
      · intro z hz _
        rw [Function.update_of_ne (show z ≠ src by unfold Outside at hz; omega)]
    · intro j σ hj hInv
      obtain ⟨tmp,ret,mem,rfl,hI,hFrame⟩ := hInv
      let value (i : ℕ) := if h : i < 3^j then selectorLowPrivateRouteOffset stride j
        (selectorLowPrivateLabelsAt j ⟨i,h⟩) else 0
      have hG := hGeom j
      have hs := hSize j (by omega)
      have ht := hSize (j+1) (by omega)
      have hTriple : 3*3^j = (3^(j+1) : ℕ) := by rw [pow_succ,Nat.mul_comm]
      have hDouble : (2 : ℤ)*((2^j*stride : ℕ) : ℤ) = ((2^(j+1)*stride : ℕ) : ℤ) := by
        push_cast
        rw [pow_succ]
        ring
      have hPowNonneg : 0 ≤ (3 : ℤ)^j := by positivity
      have hStepWord : (3 : ℤ)^(j+1) ≤ lim.word := by
        have : ((3^(j+1) : ℕ) : ℤ) ≤ lim.word := by omega
        exact_mod_cast this
      have hMulWord : 3*(3 : ℤ)^j ≤ lim.word := by rw [mul_comm,← pow_succ]; exact hStepWord
      have hMul : (3 : ℤ)*((3^j : ℕ) : ℤ) = ((3^(j+1) : ℕ) : ℤ) := by
        push_cast
        rw [pow_succ,mul_comm]
      have hb := hBin j (by omega)
      have hb' := hBin (j+1) (by omega)
      have hLeft : 0 < dim-j := by omega
      have hMinus : ((dim-j : ℕ) : ℤ)-1 = ((dim-(j+1) : ℕ) : ℤ) := by omega
      have hSource : (pair j).1+3^j ≤ lim.space := by omega
      have hTarget : (pair j).2+3*3^j ≤ lim.space := by omega
      have hApart : Apart (pair j).1 (3^j) (pair j).2 (3*3^j) := by
        have := hG.2.2
        unfold Apart at *
        omega
      have hRead (i : ℕ) (hi : i<3^j) : mem ((pair j).1+i) = (value i : ℤ) ∧
          (value i : ℤ)+(2^j*stride : ℕ) ≤ lim.word ∧ (value i : ℤ)+1 ≤ lim.word := by
        have hi' := selectorLowPrivateRouteOffset_lt (by omega : j < stride)
          (selectorLowPrivateLabelsAt j ⟨i,hi⟩)
        have hv : (value i : ℤ) < ((2^j*stride : ℕ) : ℤ) := by
          exact_mod_cast (show value i < 2^j*stride by simpa [value,hi] using hi')
        have h2 : (2* (2^j*stride : ℕ) : ℕ) = 2^(j+1)*stride := by rw [pow_succ]; ring
        have hw : 2*((2^j*stride : ℕ) : ℤ) ≤ lim.word := by
          exact_mod_cast (show ((2*(2^j*stride) : ℕ) : ℤ) ≤ lim.word by rwa [h2])
        exact ⟨by simpa [value,hi] using hI ⟨i,hi⟩,by omega,by omega⟩
      have hCall := selectorLowPrivateRouteLayer_meets (d := d+1) value hLayer hSpace
        (by omega) hSource hTarget hApart hRead
      refine ⟨by light_side [args],by light_side [args],?_⟩
      unfold body
      light_call hCall using args,cost with ret' out hOut
      have hRemain : cost j = selectorLowPrivateRouteLayerTime (3^j)+55 := rfl
      light_set ((pair j).1 : ℤ) using args
      light_set ((pair j).2 : ℤ) using args
      light_set ((pair j).1 : ℤ) using args
      light_set (((dim-(j+1) : ℕ) : ℤ)) using args,hMinus
      light_set (((3^(j+1) : ℕ) : ℤ)) using args,hMul
      have hBinNonneg : 0 ≤ (2 : ℤ)^j * (stride : ℤ) := by positivity
      have hBinEq : 2*((2 : ℤ)^j*(stride : ℤ)) = (2 : ℤ)^(j+1)*(stride : ℤ) := by rw [pow_succ]; ring
      have hBinMul : 2*((2 : ℤ)^j*(stride : ℤ)) ≤ lim.word := by
        rw [hBinEq]
        exact_mod_cast hb'
      refine Ends.setTo (((2^(j+1)*stride : ℕ) : ℤ)) ?_
        (by light_side [args,hDouble,hBinEq]) (by light_time [cost])
      refine ⟨(pair j).1,ret',out,?_,?_,?_⟩
      · simp [args,pair,selectorLowPrivateBuffers,setLocal]
      · change RouteLoaded stride (j+1) (pair j).2 out
        apply routeLoaded_step
        intro i
        simpa only [value,dif_pos i.isLt] using hOut.1 i.val i.isLt
      · intro z hZ1 hZ2
        have hz : Outside (pair j).2 (3*3^j) z := by
          rcases selectorLowPrivateBuffers_cases src dst j with hp | hp
          · change pair j = (src,dst) at hp
            rw [hp]
            unfold Outside at *
            omega
          · change pair j = (dst,src) at hp
            rw [hp]
            unfold Outside at *
            omega
        exact (hOut.2 z hz).trans (hFrame z hZ1 hZ2)
    · intro σ hInv
      obtain ⟨tmp,ret,mem,rfl,hI,hFrame⟩ := hInv
      exact ⟨by light_side [args],by light_side [args],⟨tmp,ret,mem,rfl,hI,hFrame⟩⟩
    · unfold selectorLowPrivateRouteDriverTime
      simp only [Cond.cost,Expr.cost]
      have hEach : ∑ j ∈ Finset.range dim, (1+1+1+1+cost j) ≤
          ∑ j ∈ Finset.range dim, (selectorLowPrivateRouteLayerTime (3^j)+60) := by
        apply Finset.sum_le_sum
        intro j _
        dsimp [cost]
        omega
      omega
  refine hRun.mono (by simp only [Expr.cost]; omega) ?_
  intro σ hInv
  obtain ⟨tmp,ret,mem,rfl,hI,hFrame⟩ := hInv
  exact ⟨rfl,hI,hFrame⟩

end APSPResearch

end

/-! ### merged from `SelectorLowPrivateChannelRAM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Fill the private input, transform it, clear the channel coefficients,
then scatter the returned transform buffer to the channel/degree table. -/
def selectorLowPrivateChannelBody (pInput pFill pScatter : ℕ) : Stmt :=
  .call pInput [v 0,v 1,v 2,v 3,v 4,v 5] 9 ;;
  .call pFill [v 8,v 7,k 0] 10 ;;
  .call pScatter [v 9,v 6,v 11,v 7] 0

def selectorLowPrivateChannelTime (dim fuel capacity : ℕ) : ℕ :=
  selectorLowPrivateInputTime dim fuel+oracleOneFillTime capacity+
    selectorLowPrivateScatterTime (3^dim)+65

/-- The three verified passes produce exactly the sums for the supplied
route column. All materialization takes place in the declared output and
scratch arrays. -/
theorem selectorLowPrivateChannel_meets {lim : Limits} {P : Program}
    {d entry pInput pFill pScatter descriptors src dst powers dim routes target capacity fuel fr : ℕ}
    {μ : ℕ → ℤ} (rank : ℕ → ℕ) (z : ℕ → ℤ)
    (he : P[entry]? = some (selectorLowPrivateChannelBody pInput pFill pScatter))
    (hFill : P[pFill]? = some oracleOneFillBody)
    (hScatter : P[pScatter]? = some selectorLowPrivateScatterBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSrc : src+4^dim ≤ lim.space) (hDst : dst+4^dim ≤ lim.space)
    (hPow : powers+dim ≤ lim.space) (hDesc : descriptors ≤ lim.space)
    (hRoute : routes+3^dim ≤ lim.space) (hTarget : target+capacity ≤ lim.space)
    (hST : Apart src (4^dim) target capacity) (hDT : Apart dst (4^dim) target capacity)
    (hRT : Apart routes (3^dim) target capacity)
    (hRouteData : ∀ j < 3^dim, rank j < capacity ∧ μ (routes+j) = (rank j : ℤ))
    (hWord : ∀ j < 3^dim, Int.natAbs (z j) ≤ lim.word)
    (hAcc : ∀ j ≤ 3^dim, ∀ i < capacity,
      Int.natAbs (∑ q ∈ Finset.range j, if rank q = i then z q else 0) ≤ lim.word)
    (hInput : Meets lim P pInput (d+1)
      [descriptors,src,dst,powers,dim,((4^dim : ℕ) : ℤ)] μ (selectorLowPrivateInputTime dim fuel)
      (fun ret out => ret = ((selectorLowPrivateBuffers src dst dim).1 : ℤ) ∧
        (∀ j < 3^dim, out ((selectorLowPrivateBuffers src dst dim).1+j) = z j) ∧
        (∀ j < 3^dim, out (routes+j) = μ (routes+j)) ∧
        ∀ i < fr, Outside src (4^dim) i → Outside dst (4^dim) i → Outside powers dim i → out i = μ i)) :
    Meets lim P entry d [descriptors,src,dst,powers,dim,((4^dim : ℕ) : ℤ),routes,target,capacity,0,0,
      ((3^dim : ℕ) : ℤ)] μ (selectorLowPrivateChannelTime dim fuel capacity)
      (fun _ out => (∀ i < capacity, out (target+i) =
        ∑ q ∈ Finset.range (3^dim), if rank q = i then z q else 0) ∧
        ∀ i < fr, Outside src (4^dim) i → Outside dst (4^dim) i → Outside powers dim i →
          Outside target capacity i → out i = μ i) := by
  let result := (selectorLowPrivateBuffers src dst dim).1
  have hVolume : 3^dim ≤ 4^dim := Nat.pow_le_pow_left (by decide) _
  have hResultFit : result+3^dim ≤ lim.space := by
    rcases selectorLowPrivateBuffers_cases src dst dim with h | h
    · change selectorLowPrivateBuffers src dst dim = (src,dst) at h
      rw [show result = src by simp [result,h]]
      exact (Nat.add_le_add_left hVolume _).trans hSrc
    · rw [show result = dst by simp [result,h]]
      exact (Nat.add_le_add_left hVolume _).trans hDst
  have hResultSep : Apart result (3^dim) target capacity := by
    rcases selectorLowPrivateBuffers_cases src dst dim with h | h
    · rw [show result = src by simp [result,h]]
      unfold Apart at hST ⊢
      omega
    · rw [show result = dst by simp [result,h]]
      unfold Apart at hDT ⊢
      omega
  have hRWord : (result : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr ((Nat.le_add_right ..).trans hResultFit)).trans hSpace
  have hSWord : (src : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr ((Nat.le_add_right ..).trans hSrc)).trans hSpace
  have hDWord : (dst : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr ((Nat.le_add_right ..).trans hDst)).trans hSpace
  have hDescW : (descriptors : ℤ) ≤ lim.word := by omega
  have hDimW : (dim : ℤ) ≤ lim.word := by omega
  have hPowW : (powers : ℤ) ≤ lim.word := by omega
  have hInputW : ((4^dim : ℕ) : ℤ) ≤ lim.word := by omega
  have hOutputW : ((3^dim : ℕ) : ℤ) ≤ lim.word := (Nat.cast_le.mpr hVolume).trans hInputW
  have hTWord : (target : ℤ) ≤ lim.word := by omega
  have hRouteW : (routes : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr ((Nat.le_add_right ..).trans hRoute)).trans hSpace
  have hCapWord : (capacity : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorLowPrivateChannelBody selectorLowPrivateChannelTime
  refine Ends.callToThen hInput ?_ (by light_side) hDepth (by light_time)
  rintro ptr mid ⟨hPtr,hValues,hRoutes,hKeep⟩
  change ptr = (result : ℤ) at hPtr
  subst ptr
  refine Ends.callToThen (oracleOneFill_meets (d := d+1) (μ := mid) (value := 0)
    hFill hSpace hTarget (by omega)) ?_ (by light_side) hDepth (by light_time)
  rintro ignored zeroed ⟨_,hZero,hZeroFrame⟩
  have hRead (j : ℕ) (hj : j < 3^dim) :
      rank j < capacity ∧ zeroed (routes+j) = (rank j : ℤ) ∧ zeroed (result+j) = z j ∧
        Int.natAbs (z j) ≤ lim.word := by
    refine ⟨(hRouteData j hj).1,?_,?_,hWord j hj⟩
    · rw [hZeroFrame _ (by unfold Apart at hRT; unfold Outside; omega),hRoutes j hj]
      exact (hRouteData j hj).2
    · rw [hZeroFrame _ (by unfold Apart at hResultSep; unfold Outside; omega)]
      exact hValues j hj
  have hAcc' (j : ℕ) (hj : j ≤ 3^dim) (i : ℕ) (hi : i < capacity) :
      Int.natAbs (zeroed (target+i) + ∑ q ∈ Finset.range j, if rank q = i then z q else 0) ≤ lim.word := by
    simpa only [hZero i hi,Nat.cast_zero,zero_add] using hAcc j hj i hi
  refine Ends.callTo (selectorLowPrivateScatter_meets (d := d+1) rank z
    hScatter hSpace hResultFit hRoute hTarget hResultSep hRT hRead hAcc') ?_
    (by light_side) hDepth (by light_time)
  intro ret out ⟨hOut,hFrame⟩
  dsimp only
  refine ⟨fun i hi => by rw [hOut i hi,hZero i hi,Nat.cast_zero,zero_add],?_⟩
  intro i hfr hs hd hp ht
  exact (hFrame i ht).trans ((hZeroFrame i ht).trans (hKeep i hfr hs hd hp))

theorem selectorLowPrivateLabelsAt_rank {M : ℕ} (j : Fin (3^M)) :
    (selectorLowWordRank 3 M (selectorLowPrivateDigit ∘ selectorLowPrivateLabelsAt M j)).val = j.val := by
  let e := selectorLowPrivateMixedEquiv 0 M
  let p := e.symm (Fin.cast (by simp) j)
  have hp : (e p).val = j.val := by simp [p]
  rw [selectorLowPrivateMixedEquiv_val] at hp
  simpa only [selectorLowPrivateLabelsAt,p,selectorLowPrivateMixedRank,
    selectorLowWordRank_zero,Nat.zero_mul,Nat.zero_add] using hp

/-- The symbolic final-buffer invariant can be supplied directly to the
numerically indexed scatter. The route column remains protected. -/
theorem selectorLowPrivateInput_onBuffer {lim : Limits} {P : Program}
    {entry d src dst powers M fr routes fuel : ℕ} {args : List ℤ} {μ : ℕ → ℤ}
    (raw z : ℕ → ℤ)
    (hRoute : routes+3^M ≤ fr)
    (hRS : Apart routes (3^M) src (4^M)) (hRD : Apart routes (3^M) dst (4^M))
    (hRP : Apart routes (3^M) powers M)
    (hZ : ∀ j : Fin (3^M), z j.val =
      lowWindowForward (fun _ => selectorLowPrivateBasis)
        (fun word => raw (selectorLowWordRank 4 M word).val) (selectorLowPrivateLabelsAt M j))
    (hInput : Meets lim P entry d args μ fuel
      (fun ret out => ret = ((selectorLowPrivateBuffers src dst M).1 : ℤ) ∧
        (∀ suffix : Fin M → Option Bool,
          out ((selectorLowPrivateBuffers src dst M).1+
            (selectorLowWordRank 3 M (selectorLowPrivateDigit ∘ suffix)).val) =
          lowWindowForward (fun _ => selectorLowPrivateBasis)
            (fun word => raw (selectorLowWordRank 4 M word).val) suffix) ∧
        ∀ i < fr, Outside src (4^M) i → Outside dst (4^M) i → Outside powers M i → out i = μ i)) :
    Meets lim P entry d args μ fuel
      (fun ret out => ret = ((selectorLowPrivateBuffers src dst M).1 : ℤ) ∧
        (∀ j < 3^M, out ((selectorLowPrivateBuffers src dst M).1+j) = z j) ∧
        (∀ j < 3^M, out (routes+j) = μ (routes+j)) ∧
        ∀ i < fr, Outside src (4^M) i → Outside dst (4^M) i → Outside powers M i → out i = μ i) := by
  refine hInput.mono le_rfl ?_
  intro ret out ⟨hRet,hValues,hKeep⟩
  refine ⟨hRet,?_,?_,hKeep⟩
  · intro j hj
    let row : Fin (3^M) := ⟨j,hj⟩
    have h := hValues (selectorLowPrivateLabelsAt M row)
    rw [selectorLowPrivateLabelsAt_rank,← hZ row] at h
    exact h
  · intro j hj
    apply hKeep _ (by omega)
    all_goals unfold Apart at hRS hRD hRP
    all_goals unfold Outside
    all_goals omega

/-- Discharge the routed-bin input contract using the fixed weighted reader and private transform. -/
theorem selectorLowPrivateWeightedInput_onBuffer {lim : Limits} {P : Program}
    {d entry pRead pTransform pJob pOperand pPow pDriver pLayer pStage
      descriptors src dst powers dim fr B fuel routes : ℕ} {μ : ℕ → ℤ}
    (raw z : ℕ → ℤ)
    (he : P[entry]? = some (selectorLowPrivateInputBody pRead pTransform))
    (hRead : P[pRead]? = some (walshDenseSweepBody pJob))
    (hJob : P[pJob]? = some (walshWeightedReadJobBody pOperand))
    (hTransform : P[pTransform]? = some (selectorLowPrivateInitBody pPow pDriver))
    (hPowCode : P[pPow]? = some powTableBody)
    (hDriver : P[pDriver]? = some (selectorLowPrivateDriverBody pLayer))
    (hLayer : P[pLayer]? = some (selectorLowPrivateLayerBody pStage))
    (hStage : P[pStage]? = some selectorLowPrivateStageBody)
    (hDepth : d+3 < lim.depth)
    (hSrc : src+4^dim ≤ fr) (hDst : dst+4^dim ≤ fr) (hPow : powers+dim ≤ fr)
    (hDesc : descriptors+7*4^dim ≤ fr)
    (hSep : Apart src (4^dim) dst (4^dim))
    (hDescSep : Apart descriptors (7*4^dim) src (4^dim))
    (hSrcPow : Apart src (4^dim) powers dim) (hDstPow : Apart dst (4^dim) powers dim)
    (hFr : fr ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 7 ≤ lim.word)
    (hRaw : ∀ i < 4^dim, |raw i| ≤ (B : ℤ))
    (hWord : ((3^dim*B : ℕ) : ℤ) ≤ lim.word)
    (hOperand : ∀ i < 4^dim, ∀ mem,
      (∀ z < fr, Outside src (4^dim) z → mem z = μ z) →
      Meets lim P pOperand (d+3) ((List.range 7).map fun j => μ (descriptors+7*i+j))
        mem fuel (fun ret out => ret = raw i ∧ Kept mem out fr))
    (hRoute : routes+3^dim ≤ fr)
    (hRS : Apart routes (3^dim) src (4^dim))
    (hRD : Apart routes (3^dim) dst (4^dim))
    (hRP : Apart routes (3^dim) powers dim)
    (hZ : ∀ j : Fin (3^dim), z j.val =
      lowWindowForward (fun _ => selectorLowPrivateBasis)
        (fun word => raw (selectorLowWordRank 4 dim word).val) (selectorLowPrivateLabelsAt dim j)) :
    Meets lim P entry d [descriptors,src,dst,powers,dim,((4^dim : ℕ) : ℤ)] μ
      (selectorLowPrivateInputTime dim fuel)
      (fun ret out => ret = ((selectorLowPrivateBuffers src dst dim).1 : ℤ) ∧
        (∀ j < 3^dim, out ((selectorLowPrivateBuffers src dst dim).1+j) = z j) ∧
        (∀ j < 3^dim, out (routes+j) = μ (routes+j)) ∧
        ∀ i < fr, Outside src (4^dim) i → Outside dst (4^dim) i →
          Outside powers dim i → out i = μ i) := by
  exact selectorLowPrivateInput_onBuffer raw z hRoute hRS hRD hRP hZ
    (selectorLowPrivateInput_meets raw he hRead hJob hTransform hPowCode hDriver hLayer hStage
      hDepth hSrc hDst hPow hDesc hSep hDescSep hSrcPow hDstPow hFr hSpace hSmall hRaw hWord hOperand)

/-- A bound on each transformed entry supplies every intermediate
accumulator bound, independent of the routing pattern. -/
theorem selectorLowPrivateChannelAccum_le {M B j i : ℕ} {rank : ℕ → ℕ} {z : ℕ → ℤ}
    (hj : j ≤ 3^M) (hZ : ∀ q < 3^M, |z q| ≤ (B : ℤ)) :
    ((Int.natAbs (∑ q ∈ Finset.range j, if rank q = i then z q else 0)) : ℤ) ≤
      (((3^M : ℕ)*B : ℕ) : ℤ) := by
  rw [Int.natCast_natAbs]
  calc
    _ ≤ ∑ q ∈ Finset.range j, |if rank q = i then z q else 0| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _q ∈ Finset.range j, (B : ℤ) := by
      apply Finset.sum_le_sum
      intro q hq
      split
      · exact hZ q ((Finset.mem_range.mp hq).trans_le hj)
      · simp
    _ ≤ _ := by
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← Nat.cast_mul]
      exact Nat.cast_le.mpr (Nat.mul_le_mul_right _ hj)

/-- A raw-entry bound controls both the transformed stream and every
partial scatter sum. -/
theorem selectorLowPrivateChannelWordBounds {lim : Limits} {M B : ℕ}
    (raw z : ℕ → ℤ) (rank : ℕ → ℕ)
    (hRaw : ∀ i < 4^M, |raw i| ≤ (B : ℤ))
    (hZ : ∀ j : Fin (3^M), z j.val =
      lowWindowForward (fun _ => selectorLowPrivateBasis)
        (fun word => raw (selectorLowWordRank 4 M word).val) (selectorLowPrivateLabelsAt M j))
    (hWord : ((3^M*(3^M*B) : ℕ) : ℤ) ≤ lim.word) :
    (∀ j < 3^M, Int.natAbs (z j) ≤ lim.word) ∧
      ∀ j ≤ 3^M, ∀ i, Int.natAbs
        (∑ q ∈ Finset.range j, if rank q = i then z q else 0) ≤ lim.word := by
  have hBound (j : ℕ) (hj : j < 3^M) : |z j| ≤ ((3^M*B : ℕ) : ℤ) := by
    let row : Fin (3^M) := ⟨j,hj⟩
    change |z row.val| ≤ _
    rw [hZ row,← selectorLowPrivateMixedValue_final raw (fun i : Fin 0 => i.elim0)]
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using
      selectorLowPrivateMixedValue_abs_le raw (fun i : Fin 0 => i.elim0)
        (selectorLowPrivateLabelsAt M row) (by simpa using hRaw)
  have hPos : 1 ≤ (3 : ℕ)^M := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hWidth : ((3^M*B : ℕ) : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr (by simpa only [one_mul] using Nat.mul_le_mul_right (3^M*B) hPos)).trans hWord
  refine ⟨?_,?_⟩
  · intro j hj
    rw [Int.natCast_natAbs]
    exact (hBound j hj).trans hWidth
  · intro j hj i
    exact (selectorLowPrivateChannelAccum_le (rank := rank) (z := z) (i := i) hj hBound).trans hWord

/-- Zeroing and scattering the channel table add only a constant
multiple of the private source volume. -/
theorem selectorLowPrivateChannelTime_le (M fuel : ℕ) :
    selectorLowPrivateChannelTime M fuel (2^M*(M+1)) ≤ 4^M*(fuel+760) := by
  have hM : M+1 ≤ 2^M := by
    induction M with
    | zero => decide
    | succ M ih => rw [pow_succ]; omega
  have hVolume : 2^M*(M+1) ≤ 4^M := by
    calc
      _ ≤ 2^M*2^M := Nat.mul_le_mul_left _ hM
      _ = _ := (mul_pow (2 : ℕ) 2 M).symm
  have hTransform := selectorLowPrivateInputTime_le M fuel
  rw [Nat.mul_add] at hTransform
  have hOut : 3^M ≤ 4^M := Nat.pow_le_pow_left (by decide) _
  have hPositive : 0 < (4 : ℕ)^M := by positivity
  unfold selectorLowPrivateChannelTime oracleOneFillTime selectorLowPrivateScatterTime
  rw [Nat.mul_add (4^M) fuel 760]
  omega

/-- The private table supplies every channel root with the chosen opposite
word, at every degree in the packed stride. -/
theorem selectorLowPrivateChannelRoots_meets
    {lim : Limits} {P : Program} {entry d time target M k stride : ℕ}
    {args : List ℤ} {μ : ℕ → ℤ} {frame : ℤ → (ℕ → ℤ) → Prop}
    (right : Bool) (raw : AlignedRawHalf M k → ℤ) (outer : LowRunOuterLetters k)
    (opposite : Fin M → Fin 3) (hm : M < stride) (z : ℕ → ℤ)
    (hz : ∀ j : Fin (3^M), z j.val =
      lowWindowForward (fun _ => selectorLowPrivateBasis)
        (fun normal => raw (lowRunJoinOuter (normal,opposite) outer))
        (selectorLowPrivateLabelsAt M j))
    (hRun : Meets lim P entry d args μ time (fun ret out =>
      (∀ i < 2^M*stride, out (target+i) =
        ∑ q ∈ Finset.range (3^M), if (if h : q < 3^M then
          selectorLowPrivateRouteOffset stride M (selectorLowPrivateLabelsAt M ⟨q,h⟩)
          else 0) = i then z q else 0) ∧ frame ret out)) :
    Meets lim P entry d args μ time (fun ret out =>
      (∀ channel : Finset (LowRunSite M), lowRunPrivateOpposite right channel = opposite →
        ∀ degree < stride,
        let rare := fun i : Fin M => decide ((if right then Sum.inr i else Sum.inl i) ∈ channel)
        (lowRunChannelRoot right raw channel outer).coeff degree =
          (2 : ℤ)^((Finset.univ : Finset (Fin M)).filter
            (fun i => (if right then Sum.inl i else Sum.inr i) ∉ channel)).card *
          out (target+((selectorLowPrivateChannelRank rare).val*stride+degree))) ∧
      frame ret out) := by
  refine hRun.mono le_rfl ?_
  intro ret out h
  refine ⟨?_,h.2⟩
  intro channel hOpp degree hd rare
  have ho : (selectorLowPrivateChannelRank rare).val*stride+degree < 2^M*stride := by
    calc
      _ < (selectorLowPrivateChannelRank rare).val*stride+stride := Nat.add_lt_add_left hd _
      _ = ((selectorLowPrivateChannelRank rare).val+1)*stride := by rw [Nat.add_mul,one_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ (Fin.isLt _)
  rw [h.1 _ ho]
  exact selectorLowPrivateChannelRoot_eq_bin right raw outer channel hm hd z
    (by simpa only [hOpp] using hz)

/-- Generate the route column once and pass its live buffer to the private
channel pass. The caller's argument array contains the two route work bases
followed by the dimension and stride, then the channel-pass arguments. -/
def selectorLowPrivateRoutedChannelBody (pRoute pChannel : ℕ) : Stmt :=
  .call pRoute [v 0,v 1,v 2,v 3] 13 ;;
  .call pChannel [v 4,v 5,v 6,v 7,v 2,v 8,v 13,v 9,v 10,k 0,k 0,v 11] 0

theorem selectorLowPrivateRoutedChannel_meets
    {lim : Limits} {P : Program}
    {d entry pRoute pLayer pChannel rsrc rdst M stride descriptors src dst powers target : ℕ}
    {μ : ℕ → ℤ} {time : ℕ} {post : ℤ → (ℕ → ℤ) → Prop}
    (he : P[entry]? = some (selectorLowPrivateRoutedChannelBody pRoute pChannel))
    (hRoute : P[pRoute]? = some (selectorLowPrivateRouteDriverBody pLayer))
    (hLayer : P[pLayer]? = some selectorLowPrivateRouteLayerBody)
    (hDepth : d+1 < lim.depth)
    (hSrc : rsrc+3^M ≤ lim.space) (hDst : rdst+3^M ≤ lim.space)
    (hSep : Apart rsrc (3^M) rdst (3^M))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (3 : ℤ) ≤ lim.word)
    (hStride : M < stride) (hBound : ((2^M*stride : ℕ) : ℤ) ≤ lim.word)
    (hChannel : ∀ mid,
      (∀ j : Fin (3^M), mid ((selectorLowPrivateBuffers rsrc rdst M).1+j.val) =
        (selectorLowPrivateRouteOffset stride M (selectorLowPrivateLabelsAt M j) : ℤ)) →
      (∀ i, Outside rsrc (3^M) i → Outside rdst (3^M) i → mid i = μ i) →
      Meets lim P pChannel (d+1)
        [descriptors,src,dst,powers,M,((4^M : ℕ) : ℤ),
         (selectorLowPrivateBuffers rsrc rdst M).1,target,((2^M*stride : ℕ) : ℤ),
         0,0,((3^M : ℕ) : ℤ)] mid time post) :
    Meets lim P entry d [rsrc,rdst,M,stride,descriptors,src,dst,powers,
      ((4^M : ℕ) : ℤ),target,((2^M*stride : ℕ) : ℤ),((3^M : ℕ) : ℤ)] μ
      (selectorLowPrivateRouteDriverTime M+time+55) post := by
  have hRS : (rsrc : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr ((Nat.le_add_right ..).trans hSrc)).trans hSpace
  have hRD : (rdst : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr ((Nat.le_add_right ..).trans hDst)).trans hSpace
  have hCount : ((3^M : ℕ) : ℤ) ≤ lim.word := by omega
  have hStrideWord : (stride : ℤ) ≤ lim.word := by
    have hp : 1 ≤ (2 : ℕ)^M := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hb := Nat.mul_le_mul_right stride hp
    rw [one_mul] at hb
    omega
  have hDimWord : (M : ℤ) ≤ lim.word := by omega
  have hLive : ((selectorLowPrivateBuffers rsrc rdst M).1 : ℤ) ≤ lim.word := by
    rcases selectorLowPrivateBuffers_cases rsrc rdst M with h | h <;> simp [h,hRS,hRD]
  apply Meets.of_body he
  unfold selectorLowPrivateRoutedChannelBody
  refine Ends.callToThen (selectorLowPrivateRouteDriver_meets (d := d+1)
    (μ := μ) hRoute hLayer (by omega) hSrc hDst hSep hSpace hSmall hStride hBound)
    ?_ (by light_side) (by omega) (by light_time)
  rintro ret mid ⟨hRet,hLoaded,hFrame⟩
  subst ret
  exact Ends.callTo (hChannel mid hLoaded hFrame) (fun _ _ h => h)
    (by light_side) (by omega) (by light_time)

/-- Specialization of the routed call to the packed reduction. The input
callback supplies transformed values and preserves the generated route words. -/
theorem selectorLowPrivateRoutedBins_meets
    {lim : Limits} {P : Program}
    {d entry pRoute pLayer pChannel pInput pFill pScatter rsrc rdst M stride
      descriptors src dst powers target fuel fr : ℕ} {μ : ℕ → ℤ}
    (z : ℕ → ℤ)
    (he : P[entry]? = some (selectorLowPrivateRoutedChannelBody pRoute pChannel))
    (hRoute : P[pRoute]? = some (selectorLowPrivateRouteDriverBody pLayer))
    (hLayer : P[pLayer]? = some selectorLowPrivateRouteLayerBody)
    (hChannel : P[pChannel]? = some (selectorLowPrivateChannelBody pInput pFill pScatter))
    (hFill : P[pFill]? = some oracleOneFillBody)
    (hScatter : P[pScatter]? = some selectorLowPrivateScatterBody)
    (hDepth : d+1 < lim.depth)
    (hRSrc : rsrc+3^M ≤ lim.space) (hRDst : rdst+3^M ≤ lim.space)
    (hRSep : Apart rsrc (3^M) rdst (3^M))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (3 : ℤ) ≤ lim.word)
    (hStride : M < stride)
    (hSrc : src+4^M ≤ lim.space) (hDst : dst+4^M ≤ lim.space)
    (hPow : powers+M ≤ lim.space) (hDesc : descriptors ≤ lim.space)
    (hTarget : target+2^M*stride ≤ lim.space)
    (hST : Apart src (4^M) target (2^M*stride))
    (hDT : Apart dst (4^M) target (2^M*stride))
    (hRT : Apart (selectorLowPrivateBuffers rsrc rdst M).1 (3^M) target (2^M*stride))
    (hWord : ∀ j < 3^M, Int.natAbs (z j) ≤ lim.word)
    (hAcc : ∀ j ≤ 3^M, ∀ i < 2^M*stride,
      Int.natAbs (∑ q ∈ Finset.range j, if (if h : q < 3^M then
        selectorLowPrivateRouteOffset stride M (selectorLowPrivateLabelsAt M ⟨q,h⟩)
        else 0) = i then z q else 0) ≤ lim.word)
    (hInput : ∀ mid,
      (∀ i, Outside rsrc (3^M) i → Outside rdst (3^M) i → mid i = μ i) →
      Meets lim P pInput (d+2) [descriptors,src,dst,powers,M,((4^M : ℕ) : ℤ)] mid
        (selectorLowPrivateInputTime M fuel)
        (fun ret out => ret = ((selectorLowPrivateBuffers src dst M).1 : ℤ) ∧
          (∀ j < 3^M, out ((selectorLowPrivateBuffers src dst M).1+j) = z j) ∧
          (∀ j < 3^M, out ((selectorLowPrivateBuffers rsrc rdst M).1+j) =
            mid ((selectorLowPrivateBuffers rsrc rdst M).1+j)) ∧
          ∀ i < fr, Outside src (4^M) i → Outside dst (4^M) i →
            Outside powers M i → out i = mid i)) :
    Meets lim P entry d [rsrc,rdst,M,stride,descriptors,src,dst,powers,
      ((4^M : ℕ) : ℤ),target,((2^M*stride : ℕ) : ℤ),((3^M : ℕ) : ℤ)] μ
      (selectorLowPrivateRouteDriverTime M+selectorLowPrivateChannelTime M fuel (2^M*stride)+55)
      (fun _ out => (∀ i < 2^M*stride, out (target+i) =
        ∑ q ∈ Finset.range (3^M), if (if h : q < 3^M then
          selectorLowPrivateRouteOffset stride M (selectorLowPrivateLabelsAt M ⟨q,h⟩)
          else 0) = i then z q else 0) ∧
        ∀ i < fr, Outside src (4^M) i → Outside dst (4^M) i → Outside powers M i →
          Outside target (2^M*stride) i → Outside rsrc (3^M) i → Outside rdst (3^M) i →
          out i = μ i) := by
  have hBound : ((2^M*stride : ℕ) : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr ((Nat.le_add_left ..).trans hTarget)).trans hSpace
  have hLive : (selectorLowPrivateBuffers rsrc rdst M).1+3^M ≤ lim.space := by
    rcases selectorLowPrivateBuffers_cases rsrc rdst M with h | h <;> simp [h,hRSrc,hRDst]
  refine selectorLowPrivateRoutedChannel_meets he hRoute hLayer hDepth hRSrc hRDst hRSep
    hSpace hSmall hStride hBound ?_
  intro mid hLoaded hFrame
  let rank (j : ℕ) := if h : j < 3^M then
    selectorLowPrivateRouteOffset stride M (selectorLowPrivateLabelsAt M ⟨j,h⟩) else 0
  have hRank (j : ℕ) (hj : j < 3^M) :
      rank j < 2^M*stride ∧ mid ((selectorLowPrivateBuffers rsrc rdst M).1+j) =
        (rank j : ℤ) := by
    simpa only [rank,dif_pos hj] using
      ⟨selectorLowPrivateRouteOffset_lt hStride (selectorLowPrivateLabelsAt M ⟨j,hj⟩),
        hLoaded ⟨j,hj⟩⟩
  refine (selectorLowPrivateChannel_meets rank z hChannel hFill hScatter hDepth hSpace hSrc hDst
    hPow hDesc hLive hTarget hST hDT hRT hRank hWord hAcc (hInput mid hFrame)).mono le_rfl ?_
  intro _ out ⟨hBins,hKeep⟩
  exact ⟨hBins,fun i hi hs hd hp ht hr hd' =>
    (hKeep i hi hs hd hp ht).trans (hFrame i hr hd')⟩

theorem selectorLowPrivateRoutedBinsTime_le (M fuel : ℕ) :
    selectorLowPrivateRouteDriverTime M+
        selectorLowPrivateChannelTime M fuel (2^M*(M+1))+55 ≤ 4^M*(fuel+945) := by
  have hRoute := selectorLowPrivateRouteDriverTime_le M
  have hBins := selectorLowPrivateChannelTime_le M fuel
  have hVolume : 3^M ≤ 4^M := Nat.pow_le_pow_left (by decide) _
  have hPositive : 0 < (4 : ℕ)^M := by positivity
  rw [Nat.mul_add (4^M) fuel 760] at hBins
  rw [Nat.mul_add (4^M) fuel 945]
  omega

end APSPResearch

end

/-! ### merged from `SelectorLowOuterBlocksRAM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Arguments are the context pointer, first output address, remaining
block count, block width, and first block index (zero). -/
def selectorLowOuterBlocksBody (pBlock : ℕ) : Stmt :=
  .while (k 0 <' v 2)
    (.call pBlock [v 0,v 4,v 1] 5 ;;
     .set 1 (v 1 +' v 3) ;;
     .set 2 (v 2 -' k 1) ;;
     .set 4 (v 4 +' k 1))

/-- The sweep writes successive packed blocks. The callback can reuse
scratch memory outside the preserved address set and output table. -/
theorem selectorLowOuterBlocks_meets {lim : Limits} {P : Program}
    {entry pBlock d context base count width : ℕ} {μ : ℕ → ℤ}
    (cell : ℕ → ℕ → ℤ) (keep : ℕ → Prop) (cost : ℕ → ℕ)
    (he : P[entry]? = some (selectorLowOuterBlocksBody pBlock))
    (hDepth : d < lim.depth)
    (hCount : (count : ℤ) ≤ lim.word) (hWidth : (width : ℤ) ≤ lim.word)
    (hEnd : ((base+count*width : ℕ) : ℤ) ≤ lim.word)
    (hOne : (1 : ℤ) ≤ lim.word)
    (hBlock : ∀ j < count, ∀ mid,
      (∀ i, keep i → mid i = μ i) →
      Meets lim P pBlock (d+1) [context,j,((base+j*width : ℕ) : ℤ)] mid (cost j)
        (fun _ out => (∀ i < width, out (base+j*width+i) = cell j i) ∧
          ∀ i, (keep i ∨ base ≤ i ∧ i < base+j*width) → out i = mid i)) :
    Meets lim P entry d [context,base,count,width,0] μ
      ((∑ j ∈ Finset.range count, (cost j+55))+5)
      (fun _ out => (∀ j < count, ∀ i < width, out (base+j*width+i) = cell j i) ∧
        ∀ i, keep i → out i = μ i) := by
  let args (j : ℕ) (ret : ℤ) : List ℤ :=
    [context,((base+j*width : ℕ) : ℤ),((count-j : ℕ) : ℤ),width,j,ret]
  let Inv (j : ℕ) (σ : State) := ∃ (ret : ℤ) (mem : ℕ → ℤ),
    σ = ⟨frame (args j ret),mem⟩ ∧
    (∀ a < j, ∀ i < width, mem (base+a*width+i) = cell a i) ∧
    ∀ i, keep i → mem i = μ i
  let step := .call pBlock [v 0,v 4,v 1] 5 ;;
     .set 1 (v 1 +' v 3) ;;
     .set 2 (v 2 -' k 1) ;;
     .set 4 (v 4 +' k 1)
  let fuel (j : ℕ) := cost j+50
  have hBase (j : ℕ) (hj : j ≤ count) : ((base+j*width : ℕ) : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr (Nat.add_le_add_left (Nat.mul_le_mul_right width hj) base)).trans hEnd
  apply Meets.of_body he
  unfold selectorLowOuterBlocksBody
  refine (Ends.while (Q := Inv count) Inv count fuel ?_ ?_ ?_).mono ?_ ?_
  · refine ⟨0,μ,?_,by omega,fun _ _ => rfl⟩
    rw [show args 0 0 = ([context,base,count,width,0] : List ℤ) ++ [0] by simp [args]]
    exact congrArg (fun loc => State.mk loc μ)
      (frame_append_zeros [context,base,count,width,0] 1).symm
  · intro j σ hj hInv
    obtain ⟨ret,mem,rfl,hWritten,hProtected⟩ := hInv
    have hb := hBase j (by omega)
    have hb' := hBase (j+1) (by omega)
    have heq : base+(j+1)*width = base+j*width+width := by rw [Nat.add_mul,one_mul,Nat.add_assoc]
    have hbAdd : ((base+j*width : ℕ) : ℤ) + width ≤ lim.word := by
      rw [← Nat.cast_add,← heq]
      exact hb'
    have hMinus : ((count-j : ℕ) : ℤ)-1 = ((count-(j+1) : ℕ) : ℤ) := by omega
    refine ⟨by light_side [args],by light_side [args],?_⟩
    change Ends lim P d step _ _ _
    unfold step
    light_call (hBlock j hj mem hProtected) using args,fuel with ret' out hOut
    have hFuel : fuel j = cost j+50 := rfl
    light_set (((base+(j+1)*width : ℕ) : ℤ)) using args,heq
    light_set (((count-(j+1) : ℕ) : ℤ)) using args,hMinus
    refine Ends.setTo (((j+1 : ℕ) : ℤ)) ?_
      (by light_side [args]) (by light_time [fuel])
    refine ⟨ret',out,?_,?_,?_⟩
    · simp [args,setLocal]
    · intro a ha i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ha) with rfl | hj'
      · exact hOut.1 i hi
      · have hh := Nat.mul_le_mul_right width (Nat.succ_le_of_lt hj')
        rw [Nat.succ_mul] at hh
        exact (hOut.2 _ (Or.inr (by omega))).trans (hWritten a hj' i hi)
    · intro i hi
      exact (hOut.2 _ (Or.inl hi)).trans (hProtected i hi)
  · intro σ hInv
    obtain ⟨ret,mem,rfl,hWritten,hProtected⟩ := hInv
    exact ⟨by light_side [args],by light_side [args],⟨ret,mem,rfl,hWritten,hProtected⟩⟩
  · simp only [Cond.cost,Expr.cost]
    have hSum : ∑ j ∈ Finset.range count, (1+1+1+1+fuel j) ≤
        ∑ j ∈ Finset.range count, (cost j+55) := by
      apply Finset.sum_le_sum
      intro j _
      dsimp [fuel]
      omega
    omega
  · intro σ hInv
    obtain ⟨ret,mem,rfl,hWritten,hProtected⟩ := hInv
    exact ⟨hWritten,hProtected⟩

/-- Convert a swept table of bins into the coefficient interface used by the
packed outer-window gather. The transform values may vary by outer block. -/
theorem selectorLowOuterBlocks_roots_meets
    {lim : Limits} {P : Program} {entry d time base count M k stride : ℕ}
    {args : List ℤ} {μ : ℕ → ℤ} {keep : (ℕ → ℤ) → Prop}
    (right : Bool) (raw : AlignedRawHalf M k → ℤ) (outer : ℕ → LowRunOuterLetters k)
    (opposite : Fin M → Fin 3) (hm : M < stride) (z : ℕ → ℕ → ℤ)
    (hz : ∀ a < count, ∀ j : Fin (3^M), z a j.val =
      lowWindowForward (fun _ => selectorLowPrivateBasis)
        (fun normal => raw (lowRunJoinOuter (normal,opposite) (outer a)))
        (selectorLowPrivateLabelsAt M j))
    (hRun : Meets lim P entry d args μ time (fun _ out =>
      (∀ a < count, ∀ i < 2^M*stride, out (base+a*(2^M*stride)+i) =
        ∑ q ∈ Finset.range (3^M), if (if h : q < 3^M then
          selectorLowPrivateRouteOffset stride M (selectorLowPrivateLabelsAt M ⟨q,h⟩)
          else 0) = i then z a q else 0) ∧ keep out)) :
    Meets lim P entry d args μ time (fun _ out =>
      (∀ a < count, ∀ channel : Finset (LowRunSite M),
        lowRunPrivateOpposite right channel = opposite →
        ∀ degree < stride,
        let rare := fun i : Fin M => decide ((if right then Sum.inr i else Sum.inl i) ∈ channel)
        (lowRunChannelRoot right raw channel (outer a)).coeff degree =
          (2 : ℤ)^((Finset.univ : Finset (Fin M)).filter
            (fun i => (if right then Sum.inl i else Sum.inr i) ∉ channel)).card *
          out (base+a*(2^M*stride)+((selectorLowPrivateChannelRank rare).val*stride+degree))) ∧
      keep out) := by
  refine hRun.mono le_rfl ?_
  intro _ out h
  refine ⟨?_,h.2⟩
  intro a ha channel hOpp degree hd rare
  have hi : (selectorLowPrivateChannelRank rare).val*stride+degree < 2^M*stride := by
    calc
      _ < (selectorLowPrivateChannelRank rare).val*stride+stride := Nat.add_lt_add_left hd _
      _ = ((selectorLowPrivateChannelRank rare).val+1)*stride := by rw [Nat.add_mul,one_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ (Fin.isLt _)
  rw [h.1 a ha _ hi]
  exact selectorLowPrivateChannelRoot_eq_bin right raw (outer a) channel hm hd (z a)
    (by simpa only [hOpp] using hz a ha)

/-- Eleven consecutive context words supply the arguments common to a call of
the routed-channel routine, with one context row per outer block. -/
def selectorLowOuterBlockBody (pChannel : ℕ) : Stmt :=
  .set 3 (v 0 +' k 11 *' v 1) ;;
  .call pChannel
    [M (v 3),M (v 3 +' k 1),M (v 3 +' k 2),M (v 3 +' k 3),
     M (v 3 +' k 4),M (v 3 +' k 5),M (v 3 +' k 6),M (v 3 +' k 7),
     M (v 3 +' k 8),v 2,M (v 3 +' k 9),M (v 3 +' k 10)] 0

/-- Call the packed channel producer with the output base from the sweep,
the remaining arguments from the context row, including the transform stream size. -/
def selectorLowOuterBlockArgs (μ : ℕ → ℤ) (context j target : ℕ) : List ℤ :=
  let row := context+11*j
  [μ row, μ (row+1), μ (row+2), μ (row+3), μ (row+4), μ (row+5),
    μ (row+6), μ (row+7), μ (row+8), target, μ (row+9), μ (row+10)]

theorem selectorLowOuterBlock_meets
    {lim : Limits} {P : Program} {entry pChannel d context j target time : ℕ}
    {μ : ℕ → ℤ} {post : ℤ → (ℕ → ℤ) → Prop}
    (he : P[entry]? = some (selectorLowOuterBlockBody pChannel))
    (hDepth : d < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hEleven : (11 : ℤ) ≤ lim.word)
    (hRow : context+11*j+11 ≤ lim.space)
    (hCall : Meets lim P pChannel (d+1) (selectorLowOuterBlockArgs μ context j target)
      μ time post) :
    Meets lim P entry d [context,j,target] μ (time+100) post := by
  let row := context+11*j
  have hRowWord : ((row+11 : ℕ) : ℤ) ≤ lim.word := (Nat.cast_le.mpr hRow).trans hSpace
  have hj : (11 : ℤ)*(j : ℤ) ≤ lim.word := by
    push_cast [row] at hRowWord
    omega
  have hr : (row : ℤ) = (context : ℤ)+11*(j : ℤ) := by simp [row]
  unfold selectorLowOuterBlockArgs at hCall
  apply Meets.of_body he
  unfold selectorLowOuterBlockBody
  light_set (row : ℤ) using hr
  refine Ends.callTo hCall (fun _ _ h => h) ?_ hDepth (by light_time)
  simp [Limits.Addr,abs_le,-abs_mul]
  dsimp only [row]
  all_goals repeat' apply And.intro
  all_goals first | omega | congr 1

/-- The outer sweep calls the routed channel entry through the context table. -/
theorem selectorLowOuterBlocksPacked_meets {lim : Limits} {P : Program}
    {entry pBlock pChannel d context base count width : ℕ} {μ : ℕ → ℤ}
    (cell : ℕ → ℕ → ℤ) (keep : ℕ → Prop) (cost : ℕ → ℕ)
    (he : P[entry]? = some (selectorLowOuterBlocksBody pBlock))
    (hBlock : P[pBlock]? = some (selectorLowOuterBlockBody pChannel))
    (hDepth : d+1 < lim.depth)
    (hCount : (count : ℤ) ≤ lim.word) (hWidth : (width : ℤ) ≤ lim.word)
    (hEnd : ((base+count*width : ℕ) : ℤ) ≤ lim.word)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hEleven : (11 : ℤ) ≤ lim.word)
    (hRows : context+11*count ≤ lim.space)
    (hChannel : ∀ j < count, ∀ mid,
      (∀ i, keep i → mid i = μ i) →
      Meets lim P pChannel (d+2) (selectorLowOuterBlockArgs mid context j (base+j*width))
        mid (cost j) (fun _ out =>
          (∀ i < width, out (base+j*width+i) = cell j i) ∧
          ∀ i, (keep i ∨ base ≤ i ∧ i < base+j*width) → out i = mid i)) :
    Meets lim P entry d [context,base,count,width,0] μ
      ((∑ j ∈ Finset.range count, (cost j+155))+5)
      (fun _ out => (∀ j < count, ∀ i < width, out (base+j*width+i) = cell j i) ∧
        ∀ i, keep i → out i = μ i) := by
  have hSweep := selectorLowOuterBlocks_meets cell keep (fun j => cost j+100)
    he (by omega) hCount hWidth hEnd (by omega) (fun j hj mid hKeep =>
      selectorLowOuterBlock_meets hBlock hDepth hSpace hEleven (by omega)
        (hChannel j hj mid hKeep))
  simpa only [Nat.add_assoc] using hSweep

/-- Run the concrete private-bin program for every outer block. The
context words and prior output blocks are part of the sweep invariant. -/
theorem selectorLowOuterBlocksBins_meets {lim : Limits} {P : Program}
    {entry pBlock pRouted pRoute pLayer pChannel pInput pFill pScatter d
      context base count rsrc rdst M stride src dst powers fr : ℕ}
    {μ : ℕ → ℤ} (descriptors fuel : ℕ → ℕ) (z : ℕ → ℕ → ℤ) (keep : ℕ → Prop)
    (he : P[entry]? = some (selectorLowOuterBlocksBody pBlock))
    (hBlock : P[pBlock]? = some (selectorLowOuterBlockBody pRouted))
    (hRouted : P[pRouted]? = some (selectorLowPrivateRoutedChannelBody pRoute pChannel))
    (hRoute : P[pRoute]? = some (selectorLowPrivateRouteDriverBody pLayer))
    (hLayer : P[pLayer]? = some selectorLowPrivateRouteLayerBody)
    (hChannel : P[pChannel]? = some (selectorLowPrivateChannelBody pInput pFill pScatter))
    (hFill : P[pFill]? = some oracleOneFillBody)
    (hScatter : P[pScatter]? = some selectorLowPrivateScatterBody)
    (hDepth : d+3 < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hEleven : (11 : ℤ) ≤ lim.word)
    (hCount : (count : ℤ) ≤ lim.word) (hWidth : ((2^M*stride : ℕ) : ℤ) ≤ lim.word)
    (hEnd : base+count*(2^M*stride) ≤ lim.space)
    (hRows : context+11*count ≤ lim.space)
    (hStride : M < stride)
    (hRSrc : rsrc+3^M ≤ lim.space) (hRDst : rdst+3^M ≤ lim.space)
    (hRSep : Apart rsrc (3^M) rdst (3^M))
    (hSrc : src+4^M ≤ lim.space) (hDst : dst+4^M ≤ lim.space)
    (hPow : powers+M ≤ lim.space) (hDesc : ∀ a < count, descriptors a ≤ lim.space)
    (hST : Apart src (4^M) base (count*(2^M*stride)))
    (hDT : Apart dst (4^M) base (count*(2^M*stride)))
    (hRT : Apart (selectorLowPrivateBuffers rsrc rdst M).1 (3^M)
      base (count*(2^M*stride)))
    (hKeepRows : ∀ a < count, ∀ i < 11, keep (context+11*a+i))
    (hFrame : ∀ i, (keep i ∨ base ≤ i ∧ i < base+count*(2^M*stride)) →
      i < fr ∧ Outside src (4^M) i ∧ Outside dst (4^M) i ∧ Outside powers M i ∧
        Outside rsrc (3^M) i ∧ Outside rdst (3^M) i)
    (hKeepOutput : ∀ i, keep i → Outside base (count*(2^M*stride)) i)
    (hArgs : ∀ a < count,
      selectorLowOuterBlockArgs μ context a (base+a*(2^M*stride)) =
        ([rsrc,rdst,M,stride,descriptors a,src,dst,powers,((4^M : ℕ) : ℤ),
          ((base+a*(2^M*stride) : ℕ) : ℤ),((2^M*stride : ℕ) : ℤ),((3^M : ℕ) : ℤ)] : List ℤ))
    (hWord : ∀ a < count, ∀ j < 3^M, Int.natAbs (z a j) ≤ lim.word)
    (hAcc : ∀ a < count, ∀ j ≤ 3^M, ∀ i < 2^M*stride,
      Int.natAbs (∑ q ∈ Finset.range j, if (if h : q < 3^M then
        selectorLowPrivateRouteOffset stride M (selectorLowPrivateLabelsAt M ⟨q,h⟩)
        else 0) = i then z a q else 0) ≤ lim.word)
    (hInput : ∀ a < count, ∀ mid,
      (∀ i, keep i → mid i = μ i) →
      Meets lim P pInput (d+4) [descriptors a,src,dst,powers,M,((4^M : ℕ) : ℤ)] mid
        (selectorLowPrivateInputTime M (fuel a))
        (fun ret out => ret = ((selectorLowPrivateBuffers src dst M).1 : ℤ) ∧
          (∀ j < 3^M, out ((selectorLowPrivateBuffers src dst M).1+j) = z a j) ∧
          (∀ j < 3^M, out ((selectorLowPrivateBuffers rsrc rdst M).1+j) =
            mid ((selectorLowPrivateBuffers rsrc rdst M).1+j)) ∧
          ∀ i < fr, Outside src (4^M) i → Outside dst (4^M) i →
            Outside powers M i → out i = mid i)) :
    Meets lim P entry d [context,base,count,((2^M*stride : ℕ) : ℤ),0] μ
      ((∑ a ∈ Finset.range count, (selectorLowPrivateRouteDriverTime M+
        selectorLowPrivateChannelTime M (fuel a) (2^M*stride)+55+155))+5)
      (fun _ out => (∀ a < count, ∀ i < 2^M*stride, out (base+a*(2^M*stride)+i) =
        ∑ q ∈ Finset.range (3^M), if (if h : q < 3^M then
          selectorLowPrivateRouteOffset stride M (selectorLowPrivateLabelsAt M ⟨q,h⟩)
          else 0) = i then z a q else 0) ∧
        ∀ i, keep i → out i = μ i) := by
  refine selectorLowOuterBlocksPacked_meets _ keep _ he hBlock (by omega) hCount hWidth
    ((Nat.cast_le.mpr hEnd).trans hSpace) hSpace hEleven hRows ?_
  intro a ha mid hKeep
  have hRow (i : ℕ) (hi : i < 11) : mid (context+11*a+i) = μ (context+11*a+i) :=
    hKeep _ (hKeepRows a ha i hi)
  have hArgs' : selectorLowOuterBlockArgs mid context a (base+a*(2^M*stride)) =
      selectorLowOuterBlockArgs μ context a (base+a*(2^M*stride)) := by
    dsimp only [selectorLowOuterBlockArgs]
    rw [show mid (context+11*a) = μ (context+11*a) by simpa using hRow 0 (by decide)]
    simp only [hRow 1 (by decide),hRow 2 (by decide),hRow 3 (by decide),hRow 4 (by decide),
      hRow 5 (by decide),hRow 6 (by decide),hRow 7 (by decide),hRow 8 (by decide),
      hRow 9 (by decide),hRow 10 (by decide)]
  rw [hArgs',hArgs a ha]
  have hBound := Nat.mul_le_mul_right (2^M*stride) (Nat.succ_le_of_lt ha)
  rw [Nat.succ_mul] at hBound
  refine (selectorLowPrivateRoutedBins_meets (d := d+2) (fr := fr) (z a) hRouted hRoute hLayer
    hChannel hFill hScatter hDepth hRSrc hRDst hRSep hSpace (by omega) hStride hSrc hDst
    hPow (hDesc a ha) (by omega) ?_ ?_ ?_ (hWord a ha) (hAcc a ha) ?_).mono le_rfl ?_
  · unfold Apart at hST ⊢
    omega
  · unfold Apart at hDT ⊢
    omega
  · unfold Apart at hRT ⊢
    omega
  · intro afterRoute hRouteFrame
    exact hInput a ha afterRoute (fun i hi =>
      let hf := hFrame i (Or.inl hi)
      (hRouteFrame i hf.2.2.2.2.1 hf.2.2.2.2.2).trans (hKeep i hi))
  · intro _ out ⟨hBins,hOut⟩
    refine ⟨hBins,?_⟩
    intro i hi
    have hf := hFrame i (by rcases hi with hi | hi; exact Or.inl hi; exact Or.inr (by omega))
    have ht : Outside (base+a*(2^M*stride)) (2^M*stride) i := by
      rcases hi with hi | hi
      · have hw := hKeepOutput i hi
        unfold Outside at hw ⊢
        omega
      · exact Or.inl hi.2
    exact hOut i hf.1 hf.2.1 hf.2.2.1 hf.2.2.2.1 ht hf.2.2.2.2.1 hf.2.2.2.2.2

end APSPResearch

end

/-! ### merged from `SelectorLowCoordinateFields` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

def selectorLowCoordinateBit (b : Bool) : ℤ := if b then 1 else 0

/-- Physical row consumed by the sparse outer support scheduler. -/
def selectorLowCoordinateFields (opposite inside rare a b : Bool)
    (stride : ℕ) : List ℤ :=
  [2 * (1-selectorLowCoordinateBit inside) + selectorLowCoordinateBit opposite,
   if inside then 1-selectorLowCoordinateBit rare else selectorLowCoordinateBit a,
   if inside then (if opposite then selectorLowCoordinateBit b else selectorLowCoordinateBit a)
      else selectorLowCoordinateBit b,
   stride,4-selectorLowCoordinateBit opposite]

private def selectorLowCoordinateFieldExprs : List Expr :=
  [k 2 *' (k 1 -' v 2) +' v 1,
   v 2 *' (k 1 -' v 3) +' (k 1 -' v 2) *' v 4,
   v 2 *' ((k 1 -' v 1) *' v 4 +' v 1 *' v 5) +' (k 1 -' v 2) *' v 5,
   v 6,k 4 -' v 1]

/-- ABI `[dst,opposite,inside,rare,label₁,label₂,stride]`. -/
def selectorLowCoordinateFieldsBody : Stmt :=
  selectorArenaEmit (v 0) 0 selectorLowCoordinateFieldExprs

set_option maxHeartbeats 1600000 in
theorem selectorLowCoordinateFields_meets {lim : Limits} {P : Program}
    {d entry dst stride : ℕ} {μ : ℕ → ℤ}
    (opposite inside rare a b : Bool)
    (he : P[entry]? = some selectorLowCoordinateFieldsBody)
    (hDst : dst+5 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSmall : (4 : ℤ) ≤ lim.word) (_hStride : (stride : ℤ) ≤ lim.word) :
    Meets lim P entry d [dst,selectorLowCoordinateBit opposite,selectorLowCoordinateBit inside,
      selectorLowCoordinateBit rare,selectorLowCoordinateBit a,selectorLowCoordinateBit b,stride] μ
      110 (fun _ out => Seg out dst (selectorLowCoordinateFields opposite inside rare a b stride) ∧
        SameOutside μ out dst 5) := by
  let loc : List ℤ := [dst,selectorLowCoordinateBit opposite,selectorLowCoordinateBit inside,
    selectorLowCoordinateBit rare,selectorLowCoordinateBit a,selectorLowCoordinateBit b,stride]
  let fields := selectorLowCoordinateFields opposite inside rare a b stride
  apply Meets.of_body he
  unfold selectorLowCoordinateFieldsBody
  refine (selectorArenaEmit_ends loc (v 0) dst 0 selectorLowCoordinateFieldExprs fields μ
    (by simp [selectorLowCoordinateFieldExprs,fields,selectorLowCoordinateFields])
    (by simpa [selectorLowCoordinateFieldExprs] using hDst)
    hSpace (by intro; light_side [loc]) ?_).mono (by decide) ?_
  · intro i hi mem
    have hi' : i < 5 := by simpa [selectorLowCoordinateFieldExprs] using hi
    cases opposite <;> cases inside <;> cases rare <;> cases a <;> cases b <;> interval_cases i
    all_goals norm_num [selectorLowCoordinateFieldExprs,fields,loc,selectorLowCoordinateFields,
      selectorLowCoordinateBit,Expr.Gives,abs_le,List.get_eq_getElem]
    all_goals repeat' apply And.intro
    all_goals omega
  · intro out h
    simpa [fields,selectorLowCoordinateFields,selectorLowCoordinateFieldExprs] using h

def selectorLowCoordinateRadix (opposite : Bool) : ℕ := if opposite then 3 else 4

/-- Process one homogeneous axis backwards. The input contains four words
per coordinate, in order `[inside,rare,label₁,label₂]`. The inherited stride
is one for the final axis and the full final-axis radix for the first axis. -/
def selectorLowCoordinateAxisBody (pRow : ℕ) (opposite : Bool) : Stmt :=
  .while (k 0 <' v 2)
    (.set 2 (v 2 -' k 1) ;;
     .set 4 (v 0 +' k 4 *' v 2) ;;
     .call pRow [v 1 +' k 5 *' v 2,k (if opposite then 1 else 0),
       M (v 4),M (v 4 +' k 1),M (v 4 +' k 2),M (v 4 +' k 3),v 3] 5 ;;
     .set 3 (k (selectorLowCoordinateRadix opposite) *' v 3)) ;;
  .set 0 (v 3)

def selectorLowCoordinateAxisTime (count : ℕ) : ℕ := 190*count+20

theorem selectorLowCoordinateAxis_meets {lim : Limits} {P : Program}
    {d entry pRow input dst count initial : ℕ} {μ : ℕ → ℤ}
    (opposite : Bool) (inside rare a b : ℕ → Bool)
    (he : P[entry]? = some (selectorLowCoordinateAxisBody pRow opposite))
    (hRow : P[pRow]? = some selectorLowCoordinateFieldsBody)
    (hDepth : d < lim.depth)
    (hInput : input+4*count ≤ lim.space) (hDst : dst+5*count ≤ lim.space)
    (hSep : Apart input (4*count) dst (5*count))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (5 : ℤ) ≤ lim.word)
    (hStride : ((selectorLowCoordinateRadix opposite^count*initial : ℕ) : ℤ) ≤ lim.word)
    (hFlags : ∀ i < count,
      Seg μ (input+4*i) [selectorLowCoordinateBit (inside i),selectorLowCoordinateBit (rare i),
        selectorLowCoordinateBit (a i),selectorLowCoordinateBit (b i)]) :
    Meets lim P entry d [input,dst,count,initial] μ (selectorLowCoordinateAxisTime count)
      (fun ret out => ret = ((selectorLowCoordinateRadix opposite^count*initial : ℕ) : ℤ) ∧
        (∀ i < count, Seg out (dst+5*i) (selectorLowCoordinateFields opposite
          (inside i) (rare i) (a i) (b i) (selectorLowCoordinateRadix opposite^(count-(i+1))*initial))) ∧
        SameOutside μ out dst (5*count)) := by
  let radix := selectorLowCoordinateRadix opposite
  let stride (j : ℕ) := radix^j*initial
  let fields (i : ℕ) := selectorLowCoordinateFields opposite (inside i) (rare i) (a i) (b i)
    (stride (count-(i+1)))
  let args (j : ℕ) (ptr ret : ℤ) : List ℤ := [input,dst,(count-j : ℕ),stride j,ptr,ret]
  let Inv (j : ℕ) (σ : State) := ∃ (ptr ret : ℤ) (mem : ℕ → ℤ),
    σ = ⟨frame (args j ptr ret),mem⟩ ∧
      (∀ i < count, count-j ≤ i → Seg mem (dst+5*i) (fields i)) ∧ SameOutside μ mem dst (5*count)
  have hRadix1 : 1 ≤ radix := by cases opposite <;> decide
  have hRadix : (radix : ℤ) ≤ lim.word := by cases opposite <;> simp [radix,selectorLowCoordinateRadix] <;> omega
  have hBound (j : ℕ) (hj : j ≤ count) : ((stride j : ℕ) : ℤ) ≤ lim.word := by
    apply le_trans _ hStride
    exact_mod_cast (Nat.mul_le_mul_right initial (Nat.pow_le_pow_right hRadix1 hj))
  apply Meets.of_body he
  unfold selectorLowCoordinateAxisBody selectorLowCoordinateAxisTime
  refine Ends.next (190*count+10)
    ((Ends.while (Q := Inv count) Inv count (fun _ => 180) ?_ ?_ ?_).mono ?_ ?_) ?_
  · refine ⟨0,0,μ,?_,(fun i hi hn => by omega),SameOutside.refl⟩
    rw [show args 0 0 0 = ([input,dst,count,initial] : List ℤ) ++ [0,0] by simp [args,stride]]
    exact congrArg (fun loc => State.mk loc μ) (frame_append_zeros [input,dst,count,initial] 2).symm
  · intro j σ hj hInv
    obtain ⟨ptr,ret,mem,rfl,hDone,hKeep⟩ := hInv
    let i := count-(j+1)
    have hi : i < count := by dsimp [i]; omega
    have hRev : count-(i+1) = j := by dsimp [i]; omega
    have hMinus : ((count-j : ℕ) : ℤ)-1 = (i : ℤ) := by dsimp [i]; omega
    have hRemain : 0 < count-j := by omega
    have hCountWord : (count : ℤ) ≤ lim.word := by omega
    have hReadSeg : Seg mem (input+4*i) [selectorLowCoordinateBit (inside i),
        selectorLowCoordinateBit (rare i),selectorLowCoordinateBit (a i),selectorLowCoordinateBit (b i)] := by
      intro t ht
      have hNum : t < 4 := by simpa using ht
      rw [hKeep _ (by unfold Outside Apart at *; omega)]
      exact hFlags _ hi t ht
    have hRead0 : mem (input+4*i) = selectorLowCoordinateBit (inside i) := by
      simpa using hReadSeg 0 (by simp)
    have hRead1 : mem (input+4*i+1) = selectorLowCoordinateBit (rare i) := hReadSeg 1 (by simp)
    have hRead2 : mem (input+4*i+2) = selectorLowCoordinateBit (a i) := hReadSeg 2 (by simp)
    have hRead3 : mem (input+4*i+3) = selectorLowCoordinateBit (b i) := hReadSeg 3 (by simp)
    have hAddr (t : ℤ) (ht : 0 ≤ t) : ((input : ℤ)+4*(i : ℤ)+t).toNat = input+4*i+t.toNat := by omega
    have hAddr0 : ((input : ℤ)+4*(i : ℤ)).toNat = input+4*i := by omega
    have hCastStride : (radix : ℤ)*(stride j : ℤ) = (stride (j+1) : ℤ) := by
      simp [stride,pow_succ,Nat.cast_mul,mul_comm,mul_left_comm]
    have hNext := hBound (j+1) (by omega)
    have hStepWord : (radix : ℤ)*(stride j : ℤ) ≤ lim.word := by rwa [hCastStride]
    have hPos : 0 ≤ (radix : ℤ)*(stride j : ℤ) := by positivity
    have hCurrent := hBound j (by omega)
    have hBits (x : Bool) : 0 ≤ selectorLowCoordinateBit x ∧ selectorLowCoordinateBit x ≤ 1 := by
      cases x <;> decide
    have hOppBit := hBits opposite
    have hInsideBit := hBits (inside i)
    have hRareBit := hBits (rare i)
    have hABit := hBits (a i)
    have hBBit := hBits (b i)
    have hBitCast : (((if opposite then 1 else 0 : ℕ) : ℤ)) = selectorLowCoordinateBit opposite := by
      cases opposite <;> rfl
    have hCall := selectorLowCoordinateFields_meets (d := d+1) (μ := mem)
      opposite (inside i) (rare i) (a i) (b i) hRow
      (by omega : dst+5*i+5 ≤ lim.space) hSpace (by omega) hCurrent
    refine ⟨by light_side [args],by light_side [args],?_⟩
    light_set (i : ℤ) using args,hMinus
    light_set ((input : ℤ)+4*(i : ℤ)) using args
    light_call hCall using args,hBitCast,hAddr0,hAddr _ (by decide : (0 : ℤ) ≤ 1),
      hAddr _ (by decide : (0 : ℤ) ≤ 2),hAddr _ (by decide : (0 : ℤ) ≤ 3),
      hRead0,hRead1,hRead2,hRead3,Nat.cast_add,Nat.cast_mul with ret' out hOut
    have hStrideUpdate : (selectorLowCoordinateRadix opposite : ℤ)*(stride j : ℤ) =
        (stride (j+1) : ℤ) := hCastStride
    refine Ends.setTo (stride (j+1) : ℤ) ?_
      (by light_side [args,hStrideUpdate]) (by light_time)
    refine ⟨(input : ℤ)+4*(i : ℤ),ret',out,?_,?_,?_⟩
    · simp [args,setLocal,i]
    · intro q hq hq'
      by_cases hqi : q=i
      · subst q
        simpa [fields,hRev] using hOut.1
      · intro t ht
        have hNum : t < 5 := by simpa [fields,selectorLowCoordinateFields] using ht
        rw [hOut.2 _ (by unfold Outside; dsimp [i] at *; omega)]
        exact hDone q hq (by dsimp [i] at *; omega) t ht
    · intro z hz
      exact (hOut.2 z (by unfold Outside at *; omega)).trans (hKeep z hz)
  · intro σ h
    obtain ⟨ptr,ret,mem,rfl,hDone,hKeep⟩ := h
    exact ⟨by light_side [args],by light_side [args],⟨ptr,ret,mem,rfl,hDone,hKeep⟩⟩
  · simp only [Cond.cost,Expr.cost]
    simp [Nat.mul_comm]
    omega
  · intro σ h
    obtain ⟨ptr,ret,mem',hState,hDone,hKeep⟩ := h
    cases hState
    have hFinal := hBound count le_rfl
    exact Ends.setTo (stride count : ℤ)
      ⟨rfl,fun i hi => hDone i hi (by omega),hKeep⟩
      (by light_side [args]) (by light_time)
  · light_time

end APSPResearch

end

/-! ### merged from `SelectorLowWindowPack` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Polynomial APSP.PriceCertificate
open scoped BigOperators

/-- Observe just the requested degree of the cropped window read. The
one-sided factor includes the full outer labels, including coordinates
outside of the scheduled window. -/
theorem selectorLowRegionalWindow_coeff
    {M k : ℕ} {Region : Type*} (right : Bool) (operand : WalshOperandWords (M+k) → ℤ)
    (normalPosition oppositePosition : Fin M ⊕ Fin k ≃ Fin (M+k))
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k)))
    (normalCap oppositeCap : Region → ℕ) (rn ro : Region) (hrn : rn ∈ regions) (hro : ro ∈ regions)
    (channel : Finset (LowRunSite M))
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside]
    (hn : ∀ j : Fin k, inside (.inl j) → normalPosition (.inr j) ∈ sites rn)
    (ho : ∀ j : Fin k, inside (.inr j) → oppositePosition (.inr j) ∈ sites ro)
    (labels : Fin k ⊕ Fin k → Bool × Bool) (degree : ℕ) :
    let raw : AlignedRawHalf M k → ℤ := fun w =>
      walshRegionalCrop regions sites normalCap oppositeCap operand
        (w.1 ∘ normalPosition.symm, w.2 ∘ oppositePosition.symm)
    (lowWindowRestrictedMixedRead inside (normalCap rn + oppositeCap ro) labels
      (lowRunChannelRoot right raw channel)).coeff degree =
    (lowRunChannelPolynomial right
      (fun w => raw w *
        ((∏ j : Fin k, alignedNormalForm (some (labels (.inl j)))
          (fun i => if i = w.1 (.inr j) then (1 : ℤ) else 0)) *
          ∏ j : Fin k, alignedOppositeForm (some (labels (.inr j)))
          (fun i => if i = w.2 (.inr j) then (1 : ℤ) else 0))) channel).coeff degree := by
  exact congrArg (fun p : ℤ[X] => p.coeff degree)
    (lowRunWalshRegionalCrop_subwindow right operand normalPosition oppositePosition
      regions sites normalCap oppositeCap rn ro hrn hro channel inside hn ho labels)

open Classical in
/-- Both window reads use the same regional factors as the low-entry
numerator. Each read uses its own labels and the region of each axis. -/
theorem selectorLowRegionalWindow_operand
    {M k : ℕ} {Region : Type*}
    (left right : WalshOperandWords (M+k) → ℤ) (QL QR : WalshBandBlock M k)
    (normalL normalR signsL signsR : Fin k → Bool)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (capL capR : Region → ℕ)
    (rL rR : Region) (hrL : rL ∈ regions) (hrR : rR ∈ regions)
    (insideL insideR : Fin k ⊕ Fin k → Prop) [DecidablePred insideL] [DecidablePred insideR]
    (hLN : ∀ j, insideL (.inl j) → binaryLocatorIndex M k QL (.inr j) ∈ sites rL)
    (hLO : ∀ j, insideL (.inr j) → binaryLocatorIndex M k QR (.inr j) ∈ sites rR)
    (hRN : ∀ j, insideR (.inl j) → binaryLocatorIndex M k QR (.inr j) ∈ sites rR)
    (hRO : ∀ j, insideR (.inr j) → binaryLocatorIndex M k QL (.inr j) ∈ sites rL)
    (channel : Finset (LowRunSite M)) :
    let eL := (binaryLocatorIndex M k QL).symm
    let eR := (binaryLocatorIndex M k QR).symm
    let cropL := walshRegionalCrop regions sites capL capR left
    let cropR := walshRegionalCrop regions sites capR capL right
    let labelsL := fun j => (normalL j, signsL j)
    let labelsR := fun j => (normalR j, signsR j)
    let factors := lowRunRawFactors (fun a b => cropL (a,b)) (fun a b => cropR (a,b))
      QL QR normalL normalR signsL signsR
    lowWindowRestrictedMixedRead insideL (capL rL + capR rR) (Sum.elim labelsL labelsR)
      (lowRunChannelRoot false (fun w => cropL (w.1 ∘ eL, w.2 ∘ eR)) channel) =
        lowRunChannelPolynomial false factors.left channel ∧
    lowWindowRestrictedMixedRead insideR (capR rR + capL rL) (Sum.elim labelsR labelsL)
      (lowRunChannelRoot true (fun w => cropR (w.1 ∘ eR, w.2 ∘ eL)) channel) =
        lowRunChannelPolynomial true factors.right channel := by
  exact ⟨lowRunWalshRegionalCrop_subwindow false left (binaryLocatorIndex M k QL)
    (binaryLocatorIndex M k QR) regions sites capL capR rL rR hrL hrR channel insideL hLN hLO
    (Sum.elim (fun j => (normalL j, signsL j)) (fun j => (normalR j, signsR j))),
    lowRunWalshRegionalCrop_subwindow true right (binaryLocatorIndex M k QR)
    (binaryLocatorIndex M k QL) regions sites capR capL rR rL hrR hrL channel insideR hRN hRO
    (Sum.elim (fun j => (normalR j, signsR j)) (fun j => (normalL j, signsL j)))⟩

open Classical in
/-- Instantiate the existing grouped tiled multiplication with one
coefficient observation per stored job. -/
theorem selectorLowWindowTiled_coeff
    {N O : Type*} [Fintype N] [Fintype O] [DecidableEq N] [DecidableEq O]
    {i base j rank rows inner jobs : ℕ}
    (F : ScaledIntegerSelectorFormula i base j rank) (a b : ℝ)
    (hk : 1 < base) (hinner : 0 < inner) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hi : (i : ℝ) = (base : ℝ)^a) (hj : (j : ℝ) = (base : ℝ)^b)
    (inside : N ⊕ O → Prop) [DecidablePred inside] (cap : ℕ)
    (coordinate : Fin inner ≃ LowWindowCoordinate {u // inside u} cap)
    (group : LowWindowMixedGroup inside)
    (labels : Fin rows → N ⊕ O → Bool × Bool)
    (hgroup : ∀ q, lowWindowMixedGroupKey inside (labels q) = group)
    (raw : Fin jobs → ((u : N ⊕ O) → LowWindowLetter u) → ℤ[X]) (degree : ℕ) :
    let anchor := lowWindowMixedGroupAnchor inside group
    let selector : Matrix (Fin rows) (Fin inner) ℤ :=
      fun q s => lowWindowSelectorRow cap
        (Finset.univ.filter fun u : {u // inside u} => lowWindowMixedActive (labels q) u.val = true)
        (coordinate s)
    let stored : Matrix (Fin inner) (Fin jobs) ℤ :=
      fun s job => (lowWindowStoredVector cap group.1
        (lowWindowForward (fun u => lowWindowMixedBasis u.val)
          (lowWindowRestrictedRaw inside (fun u => lowWindowMixedWeight anchor u.val) (raw job)))
        (coordinate s)).coeff degree
    let n := (Nat.log base inner).succ
    let height := ⌊(inner : ℝ)^a⌋₊
    let width := ⌊(inner : ℝ)^b⌋₊
    ∃ (hh : 0 < height) (hw : 0 < width) (hrows : height ≤ i^n) (hcols : width ≤ j^n),
      ∀ q job, F.tiledProduct n height width hh hw hrows hcols selector stored q job =
        (lowWindowRestrictedMixedRead inside cap (labels q) (raw job)).coeff degree := by
  exact lowWindowGroupTiledObserved_correct F a b hk hinner ha hb hi hj inside cap coordinate
    group labels hgroup raw (Polynomial.lcoeff ℤ degree).toAddMonoidHom

/-- The right degree is the residual degree remaining after the channel
shift and the chosen left degree. -/
def selectorLowWindowJobDegree {M degree : ℕ} (right : Bool)
    (job : SelectorLowDotJob M degree) : ℕ :=
  if right then degree-job.1.val.card-job.2.val else job.2.val

/-- Gather one operand of one low-entry degree from existing window
selector outputs. The route may repeat a source slot, allowing reuse
without additional selector products. -/
theorem selectorLowWindowPack_meets
    {lim : Limits} {P : Program} {d entry requests count src capacity dst M k degree : ℕ}
    {μ : ℕ → ℤ} (right : Bool) (factors : LowRunFactors ℤ M k)
    (order : Fin count ≃ SelectorLowDotJob M degree) (rank : ℕ → ℕ)
    (read : SelectorLowDotJob M degree → ℤ[X])
    (he : P[entry]? = some walshGatherBody)
    (hspace : (lim.space : ℤ) ≤ lim.word)
    (hrequests : requests+count ≤ lim.space) (hsrc : src+capacity ≤ lim.space)
    (hdst : dst+count ≤ lim.space)
    (hrd : Apart requests count dst count) (hsd : Apart src capacity dst count)
    (hroute : ∀ i < count, rank i < capacity ∧ μ (requests+i) = (rank i : ℤ))
    (hword : ∀ i < count, |μ (src+rank i)| ≤ lim.word)
    (hselected : ∀ i : Fin count, μ (src+rank i.val) =
      (read (order i)).coeff (selectorLowWindowJobDegree right (order i)))
    (hwindow : ∀ job, read job = lowRunChannelPolynomial right
      (if right then factors.right else factors.left) job.1.val) :
    Meets lim P entry d [requests,count,src,dst] μ (walshGatherTime count) (fun _ out =>
      (∀ i : Fin count, out (dst+i.val) =
        (lowRunChannelPolynomial right (if right then factors.right else factors.left)
          (order i).1.val).coeff (selectorLowWindowJobDegree right (order i))) ∧
      SameOutside μ out dst count) := by
  refine (walshGather_meets rank he hspace hrequests hsrc hdst hrd hsd hroute hword).mono le_rfl ?_
  rintro _ out ⟨_,hout,hframe⟩
  refine ⟨fun i => ?_,hframe⟩
  rw [hout _ i.isLt, hselected i, hwindow]

end APSPResearch

end

/-! ### merged from `SelectorLowLoadedWindow` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Polynomial ThreeSumApsp

/-- Exact coefficient of the private channel's polynomial weight, before
multiplying by a loaded scalar raw operand value. -/
noncomputable def selectorLowPrivateWeight {M k : ℕ} (right : Bool)
    (channel : Finset (LowRunSite M)) (degree : ℕ)
    (outer : LowRunOuterLetters k) (inner : (Fin M → Fin 4) × (Fin M → Fin 3)) : ℤ :=
  (lowRunChannelRoot right (fun w => if w = lowRunJoinOuter inner outer then 1 else 0)
    channel outer).coeff degree

theorem selectorLowChannelRoot_coeff_expand {M k : ℕ} (right : Bool)
    (channel : Finset (LowRunSite M)) (degree : ℕ) (raw : AlignedRawHalf M k → ℤ)
    (outer : LowRunOuterLetters k) :
    (lowRunChannelRoot right raw channel outer).coeff degree =
      ∑ inner : (Fin M → Fin 4) × (Fin M → Fin 3),
        raw (lowRunJoinOuter inner outer) * selectorLowPrivateWeight right channel degree outer inner := by
  classical
  have hInject : Function.Injective (fun (inner : (Fin M → Fin 4) × (Fin M → Fin 3)) => lowRunJoinOuter inner outer) := by
    intro a b hab
    apply Prod.ext <;> funext i
    · exact congrArg (fun w => w.1 (.inl i)) hab
    · exact congrArg (fun w => w.2 (.inl i)) hab
  simp only [selectorLowPrivateWeight,lowRunChannelRoot,finsetSum_coeff,coeff_C_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    have hn : lowRunJoinOuter j outer ≠ lowRunJoinOuter i outer := fun h => hj (hInject h)
    simp [hn]
  · simp

/-- Taking one coefficient through the forward and outside-window contractions
commutes with every integer multiplier. The result names exactly the weighted
raw outer-word observations whose accesses have to be scheduled. -/
theorem selectorLowStoredWindow_coeff_expand
    {I : Type*} [Fintype I] [DecidableEq I] {A : I → Type*} [∀ i, Fintype (A i)]
    (inside : I → Prop) [DecidablePred inside]
    (cap degree : ℕ) (pair : {i // inside i} → Bool)
    (basis : (i : {i // inside i}) → Option Bool → A i.val → ℤ)
    (outsideWeight : (i : {i // ¬inside i}) → A i.val → ℤ)
    (raw : ((i : I) → A i) → ℤ[X])
    (slot : LowWindowCoordinate {i // inside i} cap) :
    (lowWindowStoredVector cap pair
      (lowWindowForward (fun i label letter => C (basis i label letter))
        (lowWindowRestrictedRaw inside (fun i letter => C (outsideWeight i letter)) raw)) slot).coeff degree =
      lowWindowStoredVector cap pair
        (lowWindowForward basis
          (lowWindowRestrictedRaw inside outsideWeight (fun w => (raw w).coeff degree))) slot := by
  classical
  unfold lowWindowStoredVector lowWindowForward lowWindowRestrictedRaw
  have hSign : (∏ i ∈ slot.val, (if pair i then (-1 : ℤ[X]) else 1)) =
      C (∏ i ∈ slot.val, (if pair i then (-1 : ℤ) else 1)) := by
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro i hi
    split <;> simp
  simp only [hSign,coeff_C_mul,finsetSum_coeff,← map_prod C]

theorem selectorLowMixedBasis_C {N O : Type*} (i : N ⊕ O)
    (label : Option Bool) (letter : LowWindowLetter i) :
    C (lowWindowMixedBasis i label letter : ℤ) =
      (lowWindowMixedBasis i label letter : ℤ[X]) := by
  classical
  cases i with
  | inl n =>
      change C (lowWindowNormalBasis label letter : ℤ) = (lowWindowNormalBasis label letter : ℤ[X])
      unfold lowWindowNormalBasis
      split_ifs <;> simp
  | inr o =>
      change C (lowWindowOppositeBasis label letter : ℤ) = (lowWindowOppositeBasis label letter : ℤ[X])
      cases label with
      | none =>
          unfold lowWindowOppositeBasis
          split_ifs <;> simp
      | some bit =>
          cases bit <;> simp only [lowWindowOppositeBasis,map_add,map_sub] <;>
            split_ifs <;> simp

theorem selectorLowMixedWeight_C {N O : Type*} (labels : N ⊕ O → Bool × Bool)
    (i : N ⊕ O) (letter : LowWindowLetter i) :
    C (lowWindowMixedWeight labels i letter : ℤ) =
      (lowWindowMixedWeight labels i letter : ℤ[X]) := by
  classical
  cases i with
  | inl n =>
      simp only [lowWindowMixedWeight]
      rcases h : labels (.inl n) with ⟨a,b⟩
      cases a <;> cases b <;> simp [alignedNormalForm] <;> split_ifs <;> simp
  | inr o =>
      simp only [lowWindowMixedWeight]
      rcases h : labels (.inr o) with ⟨a,b⟩
      cases a <;> cases b <;> simp [alignedOppositeForm] <;> split_ifs <;> simp

abbrev SelectorLowStoredReadIndex (M k : ℕ) (inside : Fin k ⊕ Fin k → Prop) :=
  ((i : {i // inside i}) → LowWindowLetter i.val) ×
  ((i : {i // ¬inside i}) → LowWindowLetter i.val) × ((Fin M → Fin 4) × (Fin M → Fin 3))

def selectorLowStoredReadWord {M k : ℕ} (inside : Fin k ⊕ Fin k → Prop)
    [DecidablePred inside] (idx : SelectorLowStoredReadIndex M k inside) : AlignedRawHalf M k :=
  lowRunJoinOuter idx.2.2 ((lowWindowSplit inside).symm (idx.1,idx.2.1))

noncomputable def selectorLowStoredReadWeight {M k : ℕ} (right : Bool)
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside] (cap degree : ℕ)
    (channel : Finset (LowRunSite M)) (group : LowWindowMixedGroup inside)
    (slot : LowWindowCoordinate {i // inside i} cap)
    (idx : SelectorLowStoredReadIndex M k inside) : ℤ :=
  let outer := (lowWindowSplit inside).symm (idx.1,idx.2.1)
  (∏ i ∈ slot.val, if group.1 i then -1 else 1) *
  (∏ i : {i // inside i}, lowWindowMixedBasis i.val (lowWindowWord group.1 slot.val i) (idx.1 i)) *
  (∏ i : {i // ¬inside i},
    lowWindowMixedWeight (lowWindowMixedGroupAnchor inside group) i.val (idx.2.1 i)) *
  selectorLowPrivateWeight right channel degree outer idx.2.2

/-- The stored coefficient indexed by a window group and rare-set slot is a
weighted sum of precisely the raw operands selected by its factored kernel. -/
theorem selectorLowStoredRead_expand {M k : ℕ} (right : Bool)
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside] (cap degree : ℕ)
    (channel : Finset (LowRunSite M)) (group : LowWindowMixedGroup inside)
    (slot : LowWindowCoordinate {i // inside i} cap) (raw : AlignedRawHalf M k → ℤ) :
    (lowWindowStoredVector cap group.1
      (lowWindowForward (fun i => lowWindowMixedBasis i.val)
        (lowWindowRestrictedRaw inside
          (fun i => lowWindowMixedWeight (lowWindowMixedGroupAnchor inside group) i.val)
          (lowRunChannelRoot right raw channel))) slot).coeff degree =
      ∑ idx : SelectorLowStoredReadIndex M k inside,
        selectorLowStoredReadWeight right inside cap degree channel group slot idx *
          raw (selectorLowStoredReadWord inside idx) := by
  classical
  have hBasis : (fun (i : {i // inside i}) => lowWindowMixedBasis (R := ℤ[X]) i.val) =
      (fun i label letter => C (lowWindowMixedBasis i.val label letter : ℤ)) :=
    funext (fun i => funext (fun label => funext (fun letter => (selectorLowMixedBasis_C i.val label letter).symm)))
  have hOutside : (fun (i : {i // ¬inside i}) => lowWindowMixedWeight (R := ℤ[X])
      (lowWindowMixedGroupAnchor inside group) i.val) =
      (fun i letter => C (lowWindowMixedWeight (lowWindowMixedGroupAnchor inside group) i.val letter : ℤ)) :=
    funext (fun i => funext (fun letter => (selectorLowMixedWeight_C _ i.val letter).symm))
  rw [hBasis,hOutside]
  rw [selectorLowStoredWindow_coeff_expand]
  simp only [lowWindowStoredVector,lowWindowForward,lowWindowRestrictedRaw,
    selectorLowChannelRoot_coeff_expand,Fintype.sum_prod_type,selectorLowStoredReadWeight,
    selectorLowStoredReadWord,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro e _
  ring

/-- Gather weighted loaded coefficients without copying the table or
materializing an intermediate value array. One index may be reused by
many terms or subsequent slot producers. -/
def selectorLowWeightedGatherBody : Stmt :=
  .set 4 (k 0) ;;
  .for 5 (v 0) (
    .set 4 (v 4 +' M (v 2 +' v 5) *' M (v 3 +' M (v 1 +' v 5)))) ;;
  .set 0 (v 4)

def selectorLowWeightedGatherTime (terms : ℕ) : ℕ := 55*terms+25

theorem selectorLowWeightedGather_meets
    {lim : Limits} {P : Program} {d entry terms indices weights base span : ℕ}
    {μ : ℕ → ℤ} (rank : ℕ → ℕ) (weight : ℕ → ℤ)
    (he : P[entry]? = some selectorLowWeightedGatherBody)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hIndexFit : indices+terms ≤ lim.space) (hWeightFit : weights+terms ≤ lim.space)
    (hTableFit : base+span ≤ lim.space)
    (hRead : ∀ j < terms, rank j < span ∧ μ (indices+j) = (rank j : ℤ) ∧ μ (weights+j) = weight j)
    (hWord : ∀ j < terms, |weight j| ≤ lim.word ∧ |μ (base+rank j)| ≤ lim.word)
    (hSum : (∑ j ∈ Finset.range terms, |weight j*μ (base+rank j)|) ≤ lim.word) :
    Meets lim P entry d [terms,indices,weights,base] μ (selectorLowWeightedGatherTime terms)
      (fun ret out => ret = ∑ j ∈ Finset.range terms, weight j*μ (base+rank j) ∧ out = μ) := by
  let prod (j : ℕ) := weight j*μ (base+rank j)
  let sum (j : ℕ) := ∑ i ∈ Finset.range j, prod i
  have hsum (j : ℕ) (hj : j ≤ terms) : |sum j| ≤ lim.word :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.mpr hj) (fun i _ _ => abs_nonneg (prod i))).trans hSum)
  have hprod (j : ℕ) (hj : j < terms) : |prod j| ≤ lim.word :=
    (Finset.single_le_sum (fun i _ => abs_nonneg (prod i)) (Finset.mem_range.mpr hj)).trans hSum
  have hcount : (terms : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  let Inv (j : ℕ) (σ : State) := σ = ⟨frame [terms,indices,weights,base,sum j,j],μ⟩
  unfold selectorLowWeightedGatherBody selectorLowWeightedGatherTime
  light_set (0 : ℤ)
  refine Ends.next (55*terms+10)
    ((Ends.for (Q := Inv terms) Inv terms 44 ?_ ?_ ?_ ?_ hcount ?_).mono le_rfl ?_)
    (by light_time)
  · simp [Inv,sum,update_frame_setLocal]
  · intro j σ hj _ hInv
    subst σ
    obtain ⟨hr,hIdx,hWt⟩ := hRead j hj
    obtain ⟨hW,hR⟩ := hWord j hj
    have hi : ((indices : ℤ)+(j : ℤ)).toNat = indices+j := by omega
    have hw : ((weights : ℤ)+(j : ℤ)).toNat = weights+j := by omega
    have hb : ((base : ℤ)+(rank j : ℤ)).toNat = base+rank j := by omega
    have hIdx' : μ ((indices : ℤ)+(j : ℤ)).toNat = (rank j : ℤ) := by rwa [hi]
    have hWt' : μ ((weights : ℤ)+(j : ℤ)).toNat = weight j := by rwa [hw]
    have hstep : sum (j+1) = sum j + weight j*μ (base+rank j) := Finset.sum_range_succ _ _
    have hWtWord := abs_le.mp hW
    have hRWord := abs_le.mp hR
    have hSum0 := abs_le.mp (hsum j hj.le)
    have hSum1 := abs_le.mp (hsum (j+1) (by omega))
    have hProd := abs_le.mp (hprod j hj)
    dsimp only [prod] at hProd
    light_set (sum (j+1)) using hstep,hi,hw,hb,hIdx,hIdx',hWt,hWt'
    simp [Inv,update_frame_setLocal,setLocal]
  · intro _ _ h
    exact h
  · intro j σ _ _ h
    subst σ
    light_side
  · light_time
  · intro σ h
    subst σ
    have hW := abs_le.mp (hsum terms le_rfl)
    exact Ends.setTo (sum terms) ⟨rfl,rfl⟩ (by light_side) (by light_time)

/-- Run one stored-window slot on a supplied sparse read schedule. Its
omission certificate can use either a zero weight or a zero raw operand.
The reachable physical-table address and exact raw value are explicit. -/
theorem selectorLowStoredRead_meets
    {lim : Limits} {P : Program} {d entry terms indices weights base span M k : ℕ}
    {μ : ℕ → ℤ} (right : Bool) (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside]
    (cap degree : ℕ) (channel : Finset (LowRunSite M)) (group : LowWindowMixedGroup inside)
    (slot : LowWindowCoordinate {i // inside i} cap) (raw : AlignedRawHalf M k → ℤ)
    (job : Fin terms ↪ SelectorLowStoredReadIndex M k inside)
    (rank : ℕ → ℕ) (weight : ℕ → ℤ)
    (he : P[entry]? = some selectorLowWeightedGatherBody)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hIndexFit : indices+terms ≤ lim.space) (hWeightFit : weights+terms ≤ lim.space)
    (hTableFit : base+span ≤ lim.space)
    (hRead : ∀ j < terms, rank j < span ∧ μ (indices+j) = (rank j : ℤ) ∧ μ (weights+j) = weight j)
    (hWord : ∀ j < terms, |weight j| ≤ lim.word ∧ |μ (base+rank j)| ≤ lim.word)
    (hSum : (∑ j ∈ Finset.range terms, |weight j*μ (base+rank j)|) ≤ lim.word)
    (hTerm : ∀ j : Fin terms, weight j.val*μ (base+rank j.val) =
      selectorLowStoredReadWeight right inside cap degree channel group slot (job j) *
        raw (selectorLowStoredReadWord inside (job j)))
    (hOmit : ∀ idx, (∀ j, job j ≠ idx) →
      selectorLowStoredReadWeight right inside cap degree channel group slot idx *
        raw (selectorLowStoredReadWord inside idx) = 0) :
    Meets lim P entry d [terms,indices,weights,base] μ (selectorLowWeightedGatherTime terms)
      (fun ret out => ret = (lowWindowStoredVector cap group.1
        (lowWindowForward (fun i => lowWindowMixedBasis i.val)
          (lowWindowRestrictedRaw inside
            (fun i => lowWindowMixedWeight (lowWindowMixedGroupAnchor inside group) i.val)
            (lowRunChannelRoot right raw channel))) slot).coeff degree ∧ out = μ) := by
  classical
  refine (selectorLowWeightedGather_meets rank weight he hSpace hIndexFit hWeightFit
    hTableFit hRead hWord hSum).mono le_rfl ?_
  intro ret out ⟨hr,hm⟩
  refine ⟨?_,hm⟩
  rw [hr,selectorLowStoredRead_expand,← Fin.sum_univ_eq_sum_range]
  let f := fun idx => selectorLowStoredReadWeight right inside cap degree channel group slot idx *
    raw (selectorLowStoredReadWord inside idx)
  change (∑ j : Fin terms, weight j.val*μ (base+rank j.val)) = ∑ idx, f idx
  simp only [hTerm]
  apply Fintype.sum_of_injective job job.injective
  · intro idx hNone
    exact hOmit idx (fun j hj => hNone ⟨j,hj⟩)
  · intro j
    rfl

/-- On an admitted raw word, a single loaded physical read carries the
unweighted value. The rare-count multiplier belongs in the term weight,
so the direct low-window gather need not materialize weighted operands. -/
theorem selectorLowRegionalPhysicalRead_eq {M k base : ℕ} {Region : Type*} {μ : ℕ → ℤ}
    (right : Bool) (run : ℤ) (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (table : WalshBandTransform ℤ M k)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k)))
    (normalCap oppositeCap : Region → ℕ)
    (normal : Fin (M+k) → Fin 4) (opposite : Fin (M+k) → Fin 3)
    (hc : (alignedNormalPrivate normal).card = M)
    (hg : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) ∈ good)
    (hRun : walshGlobalRun right normal opposite = run)
    (hCrop : ∀ r ∈ regions, (alignedNormalRare normal ∩ sites r).card ≤ normalCap r ∧
      (alignedOppositeRare opposite ∩ sites r).card ≤ oppositeCap r)
    (hLoaded : WalshPhysicalBandTableLoaded μ base good table) :
    let Q : ↥good := ⟨⟨alignedNormalPrivate normal,hc⟩,hg⟩
    let bits := fun j : Fin k => decide
      (normal (APSP.PriceCertificate.binaryLocatorIndex M k Q.val (.inr j)) = 1)
    let mid := (walshRawAddress Γ normal 3,walshRawAddress Γ opposite 2)
    let freq := walshRawAddress Ξ opposite 1
    walshRegionalCrop regions sites normalCap oppositeCap
      (fun w => walshGlobalOperand right good Γ Ξ table run w.1 w.2) (normal,opposite) =
        (2 : ℤ)^(alignedNormalRare normal).card *
          μ (walshPhysicalBandCell base good Q bits freq (if right then mid.swap else mid)) := by
  intro Q bits mid freq
  rw [walshRegionalCrop,if_pos hCrop]
  simp only [walshGlobalOperand,hRun,ite_true]
  rw [walshGlobalRead_of_good right good Γ Ξ table normal opposite hc hg]
  rw [hLoaded Q bits freq (if right then mid.swap else mid)]

/-- Publish one loaded-table contraction directly into the stored-matrix
slot used by the low rectangular multiplier. -/
def selectorLowWeightedSlotBody (pGather : ℕ) : Stmt :=
  .call pGather [v 0,v 1,v 2,v 3] 5 ;;
  .store (v 4) (v 5) ;;
  .set 0 (k 0)

theorem selectorLowWeightedSlot_meets {lim : Limits} {P : Program}
    {d entry pGather terms indices weights base dst : ℕ} {μ : ℕ → ℤ} {value : ℤ}
    (he : P[entry]? = some (selectorLowWeightedSlotBody pGather))
    (hGather : Meets lim P pGather (d+1) [terms,indices,weights,base] μ
      (selectorLowWeightedGatherTime terms) (fun ret out => ret = value ∧ out = μ))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hDst : dst < lim.space)
    (hArgs : ∀ z ∈ ([terms,indices,weights,base] : List ℤ), |z| ≤ lim.word)
    (hValue : |value| ≤ lim.word) (hDepth : d < lim.depth) :
    Meets lim P entry d [terms,indices,weights,base,dst] μ
      (selectorLowWeightedGatherTime terms+35)
      (fun ret out => ret = 0 ∧ out dst = value ∧ SameOutside μ out dst 1) := by
  have hA (z : ℤ) (hz : z ∈ ([terms,indices,weights,base] : List ℤ)) := abs_le.mp (hArgs z hz)
  have hN := hA terms (by simp)
  have hI := hA indices (by simp)
  have hW := hA weights (by simp)
  have hB := hA base (by simp)
  have hV := abs_le.mp hValue
  apply Meets.of_body he
  unfold selectorLowWeightedSlotBody
  refine Ends.callToThen hGather ?_ (by light_side) hDepth (by light_time)
  rintro ret mid ⟨hr,hMid⟩
  subst ret
  subst mid
  light_store dst value
  refine Ends.setTo 0 ⟨rfl,Function.update_self ..,?_⟩ (by light_side) (by light_time)
  intro i hi
  apply Function.update_of_ne
  unfold Outside at hi
  omega

end APSPResearch

end

/-! ### merged from `SelectorLowRootWindowRAM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Polynomial

abbrev SelectorLowRootWindowIndex {k : ℕ} (inside : Fin k ⊕ Fin k → Prop) :=
  ((i : {i // inside i}) → LowWindowLetter i.val) ×
  ((i : {i // ¬inside i}) → LowWindowLetter i.val)

noncomputable def selectorLowRootWindowWeight {k : ℕ}
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside] (cap : ℕ)
    (group : LowWindowMixedGroup inside) (slot : LowWindowCoordinate {i // inside i} cap)
    (idx : SelectorLowRootWindowIndex inside) : ℤ :=
  (∏ i ∈ slot.val, if group.1 i then -1 else 1) *
  (∏ i : {i // inside i}, lowWindowMixedBasis i.val (lowWindowWord group.1 slot.val i) (idx.1 i)) *
  (∏ i : {i // ¬inside i},
    lowWindowMixedWeight (lowWindowMixedGroupAnchor inside group) i.val (idx.2 i))

/-- The sparse outer gather needs only channel roots. It does not enumerate
the inner private words that the earlier transform already contracted. -/
theorem selectorLowRootWindow_expand {k : ℕ}
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside] (cap degree : ℕ)
    (group : LowWindowMixedGroup inside) (slot : LowWindowCoordinate {i // inside i} cap)
    (root : LowRunOuterLetters k → ℤ[X]) :
    (lowWindowStoredVector cap group.1
      (lowWindowForward (fun i => lowWindowMixedBasis i.val)
        (lowWindowRestrictedRaw inside
          (fun i => lowWindowMixedWeight (lowWindowMixedGroupAnchor inside group) i.val)
          root)) slot).coeff degree =
      ∑ idx : SelectorLowRootWindowIndex inside,
        selectorLowRootWindowWeight inside cap group slot idx *
          (root ((lowWindowSplit inside).symm idx)).coeff degree := by
  classical
  have hBasis : (fun (i : {i // inside i}) => lowWindowMixedBasis (R := ℤ[X]) i.val) =
      (fun i label letter => C (lowWindowMixedBasis i.val label letter : ℤ)) :=
    funext (fun i => funext (fun label => funext (fun letter => (selectorLowMixedBasis_C i.val label letter).symm)))
  have hOutside : (fun (i : {i // ¬inside i}) => lowWindowMixedWeight (R := ℤ[X])
      (lowWindowMixedGroupAnchor inside group) i.val) =
      (fun i letter => C (lowWindowMixedWeight (lowWindowMixedGroupAnchor inside group) i.val letter : ℤ)) :=
    funext (fun i => funext (fun letter => (selectorLowMixedWeight_C _ i.val letter).symm))
  rw [hBasis,hOutside,selectorLowStoredWindow_coeff_expand]
  simp only [lowWindowStoredVector,lowWindowForward,lowWindowRestrictedRaw,
    Fintype.sum_prod_type,selectorLowRootWindowWeight,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- Authenticate a sparse weighted sum as the stored window coefficient. -/
theorem selectorLowRootWindow_sum_eq {terms base k : ℕ} {μ : ℕ → ℤ}
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside]
    (cap degree : ℕ) (group : LowWindowMixedGroup inside)
    (slot : LowWindowCoordinate {i // inside i} cap)
    (job : Fin terms ↪ SelectorLowRootWindowIndex inside) (rank : ℕ → ℕ) (weight : ℕ → ℤ)
    (root : LowRunOuterLetters k → ℤ[X]) (factor : ℤ) :
    (∀ j : Fin terms, (root
      ((lowWindowSplit inside).symm (job j))).coeff degree = factor * μ (base+rank j.val)) →
    (∀ j : Fin terms, weight j.val = selectorLowRootWindowWeight inside cap group slot (job j)*factor) →
    (∀ idx, (∀ j, job j ≠ idx) →
      selectorLowRootWindowWeight inside cap group slot idx *
        (root ((lowWindowSplit inside).symm idx)).coeff degree = 0) →
    (∑ j ∈ Finset.range terms, weight j * μ (base+rank j)) = (lowWindowStoredVector cap group.1
        (lowWindowForward (fun i => lowWindowMixedBasis i.val)
          (lowWindowRestrictedRaw inside
            (fun i => lowWindowMixedWeight (lowWindowMixedGroupAnchor inside group) i.val)
            root)) slot).coeff degree := by
  classical
  intro hRoot hWeight hOmit
  rw [selectorLowRootWindow_expand,← Fin.sum_univ_eq_sum_range]
  let f := fun idx => selectorLowRootWindowWeight inside cap group slot idx *
    (root ((lowWindowSplit inside).symm idx)).coeff degree
  change (∑ j : Fin terms, weight j.val*μ (base+rank j.val)) = ∑ idx, f idx
  calc
    _ = ∑ j : Fin terms, f (job j) := Finset.sum_congr rfl (fun j _ => ?_)
    _ = _ := ?_
  · simp only [f,hRoot j,hWeight j]
    ring
  · apply Fintype.sum_of_injective job job.injective
    · intro idx hNone
      exact hOmit idx (fun j hj => hNone ⟨j,hj⟩)
    · intro j
      rfl

/-- Run the checked weighted gather directly on the output of the private
channel transform. Its power-of-two factor is moved into the term weight. -/
theorem selectorLowRootWindowGather_meets
    {lim : Limits} {P : Program} {d entry terms indices weights base span M k : ℕ}
    {μ : ℕ → ℤ} (right : Bool) (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside]
    (cap degree : ℕ) (channel : Finset (LowRunSite M)) (group : LowWindowMixedGroup inside)
    (slot : LowWindowCoordinate {i // inside i} cap) (raw : AlignedRawHalf M k → ℤ)
    (job : Fin terms ↪ SelectorLowRootWindowIndex inside) (rank : ℕ → ℕ) (weight : ℕ → ℤ)
    (he : P[entry]? = some selectorLowWeightedGatherBody)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hIndexFit : indices+terms ≤ lim.space) (hWeightFit : weights+terms ≤ lim.space)
    (hTableFit : base+span ≤ lim.space)
    (hRead : ∀ j < terms, rank j < span ∧ μ (indices+j) = (rank j : ℤ) ∧ μ (weights+j) = weight j)
    (hWord : ∀ j < terms, |weight j| ≤ lim.word ∧ |μ (base+rank j)| ≤ lim.word)
    (hSum : (∑ j ∈ Finset.range terms, |weight j*μ (base+rank j)|) ≤ lim.word) :
    let factor := (2 : ℤ)^((Finset.univ : Finset (Fin M)).filter
      (fun i => (if right then Sum.inl i else Sum.inr i) ∉ channel)).card
    (∀ j : Fin terms, (lowRunChannelRoot right raw channel
      ((lowWindowSplit inside).symm (job j))).coeff degree = factor * μ (base+rank j.val)) →
    (∀ j : Fin terms, weight j.val = selectorLowRootWindowWeight inside cap group slot (job j)*factor) →
    (∀ idx, (∀ j, job j ≠ idx) →
      selectorLowRootWindowWeight inside cap group slot idx *
        (lowRunChannelRoot right raw channel ((lowWindowSplit inside).symm idx)).coeff degree = 0) →
    Meets lim P entry d [terms,indices,weights,base] μ (selectorLowWeightedGatherTime terms)
      (fun ret out => ret = (lowWindowStoredVector cap group.1
        (lowWindowForward (fun i => lowWindowMixedBasis i.val)
          (lowWindowRestrictedRaw inside
            (fun i => lowWindowMixedWeight (lowWindowMixedGroupAnchor inside group) i.val)
            (lowRunChannelRoot right raw channel))) slot).coeff degree ∧ out = μ) := by
  classical
  intro factor hRoot hWeight hOmit
  refine (selectorLowWeightedGather_meets rank weight he hSpace hIndexFit hWeightFit
    hTableFit hRead hWord hSum).mono le_rfl ?_
  intro ret out ⟨hr,hm⟩
  refine ⟨?_,hm⟩
  exact hr.trans (selectorLowRootWindow_sum_eq inside cap degree group slot job rank weight
    (lowRunChannelRoot right raw channel) factor hRoot hWeight hOmit)

/-- A channel coefficient resides in the private scatter block for the
outer word, at its normal channel rank and polynomial degree. -/
def selectorLowRootWindowOffset {M : ℕ} (stride outerRank : ℕ)
    (normalRare : Fin M → Bool) (degree : ℕ) : ℕ :=
  outerRank*(2^M*stride)+(selectorLowPrivateChannelRank normalRare).val*stride+degree

theorem selectorLowRootWindowOffset_lt {M stride degree outerRank count : ℕ}
    (normalRare : Fin M → Bool) (hd : degree < stride) (ho : outerRank < count) :
    selectorLowRootWindowOffset stride outerRank normalRare degree < count*(2^M*stride) := by
  have hInner := Nat.mul_le_mul_right stride
    (Nat.succ_le_of_lt (selectorLowPrivateChannelRank normalRare).isLt)
  have hOuter := Nat.mul_le_mul_right (2^M*stride) (Nat.succ_le_of_lt ho)
  rw [Nat.succ_mul] at hInner hOuter
  unfold selectorLowRootWindowOffset
  omega

/-- Specialize the read-only gather to the packed blocks emitted by the
private scatter, with input offsets authenticated against the outer schedule. -/
theorem selectorLowRootWindowPackedGather_meets
    {lim : Limits} {P : Program} {d entry terms indices weights base stride count M k : ℕ}
    {μ : ℕ → ℤ} (right : Bool) (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside]
    (cap degree : ℕ) (channel : Finset (LowRunSite M)) (group : LowWindowMixedGroup inside)
    (slot : LowWindowCoordinate {i // inside i} cap) (raw : AlignedRawHalf M k → ℤ)
    (job : Fin terms ↪ SelectorLowRootWindowIndex inside)
    (outerRank : LowRunOuterLetters k → Fin count) (weight : ℕ → ℤ)
    (he : P[entry]? = some selectorLowWeightedGatherBody)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hIndexFit : indices+terms ≤ lim.space) (hWeightFit : weights+terms ≤ lim.space)
    (hTableFit : base+count*(2^M*stride) ≤ lim.space) (hDegree : degree < stride) :
    let normalRare := fun i : Fin M => decide ((if right then Sum.inr i else Sum.inl i) ∈ channel)
    let factor := (2 : ℤ)^((Finset.univ : Finset (Fin M)).filter
      (fun i => (if right then Sum.inl i else Sum.inr i) ∉ channel)).card
    let offset := fun outer => selectorLowRootWindowOffset stride (outerRank outer).val normalRare degree
    let rank := fun j => if h : j < terms then offset ((lowWindowSplit inside).symm (job ⟨j,h⟩)) else 0
    (∀ outer, (lowRunChannelRoot right raw channel outer).coeff degree = factor * μ (base+offset outer)) →
    (∀ j : Fin terms, μ (indices+j.val) = (rank j.val : ℤ) ∧ μ (weights+j.val) = weight j.val) →
    (∀ j : Fin terms, weight j.val = selectorLowRootWindowWeight inside cap group slot (job j)*factor) →
    (∀ j < terms, |weight j| ≤ lim.word ∧ |μ (base+rank j)| ≤ lim.word) →
    (∑ j ∈ Finset.range terms, |weight j*μ (base+rank j)|) ≤ lim.word →
    (∀ idx, (∀ j, job j ≠ idx) → selectorLowRootWindowWeight inside cap group slot idx = 0) →
    Meets lim P entry d [terms,indices,weights,base] μ (selectorLowWeightedGatherTime terms)
      (fun ret out => ret = (lowWindowStoredVector cap group.1
        (lowWindowForward (fun i => lowWindowMixedBasis i.val)
          (lowWindowRestrictedRaw inside
            (fun i => lowWindowMixedWeight (lowWindowMixedGroupAnchor inside group) i.val)
            (lowRunChannelRoot right raw channel))) slot).coeff degree ∧ out = μ) := by
  intro normalRare factor offset rank hPacked hRead hWeight hWord hSum hOmit
  refine selectorLowRootWindowGather_meets right inside cap degree channel group slot raw job rank weight
    he hSpace hIndexFit hWeightFit hTableFit ?_ hWord hSum ?_ hWeight ?_
  · intro j hj
    have hp := selectorLowRootWindowOffset_lt normalRare hDegree
      (outerRank ((lowWindowSplit inside).symm (job ⟨j,hj⟩))).isLt
    exact ⟨by simpa [rank,offset,hj] using hp, hRead ⟨j,hj⟩⟩
  · intro j
    simpa [rank,j.isLt] using hPacked ((lowWindowSplit inside).symm (job j))
  · intro idx h
    rw [hOmit idx h,zero_mul]

open Classical in
/-- The exact number of potentially nonzero observations is a product
of the local outer-letter support sizes, with no private-word factor. -/
theorem selectorLowRootWindowSupport_card {k : ℕ}
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside] (cap : ℕ)
    (group : LowWindowMixedGroup inside) (slot : LowWindowCoordinate {i // inside i} cap) :
    Fintype.card {idx : SelectorLowRootWindowIndex inside //
      selectorLowRootWindowWeight inside cap group slot idx ≠ 0} =
      (∏ i : {i // inside i}, (Finset.univ.filter (fun a : LowWindowLetter i.val =>
        (lowWindowMixedBasis i.val (lowWindowWord group.1 slot.val i) a : ℤ) ≠ 0)).card) *
      (∏ i : {i // ¬ inside i}, (Finset.univ.filter (fun a : LowWindowLetter i.val =>
        (lowWindowMixedWeight (lowWindowMixedGroupAnchor inside group) i.val a : ℤ) ≠ 0)).card) := by
  classical
  let wi (i : {i // inside i}) (a : LowWindowLetter i.val) :=
    (lowWindowMixedBasis i.val (lowWindowWord group.1 slot.val i) a : ℤ)
  let wo (i : {i // ¬ inside i}) (a : LowWindowLetter i.val) :=
    (lowWindowMixedWeight (lowWindowMixedGroupAnchor inside group) i.val a : ℤ)
  have hSign : (∏ i ∈ slot.val, if group.1 i then (-1 : ℤ) else 1) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    split <;> decide
  let S (i : {i // inside i}) := Finset.univ.filter (fun a => wi i a ≠ 0)
  let T (i : {i // ¬ inside i}) := Finset.univ.filter (fun a => wo i a ≠ 0)
  let e : {idx : SelectorLowRootWindowIndex inside //
      selectorLowRootWindowWeight inside cap group slot idx ≠ 0} ≃
      ((i : {i // inside i}) → ↥(S i)) × ((i : {i // ¬inside i}) → ↥(T i)) :=
    { toFun := fun idx => by
        have h := idx.property
        simp only [selectorLowRootWindowWeight,mul_ne_zero_iff,Finset.prod_ne_zero_iff,Finset.mem_univ,forall_const] at h
        exact (fun i => ⟨idx.val.1 i,by simpa [S,wi] using h.1.2 i⟩,
          fun i => ⟨idx.val.2 i,by simpa [T,wo] using h.2 i⟩)
      invFun := fun x => ⟨(fun i => (x.1 i).val,fun i => (x.2 i).val),by
        have h₁ (i : {i // inside i}) : wi i (x.1 i).val ≠ 0 := by
          exact (Finset.mem_filter.mp (x.1 i).property).2
        have h₂ (i : {i // ¬inside i}) : wo i (x.2 i).val ≠ 0 := by
          exact (Finset.mem_filter.mp (x.2 i).property).2
        simpa [selectorLowRootWindowWeight,hSign,Finset.prod_ne_zero_iff,wi,wo] using And.intro h₁ h₂⟩
      left_inv := fun idx => Subtype.ext (Prod.eta _)
      right_inv := fun x => Prod.ext (by funext i; exact Subtype.ext rfl)
        (by funext i; exact Subtype.ext rfl) }
  rw [Fintype.card_congr e,Fintype.card_prod,Fintype.card_pi,Fintype.card_pi]
  simp only [Fintype.card_coe]
  rfl

end APSPResearch

end

/-! ### merged from `SelectorLowSparseScheduleRAM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Polynomial

/-- Extend every sparse prefix by one supported outer digit. Its rank
contribution is added and its weight is multiplied into the prefix. -/
def selectorLowSparseExtendBody : Stmt :=
  .for 7 (v 4)
    (.store (v 2 +' v 7) (M (v 0 +' v 7) +' v 5) ;;
     .store (v 3 +' v 7) (M (v 1 +' v 7) *' v 6)) ;;
  .set 0 (k 0)

theorem selectorLowSparseExtend_meets {lim : Limits} {P : Program}
    {d entry srcRank srcWeight dstRank dstWeight count delta : ℕ} {μ : ℕ → ℤ}
    (index : ℕ → ℕ) (weight : ℕ → ℤ) (factor : ℤ)
    (he : P[entry]? = some selectorLowSparseExtendBody)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSR : srcRank+count ≤ lim.space) (hSW : srcWeight+count ≤ lim.space)
    (hDR : dstRank+count ≤ lim.space) (hDW : dstWeight+count ≤ lim.space)
    (hSep : Apart dstRank count dstWeight count)
    (hSource : ∀ j < count,
      (Outside dstRank count (srcRank+j) ∧ Outside dstWeight count (srcRank+j)) ∧
      (Outside dstRank count (srcWeight+j) ∧ Outside dstWeight count (srcWeight+j)))
    (hData : ∀ j < count, μ (srcRank+j) = (index j : ℤ) ∧ μ (srcWeight+j) = weight j)
    (hValues : ∀ j < count, (index j : ℤ)+delta ≤ lim.word ∧ |weight j*factor| ≤ lim.word) :
    Meets lim P entry d [srcRank,srcWeight,dstRank,dstWeight,count,delta,factor] μ (80*count+20)
      (fun _ out =>
        (∀ j < count, out (dstRank+j) = (index j : ℤ)+delta ∧
          out (dstWeight+j) = weight j*factor) ∧
        ∀ i, Outside dstRank count i → Outside dstWeight count i → out i = μ i) := by
  let Inv (j : ℕ) (mem : ℕ → ℤ) :=
    (∀ i < j, mem (dstRank+i) = (index i : ℤ)+delta ∧ mem (dstWeight+i) = weight i*factor) ∧
      ∀ i, Outside dstRank count i → Outside dstWeight count i → mem i = μ i
  have hCount : (count : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorLowSparseExtendBody
  refine Ends.next (80*count+10) (Ends.forScratch [] Inv count 70
    ⟨by simp,fun _ _ _ => rfl⟩ ?_ ?_ (by intros; light_side)
    (by simp) (by simp) hCount ?_) ?_
  · intro j loc mem hj hInv
    obtain ⟨hWritten,hFrame⟩ := hInv
    obtain ⟨⟨hR1,hR2⟩,⟨hW1,hW2⟩⟩ := hSource j hj
    obtain ⟨hR,hW⟩ := hData j hj
    obtain ⟨hRFit,hWFit⟩ := hValues j hj
    have hWBounds := abs_le.mp hWFit
    have hRank : mem (srcRank+j) = (index j : ℤ) := (hFrame _ hR1 hR2).trans hR
    have hWeight : mem (srcWeight+j) = weight j := (hFrame _ hW1 hW2).trans hW
    have hWeightSep : srcWeight+j ≠ dstRank+j := by unfold Outside at hW1; omega
    have hRankAddr : ((srcRank : ℤ)+(j : ℤ)).toNat = srcRank+j := by omega
    have hWeightAddr : ((srcWeight : ℤ)+(j : ℤ)).toNat = srcWeight+j := by omega
    light_store (dstRank+j) ((index j : ℤ)+delta) using hRank,hRankAddr,Nat.cast_add
    light_store (dstWeight+j) (weight j*factor) using hWeight,hWeightAddr,Nat.cast_add,Function.update_of_ne hWeightSep
    refine ⟨?_,?_⟩
    · intro i hi
      have hDifferent : dstRank+i ≠ dstWeight+j := by unfold Apart at hSep; omega
      dsimp only
      by_cases hij : i = j
      · subst i
        simp [Function.update_of_ne hDifferent]
      · have hPrev := hWritten i (by omega)
        constructor
        · rw [Function.update_of_ne hDifferent,Function.update_of_ne (by omega),hPrev.1]
        · rw [Function.update_of_ne (by omega),Function.update_of_ne (by unfold Apart at hSep; omega),
            hPrev.2]
    · intro i hR hW
      dsimp only
      rw [Function.update_of_ne (by unfold Outside at hW; omega),
        Function.update_of_ne (by unfold Outside at hR; omega),hFrame i hR hW]
  · intro loc mem h
    exact Ends.setTo 0 h (by light_side) (by light_time)
  · simp only [Expr.cost]
    omega
  · light_time

/-- Enumerating a product of local supports creates no duplicate terms
when both the prior prefixes and the new digit choices are injective. -/
def selectorLowSparseExtendOrder {A B : Type*} {count choices : ℕ}
    (prior : Fin count ↪ A) (digit : Fin choices ↪ B) :
    Fin (choices*count) ↪ A × B where
  toFun t := (prior (finProdFinEquiv.symm t).2,digit (finProdFinEquiv.symm t).1)
  inj' := by
    intro x y h
    apply finProdFinEquiv.symm.injective
    exact Prod.ext (digit.injective (congrArg Prod.snd h))
      (prior.injective (congrArg Prod.fst h))

theorem selectorLowSparseExtendOrder_covers {A B : Type*} {count choices : ℕ}
    (prior : Fin count ↪ A) (digit : Fin choices ↪ B) (a : A) (b : B)
    (ha : ∃ j, prior j = a) (hb : ∃ i, digit i = b) :
    ∃ t, selectorLowSparseExtendOrder prior digit t = (a,b) := by
  obtain ⟨j,rfl⟩ := ha
  obtain ⟨i,rfl⟩ := hb
  refine ⟨finProdFinEquiv (i,j),?_⟩
  change (prior (finProdFinEquiv.symm (finProdFinEquiv (i,j))).2,
    digit (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1) = _
  rw [Equiv.symm_apply_apply]

/-- Extend the schedule by every supported digit at one coordinate.
Each choice writes one contiguous slab in both output columns. -/
def selectorLowSparseLayerBody (pExtend : ℕ) : Stmt :=
  .for 8 (v 5)
    (.call pExtend [v 0,v 1,v 2 +' v 8 *' v 4,v 3 +' v 8 *' v 4,v 4,
      M (v 6 +' v 8),M (v 7 +' v 8)] 9) ;;
  .set 0 (k 0)

theorem selectorLowSparseLayer_meets {lim : Limits} {P : Program}
    {d entry pExtend srcRank srcWeight dstRank dstWeight count choices deltaPtr factorPtr : ℕ}
    {μ : ℕ → ℤ} (index delta : ℕ → ℕ) (weight factor : ℕ → ℤ)
    (he : P[entry]? = some (selectorLowSparseLayerBody pExtend))
    (hExtend : P[pExtend]? = some selectorLowSparseExtendBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSR : srcRank+count ≤ lim.space) (hSW : srcWeight+count ≤ lim.space)
    (hDR : dstRank+choices*count ≤ lim.space) (hDW : dstWeight+choices*count ≤ lim.space)
    (hD : deltaPtr+choices ≤ lim.space) (hF : factorPtr+choices ≤ lim.space)
    (hSep : Apart dstRank (choices*count) dstWeight (choices*count))
    (hSource : ∀ j < count,
      (Outside dstRank (choices*count) (srcRank+j) ∧ Outside dstWeight (choices*count) (srcRank+j)) ∧
      (Outside dstRank (choices*count) (srcWeight+j) ∧ Outside dstWeight (choices*count) (srcWeight+j)))
    (hChoice : ∀ j < choices,
      (Outside dstRank (choices*count) (deltaPtr+j) ∧ Outside dstWeight (choices*count) (deltaPtr+j)) ∧
      (Outside dstRank (choices*count) (factorPtr+j) ∧ Outside dstWeight (choices*count) (factorPtr+j)))
    (hData : ∀ j < count, μ (srcRank+j) = (index j : ℤ) ∧ μ (srcWeight+j) = weight j)
    (hDigits : ∀ i < choices, μ (deltaPtr+i) = (delta i : ℤ) ∧ μ (factorPtr+i) = factor i)
    (hValues : ∀ i < choices, ∀ j < count,
      (index j : ℤ)+delta i ≤ lim.word ∧ |weight j*factor i| ≤ lim.word) :
    Meets lim P entry d [srcRank,srcWeight,dstRank,dstWeight,count,choices,deltaPtr,factorPtr] μ
      (choices*(80*count+75)+20)
      (fun _ out =>
        (∀ i < choices, ∀ j < count, out (dstRank+i*count+j) = (index j : ℤ)+delta i ∧
          out (dstWeight+i*count+j) = weight j*factor i) ∧
        ∀ i, Outside dstRank (choices*count) i → Outside dstWeight (choices*count) i → out i = μ i) := by
  let Inv (i : ℕ) (mem : ℕ → ℤ) :=
    (∀ a < i, ∀ j < count, mem (dstRank+a*count+j) = (index j : ℤ)+delta a ∧
      mem (dstWeight+a*count+j) = weight j*factor a) ∧
    ∀ a, Outside dstRank (choices*count) a → Outside dstWeight (choices*count) a → mem a = μ a
  have hChoices : (choices : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorLowSparseLayerBody
  refine Ends.next (choices*(80*count+75)+10) (Ends.forScratch [9] Inv choices (80*count+65)
    ⟨by simp,fun _ _ _ => rfl⟩ ?_ ?_ (by intros; light_side)
    (by simp) (by simp) hChoices ?_) ?_
  · intro i loc mem hi hInv
    obtain ⟨hWritten,hFrame⟩ := hInv
    have hEnd := Nat.mul_le_mul_right count (Nat.succ_le_of_lt hi)
    rw [Nat.succ_mul] at hEnd
    have hOffset : 0 ≤ (i : ℤ)*(count : ℤ) := by positivity
    have hRankAddr : (dstRank : ℤ)+(i : ℤ)*(count : ℤ) ≤ lim.word := by
      exact_mod_cast (show ((dstRank+i*count : ℕ) : ℤ) ≤ lim.word by omega)
    have hWeightAddr : (dstWeight : ℤ)+(i : ℤ)*(count : ℤ) ≤ lim.word := by
      exact_mod_cast (show ((dstWeight+i*count : ℕ) : ℤ) ≤ lim.word by omega)
    have hOutsideR (a : ℕ) (ha : Outside dstRank (choices*count) a) :
        Outside (dstRank+i*count) count a := by unfold Outside at *; omega
    have hOutsideW (a : ℕ) (ha : Outside dstWeight (choices*count) a) :
        Outside (dstWeight+i*count) count a := by unfold Outside at *; omega
    have hInputs (j : ℕ) (hj : j < count) :
        (Outside (dstRank+i*count) count (srcRank+j) ∧
          Outside (dstWeight+i*count) count (srcRank+j)) ∧
        (Outside (dstRank+i*count) count (srcWeight+j) ∧
          Outside (dstWeight+i*count) count (srcWeight+j)) := by
      obtain ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩ := hSource j hj
      exact ⟨⟨hOutsideR _ h1,hOutsideW _ h2⟩,⟨hOutsideR _ h3,hOutsideW _ h4⟩⟩
    have hInputData (j : ℕ) (hj : j < count) :
        mem (srcRank+j) = (index j : ℤ) ∧ mem (srcWeight+j) = weight j := by
      obtain ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩ := hSource j hj
      exact ⟨(hFrame _ h1 h2).trans (hData j hj).1,(hFrame _ h3 h4).trans (hData j hj).2⟩
    obtain ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩ := hChoice i hi
    have hDelta : mem ((deltaPtr : ℤ)+(i : ℤ)).toNat = (delta i : ℤ) := by
      rw [show ((deltaPtr : ℤ)+(i : ℤ)).toNat = deltaPtr+i by omega,hFrame _ h1 h2]
      exact (hDigits i hi).1
    have hFactor : mem ((factorPtr : ℤ)+(i : ℤ)).toNat = factor i := by
      rw [show ((factorPtr : ℤ)+(i : ℤ)).toNat = factorPtr+i by omega,hFrame _ h3 h4]
      exact (hDigits i hi).2
    have hDelta' : mem (deltaPtr+i) = (delta i : ℤ) :=
      (hFrame _ h1 h2).trans (hDigits i hi).1
    have hFactor' : mem (factorPtr+i) = factor i :=
      (hFrame _ h3 h4).trans (hDigits i hi).2
    have hCall := selectorLowSparseExtend_meets (d := d+1) (μ := mem)
      (dstRank := dstRank+i*count) (dstWeight := dstWeight+i*count)
      index weight (factor i) hExtend hSpace hSR hSW (by omega) (by omega)
      (by unfold Apart at *; omega) hInputs hInputData (hValues i hi)
    refine Ends.callTo hCall ?_
      (by light_side [hDelta,hFactor,hDelta',hFactor',Nat.cast_add,Nat.cast_mul])
      hDepth (by light_time)
    intro ret out hOut
    refine ⟨?_,?_⟩
    · intro a ha j hj
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ha) with rfl | ha'
      · exact hOut.1 j hj
      · have hPrev := Nat.mul_le_mul_right count (Nat.succ_le_of_lt ha')
        rw [Nat.succ_mul] at hPrev
        have hr : Outside (dstRank+i*count) count (dstRank+a*count+j) := Or.inl (by omega)
        have hw : Outside (dstWeight+i*count) count (dstWeight+a*count+j) := Or.inl (by omega)
        have hr' : Outside (dstWeight+i*count) count (dstRank+a*count+j) := by
          unfold Apart at hSep
          unfold Outside
          omega
        have hw' : Outside (dstRank+i*count) count (dstWeight+a*count+j) := by
          unfold Apart at hSep
          unfold Outside
          omega
        exact ⟨(hOut.2 _ hr hr').trans (hWritten a ha' j hj).1,
          (hOut.2 _ hw' hw).trans (hWritten a ha' j hj).2⟩
    · intro a ha hb
      exact (hOut.2 a (hOutsideR a ha) (hOutsideW a hb)).trans (hFrame a ha hb)
  · intro loc mem h
    exact Ends.setTo 0 h (by light_side) (by light_time)
  · simp only [Expr.cost]
    have h := Nat.mul_le_mul_left choices (show 1+(80*count+65)+7 ≤ 80*count+75 by omega)
    omega
  · omega

/-- With nonempty local supports, intermediate layers are bounded by the
final support size. The total layer fuel is linear in that size times
the number of coordinates. -/
theorem selectorLowSparseLayersTime_le (choices : ℕ → ℕ) (dim : ℕ)
    (hPositive : ∀ i, 0 < choices i) :
    (∑ i ∈ Finset.range dim,
      (choices i*(80*(∏ j ∈ Finset.range i, choices j)+75)+20)) ≤
      175*dim*(∏ j ∈ Finset.range dim, choices j) := by
  let size (i : ℕ) := ∏ j ∈ Finset.range i, choices j
  have hStep (i : ℕ) : size (i+1) = size i*choices i := Finset.prod_range_succ _ _
  have hSize (i : ℕ) : 1 ≤ size i := by
    induction i with
    | zero => simp [size]
    | succ i ih =>
      rw [hStep]
      exact ih.trans (Nat.le_mul_of_pos_right _ (hPositive i))
  have hMono : Monotone size := monotone_nat_of_le_succ fun i =>
    (Nat.le_mul_of_pos_right _ (hPositive i)).trans_eq (hStep i).symm
  calc
    _ ≤ ∑ i ∈ Finset.range dim, 175*size dim := by
      apply Finset.sum_le_sum
      intro i hi
      have hPrev := hSize i
      have hAfter := hSize (i+1)
      have hGrow := hMono (Nat.succ_le_of_lt (Finset.mem_range.mp hi))
      have hLinear := Nat.mul_le_mul_left (choices i) (show 80*size i+75 ≤ 155*size i by omega)
      change choices i*(80*size i+75)+20 ≤ _
      calc
        _ ≤ choices i*(155*size i)+20 := Nat.add_le_add_right hLinear _
        _ = 155*size (i+1)+20 := by rw [hStep]; ring
        _ ≤ 175*size (i+1) := by omega
        _ ≤ _ := Nat.mul_le_mul_left _ hGrow
    _ = _ := by simp only [Finset.sum_const,Finset.card_range,Nat.nsmul_eq_mul]; ring

private def sparseScheduleCoordinate (pLayer : ℕ) : Stmt :=
  .set 10 (M (v 5 +' k 3 *' v 9)) ;;
  .call pLayer [v 0,v 1,v 2,v 3,v 6,v 10,
    M (v 5 +' k 3 *' v 9 +' k 1),M (v 5 +' k 3 *' v 9 +' k 2)] 13 ;;
  .set 11 (v 0) ;;
  .set 12 (v 1) ;;
  .set 0 (v 2) ;;
  .set 1 (v 3) ;;
  .set 2 (v 11) ;;
  .set 3 (v 12) ;;
  .set 6 (v 6 *' v 10)

/-- Alternate the two column pairs while growing the sparse product. The
descriptor row gives the number of choices and their two column bases. -/
def selectorLowSparseScheduleBody (pLayer : ℕ) : Stmt :=
  .while (v 9 <' v 4)
    (sparseScheduleCoordinate pLayer ;; .set 9 (v 9 +' k 1))

theorem selectorLowSparseSchedule_meets {lim : Limits} {P : Program}
    {d entry pLayer rankA weightA rankB weightB dim descriptors : ℕ} {μ : ℕ → ℤ}
    (count choices deltaPtr factorPtr : ℕ → ℕ)
    (indices : ℕ → ℕ → ℕ) (weights : ℕ → ℕ → ℤ)
    (keep : ℕ → Prop)
    (he : P[entry]? = some (selectorLowSparseScheduleBody pLayer))
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSmall : (3 : ℤ) ≤ lim.word) (hDim : (dim : ℤ) ≤ lim.word)
    (hDescriptors : descriptors+3*dim ≤ lim.space)
    (hCount : ∀ i ≤ dim, (count i : ℤ) ≤ lim.word)
    (hRec : ∀ i < dim, count (i+1) = choices i*count i)
    (hWords : ∀ i < dim, (choices i : ℤ) ≤ lim.word)
    (hRead : ∀ i < dim,
      μ (descriptors+3*i) = (choices i : ℤ) ∧ μ (descriptors+3*i+1) = (deltaPtr i : ℤ) ∧
      μ (descriptors+3*i+2) = (factorPtr i : ℤ))
    (hKeep : ∀ i < dim, ∀ j < 3, keep (descriptors+3*i+j))
    (hInitial : ∀ j < count 0, μ (rankA+j) = (indices 0 j : ℤ) ∧ μ (weightA+j) = weights 0 j)
    (hLayer : ∀ i < dim, ∀ mem : ℕ → ℤ,
      (∀ z, keep z → mem z = μ z) →
      (∀ j < count i,
        mem ((selectorLowPrivateBuffers rankA rankB i).1+j) = (indices i j : ℤ) ∧
        mem ((selectorLowPrivateBuffers weightA weightB i).1+j) = weights i j) →
      Meets lim P pLayer (d+1)
        [(selectorLowPrivateBuffers rankA rankB i).1,(selectorLowPrivateBuffers weightA weightB i).1,
         (selectorLowPrivateBuffers rankA rankB i).2,(selectorLowPrivateBuffers weightA weightB i).2,
         count i,choices i,deltaPtr i,factorPtr i] mem (choices i*(80*count i+75)+20)
        (fun _ out => (∀ j < count (i+1),
          out ((selectorLowPrivateBuffers rankA rankB i).2+j) = (indices (i+1) j : ℤ) ∧
          out ((selectorLowPrivateBuffers weightA weightB i).2+j) = weights (i+1) j) ∧
          ∀ z, keep z → out z = mem z)) :
    Meets lim P entry d [rankA,weightA,rankB,weightB,dim,descriptors,count 0] μ
      ((∑ i ∈ Finset.range dim, (choices i*(80*count i+75)+110))+10)
      (fun ret out => ret = ((selectorLowPrivateBuffers rankA rankB dim).1 : ℤ) ∧
        (∀ j < count dim,
          out ((selectorLowPrivateBuffers rankA rankB dim).1+j) = (indices dim j : ℤ) ∧
          out ((selectorLowPrivateBuffers weightA weightB dim).1+j) = weights dim j) ∧
        ∀ z, keep z → out z = μ z) := by
  let r := selectorLowPrivateBuffers rankA rankB
  let w := selectorLowPrivateBuffers weightA weightB
  let args (i : ℕ) (a b c ret : ℤ) : List ℤ :=
    [(r i).1,(w i).1,(r i).2,(w i).2,dim,descriptors,count i,0,0,i,a,b,c,ret]
  let Inv (i : ℕ) (σ : State) :=
    ∃ (a b c ret : ℤ) (mem : ℕ → ℤ), σ = ⟨frame (args i a b c ret),mem⟩ ∧
      (∀ j < count i, mem ((r i).1+j) = (indices i j : ℤ) ∧ mem ((w i).1+j) = weights i j) ∧
      ∀ z, keep z → mem z = μ z
  let fuel (i : ℕ) := choices i*(80*count i+75)+100
  apply Meets.of_body he
  unfold selectorLowSparseScheduleBody
  refine (Ends.while (Q := Inv dim) Inv dim fuel ?_ ?_ ?_).mono ?_ ?_
  · refine ⟨0,0,0,0,μ,?_,hInitial,fun _ _ => rfl⟩
    rw [show args 0 0 0 0 0 =
      ([rankA,weightA,rankB,weightB,dim,descriptors,count 0] : List ℤ) ++ List.replicate 7 0 by
        simp [args,r,w,selectorLowPrivateBuffers,List.replicate_succ]]
    exact congrArg (fun loc => State.mk loc μ)
      (frame_append_zeros [rankA,weightA,rankB,weightB,dim,descriptors,count 0] 7).symm
  · intro i σ hi hInv
    obtain ⟨a,b,c,ret,mem,rfl,hData,hFrame⟩ := hInv
    have hRow (j : ℕ) (hj : j < 3) : mem (descriptors+3*i+j) = μ (descriptors+3*i+j) :=
      hFrame _ (hKeep i hi j hj)
    have hRead0 : mem (descriptors+3*i) = (choices i : ℤ) :=
      (by simpa using hRow 0 (by decide) : mem (descriptors+3*i) = μ (descriptors+3*i)).trans
        (hRead i hi).1
    have hRead1 := (hRow 1 (by decide)).trans (hRead i hi).2.1
    have hRead2 := (hRow 2 (by decide)).trans (hRead i hi).2.2
    have hAddr (j : ℤ) (hj : 0 ≤ j) :
        ((descriptors : ℤ)+3*(i : ℤ)+j).toNat = descriptors+3*i+j.toNat := by omega
    have hAddr0 : ((descriptors : ℤ)+3*(i : ℤ)).toNat = descriptors+3*i := by omega
    have hN := hCount i (by omega)
    have hN' := hCount (i+1) (by omega)
    have hC := hWords i hi
    have hMul : (count i : ℤ)*(choices i : ℤ) = (count (i+1) : ℤ) := by
      rw [hRec i hi,Nat.cast_mul,mul_comm]
    have hRemaining : fuel i = choices i*(80*count i+75)+100 := rfl
    have hCall := hLayer i hi mem hFrame hData
    refine ⟨by light_side [args],by light_side [args],?_⟩
    unfold sparseScheduleCoordinate
    light_set (choices i : ℤ) using args,hAddr0,hRead0
    light_call hCall using args,r,w,hAddr _ (by decide : (0 : ℤ) ≤ 1),hAddr _ (by decide : (0 : ℤ) ≤ 2),hRead1,hRead2 with ret' out hOut
    light_set ((r i).1 : ℤ) using args
    light_set ((w i).1 : ℤ) using args
    light_set ((r i).2 : ℤ) using args
    light_set ((w i).2 : ℤ) using args
    light_set ((r i).1 : ℤ) using args
    light_set ((w i).1 : ℤ) using args
    light_set (count (i+1) : ℤ) using args,hMul
    refine Ends.setTo ((i+1 : ℕ) : ℤ) ?_ (by light_side [args]) (by light_time)
    refine ⟨choices i,(r i).1,(w i).1,ret',out,?_,hOut.1,?_⟩
    · simp [args,r,w,selectorLowPrivateBuffers,setLocal]
    · exact fun z hz => (hOut.2 z hz).trans (hFrame z hz)
  · intro σ hInv
    obtain ⟨a,b,c,ret,mem,rfl,hData,hFrame⟩ := hInv
    exact ⟨by light_side [args],by light_side [args],⟨a,b,c,ret,mem,rfl,hData,hFrame⟩⟩
  · simp only [Cond.cost,Expr.cost]
    have hSum : ∑ i ∈ Finset.range dim, (1+1+1+1+fuel i) ≤
        ∑ i ∈ Finset.range dim, (choices i*(80*count i+75)+110) := by
      apply Finset.sum_le_sum
      intro i _
      dsimp [fuel]
      omega
    omega
  · intro σ hInv
    obtain ⟨a,b,c,ret,mem,rfl,hData,hFrame⟩ := hInv
    exact ⟨rfl,hData,hFrame⟩

/-- Buffer swaps and descriptor loads add linear overhead in the number
of coordinates, which fits the same support-size charge. -/
theorem selectorLowSparseScheduleTime_le (choices : ℕ → ℕ) (dim : ℕ)
    (hPositive : ∀ i, 0 < choices i) :
    (∑ i ∈ Finset.range dim,
      (choices i*(80*(∏ j ∈ Finset.range i, choices j)+75)+110))+10 ≤
      265*dim*(∏ j ∈ Finset.range dim, choices j)+10 := by
  let size := ∏ j ∈ Finset.range dim, choices j
  have hSize : 1 ≤ size := Nat.one_le_iff_ne_zero.mpr (by
    unfold size
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => (hPositive j).ne'))
  have hDim : dim ≤ dim*size := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left dim hSize
  have hLayer := selectorLowSparseLayersTime_le choices dim hPositive
  change _ ≤ 265*dim*size+10
  change _ ≤ 175*dim*size at hLayer
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,Nat.nsmul_eq_mul] at hLayer
  simp_rw [show ∀ t : ℕ, t+110 = (t+20)+90 by omega,Finset.sum_add_distrib]
  simp only [Finset.sum_const,Finset.card_range,Nat.nsmul_eq_mul]
  rw [Nat.mul_assoc 175 dim size] at hLayer
  rw [Nat.mul_assoc 265 dim size]
  omega

/-- Run the fixed sparse layer at every coordinate. The recurrence is
specified on the contiguous choice slabs emitted by the layer. -/
theorem selectorLowSparseScheduleLayers_meets {lim : Limits} {P : Program}
    {d entry pLayer pExtend rankA weightA rankB weightB dim descriptors : ℕ} {μ : ℕ → ℤ}
    (count choices deltaPtr factorPtr : ℕ → ℕ) (delta : ℕ → ℕ → ℕ)
    (factor : ℕ → ℕ → ℤ) (indices : ℕ → ℕ → ℕ) (weights : ℕ → ℕ → ℤ)
    (keep : ℕ → Prop)
    (he : P[entry]? = some (selectorLowSparseScheduleBody pLayer))
    (hLayer : P[pLayer]? = some (selectorLowSparseLayerBody pExtend))
    (hExtend : P[pExtend]? = some selectorLowSparseExtendBody)
    (hDepth : d+1 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSmall : (3 : ℤ) ≤ lim.word) (hDim : (dim : ℤ) ≤ lim.word)
    (hDescriptors : descriptors+3*dim ≤ lim.space)
    (hCount : ∀ i ≤ dim, (count i : ℤ) ≤ lim.word)
    (hRec : ∀ i < dim, count (i+1) = choices i*count i)
    (hWords : ∀ i < dim, (choices i : ℤ) ≤ lim.word)
    (hRead : ∀ i < dim,
      μ (descriptors+3*i) = (choices i : ℤ) ∧ μ (descriptors+3*i+1) = (deltaPtr i : ℤ) ∧
      μ (descriptors+3*i+2) = (factorPtr i : ℤ))
    (hKeep : ∀ i < dim, ∀ j < 3, keep (descriptors+3*i+j))
    (hInitial : ∀ j < count 0, μ (rankA+j) = (indices 0 j : ℤ) ∧ μ (weightA+j) = weights 0 j)
    (hBuffers : ∀ i ≤ dim,
      (selectorLowPrivateBuffers rankA rankB i).1+count i ≤ lim.space ∧
      (selectorLowPrivateBuffers weightA weightB i).1+count i ≤ lim.space)
    (hOutputSep : ∀ i ≤ dim, Apart (selectorLowPrivateBuffers rankA rankB i).1 (count i)
        (selectorLowPrivateBuffers weightA weightB i).1 (count i))
    (hInputSep : ∀ i < dim, ∀ j < count i,
      let r := selectorLowPrivateBuffers rankA rankB i
      let w := selectorLowPrivateBuffers weightA weightB i
      (Outside r.2 (count (i+1)) (r.1+j) ∧ Outside w.2 (count (i+1)) (r.1+j)) ∧
      (Outside r.2 (count (i+1)) (w.1+j) ∧ Outside w.2 (count (i+1)) (w.1+j)))
    (hKeepSep : ∀ i < dim, ∀ z, keep z →
      Outside (selectorLowPrivateBuffers rankA rankB i).2 (count (i+1)) z ∧
        Outside (selectorLowPrivateBuffers weightA weightB i).2 (count (i+1)) z)
    (hLocal : ∀ i < dim, deltaPtr i+choices i ≤ lim.space ∧ factorPtr i+choices i ≤ lim.space)
    (hLocalKeep : ∀ i < dim, ∀ a < choices i, keep (deltaPtr i+a) ∧ keep (factorPtr i+a))
    (hLocalData : ∀ i < dim, ∀ a < choices i,
      μ (deltaPtr i+a) = (delta i a : ℤ) ∧ μ (factorPtr i+a) = factor i a)
    (hValues : ∀ i < dim, ∀ a < choices i, ∀ j < count i,
      (indices i j : ℤ)+delta i a ≤ lim.word ∧ |weights i j*factor i a| ≤ lim.word)
    (hTransition : ∀ i < dim, ∀ a < choices i, ∀ j < count i,
      indices (i+1) (a*count i+j) = indices i j+delta i a ∧
      weights (i+1) (a*count i+j) = weights i j*factor i a) :
    Meets lim P entry d [rankA,weightA,rankB,weightB,dim,descriptors,count 0] μ
      ((∑ i ∈ Finset.range dim, (choices i*(80*count i+75)+110))+10)
      (fun ret out => ret = ((selectorLowPrivateBuffers rankA rankB dim).1 : ℤ) ∧
        (∀ j < count dim,
          out ((selectorLowPrivateBuffers rankA rankB dim).1+j) = (indices dim j : ℤ) ∧
          out ((selectorLowPrivateBuffers weightA weightB dim).1+j) = weights dim j) ∧
        ∀ z, keep z → out z = μ z) := by
  refine selectorLowSparseSchedule_meets count choices deltaPtr factorPtr indices weights keep
    he (by omega) hSpace hSmall hDim hDescriptors hCount hRec hWords hRead hKeep hInitial ?_
  intro i hi mem hFrame hInput
  let r := selectorLowPrivateBuffers rankA rankB i
  let w := selectorLowPrivateBuffers weightA weightB i
  have hr : (selectorLowPrivateBuffers rankA rankB (i+1)).1 = r.2 := rfl
  have hw : (selectorLowPrivateBuffers weightA weightB (i+1)).1 = w.2 := rfl
  have hNext : r.2+choices i*count i ≤ lim.space ∧ w.2+choices i*count i ≤ lim.space := by
    rw [← hRec i hi,← hr,← hw]
    exact hBuffers (i+1) (by omega)
  have hSep : Apart r.2 (choices i*count i) w.2 (choices i*count i) := by
    rw [← hRec i hi,← hr,← hw]
    exact hOutputSep (i+1) (by omega)
  have hOutside (z : ℕ) (hz : keep z) :
      Outside r.2 (choices i*count i) z ∧ Outside w.2 (choices i*count i) z := by
    rw [← hRec i hi]
    exact hKeepSep i hi z hz
  have hSource (j : ℕ) (hj : j < count i) :
      (Outside r.2 (choices i*count i) (r.1+j) ∧
       Outside w.2 (choices i*count i) (r.1+j)) ∧
      (Outside r.2 (choices i*count i) (w.1+j) ∧
       Outside w.2 (choices i*count i) (w.1+j)) := by
    rw [← hRec i hi]
    exact hInputSep i hi j hj
  have hRun := selectorLowSparseLayer_meets (d := d+1) (μ := mem)
    (dstRank := r.2) (dstWeight := w.2) (indices i) (delta i) (weights i) (factor i)
    hLayer hExtend hDepth hSpace (hBuffers i (by omega)).1 (hBuffers i (by omega)).2
    hNext.1 hNext.2 (hLocal i hi).1 (hLocal i hi).2 hSep hSource
    (fun a ha => ⟨hOutside _ (hLocalKeep i hi a ha).1,hOutside _ (hLocalKeep i hi a ha).2⟩)
    hInput (fun a ha => ⟨(hFrame _ (hLocalKeep i hi a ha).1).trans (hLocalData i hi a ha).1,
      (hFrame _ (hLocalKeep i hi a ha).2).trans (hLocalData i hi a ha).2⟩) (hValues i hi)
  refine hRun.mono le_rfl ?_
  intro _ out h
  refine ⟨?_,fun z hz => h.2 z (hOutside z hz).1 (hOutside z hz).2⟩
  intro j hj
  rw [hRec i hi] at hj
  have hp : 0 < count i := by
    by_contra! hzero
    have heq : count i = 0 := by omega
    simp [heq] at hj
  let a := j / count i
  let b := j % count i
  have ha : a < choices i := by
    dsimp [a]
    rw [Nat.div_lt_iff_lt_mul hp]
    simpa [Nat.mul_comm] using hj
  have hb : b < count i := Nat.mod_lt _ hp
  have hAddr : a*count i+b = j := by
    simpa [a,b,Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div j (count i)
  have hData := h.1 a ha b hb
  have hStep := hTransition i hi a ha b hb
  rw [hAddr] at hStep
  change out (r.2+a*count i+b) = _ ∧ out (w.2+a*count i+b) = _ at hData
  rw [Nat.add_assoc,hAddr,Nat.add_assoc,hAddr] at hData
  exact ⟨hData.1.trans (by exact_mod_cast hStep.1.symm),hData.2.trans hStep.2.symm⟩

/-- The write position of a nonzero local digit is the number of
nonzero weights at smaller digits. -/
def selectorLowLocalSupportCount (weight : ℕ → ℤ) : ℕ → ℕ
  | 0 => 0
  | j+1 => selectorLowLocalSupportCount weight j + if weight j = 0 then 0 else 1

theorem selectorLowLocalSupportCount_le (weight : ℕ → ℤ) (n : ℕ) :
    selectorLowLocalSupportCount weight n ≤ n := by
  induction n with
  | zero => rfl
  | succ n ih => unfold selectorLowLocalSupportCount; split <;> omega

theorem selectorLowLocalSupportCount_mono (weight : ℕ → ℤ) :
    Monotone (selectorLowLocalSupportCount weight) :=
  monotone_nat_of_le_succ fun j => by
    rw [selectorLowLocalSupportCount]
    split <;> omega

theorem selectorLowLocalSupportCount_exact (weight : ℕ → ℤ) (radix : ℕ) :
    selectorLowLocalSupportCount weight radix =
      ((Finset.range radix).filter (fun j => weight j ≠ 0)).card := by
  induction radix with
  | zero => simp [selectorLowLocalSupportCount]
  | succ radix ih =>
    rw [selectorLowLocalSupportCount,Finset.range_add_one,Finset.filter_insert,ih]
    by_cases h : weight radix = 0
    · simp [h]
    · have hn : radix ∉ (Finset.range radix).filter (fun j => weight j ≠ 0) := by simp
      simp [h,Finset.card_insert_of_notMem hn]

theorem selectorLowLocalSupportCount_covers (weight : ℕ → ℤ) (radix q : ℕ)
    (hq : q < selectorLowLocalSupportCount weight radix) :
    ∃ j < radix, weight j ≠ 0 ∧ selectorLowLocalSupportCount weight j = q := by
  induction radix with
  | zero => simp [selectorLowLocalSupportCount] at hq
  | succ radix ih =>
    by_cases h : q < selectorLowLocalSupportCount weight radix
    · obtain ⟨j,hj,hw,hj'⟩ := ih h
      exact ⟨j,by omega,hw,hj'⟩
    · rw [selectorLowLocalSupportCount] at hq
      split at hq
      · omega
      · exact ⟨radix,by omega,by assumption,by omega⟩

/-- Scan a coordinate's dense local weight row, writing only the supported
digits as rank contributions and weights. -/
def selectorLowLocalSupportBody : Stmt :=
  .for 5 (v 1)
    (.set 7 (M (v 0 +' v 5)) ;;
     .ite (v 7 =' k 0) .skip
       (.store (v 2 +' v 6) (v 5 *' v 4) ;;
        .store (v 3 +' v 6) (v 7) ;;
        .set 6 (v 6 +' k 1))) ;;
  .set 0 (v 6)

theorem selectorLowLocalSupport_meets {lim : Limits} {P : Program}
    {d entry src radix dstRank dstWeight stride : ℕ} {μ : ℕ → ℤ}
    (weight : ℕ → ℤ)
    (he : P[entry]? = some selectorLowLocalSupportBody)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : (1 : ℤ) ≤ lim.word)
    (hSrc : src+radix ≤ lim.space)
    (hDR : dstRank+radix ≤ lim.space) (hDW : dstWeight+radix ≤ lim.space)
    (hSep : Apart dstRank radix dstWeight radix)
    (hSR : Apart src radix dstRank radix) (hSW : Apart src radix dstWeight radix)
    (hData : ∀ j < radix, μ (src+j) = weight j ∧ |weight j| ≤ lim.word)
    (hStride : ((radix*stride : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P entry d [src,radix,dstRank,dstWeight,stride] μ (90*radix+20)
      (fun ret out => ret = (selectorLowLocalSupportCount weight radix : ℤ) ∧
        (∀ j < radix, weight j ≠ 0 →
          out (dstRank+selectorLowLocalSupportCount weight j) = ((j*stride : ℕ) : ℤ) ∧
          out (dstWeight+selectorLowLocalSupportCount weight j) = weight j) ∧
        ∀ a, Outside dstRank radix a → Outside dstWeight radix a → out a = μ a) := by
  let size := selectorLowLocalSupportCount weight
  let args (j : ℕ) (last : ℤ) : List ℤ :=
    [src,radix,dstRank,dstWeight,stride,j,size j,last]
  let Inv (j : ℕ) (σ : State) :=
    ∃ (last : ℤ) (mem : ℕ → ℤ), σ = ⟨frame (args j last),mem⟩ ∧
      (∀ a < j, weight a ≠ 0 →
        mem (dstRank+size a) = ((a*stride : ℕ) : ℤ) ∧ mem (dstWeight+size a) = weight a) ∧
      ∀ a, Outside dstRank radix a → Outside dstWeight radix a → mem a = μ a
  have hRadix : (radix : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorLowLocalSupportBody
  refine Ends.pieceThen (T₁ := 90*radix+10)
    (Ends.for (Q := Inv radix) Inv radix 80 ?_ ?_ ?_ ?_ hRadix ?_) ?_ ?_
  · refine ⟨0,μ,?_,by simp,fun _ _ _ => rfl⟩
    change (⟨Function.update (frame [↑src,↑radix,↑dstRank,↑dstWeight,↑stride]) 5 0,μ⟩ : State)
      = ⟨frame (args 0 0),μ⟩
    rw [update_frame_setLocal]
    exact congrArg (fun loc => State.mk loc μ)
      (frame_append_zeros [↑src,↑radix,↑dstRank,↑dstWeight,↑stride,0] 2).symm
  · intro j σ hj _ hInv
    obtain ⟨last,mem,rfl,hWritten,hFrame⟩ := hInv
    have hRank := selectorLowLocalSupportCount_le weight j
    have hRank' := selectorLowLocalSupportCount_le weight (j+1)
    change size j ≤ j at hRank
    change size (j+1) ≤ j+1 at hRank'
    have hRead : mem (src+j) = weight j :=
      (hFrame _ (by unfold Outside Apart at *; omega)
        (by unfold Outside Apart at *; omega)).trans (hData j hj).1
    have hAddr : ((src : ℤ)+(j : ℤ)).toNat = src+j := by omega
    have hProduct : ((j*stride : ℕ) : ℤ) ≤ lim.word :=
      (Nat.cast_le.mpr (Nat.mul_le_mul_right stride hj.le)).trans hStride
    have hProductZ : 0 ≤ (j : ℤ)*(stride : ℤ) := by positivity
    have hWeight := abs_le.mp (hData j hj).2
    light_set (weight j) using args,hAddr,hRead
    refine Ends.iteLast ?_ ?_ (by light_side [args]) (by light_time)
    · intro hZero
      have hz : weight j = 0 := by simpa [args,Cond.Holds,Expr.val,Op.eval] using hZero
      have hs : size (j+1) = size j := by simp [size,selectorLowLocalSupportCount,hz]
      apply Ends.skip
      refine ⟨rfl,weight j,mem,?_,?_,hFrame⟩
      · simp [args,hs,update_frame_setLocal,setLocal]
      · intro a ha ha'
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ha) with rfl | hPrev
        · exact (ha' hz).elim
        · exact hWritten a hPrev ha'
    · intro hNonzero
      have hn : weight j ≠ 0 := by simpa [args,Cond.Holds,Expr.val,Op.eval] using hNonzero
      have hs : size (j+1) = size j+1 := by simp [size,selectorLowLocalSupportCount,hn]
      have hsZ : (size (j+1) : ℤ) = (size j : ℤ)+1 := by exact_mod_cast hs
      rw [Nat.cast_mul] at hProduct
      light_store (dstRank+size j) ((j*stride : ℕ) : ℤ) using args,Nat.cast_add,Nat.cast_mul
      light_store (dstWeight+size j) (weight j) using args,Nat.cast_add
      refine Ends.setTo (size (j+1) : ℤ) ?_ (by light_side [args,hsZ]) (by light_time)
      refine ⟨rfl,weight j,Function.update
        (Function.update mem (dstRank+size j) ((j*stride : ℕ) : ℤ))
        (dstWeight+size j) (weight j),?_,?_,?_⟩
      · simp [args,update_frame_setLocal,setLocal]
      · intro a ha ha'
        have hA : size a ≤ a := selectorLowLocalSupportCount_le weight a
        have hDiff : dstRank+size a ≠ dstWeight+size j := by
          unfold Apart at hSep
          omega
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ha) with rfl | hPrev
        · simp [Function.update_of_ne hDiff]
        · have hOld := hWritten a hPrev ha'
          have hMono := selectorLowLocalSupportCount_mono weight (Nat.succ_le_of_lt hPrev)
          change size (a+1) ≤ size j at hMono
          have hNext : size (a+1) = size a+1 := by simp [size,selectorLowLocalSupportCount,ha']
          have hApart : dstWeight+size a ≠ dstRank+size j := by
            unfold Apart at hSep
            omega
          exact ⟨by rw [Function.update_of_ne hDiff,Function.update_of_ne (by omega),hOld.1],
            by rw [Function.update_of_ne (by omega),Function.update_of_ne hApart,hOld.2]⟩
      · intro a ha hb
        rw [Function.update_of_ne (by unfold Outside at hb; omega),
          Function.update_of_ne (by unfold Outside at ha; omega),hFrame a ha hb]
  · intro σ _ hInv
    obtain ⟨last,mem,rfl,hWritten,hFrame⟩ := hInv
    exact ⟨last,mem,rfl,hWritten,hFrame⟩
  · intro j σ hj _ hInv
    obtain ⟨last,mem,rfl,_,_⟩ := hInv
    light_side [args]
  · light_time
  · intro σ hInv
    obtain ⟨last,mem,rfl,hWritten,hFrame⟩ := hInv
    exact Ends.setTo (size radix : ℤ) ⟨rfl,hWritten,hFrame⟩
      (by light_side [args]) (by light_time)
  · light_time

inductive SelectorLowLocalRow
  | insideNormal
  | insideOpposite
  | outsideNormal
  | outsideOpposite

def selectorLowLocalRowBit (b : Bool) : ℤ := if b then 1 else 0

private def selectorLowLocalRowExprs : SelectorLowLocalRow → List Expr
  | .insideNormal => [v 1 *' (k 1 -' v 2),v 1 *' v 2,k 0,k 1 -' v 1]
  | .insideOpposite => [v 1,v 1 *' (k 1 -' k 2 *' v 2),v 1 -' k 1]
  | .outsideNormal => [k 1 -' v 1,v 1,k 0,(k 1 -' v 2) *' (k 1 -' k 2 *' v 1)]
  | .outsideOpposite => [k 1,k 1 -' k 2 *' v 2,v 1 *' (k 2 *' v 2 -' k 1)]

/-- In an inside row the flags specify whether the label is common and
its pair bit. Outside rows use the two ordinary-label bits directly. -/
def selectorLowLocalRowWords (kind : SelectorLowLocalRow) (a b : Bool) : List ℤ :=
  match kind with
  | .insideNormal => List.ofFn (lowWindowNormalBasis (if a then some b else none))
  | .insideOpposite => List.ofFn (lowWindowOppositeBasis (if a then some b else none))
  | .outsideNormal => List.ofFn fun j : Fin 4 =>
    alignedNormalForm (some (a,b)) (fun k => if k = j then 1 else 0)
  | .outsideOpposite => List.ofFn fun j : Fin 3 =>
    alignedOppositeForm (some (a,b)) (fun k => if k = j then 1 else 0)

def selectorLowLocalRowBody (kind : SelectorLowLocalRow) : Stmt :=
  selectorArenaEmit (v 0) 0 (selectorLowLocalRowExprs kind)

private theorem selectorLowLocalRow_length (kind : SelectorLowLocalRow) (a b : Bool) :
    (selectorLowLocalRowExprs kind).length = (selectorLowLocalRowWords kind a b).length := by
  cases kind <;> simp [selectorLowLocalRowExprs,selectorLowLocalRowWords]

set_option maxHeartbeats 800000 in
/-- Build the dense local row from two booleans with constant RAM cost. -/
theorem selectorLowLocalRow_meets {lim : Limits} {P : Program}
    {d entry dst : ℕ} {μ : ℕ → ℤ}
    (kind : SelectorLowLocalRow) (a b : Bool)
    (he : P[entry]? = some (selectorLowLocalRowBody kind))
    (hDst : dst+(selectorLowLocalRowWords kind a b).length ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hTwo : (2 : ℤ) ≤ lim.word) :
    Meets lim P entry d [dst,selectorLowLocalRowBit a,selectorLowLocalRowBit b] μ 60
      (fun _ out => Seg out dst (selectorLowLocalRowWords kind a b) ∧
        SameOutside μ out dst (selectorLowLocalRowWords kind a b).length) := by
  let exprs := selectorLowLocalRowExprs kind
  let words := selectorLowLocalRowWords kind a b
  let loc : List ℤ := [dst,selectorLowLocalRowBit a,selectorLowLocalRowBit b]
  have hLen : exprs.length = words.length := selectorLowLocalRow_length kind a b
  have hTime : selectorArenaEmitTime (v 0) exprs ≤ 60 := by
    cases kind <;> decide
  apply Meets.of_body he
  unfold selectorLowLocalRowBody
  refine (selectorArenaEmit_ends loc (v 0) dst 0 exprs words μ hLen
    (by simpa only [Nat.add_zero,hLen] using hDst)
    hSpace (by intro; light_side [loc]) ?_).mono hTime ?_
  · intro i hi mem
    have hi' : i < 4 := by
      cases kind <;> simp [exprs,selectorLowLocalRowExprs] at hi <;> omega
    cases kind <;> cases a <;> cases b <;> interval_cases i
    all_goals have hiLocal := hi
    all_goals simp [exprs,selectorLowLocalRowExprs] at hiLocal
    all_goals norm_num [exprs,words,loc,selectorLowLocalRowExprs,selectorLowLocalRowWords,
        selectorLowLocalRowBit,lowWindowNormalBasis,lowWindowOppositeBasis,
        alignedNormalForm,alignedOppositeForm,Expr.Gives,abs_le,List.get_eq_getElem]
    all_goals repeat' apply And.intro
    all_goals first | omega | decide
  · intro out h
    simpa [hLen] using h

/-- Materialize a coordinate row and immediately compact its nonzero
digits into the two columns consumed by the sparse layer. -/
def selectorLowLocalSupportBuildBody (pRow pCompact : ℕ) : Stmt :=
  .call pRow [v 0,v 1,v 2] 7 ;;
  .call pCompact [v 0,v 6,v 3,v 4,v 5] 0

theorem selectorLowLocalSupportBuild_meets {lim : Limits} {P : Program}
    {d entry pRow pCompact scratch dstRank dstWeight stride : ℕ} {μ : ℕ → ℤ}
    (kind : SelectorLowLocalRow) (a b : Bool)
    (he : P[entry]? = some (selectorLowLocalSupportBuildBody pRow pCompact))
    (hRow : P[pRow]? = some (selectorLowLocalRowBody kind))
    (hCompact : P[pCompact]? = some selectorLowLocalSupportBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hTwo : (2 : ℤ) ≤ lim.word) :
    let words := selectorLowLocalRowWords kind a b
    let radix := words.length
    let weight := fun j => words[j]?.getD 0
    scratch+radix ≤ lim.space → dstRank+radix ≤ lim.space → dstWeight+radix ≤ lim.space →
    Apart dstRank radix dstWeight radix → Apart scratch radix dstRank radix →
    Apart scratch radix dstWeight radix →
    ((radix*stride : ℕ) : ℤ) ≤ lim.word →
    (∀ j < radix, |weight j| ≤ lim.word) →
    Meets lim P entry d [scratch,selectorLowLocalRowBit a,selectorLowLocalRowBit b,
      dstRank,dstWeight,stride,radix] μ (90*radix+125)
      (fun ret out => ret = (selectorLowLocalSupportCount weight radix : ℤ) ∧
        (∀ j < radix, weight j ≠ 0 →
          out (dstRank+selectorLowLocalSupportCount weight j) = ((j*stride : ℕ) : ℤ) ∧
          out (dstWeight+selectorLowLocalSupportCount weight j) = weight j) ∧
        ∀ j, Outside scratch radix j → Outside dstRank radix j → Outside dstWeight radix j →
          out j = μ j) := by
  intro words radix weight hScratch hDR hDW hSep hSR hSW hStride hValues
  have hRowCall := selectorLowLocalRow_meets (d := d+1) (μ := μ) kind a b
    hRow hScratch hSpace hTwo
  apply Meets.of_body he
  unfold selectorLowLocalSupportBuildBody
  refine Ends.callToThen hRowCall ?_ (by light_side) hDepth (by light_time)
  intro ret mem ⟨hWords,hFrame⟩
  have hData (j : ℕ) (hj : j < radix) : mem (scratch+j) = weight j ∧ |weight j| ≤ lim.word := by
    refine ⟨?_,hValues j hj⟩
    exact (hWords.get hj).trans (by simp [weight,words,List.getElem?_eq_getElem hj])
  have hRun := selectorLowLocalSupport_meets (d := d+1) weight hCompact hSpace
    (by omega) hScratch hDR hDW hSep hSR hSW hData hStride
  refine Ends.callTo hRun ?_ (by light_side) hDepth (by light_time)
  intro r out ⟨hCount,hDigits,hKept⟩
  exact ⟨hCount,hDigits,fun j hS hR hW => (hKept j hR hW).trans (hFrame j hS)⟩

/-- Build one coordinate's compact support and write the descriptor used
by the sparse schedule controller. -/
def selectorLowLocalSupportRecordBody (pBuild : ℕ) : Stmt :=
  .call pBuild [v 0,v 1,v 2,v 3,v 4,v 5,v 6] 8 ;;
  .store (v 7) (v 8) ;;
  .store (v 7 +' k 1) (v 3) ;;
  .store (v 7 +' k 2) (v 4) ;;
  .set 0 (k 0)

theorem selectorLowLocalSupportRecord_meets {lim : Limits} {P : Program}
    {d entry pBuild pRow pCompact scratch dstRank dstWeight stride descriptor : ℕ}
    {μ : ℕ → ℤ} (kind : SelectorLowLocalRow) (a b : Bool)
    (he : P[entry]? = some (selectorLowLocalSupportRecordBody pBuild))
    (hBuild : P[pBuild]? = some (selectorLowLocalSupportBuildBody pRow pCompact))
    (hRow : P[pRow]? = some (selectorLowLocalRowBody kind))
    (hCompact : P[pCompact]? = some selectorLowLocalSupportBody)
    (hDepth : d+1 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hTwo : (2 : ℤ) ≤ lim.word) (hDesc : descriptor+3 ≤ lim.space) :
    let words := selectorLowLocalRowWords kind a b
    let radix := words.length
    let weight := fun j => words[j]?.getD 0
    let count := selectorLowLocalSupportCount weight radix
    scratch+radix ≤ lim.space → dstRank+radix ≤ lim.space → dstWeight+radix ≤ lim.space →
    Apart dstRank radix dstWeight radix → Apart scratch radix dstRank radix →
    Apart scratch radix dstWeight radix →
    Apart descriptor 3 dstRank radix → Apart descriptor 3 dstWeight radix →
    ((radix*stride : ℕ) : ℤ) ≤ lim.word →
    (∀ j < radix, |weight j| ≤ lim.word) →
    Meets lim P entry d [scratch,selectorLowLocalRowBit a,selectorLowLocalRowBit b,
      dstRank,dstWeight,stride,radix,descriptor] μ (90*radix+175)
      (fun _ out => Seg out descriptor ([count,dstRank,dstWeight] : List ℤ) ∧
        (∀ j < radix, weight j ≠ 0 →
          out (dstRank+selectorLowLocalSupportCount weight j) = ((j*stride : ℕ) : ℤ) ∧
          out (dstWeight+selectorLowLocalSupportCount weight j) = weight j) ∧
        ∀ j, Outside scratch radix j → Outside dstRank radix j → Outside dstWeight radix j →
          Outside descriptor 3 j → out j = μ j) := by
  intro words radix weight count hScratch hDR hDW hSep hSR hSW hDSR hDSW hStride hValues
  have hCall := selectorLowLocalSupportBuild_meets (d := d+1) (μ := μ) kind a b
    hBuild hRow hCompact hDepth hSpace hTwo hScratch hDR hDW hSep hSR hSW hStride hValues
  have hRadixEq : (selectorLowLocalRowWords kind a b).length = radix := rfl
  simp only [hRadixEq] at hCall
  have hCount : count ≤ radix := selectorLowLocalSupportCount_le weight radix
  have hCountFit : (count : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr (hCount.trans ((Nat.le_add_left ..).trans hScratch))).trans hSpace
  apply Meets.of_body he
  unfold selectorLowLocalSupportRecordBody
  refine Ends.callToThen hCall ?_ (by light_side) (by omega) (by light_time)
  intro ret mid ⟨hRet,hDigits,hFrame⟩
  change ret = (count : ℤ) at hRet
  subst ret
  light_store descriptor (count : ℤ)
  light_store (descriptor+1) (dstRank : ℤ)
  light_store (descriptor+2) (dstWeight : ℤ)
  refine Ends.setTo 0 ?_ (by light_side) (by light_time)
  refine ⟨?_,?_,?_⟩
  · intro j hj
    have hj' : j < 3 := hj
    interval_cases j <;> simp
  · intro j hj hNZ
    dsimp only [State.mem]
    have hOff := selectorLowLocalSupportCount_le weight j
    obtain ⟨hRank,hWeight⟩ := hDigits j hj hNZ
    have hR : ∀ k < 3, dstRank+selectorLowLocalSupportCount weight j ≠ descriptor+k := by
      intro k hk
      unfold Apart at hDSR
      omega
    have hW : ∀ k < 3, dstWeight+selectorLowLocalSupportCount weight j ≠ descriptor+k := by
      intro k hk
      unfold Apart at hDSW
      omega
    have hR0 : dstRank+selectorLowLocalSupportCount weight j ≠ descriptor := by
      simpa only [Nat.add_zero] using hR 0 (by decide)
    have hW0 : dstWeight+selectorLowLocalSupportCount weight j ≠ descriptor := by
      simpa only [Nat.add_zero] using hW 0 (by decide)
    exact ⟨by rw [Function.update_of_ne (hR 2 (by decide)),
        Function.update_of_ne (hR 1 (by decide)),Function.update_of_ne hR0]; exact hRank,
      by rw [Function.update_of_ne (hW 2 (by decide)),
        Function.update_of_ne (hW 1 (by decide)),Function.update_of_ne hW0]; exact hWeight⟩
  · intro j hS hR hW hD
    dsimp only [State.mem]
    have hNe (k : ℕ) (hk : k < 3) : j ≠ descriptor+k := by unfold Outside at hD; omega
    have h0 : j ≠ descriptor := by simpa only [Nat.add_zero] using hNe 0 (by decide)
    rw [Function.update_of_ne (hNe 2 (by decide)),Function.update_of_ne (hNe 1 (by decide)),
      Function.update_of_ne h0]
    exact hFrame j hS hR hW

def selectorLowLocalRowTag : SelectorLowLocalRow → ℕ
  | .insideNormal => 0
  | .insideOpposite => 1
  | .outsideNormal => 2
  | .outsideOpposite => 3

private def selectorLowSupportRecordCall (p : ℕ) : Stmt :=
  .call p [v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8] 0

/-- Dispatch the four finite row shapes using the coordinate's integer tag. -/
def selectorLowSupportDispatchBody (pIN pIO pON pOO : ℕ) : Stmt :=
  .ite (v 0 =' k 0) (selectorLowSupportRecordCall pIN)
    (.ite (v 0 =' k 1) (selectorLowSupportRecordCall pIO)
      (.ite (v 0 =' k 2) (selectorLowSupportRecordCall pON) (selectorLowSupportRecordCall pOO)))

theorem selectorLowSupportDispatch_meets {lim : Limits} {P : Program}
    {d entry pIN pIO pON pOO time : ℕ} {μ : ℕ → ℤ} {post : ℤ → (ℕ → ℤ) → Prop}
    (kind : SelectorLowLocalRow) (args : List ℤ) (hLen : args.length = 8)
    (he : P[entry]? = some (selectorLowSupportDispatchBody pIN pIO pON pOO))
    (hDepth : d < lim.depth) (hThree : (3 : ℤ) ≤ lim.word)
    (hRun : Meets lim P (match kind with
      | .insideNormal => pIN | .insideOpposite => pIO
      | .outsideNormal => pON | .outsideOpposite => pOO) (d+1) args μ time post) :
    Meets lim P entry d ((selectorLowLocalRowTag kind : ℤ)::args) μ (time+35) post := by
  have ha (tag : ℤ) : [v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8].map
      (·.val ⟨frame (tag::args),μ⟩) = args := by
    apply List.ext_getElem
    · simp [hLen]
    · intro i h1 h2
      have hi : i < 8 := by simpa [hLen] using h2
      interval_cases i <;> simp [frame,List.getD_eq_getElem?_getD,h2]
  have hSafe (tag : ℤ) : ∀ e ∈ [v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8],
      e.Safe lim ⟨frame (tag::args),μ⟩ := by
    intro e h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial
  apply Meets.of_body he
  unfold selectorLowSupportDispatchBody
  cases kind <;> simp only [selectorLowLocalRowTag] at *
  · refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
    · intro _
      exact Ends.callTo hRun (fun r mem h => by simpa using h)
        ⟨hSafe _,ha _⟩ hDepth (by light_time)
    · intro h
      simp [Cond.Holds,Expr.val,Op.eval] at h
  · refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
    · intro h
      simp [Cond.Holds,Expr.val,Op.eval] at h
    · intro _
      refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
      · intro _
        exact Ends.callTo hRun (fun r mem h => by simpa using h)
          ⟨hSafe _,ha _⟩ hDepth (by light_time)
      · intro h
        simp [Cond.Holds,Expr.val,Op.eval] at h
  · refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
    · intro h
      simp [Cond.Holds,Expr.val,Op.eval] at h
    · intro _
      refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
      · intro h
        simp [Cond.Holds,Expr.val,Op.eval] at h
      · intro _
        refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
        · intro _
          exact Ends.callTo hRun (fun r mem h => by simpa using h)
            ⟨hSafe _,ha _⟩ hDepth (by light_time)
        · intro h
          simp [Cond.Holds,Expr.val,Op.eval] at h
  · refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
    · intro h
      simp [Cond.Holds,Expr.val,Op.eval] at h
    · intro _
      refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
      · intro h
        simp [Cond.Holds,Expr.val,Op.eval] at h
      · intro _
        refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
        · intro h
          simp [Cond.Holds,Expr.val,Op.eval] at h
        · intro _
          exact Ends.callTo hRun (fun r mem h => by simpa using h)
            ⟨hSafe _,ha _⟩ hDepth (by light_time)

/-- Five input words describe each coordinate. The output contains a
three-word schedule descriptor and two four-word choice slabs per site. -/
def selectorLowSupportWindowBody (pDispatch : ℕ) : Stmt :=
  .for 6 (v 0)
    (.call pDispatch
      [M (v 1 +' k 5 *' v 6),v 2,M (v 1 +' k 5 *' v 6 +' k 1),
       M (v 1 +' k 5 *' v 6 +' k 2),v 3 +' k 4 *' v 6,v 4 +' k 4 *' v 6,
       M (v 1 +' k 5 *' v 6 +' k 3),M (v 1 +' k 5 *' v 6 +' k 4),v 5 +' k 3 *' v 6] 7) ;;
  .set 0 (k 0)

theorem selectorLowSupportWindow_meets {lim : Limits} {P : Program}
    {d entry pDispatch dim input scratch ranks weights descriptors : ℕ} {μ : ℕ → ℤ}
    (field : ℕ → ℕ → ℤ) (ready : ℕ → (ℕ → ℤ) → Prop) (keep : ℕ → Prop)
    (he : P[entry]? = some (selectorLowSupportWindowBody pDispatch))
    (hDepth : d < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (5 : ℤ) ≤ lim.word)
    (hInput : input+5*dim ≤ lim.space)
    (hRank : ranks+4*dim ≤ lim.space) (hWeight : weights+4*dim ≤ lim.space)
    (hDesc : descriptors+3*dim ≤ lim.space)
    (hFields : ∀ i < dim, ∀ j < 5, μ (input+5*i+j) = field i j)
    (hKeep : ∀ i < dim, ∀ j < 5, keep (input+5*i+j))
    (hCall : ∀ i < dim, ∀ mem,
      (∀ z, keep z → mem z = μ z) → (∀ j < i, ready j mem) →
      Meets lim P pDispatch (d+1)
        [field i 0,scratch,field i 1,field i 2,((ranks+4*i : ℕ) : ℤ),((weights+4*i : ℕ) : ℤ),
          field i 3,field i 4,((descriptors+3*i : ℕ) : ℤ)] mem 570
        (fun _ out => (∀ j < i+1, ready j out) ∧ ∀ z, keep z → out z = mem z)) :
    Meets lim P entry d [dim,input,scratch,ranks,weights,descriptors] μ (640*dim+20)
      (fun _ out => (∀ j < dim, ready j out) ∧ ∀ z, keep z → out z = μ z) := by
  let Inv (i : ℕ) (mem : ℕ → ℤ) :=
    (∀ j < i, ready j mem) ∧ ∀ z, keep z → mem z = μ z
  have hDim : (dim : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorLowSupportWindowBody
  refine Ends.next (640*dim+10) (Ends.forScratch [7] Inv dim 630
    ⟨by simp,fun _ _ => rfl⟩ ?_ ?_ (by intros; light_side)
    (by simp) (by simp) hDim ?_) ?_
  · intro i loc mem hi hInv
    have hLoad (j : ℕ) (hj : j < 5) : mem (input+5*i+j) = field i j :=
      (hInv.2 _ (hKeep i hi j hj)).trans (hFields i hi j hj)
    have hAddr (j : ℤ) (hj : 0 ≤ j) :
        ((input : ℤ)+5*(i : ℤ)+j).toNat = input+5*i+j.toNat := by omega
    have hAddr0 : ((input : ℤ)+5*(i : ℤ)).toNat = input+5*i := by omega
    have hLoad0 : mem (input+5*i) = field i 0 := by simpa using hLoad 0 (by decide)
    have hLoad1 := hLoad 1 (by decide)
    have hLoad2 := hLoad 2 (by decide)
    have hLoad3 := hLoad 3 (by decide)
    have hLoad4 := hLoad 4 (by decide)
    refine Ends.callTo (hCall i hi mem hInv.2 hInv.1) ?_
      (by light_side [hAddr0,hAddr _ (by decide : (0 : ℤ) ≤ 1),
        hAddr _ (by decide : (0 : ℤ) ≤ 2),hAddr _ (by decide : (0 : ℤ) ≤ 3),
        hAddr _ (by decide : (0 : ℤ) ≤ 4),hLoad0,hLoad1,hLoad2,hLoad3,hLoad4,
        Nat.cast_add,Nat.cast_mul]) hDepth (by light_time)
    intro ret out hOut
    exact ⟨hOut.1,fun z hz => (hOut.2 z hz).trans (hInv.2 z hz)⟩
  · intro loc mem h
    exact Ends.setTo 0 h (by light_side) (by light_time)
  · simp only [Expr.cost]
    omega
  · light_time

def selectorLowSupportRowField (kind : SelectorLowLocalRow) (a b : Bool)
    (stride j : ℕ) : ℤ :=
  ([((selectorLowLocalRowTag kind : ℕ) : ℤ),selectorLowLocalRowBit a,
    selectorLowLocalRowBit b,(stride : ℤ),((selectorLowLocalRowWords kind a b).length : ℤ)] :
    List ℤ)[j]?.getD 0

def selectorLowSupportRecordLoaded (kind : SelectorLowLocalRow) (a b : Bool)
    (stride rankPtr weightPtr descriptor : ℕ) (mem : ℕ → ℤ) : Prop :=
  let words := selectorLowLocalRowWords kind a b
  let weight := fun j => words[j]?.getD 0
  Seg mem descriptor ([selectorLowLocalSupportCount weight words.length,rankPtr,weightPtr] : List ℤ) ∧
    ∀ j < words.length, weight j ≠ 0 →
      mem (rankPtr+selectorLowLocalSupportCount weight j) = ((j*stride : ℕ) : ℤ) ∧
      mem (weightPtr+selectorLowLocalSupportCount weight j) = weight j

theorem selectorLowLocalRowWords_length_le (kind : SelectorLowLocalRow) (a b : Bool) :
    (selectorLowLocalRowWords kind a b).length ≤ 4 := by
  cases kind <;> simp [selectorLowLocalRowWords]

theorem selectorLowLocalRowWords_abs_le (kind : SelectorLowLocalRow) (a b : Bool)
    (j : Fin (selectorLowLocalRowWords kind a b).length) :
    |(selectorLowLocalRowWords kind a b)[j.val]?.getD 0| ≤ (1 : ℤ) := by
  revert j
  cases kind <;> cases a <;> cases b <;> decide

/-- The window pass runs the concrete row builders and exposes exactly the
records and compact columns consumed by the sparse schedule controller. -/
theorem selectorLowSupportWindowRecords_meets {lim : Limits} {P : Program}
    {d entry pDispatch pIN pIO pON pOO pCompact dim input scratch ranks weights descriptors : ℕ}
    {μ : ℕ → ℤ} (kind : ℕ → SelectorLowLocalRow) (a b : ℕ → Bool) (stride : ℕ → ℕ)
    (pBuild pRow : SelectorLowLocalRow → ℕ) (keep : ℕ → Prop)
    (he : P[entry]? = some (selectorLowSupportWindowBody pDispatch))
    (hDispatch : P[pDispatch]? = some (selectorLowSupportDispatchBody pIN pIO pON pOO))
    (hRecord : ∀ k, P[(match k with
      | .insideNormal => pIN | .insideOpposite => pIO
      | .outsideNormal => pON | .outsideOpposite => pOO)]? =
        some (selectorLowLocalSupportRecordBody (pBuild k)))
    (hBuild : ∀ k, P[pBuild k]? = some (selectorLowLocalSupportBuildBody (pRow k) pCompact))
    (hRow : ∀ k, P[pRow k]? = some (selectorLowLocalRowBody k))
    (hCompact : P[pCompact]? = some selectorLowLocalSupportBody)
    (hDepth : d+3 < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (5 : ℤ) ≤ lim.word)
    (hInput : input+5*dim ≤ lim.space) (hScratch : scratch+4 ≤ lim.space)
    (hRank : ranks+4*dim ≤ lim.space) (hWeight : weights+4*dim ≤ lim.space)
    (hDesc : descriptors+3*dim ≤ lim.space)
    (hSep : Apart ranks (4*dim) weights (4*dim))
    (hSR : Apart scratch 4 ranks (4*dim)) (hSW : Apart scratch 4 weights (4*dim))
    (hSD : Apart scratch 4 descriptors (3*dim))
    (hDR : Apart descriptors (3*dim) ranks (4*dim))
    (hDW : Apart descriptors (3*dim) weights (4*dim))
    (hFields : ∀ i < dim, ∀ j < 5,
      μ (input+5*i+j) = selectorLowSupportRowField (kind i) (a i) (b i) (stride i) j)
    (hKeep : ∀ i < dim, ∀ j < 5, keep (input+5*i+j))
    (hProtected : ∀ z, keep z →
      Outside ranks (4*dim) z ∧ Outside weights (4*dim) z ∧ Outside descriptors (3*dim) z)
    (hKeepScratch : ∀ z, keep z → Outside scratch 4 z)
    (hStride : ∀ i < dim, (((selectorLowLocalRowWords (kind i) (a i) (b i)).length*stride i : ℕ) : ℤ)
      ≤ lim.word) :
    Meets lim P entry d [dim,input,scratch,ranks,weights,descriptors] μ (640*dim+20)
      (fun _ out => (∀ i < dim, selectorLowSupportRecordLoaded (kind i) (a i) (b i)
        (stride i) (ranks+4*i) (weights+4*i) (descriptors+3*i) out) ∧
        ∀ z, keep z → out z = μ z) := by
  refine selectorLowSupportWindow_meets _ _ keep he (by omega) hSpace hSmall hInput hRank hWeight
    hDesc hFields hKeep ?_
  intro i hi mem hFrame hReady
  let radix := (selectorLowLocalRowWords (kind i) (a i) (b i)).length
  have hRadix : radix ≤ 4 := selectorLowLocalRowWords_length_le (kind i) (a i) (b i)
  have hRun := selectorLowLocalSupportRecord_meets (d := d+2) (μ := mem)
    (scratch := scratch) (dstRank := ranks+4*i) (dstWeight := weights+4*i)
    (stride := stride i) (descriptor := descriptors+3*i) (kind i) (a i) (b i)
    (hRecord (kind i)) (hBuild (kind i)) (hRow (kind i)) hCompact (by omega) hSpace
    (by omega) (by omega)
    (by change scratch+radix ≤ lim.space; omega)
    (by change ranks+4*i+radix ≤ lim.space; omega)
    (by change weights+4*i+radix ≤ lim.space; omega)
    (by change Apart (ranks+4*i) radix (weights+4*i) radix; unfold Apart at *; omega)
    (by change Apart scratch radix (ranks+4*i) radix; unfold Apart at *; omega)
    (by change Apart scratch radix (weights+4*i) radix; unfold Apart at *; omega)
    (by change Apart (descriptors+3*i) 3 (ranks+4*i) radix; unfold Apart at *; omega)
    (by change Apart (descriptors+3*i) 3 (weights+4*i) radix; unfold Apart at *; omega)
    (hStride i hi) (fun j hj =>
      (selectorLowLocalRowWords_abs_le (kind i) (a i) (b i) ⟨j,hj⟩).trans (by omega))
  have hDispatchRun := selectorLowSupportDispatch_meets (kind i) _ rfl hDispatch (by omega) (by omega)
    hRun
  refine hDispatchRun.mono (by change 90*radix+175+35 ≤ 570; omega) ?_
  intro _ out ⟨hD,hDigits,hOut⟩
  have hSaved (z : ℕ) (hzS : Outside scratch 4 z)
      (hzR : Outside (ranks+4*i) 4 z) (hzW : Outside (weights+4*i) 4 z)
      (hzD : Outside (descriptors+3*i) 3 z) : out z = mem z := by
    apply hOut
    · change Outside scratch radix z
      unfold Outside at *
      omega
    · change Outside (ranks+4*i) radix z
      unfold Outside at *
      omega
    · change Outside (weights+4*i) radix z
      unfold Outside at *
      omega
    · exact hzD
  refine ⟨?_,?_⟩
  · intro j hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hPrev
    · exact ⟨hD,hDigits⟩
    · obtain ⟨hPrevDesc,hPrevDigits⟩ := hReady j hPrev
      have hPrevWrites (z : ℕ)
          (hz : (descriptors+3*j ≤ z ∧ z < descriptors+3*j+3) ∨
            (ranks+4*j ≤ z ∧ z < ranks+4*j+4) ∨ (weights+4*j ≤ z ∧ z < weights+4*j+4)) :
          out z = mem z := by
        apply hSaved <;> unfold Outside <;> unfold Apart at * <;> omega
      refine ⟨hPrevDesc.congr (fun q hq => hPrevWrites _ (Or.inl (by
        change q < 3 at hq; omega))),?_⟩
      intro q hq hn
      have hBound := selectorLowLocalSupportCount_le
        (fun p => (selectorLowLocalRowWords (kind j) (a j) (b j))[p]?.getD 0) q
      have hFour := selectorLowLocalRowWords_length_le (kind j) (a j) (b j)
      obtain ⟨hr,hw⟩ := hPrevDigits q hq hn
      exact ⟨(hPrevWrites _ (Or.inr (Or.inl (by omega)))).trans hr,
        (hPrevWrites _ (Or.inr (Or.inr (by omega)))).trans hw⟩
  · intro z hz
    have hS := hKeepScratch z hz
    obtain ⟨hr,hw,hd⟩ := hProtected z hz
    exact hSaved z hS (by unfold Outside at *; omega)
      (by unfold Outside at *; omega) (by unfold Outside at *; omega)

/-- Decode dense digit indices from their compact positions. -/
noncomputable def selectorLowLocalSupportEquiv (weight : ℕ → ℤ) (radix : ℕ) :
    {j : Fin radix // weight j.val ≠ 0} ≃ Fin (selectorLowLocalSupportCount weight radix) := by
  let encode (j : {j : Fin radix // weight j.val ≠ 0}) : Fin (selectorLowLocalSupportCount weight radix) :=
    ⟨selectorLowLocalSupportCount weight j.val.val,by
      have h := selectorLowLocalSupportCount_mono weight (Nat.succ_le_of_lt j.val.isLt)
      rw [selectorLowLocalSupportCount,if_neg j.property] at h
      omega⟩
  refine Equiv.ofBijective encode ⟨?_,?_⟩
  · intro a b heq
    have hEq : selectorLowLocalSupportCount weight a.val.val =
        selectorLowLocalSupportCount weight b.val.val := congrArg Fin.val heq
    apply Subtype.ext
    apply Fin.ext
    by_contra! h
    rcases lt_or_gt_of_ne h with h | h
    · have hh := selectorLowLocalSupportCount_mono weight (Nat.succ_le_of_lt h)
      rw [selectorLowLocalSupportCount,if_neg a.property] at hh
      omega
    · have hh := selectorLowLocalSupportCount_mono weight (Nat.succ_le_of_lt h)
      rw [selectorLowLocalSupportCount,if_neg b.property] at hh
      omega
  · intro q
    obtain ⟨j,hj,hNZ,hq⟩ := selectorLowLocalSupportCount_covers weight radix q.val q.isLt
    exact ⟨⟨⟨j,hj⟩,hNZ⟩,Fin.ext hq⟩

theorem selectorLowLocalSupportEquiv_val (weight : ℕ → ℤ) (radix : ℕ)
    (j : {j : Fin radix // weight j.val ≠ 0}) :
    (selectorLowLocalSupportEquiv weight radix j).val = selectorLowLocalSupportCount weight j.val.val :=
  rfl

/-- Read a coordinate descriptor and its compact columns in the controller's
numeric order. Each address is justified by the decoded supported digit. -/
theorem selectorLowSupportRecordLoaded_read
    {kind : SelectorLowLocalRow} {a b : Bool} {stride rankPtr weightPtr descriptor : ℕ}
    {mem : ℕ → ℤ}
    (h : selectorLowSupportRecordLoaded kind a b stride rankPtr weightPtr descriptor mem) :
    let words := selectorLowLocalRowWords kind a b
    let weight := fun j => words[j]?.getD 0
    let count := selectorLowLocalSupportCount weight words.length
    mem descriptor = (count : ℤ) ∧ mem (descriptor+1) = (rankPtr : ℤ) ∧
      mem (descriptor+2) = (weightPtr : ℤ) ∧
      ∀ q : Fin count,
        let j := (selectorLowLocalSupportEquiv weight words.length).symm q
        mem (rankPtr+q.val) = ((j.val.val*stride : ℕ) : ℤ) ∧
          mem (weightPtr+q.val) = weight j.val.val := by
  intro words weight count
  have h0 := h.1.get (i := 0) (by change 0 < 3; decide)
  have h1 := h.1.get (i := 1) (by change 1 < 3; decide)
  have h2 := h.1.get (i := 2) (by change 2 < 3; decide)
  refine ⟨by simpa using h0,h1,h2,?_⟩
  intro q j
  have hQ : selectorLowLocalSupportCount weight j.val.val = q.val := by
    rw [← selectorLowLocalSupportEquiv_val weight words.length j]
    exact congrArg Fin.val ((selectorLowLocalSupportEquiv weight words.length).apply_symm_apply q)
  have hj := h.2 j.val.val j.val.isLt j.property
  change mem (rankPtr+selectorLowLocalSupportCount weight j.val.val) = _ ∧
    mem (weightPtr+selectorLowLocalSupportCount weight j.val.val) = _ at hj
  rwa [hQ] at hj

/-- The sparse schedule consumes the concrete compact records emitted by the window pass. -/
theorem selectorLowSparseScheduleRecords_meets {lim : Limits} {P : Program}
    {d entry pLayer pExtend rankA weightA rankB weightB dim descriptors : ℕ} {μ : ℕ → ℤ}
    (count deltaPtr factorPtr stride : ℕ → ℕ)
    (kind : ℕ → SelectorLowLocalRow) (a b : ℕ → Bool) (indices : ℕ → ℕ → ℕ) (weights : ℕ → ℕ → ℤ)
    (keep : ℕ → Prop)
    (he : P[entry]? = some (selectorLowSparseScheduleBody pLayer))
    (hLayer : P[pLayer]? = some (selectorLowSparseLayerBody pExtend))
    (hExtend : P[pExtend]? = some selectorLowSparseExtendBody)
    (hDepth : d+1 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSmall : (3 : ℤ) ≤ lim.word) (hDim : (dim : ℤ) ≤ lim.word)
    (hDescriptors : descriptors+3*dim ≤ lim.space) :
    let words := fun i => selectorLowLocalRowWords (kind i) (a i) (b i)
    let localWeight := fun i j => (words i)[j]?.getD 0
    let choices := fun i => selectorLowLocalSupportCount (localWeight i) (words i).length
    let digit := fun i q => if h : q < choices i then
      ((selectorLowLocalSupportEquiv (localWeight i) (words i).length).symm ⟨q,h⟩).val.val else 0
    let delta := fun i q => digit i q * stride i
    let factor := fun i q => localWeight i (digit i q)
    (∀ i ≤ dim, (count i : ℤ) ≤ lim.word) →
    (∀ i < dim, count (i+1) = choices i*count i) →
    (∀ i < dim, (choices i : ℤ) ≤ lim.word) →
    (∀ i < dim, selectorLowSupportRecordLoaded (kind i) (a i) (b i) (stride i)
      (deltaPtr i) (factorPtr i) (descriptors+3*i) μ) →
    (∀ i < dim, ∀ j < 3, keep (descriptors+3*i+j)) →
    (∀ j < count 0, μ (rankA+j) = (indices 0 j : ℤ) ∧ μ (weightA+j) = weights 0 j) →
    (∀ i ≤ dim,
      (selectorLowPrivateBuffers rankA rankB i).1+count i ≤ lim.space ∧
      (selectorLowPrivateBuffers weightA weightB i).1+count i ≤ lim.space) →
    (∀ i ≤ dim, Apart (selectorLowPrivateBuffers rankA rankB i).1 (count i)
        (selectorLowPrivateBuffers weightA weightB i).1 (count i)) →
    (∀ i < dim, ∀ j < count i,
      let r := selectorLowPrivateBuffers rankA rankB i
      let w := selectorLowPrivateBuffers weightA weightB i
      (Outside r.2 (count (i+1)) (r.1+j) ∧ Outside w.2 (count (i+1)) (r.1+j)) ∧
      (Outside r.2 (count (i+1)) (w.1+j) ∧ Outside w.2 (count (i+1)) (w.1+j))) →
    (∀ i < dim, ∀ z, keep z →
      Outside (selectorLowPrivateBuffers rankA rankB i).2 (count (i+1)) z ∧
        Outside (selectorLowPrivateBuffers weightA weightB i).2 (count (i+1)) z) →
    (∀ i < dim, deltaPtr i+choices i ≤ lim.space ∧ factorPtr i+choices i ≤ lim.space) →
    (∀ i < dim, ∀ a < choices i, keep (deltaPtr i+a) ∧ keep (factorPtr i+a)) →
    (∀ i < dim, ∀ a < choices i, ∀ j < count i,
      (indices i j : ℤ)+delta i a ≤ lim.word ∧ |weights i j*factor i a| ≤ lim.word) →
    (∀ i < dim, ∀ a < choices i, ∀ j < count i,
      indices (i+1) (a*count i+j) = indices i j+delta i a ∧
      weights (i+1) (a*count i+j) = weights i j*factor i a) →
    Meets lim P entry d [rankA,weightA,rankB,weightB,dim,descriptors,count 0] μ
      ((∑ i ∈ Finset.range dim, (choices i*(80*count i+75)+110))+10)
      (fun ret out => ret = ((selectorLowPrivateBuffers rankA rankB dim).1 : ℤ) ∧
        (∀ j < count dim,
          out ((selectorLowPrivateBuffers rankA rankB dim).1+j) = (indices dim j : ℤ) ∧
          out ((selectorLowPrivateBuffers weightA weightB dim).1+j) = weights dim j) ∧
        ∀ z, keep z → out z = μ z) := by
  intro words localWeight choices digit delta factor hCount hRec hWords hRecords hKeep hInitial
    hBuffers hOutputSep hInputSep hKeepSep hLocal hLocalKeep hValues hTransition
  have hRead (i : ℕ) (hi : i < dim) :
      μ (descriptors+3*i) = (choices i : ℤ) ∧ μ (descriptors+3*i+1) = (deltaPtr i : ℤ) ∧
        μ (descriptors+3*i+2) = (factorPtr i : ℤ) := by
    have h := selectorLowSupportRecordLoaded_read (hRecords i hi)
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  have hLocalData (i : ℕ) (hi : i < dim) (q : ℕ) (hq : q < choices i) :
      μ (deltaPtr i+q) = (delta i q : ℤ) ∧ μ (factorPtr i+q) = factor i q := by
    have h := (selectorLowSupportRecordLoaded_read (hRecords i hi)).2.2.2 ⟨q,hq⟩
    simpa only [delta,factor,digit,dif_pos hq] using h
  exact selectorLowSparseScheduleLayers_meets count choices deltaPtr factorPtr delta factor
    indices weights keep he hLayer hExtend hDepth hSpace hSmall hDim hDescriptors hCount hRec
    hWords hRead hKeep hInitial hBuffers hOutputSep hInputSep hKeepSep hLocal hLocalKeep
    hLocalData hValues hTransition

/-- Generate the sparse schedule, then read the coefficient using the
live rank and weight columns. The caller supplies the final count and the
weight buffer selected by the same parity as the rank buffer. -/
def selectorLowSparseGatherBody (pSchedule pGather : ℕ) : Stmt :=
  .call pSchedule [v 0,v 1,v 2,v 3,v 4,v 5,v 6] 10 ;;
  .call pGather [v 7,v 10,v 8,v 9] 0

theorem selectorLowSparseGather_meets {lim : Limits} {P : Program}
    {d entry pSchedule pGather rankA weightA rankB weightB dim descriptors initial terms
      base span scheduleTime : ℕ} {μ : ℕ → ℤ}
    (rank : ℕ → ℕ) (weight : ℕ → ℤ) (keep : ℕ → Prop)
    (he : P[entry]? = some (selectorLowSparseGatherBody pSchedule pGather))
    (hGather : P[pGather]? = some selectorLowWeightedGatherBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hRank : (selectorLowPrivateBuffers rankA rankB dim).1+terms ≤ lim.space)
    (hWeight : (selectorLowPrivateBuffers weightA weightB dim).1+terms ≤ lim.space)
    (hBase : base+span ≤ lim.space)
    (hRange : ∀ j < terms, rank j < span)
    (hKeep : ∀ j < terms, keep (base+rank j))
    (hWord : ∀ j < terms, |weight j| ≤ lim.word ∧ |μ (base+rank j)| ≤ lim.word)
    (hSum : (∑ j ∈ Finset.range terms, |weight j*μ (base+rank j)|) ≤ lim.word)
    (hSchedule : Meets lim P pSchedule (d+1) [rankA,weightA,rankB,weightB,dim,descriptors,initial]
      μ scheduleTime (fun ret out => ret = ((selectorLowPrivateBuffers rankA rankB dim).1 : ℤ) ∧
        (∀ j < terms, out ((selectorLowPrivateBuffers rankA rankB dim).1+j) = (rank j : ℤ) ∧
          out ((selectorLowPrivateBuffers weightA weightB dim).1+j) = weight j) ∧
        ∀ z, keep z → out z = μ z)) :
    Meets lim P entry d [rankA,weightA,rankB,weightB,dim,descriptors,initial,terms,
      (selectorLowPrivateBuffers weightA weightB dim).1,base] μ
      (scheduleTime+selectorLowWeightedGatherTime terms+35)
      (fun ret out => ret = ∑ j ∈ Finset.range terms, weight j*μ (base+rank j) ∧
        ∀ z, keep z → out z = μ z) := by
  apply Meets.of_body he
  unfold selectorLowSparseGatherBody
  refine Ends.callToThen hSchedule ?_ (by light_side) hDepth (by light_time)
  intro ret mid ⟨hRet,hData,hFrame⟩
  subst ret
  have hCell (j : ℕ) (hj : j < terms) : mid (base+rank j) = μ (base+rank j) :=
    hFrame _ (hKeep j hj)
  have hRun := selectorLowWeightedGather_meets (d := d+1) rank weight hGather hSpace
    hRank hWeight hBase (fun j hj => ⟨hRange j hj,(hData j hj).1,(hData j hj).2⟩)
    (fun j hj => by rw [hCell j hj]; exact hWord j hj) (by
      have hAbs : (∑ j ∈ Finset.range terms, |weight j * mid (base+rank j)|) =
          ∑ j ∈ Finset.range terms, |weight j * μ (base+rank j)| := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [hCell j (Finset.mem_range.mp hj)]
      rw [hAbs]
      exact hSum)
  refine Ends.callTo hRun ?_ (by light_side) hDepth (by light_time)
  intro r out ⟨hResult,hOut⟩
  subst out
  refine ⟨hResult.trans ?_,hFrame⟩
  apply Finset.sum_congr rfl
  intro j hj
  rw [hCell j (Finset.mem_range.mp hj)]

/-- Gather the stored window coefficient from the live sparse schedule buffers. -/
theorem selectorLowSparseWindowGather_meets {lim : Limits} {P : Program}
    {d entry pSchedule pGather rankA weightA rankB weightB dim descriptors initial terms
      base span scheduleTime : ℕ} {μ : ℕ → ℤ}
    (rank : ℕ → ℕ) (weight : ℕ → ℤ) (keep : ℕ → Prop)
    {k : ℕ} (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside]
    (cap degree : ℕ) (group : LowWindowMixedGroup inside)
    (slot : LowWindowCoordinate {i // inside i} cap)
    (job : Fin terms ↪ SelectorLowRootWindowIndex inside)
    (root : LowRunOuterLetters k → ℤ[X]) (factor : ℤ)
    (hRoot : ∀ j : Fin terms, (root ((lowWindowSplit inside).symm (job j))).coeff degree =
      factor * μ (base+rank j.val))
    (hW : ∀ j : Fin terms, weight j.val =
      selectorLowRootWindowWeight inside cap group slot (job j)*factor)
    (hOmit : ∀ idx, (∀ j, job j ≠ idx) →
      selectorLowRootWindowWeight inside cap group slot idx *
        (root ((lowWindowSplit inside).symm idx)).coeff degree = 0)
    (he : P[entry]? = some (selectorLowSparseGatherBody pSchedule pGather))
    (hGather : P[pGather]? = some selectorLowWeightedGatherBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hRank : (selectorLowPrivateBuffers rankA rankB dim).1+terms ≤ lim.space)
    (hWeight : (selectorLowPrivateBuffers weightA weightB dim).1+terms ≤ lim.space)
    (hBase : base+span ≤ lim.space)
    (hRange : ∀ j < terms, rank j < span)
    (hKeep : ∀ j < terms, keep (base+rank j))
    (hWord : ∀ j < terms, |weight j| ≤ lim.word ∧ |μ (base+rank j)| ≤ lim.word)
    (hSum : (∑ j ∈ Finset.range terms, |weight j*μ (base+rank j)|) ≤ lim.word)
    (hSchedule : Meets lim P pSchedule (d+1) [rankA,weightA,rankB,weightB,dim,descriptors,initial]
      μ scheduleTime (fun ret out => ret = ((selectorLowPrivateBuffers rankA rankB dim).1 : ℤ) ∧
        (∀ j < terms, out ((selectorLowPrivateBuffers rankA rankB dim).1+j) = (rank j : ℤ) ∧
          out ((selectorLowPrivateBuffers weightA weightB dim).1+j) = weight j) ∧
        ∀ z, keep z → out z = μ z)) :
    Meets lim P entry d [rankA,weightA,rankB,weightB,dim,descriptors,initial,terms,
      (selectorLowPrivateBuffers weightA weightB dim).1,base] μ
      (scheduleTime+selectorLowWeightedGatherTime terms+35)
      (fun ret out => ret = (lowWindowStoredVector cap group.1
        (lowWindowForward (fun i => lowWindowMixedBasis i.val)
          (lowWindowRestrictedRaw inside
            (fun i => lowWindowMixedWeight (lowWindowMixedGroupAnchor inside group) i.val)
            root)) slot).coeff degree ∧
        ∀ z, keep z → out z = μ z) := by
  refine (selectorLowSparseGather_meets rank weight keep he hGather hDepth hSpace
    hRank hWeight hBase hRange hKeep hWord hSum hSchedule).mono le_rfl ?_
  intro ret out ⟨hRet,hFrame⟩
  exact ⟨hRet.trans (selectorLowRootWindow_sum_eq inside cap degree group slot job rank weight
    root factor hRoot hW hOmit),hFrame⟩

end APSPResearch

end

/-! ### merged from `SelectorLowCoordinateSchedule` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

def selectorLowCoordinateKind (opposite inside : Bool) : SelectorLowLocalRow :=
  if inside then (if opposite then .insideOpposite else .insideNormal)
  else (if opposite then .outsideOpposite else .outsideNormal)

def selectorLowCoordinateFlagA (inside rare a : Bool) : Bool :=
  if inside then !rare else a

def selectorLowCoordinateFlagB (opposite inside a b : Bool) : Bool :=
  if inside && !opposite then a else b

theorem selectorLowCoordinateFields_read (opposite inside rare a b : Bool) (stride j : ℕ) :
    (selectorLowCoordinateFields opposite inside rare a b stride)[j]?.getD 0 =
      selectorLowSupportRowField (selectorLowCoordinateKind opposite inside)
        (selectorLowCoordinateFlagA inside rare a) (selectorLowCoordinateFlagB opposite inside a b)
        stride j := by
  cases opposite <;> cases inside <;> cases rare <;> cases a <;> cases b <;>
    simp [selectorLowCoordinateFields,selectorLowCoordinateKind,selectorLowCoordinateFlagA,
      selectorLowCoordinateFlagB,selectorLowCoordinateBit,selectorLowSupportRowField,
      selectorLowLocalRowTag,selectorLowLocalRowBit,selectorLowLocalRowWords]

theorem selectorLowCoordinateFields_loaded {mem : ℕ → ℤ} {dst stride : ℕ}
    {opposite inside rare a b : Bool}
    (h : Seg mem dst (selectorLowCoordinateFields opposite inside rare a b stride)) :
    ∀ j < 5, mem (dst+j) = selectorLowSupportRowField (selectorLowCoordinateKind opposite inside)
      (selectorLowCoordinateFlagA inside rare a) (selectorLowCoordinateFlagB opposite inside a b)
      stride j := by
  intro j hj
  have hj' : j < (selectorLowCoordinateFields opposite inside rare a b stride).length := by
    simpa [selectorLowCoordinateFields] using hj
  rw [← selectorLowCoordinateFields_read]
  rw [List.getElem?_eq_getElem hj']
  exact h j hj'

/-- Materialize the opposite suffix first and pass its full radix as the
initial stride of the normal prefix. ABI `[input,dst,normal,opposite]`. -/
def selectorLowCoordinateScheduleBody (pOpposite pNormal : ℕ) : Stmt :=
  .call pOpposite [v 0 +' k 4 *' v 2,v 1 +' k 5 *' v 2,v 3,k 1] 4 ;;
  .call pNormal [v 0,v 1,v 2,v 4] 0

def selectorLowCoordinateScheduleTime (normal opposite : ℕ) : ℕ :=
  selectorLowCoordinateAxisTime normal+selectorLowCoordinateAxisTime opposite+70

def selectorLowCoordinateScheduleStride (normal opposite i : ℕ) : ℕ :=
  if i < normal then 4^(normal-(i+1))*3^opposite else 3^(normal+opposite-(i+1))

theorem selectorLowCoordinateSchedule_rowVolume_le {i normal opposite : ℕ}
    (hi : i < normal+opposite) (inside a b : Bool) :
    (selectorLowLocalRowWords (selectorLowCoordinateKind (decide (normal ≤ i)) inside) a b).length *
      selectorLowCoordinateScheduleStride normal opposite i ≤ 4^normal*3^opposite := by
  by_cases h : i<normal
  · have hnormal : ¬ normal ≤ i := by omega
    have hRow : (selectorLowLocalRowWords
        (selectorLowCoordinateKind false inside) a b).length = 4 := by
      cases inside <;> simp [selectorLowCoordinateKind,selectorLowLocalRowWords]
    simp only [hnormal,decide_false,hRow,selectorLowCoordinateScheduleStride,h,if_pos]
    rw [← Nat.mul_assoc,Nat.mul_comm 4 (4^(normal-(i+1))),← pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  · have hnormal : normal ≤ i := by omega
    have hRow : (selectorLowLocalRowWords
        (selectorLowCoordinateKind true inside) a b).length = 3 := by
      cases inside <;> simp [selectorLowCoordinateKind,selectorLowLocalRowWords]
    simp only [hnormal,decide_true,hRow]
    rw [selectorLowCoordinateScheduleStride,if_neg h]
    rw [Nat.mul_comm 3,← pow_succ]
    exact (Nat.pow_le_pow_right (by decide) (show normal+opposite-(i+1)+1 ≤ opposite by omega)).trans
      (by simpa using Nat.mul_le_mul_right (3^opposite) (Nat.one_le_pow normal 4 (by decide)))

theorem selectorLowCoordinateSchedule_meets {lim : Limits} {P : Program}
    {d entry pOpposite pNormal pRow input dst normal opposite : ℕ} {μ : ℕ → ℤ}
    (inside rare a b : ℕ → Bool)
    (he : P[entry]? = some (selectorLowCoordinateScheduleBody pOpposite pNormal))
    (hOpposite : P[pOpposite]? = some (selectorLowCoordinateAxisBody pRow true))
    (hNormal : P[pNormal]? = some (selectorLowCoordinateAxisBody pRow false))
    (hRow : P[pRow]? = some selectorLowCoordinateFieldsBody)
    (hDepth : d+1 < lim.depth)
    (hInput : input+4*(normal+opposite) ≤ lim.space)
    (hDst : dst+5*(normal+opposite) ≤ lim.space)
    (hSep : Apart input (4*(normal+opposite)) dst (5*(normal+opposite)))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (5 : ℤ) ≤ lim.word)
    (hBound : ((4^normal*3^opposite : ℕ) : ℤ) ≤ lim.word)
    (hFlags : ∀ i < normal+opposite,
      Seg μ (input+4*i) [selectorLowCoordinateBit (inside i),selectorLowCoordinateBit (rare i),
        selectorLowCoordinateBit (a i),selectorLowCoordinateBit (b i)]) :
    Meets lim P entry d [input,dst,normal,opposite] μ
      (selectorLowCoordinateScheduleTime normal opposite)
      (fun _ out => (∀ i < normal+opposite, ∀ j < 5,
        let isOpposite := decide (normal ≤ i)
        out (dst+5*i+j) = selectorLowSupportRowField (selectorLowCoordinateKind isOpposite (inside i))
          (selectorLowCoordinateFlagA (inside i) (rare i) (a i))
          (selectorLowCoordinateFlagB isOpposite (inside i) (a i) (b i))
          (selectorLowCoordinateScheduleStride normal opposite i) j) ∧ SameOutside μ out dst (5*(normal+opposite))) := by
  have hOppPow : ((3^opposite : ℕ) : ℤ) ≤ lim.word := by
    apply le_trans _ hBound
    exact_mod_cast (show (3^opposite : ℕ) ≤ 4^normal*3^opposite by
      have h : 1 ≤ (4^normal : ℕ) := Nat.one_le_pow _ _ (by decide)
      simpa using Nat.mul_le_mul_right (3^opposite) h)
  have hFlagOpp (i : ℕ) (hi : i < opposite) :
      Seg μ (input+4*normal+4*i)
        [selectorLowCoordinateBit (inside (normal+i)),selectorLowCoordinateBit (rare (normal+i)),
          selectorLowCoordinateBit (a (normal+i)),selectorLowCoordinateBit (b (normal+i))] := by
    rw [Nat.add_assoc,← Nat.mul_add]
    exact hFlags _ (by omega)
  have hOpp := selectorLowCoordinateAxis_meets (d := d+1) (μ := μ) (count := opposite)
    (initial := 1) true (fun i => inside (normal+i)) (fun i => rare (normal+i))
    (fun i => a (normal+i)) (fun i => b (normal+i)) hOpposite hRow hDepth
    (by omega : input+4*normal+4*opposite ≤ lim.space)
    (by omega : dst+5*normal+5*opposite ≤ lim.space)
    (by unfold Apart at *; omega) hSpace hSmall (by simpa [selectorLowCoordinateRadix] using hOppPow)
    hFlagOpp
  apply Meets.of_body he
  unfold selectorLowCoordinateScheduleBody selectorLowCoordinateScheduleTime
  refine Ends.callToThen hOpp ?_ (by light_side [Nat.cast_add,Nat.cast_mul]) (by omega) (by light_time)
  rintro _ mid ⟨hReturn,hOutputOpp,hOutsideOpp⟩
  have hret : ((selectorLowCoordinateRadix true ^ opposite * 1 : ℕ) : ℤ) = ((3^opposite : ℕ) : ℤ) := by
    simp [selectorLowCoordinateRadix]
  have hFlagNorm (i : ℕ) (hi : i < normal) :
      Seg mid (input+4*i) [selectorLowCoordinateBit (inside i),selectorLowCoordinateBit (rare i),
        selectorLowCoordinateBit (a i),selectorLowCoordinateBit (b i)] := by
    intro q hq
    have hq' : q<4 := by simpa using hq
    rw [hOutsideOpp _ (by unfold Outside Apart at *; omega)]
    exact hFlags _ (by omega) q hq
  have hNorm := selectorLowCoordinateAxis_meets (d := d+1) (μ := mid) (count := normal)
    (initial := 3^opposite) false inside rare a b hNormal hRow hDepth
    (by omega : input+4*normal ≤ lim.space) (by omega : dst+5*normal ≤ lim.space)
    (by unfold Apart at *; omega) hSpace hSmall (by simpa [selectorLowCoordinateRadix] using hBound)
    hFlagNorm
  have hretWord : (3 : ℤ)^opposite ≤ lim.word := by exact_mod_cast hOppPow
  refine Ends.callTo hNorm ?_ (by light_side [hret,hReturn,selectorLowCoordinateRadix]) (by omega) (by light_time)
  rintro _ out ⟨_,hOutputNorm,hOutsideNorm⟩
  refine ⟨?_,?_⟩
  · intro i hi j hj
    dsimp only
    by_cases hn : i < normal
    · have hh := selectorLowCoordinateFields_loaded (hOutputNorm i hn) j hj
      simpa [selectorLowCoordinateScheduleStride,selectorLowCoordinateRadix,hn,
        show ¬ normal ≤ i by omega] using hh
    · have hh := selectorLowCoordinateFields_loaded (hOutputOpp (i-normal) (by omega)) j hj
      have hshift : normal+(i-normal)=i := by omega
      have haddr : dst+5*normal+5*(i-normal)+j = dst+5*i+j := by omega
      have hsub : opposite-(i-normal+1) = normal+opposite-(i+1) := by omega
      rw [← haddr,hOutsideNorm _ (by unfold Outside; omega)]
      simpa [selectorLowCoordinateScheduleStride,selectorLowCoordinateRadix,hn,
        show normal ≤ i by omega,hshift,hsub] using hh
  · intro z hz
    exact (hOutsideNorm z (by unfold Outside at *; omega)).trans
      (hOutsideOpp z (by unfold Outside at *; omega))

end APSPResearch

end

/-! ### merged from `SelectorLowCoordinateScaledSchedule` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Materialize the opposite suffix first and pass its full radix as the
initial stride of the normal prefix. ABI `[input,dst,normal,opposite,scale]`. -/
def selectorLowCoordinateScaledScheduleBody (pOpposite pNormal : ℕ) : Stmt :=
  .call pOpposite [v 0 +' k 4 *' v 2,v 1 +' k 5 *' v 2,v 3,v 4] 5 ;;
  .call pNormal [v 0,v 1,v 2,v 5] 0

theorem selectorLowCoordinateScaledSchedule_meets {lim : Limits} {P : Program}
    {d entry pOpposite pNormal pRow input dst normal opposite scale : ℕ} {μ : ℕ → ℤ}
    (inside rare a b : ℕ → Bool)
    (he : P[entry]? = some (selectorLowCoordinateScaledScheduleBody pOpposite pNormal))
    (hOpposite : P[pOpposite]? = some (selectorLowCoordinateAxisBody pRow true))
    (hNormal : P[pNormal]? = some (selectorLowCoordinateAxisBody pRow false))
    (hRow : P[pRow]? = some selectorLowCoordinateFieldsBody)
    (hDepth : d+1 < lim.depth)
    (hInput : input+4*(normal+opposite) ≤ lim.space)
    (hDst : dst+5*(normal+opposite) ≤ lim.space)
    (hSep : Apart input (4*(normal+opposite)) dst (5*(normal+opposite)))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (5 : ℤ) ≤ lim.word)
    (hBound : (((4^normal*3^opposite)*scale : ℕ) : ℤ) ≤ lim.word)
    (hFlags : ∀ i < normal+opposite,
      Seg μ (input+4*i) [selectorLowCoordinateBit (inside i),selectorLowCoordinateBit (rare i),
        selectorLowCoordinateBit (a i),selectorLowCoordinateBit (b i)]) :
    Meets lim P entry d [input,dst,normal,opposite,scale] μ
      (selectorLowCoordinateScheduleTime normal opposite)
      (fun _ out => (∀ i < normal+opposite, ∀ j < 5,
        let isOpposite := decide (normal ≤ i)
        out (dst+5*i+j) = selectorLowSupportRowField (selectorLowCoordinateKind isOpposite (inside i))
          (selectorLowCoordinateFlagA (inside i) (rare i) (a i))
          (selectorLowCoordinateFlagB isOpposite (inside i) (a i) (b i))
          (selectorLowCoordinateScheduleStride normal opposite i*scale) j) ∧ SameOutside μ out dst (5*(normal+opposite))) := by
  have hOppPow : ((3^opposite*scale : ℕ) : ℤ) ≤ lim.word := by
    apply le_trans _ hBound
    exact_mod_cast (show (3^opposite*scale : ℕ) ≤ 4^normal*3^opposite*scale by
      have h : 1 ≤ (4^normal : ℕ) := Nat.one_le_pow _ _ (by decide)
      simpa using Nat.mul_le_mul_right scale (Nat.mul_le_mul_right (3^opposite) h))
  have hFlagOpp (i : ℕ) (hi : i < opposite) :
      Seg μ (input+4*normal+4*i)
        [selectorLowCoordinateBit (inside (normal+i)),selectorLowCoordinateBit (rare (normal+i)),
          selectorLowCoordinateBit (a (normal+i)),selectorLowCoordinateBit (b (normal+i))] := by
    rw [Nat.add_assoc,← Nat.mul_add]
    exact hFlags _ (by omega)
  have hOpp := selectorLowCoordinateAxis_meets (d := d+1) (μ := μ) (count := opposite)
    (initial := scale) true (fun i => inside (normal+i)) (fun i => rare (normal+i))
    (fun i => a (normal+i)) (fun i => b (normal+i)) hOpposite hRow hDepth
    (by omega : input+4*normal+4*opposite ≤ lim.space)
    (by omega : dst+5*normal+5*opposite ≤ lim.space)
    (by unfold Apart at *; omega) hSpace hSmall (by simpa [selectorLowCoordinateRadix] using hOppPow)
    hFlagOpp
  have hScaleWord : (scale : ℤ) ≤ lim.word := by
    apply le_trans _ hOppPow
    exact_mod_cast (show scale ≤ 3^opposite*scale by
      simpa using Nat.mul_le_mul_right scale (Nat.one_le_pow opposite 3 (by decide)))
  apply Meets.of_body he
  unfold selectorLowCoordinateScaledScheduleBody selectorLowCoordinateScheduleTime
  refine Ends.callToThen hOpp ?_ (by light_side [Nat.cast_add,Nat.cast_mul]) (by omega) (by light_time)
  rintro _ mid ⟨hReturn,hOutputOpp,hOutsideOpp⟩
  have hret : ((selectorLowCoordinateRadix true ^ opposite * scale : ℕ) : ℤ) = ((3^opposite*scale : ℕ) : ℤ) := by
    simp [selectorLowCoordinateRadix]
  have hFlagNorm (i : ℕ) (hi : i < normal) :
      Seg mid (input+4*i) [selectorLowCoordinateBit (inside i),selectorLowCoordinateBit (rare i),
        selectorLowCoordinateBit (a i),selectorLowCoordinateBit (b i)] := by
    intro q hq
    have hq' : q<4 := by simpa using hq
    rw [hOutsideOpp _ (by unfold Outside Apart at *; omega)]
    exact hFlags _ (by omega) q hq
  have hNorm := selectorLowCoordinateAxis_meets (d := d+1) (μ := mid) (count := normal)
    (initial := 3^opposite*scale) false inside rare a b hNormal hRow hDepth
    (by omega : input+4*normal ≤ lim.space) (by omega : dst+5*normal ≤ lim.space)
    (by unfold Apart at *; omega) hSpace hSmall (by simpa [selectorLowCoordinateRadix,Nat.mul_assoc] using hBound)
    hFlagNorm
  have hretWord : (3 : ℤ)^opposite*(scale : ℤ) ≤ lim.word := by exact_mod_cast hOppPow
  refine Ends.callTo hNorm ?_ (by light_side [hret,hReturn,selectorLowCoordinateRadix,Nat.cast_mul]) (by omega) (by light_time)
  rintro _ out ⟨_,hOutputNorm,hOutsideNorm⟩
  refine ⟨?_,?_⟩
  · intro i hi j hj
    dsimp only
    by_cases hn : i < normal
    · have hh := selectorLowCoordinateFields_loaded (hOutputNorm i hn) j hj
      simpa [selectorLowCoordinateScheduleStride,selectorLowCoordinateRadix,hn,
        show ¬ normal ≤ i by omega,Nat.mul_assoc] using hh
    · have hh := selectorLowCoordinateFields_loaded (hOutputOpp (i-normal) (by omega)) j hj
      have hshift : normal+(i-normal)=i := by omega
      have haddr : dst+5*normal+5*(i-normal)+j = dst+5*i+j := by omega
      have hsub : opposite-(i-normal+1) = normal+opposite-(i+1) := by omega
      rw [← haddr,hOutsideNorm _ (by unfold Outside; omega)]
      simpa [selectorLowCoordinateScheduleStride,selectorLowCoordinateRadix,hn,
        show normal ≤ i by omega,hshift,hsub] using hh
  · intro z hz
    exact (hOutsideNorm z (by unfold Outside at *; omega)).trans
      (hOutsideOpp z (by unfold Outside at *; omega))

end APSPResearch

end

/-! ### merged from `SelectorLowSparseScheduleSemantics` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- The RAM layers enumerate a new coordinate outside the old prefix:
the new digit is the major coordinate in the compact index. -/
def selectorLowProductCount (choices : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => choices n * selectorLowProductCount choices n

theorem selectorLowProductCount_eq (choices : ℕ → ℕ) (n : ℕ) :
    selectorLowProductCount choices n = ∏ i ∈ Finset.range n, choices i := by
  induction n with
  | zero => simp [selectorLowProductCount]
  | succ n ih => rw [selectorLowProductCount,Finset.prod_range_succ,ih,Nat.mul_comm]

noncomputable def selectorLowProductWord (choices : ℕ → ℕ) : (n : ℕ) →
    Fin (selectorLowProductCount choices n) ≃ ((i : Fin n) → Fin (choices i.val))
  | 0 => by
    change Fin 1 ≃ _
    refine ⟨(fun _ i => i.elim0), (fun _ => 0), ?_, ?_⟩
    · intro i
      exact Subsingleton.elim _ _
    · intro w
      funext i
      exact i.elim0
  | n+1 => finProdFinEquiv.symm.trans
      ((Equiv.prodCongr (Equiv.refl _) (selectorLowProductWord choices n)).trans
        (Fin.snocEquiv (fun i : Fin (n+1) => Fin (choices i.val))))

theorem selectorLowProductWord_snoc (choices : ℕ → ℕ) {n : ℕ}
    (a : Fin (choices n)) (j : Fin (selectorLowProductCount choices n)) :
    selectorLowProductWord choices (n+1) (finProdFinEquiv (a,j)) =
      Fin.snoc (α := fun i : Fin (n+1) => Fin (choices i.val))
        (selectorLowProductWord choices n j) a := by
  rw [selectorLowProductWord]
  let e := @finProdFinEquiv (choices n) (selectorLowProductCount choices n)
  change (Fin.snocEquiv (fun i : Fin (n+1) => Fin (choices i.val)))
    ((Equiv.prodCongr (Equiv.refl (Fin (choices n))) (selectorLowProductWord choices n))
       (e.symm (e (a,j)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- The concrete indices and weights satisfy the schedule controller's
arithmetic recurrence with index seed and signed weight seed. -/
theorem selectorLowProductWord_step (choices : ℕ → ℕ)
    (delta : ℕ → ℕ → ℕ) (factor : ℕ → ℕ → ℤ) (seed : ℕ) (scale : ℤ)
    {n : ℕ} (a : Fin (choices n)) (j : Fin (selectorLowProductCount choices n)) :
    let index := fun m (t : Fin (selectorLowProductCount choices m)) =>
      seed + ∑ i : Fin m, delta i.val (selectorLowProductWord choices m t i).val
    let weight := fun m (t : Fin (selectorLowProductCount choices m)) =>
      scale * ∏ i : Fin m, factor i.val (selectorLowProductWord choices m t i).val
    let t : Fin (selectorLowProductCount choices (n+1)) := finProdFinEquiv (a,j)
    t.val = a.val*selectorLowProductCount choices n+j.val ∧
      index (n+1) t = index n j+delta n a.val ∧
      weight (n+1) t = weight n j*factor n a.val := by
  intro index weight t
  have ht : t.val = a.val*selectorLowProductCount choices n+j.val := by
    change j.val+selectorLowProductCount choices n*a.val = _
    ac_rfl
  refine ⟨ht,?_,?_⟩
  · dsimp only [index,t]
    rw [selectorLowProductWord_snoc,Fin.sum_univ_castSucc]
    simp [Nat.add_assoc]
  · dsimp only [weight,t]
    rw [selectorLowProductWord_snoc,Fin.prod_univ_castSucc]
    simp [mul_assoc]

/-- Decode the supported local letters in the exact order compacted by
the RAM. The resulting outer words enumerate the full nonzero product. -/
noncomputable def selectorLowProductSupportEquiv
    (localWeight : ℕ → ℕ → ℤ) (radix : ℕ → ℕ) (n : ℕ) :
    Fin (selectorLowProductCount
      (fun i => selectorLowLocalSupportCount (localWeight i) (radix i)) n) ≃
      ((i : Fin n) → {a : Fin (radix i.val) // localWeight i.val a.val ≠ 0}) :=
  (selectorLowProductWord _ n).trans (Equiv.piCongrRight fun i =>
    (selectorLowLocalSupportEquiv (localWeight i.val) (radix i.val)).symm)

/-- Usual dense radix rank as the sum of the digit offsets used by the
sparse schedule. The raw-channel table uses the dense rank. -/
theorem selectorLowWordRank_sum {b n : ℕ} (word : Fin n → Fin b) :
    (selectorLowWordRank b n word).val =
      ∑ i : Fin n, (word i).val*b^(n-1-i.val) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show word = Fin.cons (word 0) (Fin.tail word) from (Fin.cons_self_tail _).symm,
      selectorLowWordRank_cons,Fin.sum_univ_succ,ih]
    simp only [Fin.cons_zero,Fin.val_zero,Nat.add_sub_cancel,Nat.sub_zero,Fin.cons_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    congr 2
    have hi := i.isLt
    simp only [Fin.val_succ]
    omega

def selectorLowOuterWordRank {k : ℕ} : LowRunOuterLetters k ≃ Fin (4^k*3^k) :=
  (Equiv.sumPiEquivProdPi _).trans
    ((Equiv.prodCongr (selectorLowWordRank 4 k) (selectorLowWordRank 3 k)).trans finProdFinEquiv)

def selectorLowOuterWordPlace {k : ℕ} : Fin k ⊕ Fin k → ℕ
  | .inl i => 4^(k-1-i.val)*3^k
  | .inr i => 3^(k-1-i.val)

theorem selectorLowOuterWordRank_sum {k : ℕ} (word : LowRunOuterLetters k) :
    (selectorLowOuterWordRank word).val =
      ∑ i : Fin k ⊕ Fin k, (word i).val*selectorLowOuterWordPlace i := by
  let a : Fin k → Fin 4 := fun i => word (.inl i)
  let b : Fin k → Fin 3 := fun i => word (.inr i)
  change (selectorLowWordRank 3 k b).val + 3^k * (selectorLowWordRank 4 k a).val = _
  rw [selectorLowWordRank_sum a,selectorLowWordRank_sum b,Fintype.sum_sum_type,Finset.mul_sum]
  simp only [selectorLowOuterWordPlace]
  rw [Nat.add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change _ * ((a i).val * _) = (a i).val * _
  ac_rfl

/-- Scaling the mixed-radix digit places by a channel block span accounts
for the actual address recurrence, starting at its channel/degree offset. -/
theorem selectorLowRootWindowOffset_sum {M k stride degree : ℕ}
    (normalRare : Fin M → Bool) (outer : LowRunOuterLetters k) :
    selectorLowRootWindowOffset stride (selectorLowOuterWordRank outer).val normalRare degree =
      ((selectorLowPrivateChannelRank normalRare).val*stride+degree) +
        ∑ i : Fin k ⊕ Fin k, (outer i).val*(selectorLowOuterWordPlace i*(2^M*stride)) := by
  unfold selectorLowRootWindowOffset
  rw [selectorLowOuterWordRank_sum,Finset.sum_mul]
  rw [Nat.add_assoc,Nat.add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.mul_assoc]

/-- At each actual outer coordinate the applicable sparse row is determined
by its side of the window and by the same group anchor as the gather. -/
def selectorLowOuterLocalFactors {k : ℕ}
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside] (cap : ℕ)
    (group : LowWindowMixedGroup inside) (slot : LowWindowCoordinate {i // inside i} cap)
    (i : Fin k ⊕ Fin k) (digit : LowWindowLetter i) : ℤ :=
  if h : inside i then
    lowWindowMixedBasis i (lowWindowWord group.1 slot.val ⟨i,h⟩) digit
  else
    lowWindowMixedWeight (lowWindowMixedGroupAnchor inside group) i digit

theorem selectorLowRootWindowWeight_prod {k : ℕ}
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside] (cap : ℕ)
    (group : LowWindowMixedGroup inside) (slot : LowWindowCoordinate {i // inside i} cap)
    (outer : LowRunOuterLetters k) :
    selectorLowRootWindowWeight inside cap group slot (lowWindowSplit inside outer) =
      (∏ i ∈ slot.val, if group.1 i then -1 else 1) *
        ∏ i : Fin k ⊕ Fin k, selectorLowOuterLocalFactors inside cap group slot i (outer i) := by
  classical
  let f := fun i => selectorLowOuterLocalFactors inside cap group slot i (outer i)
  have hSplit :
      (∏ i, f i) = (∏ i : {i // inside i}, f i.val) * ∏ i : {i // ¬inside i}, f i.val := by
    rw [← Equiv.prod_comp (Equiv.sumCompl inside) f,Fintype.prod_sum_type]
    rfl
  rw [hSplit]
  unfold selectorLowRootWindowWeight
  rw [mul_assoc]
  congr 1
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    simp [f,selectorLowOuterLocalFactors,lowWindowSplit,i.property]
  · apply Finset.prod_congr rfl
    intro i _
    simp [f,selectorLowOuterLocalFactors,lowWindowSplit,i.property]

/-- Concrete local row decoding agrees with the signed basis table for an
inner normal or opposite coordinate and with the ordinary anchor outside. -/
theorem selectorLowLocalRowWords_inNormal (label : Option Bool) (a : Fin 4) :
    (selectorLowLocalRowWords .insideNormal label.isSome (label.getD false))[a.val]?.getD 0 =
      lowWindowNormalBasis label a := by
  cases label with
  | none => fin_cases a <;> decide
  | some b => cases b <;> fin_cases a <;> decide

theorem selectorLowLocalRowWords_inOpposite (label : Option Bool) (a : Fin 3) :
    (selectorLowLocalRowWords .insideOpposite label.isSome (label.getD false))[a.val]?.getD 0 =
      lowWindowOppositeBasis label a := by
  cases label with
  | none => fin_cases a <;> decide
  | some b => cases b <;> fin_cases a <;> decide

theorem selectorLowLocalRowWords_outNormal (l : Bool × Bool) (a : Fin 4) :
    (selectorLowLocalRowWords .outsideNormal l.1 l.2)[a.val]?.getD 0 =
      alignedNormalForm (some l) (fun b => if b = a then 1 else 0) := by
  rcases l with ⟨l,r⟩
  cases l <;> cases r <;> fin_cases a <;> decide

theorem selectorLowLocalRowWords_outOpposite (l : Bool × Bool) (a : Fin 3) :
    (selectorLowLocalRowWords .outsideOpposite l.1 l.2)[a.val]?.getD 0 =
      alignedOppositeForm (some l) (fun b => if b = a then 1 else 0) := by
  rcases l with ⟨l,r⟩
  cases l <;> cases r <;> fin_cases a <;> decide

/-- The actual five-word window descriptor uses these row tags and bits.
The stride is supplied independently from the mixed-radix address formula. -/
def selectorLowOuterRow {k : ℕ} (inside : Fin k ⊕ Fin k → Prop)
    [DecidablePred inside] (cap : ℕ) (group : LowWindowMixedGroup inside)
    (slot : LowWindowCoordinate {i // inside i} cap) (i : Fin k ⊕ Fin k) :
    SelectorLowLocalRow × Bool × Bool :=
  if h : inside i then
    let label := lowWindowWord group.1 slot.val ⟨i,h⟩
    (i.elim (fun _ => .insideNormal) (fun _ => .insideOpposite),
      label.isSome,label.getD false)
  else
    (i.elim (fun _ => .outsideNormal) (fun _ => .outsideOpposite),
      lowWindowMixedGroupAnchor inside group i)

theorem selectorLowOuterRow_exact {k : ℕ} (inside : Fin k ⊕ Fin k → Prop)
    [DecidablePred inside] (cap : ℕ) (group : LowWindowMixedGroup inside)
    (slot : LowWindowCoordinate {i // inside i} cap) (i : Fin k ⊕ Fin k) :
    let r := selectorLowOuterRow inside cap group slot i
    let words := selectorLowLocalRowWords r.1 r.2.1 r.2.2
    words.length = i.elim (fun _ => 4) (fun _ => 3) ∧
      ∀ digit : LowWindowLetter i, words[digit.val]?.getD 0 =
        selectorLowOuterLocalFactors inside cap group slot i digit := by
  intro r words
  cases i with
  | inl i =>
    by_cases h : inside (.inl i)
    · refine ⟨by simp [words,r,selectorLowOuterRow,h,selectorLowLocalRowWords],?_⟩
      intro digit
      simpa [words,r,selectorLowOuterRow,selectorLowOuterLocalFactors,h,lowWindowMixedBasis]
        using selectorLowLocalRowWords_inNormal (lowWindowWord group.1 slot.val ⟨.inl i,h⟩) digit
    · refine ⟨by simp [words,r,selectorLowOuterRow,h,selectorLowLocalRowWords],?_⟩
      intro digit
      simpa [words,r,selectorLowOuterRow,selectorLowOuterLocalFactors,h,lowWindowMixedWeight]
        using selectorLowLocalRowWords_outNormal (lowWindowMixedGroupAnchor inside group (.inl i)) digit
  | inr i =>
    by_cases h : inside (.inr i)
    · refine ⟨by simp [words,r,selectorLowOuterRow,h,selectorLowLocalRowWords],?_⟩
      intro digit
      simpa [words,r,selectorLowOuterRow,selectorLowOuterLocalFactors,h,lowWindowMixedBasis]
        using selectorLowLocalRowWords_inOpposite (lowWindowWord group.1 slot.val ⟨.inr i,h⟩) digit
    · refine ⟨by simp [words,r,selectorLowOuterRow,h,selectorLowLocalRowWords],?_⟩
      intro digit
      simpa [words,r,selectorLowOuterRow,selectorLowOuterLocalFactors,h,lowWindowMixedWeight]
        using selectorLowLocalRowWords_outOpposite (lowWindowMixedGroupAnchor inside group (.inr i)) digit

/-- Runtime rows follow a coordinate ordering, with an empty row outside
the stored dimension. This function only specifies the records' values. -/
def selectorLowOuterScheduleWords {k : ℕ}
    (order : Fin (k+k) ≃ Fin k ⊕ Fin k)
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside] (cap : ℕ)
    (group : LowWindowMixedGroup inside) (slot : LowWindowCoordinate {i // inside i} cap)
    (i : ℕ) : List ℤ :=
  if hi : i < k+k then
    let r := selectorLowOuterRow inside cap group slot (order ⟨i,hi⟩)
    selectorLowLocalRowWords r.1 r.2.1 r.2.2
  else []

/-- The layer enumeration covers each supported outer word once, and its
compact digit at each coordinate is the actual nonzero local letter. -/
noncomputable def selectorLowOuterScheduleSupport {k : ℕ}
    (order : Fin (k+k) ≃ Fin k ⊕ Fin k)
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside] (cap : ℕ)
    (group : LowWindowMixedGroup inside) (slot : LowWindowCoordinate {i // inside i} cap) :
    let words := selectorLowOuterScheduleWords order inside cap group slot
    let choices := fun i => selectorLowLocalSupportCount (fun j => (words i)[j]?.getD 0) (words i).length
    Fin (selectorLowProductCount choices (k+k)) ≃
      {word : LowRunOuterLetters k //
        ∀ i, selectorLowOuterLocalFactors inside cap group slot i (word i) ≠ 0} := by
  intro words choices
  let w (i : ℕ) (j : ℕ) := (words i)[j]?.getD 0
  have he (i : Fin (k+k)) :
      let rad := (words i.val).length
      ∃ (e : Fin rad ≃ LowWindowLetter (order i)),
        (∀ d, (e d).val = d.val) ∧
        ∀ d, w i.val d.val = selectorLowOuterLocalFactors inside cap group slot (order i) (e d) := by
    have h := selectorLowOuterRow_exact inside cap group slot (order i)
    have hf : (words i.val).length = (order i).elim (fun _ => 4) (fun _ => 3) := by
      simpa [words,selectorLowOuterScheduleWords,i.isLt] using h.1
    refine ⟨finCongr hf,fun _ => rfl,?_⟩
    intro d
    have hh := h.2 (finCongr hf d)
    change (words i.val)[(finCongr hf d).val]?.getD 0 = _
    simpa only [words,selectorLowOuterScheduleWords,dif_pos i.isLt] using hh
  let letter (i : Fin (k+k)) := Classical.choose (he i)
  have hLetter (i : Fin (k+k)) (d : Fin ((words i.val).length)) :
      w i.val d.val = selectorLowOuterLocalFactors inside cap group slot (order i) (letter i d) :=
    (Classical.choose_spec (he i)).2 d
  let decode (i : Fin (k+k)) :
      {a : Fin ((words i.val).length) // w i.val a.val ≠ 0} ≃
      {a : LowWindowLetter (order i) // selectorLowOuterLocalFactors inside cap group slot (order i) a ≠ 0} :=
    (letter i).subtypeEquiv (fun d => by rw [hLetter])
  refine (selectorLowProductSupportEquiv w (fun i => (words i).length) (k+k)).trans ?_
  refine (Equiv.piCongrRight decode).trans ?_
  let F := fun i : Fin k ⊕ Fin k =>
    {a : LowWindowLetter i // selectorLowOuterLocalFactors inside cap group slot i a ≠ 0}
  refine (Equiv.piCongrLeft F order).trans ?_
  exact ⟨(fun v => ⟨fun i => (v i).val,fun i => (v i).property⟩),
    (fun v i => ⟨v.val i,v.property i⟩), (fun _ => rfl), (fun _ => rfl)⟩

end APSPResearch

end

/-! ### merged from `SelectorLowSparseScheduleBridge` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Total array-index views of the product schedule for the RAM theorem.
Only valid compact ranks are ever accessed. -/
noncomputable def selectorLowProductIndices (choices : ℕ → ℕ) (delta : ℕ → ℕ → ℕ)
    (seed n j : ℕ) : ℕ :=
  if h : j < selectorLowProductCount choices n then
    seed + ∑ i : Fin n, delta i.val (selectorLowProductWord choices n ⟨j,h⟩ i).val
  else 0

noncomputable def selectorLowProductWeights (choices : ℕ → ℕ) (factor : ℕ → ℕ → ℤ)
    (seed : ℤ) (n j : ℕ) : ℤ :=
  if h : j < selectorLowProductCount choices n then
    seed * ∏ i : Fin n, factor i.val (selectorLowProductWord choices n ⟨j,h⟩ i).val
  else 0

theorem selectorLowProductArrays_step (choices : ℕ → ℕ) (delta : ℕ → ℕ → ℕ)
    (factor : ℕ → ℕ → ℤ) (seed : ℕ) (scale : ℤ) {n a j : ℕ}
    (ha : a < choices n) (hj : j < selectorLowProductCount choices n) :
    selectorLowProductIndices choices delta seed (n+1) (a*selectorLowProductCount choices n+j) =
      selectorLowProductIndices choices delta seed n j + delta n a ∧
    selectorLowProductWeights choices factor scale (n+1) (a*selectorLowProductCount choices n+j) =
      selectorLowProductWeights choices factor scale n j * factor n a := by
  let t := @finProdFinEquiv (choices n) (selectorLowProductCount choices n) (⟨a,ha⟩,⟨j,hj⟩)
  have h := selectorLowProductWord_step choices delta factor seed scale ⟨a,ha⟩ ⟨j,hj⟩
  have ht : t.val = a*selectorLowProductCount choices n+j := h.1
  have hlt : t.val < selectorLowProductCount choices (n+1) := t.isLt
  rw [← ht]
  have he : (⟨t.val,hlt⟩ : Fin (selectorLowProductCount choices (n+1))) = t := Fin.ext rfl
  simpa only [selectorLowProductIndices,selectorLowProductWeights,dif_pos hlt,dif_pos hj,he,t]
    using h.2

@[simp] theorem selectorLowProductIndices_initial (choices : ℕ → ℕ) (delta : ℕ → ℕ → ℕ)
    (seed : ℕ) : selectorLowProductIndices choices delta seed 0 0 = seed := by
  simp [selectorLowProductIndices,selectorLowProductCount]

@[simp] theorem selectorLowProductWeights_initial (choices : ℕ → ℕ) (factor : ℕ → ℕ → ℤ)
    (scale : ℤ) : selectorLowProductWeights choices factor scale 0 0 = scale := by
  simp [selectorLowProductWeights,selectorLowProductCount]

/-- Execute the concrete compact-record schedule. The only mathematical
input data are the rank and weight seeds. All intermediate rows are forced
by the actual compact digit and factor columns. -/
theorem selectorLowSparseProductRecords_meets {lim : Limits} {P : Program}
    {d entry pLayer pExtend rankA weightA rankB weightB dim descriptors seed : ℕ}
    {μ : ℕ → ℤ} (scale : ℤ) (deltaPtr factorPtr stride : ℕ → ℕ)
    (kind : ℕ → SelectorLowLocalRow) (a b : ℕ → Bool) (keep : ℕ → Prop)
    (he : P[entry]? = some (selectorLowSparseScheduleBody pLayer))
    (hLayer : P[pLayer]? = some (selectorLowSparseLayerBody pExtend))
    (hExtend : P[pExtend]? = some selectorLowSparseExtendBody)
    (hDepth : d+1 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSmall : (3 : ℤ) ≤ lim.word) (hDim : (dim : ℤ) ≤ lim.word)
    (hDescriptors : descriptors+3*dim ≤ lim.space) :
    let words := fun i => selectorLowLocalRowWords (kind i) (a i) (b i)
    let localWeight := fun i j => (words i)[j]?.getD 0
    let choices := fun i => selectorLowLocalSupportCount (localWeight i) (words i).length
    let count := selectorLowProductCount choices
    let digit := fun i q => if h : q < choices i then
      ((selectorLowLocalSupportEquiv (localWeight i) (words i).length).symm ⟨q,h⟩).val.val else 0
    let delta := fun i q => digit i q * stride i
    let factor := fun i q => localWeight i (digit i q)
    let indices := selectorLowProductIndices choices delta seed
    let weights := selectorLowProductWeights choices factor scale
    (∀ i ≤ dim, (count i : ℤ) ≤ lim.word) →
    (∀ i < dim, (choices i : ℤ) ≤ lim.word) →
    (∀ i < dim, selectorLowSupportRecordLoaded (kind i) (a i) (b i) (stride i)
      (deltaPtr i) (factorPtr i) (descriptors+3*i) μ) →
    (∀ i < dim, ∀ j < 3, keep (descriptors+3*i+j)) →
    μ rankA = (seed : ℤ) → μ weightA = scale →
    (∀ i ≤ dim,
      (selectorLowPrivateBuffers rankA rankB i).1+count i ≤ lim.space ∧
      (selectorLowPrivateBuffers weightA weightB i).1+count i ≤ lim.space) →
    (∀ i ≤ dim, Apart (selectorLowPrivateBuffers rankA rankB i).1 (count i)
        (selectorLowPrivateBuffers weightA weightB i).1 (count i)) →
    (∀ i < dim, ∀ j < count i,
      let r := selectorLowPrivateBuffers rankA rankB i
      let w := selectorLowPrivateBuffers weightA weightB i
      (Outside r.2 (count (i+1)) (r.1+j) ∧ Outside w.2 (count (i+1)) (r.1+j)) ∧
      (Outside r.2 (count (i+1)) (w.1+j) ∧ Outside w.2 (count (i+1)) (w.1+j))) →
    (∀ i < dim, ∀ z, keep z →
      Outside (selectorLowPrivateBuffers rankA rankB i).2 (count (i+1)) z ∧
        Outside (selectorLowPrivateBuffers weightA weightB i).2 (count (i+1)) z) →
    (∀ i < dim, deltaPtr i+choices i ≤ lim.space ∧ factorPtr i+choices i ≤ lim.space) →
    (∀ i < dim, ∀ a < choices i, keep (deltaPtr i+a) ∧ keep (factorPtr i+a)) →
    (∀ i < dim, ∀ a < choices i, ∀ j < count i,
      (indices i j : ℤ)+delta i a ≤ lim.word ∧ |weights i j*factor i a| ≤ lim.word) →
    Meets lim P entry d [rankA,weightA,rankB,weightB,dim,descriptors,1] μ
      ((∑ i ∈ Finset.range dim, (choices i*(80*count i+75)+110))+10)
      (fun ret out => ret = ((selectorLowPrivateBuffers rankA rankB dim).1 : ℤ) ∧
        (∀ j < count dim,
          out ((selectorLowPrivateBuffers rankA rankB dim).1+j) = (indices dim j : ℤ) ∧
          out ((selectorLowPrivateBuffers weightA weightB dim).1+j) = weights dim j) ∧
        ∀ z, keep z → out z = μ z) := by
  intro words localWeight choices count digit delta factor indices weights
    hCount hWords hRecords hKeep hSeed hScale hBuffers hPSep hInputSep
    hKeepSep hLocal hLocalKeep hValues
  refine selectorLowSparseScheduleRecords_meets count deltaPtr factorPtr stride kind a b indices weights
    keep he hLayer hExtend hDepth hSpace hSmall hDim hDescriptors
    hCount (fun _ _ => rfl) hWords hRecords hKeep ?_ hBuffers hPSep hInputSep
    hKeepSep hLocal hLocalKeep hValues ?_
  · intro j hj
    have h0 : j = 0 := by change j < 1 at hj; omega
    subst j
    simpa [indices,weights] using And.intro hSeed hScale
  · intro i _ t ht j hj
    exact selectorLowProductArrays_step choices delta factor seed scale ht hj

theorem selectorLowOuterScheduleSupport_digit {k : ℕ}
    (order : Fin (k+k) ≃ Fin k ⊕ Fin k)
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside] (cap : ℕ)
    (group : LowWindowMixedGroup inside) (slot : LowWindowCoordinate {i // inside i} cap) :
    let words := selectorLowOuterScheduleWords order inside cap group slot
    let w := fun i j => (words i)[j]?.getD 0
    let rad := fun i => (words i).length
    let choices := fun i => selectorLowLocalSupportCount (w i) (rad i)
    ∀ (j : Fin (selectorLowProductCount choices (k+k))) (i : Fin (k+k)),
      let a := selectorLowProductSupportEquiv w rad (k+k) j i
      let word := (selectorLowOuterScheduleSupport order inside cap group slot j).val
      (word (order i)).val = a.val.val ∧
        selectorLowOuterLocalFactors inside cap group slot (order i) (word (order i)) = w i.val a.val.val := by
  intro words w rad choices j i digit word
  unfold word selectorLowOuterScheduleSupport
  simp only [Equiv.trans_apply,Equiv.coe_fn_mk,Equiv.piCongrLeft_apply_apply,Equiv.piCongrRight_apply,Pi.map,Equiv.subtypeEquiv_apply]
  have he : ∃ (e : Fin (rad i.val) ≃ LowWindowLetter (order i)),
      (∀ d, (e d).val = d.val) ∧
      ∀ d, w i.val d.val = selectorLowOuterLocalFactors inside cap group slot (order i) (e d) := by
    have h := selectorLowOuterRow_exact inside cap group slot (order i)
    have hf : rad i.val = (order i).elim (fun _ => 4) (fun _ => 3) := by
      simpa [rad,words,selectorLowOuterScheduleWords,i.isLt] using h.1
    refine ⟨finCongr hf,fun _ => rfl,?_⟩
    intro d
    change (words i.val)[(finCongr hf d).val]?.getD 0 = _
    simpa only [words,selectorLowOuterScheduleWords,dif_pos i.isLt] using h.2 (finCongr hf d)
  exact ⟨(Classical.choose_spec he).1 digit.val, ((Classical.choose_spec he).2 digit.val).symm⟩

noncomputable def selectorLowOuterScheduleJob {k : ℕ}
    (order : Fin (k+k) ≃ Fin k ⊕ Fin k)
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside] (cap : ℕ)
    (group : LowWindowMixedGroup inside) (slot : LowWindowCoordinate {i // inside i} cap) :
    let words := selectorLowOuterScheduleWords order inside cap group slot
    let choices := fun i => selectorLowLocalSupportCount (fun j => (words i)[j]?.getD 0) (words i).length
    Fin (selectorLowProductCount choices (k+k)) ↪ SelectorLowRootWindowIndex inside :=
  ((selectorLowOuterScheduleSupport order inside cap group slot).toEmbedding.trans
    ⟨Subtype.val,Subtype.val_injective⟩).trans (lowWindowSplit inside).toEmbedding

theorem selectorLowOuterScheduleJob_omit {k : ℕ}
    (order : Fin (k+k) ≃ Fin k ⊕ Fin k)
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside] (cap : ℕ)
    (group : LowWindowMixedGroup inside) (slot : LowWindowCoordinate {i // inside i} cap)
    (idx : SelectorLowRootWindowIndex inside)
    (hOmit : ∀ j, selectorLowOuterScheduleJob order inside cap group slot j ≠ idx) :
    selectorLowRootWindowWeight inside cap group slot idx = 0 := by
  by_contra h
  let w := (lowWindowSplit inside).symm idx
  have hW : selectorLowRootWindowWeight inside cap group slot (lowWindowSplit inside w) ≠ 0 := by
    simpa [w] using h
  rw [selectorLowRootWindowWeight_prod] at hW
  have hp : ∀ i, selectorLowOuterLocalFactors inside cap group slot i (w i) ≠ 0 := by
    intro i
    have h := Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hW).2
    exact h i (Finset.mem_univ _)
  obtain ⟨j,hj⟩ := (selectorLowOuterScheduleSupport order inside cap group slot).surjective ⟨w,hp⟩
  apply hOmit j
  change lowWindowSplit inside (((selectorLowOuterScheduleSupport order inside cap group slot) j).val) = idx
  rw [hj]
  exact Equiv.apply_symm_apply _ _

/-- The final product columns are the true physical read offsets and signed
outer-window weights, with seed factors for the selected private channel. -/
theorem selectorLowOuterScheduleColumns {M k stride degree : ℕ}
    (normalRare : Fin M → Bool) (channelFactor : ℤ)
    (order : Fin (k+k) ≃ Fin k ⊕ Fin k)
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside] (cap : ℕ)
    (group : LowWindowMixedGroup inside) (slot : LowWindowCoordinate {i // inside i} cap) :
    let words := selectorLowOuterScheduleWords order inside cap group slot
    let w := fun i j => (words i)[j]?.getD 0
    let choices := fun i => selectorLowLocalSupportCount (w i) (words i).length
    let digit := fun i q => if h : q < choices i then
      ((selectorLowLocalSupportEquiv (w i) (words i).length).symm ⟨q,h⟩).val.val else 0
    let delta := fun i q => if hi : i < k+k then digit i q *
      (selectorLowOuterWordPlace (order ⟨i,hi⟩)*(2^M*stride)) else 0
    let factor := fun i q => w i (digit i q)
    let seed := (selectorLowPrivateChannelRank normalRare).val*stride+degree
    let scale := (∏ i ∈ slot.val, if group.1 i then -1 else 1)*channelFactor
    ∀ j : Fin (selectorLowProductCount choices (k+k)),
      let outer := (selectorLowOuterScheduleSupport order inside cap group slot j).val
      let job := selectorLowOuterScheduleJob order inside cap group slot j
      selectorLowProductIndices choices delta seed (k+k) j.val =
        selectorLowRootWindowOffset stride (selectorLowOuterWordRank outer).val normalRare degree ∧
      selectorLowProductWeights choices factor scale (k+k) j.val =
        selectorLowRootWindowWeight inside cap group slot job*channelFactor := by
  intro words w choices digit delta factor seed scale j outer job
  have hLocal (i : Fin (k+k)) :
      let z := (selectorLowProductWord choices (k+k) j i).val
      (outer (order i)).val = digit i.val z ∧
        selectorLowOuterLocalFactors inside cap group slot (order i) (outer (order i)) = factor i.val z := by
    have hi := (selectorLowProductWord choices (k+k) j i).isLt
    simpa only [outer,digit,factor,selectorLowProductSupportEquiv,Equiv.trans_apply,
      Equiv.piCongrRight_apply,Pi.map,dif_pos hi] using
      selectorLowOuterScheduleSupport_digit order inside cap group slot j i
  constructor
  · rw [selectorLowRootWindowOffset_sum]
    rw [selectorLowProductIndices,dif_pos j.isLt]
    congr 1
    rw [← Equiv.sum_comp order]
    apply Finset.sum_congr rfl
    intro i _
    simp only [delta,dif_pos i.isLt,(hLocal i).1]
  · change _ = selectorLowRootWindowWeight inside cap group slot (lowWindowSplit inside outer)*channelFactor
    rw [selectorLowRootWindowWeight_prod]
    rw [selectorLowProductWeights,dif_pos j.isLt]
    rw [← Equiv.prod_comp order]
    have hProd :
        (∏ i : Fin (k+k), factor i.val (selectorLowProductWord choices (k+k) j i).val) =
          ∏ i : Fin (k+k), selectorLowOuterLocalFactors inside cap group slot (order i) (outer (order i)) :=
      Finset.prod_congr rfl (fun i _ => (hLocal i).2.symm)
    rw [hProd]
    dsimp only [scale,Function.comp_apply]
    ac_rfl

/-- The schedule controller consumes the genuine outer-window support
records and publishes exactly the arrays consumed by the packed gather. -/
theorem selectorLowSparseOuterSchedule_meets
    {lim : Limits} {P : Program} {d entry pLayer pExtend rankA weightA rankB weightB
      descriptors M k stride degree : ℕ} {μ : ℕ → ℤ}
    (normalRare : Fin M → Bool) (channelFactor : ℤ)
    (order : Fin (k+k) ≃ Fin k ⊕ Fin k)
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside] (cap : ℕ)
    (group : LowWindowMixedGroup inside) (slot : LowWindowCoordinate {i // inside i} cap)
    (deltaPtr factorPtr : ℕ → ℕ) (keep : ℕ → Prop)
    (he : P[entry]? = some (selectorLowSparseScheduleBody pLayer))
    (hLayer : P[pLayer]? = some (selectorLowSparseLayerBody pExtend))
    (hExtend : P[pExtend]? = some selectorLowSparseExtendBody)
    (hDepth : d+1 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSmall : (3 : ℤ) ≤ lim.word) (hDim : ((k+k : ℕ) : ℤ) ≤ lim.word)
    (hDescriptors : descriptors+3*(k+k) ≤ lim.space) :
    let dim := k+k
    let words := selectorLowOuterScheduleWords order inside cap group slot
    let w := fun i j => (words i)[j]?.getD 0
    let choices := fun i => selectorLowLocalSupportCount (w i) (words i).length
    let count := selectorLowProductCount choices
    let digit := fun i q => if h : q < choices i then
      ((selectorLowLocalSupportEquiv (w i) (words i).length).symm ⟨q,h⟩).val.val else 0
    let place := fun i => if hi : i < dim then selectorLowOuterWordPlace (order ⟨i,hi⟩)*(2^M*stride) else 0
    let delta := fun i q => if hi : i < dim then digit i q *
      (selectorLowOuterWordPlace (order ⟨i,hi⟩)*(2^M*stride)) else 0
    let factor := fun i q => w i (digit i q)
    let seed := (selectorLowPrivateChannelRank normalRare).val*stride+degree
    let scale := (∏ i ∈ slot.val, if group.1 i then -1 else 1)*channelFactor
    let indices := selectorLowProductIndices choices delta seed
    let weights := selectorLowProductWeights choices factor scale
    let job := selectorLowOuterScheduleJob order inside cap group slot
    let rank := fun j => if h : j < count dim then selectorLowRootWindowOffset stride
      (selectorLowOuterWordRank ((lowWindowSplit inside).symm (job ⟨j,h⟩))).val normalRare degree else 0
    (∀ i ≤ dim, (count i : ℤ) ≤ lim.word) →
    (∀ i < dim, (choices i : ℤ) ≤ lim.word) →
    (∀ i : Fin dim, let r := selectorLowOuterRow inside cap group slot (order i)
      selectorLowSupportRecordLoaded r.1 r.2.1 r.2.2 (place i.val)
        (deltaPtr i.val) (factorPtr i.val) (descriptors+3*i.val) μ) →
    (∀ i < dim, ∀ j < 3, keep (descriptors+3*i+j)) →
    μ rankA = (seed : ℤ) → μ weightA = scale →
    (∀ i ≤ dim,
      (selectorLowPrivateBuffers rankA rankB i).1+count i ≤ lim.space ∧
      (selectorLowPrivateBuffers weightA weightB i).1+count i ≤ lim.space) →
    (∀ i ≤ dim, Apart (selectorLowPrivateBuffers rankA rankB i).1 (count i)
        (selectorLowPrivateBuffers weightA weightB i).1 (count i)) →
    (∀ i < dim, ∀ j < count i,
      let r := selectorLowPrivateBuffers rankA rankB i
      let w := selectorLowPrivateBuffers weightA weightB i
      (Outside r.2 (count (i+1)) (r.1+j) ∧ Outside w.2 (count (i+1)) (r.1+j)) ∧
      (Outside r.2 (count (i+1)) (w.1+j) ∧ Outside w.2 (count (i+1)) (w.1+j))) →
    (∀ i < dim, ∀ z, keep z →
      Outside (selectorLowPrivateBuffers rankA rankB i).2 (count (i+1)) z ∧
        Outside (selectorLowPrivateBuffers weightA weightB i).2 (count (i+1)) z) →
    (∀ i < dim, deltaPtr i+choices i ≤ lim.space ∧ factorPtr i+choices i ≤ lim.space) →
    (∀ i < dim, ∀ a < choices i, keep (deltaPtr i+a) ∧ keep (factorPtr i+a)) →
    (∀ i < dim, ∀ a < choices i, ∀ j < count i,
      (indices i j : ℤ)+delta i a ≤ lim.word ∧ |weights i j*factor i a| ≤ lim.word) →
    Meets lim P entry d [rankA,weightA,rankB,weightB,dim,descriptors,1] μ
      ((∑ i ∈ Finset.range dim, (choices i*(80*count i+75)+110))+10)
      (fun ret out => ret = ((selectorLowPrivateBuffers rankA rankB dim).1 : ℤ) ∧
        (∀ j < count dim,
          out ((selectorLowPrivateBuffers rankA rankB dim).1+j) = (rank j : ℤ) ∧
          out ((selectorLowPrivateBuffers weightA weightB dim).1+j) =
            (if hj : j < count dim then
              selectorLowRootWindowWeight inside cap group slot (job ⟨j,hj⟩)*channelFactor else 0)) ∧
        ∀ z, keep z → out z = μ z) := by
  intro dim words w choices count digit place delta factor seed scale indices weights job rank
    hCount hWords hRecords hKeep hSeed hScale hBuffers hOutputSep hInputSep hKeepSep
    hLocal hLocalKeep hValues
  have hRead (i : ℕ) (hi : i < dim) :
      μ (descriptors+3*i) = (choices i : ℤ) ∧
      μ (descriptors+3*i+1) = (deltaPtr i : ℤ) ∧
      μ (descriptors+3*i+2) = (factorPtr i : ℤ) := by
    have h := selectorLowSupportRecordLoaded_read (hRecords ⟨i,hi⟩)
    have hi' : i < k+k := hi
    simpa only [choices,w,words,selectorLowOuterScheduleWords,dif_pos hi'] using
      And.intro h.1 (And.intro h.2.1 h.2.2.1)
  have hLocalData (i : ℕ) (hi : i < dim) (q : ℕ) (hq : q < choices i) :
      μ (deltaPtr i+q) = (delta i q : ℤ) ∧ μ (factorPtr i+q) = factor i q := by
    have h := (selectorLowSupportRecordLoaded_read (hRecords ⟨i,hi⟩)).2.2.2
    have hi' : i < k+k := hi
    let row := selectorLowOuterRow inside cap group slot (order ⟨i,hi⟩)
    let xs := selectorLowLocalRowWords row.1 row.2.1 row.2.2
    have hEq : words i = xs := by
      simp only [words,selectorLowOuterScheduleWords,dif_pos hi',row,xs]
    let C (ys : List ℤ) := selectorLowLocalSupportCount (fun j => ys[j]?.getD 0) ys.length
    let E (ys : List ℤ) := selectorLowLocalSupportEquiv (fun j => ys[j]?.getD 0) ys.length
    have hData (ys : List ℤ) (hy : ys = xs) (hq : q < C ys) :
        μ (deltaPtr i+q) = ((((E ys).symm ⟨q,hq⟩).val.val*place i : ℕ) : ℤ) ∧
          μ (factorPtr i+q) = ys[((E ys).symm ⟨q,hq⟩).val.val]?.getD 0 := by
      subst ys
      exact h ⟨q,hq⟩
    simp only [delta,factor,digit,dif_pos hi,dif_pos hq]
    simpa only [place,dif_pos hi] using hData (words i) hEq hq
  have hInit (j : ℕ) (hj : j < count 0) :
      μ (rankA+j) = (indices 0 j : ℤ) ∧ μ (weightA+j) = weights 0 j := by
    have hj' : j = 0 := by change j < 1 at hj; omega
    subst j
    simpa [indices,weights] using And.intro hSeed hScale
  have hRun := selectorLowSparseScheduleLayers_meets count choices deltaPtr factorPtr delta factor
    indices weights keep he hLayer hExtend hDepth hSpace hSmall hDim hDescriptors hCount
    (fun _ _ => rfl) hWords hRead hKeep hInit hBuffers hOutputSep hInputSep hKeepSep
    hLocal hLocalKeep hLocalData hValues
    (fun _ _ _ ha _ hj => selectorLowProductArrays_step choices delta factor seed scale ha hj)
  refine hRun.mono le_rfl ?_
  intro ret out h
  refine ⟨h.1,?_,h.2.2⟩
  intro j hj
  have hCol := selectorLowOuterScheduleColumns (stride := stride) (degree := degree) normalRare
    channelFactor order inside cap group slot ⟨j,hj⟩
  constructor
  · rw [(h.2.1 j hj).1]
    congr 1
    simpa only [indices,rank,dif_pos hj,job,selectorLowOuterScheduleJob,
      Function.Embedding.trans_apply,Equiv.toEmbedding_apply,Function.Embedding.coeFn_mk,
      Equiv.symm_apply_apply] using hCol.1
  · rw [(h.2.1 j hj).2,dif_pos hj]
    exact hCol.2

end APSPResearch

end

/-! ### merged from `SelectorLowOuterGatherRAM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Polynomial

/-- Emit the packed private channel roots, then build and consume the sparse
schedule for one requested window coefficient. -/
def selectorLowOuterGatherBody (pBlocks pGather : ℕ) : Stmt :=
  .call pBlocks [v 0,v 1,v 2,v 3,k 0] 13 ;;
  .call pGather [v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 1] 0

theorem selectorLowOuterGather_meets
    {lim : Limits} {P : Program}
    {entry pBlocks pGather d context base count width rankA weightA rankB weightB
      dim descriptors initial terms liveWeight blockTime gatherTime : ℕ} {μ : ℕ → ℤ}
    (cells : ℕ → ℕ → ℤ) (keep : ℕ → Prop) (value : ℤ)
    (he : P[entry]? = some (selectorLowOuterGatherBody pBlocks pGather))
    (hDepth : d < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hBlocks : Meets lim P pBlocks (d+1) [context,base,count,width,0] μ blockTime
      (fun _ mid => (∀ j < count, ∀ i < width, mid (base+j*width+i) = cells j i) ∧
        ∀ z, keep z → mid z = μ z))
    (hGather : ∀ mid, (∀ j < count, ∀ i < width, mid (base+j*width+i) = cells j i) →
      (∀ z, keep z → mid z = μ z) →
      Meets lim P pGather (d+1)
        [rankA,weightA,rankB,weightB,dim,descriptors,initial,terms,liveWeight,base]
        mid gatherTime (fun ret out => ret = value ∧ ∀ z, keep z → out z = mid z)) :
    Meets lim P entry d
      [context,base,count,width,rankA,weightA,rankB,weightB,dim,descriptors,initial,terms,liveWeight]
      μ (blockTime+gatherTime+40) (fun ret out => ret = value ∧ ∀ z, keep z → out z = μ z) := by
  apply Meets.of_body he
  unfold selectorLowOuterGatherBody
  refine Ends.callToThen hBlocks ?_ (by light_side) hDepth (by light_time)
  intro ret mid ⟨hCells,hKeep⟩
  refine Ends.callTo (hGather mid hCells hKeep) ?_ (by light_side) hDepth (by light_time)
  intro result out ⟨hValue,hFrame⟩
  exact ⟨hValue,fun z hz => (hFrame z hz).trans (hKeep z hz)⟩

/-- Reindex the block sweep's output by outer words for the sparse gather. -/
theorem selectorLowOuterRoots_indexed_meets
    {lim : Limits} {P : Program} {entry d time base count M k stride degree : ℕ}
    {args : List ℤ} {μ : ℕ → ℤ} {keep : (ℕ → ℤ) → Prop}
    (right : Bool) (raw : AlignedRawHalf M k → ℤ) (outer : ℕ → LowRunOuterLetters k)
    (outerRank : LowRunOuterLetters k → Fin count)
    (hRank : ∀ word, outer (outerRank word).val = word)
    (opposite : Fin M → Fin 3) (channel : Finset (LowRunSite M))
    (hOpp : lowRunPrivateOpposite right channel = opposite) (hDegree : degree < stride)
    (hm : M < stride) (z : ℕ → ℕ → ℤ)
    (hz : ∀ a < count, ∀ j : Fin (3^M), z a j.val =
      lowWindowForward (fun _ => selectorLowPrivateBasis)
        (fun normal => raw (lowRunJoinOuter (normal,opposite) (outer a)))
        (selectorLowPrivateLabelsAt M j))
    (hRun : Meets lim P entry d args μ time (fun _ out =>
      (∀ a < count, ∀ i < 2^M*stride, out (base+a*(2^M*stride)+i) =
        ∑ q ∈ Finset.range (3^M), if (if h : q < 3^M then
          selectorLowPrivateRouteOffset stride M (selectorLowPrivateLabelsAt M ⟨q,h⟩)
          else 0) = i then z a q else 0) ∧ keep out)) :
    let rare := fun i : Fin M => decide ((if right then Sum.inr i else Sum.inl i) ∈ channel)
    let factor := (2 : ℤ)^((Finset.univ : Finset (Fin M)).filter
      (fun i => (if right then Sum.inl i else Sum.inr i) ∉ channel)).card
    Meets lim P entry d args μ time (fun _ out =>
      (∀ word, (lowRunChannelRoot right raw channel word).coeff degree =
        factor * out (base+selectorLowRootWindowOffset stride (outerRank word).val rare degree)) ∧
      keep out) := by
  intro rare factor
  refine (selectorLowOuterBlocks_roots_meets right raw outer opposite hm z hz hRun).mono le_rfl ?_
  intro _ out ⟨hRoot,hKeep⟩
  refine ⟨fun word => ?_,hKeep⟩
  have h := hRoot (outerRank word).val (outerRank word).isLt channel hOpp degree hDegree
  rw [hRank word] at h
  simpa only [factor,rare,selectorLowRootWindowOffset,Nat.add_assoc] using h

/-- Use the physical channel block layout to derive each sparse read address. -/
theorem selectorLowPackedSparseWindowGather_meets {lim : Limits} {P : Program}
    {d entry pSchedule pGather rankA weightA rankB weightB dim descriptors initial terms
      base count stride scheduleTime : ℕ} {μ : ℕ → ℤ}
    (weight : ℕ → ℤ) (keep : ℕ → Prop)
    {M k : ℕ} (right : Bool) (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside]
    (cap degree : ℕ) (group : LowWindowMixedGroup inside)
    (slot : LowWindowCoordinate {i // inside i} cap)
    (job : Fin terms ↪ SelectorLowRootWindowIndex inside)
    (channel : Finset (LowRunSite M)) (raw : AlignedRawHalf M k → ℤ)
    (outerRank : LowRunOuterLetters k → Fin count)
    (he : P[entry]? = some (selectorLowSparseGatherBody pSchedule pGather))
    (hGather : P[pGather]? = some selectorLowWeightedGatherBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hRank : (selectorLowPrivateBuffers rankA rankB dim).1+terms ≤ lim.space)
    (hWeight : (selectorLowPrivateBuffers weightA weightB dim).1+terms ≤ lim.space)
    (hBase : base+count*(2^M*stride) ≤ lim.space) (hDegree : degree < stride) :
    let rare := fun i : Fin M => decide ((if right then Sum.inr i else Sum.inl i) ∈ channel)
    let factor := (2 : ℤ)^((Finset.univ : Finset (Fin M)).filter
      (fun i => (if right then Sum.inl i else Sum.inr i) ∉ channel)).card
    let offset := fun outer => selectorLowRootWindowOffset stride (outerRank outer).val rare degree
    let rank := fun j => if h : j < terms then offset ((lowWindowSplit inside).symm (job ⟨j,h⟩)) else 0
    (∀ outer, (lowRunChannelRoot right raw channel outer).coeff degree = factor * μ (base+offset outer)) →
    (∀ j : Fin terms, weight j.val = selectorLowRootWindowWeight inside cap group slot (job j)*factor) →
    (∀ idx, (∀ j, job j ≠ idx) → selectorLowRootWindowWeight inside cap group slot idx = 0) →
    (∀ j < terms, keep (base+rank j)) →
    (∀ j < terms, |weight j| ≤ lim.word ∧ |μ (base+rank j)| ≤ lim.word) →
    ((∑ j ∈ Finset.range terms, |weight j*μ (base+rank j)|) ≤ lim.word) →
    (Meets lim P pSchedule (d+1) [rankA,weightA,rankB,weightB,dim,descriptors,initial]
      μ scheduleTime (fun ret out => ret = ((selectorLowPrivateBuffers rankA rankB dim).1 : ℤ) ∧
        (∀ j < terms, out ((selectorLowPrivateBuffers rankA rankB dim).1+j) = (rank j : ℤ) ∧
          out ((selectorLowPrivateBuffers weightA weightB dim).1+j) = weight j) ∧
        ∀ z, keep z → out z = μ z)) →
    Meets lim P entry d [rankA,weightA,rankB,weightB,dim,descriptors,initial,terms,
      (selectorLowPrivateBuffers weightA weightB dim).1,base] μ
      (scheduleTime+selectorLowWeightedGatherTime terms+35)
      (fun ret out => ret = (lowWindowStoredVector cap group.1
        (lowWindowForward (fun i => lowWindowMixedBasis i.val)
          (lowWindowRestrictedRaw inside
            (fun i => lowWindowMixedWeight (lowWindowMixedGroupAnchor inside group) i.val)
            (lowRunChannelRoot right raw channel))) slot).coeff degree ∧
        ∀ z, keep z → out z = μ z) := by
  intro rare factor offset rank hPacked hW hOmit hKeep hWord hSum hSchedule
  have hRange : ∀ j < terms, rank j < count*(2^M*stride) := by
    intro j hj
    simpa only [rank,offset,dif_pos hj] using selectorLowRootWindowOffset_lt rare hDegree
      (outerRank ((lowWindowSplit inside).symm (job ⟨j,hj⟩))).isLt
  refine selectorLowSparseWindowGather_meets rank weight keep inside cap degree group slot job
    (lowRunChannelRoot right raw channel) factor ?_ hW ?_ he hGather hDepth hSpace
    hRank hWeight hBase hRange hKeep hWord hSum hSchedule
  · intro j
    simpa only [rank,dif_pos j.isLt] using hPacked ((lowWindowSplit inside).symm (job j))
  · intro idx h
    rw [hOmit idx h,zero_mul]

theorem selectorLowLocalRowSupport_pos (kind : SelectorLowLocalRow) (a b : Bool) :
    let words := selectorLowLocalRowWords kind a b
    0 < selectorLowLocalSupportCount (fun j => words[j]?.getD 0) words.length := by
  cases kind <;> cases a <;> cases b <;> decide

theorem selectorLowProductCount_monoOn {dim : ℕ} (choices : ℕ → ℕ)
    (hPositive : ∀ i < dim, 0 < choices i) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ dim) :
    selectorLowProductCount choices i ≤ selectorLowProductCount choices j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    have h : j < dim := hj
    change selectorLowProductCount choices i ≤ choices j * selectorLowProductCount choices j
    exact (ih h.le).trans (Nat.le_mul_of_pos_left _ (hPositive j h))

theorem selectorLowProductScheduleTime_le {dim : ℕ} (choices : ℕ → ℕ)
    (hPositive : ∀ i < dim, 0 < choices i) :
    let count := selectorLowProductCount choices
    (∑ i ∈ Finset.range dim, (choices i*(80*count i+75)+110))+10 ≤
      dim*(155*count dim+110)+10 := by
  intro count
  have hMono (i j : ℕ) (hij : i ≤ j) (hj : j ≤ dim) : count i ≤ count j :=
    selectorLowProductCount_monoOn choices hPositive hij hj
  have hCount (i : ℕ) (hi : i ≤ dim) : 0 < count i :=
    (show 0 < (1 : ℕ) by decide).trans_le (hMono 0 i (Nat.zero_le _) hi)
  apply Nat.add_le_add_right
  calc
    _ ≤ ∑ i ∈ Finset.range dim, (155*count dim+110) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have hScale : choices i ≤ choices i*count i :=
        Nat.le_mul_of_pos_right _ (hCount i hi'.le)
      have hPrefix : choices i*count i ≤ count dim := hMono (i+1) dim hi' le_rfl
      calc
        _ = 80*(choices i*count i)+75*choices i+110 := by ring
        _ ≤ 80*count dim+75*count dim+110 := by omega
        _ = _ := by omega
    _ = _ := by simp

/-- The sparse phase is linear in the number of supported terms per
coordinate, including all layer calls and the final coefficient read. -/
theorem selectorLowCanonicalGatherTime_le {k : ℕ}
    (order : Fin (k+k) ≃ Fin k ⊕ Fin k)
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside] (cap : ℕ)
    (group : LowWindowMixedGroup inside) (slot : LowWindowCoordinate {i // inside i} cap) :
    let dim := k+k
    let words := selectorLowOuterScheduleWords order inside cap group slot
    let choices := fun i => selectorLowLocalSupportCount (fun j => (words i)[j]?.getD 0) (words i).length
    let count := selectorLowProductCount choices
    (((∑ i ∈ Finset.range dim, (choices i*(80*count i+75)+110))+10) +
      selectorLowWeightedGatherTime (count dim)+35) ≤
      dim*(155*count dim+110)+55*count dim+70 := by
  intro dim words choices count
  have hPositive (i : ℕ) (hi : i < dim) : 0 < choices i := by
    let row := selectorLowOuterRow inside cap group slot (order ⟨i,hi⟩)
    have hi' : i < k+k := hi
    simpa only [choices,words,selectorLowOuterScheduleWords,dif_pos hi'] using
      selectorLowLocalRowSupport_pos row.1 row.2.1 row.2.2
  have h := selectorLowProductScheduleTime_le choices hPositive
  dsimp only [count,selectorLowWeightedGatherTime]
  omega

/-- The RAM schedule's final count is the exact outer coefficient support. -/
theorem selectorLowCanonicalCount_eq_support {k : ℕ}
    (order : Fin (k+k) ≃ Fin k ⊕ Fin k)
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside] (cap : ℕ)
    (group : LowWindowMixedGroup inside) (slot : LowWindowCoordinate {i // inside i} cap) :
    let words := selectorLowOuterScheduleWords order inside cap group slot
    let choices := fun i => selectorLowLocalSupportCount (fun j => (words i)[j]?.getD 0) (words i).length
    selectorLowProductCount choices (k+k) =
      Fintype.card {idx : SelectorLowRootWindowIndex inside //
        selectorLowRootWindowWeight inside cap group slot idx ≠ 0} := by
  classical
  intro words choices
  have hSign : (∏ i ∈ slot.val, if group.1 i then (-1 : ℤ) else 1) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    split <;> decide
  let e : {word : LowRunOuterLetters k //
      ∀ i, selectorLowOuterLocalFactors inside cap group slot i (word i) ≠ 0} ≃
      {idx : SelectorLowRootWindowIndex inside //
        selectorLowRootWindowWeight inside cap group slot idx ≠ 0} :=
    (lowWindowSplit inside).subtypeEquiv (fun outer => by
      rw [selectorLowRootWindowWeight_prod, mul_ne_zero_iff, and_iff_right hSign,
        Finset.prod_ne_zero_iff]
      simp only [Finset.mem_univ, true_implies])
  simpa only [Fintype.card_fin] using
    Fintype.card_congr ((selectorLowOuterScheduleSupport order inside cap group slot).trans e)

/-- The four adjacent work buffers suffice for every rank and weight
exchange when each live prefix fits in one buffer. -/
theorem selectorLowSparseContiguousBuffers {lim : Limits}
    {dim arena capacity : ℕ} (choices : ℕ → ℕ) (keep : ℕ → Prop)
    (hPositive : ∀ i < dim, 0 < choices i)
    (hCapacity : selectorLowProductCount choices dim ≤ capacity)
    (hArena : arena+4*capacity ≤ lim.space)
    (hProtected : ∀ z, keep z → Outside arena (4*capacity) z) :
    let count := selectorLowProductCount choices
    let r := selectorLowPrivateBuffers arena (arena+2*capacity)
    let w := selectorLowPrivateBuffers (arena+capacity) (arena+3*capacity)
    (∀ i ≤ dim, (r i).1+count i ≤ lim.space ∧ (w i).1+count i ≤ lim.space) ∧
    (∀ i ≤ dim, Apart (r i).1 (count i) (w i).1 (count i)) ∧
    (∀ i < dim, ∀ j < count i,
      (Outside (r i).2 (count (i+1)) ((r i).1+j) ∧
        Outside (w i).2 (count (i+1)) ((r i).1+j)) ∧
      (Outside (r i).2 (count (i+1)) ((w i).1+j) ∧
        Outside (w i).2 (count (i+1)) ((w i).1+j))) ∧
    (∀ i < dim, ∀ z, keep z →
      Outside (r i).2 (count (i+1)) z ∧ Outside (w i).2 (count (i+1)) z) := by
  intro count r w
  have hFit (i : ℕ) (hi : i ≤ dim) : count i ≤ capacity :=
    (selectorLowProductCount_monoOn choices hPositive hi le_rfl).trans hCapacity
  have hR (i : ℕ) : r i = (arena,arena+2*capacity) ∨ r i = (arena+2*capacity,arena) :=
    selectorLowPrivateBuffers_cases _ _ i
  have hW (i : ℕ) : w i = (arena+capacity,arena+3*capacity) ∨
      w i = (arena+3*capacity,arena+capacity) := selectorLowPrivateBuffers_cases _ _ i
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi
    have hSize := hFit i hi
    rcases hR i with hr | hr <;> rcases hW i with hw | hw <;> rw [hr,hw] <;> omega
  · intro i hi
    have hSize := hFit i hi
    rcases hR i with hr | hr <;> rcases hW i with hw | hw <;>
      rw [hr,hw] <;> unfold Apart <;> omega
  · intro i hi j hj
    have hSize := hFit i hi.le
    have hNext := hFit (i+1) hi
    rcases hR i with hr | hr <;> rcases hW i with hw | hw <;>
      rw [hr,hw] <;> unfold Outside <;> omega
  · intro i hi z hz
    have hNext := hFit (i+1) hi
    have hOutside := hProtected z hz
    rcases hR i with hr | hr <;> rcases hW i with hw | hw <;>
      rw [hr,hw] <;> unfold Outside at hOutside ⊢ <;> omega

/-- The canonical compact schedule supplies every nonzero window term. -/
theorem selectorLowCanonicalSparseWindowGather_meets {lim : Limits} {P : Program}
    {d entry pSchedule pGather rankA weightA rankB weightB descriptors
      base stride scheduleTime : ℕ} {μ : ℕ → ℤ}
    (keep : ℕ → Prop)
    {M k : ℕ} (right : Bool) (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside]
    (cap degree : ℕ) (group : LowWindowMixedGroup inside)
    (slot : LowWindowCoordinate {i // inside i} cap)
    (order : Fin (k+k) ≃ Fin k ⊕ Fin k)
    (channel : Finset (LowRunSite M)) (raw : AlignedRawHalf M k → ℤ)
    (he : P[entry]? = some (selectorLowSparseGatherBody pSchedule pGather))
    (hGather : P[pGather]? = some selectorLowWeightedGatherBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hBase : base+(4^k*3^k)*(2^M*stride) ≤ lim.space) (hDegree : degree < stride) :
    let dim := k+k
    let words := selectorLowOuterScheduleWords order inside cap group slot
    let choices := fun i => selectorLowLocalSupportCount (fun j => (words i)[j]?.getD 0) (words i).length
    let terms := selectorLowProductCount choices dim
    let job := selectorLowOuterScheduleJob order inside cap group slot
    let rare := fun i : Fin M => decide ((if right then Sum.inr i else Sum.inl i) ∈ channel)
    let factor := (2 : ℤ)^((Finset.univ : Finset (Fin M)).filter
      (fun i => (if right then Sum.inl i else Sum.inr i) ∉ channel)).card
    let offset := fun outer => selectorLowRootWindowOffset stride (selectorLowOuterWordRank outer).val rare degree
    let rank := fun j => if h : j < terms then offset ((lowWindowSplit inside).symm (job ⟨j,h⟩)) else 0
    let weight := fun j => if h : j < terms then
      selectorLowRootWindowWeight inside cap group slot (job ⟨j,h⟩)*factor else 0
    ((selectorLowPrivateBuffers rankA rankB dim).1+terms ≤ lim.space) →
    ((selectorLowPrivateBuffers weightA weightB dim).1+terms ≤ lim.space) →
    (∀ outer, (lowRunChannelRoot right raw channel outer).coeff degree = factor * μ (base+offset outer)) →
    (∀ j < terms, keep (base+rank j)) →
    (∀ j < terms, |weight j| ≤ lim.word ∧ |μ (base+rank j)| ≤ lim.word) →
    ((∑ j ∈ Finset.range terms, |weight j*μ (base+rank j)|) ≤ lim.word) →
    (Meets lim P pSchedule (d+1) [rankA,weightA,rankB,weightB,dim,descriptors,1]
      μ scheduleTime (fun ret out => ret = ((selectorLowPrivateBuffers rankA rankB dim).1 : ℤ) ∧
        (∀ j < terms, out ((selectorLowPrivateBuffers rankA rankB dim).1+j) = (rank j : ℤ) ∧
          out ((selectorLowPrivateBuffers weightA weightB dim).1+j) = weight j) ∧
        ∀ z, keep z → out z = μ z)) →
    Meets lim P entry d [rankA,weightA,rankB,weightB,dim,descriptors,1,terms,
      (selectorLowPrivateBuffers weightA weightB dim).1,base] μ
      (scheduleTime+selectorLowWeightedGatherTime terms+35)
      (fun ret out => ret = (lowWindowStoredVector cap group.1
        (lowWindowForward (fun i => lowWindowMixedBasis i.val)
          (lowWindowRestrictedRaw inside
            (fun i => lowWindowMixedWeight (lowWindowMixedGroupAnchor inside group) i.val)
            (lowRunChannelRoot right raw channel))) slot).coeff degree ∧
        ∀ z, keep z → out z = μ z) := by
  intro dim words choices terms job rare factor offset rank weight hRank hWeight
    hPacked hKeep hWord hSum hSchedule
  refine selectorLowPackedSparseWindowGather_meets weight keep right inside cap degree group slot job
    channel raw selectorLowOuterWordRank he hGather hDepth hSpace hRank hWeight hBase hDegree
    hPacked ?_ ?_ hKeep hWord hSum hSchedule
  · intro j
    exact dif_pos j.isLt
  · exact selectorLowOuterScheduleJob_omit order inside cap group slot

/-- The canonical compact schedule supplies every nonzero window term. -/
theorem selectorLowCanonicalRecordsGather_meets {lim : Limits} {P : Program}
    {d entry pSchedule pGather rankA weightA rankB weightB descriptors
      base stride pLayer pExtend : ℕ} {μ : ℕ → ℤ}
    (keep : ℕ → Prop)
    {M k : ℕ} (right : Bool) (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside]
    (cap degree : ℕ) (group : LowWindowMixedGroup inside)
    (slot : LowWindowCoordinate {i // inside i} cap)
    (order : Fin (k+k) ≃ Fin k ⊕ Fin k)
    (channel : Finset (LowRunSite M)) (raw : AlignedRawHalf M k → ℤ)
    (deltaPtr factorPtr : ℕ → ℕ)
    (he : P[entry]? = some (selectorLowSparseGatherBody pSchedule pGather))
    (hGather : P[pGather]? = some selectorLowWeightedGatherBody)
    (hSchedule : P[pSchedule]? = some (selectorLowSparseScheduleBody pLayer))
    (hLayer : P[pLayer]? = some (selectorLowSparseLayerBody pExtend))
    (hExtend : P[pExtend]? = some selectorLowSparseExtendBody)
    (hDepth : d+2 < lim.depth) (hSmall : (3 : ℤ) ≤ lim.word)
    (hDim : ((k+k : ℕ) : ℤ) ≤ lim.word) (hDescriptors : descriptors+3*(k+k) ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hBase : base+(4^k*3^k)*(2^M*stride) ≤ lim.space) (hDegree : degree < stride) :
    let dim := k+k
    let words := selectorLowOuterScheduleWords order inside cap group slot
    let rare := fun i : Fin M => decide ((if right then Sum.inr i else Sum.inl i) ∈ channel)
    let factor := (2 : ℤ)^((Finset.univ : Finset (Fin M)).filter
      (fun i => (if right then Sum.inl i else Sum.inr i) ∉ channel)).card
    let w := fun i j => (words i)[j]?.getD 0
    let choices := fun i => selectorLowLocalSupportCount (w i) (words i).length
    let count := selectorLowProductCount choices
    let digit := fun i q => if h : q < choices i then
      ((selectorLowLocalSupportEquiv (w i) (words i).length).symm ⟨q,h⟩).val.val else 0
    let place := fun i => if hi : i < dim then selectorLowOuterWordPlace (order ⟨i,hi⟩)*(2^M*stride) else 0
    let delta := fun i q => if hi : i < dim then digit i q *
      (selectorLowOuterWordPlace (order ⟨i,hi⟩)*(2^M*stride)) else 0
    let localFactor := fun i q => w i (digit i q)
    let seed := (selectorLowPrivateChannelRank rare).val*stride+degree
    let scale := (∏ i ∈ slot.val, if group.1 i then -1 else 1)*factor
    let indices := selectorLowProductIndices choices delta seed
    let weights := selectorLowProductWeights choices localFactor scale
    let terms := selectorLowProductCount choices dim
    let job := selectorLowOuterScheduleJob order inside cap group slot
    let offset := fun outer => selectorLowRootWindowOffset stride (selectorLowOuterWordRank outer).val rare degree
    let rank := fun j => if h : j < terms then offset ((lowWindowSplit inside).symm (job ⟨j,h⟩)) else 0
    let weight := fun j => if h : j < terms then
      selectorLowRootWindowWeight inside cap group slot (job ⟨j,h⟩)*factor else 0
    ((selectorLowPrivateBuffers rankA rankB dim).1+terms ≤ lim.space) →
    ((selectorLowPrivateBuffers weightA weightB dim).1+terms ≤ lim.space) →
    (∀ outer, (lowRunChannelRoot right raw channel outer).coeff degree = factor * μ (base+offset outer)) →
    (∀ j < terms, keep (base+rank j)) →
    (∀ j < terms, |weight j| ≤ lim.word ∧ |μ (base+rank j)| ≤ lim.word) →
    ((∑ j ∈ Finset.range terms, |weight j*μ (base+rank j)|) ≤ lim.word) →
    (∀ i ≤ dim, (count i : ℤ) ≤ lim.word) →
    (∀ i < dim, (choices i : ℤ) ≤ lim.word) →
    (∀ i : Fin dim, let r := selectorLowOuterRow inside cap group slot (order i)
      selectorLowSupportRecordLoaded r.1 r.2.1 r.2.2 (place i.val)
        (deltaPtr i.val) (factorPtr i.val) (descriptors+3*i.val) μ) →
    (∀ i < dim, ∀ j < 3, keep (descriptors+3*i+j)) →
    μ rankA = (seed : ℤ) → μ weightA = scale →
    (∀ i ≤ dim,
      (selectorLowPrivateBuffers rankA rankB i).1+count i ≤ lim.space ∧
      (selectorLowPrivateBuffers weightA weightB i).1+count i ≤ lim.space) →
    (∀ i ≤ dim, Apart (selectorLowPrivateBuffers rankA rankB i).1 (count i)
        (selectorLowPrivateBuffers weightA weightB i).1 (count i)) →
    (∀ i < dim, ∀ j < count i,
      let r := selectorLowPrivateBuffers rankA rankB i
      let w := selectorLowPrivateBuffers weightA weightB i
      (Outside r.2 (count (i+1)) (r.1+j) ∧ Outside w.2 (count (i+1)) (r.1+j)) ∧
      (Outside r.2 (count (i+1)) (w.1+j) ∧ Outside w.2 (count (i+1)) (w.1+j))) →
    (∀ i < dim, ∀ z, keep z →
      Outside (selectorLowPrivateBuffers rankA rankB i).2 (count (i+1)) z ∧
        Outside (selectorLowPrivateBuffers weightA weightB i).2 (count (i+1)) z) →
    (∀ i < dim, deltaPtr i+choices i ≤ lim.space ∧ factorPtr i+choices i ≤ lim.space) →
    (∀ i < dim, ∀ a < choices i, keep (deltaPtr i+a) ∧ keep (factorPtr i+a)) →
    (∀ i < dim, ∀ a < choices i, ∀ j < count i,
      (indices i j : ℤ)+delta i a ≤ lim.word ∧ |weights i j*localFactor i a| ≤ lim.word) →
    let scheduleTime := (∑ i ∈ Finset.range dim, (choices i*(80*count i+75)+110))+10
    Meets lim P entry d [rankA,weightA,rankB,weightB,dim,descriptors,1,terms,
      (selectorLowPrivateBuffers weightA weightB dim).1,base] μ
      (scheduleTime+selectorLowWeightedGatherTime terms+35)
      (fun ret out => ret = (lowWindowStoredVector cap group.1
        (lowWindowForward (fun i => lowWindowMixedBasis i.val)
          (lowWindowRestrictedRaw inside
            (fun i => lowWindowMixedWeight (lowWindowMixedGroupAnchor inside group) i.val)
            (lowRunChannelRoot right raw channel))) slot).coeff degree ∧
        ∀ z, keep z → out z = μ z) := by
  intro dim words rare factor w choices count digit place delta localFactor seed scale indices weights
    terms job offset rank weight hRank hWeight hPacked hKeep hWord hSum hCount hChoices hRecords
    hDescKeep hSeed hScale hBuffers hSep hInputSep hKeepSep hLocal hLocalKeep hValues scheduleTime
  have hRun := selectorLowSparseOuterSchedule_meets (d := d+1) (stride := stride)
    (degree := degree) (μ := μ) rare factor order inside cap group slot deltaPtr factorPtr keep
    hSchedule hLayer hExtend (by omega) hSpace hSmall hDim hDescriptors hCount hChoices
    hRecords hDescKeep hSeed hScale hBuffers hSep hInputSep hKeepSep hLocal hLocalKeep hValues
  exact selectorLowCanonicalSparseWindowGather_meets keep right inside cap degree group slot order
    channel raw he hGather (by omega) hSpace hBase hDegree hRank hWeight hPacked hKeep hWord hSum hRun

/-- Start the rank and weight product schedule with one empty word. -/
def selectorLowScheduleSeedBody : Stmt :=
  .store (v 0) (v 2) ;;
  .store (v 1) (v 3) ;;
  .set 0 (k 1)

theorem selectorLowScheduleSeed_meets {lim : Limits} {P : Program}
    {d entry rank weight seed : ℕ} {scale : ℤ} {μ : ℕ → ℤ}
    (he : P[entry]? = some selectorLowScheduleSeedBody)
    (hRank : rank < lim.space) (hWeight : weight < lim.space) (hSep : rank ≠ weight)
    (hWord : (seed : ℤ) ≤ lim.word) (hScale : |scale| ≤ lim.word) (hOne : (1 : ℤ) ≤ lim.word) :
    Meets lim P entry d [rank,weight,seed,scale] μ 15
      (fun ret out => ret = 1 ∧ out rank = (seed : ℤ) ∧ out weight = scale ∧
        ∀ z, z ≠ rank → z ≠ weight → out z = μ z) := by
  apply Meets.of_body he
  unfold selectorLowScheduleSeedBody
  light_store rank (seed : ℤ) using hRank,hWord
  light_store weight scale using hWeight,hScale
  refine Ends.setTo 1 ?_ (by light_side) (by light_time)
  refine ⟨rfl,by simp [hSep],by simp,?_⟩
  intro z hzRank hzWeight
  simp [hzRank,hzWeight]

/-- Build compact support records before evaluating a sparse window.
The record builder and the gather share the descriptor array. -/
def selectorLowSupportGatherBody (pRecords pSeed pGather : ℕ) : Stmt :=
  .call pRecords [v 0,v 1,v 2,v 3,v 4,v 5] 15 ;;
  .call pSeed [v 6,v 7,v 10,v 14] 15 ;;
  .call pGather [v 6,v 7,v 8,v 9,v 0,v 5,v 15,v 11,v 12,v 13] 0

theorem selectorLowSupportGather_meets
    {lim : Limits} {P : Program}
    {d entry pRecords pSeed pGather dim input scratch ranks weights descriptors
      rankA weightA rankB weightB seed terms liveWeight base recordTime gatherTime : ℕ}
    {μ : ℕ → ℤ} {scale : ℤ} (kind : ℕ → SelectorLowLocalRow) (a b : ℕ → Bool) (stride : ℕ → ℕ)
    (keep : ℕ → Prop) (value : ℤ)
    (he : P[entry]? = some (selectorLowSupportGatherBody pRecords pSeed pGather))
    (hSeed : P[pSeed]? = some selectorLowScheduleSeedBody)
    (hDepth : d < lim.depth) (hSeedRank : rankA < lim.space) (hSeedWeight : weightA < lim.space)
    (hSeedSep : rankA ≠ weightA) (hSeedWord : (seed : ℤ) ≤ lim.word)
    (hScale : |scale| ≤ lim.word) (hOne : (1 : ℤ) ≤ lim.word)
    (hSeedKeep : ∀ z, keep z → z ≠ rankA ∧ z ≠ weightA)
    (hRecords : Meets lim P pRecords (d+1) [dim,input,scratch,ranks,weights,descriptors]
      μ recordTime (fun _ mid =>
        (∀ i < dim, selectorLowSupportRecordLoaded (kind i) (a i) (b i)
          (stride i) (ranks+4*i) (weights+4*i) (descriptors+3*i) mid) ∧
        ∀ z, keep z → mid z = μ z))
    (hGather : ∀ mid seeded,
      (∀ i < dim, selectorLowSupportRecordLoaded (kind i) (a i) (b i)
        (stride i) (ranks+4*i) (weights+4*i) (descriptors+3*i) mid) →
      (∀ z, keep z → mid z = μ z) →
      seeded rankA = (seed : ℤ) → seeded weightA = scale →
      (∀ z, z ≠ rankA → z ≠ weightA → seeded z = mid z) →
      Meets lim P pGather (d+1)
        [rankA,weightA,rankB,weightB,dim,descriptors,1,terms,liveWeight,base]
        seeded gatherTime (fun ret out => ret = value ∧ ∀ z, keep z → out z = seeded z)) :
    Meets lim P entry d
      [dim,input,scratch,ranks,weights,descriptors,rankA,weightA,rankB,weightB,
        seed,terms,liveWeight,base,scale]
      μ (recordTime+gatherTime+75) (fun ret out => ret = value ∧ ∀ z, keep z → out z = μ z) := by
  apply Meets.of_body he
  unfold selectorLowSupportGatherBody
  refine Ends.callToThen hRecords ?_ (by light_side) hDepth (by light_time)
  intro ret mid ⟨hLoaded,hKeep⟩
  have hInit := selectorLowScheduleSeed_meets (d := d+1) (μ := mid)
    hSeed hSeedRank hSeedWeight hSeedSep hSeedWord hScale hOne
  refine Ends.callToThen hInit ?_ (by light_side) hDepth (by light_time)
  rintro _ seeded ⟨rfl,hRank,hWeight,hSeedFrame⟩
  refine Ends.callTo (hGather mid seeded hLoaded hKeep hRank hWeight hSeedFrame) ?_ (by light_side) hDepth (by light_time)
  intro result out ⟨hValue,hFrame⟩
  exact ⟨hValue,fun z hz => (hFrame z hz).trans ((hSeedFrame z (hSeedKeep z hz).1 (hSeedKeep z hz).2).trans (hKeep z hz))⟩

/-- Turn input flag rows into support fields, then build and gather the
sparse window using the total coordinate count computed from both axes. -/
def selectorLowCoordinateGatherBody (pFields pSupportGather : ℕ) : Stmt :=
  .call pFields [v 0,v 1,v 2,v 3,v 16] 18 ;;
  .call pSupportGather [v 2 +' v 3,v 1,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,
    v 12,v 13,v 14,v 15,v 17] 0

theorem selectorLowCoordinateGather_meets
    {lim : Limits} {P : Program}
    {d entry pFields pSupportGather pOpposite pNormal pRow input fields normal opposite
      scratch ranks weights descriptors rankA weightA rankB weightB seed terms
      liveWeight base scale gatherTime : ℕ} {μ : ℕ → ℤ} {weightScale : ℤ}
    (inside rare a b : ℕ → Bool) (keep : ℕ → Prop) (value : ℤ)
    (he : P[entry]? = some (selectorLowCoordinateGatherBody pFields pSupportGather))
    (hFields : P[pFields]? = some (selectorLowCoordinateScaledScheduleBody pOpposite pNormal))
    (hOpposite : P[pOpposite]? = some (selectorLowCoordinateAxisBody pRow true))
    (hNormal : P[pNormal]? = some (selectorLowCoordinateAxisBody pRow false))
    (hRow : P[pRow]? = some selectorLowCoordinateFieldsBody)
    (hDepth : d+2 < lim.depth)
    (hInput : input+4*(normal+opposite) ≤ lim.space)
    (hDst : fields+5*(normal+opposite) ≤ lim.space)
    (hSep : Apart input (4*(normal+opposite)) fields (5*(normal+opposite)))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (5 : ℤ) ≤ lim.word)
    (hBound : ((4^normal*3^opposite*scale : ℕ) : ℤ) ≤ lim.word)
    (hFlags : ∀ i < normal+opposite,
      Seg μ (input+4*i) [selectorLowCoordinateBit (inside i),selectorLowCoordinateBit (rare i),
        selectorLowCoordinateBit (a i),selectorLowCoordinateBit (b i)])
    (hKeep : ∀ z, keep z → Outside fields (5*(normal+opposite)) z)
    (hGather : ∀ mid, (∀ i < normal+opposite, ∀ j < 5,
      let isOpposite := decide (normal ≤ i)
      mid (fields+5*i+j) = selectorLowSupportRowField (selectorLowCoordinateKind isOpposite (inside i))
        (selectorLowCoordinateFlagA (inside i) (rare i) (a i))
        (selectorLowCoordinateFlagB isOpposite (inside i) (a i) (b i))
        (selectorLowCoordinateScheduleStride normal opposite i*scale) j) →
      (∀ z, keep z → mid z = μ z) →
      Meets lim P pSupportGather (d+1)
        [((normal+opposite : ℕ) : ℤ),fields,scratch,ranks,weights,descriptors,
          rankA,weightA,rankB,weightB,seed,terms,liveWeight,base,weightScale]
        mid gatherTime (fun ret out => ret = value ∧ ∀ z, keep z → out z = mid z)) :
    Meets lim P entry d
      [input,fields,normal,opposite,scratch,ranks,weights,descriptors,
        rankA,weightA,rankB,weightB,seed,terms,liveWeight,base,scale,weightScale]
      μ (selectorLowCoordinateScheduleTime normal opposite+gatherTime+45)
      (fun ret out => ret = value ∧ ∀ z, keep z → out z = μ z) := by
  have hRun := selectorLowCoordinateScaledSchedule_meets (d := d+1) (dst := fields)
    inside rare a b hFields hOpposite hNormal hRow hDepth hInput hDst hSep hSpace hSmall hBound hFlags
  have hDim : (((normal+opposite : ℕ) : ℤ)) ≤ lim.word := by
    have hn : normal+opposite ≤ lim.space := by omega
    exact (Int.ofNat_le.mpr hn).trans hSpace
  apply Meets.of_body he
  unfold selectorLowCoordinateGatherBody
  refine Ends.callToThen hRun ?_ (by light_side) (by omega) (by light_time)
  intro ret mid ⟨hData,hOutside⟩
  have hSaved : ∀ z, keep z → mid z = μ z := fun z hz => hOutside z (hKeep z hz)
  refine Ends.callTo (hGather mid hData hSaved) ?_ (by light_side [Nat.cast_add,hDim])
    (by omega) (by light_time)
  intro result out ⟨hValue,hFrame⟩
  exact ⟨hValue,fun z hz => (hFrame z hz).trans (hSaved z hz)⟩

end APSPResearch

end

/-! ### merged from `SelectorLowCanonicalGatherPipeline` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Polynomial

/-- Seed writes cannot invalidate a compact support record whose
descriptor and compact columns are outside both seed cells. -/
theorem SelectorLowSupportRecordLoaded.preserve_seed
    {kind : SelectorLowLocalRow} {a b : Bool} {stride rankPtr weightPtr descriptor rankA weightA : ℕ}
    {mid seeded : ℕ → ℤ}
    (h : selectorLowSupportRecordLoaded kind a b stride rankPtr weightPtr descriptor mid)
    (hFrame : ∀ z, z ≠ rankA → z ≠ weightA → seeded z = mid z)
    (hDesc : ∀ j < 3, descriptor+j ≠ rankA ∧ descriptor+j ≠ weightA)
    (hRank : ∀ j < 4, rankPtr+j ≠ rankA ∧ rankPtr+j ≠ weightA)
    (hWeight : ∀ j < 4, weightPtr+j ≠ rankA ∧ weightPtr+j ≠ weightA) :
    selectorLowSupportRecordLoaded kind a b stride rankPtr weightPtr descriptor seeded := by
  refine ⟨?_,?_⟩
  · intro j hj
    have hp := hDesc j (show j < 3 from hj)
    exact (hFrame _ hp.1 hp.2).trans (h.1 j hj)
  · intro j hj hj'
    let words := selectorLowLocalRowWords kind a b
    let w := fun (j : ℕ) => words[j]?.getD 0
    have hPos : selectorLowLocalSupportCount w j < 4 :=
      (selectorLowLocalSupportCount_le w j).trans_lt
        (hj.trans_le (selectorLowLocalRowWords_length_le kind a b))
    have hr := hRank _ hPos
    have hw := hWeight _ hPos
    exact ⟨(hFrame _ hr.1 hr.2).trans (h.2 j hj hj').1,
      (hFrame _ hw.1 hw.2).trans (h.2 j hj hj').2⟩

/-- Execute the concrete support-record producer, initialize the empty
word seeds, and evaluate the canonical sparse gather. -/
theorem selectorLowCanonicalSupportGather_meets {lim : Limits} {P : Program}
    {d entry pSchedule pGather rankA weightA rankB weightB descriptors
      base stride pLayer pExtend pMain pRecords pSeed pDispatch pIN pIO pON pOO pCompact
      input scratch ranks localWeights : ℕ} {μ : ℕ → ℤ}
    (keep : ℕ → Prop)
    {M k : ℕ} (right : Bool) (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside]
    (cap degree : ℕ) (group : LowWindowMixedGroup inside)
    (slot : LowWindowCoordinate {i // inside i} cap)
    (order : Fin (k+k) ≃ Fin k ⊕ Fin k)
    (channel : Finset (LowRunSite M)) (raw : AlignedRawHalf M k → ℤ)
    (pBuild pRow : SelectorLowLocalRow → ℕ)
    (hMain : P[pMain]? = some (selectorLowSupportGatherBody pRecords pSeed entry))
    (hSeedBody : P[pSeed]? = some selectorLowScheduleSeedBody)
    (hRecordsBody : P[pRecords]? = some (selectorLowSupportWindowBody pDispatch))
    (hDispatch : P[pDispatch]? = some (selectorLowSupportDispatchBody pIN pIO pON pOO))
    (hRecord : ∀ t, P[(match t with
      | .insideNormal => pIN | .insideOpposite => pIO
      | .outsideNormal => pON | .outsideOpposite => pOO)]? =
        some (selectorLowLocalSupportRecordBody (pBuild t)))
    (hBuild : ∀ t, P[pBuild t]? = some (selectorLowLocalSupportBuildBody (pRow t) pCompact))
    (hRow : ∀ t, P[pRow t]? = some (selectorLowLocalRowBody t))
    (hCompact : P[pCompact]? = some selectorLowLocalSupportBody)
    (he : P[entry]? = some (selectorLowSparseGatherBody pSchedule pGather))
    (hGather : P[pGather]? = some selectorLowWeightedGatherBody)
    (hSchedule : P[pSchedule]? = some (selectorLowSparseScheduleBody pLayer))
    (hLayer : P[pLayer]? = some (selectorLowSparseLayerBody pExtend))
    (hExtend : P[pExtend]? = some selectorLowSparseExtendBody)
    (hDepth : d+4 < lim.depth) (hSmall : (5 : ℤ) ≤ lim.word)
    (hDim : ((k+k : ℕ) : ℤ) ≤ lim.word) (hDescriptors : descriptors+3*(k+k) ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hBase : base+(4^k*3^k)*(2^M*stride) ≤ lim.space) (hDegree : degree < stride) :
    let dim := k+k
    let row := fun i => if hi : i < dim then selectorLowOuterRow inside cap group slot
      (order ⟨i,hi⟩) else (.insideNormal,false,false)
    let kind := fun i => (row i).1
    let a := fun i => (row i).2.1
    let b := fun i => (row i).2.2
    let protect := fun z => keep z ∨ ¬ Outside ranks (4*dim) z ∨
      ¬ Outside localWeights (4*dim) z ∨ ¬ Outside descriptors (3*dim) z
    let deltaPtr := fun i => ranks+4*i
    let factorPtr := fun i => localWeights+4*i
    let words := selectorLowOuterScheduleWords order inside cap group slot
    let rare := fun i : Fin M => decide ((if right then Sum.inr i else Sum.inl i) ∈ channel)
    let factor := (2 : ℤ)^((Finset.univ : Finset (Fin M)).filter
      (fun i => (if right then Sum.inl i else Sum.inr i) ∉ channel)).card
    let w := fun i j => (words i)[j]?.getD 0
    let choices := fun i => selectorLowLocalSupportCount (w i) (words i).length
    let count := selectorLowProductCount choices
    let digit := fun i q => if h : q < choices i then
      ((selectorLowLocalSupportEquiv (w i) (words i).length).symm ⟨q,h⟩).val.val else 0
    let place := fun i => if hi : i < dim then selectorLowOuterWordPlace (order ⟨i,hi⟩)*(2^M*stride) else 0
    let delta := fun i q => if hi : i < dim then digit i q *
      (selectorLowOuterWordPlace (order ⟨i,hi⟩)*(2^M*stride)) else 0
    let localFactor := fun i q => w i (digit i q)
    let seed := (selectorLowPrivateChannelRank rare).val*stride+degree
    let scale := (∏ i ∈ slot.val, if group.1 i then -1 else 1)*factor
    let indices := selectorLowProductIndices choices delta seed
    let weights := selectorLowProductWeights choices localFactor scale
    let terms := selectorLowProductCount choices dim
    let job := selectorLowOuterScheduleJob order inside cap group slot
    let offset := fun outer => selectorLowRootWindowOffset stride (selectorLowOuterWordRank outer).val rare degree
    let rank := fun j => if h : j < terms then offset ((lowWindowSplit inside).symm (job ⟨j,h⟩)) else 0
    let weight := fun j => if h : j < terms then
      selectorLowRootWindowWeight inside cap group slot (job ⟨j,h⟩)*factor else 0
    ((selectorLowPrivateBuffers rankA rankB dim).1+terms ≤ lim.space) →
    ((selectorLowPrivateBuffers weightA weightB dim).1+terms ≤ lim.space) →
    (∀ outer, (lowRunChannelRoot right raw channel outer).coeff degree = factor * μ (base+offset outer)) →
    (∀ outer, keep (base+offset outer)) →
    (∀ j < terms, |weight j| ≤ lim.word ∧ |μ (base+rank j)| ≤ lim.word) →
    ((∑ j ∈ Finset.range terms, |weight j*μ (base+rank j)|) ≤ lim.word) →
    (∀ i ≤ dim, (count i : ℤ) ≤ lim.word) →
    (∀ i < dim, (choices i : ℤ) ≤ lim.word) →
    input+5*dim ≤ lim.space → scratch+4 ≤ lim.space →
    ranks+4*dim ≤ lim.space → localWeights+4*dim ≤ lim.space →
    Apart ranks (4*dim) localWeights (4*dim) →
    Apart scratch 4 ranks (4*dim) → Apart scratch 4 localWeights (4*dim) →
    Apart scratch 4 descriptors (3*dim) →
    Apart descriptors (3*dim) ranks (4*dim) →
    Apart descriptors (3*dim) localWeights (4*dim) →
    (∀ i < dim, ∀ j < 5, μ (input+5*i+j) =
      selectorLowSupportRowField (kind i) (a i) (b i) (place i) j) →
    (∀ i < dim, ∀ j < 5, keep (input+5*i+j)) →
    (∀ z, keep z → Outside ranks (4*dim) z ∧ Outside localWeights (4*dim) z ∧
      Outside descriptors (3*dim) z) →
    (∀ z, keep z → Outside scratch 4 z) →
    (∀ i < dim, (((selectorLowLocalRowWords (kind i) (a i) (b i)).length*place i : ℕ) : ℤ)
      ≤ lim.word) →
    rankA < lim.space → weightA < lim.space → rankA ≠ weightA →
    (seed : ℤ) ≤ lim.word → |scale| ≤ lim.word →
    (∀ z, protect z → z ≠ rankA ∧ z ≠ weightA) →
    (∀ i ≤ dim,
      (selectorLowPrivateBuffers rankA rankB i).1+count i ≤ lim.space ∧
      (selectorLowPrivateBuffers weightA weightB i).1+count i ≤ lim.space) →
    (∀ i ≤ dim, Apart (selectorLowPrivateBuffers rankA rankB i).1 (count i)
        (selectorLowPrivateBuffers weightA weightB i).1 (count i)) →
    (∀ i < dim, ∀ j < count i,
      let r := selectorLowPrivateBuffers rankA rankB i
      let w := selectorLowPrivateBuffers weightA weightB i
      (Outside r.2 (count (i+1)) (r.1+j) ∧ Outside w.2 (count (i+1)) (r.1+j)) ∧
      (Outside r.2 (count (i+1)) (w.1+j) ∧ Outside w.2 (count (i+1)) (w.1+j))) →
    (∀ i < dim, ∀ z, protect z →
      Outside (selectorLowPrivateBuffers rankA rankB i).2 (count (i+1)) z ∧
        Outside (selectorLowPrivateBuffers weightA weightB i).2 (count (i+1)) z) →
    (∀ i < dim, deltaPtr i+choices i ≤ lim.space ∧ factorPtr i+choices i ≤ lim.space) →
    (∀ i < dim, ∀ a < choices i, ∀ j < count i,
      (indices i j : ℤ)+delta i a ≤ lim.word ∧ |weights i j*localFactor i a| ≤ lim.word) →
    let scheduleTime := (∑ i ∈ Finset.range dim, (choices i*(80*count i+75)+110))+10
    Meets lim P pMain d [dim,input,scratch,ranks,localWeights,descriptors,rankA,weightA,
      rankB,weightB,seed,terms,(selectorLowPrivateBuffers weightA weightB dim).1,base,scale] μ
      ((640*dim+20)+(scheduleTime+selectorLowWeightedGatherTime terms+35)+75)
      (fun ret out => ret = (lowWindowStoredVector cap group.1
        (lowWindowForward (fun i => lowWindowMixedBasis i.val)
          (lowWindowRestrictedRaw inside
            (fun i => lowWindowMixedWeight (lowWindowMixedGroupAnchor inside group) i.val)
            (lowRunChannelRoot right raw channel))) slot).coeff degree ∧
        ∀ z, keep z → out z = μ z) := by
  intro dim row kind a b protect deltaPtr factorPtr words rare factor w choices count digit place delta
    localFactor seed scale indices weights terms job offset rank weight
    hRank hWeight hPacked hRootKeep hWord hSum hCount hChoices
    hInput hScratch hR hW hSep hSR hSW hSD hDR hDW
    hFields hFieldKeep hProtected hKeepScratch hStride
    hSeedRank hSeedWeight hSeedSep hSeedWord hScale hSeedProtect
    hBuffers hOutSep hInSep hKeepSep hLocal hValues scheduleTime
  have hRecordRun := selectorLowSupportWindowRecords_meets
    (d := d+1) (μ := μ) kind a b place pBuild pRow keep
    hRecordsBody hDispatch hRecord hBuild hRow hCompact (by omega) hSpace hSmall hInput
    hScratch hR hW hDescriptors hSep hSR hSW hSD hDR hDW hFields hFieldKeep
    hProtected hKeepScratch hStride
  refine selectorLowSupportGather_meets kind a b place keep _ hMain hSeedBody (by omega)
    hSeedRank hSeedWeight hSeedSep hSeedWord hScale (by omega)
    (fun z hz => hSeedProtect z (Or.inl hz)) hRecordRun ?_
  intro mid seeded hRows hKeep hRankSeed hWeightSeed hSeedFrame
  have hExt (z : ℕ) (hz : keep z) : seeded z = μ z :=
    let h := hSeedProtect z (Or.inl hz)
    (hSeedFrame z h.1 h.2).trans (hKeep z hz)
  have hLive : ∀ j < terms, keep (base+rank j) := by
    intro j hj
    simpa only [rank,dif_pos hj] using
      hRootKeep ((lowWindowSplit inside).symm (job ⟨j,hj⟩))
  have hRows' (i : Fin dim) :
      let r := selectorLowOuterRow inside cap group slot (order i)
      selectorLowSupportRecordLoaded r.1 r.2.1 r.2.2 (place i.val)
        (deltaPtr i.val) (factorPtr i.val) (descriptors+3*i.val) seeded := by
    have hi := i.isLt
    have hLoaded := hRows i.val hi
    have h := SelectorLowSupportRecordLoaded.preserve_seed hLoaded hSeedFrame
      (fun j hj => hSeedProtect _ (Or.inr (Or.inr (Or.inr (by unfold Outside; omega)))))
      (fun j hj => hSeedProtect _ (Or.inr (Or.inl (by unfold Outside; omega))))
      (fun j hj => hSeedProtect _ (Or.inr (Or.inr (Or.inl (by unfold Outside; omega)))))
    simpa only [kind,a,b,row,dif_pos hi,deltaPtr,factorPtr] using h
  have hChoiceSmall (i : ℕ) (hi : i < dim) : choices i ≤ 4 := by
    have hi' : i < k+k := hi
    exact (selectorLowLocalSupportCount_le (w i) (words i).length).trans (by
      simpa only [words,selectorLowOuterScheduleWords,dif_pos hi'] using
        selectorLowLocalRowWords_length_le
          (selectorLowOuterRow inside cap group slot (order ⟨i,hi⟩)).1
          (selectorLowOuterRow inside cap group slot (order ⟨i,hi⟩)).2.1
          (selectorLowOuterRow inside cap group slot (order ⟨i,hi⟩)).2.2)
  have hD (i : ℕ) (hi : i < dim) (j : ℕ) (hj : j < 3) :
      protect (descriptors+3*i+j) := Or.inr (Or.inr (Or.inr (by unfold Outside; omega)))
  have hL (i : ℕ) (hi : i < dim) (j : ℕ) (hj : j < choices i) :
      protect (deltaPtr i+j) ∧ protect (factorPtr i+j) := by
    have hSmall := hChoiceSmall i hi
    exact ⟨Or.inr (Or.inl (by unfold Outside; dsimp [deltaPtr]; omega)),
      Or.inr (Or.inr (Or.inl (by unfold Outside; dsimp [factorPtr]; omega)))⟩
  have hPacked' (outer : LowRunOuterLetters k) :
      (lowRunChannelRoot right raw channel outer).coeff degree =
        factor * seeded (base+offset outer) := by rw [hExt _ (hRootKeep outer)]; exact hPacked outer
  have hWord' (j : ℕ) (hj : j < terms) :
      |weight j| ≤ lim.word ∧ |seeded (base+rank j)| ≤ lim.word := by
    rw [hExt _ (hLive j hj)]
    exact hWord j hj
  have hSum' : (∑ j ∈ Finset.range terms, |weight j*seeded (base+rank j)|) ≤ lim.word := by
    convert hSum using 1
    exact Finset.sum_congr rfl (fun j hj => by rw [hExt _ (hLive j (Finset.mem_range.mp hj))])
  refine (selectorLowCanonicalRecordsGather_meets (d := d+1) (μ := seeded)
    protect right inside cap degree group slot order channel raw deltaPtr factorPtr he hGather
    hSchedule hLayer hExtend (by omega) (by omega) hDim hDescriptors hSpace hBase hDegree
    hRank hWeight hPacked' (fun j hj => Or.inl (hLive j hj)) hWord' hSum'
    hCount hChoices hRows' hD hRankSeed hWeightSeed hBuffers hOutSep hInSep hKeepSep
    hLocal hL hValues).mono le_rfl ?_
  intro ret out h
  exact ⟨h.1,fun z hz => h.2 z (Or.inl hz)⟩

end APSPResearch

end

/-! ### merged from `SelectorLowCoordinateWindow` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

theorem selectorLowCoordinateScheduleStride_eq {k : ℕ} (i : Fin k ⊕ Fin k) :
    selectorLowCoordinateScheduleStride k k (finSumFinEquiv i).val =
      selectorLowOuterWordPlace i := by
  cases i with
  | inl i =>
    simp [finSumFinEquiv_apply_left,selectorLowCoordinateScheduleStride,selectorLowOuterWordPlace,
      i.isLt,show k-(i.val+1)=k-1-i.val by omega]
  | inr i =>
    simp [finSumFinEquiv_apply_right,selectorLowCoordinateScheduleStride,selectorLowOuterWordPlace,
      show k+k-(i.val+k+1)=k-1-i.val by omega]

theorem selectorLowCoordinateScheduleStride_flat_eq {k : ℕ} (i : Fin (k+k)) (scale : ℕ) :
    selectorLowCoordinateScheduleStride k k i.val*scale =
      selectorLowOuterWordPlace (finSumFinEquiv.symm i)*scale := by
  simpa using congrArg (·*scale)
    (selectorLowCoordinateScheduleStride_eq (finSumFinEquiv.symm i))

/-- Canonical Boolean input for a stored-window coordinate. For an inside
coordinate only its selected label bit is relevant. Both supplied label
bits agree so that either radix picks the same label. -/
def selectorLowCoordinateWindowFlags {k : ℕ} (inside : Fin k ⊕ Fin k → Prop)
    [DecidablePred inside] (cap : ℕ) (group : LowWindowMixedGroup inside)
    (slot : LowWindowCoordinate {i // inside i} cap) (i : Fin k ⊕ Fin k) :
    Bool × Bool × Bool × Bool :=
  if h : inside i then
    let label := lowWindowWord group.1 slot.val ⟨i,h⟩
    (true,label.isNone,label.getD false,label.getD false)
  else
    (false,false,lowWindowMixedGroupAnchor inside group i)

theorem selectorLowCoordinateWindowFlags_exact {k : ℕ} (inside : Fin k ⊕ Fin k → Prop)
    [DecidablePred inside] (cap : ℕ) (group : LowWindowMixedGroup inside)
    (slot : LowWindowCoordinate {i // inside i} cap) (i : Fin k ⊕ Fin k) :
    let f := selectorLowCoordinateWindowFlags inside cap group slot i
    let isOpposite := decide (k ≤ (finSumFinEquiv i).val)
    (selectorLowCoordinateKind isOpposite f.1,
      selectorLowCoordinateFlagA f.1 f.2.1 f.2.2.1,
      selectorLowCoordinateFlagB isOpposite f.1 f.2.2.1 f.2.2.2) =
      selectorLowOuterRow inside cap group slot i := by
  have hb (b : Option Bool) : (!b.isNone) = b.isSome := by cases b <;> rfl
  cases i with
  | inl i =>
    by_cases h : inside (.inl i) <;>
      simp [finSumFinEquiv_apply_left,show ¬ k ≤ i.val by omega,h,hb,
        selectorLowCoordinateWindowFlags,selectorLowCoordinateKind,selectorLowCoordinateFlagA,
        selectorLowCoordinateFlagB,selectorLowOuterRow]
  | inr i =>
    by_cases h : inside (.inr i) <;>
      simp [finSumFinEquiv_apply_right,h,hb,
        selectorLowCoordinateWindowFlags,selectorLowCoordinateKind,selectorLowCoordinateFlagA,
        selectorLowCoordinateFlagB,selectorLowOuterRow]

open Light in
theorem selectorLowCoordinateWindow_meets {lim : Limits} {P : Program}
    {d entry pOpposite pNormal pRow input dst k scale : ℕ} {μ : ℕ → ℤ}
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside]
    (cap : ℕ) (group : LowWindowMixedGroup inside)
    (slot : LowWindowCoordinate {i // inside i} cap)
    (he : P[entry]? = some (selectorLowCoordinateScaledScheduleBody pOpposite pNormal))
    (hOpposite : P[pOpposite]? = some (selectorLowCoordinateAxisBody pRow true))
    (hNormal : P[pNormal]? = some (selectorLowCoordinateAxisBody pRow false))
    (hRow : P[pRow]? = some selectorLowCoordinateFieldsBody)
    (hDepth : d+1 < lim.depth)
    (hInput : input+4*(k+k) ≤ lim.space) (hDst : dst+5*(k+k) ≤ lim.space)
    (hSep : Apart input (4*(k+k)) dst (5*(k+k)))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (5 : ℤ) ≤ lim.word)
    (hBound : (((4^k*3^k)*scale : ℕ) : ℤ) ≤ lim.word)
    (hFlags : ∀ i : Fin (k+k),
      let f := selectorLowCoordinateWindowFlags inside cap group slot (finSumFinEquiv.symm i)
      Seg μ (input+4*i.val) [selectorLowCoordinateBit f.1,selectorLowCoordinateBit f.2.1,
        selectorLowCoordinateBit f.2.2.1,selectorLowCoordinateBit f.2.2.2]) :
    Meets lim P entry d [input,dst,k,k,scale] μ (selectorLowCoordinateScheduleTime k k)
      (fun _ out => (∀ i : Fin (k+k), ∀ j < 5,
        let coord := (finSumFinEquiv.symm i : Fin k ⊕ Fin k)
        let row := selectorLowOuterRow inside cap group slot coord
        out (dst+5*i.val+j) = selectorLowSupportRowField row.1 row.2.1 row.2.2
          (selectorLowOuterWordPlace coord*scale) j) ∧ SameOutside μ out dst (5*(k+k))) := by
  let flags (i : ℕ) := if h : i < k+k then
    selectorLowCoordinateWindowFlags inside cap group slot (finSumFinEquiv.symm ⟨i,h⟩)
    else (false,false,false,false)
  have hInputRows (i : ℕ) (hi : i<k+k) :
      Seg μ (input+4*i) [selectorLowCoordinateBit (flags i).1,selectorLowCoordinateBit (flags i).2.1,
        selectorLowCoordinateBit (flags i).2.2.1,selectorLowCoordinateBit (flags i).2.2.2] := by
    simpa [flags,hi] using hFlags ⟨i,hi⟩
  refine (selectorLowCoordinateScaledSchedule_meets (fun i => (flags i).1)
    (fun i => (flags i).2.1) (fun i => (flags i).2.2.1) (fun i => (flags i).2.2.2)
    he hOpposite hNormal hRow hDepth hInput hDst hSep hSpace hSmall hBound hInputRows).mono le_rfl ?_
  intro _ out h
  refine ⟨?_,h.2⟩
  intro i j hj coord row
  have hh := h.1 i.val i.isLt j hj
  dsimp only at hh
  rw [hh,selectorLowCoordinateScheduleStride_flat_eq i scale]
  have heq : (selectorLowCoordinateKind (decide (k ≤ i.val)) (flags i.val).1,
      selectorLowCoordinateFlagA (flags i.val).1 (flags i.val).2.1 (flags i.val).2.2.1,
      selectorLowCoordinateFlagB (decide (k ≤ i.val)) (flags i.val).1
        (flags i.val).2.2.1 (flags i.val).2.2.2) = row := by
    simpa [coord,row,flags,i.isLt] using selectorLowCoordinateWindowFlags_exact inside cap group slot coord
  rw [← heq]

end APSPResearch

end

/-! ### merged from `SelectorLowCoordinateFlagsRAM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Serialize the group anchor and the rare-slot bit in flattened coordinate
order. A slot bit is relevant only within the window. -/
def selectorLowCoordinateWindowSource {k : ℕ} (inside : Fin k ⊕ Fin k → Prop)
    [DecidablePred inside] (cap : ℕ) (group : LowWindowMixedGroup inside)
    (slot : LowWindowCoordinate {i // inside i} cap) (i : Fin k ⊕ Fin k) :
    Bool × Bool × Bool × Bool :=
  (decide (inside i),if h : inside i then decide (⟨i,h⟩ ∈ slot.val) else false,
    lowWindowMixedGroupAnchor inside group i)

def selectorLowCoordinateFlagsFromAnchor (inside rare a b : Bool) : Bool × Bool × Bool × Bool :=
  (inside,inside && rare,
    if inside then !rare && (a || b) else a,
    if inside then !rare && (a || b) else b)

theorem selectorLowCoordinateFlagsFromAnchor_exact {k : ℕ} (inside : Fin k ⊕ Fin k → Prop)
    [DecidablePred inside] (cap : ℕ) (group : LowWindowMixedGroup inside)
    (slot : LowWindowCoordinate {i // inside i} cap) (i : Fin k ⊕ Fin k) :
    let f := selectorLowCoordinateWindowSource inside cap group slot i
    selectorLowCoordinateFlagsFromAnchor f.1 f.2.1 f.2.2.1 f.2.2.2 =
      selectorLowCoordinateWindowFlags inside cap group slot i := by
  by_cases h : inside i
  · by_cases hr : (⟨i,h⟩ : {i // inside i}) ∈ slot.val <;>
      cases i <;> simp [selectorLowCoordinateWindowSource,selectorLowCoordinateFlagsFromAnchor,
        selectorLowCoordinateWindowFlags,lowWindowMixedGroupAnchor,lowWindowSplit,lowWindowWord,h,hr]
  · simp [selectorLowCoordinateWindowSource,selectorLowCoordinateFlagsFromAnchor,
      selectorLowCoordinateWindowFlags,h]

def selectorLowCoordinateFourBits (f : Bool × Bool × Bool × Bool) : List ℤ :=
  [selectorLowCoordinateBit f.1,selectorLowCoordinateBit f.2.1,
   selectorLowCoordinateBit f.2.2.1,selectorLowCoordinateBit f.2.2.2]

private def selectorLowCoordinateFlagsLocalExprs : List Expr :=
  [v 1,v 1 *' v 2,
    v 1 *' (k 1 -' v 2) *' (v 3 +' v 4 -' v 3 *' v 4) +' (k 1 -' v 1) *' v 3,
    v 1 *' (k 1 -' v 2) *' (v 3 +' v 4 -' v 3 *' v 4) +' (k 1 -' v 1) *' v 4]

/-- ABI `[dst,inside,slot,anchorA,anchorB]`. -/
def selectorLowCoordinateFlagsLocalBody : Stmt :=
  selectorArenaEmit (v 0) 0 selectorLowCoordinateFlagsLocalExprs

set_option maxHeartbeats 1400000 in
theorem selectorLowCoordinateFlagsLocal_meets {lim : Limits} {P : Program}
    {d entry dst : ℕ} {μ : ℕ → ℤ}
    (inside rare a b : Bool)
    (he : P[entry]? = some selectorLowCoordinateFlagsLocalBody)
    (hDst : dst+4 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (_hTwo : (2 : ℤ) ≤ lim.word) :
    Meets lim P entry d (dst::selectorLowCoordinateFourBits (inside,rare,a,b)) μ 100
      (fun _ out => Seg out dst (selectorLowCoordinateFourBits
        (selectorLowCoordinateFlagsFromAnchor inside rare a b)) ∧ SameOutside μ out dst 4) := by
  let loc : List ℤ := dst::selectorLowCoordinateFourBits (inside,rare,a,b)
  let words := selectorLowCoordinateFourBits (selectorLowCoordinateFlagsFromAnchor inside rare a b)
  apply Meets.of_body he
  unfold selectorLowCoordinateFlagsLocalBody
  refine (selectorArenaEmit_ends loc (v 0) dst 0 selectorLowCoordinateFlagsLocalExprs words μ
    (by simp [selectorLowCoordinateFlagsLocalExprs,words,selectorLowCoordinateFourBits])
    (by simpa [selectorLowCoordinateFlagsLocalExprs] using hDst) hSpace
    (by intro; light_side [loc]) ?_).mono (by decide) ?_
  · intro i hi mem
    have hi' : i < 4 := by simpa [selectorLowCoordinateFlagsLocalExprs] using hi
    cases inside <;> cases rare <;> cases a <;> cases b <;> interval_cases i
    all_goals norm_num [selectorLowCoordinateFlagsLocalExprs,words,loc,selectorLowCoordinateFourBits,
      selectorLowCoordinateFlagsFromAnchor,selectorLowCoordinateBit,Expr.Gives,abs_le,List.get_eq_getElem]
    all_goals repeat' apply And.intro
    all_goals omega
  · intro out h
    exact h

/-- Read canonical anchor records and emit canonical flags. The two spans
have four words per coordinate and are disjoint. -/
def selectorLowCoordinateFlagsBody (pLocal : ℕ) : Stmt :=
  .for 3 (v 2) (.set 4 (v 0 +' k 4 *' v 3) ;;
    .call pLocal [v 1 +' k 4 *' v 3,M (v 4),M (v 4 +' k 1),M (v 4 +' k 2),M (v 4 +' k 3)] 5) ;;
  .set 0 (k 0)

def selectorLowCoordinateFlagsTime (dim : ℕ) : ℕ := 165*dim+20

theorem selectorLowCoordinateFlags_meets {lim : Limits} {P : Program}
    {d entry pLocal src dst dim : ℕ} {μ : ℕ → ℤ}
    (anchor : ℕ → Bool × Bool × Bool × Bool)
    (he : P[entry]? = some (selectorLowCoordinateFlagsBody pLocal))
    (hLocal : P[pLocal]? = some selectorLowCoordinateFlagsLocalBody)
    (hDepth : d < lim.depth) (hSrc : src+4*dim ≤ lim.space) (hDst : dst+4*dim ≤ lim.space)
    (hSep : Apart src (4*dim) dst (4*dim))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (4 : ℤ) ≤ lim.word)
    (hData : ∀ i < dim, Seg μ (src+4*i) (selectorLowCoordinateFourBits (anchor i))) :
    Meets lim P entry d [src,dst,dim] μ (selectorLowCoordinateFlagsTime dim)
      (fun _ out => (∀ i < dim,
        let f := anchor i
        Seg out (dst+4*i) (selectorLowCoordinateFourBits
          (selectorLowCoordinateFlagsFromAnchor f.1 f.2.1 f.2.2.1 f.2.2.2))) ∧
        SameOutside μ out dst (4*dim)) := by
  let expected (i : ℕ) := let f := anchor i
    selectorLowCoordinateFourBits (selectorLowCoordinateFlagsFromAnchor f.1 f.2.1 f.2.2.1 f.2.2.2)
  let Inv (j : ℕ) (mem : ℕ → ℤ) :=
    (∀ i < j, Seg mem (dst+4*i) (expected i)) ∧ SameOutside μ mem dst (4*dim)
  have hDim : (dim : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorLowCoordinateFlagsBody selectorLowCoordinateFlagsTime
  refine Ends.next (165*dim+10) (Ends.forScratch [4,5] Inv dim 155
    ⟨fun _ h => (Nat.not_lt_zero _ h).elim,SameOutside.refl⟩ ?_ ?_ (by intros; light_side)
    (by simp) (by simp) hDim ?_) ?_
  · intro i loc mem hi hInv
    let f := anchor i
    have hRead (j : ℕ) (hj : j<4) :
        mem (src+4*i+j) = (selectorLowCoordinateFourBits f)[j] := by
      rw [hInv.2 _ (by unfold Outside Apart at *; omega)]
      exact hData i hi j hj
    have hRead0 : mem (src+4*i) = selectorLowCoordinateBit f.1 := by
      simpa [selectorLowCoordinateFourBits] using hRead 0 (by decide)
    have hRead1 : mem (src+4*i+1) = selectorLowCoordinateBit f.2.1 := hRead 1 (by decide)
    have hRead2 : mem (src+4*i+2) = selectorLowCoordinateBit f.2.2.1 := hRead 2 (by decide)
    have hRead3 : mem (src+4*i+3) = selectorLowCoordinateBit f.2.2.2 := hRead 3 (by decide)
    have hAddr (j : ℤ) (hj : 0 ≤ j) : ((src : ℤ)+4*(i : ℤ)+j).toNat = src+4*i+j.toNat := by omega
    have hAddr0 : ((src : ℤ)+4*(i : ℤ)).toNat = src+4*i := by omega
    have hb (b : Bool) : 0 ≤ selectorLowCoordinateBit b ∧ selectorLowCoordinateBit b ≤ 1 := by
      cases b <;> decide
    have h0 := hb f.1
    have h1 := hb f.2.1
    have h2 := hb f.2.2.1
    have h3 := hb f.2.2.2
    have hCall := selectorLowCoordinateFlagsLocal_meets (d := d+1) (μ := mem) f.1 f.2.1 f.2.2.1 f.2.2.2
      hLocal (by omega : dst+4*i+4 ≤ lim.space) hSpace (by omega)
    light_set ((src : ℤ)+4*(i : ℤ))
    light_call hCall using selectorLowCoordinateFourBits,hAddr0,
      hAddr _ (by decide : (0 : ℤ) ≤ 1),hAddr _ (by decide : (0 : ℤ) ≤ 2),
      hAddr _ (by decide : (0 : ℤ) ≤ 3),hRead0,hRead1,hRead2,hRead3,Nat.cast_add,Nat.cast_mul with ret out hOut
    refine ⟨?_,?_⟩
    · intro q hq
      by_cases hqi : q=i
      · subst q
        exact hOut.1
      · intro j hj
        have hj' : j<4 := by simpa [expected,selectorLowCoordinateFourBits] using hj
        dsimp only
        rw [hOut.2 _ (by unfold Outside; omega)]
        exact hInv.1 q (by omega) j hj
    · intro z hz
      exact (hOut.2 z (by unfold Outside at *; omega)).trans (hInv.2 z hz)
  · intro loc mem h
    exact Ends.setTo 0 h (by light_side) (by light_time)
  · simp only [Expr.cost]
    omega
  · light_time

/-- Run directly on serialized group and slot data and expose the precise
canonical flag records needed by the mixed-radix coordinate builder. -/
theorem selectorLowCoordinateWindowFlags_meets {lim : Limits} {P : Program}
    {d entry pLocal src dst k : ℕ} {μ : ℕ → ℤ}
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside]
    (cap : ℕ) (group : LowWindowMixedGroup inside)
    (slot : LowWindowCoordinate {i // inside i} cap)
    (he : P[entry]? = some (selectorLowCoordinateFlagsBody pLocal))
    (hLocal : P[pLocal]? = some selectorLowCoordinateFlagsLocalBody)
    (hDepth : d < lim.depth) (hSrc : src+4*(k+k) ≤ lim.space) (hDst : dst+4*(k+k) ≤ lim.space)
    (hSep : Apart src (4*(k+k)) dst (4*(k+k)))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (4 : ℤ) ≤ lim.word)
    (hData : ∀ i : Fin (k+k), Seg μ (src+4*i.val)
      (selectorLowCoordinateFourBits (selectorLowCoordinateWindowSource inside cap group slot
        (finSumFinEquiv.symm i)))) :
    Meets lim P entry d [src,dst,((k+k : ℕ) : ℤ)] μ (selectorLowCoordinateFlagsTime (k+k))
      (fun _ out => (∀ i : Fin (k+k),
        let f := selectorLowCoordinateWindowFlags inside cap group slot (finSumFinEquiv.symm i)
        Seg out (dst+4*i.val) [selectorLowCoordinateBit f.1,selectorLowCoordinateBit f.2.1,
          selectorLowCoordinateBit f.2.2.1,selectorLowCoordinateBit f.2.2.2]) ∧
        SameOutside μ out dst (4*(k+k))) := by
  let f (i : ℕ) := if h : i<k+k then
    selectorLowCoordinateWindowSource inside cap group slot (finSumFinEquiv.symm ⟨i,h⟩)
    else (false,false,false,false)
  have hRead (i : ℕ) (hi : i<k+k) :
      Seg μ (src+4*i) (selectorLowCoordinateFourBits (f i)) := by
    simpa [f,hi] using hData ⟨i,hi⟩
  refine (selectorLowCoordinateFlags_meets f he hLocal hDepth hSrc hDst hSep hSpace hSmall
    hRead).mono le_rfl ?_
  intro _ out h
  refine ⟨?_,h.2⟩
  intro i
  have hh := h.1 i.val i.isLt
  have heq := selectorLowCoordinateFlagsFromAnchor_exact inside cap group slot (finSumFinEquiv.symm i)
  simpa [f,i.isLt,heq,selectorLowCoordinateFourBits] using hh

end APSPResearch

end

/-! ### merged from `SelectorLowCoordinateFlagsGather` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Generate the canonical flags and execute the checked coordinate gather.
The extra first argument is the serialized group-and-slot source. -/
def selectorLowCoordinateFlagsGatherBody (pFlags pGather : ℕ) : Stmt :=
  .call pFlags [v 0,v 1,k 2 *' v 3] 19 ;;
  .call pGather [v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,v 15,
    v 16,v 17,v 18] 0

def selectorLowCoordinateFlagsGatherTime (k gatherTime : ℕ) : ℕ :=
  selectorLowCoordinateFlagsTime (k+k)+selectorLowCoordinateScheduleTime k k+gatherTime+110

theorem selectorLowCoordinateFlagsGather_meets {lim : Limits} {P : Program}
    {d entry pFlags pLocal pGather pFields pSupportGather pOpposite pNormal pRow src flags fields k
      scratch ranks weights descriptors rankA weightA rankB weightB seed terms liveWeight base
      scale gatherTime : ℕ} {μ : ℕ → ℤ} {weightScale : ℤ}
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside]
    (cap : ℕ) (group : LowWindowMixedGroup inside)
    (slot : LowWindowCoordinate {i // inside i} cap)
    (keep : ℕ → Prop) (value : ℤ)
    (he : P[entry]? = some (selectorLowCoordinateFlagsGatherBody pFlags pGather))
    (hFlags : P[pFlags]? = some (selectorLowCoordinateFlagsBody pLocal))
    (hLocal : P[pLocal]? = some selectorLowCoordinateFlagsLocalBody)
    (hGatherCode : P[pGather]? = some (selectorLowCoordinateGatherBody pFields pSupportGather))
    (hFields : P[pFields]? = some (selectorLowCoordinateScaledScheduleBody pOpposite pNormal))
    (hOpposite : P[pOpposite]? = some (selectorLowCoordinateAxisBody pRow true))
    (hNormal : P[pNormal]? = some (selectorLowCoordinateAxisBody pRow false))
    (hRow : P[pRow]? = some selectorLowCoordinateFieldsBody)
    (hDepth : d+3 < lim.depth)
    (hSrc : src+4*(k+k) ≤ lim.space) (hFlagsSpace : flags+4*(k+k) ≤ lim.space)
    (hFieldsSpace : fields+5*(k+k) ≤ lim.space)
    (hSepSrc : Apart src (4*(k+k)) flags (4*(k+k)))
    (hSepFields : Apart flags (4*(k+k)) fields (5*(k+k)))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (5 : ℤ) ≤ lim.word)
    (hBound : ((4^k*3^k*scale : ℕ) : ℤ) ≤ lim.word)
    (hData : ∀ i : Fin (k+k), Seg μ (src+4*i.val)
      (selectorLowCoordinateFourBits (selectorLowCoordinateWindowSource inside cap group slot
        (finSumFinEquiv.symm i))))
    (hKeepFlags : ∀ z, keep z → Outside flags (4*(k+k)) z)
    (hKeepFields : ∀ z, keep z → Outside fields (5*(k+k)) z)
    (hGather : ∀ mid, (∀ i : Fin (k+k), ∀ j < 5,
      let coord := (finSumFinEquiv.symm i : Fin k ⊕ Fin k)
      let row := selectorLowOuterRow inside cap group slot coord
      mid (fields+5*i.val+j) = selectorLowSupportRowField row.1 row.2.1 row.2.2
        (selectorLowOuterWordPlace coord*scale) j) →
      (∀ z, keep z → mid z = μ z) →
      Meets lim P pSupportGather (d+2)
        [((k+k : ℕ) : ℤ),fields,scratch,ranks,weights,descriptors,
          rankA,weightA,rankB,weightB,seed,terms,liveWeight,base,weightScale]
        mid gatherTime (fun ret out => ret = value ∧ ∀ z, keep z → out z = mid z)) :
    Meets lim P entry d
      [src,flags,fields,k,k,scratch,ranks,weights,descriptors,rankA,weightA,rankB,weightB,
        seed,terms,liveWeight,base,scale,weightScale] μ (selectorLowCoordinateFlagsGatherTime k gatherTime)
      (fun ret out => ret = value ∧ ∀ z, keep z → out z = μ z) := by
  let f (i : ℕ) := if hi : i < k+k then
    selectorLowCoordinateWindowFlags inside cap group slot (finSumFinEquiv.symm ⟨i,hi⟩)
    else (false,false,false,false)
  have hDim : (2 : ℤ)*(k : ℤ) ≤ lim.word := by omega
  have hEq : (2 : ℤ)*(k : ℤ) = ((k+k : ℕ) : ℤ) := by omega
  apply Meets.of_body he
  unfold selectorLowCoordinateFlagsGatherBody selectorLowCoordinateFlagsGatherTime
  refine Ends.callToThen (selectorLowCoordinateWindowFlags_meets (d := d+1) inside cap group slot
    hFlags hLocal (by omega) hSrc hFlagsSpace hSepSrc hSpace (by omega) hData) ?_
    (by light_side [hEq]) (by omega) (by light_time)
  intro _ mid hMid
  have hRows (i : ℕ) (hi : i < k+k) : Seg mid (flags+4*i)
      [selectorLowCoordinateBit (f i).1,selectorLowCoordinateBit (f i).2.1,
        selectorLowCoordinateBit (f i).2.2.1,selectorLowCoordinateBit (f i).2.2.2] := by
    simpa [f,hi] using hMid.1 ⟨i,hi⟩
  have hCall := selectorLowCoordinateGather_meets (d := d+1) (gatherTime := gatherTime)
    (fun i => (f i).1) (fun i => (f i).2.1) (fun i => (f i).2.2.1) (fun i => (f i).2.2.2)
    keep value hGatherCode hFields hOpposite hNormal hRow hDepth hFlagsSpace hFieldsSpace
    hSepFields hSpace hSmall hBound hRows hKeepFields (by
      intro fieldsMem hAuth hFrame
      apply hGather fieldsMem ?_ (fun z hz => (hFrame z hz).trans (hMid.2 z (hKeepFlags z hz)))
      intro i j hj coord row
      have hh := hAuth i.val i.isLt j hj
      dsimp only at hh
      have heq : (selectorLowCoordinateKind (decide (k ≤ i.val)) (f i.val).1,
          selectorLowCoordinateFlagA (f i.val).1 (f i.val).2.1 (f i.val).2.2.1,
          selectorLowCoordinateFlagB (decide (k ≤ i.val)) (f i.val).1
            (f i.val).2.2.1 (f i.val).2.2.2) = row := by
        simpa [coord,row,f,i.isLt] using selectorLowCoordinateWindowFlags_exact inside cap group slot coord
      rw [hh,selectorLowCoordinateScheduleStride_flat_eq i scale,← heq])
  refine Ends.callTo hCall ?_ (by light_side) (by omega) (by light_time)
  intro ret out hOut
  exact ⟨hOut.1,fun z hz => (hOut.2 z hz).trans (hMid.2 z (hKeepFlags z hz))⟩

end APSPResearch

end

/-! ### merged from `SelectorLowSerializedGather` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Polynomial

/-- Evaluate one outer-window coefficient from the serialized group and slot
records and the already materialized private channel roots. -/
theorem selectorLowCanonicalFlagsPipeline_meets {lim : Limits} {P : Program}
    {d entry pSchedule pGather rankA weightA rankB weightB descriptors
      base stride pLayer pExtend pMain pRecords pSeed pDispatch pIN pIO pON pOO pCompact
      input scratch ranks localWeights src flags pTop pFlags pLocal pCoordinate pFields
      pOpposite pNormal pCoordinateRow : ℕ} {μ : ℕ → ℤ}
    (keep : ℕ → Prop)
    {M k : ℕ} (right : Bool) (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside]
    (cap degree : ℕ) (group : LowWindowMixedGroup inside)
    (slot : LowWindowCoordinate {i // inside i} cap)
    (channel : Finset (LowRunSite M)) (raw : AlignedRawHalf M k → ℤ)
    (pBuild pRow : SelectorLowLocalRow → ℕ)
    (hTop : P[pTop]? = some (selectorLowCoordinateFlagsGatherBody pFlags pCoordinate))
    (hFlags : P[pFlags]? = some (selectorLowCoordinateFlagsBody pLocal))
    (hFlagLocal : P[pLocal]? = some selectorLowCoordinateFlagsLocalBody)
    (hCoordinate : P[pCoordinate]? = some (selectorLowCoordinateGatherBody pFields pMain))
    (hCoordinateFields : P[pFields]? = some (selectorLowCoordinateScaledScheduleBody pOpposite pNormal))
    (hOpposite : P[pOpposite]? = some (selectorLowCoordinateAxisBody pCoordinateRow true))
    (hNormal : P[pNormal]? = some (selectorLowCoordinateAxisBody pCoordinateRow false))
    (hCoordinateRow : P[pCoordinateRow]? = some selectorLowCoordinateFieldsBody)
    (hSrc : src+4*(k+k) ≤ lim.space) (hFlagsSpace : flags+4*(k+k) ≤ lim.space)
    (hSepSrc : Apart src (4*(k+k)) flags (4*(k+k)))
    (hSepFields : Apart flags (4*(k+k)) input (5*(k+k)))
    (hData : ∀ i : Fin (k+k), Seg μ (src+4*i.val)
      (selectorLowCoordinateFourBits (selectorLowCoordinateWindowSource inside cap group slot
        (finSumFinEquiv.symm i))))
    (hKeepFlags : ∀ z, keep z → Outside flags (4*(k+k)) z)
    (hKeepFields : ∀ z, keep z → Outside input (5*(k+k)) z)
    (hMain : P[pMain]? = some (selectorLowSupportGatherBody pRecords pSeed entry))
    (hSeedBody : P[pSeed]? = some selectorLowScheduleSeedBody)
    (hRecordsBody : P[pRecords]? = some (selectorLowSupportWindowBody pDispatch))
    (hDispatch : P[pDispatch]? = some (selectorLowSupportDispatchBody pIN pIO pON pOO))
    (hRecord : ∀ t, P[(match t with
      | .insideNormal => pIN | .insideOpposite => pIO
      | .outsideNormal => pON | .outsideOpposite => pOO)]? =
        some (selectorLowLocalSupportRecordBody (pBuild t)))
    (hBuild : ∀ t, P[pBuild t]? = some (selectorLowLocalSupportBuildBody (pRow t) pCompact))
    (hRow : ∀ t, P[pRow t]? = some (selectorLowLocalRowBody t))
    (hCompact : P[pCompact]? = some selectorLowLocalSupportBody)
    (he : P[entry]? = some (selectorLowSparseGatherBody pSchedule pGather))
    (hGather : P[pGather]? = some selectorLowWeightedGatherBody)
    (hSchedule : P[pSchedule]? = some (selectorLowSparseScheduleBody pLayer))
    (hLayer : P[pLayer]? = some (selectorLowSparseLayerBody pExtend))
    (hExtend : P[pExtend]? = some selectorLowSparseExtendBody)
    (hDepth : d+6 < lim.depth) (hSmall : (5 : ℤ) ≤ lim.word)
    (hDim : ((k+k : ℕ) : ℤ) ≤ lim.word) (hDescriptors : descriptors+3*(k+k) ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hBase : base+(4^k*3^k)*(2^M*stride) ≤ lim.space) (hDegree : degree < stride) :
    let order : Fin (k+k) ≃ Fin k ⊕ Fin k := finSumFinEquiv.symm
    let dim := k+k
    let supportKeep := fun z => keep z ∨ ¬ Outside input (5*dim) z
    let row := fun i => if hi : i < dim then selectorLowOuterRow inside cap group slot
      (order ⟨i,hi⟩) else (.insideNormal,false,false)
    let kind := fun i => (row i).1
    let a := fun i => (row i).2.1
    let b := fun i => (row i).2.2
    let protect := fun z => supportKeep z ∨ ¬ Outside ranks (4*dim) z ∨
      ¬ Outside localWeights (4*dim) z ∨ ¬ Outside descriptors (3*dim) z
    let deltaPtr := fun i => ranks+4*i
    let factorPtr := fun i => localWeights+4*i
    let words := selectorLowOuterScheduleWords order inside cap group slot
    let rare := fun i : Fin M => decide ((if right then Sum.inr i else Sum.inl i) ∈ channel)
    let factor := (2 : ℤ)^((Finset.univ : Finset (Fin M)).filter
      (fun i => (if right then Sum.inl i else Sum.inr i) ∉ channel)).card
    let w := fun i j => (words i)[j]?.getD 0
    let choices := fun i => selectorLowLocalSupportCount (w i) (words i).length
    let count := selectorLowProductCount choices
    let digit := fun i q => if h : q < choices i then
      ((selectorLowLocalSupportEquiv (w i) (words i).length).symm ⟨q,h⟩).val.val else 0
    let place := fun i => if hi : i < dim then selectorLowOuterWordPlace (order ⟨i,hi⟩)*(2^M*stride) else 0
    let delta := fun i q => if hi : i < dim then digit i q *
      (selectorLowOuterWordPlace (order ⟨i,hi⟩)*(2^M*stride)) else 0
    let localFactor := fun i q => w i (digit i q)
    let seed := (selectorLowPrivateChannelRank rare).val*stride+degree
    let scale := (∏ i ∈ slot.val, if group.1 i then -1 else 1)*factor
    let indices := selectorLowProductIndices choices delta seed
    let weights := selectorLowProductWeights choices localFactor scale
    let terms := selectorLowProductCount choices dim
    let job := selectorLowOuterScheduleJob order inside cap group slot
    let offset := fun outer => selectorLowRootWindowOffset stride (selectorLowOuterWordRank outer).val rare degree
    let rank := fun j => if h : j < terms then offset ((lowWindowSplit inside).symm (job ⟨j,h⟩)) else 0
    let weight := fun j => if h : j < terms then
      selectorLowRootWindowWeight inside cap group slot (job ⟨j,h⟩)*factor else 0
    ((selectorLowPrivateBuffers rankA rankB dim).1+terms ≤ lim.space) →
    ((selectorLowPrivateBuffers weightA weightB dim).1+terms ≤ lim.space) →
    (∀ outer, (lowRunChannelRoot right raw channel outer).coeff degree = factor * μ (base+offset outer)) →
    (∀ outer, keep (base+offset outer)) →
    (∀ j < terms, |weight j| ≤ lim.word ∧ |μ (base+rank j)| ≤ lim.word) →
    ((∑ j ∈ Finset.range terms, |weight j*μ (base+rank j)|) ≤ lim.word) →
    (∀ i ≤ dim, (count i : ℤ) ≤ lim.word) →
    (∀ i < dim, (choices i : ℤ) ≤ lim.word) →
    input+5*dim ≤ lim.space → scratch+4 ≤ lim.space →
    ranks+4*dim ≤ lim.space → localWeights+4*dim ≤ lim.space →
    Apart ranks (4*dim) localWeights (4*dim) →
    Apart scratch 4 ranks (4*dim) → Apart scratch 4 localWeights (4*dim) →
    Apart scratch 4 descriptors (3*dim) →
    Apart descriptors (3*dim) ranks (4*dim) →
    Apart descriptors (3*dim) localWeights (4*dim) →
    (∀ z, supportKeep z → Outside ranks (4*dim) z ∧ Outside localWeights (4*dim) z ∧
      Outside descriptors (3*dim) z) →
    (∀ z, supportKeep z → Outside scratch 4 z) →
    (∀ i < dim, (((selectorLowLocalRowWords (kind i) (a i) (b i)).length*place i : ℕ) : ℤ)
      ≤ lim.word) →
    rankA < lim.space → weightA < lim.space → rankA ≠ weightA →
    (seed : ℤ) ≤ lim.word → |scale| ≤ lim.word →
    (∀ z, protect z → z ≠ rankA ∧ z ≠ weightA) →
    (∀ i ≤ dim,
      (selectorLowPrivateBuffers rankA rankB i).1+count i ≤ lim.space ∧
      (selectorLowPrivateBuffers weightA weightB i).1+count i ≤ lim.space) →
    (∀ i ≤ dim, Apart (selectorLowPrivateBuffers rankA rankB i).1 (count i)
        (selectorLowPrivateBuffers weightA weightB i).1 (count i)) →
    (∀ i < dim, ∀ j < count i,
      let r := selectorLowPrivateBuffers rankA rankB i
      let w := selectorLowPrivateBuffers weightA weightB i
      (Outside r.2 (count (i+1)) (r.1+j) ∧ Outside w.2 (count (i+1)) (r.1+j)) ∧
      (Outside r.2 (count (i+1)) (w.1+j) ∧ Outside w.2 (count (i+1)) (w.1+j))) →
    (∀ i < dim, ∀ z, protect z →
      Outside (selectorLowPrivateBuffers rankA rankB i).2 (count (i+1)) z ∧
        Outside (selectorLowPrivateBuffers weightA weightB i).2 (count (i+1)) z) →
    (∀ i < dim, deltaPtr i+choices i ≤ lim.space ∧ factorPtr i+choices i ≤ lim.space) →
    (∀ i < dim, ∀ a < choices i, ∀ j < count i,
      (indices i j : ℤ)+delta i a ≤ lim.word ∧ |weights i j*localFactor i a| ≤ lim.word) →
    let scheduleTime := (∑ i ∈ Finset.range dim, (choices i*(80*count i+75)+110))+10
    Meets lim P pTop d
      [src,flags,input,k,k,scratch,ranks,localWeights,descriptors,rankA,weightA,rankB,weightB,
        seed,terms,(selectorLowPrivateBuffers weightA weightB dim).1,base,((2^M*stride : ℕ) : ℤ),scale]
      μ (selectorLowCoordinateFlagsGatherTime k
        ((640*dim+20)+(scheduleTime+selectorLowWeightedGatherTime terms+35)+75))
      (fun ret out => ret = (lowWindowStoredVector cap group.1
        (lowWindowForward (fun i => lowWindowMixedBasis i.val)
          (lowWindowRestrictedRaw inside
            (fun i => lowWindowMixedWeight (lowWindowMixedGroupAnchor inside group) i.val)
            (lowRunChannelRoot right raw channel))) slot).coeff degree ∧
        ∀ z, keep z → out z = μ z) := by
  intro order dim supportKeep row kind a b protect deltaPtr factorPtr words rare factor w choices count digit place
    delta localFactor seed scale indices weights terms job offset rank weight
    hRank hWeight hPacked hRootKeep hWord hSum hCount hChoices
    hInput hScratch hR hW hSep hSR hSW hSD hDR hDW
    hProtected hKeepScratch hStride
    hSeedRank hSeedWeight hSeedSep hSeedWord hScale hSeedProtect
    hBuffers hOutSep hInSep hKeepSep hLocal hValues scheduleTime
  refine selectorLowCoordinateFlagsGather_meets inside cap group slot keep _ hTop hFlags hFlagLocal hCoordinate
    hCoordinateFields hOpposite hNormal hCoordinateRow (by omega)
    hSrc hFlagsSpace hInput hSepSrc hSepFields hSpace hSmall (by omega)
    hData hKeepFlags hKeepFields ?_
  intro mid hAuth hFrame
  have hFields' (i : ℕ) (hi : i < dim) (j : ℕ) (hj : j < 5) :
      mid (input+5*i+j) = selectorLowSupportRowField (kind i) (a i) (b i) (place i) j := by
    simpa only [order,kind,a,b,row,place,dif_pos hi] using hAuth ⟨i,hi⟩ j hj
  have hLive (j : ℕ) (hj : j < terms) : keep (base+rank j) := by
    simpa only [rank,dif_pos hj] using
      hRootKeep ((lowWindowSplit inside).symm (job ⟨j,hj⟩))
  have hPacked' (outer : LowRunOuterLetters k) :
      (lowRunChannelRoot right raw channel outer).coeff degree = factor * mid (base+offset outer) := by
    rw [hFrame _ (hRootKeep outer)]
    exact hPacked outer
  have hWord' (j : ℕ) (hj : j < terms) :
      |weight j| ≤ lim.word ∧ |mid (base+rank j)| ≤ lim.word := by
    rw [hFrame _ (hLive j hj)]
    exact hWord j hj
  have hSum' : (∑ j ∈ Finset.range terms, |weight j*mid (base+rank j)|) ≤ lim.word := by
    convert hSum using 1
    exact Finset.sum_congr rfl (fun j hj => by rw [hFrame _ (hLive j (Finset.mem_range.mp hj))])
  have hFieldKeep (i : ℕ) (hi : i < dim) (j : ℕ) (hj : j < 5) :
      supportKeep (input+5*i+j) := Or.inr (by unfold Outside; omega)
  have hRun := selectorLowCanonicalSupportGather_meets (d := d+2) (μ := mid) supportKeep
    right inside cap degree group slot order channel raw pBuild pRow hMain hSeedBody hRecordsBody
    hDispatch hRecord hBuild hRow hCompact he hGather hSchedule hLayer hExtend (by omega)
    hSmall hDim hDescriptors hSpace hBase hDegree hRank hWeight hPacked'
    (fun outer => Or.inl (hRootKeep outer)) hWord' hSum' hCount hChoices
    hInput hScratch hR hW hSep hSR hSW hSD hDR hDW hFields' hFieldKeep hProtected hKeepScratch
    hStride hSeedRank hSeedWeight hSeedSep hSeedWord hScale hSeedProtect hBuffers hOutSep
    hInSep hKeepSep hLocal hValues
  exact hRun.mono le_rfl (fun _ _ h => ⟨h.1,fun z hz => h.2 z (Or.inl hz)⟩)

/-- Charge the serialized gather by the actual number of nonzero outer
terms. Flag emission, support compaction, and seed stores are included. -/
theorem selectorLowCanonicalFlagsPipelineTime_le {k : ℕ}
    (order : Fin (k+k) ≃ Fin k ⊕ Fin k)
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside] (cap : ℕ)
    (group : LowWindowMixedGroup inside) (slot : LowWindowCoordinate {i // inside i} cap) :
    let dim := k+k
    let words := selectorLowOuterScheduleWords order inside cap group slot
    let choices := fun i => selectorLowLocalSupportCount (fun j => (words i)[j]?.getD 0) (words i).length
    let count := selectorLowProductCount choices
    let scheduleTime := (∑ i ∈ Finset.range dim, (choices i*(80*count i+75)+110))+10
    let support := Fintype.card {idx : SelectorLowRootWindowIndex inside //
      selectorLowRootWindowWeight inside cap group slot idx ≠ 0}
    selectorLowCoordinateFlagsGatherTime k
      ((640*dim+20)+(scheduleTime+selectorLowWeightedGatherTime (count dim)+35)+75) ≤
      dim*(155*support+1105)+55*support+405 := by
  intro dim words choices count scheduleTime support
  have hCount : count dim = support :=
    selectorLowCanonicalCount_eq_support order inside cap group slot
  have hSchedule : scheduleTime+selectorLowWeightedGatherTime (count dim)+35 ≤
      dim*(155*count dim+110)+55*count dim+70 :=
    selectorLowCanonicalGatherTime_le order inside cap group slot
  rw [hCount] at hSchedule ⊢
  unfold selectorLowCoordinateFlagsGatherTime selectorLowCoordinateFlagsTime
    selectorLowCoordinateScheduleTime selectorLowCoordinateAxisTime
  have hDim : k+k = dim := rfl
  rw [← hDim] at hSchedule ⊢
  calc
    _ ≤ 165*(k+k)+20+(190*k+20+(190*k+20)+70)+
        (640*(k+k)+20+((k+k)*(155*support+110)+55*support+70)+75)+110 := by omega
    _ = _ := by ring

end APSPResearch

end

/-! ### merged from `SelectorLowSharedRootsBatch` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Polynomial

private def selectorLowSharedRootJobExpr (i : ℕ) : Expr := M (v 3 +' k i)

/-- Store one group/slot coefficient. Its 19 input fields are the
serialized gather's existing argument order. -/
def selectorLowSharedRootJobBody (pGather : ℕ) : Stmt :=
  .set 3 (v 0 +' k 19 *' v 1) ;;
  .call pGather ((List.range 19).map selectorLowSharedRootJobExpr) 4 ;;
  .store (v 2) (v 4) ;;
  .set 0 (k 0)

def selectorLowSharedRootJobArgs (mem : ℕ → ℤ) (context row : ℕ) : List ℤ :=
  (List.range 19).map fun i => mem (context+19*row+i)

def selectorLowSharedRootJobTime (fuel : ℕ) : ℕ := fuel+180

theorem selectorLowSharedRootJob_meets {lim : Limits} {P : Program}
    {d entry pGather context row dst fuel : ℕ} {μ : ℕ → ℤ} {value : ℤ}
    (keep : ℕ → Prop)
    (he : P[entry]? = some (selectorLowSharedRootJobBody pGather))
    (hDepth : d < lim.depth)
    (hRow : context+19*row+19 ≤ lim.space) (hDst : dst < lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (19 : ℤ) ≤ lim.word)
    (hValue : |value| ≤ lim.word) (hKeep : ¬ keep dst)
    (hGather : Meets lim P pGather (d+1) (selectorLowSharedRootJobArgs μ context row) μ fuel
      (fun r out => r = value ∧ ∀ z, keep z → out z = μ z)) :
    Meets lim P entry d [context,row,dst] μ (selectorLowSharedRootJobTime fuel)
      (fun _ out => out dst = value ∧ ∀ z, keep z → out z = μ z) := by
  let addr := context+19*row
  have hAddr : (addr : ℤ) = (context : ℤ)+19*row := by simp [addr,Nat.cast_add,Nat.cast_mul]
  have hSafe (i : ℕ) (hi : i < 19) :
      (selectorLowSharedRootJobExpr i).Safe lim ⟨frame [context,row,dst,addr],μ⟩ := by
    simp [selectorLowSharedRootJobExpr,Limits.Addr,abs_le]
    dsimp [addr]
    omega
  have hRead (i : ℕ) :
      (selectorLowSharedRootJobExpr i).val ⟨frame [context,row,dst,addr],μ⟩ =
        μ (context+19*row+i) := by
    simp only [selectorLowSharedRootJobExpr,Expr.val]
    change μ ((addr : ℤ)+(i : ℤ)).toNat = _
    rw [← Nat.cast_add,Int.toNat_natCast]
  have hBound := abs_le.mp hValue
  have hCost : (List.map (Expr.cost ∘ selectorLowSharedRootJobExpr) (List.range 19)).sum ≤ 150 := by decide +kernel
  apply Meets.of_body he
  unfold selectorLowSharedRootJobBody selectorLowSharedRootJobTime
  light_set (addr : ℤ) using hAddr
  refine Ends.callToThen hGather ?_ ?_ hDepth ?_
  · intro ret mid hPost
    obtain ⟨hr,hFrame⟩ := hPost
    subst ret
    light_store dst value
    refine Ends.setTo 0 ⟨Function.update_self ..,?_⟩ (by light_side) (by light_time)
    intro z hz
    change Function.update mid dst value z = μ z
    rw [Function.update_of_ne (show z ≠ dst by rintro rfl; exact hKeep hz)]
    exact hFrame z hz
  · constructor
    · intro e he
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
      exact hSafe i (List.mem_range.mp hi)
    · unfold selectorLowSharedRootJobArgs
      rw [List.map_map]
      exact List.map_congr_left (fun i _ => hRead i)
  · simp only [List.map_map,Expr.cost]
    omega

/-- Sweep the prepared coefficient jobs while retaining the root table
and every previous output cell. -/
theorem selectorLowSharedRootJobs_meets {lim : Limits} {P : Program}
    {d entry pJob pGather context dst count : ℕ} {μ : ℕ → ℤ}
    (value : ℕ → ℤ) (fuel : ℕ → ℕ) (keep : ℕ → Prop)
    (he : P[entry]? = some (selectorLowOuterBlocksBody pJob))
    (hJob : P[pJob]? = some (selectorLowSharedRootJobBody pGather))
    (hDepth : d+1 < lim.depth)
    (hContext : context+19*count ≤ lim.space) (hDst : dst+count ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (19 : ℤ) ≤ lim.word)
    (hKeepDst : ∀ j < count, ¬ keep (dst+j))
    (hValue : ∀ j < count, |value j| ≤ lim.word)
    (hGather : ∀ j < count, ∀ mid,
      (∀ z, keep z → mid z = μ z) →
      Meets lim P pGather (d+2) (selectorLowSharedRootJobArgs mid context j) mid (fuel j)
        (fun r out => r = value j ∧
          ∀ z, (keep z ∨ dst ≤ z ∧ z < dst+j) → out z = mid z)) :
    Meets lim P entry d [context,dst,count,1,0] μ
      ((∑ j ∈ Finset.range count, (selectorLowSharedRootJobTime (fuel j)+55))+5)
      (fun _ out => (∀ j < count, out (dst+j) = value j) ∧ ∀ z, keep z → out z = μ z) := by
  refine (selectorLowOuterBlocks_meets (width := 1) (fun j _ => value j) keep
    (fun j => selectorLowSharedRootJobTime (fuel j)) he (by omega) (by omega) (by omega)
    (by simpa using (Int.ofNat_le.mpr hDst).trans hSpace) (by omega) ?_).mono le_rfl ?_
  · intro j hj mid hFrame
    have hRun := selectorLowSharedRootJob_meets (dst := dst+j)
      (fun z => keep z ∨ dst ≤ z ∧ z < dst+j) hJob (by omega) (by omega)
      (by omega) hSpace hSmall (hValue j hj) (by simpa using hKeepDst j hj)
      (hGather j hj mid hFrame)
    simp only [Nat.mul_one]
    refine hRun.mono le_rfl ?_
    intro _ out h
    refine ⟨?_,?_⟩
    · intro i hi
      have h0 : i = 0 := by omega
      simpa [h0] using h.1
    · simpa using h.2
  · intro ret out h
    exact ⟨fun j hj => by simpa using h.1 j hj 0 (by decide),h.2⟩

/-- One packed sweep serves every degree and every channel with the chosen
opposite private word. -/
def SelectorLowSharedRootsLoaded {M k : ℕ} (right : Bool) (raw : AlignedRawHalf M k → ℤ)
    (opposite : Fin M → Fin 3) (base stride : ℕ) (mem : ℕ → ℤ) : Prop :=
  ∀ (outer : LowRunOuterLetters k) (channel : Finset (LowRunSite M)),
    lowRunPrivateOpposite right channel = opposite → ∀ degree < stride,
    let rare := fun i : Fin M => decide ((if right then Sum.inr i else Sum.inl i) ∈ channel)
    let factor := (2 : ℤ)^((Finset.univ : Finset (Fin M)).filter
      (fun i => (if right then Sum.inl i else Sum.inr i) ∉ channel)).card
    (lowRunChannelRoot right raw channel outer).coeff degree =
      factor * mem (base+selectorLowRootWindowOffset stride (selectorLowOuterWordRank outer).val rare degree)

theorem SelectorLowSharedRootsLoaded.frame {M k base stride : ℕ} {right : Bool}
    {raw : AlignedRawHalf M k → ℤ} {opposite : Fin M → Fin 3} {μ out : ℕ → ℤ}
    (hReady : SelectorLowSharedRootsLoaded right raw opposite base stride μ)
    (hKeep : ∀ z, base ≤ z → z < base+(4^k*3^k)*(2^M*stride) → out z = μ z) :
    SelectorLowSharedRootsLoaded right raw opposite base stride out := by
  intro outer channel hOpp degree hd rare factor
  have hr := selectorLowRootWindowOffset_lt rare hd (selectorLowOuterWordRank outer).isLt
  rw [hKeep _ (by omega) (by omega)]
  exact hReady outer channel hOpp degree hd

/-- The fixed top-level code calls the channel-root producer once, before
the coefficient sweep over its already materialized table. -/
def selectorLowSharedRootsBatchBody (pBins pJobs : ℕ) : Stmt :=
  .call pBins [v 0,v 1,v 2,v 3,k 0] 7 ;;
  .call pJobs [v 4,v 5,v 6,k 1,k 0] 0

def selectorLowSharedRootJobsTime (count : ℕ) (fuel : ℕ → ℕ) : ℕ :=
  (∑ j ∈ Finset.range count, (selectorLowSharedRootJobTime (fuel j)+55))+5

/-- Sum a per-coefficient affine support bound, charging dispatch once
per coefficient. The root producer is charged separately. -/
theorem selectorLowSharedRootJobsTime_le_of_affine {count rate overhead : ℕ}
    (fuel support : ℕ → ℕ) (hFuel : ∀ j < count, fuel j ≤ rate*support j+overhead) :
    selectorLowSharedRootJobsTime count fuel ≤
      rate*(∑ j ∈ Finset.range count, support j)+count*(overhead+235)+5 := by
  unfold selectorLowSharedRootJobsTime
  apply Nat.add_le_add_right
  calc
    _ ≤ ∑ j ∈ Finset.range count, (rate*support j+(overhead+235)) := by
      apply Finset.sum_le_sum
      intro j hj
      have h := hFuel j (Finset.mem_range.mp hj)
      unfold selectorLowSharedRootJobTime
      omega
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
      simp

theorem selectorLowSharedRootJobsTime_le {dim count : ℕ} (fuel support : ℕ → ℕ)
    (hFuel : ∀ j < count, fuel j ≤ dim*(155*support j+1105)+55*support j+405) :
    selectorLowSharedRootJobsTime count fuel ≤
      (155*dim+55)*(∑ j ∈ Finset.range count, support j)+count*(1105*dim+640)+5 := by
  refine (selectorLowSharedRootJobsTime_le_of_affine (rate := 155*dim+55)
    (overhead := 1105*dim+405) fuel support ?_).trans_eq (by ring)
  intro j hj
  exact (hFuel j hj).trans_eq (by ring)

theorem selectorLowSharedRootsBatch_meets
    {lim : Limits} {P : Program}
    {d entry pBins pJobs pJob pGather context base stride jobs dst count binTime M k : ℕ}
    {μ : ℕ → ℤ}
    (right : Bool) (raw : AlignedRawHalf M k → ℤ) (opposite : Fin M → Fin 3)
    (value : ℕ → ℤ) (fuel : ℕ → ℕ) (keep : ℕ → Prop)
    (he : P[entry]? = some (selectorLowSharedRootsBatchBody pBins pJobs))
    (hJobs : P[pJobs]? = some (selectorLowOuterBlocksBody pJob))
    (hJob : P[pJob]? = some (selectorLowSharedRootJobBody pGather))
    (hDepth : d+2 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (19 : ℤ) ≤ lim.word)
    (hJobsFit : jobs+19*count ≤ lim.space) (hDst : dst+count ≤ lim.space)
    (_hRoot : base+(4^k*3^k)*(2^M*stride) ≤ lim.space)
    (hRootDst : Apart base ((4^k*3^k)*(2^M*stride)) dst count)
    (hKeepDst : ∀ j < count, ¬ keep (dst+j))
    (hValue : ∀ j < count, |value j| ≤ lim.word)
    (hBins : Meets lim P pBins (d+1)
      [context,base,((4^k*3^k : ℕ) : ℤ),((2^M*stride : ℕ) : ℤ),0] μ binTime
      (fun _ out => SelectorLowSharedRootsLoaded right raw opposite base stride out ∧
        ∀ z, keep z → out z = μ z))
    (hGather : ∀ j < count, ∀ mid,
      SelectorLowSharedRootsLoaded right raw opposite base stride mid →
      (∀ z, keep z → mid z = μ z) →
      Meets lim P pGather (d+3) (selectorLowSharedRootJobArgs mid jobs j) mid (fuel j)
        (fun r out => r = value j ∧
          ∀ z, (keep z ∨ base ≤ z ∧ z < base+(4^k*3^k)*(2^M*stride) ∨
            dst ≤ z ∧ z < dst+j) → out z = mid z)) :
    Meets lim P entry d
      [context,base,((4^k*3^k : ℕ) : ℤ),((2^M*stride : ℕ) : ℤ),jobs,dst,count] μ
      (binTime+selectorLowSharedRootJobsTime count fuel+40)
      (fun _ out => (∀ j < count, out (dst+j) = value j) ∧
        SelectorLowSharedRootsLoaded right raw opposite base stride out ∧
        ∀ z, keep z → out z = μ z) := by
  let rootKeep := fun z => keep z ∨ base ≤ z ∧ z < base+(4^k*3^k)*(2^M*stride)
  have hNewDst (j : ℕ) (hj : j < count) : ¬ rootKeep (dst+j) := by
    intro hz
    rcases hz with hk | hh
    · exact hKeepDst j hj hk
    · unfold Apart at hRootDst
      omega
  apply Meets.of_body he
  unfold selectorLowSharedRootsBatchBody selectorLowSharedRootJobsTime
  refine Ends.callToThen hBins ?_ (by light_side) (by omega) (by light_time)
  intro _ loaded hLoaded
  have hRun := selectorLowSharedRootJobs_meets (d := d+1) (μ := loaded)
    value fuel rootKeep hJobs hJob (by omega) hJobsFit hDst hSpace hSmall hNewDst hValue (by
      intro j hj mid hFrame
      have hMem := hLoaded.1.frame (fun z hz hEnd => hFrame z (Or.inr ⟨hz,hEnd⟩))
      refine (hGather j hj mid hMem (fun z hz => (hFrame z (Or.inl hz)).trans
        (hLoaded.2 z hz))).mono le_rfl ?_
      intro r out h
      refine ⟨h.1,fun z hz => h.2 z ?_⟩
      rcases hz with (h | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h))
  refine Ends.callTo hRun ?_ (by light_side) (by omega) (by light_time)
  intro _ out h
  exact ⟨h.1,hLoaded.1.frame (fun z hz hEnd => h.2 z (Or.inr ⟨hz,hEnd⟩)),
    fun z hz => (h.2 z (Or.inl hz)).trans (hLoaded.2 z hz)⟩

/-- The order used by the channel sweep is the same dense rank order used
by every consumer. Out-of-range indices do not occur in the loop. -/
def selectorLowSharedOuterWordAt (k i : ℕ) : LowRunOuterLetters k :=
  if hi : i < 4^k*3^k then selectorLowOuterWordRank.symm ⟨i,hi⟩
  else fun a => ⟨0,by cases a <;> simp⟩

@[simp] theorem selectorLowSharedOuterWordAt_rank {k : ℕ} (word : LowRunOuterLetters k) :
    selectorLowSharedOuterWordAt k (selectorLowOuterWordRank word).val = word := by
  rw [selectorLowSharedOuterWordAt,dif_pos (selectorLowOuterWordRank word).isLt]
  exact selectorLowOuterWordRank.symm_apply_apply word

/-- Authenticate all shared roots in the packed bin sweep without
running any coefficient-specific preparation. -/
theorem selectorLowSharedRootsLoaded_ofBins_meets
    {lim : Limits} {P : Program} {d entry time base M k stride : ℕ}
    {args : List ℤ} {μ : ℕ → ℤ} {keep : (ℕ → ℤ) → Prop}
    (right : Bool) (raw : AlignedRawHalf M k → ℤ) (opposite : Fin M → Fin 3)
    (z : ℕ → ℕ → ℤ) (hm : M < stride)
    (hz : ∀ a < 4^k*3^k, ∀ j : Fin (3^M), z a j.val =
      lowWindowForward (fun _ => selectorLowPrivateBasis)
        (fun normal => raw (lowRunJoinOuter (normal,opposite) (selectorLowSharedOuterWordAt k a)))
        (selectorLowPrivateLabelsAt M j))
    (hRun : Meets lim P entry d args μ time (fun _ out =>
      (∀ a < 4^k*3^k, ∀ i < 2^M*stride, out (base+a*(2^M*stride)+i) =
        ∑ q ∈ Finset.range (3^M), if (if h : q < 3^M then
          selectorLowPrivateRouteOffset stride M (selectorLowPrivateLabelsAt M ⟨q,h⟩)
          else 0) = i then z a q else 0) ∧ keep out)) :
    Meets lim P entry d args μ time (fun _ out =>
      SelectorLowSharedRootsLoaded right raw opposite base stride out ∧ keep out) := by
  refine (selectorLowOuterBlocks_roots_meets right raw (selectorLowSharedOuterWordAt k)
    opposite hm z hz hRun).mono le_rfl ?_
  intro ret out h
  refine ⟨?_,h.2⟩
  intro word channel hOpp degree hd rare factor
  have hw := h.1 (selectorLowOuterWordRank word).val (selectorLowOuterWordRank word).isLt
    channel hOpp degree hd
  simpa only [selectorLowSharedOuterWordAt_rank,selectorLowRootWindowOffset,Nat.add_assoc]
    using hw

/-- The actual routed-bin sweep initializes the common root table once.
Subsequent jobs reuse it with the already verified serialized gather ABI. -/
theorem selectorLowSharedRootsBinsBatch_meets {lim : Limits} {P : Program}
    {entry pBins pBlock pRouted pRoute pLayer pChannel pInput pFill pScatter d
      pJobs pJob pGather context base jobs output jobCount rsrc rdst M k stride src dst powers fr : ℕ}
    {μ : ℕ → ℤ} (descriptors fuel : ℕ → ℕ) (z : ℕ → ℕ → ℤ) (keep : ℕ → Prop)
    (right : Bool) (raw : AlignedRawHalf M k → ℤ) (opposite : Fin M → Fin 3)
    (value : ℕ → ℤ) (gatherFuel : ℕ → ℕ)
    (he : P[entry]? = some (selectorLowSharedRootsBatchBody pBins pJobs))
    (hJobs : P[pJobs]? = some (selectorLowOuterBlocksBody pJob))
    (hJob : P[pJob]? = some (selectorLowSharedRootJobBody pGather))
    (hJobsFit : jobs+19*jobCount ≤ lim.space) (hOutput : output+jobCount ≤ lim.space)
    (hRootDst : Apart base ((4^k*3^k)*(2^M*stride)) output jobCount)
    (hKeepDst : ∀ j < jobCount, ¬ keep (output+j))
    (hValue : ∀ j < jobCount, |value j| ≤ lim.word)
    (hGather : ∀ j < jobCount, ∀ mid,
      SelectorLowSharedRootsLoaded right raw opposite base stride mid →
      (∀ z, keep z → mid z = μ z) →
      Meets lim P pGather (d+3) (selectorLowSharedRootJobArgs mid jobs j) mid (gatherFuel j)
        (fun r out => r = value j ∧
          ∀ z, (keep z ∨ base ≤ z ∧ z < base+(4^k*3^k)*(2^M*stride) ∨
            output ≤ z ∧ z < output+j) → out z = mid z))
    (hBins : P[pBins]? = some (selectorLowOuterBlocksBody pBlock))
    (hBlock : P[pBlock]? = some (selectorLowOuterBlockBody pRouted))
    (hRouted : P[pRouted]? = some (selectorLowPrivateRoutedChannelBody pRoute pChannel))
    (hRoute : P[pRoute]? = some (selectorLowPrivateRouteDriverBody pLayer))
    (hLayer : P[pLayer]? = some selectorLowPrivateRouteLayerBody)
    (hChannel : P[pChannel]? = some (selectorLowPrivateChannelBody pInput pFill pScatter))
    (hFill : P[pFill]? = some oracleOneFillBody)
    (hScatter : P[pScatter]? = some selectorLowPrivateScatterBody)
    (hDepth : d+4 < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (19 : ℤ) ≤ lim.word)
    (hEnd : base+(4^k*3^k)*(2^M*stride) ≤ lim.space)
    (hRows : context+11*(4^k*3^k) ≤ lim.space)
    (hStride : M < stride)
    (hRSrc : rsrc+3^M ≤ lim.space) (hRDst : rdst+3^M ≤ lim.space)
    (hRSep : Apart rsrc (3^M) rdst (3^M))
    (hSrc : src+4^M ≤ lim.space) (hDst : dst+4^M ≤ lim.space)
    (hPow : powers+M ≤ lim.space) (hDesc : ∀ a < (4^k*3^k), descriptors a ≤ lim.space)
    (hST : Apart src (4^M) base ((4^k*3^k)*(2^M*stride)))
    (hDT : Apart dst (4^M) base ((4^k*3^k)*(2^M*stride)))
    (hRT : Apart (selectorLowPrivateBuffers rsrc rdst M).1 (3^M)
      base ((4^k*3^k)*(2^M*stride)))
    (hKeepRows : ∀ a < (4^k*3^k), ∀ i < 11, keep (context+11*a+i))
    (hFrame : ∀ i, (keep i ∨ base ≤ i ∧ i < base+(4^k*3^k)*(2^M*stride)) →
      i < fr ∧ Outside src (4^M) i ∧ Outside dst (4^M) i ∧ Outside powers M i ∧
        Outside rsrc (3^M) i ∧ Outside rdst (3^M) i)
    (hKeepOutput : ∀ i, keep i → Outside base ((4^k*3^k)*(2^M*stride)) i)
    (hArgs : ∀ a < (4^k*3^k),
      selectorLowOuterBlockArgs μ context a (base+a*(2^M*stride)) =
        ([rsrc,rdst,M,stride,descriptors a,src,dst,powers,((4^M : ℕ) : ℤ),
          ((base+a*(2^M*stride) : ℕ) : ℤ),((2^M*stride : ℕ) : ℤ),((3^M : ℕ) : ℤ)] : List ℤ))
    (hz : ∀ a < 4^k*3^k, ∀ j : Fin (3^M), z a j.val =
      lowWindowForward (fun _ => selectorLowPrivateBasis)
        (fun normal => raw (lowRunJoinOuter (normal,opposite) (selectorLowSharedOuterWordAt k a)))
        (selectorLowPrivateLabelsAt M j))
    (hWord : ∀ a < (4^k*3^k), ∀ j < 3^M, Int.natAbs (z a j) ≤ lim.word)
    (hAcc : ∀ a < (4^k*3^k), ∀ j ≤ 3^M, ∀ i < 2^M*stride,
      Int.natAbs (∑ q ∈ Finset.range j, if (if h : q < 3^M then
        selectorLowPrivateRouteOffset stride M (selectorLowPrivateLabelsAt M ⟨q,h⟩)
        else 0) = i then z a q else 0) ≤ lim.word)
    (hInput : ∀ a < (4^k*3^k), ∀ mid,
      (∀ i, keep i → mid i = μ i) →
      Meets lim P pInput (d+5) [descriptors a,src,dst,powers,M,((4^M : ℕ) : ℤ)] mid
        (selectorLowPrivateInputTime M (fuel a))
        (fun ret out => ret = ((selectorLowPrivateBuffers src dst M).1 : ℤ) ∧
          (∀ j < 3^M, out ((selectorLowPrivateBuffers src dst M).1+j) = z a j) ∧
          (∀ j < 3^M, out ((selectorLowPrivateBuffers rsrc rdst M).1+j) =
            mid ((selectorLowPrivateBuffers rsrc rdst M).1+j)) ∧
          ∀ i < fr, Outside src (4^M) i → Outside dst (4^M) i →
            Outside powers M i → out i = mid i)) :
    Meets lim P entry d
      [context,base,((4^k*3^k : ℕ) : ℤ),((2^M*stride : ℕ) : ℤ),jobs,output,jobCount] μ
      (((∑ a ∈ Finset.range (4^k*3^k), (selectorLowPrivateRouteDriverTime M+
        selectorLowPrivateChannelTime M (fuel a) (2^M*stride)+55+155))+5)+
        selectorLowSharedRootJobsTime jobCount gatherFuel+40)
      (fun _ out => (∀ j < jobCount, out (output+j) = value j) ∧
        SelectorLowSharedRootsLoaded right raw opposite base stride out ∧
        ∀ z, keep z → out z = μ z) := by
  have hCountPos : 0 < 4^k*3^k := by positivity
  have hWidthPos : 0 < 2^M*stride := Nat.mul_pos (by positivity) (by omega)
  have hCountNat : 4^k*3^k ≤ (4^k*3^k)*(2^M*stride) := Nat.le_mul_of_pos_right _ hWidthPos
  have hWidthNat : 2^M*stride ≤ (4^k*3^k)*(2^M*stride) := Nat.le_mul_of_pos_left _ hCountPos
  have hCount : ((4^k*3^k : ℕ) : ℤ) ≤ lim.word := by omega
  have hWidth : ((2^M*stride : ℕ) : ℤ) ≤ lim.word := by omega
  have hRun := selectorLowOuterBlocksBins_meets (d := d+1) (μ := μ) descriptors fuel z keep
    hBins hBlock hRouted hRoute hLayer hChannel hFill hScatter (by omega) hSpace (by omega)
    hCount hWidth hEnd hRows hStride hRSrc hRDst hRSep hSrc hDst hPow hDesc hST hDT hRT
    hKeepRows hFrame hKeepOutput hArgs hWord hAcc hInput
  have hReady := selectorLowSharedRootsLoaded_ofBins_meets right raw opposite z hStride hz hRun
  exact selectorLowSharedRootsBatch_meets right raw opposite value gatherFuel keep he hJobs hJob
    (by omega) hSpace hSmall hJobsFit hOutput hEnd hRootDst hKeepDst hValue hReady hGather

/-- The fixed loader reads exactly the authenticated serialized job row. -/
theorem selectorLowSharedRootJobArgs_of_seg {mem : ℕ → ℤ}
    {context row : ℕ} {args : List ℤ}
    (hLen : args.length = 19) (h : Seg mem (context+19*row) args) :
    selectorLowSharedRootJobArgs mem context row = args := by
  apply List.ext_getElem
  · simp [selectorLowSharedRootJobArgs,hLen]
  · intro i hi hj
    simp only [selectorLowSharedRootJobArgs,List.getElem_map,List.getElem_range]
    exact h i hj

/-- Transport the already verified serialized-gather contract to its
packed batch call arguments. -/
theorem selectorLowSharedRootPackedGather_meets {lim : Limits} {P : Program}
    {d entry context row fuel : ℕ} {mem : ℕ → ℤ} {args : List ℤ}
    {post : ℤ → (ℕ → ℤ) → Prop}
    (hLen : args.length = 19) (hRow : Seg mem (context+19*row) args)
    (hGather : Meets lim P entry d args mem fuel post) :
    Meets lim P entry d (selectorLowSharedRootJobArgs mem context row) mem fuel post := by
  rwa [selectorLowSharedRootJobArgs_of_seg hLen hRow]

end APSPResearch

end

/-! ### merged from `SelectorLowSeedArithmetic` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

private def seedRow : Expr := v 0 +' k 4 *' v 4
private def seedAnchorA : Expr := M (seedRow +' k 2)
private def seedAnchorB : Expr := M (seedRow +' k 3)

/-- ABI `[src,dim,channelFactor]`. Accumulate the sign of the selected
slot bits directly from the serialized group anchors. -/
def selectorLowWeightSeedBody : Stmt :=
  .set 3 (v 2) ;;
  .for 4 (v 1)
    (.set 3 (v 3 *' (k 1 -' k 2 *' M (seedRow +' k 1) *'
      (seedAnchorA +' seedAnchorB -' seedAnchorA *' seedAnchorB)))) ;;
  .set 0 (v 3)

def selectorLowWeightSeedSign (f : Bool × Bool × Bool × Bool) : ℤ :=
  if f.2.1 && (f.2.2.1 || f.2.2.2) then -1 else 1

theorem selectorLowWeightSeedSign_abs (f : Bool × Bool × Bool × Bool) :
    |selectorLowWeightSeedSign f| = 1 := by
  unfold selectorLowWeightSeedSign
  split <;> decide

theorem selectorLowWeightSeed_meets {lim : Limits} {P : Program}
    {d entry src dim : ℕ} {channelFactor : ℤ} {μ : ℕ → ℤ}
    (anchor : ℕ → Bool × Bool × Bool × Bool)
    (he : P[entry]? = some selectorLowWeightSeedBody)
    (hSrc : src+4*dim ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSmall : (4 : ℤ) ≤ lim.word) (hFactor : |channelFactor| ≤ lim.word)
    (hData : ∀ i < dim, Seg μ (src+4*i) (selectorLowCoordinateFourBits (anchor i))) :
    Meets lim P entry d [src,dim,channelFactor] μ (90*dim+25)
      (fun ret out =>
        ret = channelFactor * ∏ i ∈ Finset.range dim, selectorLowWeightSeedSign (anchor i) ∧
        out = μ) := by
  let acc (i : ℕ) := channelFactor * ∏ j ∈ Finset.range i, selectorLowWeightSeedSign (anchor j)
  have hAcc (i : ℕ) : |acc i| ≤ lim.word := by
    have h : |∏ j ∈ Finset.range i, selectorLowWeightSeedSign (anchor j)| = 1 := by
      rw [Finset.abs_prod]
      simp [selectorLowWeightSeedSign_abs]
    simpa [acc,abs_mul,h] using hFactor
  have hDim : (dim : ℤ) ≤ lim.word := by omega
  let args (j : ℕ) : List ℤ := [src,dim,channelFactor,acc j,j]
  let Inv (j : ℕ) (σ : State) := σ = ⟨frame (args j),μ⟩
  apply Meets.of_body he
  unfold selectorLowWeightSeedBody seedAnchorA seedAnchorB seedRow
  light_set channelFactor using hFactor
  refine Ends.pieceThen (T₁ := 90*dim+10)
    (Ends.for (Q := Inv dim) Inv dim 80 ?_ ?_ ?_ ?_ hDim ?_) ?_ ?_
  · change (⟨Function.update (frame (setLocal [↑src,↑dim,channelFactor] 3 channelFactor))
      4 0,μ⟩ : State) = ⟨frame (args 0),μ⟩
    rw [update_frame_setLocal]
    simp [args,acc,setLocal]
  · intro i σ hi _ hInv
    change σ = _ at hInv
    subst σ
    let f := anchor i
    have hAddr (j : ℤ) (hj : 0 ≤ j) : ((src : ℤ)+4*(i : ℤ)+j).toNat = src+4*i+j.toNat := by omega
    have hSlot : μ (src+4*i+1) = selectorLowCoordinateBit f.2.1 := hData i hi 1 (by change 1 < 4; decide)
    have hA : μ (src+4*i+2) = selectorLowCoordinateBit f.2.2.1 := hData i hi 2 (by change 2 < 4; decide)
    have hB : μ (src+4*i+3) = selectorLowCoordinateBit f.2.2.2 := hData i hi 3 (by change 3 < 4; decide)
    have hStep : acc (i+1) = acc i * selectorLowWeightSeedSign f := by
      simp only [acc,Finset.prod_range_succ,mul_assoc,f]
    have ⟨hNowLo,hNowHi⟩ := abs_le.mp (hAcc i)
    have ⟨hNextLo,hNextHi⟩ := abs_le.mp (hAcc (i+1))
    have hIndex : (⟨frame (args i),μ⟩ : State).loc 4 = (i : ℤ) := by simp [args,frame]
    refine Ends.setTo (acc (i+1)) ?_ ?_ (by light_time)
    · refine ⟨rfl,?_⟩
      simp [Inv,args,update_frame_setLocal,setLocal]
    · generalize hf : f = bits at hSlot hA hB hStep
      rcases bits with ⟨inside,slot,a,b⟩
      cases slot <;> cases a <;> cases b <;>
        light_side [args,hIndex,hStep,selectorLowWeightSeedSign,selectorLowCoordinateBit,
          hAddr _ (by decide : (0 : ℤ) ≤ 1),hAddr _ (by decide : (0 : ℤ) ≤ 2),
          hAddr _ (by decide : (0 : ℤ) ≤ 3),hSlot,hA,hB]
  · intro σ _
    simp [Inv]
  · intro j σ _ _ h
    change σ = _ at h
    subst σ
    light_side [args]
  · simp only [Expr.cost]
    omega
  · intro σ h
    change σ = _ at h
    subst σ
    have hFinal := hAcc dim
    exact Ends.setTo (acc dim) ⟨rfl,rfl⟩ (by light_side [args]) (by light_time)
  · light_time

/-- The packed-row sign is the sign in the stored-window expansion. -/
theorem selectorLowWeightSeedSign_prod {k : ℕ}
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside] (cap : ℕ)
    (group : LowWindowMixedGroup inside) (slot : LowWindowCoordinate {i // inside i} cap)
    (order : Fin (k+k) ≃ Fin k ⊕ Fin k) :
    (∏ i : Fin (k+k), selectorLowWeightSeedSign
      (selectorLowCoordinateWindowSource inside cap group slot (order i))) =
      ∏ i ∈ slot.val, if group.1 i then (-1 : ℤ) else 1 := by
  classical
  let f := fun i => selectorLowWeightSeedSign
    (selectorLowCoordinateWindowSource inside cap group slot i)
  change ∏ i, f (order i) = _
  rw [Equiv.prod_comp order, ← Equiv.prod_comp (Equiv.sumCompl inside) f, Fintype.prod_sum_type]
  have hIn (i : {i // inside i}) :
      f i.val = if i ∈ slot.val then (if group.1 i then -1 else 1) else 1 := by
    rcases i with ⟨i,hi⟩
    by_cases hs : (⟨i,hi⟩ : {i // inside i}) ∈ slot.val <;>
      cases i <;> simp [f,selectorLowWeightSeedSign,selectorLowCoordinateWindowSource,
        lowWindowMixedGroupAnchor,lowWindowSplit,hi,hs]
  have hOut (i : {i // ¬inside i}) : f i.val = 1 := by
    simp [f,selectorLowWeightSeedSign,selectorLowCoordinateWindowSource,i.property]
  simp only [Equiv.sumCompl_apply_inl,Equiv.sumCompl_apply_inr,hIn,hOut,Finset.prod_const_one,mul_one]
  rw [← Finset.prod_filter]
  simp

theorem selectorLowWindowWeightSeed_meets {lim : Limits} {P : Program}
    {d entry src k : ℕ} {channelFactor : ℤ} {μ : ℕ → ℤ}
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside] (cap : ℕ)
    (group : LowWindowMixedGroup inside) (slot : LowWindowCoordinate {i // inside i} cap)
    (he : P[entry]? = some selectorLowWeightSeedBody)
    (hSrc : src+4*(k+k) ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSmall : (4 : ℤ) ≤ lim.word) (hFactor : |channelFactor| ≤ lim.word)
    (hData : ∀ i : Fin (k+k), Seg μ (src+4*i.val)
      (selectorLowCoordinateFourBits (selectorLowCoordinateWindowSource inside cap group slot
        (finSumFinEquiv.symm i)))) :
    Meets lim P entry d [src,((k+k : ℕ) : ℤ),channelFactor] μ (90*(k+k)+25)
      (fun ret out => ret = (∏ i ∈ slot.val, if group.1 i then (-1 : ℤ) else 1)*channelFactor ∧
        out = μ) := by
  let f (i : ℕ) := if h : i < k+k then
    selectorLowCoordinateWindowSource inside cap group slot (finSumFinEquiv.symm ⟨i,h⟩)
    else (false,false,false,false)
  have hRead (i : ℕ) (hi : i < k+k) :
      Seg μ (src+4*i) (selectorLowCoordinateFourBits (f i)) := by
    simpa only [f,dif_pos hi] using hData ⟨i,hi⟩
  refine (selectorLowWeightSeed_meets f he hSrc hSpace hSmall hFactor hRead).mono le_rfl ?_
  intro ret out ⟨hRet,hOut⟩
  refine ⟨?_,hOut⟩
  rw [hRet, ← Fin.prod_univ_eq_prod_range, mul_comm]
  apply congrArg (· * channelFactor)
  rw [← selectorLowWeightSeedSign_prod inside cap group slot finSumFinEquiv.symm]
  apply Finset.prod_congr rfl
  intro i _
  simp only [f,dif_pos i.isLt]

/-- ABI `[channelRank,stride,degree]`. Compute the offset shared by
all terms of one coefficient request. -/
def selectorLowRankSeedBody : Stmt :=
  .set 0 (v 0 *' v 1 +' v 2)

theorem selectorLowRankSeed_meets {lim : Limits} {P : Program}
    {d entry channelRank stride degree : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some selectorLowRankSeedBody)
    (_hRank : (channelRank : ℤ) ≤ lim.word) (_hStride : (stride : ℤ) ≤ lim.word)
    (hSeed : ((channelRank*stride+degree : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P entry d [channelRank,stride,degree] μ 10
      (fun ret out => ret = ((channelRank*stride+degree : ℕ) : ℤ) ∧ out = μ) := by
  have hDegree : (degree : ℤ) ≤ lim.word := by omega
  have hMul : (channelRank : ℤ)*stride ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorLowRankSeedBody
  refine Ends.setTo ((channelRank*stride+degree : ℕ) : ℤ) ⟨rfl,rfl⟩
    (by light_side [Nat.cast_add,Nat.cast_mul,hMul,hDegree]) (by light_time)

/-- The physical channel block bounds the rank seed and its operands.
The selected channel factor also fits in one block-width word. -/
theorem selectorLowSharedDerivedSeeds_fit {M stride degree : ℕ} {lim : Limits}
    (right : Bool) (channel : Finset (LowRunSite M))
    (hDegree : degree < stride) (hWidth : ((2^M*stride : ℕ) : ℤ) ≤ lim.word) :
    let normalRare := fun i : Fin M => decide ((if right then Sum.inr i else Sum.inl i) ∈ channel)
    let channelRank := (selectorLowPrivateChannelRank normalRare).val
    let factor := (2 : ℤ)^((Finset.univ : Finset (Fin M)).filter
      (fun i => (if right then Sum.inl i else Sum.inr i) ∉ channel)).card
    |factor| ≤ lim.word ∧ (channelRank : ℤ) ≤ lim.word ∧ (stride : ℤ) ≤ lim.word ∧
      ((channelRank*stride+degree : ℕ) : ℤ) ≤ lim.word := by
  intro normalRare channelRank factor
  have hRank : channelRank < 2^M := (selectorLowPrivateChannelRank normalRare).isLt
  have hSeed := Nat.mul_le_mul_right stride hRank
  rw [Nat.succ_mul] at hSeed
  have hRankFit : 2^M ≤ (2^M : ℕ)*stride := Nat.le_mul_of_pos_right _ (by omega)
  have hStrideFit : stride ≤ (2^M : ℕ)*stride :=
    Nat.le_mul_of_pos_left _ (by positivity)
  let k := ((Finset.univ : Finset (Fin M)).filter
    (fun i => (if right then Sum.inl i else Sum.inr i) ∉ channel)).card
  have hk : k ≤ M := by
    simpa [k] using (Finset.card_filter_le (s := (Finset.univ : Finset (Fin M)))
      (p := fun i => (if right then Sum.inl i else Sum.inr i) ∉ channel))
  have hFactorFit := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hk
  have hPositive : 0 ≤ factor := by dsimp [factor]; positivity
  rw [abs_of_nonneg hPositive]
  change (2 : ℤ)^k ≤ lim.word ∧ _
  have hFactorBound : (2 : ℤ)^k ≤ ((2^M : ℕ) : ℤ) := by exact_mod_cast hFactorFit
  exact ⟨by omega,by omega,by omega,by omega⟩

/-- Compute both seed values from a serialized request before calling the
window gather. The final four inputs describe the selected channel and degree. -/
def selectorLowDerivedSeedGatherBody (pRank pWeight pGather : ℕ) : Stmt :=
  .call pRank [v 15,v 16,v 17] 19 ;;
  .call pWeight [v 0,k 2 *' v 3,v 18] 20 ;;
  .call pGather [v 0,v 1,v 2,v 3,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,
    v 19,v 12,v 13,v 14,v 20] 0

theorem selectorLowDerivedSeedGather_meets {lim : Limits} {P : Program}
    {d entry pRank pWeight pGather src flags fields k scratch ranks localWeights descriptors
      rankA weightA rankB weightB liveWeight base volume channelRank stride degree
      gatherTime : ℕ} {channelFactor : ℤ} {μ : ℕ → ℤ} {post : ℤ → (ℕ → ℤ) → Prop}
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside] (cap : ℕ)
    (group : LowWindowMixedGroup inside) (slot : LowWindowCoordinate {i // inside i} cap)
    (he : P[entry]? = some (selectorLowDerivedSeedGatherBody pRank pWeight pGather))
    (hRank : P[pRank]? = some selectorLowRankSeedBody)
    (hWeight : P[pWeight]? = some selectorLowWeightSeedBody)
    (hDepth : d < lim.depth)
    (hSrc : src+4*(k+k) ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSmall : (4 : ℤ) ≤ lim.word) (hFactor : |channelFactor| ≤ lim.word)
    (hChannelRank : (channelRank : ℤ) ≤ lim.word) (hStride : (stride : ℤ) ≤ lim.word)
    (hSeed : ((channelRank*stride+degree : ℕ) : ℤ) ≤ lim.word)
    (hData : ∀ i : Fin (k+k), Seg μ (src+4*i.val)
      (selectorLowCoordinateFourBits (selectorLowCoordinateWindowSource inside cap group slot
        (finSumFinEquiv.symm i)))) :
    let seed := channelRank*stride+degree
    let scale := (∏ i ∈ slot.val, if group.1 i then (-1 : ℤ) else 1)*channelFactor
    Meets lim P pGather (d+1)
      [src,flags,fields,k,k,scratch,ranks,localWeights,descriptors,rankA,weightA,rankB,weightB,
        seed,liveWeight,base,volume,scale] μ gatherTime post →
    Meets lim P entry d
      [src,flags,fields,k,scratch,ranks,localWeights,descriptors,rankA,weightA,rankB,weightB,
        liveWeight,base,volume,channelRank,stride,degree,channelFactor]
      μ (90*(k+k)+gatherTime+100) post := by
  intro seed scale hGather
  have hR := selectorLowRankSeed_meets (d := d+1) (μ := μ) hRank hChannelRank hStride hSeed
  have hW := selectorLowWindowWeightSeed_meets (d := d+1) inside cap group slot
    hWeight hSrc hSpace hSmall hFactor hData
  have hDim : (2 : ℤ)*k ≤ lim.word := by omega
  have hDimEq : ((k+k : ℕ) : ℤ) = 2*(k : ℤ) := by omega
  apply Meets.of_body he
  unfold selectorLowDerivedSeedGatherBody
  refine Ends.callToThen hR ?_ (by light_side) hDepth (by light_time)
  rintro ret mid ⟨hRet,rfl⟩
  subst ret
  refine Ends.callToThen hW ?_ (by light_side [hDimEq]) hDepth (by light_time)
  rintro ret mid ⟨hRet,rfl⟩
  subst ret
  exact Ends.callTo hGather (fun _ _ h => h) (by light_side) hDepth (by light_time)

end APSPResearch

end

/-! ### merged from `SelectorLowSupportCountRAM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Multiply the first word of each compact support record. The empty
schedule has one term. ABI `[descriptors,dim]`. -/
def selectorLowSupportCountBody : Stmt :=
  .set 2 (k 1) ;;
  .for 3 (v 1) (.set 2 (v 2 *' M (v 0 +' k 3 *' v 3))) ;;
  .set 0 (v 2)

def selectorLowSupportCountTime (dim : ℕ) : ℕ := 25*dim+25

theorem selectorLowSupportCount_meets {lim : Limits} {P : Program}
    {d entry descriptors dim : ℕ} {μ : ℕ → ℤ} (count : ℕ → ℕ)
    (he : P[entry]? = some selectorLowSupportCountBody)
    (hAddr : descriptors+3*dim ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (3 : ℤ) ≤ lim.word)
    (hRead : ∀ i < dim, μ (descriptors+3*i) = (count i : ℤ))
    (hCount : ∀ i < dim, (count i : ℤ) ≤ lim.word)
    (hProd : ∀ j ≤ dim, ((∏ i ∈ Finset.range j, count i : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P entry d [descriptors,dim] μ (selectorLowSupportCountTime dim)
      (fun ret out => ret = ((∏ i ∈ Finset.range dim, count i : ℕ) : ℤ) ∧ out = μ) := by
  let prod (j : ℕ) := ∏ i ∈ Finset.range j, count i
  let args (j : ℕ) : List ℤ := [descriptors,dim,prod j,j]
  let Inv (j : ℕ) (σ : State) := σ = ⟨frame (args j),μ⟩
  have hDim : (dim : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorLowSupportCountBody selectorLowSupportCountTime
  light_set (1 : ℤ)
  refine Ends.pieceThen (T₁ := 25*dim+10)
    (Ends.for (Q := Inv dim) Inv dim 15 ?_ ?_ ?_ ?_ hDim ?_) ?_ ?_
  · change (⟨Function.update (frame [↑descriptors,↑dim,1]) 3 0,μ⟩ : State) =
      ⟨frame (args 0),μ⟩
    rw [update_frame_setLocal]
    simp [args,prod,setLocal]
  · intro j σ hj _ hInv
    change σ = _ at hInv
    subst σ
    have hLoad := hRead j hj
    have hBound := hCount j hj
    have hAddress : ((descriptors : ℤ)+3*(j : ℤ)).toNat = descriptors+3*j := by omega
    have hCurrent := hProd j hj.le
    have hNext := hProd (j+1) (by omega)
    have hStep : prod (j+1) = prod j*count j := Finset.prod_range_succ count j
    have hCastStep : (prod (j+1) : ℤ) = (prod j : ℤ)*(count j : ℤ) := by exact_mod_cast hStep
    have hFit : (prod j : ℤ)*(count j : ℤ) ≤ lim.word := by
      rw [← hCastStep]
      exact hNext
    have hPos : 0 ≤ (prod j : ℤ)*(count j : ℤ) := by positivity
    refine Ends.setTo (prod (j+1) : ℤ) ?_ (by light_side [args,hAddress,hLoad,hCastStep]) (by light_time)
    refine ⟨rfl,?_⟩
    simp [Inv,args,update_frame_setLocal,setLocal]
  · intro σ _
    simp [Inv]
  · intro j σ hj _ hInv
    change σ = _ at hInv
    subst σ
    light_side [args]
  · simp only [Expr.cost]
    omega
  · intro σ h
    change σ = _ at h
    subst σ
    have hFinal := hProd dim le_rfl
    exact Ends.setTo (prod dim : ℤ) ⟨rfl,rfl⟩ (by light_side [args]) (by light_time)
  · light_time

theorem selectorLowSupportCount_nonzero_prefix_le (count : ℕ → ℕ) {dim j : ℕ}
    (hj : j ≤ dim) (hPositive : ∀ i < dim, 0 < count i) :
    (∏ i ∈ Finset.range j, count i) ≤ ∏ i ∈ Finset.range dim, count i := by
  induction dim with
  | zero =>
    have : j=0 := by omega
    subst j
    exact le_rfl
  | succ dim ih =>
    by_cases h : j ≤ dim
    · refine (ih h (fun i hi => hPositive i (by omega))).trans ?_
      rw [Finset.prod_range_succ]
      have hp := hPositive dim (Nat.lt_succ_self _)
      simpa using Nat.mul_le_mul_left (∏ i ∈ Finset.range dim, count i) hp
    · have : j=dim+1 := by omega
      subst j
      exact le_rfl

/-- The compact rows built by the scheduler expose the needed first words. -/
theorem selectorLowSupportCount_records_meets {lim : Limits} {P : Program}
    {d entry descriptors dim : ℕ} {μ : ℕ → ℤ}
    (kind : ℕ → SelectorLowLocalRow) (a b : ℕ → Bool)
    (stride rankPtr weightPtr : ℕ → ℕ)
    (he : P[entry]? = some selectorLowSupportCountBody)
    (hAddr : descriptors+3*dim ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (4 : ℤ) ≤ lim.word)
    (hRows : ∀ i < dim, selectorLowSupportRecordLoaded (kind i) (a i) (b i) (stride i)
      (rankPtr i) (weightPtr i) (descriptors+3*i) μ) :
    let count := fun i =>
      let words := selectorLowLocalRowWords (kind i) (a i) (b i)
      selectorLowLocalSupportCount (fun j => words[j]?.getD 0) words.length
    ((∏ i ∈ Finset.range dim, count i : ℕ) : ℤ) ≤ lim.word →
    Meets lim P entry d [descriptors,dim] μ (selectorLowSupportCountTime dim)
      (fun ret out => ret = ((∏ i ∈ Finset.range dim, count i : ℕ) : ℤ) ∧ out = μ) := by
  intro count hWord
  have hPositive (i : ℕ) : 0 < count i := by
    dsimp only [count]
    cases kind i <;> cases a i <;> cases b i <;> decide
  refine selectorLowSupportCount_meets count he hAddr hSpace (by omega) ?_ ?_ ?_
  · intro i hi
    exact (selectorLowSupportRecordLoaded_read (hRows i hi)).1
  · intro i hi
    have hle := selectorLowLocalSupportCount_le
      (fun j => (selectorLowLocalRowWords (kind i) (a i) (b i))[j]?.getD 0)
      (selectorLowLocalRowWords (kind i) (a i) (b i)).length
    have h4 := selectorLowLocalRowWords_length_le (kind i) (a i) (b i)
    change count i ≤ _ at hle
    omega
  · intro j hj
    exact (Nat.cast_le.mpr (selectorLowSupportCount_nonzero_prefix_le count hj
      (fun i _ => hPositive i))).trans hWord

end APSPResearch

end

/-! ### merged from `SelectorLowCountedSupportGather` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Build compact support records, count their Cartesian product, then
initialize the seed and evaluate the sparse gather. The term count is a
return value from the count pass, so it has no caller argument. -/
def selectorLowCountedSupportGatherBody (pRecords pCount pSeed pGather : ℕ) : Stmt :=
  .call pRecords [v 0,v 1,v 2,v 3,v 4,v 5] 15 ;;
  .call pCount [v 5,v 0] 14 ;;
  .call pSeed [v 6,v 7,v 10,v 13] 15 ;;
  .call pGather [v 6,v 7,v 8,v 9,v 0,v 5,v 15,v 14,v 11,v 12] 0

def selectorLowCountedSupportGatherTime (dim recordTime gatherTime : ℕ) : ℕ :=
  recordTime+selectorLowSupportCountTime dim+gatherTime+90

theorem selectorLowCountedSupportGather_meets
    {lim : Limits} {P : Program}
    {d entry pRecords pCount pSeed pGather dim input scratch ranks weights descriptors
      rankA weightA rankB weightB seed liveWeight base recordTime gatherTime : ℕ}
    {μ : ℕ → ℤ} {scale : ℤ} (kind : ℕ → SelectorLowLocalRow) (a b : ℕ → Bool) (stride : ℕ → ℕ)
    (keep : ℕ → Prop) (value : ℤ)
    (he : P[entry]? = some (selectorLowCountedSupportGatherBody pRecords pCount pSeed pGather))
    (hCount : P[pCount]? = some selectorLowSupportCountBody)
    (hSeed : P[pSeed]? = some selectorLowScheduleSeedBody)
    (hDepth : d < lim.depth) (hSeedRank : rankA < lim.space) (hSeedWeight : weightA < lim.space)
    (hSeedSep : rankA ≠ weightA) (hSeedWord : (seed : ℤ) ≤ lim.word)
    (hScale : |scale| ≤ lim.word) (hSmall : (4 : ℤ) ≤ lim.word)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hDescriptors : descriptors+3*dim ≤ lim.space)
    (hSeedKeep : ∀ z, keep z → z ≠ rankA ∧ z ≠ weightA)
    (hRecords : Meets lim P pRecords (d+1) [dim,input,scratch,ranks,weights,descriptors]
      μ recordTime (fun _ mid =>
        (∀ i < dim, selectorLowSupportRecordLoaded (kind i) (a i) (b i)
          (stride i) (ranks+4*i) (weights+4*i) (descriptors+3*i) mid) ∧
        ∀ z, keep z → mid z = μ z)) :
    let choices := fun i =>
      let words := selectorLowLocalRowWords (kind i) (a i) (b i)
      selectorLowLocalSupportCount (fun j => words[j]?.getD 0) words.length
    let terms := selectorLowProductCount choices dim
    (terms : ℤ) ≤ lim.word →
    (∀ mid seeded,
      (∀ i < dim, selectorLowSupportRecordLoaded (kind i) (a i) (b i)
        (stride i) (ranks+4*i) (weights+4*i) (descriptors+3*i) mid) →
      (∀ z, keep z → mid z = μ z) →
      seeded rankA = (seed : ℤ) → seeded weightA = scale →
      (∀ z, z ≠ rankA → z ≠ weightA → seeded z = mid z) →
      Meets lim P pGather (d+1)
        [rankA,weightA,rankB,weightB,dim,descriptors,1,terms,liveWeight,base]
        seeded gatherTime (fun ret out => ret = value ∧ ∀ z, keep z → out z = seeded z)) →
    Meets lim P entry d
      [dim,input,scratch,ranks,weights,descriptors,rankA,weightA,rankB,weightB,
        seed,liveWeight,base,scale] μ (selectorLowCountedSupportGatherTime dim recordTime gatherTime)
      (fun ret out => ret = value ∧ ∀ z, keep z → out z = μ z) := by
  intro choices terms hTerms hGather
  have hTermsEq : terms = ∏ i ∈ Finset.range dim, choices i :=
    selectorLowProductCount_eq choices dim
  apply Meets.of_body he
  unfold selectorLowCountedSupportGatherBody selectorLowCountedSupportGatherTime
  refine Ends.callToThen hRecords ?_ (by light_side) hDepth (by light_time)
  intro ret mid ⟨hLoaded,hKeep⟩
  have hSize := selectorLowSupportCount_records_meets (d := d+1) (μ := mid)
    kind a b stride (fun i => ranks+4*i) (fun i => weights+4*i)
    hCount hDescriptors hSpace hSmall hLoaded
    (by simpa [hTermsEq,choices] using hTerms)
  refine Ends.callToThen hSize ?_ (by light_side) hDepth (by light_time)
  intro retCount counted hCounted
  obtain ⟨hRetCount,hCountNoWrites⟩ := hCounted
  subst counted
  have hRet : retCount = (terms : ℤ) := by simpa [hTermsEq,choices] using hRetCount
  have hInit := selectorLowScheduleSeed_meets (d := d+1) (μ := mid)
    hSeed hSeedRank hSeedWeight hSeedSep hSeedWord hScale (by omega)
  refine Ends.callToThen hInit ?_ (by light_side) hDepth (by light_time)
  rintro _ seeded ⟨rfl,hRank,hWeight,hSeedFrame⟩
  refine Ends.callTo (hGather mid seeded hLoaded hKeep hRank hWeight hSeedFrame) ?_
    (by light_side [hRet]) hDepth (by light_time)
  intro result out ⟨hValue,hFrame⟩
  exact ⟨hValue,fun z hz => (hFrame z hz).trans
    ((hSeedFrame z (hSeedKeep z hz).1 (hSeedKeep z hz).2).trans (hKeep z hz))⟩

end APSPResearch

end

/-! ### merged from `SelectorLowCanonicalCountedGather` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Polynomial

/-- Execute the concrete support-record producer, initialize the empty
word seeds, and evaluate the canonical sparse gather. -/
theorem selectorLowCanonicalCountedSupportGather_meets {lim : Limits} {P : Program}
    {d entry pSchedule pGather rankA weightA rankB weightB descriptors
      base stride pLayer pExtend pMain pRecords pCount pSeed pDispatch pIN pIO pON pOO pCompact
      input scratch ranks localWeights : ℕ} {μ : ℕ → ℤ}
    (keep : ℕ → Prop)
    {M k : ℕ} (right : Bool) (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside]
    (cap degree : ℕ) (group : LowWindowMixedGroup inside)
    (slot : LowWindowCoordinate {i // inside i} cap)
    (order : Fin (k+k) ≃ Fin k ⊕ Fin k)
    (channel : Finset (LowRunSite M)) (raw : AlignedRawHalf M k → ℤ)
    (pBuild pRow : SelectorLowLocalRow → ℕ)
    (hMain : P[pMain]? = some (selectorLowCountedSupportGatherBody pRecords pCount pSeed entry))
    (hCountBody : P[pCount]? = some selectorLowSupportCountBody)
    (hSeedBody : P[pSeed]? = some selectorLowScheduleSeedBody)
    (hRecordsBody : P[pRecords]? = some (selectorLowSupportWindowBody pDispatch))
    (hDispatch : P[pDispatch]? = some (selectorLowSupportDispatchBody pIN pIO pON pOO))
    (hRecord : ∀ t, P[(match t with
      | .insideNormal => pIN | .insideOpposite => pIO
      | .outsideNormal => pON | .outsideOpposite => pOO)]? =
        some (selectorLowLocalSupportRecordBody (pBuild t)))
    (hBuild : ∀ t, P[pBuild t]? = some (selectorLowLocalSupportBuildBody (pRow t) pCompact))
    (hRow : ∀ t, P[pRow t]? = some (selectorLowLocalRowBody t))
    (hCompact : P[pCompact]? = some selectorLowLocalSupportBody)
    (he : P[entry]? = some (selectorLowSparseGatherBody pSchedule pGather))
    (hGather : P[pGather]? = some selectorLowWeightedGatherBody)
    (hSchedule : P[pSchedule]? = some (selectorLowSparseScheduleBody pLayer))
    (hLayer : P[pLayer]? = some (selectorLowSparseLayerBody pExtend))
    (hExtend : P[pExtend]? = some selectorLowSparseExtendBody)
    (hDepth : d+4 < lim.depth) (hSmall : (5 : ℤ) ≤ lim.word)
    (hDim : ((k+k : ℕ) : ℤ) ≤ lim.word) (hDescriptors : descriptors+3*(k+k) ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hBase : base+(4^k*3^k)*(2^M*stride) ≤ lim.space) (hDegree : degree < stride) :
    let dim := k+k
    let row := fun i => if hi : i < dim then selectorLowOuterRow inside cap group slot
      (order ⟨i,hi⟩) else (.insideNormal,false,false)
    let kind := fun i => (row i).1
    let a := fun i => (row i).2.1
    let b := fun i => (row i).2.2
    let protect := fun z => keep z ∨ ¬ Outside ranks (4*dim) z ∨
      ¬ Outside localWeights (4*dim) z ∨ ¬ Outside descriptors (3*dim) z
    let deltaPtr := fun i => ranks+4*i
    let factorPtr := fun i => localWeights+4*i
    let words := selectorLowOuterScheduleWords order inside cap group slot
    let rare := fun i : Fin M => decide ((if right then Sum.inr i else Sum.inl i) ∈ channel)
    let factor := (2 : ℤ)^((Finset.univ : Finset (Fin M)).filter
      (fun i => (if right then Sum.inl i else Sum.inr i) ∉ channel)).card
    let w := fun i j => (words i)[j]?.getD 0
    let choices := fun i => selectorLowLocalSupportCount (w i) (words i).length
    let count := selectorLowProductCount choices
    let digit := fun i q => if h : q < choices i then
      ((selectorLowLocalSupportEquiv (w i) (words i).length).symm ⟨q,h⟩).val.val else 0
    let place := fun i => if hi : i < dim then selectorLowOuterWordPlace (order ⟨i,hi⟩)*(2^M*stride) else 0
    let delta := fun i q => if hi : i < dim then digit i q *
      (selectorLowOuterWordPlace (order ⟨i,hi⟩)*(2^M*stride)) else 0
    let localFactor := fun i q => w i (digit i q)
    let seed := (selectorLowPrivateChannelRank rare).val*stride+degree
    let scale := (∏ i ∈ slot.val, if group.1 i then -1 else 1)*factor
    let indices := selectorLowProductIndices choices delta seed
    let weights := selectorLowProductWeights choices localFactor scale
    let terms := selectorLowProductCount choices dim
    let job := selectorLowOuterScheduleJob order inside cap group slot
    let offset := fun outer => selectorLowRootWindowOffset stride (selectorLowOuterWordRank outer).val rare degree
    let rank := fun j => if h : j < terms then offset ((lowWindowSplit inside).symm (job ⟨j,h⟩)) else 0
    let weight := fun j => if h : j < terms then
      selectorLowRootWindowWeight inside cap group slot (job ⟨j,h⟩)*factor else 0
    ((selectorLowPrivateBuffers rankA rankB dim).1+terms ≤ lim.space) →
    ((selectorLowPrivateBuffers weightA weightB dim).1+terms ≤ lim.space) →
    (∀ outer, (lowRunChannelRoot right raw channel outer).coeff degree = factor * μ (base+offset outer)) →
    (∀ outer, keep (base+offset outer)) →
    (∀ j < terms, |weight j| ≤ lim.word ∧ |μ (base+rank j)| ≤ lim.word) →
    ((∑ j ∈ Finset.range terms, |weight j*μ (base+rank j)|) ≤ lim.word) →
    (∀ i ≤ dim, (count i : ℤ) ≤ lim.word) →
    (∀ i < dim, (choices i : ℤ) ≤ lim.word) →
    input+5*dim ≤ lim.space → scratch+4 ≤ lim.space →
    ranks+4*dim ≤ lim.space → localWeights+4*dim ≤ lim.space →
    Apart ranks (4*dim) localWeights (4*dim) →
    Apart scratch 4 ranks (4*dim) → Apart scratch 4 localWeights (4*dim) →
    Apart scratch 4 descriptors (3*dim) →
    Apart descriptors (3*dim) ranks (4*dim) →
    Apart descriptors (3*dim) localWeights (4*dim) →
    (∀ i < dim, ∀ j < 5, μ (input+5*i+j) =
      selectorLowSupportRowField (kind i) (a i) (b i) (place i) j) →
    (∀ i < dim, ∀ j < 5, keep (input+5*i+j)) →
    (∀ z, keep z → Outside ranks (4*dim) z ∧ Outside localWeights (4*dim) z ∧
      Outside descriptors (3*dim) z) →
    (∀ z, keep z → Outside scratch 4 z) →
    (∀ i < dim, (((selectorLowLocalRowWords (kind i) (a i) (b i)).length*place i : ℕ) : ℤ)
      ≤ lim.word) →
    rankA < lim.space → weightA < lim.space → rankA ≠ weightA →
    (seed : ℤ) ≤ lim.word → |scale| ≤ lim.word →
    (∀ z, protect z → z ≠ rankA ∧ z ≠ weightA) →
    (∀ i ≤ dim,
      (selectorLowPrivateBuffers rankA rankB i).1+count i ≤ lim.space ∧
      (selectorLowPrivateBuffers weightA weightB i).1+count i ≤ lim.space) →
    (∀ i ≤ dim, Apart (selectorLowPrivateBuffers rankA rankB i).1 (count i)
        (selectorLowPrivateBuffers weightA weightB i).1 (count i)) →
    (∀ i < dim, ∀ j < count i,
      let r := selectorLowPrivateBuffers rankA rankB i
      let w := selectorLowPrivateBuffers weightA weightB i
      (Outside r.2 (count (i+1)) (r.1+j) ∧ Outside w.2 (count (i+1)) (r.1+j)) ∧
      (Outside r.2 (count (i+1)) (w.1+j) ∧ Outside w.2 (count (i+1)) (w.1+j))) →
    (∀ i < dim, ∀ z, protect z →
      Outside (selectorLowPrivateBuffers rankA rankB i).2 (count (i+1)) z ∧
        Outside (selectorLowPrivateBuffers weightA weightB i).2 (count (i+1)) z) →
    (∀ i < dim, deltaPtr i+choices i ≤ lim.space ∧ factorPtr i+choices i ≤ lim.space) →
    (∀ i < dim, ∀ a < choices i, ∀ j < count i,
      (indices i j : ℤ)+delta i a ≤ lim.word ∧ |weights i j*localFactor i a| ≤ lim.word) →
    let scheduleTime := (∑ i ∈ Finset.range dim, (choices i*(80*count i+75)+110))+10
    Meets lim P pMain d [dim,input,scratch,ranks,localWeights,descriptors,rankA,weightA,
      rankB,weightB,seed,(selectorLowPrivateBuffers weightA weightB dim).1,base,scale] μ
      (selectorLowCountedSupportGatherTime dim (640*dim+20)
        (scheduleTime+selectorLowWeightedGatherTime terms+35))
      (fun ret out => ret = (lowWindowStoredVector cap group.1
        (lowWindowForward (fun i => lowWindowMixedBasis i.val)
          (lowWindowRestrictedRaw inside
            (fun i => lowWindowMixedWeight (lowWindowMixedGroupAnchor inside group) i.val)
            (lowRunChannelRoot right raw channel))) slot).coeff degree ∧
        ∀ z, keep z → out z = μ z) := by
  intro dim row kind a b protect deltaPtr factorPtr words rare factor w choices count digit place delta
    localFactor seed scale indices weights terms job offset rank weight
    hRank hWeight hPacked hRootKeep hWord hSum hCount hChoices
    hInput hScratch hR hW hSep hSR hSW hSD hDR hDW
    hFields hFieldKeep hProtected hKeepScratch hStride
    hSeedRank hSeedWeight hSeedSep hSeedWord hScale hSeedProtect
    hBuffers hOutSep hInSep hKeepSep hLocal hValues scheduleTime
  have hRecordRun := selectorLowSupportWindowRecords_meets
    (d := d+1) (μ := μ) kind a b place pBuild pRow keep
    hRecordsBody hDispatch hRecord hBuild hRow hCompact (by omega) hSpace hSmall hInput
    hScratch hR hW hDescriptors hSep hSR hSW hSD hDR hDW hFields hFieldKeep
    hProtected hKeepScratch hStride
  have hEq : selectorLowProductCount (fun i => let ws := selectorLowLocalRowWords (kind i) (a i) (b i)
        selectorLowLocalSupportCount (fun j => ws[j]?.getD 0) ws.length) dim = terms := by
    change _ = selectorLowProductCount choices dim
    rw [selectorLowProductCount_eq,selectorLowProductCount_eq]
    apply Finset.prod_congr rfl
    intro i hi
    have hilt : i < dim := Finset.mem_range.mp hi
    simp [words,w,choices,selectorLowOuterScheduleWords,row,kind,a,b,hilt,dim] at *
  let result := (lowWindowStoredVector cap group.1
        (lowWindowForward (fun i => lowWindowMixedBasis i.val)
          (lowWindowRestrictedRaw inside
            (fun i => lowWindowMixedWeight (lowWindowMixedGroupAnchor inside group) i.val)
            (lowRunChannelRoot right raw channel))) slot).coeff degree
  have hMainSpec := selectorLowCountedSupportGather_meets (rankB := rankB) (weightB := weightB)
    (liveWeight := (selectorLowPrivateBuffers weightA weightB dim).1) (base := base)
    (gatherTime := scheduleTime+selectorLowWeightedGatherTime terms+35)
    kind a b place keep result hMain hCountBody hSeedBody
    (by omega) hSeedRank hSeedWeight hSeedSep hSeedWord hScale (by omega) hSpace hDescriptors
    (fun z hz => hSeedProtect z (Or.inl hz)) hRecordRun
  dsimp only at hMainSpec
  rw [hEq] at hMainSpec
  refine hMainSpec (hCount dim le_rfl) ?_
  intro mid seeded hRows hKeep hRankSeed hWeightSeed hSeedFrame
  have hExt (z : ℕ) (hz : keep z) : seeded z = μ z :=
    let h := hSeedProtect z (Or.inl hz)
    (hSeedFrame z h.1 h.2).trans (hKeep z hz)
  have hLive : ∀ j < terms, keep (base+rank j) := by
    intro j hj
    simpa only [rank,dif_pos hj] using
      hRootKeep ((lowWindowSplit inside).symm (job ⟨j,hj⟩))
  have hRows' (i : Fin dim) :
      let r := selectorLowOuterRow inside cap group slot (order i)
      selectorLowSupportRecordLoaded r.1 r.2.1 r.2.2 (place i.val)
        (deltaPtr i.val) (factorPtr i.val) (descriptors+3*i.val) seeded := by
    have hi := i.isLt
    have hLoaded := hRows i.val hi
    have h := SelectorLowSupportRecordLoaded.preserve_seed hLoaded hSeedFrame
      (fun j hj => hSeedProtect _ (Or.inr (Or.inr (Or.inr (by unfold Outside; omega)))))
      (fun j hj => hSeedProtect _ (Or.inr (Or.inl (by unfold Outside; omega))))
      (fun j hj => hSeedProtect _ (Or.inr (Or.inr (Or.inl (by unfold Outside; omega)))))
    simpa only [kind,a,b,row,dif_pos hi,deltaPtr,factorPtr] using h
  have hChoiceSmall (i : ℕ) (hi : i < dim) : choices i ≤ 4 := by
    have hi' : i < k+k := hi
    exact (selectorLowLocalSupportCount_le (w i) (words i).length).trans (by
      simpa only [words,selectorLowOuterScheduleWords,dif_pos hi'] using
        selectorLowLocalRowWords_length_le
          (selectorLowOuterRow inside cap group slot (order ⟨i,hi⟩)).1
          (selectorLowOuterRow inside cap group slot (order ⟨i,hi⟩)).2.1
          (selectorLowOuterRow inside cap group slot (order ⟨i,hi⟩)).2.2)
  have hD (i : ℕ) (hi : i < dim) (j : ℕ) (hj : j < 3) :
      protect (descriptors+3*i+j) := Or.inr (Or.inr (Or.inr (by unfold Outside; omega)))
  have hL (i : ℕ) (hi : i < dim) (j : ℕ) (hj : j < choices i) :
      protect (deltaPtr i+j) ∧ protect (factorPtr i+j) := by
    have hSmall := hChoiceSmall i hi
    exact ⟨Or.inr (Or.inl (by unfold Outside; dsimp [deltaPtr]; omega)),
      Or.inr (Or.inr (Or.inl (by unfold Outside; dsimp [factorPtr]; omega)))⟩
  have hPacked' (outer : LowRunOuterLetters k) :
      (lowRunChannelRoot right raw channel outer).coeff degree =
        factor * seeded (base+offset outer) := by rw [hExt _ (hRootKeep outer)]; exact hPacked outer
  have hWord' (j : ℕ) (hj : j < terms) :
      |weight j| ≤ lim.word ∧ |seeded (base+rank j)| ≤ lim.word := by
    rw [hExt _ (hLive j hj)]
    exact hWord j hj
  have hSum' : (∑ j ∈ Finset.range terms, |weight j*seeded (base+rank j)|) ≤ lim.word := by
    convert hSum using 1
    exact Finset.sum_congr rfl (fun j hj => by rw [hExt _ (hLive j (Finset.mem_range.mp hj))])
  refine (selectorLowCanonicalRecordsGather_meets (d := d+1) (μ := seeded)
    protect right inside cap degree group slot order channel raw deltaPtr factorPtr he hGather
    hSchedule hLayer hExtend (by omega) (by omega) hDim hDescriptors hSpace hBase hDegree
    hRank hWeight hPacked' (fun j hj => Or.inl (hLive j hj)) hWord' hSum'
    hCount hChoices hRows' hD hRankSeed hWeightSeed hBuffers hOutSep hInSep hKeepSep
    hLocal hL hValues).mono le_rfl ?_
  intro ret out h
  exact ⟨h.1,fun z hz => h.2 z (Or.inl hz)⟩

end APSPResearch

end

-- ported by pkg/scripts/port.py

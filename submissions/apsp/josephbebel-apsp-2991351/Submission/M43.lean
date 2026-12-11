import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Prime.Basic
import Submission.M29
import Submission.M32
import Submission.M33
import Submission.M37
import Submission.M4
import Submission.M40
import Submission.M41
import Submission.M6

set_option autoImplicit true
set_option maxHeartbeats 800000

/-! ### merged from `FullFoldLivePrimes` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Interpret the live prefix in the exact order produced by greedy deletion. -/
def fullFoldFinalPayloadState {floor base Q j modulus : ℕ} {mem : ℕ → ℤ}
    (x : Light.Sec3.AEInst) (s len : ℕ)
    (st : PrimeGreedyState (foldedPrimePoolList floor).toFinset base Q j modulus mem) :
    GreedyPayloadState :=
  ⟨modulus, List.ofFn (fun i : Fin (Q-j) => st.live i.val), fullFoldTrialPayload x s len modulus⟩

theorem fullFoldFinalPayloadState_live {floor base Q j modulus : ℕ} {mem : ℕ → ℤ}
    (x : Light.Sec3.AEInst) (s len : ℕ) (hfloor : 0 < floor)
    (st : PrimeGreedyState (foldedPrimePoolList floor).toFinset base Q j modulus mem) :
    let state := fullFoldFinalPayloadState x s len st
    state.remaining.length = Q-j ∧
      Seg mem base (state.remaining.map fun p : ℕ => (p : ℤ)) ∧ state.remaining.Nodup ∧
      (∀ q ∈ state.remaining, q.Prime ∧ floor ≤ q ∧ q < 2*floor) := by
  dsimp [fullFoldFinalPayloadState]
  refine ⟨List.length_ofFn, ?_, ?_, ?_⟩
  · intro i hi
    have hi' : i < Q-j := by simpa only [List.length_map,List.length_ofFn] using hi
    simpa only [List.getElem_map,List.getElem_ofFn] using st.liveRead i hi'
  · apply List.nodup_ofFn.mpr
    intro i k he
    exact Fin.ext (st.liveDistinct i.val i.isLt k.val k.isLt he)
  · intro q hq
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
    have h := (st.liveMem _).mp ⟨i.val,i.isLt,rfl⟩
    exact (mem_foldedPrimePoolList hfloor).mp (List.mem_toFinset.mp (Finset.mem_sdiff.mp h).1)

/-- Run certification directly from the actual live prime prefix. -/
theorem fullFoldPrimeFinish_of_live {P₀ R : Program} {lim : Limits}
    {p pOracle pCert pScan pMin pClassify d dst mins winning cnt top base len s cutoff guard
      protect time : ℕ} {μ : ℕ → ℤ} {To : List ℕ → ℕ} {need : List ℕ → Need}
    (x : Light.Sec3.AEInst) {floor Q j modulus : ℕ}
    (st : PrimeGreedyState (foldedPrimePoolList floor).toFinset base Q j modulus μ)
    (hfloor : 0 < floor) (hlive : 0 < Q-j)
    (hentry : (P₀ ++ R)[p]? = some (primeFinishBody pOracle pCert))
    (hcert : (P₀ ++ R)[pCert]? = some (finalTrialCertBody pScan pClassify))
    (hscan : (P₀ ++ R)[pScan]? = some (trialMinScanBody pOracle pMin))
    (hmin : (P₀ ++ R)[pMin]? = some trialMinUpdateBody)
    (hclass : (P₀ ++ R)[pClassify]? = some trialClassifyBody)
    (horacle : SolvesN oracleTask P₀ pOracle To need)
    (hx : x.Pre μ protect)
    (hdepth : d+2 < lim.depth)
    (hs : 1 ≤ s) (hsN : s ≤ x.n) (hlen : len = (x.n+s-1)/s*(x.n*x.n))
    (hprotect : protect ≤ winning) (hwinning : winning+len ≤ guard)
    (hbase : base+(Q-j) ≤ winning)
    (hguard : guard ≤ mins) (hmins : mins+len ≤ cnt) (hcnt : cnt+len ≤ top)
    (htop : top ≤ lim.space)
    (hinit : ∀ i < len, μ (mins+i) = (s : ℤ))
    (hneedWin : (need [x.n,x.U,s,modulus]).Ok lim top (d+1))
    (hneedTrial : ∀ slot < Q-j, (need [x.n,x.U,s,modulus*st.live slot]).Ok lim top (d+3))
    (htimeWin : To [x.n,x.U,s,modulus] ≤ time)
    (htimeTrial : ∀ slot < Q-j, To [x.n,x.U,s,modulus*st.live slot] ≤ time)
    (hdst : dst+len ≤ lim.space)
    (hsepM : Apart dst len mins len) (hsepC : Apart dst len winning len)
    (hwords : (lim.space : ℤ) ≤ lim.word) (htwo : 2 ≤ lim.word)
    (hproducts : ((((Q-j)+cutoff+1)*(s+1) : ℕ) : ℤ) ≤ lim.word)
    (hcut : cutoff ≤ Q-j) (hGap : 3*x.U < floor^(cutoff+1))
    (htrialWord : (((2*floor)^(j+1) : ℕ) : ℤ) ≤ lim.word) :
    Meets lim (P₀ ++ R) p d [x.n,x.U,x.ab,x.bc,x.ac,s,modulus,mins,cnt,top,len,base,
      ((Q-j : ℕ) : ℤ),dst,winning,cutoff] μ
      (time + (trialMinScanTime (Q-j) len time + trialClassifyTime len + 25) + 60)
      (fun _ out => KeptBut μ out protect dst len ∧ ∀ i : Fin len,
        let c := (certifyGreedyPayload len s cutoff (fullFoldTrialPayload x s len) (fullFoldFinalPayloadState x s len st)).get i
        out (dst+i.val) = trialCertificateCode c ∧
        (c = .yes → 0 < primeIncidenceExactCount x s i.val) ∧
        (c = .no → primeIncidenceExactCount x s i.val = 0) ∧
        (c = .undecided → (Q-j)-cutoff ≤ cutoff*
          (falseWitnesses (fullFoldIncidenceWitnesses x s i.val)
            (fullFoldIncidenceGap x i.val) modulus).card)) := by
  let state := fullFoldFinalPayloadState x s len st
  obtain ⟨hLen,hList,hDistinct,hPrime⟩ := fullFoldFinalPayloadState_live x s len hfloor st
  have hPos : 1 ≤ modulus := by
    rw [st.modulusEq]
    exact Nat.succ_le_of_lt (Finset.prod_pos fun p hp =>
      ((mem_foldedPrimePoolList hfloor).mp
        (List.mem_toFinset.mp (st.selectedSubset hp))).1.pos)
  have hSlot (q : ℕ) (hq : q ∈ state.remaining) : ∃ i < Q-j, st.live i = q := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
    exact ⟨i.val,i.isLt,rfl⟩
  have hWord (q : ℕ) (hq : q ∈ state.remaining) : (modulus : ℤ)*q ≤ lim.word := by
    obtain ⟨i,hi,rfl⟩ := hSlot q hq
    rw [← Nat.cast_mul]
    exact (Int.ofNat_le.mpr (fullFoldGreedyTrialModulus_le hfloor st hi)).trans htrialWord
  have hNE : state.remaining.toFinset.Nonempty :=
    ⟨st.live 0,List.mem_toFinset.mpr (List.mem_ofFn.mpr ⟨⟨0,hlive⟩,rfl⟩)⟩
  change state.remaining.length = Q-j at hLen
  have h := fullFoldPrimeFinish_of_oracle x state hentry hcert hscan hmin hclass horacle hx hdepth
    hs hsN hlen hPos hprotect hwinning hList (by rw [hLen]; exact hbase) hguard hmins hcnt htop hinit
    hWord hneedWin (fun q hq => by obtain ⟨i,hi,rfl⟩ := hSlot q hq; exact hneedTrial i hi)
    htimeWin (fun q hq => by obtain ⟨i,hi,rfl⟩ := hSlot q hq; exact htimeTrial i hi)
    hdst hsepM hsepC hwords htwo (by rw [hLen]; exact hproducts)
    floor hNE hDistinct rfl hfloor hGap (by rw [hLen]; exact hcut)
    (fun q hq => (hPrime q hq).1) (fun q hq => (hPrime q hq).2.1)
  simpa only [hLen,state,fullFoldFinalPayloadState,List.length_ofFn] using h

/-- Execute the greedy loop and certify using the surviving live prefix. -/
theorem fullFoldPrimeStage_of_loop {P₀ R : Program} {lim : Limits}
    {p pLoop pFinish pOracle pCert pScan pMin pClassify d dst mins winning cnt top base len s cutoff guard
      protect time loopTime cntActive gt N blocks marks : ℕ} {μ : ℕ → ℤ} {To : List ℕ → ℕ} {need : List ℕ → Need}
    (x : Light.Sec3.AEInst) {floor Q rounds : ℕ} {rate : ℝ}
    (active : Finset (Fin len))
    (hfloor : 0 < floor) (hlive : rounds < Q)
    (hQword : (Q : ℤ) ≤ lim.word)
    (hentry : (P₀ ++ R)[p]? = some (primeStageBody pLoop pFinish))
    (hfinish : (P₀ ++ R)[pFinish]? = some (primeFinishBody pOracle pCert))
    (hloop : Meets lim (P₀ ++ R) pLoop (d+1)
      [x.n,x.U,x.ab,x.bc,x.ac,s,1,cnt,top,cntActive,gt,N,blocks,base,((Q-1 : ℕ) : ℤ),marks,rounds]
      μ loopTime fun ret mem =>
        ∃ M : ℕ, ret = (M : ℤ) ∧
          Nonempty (PrimeGreedyState (foldedPrimePoolList floor).toFinset base Q rounds M mem) ∧
          ((falseWitnesses (fullFoldActiveWitnesses x s active)
            (fun w => fullFoldIncidenceGap x w.1.val w.2) M).card : ℝ) ≤
            rate^rounds * (falseWitnesses (fullFoldActiveWitnesses x s active)
              (fun w => fullFoldIncidenceGap x w.1.val w.2) 1).card ∧ Kept μ mem protect ∧
          ∀ i < len, mem (mins+i) = (s : ℤ))
    (hcert : (P₀ ++ R)[pCert]? = some (finalTrialCertBody pScan pClassify))
    (hscan : (P₀ ++ R)[pScan]? = some (trialMinScanBody pOracle pMin))
    (hmin : (P₀ ++ R)[pMin]? = some trialMinUpdateBody)
    (hclass : (P₀ ++ R)[pClassify]? = some trialClassifyBody)
    (horacle : SolvesN oracleTask P₀ pOracle To need)
    (hx : x.Pre μ protect)
    (hdepth : d+3 < lim.depth)
    (hs : 1 ≤ s) (hsN : s ≤ x.n) (hlen : len = (x.n+s-1)/s*(x.n*x.n))
    (hprotect : protect ≤ winning) (hwinning : winning+len ≤ guard)
    (hbase : base+(Q-rounds) ≤ winning)
    (hguard : guard ≤ mins) (hmins : mins+len ≤ cnt) (hcnt : cnt+len ≤ top)
    (htop : top ≤ lim.space)
    (hneedWin : ∀ m ≤ (2*floor)^(rounds+1), (need [x.n,x.U,s,m]).Ok lim top (d+2))
    (hneedTrial : ∀ m ≤ (2*floor)^(rounds+1), (need [x.n,x.U,s,m]).Ok lim top (d+4))
    (htime : ∀ m, FullFoldScheduledModulus floor (rounds+1) m → To [x.n,x.U,s,m] ≤ time)
    (hdst : dst+len ≤ lim.space)
    (hsepM : Apart dst len mins len) (hsepC : Apart dst len winning len)
    (hwords : (lim.space : ℤ) ≤ lim.word) (htwo : 2 ≤ lim.word)
    (hproducts : ((((Q-rounds)+cutoff+1)*(s+1) : ℕ) : ℤ) ≤ lim.word)
    (hcut : cutoff ≤ Q-rounds) (hGap : 3*x.U < floor^(cutoff+1))
    (htrialWord : (((2*floor)^(rounds+1) : ℕ) : ℤ) ≤ lim.word) :
    Meets lim (P₀ ++ R) p d
      [x.n,x.U,x.ab,x.bc,x.ac,s,1,cnt,top,cntActive,gt,N,blocks,base,
        ((Q-1 : ℕ) : ℤ),marks,rounds,mins,len,dst,winning,cutoff] μ
      (loopTime+(time+(trialMinScanTime (Q-rounds) len time+trialClassifyTime len+25)+60)+80)
      (fun _ out => KeptBut μ out protect dst len ∧
        ∃ (modulus : ℕ) (C : Fin len → Certificate),
          ((falseWitnesses (fullFoldActiveWitnesses x s active)
            (fun w => fullFoldIncidenceGap x w.1.val w.2) modulus).card : ℝ) ≤
            rate^rounds * (falseWitnesses (fullFoldActiveWitnesses x s active)
              (fun w => fullFoldIncidenceGap x w.1.val w.2) 1).card ∧
          ∀ i : Fin len, out (dst+i.val) = trialCertificateCode (C i) ∧
            (C i = .yes → 0 < primeIncidenceExactCount x s i.val) ∧
            (C i = .no → primeIncidenceExactCount x s i.val = 0) ∧
            (C i = .undecided → (Q-rounds)-cutoff ≤ cutoff*
              (falseWitnesses (fullFoldIncidenceWitnesses x s i.val)
                (fullFoldIncidenceGap x i.val) modulus).card)) := by
  have hLast : Q-1+1 = Q := by omega
  refine primeStage_meets (fun M mem => Nonempty (PrimeGreedyState
      (foldedPrimePoolList floor).toFinset base Q rounds M mem) ∧
    ((falseWitnesses (fullFoldActiveWitnesses x s active)
      (fun w => fullFoldIncidenceGap x w.1.val w.2) M).card : ℝ) ≤
      rate^rounds * (falseWitnesses (fullFoldActiveWitnesses x s active)
        (fun w => fullFoldIncidenceGap x w.1.val w.2) 1).card ∧ Kept μ mem protect ∧
    ∀ i < len, mem (mins+i) = (s : ℤ))
    hentry (by omega) (by rw [hLast]; exact hQword) (by omega) hloop ?_
  rintro M mem ⟨⟨st⟩,hDecay,hKeep,hInit⟩
  have hx' : x.Pre mem protect := { hx with toPre := hx.toPre.keep hKeep }
  have hM := (fullFoldGreedyModulus_le hfloor st).trans
    (Nat.pow_le_pow_right (by omega : 0 < 2*floor) (Nat.le_succ rounds))
  rw [hLast]
  refine (fullFoldPrimeFinish_of_live x st hfloor (by omega) hfinish hcert hscan hmin hclass
    horacle hx' (by omega) hs hsN hlen hprotect hwinning hbase hguard hmins hcnt htop hInit
    (hneedWin M hM) (fun slot hslot => hneedTrial _ (fullFoldGreedyTrialModulus_le hfloor st hslot))
    (htime M (st.scheduledModulus (Nat.le_succ rounds)))
    (fun slot hslot => htime _ (st.scheduledTrial hslot le_rfl))
    hdst hsepM hsepC hwords htwo hproducts hcut hGap htrialWord).mono le_rfl ?_
  rintro _ out ⟨hFrame,hCert⟩
  exact ⟨fun i hi => (hFrame i hi).trans (hKeep i hi.1),
    M,(fun i => (certifyGreedyPayload len s cutoff (fullFoldTrialPayload x s len)
      (fullFoldFinalPayloadState x s len st)).get i),hDecay,hCert⟩

/-- Transfer the greedy stage outcome to the actual array update. -/
theorem fullFoldCertifiedStage_of_primeStage {lim : Limits} {P : Program}
    {d entry pStage pUpdate pMark pPrune pMarkBlock pPruneBlock
      s modulus cnt top act gt N blocks base last marks rounds
      mins cert winning cutoff stageTime protect frame j : ℕ}
    {μ : ℕ → ℤ} (x : Light.Sec3.AEInst) (hN : 0 < N)
    (st : EqualityStageMemory (fun i : Fin (blocks*N) => ⟨i.val%N,Nat.mod_lt _ hN⟩) (fun i => primeIncidenceExactCount x s i.val) act marks j μ)
    (hentry : P[entry]? = some (primeEqualityStageBody pStage pUpdate))
    {live : ℕ} {rate : ℝ}
    (hstage : Meets lim P pStage (d+1)
      [x.n,x.U,x.ab,x.bc,x.ac,s,modulus,cnt,top,act,gt,N,blocks,base,last,marks,rounds,
        mins,blocks*N,cert,winning,cutoff] μ stageTime fun _ mem =>
      KeptBut μ mem protect cert (blocks*N) ∧
      ∃ (M : ℕ) (C : Fin (blocks*N) → Certificate),
        ((falseWitnesses (fullFoldActiveWitnesses x s st.state.active)
          (fun w => fullFoldIncidenceGap x w.1.val w.2) M).card : ℝ) ≤
          rate^rounds * (falseWitnesses (fullFoldActiveWitnesses x s st.state.active)
            (fun w => fullFoldIncidenceGap x w.1.val w.2) 1).card ∧
        ∀ i : Fin (blocks*N), mem (cert+i.val) = trialCertificateCode (C i) ∧
          (C i = .yes → 0 < primeIncidenceExactCount x s i.val) ∧
          (C i = .no → primeIncidenceExactCount x s i.val = 0) ∧
          (C i = .undecided → live-cutoff ≤ cutoff*
            (falseWitnesses (fullFoldIncidenceWitnesses x s i.val)
              (fullFoldIncidenceGap x i.val) M).card))
    (hprotectCert : protect ≤ cert)
    (hkeepAct : act+blocks*N ≤ protect) (hkeepMarks : marks+N ≤ protect)
    (hRate : 0 ≤ rate) (hHalf : rate ≤ 1/2) (hLive : 0 < live)
    (hRatio : (cutoff : ℝ) ≤ rate*live) (hEnough : 4*(s : ℝ)*rate^(rounds+1) ≤ 1)
    (huEntry : P[pUpdate]? = some (equalityUpdateBody pMark pPrune))
    (hmEntry : P[pMark]? = some (equalityMarkAllBody pMarkBlock))
    (hpEntry : P[pPrune]? = some (equalityPruneAllBody pPruneBlock))
    (hmBlock : P[pMarkBlock]? = some equalityMarkBlockBody)
    (hpBlock : P[pPruneBlock]? = some equalityPruneBlockBody)
    (hsa : act+blocks*N ≤ lim.space) (hsc : cert+blocks*N ≤ lim.space)
    (hsm : marks+N ≤ lim.space) (hda : Apart marks N act (blocks*N))
    (hdc : Apart marks N cert (blocks*N)) (hac : Apart act (blocks*N) cert (blocks*N))
    (hpa : frame ≤ act) (hpm : frame ≤ marks) (hFrame : frame ≤ protect)
    (hw : (lim.space : ℤ) ≤ lim.word) (hword : (2 : ℤ) ≤ lim.word)
    (hblocks : (blocks : ℤ) ≤ lim.word) (hdepth : d+2 < lim.depth) :
    Meets lim P entry d
      [x.n,x.U,x.ab,x.bc,x.ac,s,modulus,cnt,top,act,gt,N,blocks,base,last,marks,rounds,
        mins,blocks*N,cert,winning,cutoff] μ (stageTime+2*(blocks*(45*N+80)+20)+100) fun _ mem =>
      Nonempty (EqualityStageMemory (fun i : Fin (blocks*N) => ⟨i.val%N,Nat.mod_lt _ hN⟩) (fun i => primeIncidenceExactCount x s i.val) act marks (j+1) mem) ∧
        Kept μ mem frame := by
  classical
  refine fullFoldCertifiedStage_meets hN st hentry (hstage.mono le_rfl ?_)
    huEntry hmEntry hpEntry hmBlock hpBlock hsa hsc hsm hda hdc hac hpa hpm hw hword hblocks hdepth
  rintro _ mem ⟨hkeep,M,C,hdecay,hcodes⟩
  let A (i : ℕ) := if hi : i < blocks*N then decide (⟨i,hi⟩ ∈ st.state.active) else false
  let D (g : ℕ) := if hg : g < N then decide (⟨g,hg⟩ ∈ st.state.marked) else false
  let codes (i : ℕ) := if hi : i < blocks*N then C ⟨i,hi⟩ else .no
  let mass (modulus : ℕ) := (falseWitnesses (fullFoldActiveWitnesses x s st.state.active)
    (fun w => fullFoldIncidenceGap x w.1.val w.2) modulus).card
  let falseCount (i : Fin (blocks*N)) :=
    (falseWitnesses (fullFoldIncidenceWitnesses x s i.val) (fullFoldIncidenceGap x i.val) M).card
  have hKept (i : ℕ) (hi : i < protect) : mem i = μ i :=
    hkeep i ⟨hi,Or.inl (hi.trans_le hprotectCert)⟩
  refine ⟨A,D,codes,falseCount,mass 1,mass M,live,rate,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    hRate,hHalf,hLive,hRatio,hdecay,fullFoldInitialFalseMass_le x s _,hEnough⟩
  · intro i hi
    rw [hKept _ (by omega)]
    simpa only [A,dif_pos hi] using st.activeRead ⟨i,hi⟩
  · intro i hi
    simpa only [codes,dif_pos hi] using (hcodes ⟨i,hi⟩).1
  · intro g hg
    rw [hKept _ (by omega)]
    simpa only [D,dif_pos hg] using st.marksRead ⟨g,hg⟩
  · exact fun i hi => hKept i (hi.trans_le hFrame)
  · intro i
    simp [A,i.isLt]
  · intro g
    simp [D,g.isLt]
  · intro i _
    simpa only [codes,dif_pos i.isLt] using (hcodes i).2.1
  · intro i _
    simpa only [codes,dif_pos i.isLt] using (hcodes i).2.2.1
  · intro i _
    simpa only [codes,dif_pos i.isLt,falseCount] using (hcodes i).2.2.2
  · exact (fullFoldFalseMass_eq_sum x s M st.state.active).symm

/-- The native greedy and certification routines feed one halving update. -/
theorem fullFoldEqualityStage_fromLoop_meets {P₀ R : Program} {lim : Limits}
    {entry pStage pUpdate pMark pPrune pMarkBlock pPruneBlock pLoop pFinish pOracle pCert pScan pMin pClassify d dst mins winning cnt top base s cutoff guard
      protect time loopTime act gt N blocks marks frame j : ℕ} {μ : ℕ → ℤ} {To : List ℕ → ℕ} {need : List ℕ → Need}
    (x : Light.Sec3.AEInst) {floor Q rounds : ℕ} {rate : ℝ}
    (hN : 0 < N)
    (st : EqualityStageMemory (fun i : Fin (blocks*N) => ⟨i.val%N,Nat.mod_lt _ hN⟩)
      (fun i => primeIncidenceExactCount x s i.val) act marks j μ)
    (hentry : (P₀ ++ R)[entry]? = some (primeEqualityStageBody pStage pUpdate))
    (hfloor : 0 < floor) (hlive : rounds < Q)
    (hQword : (Q : ℤ) ≤ lim.word)
    (hstage : (P₀ ++ R)[pStage]? = some (primeStageBody pLoop pFinish))
    (hfinish : (P₀ ++ R)[pFinish]? = some (primeFinishBody pOracle pCert))
    (hloop : Meets lim (P₀ ++ R) pLoop (d+2)
      [x.n,x.U,x.ab,x.bc,x.ac,s,1,cnt,top,act,gt,N,blocks,base,((Q-1 : ℕ) : ℤ),marks,rounds]
      μ loopTime fun ret mem =>
        ∃ M : ℕ, ret = (M : ℤ) ∧
          Nonempty (PrimeGreedyState (foldedPrimePoolList floor).toFinset base Q rounds M mem) ∧
          ((falseWitnesses (fullFoldActiveWitnesses x s st.state.active)
            (fun w => fullFoldIncidenceGap x w.1.val w.2) M).card : ℝ) ≤
            rate^rounds * (falseWitnesses (fullFoldActiveWitnesses x s st.state.active)
              (fun w => fullFoldIncidenceGap x w.1.val w.2) 1).card ∧ Kept μ mem protect ∧
          ∀ i < (blocks*N), mem (mins+i) = (s : ℤ))
    (hcert : (P₀ ++ R)[pCert]? = some (finalTrialCertBody pScan pClassify))
    (hscan : (P₀ ++ R)[pScan]? = some (trialMinScanBody pOracle pMin))
    (hmin : (P₀ ++ R)[pMin]? = some trialMinUpdateBody)
    (hclass : (P₀ ++ R)[pClassify]? = some trialClassifyBody)
    (horacle : SolvesN oracleTask P₀ pOracle To need)
    (hx : x.Pre μ protect)
    (hdepth : d+4 < lim.depth)
    (hs : 1 ≤ s) (hsN : s ≤ x.n) (hlen : (blocks*N) = (x.n+s-1)/s*(x.n*x.n))
    (hprotect : protect ≤ winning) (hwinning : winning+blocks*N ≤ guard)
    (hbase : base+(Q-rounds) ≤ winning)
    (hguard : guard ≤ mins) (hmins : mins+blocks*N ≤ cnt) (hcnt : cnt+blocks*N ≤ top)
    (htop : top ≤ lim.space)
    (hneedWin : ∀ m ≤ (2*floor)^(rounds+1), (need [x.n,x.U,s,m]).Ok lim top (d+3))
    (hneedTrial : ∀ m ≤ (2*floor)^(rounds+1), (need [x.n,x.U,s,m]).Ok lim top (d+5))
    (htime : ∀ m, FullFoldScheduledModulus floor (rounds+1) m → To [x.n,x.U,s,m] ≤ time)
    (hdst : dst+blocks*N ≤ lim.space)
    (hsepM : Apart dst (blocks*N) mins (blocks*N)) (hsepC : Apart dst (blocks*N) winning (blocks*N))
    (hwords : (lim.space : ℤ) ≤ lim.word) (htwo : 2 ≤ lim.word)
    (hproducts : ((((Q-rounds)+cutoff+1)*(s+1) : ℕ) : ℤ) ≤ lim.word)
    (hcut : cutoff ≤ Q-rounds) (hGap : 3*x.U < floor^(cutoff+1))
    (htrialWord : (((2*floor)^(rounds+1) : ℕ) : ℤ) ≤ lim.word) 
    (hprotectCert : protect ≤ dst)
    (hkeepAct : act+blocks*N ≤ protect) (hkeepMarks : marks+N ≤ protect)
    (hRate : 0 ≤ rate) (hHalf : rate ≤ 1/2)
    (hRatio : (cutoff : ℝ) ≤ rate*(Q-rounds : ℕ)) (hEnough : 4*(s : ℝ)*rate^(rounds+1) ≤ 1)
    (huEntry : (P₀ ++ R)[pUpdate]? = some (equalityUpdateBody pMark pPrune))
    (hmEntry : (P₀ ++ R)[pMark]? = some (equalityMarkAllBody pMarkBlock))
    (hpEntry : (P₀ ++ R)[pPrune]? = some (equalityPruneAllBody pPruneBlock))
    (hmBlock : (P₀ ++ R)[pMarkBlock]? = some equalityMarkBlockBody)
    (hpBlock : (P₀ ++ R)[pPruneBlock]? = some equalityPruneBlockBody)
    (hda : Apart marks N act (blocks*N))
    (hdc : Apart marks N dst (blocks*N)) (hac : Apart act (blocks*N) dst (blocks*N))
    (hpa : frame ≤ act) (hpm : frame ≤ marks) (hFrame : frame ≤ protect)
    (hblocks : (blocks : ℤ) ≤ lim.word) :
    Meets lim (P₀ ++ R) entry d
      [x.n,x.U,x.ab,x.bc,x.ac,s,1,cnt,top,act,gt,N,blocks,base,((Q-1 : ℕ) : ℤ),marks,rounds,
        mins,blocks*N,dst,winning,cutoff] μ
      ((loopTime+(time+(trialMinScanTime (Q-rounds) (blocks*N) time+
        trialClassifyTime (blocks*N)+25)+60)+80)+2*(blocks*(45*N+80)+20)+100) fun _ mem =>
      Nonempty (EqualityStageMemory (fun i : Fin (blocks*N) => ⟨i.val%N,Nat.mod_lt _ hN⟩)
        (fun i => primeIncidenceExactCount x s i.val) act marks (j+1) mem) ∧ Kept μ mem frame := by
  have hRun := fullFoldPrimeStage_of_loop x st.state.active hfloor hlive hQword hstage hfinish
    hloop hcert hscan hmin hclass horacle hx (by omega) hs hsN hlen hprotect hwinning hbase hguard
    hmins hcnt htop hneedWin hneedTrial htime hdst hsepM hsepC hwords htwo hproducts hcut hGap htrialWord
  exact fullFoldCertifiedStage_of_primeStage x hN st hentry hRun hprotectCert hkeepAct hkeepMarks
    hRate hHalf (by omega) hRatio hEnough huEntry hmEntry hpEntry hmBlock hpBlock
    (hkeepAct.trans (by omega)) hdst (hkeepMarks.trans (by omega)) hda hdc hac hpa hpm hFrame
    hwords htwo hblocks (by omega)


/-- Initialize from the cutoff guard using the native sieve, then run the
certified stage with the resulting pool size and freshly filled minima. -/
theorem fullFoldInitializedStage_meets {lim : Limits} {P : Program}
    {d entry pInit pStage pCeil pSieveInit pSieve pFilter pFill s cnt top act gt N blocks
      base guard marks rounds mins cert winning cutoff tmp table protect frame j tick : ℕ}
    {μ : ℕ → ℤ} (x : Light.Sec3.AEInst) (hN : 0 < N)
    (st : EqualityStageMemory (fun i : Fin (blocks*N) => ⟨i.val%N,Nat.mod_lt _ hN⟩)
      (fun i => primeIncidenceExactCount x s i.val) act marks j μ)
    (hentry : P[entry]? = some (primeInitializedStageBody pInit pStage))
    (hinit : P[pInit]? = some (foldedStageInitFromGuardBody pCeil pSieveInit))
    (hceil : P[pCeil]? = some dyadicCeilBody)
    (hsieveInit : P[pSieveInit]? = some (foldedStageInitBody pSieve pFilter pFill))
    (hsieve : P[pSieve]? = some sieveBody) (hfilter : P[pFilter]? = some poolFilterBody)
    (hfill : P[pFill]? = some fillBody)
    (hdepth : d+2 < lim.depth) (hprefix : protect ≤ tmp)
    (htmp : tmp+2*2^Nat.clog 2 guard ≤ base)
    (hpool : base+2*2^Nat.clog 2 guard ≤ table)
    (htable : table+2*2^Nat.clog 2 guard ≤ mins)
    (hspace : mins+blocks*N ≤ lim.space)
    (hword : (lim.space : ℤ) ≤ lim.word)
    (hsize : (4*2^Nat.clog 2 guard+1 : ℕ) ≤ lim.word)
    (hact : act+blocks*N ≤ protect) (hmarks : marks+N ≤ protect)
    (hframe : frame ≤ protect)
    (hroom : rounds < (foldedPrimePoolList (2^Nat.clog 2 guard)).length)
    (hstage : ∀ mem,
      SegN mem base (foldedPrimePoolList (2^Nat.clog 2 guard)) →
      (∀ i < blocks*N, mem (mins+i) = (s : ℤ)) →
      (∃ st' : EqualityStageMemory (fun i : Fin (blocks*N) => ⟨i.val%N,Nat.mod_lt _ hN⟩)
          (fun i => primeIncidenceExactCount x s i.val) act marks j mem, st'.state = st.state) →
      Kept μ mem protect →
      Meets lim P pStage (d+1)
        [x.n,x.U,x.ab,x.bc,x.ac,s,1,cnt,top,act,gt,N,blocks,base,
          (((foldedPrimePoolList (2^Nat.clog 2 guard)).length-1 : ℕ) : ℤ),marks,rounds,
          mins,blocks*N,cert,winning,cutoff] mem tick fun _ out =>
        Nonempty (EqualityStageMemory (fun i : Fin (blocks*N) => ⟨i.val%N,Nat.mod_lt _ hN⟩)
          (fun i => primeIncidenceExactCount x s i.val) act marks (j+1) out) ∧ Kept mem out frame) :
    Meets lim P entry d
      [x.n,x.U,x.ab,x.bc,x.ac,s,cnt,top,act,gt,N,blocks,base,guard,marks,rounds,
        mins,blocks*N,cert,winning,cutoff,tmp,table] μ
      (dyadicCeilTime guard+foldedStageInitTime (2^Nat.clog 2 guard) (blocks*N)+14+tick+80)
      (fun _ mem => Nonempty (EqualityStageMemory (fun i : Fin (blocks*N) =>
        ⟨i.val%N,Nat.mod_lt _ hN⟩) (fun i => primeIncidenceExactCount x s i.val)
        act marks (j+1) mem) ∧ Kept μ mem frame) := by
  have hfloor : 0 < 2^Nat.clog 2 guard := by positivity
  have hLen := foldedPrimePoolList_length_le hfloor
  have hInit := foldedStageInitFromGuard_meets (d := d+1) (fr := protect) (μ := μ) (cap := s)
    hinit hceil hsieveInit hsieve hfilter hfill hdepth hprefix htmp hpool htable hspace hword hsize
  refine primeInitializedStage_meets hentry (by omega) (by omega) (by omega)
    (by omega) hInit ?_
  intro mem hp hm hk
  have hState : ∃ st' : EqualityStageMemory
      (fun i : Fin (blocks*N) => ⟨i.val%N,Nat.mod_lt _ hN⟩)
      (fun i => primeIncidenceExactCount x s i.val) act marks j mem, st'.state = st.state := by
    exact ⟨{ st with activeRead := fun i => (hk _ (by have := i.isLt; omega)).trans (st.activeRead i)
                     marksRead := fun g => (hk _ (by have := g.isLt; omega)).trans (st.marksRead g) },rfl⟩
  have hmin (i : ℕ) (hi : i < blocks*N) : mem (mins+i) = (s : ℤ) := by
    have hr := hm i (by simpa only [List.length_replicate] using hi)
    simpa only [List.getElem_replicate] using hr
  exact (hstage mem hp hmin hState hk).mono le_rfl fun _ _ ⟨hNext,hKeep⟩ =>
    ⟨hNext,fun i hi => (hKeep i hi).trans (hk i (hi.trans_le hframe))⟩

end APSPResearch

end

/-! ### merged from `FullFoldNativeStage` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- The sieve schedule provides one rate for every physical live prefix,
including the prefix used by the final certification scan. -/
theorem fullFoldNativeSchedule_bounds (rounds : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ threshold : ℕ, 2 ≤ threshold ∧
      ∀ U gapBits s : ℕ, 0 < U → 0 < s → Real.log U ≤ 4*c*gapBits →
      let floor := foldedPrimePoolStart threshold gapBits s (rounds+1)
      let primes := foldedPrimePoolList floor
      let cutoff := Nat.log floor U
      let root := rationalPowerBlockSize (4*s) 1 (rounds+1)
      let rate : ℝ := 1/(root : ℝ)
      2 ≤ floor ∧ rounds < primes.length ∧ U < floor^(cutoff+1) ∧
        0 ≤ rate ∧ rate ≤ 1/2 ∧ 4*(s : ℝ)*rate^(rounds+1) ≤ 1 ∧
        (cutoff : ℝ) ≤ rate*(primes.length-rounds : ℕ) ∧ cutoff ≤ primes.length-rounds := by
  obtain ⟨c,hc,threshold,hT,hTrial⟩ := foldedPrimePool_trialBounds (rounds+1)
  refine ⟨c,hc,threshold,hT,?_⟩
  intro U gapBits s hU hs hBits
  dsimp only
  let floor := foldedPrimePoolStart threshold gapBits s (rounds+1)
  let primes := foldedPrimePoolList floor
  let cutoff := Nat.log floor U
  let root := rationalPowerBlockSize (4*s) 1 (rounds+1)
  let rate : ℝ := 1/(root : ℝ)
  obtain ⟨hPow,hGuard,_⟩ :=
    foldedPrimePoolStart_bounds threshold gapBits s (rounds+1) hT hs (by omega)
  have hFloor : 2 ≤ floor := hT.trans ((le_max_left threshold _).trans hGuard)
  have hRoot : 2 ≤ root := by
    by_contra! h
    have hOne := Nat.pow_le_pow_left (show root ≤ 1 by omega) (rounds+1)
    simp only [one_pow] at hOne
    change 4*s ≤ root^(rounds+1) at hPow
    omega
  have hRootR : (2 : ℝ) ≤ root := by exact_mod_cast hRoot
  have hrate : 0 ≤ rate := by dsimp [rate]; positivity
  have hhalf : rate ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hRootR
  have hcancel : rate * root ≤ 1 := by
    dsimp [rate]
    rw [div_mul_cancel₀ _ (by linarith : (root : ℝ) ≠ 0)]
  have hNodup : primes.Nodup := (Finset.sort_nodup _ _).filter _
  have hRoom : rounds < primes.length := by
    by_contra! h
    have hUsed : primes.toFinset.card ≤ rounds+1 := by
      rw [List.toFinset_card_of_nodup hNodup]
      omega
    have hLive := (hTrial U gapBits s hU hBits primes.toFinset hUsed).1
    exact (by simpa [floor,primes] using hLive : False)
  let used := (primes.take rounds).toFinset
  have hUsedSub : used ⊆ primes.toFinset := fun p hp =>
    List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hp))
  have hUsedCard : used.card = rounds := by
    rw [List.toFinset_card_of_nodup (hNodup.take),List.length_take,min_eq_left hRoom.le]
  obtain ⟨hLive,hQuot,_⟩ := hTrial U gapBits s hU hBits used (by omega)
  change (primes.toFinset \ used).Nonempty at hLive
  change (cutoff : ℝ) / (primes.toFinset \ used).card ≤ rate at hQuot
  have hLiveCard : (primes.toFinset \ used).card = primes.length-rounds := by
    rw [Finset.card_sdiff_of_subset hUsedSub,List.toFinset_card_of_nodup hNodup,hUsedCard]
  rw [hLiveCard] at hQuot
  have hPos : (0 : ℝ) < (primes.length-rounds : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hRoom
  have hRatio := (div_le_iff₀ hPos).mp hQuot
  have hCut : cutoff ≤ primes.length-rounds := by
    have hr : (cutoff : ℝ) ≤ (primes.length-rounds : ℕ) := hRatio.trans (by nlinarith only [hhalf,hPos])
    exact_mod_cast hr
  exact ⟨hFloor,hRoom,Nat.lt_pow_succ_log_self (show 1 < floor by omega) U,hrate,hhalf,
    stageRoot_sufficient s rounds root rate (by omega) hrate hcancel hPow,hRatio,hCut⟩

/-- Verify the greedy loop, classification and update against one modular-count solver. -/
theorem fullFoldEqualityStage_of_oracle {P₀ R : Program} {lim : Limits}
    {entry pStage pUpdate pMark pPrune pMarkBlock pPruneBlock pLoop pRound pTrialScan pRow pChoose pArgmin pSelect pErase pAggr pFinish pOracle pCert pScan pMin pClassify d dst mins winning cnt top base s cutoff guard
      protect time roundTime act gt N blocks marks frame j : ℕ} {μ : ℕ → ℤ} {To : List ℕ → ℕ} {need : List ℕ → Need}
    (x : Light.Sec3.AEInst) {floor Q rounds : ℕ} {rate : ℝ}
    (hN : 0 < N)
    (st : EqualityStageMemory (fun i : Fin (blocks*N) => ⟨i.val%N,Nat.mod_lt _ hN⟩)
      (fun i => primeIncidenceExactCount x s i.val) act marks j μ)
    (hentry : (P₀ ++ R)[entry]? = some (primeEqualityStageBody pStage pUpdate))
    (hfloor : 0 < floor) (hlive : rounds < Q)
    (hQword : (Q : ℤ) ≤ lim.word)
    (hstage : (P₀ ++ R)[pStage]? = some (primeStageBody pLoop pFinish))
    (hfinish : (P₀ ++ R)[pFinish]? = some (primeFinishBody pOracle pCert))
    (hloop : (P₀ ++ R)[pLoop]? = some (primeGreedyLoopBody pRound))
    (hroundEntry : (P₀ ++ R)[pRound]? = some (primeGreedyRoundBody pTrialScan pChoose))
    (hTrialScan : (P₀ ++ R)[pTrialScan]? = some (primeTrialScanBody pRow))
    (hrow : (P₀ ++ R)[pRow]? = some (primeTrialRowBody pOracle pAggr))
    (haggr : (P₀ ++ R)[pAggr]? = some aggrBody)
    (hchoose : (P₀ ++ R)[pChoose]? = some (primeChooseBody pArgmin pSelect))
    (hargmin : (P₀ ++ R)[pArgmin]? = some argminBody)
    (hselect : (P₀ ++ R)[pSelect]? = some (primeSelectBody pErase))
    (herase : (P₀ ++ R)[pErase]? = some primeEraseBody)
    (hQeq : Q = (foldedPrimePoolList floor).length)
    (hpool : Seg μ base ((foldedPrimePoolList floor).map fun p : ℕ => (p : ℤ)))
    (hminInit : ∀ i < blocks*N, μ (mins+i) = (s : ℤ))
    (hminBound : mins+blocks*N ≤ gt)
    (hpoolGT : base+Q ≤ gt)
    (hminApart : Apart base Q mins (blocks*N))
    (hscoreTable : gt+Q*N ≤ cnt)
    (hprimeWord : ((2*floor : ℕ) : ℤ) ≤ lim.word)
    (hscoreWord : ((N*(blocks*s)+N+Q+1 : ℕ) : ℤ) ≤ lim.word)
    (haggrWord : ((blocks*s+blocks+1 : ℕ) : ℤ) ≤ lim.word)
    (hPoolFrame : protect ≤ base)
    (hTick : ∀ q ≤ Q, q*(time+tAggr N blocks+150)+tArgmin N q+180 ≤ roundTime)
    (hcert : (P₀ ++ R)[pCert]? = some (finalTrialCertBody pScan pClassify))
    (hscan : (P₀ ++ R)[pScan]? = some (trialMinScanBody pOracle pMin))
    (hmin : (P₀ ++ R)[pMin]? = some trialMinUpdateBody)
    (hclass : (P₀ ++ R)[pClassify]? = some trialClassifyBody)
    (horacle : SolvesN oracleTask P₀ pOracle To need)
    (hx : x.Pre μ protect)
    (hdepth : d+5 < lim.depth)
    (hs : 1 ≤ s) (hsN : s ≤ x.n) (hlen : (blocks*N) = (x.n+s-1)/s*(x.n*x.n))
    (hprotect : protect ≤ winning) (hwinning : winning+blocks*N ≤ guard)
    (hbase : base+(Q-rounds) ≤ winning)
    (hguard : guard ≤ mins) (hmins : mins+blocks*N ≤ cnt) (hcnt : cnt+blocks*N ≤ top)
    (htop : top ≤ lim.space)
    (hneedRound : ∀ m ≤ (2*floor)^rounds, (need [x.n,x.U,s,m]).Ok lim top (d+6))
    (hneedWin : ∀ m ≤ (2*floor)^(rounds+1), (need [x.n,x.U,s,m]).Ok lim top (d+3))
    (hneedTrial : ∀ m ≤ (2*floor)^(rounds+1), (need [x.n,x.U,s,m]).Ok lim top (d+5))
    (htime : ∀ m, FullFoldScheduledModulus floor (rounds+1) m → To [x.n,x.U,s,m] ≤ time)
    (hdst : dst+blocks*N ≤ lim.space)
    (hsepM : Apart dst (blocks*N) mins (blocks*N)) (hsepC : Apart dst (blocks*N) winning (blocks*N))
    (hwords : (lim.space : ℤ) ≤ lim.word) (htwo : 2 ≤ lim.word)
    (hproducts : ((((Q-rounds)+cutoff+1)*(s+1) : ℕ) : ℤ) ≤ lim.word)
    (hcut : cutoff ≤ Q-rounds) (hGap : 3*x.U < floor^(cutoff+1))
    (htrialWord : (((2*floor)^(rounds+1) : ℕ) : ℤ) ≤ lim.word) 
    (hprotectCert : protect ≤ dst)
    (hkeepAct : act+blocks*N ≤ protect) (hkeepMarks : marks+N ≤ protect)
    (hRate : 0 ≤ rate) (hHalf : rate ≤ 1/2)
    (hRatio : (cutoff : ℝ) ≤ rate*(Q-rounds : ℕ)) (hEnough : 4*(s : ℝ)*rate^(rounds+1) ≤ 1)
    (huEntry : (P₀ ++ R)[pUpdate]? = some (equalityUpdateBody pMark pPrune))
    (hmEntry : (P₀ ++ R)[pMark]? = some (equalityMarkAllBody pMarkBlock))
    (hpEntry : (P₀ ++ R)[pPrune]? = some (equalityPruneAllBody pPruneBlock))
    (hmBlock : (P₀ ++ R)[pMarkBlock]? = some equalityMarkBlockBody)
    (hpBlock : (P₀ ++ R)[pPruneBlock]? = some equalityPruneBlockBody)
    (hda : Apart marks N act (blocks*N))
    (hdc : Apart marks N dst (blocks*N)) (hac : Apart act (blocks*N) dst (blocks*N))
    (hpa : frame ≤ act) (hpm : frame ≤ marks) (hFrame : frame ≤ protect)
    (hblocks : (blocks : ℤ) ≤ lim.word) :
    Meets lim (P₀ ++ R) entry d
      [x.n,x.U,x.ab,x.bc,x.ac,s,1,cnt,top,act,gt,N,blocks,base,((Q-1 : ℕ) : ℤ),marks,rounds,
        mins,blocks*N,dst,winning,cutoff] μ
      (((rounds*(roundTime+100)+20)+(time+(trialMinScanTime (Q-rounds) (blocks*N) time+
        trialClassifyTime (blocks*N)+25)+60)+80)+2*(blocks*(45*N+80)+20)+100) fun _ mem =>
      Nonempty (EqualityStageMemory (fun i : Fin (blocks*N) => ⟨i.val%N,Nat.mod_lt _ hN⟩)
        (fun i => primeIncidenceExactCount x s i.val) act marks (j+1) mem) ∧ Kept μ mem frame := by
  subst Q
  have hPow : (2*floor)^rounds ≤ (2*floor)^(rounds+1) :=
    Nat.pow_le_pow_right (by omega) (Nat.le_succ rounds)
  have hLoopRun := fullFoldGreedyLoop_of_oracle (d := d+2) x hN st hloop hroundEntry
    hTrialScan hrow haggr hchoose hargmin hselect herase horacle hx hpool hfloor hlive hs hsN hlen.symm
    hkeepAct hkeepMarks hPoolFrame hpoolGT hminInit hminBound hminApart hscoreTable hcnt htop hwords
    hQword ((Int.ofNat_le.mpr hPow).trans htrialWord) hprimeWord haggrWord hscoreWord
    (by omega) hneedRound htime hTick hGap hRate hRatio
  refine fullFoldEqualityStage_fromLoop_meets x hN st hentry hfloor hlive hQword hstage hfinish
    (hLoopRun.mono le_rfl ?_) hcert hscan hmin hclass horacle hx (by omega) hs hsN hlen hprotect hwinning hbase hguard
    hmins hcnt htop hneedWin hneedTrial htime hdst hsepM hsepC hwords htwo hproducts hcut hGap htrialWord
    hprotectCert hkeepAct hkeepMarks hRate hHalf hRatio hEnough huEntry hmEntry hpEntry hmBlock hpBlock
    hda hdc hac hpa hpm hFrame hblocks
  rintro _ _ ⟨M,hRet,⟨hState,hMass,hKeep⟩,hMin⟩
  exact ⟨M,hRet,hState,hMass,hKeep,hMin⟩

/-- Initialize the real sieve pool before the oracle-backed halving stage. -/
theorem fullFoldInitializedStage_of_oracle {P₀ R : Program} {lim : Limits}
    {entry pInitialized pInit pCeil pSieveInit pSieve pFilter pFill initGuard tmp table pStage pUpdate pMark pPrune pMarkBlock pPruneBlock pLoop pRound pTrialScan pRow pChoose pArgmin pSelect pErase pAggr pFinish pOracle pCert pScan pMin pClassify d dst mins winning cnt top base s cutoff guard
      protect time roundTime act gt N blocks marks frame j : ℕ} {μ : ℕ → ℤ} {To : List ℕ → ℕ} {need : List ℕ → Need}
    (x : Light.Sec3.AEInst) {floor Q rounds : ℕ} {rate : ℝ}
    (hN : 0 < N)
    (st : EqualityStageMemory (fun i : Fin (blocks*N) => ⟨i.val%N,Nat.mod_lt _ hN⟩)
      (fun i => primeIncidenceExactCount x s i.val) act marks j μ)
    (hentry : (P₀ ++ R)[entry]? = some (primeInitializedStageBody pInit pInitialized))
    (hInitialized : (P₀ ++ R)[pInitialized]? = some (primeEqualityStageBody pStage pUpdate))
    (hinit : (P₀ ++ R)[pInit]? = some (foldedStageInitFromGuardBody pCeil pSieveInit))
    (hceil : (P₀ ++ R)[pCeil]? = some dyadicCeilBody)
    (hsieveInit : (P₀ ++ R)[pSieveInit]? = some (foldedStageInitBody pSieve pFilter pFill))
    (hsieve : (P₀ ++ R)[pSieve]? = some sieveBody)
    (hfilter : (P₀ ++ R)[pFilter]? = some poolFilterBody)
    (hfill : (P₀ ++ R)[pFill]? = some fillBody)
    (hfloorEq : floor = 2^Nat.clog 2 initGuard)
    (hprefix : protect ≤ tmp)
    (htmp : tmp+2*floor ≤ base) (hbaseTable : base+2*floor ≤ table)
    (htable : table+2*floor ≤ mins)
    (hsize : (4*floor+1 : ℕ) ≤ lim.word)
    (hlive : rounds < Q)
    (hQword : (Q : ℤ) ≤ lim.word)
    (hstage : (P₀ ++ R)[pStage]? = some (primeStageBody pLoop pFinish))
    (hfinish : (P₀ ++ R)[pFinish]? = some (primeFinishBody pOracle pCert))
    (hloop : (P₀ ++ R)[pLoop]? = some (primeGreedyLoopBody pRound))
    (hroundEntry : (P₀ ++ R)[pRound]? = some (primeGreedyRoundBody pTrialScan pChoose))
    (hTrialScan : (P₀ ++ R)[pTrialScan]? = some (primeTrialScanBody pRow))
    (hrow : (P₀ ++ R)[pRow]? = some (primeTrialRowBody pOracle pAggr))
    (haggr : (P₀ ++ R)[pAggr]? = some aggrBody)
    (hchoose : (P₀ ++ R)[pChoose]? = some (primeChooseBody pArgmin pSelect))
    (hargmin : (P₀ ++ R)[pArgmin]? = some argminBody)
    (hselect : (P₀ ++ R)[pSelect]? = some (primeSelectBody pErase))
    (herase : (P₀ ++ R)[pErase]? = some primeEraseBody)
    (hQeq : Q = (foldedPrimePoolList floor).length)
    (hminBound : mins+blocks*N ≤ gt)
    (hpoolGT : base+Q ≤ gt)
    (hminApart : Apart base Q mins (blocks*N))
    (hscoreTable : gt+Q*N ≤ cnt)
    (hprimeWord : ((2*floor : ℕ) : ℤ) ≤ lim.word)
    (hscoreWord : ((N*(blocks*s)+N+Q+1 : ℕ) : ℤ) ≤ lim.word)
    (haggrWord : ((blocks*s+blocks+1 : ℕ) : ℤ) ≤ lim.word)
    (hPoolFrame : protect ≤ base)
    (hTick : ∀ q ≤ Q, q*(time+tAggr N blocks+150)+tArgmin N q+180 ≤ roundTime)
    (hcert : (P₀ ++ R)[pCert]? = some (finalTrialCertBody pScan pClassify))
    (hscan : (P₀ ++ R)[pScan]? = some (trialMinScanBody pOracle pMin))
    (hmin : (P₀ ++ R)[pMin]? = some trialMinUpdateBody)
    (hclass : (P₀ ++ R)[pClassify]? = some trialClassifyBody)
    (horacle : SolvesN oracleTask P₀ pOracle To need)
    (hx : x.Pre μ protect)
    (hdepth : d+6 < lim.depth)
    (hs : 1 ≤ s) (hsN : s ≤ x.n) (hlen : (blocks*N) = (x.n+s-1)/s*(x.n*x.n))
    (hprotect : protect ≤ winning) (hwinning : winning+blocks*N ≤ guard)
    (hbase : base+(Q-rounds) ≤ winning)
    (hguard : guard ≤ mins) (hmins : mins+blocks*N ≤ cnt) (hcnt : cnt+blocks*N ≤ top)
    (htop : top ≤ lim.space)
    (hneedRound : ∀ m ≤ (2*floor)^rounds, (need [x.n,x.U,s,m]).Ok lim top (d+7))
    (hneedWin : ∀ m ≤ (2*floor)^(rounds+1), (need [x.n,x.U,s,m]).Ok lim top (d+4))
    (hneedTrial : ∀ m ≤ (2*floor)^(rounds+1), (need [x.n,x.U,s,m]).Ok lim top (d+6))
    (htime : ∀ m, FullFoldScheduledModulus floor (rounds+1) m → To [x.n,x.U,s,m] ≤ time)
    (hdst : dst+blocks*N ≤ lim.space)
    (hsepM : Apart dst (blocks*N) mins (blocks*N)) (hsepC : Apart dst (blocks*N) winning (blocks*N))
    (hwords : (lim.space : ℤ) ≤ lim.word) (htwo : 2 ≤ lim.word)
    (hproducts : ((((Q-rounds)+cutoff+1)*(s+1) : ℕ) : ℤ) ≤ lim.word)
    (hcut : cutoff ≤ Q-rounds) (hGap : 3*x.U < floor^(cutoff+1))
    (htrialWord : (((2*floor)^(rounds+1) : ℕ) : ℤ) ≤ lim.word) 
    (hprotectCert : protect ≤ dst)
    (hkeepAct : act+blocks*N ≤ protect) (hkeepMarks : marks+N ≤ protect)
    (hRate : 0 ≤ rate) (hHalf : rate ≤ 1/2)
    (hRatio : (cutoff : ℝ) ≤ rate*(Q-rounds : ℕ)) (hEnough : 4*(s : ℝ)*rate^(rounds+1) ≤ 1)
    (huEntry : (P₀ ++ R)[pUpdate]? = some (equalityUpdateBody pMark pPrune))
    (hmEntry : (P₀ ++ R)[pMark]? = some (equalityMarkAllBody pMarkBlock))
    (hpEntry : (P₀ ++ R)[pPrune]? = some (equalityPruneAllBody pPruneBlock))
    (hmBlock : (P₀ ++ R)[pMarkBlock]? = some equalityMarkBlockBody)
    (hpBlock : (P₀ ++ R)[pPruneBlock]? = some equalityPruneBlockBody)
    (hda : Apart marks N act (blocks*N))
    (hdc : Apart marks N dst (blocks*N)) (hac : Apart act (blocks*N) dst (blocks*N))
    (hpa : frame ≤ act) (hpm : frame ≤ marks) (hFrame : frame ≤ protect)
    (hblocks : (blocks : ℤ) ≤ lim.word) :
    Meets lim (P₀ ++ R) entry d
      [x.n,x.U,x.ab,x.bc,x.ac,s,cnt,top,act,gt,N,blocks,base,initGuard,marks,rounds,
        mins,blocks*N,dst,winning,cutoff,tmp,table] μ
      (dyadicCeilTime initGuard+foldedStageInitTime floor (blocks*N)+14+
        (((rounds*(roundTime+100)+20)+(time+(trialMinScanTime (Q-rounds) (blocks*N) time+
        trialClassifyTime (blocks*N)+25)+60)+80)+2*(blocks*(45*N+80)+20)+100)+80) fun _ mem =>
      Nonempty (EqualityStageMemory (fun i : Fin (blocks*N) => ⟨i.val%N,Nat.mod_lt _ hN⟩)
        (fun i => primeIncidenceExactCount x s i.val) act marks (j+1) mem) ∧ Kept μ mem frame := by
  subst floor
  subst Q
  refine fullFoldInitializedStage_meets x hN st hentry hinit hceil hsieveInit hsieve hfilter hfill
    (by omega) hprefix htmp hbaseTable htable (hmins.trans (by omega)) hwords hsize hkeepAct hkeepMarks
    hFrame hlive ?_
  rintro mem hpool hminInit ⟨state,_⟩ hkeep
  have hx' : x.Pre mem protect := { hx with toPre := hx.toPre.keep hkeep }
  exact fullFoldEqualityStage_of_oracle x hN state hInitialized (by positivity) hlive hQword
    hstage hfinish hloop hroundEntry hTrialScan hrow haggr hchoose hargmin hselect herase rfl
    hpool hminInit hminBound hpoolGT hminApart hscoreTable hprimeWord hscoreWord haggrWord
    hPoolFrame hTick hcert hscan hmin hclass horacle hx' (by omega) hs hsN hlen hprotect hwinning
    hbase hguard hmins hcnt htop hneedRound hneedWin hneedTrial htime hdst hsepM hsepC hwords
    htwo hproducts hcut hGap htrialWord hprotectCert hkeepAct hkeepMarks hRate hHalf hRatio hEnough
    huEntry hmEntry hpEntry hmBlock hpBlock hda hdc hac hpa hpm hFrame hblocks

end APSPResearch

end

/-! ### merged from `FullFoldOracleHost` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Execute all-edges Exact Triangle with the native full-fold host. -/
theorem fullFoldAllEdgesHost_of_oracle {P₀ R : Program} {lim : Limits}
    {entry pAuto pCopy pBits pHost pStateInit pStateFill pOuterLoop pOuterStage pInitialized pInit pCeil pSieveInit pSieve pFilter pFill initGuard tmp table pStage pUpdate pMark pPrune pMarkBlock pPruneBlock pLoop pRound pTrialScan pRow pChoose pArgmin pSelect pErase pAggr pFinish pOracle pCert pScan pMin pClassify d dst mins winning cnt top base s cutoff guard
      protect time roundTime act gt N blocks marks frame : ℕ} {μ : ℕ → ℤ} {To : List ℕ → ℕ} {need : List ℕ → Need}
    (x : Light.Sec3.AEInst) {floor Q rounds : ℕ} {rate : ℝ}
    (hN : N = x.n*x.n) (hn : 0 < x.n)
    (hBlocks : blocks = (x.n+s-1)/s)
    (hentry : (P₀ ++ R)[entry]? = some (primeEqualityCopyOutBody pAuto pCopy))
    (hcopy : (P₀ ++ R)[pCopy]? = some copyBody)
    (hauto : (P₀ ++ R)[pAuto]? = some (primeEqualityAutoBody pBits pHost))
    (hbits : (P₀ ++ R)[pBits]? = some blockBitsBody)
    (hhost : (P₀ ++ R)[pHost]? = some (primeEqualityHostBody pStateInit pOuterLoop))
    (hstateInit : (P₀ ++ R)[pStateInit]? = some (primeEqualityInitBody pStateFill))
    (hstateFill : (P₀ ++ R)[pStateFill]? = some fillBody)
    (hOuterLoop : (P₀ ++ R)[pOuterLoop]? = some (primeEqualityLoopBody pOuterStage))
    (hOuterStage : (P₀ ++ R)[pOuterStage]? = some (primeInitializedStageBody pInit pInitialized))
    (hxFrame : x.Pre μ frame)
    (hMax : (2 : ℤ)^Nat.size (blocks*N) ≤ lim.word)
    (hSize : (Nat.size (blocks*N) : ℤ) ≤ lim.word)
    (hInitialized : (P₀ ++ R)[pInitialized]? = some (primeEqualityStageBody pStage pUpdate))
    (hinit : (P₀ ++ R)[pInit]? = some (foldedStageInitFromGuardBody pCeil pSieveInit))
    (hceil : (P₀ ++ R)[pCeil]? = some dyadicCeilBody)
    (hsieveInit : (P₀ ++ R)[pSieveInit]? = some (foldedStageInitBody pSieve pFilter pFill))
    (hsieve : (P₀ ++ R)[pSieve]? = some sieveBody)
    (hfilter : (P₀ ++ R)[pFilter]? = some poolFilterBody)
    (hfill : (P₀ ++ R)[pFill]? = some fillBody)
    (hfloorEq : floor = 2^Nat.clog 2 initGuard)
    (hprefix : protect ≤ tmp)
    (htmp : tmp+2*floor ≤ base) (hbaseTable : base+2*floor ≤ table)
    (htable : table+2*floor ≤ mins)
    (hsize : (4*floor+1 : ℕ) ≤ lim.word)
    (hlive : rounds < Q)
    (hQword : (Q : ℤ) ≤ lim.word)
    (hstage : (P₀ ++ R)[pStage]? = some (primeStageBody pLoop pFinish))
    (hfinish : (P₀ ++ R)[pFinish]? = some (primeFinishBody pOracle pCert))
    (hloop : (P₀ ++ R)[pLoop]? = some (primeGreedyLoopBody pRound))
    (hroundEntry : (P₀ ++ R)[pRound]? = some (primeGreedyRoundBody pTrialScan pChoose))
    (hTrialScan : (P₀ ++ R)[pTrialScan]? = some (primeTrialScanBody pRow))
    (hrow : (P₀ ++ R)[pRow]? = some (primeTrialRowBody pOracle pAggr))
    (haggr : (P₀ ++ R)[pAggr]? = some aggrBody)
    (hchoose : (P₀ ++ R)[pChoose]? = some (primeChooseBody pArgmin pSelect))
    (hargmin : (P₀ ++ R)[pArgmin]? = some argminBody)
    (hselect : (P₀ ++ R)[pSelect]? = some (primeSelectBody pErase))
    (herase : (P₀ ++ R)[pErase]? = some primeEraseBody)
    (hQeq : Q = (foldedPrimePoolList floor).length)
    (hminBound : mins+blocks*N ≤ gt)
    (hpoolGT : base+Q ≤ gt)
    (hminApart : Apart base Q mins (blocks*N))
    (hscoreTable : gt+Q*N ≤ cnt)
    (hprimeWord : ((2*floor : ℕ) : ℤ) ≤ lim.word)
    (hscoreWord : ((N*(blocks*s)+N+Q+1 : ℕ) : ℤ) ≤ lim.word)
    (haggrWord : ((blocks*s+blocks+1 : ℕ) : ℤ) ≤ lim.word)
    (hPoolFrame : protect ≤ base)
    (hTick : ∀ q ≤ Q, q*(time+tAggr N blocks+150)+tArgmin N q+180 ≤ roundTime)
    (hcert : (P₀ ++ R)[pCert]? = some (finalTrialCertBody pScan pClassify))
    (hscan : (P₀ ++ R)[pScan]? = some (trialMinScanBody pOracle pMin))
    (hmin : (P₀ ++ R)[pMin]? = some trialMinUpdateBody)
    (hclass : (P₀ ++ R)[pClassify]? = some trialClassifyBody)
    (horacle : SolvesN oracleTask P₀ pOracle To need)
    (hdepth : d+10 < lim.depth)
    (hs : 1 ≤ s) (hsN : s ≤ x.n) (hlen : (blocks*N) = (x.n+s-1)/s*(x.n*x.n))
    (hprotect : protect ≤ winning) (hwinning : winning+blocks*N ≤ guard)
    (hbase : base+(Q-rounds) ≤ winning)
    (hguard : guard ≤ mins) (hmins : mins+blocks*N ≤ cnt) (hcnt : cnt+blocks*N ≤ top)
    (htop : top ≤ lim.space)
    (hneedRound : ∀ m ≤ (2*floor)^rounds, (need [x.n,x.U,s,m]).Ok lim top (d+11))
    (hneedWin : ∀ m ≤ (2*floor)^(rounds+1), (need [x.n,x.U,s,m]).Ok lim top (d+8))
    (hneedTrial : ∀ m ≤ (2*floor)^(rounds+1), (need [x.n,x.U,s,m]).Ok lim top (d+10))
    (htime : ∀ m, FullFoldScheduledModulus floor (rounds+1) m → To [x.n,x.U,s,m] ≤ time)
    (hdst : dst+blocks*N ≤ lim.space)
    (hsepM : Apart dst (blocks*N) mins (blocks*N)) (hsepC : Apart dst (blocks*N) winning (blocks*N))
    (hwords : (lim.space : ℤ) ≤ lim.word) (htwo : 2 ≤ lim.word)
    (hproducts : ((((Q-rounds)+cutoff+1)*(s+1) : ℕ) : ℤ) ≤ lim.word)
    (hcut : cutoff ≤ Q-rounds) (hGap : 3*x.U < floor^(cutoff+1))
    (htrialWord : (((2*floor)^(rounds+1) : ℕ) : ℤ) ≤ lim.word) 
    (hprotectCert : protect ≤ dst)
    (hkeepAct : act+blocks*N ≤ protect) (hkeepMarks : marks+N ≤ protect)
    (hRate : 0 ≤ rate) (hHalf : rate ≤ 1/2)
    (hRatio : (cutoff : ℝ) ≤ rate*(Q-rounds : ℕ)) (hEnough : 4*(s : ℝ)*rate^(rounds+1) ≤ 1)
    (huEntry : (P₀ ++ R)[pUpdate]? = some (equalityUpdateBody pMark pPrune))
    (hmEntry : (P₀ ++ R)[pMark]? = some (equalityMarkAllBody pMarkBlock))
    (hpEntry : (P₀ ++ R)[pPrune]? = some (equalityPruneAllBody pPruneBlock))
    (hmBlock : (P₀ ++ R)[pMarkBlock]? = some equalityMarkBlockBody)
    (hpBlock : (P₀ ++ R)[pPruneBlock]? = some equalityPruneBlockBody)
    (hda : Apart marks N act (blocks*N))
    (hdc : Apart marks N dst (blocks*N)) (hac : Apart act (blocks*N) dst (blocks*N))
    (hpa : frame ≤ act) (hpm : frame ≤ marks) (hFrame : frame ≤ protect)
    (hblocks : (blocks : ℤ) ≤ lim.word) :
    let len := blocks*N
    let stageTime := dyadicCeilTime initGuard+foldedStageInitTime floor len+14+
      (((rounds*(roundTime+100)+20)+(time+(trialMinScanTime (Q-rounds) len time+
        trialClassifyTime len+25)+60)+80)+2*(blocks*(45*N+80)+20)+100)+80
    Meets lim (P₀ ++ R) entry d
      [x.n,x.U,x.ab,x.bc,x.ac,s,cnt,top,act,gt,N,blocks,base,initGuard,marks,rounds,
        mins,len,dst,winning,cutoff,tmp,table,x.out] μ
      (blockBitsTime len+(fillTime len+fillTime N+(Nat.log 2 len+1)*(stageTime+70)+115)+45+
        copyTime N+60)
      (Light.Sec3.aeTask.Post x μ frame) := by
  subst N
  dsimp only
  refine fullFoldAllEdgesHost_meets x hentry hcopy hauto hbits hhost hstateInit hstateFill hOuterLoop
    hs hn hBlocks hpa hpm hxFrame.belowOut hwords (by omega) (by omega)
    ⟨hkeepAct.trans (by omega),hkeepMarks.trans (by omega),(by unfold Apart at hda ⊢; omega),hMax,hSize⟩ ?_
  dsimp only
  rintro j _ mem ⟨st⟩ hKeep
  have hPre : x.Pre mem protect := { hxFrame with
    toPre := (hxFrame.toPre.keep hKeep).mono hFrame
    belowOut := hxFrame.belowOut.trans hFrame }
  refine (fullFoldInitializedStage_of_oracle x (Nat.mul_pos hn hn) st hOuterStage hInitialized
    hinit hceil hsieveInit hsieve hfilter hfill hfloorEq hprefix htmp hbaseTable htable hsize
    hlive hQword hstage hfinish hloop hroundEntry hTrialScan hrow haggr hchoose hargmin hselect herase
    hQeq hminBound hpoolGT hminApart hscoreTable hprimeWord hscoreWord haggrWord hPoolFrame hTick
    hcert hscan hmin hclass horacle hPre (by omega) hs hsN hlen hprotect hwinning hbase hguard hmins
    hcnt htop hneedRound hneedWin hneedTrial htime hdst hsepM hsepC hwords htwo hproducts hcut hGap
    htrialWord hprotectCert hkeepAct hkeepMarks hRate hHalf hRatio hEnough huEntry hmEntry hpEntry
    hmBlock hpBlock hda hdc hac hpa hpm hFrame hblocks).mono le_rfl ?_
  rintro _ out ⟨hNext,hFrame'⟩
  exact ⟨hNext,fun i hi => (hFrame' i hi).trans (hKeep i hi)⟩

end APSPResearch

end

/-! ### merged from `FullFoldHostArena` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- The arena has one output for each incidence array. The prime table
and sieve use capacity for the entire dyadic window. -/
def fullFoldHostArena (fr N blocks floor Q : ℕ) :=
  let len := blocks*N
  let act := fr
  let marks := act+len
  let protect := marks+N
  let cert := protect
  let tmp := cert+len
  let base := tmp+2*floor
  let table := base+2*floor
  let winning := table+2*floor
  let mins := winning+len
  let gt := mins+len
  let cnt := gt+Q*N
  let top := cnt+len
  (marks,protect,tmp,base,table,winning,mins,gt,cnt,top)

theorem fullFoldHostArena_top (fr N blocks floor Q : ℕ) :
    (fullFoldHostArena fr N blocks floor Q).2.2.2.2.2.2.2.2.2 =
      fr+5*(blocks*N)+N+6*floor+Q*N := by
  unfold fullFoldHostArena
  dsimp only
  ring

/-- Recover the disjointness and fit conditions for the host call from its
single arena bound. -/
theorem fullFoldHostArena_layout {fr N blocks floor Q space : ℕ}
    (hQ : Q ≤ 2*floor)
    (hspace : fr+5*(blocks*N)+N+6*floor+Q*N ≤ space) :
    let (marks,protect,tmp,base,table,winning,mins,gt,cnt,top) :=
      fullFoldHostArena fr N blocks floor Q
    let len := blocks*N
    fr+len ≤ protect ∧ marks+N ≤ protect ∧ protect ≤ tmp ∧
      tmp+2*floor ≤ base ∧ base+2*floor ≤ table ∧ table+2*floor ≤ mins ∧
      base+Q ≤ winning ∧ winning+len ≤ mins ∧
      mins+len ≤ gt ∧ gt+Q*N ≤ cnt ∧ cnt+len ≤ top ∧ top ≤ space ∧
      Apart marks N fr len ∧ Apart marks N protect len ∧ Apart fr len protect len ∧
      Apart protect len mins len ∧ Apart protect len winning len ∧ Apart base Q mins len := by
  unfold fullFoldHostArena
  dsimp only
  refine ⟨by omega,le_rfl,by omega,le_rfl,le_rfl,by omega,by omega,le_rfl,
    le_rfl,le_rfl,le_rfl,?_,Or.inr le_rfl,Or.inl le_rfl,Or.inl (by omega),
    Or.inl (by omega),Or.inl (by omega),Or.inl (by omega)⟩
  linarith


/-- Reserving one score row per integer in the dyadic window is enough
for every live prefix the sieve can return. -/
theorem fullFoldHostArena_sieveCapacity {floor rounds : ℕ}
    (hfloor : 0 < floor) :
    let Q := (foldedPrimePoolList floor).length
    Q ≤ floor ∧ Q-rounds ≤ floor ∧ ∀ N : ℕ, Q*N ≤ floor*N := by
  have hQ := foldedPrimePoolList_length_le hfloor
  exact ⟨hQ,(Nat.sub_le _ _).trans hQ,fun N => Nat.mul_le_mul_right N hQ⟩

/-- Allocate the arena from the caller's free pointer and invoke the
all-edges host. The block width and sieve parameters are scalar inputs. -/
def fullFoldHostArenaBody (pHost : ℕ) : Stmt :=
  .set 13 (v 0 *' v 0) ;;
  .set 14 (v 8 *' v 13) ;;
  .set 15 (v 6 +' v 14) ;;
  .set 16 (v 15 +' v 13) ;;
  .set 17 (v 16 +' v 14) ;;
  .set 18 (v 17 +' k 2 *' v 10) ;;
  .set 19 (v 18 +' k 2 *' v 10) ;;
  .set 20 (v 19 +' k 2 *' v 10) ;;
  .set 21 (v 20 +' v 14) ;;
  .set 22 (v 21 +' v 14) ;;
  .set 23 (v 22 +' v 11 *' v 13) ;;
  .set 24 (v 23 +' v 14) ;;
  .call pHost [v 0,v 1,v 2,v 3,v 4,v 7,v 23,v 24,v 6,v 22,v 13,v 8,v 18,v 9,
    v 15,v 12,v 21,v 14,v 16,v 20,M (v 6),v 17,v 19,v 5] 0

/-- The cutoff word is supplied by parameter setup at the first free cell.
It is read before the host initializes the active array at that address. -/
theorem fullFoldHostArena_meets {lim : Limits} {P : Program}
    {d entry pHost n U ab bc ac out fr s blocks initGuard floor Q rounds cutoff hostTime : ℕ}
    {μ : ℕ → ℤ} {post : ℤ → (ℕ → ℤ) → Prop}
    (he : P[entry]? = some (fullFoldHostArenaBody pHost))
    (hdepth : d < lim.depth)
    (hspace : fr+5*(blocks*(n*n))+n*n+6*floor+Q*(n*n) ≤ lim.space)
    (hword : (lim.space : ℤ) ≤ lim.word) (htwo : 2 ≤ lim.word) (hfr : fr < lim.space)
    (hArgs : ∀ i ∈ [n,U,ab,bc,ac,out,s,blocks,initGuard,rounds], (i : ℤ) ≤ lim.word)
    (hcut : μ fr = (cutoff : ℤ)) (hcw : (cutoff : ℤ) ≤ lim.word)
    (hhost :
      let N := n*n
      let len := blocks*N
      let (marks,protect,tmp,base,table,winning,mins,gt,cnt,top) :=
        fullFoldHostArena fr N blocks floor Q
      Meets lim P pHost (d+1)
        [n,U,ab,bc,ac,s,cnt,top,fr,gt,N,blocks,base,initGuard,marks,rounds,
          mins,len,protect,winning,cutoff,tmp,table,out] μ hostTime post) :
    Meets lim P entry d [n,U,ab,bc,ac,out,fr,s,blocks,initGuard,floor,Q,rounds] μ
      (hostTime+250) post := by
  let N := n*n
  let len := blocks*N
  let marks := fr+len
  let protect := marks+N
  let tmp := protect+len
  let base := tmp+2*floor
  let table := base+2*floor
  let winning := table+2*floor
  let mins := winning+len
  let gt := mins+len
  let cnt := gt+Q*N
  let top := cnt+len
  have hTop : top ≤ lim.space := by
    change (fullFoldHostArena fr N blocks floor Q).2.2.2.2.2.2.2.2.2 ≤ lim.space
    rw [fullFoldHostArena_top]
    exact hspace
  have hChain : cnt ≤ top ∧ gt ≤ cnt ∧ mins ≤ gt ∧ winning ≤ mins ∧ table ≤ winning ∧
      base ≤ table ∧ tmp ≤ base ∧ protect ≤ tmp ∧ marks ≤ protect ∧ fr ≤ marks :=
    ⟨Nat.le_add_right ..,Nat.le_add_right ..,Nat.le_add_right ..,Nat.le_add_right ..,
      Nat.le_add_right ..,Nat.le_add_right ..,Nat.le_add_right ..,Nat.le_add_right ..,
      Nat.le_add_right ..,Nat.le_add_right ..⟩
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := hChain
  have hN : N ≤ protect := Nat.le_add_left .. 
  have hLen : len ≤ marks := Nat.le_add_left ..
  have hFloor : 2*floor ≤ base := Nat.le_add_left ..
  have hScores : Q*N ≤ cnt := Nat.le_add_left ..
  have hArg0 := hArgs n (by simp)
  have hArg1 := hArgs U (by simp)
  have hArg2 := hArgs ab (by simp)
  have hArg3 := hArgs bc (by simp)
  have hArg4 := hArgs ac (by simp)
  have hArg5 := hArgs out (by simp)
  have hArg6 := hArgs s (by simp)
  have hArg7 := hArgs blocks (by simp)
  have hArg8 := hArgs initGuard (by simp)
  have hArg9 := hArgs rounds (by simp)
  apply Meets.of_body he
  unfold fullFoldHostArenaBody
  light_set (N : ℤ) using N,Nat.cast_mul
  light_set (len : ℤ) using len,Nat.cast_mul
  light_set (marks : ℤ) using marks,Nat.cast_add
  light_set (protect : ℤ) using protect,Nat.cast_add
  light_set (tmp : ℤ) using tmp,Nat.cast_add
  light_set (base : ℤ) using base,Nat.cast_add,Nat.cast_mul
  light_set (table : ℤ) using table,Nat.cast_add,Nat.cast_mul
  light_set (winning : ℤ) using winning,Nat.cast_add,Nat.cast_mul
  light_set (mins : ℤ) using mins,Nat.cast_add
  light_set (gt : ℤ) using gt,Nat.cast_add
  light_set (cnt : ℤ) using cnt,Nat.cast_add,Nat.cast_mul
  light_set (top : ℤ) using top,Nat.cast_add
  change Meets lim P pHost (d+1)
    [n,U,ab,bc,ac,s,cnt,top,fr,gt,N,blocks,base,initGuard,marks,rounds,
      mins,len,protect,winning,cutoff,tmp,table,out] μ hostTime post at hhost
  exact Ends.callTo hhost (fun _ _ h => h) (by light_side) hdepth (by light_time)

end APSPResearch

end

/-! ### merged from `OracleWalshScheduledRun` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- A scheduled signed contribution consumes one physical residue. The key
is reduced modulo the trial modulus by the address producer. -/
structure OracleWalshRunTerm where
  address : ℕ
  key : ℤ
  sign : ℤ

def OracleWalshRunTerm.value (μ : ℕ → ℤ) (term : OracleWalshRunTerm) : ℤ :=
  if μ term.address = term.key then term.sign else 0

def oracleWalshRunBody : Stmt :=
  .set 2 (k 0) ;;
  .for 3 (v 1)
    (.set 4 (v 0 +' k 3 *' v 3) ;;
      .set 5 (M (v 4)) ;;
      .ite (M (v 5) =' M (v 4 +' k 1))
        (.set 2 (v 2 +' M (v 4 +' k 2))) .skip) ;;
  .set 0 (v 2)

def oracleWalshRunTime (len : ℕ) : ℕ := 60*len+20

/-- A loaded scheduled run is evaluated by one fixed RAM program. It reads
exactly the supplied term locations, accumulates their signed contributions,
and leaves both the descriptor and operand memory intact. -/
theorem oracleWalshRun_meets
    {lim : Limits} {P : Program} {d entry base len : ℕ} {μ : ℕ → ℤ}
    (term : ℕ → OracleWalshRunTerm)
    (hentry : P[entry]? = some oracleWalshRunBody)
    (hdesc : base+3*len ≤ lim.space)
    (hwords : (lim.space : ℤ) ≤ lim.word)
    (hconstants : (3 : ℤ) ≤ lim.word)
    (hload : ∀ j < len,
      μ (base+3*j) = ((term j).address : ℤ) ∧
      μ (base+3*j+1) = (term j).key ∧ μ (base+3*j+2) = (term j).sign)
    (hread : ∀ j < len, (term j).address < lim.space ∧
      |μ (term j).address| ≤ lim.word ∧ |(term j).key| ≤ lim.word)
    (hsign : ∀ j < len, |(term j).sign| ≤ 1) :
    Meets lim P entry d [base,len] μ (oracleWalshRunTime len) (fun ret mem =>
      ret = ∑ j ∈ Finset.range len, (term j).value μ ∧ mem = μ) := by
  apply Meets.of_body hentry
  let sum (j : ℕ) := ∑ k ∈ Finset.range j, (term k).value μ
  have hsum (j : ℕ) (hj : j ≤ len) : |sum j| ≤ (j : ℤ) := calc
    _ ≤ ∑ k ∈ Finset.range j, |(term k).value μ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range j, (1 : ℤ) := Finset.sum_le_sum (fun k hk => by
      have hs := hsign k ((Finset.mem_range.mp hk).trans_le hj)
      unfold OracleWalshRunTerm.value
      split <;> simp_all)
    _ = _ := by simp
  have hlen : (len : ℤ) ≤ lim.word := by omega
  let Inv (j : ℕ) (σ : State) : Prop :=
    ∃ scratch address : ℤ, σ = ⟨frame [base,len,sum j,j,scratch,address],μ⟩
  unfold oracleWalshRunBody oracleWalshRunTime
  light_set (0 : ℤ)
  have hloop : Ends lim P d (.for 3 (v 1)
      (.set 4 (v 0 +' k 3 *' v 3) ;;
        .set 5 (M (v 4)) ;;
      .ite (M (v 5) =' M (v 4 +' k 1))
          (.set 2 (v 2 +' M (v 4 +' k 2))) .skip))
      ⟨frame [base,len,0],μ⟩ (60*len+6) (Inv len) := by
    refine Ends.for Inv len 50 ?_ ?_ ?_ ?_ hlen ?_
    · refine ⟨0,0,?_⟩
      simpa [sum,update_frame_setLocal] using congrArg (fun loc => State.mk loc μ) (frame_append_zeros [↑base,↑len,(0 : ℤ),0] 2).symm
    · intro j σ hj hjloc hInv
      obtain ⟨scratch,address,rfl⟩ := hInv
      let a := base+3*j
      have ha : a+2 < lim.space := by omega
      obtain ⟨haddr,hkey,hs⟩ := hload j hj
      have ha' : ((base : ℤ)+3*(j : ℤ)).toNat = a := by
        exact_mod_cast (show (base+3*j : ℕ) = a from rfl)
      have hAddr : μ ((base : ℤ)+3*(j : ℤ)).toNat = ((term j).address : ℤ) := ha' ▸ haddr
      have hKey : μ ((base : ℤ)+3*(j : ℤ)+1).toNat = (term j).key := by
        rw [show ((base : ℤ)+3*(j : ℤ)+1).toNat = base+3*j+1 by omega]
        exact hkey
      have hSign : μ ((base : ℤ)+3*(j : ℤ)+2).toNat = (term j).sign := by
        rw [show ((base : ℤ)+3*(j : ℤ)+2).toNat = base+3*j+2 by omega]
        exact hs
      obtain ⟨hr,hvalue,hkw⟩ := hread j hj
      have hv := abs_le.mp hvalue
      have hkeyW := abs_le.mp hkw
      have hsignW := abs_le.mp (hsign j hj)
      have hsumW := abs_le.mp (hsum j (by omega))
      have hsumNext := abs_le.mp (hsum (j+1) (by omega))
      have he : sum (j+1) = sum j + (term j).value μ := Finset.sum_range_succ _ _
      light_set (a : ℤ) using a,Nat.cast_add,Nat.cast_mul
      light_set ((term j).address : ℤ) using a,haddr,hAddr
      light_if hy hn : μ (term j).address = (term j).key using a,Nat.cast_add,haddr,hkey,hKey
      · have hnext : sum (j+1) = sum j + (term j).sign := by
          rw [he,OracleWalshRunTerm.value,if_pos hy]
        light_set (sum (j+1)) using a,Nat.cast_add,hs,hSign,hnext
        refine ⟨rfl,a,(term j).address,?_⟩
        simp [update_frame_setLocal,setLocal,Nat.cast_add]
      · light_skip
        have hnext : sum (j+1) = sum j := by
          simp [he,OracleWalshRunTerm.value,hn]
        refine ⟨rfl,a,(term j).address,?_⟩
        simp [update_frame_setLocal,setLocal,Nat.cast_add,hnext]
    · intro σ _ h
      exact h
    · rintro j σ _ _ ⟨scratch,address,rfl⟩
      light_side
    · simp [Expr.cost]
      omega
  refine Ends.next (60*len+6) (hloop.mono le_rfl ?_) (by light_time)
  rintro σ ⟨scratch,address,rfl⟩
  have hsumW := abs_le.mp (hsum len le_rfl)
  exact Ends.setTo (sum len) ⟨rfl,rfl⟩ (by light_side) (by light_time)

/-- Converting the requested residue minus its signed digit shift to its
canonical representative makes the physical equality test identical to the
Walsh operand's modular indicator. A negative shift serves the AC side. -/
theorem OracleWalshRunTerm.value_eq_character
    {p : ℕ} {μ : ℕ → ℤ} (term : OracleWalshRunTerm) (target shift : ℤ)
    (hresidue : μ term.address % (p : ℤ) = μ term.address)
    (hkey : term.key = (target-shift) % (p : ℤ)) :
    term.value μ =
      term.sign * (if (target : ZMod p) = (μ term.address : ZMod p)+(shift : ZMod p)
        then 1 else 0) := by
  have h : (target : ZMod p) = (μ term.address : ZMod p)+(shift : ZMod p) ↔
      μ term.address = term.key := by
    rw [← sub_eq_iff_eq_add,← Int.cast_sub,ZMod.intCast_eq_intCast_iff',hresidue,hkey,eq_comm]
  simp [OracleWalshRunTerm.value,h]

/-- The cached BC/AC tables have the required canonical representatives. -/
theorem oracleWalshRunTerm_value_cached
    {p addr : ℕ} {raw target shift sign : ℤ} {μ : ℕ → ℤ}
    (hcache : μ addr = raw % (p : ℤ)) :
    (OracleWalshRunTerm.mk addr ((target-shift) % (p : ℤ)) sign).value μ =
      sign * (if (target : ZMod p) = (raw : ZMod p)+(shift : ZMod p) then 1 else 0) := by
  rw [OracleWalshRunTerm.value_eq_character (p := p) _ target shift]
  · simp [hcache,ZMod.intCast_mod]
  · simp [hcache]
  · rfl

end APSPResearch

end

/-! ### merged from `OracleWalshTermProducer` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- A scheduled lane refers to a flattened native matrix entry, the decoded
middle residue, the signed digit shift, and the Walsh sign. Lane enumeration
has already omitted padding and uncovered lanes. -/
structure OracleWalshLane where
  offset : ℕ
  target : ℤ
  shift : ℤ
  sign : ℤ

def OracleWalshLane.term (lane : OracleWalshLane) (operand p : ℕ) : OracleWalshRunTerm :=
  ⟨operand+lane.offset, (lane.target-lane.shift) % (p : ℤ), lane.sign⟩

def oracleWalshTermProducerStep (pMod : ℕ) : Stmt :=
  .set 7 (v 0 +' k 4 *' v 6) ;;
  .set 8 (v 1 +' k 3 *' v 6) ;;
  .call pMod [M (v 7 +' k 1) -' M (v 7 +' k 2),v 4,v 5] 9 ;;
  .store (v 8) (v 2 +' M (v 7)) ;;
  .store (v 8 +' k 1) (v 9) ;;
  .store (v 8 +' k 2) (M (v 7 +' k 3))

def oracleWalshTermProducerBody (pMod : ℕ) : Stmt :=
  .for 6 (v 3) (oracleWalshTermProducerStep pMod) ;;
  .set 0 (k 0)

def oracleWalshTermProducerTime (len V : ℕ) : ℕ :=
  len*(43*(Nat.log 2 (V+1)+1)+210)+20

def OracleWalshLanesLoaded (μ : ℕ → ℤ) (base len : ℕ) (lane : ℕ → OracleWalshLane) : Prop :=
  ∀ j < len, μ (base+4*j) = (lane j).offset ∧
    μ (base+4*j+1) = (lane j).target ∧ μ (base+4*j+2) = (lane j).shift ∧
    μ (base+4*j+3) = (lane j).sign

def OracleWalshTermsLoaded (μ : ℕ → ℤ) (base len : ℕ) (term : ℕ → OracleWalshRunTerm) : Prop :=
  ∀ j < len, μ (base+3*j) = (term j).address ∧
    μ (base+3*j+1) = (term j).key ∧ μ (base+3*j+2) = (term j).sign

theorem oracleWalshTermProducer_meets
    {lim : Limits} {P : Program} {d entry pMod src dst operand span len p fr V : ℕ}
    {μ : ℕ → ℤ} (lane : ℕ → OracleWalshLane)
    (hentry : P[entry]? = some (oracleWalshTermProducerBody pMod))
    (hmod : P[pMod]? = some emodBody)
    (hdepth : d < lim.depth) (hmodPre : Emod.Pre lim p V fr)
    (hsrc : src+4*len ≤ fr) (hdst : dst+3*len ≤ fr) (hoperand : operand+span ≤ fr)
    (hsep : Apart src (4*len) dst (3*len))
    (hload : OracleWalshLanesLoaded μ src len lane)
    (hfit : ∀ j < len, (lane j).offset < span ∧ |(lane j).target| ≤ lim.word ∧
      |(lane j).shift| ≤ lim.word ∧ |(lane j).sign| ≤ 1 ∧ |(lane j).target-(lane j).shift| ≤ (V : ℤ)) :
    Meets lim P entry d [src,dst,operand,len,p,fr] μ (oracleWalshTermProducerTime len V)
      (fun _ mem =>
        OracleWalshTermsLoaded mem dst len (fun j => (lane j).term operand p) ∧
        KeptBut μ mem fr dst (3*len)) := by
  apply Meets.of_body hentry
  let terms j := (lane j).term operand p
  let Inv j mem := OracleWalshTermsLoaded mem dst j terms ∧ KeptBut μ mem fr dst (3*j)
  let step := 43*(Nat.log 2 (V+1)+1)+200
  have hspace := hmodPre.space
  have hfree := hmodPre.free
  have hword := hmodPre.word
  have hp := hmodPre.mod_pos
  have hlen : (len : ℤ) ≤ lim.word := by omega
  unfold oracleWalshTermProducerBody oracleWalshTermProducerTime
  refine Ends.next (len*(step+8)+10) (Ends.forScratch [7,8,9] Inv len step
    ⟨by simp [OracleWalshTermsLoaded],fun _ _ => rfl⟩ ?_ ?_
      (by intros; light_side) (by simp [oracleWalshTermProducerStep]) (by simp) hlen ?_) ?_
  · intro j loc mem hj hInv
    obtain ⟨hterms,hframe⟩ := hInv
    let a := src+4*j
    let b := dst+3*j
    have hA : a+3 < fr := by dsimp [a]; omega
    have hB : b+2 < fr := by dsimp [b]; omega
    obtain ⟨hOffset,hTarget,hShift,hSign⟩ := hload j hj
    have hRead (k : ℕ) (hk : k ≤ 3) : mem (a+k) = μ (a+k) :=
      hframe _ ⟨by omega,by unfold Outside Apart at *; dsimp [a]; omega⟩
    have h0 : mem a = (lane j).offset := by simpa [a] using (hRead 0 (by omega)).trans (by simpa [a] using hOffset)
    have h1 : mem (a+1) = (lane j).target := (hRead 1 (by omega)).trans hTarget
    have h2 : mem (a+2) = (lane j).shift := (hRead 2 (by omega)).trans hShift
    have h3 : mem (a+3) = (lane j).sign := (hRead 3 (by omega)).trans hSign
    have h1z : mem ((a : ℤ)+1).toNat = (lane j).target := by
      rw [show ((a : ℤ)+1).toNat = a+1 by omega]
      exact h1
    have h2z : mem ((a : ℤ)+2).toNat = (lane j).shift := by
      rw [show ((a : ℤ)+2).toNat = a+2 by omega]
      exact h2
    obtain ⟨hoff,ht,hs,hsg,hv⟩ := hfit j hj
    have ht' := abs_le.mp ht
    have hs' := abs_le.mp hs
    have hsg' := abs_le.mp hsg
    have hv' := abs_le.mp hv
    let raw := (lane j).target-(lane j).shift
    have he := emod_meets (d := d+1) (μ := mem) hmod hmodPre hv
    have htime : emodTime ((lane j).target-(lane j).shift).natAbs p ≤ 43*(Nat.log 2 (V+1)+1)+34 := by
      have hb : ((lane j).target-(lane j).shift).natAbs ≤ V := by exact_mod_cast (Int.natCast_natAbs _).trans_le hv
      have hh := emodRounds_le (M := p) hb
      simp only [emodTime]
      omega
    have hmWord : ((operand+(lane j).offset : ℕ) : ℤ) ≤ lim.word := by omega
    unfold oracleWalshTermProducerStep
    light_set (a : ℤ) using a,Nat.cast_add,Nat.cast_mul
    light_set (b : ℤ) using b,Nat.cast_add,Nat.cast_mul
    light_call he using h1,h2,h1z,h2z,raw,htime,step,Nat.cast_add with ret mem' hp'
    obtain ⟨hret,hkeep⟩ := hp'
    have h0' : mem' a = (lane j).offset := (hkeep _ (by omega)).trans h0
    have h3' : mem' (a+3) = (lane j).sign := (hkeep _ hA).trans h3
    have hret0 : 0 ≤ ret := hret ▸ Int.emod_nonneg _ (by omega)
    have hretW : ret ≤ lim.word := by
      have hlt := Int.emod_lt_of_pos raw (by omega : (0 : ℤ) < p)
      change ret = raw % (p : ℤ) at hret
      omega
    have hab : a+3 ≠ b ∧ a+3 ≠ b+1 := by unfold Apart at hsep; dsimp [a,b]; omega
    light_store b ((operand+(lane j).offset : ℕ) : ℤ) using h0',Nat.cast_add,htime,step
    light_store (b+1) ret using Nat.cast_add,htime,step
    have h3z : Function.update (Function.update mem' b
        ((operand : ℤ)+(lane j).offset)) (b+1) ret ((a : ℤ)+3).toNat = (lane j).sign := by
      rw [show ((a : ℤ)+3).toNat = a+3 by omega,
        Function.update_of_ne hab.2,Function.update_of_ne hab.1,h3']
    light_store (b+2) (lane j).sign using h3z,Nat.cast_add,htime,step
    change OracleWalshTermsLoaded _ dst (j+1) terms ∧ KeptBut μ _ fr dst (3*(j+1))
    refine ⟨?_,?_⟩
    · intro k hk
      dsimp only
      by_cases h : k=j
      · subst k
        dsimp [terms,OracleWalshLane.term]
        rw [show dst+3*j = b from rfl]
        simp [Function.update_of_ne, hret]
      · obtain ⟨hl,hk',hr⟩ := hterms k (by omega)
        have hprev (t : ℕ) (ht : t ≤ 2) : dst+3*k+t < b := by dsimp [b]; omega
        refine ⟨?_,?_,?_⟩
        · have hlt := hprev 0 (by omega)
          rw [Nat.add_zero] at hlt
          rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega),
            Function.update_of_ne (by omega),hkeep _ (by omega),hl]
        · have hlt := hprev 1 (by omega)
          rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega),
            Function.update_of_ne (by omega),hkeep _ (by omega),hk']
        · have hlt := hprev 2 (by omega)
          rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega),
            Function.update_of_ne (by omega),hkeep _ (by omega),hr]
    · rintro k ⟨hk,ho⟩
      dsimp only
      unfold Outside at ho
      have hb : k ≠ b ∧ k ≠ b+1 ∧ k ≠ b+2 := by dsimp [b]; omega
      rw [Function.update_of_ne hb.2.2,Function.update_of_ne hb.2.1,
        Function.update_of_ne hb.1,hkeep _ hk]
      exact hframe _ ⟨hk,by unfold Outside; omega⟩
  · intro loc mem h
    exact Ends.setTo 0 h (by light_side) (by light_time [step])
  · simp only [Expr.cost]
    rw [show 1+step+7 = step+8 by omega]
    omega
  · light_time [step]

def oracleWalshProduceRunBody (pProduce pRun : ℕ) : Stmt :=
  .call pProduce [v 0,v 1,v 2,v 3,v 4,v 5] 6 ;;
  .call pRun [v 1,v 3] 0

/-- Execute a run directly from its scheduled lane descriptions and a native
residue cache. The generated table is the only modified region below fr. -/
theorem oracleWalshProduceRun_meets
    {lim : Limits} {P : Program} {d entry pProduce pRun pMod src dst operand span len p fr V : ℕ}
    {μ : ℕ → ℤ} (lane : ℕ → OracleWalshLane) (raw : ℕ → ℤ)
    (hentry : P[entry]? = some (oracleWalshProduceRunBody pProduce pRun))
    (hproduce : P[pProduce]? = some (oracleWalshTermProducerBody pMod))
    (hrun : P[pRun]? = some oracleWalshRunBody)
    (hmod : P[pMod]? = some emodBody)
    (hdepth : d+1 < lim.depth) (hmodPre : Emod.Pre lim p V fr)
    (hsrc : src+4*len ≤ fr) (hdst : dst+3*len ≤ fr) (hoperand : operand+span ≤ fr)
    (hsep : Apart src (4*len) dst (3*len))
    (hprotected : Apart operand span dst (3*len))
    (hload : OracleWalshLanesLoaded μ src len lane)
    (hfit : ∀ j < len, (lane j).offset < span ∧ |(lane j).target| ≤ lim.word ∧
      |(lane j).shift| ≤ lim.word ∧ |(lane j).sign| ≤ 1 ∧ |(lane j).target-(lane j).shift| ≤ (V : ℤ))
    (hcache : ∀ i < span, μ (operand+i) = raw i % (p : ℤ)) :
    Meets lim P entry d [src,dst,operand,len,p,fr] μ
      (oracleWalshTermProducerTime len V + oracleWalshRunTime len + 15) (fun ret mem =>
        ret = ∑ j ∈ Finset.range len, (lane j).sign *
          (if ((lane j).target : ZMod p) = (raw (lane j).offset : ZMod p)+((lane j).shift : ZMod p)
            then 1 else 0) ∧ KeptBut μ mem fr dst (3*len)) := by
  apply Meets.of_body hentry
  have hp := hmodPre.mod_pos
  have hw := hmodPre.word
  have hspace := hmodPre.space
  have hfree := hmodPre.free
  let term j := (lane j).term operand p
  have hproducer := oracleWalshTermProducer_meets (d := d+1) lane hproduce hmod hdepth
    hmodPre hsrc hdst hoperand hsep hload hfit
  unfold oracleWalshProduceRunBody
  light_call hproducer with ret mem hpost
  obtain ⟨hterms,hkeep⟩ := hpost
  have hcache' (j : ℕ) (hj : j < len) :
      mem (operand+(lane j).offset) = raw (lane j).offset % (p : ℤ) := by
    have hb := (hfit j hj).1
    rw [hkeep _ ⟨by omega, by unfold Apart Outside at *; omega⟩]
    exact hcache _ hb
  have habs (z : ℤ) : |z % (p : ℤ)| ≤ lim.word := by
    rw [abs_of_nonneg (Int.emod_nonneg _ (by omega))]
    have := Int.emod_lt_of_pos z (by omega : (0 : ℤ) < p)
    omega
  have hRead (j : ℕ) (hj : j < len) :
      (term j).address < lim.space ∧ |mem (term j).address| ≤ lim.word ∧ |(term j).key| ≤ lim.word := by
    have hb := (hfit j hj).1
    change operand+(lane j).offset < lim.space ∧ |mem (operand+(lane j).offset)| ≤ lim.word ∧
      |((lane j).target-(lane j).shift) % (p : ℤ)| ≤ lim.word
    rw [hcache' j hj]
    exact ⟨by omega,habs _,habs _⟩
  have hsign (j : ℕ) (hj : j < len) : |(term j).sign| ≤ 1 := (hfit j hj).2.2.2.1
  have he := oracleWalshRun_meets (d := d+1) term hrun (by omega) hspace (by omega)
    hterms hRead hsign
  refine Ends.callTo he ?_ (by light_side) (by omega) (by light_time)
  rintro result mem' ⟨hresult,rfl⟩
  refine ⟨hresult.trans ?_,hkeep⟩
  apply Finset.sum_congr rfl
  intro j hj
  exact oracleWalshRunTerm_value_cached (hcache' j (Finset.mem_range.mp hj))

end APSPResearch

end

/-! ### merged from `OracleWalshPackedLanes` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Produce a lane from one scheduled packed coordinate. The same construction
serves BC and negated AC, with their respective signed shifts. Padding is
represented by absence, so an emitted lane always has a native weight. -/
def oraclePackedWalshLane {x : OracleInst} {index : ℕ} [NeZero x.p]
    (layout : OraclePackedLayout x index) (right : Bool) (h : FoldMiddle layout.middleBits)
    (a freq : Fin layout.outerBits → Bool) : Option OracleWalshLane :=
  match layout.middleDecode h, layout.outerDecode a with
  | some t, some row =>
    some ⟨row.1.val*x.n+t.1.val, t.2.val,
      if right then -((layout.side*row.2.val : ℕ) : ℤ) else (row.2.val : ℤ),
      binaryWalsh a freq⟩
  | _, _ => none

private theorem binaryWalsh_abs {n : ℕ} (a b : Fin n → Bool) :
    |(binaryWalsh a b : ℤ)| = 1 := by
  unfold binaryWalsh
  rw [Finset.abs_prod]
  apply Finset.prod_eq_one
  intro i _
  split <;> simp

private theorem nativeOffset_lt {n : ℕ} (row : Fin n) {v : ℕ} (hv : v < n) :
    row.val*n+v < n*n := by
  calc
    _ < row.val*n+n := Nat.add_lt_add_left hv _
    _ = (row.val+1)*n := by rw [Nat.add_mul,Nat.one_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ row.isLt

/-- For every emitted lane, its native matrix offset is in bounds and the
signed Walsh coefficient fits the accumulator's unit bound. -/
theorem oraclePackedWalshLane_fit {x : OracleInst} {index : ℕ} [NeZero x.p]
    (layout : OraclePackedLayout x index) (right : Bool) (h : FoldMiddle layout.middleBits)
    (a freq : Fin layout.outerBits → Bool) {lane : OracleWalshLane}
    (hlane : oraclePackedWalshLane layout right h a freq = some lane) :
    lane.offset < x.n*x.n ∧ 0 ≤ lane.target ∧ lane.target < x.p ∧ |lane.sign| = 1 := by
  unfold oraclePackedWalshLane at hlane
  split at hlane
  · rename_i t row _ _
    injection hlane with hl
    subst lane
    have hv : t.1.val < x.n := Finset.mem_range.mp (Finset.mem_filter.mp t.1.property).1
    have hpos : t.2.val < x.p := ZMod.val_lt t.2
    dsimp only
    exact ⟨nativeOffset_lt row.1 hv,by positivity,by exact_mod_cast hpos,binaryWalsh_abs _ _⟩
  · contradiction

/-- Evaluate one decoded coordinate through the same residue equality that
the RAM producer and run reader execute. Invalid middle and outer addresses
contribute zero before any native address is consulted. -/
theorem oraclePackedWalshLane_value {x : OracleInst} {index base : ℕ} [NeZero x.p]
    (layout : OraclePackedLayout x index) (right : Bool) (h : FoldMiddle layout.middleBits)
    (a freq : Fin layout.outerBits → Bool) {μ cache : ℕ → ℤ}
    (hcache : ∀ k < x.n*x.n,
      cache (base+k) = (if right then -μ (x.ac+k) else μ (x.bc+k)) % (x.p : ℤ)) :
    (match oraclePackedWalshLane layout right h a freq with
      | some lane => (lane.term base x.p).value cache
      | none => 0) =
      binaryWalsh a freq * (if right then layout.right μ h a else layout.left μ h a) := by
  unfold oraclePackedWalshLane
  cases hm : layout.middleDecode h with
  | none =>
    cases right <;>
      simp [OraclePackedLayout.right,OraclePackedLayout.left,
        fullFoldWalshRightOperand,fullFoldWalshLeftOperand,hm]
  | some t =>
    cases ha : layout.outerDecode a with
    | none =>
      cases right <;>
        simp [OraclePackedLayout.right,OraclePackedLayout.left,
          fullFoldWalshRightOperand,fullFoldWalshLeftOperand,ha]
    | some row =>
      dsimp only
      let shift : ℤ := if right then -((layout.side*row.2.val : ℕ) : ℤ) else (row.2.val : ℤ)
      let k := row.1.val*x.n+t.1.val
      have hv : t.1.val < x.n := Finset.mem_range.mp (Finset.mem_filter.mp t.1.property).1
      have hk : k < x.n*x.n := nativeOffset_lt row.1 hv
      have hr := oracleWalshRunTerm_value_cached (target := (t.2.val : ℤ)) (shift := shift)
        (sign := binaryWalsh a freq) (hcache k hk)
      change (OracleWalshRunTerm.mk (base+k) ((↑t.2.val-shift) % ↑x.p)
        (binaryWalsh a freq)).value cache = _
      rw [hr]
      cases right <;>
        simp [OraclePackedLayout.right,OraclePackedLayout.left,fullFoldWalshRightOperand,
          fullFoldWalshLeftOperand,hm,ha,shift,k,oraclePackedLeft,oraclePackedRight,Nat.add_assoc,
          sub_eq_add_neg]

/-- Summing only scheduled coordinates is sufficient whenever the source is
zero off the scheduled support. The proof works with a small support and
does not impose any traversal of the omitted domain on the RAM code. -/
theorem oraclePackedWalshLane_sum {x : OracleInst} {index base : ℕ} [NeZero x.p]
    (layout : OraclePackedLayout x index) (right : Bool) (h : FoldMiddle layout.middleBits)
    (freq : Fin layout.outerBits → Bool) (scheduled : Finset (Fin layout.outerBits → Bool))
    {μ cache : ℕ → ℤ}
    (hcache : ∀ k < x.n*x.n,
      cache (base+k) = (if right then -μ (x.ac+k) else μ (x.bc+k)) % (x.p : ℤ))
    (hsupport : ∀ a ∉ scheduled, (if right then layout.right μ h a else layout.left μ h a) = 0) :
    (∑ a ∈ scheduled, match oraclePackedWalshLane layout right h a freq with
      | some lane => (lane.term base x.p).value cache
      | none => 0) =
      ∑ a, binaryWalsh a freq * (if right then layout.right μ h a else layout.left μ h a) := by
  simp only [oraclePackedWalshLane_value layout right h _ freq hcache]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro a _ ha
  rw [hsupport a ha,mul_zero]

/-- A scheduled finite embedding avoids duplicates. Executing its loaded
lanes returns the complete Walsh coefficient when the embedding covers
every nonzero source coordinate. -/
theorem oraclePackedWalshRun_meets
    {x : OracleInst} {index : ℕ} [NeZero x.p]
    {lim : Limits} {P : Program} {d entry pProduce pRun pMod src dst operand len fr V : ℕ}
    (layout : OraclePackedLayout x index) (right : Bool) (h : FoldMiddle layout.middleBits)
    (freq : Fin layout.outerBits → Bool) (position : Fin len ↪ (Fin layout.outerBits → Bool))
    (lane : ℕ → OracleWalshLane) {μ cache : ℕ → ℤ}
    (hentry : P[entry]? = some (oracleWalshProduceRunBody pProduce pRun))
    (hproduce : P[pProduce]? = some (oracleWalshTermProducerBody pMod))
    (hrun : P[pRun]? = some oracleWalshRunBody) (hmod : P[pMod]? = some emodBody)
    (hdepth : d+1 < lim.depth) (hmodPre : Emod.Pre lim x.p V fr)
    (hsrc : src+4*len ≤ fr) (hdst : dst+3*len ≤ fr) (hoperand : operand+x.n*x.n ≤ fr)
    (hsep : Apart src (4*len) dst (3*len))
    (hprotected : Apart operand (x.n*x.n) dst (3*len))
    (hload : OracleWalshLanesLoaded cache src len lane)
    (hlane : ∀ j : Fin len, oraclePackedWalshLane layout right h (position j) freq = some (lane j.val))
    (hword : ∀ j < len, |(lane j).target| ≤ lim.word ∧ |(lane j).shift| ≤ lim.word ∧
      |(lane j).target-(lane j).shift| ≤ (V : ℤ))
    (hcache : ∀ k < x.n*x.n,
      cache (operand+k) = (if right then -μ (x.ac+k) else μ (x.bc+k)) % (x.p : ℤ))
    (hsupport : ∀ a ∉ Finset.univ.map position,
      (if right then layout.right μ h a else layout.left μ h a) = 0) :
    Meets lim P entry d [src,dst,operand,len,x.p,fr] cache
      (oracleWalshTermProducerTime len V + oracleWalshRunTime len + 15) (fun ret mem =>
        ret = ∑ a, binaryWalsh a freq * (if right then layout.right μ h a else layout.left μ h a) ∧
        KeptBut cache mem fr dst (3*len)) := by
  let raw (k : ℕ) := if right then -μ (x.ac+k) else μ (x.bc+k)
  have hfit (j : ℕ) (hj : j < len) :
      (lane j).offset < x.n*x.n ∧ |(lane j).target| ≤ lim.word ∧
      |(lane j).shift| ≤ lim.word ∧ |(lane j).sign| ≤ 1 ∧ |(lane j).target-(lane j).shift| ≤ (V : ℤ) := by
    obtain ⟨hoff,_,_,hs⟩ := oraclePackedWalshLane_fit _ _ _ _ _ (hlane ⟨j,hj⟩)
    exact ⟨hoff,(hword j hj).1,(hword j hj).2.1,hs.le,(hword j hj).2.2⟩
  refine (oracleWalshProduceRun_meets lane raw hentry hproduce hrun hmod hdepth
    hmodPre hsrc hdst hoperand hsep hprotected hload hfit hcache).mono le_rfl ?_
  intro ret mem hExec
  refine ⟨hExec.1.trans ?_,hExec.2⟩
  let f (j : ℕ) : ℤ := (lane j).sign *
    (if ((lane j).target : ZMod x.p) =
      (raw (lane j).offset : ZMod x.p)+((lane j).shift : ZMod x.p) then 1 else 0)
  change (∑ j ∈ Finset.range len, f j) = _
  rw [← Fin.sum_univ_eq_sum_range f]
  rw [← oraclePackedWalshLane_sum layout right h freq (Finset.univ.map position) hcache hsupport]
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro j _
  simp only [hlane j]
  exact (oracleWalshRunTerm_value_cached (target := (lane j).target) (shift := (lane j).shift)
    (sign := (lane j).sign) (hcache _ (hfit j j.isLt).1)).symm

end APSPResearch

end

/-! ### merged from `OracleWalshRightSparseRows` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Pack the sparse AC support for one middle coordinate across all native
endpoint rows. The running write count gives a compact representation even
when different rows have different numbers of live digits. -/
def oracleSparseRightRowsBody (pRow : ℕ) : Stmt :=
  .set 9 (k 0) ;;
  .for 10 (v 1)
    (.call pRow [v 0 +' v 10 *' v 1 +' v 2,v 3,v 4,v 5,v 6,v 7 +' v 9,v 10 *' v 8,v 8] 11 ;;
      .set 9 (v 9 +' v 11)) ;;
  .set 0 (v 9)

def oracleSparseRightRowSeed (μ : ℕ → ℤ) (operand n middle p : ℕ) (target inverse : ℤ) (row : ℕ) : ℕ :=
  ((inverse*(μ (operand+row*n+middle)-target)) % (p : ℤ)).toNat

private theorem oracleSparseDigitCount_le {side p seed : ℕ}
    (hside : side ≤ p) : oracleSparseDigitCount side p seed ≤ 1 := by
  unfold oracleSparseDigitCount
  split_ifs with hs
  · rw [Nat.div_eq_of_lt (show side-1-seed < p by omega)]
  · omega

/-- When the modulus is at least the digit side, there is at most one live
digit per row. The code reads the cached residue column and writes its packed
rank list in linear fuel, without touching omitted digits or padding. -/
theorem oracleSparseRightRows_meets
    {lim : Limits} {P : Program} {d entry pRow pSeed pEmit pMod operand n middle p fr dst side : ℕ}
    {μ : ℕ → ℤ} (target inverse : ℤ)
    (hentry : P[entry]? = some (oracleSparseRightRowsBody pRow))
    (hrow : P[pRow]? = some (oracleSparseRightSupportBody pSeed pEmit))
    (hseed : P[pSeed]? = some (oracleSparseRightSeedBody pMod))
    (hemit : P[pEmit]? = some oracleSparseDigitEmitBody)
    (hmod : P[pMod]? = some emodBody)
    (hdepth : d+2 < lim.depth)
    (hmodPre : Emod.Pre lim p (p*p) fr)
    (hmiddle : middle < n) (hside : side ≤ p)
    (hoperand : operand+n*n ≤ fr) (hdst : dst+n ≤ fr)
    (hsep : Apart operand (n*n) dst n)
    (hword : ((n*side+p : ℕ) : ℤ) ≤ lim.word)
    (htarget : 0 ≤ target ∧ target < (p : ℤ))
    (hinverse : 0 ≤ inverse ∧ inverse < (p : ℤ))
    (hcache : ∀ k < n*n, 0 ≤ μ (operand+k) ∧ μ (operand+k) < (p : ℤ)) :
    let seed := oracleSparseRightRowSeed μ operand n middle p target inverse
    let size row := oracleSparseDigitCount side p (seed row)
    let pref rows := ∑ row ∈ Finset.range rows, size row
    Meets lim P entry d [operand,n,middle,target,inverse,p,fr,dst,side] μ (n*(oracleSparseRightSeedTime p+170)+25) (fun ret mem =>
      ret = (pref n : ℤ) ∧
      (∀ row < n, ∀ j < size row, mem (dst+pref row+j) =
        ((row*side+oracleSparseDigit p (seed row) j : ℕ) : ℤ)) ∧
      KeptBut μ mem fr dst (pref n)) := by
  dsimp only
  apply Meets.of_body hentry
  let seed := oracleSparseRightRowSeed μ operand n middle p target inverse
  let size row := oracleSparseDigitCount side p (seed row)
  let prefixCount rows := ∑ row ∈ Finset.range rows, size row
  let args : List ℤ := [operand,n,middle,target,inverse,p,fr,dst,side]
  have hspace := hmodPre.space
  have hfree := hmodPre.free
  have hp : 0 < p := by omega
  have hsize (row : ℕ) : size row ≤ 1 := oracleSparseDigitCount_le hside
  have hstep (row : ℕ) : prefixCount (row+1) = prefixCount row+size row := Finset.sum_range_succ _ _
  have hcnt (row : ℕ) : prefixCount row ≤ row := by
    induction row with
    | zero => simp [prefixCount]
    | succ row ih =>
      rw [hstep]
      have := hsize row
      omega
  have hnW : (n : ℤ) ≤ lim.word := by omega
  let Inv (row : ℕ) (σ : State) : Prop :=
    ∃ (scratch : ℤ) (ν : ℕ → ℤ), σ = ⟨frame (args ++ [(prefixCount row : ℤ),row,scratch]),ν⟩ ∧
      (∀ r < row, ∀ j < size r, ν (dst+prefixCount r+j) =
        ((r*side+oracleSparseDigit p (seed r) j : ℕ) : ℤ)) ∧
      KeptBut μ ν fr dst (prefixCount row)
  unfold oracleSparseRightRowsBody
  change Ends lim P d _ ⟨frame args,μ⟩ _ _
  light_set (0 : ℤ) using args
  have hloop : Ends lim P d (.for 10 (v 1)
      (.call pRow [v 0 +' v 10 *' v 1 +' v 2,v 3,v 4,v 5,v 6,v 7 +' v 9,v 10 *' v 8,v 8] 11 ;;
        .set 9 (v 9 +' v 11)))
      ⟨frame (args ++ [0]),μ⟩ (n*(oracleSparseRightSeedTime p+170)+6) (Inv n) := by
    refine Ends.for Inv n (oracleSparseRightSeedTime p+160) ?_ ?_ ?_ ?_ hnW ?_
    · refine ⟨0,μ,?_,by simp,fun _ _ => rfl⟩
      simp only [update_frame_setLocal]
      congr 1
      simp only [prefixCount,Finset.range_zero,Finset.sum_empty]
      have hh := frame_append_zeros (args ++ [0,0]) 1
      simpa [args,setLocal] using hh.symm
    · intro row σ hrowN _ hInv
      obtain ⟨scratch,ν,rfl,hArr,hFrame⟩ := hInv
      let addr := operand+row*n+middle
      have hmul : (row+1)*n ≤ n*n := Nat.mul_le_mul_right n (by omega)
      rw [Nat.add_mul,Nat.one_mul] at hmul
      have hk : row*n+middle < n*n := by omega
      have haddr : addr < fr := by dsimp [addr]; omega
      have hread : ν addr = μ addr := by
        apply hFrame
        refine ⟨haddr,?_⟩
        unfold Outside Apart at *
        dsimp [addr]
        have := hcnt row
        omega
      have hRaw : 0 ≤ ν addr ∧ ν addr < (p : ℤ) := by
        rw [hread]
        simpa [addr,Nat.add_assoc] using hcache (row*n+middle) hk
      have hsCast : oracleSparseDigitCount side p ((inverse*(ν addr-target)) % (p : ℤ)).toNat = size row := by
        rw [hread]
        rfl
      have hcapacity : dst+prefixCount row+size row ≤ fr := by
        have := hcnt (row+1)
        rw [hstep] at this
        omega
      have hmulS : (row+1)*side ≤ n*side := Nat.mul_le_mul_right side (by omega)
      rw [Nat.add_mul,Nat.one_mul] at hmulS
      have hrowW : ((row*side+side+p : ℕ) : ℤ) ≤ lim.word := by omega
      have hrowExec := oracleSparseRightSupport_meets (d := d+1) (dst := dst+prefixCount row)
        (rowOffset := row*side) (side := side) target inverse hrow hseed hemit hmod hdepth
        hmodPre haddr hrowW htarget hinverse hRaw (by rw [hsCast]; exact hcapacity)
      simp only [hread] at hrowExec
      change Meets lim P pRow (d+1) [addr,target,inverse,p,fr,dst+prefixCount row,row*side,side] ν
        (oracleSparseRightSeedTime p+oracleSparseDigitEmitTime side p (seed row)+50) _ at hrowExec
      have hTime : oracleSparseDigitEmitTime side p (seed row)+50 ≤ 120 := by
        unfold oracleSparseDigitEmitTime
        have := hsize row
        change oracleSparseDigitCount side p (seed row) ≤ 1 at this
        omega
      have hcntW : (prefixCount (row+1) : ℤ) ≤ lim.word := by have := hcnt (row+1); omega
      have heq : (prefixCount (row+1) : ℤ) = (prefixCount row : ℤ) + (size row : ℤ) := by
        exact_mod_cast hstep row
      light_call hrowExec using args,addr,Nat.cast_add,Nat.cast_mul,hTime with ret mem' hPost
      obtain ⟨hRet,hOut,hKeep⟩ := hPost
      change KeptBut ν mem' fr (dst+prefixCount row) (size row) at hKeep
      change ret = (size row : ℤ) at hRet
      subst ret
      light_set (prefixCount (row+1) : ℤ) using args,heq,hTime
      refine ⟨by simp [args,setLocal,frame],(size row : ℤ),mem',?_,?_,?_⟩
      · simp [args,update_frame_setLocal,setLocal,Nat.cast_add]
      · intro r hr j hj
        by_cases e : r=row
        · subst r
          exact hOut j hj
        · have hbefore : prefixCount r+size r ≤ prefixCount row := by
            rw [← hstep]
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_subset_range.mpr (by omega)) (fun _ _ _ => Nat.zero_le _)
          have hprev := hcnt row
          rw [hKeep _ ⟨by omega,by unfold Outside; omega⟩]
          exact hArr r (by omega) j hj
      · rintro k ⟨hk,ho⟩
        unfold Outside at *
        have hprefix := hstep row
        rw [hKeep _ ⟨hk,by omega⟩]
        exact hFrame _ ⟨hk,by omega⟩
    · intro σ _ h
      exact h
    · rintro row σ _ _ ⟨scratch,ν,rfl,_,_⟩
      light_side [args]
    · simp only [Expr.cost]
      have hmul := Nat.mul_le_mul_left n (show 1+(oracleSparseRightSeedTime p+160)+7 ≤
          oracleSparseRightSeedTime p+170 by omega)
      omega
  refine Ends.pieceThen hloop ?_ (by light_time)
  intro σ hInv
  obtain ⟨scratch,ν,rfl,hArr,hFrame⟩ := hInv
  have hcntW : (prefixCount n : ℤ) ≤ lim.word := by have := hcnt n; omega
  light_set (prefixCount n : ℤ) using args
  exact ⟨rfl,hArr,hFrame⟩

/-- The physical schedule is exact whenever the cached inverse word
represents the inverse of the side in the trial ring. -/
theorem oracleSparseRightRowSeed_support
    {μ : ℕ → ℤ} {operand n middle row p side digit : ℕ} [NeZero p] (target inverse : ℤ)
    (unit : (ZMod p)ˣ) (hunit : (unit : ZMod p) = side)
    (hinverse : (inverse : ZMod p) = ((unit⁻¹ : (ZMod p)ˣ) : ZMod p)) :
    digit < side ∧ (target : ZMod p) =
      (μ (operand+row*n+middle) : ZMod p)-(side : ZMod p)*(digit : ZMod p) ↔
      ∃ j < oracleSparseDigitCount side p (oracleSparseRightRowSeed μ operand n middle p target inverse row),
        oracleSparseDigit p (oracleSparseRightRowSeed μ operand n middle p target inverse row) j = digit := by
  unfold oracleSparseRightRowSeed
  rw [oracleSparseRightSeed_eq_val _ _ _ unit hinverse]
  exact oracleSparseRight_support _ _ unit hunit

open Light.Filter2 in
/-- At a decoded middle coordinate, the compact AC schedule emits exactly
the nonzero packed outer positions of the authentic cached operand. -/
theorem oracleSparseRightPackedNonzero_iff
    {x : OracleInst} {index operand : ℕ} [NeZero x.p] (layout : OraclePackedLayout x index)
    (h : FoldMiddle layout.middleBits)
    (t : FullFoldWalshRequest.blockIndices x index × ZMod x.p)
    (hmid : layout.middleDecode h = some t)
    (row : Fin x.n) (digit : Fin layout.side)
    {μ cache : ℕ → ℤ} (inverse : ℤ)
    (unit : (ZMod x.p)ˣ) (hunit : (unit : ZMod x.p) = layout.side)
    (hinverse : (inverse : ZMod x.p) = ((unit⁻¹ : (ZMod x.p)ˣ) : ZMod x.p))
    (hcache : ∀ k < x.n*x.n, cache (operand+k) = (-μ (x.ac+k)) % (x.p : ℤ)) :
    let seed := oracleSparseRightRowSeed cache operand x.n t.1.val x.p t.2.val inverse row.val
    layout.right μ h (layout.outerEmbed (row,digit)) ≠ 0 ↔
      ∃ j < oracleSparseDigitCount layout.side x.p seed, oracleSparseDigit x.p seed j = digit.val := by
  have houter : layout.outerDecode (layout.outerEmbed (row,digit)) = some (row,digit) :=
    (decodeWalshAddress_correct _ _ layout.outerFits _ _).2 rfl
  have hRead := oraclePackedRight_readResidues layout hcache h (layout.outerEmbed (row,digit))
  rw [hmid,houter] at hRead
  dsimp only at hRead ⊢
  rw [hRead]
  simp only [ne_eq,ite_eq_right_iff,one_ne_zero,imp_false,not_not,Nat.cast_mul]
  have he := oracleSparseRightRowSeed_support (μ := cache) (operand := operand) (n := x.n)
    (middle := t.1.val) (row := row.val) (digit := digit.val) (target := (t.2.val : ℤ))
    inverse unit hunit hinverse
  have hcast : ((t.2.val : ℤ) : ZMod x.p) = t.2 := by simp
  rw [hcast] at he
  exact (and_iff_right digit.isLt).symm.trans he

end APSPResearch

end

/-! ### merged from `OracleWalshGather` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Read an ordered list of requested coefficients from one transformed table.
Repeated requests are allowed, and padding frequencies need no special case. -/
def walshGatherBody : Stmt :=
  .for 4 (v 1) (.store (v 3 +' v 4) (M (v 2 +' M (v 0 +' v 4)))) ;;
  .set 0 (v 1)

def walshGatherTime (count : ℕ) : ℕ := 40*count+20

theorem walshGatherScheduledTime_le {Job : Type*} (jobs : Finset Job) (count : Job → ℕ)
    (hlive : ∀ job ∈ jobs, 0 < count job) :
    (∑ job ∈ jobs, walshGatherTime (count job)) ≤ 60 * ∑ job ∈ jobs, count job := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro job hj
  have hcount := hlive job hj
  unfold walshGatherTime
  omega

theorem walshGather_meets
    {lim : Limits} {P : Program} {d entry requests count src capacity dst : ℕ} {μ : ℕ → ℤ}
    (rank : ℕ → ℕ) (he : P[entry]? = some walshGatherBody)
    (hspace : (lim.space : ℤ) ≤ lim.word)
    (hrequests : requests+count ≤ lim.space) (hsrc : src+capacity ≤ lim.space)
    (hdst : dst+count ≤ lim.space)
    (hrd : Apart requests count dst count) (hsd : Apart src capacity dst count)
    (hread : ∀ i < count, rank i < capacity ∧ μ (requests+i) = (rank i : ℤ))
    (hvalue : ∀ i < count, |μ (src+rank i)| ≤ lim.word) :
    Meets lim P entry d [requests,count,src,dst] μ (walshGatherTime count) (fun ret mem =>
      ret = (count : ℤ) ∧ (∀ i < count, mem (dst+i) = μ (src+rank i)) ∧
      SameOutside μ mem dst count) := by
  apply Meets.of_body he
  let Inv (j : ℕ) (mem : ℕ → ℤ) :=
    (∀ i < j, mem (dst+i) = μ (src+rank i)) ∧ SameOutside μ mem dst count
  have hlen : (count : ℤ) ≤ lim.word := by omega
  unfold walshGatherBody walshGatherTime
  refine Ends.next (40*count+10) (Ends.forScratch [] Inv count 30
    ⟨by simp,SameOn.refl⟩ ?_ ?_ (by intros; light_side)
    (by simp) (by simp) hlen ?_) ?_
  · intro j loc mem hj hInv
    obtain ⟨hwritten,hkeep⟩ := hInv
    obtain ⟨hr,hrank⟩ := hread j hj
    have hreq : mem ((requests : ℤ)+(j : ℤ)).toNat = (rank j : ℤ) := by
      rw [show ((requests : ℤ)+(j : ℤ)).toNat = requests+j by omega,
        hkeep _ (by unfold Outside Apart at *; omega), hrank]
    have hreqNat : mem (requests+j) = (rank j : ℤ) := by
      rw [hkeep _ (by unfold Outside Apart at *; omega),hrank]
    have hfreq : mem ((src : ℤ)+(rank j : ℤ)).toNat = μ (src+rank j) := by
      rw [show ((src : ℤ)+(rank j : ℤ)).toNat = src+rank j by omega,
        hkeep _ (by unfold Outside Apart at *; omega)]
    have hfreqNat : mem (src+rank j) = μ (src+rank j) :=
      hkeep _ (by unfold Outside Apart at *; omega)
    have hfit := hvalue j hj
    light_store (dst+j) (μ (src+rank j)) using hreq,hreqNat,hfreq,hfreqNat,hfit,Nat.cast_add
    refine ⟨?_,hkeep.write (by unfold Outside; omega) _⟩
    intro i hi
    dsimp only
    obtain rfl | hlt : i = j ∨ i < j := by omega
    · rw [Function.update_self]
    · rw [Function.update_of_ne (by omega),hwritten _ hlt]
  · intro loc mem h
    exact Ends.setTo (count : ℤ) ⟨rfl,h⟩ (by light_side) (by light_time)
  · simp only [Expr.cost]
    omega
  · light_time

/-- The transform of a word-bounded input stays within its padded volume times
the input bound, so the indexed reader can copy signed coefficients verbatim. -/
theorem walshCoefficient_abs_le {bits : ℕ} (input : (Fin bits → Bool) → ℤ)
    (frequency : Fin bits → Bool) {B : ℕ} (hinput : ∀ a, |input a| ≤ (B : ℤ)) :
    |∑ a, binaryWalsh a frequency * input a| ≤ ((2^bits*B : ℕ) : ℤ) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _a : Fin bits → Bool, (B : ℤ) := by
      apply Finset.sum_le_sum
      intro a _
      have hsign : |(binaryWalsh a frequency : ℤ)| = 1 := by
        unfold binaryWalsh
        rw [Finset.abs_prod]
        apply Finset.prod_eq_one
        intro i _
        split <;> simp
      simpa only [abs_mul, hsign, one_mul] using hinput a
    _ = _ := by simp

theorem walshGatherCoefficients_meets
    {lim : Limits} {P : Program} {d entry requests count src bits dst B : ℕ} {μ : ℕ → ℤ}
    (input : (Fin bits → Bool) → ℤ) (frequency : ℕ → Fin bits → Bool)
    (he : P[entry]? = some walshGatherBody) (hspace : (lim.space : ℤ) ≤ lim.word)
    (hrequests : requests+count ≤ lim.space) (hsrc : src+2^bits ≤ lim.space)
    (hdst : dst+count ≤ lim.space)
    (hrd : Apart requests count dst count) (hsd : Apart src (2^bits) dst count)
    (hfit : ((2^bits*B : ℕ) : ℤ) ≤ lim.word) (hinput : ∀ a, |input a| ≤ (B : ℤ))
    (hrequestsRead : ∀ j < count, μ (requests+j) = ((walshWordIndex bits (frequency j)).val : ℤ))
    (htransform : ∀ f, μ (src+(walshWordIndex bits f).val) = ∑ a, binaryWalsh a f * input a) :
    Meets lim P entry d [requests,count,src,dst] μ (walshGatherTime count) (fun ret mem =>
      ret = (count : ℤ) ∧ (∀ i < count, mem (dst+i) = ∑ a, binaryWalsh a (frequency i) * input a) ∧
      SameOutside μ mem dst count) := by
  let rank := fun j => (walshWordIndex bits (frequency j)).val
  have hvalues (j : ℕ) (_hj : j < count) : |μ (src+rank j)| ≤ lim.word := by
    rw [show μ (src+rank j) = _ from htransform (frequency j)]
    exact (walshCoefficient_abs_le input (frequency j) hinput).trans hfit
  refine (walshGather_meets rank he hspace hrequests hsrc hdst hrd hsd
    (fun j hj => ⟨(walshWordIndex bits (frequency j)).isLt, hrequestsRead j hj⟩) hvalues).mono le_rfl ?_
  rintro ret mem ⟨hret, hmem, hframe⟩
  exact ⟨hret, fun j hj => (hmem j hj).trans (htransform (frequency j)), hframe⟩

theorem oraclePackedWalshOperand_abs_le_one {x : OracleInst} {index : ℕ} [NeZero x.p]
    (layout : OraclePackedLayout x index) (μ : ℕ → ℤ) (h : FoldMiddle layout.middleBits)
    (right : Bool) (a : Fin layout.outerBits → Bool) :
    |(if right then layout.right μ h a else layout.left μ h a)| ≤ (1 : ℤ) := by
  cases hm : layout.middleDecode h <;> cases ha : layout.outerDecode a <;> cases right <;>
    simp [OraclePackedLayout.left, OraclePackedLayout.right, fullFoldWalshLeftOperand,
      fullFoldWalshRightOperand, hm, ha] <;> split <;> decide

theorem oraclePackedWalshCoefficient_padding {x : OracleInst} {index : ℕ} [NeZero x.p]
    (layout : OraclePackedLayout x index) (μ : ℕ → ℤ) {h : FoldMiddle layout.middleBits}
    (hm : layout.middleDecode h = none) (right : Bool) (f : Fin layout.outerBits → Bool) :
    (∑ a, binaryWalsh a f * (if right then layout.right μ h a else layout.left μ h a)) = 0 := by
  cases right <;> simp [OraclePackedLayout.left, OraclePackedLayout.right,
    fullFoldWalshLeftOperand, fullFoldWalshRightOperand, hm]

/-- The requested coefficient in the row-major output of either encoder batch. -/
def walshBatchCoefficientRank {bits : ℕ} (row : ℕ) (f : Fin bits → Bool) : ℕ :=
  row*2^bits + (walshWordIndex bits f).val

theorem walshBatchCoefficientRank_lt {bits rows row : ℕ} (hrow : row < rows)
    (f : Fin bits → Bool) : walshBatchCoefficientRank row f < rows*2^bits := by
  calc
    _ < row*2^bits + 2^bits := Nat.add_lt_add_left (walshWordIndex bits f).isLt _
    _ = (row+1)*2^bits := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ hrow

/-- The batch output can be read in the selector's request order with one
machine pass, even when requests interleave rows or repeat a coefficient. -/
theorem walshGatherBatchCoefficients_meets
    {lim : Limits} {P : Program} {d entry requests count src rows bits dst B : ℕ} {μ : ℕ → ℤ}
    (input : ℕ → (Fin bits → Bool) → ℤ) (row : ℕ → ℕ) (frequency : ℕ → Fin bits → Bool)
    (he : P[entry]? = some walshGatherBody) (hspace : (lim.space : ℤ) ≤ lim.word)
    (hrequests : requests+count ≤ lim.space) (hsrc : src+rows*2^bits ≤ lim.space)
    (hdst : dst+count ≤ lim.space)
    (hrd : Apart requests count dst count) (hsd : Apart src (rows*2^bits) dst count)
    (hfit : ((2^bits*B : ℕ) : ℤ) ≤ lim.word)
    (hinput : ∀ r < rows, ∀ a, |input r a| ≤ (B : ℤ)) (hrow : ∀ j < count, row j < rows)
    (hrequestsRead : ∀ j < count,
      μ (requests+j) = (walshBatchCoefficientRank (row j) (frequency j) : ℤ))
    (htransform : ∀ r < rows, ∀ f, μ (src+walshBatchCoefficientRank r f) =
      ∑ a, binaryWalsh a f * input r a) :
    Meets lim P entry d [requests,count,src,dst] μ (walshGatherTime count) (fun ret mem =>
      ret = (count : ℤ) ∧ (∀ j < count,
        mem (dst+j) = ∑ a, binaryWalsh a (frequency j) * input (row j) a) ∧
      SameOutside μ mem dst count) := by
  let rank := fun j => walshBatchCoefficientRank (row j) (frequency j)
  have hvalues (j : ℕ) (hj : j < count) : |μ (src+rank j)| ≤ lim.word := by
    rw [show μ (src+rank j) = _ from htransform (row j) (hrow j hj) (frequency j)]
    exact (walshCoefficient_abs_le (input (row j)) (frequency j) (hinput _ (hrow j hj))).trans hfit
  refine (walshGather_meets rank he hspace hrequests hsrc hdst hrd hsd
    (fun j hj => ⟨walshBatchCoefficientRank_lt (hrow j hj) _, hrequestsRead j hj⟩) hvalues).mono le_rfl ?_
  rintro ret mem ⟨hret, hmem, hframe⟩
  exact ⟨hret, fun j hj => (hmem j hj).trans (htransform (row j) (hrow j hj) (frequency j)), hframe⟩

end APSPResearch

end

/-! ### merged from `OracleWalshMiddleDescriptors` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Emit the unpadded middle-coordinate schedule. Vertices are outermost,
and residues for each vertex are in increasing order. -/
def walshMiddleDescriptorsBody : Stmt :=
  .for 4 (v 2) (.for 5 (v 3)
    (.set 6 (v 0 +' k 2 *' (v 4 *' v 3 +' v 5)) ;;
      .store (v 6) (v 1 +' v 4) ;;
      .store (v 6 +' k 1) (v 5))) ;;
  .set 0 (v 2 *' v 3)

def walshMiddleDescriptorsTime (vertices p : ℕ) : ℕ :=
  vertices*(55*p+20)+20

set_option maxHeartbeats 1000000 in
theorem walshMiddleDescriptors_meets
    {lim : Limits} {P : Program} {d entry dst start vertices p : ℕ} {μ : ℕ → ℤ}
    (hEntry : P[entry]? = some walshMiddleDescriptorsBody)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hTwo : (2 : ℤ) ≤ lim.word)
    (hFit : dst+2*(vertices*p) ≤ lim.space)
    (hVertex : ((start+vertices : ℕ) : ℤ) ≤ lim.word)
    (hMod : (p : ℤ) ≤ lim.word) :
    Meets lim P entry d [dst,start,vertices,p] μ (walshMiddleDescriptorsTime vertices p)
      (fun ret out => ret = ((vertices*p : ℕ) : ℤ) ∧
        (∀ i < vertices, ∀ r < p, out (dst+2*(i*p+r)) = ((start+i : ℕ) : ℤ) ∧
          out (dst+2*(i*p+r)+1) = (r : ℤ)) ∧
        SameOutside μ out dst (2*(vertices*p))) := by
  apply Meets.of_body hEntry
  let inv (j : ℕ) (mem : ℕ → ℤ) :=
    (∀ i < vertices, ∀ r < p, i*p+r < j →
      mem (dst+2*(i*p+r)) = ((start+i : ℕ) : ℤ) ∧ mem (dst+2*(i*p+r)+1) = (r : ℤ)) ∧
    SameOutside μ mem dst (2*(vertices*p))
  have hVertexWord : (vertices : ℤ) ≤ lim.word := by omega
  unfold walshMiddleDescriptorsBody walshMiddleDescriptorsTime
  refine Ends.next (vertices*(55*p+20)+10)
    (Ends.forScratch [5,6] (fun i => inv (i*p)) vertices (55*p+10) ?_ ?_ ?_
      (by intros; light_side) (by simp) (by simp) hVertexWord ?_) ?_
  · exact ⟨by simp,SameOn.refl⟩
  · intro i loc mem hi hiInv
    refine Ends.forScratch [6] (fun r => inv (i*p+r)) p 45 ?_ ?_ ?_
      (by intros; light_side) (by simp) (by simp) hMod ?_
    · simpa only [Nat.add_zero] using hiInv
    · intro r rloc mem' hr hInv
      have hNext : i*p+p ≤ vertices*p := by
        simpa only [Nat.succ_eq_add_one,Nat.add_mul,Nat.one_mul] using
          Nat.mul_le_mul_right p (Nat.succ_le_of_lt hi)
      have hk : i*p+r < vertices*p := by omega
      let addr := dst+2*(i*p+r)
      have hAddr : addr+1 < lim.space := by dsimp [addr]; omega
      unfold inv at hInv ⊢
      obtain ⟨hDone,hFrame⟩ := hInv
      light_set (addr : ℤ) using addr,Nat.cast_add,Nat.cast_mul
      light_store addr ((start+i : ℕ) : ℤ) using addr,Nat.cast_add
      light_store (addr+1) (r : ℤ) using Nat.cast_add
      refine ⟨?_,?_⟩
      · intro a ha b hb hidx
        dsimp only
        by_cases he : a*p+b = i*p+r
        · have hEq : a = i := by
            rcases lt_trichotomy a i with hlt | hEq | hgt
            · have ht : (a+1)*p ≤ i*p := Nat.mul_le_mul_right p (by omega)
              rw [Nat.add_mul,Nat.one_mul] at ht
              omega
            · exact hEq
            · have ht : (i+1)*p ≤ a*p := Nat.mul_le_mul_right p (by omega)
              rw [Nat.add_mul,Nat.one_mul] at ht
              omega
          subst a
          have hEq : b = r := by omega
          subst b
          exact ⟨by rw [Function.update_of_ne (by dsimp [addr]; omega),Function.update_self],
            Function.update_self _ _ _⟩
        · have hIdx : a*p+b < i*p+r := by omega
          obtain ⟨hA,hB⟩ := hDone a ha b hb hIdx
          refine ⟨?_,?_⟩ <;> rw [Function.update_of_ne (by dsimp [addr]; omega),
            Function.update_of_ne (by dsimp [addr]; omega)]
          · exact hA
          · exact hB
      · intro j hj
        dsimp only
        unfold Outside at hj
        rw [Function.update_of_ne (by dsimp [addr]; omega),
          Function.update_of_ne (by dsimp [addr]; omega)]
        exact hFrame j hj
    · intro _ mem' hm
      simpa only [Nat.succ_eq_add_one,Nat.add_mul,Nat.one_mul] using hm
    · simp [Expr.cost]
      omega
  · intro loc out hOut
    have hRet : ((vertices*p : ℕ) : ℤ) ≤ lim.word := by omega
    refine Ends.setTo ((vertices*p : ℕ) : ℤ) ?_ (by light_side [Nat.cast_mul]) (by light_time)
    refine ⟨rfl,?_,hOut.2⟩
    intro a ha b hb
    have hn : a*p+p ≤ vertices*p := by
      simpa only [Nat.succ_eq_add_one,Nat.add_mul,Nat.one_mul] using
        Nat.mul_le_mul_right p (Nat.succ_le_of_lt ha)
    exact hOut.1 a ha b hb (by omega)
  · simp [Expr.cost]
    have hh := Nat.mul_le_mul_left vertices (show 1+(55*p+10)+7 ≤ 55*p+20 by omega)
    omega
  · light_time

def walshMiddleBlockStart (x : OracleInst) (index : ℕ) : ℕ :=
  index/(x.n*x.n)*x.s

def walshMiddleBlockVertices (x : OracleInst) (index : ℕ) : ℕ :=
  min x.s (x.n-walshMiddleBlockStart x index)

theorem walshMiddleModRank {p : ℕ} [NeZero p] (r : ZMod p) :
    ((ZMod.finEquiv p).toEquiv.symm r).val = r.val := by
  cases p with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ p => rfl

/-- Canonical packed middle indices use row-major vertex/residue order. -/
theorem walshMiddleBlock_rank {x : OracleInst} {index : ℕ} [NeZero x.p]
    (job : FullFoldWalshRequest.blockIndices x index × ZMod x.p) :
    ((OraclePackedLayout.middleRank (x := x) (index := index)) job).val =
      (job.1.val-walshMiddleBlockStart x index)*x.p+job.2.val := by
  change ((ZMod.finEquiv x.p).toEquiv.symm job.2).val +
    x.p*(job.1.val-walshMiddleBlockStart x index) = _
  rw [walshMiddleModRank]
  ac_rfl

/-- Interpret descriptor rows in exactly the order of the packed middle rank.
The same relation serves the left and right batch loaders. -/
theorem walshMiddleDescriptors_batchSpec {x : OracleInst} {index dst : ℕ} [NeZero x.p]
    (layout : OraclePackedLayout x index) {mem : ℕ → ℤ}
    (hRows : ∀ i < walshMiddleBlockVertices x index, ∀ r < x.p,
      mem (dst+2*(i*x.p+r)) = ((walshMiddleBlockStart x index+i : ℕ) : ℤ) ∧
      mem (dst+2*(i*x.p+r)+1) = (r : ℤ)) :
    ∀ j : Fin (walshMiddleBlockVertices x index*x.p),
      let job := (OraclePackedLayout.middleRank (x := x) (index := index)).symm j
      mem (dst+2*j.val) = (job.1.val : ℤ) ∧
      mem (dst+2*j.val+1) = (job.2.val : ℤ) ∧
      layout.middleDecode (layout.middleEmbed job) = some job := by
  intro j
  let job := (OraclePackedLayout.middleRank (x := x) (index := index)).symm j
  have hRank : (job.1.val-walshMiddleBlockStart x index)*x.p+job.2.val = j.val := by
    rw [← walshMiddleBlock_rank job]
    exact congrArg Fin.val (Equiv.apply_symm_apply _ j)
  have hVertex := Finset.mem_filter.mp job.1.property
  have hSize : job.1.val-walshMiddleBlockStart x index < walshMiddleBlockVertices x index := by
    have hn := Finset.mem_range.mp hVertex.1
    have hLo : walshMiddleBlockStart x index ≤ job.1.val := hVertex.2.1
    have hHi := hVertex.2.2
    rw [Nat.add_mul,Nat.one_mul] at hHi
    unfold walshMiddleBlockVertices
    have hHi' : job.1.val < walshMiddleBlockStart x index+x.s := hHi
    exact lt_min (by omega) (by omega)
  have hLo : walshMiddleBlockStart x index ≤ job.1.val := hVertex.2.1
  obtain ⟨hLeft,hRight⟩ := hRows _ hSize _ (ZMod.val_lt job.2)
  rw [hRank, Nat.add_sub_of_le hLo] at hLeft
  rw [hRank] at hRight
  exact ⟨hLeft,hRight,(decodeWalshAddress_correct _ _ layout.middleFits job _).2 rfl⟩

/-- A live block supplies its ordinal, matrix dimension, block width, and
prime. Compute the start and truncate the final block before emitting rows. -/
def walshMiddleNativeBlockBody (pDesc : ℕ) : Stmt :=
  .set 5 (v 1 *' v 3) ;;
  .set 6 (v 2 -' v 5) ;;
  .ite (v 6 <' v 3) (.call pDesc [v 0,v 5,v 6,v 4] 0)
    (.call pDesc [v 0,v 5,v 3,v 4] 0)

set_option maxHeartbeats 1000000 in
theorem walshMiddleNativeBlock_meets
    {x : OracleInst} [NeZero x.p] {block : ℕ}
    (layout : OraclePackedLayout x (block*(x.n*x.n)))
    {lim : Limits} {P : Program} {d entry pDesc dst : ℕ} {μ : ℕ → ℤ}
    (hEntry : P[entry]? = some (walshMiddleNativeBlockBody pDesc))
    (hDesc : P[pDesc]? = some walshMiddleDescriptorsBody)
    (hDepth : d < lim.depth) (hN : 0 < x.n)
    (hLive : block*x.s ≤ x.n)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hTwo : (2 : ℤ) ≤ lim.word)
    (hNW : (x.n : ℤ) ≤ lim.word) (_hSW : (x.s : ℤ) ≤ lim.word)
    (hPW : (x.p : ℤ) ≤ lim.word) (_hBW : (block : ℤ) ≤ lim.word)
    (hFit : dst+2*(walshMiddleBlockVertices x (block*(x.n*x.n))*x.p) ≤ lim.space) :
    let index := block*(x.n*x.n)
    let vertices := walshMiddleBlockVertices x index
    Meets lim P entry d [dst,block,x.n,x.s,x.p] μ (walshMiddleDescriptorsTime vertices x.p+45)
      (fun ret out => ret = ((vertices*x.p : ℕ) : ℤ) ∧
        (∀ j : Fin (vertices*x.p),
          let job := (OraclePackedLayout.middleRank (x := x) (index := index)).symm j
          out (dst+2*j.val) = (job.1.val : ℤ) ∧
          out (dst+2*j.val+1) = (job.2.val : ℤ) ∧
          layout.middleDecode (layout.middleEmbed job) = some job) ∧
        SameOutside μ out dst (2*(vertices*x.p))) := by
  dsimp only
  let index := block*(x.n*x.n)
  let vertices := walshMiddleBlockVertices x index
  let start := block*x.s
  let remaining := x.n-start
  have hStart : walshMiddleBlockStart x index = start := by
    unfold walshMiddleBlockStart index start
    rw [Nat.mul_div_cancel _ (Nat.mul_pos hN hN)]
  have hCount : vertices = min x.s remaining := by
    unfold vertices walshMiddleBlockVertices remaining
    rw [hStart]
  have hRemaining : ((remaining : ℕ) : ℤ) = (x.n : ℤ)-(start : ℤ) :=
    Nat.cast_sub hLive
  have hStartW : (start : ℤ) ≤ lim.word := by omega
  have hRemainingW : (remaining : ℤ) ≤ lim.word := by omega
  have hEnd : ((start+vertices : ℕ) : ℤ) ≤ lim.word := by
    have hc : vertices ≤ remaining := by rw [hCount]; exact min_le_right _ _
    omega
  change dst+2*(vertices*x.p) ≤ lim.space at hFit
  have hDescExec := walshMiddleDescriptors_meets (d := d+1) (μ := μ) hDesc hSpace hTwo hFit hEnd hPW
  apply Meets.of_body hEntry
  unfold walshMiddleNativeBlockBody
  light_set (start : ℤ) using start,Nat.cast_mul
  light_set (remaining : ℤ) using hRemaining
  refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
  · intro hc
    have hc' : (remaining : ℤ) < (x.s : ℤ) := by
      simpa [Cond.Holds,Expr.val,frame,setLocal,update_frame_setLocal] using hc
    have hlen : vertices = remaining := hCount.trans (min_eq_right (by omega))
    refine Ends.callTo hDescExec ?_ (by light_side [hlen]) hDepth
      (by light_time [vertices,index,pow_two])
    rintro ret out ⟨hret,hRows,hKeep⟩
    exact ⟨hret,walshMiddleDescriptors_batchSpec layout (by rw [show walshMiddleBlockStart x (block*(x.n*x.n)) = start from hStart]; exact hRows),hKeep⟩
  · intro hc
    have hc' : ¬ (remaining : ℤ) < (x.s : ℤ) := by
      simpa [Cond.Holds,Expr.val,frame,setLocal,update_frame_setLocal] using hc
    have hlen : vertices = x.s := hCount.trans (min_eq_left (by omega))
    refine Ends.callTo hDescExec ?_ (by light_side [hlen]) hDepth
      (by light_time [vertices,index,pow_two])
    rintro ret out ⟨hret,hRows,hKeep⟩
    exact ⟨hret,walshMiddleDescriptors_batchSpec layout (by rw [show walshMiddleBlockStart x (block*(x.n*x.n)) = start from hStart]; exact hRows),hKeep⟩

end APSPResearch

end

/-! ### merged from `OracleWalshSideInverse` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- The original common square side can share a factor with a trial from
the same prime interval. Here the factors 3 and 5 lie in [3,6). -/
theorem oracleRoundedSideCounterexample :
    ¬ Nat.Coprime (rationalPowerBlockSize ((2*3)^2) 1 2) (3*5) := by decide

def oracleUnitSide (p : ℕ) : ℕ := 2^Nat.clog 4 p

private theorem oracleSideRound_lt {base n : ℕ} (hb : 1 < base) (hn : 0 < n) :
    base^Nat.clog base n < base*n := by
  by_cases h : 1 < n
  · have hp : 0 < Nat.clog base n :=
      (Nat.lt_clog_iff_pow_lt hb).2 (by simpa using h)
    have hpred := Nat.pow_pred_clog_lt_self hb h
    have he : Nat.clog base n = Nat.clog base n-1+1 := by omega
    calc
      _ = base^(Nat.clog base n-1)*base :=
        (congrArg (fun k : ℕ => base^k) he).trans (pow_succ base _)
      _ < _ := by
        rw [Nat.mul_comm base n]
        exact Nat.mul_lt_mul_of_pos_right (by simpa only [Nat.pred_eq_sub_one] using hpred) (by omega)
  · have he : n=1 := by omega
    simpa [he] using hb

theorem oracleUnitSide_bounds {p : ℕ} (hp : 0 < p) :
    0 < oracleUnitSide p ∧ oracleUnitSide p ≤ p ∧
    p ≤ oracleUnitSide p*oracleUnitSide p ∧ oracleUnitSide p*oracleUnitSide p < 4*p := by
  let k := Nat.clog 4 p
  let side := 2^k
  have hsq : side*side = 4^k := by simp [side,← mul_pow]
  have hlo : p ≤ side*side := hsq ▸ Nat.le_pow_clog (by decide : 1 < 4) p
  have hhi : side*side < 4*p := hsq ▸ oracleSideRound_lt (by decide : 1 < 4) hp
  have hs : side ≤ p := by
    by_cases h : k < 2
    · have hk : k=0 ∨ k=1 := by omega
      rcases hk with hk | hk
      · simpa [side,hk] using (show 1 ≤ p by omega)
      · have hh : 1 < p := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 4)).1
          (show 0 < Nat.clog 4 p by omega)
        simpa [side,hk] using (show 2 ≤ p by omega)
    · have hk : 4 ≤ side := by
        exact Nat.pow_le_pow_right (show 0 < (2 : ℕ) by decide) (by omega : 2 ≤ k)
      by_contra hs
      have hm := Nat.mul_le_mul_right side hk
      omega
  exact ⟨by dsimp [oracleUnitSide]; positivity,hs,hlo,hhi⟩

theorem oracleUnitSide_coprime {p : ℕ} (hp : Odd p) : (oracleUnitSide p).Coprime p :=
  Nat.Coprime.pow_left _ hp.coprime_two_left

/-- The shape is shared by all blocks of a single trial. Its side is a unit
for odd moduli and never exceeds the actual trial modulus. -/
def oracleUnitPackedLayout (x : OracleInst) (index : ℕ) (hp : 0 < x.p) :
    OraclePackedLayout x index where
  side := oracleUnitSide x.p
  middleBits := Nat.clog 4 (x.s*x.p)
  outerBits := Nat.clog 2 (x.n*oracleUnitSide x.p)
  sidePos := (oracleUnitSide_bounds hp).1
  squareFits := (oracleUnitSide_bounds hp).2.2.1
  middleFits := by
    have hh := Nat.le_pow_clog (by decide : 1 < (4 : ℕ)) (x.s*x.p)
    rw [show 4^Nat.clog 4 (x.s*x.p) =
      2^Nat.clog 4 (x.s*x.p)*2^Nat.clog 4 (x.s*x.p) from mul_pow (2 : ℕ) 2 _] at hh
    exact (Nat.mul_le_mul_right _ (min_le_left _ _)).trans hh
  outerFits := Nat.le_pow_clog (by decide) _

theorem oracleUnitPackedLayout_volume {x : OracleInst} {index : ℕ} (hn : 0 < x.n)
    (hs : 0 < x.s) (hp : 0 < x.p) :
    let layout := oracleUnitPackedLayout x index hp
    2^layout.outerBits < 2*x.n*layout.side ∧
      2^layout.middleBits*2^layout.middleBits < 4*x.s*x.p := by
  dsimp only [oracleUnitPackedLayout]
  constructor
  · simpa [Nat.mul_assoc] using oracleSideRound_lt (by decide : 1 < 2)
      (Nat.mul_pos hn (oracleUnitSide_bounds hp).1)
  · rw [← mul_pow]
    simpa [Nat.mul_assoc] using oracleSideRound_lt (by decide : 1 < 4) (Nat.mul_pos hs hp)

def oracleOddHalf (p v : ℕ) : ℕ := (v+(v%2)*p)/2

theorem oracleOddHalf_spec {p v : ℕ} (hOdd : Odd p) (hv : v < p) :
    oracleOddHalf p v < p ∧ 2*oracleOddHalf p v = v+(v%2)*p := by
  have hp : p%2=1 := (Nat.odd_iff.mp hOdd)
  have hv' : v%2=0 ∨ v%2=1 := by omega
  unfold oracleOddHalf
  rcases hv' with he | he
  · simp only [he,zero_mul,Nat.add_zero]
    omega
  · simp only [he,one_mul]
    omega

/-- Divide a reduced residue by two modulo an odd modulus, using the same
verified remainder and exact quotient blocks as the folded oracle. -/
def oracleOddHalfBody (pMod pQuot : ℕ) : Stmt :=
  .call pMod [v 0,k 2,v 2] 5 ;;
  .call pQuot [v 0 +' v 5 *' v 1,k 2,v 3,v 4] 0

def oracleOddHalfTime (p bits : ℕ) : ℕ :=
  43*(Nat.log 2 (p+1)+1)+exactQuotientTime bits+90

theorem oracleOddHalf_meets
    {lim : Limits} {P : Program} {d entry pMod pQuot p v fr powers bits : ℕ}
    {μ : ℕ → ℤ}
    (he : P[entry]? = some (oracleOddHalfBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hdepth : d < lim.depth) (hmod : Emod.Pre lim 2 p fr) (hOdd : Odd p) (hv : v < p)
    (hpow : Seg μ powers (powList 2 bits)) (hregion : powers+bits ≤ fr)
    (hfit : p ≤ 2^bits) (hword : (2 : ℤ)*(2 : ℤ)^bits ≤ lim.word) :
    Meets lim P entry d [v,p,fr,powers,bits] μ (oracleOddHalfTime p bits) (fun ret mem =>
      ret = (oracleOddHalf p v : ℤ) ∧ Kept μ mem fr ∧ Seg mem powers (powList 2 bits)) := by
  apply Meets.of_body he
  obtain ⟨hhalf,heq⟩ := oracleOddHalf_spec hOdd hv
  have hfloor := hmod.word
  have hspace := hmod.space
  have hfree := hmod.free
  have hn : (0 : ℤ) ≤ v := by positivity
  have hax : |(v : ℤ)| ≤ (p : ℤ) := by rw [abs_of_nonneg hn]; omega
  have htime : emodTime (v : ℤ).natAbs 2 ≤ 43*(Nat.log 2 (p+1)+1)+34 := by
    have ht := emodRounds_le (M := 2) hv.le
    simpa [emodTime,Int.natAbs_natCast] using Nat.add_le_add_right (Nat.mul_le_mul_left 43 ht) 34
  have h := emod_meets (μ := μ) (d := d+1) hm hmod hax
  unfold oracleOddHalfBody oracleOddHalfTime
  light_call h using htime with ret mem hpost
  obtain ⟨hr,hkeep⟩ := hpost
  have hr' : ret = ((v%2 : ℕ) : ℤ) := by simpa only [Int.natCast_emod,Nat.cast_ofNat] using hr
  clear hr
  subst ret
  have hpow' : Seg mem powers (powList 2 bits) := by
    apply hpow.congr
    intro i hi
    rw [length_powList] at hi
    exact hkeep _ (by omega)
  have hmul : ((v%2 : ℕ) : ℤ)*(p : ℤ) ≤ p := by
    exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast (show v%2 ≤ 1 by omega))
  have hMul0 : 0 ≤ ((v : ℤ)%2)*(p : ℤ) := mul_nonneg (Int.emod_nonneg _ (by decide)) (by positivity)
  have hMulW : ((v : ℤ)%2)*(p : ℤ) ≤ p := by simpa only [Int.natCast_emod,Nat.cast_ofNat] using hmul
  have hcast : (v : ℤ)+((v%2 : ℕ) : ℤ)*(p : ℤ) = (2 : ℤ)*(oracleOddHalf p v : ℤ) := by
    exact_mod_cast heq.symm
  have hcastz : (v : ℤ)+((v : ℤ)%2)*(p : ℤ) = (2 : ℤ)*(oracleOddHalf p v : ℤ) := by
    simpa only [Int.natCast_emod,Nat.cast_ofNat] using hcast
  have hf' := exactQuotient_meets (d := d+1) (scale := 2) hq (by decide)
    (lt_of_lt_of_le hhalf hfit) hpow' (by omega) hspace hword
  refine Ends.callTo hf' ?_ (by light_side [hcast,hcastz]) hdepth (by light_time)
  rintro result out ⟨hRet,rfl⟩
  exact ⟨hRet,hkeep,hpow'⟩

def oraclePowTwoInvValue (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => oracleOddHalf p (oraclePowTwoInvValue p j)

theorem oraclePowTwoInvValue_spec {p : ℕ} (hOdd : Odd p) (hp : 1 < p) (j : ℕ) :
    oraclePowTwoInvValue p j < p ∧
      ((2 : ℤ)^j : ZMod p) * (oraclePowTwoInvValue p j : ZMod p) = 1 := by
  induction j with
  | zero => simp [oraclePowTwoInvValue,hp]
  | succ j ih =>
    obtain ⟨hlt,heq⟩ := oracleOddHalf_spec hOdd ih.1
    refine ⟨hlt,?_⟩
    have hc := congrArg (fun n : ℕ => (n : ZMod p)) heq
    push_cast at hc
    simp only [ZMod.natCast_self,mul_zero,add_zero] at hc
    simp only [Int.cast_ofNat,pow_succ,oraclePowTwoInvValue,mul_assoc]
    rw [hc]
    simpa only [Int.cast_pow,Int.cast_ofNat] using ih.2

/-- Iterate modular halving to obtain the inverse of (2^j). Only the
remainder scratch may change. -/
def oraclePowTwoInverseBody (pHalf : ℕ) : Stmt :=
  .set 5 (k 1) ;;
  .for 6 (v 1) (.call pHalf [v 5,v 0,v 2,v 3,v 4] 5) ;;
  .set 0 (v 5)

def oraclePowTwoInverseTime (p exponent bits : ℕ) : ℕ :=
  exponent*(oracleOddHalfTime p bits+30)+25

theorem oraclePowTwoInverse_meets
    {lim : Limits} {P : Program} {d entry pHalf pMod pQuot p exponent fr powers bits : ℕ}
    {μ : ℕ → ℤ}
    (he : P[entry]? = some (oraclePowTwoInverseBody pHalf))
    (hh : P[pHalf]? = some (oracleOddHalfBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hdepth : d+1 < lim.depth) (hmod : Emod.Pre lim 2 p fr)
    (hOdd : Odd p) (hp : 1 < p)
    (hpow : Seg μ powers (powList 2 bits)) (hregion : powers+bits ≤ fr)
    (hfit : p ≤ 2^bits) (hword : (2 : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hexp : (exponent : ℤ) ≤ lim.word) :
    Meets lim P entry d [p,exponent,fr,powers,bits] μ (oraclePowTwoInverseTime p exponent bits)
      (fun ret mem => 0 ≤ ret ∧ ret < (p : ℤ) ∧
        ((2 : ℤ)^exponent : ZMod p) * (ret : ZMod p) = 1 ∧ Kept μ mem fr) := by
  apply Meets.of_body he
  let f := oraclePowTwoInvValue p
  let Inv (j : ℕ) (σ : State) : Prop :=
    ∃ mem : ℕ → ℤ, σ = ⟨frame [p,exponent,fr,powers,bits,f j,j],mem⟩ ∧
      Kept μ mem fr ∧ Seg mem powers (powList 2 bits)
  have hspace := hmod.space
  have hfree := hmod.free
  have hw := hmod.word
  let cost := oracleOddHalfTime p bits
  unfold oraclePowTwoInverseBody oraclePowTwoInverseTime
  light_set (1 : ℤ) using cost
  have hloop : Ends lim P d (.for 6 (v 1) (.call pHalf [v 5,v 0,v 2,v 3,v 4] 5))
      ⟨frame [p,exponent,fr,powers,bits,1],μ⟩ (exponent*(cost+30)+6) (Inv exponent) := by
    refine Ends.for Inv exponent (cost+20) ?_ ?_ ?_ ?_ hexp ?_
    · refine ⟨μ,?_,SameOn.refl,hpow⟩
      simp [f,oraclePowTwoInvValue,update_frame_setLocal,setLocal]
    · intro j σ hj _ hInv
      obtain ⟨mem,rfl,hframe,hpow'⟩ := hInv
      have hv := (oraclePowTwoInvValue_spec hOdd hp j).1
      have hCall := oracleOddHalf_meets (d := d+1) hh hm hq hdepth hmod hOdd hv hpow' hregion hfit hword
      change Meets lim P pHalf (d+1) [f j,p,fr,powers,bits] mem cost _ at hCall
      refine Ends.callTo hCall ?_ (by light_side) (by omega) (by light_time)
      rintro ret out ⟨hret,hkeep,hSeg⟩
      refine ⟨rfl,out,?_,hframe.trans hkeep,hSeg⟩
      change ret = (f (j+1) : ℤ) at hret
      simp [hret,update_frame_setLocal,setLocal,Nat.cast_add]
    · intro σ _ h
      exact h
    · rintro j σ _ _ ⟨mem,rfl,_,_⟩
      light_side
    · simp only [Expr.cost]
      have hMul := Nat.mul_le_mul_left exponent (show 1+(cost+20)+7 ≤ cost+30 by omega)
      omega
  refine Ends.pieceThen hloop ?_ (by light_time [cost])
  intro σ hInv
  obtain ⟨mem,rfl,hframe,hpow'⟩ := hInv
  obtain ⟨hv,hInv⟩ := oraclePowTwoInvValue_spec hOdd hp exponent
  have hV : (f exponent : ℤ) < p := by exact_mod_cast hv
  light_set (f exponent : ℤ) using cost
  change 0 ≤ (f exponent : ℤ) ∧ (f exponent : ℤ) < (p : ℤ) ∧
    ((2 : ℤ)^exponent : ZMod p) * ((f exponent : ℤ) : ZMod p) = 1 ∧ Kept μ mem fr
  refine ⟨by positivity,hV,?_,hframe⟩
  simpa only [f,Int.cast_natCast] using hInv

/-- Convert the runtime inverse product certificate to the unit and inverse
pair expected by the right sparse operand encoder. -/
theorem oracleUnitSide_runtime_unit {p : ℕ} {ret : ℤ}
    (h : ((2 : ℤ)^(Nat.clog 4 p) : ZMod p) * (ret : ZMod p) = 1) :
    ∃ unit : (ZMod p)ˣ, (unit : ZMod p) = (oracleUnitSide p : ℕ) ∧
      (ret : ZMod p) = ((unit⁻¹ : (ZMod p)ˣ) : ZMod p) := by
  have h' : (oracleUnitSide p : ZMod p) * (ret : ZMod p) = 1 := by
    simpa [oracleUnitSide] using h
  exact ⟨Units.mkOfMulEqOne _ _ h',rfl,rfl⟩

end APSPResearch

end

/-! ### merged from `SelectorPhysicalBands` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open APSP.PriceCertificate Light.Filter2

/-- A physical suffix chooses a good private set and two bits at every
ordinary site. Each axis uses one instance of this suffix space. -/
abbrev SelectorPhysicalSuffix {M k : ℕ} (good : Finset (WalshBandBlock M k)) :=
  (↥good) × (Fin k → Bool) × (Fin k → Bool)

def selectorPhysicalBandWidth {M k : ℕ} (good : Finset (WalshBandBlock M k)) : ℕ :=
  good.card * 4^k

theorem selectorPhysicalSuffix_card {M k : ℕ} (good : Finset (WalshBandBlock M k)) :
    Fintype.card (SelectorPhysicalSuffix good) = selectorPhysicalBandWidth good := by
  simp only [SelectorPhysicalSuffix,selectorPhysicalBandWidth,Fintype.card_prod,Fintype.card_coe,
    Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  rw [← mul_pow]
  rfl

noncomputable def selectorPhysicalSuffixRank {M k : ℕ} (good : Finset (WalshBandBlock M k)) :
    SelectorPhysicalSuffix good ≃ Fin (selectorPhysicalBandWidth good) :=
  (Fintype.equivFin _).trans (finCongr (selectorPhysicalSuffix_card good))

/-- Choosing both locator matrices deterministically retains a constant
fraction of the full binomial band, even at the exact integral aspect. -/
noncomputable def selectorPhysicalGoodCatalog (M k : ℕ) : Finset (WalshBandBlock M k) :=
  Finset.univ.filter (fun q =>
    binaryLocatorGood (deterministicBinaryLocatorMatrices M k Finset.univ) q = true)

theorem selectorPhysicalGoodCatalog_density (M k : ℕ) :
    (81/1024 : ℝ)*((M+k).choose M : ℕ) ≤ (selectorPhysicalGoodCatalog M k).card := by
  have h := deterministicBinaryLocatorMatrices_goodCount M k Finset.univ
  have hh : (81/1024 : ℚ)*((M+k).choose M : ℕ) ≤ (selectorPhysicalGoodCatalog M k).card := by
    simpa only [selectorPhysicalGoodCatalog,binaryLocatorGood_iff,Finset.card_univ,
      Fintype.card_finset_len,Fintype.card_fin] using h
  have hr : (((81/1024 : ℚ)*((M+k).choose M : ℕ) : ℚ) : ℝ) ≤
      (((selectorPhysicalGoodCatalog M k).card : ℚ) : ℝ) := Rat.cast_le.mpr hh
  simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using hr

theorem selectorPhysicalBandWidth_density {M k : ℕ} (good : Finset (WalshBandBlock M k))
    (hGood : (81/1024 : ℝ)*((M+k).choose M : ℕ) ≤ good.card) :
    (81/1024 : ℝ)*selectorPrivateBandWidth (M+k) M ≤ selectorPhysicalBandWidth good := by
  unfold selectorPrivateBandWidth selectorPhysicalBandWidth
  rw [Nat.add_sub_cancel_left]
  push_cast
  simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_right hGood (show (0 : ℝ) ≤ 4^k by positivity)

theorem selectorPhysicalBandWidth_pos {M k : ℕ} (good : Finset (WalshBandBlock M k))
    (hGood : (81/1024 : ℝ)*((M+k).choose M : ℕ) ≤ good.card) :
    0 < selectorPhysicalBandWidth good := by
  have hc : (0 : ℝ) < ((M+k).choose M : ℕ) := by exact_mod_cast Nat.choose_pos (by omega : M ≤ M+k)
  have hp := (mul_pos (by norm_num : (0 : ℝ) < 81/1024) hc).trans_le hGood
  exact Nat.mul_pos (by exact_mod_cast hp) (by positivity)

def selectorPhysicalBandCount (N width : ℕ) : ℕ := N ⌈/⌉ width

theorem selectorPhysicalBandCount_pad {N width : ℕ} (hw : 0 < width) :
    N ≤ selectorPhysicalBandCount N width*width ∧
    selectorPhysicalBandCount N width*width < N+width := by
  constructor
  · exact Nat.le_ceilDiv_mul hw
  · unfold selectorPhysicalBandCount
    rw [Nat.ceilDiv_eq_add_pred_div]
    have hd := Nat.div_mul_le_self (N+width-1) width
    omega

/-- The last, possibly incomplete band costs less than one full band.
Under the band-fit guard the padding generates at most a factor two. -/
theorem selectorPhysicalBandCount_le {N width : ℕ} (hw : 0 < width) (hFit : width ≤ N) :
    (selectorPhysicalBandCount N width : ℝ) ≤ 2*(N : ℝ)/width := by
  apply (le_div_iff₀ (by exact_mod_cast hw : (0 : ℝ) < width)).mpr
  exact_mod_cast (show selectorPhysicalBandCount N width*width ≤ 2*N by
    have hh := (selectorPhysicalBandCount_pad (N := N) hw).2
    omega)

theorem selectorPhysicalBandAspect_grid (g : ℕ) :
    1000*(1000*g+9107*g) = 10107*(1000*g) := by ring

/-- Assemble the original one-dimensional address from a band and its
local rank. Beyond the live axis no address is returned. -/
def selectorPhysicalBandDecode (N width band rank : ℕ) : Option (Fin N) :=
  if h : band*width+rank < N then some ⟨band*width+rank,h⟩ else none

theorem selectorPhysicalBandRoute {N width : ℕ} (hw : 0 < width) (i : Fin N) :
    i.val/width < selectorPhysicalBandCount N width ∧ i.val%width < width ∧
      selectorPhysicalBandDecode N width (i.val/width) (i.val%width) = some i := by
  have hDiv : i.val/width*width+i.val%width = i.val := by
    simpa only [Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div i.val width
  have hPad := (selectorPhysicalBandCount_pad (N := N) hw).1
  refine ⟨?_,Nat.mod_lt _ hw,?_⟩
  · by_contra h
    have hmul := Nat.mul_le_mul_right width (Nat.le_of_not_gt h)
    have hi := i.isLt
    omega
  · simp [selectorPhysicalBandDecode,hDiv,i.isLt]

/-- Finite high startup inventory over all ordered physical band pairs.
The constant reflects the two padded axes and the good-set density.
The remaining factors are exactly those in the descendant inventory. -/
theorem selectorPhysicalBands_descendantInventory_le
    {N M k p : ℕ} (good : Finset (WalshBandBlock M k)) (hm : 0 < M)
    (hGood : (81/1024 : ℝ)*((M+k).choose M : ℕ) ≤ good.card)
    (hFit : selectorPhysicalBandWidth good ≤ N) (hp : 5*p ≤ 2*(M+k)+1) :
    let L := M+k
    let c := (L : ℝ)/M
    let v := 1-(p : ℝ)/(2*M)
    let S := ∑ code, alignedMaskBlockSize
      (fun _ : Unit => (Finset.univ : Finset (Fin (2*L)))) (fun _ => p) code
    let bands := selectorPhysicalBandCount N (selectorPhysicalBandWidth good)
    (bands : ℝ)^2*(S : ℝ) ≤
      (2048/81 : ℝ)^2*((p : ℝ)+1)*((L : ℝ)+1)^2*(N : ℝ)^2*
        ((4 : ℝ)^M)^(-PriceTreeReplay.realPrimeGain c v) := by
  intro L c v S bands
  let B := (selectorPrivateBandWidth L M : ℝ)
  let W := (selectorPhysicalBandWidth good : ℝ)
  let Q := ((p : ℝ)+1)*((L : ℝ)+1)^2
  let G := ((4 : ℝ)^M)^(-PriceTreeReplay.realPrimeGain c v)
  have hWidth : 0 < selectorPhysicalBandWidth good := selectorPhysicalBandWidth_pos good hGood
  have hCount : (bands : ℝ)*W ≤ 2*(N : ℝ) :=
    (le_div_iff₀ (by dsimp [W]; exact_mod_cast hWidth : 0 < W)).mp (selectorPhysicalBandCount_le hWidth hFit)
  have hB : (81/1024 : ℝ)*B ≤ W := selectorPhysicalBandWidth_density good hGood
  have hProduct : (bands : ℝ)*B ≤ (2048/81 : ℝ)*N := by
    have hm := mul_le_mul_of_nonneg_left hB (show 0 ≤ (bands : ℝ) by positivity)
    linarith only [hCount,hm]
  have hS : (S : ℝ) ≤ Q*B^2*G := selectorDescendantInventory_gain_le hm (by omega : M ≤ L) hp
  calc
    _ ≤ (bands : ℝ)^2*(Q*B^2*G) := by gcongr
    _ = Q*((bands : ℝ)*B)^2*G := by ring
    _ ≤ Q*((2048/81 : ℝ)*N)^2*G := by gcongr
    _ = _ := by dsimp [Q,G]; ring

/-- Convert a local band rank to the existing native pretransform
outer decoder. The partial last band decodes to none at dummy entries. -/
def OraclePackedLayout.physicalBandDecode {x : OracleInst} {index : ℕ}
    (layout : OraclePackedLayout x index) (width band rank : ℕ) : Option (Fin x.n × Fin layout.side) :=
  (selectorPhysicalBandDecode (x.n*layout.side) width band rank).map finProdFinEquiv.symm

theorem OraclePackedLayout.physicalBandDecode_native {x : OracleInst} {index : ℕ}
    (layout : OraclePackedLayout x index) (width band rank : ℕ)
    (live : band*width+rank < x.n*layout.side) :
    layout.physicalBandDecode width band rank =
      layout.outerDecode ((walshWordIndex layout.outerBits).symm
        ⟨band*width+rank,live.trans_le layout.outerFits⟩) := by
  simp [OraclePackedLayout.physicalBandDecode,selectorPhysicalBandDecode,
    OraclePackedLayout.outerDecode,decodeWalshAddress,live]

theorem OraclePackedLayout.physicalBandDecode_padding {x : OracleInst} {index : ℕ}
    (layout : OraclePackedLayout x index) (width band rank : ℕ)
    (padding : x.n*layout.side ≤ band*width+rank) :
    layout.physicalBandDecode width band rank = none := by
  simp [OraclePackedLayout.physicalBandDecode,selectorPhysicalBandDecode,not_lt.mpr padding]

/-- Local left and right operand sources reuse the packed native
pretransform formula. In the partial band both sources vanish at padding. -/
def OraclePackedLayout.physicalBandSource {x : OracleInst} [NeZero x.p] {index : ℕ}
    (layout : OraclePackedLayout x index) (right : Bool) (μ : ℕ → ℤ)
    {M k : ℕ} (good : Finset (WalshBandBlock M k)) (e : SelectorPhysicalSuffix good ≃ Fin (selectorPhysicalBandWidth good))
    (band : ℕ) (suffix : SelectorPhysicalSuffix good) (h : FoldMiddle layout.middleBits) : ℤ :=
  let decode : SelectorPhysicalSuffix good → Option (Fin x.n × Fin layout.side) :=
    fun s => layout.physicalBandDecode (selectorPhysicalBandWidth good) band (e s).val
  if right then
    fullFoldWalshRightOperand (FullFoldWalshRequest.blockIndices x index) (oraclePackedRight x μ)
      x.p layout.side layout.side layout.middleDecode decode h suffix
  else
    fullFoldWalshLeftOperand (FullFoldWalshRequest.blockIndices x index) (oraclePackedLeft x μ)
      x.p layout.side layout.middleDecode decode h suffix

theorem OraclePackedLayout.physicalBandSource_native {x : OracleInst} [NeZero x.p] {index : ℕ}
    (layout : OraclePackedLayout x index) (right : Bool) (μ : ℕ → ℤ)
    {M k : ℕ} (good : Finset (WalshBandBlock M k)) (e : SelectorPhysicalSuffix good ≃ Fin (selectorPhysicalBandWidth good))
    (band : ℕ) (suffix : SelectorPhysicalSuffix good) (h : FoldMiddle layout.middleBits)
    (live : band*selectorPhysicalBandWidth good+(e suffix).val < x.n*layout.side) :
    let a := (walshWordIndex layout.outerBits).symm
      ⟨band*selectorPhysicalBandWidth good+(e suffix).val,live.trans_le layout.outerFits⟩
    layout.physicalBandSource right μ good e band suffix h =
      if right then layout.right μ h a else layout.left μ h a := by
  dsimp only
  simp only [OraclePackedLayout.physicalBandSource, OraclePackedLayout.right, OraclePackedLayout.left,
    fullFoldWalshRightOperand,fullFoldWalshLeftOperand,OraclePackedLayout.physicalBandDecode_native _ _ _ _ live]

theorem OraclePackedLayout.physicalBandSource_padding {x : OracleInst} [NeZero x.p] {index : ℕ}
    (layout : OraclePackedLayout x index) (right : Bool) (μ : ℕ → ℤ)
    {M k : ℕ} (good : Finset (WalshBandBlock M k)) (e : SelectorPhysicalSuffix good ≃ Fin (selectorPhysicalBandWidth good))
    (band : ℕ) (suffix : SelectorPhysicalSuffix good) (h : FoldMiddle layout.middleBits)
    (padding : x.n*layout.side ≤ band*selectorPhysicalBandWidth good+(e suffix).val) :
    layout.physicalBandSource right μ good e band suffix h = 0 := by
  cases hm : layout.middleDecode h <;>
    simp [OraclePackedLayout.physicalBandSource,fullFoldWalshLeftOperand,fullFoldWalshRightOperand,
      hm,OraclePackedLayout.physicalBandDecode_padding _ _ _ _ padding]

/-- The pretransform source now has exactly the band-local dimensions
used by the checked good-set Walsh contraction. Its middle geometry
is unchanged from the original native layout. -/
def OraclePackedLayout.physicalWalshBand {x : OracleInst} [NeZero x.p] {index : ℕ}
    (layout : OraclePackedLayout x index) (right : Bool) (μ : ℕ → ℤ) {k : ℕ}
    (good : Finset (WalshBandBlock layout.middleBits k))
    (e : SelectorPhysicalSuffix good ≃ Fin (selectorPhysicalBandWidth good)) (band : ℕ) :
    WalshBandTransform ℤ layout.middleBits k :=
  fun Q normal a h => if hQ : Q ∈ good then
    layout.physicalBandSource right μ good e band (⟨Q,hQ⟩,normal,a) h else 0

/-- Route a genuine requested outer index without changing its native
row or digit. The proof also bounds the selected band number. -/
theorem OraclePackedLayout.physicalWalshBand_route {x : OracleInst} [NeZero x.p] {index : ℕ}
    (layout : OraclePackedLayout x index) (right : Bool) (μ : ℕ → ℤ) {k : ℕ}
    (good : Finset (WalshBandBlock layout.middleBits k))
    (e : SelectorPhysicalSuffix good ≃ Fin (selectorPhysicalBandWidth good))
    (hw : 0 < selectorPhysicalBandWidth good) (addr : Fin x.n × Fin layout.side)
    (h : FoldMiddle layout.middleBits) :
    let r := (finProdFinEquiv addr).val
    let width := selectorPhysicalBandWidth good
    let band := r/width
    let localAddr := e.symm ⟨r%width,Nat.mod_lt _ hw⟩
    band < selectorPhysicalBandCount (x.n*layout.side) width ∧
      layout.physicalWalshBand right μ good e band localAddr.1.val localAddr.2.1 localAddr.2.2 h =
        if right then layout.right μ h (layout.outerEmbed addr) else layout.left μ h (layout.outerEmbed addr) := by
  intro r width band localAddr
  have hRank : (e localAddr).val = r%width := by simp [localAddr]
  have hIndex : band*width+(e localAddr).val = r := by
    rw [hRank]
    dsimp [band]
    simpa only [Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div r width
  have hLive : band*width+(e localAddr).val < x.n*layout.side := hIndex ▸ (finProdFinEquiv addr).isLt
  refine ⟨(selectorPhysicalBandRoute hw (finProdFinEquiv addr)).1,?_⟩
  have hSrc := layout.physicalBandSource_native right μ good e band localAddr h hLive
  have heq : (walshWordIndex layout.outerBits).symm
      ⟨band*width+(e localAddr).val,hLive.trans_le layout.outerFits⟩ = layout.outerEmbed addr := by
    change (walshWordIndex layout.outerBits).symm _ =
      (walshWordIndex layout.outerBits).symm (Fin.castLE layout.outerFits (finProdFinEquiv addr))
    exact congrArg _ (Fin.ext hIndex)
  dsimp only at hSrc
  rw [heq] at hSrc
  simpa only [OraclePackedLayout.physicalWalshBand,dif_pos localAddr.1.property] using hSrc

/-- For a fitting positive local ordinary-site count, the native
transform is strictly wider. Its existing global stride cannot be used
as the width of a local Walsh transform. -/
theorem OraclePackedLayout.physicalBand_outerBits_lt {x : OracleInst} {index : ℕ}
    (layout : OraclePackedLayout x index) {M k : ℕ} (good : Finset (WalshBandBlock M k))
    (hk : 0 < k) (hg : 0 < good.card)
    (hFit : selectorPhysicalBandWidth good ≤ x.n*layout.side) :
    k < layout.outerBits := by
  have hWidth : 4^k ≤ selectorPhysicalBandWidth good := by
    unfold selectorPhysicalBandWidth
    simpa using Nat.mul_le_mul_right (4^k) (show 1 ≤ good.card by omega)
  have hStrict : 2^k < 4^k := Nat.pow_lt_pow_left (by decide) (by omega)
  by_contra he
  have hPow : 2^layout.outerBits ≤ 2^k :=
    Nat.pow_le_pow_right (by decide) (by omega)
  exact (not_le.mpr hStrict) (hWidth.trans (hFit.trans (layout.outerFits.trans hPow)))

end APSPResearch

end

/-! ### merged from `SelectorPhysicalBandRequest` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light.Filter2 APSP.PriceCertificate
open scoped Matrix

namespace OraclePackedLayout

variable {x : OracleInst} {index : ℕ} [NeZero x.p] (layout : OraclePackedLayout x index)

noncomputable def physicalRequest {k : ℕ}
    (mem : ℕ → ℤ) (hn : 0 < x.n)
    (good : Finset (WalshBandBlock layout.middleBits k))
    (order : SelectorPhysicalSuffix good ≃ Fin (selectorPhysicalBandWidth good))
    (hw : 0 < selectorPhysicalBandWidth good)
    (ΓL ΓR : Matrix (Fin layout.middleBits) (Fin layout.middleBits) (ZMod 2))
    (ΞL ΞR : Matrix (Fin k) (Fin k) (ZMod 2))
    (hΓL : IsUnit ΓL) (hΓR : IsUnit ΓR) (hΞL : IsUnit ΞL) (hΞR : IsUnit ΞR)
    (leaf : AlignedRawHalf layout.middleBits k × AlignedRawHalf layout.middleBits k → FoldLeaf k) :
    FullFoldWalshRequest layout.middleBits k :=
  let pos := layout.positions mem hn
  let width := selectorPhysicalBandWidth good
  let leftRank := (finProdFinEquiv pos.1).val
  let rightRank := (finProdFinEquiv pos.2).val
  let leftAddr := order.symm ⟨leftRank%width,Nat.mod_lt _ hw⟩
  let rightAddr := order.symm ⟨rightRank%width,Nat.mod_lt _ hw⟩
  let aL := leftAddr.2.2
  let aR := rightAddr.2.2
  {
    normalL := leftAddr.2.1
    normalR := rightAddr.2.1
    signsL := (walshVectorEquiv k).symm (ΞLᵀ *ᵥ walshVectorEquiv k aR)
    signsR := (walshVectorEquiv k).symm (ΞRᵀ *ᵥ walshVectorEquiv k aL)
    middle := Equiv.prodCongr (binaryWalshMatrixEquiv ΓL hΓL) (binaryWalshMatrixEquiv ΓR hΓR)
    freqL := binaryWalshMatrixEquiv ΞR hΞR
    freqR := binaryWalshMatrixEquiv ΞL hΞL
    left := fun h a => layout.physicalWalshBand false mem good order (leftRank/width)
      leftAddr.1.val leftAddr.2.1 a h
    right := fun h a => layout.physicalWalshBand true mem good order (rightRank/width)
      rightAddr.1.val rightAddr.2.1 a h
    locL := aL
    locR := aR
    signL := binaryWalsh_matrixLocator ΞL hΞL aR
    signR := binaryWalsh_matrixLocator ΞR hΞR aL
    leaf := leaf
  }

/-- The local transform encodes the same requested pair of native rows
and digits as the global layout, with its own ordinary dimension. -/
noncomputable def physicalRequest_represents_fromMatrices {k : ℕ} {mem : ℕ → ℤ} {fr : ℕ}
    (hPre : x.toTriInst.Pre mem fr) (hn : 0 < x.n)
    (good : Finset (WalshBandBlock layout.middleBits k))
    (order : SelectorPhysicalSuffix good ≃ Fin (selectorPhysicalBandWidth good))
    (hw : 0 < selectorPhysicalBandWidth good)
    (ΓL ΓR : Matrix (Fin layout.middleBits) (Fin layout.middleBits) (ZMod 2))
    (ΞL ΞR : Matrix (Fin k) (Fin k) (ZMod 2))
    (hΓL : IsUnit ΓL) (hΓR : IsUnit ΓR) (hΞL : IsUnit ΞL) (hΞR : IsUnit ΞR)
    (leaf : AlignedRawHalf layout.middleBits k × AlignedRawHalf layout.middleBits k → FoldLeaf k) :
    (layout.physicalRequest mem hn good order hw ΓL ΓR ΞL ΞR hΓL hΓR hΞL hΞR leaf).Represents
      x index layout.side := by
  let original := layout.request mem hn (fun _ => false) (fun _ => false)
    ΓL ΓR 1 1 hΓL hΓR isUnit_one isUnit_one (fun _ _ => none)
  let bandRequest := layout.physicalRequest mem hn good order hw ΓL ΓR ΞL ΞR hΓL hΓR hΞL hΞR leaf
  have hRep : original.Represents x index layout.side := layout.request_represents_fromMatrices hPre hn
    (fun _ => false) (fun _ => false) ΓL ΓR 1 1 hΓL hΓR isUnit_one isUnit_one (fun _ _ => none)
  have hL (h : FoldMiddle layout.middleBits) : bandRequest.left h bandRequest.locL = original.left h original.locL := by
    exact (layout.physicalWalshBand_route false mem good order hw (layout.positions mem hn).1 h).2
  have hR (h : FoldMiddle layout.middleBits) : bandRequest.right h bandRequest.locR = original.right h original.locR := by
    exact (layout.physicalWalshBand_route true mem good order hw (layout.positions mem hn).2 h).2
  refine ⟨hRep.embed,?_ ,?_ ,?_⟩
  · intro z
    exact (hL _).trans (hRep.hleft z)
  · intro z
    exact (hR _).trans (hRep.hright z)
  · intro h hpad
    calc
      bandRequest.left h bandRequest.locL*bandRequest.right h bandRequest.locR =
          original.left h original.locL*original.right h original.locR := by rw [hL,hR]
      _ = 0 := hRep.hpadding h hpad

noncomputable def physicalRequest_represents {k : ℕ} {mem : ℕ → ℤ} {fr : ℕ}
    (hPre : x.Pre mem fr) (hn : 0 < x.n)
    (good : Finset (WalshBandBlock layout.middleBits k))
    (order : SelectorPhysicalSuffix good ≃ Fin (selectorPhysicalBandWidth good))
    (hw : 0 < selectorPhysicalBandWidth good)
    (ΓL ΓR : Matrix (Fin layout.middleBits) (Fin layout.middleBits) (ZMod 2))
    (ΞL ΞR : Matrix (Fin k) (Fin k) (ZMod 2))
    (hΓL : IsUnit ΓL) (hΓR : IsUnit ΓR) (hΞL : IsUnit ΞL) (hΞR : IsUnit ΞR)
    (leaf : AlignedRawHalf layout.middleBits k × AlignedRawHalf layout.middleBits k → FoldLeaf k) :
    (layout.physicalRequest mem hn good order hw ΓL ΓR ΞL ΞR hΓL hΓR hΞL hΞR leaf).Represents
      x index layout.side :=
  layout.physicalRequest_represents_fromMatrices hPre.toPre hn good order hw ΓL ΓR ΞL ΞR hΓL hΓR hΞL hΞR leaf

/-- The local Walsh depth, with the native middle dimension left intact,
is the exact exponent of four required by the band-local normalizer. -/
theorem physicalRequest_count_fromMatrices {k : ℕ} {mem : ℕ → ℤ} {fr : ℕ}
    (hPre : x.toTriInst.Pre mem fr) (hn : 0 < x.n) (threshold : ℕ)
    (good : Finset (WalshBandBlock layout.middleBits k))
    (order : SelectorPhysicalSuffix good ≃ Fin (selectorPhysicalBandWidth good))
    (hw : 0 < selectorPhysicalBandWidth good)
    (ΓL ΓR : Matrix (Fin layout.middleBits) (Fin layout.middleBits) (ZMod 2))
    (ΞL ΞR : Matrix (Fin k) (Fin k) (ZMod 2))
    (hΓL : IsUnit ΓL) (hΓR : IsUnit ΓR) (hΞL : IsUnit ΞL) (hΞR : IsUnit ΞR)
    (leaf : AlignedRawHalf layout.middleBits k × AlignedRawHalf layout.middleBits k → FoldLeaf k) :
    let q := layout.physicalRequest mem hn good order hw ΓL ΓR ΞL ΞR hΓL hΓR hΞL hΞR leaf
    q.low threshold+q.high threshold =
      (4 : ℤ)^(layout.middleBits+k)*(blockMajorModularCount x.n x.s x.p x.AB x.BC x.AC index : ℤ) := by
  intro q
  exact q.selected_eq_count x index threshold layout.side layout.side
    (by exact_mod_cast layout.sidePos) (by exact_mod_cast layout.squareFits)
    (layout.physicalRequest_represents_fromMatrices hPre hn good order hw ΓL ΓR ΞL ΞR hΓL hΓR hΞL hΞR leaf)

theorem physicalRequest_count {k : ℕ} {mem : ℕ → ℤ} {fr : ℕ}
    (hPre : x.Pre mem fr) (hn : 0 < x.n) (threshold : ℕ)
    (good : Finset (WalshBandBlock layout.middleBits k))
    (order : SelectorPhysicalSuffix good ≃ Fin (selectorPhysicalBandWidth good))
    (hw : 0 < selectorPhysicalBandWidth good)
    (ΓL ΓR : Matrix (Fin layout.middleBits) (Fin layout.middleBits) (ZMod 2))
    (ΞL ΞR : Matrix (Fin k) (Fin k) (ZMod 2))
    (hΓL : IsUnit ΓL) (hΓR : IsUnit ΓR) (hΞL : IsUnit ΞL) (hΞR : IsUnit ΞR)
    (leaf : AlignedRawHalf layout.middleBits k × AlignedRawHalf layout.middleBits k → FoldLeaf k) :
    let q := layout.physicalRequest mem hn good order hw ΓL ΓR ΞL ΞR hΓL hΓR hΞL hΞR leaf
    q.low threshold+q.high threshold =
      (4 : ℤ)^(layout.middleBits+k)*(blockMajorModularCount x.n x.s x.p x.AB x.BC x.AC index : ℤ) :=
  layout.physicalRequest_count_fromMatrices hPre.toPre hn threshold good order hw ΓL ΓR ΞL ΞR hΓL hΓR hΞL hΞR leaf

/-- A selected good suffix supplies the concrete invertible
restrictions of the deterministic physical-band matrices. -/
theorem selectorPhysicalGoodCatalog_restrictions {m k : ℕ}
    (Q : WalshBandBlock m k) (hQ : Q ∈ selectorPhysicalGoodCatalog m k) :
    let matrices := deterministicBinaryLocatorMatrices m k Finset.univ
    let e := binaryLocatorIndex m k Q
    IsUnit (binaryColumnSplit e matrices.1).1 ∧
      IsUnit (binaryColumnSplit ((Equiv.sumComm _ _).trans e) matrices.2).1 := by
  intro matrices e
  have h : binaryLocatorGood matrices Q = true := (Finset.mem_filter.mp hQ).2
  have hGood := (binaryLocatorGood_iff_index matrices Q e
    (binaryLocatorIndex_left m k Q) (binaryLocatorIndex_right m k Q)).mp h
  simpa only [Bool.and_eq_true,goodRestriction,decide_eq_true_eq] using hGood

/-- Choose the restrictions from the two routed suffixes themselves.
The layout still uses native middle coordinates. -/
noncomputable def physicalDeterministicRequest (k : ℕ)
    (mem : ℕ → ℤ) (hn : 0 < x.n)
    (order : SelectorPhysicalSuffix (selectorPhysicalGoodCatalog layout.middleBits k) ≃
      Fin (selectorPhysicalBandWidth (selectorPhysicalGoodCatalog layout.middleBits k)))
    (leaf : AlignedRawHalf layout.middleBits k × AlignedRawHalf layout.middleBits k → FoldLeaf k) :
    FullFoldWalshRequest layout.middleBits k :=
  let good := selectorPhysicalGoodCatalog layout.middleBits k
  let hw := selectorPhysicalBandWidth_pos good (selectorPhysicalGoodCatalog_density _ _)
  let pos := layout.positions mem hn
  let leftAddr := order.symm ⟨(finProdFinEquiv pos.1).val%selectorPhysicalBandWidth good,Nat.mod_lt _ hw⟩
  let rightAddr := order.symm ⟨(finProdFinEquiv pos.2).val%selectorPhysicalBandWidth good,Nat.mod_lt _ hw⟩
  let pair := deterministicBinaryLocatorMatrices layout.middleBits k Finset.univ
  let eL := binaryLocatorIndex layout.middleBits k leftAddr.1.val
  let eR := binaryLocatorIndex layout.middleBits k rightAddr.1.val
  let goodL := selectorPhysicalGoodCatalog_restrictions leftAddr.1.val leftAddr.1.property
  let goodR := selectorPhysicalGoodCatalog_restrictions rightAddr.1.val rightAddr.1.property
  layout.physicalRequest mem hn good order hw (binaryColumnSplit eL pair.1).1
    (binaryColumnSplit eR pair.1).1 (binaryColumnSplit ((Equiv.sumComm _ _).trans eL) pair.2).1
    (binaryColumnSplit ((Equiv.sumComm _ _).trans eR) pair.2).1 goodL.1 goodR.1 goodL.2 goodR.2 leaf

theorem physicalDeterministicRequest_count_fromMatrices (k : ℕ) {mem : ℕ → ℤ} {fr : ℕ}
    (hPre : x.toTriInst.Pre mem fr) (hn : 0 < x.n) (threshold : ℕ)
    (order : SelectorPhysicalSuffix (selectorPhysicalGoodCatalog layout.middleBits k) ≃
      Fin (selectorPhysicalBandWidth (selectorPhysicalGoodCatalog layout.middleBits k)))
    (leaf : AlignedRawHalf layout.middleBits k × AlignedRawHalf layout.middleBits k → FoldLeaf k) :
    let q := layout.physicalDeterministicRequest k mem hn order leaf
    q.low threshold+q.high threshold =
      (4 : ℤ)^(layout.middleBits+k)*(blockMajorModularCount x.n x.s x.p x.AB x.BC x.AC index : ℤ) := by
  dsimp only [physicalDeterministicRequest]
  exact layout.physicalRequest_count_fromMatrices hPre hn threshold _ _ _ _ _ _ _ _ _ _ _ leaf

theorem physicalDeterministicRequest_count (k : ℕ) {mem : ℕ → ℤ} {fr : ℕ}
    (hPre : x.Pre mem fr) (hn : 0 < x.n) (threshold : ℕ)
    (order : SelectorPhysicalSuffix (selectorPhysicalGoodCatalog layout.middleBits k) ≃
      Fin (selectorPhysicalBandWidth (selectorPhysicalGoodCatalog layout.middleBits k)))
    (leaf : AlignedRawHalf layout.middleBits k × AlignedRawHalf layout.middleBits k → FoldLeaf k) :
    let q := layout.physicalDeterministicRequest k mem hn order leaf
    q.low threshold+q.high threshold =
      (4 : ℤ)^(layout.middleBits+k)*(blockMajorModularCount x.n x.s x.p x.AB x.BC x.AC index : ℤ) :=
  layout.physicalDeterministicRequest_count_fromMatrices k hPre.toPre hn threshold order leaf

end OraclePackedLayout

end APSPResearch

end

/-! ### merged from `SelectorPhysicalBandRank` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- Store each good set as the binary rank of its characteristic word.
This is the same low-digit-first convention as the Walsh coefficients. -/
def selectorPhysicalGoodMask {M k : ℕ} : WalshBandBlock M k ↪ ℕ where
  toFun Q := (walshWordIndex (M+k) (fun i => decide (i ∈ Q.val))).val
  inj' := by
    intro Q R h
    have hWords := (walshWordIndex (M+k)).injective (Fin.ext h)
    apply Subtype.ext
    ext i
    have hi := congrFun hWords i
    by_cases hQ : i ∈ Q.val <;> by_cases hR : i ∈ R.val <;> simp_all

noncomputable def selectorPhysicalGoodRank {M k : ℕ} (good : Finset (WalshBandBlock M k)) :
    (↥good) ≃ Fin good.card :=
  let masks := good.map selectorPhysicalGoodMask
  (Finset.equivMap selectorPhysicalGoodMask good).trans
    (masks.orderIsoOfFin (Finset.card_map _)).symm.toEquiv

/-- The good-set coordinate is precisely the index in the ascending
catalog of packed masks. -/
theorem selectorPhysicalGoodRank_val {M k : ℕ}
    (good : Finset (WalshBandBlock M k)) (Q : ↥good) :
    (selectorPhysicalGoodRank good Q).val =
      (good.map selectorPhysicalGoodMask).sort.idxOf (selectorPhysicalGoodMask Q.val) := by
  exact Finset.orderIsoOfFin_symm_apply (good.map selectorPhysicalGoodMask)
    (Finset.card_map _) ((Finset.equivMap selectorPhysicalGoodMask good) Q)

/-- A RAM table storing the sorted packed masks can read the selected
good set directly at the quotient returned by the band router. -/
theorem selectorPhysicalGoodRank_read {M k : ℕ}
    (good : Finset (WalshBandBlock M k)) (Q : ↥good) :
    let masks := good.map selectorPhysicalGoodMask
    let i := selectorPhysicalGoodRank good Q
    masks.sort[i.val]'(by rw [Finset.length_sort,Finset.card_map]; exact i.isLt) =
      selectorPhysicalGoodMask Q.val := by
  intro masks i
  refine (Finset.orderEmbOfFin_apply masks (Finset.card_map _) i).symm.trans ?_
  change ((masks.orderIsoOfFin (Finset.card_map _)) i).val = _
  change ((masks.orderIsoOfFin (Finset.card_map _)).toEquiv
    ((masks.orderIsoOfFin (Finset.card_map _)).symm.toEquiv
      ((Finset.equivMap selectorPhysicalGoodMask good) Q))).val = _
  simp

private theorem selectorPhysicalSuffixFold {M k : ℕ} (good : Finset (WalshBandBlock M k)) :
    good.card*(2^k*2^k) = selectorPhysicalBandWidth good := by
  rw [← mul_pow]
  rfl

/-- Store one contiguous block of ordinary labels per mask, using the
catalog's supplied order. The second label is the fast-varying index. -/
def selectorPhysicalSuffixRankOf {M k : ℕ} {good : Finset (WalshBandBlock M k)}
    (order : ↥good ≃ Fin good.card) :
    SelectorPhysicalSuffix good ≃ Fin (selectorPhysicalBandWidth good) :=
  let labels := (Equiv.prodCongr (walshWordIndex k) (walshWordIndex k)).trans finProdFinEquiv
  let packed := (Equiv.prodCongr order labels).trans finProdFinEquiv
  packed.trans (finCongr (selectorPhysicalSuffixFold good))

theorem selectorPhysicalSuffixRankOf_val {M k : ℕ} {good : Finset (WalshBandBlock M k)}
    (order : ↥good ≃ Fin good.card) (s : SelectorPhysicalSuffix good) :
    (selectorPhysicalSuffixRankOf order s).val =
      (order s.1).val*4^k+(walshWordIndex k s.2.1).val*2^k+(walshWordIndex k s.2.2).val := by
  change ((walshWordIndex k s.2.2).val+2^k*(walshWordIndex k s.2.1).val) +
      (2^k*2^k)*(order s.1).val = _
  rw [show (4 : ℕ)^k = 2^k*2^k by rw [← mul_pow]; rfl]
  ring

/-- Decode a suffix using the same mask order used to encode it. -/
theorem selectorPhysicalSuffixRankOf_decode {M k : ℕ} {good : Finset (WalshBandBlock M k)}
    (order : ↥good ≃ Fin good.card) (r : Fin (selectorPhysicalBandWidth good)) :
    let s := (selectorPhysicalSuffixRankOf order).symm r
    (order s.1).val = r.val/4^k ∧
      (walshWordIndex k s.2.1).val = r.val%4^k/2^k ∧
      (walshWordIndex k s.2.2).val = r.val%4^k%2^k := by
  simp only [selectorPhysicalSuffixRankOf,Equiv.symm_trans_apply,finCongr_symm,
    finCongr_apply,finProdFinEquiv_symm_apply,Equiv.prodCongr_symm,
    Equiv.prodCongr_apply,Prod.map_fst,Prod.map_snd,Equiv.apply_symm_apply]
  rw [show (4 : ℕ)^k = 2^k*2^k by rw [← mul_pow]; rfl]
  exact ⟨rfl,rfl,rfl⟩

/-- The original sorted catalog is one instance of the suffix rank. -/
noncomputable def selectorPhysicalSortedSuffixRank {M k : ℕ} (good : Finset (WalshBandBlock M k)) :
    SelectorPhysicalSuffix good ≃ Fin (selectorPhysicalBandWidth good) :=
  selectorPhysicalSuffixRankOf (selectorPhysicalGoodRank good)

theorem selectorPhysicalSortedSuffixRank_val {M k : ℕ} (good : Finset (WalshBandBlock M k))
    (s : SelectorPhysicalSuffix good) :
    (selectorPhysicalSortedSuffixRank good s).val =
      ((good.map selectorPhysicalGoodMask).sort.idxOf (selectorPhysicalGoodMask s.1.val))*4^k +
        (walshWordIndex k s.2.1).val*2^k + (walshWordIndex k s.2.2).val := by
  rw [selectorPhysicalSortedSuffixRank, selectorPhysicalSuffixRankOf_val,
    selectorPhysicalGoodRank_val]

/-- Divide the suffix address by its label-plane width to recover the
sorted good-mask index. The remainder is the local pair of bit labels. -/
theorem selectorPhysicalSortedSuffixRank_decode {M k : ℕ} (good : Finset (WalshBandBlock M k))
    (r : Fin (selectorPhysicalBandWidth good)) :
    let s := (selectorPhysicalSortedSuffixRank good).symm r
    (selectorPhysicalGoodRank good s.1).val = r.val/4^k ∧
      (walshWordIndex k s.2.1).val = r.val%4^k/2^k ∧
      (walshWordIndex k s.2.2).val = r.val%4^k%2^k := by
  exact selectorPhysicalSuffixRankOf_decode (selectorPhysicalGoodRank good) r

end APSPResearch

end

/-! ### merged from `FullFoldAllocatedHost` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Invoke the full host in a disjoint arena computed from the sieve capacity. -/
theorem fullFoldHostArena_of_oracle {P₀ R : Program} {lim : Limits}
    {entry pArenaHost pAuto pCopy pBits pHost pStateInit pStateFill pOuterLoop pOuterStage pInitialized pInit pCeil pSieveInit pSieve pFilter pFill initGuard pStage pUpdate pMark pPrune pMarkBlock pPruneBlock pLoop pRound pTrialScan pRow pChoose pArgmin pSelect pErase pAggr pFinish pOracle pCert pScan pMin pClassify d s cutoff
      time roundTime blocks frame : ℕ} {μ : ℕ → ℤ} {To : List ℕ → ℕ} {need : List ℕ → Need}
    (x : Light.Sec3.AEInst) {floor Q rounds : ℕ} {rate : ℝ}
    (hBlocks : blocks = (x.n+s-1)/s)
    (hentry : (P₀ ++ R)[entry]? = some (fullFoldHostArenaBody pArenaHost))
    (hcutCell : μ frame = (cutoff : ℤ)) (hcutWord : (cutoff : ℤ) ≤ lim.word)
    (hArgs : ∀ i ∈ [x.n,x.U,x.ab,x.bc,x.ac,x.out,s,blocks,initGuard,rounds], (i : ℤ) ≤ lim.word)
    (hSpace : frame+5*(blocks*(x.n*x.n))+x.n*x.n+6*floor+floor*(x.n*x.n) ≤ lim.space)
    (hhostEntry : (P₀ ++ R)[pArenaHost]? = some (primeEqualityCopyOutBody pAuto pCopy))
    (hcopy : (P₀ ++ R)[pCopy]? = some copyBody)
    (hauto : (P₀ ++ R)[pAuto]? = some (primeEqualityAutoBody pBits pHost))
    (hbits : (P₀ ++ R)[pBits]? = some blockBitsBody)
    (hhost : (P₀ ++ R)[pHost]? = some (primeEqualityHostBody pStateInit pOuterLoop))
    (hstateInit : (P₀ ++ R)[pStateInit]? = some (primeEqualityInitBody pStateFill))
    (hstateFill : (P₀ ++ R)[pStateFill]? = some fillBody)
    (hOuterLoop : (P₀ ++ R)[pOuterLoop]? = some (primeEqualityLoopBody pOuterStage))
    (hOuterStage : (P₀ ++ R)[pOuterStage]? = some (primeInitializedStageBody pInit pInitialized))
    (hxFrame : x.Pre μ frame)
    (hMax : (2 : ℤ)^Nat.size (blocks*(x.n*x.n)) ≤ lim.word)
    (hSize : (Nat.size (blocks*(x.n*x.n)) : ℤ) ≤ lim.word)
    (hInitialized : (P₀ ++ R)[pInitialized]? = some (primeEqualityStageBody pStage pUpdate))
    (hinit : (P₀ ++ R)[pInit]? = some (foldedStageInitFromGuardBody pCeil pSieveInit))
    (hceil : (P₀ ++ R)[pCeil]? = some dyadicCeilBody)
    (hsieveInit : (P₀ ++ R)[pSieveInit]? = some (foldedStageInitBody pSieve pFilter pFill))
    (hsieve : (P₀ ++ R)[pSieve]? = some sieveBody)
    (hfilter : (P₀ ++ R)[pFilter]? = some poolFilterBody)
    (hfill : (P₀ ++ R)[pFill]? = some fillBody)
    (hfloorEq : floor = 2^Nat.clog 2 initGuard)
    (hsize : (4*floor+1 : ℕ) ≤ lim.word)
    (hlive : rounds < Q)
    (hQword : (Q : ℤ) ≤ lim.word)
    (hstage : (P₀ ++ R)[pStage]? = some (primeStageBody pLoop pFinish))
    (hfinish : (P₀ ++ R)[pFinish]? = some (primeFinishBody pOracle pCert))
    (hloop : (P₀ ++ R)[pLoop]? = some (primeGreedyLoopBody pRound))
    (hroundEntry : (P₀ ++ R)[pRound]? = some (primeGreedyRoundBody pTrialScan pChoose))
    (hTrialScan : (P₀ ++ R)[pTrialScan]? = some (primeTrialScanBody pRow))
    (hrow : (P₀ ++ R)[pRow]? = some (primeTrialRowBody pOracle pAggr))
    (haggr : (P₀ ++ R)[pAggr]? = some aggrBody)
    (hchoose : (P₀ ++ R)[pChoose]? = some (primeChooseBody pArgmin pSelect))
    (hargmin : (P₀ ++ R)[pArgmin]? = some argminBody)
    (hselect : (P₀ ++ R)[pSelect]? = some (primeSelectBody pErase))
    (herase : (P₀ ++ R)[pErase]? = some primeEraseBody)
    (hQeq : Q = (foldedPrimePoolList floor).length)
    (hprimeWord : ((2*floor : ℕ) : ℤ) ≤ lim.word)
    (hscoreWord : (((x.n*x.n)*(blocks*s)+(x.n*x.n)+Q+1 : ℕ) : ℤ) ≤ lim.word)
    (haggrWord : ((blocks*s+blocks+1 : ℕ) : ℤ) ≤ lim.word)
    (hTick : ∀ q ≤ Q, q*(time+tAggr (x.n*x.n) blocks+150)+tArgmin (x.n*x.n) q+180 ≤ roundTime)
    (hcert : (P₀ ++ R)[pCert]? = some (finalTrialCertBody pScan pClassify))
    (hscan : (P₀ ++ R)[pScan]? = some (trialMinScanBody pOracle pMin))
    (hmin : (P₀ ++ R)[pMin]? = some trialMinUpdateBody)
    (hclass : (P₀ ++ R)[pClassify]? = some trialClassifyBody)
    (horacle : SolvesN oracleTask P₀ pOracle To need)
    (hdepth : d+11 < lim.depth)
    (hs : 1 ≤ s) (hsN : s ≤ x.n)
    (hneedRound : ∀ m ≤ (2*floor)^rounds, (need [x.n,x.U,s,m]).Ok lim (frame+5*(blocks*(x.n*x.n))+x.n*x.n+6*floor+floor*(x.n*x.n)) (d+12))
    (hneedWin : ∀ m ≤ (2*floor)^(rounds+1), (need [x.n,x.U,s,m]).Ok lim (frame+5*(blocks*(x.n*x.n))+x.n*x.n+6*floor+floor*(x.n*x.n)) (d+9))
    (hneedTrial : ∀ m ≤ (2*floor)^(rounds+1), (need [x.n,x.U,s,m]).Ok lim (frame+5*(blocks*(x.n*x.n))+x.n*x.n+6*floor+floor*(x.n*x.n)) (d+11))
    (htime : ∀ m, FullFoldScheduledModulus floor (rounds+1) m → To [x.n,x.U,s,m] ≤ time)
    (hwords : (lim.space : ℤ) ≤ lim.word) (htwo : 2 ≤ lim.word)
    (hproducts : ((((Q-rounds)+cutoff+1)*(s+1) : ℕ) : ℤ) ≤ lim.word)
    (hcut : cutoff ≤ Q-rounds) (hGap : 3*x.U < floor^(cutoff+1))
    (htrialWord : (((2*floor)^(rounds+1) : ℕ) : ℤ) ≤ lim.word) 
    (hRate : 0 ≤ rate) (hHalf : rate ≤ 1/2)
    (hRatio : (cutoff : ℝ) ≤ rate*(Q-rounds : ℕ)) (hEnough : 4*(s : ℝ)*rate^(rounds+1) ≤ 1)
    (huEntry : (P₀ ++ R)[pUpdate]? = some (equalityUpdateBody pMark pPrune))
    (hmEntry : (P₀ ++ R)[pMark]? = some (equalityMarkAllBody pMarkBlock))
    (hpEntry : (P₀ ++ R)[pPrune]? = some (equalityPruneAllBody pPruneBlock))
    (hmBlock : (P₀ ++ R)[pMarkBlock]? = some equalityMarkBlockBody)
    (hpBlock : (P₀ ++ R)[pPruneBlock]? = some equalityPruneBlockBody)
    (hblocks : (blocks : ℤ) ≤ lim.word) :
    let len := blocks*(x.n*x.n)
    let stageTime := dyadicCeilTime initGuard+foldedStageInitTime floor len+14+
      (((rounds*(roundTime+100)+20)+(time+(trialMinScanTime (Q-rounds) len time+
        trialClassifyTime len+25)+60)+80)+2*(blocks*(45*(x.n*x.n)+80)+20)+100)+80
    Meets lim (P₀ ++ R) entry d
      [x.n,x.U,x.ab,x.bc,x.ac,x.out,frame,s,blocks,initGuard,floor,floor,rounds] μ
      ((blockBitsTime len+(fillTime len+fillTime (x.n*x.n)+(Nat.log 2 len+1)*(stageTime+70)+115)+45+
        copyTime (x.n*x.n)+60)+250) (Light.Sec3.aeTask.Post x μ frame) := by
  dsimp only
  have hPos : 0 < floor := by rw [hfloorEq]; positivity
  have hQcap : Q ≤ floor := hQeq ▸ foldedPrimePoolList_length_le hPos
  obtain ⟨hAct,hMarks,hPrefix,hTmp,hTable,hMin,hBase,hWin,hGt,hCnt,hTop,hSpace',
    hDA,hDC,hAC,hSepM,hSepC,hMinApart⟩ :=
    fullFoldHostArena_layout (show floor ≤ 2*floor by omega) hSpace
  have hFrameFit : frame < lim.space := by omega
  refine fullFoldHostArena_meets hentry (by omega) hSpace hwords htwo hFrameFit hArgs hcutCell hcutWord ?_
  dsimp only [fullFoldHostArena]
  let N := x.n*x.n
  let len := blocks*N
  let marks := frame+len
  let protect := marks+N
  let tmp := protect+len
  let base := tmp+2*floor
  let table := base+2*floor
  let winning := table+2*floor
  let mins := winning+len
  let gt := mins+len
  let cnt := gt+floor*N
  let top := cnt+len
  have hTopEq : top = frame+5*(blocks*(x.n*x.n))+x.n*x.n+6*floor+floor*(x.n*x.n) :=
    fullFoldHostArena_top frame N blocks floor floor
  have hRooms : base+Q ≤ winning := le_trans (Nat.add_le_add_left hQcap _) hBase
  have hScores : gt+Q*N ≤ cnt := by
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right N hQcap) gt).trans hCnt
  have hMinApart' : Apart base Q mins len := by
    unfold Apart at hMinApart ⊢
    change base+floor ≤ mins ∨ mins+len ≤ base at hMinApart
    omega
  have hLen : len = (x.n+s-1)/s*(x.n*x.n) := congrArg (·*N) hBlocks
  have hWinGt : winning ≤ gt := by change winning ≤ winning+len+len; omega
  have hProtectBase : protect ≤ base := by change protect ≤ protect+len+2*floor; omega
  have hProtectWin : protect ≤ winning := hProtectBase.trans (by omega)
  have hGtCnt : gt ≤ cnt := Nat.le_add_right ..
  have hCert : protect+len ≤ lim.space := by
    have hTmpLe : tmp ≤ top := by dsimp [top,cnt,gt,mins,winning,table,base]; omega
    exact hTmpLe.trans hSpace'
  exact fullFoldAllEdgesHost_of_oracle (d := d+1) (protect := protect) (guard := mins)
    (act := frame) (marks := marks) (dst := protect) (base := base) (tmp := tmp) (table := table)
    (winning := winning) (mins := mins) (gt := gt) (cnt := cnt) (top := top)
    x rfl hxFrame.n_pos hBlocks hhostEntry hcopy hauto hbits hhost hstateInit hstateFill hOuterLoop
    hOuterStage hxFrame hMax hSize hInitialized hinit hceil hsieveInit hsieve hfilter hfill hfloorEq
    hPrefix hTmp hTable hMin hsize hlive hQword hstage hfinish hloop hroundEntry hTrialScan hrow
    haggr hchoose hargmin hselect herase hQeq hGt (hRooms.trans hWinGt)
    hMinApart' hScores hprimeWord hscoreWord haggrWord hProtectBase hTick
    hcert hscan hmin hclass horacle (by omega) hs hsN hLen
    hProtectWin hWin
    ((Nat.add_le_add_left (Nat.sub_le Q rounds) base).trans hRooms) le_rfl
    (hGt.trans hGtCnt) hTop hSpace'
    (by rw [hTopEq]; exact hneedRound) (by rw [hTopEq]; exact hneedWin)
    (by rw [hTopEq]; exact hneedTrial) htime
    hCert
    hSepM hSepC hwords htwo hproducts hcut hGap htrialWord le_rfl hAct hMarks hRate hHalf hRatio
    hEnough huEntry hmEntry hpEntry hmBlock hpBlock hDA hDC hAC le_rfl
    (Nat.le_add_right ..) ((Nat.le_add_right frame len).trans (Nat.le_add_right marks N)) hblocks

end APSPResearch

end

/-! ### merged from `SelectorPhysicalBandFit` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open APSP.PriceCertificate Light.Filter2

theorem selectorPhysicalBandWidth_le_entropy {M k : ℕ} (good : Finset (WalshBandBlock M k)) :
    (selectorPhysicalBandWidth good : ℝ) ≤ Real.exp (selectorPrivateBandEntropy (M+k) M) := by
  have hcount : good.card ≤ (M+k).choose M := by
    simpa only [WalshBandBlock,Fintype.card_finset_len,Fintype.card_fin] using Finset.card_le_univ good
  have hChoose : (0 : ℝ) < ((M+k).choose M : ℕ) :=
    by exact_mod_cast Nat.choose_pos (by omega : M ≤ M+k)
  have hLog := (log_choose_entropy_bounds (M+k) M (by omega)).2
  have hDensity : (((M+k).choose M : ℕ) : ℝ) ≤ Real.exp (selectionEntropy (M+k) M) := by
    rw [← Real.exp_log hChoose]
    exact Real.exp_le_exp.mpr hLog
  calc
    _ ≤ (((M+k).choose M : ℕ) : ℝ)*(4 : ℝ)^k := by
      unfold selectorPhysicalBandWidth
      push_cast
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcount) (by positivity)
    _ ≤ Real.exp (selectionEntropy (M+k) M)*(4 : ℝ)^k :=
      mul_le_mul_of_nonneg_right hDensity (by positivity)
    _ = _ := by
      unfold selectorPrivateBandEntropy
      rw [Nat.add_sub_cancel_left,Real.exp_add,mul_comm ((k : ℕ) : ℝ) (Real.log 4),
        ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4),Real.rpow_natCast]

theorem selectorPhysicalBand_entropy_grid {g : ℕ} (hg : 0 < g) :
    selectorPrivateBandEntropy (1000*g+9107*g) (1000*g) =
      ((1000*g : ℕ) : ℝ)*Real.log 4*savedFullFoldBandRate := by
  let M : ℝ := ((1000*g : ℕ) : ℝ)
  have hM : 0 < M := by dsimp [M]; positivity
  have hL : ((1000*g+9107*g : ℕ) : ℝ) = (10107/1000 : ℝ)*M := by
    dsimp [M]
    push_cast
    ring
  have hK : ((9107*g : ℕ) : ℝ) = (9107/1000 : ℝ)*M := by
    dsimp [M]
    push_cast
    ring
  have hLog : Real.log 4 = 2*Real.log 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num,Real.log_pow]
    norm_num
  unfold selectorPrivateBandEntropy selectionEntropy savedFullFoldBandRate
  rw [Nat.add_sub_cancel_left,hL,hK,Real.log_mul (by norm_num) hM.ne',
    Real.log_mul (by norm_num) hM.ne',hLog]
  change _ = M*(2*Real.log 2)*_
  change (10107/1000 : ℝ)*M*(Real.log (10107/1000)+Real.log M) -
    M*Real.log M -
    (9107/1000 : ℝ)*M*(Real.log (9107/1000)+Real.log M) +
    (9107/1000 : ℝ)*M*(2*Real.log 2) = _
  field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  <;> ring

/-- The exact grid whose aspect is 10.107 fits whenever the witness's
analytic band-width charge fits in the unpadded native outer axis. -/
theorem selectorPhysicalBandWidth_savedFit {N g : ℕ} (hg : 0 < g)
    (good : Finset (WalshBandBlock (1000*g) (9107*g)))
    (hFit : ((4 : ℝ)^(1000*g))^savedFullFoldBandRate ≤ (N : ℝ)) :
    selectorPhysicalBandWidth good ≤ N := by
  have h := selectorPhysicalBandWidth_le_entropy good
  rw [selectorPhysicalBand_entropy_grid hg, ← Real.log_pow,
    ← Real.rpow_def_of_pos (show 0 < (4 : ℝ)^(1000*g) by positivity)] at h
  exact_mod_cast h.trans hFit

/-- Rounding the packed middle dimension to the common integral grid
preserves the live middle address capacity and loses only a fixed
factor in the padded tensor dimension. -/
def OraclePackedLayout.physicalGrid {x : OracleInst} {index : ℕ} (layout : OraclePackedLayout x index) :
    OraclePackedLayout x index where
  side := layout.side
  middleBits := 1000*selectorPhysicalBandCount layout.middleBits 1000
  outerBits := layout.outerBits
  sidePos := layout.sidePos
  squareFits := layout.squareFits
  middleFits := by
    have hp := (selectorPhysicalBandCount_pad (N := layout.middleBits) (by decide : 0 < 1000)).1
    rw [Nat.mul_comm] at hp
    have hs := Nat.pow_le_pow_right (show 0 < (2 : ℕ) by decide) hp
    exact layout.middleFits.trans (Nat.mul_le_mul hs hs)
  outerFits := layout.outerFits

theorem OraclePackedLayout.physicalGrid_middleVolume {x : OracleInst} {index : ℕ}
    (layout : OraclePackedLayout x index) :
    4^layout.physicalGrid.middleBits ≤ 4^999*4^layout.middleBits := by
  have h := (selectorPhysicalBandCount_pad (N := layout.middleBits) (by decide : 0 < 1000)).2
  rw [Nat.mul_comm] at h
  have hBits : layout.physicalGrid.middleBits ≤ 999+layout.middleBits := by
    change 1000*selectorPhysicalBandCount layout.middleBits 1000 ≤ 999+layout.middleBits
    omega
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) hBits


/-- The packed trial's rounded middle volume, including the fixed
integral-grid padding. -/
theorem selectorPhysicalGrid_witnessVolume_le {x : OracleInst} {index : ℕ}
    (hp : 0 < x.p) (hn : 1 ≤ x.n) (hs : x.s = fullFoldWitnessBlock x.n)
    (phase A : ℝ) (hA : 0 ≤ A) (hUpper : (x.p : ℝ) ≤ A*(x.n : ℝ)^phase) :
    let layout := oracleUnitPackedLayout x index hp
    (4 : ℝ)^layout.physicalGrid.middleBits ≤
      (2*(4 : ℝ)^1000*A)*(x.n : ℝ)^(fullFoldWitnessBlockExponent+phase) := by
  intro layout
  let b := fullFoldWitnessBlockExponent
  let n := (x.n : ℝ)
  have hn0 : 0 < n := by dsimp [n]; exact_mod_cast (show 0 < x.n by omega)
  have hs0 : 0 < x.s := by rw [hs]; exact (fullFoldWitnessBlock_bounds hn).2.2.1
  have hsUpper : (x.s : ℝ) ≤ 2*n^b := by rw [hs]; exact (fullFoldWitnessBlock_bounds hn).2.1
  have hRaw : (4 : ℝ)^layout.middleBits ≤ 4*(x.s : ℝ)*x.p := by
    have h := (oracleUnitPackedLayout_volume (index := index) (by omega : 0 < x.n) hs0 hp).2
    change 2^layout.middleBits*2^layout.middleBits < 4*x.s*x.p at h
    rw [← mul_pow] at h
    exact_mod_cast h.le
  have hGrid : (4 : ℝ)^layout.physicalGrid.middleBits ≤ (4 : ℝ)^999*(4 : ℝ)^layout.middleBits := by
    exact_mod_cast layout.physicalGrid_middleVolume
  calc
    _ ≤ (4 : ℝ)^999*(4*(x.s : ℝ)*x.p) :=
      hGrid.trans (mul_le_mul_of_nonneg_left hRaw (by positivity))
    _ ≤ (4 : ℝ)^999*(4*(2*n^b)*(A*n^phase)) := by gcongr
    _ = _ := by
      rw [show (4 : ℝ)^1000 = 4^999*4 from pow_succ _ _,Real.rpow_add hn0]
      ring

/-- The unpadded outer capacity has only a square-root dependence on the
trial modulus. -/
theorem selectorPhysicalOuter_witnessVolume_le {x : OracleInst} {index : ℕ}
    (hp : 0 < x.p) (hn : 1 ≤ x.n) (phase A : ℝ) (hA : 0 ≤ A)
    (hUpper : (x.p : ℝ) ≤ A*(x.n : ℝ)^phase) :
    let layout := oracleUnitPackedLayout x index hp
    ((x.n*layout.side : ℕ) : ℝ) ≤ (2*A^(1/2 : ℝ))*(x.n : ℝ)^(1+phase/2) := by
  intro layout
  have hn0 : (0 : ℝ) < x.n := by exact_mod_cast (show 0 < x.n by omega)
  have hSq : (layout.side : ℝ)^2 ≤ 4*(x.p : ℝ) := by
    have hs : layout.side*layout.side ≤ 4*x.p := (oracleUnitSide_bounds hp).2.2.2.le
    exact_mod_cast (by simpa only [pow_two] using hs : layout.side^2 ≤ 4*x.p)
  have hRoot := Real.rpow_le_rpow (by positivity : 0 ≤ (layout.side : ℝ)^2)
    (hSq.trans (mul_le_mul_of_nonneg_left hUpper (by norm_num))) (by norm_num : (0 : ℝ) ≤ 1/2)
  have hFour : (4 : ℝ)^(1/2 : ℝ) = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ)^2 by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ (layout.side : ℝ))] at hRoot
  simp only [Nat.cast_ofNat, show (2 : ℝ)*(1/2) = 1 by norm_num, Real.rpow_one] at hRoot
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (by positivity),
    Real.mul_rpow hA (by positivity), ← Real.rpow_mul hn0.le, hFour, mul_one_div] at hRoot
  rw [Nat.cast_mul, Real.rpow_add hn0, Real.rpow_one]
  calc
    _ ≤ (x.n : ℝ)*(2*(A^(1/2 : ℝ)*(x.n : ℝ)^(phase/2))) :=
      mul_le_mul_of_nonneg_left hRoot (by positivity)
    _ = _ := by ring


/-- Once the input exceeds the fixed padding prefactor, the packed
root dimension is bounded by the binary input logarithm. -/
theorem selectorPhysicalGrid_witnessBits_le {x : OracleInst} {index : ℕ}
    (hp : 0 < x.p) (hn : 1 ≤ x.n) (hs : x.s = fullFoldWitnessBlock x.n)
    (phase A : ℝ) (hA : 0 ≤ A) (hUpper : (x.p : ℝ) ≤ A*(x.n : ℝ)^phase)
    (hphase : phase ≤ fullFoldWitnessBlockExponent)
    (hLarge : 2*(4 : ℝ)^1000*A ≤ x.n) :
    (oracleUnitPackedLayout x index hp).physicalGrid.middleBits ≤ Nat.log 2 x.n+1 := by
  let M := (oracleUnitPackedLayout x index hp).physicalGrid.middleBits
  let L := Nat.log 2 x.n+1
  have hnR : (1 : ℝ) ≤ x.n := by exact_mod_cast hn
  have hRate : fullFoldWitnessBlockExponent+phase ≤ 1 := by
    norm_num [fullFoldWitnessBlockExponent] at hphase ⊢
    linarith
  have hDim : (4 : ℝ)^M ≤ (x.n : ℝ)^2 := calc
    _ ≤ (2*(4 : ℝ)^1000*A)*(x.n : ℝ)^(fullFoldWitnessBlockExponent+phase) :=
      selectorPhysicalGrid_witnessVolume_le hp hn hs phase A hA hUpper
    _ ≤ (x.n : ℝ)*(x.n : ℝ) := by
      apply mul_le_mul hLarge _ (by positivity) (by positivity)
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hnR hRate
    _ = _ := (pow_two _).symm
  have hBinary : (x.n : ℝ) ≤ (2 : ℝ)^L := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) x.n).le
  have hFour : (4 : ℝ)^M ≤ (4 : ℝ)^L := calc
    _ ≤ (x.n : ℝ)^2 := hDim
    _ ≤ ((2 : ℝ)^L)^2 := pow_le_pow_left₀ (by positivity) hBinary _
    _ = _ := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  by_contra h
  have hML : L < M := by dsimp [M,L] at *; omega
  exact (not_lt_of_ge hFour) (pow_lt_pow_right₀ (by norm_num) hML)

/-- Use the saved band-fit reserve at the physical grid and the actual
native outer axis. The upper prime-phase prefactor and the fixed grid
padding are both charged to the same explicit reserve. -/
theorem selectorPhysicalBands_witnessFit {x : OracleInst} {index : ℕ}
    (hp : 0 < x.p) (hp' : 1 < x.p) (hn : 1 ≤ x.n)
    (hs : x.s = fullFoldWitnessBlock x.n)
    (phase A : ℝ) (hx : 0 ≤ phase) (hxb : phase ≤ fullFoldWitnessBlockExponent)
    (hLower : (x.n : ℝ)^phase ≤ x.p)
    (hUpper : (x.p : ℝ) ≤ A*(x.n : ℝ)^phase)
    (hReserve : (2*(4 : ℝ)^1000*A)^savedFullFoldBandRate ≤ (x.n : ℝ)^(1/10^12 : ℝ)) :
    let layout := oracleUnitPackedLayout x index hp
    let g := selectorPhysicalBandCount layout.middleBits 1000
    ∀ good : Finset (WalshBandBlock layout.physicalGrid.middleBits (9107*g)),
      selectorPhysicalBandWidth good ≤ x.n*layout.side := by
  intro layout g good
  let b := fullFoldWitnessBlockExponent
  let n := (x.n : ℝ)
  let T := savedFullFoldBandRate
  have hn1 : 1 ≤ n := by dsimp [n]; exact_mod_cast hn
  have hn0 : 0 < n := by linarith
  have hT : 0 ≤ T := by
    unfold T savedFullFoldBandRate
    have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 9107/1000)
      (by norm_num : (9107 : ℝ)/1000 ≤ 10107/1000)
    have hp := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 9107/1000)
    have ht : 0 ≤ (10107/1000 : ℝ)*Real.log (10107/1000) -
        (9107/1000 : ℝ)*Real.log (9107/1000) := by
      linarith only [mul_le_mul_of_nonneg_left hlog (by norm_num : (0 : ℝ) ≤ 10107/1000),hp]
    positivity
  have hA : 0 ≤ A := by
    have hpow : 0 < n^phase := Real.rpow_pos_of_pos hn0 _
    have hprod : 0 ≤ A*n^phase := (by positivity : (0 : ℝ) ≤ x.p).trans hUpper
    exact nonneg_of_mul_nonneg_left hprod hpow
  have hs0 : 0 < x.s := by rw [hs]; exact (fullFoldWitnessBlock_bounds hn).2.2.1
  have hDim := selectorPhysicalGrid_witnessVolume_le (index := index) hp hn hs phase A hA hUpper
  have hSlack := (saved_replay_band_encoder_phases phase hx
    (by norm_num [fullFoldWitnessBlockExponent] at hxb ⊢; exact hxb)).1
  have hSlack' : (1/10^12 : ℝ)+(b+phase)*T ≤ 1+phase/2 := by
    have hr : (1/10^12 : ℝ) < 1+phase/2-(b+phase)*T := by
      norm_num [b,T,fullFoldWitnessBlockExponent] at hSlack ⊢
      exact hSlack
    linarith
  have hSide : n^(phase/2) ≤ layout.side := by
    have hSquare : (x.p : ℝ) ≤ (layout.side : ℝ)^2 := by
      exact_mod_cast (show x.p ≤ layout.side^2 by simpa only [pow_two] using layout.squareFits)
    have hRoot := Real.rpow_le_rpow (by positivity : 0 ≤ n^phase) (hLower.trans hSquare)
      (by norm_num : (0 : ℝ) ≤ 1/2)
    rw [← Real.rpow_mul hn0.le, mul_one_div, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ layout.side)] at hRoot
    simpa only [Nat.cast_ofNat,show (2 : ℝ)*(1/2) = 1 by norm_num,Real.rpow_one] using hRoot
  have hBandFit : ((4 : ℝ)^layout.physicalGrid.middleBits)^T ≤ (x.n*layout.side : ℕ) := by
    calc
      _ ≤ ((2*(4 : ℝ)^1000*A)*n^(b+phase))^T :=
        Real.rpow_le_rpow (by positivity) hDim hT
      _ = (2*(4 : ℝ)^1000*A)^T*n^((b+phase)*T) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hn0.le]
      _ ≤ n^(1/10^12 : ℝ)*n^((b+phase)*T) :=
        mul_le_mul_of_nonneg_right hReserve (by positivity)
      _ ≤ n^(1+phase/2) := by
        rw [← Real.rpow_add hn0]
        exact Real.rpow_le_rpow_of_exponent_le hn1 hSlack'
      _ ≤ _ := by
        rw [Real.rpow_add hn0,Real.rpow_one,Nat.cast_mul]
        exact mul_le_mul_of_nonneg_left hSide hn0.le
  have hBits : 0 < layout.middleBits := by
    change 0 < Nat.clog 4 (x.s*x.p)
    apply (Nat.lt_clog_iff_pow_lt (by decide : 1 < 4)).mpr
    simpa using hp'.trans_le (by simpa using Nat.mul_le_mul_right x.p hs0)
  have hg : 0 < g := by
    have hh := (selectorPhysicalBandCount_pad (N := layout.middleBits) (by decide : 0 < 1000)).1
    change layout.middleBits ≤ g*1000 at hh
    omega
  exact selectorPhysicalBandWidth_savedFit hg good hBandFit

private theorem selectorPrivateBandWidth_mono {M k M' k' : ℕ} (hM : M ≤ M') (hk : k ≤ k') :
    selectorPrivateBandWidth (M+k) M ≤ selectorPrivateBandWidth (M'+k') M' := by
  unfold selectorPrivateBandWidth
  simp only [Nat.add_sub_cancel_left]
  have hChoose : (M+k).choose M ≤ (M'+k').choose M' := by
    calc
      _ ≤ (M+k').choose M := Nat.choose_le_choose M (by omega)
      _ = (M+k').choose k' := by
        simpa only [Nat.add_sub_cancel_left] using (Nat.choose_symm (by omega : M ≤ M+k')).symm
      _ ≤ (M'+k').choose k' := Nat.choose_le_choose k' (by omega)
      _ = _ := by
        simpa only [Nat.add_sub_cancel_left] using Nat.choose_symm (by omega : M' ≤ M'+k')
  exact Nat.mul_le_mul hChoose (Nat.pow_le_pow_right (by decide) hk)

/-- Compare the rounded ordinary-band width at the actual middle bits
with the upward rational grid, without changing any runtime dimension. -/
theorem selectorPhysicalBandWidth_rounded_le_saved {M : ℕ} (hM : 0 < M)
    (good : Finset (WalshBandBlock M (⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊-M))) :
    let g := selectorPhysicalBandCount M 1000
    (selectorPhysicalBandWidth good : ℝ) ≤ ((4 : ℝ)^(1000*g))^savedFullFoldBandRate := by
  intro g
  let L := ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊
  have hM' : M ≤ 1000*g := by
    simpa only [Nat.mul_comm] using (selectorPhysicalBandCount_pad (N := M) (by decide : 0 < 1000)).1
  have hg : 0 < g := by omega
  have hK : L-M ≤ 9107*g := by
    have hL : L ≤ M+9107*g := by
      apply Nat.ceil_le.mpr
      have hr : (M : ℝ) ≤ 1000*(g : ℝ) := by exact_mod_cast hM'
      push_cast
      linarith only [mul_le_mul_of_nonneg_left hr (by norm_num : (0 : ℝ) ≤ 9107/1000)]
    omega
  let full : Finset (WalshBandBlock (1000*g) (9107*g)) := Finset.univ
  have hCard : good.card ≤ (M+(L-M)).choose M := by
    simpa only [WalshBandBlock,Fintype.card_finset_len,Fintype.card_fin,L] using Finset.card_le_univ good
  have hFull : selectorPhysicalBandWidth full = selectorPrivateBandWidth (1000*g+9107*g) (1000*g) := by
    simp only [full,selectorPhysicalBandWidth,selectorPrivateBandWidth,Nat.add_sub_cancel_left,
      Finset.card_univ,WalshBandBlock,Fintype.card_finset_len,Fintype.card_fin]
  have hWidth : selectorPhysicalBandWidth good ≤ selectorPhysicalBandWidth full := by
    rw [hFull]
    have hr := selectorPrivateBandWidth_mono hM' hK
    rw [show selectorPrivateBandWidth (M+(L-M)) M = (M+(L-M)).choose M*4^(L-M) by
      simp [selectorPrivateBandWidth]] at hr
    exact (Nat.mul_le_mul_right (4^(L-M)) hCard).trans hr
  have hGrid := selectorPhysicalBandWidth_le_entropy full
  rw [selectorPhysicalBand_entropy_grid hg, ← Real.log_pow,
    ← Real.rpow_def_of_pos (show 0 < (4 : ℝ)^(1000*g) by positivity)] at hGrid
  exact (by exact_mod_cast hWidth : (selectorPhysicalBandWidth good : ℝ) ≤ selectorPhysicalBandWidth full).trans hGrid

/-- The exact rounded aspect fits using only the upper prime-phase
bound. Factor out the square root of the actual modulus before using
the phase exponent on the remaining positive power. -/
theorem selectorPhysicalBands_witnessFit_rounded {x : OracleInst} {index : ℕ}
    (hp : 0 < x.p) (hp' : 1 < x.p) (hn : 1 ≤ x.n) (hs : x.s = fullFoldWitnessBlock x.n)
    (phase A : ℝ) (hx : 0 ≤ phase) (hxb : phase ≤ fullFoldWitnessBlockExponent)
    (hA : 1 ≤ A) (hUpper : (x.p : ℝ) ≤ A*(x.n : ℝ)^phase)
    (hReserve : (2*(4 : ℝ)^1000*A)^savedFullFoldBandRate ≤ (x.n : ℝ)^(1/10^12 : ℝ)) :
    let layout := oracleUnitPackedLayout x index hp
    let M := layout.middleBits
    let L := ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊
    ∀ good : Finset (WalshBandBlock M (L-M)), selectorPhysicalBandWidth good ≤ x.n*layout.side := by
  intro layout M L good
  let b := fullFoldWitnessBlockExponent
  let n := (x.n : ℝ)
  let T := savedFullFoldBandRate
  let C := 2*(4 : ℝ)^1000
  have hn1 : 1 ≤ n := by dsimp [n]; exact_mod_cast hn
  have hn0 : 0 < n := by linarith
  have hT : 1/2 ≤ T := by
    unfold T savedFullFoldBandRate
    have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 9107/1000)
      (by norm_num : (9107 : ℝ)/1000 ≤ 10107/1000)
    have hlog0 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 9107/1000)
    have ht : 0 ≤ (10107/1000 : ℝ)*Real.log (10107/1000) -
        (9107/1000 : ℝ)*Real.log (9107/1000) := by
      linarith only [mul_le_mul_of_nonneg_left hlog (by norm_num : (0 : ℝ) ≤ 10107/1000),hlog0]
    have hDiv := div_nonneg ht (by positivity : (0 : ℝ) ≤ 2*Real.log 2)
    linarith only [hDiv]
  have hs0 : 0 < x.s := by rw [hs]; exact (fullFoldWitnessBlock_bounds hn).2.2.1
  have hsUpper : (x.s : ℝ) ≤ 2*n^b := by rw [hs]; exact (fullFoldWitnessBlock_bounds hn).2.1
  have hM : 0 < M := by
    change 0 < Nat.clog 4 (x.s*x.p)
    apply (Nat.lt_clog_iff_pow_lt (by decide : 1 < 4)).mpr
    simpa using hp'.trans_le (by simpa using Nat.mul_le_mul_right x.p hs0)
  have hRaw : (4 : ℝ)^M ≤ 4*(x.s : ℝ)*x.p := by
    have h := (oracleUnitPackedLayout_volume (index := index) (by omega : 0 < x.n) hs0 hp).2
    change 2^M*2^M < 4*x.s*x.p at h
    rw [← mul_pow] at h
    exact_mod_cast h.le
  have hGrid : (4 : ℝ)^layout.physicalGrid.middleBits ≤ (4 : ℝ)^999*(4 : ℝ)^M := by
    exact_mod_cast layout.physicalGrid_middleVolume
  have hDim : (4 : ℝ)^layout.physicalGrid.middleBits ≤ C*n^b*x.p := by
    calc
      _ ≤ (4 : ℝ)^999*(4*(x.s : ℝ)*x.p) :=
        hGrid.trans (mul_le_mul_of_nonneg_left hRaw (by positivity))
      _ ≤ (4 : ℝ)^999*(4*(2*n^b)*x.p) := by gcongr
      _ = _ := by
        dsimp only [C]
        rw [show (4 : ℝ)^1000 = 4^999*4 from pow_succ _ _]
        ring
  have hSquare : (x.p : ℝ) ≤ (layout.side : ℝ)^2 := by
    exact_mod_cast (show x.p ≤ layout.side^2 by simpa only [pow_two] using layout.squareFits)
  have hSide : (x.p : ℝ)^(1/2 : ℝ) ≤ layout.side := by
    have h := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ x.p) hSquare
      (by norm_num : (0 : ℝ) ≤ 1/2)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ layout.side)] at h
    simpa only [Nat.cast_ofNat,show (2 : ℝ)*(1/2) = 1 by norm_num,Real.rpow_one] using h
  have hPowA : C^T*A^(T-1/2) ≤ n^(1/10^12 : ℝ) := by
    calc
      _ ≤ C^T*A^T := by gcongr <;> linarith
      _ = (C*A)^T := (Real.mul_rpow (by positivity) (by positivity)).symm
      _ ≤ _ := hReserve
  have hSlack := (saved_replay_band_encoder_phases phase hx
    (by norm_num [fullFoldWitnessBlockExponent] at hxb ⊢; exact hxb)).1
  have hExponent : (1/10^12 : ℝ)+b*T+phase*(T-1/2) ≤ 1 := by
    have hr : (1/10^12 : ℝ) < 1+phase/2-(b+phase)*T := by
      norm_num [b,T,fullFoldWitnessBlockExponent] at hSlack ⊢
      exact hSlack
    nlinarith only [hr]
  have hBand : (selectorPhysicalBandWidth good : ℝ) ≤ n*(layout.side : ℝ) := by
    calc
      _ ≤ ((4 : ℝ)^layout.physicalGrid.middleBits)^T := selectorPhysicalBandWidth_rounded_le_saved hM good
      _ ≤ (C*n^b*x.p)^T := Real.rpow_le_rpow (by positivity) hDim (by linarith)
      _ = C^T*n^(b*T)*((x.p : ℝ)^(T-1/2)*(x.p : ℝ)^(1/2 : ℝ)) := by
        rw [Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul hn0.le,← Real.rpow_add (by exact_mod_cast hp : (0 : ℝ) < x.p)]
        ring_nf
      _ ≤ C^T*n^(b*T)*((A*n^phase)^(T-1/2)*(layout.side : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul (Real.rpow_le_rpow (by positivity) hUpper (by linarith))
          hSide (by positivity) (by positivity)
      _ = (C^T*A^(T-1/2))*n^(b*T+phase*(T-1/2))*(layout.side : ℝ) := by
        have hSplit : (A*n^phase)^(T-1/2) = A^(T-1/2)*(n^phase)^(T-1/2) :=
          Real.mul_rpow (by positivity) (by positivity)
        rw [hSplit,← Real.rpow_mul hn0.le,Real.rpow_add hn0]
        ring
      _ ≤ n^(1/10^12 : ℝ)*n^(b*T+phase*(T-1/2))*(layout.side : ℝ) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPowA (by positivity)) (by positivity)
      _ ≤ _ := by
        rw [← Real.rpow_add hn0]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        simpa only [Real.rpow_one,add_assoc] using Real.rpow_le_rpow_of_exponent_le hn1 hExponent
  dsimp [n] at hBand
  exact_mod_cast hBand

/-- The exact finite witness margin absorbs both the fixed middle-grid
padding and the actual dyadic-pool prefactor, uniformly for logarithmic
gap bits and every admissible trial phase. -/
theorem selectorPhysicalBands_witnessFit_eventually (cutoff : ℕ) (hcut : 2 ≤ cutoff)
    (K : ℝ) (hK : 0 ≤ K) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (x : OracleInst) (hp : 0 < x.p) (index gapBits : ℕ) (factors : List ℕ),
        x.n = n → 1 < x.p → x.s = fullFoldWitnessBlock n →
        1 ≤ gapBits → (gapBits : ℝ) ≤ K*Real.log n →
        x.p ≤ factors.prod → factors.length ≤ fullFoldWitnessPrimeRounds →
        (∀ p ∈ factors, p ∈ foldedPrimePoolList
          (foldedPrimePoolStart cutoff gapBits (fullFoldWitnessBlock n) fullFoldWitnessPrimeRounds)) →
        let M := (oracleUnitPackedLayout x index hp).middleBits
        let L := ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊
        ∀ good : Finset (WalshBandBlock M (L-M)),
          selectorPhysicalBandWidth good ≤ x.n*oracleUnitSide x.p := by
  let R := fullFoldWitnessPrimeRounds
  let D : ℝ := 4*cutoff+144*K
  let C : ℝ := 2*(4 : ℝ)^1000*D^R
  have hlog := ((isLittleO_log_rpow_rpow_atTop ((R*12 : ℕ) : ℝ)
    (show (0 : ℝ) < 1/10^12 by norm_num)).const_mul_left (C^12)).eventuallyLE
  have hNatLog := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hlog
  have hNatLogOne := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (Real.tendsto_log_atTop.eventually_ge_atTop 1)
  filter_upwards [hNatLog, hNatLogOne, Filter.eventually_ge_atTop (1 : ℕ)] with n hsmall hLogOne hn
  intro x hp index gapBits factors hx hp' hs hgap hgapLog hProd hLen hPool M L good
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let A : ℝ := (4*cutoff+144*gapBits : ℝ)^R
  have hBase : (1 : ℝ) ≤ 4*cutoff+144*gapBits := by
    have hc : (2 : ℝ) ≤ cutoff := by exact_mod_cast hcut
    linarith only [hc, Nat.cast_nonneg (α := ℝ) gapBits]
  have hA : 1 ≤ A := one_le_pow₀ hBase
  have hTape : 4*(cutoff : ℝ)+144*gapBits ≤ D*Real.log n := by
    have h₁ := mul_le_mul_of_nonneg_left hLogOne (show (0 : ℝ) ≤ 4*cutoff by positivity)
    dsimp [D]
    linarith only [h₁,hgapLog]
  have hAUpper : A ≤ D^R*(Real.log n)^R := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (le_trans zero_le_one hBase) hTape _
  have hReserve : (2*(4 : ℝ)^1000*A)^savedFullFoldBandRate ≤ (n : ℝ)^(1/10^12 : ℝ) := by
    have hInput : (1 : ℝ) ≤ 2*(4 : ℝ)^1000*A := by
      have hFour : (1 : ℝ) ≤ 4^1000 := one_le_pow₀ (by norm_num)
      nlinarith only [mul_le_mul hFour hA (by positivity) (by positivity)]
    have hT : savedFullFoldBandRate ≤ 12 := savedFullFoldBandRate_upper.le.trans (by norm_num)
    calc
      _ ≤ (2*(4 : ℝ)^1000*A)^12 := by
        simpa only [← Real.rpow_natCast,Nat.cast_ofNat] using Real.rpow_le_rpow_of_exponent_le hInput hT
      _ ≤ (C*(Real.log n)^R)^12 := by
        apply pow_le_pow_left₀ (by positivity)
        simpa only [C,mul_assoc] using
          mul_le_mul_of_nonneg_left hAUpper (show (0 : ℝ) ≤ 2*(4 : ℝ)^1000 by positivity)
      _ = C^12*(Real.log n)^((R*12 : ℕ) : ℝ) := by
        rw [mul_pow,← pow_mul,Real.rpow_natCast]
      _ ≤ _ := (le_abs_self _).trans (by
        have hNN : (0 : ℝ) ≤ (n : ℝ)^(1/10^12 : ℝ) := by positivity
        simpa only [Real.norm_eq_abs,abs_of_nonneg hNN] using hsmall)
  let phase := fullFoldWitnessBlockExponent*(factors.length : ℝ)/R
  have hb : 0 ≤ fullFoldWitnessBlockExponent := by unfold fullFoldWitnessBlockExponent; positivity
  have hphase : 0 ≤ phase := by dsimp [phase]; positivity
  have hphaseCap : phase ≤ fullFoldWitnessBlockExponent := by
    apply (div_le_iff₀ (by norm_num [R,fullFoldWitnessPrimeRounds] : (0 : ℝ) < R)).mpr
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hLen) hb
  have hRate := (fullFoldWitnessSchedule_rate hn hcut hgap factors hPool).2.1
  have hUpper : (x.p : ℝ) ≤ A*(n : ℝ)^phase := by
    calc
      _ ≤ (factors.prod : ℝ) := by exact_mod_cast hProd
      _ ≤ _ := hRate.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hBase hLen) (by positivity))
  exact selectorPhysicalBands_witnessFit_rounded hp hp' (by simpa [hx] using hn) (by simpa [hx] using hs)
    phase A hphase hphaseCap hA (by simpa [hx] using hUpper) (by simpa [hx] using hReserve) good


/-- The mask count multiplied by the remaining ternary outer words and
quaternary private words costs at most 10.64 powers of the padded
middle volume. This leaves 0.46 powers for copies within the 11.1 rate. -/
theorem selectorCartesianRootDimension_grid_le {g : ℕ} (hg : 0 < g)
    (good : Finset (WalshBandBlock (1000*g) (9107*g))) :
    ((good.card*3^(9107*g)*4^(1000*g) : ℕ) : ℝ) ≤
      ((4 : ℝ)^(1000*g))^(266/25 : ℝ) := by
  let D := (4 : ℝ)^(1000*g)
  have hD : 1 ≤ D := one_le_pow₀ (by norm_num)
  have hDpos : 0 < D := zero_lt_one.trans_le hD
  have hT := selectorPhysicalBandWidth_le_entropy good
  rw [selectorPhysicalBand_entropy_grid hg, ← Real.log_pow,
    ← Real.rpow_def_of_pos hDpos] at hT
  change ((good.card*4^(9107*g) : ℕ) : ℝ) ≤ D^savedFullFoldBandRate at hT
  have hTernary : (3 : ℝ)^(9107*g) ≤ (4 : ℝ)^(7286*g) := by
    apply le_of_pow_le_pow_left₀ (n := 5) (by positivity)
    · norm_num
    · calc
        ((3 : ℝ)^(9107*g))^5 = ((3 : ℝ)^5)^(9107*g) := by
          rw [← pow_mul, ← pow_mul, Nat.mul_comm (9107*g) 5]
        _ ≤ ((4 : ℝ)^4)^(9107*g) :=
          pow_le_pow_left₀ (by norm_num) (by norm_num : (3 : ℝ)^5 ≤ 4^4) _
        _ ≤ ((4 : ℝ)^(7286*g))^5 := by
          rw [← pow_mul, ← pow_mul]
          exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hExpand : D^(1821/1000 : ℝ) = (4 : ℝ)^(1821*g) := by
    unfold D
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4),
      ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hDpos (1821/1000))
  calc
    _ ≤ (good.card : ℝ)*(4 : ℝ)^(7286*g)*D*(4 : ℝ)^(1821*g) := by
      rw [hExpand]
      push_cast
      gcongr
    _ = ((good.card*4^(9107*g) : ℕ) : ℝ)*D := by
      push_cast
      rw [mul_right_comm ((good.card : ℝ)*(4 : ℝ)^(7286*g)), mul_assoc (good.card : ℝ),
        ← pow_add, show 7286*g+1821*g = 9107*g by omega]
    _ ≤ D^savedFullFoldBandRate*D := mul_le_mul_of_nonneg_right hT hDpos.le
    _ = D^(savedFullFoldBandRate+1) := by rw [Real.rpow_add hDpos, Real.rpow_one]
    _ ≤ D^(266/25 : ℝ)*D^(1821/1000 : ℝ) := by
      rw [← Real.rpow_add hDpos]
      apply Real.rpow_le_rpow_of_exponent_le hD
      linarith only [savedFullFoldBandRate_upper]

end APSPResearch

end

/-! ### merged from `SelectorLowNativeReaderFromTable` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Select the two original native ranks from the packed oracle's two
request-table columns. The caller supplies the shared endpoint-pair index. -/
def selectorLowNativeReaderFromTableBody (pRanked : ℕ) : Stmt :=
  .call pRanked (((List.range 36).map v) ++ [M (v 36 +' v 38),M (v 37 +' v 38)]) 0

theorem selectorLowNativeReaderFromTable_meets
    {lim : Limits} {P : Program}
    {d entry pRanked index left right fr fuel : ℕ}
    {x : OracleInst} {μ mem : ℕ → ℤ} [NeZero x.p]
    (layout : OraclePackedLayout x index) (phase : List ℤ) (hLen : phase.length = 36)
    (post : ℤ → (ℕ → ℤ) → Prop)
    (he : P[entry]? = some (selectorLowNativeReaderFromTableBody pRanked))
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hLeft : left+x.n*x.n ≤ lim.space) (hRight : right+x.n*x.n ≤ lim.space)
    (hPre : x.Pre μ fr) (hn : 0 < x.n)
    (hTable : OracleRequestTablePrefix μ mem x.ab left right x.p layout.side x.n fr (x.n*x.n)) :
    let pair := oracleFoldPair x index
    let pos := layout.positions μ hn
    (Meets lim P pRanked (d+1)
      (phase ++ ([(finProdFinEquiv pos.1).val,(finProdFinEquiv pos.2).val] : List ℤ))
      mem fuel post) →
    Meets lim P entry d (phase ++ ([left,right,pair] : List ℤ)) mem (fuel+65) post := by
  intro pair pos hRanked
  let tailArgs : List ℤ := [left,right,pair]
  let loc := phase++tailArgs
  let st := State.mk (frame loc) mem
  have hPair : pair < x.n*x.n := Nat.mod_lt _ (Nat.mul_pos hn hn)
  obtain ⟨hInL,hInR⟩ := oracleRequestTable_readout layout hPre hn hTable
  simp only [layout.outerEmbed_rank] at hInL hInR
  change mem (left+pair) = (↑(finProdFinEquiv pos.1).val : ℤ) at hInL
  change mem (right+pair) = (↑(finProdFinEquiv pos.2).val : ℤ) at hInR
  have hOld (j : ℕ) (hj : j < 36) : frame loc j = frame phase j := by
    have hj' : j < phase.length := by omega
    simp only [loc,frame,List.getD_eq_getElem?_getD,List.getElem?_append,hj',ite_true]
  have hNew (j : ℕ) : frame loc (36+j) = frame tailArgs j := by
    simp [loc,frame,List.getD_eq_getElem?_getD,List.getElem?_append,hLen,
      show ¬ 36+j < 36 by omega]
  have hL : frame loc 36 = (left : ℤ) := hNew 0
  have hR : frame loc 37 = (right : ℤ) := hNew 1
  have hP : frame loc 38 = (pair : ℤ) := hNew 2
  have hA : (List.range 36).map (frame loc) = phase := by
    calc
      _ = (List.range 36).map (frame phase) :=
        List.map_congr_left (fun j hj => hOld j (List.mem_range.mp hj))
      _ = phase := by
        apply List.ext_getElem
        · simp [hLen]
        · intro j _ hj
          rw [List.getElem_map,List.getElem_range]
          simp only [frame,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,Option.getD_some]
  have hReadL : mem ((left : ℤ)+(pair : ℤ)).toNat = ((finProdFinEquiv pos.1).val : ℤ) := by
    rwa [← Nat.cast_add,Int.toNat_natCast]
  have hReadR : mem ((right : ℤ)+(pair : ℤ)).toNat = ((finProdFinEquiv pos.2).val : ℤ) := by
    rwa [← Nat.cast_add,Int.toNat_natCast]
  have hReadSafeL : (M (v 36 +' v 38)).Safe lim st := by
    change (True ∧ True ∧ |frame loc 36+frame loc 38| ≤ lim.word) ∧
      0 ≤ frame loc 36+frame loc 38 ∧ frame loc 36+frame loc 38 < lim.space
    rw [hL,hP]
    simp only [true_and,abs_le]
    omega
  have hReadSafeR : (M (v 37 +' v 38)).Safe lim st := by
    change (True ∧ True ∧ |frame loc 37+frame loc 38| ≤ lim.word) ∧
      0 ≤ frame loc 37+frame loc 38 ∧ frame loc 37+frame loc 38 < lim.space
    rw [hR,hP]
    simp only [true_and,abs_le]
    omega
  apply Meets.of_body he
  unfold selectorLowNativeReaderFromTableBody
  refine Ends.callTo hRanked ?_ ?_ hDepth ?_
  · intro r out h
    change post (frame (setLocal loc 0 r) 0) out
    rw [frame_setLocal, if_pos rfl]
    exact h
  · constructor
    · intro e he'
      rcases List.mem_append.mp he' with h|h
      · obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
        trivial
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl|rfl
        · exact hReadSafeL
        · exact hReadSafeR
    · simp only [List.map_append,List.map_map,List.map_cons,List.map_nil]
      change (List.range 36).map (frame loc) ++ _ = _
      rw [hA]
      change phase ++ [mem (frame loc 36+frame loc 38).toNat,
        mem (frame loc 37+frame loc 38).toNat] = _
      rw [hL,hR,hP,hReadL,hReadR]
  · have hc : (((List.range 36).map v ++
        [M (v 36 +' v 38),M (v 37 +' v 38)]).map Expr.cost).sum = 44 := by decide +kernel
    rw [hc]
    omega

end APSPResearch

end

/-! ### merged from `SelectorHighOccupiedInput` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- A compressed slot either names its unique occupied copy or represents
a padded row. This is the semantic contract for a sparse gather table. -/
def selectorHighCompressedSlot {B : Type*} {width : ℕ}
    (copies : List B) (key : B → Fin width) (slot : Fin width) : Option B :=
  copies.find? fun b => key b == slot

theorem selectorHighCompressedSlot_eq_some {B : Type*} {width : ℕ}
    (copies : List B) (key : B → Fin width) (slot : Fin width)
    (hKey : Set.InjOn key {b | b ∈ copies}) (b : B) :
    selectorHighCompressedSlot copies key slot = some b ↔ b ∈ copies ∧ key b = slot := by
  constructor
  · intro h
    exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩
  · intro hb
    unfold selectorHighCompressedSlot
    cases hc : List.find? (fun c => key c == slot) copies with
    | none =>
      have hh := List.find?_eq_none.mp hc b hb.1
      simp [hb.2] at hh
    | some c =>
      have hcm := List.mem_of_find?_eq_some hc
      have hck : key c = slot := by simpa using List.find?_some hc
      have hEq : c = b := hKey hcm hb.1 (hck.trans hb.2.symm)
      simp [hEq]

set_option linter.style.haveILetI false in
/-- On an injective occupied catalogue, the compressed column is a gather.
Each padding slot has value zero, while a live slot retrieves exactly its
redistributed coefficient. -/
theorem compressedCoefficientMatrices_eq_occupiedGather {B : Type*} [Fintype B]
    {groups coeffs jobs : ℕ}
    (width : Fin groups → ℕ) (copies : Fin groups → List B)
    (hn : ∀ g, (copies g).Nodup)
    (key : ∀ g, B → Fin (width g)) (value : B → Fin coeffs → Fin jobs → ℤ)
    (g : Fin groups) (c : Fin coeffs) (k : Fin (width g)) (j : Fin jobs)
    (hKey : Set.InjOn (key g) {b | b ∈ copies g}) :
    compressedCoefficientMatrices width copies key value g c k j =
      ((selectorHighCompressedSlot (copies g) (key g) k).map (fun b => value b c j)).getD 0 := by
  classical
  rw [compressedCoefficientMatrices_correct width copies hn key value]
  unfold alignedCompressedOwnerValue
  letI : DecidablePred (fun b : B => b ∈ copies g ∧ key g b = k) := fun b =>
    @instDecidableAnd (b ∈ copies g) (key g b = k)
      (Classical.propDecidable _) (Classical.propDecidable _)
  cases hSlot : selectorHighCompressedSlot (copies g) (key g) k with
  | none =>
    apply Finset.sum_eq_zero
    intro b hb
    have h := (selectorHighCompressedSlot_eq_some (copies g) (key g) k hKey b).2
      (Finset.mem_filter.mp hb).2
    simp [hSlot] at h
  | some b =>
    apply Finset.sum_eq_single b
    · intro v hv hne
      have h := (selectorHighCompressedSlot_eq_some (copies g) (key g) k hKey v).2
        (Finset.mem_filter.mp hv).2
      rw [hSlot] at h
      exact (hne (Option.some.inj h).symm).elim
    · intro hb
      apply False.elim
      apply hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, 
        (selectorHighCompressedSlot_eq_some (copies g) (key g) k hKey b).1 hSlot⟩

open Light in
/-- The existing padded tile gather reads the exact owner matrix from
precomputed redistributed coefficients. The address map contains one word
per operand leaf and uses zero for padding. -/
theorem selectorHighOccupiedInput_meets {B : Type*} [Fintype B] {lim : Limits} {P : Program}
    {d entry count table dst groups coeffs jobs : ℕ} {μ : ℕ → ℤ}
    (width : Fin groups → ℕ) (copies : Fin groups → List B)
    (hn : ∀ g, (copies g).Nodup)
    (key : ∀ g, B → Fin (width g)) (value : B → Fin coeffs → Fin jobs → ℤ)
    (g : Fin groups) (c : Fin coeffs)
    (hKey : Set.InjOn (key g) {b | b ∈ copies g})
    (slots : Fin count → Option (Fin (width g) × Fin jobs))
    (address : B → Fin jobs → ℕ)
    (he : P[entry]? = some selectorPackTileOperandBody)
    (hTable : table+count ≤ lim.space) (hDst : dst+count ≤ lim.space)
    (hApart : Apart dst count table count)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hAddress : ∀ b ∈ copies g, ∀ j,
      address b j < lim.space ∧ Outside dst count (address b j) ∧
      μ (address b j) = value b c j ∧ |value b c j| ≤ lim.word) :
    let addressOf := fun i : Fin count =>
      ((slots i).bind fun kj =>
        (selectorHighCompressedSlot (copies g) (key g) kj.1).map
          (fun b => address b kj.2+1)).getD 0
    (∀ i : Fin count, μ (table+i.val) = (addressOf i : ℤ)) →
    Meets lim P entry d [count,table,dst] μ (45*count+20) (fun _ out =>
      (∀ i : Fin count, out (dst+i.val) = ((slots i).map fun kj =>
        compressedCoefficientMatrices width copies key value g c kj.1 kj.2).getD 0) ∧
      SameOutside μ out dst count) := by
  intro addressOf hMap
  let source (i : ℕ) := if hi : i < count then addressOf ⟨i,hi⟩ else 0
  have hPositive (i : ℕ) (hi : i < count) (hpos : 0 < source i) :
      ∃ b ∈ copies g, ∃ j, source i = address b j+1 := by
    dsimp only [source]
    rw [dif_pos hi]
    have hp : 0 < addressOf ⟨i,hi⟩ := by simpa only [source,dif_pos hi] using hpos
    cases hs : slots ⟨i,hi⟩ with
    | none =>
      simp [addressOf,hs] at hp
    | some kj =>
      cases hb : selectorHighCompressedSlot (copies g) (key g) kj.1 with
      | none => simp [addressOf,hs,hb] at hp
      | some b =>
        exact ⟨b,((selectorHighCompressedSlot_eq_some (copies g) (key g) kj.1 hKey b).1 hb).1,
          kj.2,by simp [addressOf,hs,hb]⟩
  have hPack := selectorPackTileOperand_meets (d := d) source he
    (fun i hi => by simpa only [source,dif_pos hi] using hMap ⟨i,hi⟩)
    (fun i hi => by
      by_cases hp : 0 < source i
      · obtain ⟨b,hb,j,hj⟩ := hPositive i hi hp
        rw [hj]
        exact (hAddress b hb j).1
      · omega)
    (fun i hi hp => by
      obtain ⟨b,hb,j,hj⟩ := hPositive i hi hp
      rw [hj,Nat.add_sub_cancel,hAddress b hb j |>.2.2.1]
      exact (hAddress b hb j).2.2.2)
    hTable hDst hApart
    (fun i hi hp => by
      obtain ⟨b,hb,j,hj⟩ := hPositive i hi hp
      rw [hj,Nat.add_sub_cancel]
      exact (hAddress b hb j).2.1)
    hSpace hOne
  refine hPack.mono le_rfl ?_
  rintro ret out ⟨hData,hKeep⟩
  refine ⟨?_,hKeep⟩
  intro i
  rw [hData i.val i.isLt]
  simp only [source,dif_pos i.isLt,Fin.eta]
  cases hs : slots i with
  | none => simp [addressOf,hs]
  | some kj =>
    rw [Option.map_some,Option.getD_some,compressedCoefficientMatrices_eq_occupiedGather width copies hn key value g c _ _ hKey]
    cases hb : selectorHighCompressedSlot (copies g) (key g) kj.1 with
    | none => simp [addressOf,hs,hb]
    | some b =>
      have h := (selectorHighCompressedSlot_eq_some (copies g) (key g) kj.1 hKey b).1 hb
      simp [addressOf,hs,hb,(hAddress b h.1 kj.2).2.2.1]

open Light in
/-- Form the owner operand from the two compact axes, using only the
selected redistributed coefficients and zero padding. -/
theorem selectorHighOccupiedCompact_meets {B : Type*} [Fintype B] {lim : Limits} {P : Program}
    {d entry pExpand pRow pMaterialize pMap pPack rows cols rowSrc colSrc rowDst colDst table dst : ℕ}
    {μ : ℕ → ℤ} {groups coeffs jobs : ℕ}
    (width : Fin groups → ℕ) (copies : Fin groups → List B)
    (hn : ∀ g, (copies g).Nodup)
    (key : ∀ g, B → Fin (width g)) (value : B → Fin coeffs → Fin jobs → ℤ)
    (g : Fin groups) (c : Fin coeffs)
    (hKey : Set.InjOn (key g) {b | b ∈ copies g})
    (slots : ℕ → Option (Fin (width g))) (job : ℕ → Option (Fin jobs))
    (rowBase : B → ℕ)
    (hData : ∀ b ∈ copies g, ∀ j, μ (rowBase b+j.val) = value b c j)
    (hentry : P[entry]? = some (selectorPackCompactTileBody pExpand pMaterialize))
    (hexpand : P[pExpand]? = some (selectorExpandTileTagsBody pRow))
    (hrowCode : P[pRow]? = some selectorExpandTileTagRowBody)
    (hmat : P[pMaterialize]? = some (selectorMaterializeTileOperandBody pMap pPack))
    (hmap : P[pMap]? = some selectorTileOperandMapBody)
    (hpack : P[pPack]? = some selectorPackTileOperandBody)
    : let rowTag : ℕ → ℕ := fun i =>
      (((slots i).bind (selectorHighCompressedSlot (copies g) (key g))).map
        (fun b => rowBase b+1)).getD 0
      let colTag : ℕ → ℕ := fun j => ((job j).map (fun x => x.val+1)).getD 0
    ∀ (hrow : ∀ i < rows, μ (rowSrc+i) = (rowTag i : ℤ))
    (hcol : ∀ j < cols, μ (colSrc+j) = (colTag j : ℤ))
    (hrword : ∀ i < rows, (rowTag i : ℤ) ≤ lim.word)
    (hcword : ∀ j < cols, (colTag j : ℤ) ≤ lim.word)
    (hrs : rowSrc+rows ≤ lim.space) (hcs : colSrc+cols ≤ lim.space)
    (hr : rowDst+rows*cols ≤ lim.space) (hc : colDst+rows*cols ≤ lim.space)
    (ht : table+rows*cols ≤ lim.space) (hd : dst+rows*cols ≤ lim.space)
    (hrc : Apart rowDst (rows*cols) colDst (rows*cols))
    (hrr : Apart rowDst (rows*cols) rowSrc rows) (hrcS : Apart rowDst (rows*cols) colSrc cols)
    (hcrS : Apart colDst (rows*cols) rowSrc rows) (hcc : Apart colDst (rows*cols) colSrc cols)
    (htr : Apart table (rows*cols) rowDst (rows*cols)) (htc : Apart table (rows*cols) colDst (rows*cols))
    (hdt : Apart dst (rows*cols) table (rows*cols))
    (hcap : ∀ i < rows, ∀ j < cols, rowTag i+colTag j ≤ lim.space)
    (hvalue : ∀ i < rows, ∀ j < cols, 0 < rowTag i → 0 < colTag j →
      |μ (rowTag i+colTag j-2)| ≤ lim.word)
    (hsrc : ∀ i < rows, ∀ j < cols, 0 < rowTag i → 0 < colTag j →
      let x := rowTag i+colTag j-2
      (x < rowDst ∨ rowDst+rows*cols ≤ x) ∧ (x < colDst ∨ colDst+rows*cols ≤ x) ∧
      (x < table ∨ table+rows*cols ≤ x) ∧ (x < dst ∨ dst+rows*cols ≤ x))

    (hw : (lim.space : ℤ) ≤ lim.word) (hone : 1 ≤ lim.word) (hdepth : d+1 < lim.depth),
    Meets lim P entry d [rows,cols,rowSrc,colSrc,rowDst,colDst,table,dst] μ
      (rows*(34*cols+70)+110*(rows*cols)+140) fun _ mem =>
      (∀ i < rows, ∀ j < cols, mem (dst+(i*cols+j)) =
        ((slots i).bind fun k => (job j).map fun fj =>
          compressedCoefficientMatrices width copies key value g c k fj).getD 0) ∧
      (∀ x, (x < rowDst ∨ rowDst+rows*cols ≤ x) → (x < colDst ∨ colDst+rows*cols ≤ x) →
        (x < table ∨ table+rows*cols ≤ x) → (x < dst ∨ dst+rows*cols ≤ x) → mem x = μ x) := by
  intro rowTag colTag hrow hcol hrword hcword hrs hcs hr hc ht hd hrc hrr hrcS hcrS hcc
    htr htc hdt hcap hvalue hsrc hw hone hdepth
  refine (selectorPackCompactTile_meets rowTag colTag hentry hexpand hrowCode hmat hmap hpack
    hrow hcol hrword hcword hrs hcs hr hc ht hd hrc hrr hrcS hcrS hcc htr htc hdt
    hcap hvalue hsrc hw hone hdepth).mono le_rfl ?_
  rintro ret out ⟨hOut,hKeep⟩
  refine ⟨?_,hKeep⟩
  intro i hi j hj
  rw [hOut i hi j hj]
  cases hs : slots i with
  | none => simp [rowTag,hs]
  | some k =>
    cases hj' : job j with
    | none => simp [colTag,hs,hj']
    | some fj =>
      simp only [hs,hj',Option.bind_some,Option.map_some,Option.getD_some]
      rw [compressedCoefficientMatrices_eq_occupiedGather width copies hn key value g c k fj hKey]
      cases hb : selectorHighCompressedSlot (copies g) (key g) k with
      | none => simp [rowTag,hs,hb]
      | some b =>
        have hMem := hData b ((selectorHighCompressedSlot_eq_some (copies g) (key g) k hKey b).1 hb).1 fj
        simp only [rowTag,colTag,hs,hj',hb,Option.bind_some,Option.map_some,Option.getD_some,
          Nat.add_one_ne_zero,or_self,ite_false]
        rw [show rowBase b+1+(fj.val+1)-2 = rowBase b+fj.val by omega,hMem]

end APSPResearch

end

/-! ### merged from `SelectorHighAxisTags` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Convert compact zero-based ranks to positive affine address tags and
set the padded suffix to zero. The program only reads the compact prefix. -/
def selectorHighAxisTagsBody : Stmt :=
  .for 6 (v 0)
    (.ite (v 6 <' v 1)
      (.store (v 3 +' v 6) (v 4 +' v 5 *' M (v 2 +' v 6) +' k 1))
      (.store (v 3 +' v 6) (k 0))) ;;
  .set 0 (k 0)

def selectorHighAxisTagsTime (capacity : ℕ) : ℕ := 45*capacity+20

def selectorHighAxisTag (count base stride : ℕ) (rank : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i < count then base+stride*rank i+1 else 0

theorem selectorHighAxisTags_meets {lim : Limits} {P : Program}
    {d entry capacity count src dst base stride : ℕ} {μ : ℕ → ℤ}
    (rank : ℕ → ℕ)
    (he : P[entry]? = some selectorHighAxisTagsBody)
    (_hCount : count ≤ capacity)
    (hSrc : src+count ≤ lim.space) (hDst : dst+capacity ≤ lim.space)
    (hApart : Apart src count dst capacity)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hData : ∀ i < count, μ (src+i) = (rank i : ℤ))
    (hWord : ∀ i < count, ((base+stride*rank i+1 : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P entry d [capacity,count,src,dst,base,stride] μ (selectorHighAxisTagsTime capacity)
      (fun _ out =>
        (∀ i < capacity, out (dst+i) = (selectorHighAxisTag count base stride rank i : ℤ)) ∧
        SameOutside μ out dst capacity) := by
  let f (i : ℕ) : ℤ := selectorHighAxisTag count base stride rank i
  let inv (i : ℕ) (mem : ℕ → ℤ) := mem = wrote μ dst f i
  have hCap : (capacity : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorHighAxisTagsBody selectorHighAxisTagsTime
  refine Ends.next (45*capacity+10)
    (Ends.forScratch [] inv capacity 35 wrote_zero.symm ?_ ?_ ?_ (by simp) (by simp) hCap ?_) ?_
  · intro i loc mem hi hInv
    change mem = wrote μ dst f i at hInv
    subst mem
    refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
    · intro hp
      have hLive : i < count := by simpa [Cond.Holds,Expr.val,frame,setLocal] using hp
      have hRead : wrote μ dst f i (src+i) = (rank i : ℤ) := by
        rw [wrote_rest (by unfold Apart Outside at *; omega),hData i hLive]
      have hAddr : ((src : ℤ)+(i : ℤ)).toNat = src+i := by omega
      have hProduct : 0 ≤ (stride : ℤ)*(rank i : ℤ) := by positivity
      have hFit : (base : ℤ)+(stride : ℤ)*rank i+1 ≤ lim.word := by
        exact_mod_cast hWord i hLive
      refine Ends.storeTo (dst+i) (f i) ?_ ?_ (by light_time)
      · exact wrote_succ (μ := μ) (dst := dst) (f := f) (j := i)
      · have hF : f i = (base : ℤ)+(stride : ℤ)*rank i+1 := by
          simp [f,selectorHighAxisTag,hLive,Nat.cast_add,Nat.cast_mul]
        light_side [hF,hRead,hAddr]
    · intro hp
      have hTail : ¬ i < count := by simpa [Cond.Holds,Expr.val,frame,setLocal] using hp
      refine Ends.storeTo (dst+i) (f i) ?_ (by light_side [f,selectorHighAxisTag,hTail]) (by light_time)
      exact wrote_succ (μ := μ) (dst := dst) (f := f) (j := i)
  · intro loc mem hm
    change mem = wrote μ dst f capacity at hm
    subst mem
    exact Ends.setTo 0 ⟨fun _ hi => wrote_done (μ := μ) (f := f) hi,
      fun _ hi => wrote_rest (μ := μ) (f := f) hi⟩ (by light_side) (by light_time)
  · intro
    light_side
  · simp only [Expr.cost]
    omega
  · omega

/-- A padded tile axis is a compact slice of its occupied catalogue. -/
def selectorHighPaddedSlot {B : Type*} (entries : List B) (i : ℕ) : Option B :=
  entries[i]?

theorem selectorHighPaddedSlot_live {B : Type*} {entries : List B} {i : ℕ} (hi : i < entries.length) :
    selectorHighPaddedSlot entries i = some entries[i] :=
  List.getElem?_eq_getElem hi

theorem selectorHighPaddedSlot_pad {B : Type*} {entries : List B} {i : ℕ} (hi : entries.length ≤ i) :
    selectorHighPaddedSlot entries i = none := List.getElem?_eq_none (by omega)

/-- Prepare the row and job axes from compact ranked streams. The row
stride is the number of jobs stored per redistributed coefficient row. -/
def selectorHighGroupedAxisTagsBody (pTag : ℕ) : Stmt :=
  .call pTag [v 0,v 1,v 2,v 3,v 4,v 5] 10 ;;
  .call pTag [v 6,v 7,v 8,v 9,k 0,k 1] 0

def selectorHighGroupedAxisTagsTime (rows cols : ℕ) : ℕ :=
  selectorHighAxisTagsTime rows+selectorHighAxisTagsTime cols+25

theorem selectorHighGroupedAxisTags_meets {B : Type*} {lim : Limits} {P : Program}
    {d entry pTag rows cols rowSrc colSrc rowDst colDst zetaBase jobs width : ℕ}
    {μ : ℕ → ℤ} (copies : List B) (key : B → Fin width)
    (rank : B → ℕ) (selected : List (Fin jobs))
    (hKey : Set.InjOn key {b | b ∈ copies})
    (he : P[entry]? = some (selectorHighGroupedAxisTagsBody pTag))
    (hTag : P[pTag]? = some selectorHighAxisTagsBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hRows : copies.length ≤ rows) (hCols : selected.length ≤ cols)
    (hRSrc : rowSrc+copies.length ≤ lim.space) (hCSrc : colSrc+selected.length ≤ lim.space)
    (hRDst : rowDst+rows ≤ lim.space) (hCDst : colDst+cols ≤ lim.space)
    (hRSep : Apart rowSrc copies.length rowDst rows)
    (hCSep : Apart colSrc selected.length colDst cols)
    (hRL : Apart colSrc selected.length rowDst rows)
    (hRC : Apart rowDst rows colDst cols)
    (hRData : ∀ i (hi : i < copies.length), μ (rowSrc+i) = (rank copies[i] : ℤ))
    (hCData : ∀ i (hi : i < selected.length), μ (colSrc+i) = (selected[i].val : ℤ))
    (hRWord : ∀ b ∈ copies, ((zetaBase+jobs*rank b+1 : ℕ) : ℤ) ≤ lim.word)
    (hCWord : (jobs : ℤ) ≤ lim.word) :
    let slot := selectorHighPaddedSlot (copies.map key)
    let job := selectorHighPaddedSlot selected
    let rowBase := fun b => zetaBase+jobs*rank b
    Meets lim P entry d [rows,copies.length,rowSrc,rowDst,zetaBase,jobs,cols,
      selected.length,colSrc,colDst] μ (selectorHighGroupedAxisTagsTime rows cols) (fun _ out =>
      (∀ i < rows, out (rowDst+i) =
        ((((slot i).bind (selectorHighCompressedSlot copies key)).map
          (fun b => rowBase b+1)).getD 0 : ℤ)) ∧
      (∀ j < cols, out (colDst+j) = ((((job j).map (fun f => f.val+1)).getD 0 : ℕ) : ℤ)) ∧
      ∀ z, Outside rowDst rows z → Outside colDst cols z → out z = μ z) := by
  intro slot job rowBase
  let rRank (i : ℕ) := ((selectorHighPaddedSlot copies i).map rank).getD 0
  let cRank (i : ℕ) := ((job i).map Fin.val).getD 0
  have hRankR (i : ℕ) (hi : i < copies.length) : rRank i = rank copies[i] := by
    simp only [rRank,selectorHighPaddedSlot_live hi,Option.map_some,Option.getD_some]
  have hRankC (i : ℕ) (hi : i < selected.length) : cRank i = selected[i].val := by
    simp only [cRank,job,selectorHighPaddedSlot_live hi,Option.map_some,Option.getD_some]
  have hRunR := selectorHighAxisTags_meets (d := d+1) (μ := μ) rRank hTag hRows hRSrc hRDst hRSep
    hSpace hOne (fun i hi => by rw [hRankR i hi]; exact hRData i hi)
    (fun i hi => by rw [hRankR i hi]; exact hRWord _ (List.getElem_mem hi))
  apply Meets.of_body he
  unfold selectorHighGroupedAxisTagsBody selectorHighGroupedAxisTagsTime
  refine Ends.callToThen hRunR ?_ (by light_side) hDepth (by light_time)
  intro ret mid hMid
  have hLiveC (i : ℕ) (hi : i < selected.length) : mid (colSrc+i) = (cRank i : ℤ) := by
    rw [hRankC i hi]
    exact (hMid.2 _ (by unfold Apart Outside at *; omega)).trans (hCData i hi)
  have hRunC := selectorHighAxisTags_meets (d := d+1) (μ := mid) (base := 0) (stride := 1)
    cRank hTag hCols hCSrc hCDst hCSep hSpace hOne hLiveC (fun i hi => by
      have hlt : selected[i].val+1 ≤ jobs := selected[i].isLt
      rw [hRankC i hi]
      simpa only [Nat.one_mul,Nat.zero_add] using (Nat.cast_le.mpr hlt).trans hCWord)
  refine Ends.callTo hRunC ?_ (by light_side) hDepth (by light_time)
  intro r out hOut
  refine ⟨?_,?_,fun z hr hc => (hOut.2 z hc).trans (hMid.2 z hr)⟩
  · intro i hi
    change out (rowDst+i) = _
    rw [hOut.2 (rowDst+i) (by unfold Apart Outside at *; omega),hMid.1 i hi]
    by_cases h : i < copies.length
    · have hSlot : slot i = some (key copies[i]) := by
        simp only [slot,selectorHighPaddedSlot,List.getElem?_map,List.getElem?_eq_getElem h,Option.map_some]
      have hCopy := (selectorHighCompressedSlot_eq_some copies key (key copies[i]) hKey copies[i]).2
        ⟨List.getElem_mem h,rfl⟩
      simp [selectorHighAxisTag,h,hRankR i h,hSlot,hCopy,rowBase]
    · have hSlot : slot i = none := by
        simp [slot,selectorHighPaddedSlot,List.getElem?_map,List.getElem?_eq_none (by omega : copies.length ≤ i)]
      simp [selectorHighAxisTag,h,hSlot]
  · intro i hi
    change out (colDst+i) = _
    rw [hOut.1 i hi]
    by_cases h : i < selected.length
    · simp [selectorHighAxisTag,h,hRankC i h,job,selectorHighPaddedSlot_live h]
    · have hSlot : job i = none := selectorHighPaddedSlot_pad (by omega)
      simp [selectorHighAxisTag,h,hSlot]

/-- Load an occupied group's compact slice from a CSR directory. The
slice may be empty. Its two bounds determine the live prefix of the
destination axis directly at runtime. -/
def selectorHighCSRAxisBody (pTag : ℕ) : Stmt :=
  .set 7 (M (v 2 +' v 1)) ;;
  .set 8 (M (v 2 +' v 1 +' k 1)) ;;
  .call pTag [v 0,v 8 -' v 7,v 3 +' v 7,v 4,v 5,v 6] 0

theorem selectorHighCSRAxis_meets {lim : Limits} {P : Program}
    {d entry pTag capacity group ptr ids dst base stride lo hi : ℕ} {μ : ℕ → ℤ}
    (rank : ℕ → ℕ)
    (he : P[entry]? = some (selectorHighCSRAxisBody pTag))
    (hTag : P[pTag]? = some selectorHighAxisTagsBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hPtr : ptr+group+2 ≤ lim.space)
    (hLo : μ (ptr+group) = (lo : ℤ)) (hHi : μ (ptr+group+1) = (hi : ℤ))
    (hOrder : lo ≤ hi) (hCap : hi-lo ≤ capacity)
    (hSrc : ids+hi ≤ lim.space) (hDst : dst+capacity ≤ lim.space)
    (hApart : Apart (ids+lo) (hi-lo) dst capacity)
    (hData : ∀ i < hi-lo, μ (ids+lo+i) = (rank i : ℤ))
    (hWord : ∀ i < hi-lo, ((base+stride*rank i+1 : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P entry d [capacity,group,ptr,ids,dst,base,stride] μ
      (selectorHighAxisTagsTime capacity+40) (fun _ out =>
        (∀ i < capacity, out (dst+i) = (selectorHighAxisTag (hi-lo) base stride rank i : ℤ)) ∧
        SameOutside μ out dst capacity) := by
  have hAddr0 : ((ptr : ℤ)+(group : ℤ)).toNat = ptr+group := by omega
  have hAddr1 : ((ptr : ℤ)+(group : ℤ)+1).toNat = ptr+group+1 := by omega
  have hCount : ((hi-lo : ℕ) : ℤ) = (hi : ℤ)-lo := Nat.cast_sub hOrder
  have hRun := selectorHighAxisTags_meets (d := d+1) rank hTag hCap
    (by omega : ids+lo+(hi-lo) ≤ lim.space) hDst hApart hSpace hOne hData hWord
  apply Meets.of_body he
  unfold selectorHighCSRAxisBody
  light_set (lo : ℤ) using hLo,hAddr0
  light_set (hi : ℤ) using hHi,hAddr1
  exact Ends.callTo hRun (fun _ _ h => h)
    (by light_side [hCount,Nat.cast_add]) hDepth (by light_time)

end APSPResearch

end

/-! ### merged from `SelectorHighCSRInputs` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Read the two grouped axes, expand their positive address tags, and
gather the padded rectangular high coefficient operand. -/
def selectorHighCSRInputsBody (pAxis pCompact : ℕ) : Stmt :=
  .call pAxis [v 0,v 2,v 3,v 4,v 5,v 6,v 7] 16 ;;
  .call pAxis [v 1,v 8,v 9,v 10,v 11,k 0,k 1] 16 ;;
  .call pCompact [v 0,v 1,v 5,v 11,v 12,v 13,v 14,v 15] 0

def selectorHighCSRInputsTime (rows cols : ℕ) : ℕ :=
  (selectorHighAxisTagsTime rows+40)+(selectorHighAxisTagsTime cols+40)+
    (rows*(34*cols+70)+110*(rows*cols)+140)+35

theorem selectorHighCSRInputsTime_eq (rows cols : ℕ) :
    selectorHighCSRInputsTime rows cols = 144*(rows*cols)+115*rows+45*cols+295 := by
  unfold selectorHighCSRInputsTime selectorHighAxisTagsTime
  ring

theorem selectorHighCSRInputsTime_le {rows cols : ℕ} (hr : 0 < rows) (hc : 0 < cols) :
    selectorHighCSRInputsTime rows cols ≤ 304*(rows*cols)+295 := by
  rw [selectorHighCSRInputsTime_eq]
  have hRow := Nat.mul_le_mul_left 115 (Nat.le_mul_of_pos_right rows hc)
  have hCol := Nat.mul_le_mul_left 45 (Nat.le_mul_of_pos_left cols hr)
  omega

theorem selectorHighCSRInputsTime_le_existingAllowance {rows cols : ℕ}
    (hr : 0 < rows) (hc : 0 < cols) :
    selectorHighCSRInputsTime rows cols ≤ 565*(rows*cols)+140 := by
  have hcount : 0 < rows*cols := Nat.mul_pos hr hc
  exact (selectorHighCSRInputsTime_le hr hc).trans (by omega)

private theorem selectorHighCSR_rowTag_eq {B : Type*} {width base stride : ℕ}
    (copies : List B) (key : B → Fin width) (rank : B → ℕ)
    (hKey : Set.InjOn key {b | b ∈ copies}) (i : ℕ) :
    selectorHighAxisTag copies.length base stride
      (fun i => ((selectorHighPaddedSlot copies i).map rank).getD 0) i =
      (((selectorHighPaddedSlot (copies.map key) i).bind (selectorHighCompressedSlot copies key)).map
        (fun b => base+stride*rank b+1)).getD 0 := by
  by_cases hi : i < copies.length
  · have hSlot := (selectorHighCompressedSlot_eq_some copies key (key copies[i]) hKey copies[i]).2
      ⟨List.getElem_mem hi,rfl⟩
    simp [selectorHighAxisTag,selectorHighPaddedSlot,hi,hSlot]
  · simp [selectorHighAxisTag,selectorHighPaddedSlot,hi]

private theorem selectorHighCSR_colTag_eq {jobs : ℕ}
    (selected : List (Fin jobs)) (j : ℕ) :
    selectorHighAxisTag selected.length 0 1
      (fun i => ((selectorHighPaddedSlot selected i).map Fin.val).getD 0) j =
      ((selectorHighPaddedSlot selected j).map (fun f => f.val+1)).getD 0 := by
  by_cases hj : j < selected.length
  · simp [selectorHighAxisTag,selectorHighPaddedSlot_live hj,hj]
  · simp [selectorHighAxisTag,selectorHighPaddedSlot_pad (by omega : selected.length ≤ j),hj]

set_option maxHeartbeats 2500000 in
theorem selectorHighCSRInputs_meets {B : Type*} [Fintype B] {lim : Limits} {P : Program}
    {d entry pAxis pTag pCompact pExpand pRow pMaterialize pMap pPack rows cols groups coeffs jobs
      rowGroup rowPtr rowIDs rowTagBase zetaBase colGroup colPtr colIDs colTagBase rowTmp colTmp table dst
      rlo rhi clo chi : ℕ} {μ : ℕ → ℤ}
    (width : Fin groups → ℕ) (copies : Fin groups → List B)
    (hn : ∀ g, (copies g).Nodup) (key : ∀ g, B → Fin (width g))
    (value : B → Fin coeffs → Fin jobs → ℤ)
    (g : Fin groups) (c : Fin coeffs) (rank : B → ℕ)
    (hKey : Set.InjOn (key g) {b | b ∈ copies g}) (selected : List (Fin jobs))
    (he : P[entry]? = some (selectorHighCSRInputsBody pAxis pCompact))
    (hAxis : P[pAxis]? = some (selectorHighCSRAxisBody pTag))
    (hTag : P[pTag]? = some selectorHighAxisTagsBody)
    (hCompact : P[pCompact]? = some (selectorPackCompactTileBody pExpand pMaterialize))
    (hExpand : P[pExpand]? = some (selectorExpandTileTagsBody pRow))
    (hRow : P[pRow]? = some selectorExpandTileTagRowBody)
    (hMaterialize : P[pMaterialize]? = some (selectorMaterializeTileOperandBody pMap pPack))
    (hMap : P[pMap]? = some selectorTileOperandMapBody)
    (hPack : P[pPack]? = some selectorPackTileOperandBody)
    (hDepth : d+2 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hRPtr : rowPtr+rowGroup+2 ≤ lim.space) (hCPtr : colPtr+colGroup+2 ≤ lim.space)
    (hRLo : μ (rowPtr+rowGroup) = (rlo : ℤ)) (hRHi : μ (rowPtr+rowGroup+1) = (rhi : ℤ))
    (hCLo : μ (colPtr+colGroup) = (clo : ℤ)) (hCHi : μ (colPtr+colGroup+1) = (chi : ℤ))
    (hROrd : rlo ≤ rhi) (hCOrd : clo ≤ chi)
    (hRLen : rhi-rlo = (copies g).length) (hCLen : chi-clo = selected.length)
    (hRCap : (copies g).length ≤ rows) (hCCap : selected.length ≤ cols)
    (hRIDs : rowIDs+rhi ≤ lim.space) (hCIDs : colIDs+chi ≤ lim.space)
    (hRTag : rowTagBase+rows ≤ lim.space) (hCTag : colTagBase+cols ≤ lim.space)
    (hRIDSep : Apart (rowIDs+rlo) (rhi-rlo) rowTagBase rows)
    (hCIDSep : Apart (colIDs+clo) (chi-clo) colTagBase cols)
    (hCIDsKeep : Apart (colIDs+clo) (chi-clo) rowTagBase rows)
    (hCPtrKeep : Apart (colPtr+colGroup) 2 rowTagBase rows)
    (hTagsSep : Apart rowTagBase rows colTagBase cols)
    (hRData : ∀ i (hi : i < (copies g).length), μ (rowIDs+rlo+i) = (rank (copies g)[i] : ℤ))
    (hCData : ∀ i (hi : i < selected.length), μ (colIDs+clo+i) = (selected[i].val : ℤ))
    (hRowTmp : rowTmp+rows*cols ≤ lim.space) (hColTmp : colTmp+rows*cols ≤ lim.space)
    (hTable : table+rows*cols ≤ lim.space) (hDst : dst+rows*cols ≤ lim.space)
    (hTmpSep : Apart rowTmp (rows*cols) colTmp (rows*cols))
    (hTmpRR : Apart rowTmp (rows*cols) rowTagBase rows)
    (hTmpRC : Apart rowTmp (rows*cols) colTagBase cols)
    (hTmpCR : Apart colTmp (rows*cols) rowTagBase rows)
    (hTmpCC : Apart colTmp (rows*cols) colTagBase cols)
    (hTableR : Apart table (rows*cols) rowTmp (rows*cols))
    (hTableC : Apart table (rows*cols) colTmp (rows*cols))
    (hDstTable : Apart dst (rows*cols) table (rows*cols))
    (hJobsFit : jobs ≤ lim.space)
    (hRowFit : ∀ b ∈ copies g, zetaBase+jobs*rank b+jobs+2 ≤ lim.space)
    (hCoeff : ∀ b ∈ copies g, ∀ j : Fin jobs,
      let addr := zetaBase+jobs*rank b+j.val
      μ addr = value b c j ∧ |value b c j| ≤ lim.word ∧
      Outside rowTagBase rows addr ∧ Outside colTagBase cols addr ∧
      Outside rowTmp (rows*cols) addr ∧ Outside colTmp (rows*cols) addr ∧
      Outside table (rows*cols) addr ∧ Outside dst (rows*cols) addr) :
    let slots := selectorHighPaddedSlot ((copies g).map (key g))
    let job := selectorHighPaddedSlot selected
    Meets lim P entry d [rows,cols,rowGroup,rowPtr,rowIDs,rowTagBase,zetaBase,jobs,
      colGroup,colPtr,colIDs,colTagBase,rowTmp,colTmp,table,dst] μ (selectorHighCSRInputsTime rows cols)
      (fun _ out =>
        (∀ i < rows, ∀ j < cols, out (dst+(i*cols+j)) =
          ((slots i).bind fun k => (job j).map fun fj =>
            compressedCoefficientMatrices width copies key value g c k fj).getD 0) ∧
        ∀ z, Outside rowTagBase rows z → Outside colTagBase cols z →
          Outside rowTmp (rows*cols) z → Outside colTmp (rows*cols) z →
          Outside table (rows*cols) z → Outside dst (rows*cols) z → out z = μ z) := by
  intro slots job
  let rRank (i : ℕ) := ((selectorHighPaddedSlot (copies g) i).map rank).getD 0
  let cRank (i : ℕ) := ((job i).map Fin.val).getD 0
  let rowBase (b : B) := zetaBase+jobs*rank b
  let rTag (i : ℕ) := selectorHighAxisTag (copies g).length zetaBase jobs rRank i
  let cTag (i : ℕ) := selectorHighAxisTag selected.length 0 1 cRank i
  have hRankR (i : ℕ) (hi : i < (copies g).length) : rRank i = rank (copies g)[i] := by
    simp only [rRank,selectorHighPaddedSlot_live hi,Option.map_some,Option.getD_some]
  have hRankC (i : ℕ) (hi : i < selected.length) : cRank i = selected[i].val := by
    simp only [cRank,job,selectorHighPaddedSlot_live hi,Option.map_some,Option.getD_some]
  have hRWord : ∀ i < rhi-rlo, ((zetaBase+jobs*rRank i+1 : ℕ) : ℤ) ≤ lim.word := by
    intro i hi
    rw [hRLen] at hi
    rw [hRankR i hi]
    have hh := hRowFit _ (List.getElem_mem hi)
    exact (Nat.cast_le.mpr (show zetaBase+jobs*rank (copies g)[i]+1 ≤ lim.space by omega)).trans hSpace
  have hCWord : ∀ i < chi-clo, ((0+1*cRank i+1 : ℕ) : ℤ) ≤ lim.word := by
    intro i hi
    rw [hCLen] at hi
    rw [hRankC i hi]
    have hh : selected[i].val+1 ≤ jobs := selected[i].isLt
    exact (Nat.cast_le.mpr (show 0+1*selected[i].val+1 ≤ lim.space by omega)).trans hSpace
  have hRunR := selectorHighCSRAxis_meets (d := d+1) (base := zetaBase) (stride := jobs) rRank
    hAxis hTag (by omega) hSpace hOne hRPtr hRLo hRHi hROrd (by omega) hRIDs hRTag hRIDSep
    (fun i hi => by rw [hRLen] at hi; rw [hRankR i hi]; exact hRData i hi) hRWord
  let rowFuel := selectorHighAxisTagsTime rows+40
  let colFuel := selectorHighAxisTagsTime cols+40
  let packFuel := rows*(34*cols+70)+110*(rows*cols)+140
  apply Meets.of_body he
  unfold selectorHighCSRInputsBody selectorHighCSRInputsTime
  refine Ends.callToThen hRunR ?_ (by light_side) (by omega) ?_
  swap
  · change 9+rowFuel ≤ rowFuel+colFuel+packFuel+35
    omega
  intro r mid hMid
  have hKeepC (i : ℕ) (hi : i < chi-clo) : mid (colIDs+clo+i) = μ (colIDs+clo+i) :=
    hMid.2 _ (by unfold Apart Outside at *; omega)
  have hKeepCL : mid (colPtr+colGroup) = (clo : ℤ) :=
    (hMid.2 _ (by unfold Apart Outside at *; omega)).trans hCLo
  have hKeepCH : mid (colPtr+colGroup+1) = (chi : ℤ) :=
    (hMid.2 _ (by unfold Apart Outside at *; omega)).trans hCHi
  have hRunC := selectorHighCSRAxis_meets (d := d+1) (base := 0) (stride := 1) cRank
    hAxis hTag (by omega) hSpace hOne hCPtr hKeepCL hKeepCH hCOrd (by omega) hCIDs hCTag hCIDSep
    (fun i hi => by rw [hKeepC i hi]; rw [hCLen] at hi; rw [hRankC i hi]; exact hCData i hi) hCWord
  refine Ends.callToThen hRunC ?_ (by light_side) (by omega) ?_
  swap
  · change 9+colFuel ≤ rowFuel+colFuel+packFuel+35-(9+rowFuel)
    omega
  intro s inputs hInputs
  have hAxisKeep (z : ℕ) (hr : Outside rowTagBase rows z) (hc : Outside colTagBase cols z) :
      inputs z = μ z := (hInputs.2 z hc).trans (hMid.2 z hr)
  have hRTagData (i : ℕ) (hi : i < rows) : inputs (rowTagBase+i) =
      (rTag i : ℤ) := by
    rw [hInputs.2 _ (by unfold Apart Outside at *; omega),hMid.1 i hi,hRLen]
  have hCTagData (i : ℕ) (hi : i < cols) : inputs (colTagBase+i) =
      (cTag i : ℤ) := by rw [hInputs.1 i hi,hCLen]
  have hRowAuth (i : ℕ) :
      rTag i = (((slots i).bind (selectorHighCompressedSlot (copies g) (key g))).map
        (fun b => rowBase b+1)).getD 0 :=
    selectorHighCSR_rowTag_eq (copies g) (key g) rank hKey i
  have hColAuth (i : ℕ) : cTag i = ((job i).map (fun f => f.val+1)).getD 0 :=
    selectorHighCSR_colTag_eq selected i
  have hRowCases (i : ℕ) :
      rTag i = 0 ∨ ∃ b ∈ copies g, rTag i = rowBase b+1 := by
    by_cases hi : i < (copies g).length
    · exact Or.inr ⟨(copies g)[i],List.getElem_mem hi,by
        simp [rTag,selectorHighAxisTag,hi,hRankR i hi,rowBase]⟩
    · exact Or.inl (by simp [rTag,selectorHighAxisTag,hi])
  have hColCases (i : ℕ) :
      cTag i = 0 ∨ ∃ j : Fin jobs, cTag i = j.val+1 := by
    rw [hColAuth]
    cases job i with
    | none => exact Or.inl rfl
    | some j => exact Or.inr ⟨j,rfl⟩
  have hFit (i j : ℕ) : rTag i+cTag j ≤ lim.space := by
    rcases hRowCases i with hR | ⟨b,hb,hR⟩ <;>
      rcases hColCases j with hC | ⟨fj,hC⟩
    · omega
    · have hh := fj.isLt
      omega
    · have hh := hRowFit b hb
      change rowBase b+jobs+2 ≤ lim.space at hh
      omega
    · have hh := hRowFit b hb
      change rowBase b+jobs+2 ≤ lim.space at hh
      have hj := fj.isLt
      omega
  have hCombined (i j : ℕ) (hR : 0 < rTag i) (hC : 0 < cTag j) :
      ∃ b ∈ copies g, ∃ fj : Fin jobs, rTag i+cTag j-2 = rowBase b+fj.val := by
    rcases hRowCases i with h | ⟨b,hb,hb'⟩
    · omega
    rcases hColCases j with h | ⟨fj,hfj⟩
    · omega
    exact ⟨b,hb,fj,by omega⟩
  have hData : ∀ b ∈ copies g, ∀ j : Fin jobs, inputs (rowBase b+j.val) = value b c j := by
    intro b hb j
    obtain ⟨h,_,hr,hc,_⟩ := hCoeff b hb j
    exact (hAxisKeep _ hr hc).trans h
  have hRun := selectorHighOccupiedCompact_meets (d := d+1) width copies hn key value g c hKey slots job rowBase
    hData hCompact hExpand hRow hMaterialize hMap hPack
    (fun i hi => by rw [hRTagData i hi,hRowAuth])
    (fun i hi => by rw [hCTagData i hi,hColAuth])
    (fun i _ => by dsimp only; rw [← hRowAuth]; exact (Nat.cast_le.mpr (by simpa [cTag,selectorHighAxisTag] using hFit i selected.length)).trans hSpace)
    (fun i _ => by dsimp only; rw [← hColAuth]; exact (Nat.cast_le.mpr (by simpa [rTag,selectorHighAxisTag] using hFit (copies g).length i)).trans hSpace)
    hRTag hCTag hRowTmp hColTmp hTable hDst hTmpSep hTmpRR hTmpRC hTmpCR hTmpCC hTableR hTableC hDstTable
    (fun i _ j _ => by dsimp only; rw [← hRowAuth,← hColAuth]; exact hFit i j)
    (fun i _ j _ hr hc => by
      dsimp only at hr hc ⊢
      rw [← hRowAuth] at hr
      rw [← hColAuth] at hc
      rw [← hRowAuth,← hColAuth]
      obtain ⟨b,hb,fj,heq⟩ := hCombined i j hr hc
      rw [heq,hData b hb fj]
      exact (hCoeff b hb fj).2.1)
    (fun i _ j _ hr hc => by
      dsimp only at hr hc ⊢
      rw [← hRowAuth] at hr
      rw [← hColAuth] at hc
      rw [← hRowAuth,← hColAuth]
      obtain ⟨b,hb,fj,heq⟩ := hCombined i j hr hc
      rw [heq]
      exact (hCoeff b hb fj).2.2.2.2)
    hSpace hOne (by omega)
  refine Ends.callTo hRun ?_ (by light_side) (by omega) ?_
  · intro ret out h
    exact ⟨h.1,fun z hr hc hrt hct ht hd => (h.2 z hrt hct ht hd).trans (hAxisKeep z hr hc)⟩
  · change 10+packFuel ≤ (rowFuel+colFuel+packFuel+35-(9+rowFuel))-(9+colFuel)
    omega

end APSPResearch

end

/-! ### merged from `SelectorLowWindowStartupInventory` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open scoped BigOperators
open Light.Filter2

/-- A window group suppresses one bit per selected ordinary coordinate. -/
theorem selectorLowWindowGroupCount_mul_savedBits (k size : ℕ) (hSize : size ≤ 2*k) :
    (2^size*4^(2*k-size))*2^size = (4^k)^2 := by
  calc
    _ = (2^size*2^size)*4^(2*k-size) := by ring
    _ = 4^size*4^(2*k-size) := by rw [← mul_pow]; norm_num
    _ = _ := by rw [← pow_add,Nat.add_sub_of_le hSize,← pow_mul,Nat.mul_comm]

/-- For fixed window size, sum the complete group-key inventory over
the actual pairs of band/mask choices. The band-width factors cancel
both mask inventories and both outer-label inventories. -/
theorem selectorLowWindowStartupInventory_le {Job : Type*}
    (calls : Finset Job) {k size blocks bandsL bandsR masksL masksR copies outerL outerR : ℕ}
    (index : ↥calls → Fin blocks × Fin bandsL × Fin bandsR × Fin masksL × Fin masksR × Fin copies)
    (hIndex : Function.Injective index) (hSize : size ≤ 2*k)
    (hBandL : bandsL*(masksL*4^k) ≤ outerL)
    (hBandR : bandsR*(masksR*4^k) ≤ outerR) :
    (∑ _j ∈ calls, 2^size*4^(2*k-size))*2^size ≤ blocks*copies*outerL*outerR := by
  have hCount := Fintype.card_le_of_injective index hIndex
  simp only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin] at hCount
  rw [Finset.sum_const,nsmul_eq_mul,Nat.mul_assoc,selectorLowWindowGroupCount_mul_savedBits k size hSize]
  calc
    _ ≤ (blocks*(bandsL*(bandsR*(masksL*(masksR*copies)))))*(4^k)^2 :=
      Nat.mul_le_mul_right _ hCount
    _ = blocks*copies*(bandsL*(masksL*4^k))*(bandsR*(masksR*4^k)) := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ hBandL) hBandR

/-- With sufficient window bits and the small-inner guard, the maximum
startup overhead for one group fits inside its saved label quotient.
This uses the actual low rectangular row exponent 11/10. -/
theorem selectorLowWindowStartup_savedBits {M size inner : ℕ}
    (hSize : 36*M ≤ 25*size)
    (hInner : (inner : ℝ) ≤ ((4 : ℝ)^M)^(1/5 : ℝ)) :
    ((4 : ℝ)^M)^(1/2 : ℝ)*(inner : ℝ)^(11/10 : ℝ) ≤ (2 : ℝ)^size := by
  let D := (4 : ℝ)^M
  have hD : 0 < D := by dsimp [D]; positivity
  have hInner' : (inner : ℝ)^(11/10 : ℝ) ≤ D^(11/50 : ℝ) := by
    refine (Real.rpow_le_rpow (by positivity) hInner (by norm_num)).trans_eq ?_
    rw [← Real.rpow_mul hD.le]
    congr 1
    norm_num
  have hPow : D^(18/25 : ℝ) = (2 : ℝ)^(36*(M : ℝ)/25) := by
    dsimp [D]
    rw [show (4 : ℝ)^M = ((2 : ℝ)^(2 : ℕ))^M by norm_num,← pow_mul,← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    push_cast
    ring
  have hR : (36*(M : ℝ))/25 ≤ (size : ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hSize
    push_cast at h
    linarith
  calc
    _ ≤ D^(1/2 : ℝ)*D^(11/50 : ℝ) := mul_le_mul_of_nonneg_left hInner' (by positivity)
    _ = D^(18/25 : ℝ) := by rw [← Real.rpow_add hD]; congr 1; norm_num
    _ = (2 : ℝ)^(36*(M : ℝ)/25) := hPow
    _ ≤ _ := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hR

/-- On the padded physical grid the extra modulus factor costs at most
a fixed constant times the square root of the actual middle word count. -/
theorem selectorLowPhysicalModulus_sqrtMiddle {p s M : ℕ} (C : ℝ)
    (hC : 0 ≤ C) (hP : (p : ℝ) ≤ C*s) (hMid : s*p ≤ 4^M) :
    (p : ℝ) ≤ C^(1/2 : ℝ)*((4 : ℝ)^M)^(1/2 : ℝ) := by
  have hMid' : (s : ℝ)*(p : ℝ) ≤ (4 : ℝ)^M := by exact_mod_cast hMid
  have hSq : (p : ℝ)^2 ≤ C*((4 : ℝ)^M) := by
    have hp := mul_le_mul_of_nonneg_right hP (show 0 ≤ (p : ℝ) by positivity)
    have h := mul_le_mul_of_nonneg_left hMid' hC
    nlinarith only [hp,h]
  have hb : (p : ℝ) ≤ (C*((4 : ℝ)^M))^(1/2 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity : 0 ≤ (p : ℝ)^2) hSq (by norm_num : (0 : ℝ) ≤ 1/2)
    rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity : 0 ≤ (p : ℝ))] at h
    norm_num at h
    exact h
  exact hb.trans_eq (Real.mul_rpow hC (by positivity))

/-- The exact producer quantities imply the startup inventory bound on
the common output scale. Extra independent schedules such as translation
pairs and channels remain in the explicit number of copies. -/
theorem selectorLowPhysicalWindowStartup_le {Job : Type*}
    (calls : Finset Job) {M k size inner blocks bandsL bandsR masksL masksR copies n p s : ℕ}
    (index : ↥calls → Fin blocks × Fin bandsL × Fin bandsR × Fin masksL × Fin masksR × Fin copies)
    (C : ℝ) (hC : 0 ≤ C) (hp : 0 < p)
    (hIndex : Function.Injective index) (hSize : size ≤ 2*k) (hLower : 36*M ≤ 25*size)
    (hInner : (inner : ℝ) ≤ ((4 : ℝ)^M)^(1/5 : ℝ))
    (hBandL : bandsL*(masksL*4^k) ≤ n*oracleUnitSide p)
    (hBandR : bandsR*(masksR*4^k) ≤ n*oracleUnitSide p)
    (hP : (p : ℝ) ≤ C*s) (hMid : s*p ≤ 4^M) :
    ((∑ _j ∈ calls, 2^size*4^(2*k-size) : ℕ) : ℝ)*(inner : ℝ)^(11/10 : ℝ) ≤
      4*C^(1/2 : ℝ)*(blocks : ℝ)*copies*(n : ℝ)^2 := by
  let G : ℝ := (∑ _j ∈ calls, 2^size*4^(2*k-size) : ℕ)
  let D := (4 : ℝ)^M
  let S : ℝ := (2 : ℝ)^size
  have hS : 0 < S := by dsimp [S]; positivity
  have hGroup : G*S ≤ (blocks : ℝ)*copies*(n : ℝ)^2*(oracleUnitSide p : ℝ)^2 := by
    have h := selectorLowWindowStartupInventory_le calls index hIndex hSize hBandL hBandR
    have hh : G*S ≤ ((blocks*copies*(n*oracleUnitSide p)*(n*oracleUnitSide p) : ℕ) : ℝ) := by
      dsimp only [G,S]
      exact_mod_cast h
    refine hh.trans_eq ?_
    push_cast
    ring
  have hSide : (oracleUnitSide p : ℝ)^2 ≤ 4*(p : ℝ) := by
    rw [pow_two]
    exact_mod_cast (oracleUnitSide_bounds hp).2.2.2.le
  have hMod : (p : ℝ) ≤ C^(1/2 : ℝ)*D^(1/2 : ℝ) :=
    selectorLowPhysicalModulus_sqrtMiddle C hC hP hMid
  have hA : D^(1/2 : ℝ)*(inner : ℝ)^(11/10 : ℝ) ≤ S :=
    selectorLowWindowStartup_savedBits hLower hInner
  apply (le_of_mul_le_mul_right _ hS)
  calc
    _ = (G*S)*(inner : ℝ)^(11/10 : ℝ) := by ring
    _ ≤ ((blocks : ℝ)*copies*(n : ℝ)^2*(4*(C^(1/2 : ℝ)*D^(1/2 : ℝ))))*
        (inner : ℝ)^(11/10 : ℝ) := by
      refine mul_le_mul_of_nonneg_right (hGroup.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
        (by positivity)
      exact hSide.trans (mul_le_mul_of_nonneg_left hMod (by norm_num))
    _ = (4*C^(1/2 : ℝ)*(blocks : ℝ)*copies*(n : ℝ)^2)*
        (D^(1/2 : ℝ)*(inner : ℝ)^(11/10 : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hA (by positivity)

/-- In every phase whose trial exponent is at most the block exponent,
the multiplicative prime schedule constant also bounds modulus per block size. -/
theorem selectorLowWitnessModulus_le_block {x : OracleInst}
    (hn : 1 ≤ x.n) (hs : x.s = fullFoldWitnessBlock x.n)
    {phase A : ℝ} (hA : 0 ≤ A) (hPhase : phase ≤ fullFoldWitnessBlockExponent)
    (hUpper : (x.p : ℝ) ≤ A*(x.n : ℝ)^phase) : (x.p : ℝ) ≤ A*x.s := by
  have hnR : (1 : ℝ) ≤ x.n := by exact_mod_cast hn
  refine hUpper.trans (mul_le_mul_of_nonneg_left ?_ hA)
  rw [hs]
  exact (Real.rpow_le_rpow_of_exponent_le hnR hPhase).trans (fullFoldWitnessBlock_bounds hn).1

end APSPResearch

end

/-! ### merged from `SelectorLowWindowBallBound` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open APSP.PriceCertificate
open scoped BigOperators

/-- A biased binomial distribution gives an upper bound for the Hamming
ball at any radius. The bound charges a single exponential factor. -/
theorem selectorLowBinaryBall_geometric_le (size cap : ℕ) (t : ℝ)
    (ht : 0 < t) (ht1 : t ≤ 1) :
    (binaryBallVolume size cap : ℝ)*t^cap ≤ (1+t)^size := by
  rw [binaryBallVolume_eq_sum_choose, Nat.cast_sum, Finset.sum_mul]
  calc
    _ ≤ ∑ j ∈ Finset.range (cap+1), (size.choose j : ℝ)*t^j := by
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one ht.le ht1 (by simpa using Finset.mem_range.mp hj)) (by positivity)
    _ = ∑ j ∈ Finset.range (min cap size+1), (size.choose j : ℝ)*t^j := by
      symm
      apply Finset.sum_subset
      · exact Finset.range_subset_range.mpr (Nat.succ_le_succ (min_le_left _ _))
      · intro j hj hn
        have hJ : j ≤ cap → size < j := by simpa using hn
        have hC : j ≤ cap := by simpa using hj
        rw [Nat.choose_eq_zero_of_lt (hJ hC),Nat.cast_zero, zero_mul]
    _ ≤ ∑ j ∈ Finset.range (size+1), (size.choose j : ℝ)*t^j :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_subset_range.mpr (Nat.succ_le_succ (min_le_right _ _)))
        (fun j _ _ => by positivity)
    _ = _ := by
      rw [add_comm (1 : ℝ) t,add_pow]
      apply Finset.sum_congr rfl
      intro j _
      simp [mul_comm]

/-- A window of at most 1.45 times the middle width with at most
4.7 percent rare slots has the required one-fifth inner dimension. -/
theorem selectorLowWindowBall_witness_le {M size cap : ℕ}
    (hSize : 100*size ≤ 145*M) (hCap : 1000*cap ≤ 47*size) :
    (binaryBallVolume size cap : ℝ) ≤ ((4 : ℝ)^M)^(1/5 : ℝ) := by
  have hA : (21/20 : ℝ) ≤ (2 : ℝ)^(9/125 : ℝ) := by
    apply (pow_le_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ 21/20)
      (by positivity : (0 : ℝ) ≤ 2^(9/125 : ℝ)) (by decide : (125 : ℕ) ≠ 0)).mp
    simp only [← Real.rpow_natCast]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num [show (9/125 : ℝ)*((125 : ℕ) : ℝ) = (9 : ℕ) by norm_num, Real.rpow_natCast]
  have hB : (20 : ℝ) ≤ (2 : ℝ)^(13/3 : ℝ) := by
    apply (pow_le_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ 20)
      (by positivity : (0 : ℝ) ≤ 2^(13/3 : ℝ)) (by decide : (3 : ℕ) ≠ 0)).mp
    simp only [← Real.rpow_natCast]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num [show (13/3 : ℝ)*((3 : ℕ) : ℝ) = (13 : ℕ) by norm_num, Real.rpow_natCast]
  have hG := selectorLowBinaryBall_geometric_le size cap (1/20) (by norm_num) (by norm_num)
  rw [one_div,inv_pow,mul_inv_le_iff₀ (by positivity : 0 < (20 : ℝ)^cap),
    show (1+(20 : ℝ)⁻¹ : ℝ) = 21/20 by norm_num] at hG
  refine hG.trans ?_
  calc
    _ ≤ ((2 : ℝ)^(9/125 : ℝ))^size*((2 : ℝ)^(13/3 : ℝ))^cap :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hA _) (pow_le_pow_left₀ (by positivity) hB _)
        (by positivity) (by positivity)
    _ = (2 : ℝ)^((9/125 : ℝ)*size+(13/3 : ℝ)*cap) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    _ ≤ (2 : ℝ)^((2/5 : ℝ)*M) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hSizeR : (100 : ℝ)*size ≤ 145*M := by exact_mod_cast hSize
      have hCapR : (1000 : ℝ)*cap ≤ 47*size := by exact_mod_cast hCap
      linarith [show (0 : ℝ) ≤ M by positivity]
    _ = _ := by
      have hFour : (4 : ℝ) = (2 : ℝ)^((2 : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]
        norm_num
      rw [hFour, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      push_cast
      ring

/-- Once the middle width is at least 100, rounding the minimum
startup-saving window size leaves the upper dimension guard intact. -/
theorem selectorLowWindowRound_size {M : ℕ} (hM : 100 ≤ M) :
    let size := (36*M+24)/25
    36*M ≤ 25*size ∧ 100*size ≤ 145*M := by
  dsimp only
  omega

end APSPResearch

end

/-! ### merged from `FrontierL2_Build_WArena` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer: the footprint of one tile arena

`l2wa_span_le`: when the three widths are at most the rank `m ≥ 1`, the arena
`[start,endAddress]` has at most `1000·(m+1)²·(d+1)·m^d` cells. The trace workspaces are
`selectorTraceSpace ≤ (d+1)·m^d`, the products `m^d`, and each reserve
`6(1+2b)·visitFuel ≤ 6(1+2m)·5(d+1)·m^d`. The writer cost charges it to the core fuel term.
-/

namespace APSPResearch

theorem l2wa_traceSpace_le {a b m : ℕ} (ha : a ≤ m) (hb : b ≤ m) (n : ℕ) :
    selectorTraceSpace a b n ≤ (n+1)*m^n := by
  induction n with
  | zero => simp [selectorTraceSpace]
  | succ n ih =>
    simp only [selectorTraceSpace]
    have h1 : b*selectorTraceSpace a b n ≤ m*((n+1)*m^n) := Nat.mul_le_mul hb ih
    have h2 : a^(n+1) ≤ m^(n+1) := Nat.pow_le_pow_left ha _
    have h3 : m*((n+1)*m^n) = (n+1)*m^(n+1) := by ring
    nlinarith

theorem l2wa_visitFuel_le {a b m : ℕ} (ha : a ≤ m) (hb : b ≤ m) (hm : 1 ≤ m) (n : ℕ) :
    SelectorBuildTask.visitFuel a b n ≤ 5*((n+1)*m^n) := by
  induction n with
  | zero => simp [SelectorBuildTask.visitFuel]
  | succ n ih =>
    simp only [SelectorBuildTask.visitFuel]
    have h1 : b*(SelectorBuildTask.visitFuel a b n+1) ≤ m*(5*((n+1)*m^n)+1) :=
      Nat.mul_le_mul hb (by omega)
    have h2 : a^(n+1) ≤ m^(n+1) := Nat.pow_le_pow_left ha _
    have h3 : m ≤ m^(n+1) := by
      calc m = m^1 := (pow_one m).symm
        _ ≤ m^(n+1) := Nat.pow_le_pow_right hm (by omega)
    have h4 : 1 ≤ m^(n+1) := Nat.one_le_pow _ _ hm
    have h5 : m*(5*((n+1)*m^n)+1) = 5*((n+1)*m^(n+1))+m := by ring
    nlinarith

/-- The cells of one arena. -/
theorem l2wa_span_le (p : SelectorTileArena) (hl : p.leftWidth ≤ p.rank)
    (hr : p.rightWidth ≤ p.rank) (ho : p.outWidth ≤ p.rank) (hm : 1 ≤ p.rank) :
    p.endAddress+1-p.start ≤ 1000*(p.rank+1)^2*((p.depth+1)*p.rank^p.depth) := by
  have hE : p.endAddress+1-p.start = 2+p.rank*p.leftWidth+p.rank*p.rightWidth+p.outWidth*p.rank+51+
      p.leftWidth^p.depth+p.rightWidth^p.depth+selectorTraceSpace p.rank p.leftWidth p.depth+
      selectorTraceSpace p.rank p.rightWidth p.depth+p.rank^p.depth+selectorTraceSpace p.outWidth p.rank p.depth+p.depth+p.depth+p.depth+
      6*(2*p.depth+1)+(p.reserve p.rank p.leftWidth+p.reserve p.rank p.rightWidth+p.reserve p.outWidth p.rank)+
      (p.leftWidth+p.rightWidth+p.outWidth+p.rank)+1 := by
    simp only [SelectorTileArena.endAddress,SelectorTileArena.records,SelectorTileArena.stack,
      SelectorTileArena.offset,SelectorTileArena.space,SelectorTileArena.power,
      SelectorTileArena.outputWork,SelectorTileArena.products,SelectorTileArena.rightWork,
      SelectorTileArena.leftWork,SelectorTileArena.rightInput,SelectorTileArena.leftInput,
      SelectorTileArena.metadata,SelectorTileMetadataLayout.limit,SelectorTileArena.outCoef,
      SelectorTileArena.rightCoef,SelectorTileArena.leftCoef]
    omega
  set m := p.rank with hmdef
  set d := p.depth
  set X := (d+1)*m^d with hX
  have hmd : 1 ≤ m^d := Nat.one_le_pow _ _ hm
  have hX1 : 1 ≤ X := by rw [hX]; nlinarith
  have hdX : d+1 ≤ X := by rw [hX]; nlinarith
  have hpl : p.leftWidth^d ≤ X := (Nat.pow_le_pow_left hl d).trans (by rw [hX]; nlinarith)
  have hpr : p.rightWidth^d ≤ X := (Nat.pow_le_pow_left hr d).trans (by rw [hX]; nlinarith)
  have hmX : m^d ≤ X := by rw [hX]; nlinarith
  have t1 := l2wa_traceSpace_le (le_refl m) hl d
  have t2 := l2wa_traceSpace_le (le_refl m) hr d
  have t3 := l2wa_traceSpace_le ho (le_refl m) d
  have v1 := l2wa_visitFuel_le (le_refl m) hl hm d
  have v2 := l2wa_visitFuel_le (le_refl m) hr hm d
  have v3 := l2wa_visitFuel_le ho (le_refl m) hm d
  have r1 : p.reserve m p.leftWidth ≤ 6*(1+2*m)*(5*X) := by
    unfold SelectorTileArena.reserve; exact Nat.mul_le_mul (by omega) v1
  have r2 : p.reserve m p.rightWidth ≤ 6*(1+2*m)*(5*X) := by
    unfold SelectorTileArena.reserve; exact Nat.mul_le_mul (by omega) v2
  have r3 : p.reserve p.outWidth m ≤ 6*(1+2*m)*(5*X) := by
    unfold SelectorTileArena.reserve; exact Nat.mul_le_mul (by omega) v3
  have c1 : m*p.leftWidth ≤ m*m := Nat.mul_le_mul_left _ hl
  have c2 : m*p.rightWidth ≤ m*m := Nat.mul_le_mul_left _ hr
  have c3 : p.outWidth*m ≤ m*m := Nat.mul_le_mul_right _ ho
  have t1' : selectorTraceSpace m p.leftWidth d ≤ X := by rw [hX]; exact t1
  have t2' : selectorTraceSpace m p.rightWidth d ≤ X := by rw [hX]; exact t2
  have t3' : selectorTraceSpace p.outWidth m d ≤ X := by rw [hX]; exact t3
  have e6 : 6*(1+2*m)*(5*X) = 30*X+60*(m*X) := by ring
  rw [e6] at r1 r2 r3
  have hK : 1 ≤ (m+1)^2 := Nat.one_le_pow _ _ (by omega)
  have hsq : (m+1)^2 = m*m+2*m+1 := by ring
  have hmm : m*m ≤ (m+1)^2 := by omega
  have hmK : m ≤ (m+1)^2 := by omega
  have hXY : X ≤ (m+1)^2*X := Nat.le_mul_of_pos_left _ (by omega)
  have hmXY : m*X ≤ (m+1)^2*X := Nat.mul_le_mul_right _ hmK
  have hKY : (m+1)^2 ≤ (m+1)^2*X := Nat.le_mul_of_pos_right _ hX1
  have hfin : 1000*(m+1)^2*X = 1000*((m+1)^2*X) := by ring
  rw [hE,hfin]
  generalize (m+1)^2*X = Y at *
  omega

end APSPResearch

#print axioms APSPResearch.l2wa_span_le

end

/-! ### merged from `FrontierL2_Build_EmitAPanelsDfsMath` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 emit, A panels: the depth-first subset order (pure)

`l2weaSubs W lo m` lists the size-`m` subsets of `[lo, W)` as increasing lists, in the order
of a depth-first visit (first element first). `l2weaDfs W act lo m f` is the list of values the
native visitor writes: `f·∏_{y ∈ s} act y` for every listed subset `s`.

* `l2weaDfs_eq`: the values are the products over the listed subsets;
* `l2weaSubs_length`: there are `C(W-lo, m)` of them;
* `l2weaSubs_enum`: the `t`-th listed subset of `[0, W)` is the `t`-th subset of
  `SelectorSubset.enumerate W m` (lexicographic rank);
* `l2weaTime_le`: the visit time `l2weaTime` is `O(C(N+1, m))`.
-/

namespace APSPResearch
namespace Frontier

open Finset

/-- The size-`m` subsets of `[lo, W)`, as increasing lists, in depth-first order. -/
def l2weaSubs (W : ℕ) : ℕ → ℕ → List (List ℕ)
  | _, 0 => [[]]
  | lo, m+1 => (List.range (W-m-lo)).flatMap fun i => (l2weaSubs W (lo+i+1) m).map ((lo+i) :: ·)

/-- The values written by the depth-first visitor from flag `f`. -/
def l2weaDfs (W : ℕ) (act : ℕ → ℤ) : ℕ → ℕ → ℤ → List ℤ
  | _, 0, f => [f]
  | lo, m+1, f => (List.range (W-m-lo)).flatMap fun i => l2weaDfs W act (lo+i+1) m (f*act (lo+i))

theorem l2weaDfs_eq (W : ℕ) (act : ℕ → ℤ) (m : ℕ) :
    ∀ lo f, l2weaDfs W act lo m f = (l2weaSubs W lo m).map fun s => f*(s.map act).prod := by
  induction m with
  | zero => intro lo f; simp [l2weaDfs, l2weaSubs]
  | succ m ih =>
    intro lo f
    simp only [l2weaDfs, l2weaSubs, List.map_flatMap, List.map_map]
    congr 1
    funext i
    rw [ih]
    congr 1
    funext s
    simp [mul_assoc]

theorem l2wea_sum_range_choose (N m : ℕ) :
    ∑ i ∈ range (N-m), (N-i-1).choose m = N.choose (m+1) := by
  rcases Nat.lt_or_ge N (m+1) with h|h
  · rw [show N-m = 0 by omega, Nat.choose_eq_zero_of_lt h]; simp
  · have e : ∑ i ∈ range (N-m), (N-i-1).choose m = ∑ z ∈ Icc m (N-1), z.choose m := by
      refine Finset.sum_nbij' (fun i => N-i-1) (fun z => N-1-z) ?_ ?_ ?_ ?_ ?_
      · intro i hi; simp only [mem_range] at hi; simp only [mem_Icc]; omega
      · intro z hz; simp only [mem_Icc] at hz; simp only [mem_range]; omega
      · intro i hi; simp only [mem_range] at hi; omega
      · intro z hz; simp only [mem_Icc] at hz; omega
      · intro i _; rfl
    rw [e, Nat.sum_Icc_choose, show N-1+1 = N by omega]

theorem l2wea_flatMap_length {α : Type*} (n : ℕ) (f : ℕ → List α) :
    ((List.range n).flatMap f).length = ∑ i ∈ range n, (f i).length := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih, sum_range_succ]; simp

theorem l2weaSubs_length (W m : ℕ) : ∀ lo, (l2weaSubs W lo m).length = (W-lo).choose m := by
  induction m with
  | zero => intro lo; simp [l2weaSubs]
  | succ m ih =>
    intro lo
    simp only [l2weaSubs]
    rw [l2wea_flatMap_length]
    simp only [List.length_map, ih]
    have e : W-m-lo = (W-lo)-m := by omega
    rw [e, ← l2wea_sum_range_choose (W-lo) m]
    exact Finset.sum_congr rfl fun i _ => by congr 1; omega

theorem l2weaDfs_length (W : ℕ) (act : ℕ → ℤ) (lo m : ℕ) (f : ℤ) :
    (l2weaDfs W act lo m f).length = (W-lo).choose m := by
  rw [l2weaDfs_eq, List.length_map, l2weaSubs_length]

/-! ## Shape of the listed subsets -/

theorem l2weaSubs_mem (W m : ℕ) : ∀ lo, ∀ s ∈ l2weaSubs W lo m,
    s.length = m ∧ s.Pairwise (· < ·) ∧ ∀ y ∈ s, lo ≤ y ∧ y < W := by
  induction m with
  | zero => intro lo s hs; simp [l2weaSubs] at hs; subst hs; simp
  | succ m ih =>
    intro lo s hs
    simp only [l2weaSubs, List.mem_flatMap, List.mem_range, List.mem_map] at hs
    obtain ⟨i, hi, s', hs', rfl⟩ := hs
    obtain ⟨h1, h2, h3⟩ := ih _ s' hs'
    refine ⟨by simp [h1], List.pairwise_cons.mpr ⟨fun y hy => by have := h3 y hy; omega, h2⟩, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · omega
    · have := h3 y hy; omega

/-- The lexicographic order of increasing lists of length `m`, through their coordinates. -/
def l2weaLex (m : ℕ) (s s' : List ℕ) : Prop :=
  SelectorSubsetLexLT m (fun i => s.getD i 0) (fun i => s'.getD i 0)

theorem l2weaLex_cons_lt {m a b : ℕ} {s s' : List ℕ} (h : a < b) :
    l2weaLex (m+1) (a :: s) (b :: s') :=
  ⟨0, by omega, by simpa using h, fun i hi => absurd hi (Nat.not_lt_zero _)⟩

theorem l2weaLex_cons_eq {m a : ℕ} {s s' : List ℕ} (h : l2weaLex m s s') :
    l2weaLex (m+1) (a :: s) (a :: s') := by
  obtain ⟨p, hp, hlt, hpre⟩ := h
  refine ⟨p+1, by omega, by simpa using hlt, fun i hi => ?_⟩
  rcases i with _|i
  · simp
  · simpa using hpre i (by omega)

theorem l2weaSubs_sorted (W m : ℕ) : ∀ lo, (l2weaSubs W lo m).Pairwise (l2weaLex m) := by
  induction m with
  | zero => intro lo; simp [l2weaSubs]
  | succ m ih =>
    intro lo
    simp only [l2weaSubs]
    rw [List.pairwise_flatMap]
    refine ⟨fun i _ => ?_, ?_⟩
    · exact (List.pairwise_map).mpr ((ih _).imp fun h => l2weaLex_cons_eq h)
    · refine (List.pairwise_lt_range).imp_of_mem ?_
      intro i j _ _ hij s hs s' hs'
      simp only [List.mem_map] at hs hs'
      obtain ⟨u, -, rfl⟩ := hs
      obtain ⟨u', -, rfl⟩ := hs'
      exact l2weaLex_cons_lt (by omega)

/-! ## The listed order is the lexicographic enumeration -/

theorem l2weaSubs_valid {W m : ℕ} {s : List ℕ} (hs : s ∈ l2weaSubs W 0 m) :
    SelectorSubsetValid W m (fun i => s.getD i 0) := by
  obtain ⟨h1, h2, h3⟩ := l2weaSubs_mem W m 0 s hs
  refine ⟨fun i hi => ?_, fun i j hij hj => ?_⟩
  · show s.getD i 0 < W
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact (h3 _ (List.getElem_mem _)).2
  · show s.getD i 0 < s.getD j 0
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    exact List.pairwise_iff_getElem.mp h2 i j (by omega) (by omega) hij

/-- The `t`-th listed subset as a `SelectorSubset`. -/
def l2weaSubAt (W m : ℕ) (t : Fin (W.choose m)) : SelectorSubset W m :=
  SelectorSubset.ofCoords (l2weaSubs_valid (s := (l2weaSubs W 0 m)[t.val]'(by
    rw [l2weaSubs_length, Nat.sub_zero]; exact t.isLt)) (List.getElem_mem _))

theorem l2weaSubAt_strictMono (W m : ℕ) : StrictMono (l2weaSubAt W m) := by
  intro t t' htt'
  have hl := l2weaSubs_length W m 0
  rw [Nat.sub_zero] at hl
  have hp := List.pairwise_iff_getElem.mp (l2weaSubs_sorted W m 0) t.val t'.val
    (by rw [hl]; exact t.isLt) (by rw [hl]; exact t'.isLt) htt'
  apply SelectorSubset.lt_iff_coords.mpr
  obtain ⟨p, hpm, hlt, hpre⟩ := hp
  refine ⟨p, hpm, ?_, fun i hi => ?_⟩
  · simp only [l2weaSubAt, SelectorSubset.ofCoords_coords _ hpm]; exact hlt
  · simp only [l2weaSubAt, SelectorSubset.ofCoords_coords _ (hi.trans hpm)]; exact hpre i hi

theorem l2weaSubAt_eq (W m : ℕ) : l2weaSubAt W m = SelectorSubset.enumerate W m := by
  classical
  have hc : (Finset.univ : Finset (SelectorSubset W m)).card = W.choose m := by
    simp [SelectorSubset.card]
  have h1 := Finset.orderEmbOfFin_unique hc (f := l2weaSubAt W m) (fun _ => Finset.mem_univ _)
    (l2weaSubAt_strictMono W m)
  funext t
  rw [h1]
  have h2 : ∀ g : Fin (W.choose m) ≃o SelectorSubset W m, g = SelectorSubset.enumerate W m →
      (Finset.univ.orderEmbOfFin hc) t = g t := by
    intro g hg
    have h3 := Finset.orderEmbOfFin_unique hc (f := g) (fun _ => Finset.mem_univ _) g.strictMono
    rw [h3]
  exact h2 _ rfl

/-- (rank) The `t`-th listed subset has the coordinates of the `t`-th lexicographic subset. -/
theorem l2weaSubs_enum {W m : ℕ} (t : Fin (W.choose m)) {i : ℕ} (hi : i < m) :
    ((l2weaSubs W 0 m)[t.val]'(by rw [l2weaSubs_length, Nat.sub_zero]; exact t.isLt)).getD i 0 =
      (SelectorSubset.enumerate W m t).coords i := by
  rw [← l2weaSubAt_eq]
  simp only [l2weaSubAt, SelectorSubset.ofCoords_coords _ hi]

/-! ## Time of the visitor -/

/-- The time of the visit of size `m` with `N = W-lo` positions left: `a` for a leaf, and `b`
plus `c` per child for an inner node. -/
def l2weaTime (a b c : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => a
  | N, m+1 => b+∑ i ∈ range (N-m), (c+l2weaTime a b c (N-i-1) m)

theorem l2weaTime_le (a b c : ℕ) (m : ℕ) :
    ∀ N, m ≤ N+1 → l2weaTime a b c N m+c ≤ (a+b+c)*(N+1).choose m := by
  induction m with
  | zero => intro N _; simp [l2weaTime]
  | succ m ih =>
    intro N hN
    simp only [l2weaTime]
    have hs : ∑ i ∈ range (N-m), (c+l2weaTime a b c (N-i-1) m) ≤
        ∑ i ∈ range (N-m), (a+b+c)*(N-i).choose m := by
      refine Finset.sum_le_sum fun i hi => ?_
      simp only [mem_range] at hi
      have := ih (N-i-1) (by omega)
      rw [show N-i-1+1 = N-i by omega] at this
      omega
    have e2 := l2wea_sum_range_choose (N+1) m
    rw [show N+1-m = (N-m)+1 by omega, Finset.sum_range_succ,
      show N+1-(N-m)-1 = m by omega, Nat.choose_self] at e2
    have e3 : ∑ i ∈ range (N-m), (N+1-i-1).choose m = ∑ i ∈ range (N-m), (N-i).choose m :=
      Finset.sum_congr rfl fun i _ => by congr 1; omega
    rw [e3] at e2
    have he : ∑ i ∈ range (N-m), (a+b+c)*(N-i).choose m = (a+b+c)*((N+1).choose (m+1)-1) := by
      rw [← Finset.mul_sum]; congr 1; omega
    have hC : 1 ≤ (N+1).choose (m+1) := Nat.choose_pos (by omega)
    have hm : (a+b+c)*((N+1).choose (m+1)-1)+(a+b+c) = (a+b+c)*(N+1).choose (m+1) := by
      rw [← Nat.mul_succ]; congr 1; omega
    omega

end Frontier
end APSPResearch

end

-- ported by pkg/scripts/port.py

import Submission.M29
import Submission.M31
import Submission.M32
import Submission.M33
import Submission.M35
import Submission.M36
import Submission.M4
import Submission.M41

set_option autoImplicit true
set_option maxHeartbeats 800000

/-! ### merged from `UpstreamBlockMajorHandoff` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Full-fold payload boundary for the verified filtering host

The upstream imports are from the Apache-2.0 verifier submission
`emre9690-absorption-retune` at `303d5bb0e00b91be0aed2e27f4ba8c0a6d205445`.
This module checks the full-fold selected values against its counting specification
and adapts a scratch-output evaluator to the existing oracle calling convention.
-/

namespace APSPResearch

open Light Light.Filter2

theorem blockMajorModularCount_eq_cntOf
    (n s p : ℕ) (ab bc ac : List ℤ) (index : ℕ) :
    blockMajorModularCount n s p ab bc ac index = cntOf n s p ab bc ac index := by
  unfold blockMajorModularCount cntOf
  dsimp only
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_range]
  simp only [InBlock, triSum]
  tauto

/-- The signed normalization needs to be verified only at the caller's actual
block-major requests. The normalized integer list is the upstream payload. -/
theorem normalizedBlockMajor_eq_cntList (x : OracleInst) (depth : ℕ) (width : ℤ)
    (low high : ℕ → ℕ → ℤ → ℤ → ℤ)
    (hscaled : ∀ index < x.len,
      let pair := index % (x.n*x.n)
      let residue := x.AB.getD pair 0 % (x.p : ℤ)
      low (index/(x.n*x.n)) pair (residue % width) (residue / width) +
        high (index/(x.n*x.n)) pair (residue % width) (residue / width) =
        (4 : ℤ)^depth * (blockMajorModularCount x.n x.s x.p x.AB x.BC x.AC index : ℤ)) :
    readBlockMajorFoldedCounts x.n x.s x.p x.AB width (normalizeFoldedSelectors depth low high) =
      cntList x.n x.s x.p x.AB x.BC x.AC := by
  unfold readBlockMajorFoldedCounts cntList
  apply List.map_congr_left
  intro index hm
  have hi : index < x.len := List.mem_range.mp hm
  dsimp only
  rw [normalizeFoldedSelectors_exact depth low high _ _ _ _ _ (hscaled index hi),
    blockMajorModularCount_eq_cntOf]

theorem upstreamCntList_length (x : OracleInst) :
    (cntList x.n x.s x.p x.AB x.BC x.AC).length = x.len := by
  simp [cntList, OracleInst.len]

/-- Copy a normalized count payload from the scratch region at `fr` to
the caller's count cells, preserving the original frame below `fr`. -/
theorem copyBlockMajorPayload_meets {lim : Limits} {P : Program} {pCopy d fr : ℕ}
    {x : OracleInst} {μ₀ μ : ℕ → ℤ}
    (hcopy : P[pCopy]? = some copyBody)
    (hbelow : x.cnt + x.len ≤ fr) (hspace : fr + x.len ≤ lim.space)
    (hwords : (lim.space : ℤ) ≤ lim.word)
    (hseg : Seg μ fr (cntList x.n x.s x.p x.AB x.BC x.AC))
    (hkept : Kept μ₀ μ fr) :
    Meets lim P pCopy d [(fr : ℤ), x.cnt, x.len] μ (copyTime x.len) (oracleTask.Post x μ₀ fr) := by
  have hdestination : x.cnt + x.len ≤ lim.space := hbelow.trans (by omega)
  refine (copy_meets hcopy hwords hspace hdestination (Or.inr hbelow)).mono le_rfl ?_
  rintro _ μ' ⟨hread, houtside⟩
  refine ⟨?_, hkept.then houtside (fun _ h => h)⟩
  intro i hi
  exact (hread i (by simpa only [upstreamCntList_length] using hi)).trans (hseg i hi)

/-- The evaluator receives the original matrices, block size and modulus.
It writes the count list starting at the incoming scratch pointer and
returns its length, leaving every cell below that pointer intact. -/
def foldedScratchOracleTask : TaskN where
  Inst := OracleInst
  pars x := oracleTask.pars x
  args x := [x.n, x.U, x.ab, x.bc, x.ac, x.s, x.p]
  Pre x μ fr := x.toTriInst.Pre μ fr ∧ 1 ≤ x.s ∧ x.s ≤ x.n ∧ 1 ≤ x.p
  Post x μ fr len μ' :=
    len = (x.len : ℤ) ∧ Seg μ' fr (cntList x.n x.s x.p x.AB x.BC x.AC) ∧ Kept μ μ' fr

/-- Restrict the modulus admitted by an oracle branch, preserving its
calling convention and output contract. -/
def oracleTaskWhen (guard : OracleInst → Prop) : TaskN :=
  { oracleTask with Pre := fun x μ fr => oracleTask.Pre x μ fr ∧ guard x }

def foldedScratchOracleTaskWhen (guard : OracleInst → Prop) : TaskN :=
  { foldedScratchOracleTask with Pre := fun x μ fr => foldedScratchOracleTask.Pre x μ fr ∧ guard x }

theorem foldedScratchOracleTask_post_of_selectors (x : OracleInst) (fr depth : ℕ) (width : ℤ)
    (low high : ℕ → ℕ → ℤ → ℤ → ℤ) {μ μ' : ℕ → ℤ} {ret : ℤ}
    (hret : ret = (x.len : ℤ))
    (hseg : Seg μ' fr (readBlockMajorFoldedCounts x.n x.s x.p x.AB width
      (normalizeFoldedSelectors depth low high)))
    (hkept : Kept μ μ' fr)
    (hscaled : ∀ index < x.len,
      let pair := index % (x.n*x.n)
      let residue := x.AB.getD pair 0 % (x.p : ℤ)
      low (index/(x.n*x.n)) pair (residue % width) (residue / width) +
        high (index/(x.n*x.n)) pair (residue % width) (residue / width) =
        (4 : ℤ)^depth * (blockMajorModularCount x.n x.s x.p x.AB x.BC x.AC index : ℤ)) :
    foldedScratchOracleTask.Post x μ fr ret μ' :=
  ⟨hret, (normalizedBlockMajor_eq_cntList x depth width low high hscaled) ▸ hseg, hkept⟩

/-- Call the scratch evaluator, then copy the result with the upstream
instruction sequence. Local nine holds the returned payload length. -/
def foldedOracleBody (pEval pCopy : ℕ) : Stmt :=
  .seq
    (.call pEval [.var 0, .var 1, .var 2, .var 3, .var 4, .var 5, .var 6, .var 8] 9)
    (.call pCopy [.var 8, .var 7, .var 9] 9)

theorem foldedOracleBody_ends {lim : Limits} {P : Program} {d pEval pCopy evalTime fr : ℕ}
    {x : OracleInst} {μ : ℕ → ℤ}
    (hpre : x.Pre μ fr) (hspace : fr + x.len ≤ lim.space)
    (hwords : (lim.space : ℤ) ≤ lim.word) (hdepth : d < lim.depth)
    (hcopy : P[pCopy]? = some copyBody)
    (heval : Meets lim P pEval (d + 1) (foldedScratchOracleTask.args x ++ [(fr : ℤ)]) μ
      evalTime (foldedScratchOracleTask.Post x μ fr)) :
    Ends lim P d (foldedOracleBody pEval pCopy)
      ⟨frame (oracleTask.args x ++ [(fr : ℤ)]), μ⟩
      (evalTime + copyTime x.len + 15)
      (fun σ => oracleTask.Post x μ fr (σ.loc 0) σ.mem) := by
  unfold foldedOracleBody
  refine Ends.callToThen heval ?_ ?_ hdepth ?_
  · rintro len μ' ⟨rfl, hseg, hkept⟩
    have h := copyBlockMajorPayload_meets (d := d+1) hcopy hpre.belowCnt hspace
      hwords hseg hkept
    refine Ends.callTo h (fun _ _ post => post) ?_ hdepth ?_
    · simp [oracleTask, Expr.Safe, Expr.val, frame, setLocal]
    · simp [Expr.cost]
      omega
  · simp [oracleTask, foldedScratchOracleTask, Expr.Safe, Expr.val, frame]
  · simp [Expr.cost]
    omega

private def payloadLengthOfPars (pars : List ℕ) : ℕ :=
  let n := pars[0]?.getD 0
  let s := pars[2]?.getD 1
  (n + s - 1) / s * (n*n)

def foldedOracleTime (evalTime : List ℕ → ℕ) (pars : List ℕ) : ℕ :=
  evalTime pars + copyTime (payloadLengthOfPars pars) + 15

theorem foldedOracleTime_eq (evalTime : List ℕ → ℕ) (x : OracleInst) :
    foldedOracleTime evalTime (oracleTask.pars x) =
      evalTime (oracleTask.pars x) + (16 * x.len + 21) := by
  simp only [foldedOracleTime, copyTime]
  change evalTime (oracleTask.pars x) + (16 * x.len + 6) + 15 = _
  omega

def foldedOracleNeed (evalNeed : List ℕ → Need) (pars : List ℕ) : Need :=
  let e := evalNeed pars
  { word := e.word, cells := max e.cells (payloadLengthOfPars pars), depth := e.depth + 1 }

/-- A scratch evaluator gives an upstream oracle solver with one extra
call level and a linear payload copy. The evaluator and the copy reuse
the same scratch space. -/
theorem foldedOracle_solves_when {P : Program} {pEval pCopy pOracle : ℕ}
    {evalTime : List ℕ → ℕ} {evalNeed : List ℕ → Need} {guard : OracleInst → Prop}
    (heval : SolvesN (foldedScratchOracleTaskWhen guard) P pEval evalTime evalNeed)
    (hcopy : P[pCopy]? = some copyBody)
    (hbody : P[pOracle]? = some (foldedOracleBody pEval pCopy)) :
    SolvesN (oracleTaskWhen guard) P pOracle (foldedOracleTime evalTime) (foldedOracleNeed evalNeed) := by
  refine ⟨_, hbody, ?_⟩
  intro R lim d x μ fr ⟨hpre,hguard⟩ hneed
  have hlen : payloadLengthOfPars (oracleTask.pars x) = x.len := rfl
  have hcells : fr + max (evalNeed (oracleTask.pars x)).cells x.len ≤ lim.space := by
    simpa only [foldedOracleNeed, oracleTaskWhen, hlen] using hneed.cells
  have hdepth : d + ((evalNeed (oracleTask.pars x)).depth + 1) ≤ lim.depth := hneed.depth
  have hpre' : foldedScratchOracleTask.Pre x μ fr :=
    ⟨hpre.toPre, hpre.s_pos, hpre.s_le, hpre.p_pos⟩
  have hneed' : (evalNeed (foldedScratchOracleTask.pars x)).Ok lim fr (d+1) :=
    ⟨hneed.word, (Nat.add_le_add_left (le_max_left _ _) _).trans hcells,
      hneed.space, by change d+1+(evalNeed (oracleTask.pars x)).depth ≤ lim.depth; omega⟩
  have hspace : fr + x.len ≤ lim.space :=
    (Nat.add_le_add_left (le_max_right _ _) _).trans hcells
  have hc : (P ++ R)[pCopy]? = some copyBody := getElem?_append_of_eq_some hcopy R
  simpa only [foldedOracleTime, oracleTaskWhen, hlen, foldedScratchOracleTaskWhen, foldedScratchOracleTask] using foldedOracleBody_ends hpre hspace hneed.space
    (by omega) hc (heval.meets R x ⟨hpre',hguard⟩ hneed')

theorem foldedOracle_solves {P : Program} {pEval pCopy pOracle : ℕ}
    {evalTime : List ℕ → ℕ} {evalNeed : List ℕ → Need}
    (heval : SolvesN foldedScratchOracleTask P pEval evalTime evalNeed)
    (hcopy : P[pCopy]? = some copyBody)
    (hbody : P[pOracle]? = some (foldedOracleBody pEval pCopy)) :
    SolvesN oracleTask P pOracle (foldedOracleTime evalTime) (foldedOracleNeed evalNeed) := by
  have hEval : SolvesN (foldedScratchOracleTaskWhen (fun _ => True)) P pEval evalTime evalNeed := by
    obtain ⟨body,hb,hr⟩ := heval
    exact ⟨body,hb,fun R lim d x μ fr hpre hneed => hr R lim d x μ fr hpre.1 hneed⟩
  obtain ⟨body,hb,hr⟩ := foldedOracle_solves_when hEval hcopy hbody
  exact ⟨body,hb,fun R lim d x μ fr hpre hneed => hr R lim d x μ fr ⟨hpre,trivial⟩ hneed⟩

theorem blockMajorLength_le_cube (n s : ℕ) :
    (n + s - 1) / s * (n*n) ≤ n ^ 3 := by
  have hblocks : (n + s - 1) / s ≤ n := by
    by_cases h : s = 0
    · simp [h]
    · have hs : 0 < s := Nat.pos_of_ne_zero h
      have hmul : n ≤ n * s := Nat.le_mul_of_pos_right n hs
      apply Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hs).2 ?_)
      calc
        n + s - 1 < n + s := by omega
        _ ≤ n * s + s := Nat.add_le_add_right hmul s
        _ = (n + 1) * s := by rw [Nat.add_mul, Nat.one_mul]
  exact (Nat.mul_le_mul_right (n*n) hblocks).trans_eq (by ring)

private theorem payloadLengthOfPars_le_polyBound (pars : List ℕ) :
    payloadLengthOfPars pars ≤ polyBound 0 3 pars := by
  cases pars with
  | nil => decide
  | cons n ps =>
    have hp : 0 < (ps.map (· + 1)).prod := List.prod_pos (by simp)
    calc
      payloadLengthOfPars (n :: ps) ≤ n ^ 3 := blockMajorLength_le_cube ..
      _ ≤ ((n+1) * (ps.map (· + 1)).prod)^3 :=
        Nat.pow_le_pow_left
          ((Nat.le_succ n).trans (Nat.le_mul_of_pos_right _ hp)) _
      _ = polyBound 0 3 (n :: ps) := by simp [polyBound]

theorem foldedOracleNeed_poly {evalNeed : List ℕ → Need} (heval : PolyNeedN evalNeed) :
    PolyNeedN (foldedOracleNeed evalNeed) := by
  obtain ⟨s,k,h⟩ := heval
  refine ⟨1+s,max k 3,fun ps => ?_⟩
  obtain ⟨hw,hc,hd⟩ := h ps
  have up : polyBound s k ps ≤ polyBound (1+s) (max k 3) ps :=
    polyBound_mono (by omega) (le_max_left _ _) ps
  have hlen : payloadLengthOfPars ps ≤ polyBound (1+s) (max k 3) ps :=
    (payloadLengthOfPars_le_polyBound ps).trans
      (polyBound_mono (Nat.zero_le _) (le_max_right _ _) ps)
  have hdep : (evalNeed ps).depth + 1 ≤ polyBound (1+s) (max k 3) ps := by
    calc
      _ ≤ 2 * polyBound s k ps := by have := one_le_polyBound s k ps; omega
      _ = polyBound (1+s) k ps := polyBound_mul s 1 k ps
      _ ≤ polyBound (1+s) (max k 3) ps := polyBound_mono le_rfl (le_max_left _ _) ps
  exact ⟨hw.trans up, max_le (hc.trans up) hlen, hdep⟩

/-- Append the existing copy routine and the adapter to the evaluator's
program, leaving its procedure numbers intact. -/
def appendFoldedOracle (P : Program) (pEval : ℕ) : Program :=
  P ++ [copyBody, foldedOracleBody pEval P.length]

theorem appendFoldedOracle_solves_when {P : Program} {pEval : ℕ}
    {evalTime : List ℕ → ℕ} {evalNeed : List ℕ → Need} {guard : OracleInst → Prop}
    (heval : SolvesN (foldedScratchOracleTaskWhen guard) P pEval evalTime evalNeed) :
    SolvesN (oracleTaskWhen guard) (appendFoldedOracle P pEval) (P.length + 1)
      (foldedOracleTime evalTime) (foldedOracleNeed evalNeed) := by
  unfold appendFoldedOracle
  apply foldedOracle_solves_when (heval.append [copyBody, foldedOracleBody pEval P.length])
  · rw [List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  · rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    rfl

theorem appendFoldedOracle_solves {P : Program} {pEval : ℕ}
    {evalTime : List ℕ → ℕ} {evalNeed : List ℕ → Need}
    (heval : SolvesN foldedScratchOracleTask P pEval evalTime evalNeed) :
    SolvesN oracleTask (appendFoldedOracle P pEval) (P.length + 1)
      (foldedOracleTime evalTime) (foldedOracleNeed evalNeed) := by
  unfold appendFoldedOracle
  apply foldedOracle_solves (heval.append [copyBody, foldedOracleBody pEval P.length])
  · rw [List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  · rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    rfl

end APSPResearch

end

/-! ### merged from `UpstreamFoldedNormalize` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
Native-word normalization of selected full-fold Walsh coefficients. The exact
quotient loop reads a reusable table of powers of two, whose production is
verified by the upstream `Light.powTable_meets` theorem.
-/

namespace APSPResearch

open Light

/-- Process one quotient bit, from the most significant down. The remaining
scaled numerator stays in local zero. -/
def exactQuotientBit : Stmt :=
  .set 3 (v 3 -' k 1) ;;
  .set 5 (M (v 2 +' v 3)) ;;
  .set 6 (v 1 *' v 5) ;;
  .ite (v 0 <' v 6) .skip (.set 0 (v 0 -' v 6) ;; .set 4 (v 4 +' v 5))

/-- `exactQuotientBody(x, scale, powers, bits)` returns the nonnegative
quotient when the division is exact and the quotient is below `2^bits`. -/
def exactQuotientBody : Stmt :=
  .set 4 (k 0) ;;
  .while (k 0 <' v 3) exactQuotientBit ;;
  .set 0 (v 4)

def exactQuotientTime (bits : ℕ) : ℕ := 29*bits+8

private def ExactQuotientInv (μ : ℕ → ℤ) (scale powers bits quotient j : ℕ) (σ : State) : Prop :=
  ∃ (rest acc : ℕ) (scratchBit scratchProduct : ℤ),
    rest < 2^(bits-j) ∧ acc + rest = quotient ∧
    σ = ⟨frame [(scale : ℤ)*rest, scale, powers, (↑(bits-j) : ℤ), acc, scratchBit, scratchProduct], μ⟩

theorem exactQuotient_meets
    {lim : Limits} {P : Program} {entry d scale powers bits quotient : ℕ}
    {μ : ℕ → ℤ}
    (hentry : P[entry]? = some exactQuotientBody)
    (hscale : 0 < scale) (hquot : quotient < 2^bits)
    (hseg : Seg μ powers (powList 2 bits))
    (hregion : powers + bits ≤ lim.space)
    (hwords : (lim.space : ℤ) ≤ lim.word)
    (hmax : (scale : ℤ) * (2 : ℤ)^bits ≤ lim.word) :
    Meets lim P entry d [(scale : ℤ)*quotient, scale, powers, bits] μ
      (exactQuotientTime bits) (fun value μ' => value = (quotient : ℤ) ∧ μ' = μ) := by
  apply Meets.of_body hentry
  have hs1 : (1 : ℤ) ≤ scale := by omega
  have hp1 : (1 : ℤ) ≤ (2 : ℤ)^bits := one_le_pow₀ (by norm_num)
  have hq' : (quotient : ℤ) ≤ (2 : ℤ)^bits := by exact_mod_cast hquot.le
  have hw1 : (1 : ℤ) ≤ lim.word := calc
    1 ≤ (scale : ℤ) * (2 : ℤ)^bits := by nlinarith
    _ ≤ lim.word := hmax
  have hqword : (quotient : ℤ) ≤ lim.word := calc
    (quotient : ℤ) ≤ (scale : ℤ) * (2 : ℤ)^bits := by nlinarith
    _ ≤ lim.word := hmax
  have hrword (n : ℕ) (hn : n ≤ 2^bits) : (scale : ℤ) * n ≤ lim.word := by
    have hn' : (n : ℤ) ≤ (2 : ℤ)^bits := by exact_mod_cast hn
    exact (mul_le_mul_of_nonneg_left hn' (by positivity)).trans hmax
  unfold exactQuotientBody
  light_set 0 using exactQuotientTime
  have hloop :
      Ends lim P d (.while (k 0 <' v 3) exactQuotientBit)
        ⟨frame [(scale : ℤ)*quotient, scale, powers, bits, 0], μ⟩ (29*bits+4) (ExactQuotientInv μ scale powers bits quotient bits) := by
    refine Ends.whileConst (ExactQuotientInv μ scale powers bits quotient) bits exactQuotientBit.blockCost ?_ ?_ ?_ ?_
    · refine ⟨quotient,0,0,0,by simpa using hquot,by simp,?_⟩
      exact (frame_append_zeros [(scale : ℤ)*quotient,scale,powers,bits,0] 2).symm ▸ rfl
    · intro j σ hj hinv
      obtain ⟨rest,acc,oldBit,oldProduct,hrest,hacc,rfl⟩ := hinv
      let kbit := bits - (j+1)
      have hkbit : kbit < bits := by dsimp [kbit]; omega
      have hidx : bits-j = kbit+1 := by dsimp [kbit]; omega
      let bit : ℕ := 2^kbit
      have hr : rest < bit + bit := by
        rw [hidx, pow_succ] at hrest
        dsimp [bit]; omega
      have hpower : μ (powers + kbit) = (bit : ℤ) := by
        rw [hseg.get (by simpa using hkbit),getElem_powList]
      have hbitword : (scale : ℤ) * bit ≤ lim.word :=
        hrword bit (Nat.pow_le_pow_right (by decide) hkbit.le)
      have haddr : powers + kbit < lim.space := by omega
      have hcount : (↑(bits-j) : ℤ) = (kbit : ℤ)+1 := by exact_mod_cast hidx
      have hrestword : (scale : ℤ) * rest ≤ lim.word := hrword rest (by omega)
      refine ⟨by light_side, by light_side [hcount], ?_⟩
      unfold exactQuotientBit
      light_set (kbit : ℤ) using hcount
      light_set (bit : ℤ) using hpower
      have hbitNonneg : (0 : ℤ) ≤ (scale : ℤ)*bit := by positivity
      light_set ((scale : ℤ)*bit)
      have htest : ((scale : ℤ)*rest < (scale : ℤ)*bit) ↔ rest < bit := by
        rw [mul_lt_mul_iff_right₀ (by exact_mod_cast hscale), Nat.cast_lt]
      light_if hzero hone : rest < bit using htest
      · light_skip
        exact ⟨rest,acc,bit,(scale : ℤ)*bit,hzero,hacc,rfl⟩
      · have hle : bit ≤ rest := Nat.le_of_not_gt hone
        have hhalf : rest - bit < bit := by omega
        have hdif : (scale : ℤ)*rest - (scale : ℤ)*bit = (scale : ℤ)*((rest-bit : ℕ) : ℤ) := by
          rw [Nat.cast_sub hle, mul_sub]
        have hremword : (scale : ℤ) * ((rest-bit : ℕ) : ℤ) ≤ lim.word := hrword _ (by omega)
        have hnew : (acc : ℤ) + bit ≤ lim.word := by omega
        light_set ((scale : ℤ)*((rest-bit : ℕ) : ℤ)) using hdif
        light_set ((acc+bit : ℕ) : ℤ)
        exact ⟨rest-bit,acc+bit,bit,(scale : ℤ)*bit,by omega,by omega,rfl⟩
    · rintro σ ⟨rest,acc,oldBit,oldProduct,hrest,hacc,rfl⟩
      refine ⟨by light_side,by simp,?_⟩
      exact ⟨rest,acc,oldBit,oldProduct,hrest,hacc,rfl⟩
    · simp [Cond.cost, Expr.cost, exactQuotientBit]
      omega
  refine Ends.pieceThen hloop ?_ (by simp [exactQuotientTime])
  rintro σ ⟨rest,acc,bit,product,hrest,hacc,rfl⟩
  have hr0 : rest = 0 := by simpa using hrest
  have ha : acc = quotient := by omega
  light_set (quotient : ℤ) using ha, exactQuotientTime
  exact ⟨rfl,rfl⟩

/-- Normalize paired signed numerator arrays in block-major order. The table
is shared by every entry. The returned value is the output length. -/
def normalizePairedCountsBody (pQuot : ℕ) : Stmt :=
  .for 7 (v 3)
    (.call pQuot [M (v 1 +' v 7) +' M (v 2 +' v 7), v 4, v 5, v 6] 8 ;;
      .store (v 0 +' v 7) (v 8)) ;;
  .set 0 (v 3)

def normalizePairedCountsTime (len bits : ℕ) : ℕ :=
  len * (exactQuotientTime bits + 27) + 8

theorem normalizePairedCounts_meets
    {lim : Limits} {P : Program} {pEntry pQuot d dst lo hi len scale powers bits : ℕ}
    {μ : ℕ → ℤ} (count : ℕ → ℕ)
    (hentry : P[pEntry]? = some (normalizePairedCountsBody pQuot))
    (hquotEntry : P[pQuot]? = some exactQuotientBody)
    (hdepth : d < lim.depth) (hscale : 0 < scale)
    (hfit : ∀ i < len, count i < 2^bits)
    (hread : ∀ i < len, μ (lo+i) + μ (hi+i) = (scale : ℤ) * count i)
    (hpow : Seg μ powers (powList 2 bits))
    (hdst : dst+len ≤ lim.space) (hlo : lo+len ≤ lim.space) (hhi : hi+len ≤ lim.space)
    (hpows : powers+bits ≤ lim.space)
    (hsepL : Apart dst len lo len) (hsepR : Apart dst len hi len)
    (hsepP : Apart dst len powers bits)
    (hwords : (lim.space : ℤ) ≤ lim.word) (hmax : (scale : ℤ)*(2 : ℤ)^bits ≤ lim.word) :
    Meets lim P pEntry d [dst,lo,hi,len,scale,powers,bits] μ
      (normalizePairedCountsTime len bits)
      (fun ret μ' => ret = (len : ℤ) ∧
        Seg μ' dst ((List.range len).map fun i => (count i : ℤ)) ∧
        SameOutside μ μ' dst len) := by
  apply Meets.of_body hentry
  let f (i : ℕ) : ℤ := count i
  let args : List ℤ := [dst,lo,hi,len,scale,powers,bits]
  let Inv (j : ℕ) (σ : State) : Prop :=
    ∃ scratch, σ = ⟨frame (args ++ [(j : ℤ),scratch]), wrote μ dst f j⟩
  have hnWord : (len : ℤ) ≤ lim.word := by omega
  have hloop : Ends lim P d (.for 7 (v 3)
      (.call pQuot [M (v 1 +' v 7) +' M (v 2 +' v 7), v 4, v 5, v 6] 8 ;;
        .store (v 0 +' v 7) (v 8))) ⟨frame args,μ⟩
      (len * (exactQuotientTime bits + 27) + 6) (Inv len) := by
    refine Ends.for Inv len (exactQuotientTime bits + 19) ?_ ?_ ?_ ?_ hnWord ?_
    · refine ⟨0, ?_⟩
      simp [args,update_frame_setLocal,wrote_zero]
      exact (frame_append_zeros [dst,lo,hi,len,scale,powers,bits,0] 1).symm
    · rintro j σ hj _ ⟨scratch,rfl⟩
      have hreadL : (wrote μ dst f j) (lo+j) = μ (lo+j) := wrote_rest (by omega)
      have hreadR : (wrote μ dst f j) (hi+j) = μ (hi+j) := wrote_rest (by omega)
      have hpow' : Seg (wrote μ dst f j) powers (powList 2 bits) := by
        apply hpow.congr
        intro k hk
        rw [length_powList] at hk
        exact wrote_rest (by omega)
      have hsum : μ (lo+j) + μ (hi+j) = (scale : ℤ)*count j := hread j hj
      have hsumWord : (scale : ℤ) * count j ≤ lim.word :=
        (mul_le_mul_of_nonneg_left (by exact_mod_cast (hfit j hj).le) (by positivity)).trans hmax
      have hsumNonneg : (0 : ℤ) ≤ (scale : ℤ) * count j := by positivity
      have he := exactQuotient_meets (d := d+1) (quotient := count j)
        hquotEntry hscale (hfit j hj) hpow' hpows hwords hmax
      light_call he using args, hreadL, hreadR, hsum with ret μ₁ hp
      obtain ⟨hret,hmem⟩ := hp
      subst ret μ₁
      light_store (dst+j) (count j : ℤ) using args
      have hstep : Function.update (wrote μ dst f j) (dst+j) (count j : ℤ) =
          wrote μ dst f (j+1) := wrote_succ
      simp only [hstep]
      refine ⟨by simp [args], (count j : ℤ), ?_⟩
      simp [args,update_frame_setLocal,Nat.cast_add]
    · intro σ _ h
      exact h
    · rintro j σ _ _ ⟨scratch,rfl⟩
      simp [args]
    · simp only [Expr.cost]
      ring_nf
      exact le_rfl
  unfold normalizePairedCountsBody
  refine Ends.pieceThen hloop ?_ (by unfold normalizePairedCountsTime; omega)
  rintro σ ⟨scratch,rfl⟩
  light_set (len : ℤ) using args, normalizePairedCountsTime
  refine ⟨by simp [args], ?_, ?_⟩
  · change Seg (wrote μ dst f len) dst ((List.range len).map fun i => (count i : ℤ))
    apply seg_wrote (by simp)
    intro i h
    simp [f]
  · intro cell hcell
    change wrote μ dst f len cell = μ cell
    exact wrote_rest hcell


open Light.Filter2

/-- Finish the period-one full-fold scratch evaluator from the paired
numerators at its actual block-major requests. Source arrays and the shared
power table remain available outside the output segment. -/
theorem normalizeFullFoldBlockMajorScaled_meets
    {lim : Limits} {P : Program} {pEntry pQuot d fr lo hi powers scale : ℕ}
    {x : OracleInst} {μ₀ μ : ℕ → ℤ}
    (hentry : P[pEntry]? = some (normalizePairedCountsBody pQuot))
    (hquotEntry : P[pQuot]? = some exactQuotientBody)
    (hdepth : d < lim.depth)
    (hs : 0 < scale)
    (hscaled : ∀ i < x.len, μ (lo+i) + μ (hi+i) =
      (scale : ℤ) * (blockMajorModularCount x.n x.s x.p x.AB x.BC x.AC i : ℤ))
    (hpow : Seg μ powers (powList 2 (Nat.size x.s)))
    (hdst : fr+x.len ≤ lim.space)
    (hlo : lo+x.len ≤ lim.space) (hhi : hi+x.len ≤ lim.space)
    (hpows : powers+Nat.size x.s ≤ lim.space)
    (hsepL : Apart fr x.len lo x.len) (hsepR : Apart fr x.len hi x.len)
    (hsepP : Apart fr x.len powers (Nat.size x.s))
    (hwords : (lim.space : ℤ) ≤ lim.word)
    (hmax : (scale : ℤ)*(2 : ℤ)^Nat.size x.s ≤ lim.word)
    (hkept : Kept μ₀ μ fr) :
    Meets lim P pEntry d [fr,lo,hi,x.len,(scale : ℤ),powers,Nat.size x.s] μ
      (normalizePairedCountsTime x.len (Nat.size x.s))
      (foldedScratchOracleTask.Post x μ₀ fr) := by
  let count := blockMajorModularCount x.n x.s x.p x.AB x.BC x.AC
  have hfit : ∀ i < x.len, count i < 2^Nat.size x.s := by
    intro i _
    exact (blockMajorModularCount_bounds _ _ _ _ _ _ i).2.trans_lt (Nat.lt_size_self x.s)
  have he := normalizePairedCounts_meets count hentry hquotEntry hdepth hs hfit
    hscaled hpow
    hdst hlo hhi hpows hsepL hsepR hsepP hwords
    hmax
  refine he.mono le_rfl ?_
  rintro ret μ' ⟨hret,hseg,hout⟩
  refine ⟨hret, ?_, ?_⟩
  · simpa only [count, blockMajorModularCount_eq_cntOf, cntList, OracleInst.len] using hseg
  · intro i hi
    exact (hout i (Or.inl hi)).trans (hkept i hi)

theorem normalizeFullFoldBlockMajor_meets
    {lim : Limits} {P : Program} {pEntry pQuot d fr lo hi powers depth : ℕ}
    {x : OracleInst} {μ₀ μ : ℕ → ℤ}
    (hentry : P[pEntry]? = some (normalizePairedCountsBody pQuot))
    (hquotEntry : P[pQuot]? = some exactQuotientBody)
    (hdepth : d < lim.depth)
    (hscaled : ∀ i < x.len, μ (lo+i) + μ (hi+i) =
      (4 : ℤ)^depth * (blockMajorModularCount x.n x.s x.p x.AB x.BC x.AC i : ℤ))
    (hpow : Seg μ powers (powList 2 (Nat.size x.s)))
    (hdst : fr+x.len ≤ lim.space)
    (hlo : lo+x.len ≤ lim.space) (hhi : hi+x.len ≤ lim.space)
    (hpows : powers+Nat.size x.s ≤ lim.space)
    (hsepL : Apart fr x.len lo x.len) (hsepR : Apart fr x.len hi x.len)
    (hsepP : Apart fr x.len powers (Nat.size x.s))
    (hwords : (lim.space : ℤ) ≤ lim.word)
    (hmax : (4 : ℤ)^depth*(2 : ℤ)^Nat.size x.s ≤ lim.word)
    (hkept : Kept μ₀ μ fr) :
    Meets lim P pEntry d [fr,lo,hi,x.len,(4 : ℤ)^depth,powers,Nat.size x.s] μ
      (normalizePairedCountsTime x.len (Nat.size x.s))
      (foldedScratchOracleTask.Post x μ₀ fr) := by
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    (normalizeFullFoldBlockMajorScaled_meets (scale := 4^depth) hentry hquotEntry hdepth
      (by positivity) (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hscaled)
      hpow hdst hlo hhi hpows hsepL hsepR hsepP hwords
      (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hmax) hkept)

end APSPResearch

end

/-! ### merged from `UpstreamFoldedPrepare` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
Prepare the normalization table from the runtime block size. The wrapper calls
the upstream table kernel and finishes the full-fold scratch-oracle payload.
-/

namespace APSPResearch

open Light Light.Filter2

/-- Increment the bit count and double the first power that might exceed the
block size. -/
def blockBitsStep : Stmt :=
  .set 1 (v 1 +' k 1) ;;
  .set 2 (v 2 *' k 2)

/-- Return the number of bits in a natural machine word. -/
def blockBitsBody : Stmt :=
  .set 1 (k 0) ;;
  .set 2 (k 1) ;;
  .while (v 2 ≤' v 0) blockBitsStep ;;
  .set 0 (v 1)

def blockBitsTime (s : ℕ) : ℕ := 20 * Nat.size s + 14

private def BlockBitsInv (μ : ℕ → ℤ) (s j : ℕ) (σ : State) : Prop :=
  σ = ⟨frame [(s : ℤ), j, (2 : ℤ)^j], μ⟩

theorem blockBits_meets
    {lim : Limits} {P : Program} {p d s : ℕ} {μ : ℕ → ℤ}
    (hentry : P[p]? = some blockBitsBody)
    (hmax : (2 : ℤ)^Nat.size s ≤ lim.word)
    (hbits : (Nat.size s : ℤ) ≤ lim.word) :
    Meets lim P p d [s] μ (blockBitsTime s)
      (fun ret μ' => ret = (Nat.size s : ℤ) ∧ μ' = μ) := by
  apply Meets.of_body hentry
  have hpword (j : ℕ) (hj : j ≤ Nat.size s) : (2 : ℤ)^j ≤ lim.word :=
    (pow_le_pow_right₀ (by decide) hj).trans hmax
  have hslt : (s : ℤ) < (2 : ℤ)^Nat.size s := by exact_mod_cast Nat.lt_size_self s
  have hsstep : (s : ℤ) + 1 ≤ lim.word := by omega
  have hsword : (s : ℤ) ≤ lim.word := (by exact_mod_cast (Nat.lt_size_self s).le :
    (s : ℤ) ≤ (2 : ℤ)^Nat.size s).trans hmax
  have h1 := hpword 0 (Nat.zero_le _)
  have h2 : (2 : ℤ) ≤ lim.word ∨ Nat.size s = 0 := by
    by_cases hz : Nat.size s = 0
    · exact Or.inr hz
    · exact Or.inl (by simpa using hpword 1 (by omega))
  unfold blockBitsBody
  light_set 0 using blockBitsTime
  light_set 1 using blockBitsTime
  have hloop : Ends lim P d (.while (v 2 ≤' v 0) blockBitsStep)
      ⟨frame [(s : ℤ), 0, 1], μ⟩ (20 * Nat.size s + 6) (BlockBitsInv μ s (Nat.size s)) := by
    refine Ends.whileConst (BlockBitsInv μ s) (Nat.size s) blockBitsStep.blockCost ?_ ?_ ?_ ?_
    · simp [BlockBitsInv]
    · intro j σ hj hins
      change σ = _ at hins
      subst σ
      have hjword : (j : ℤ) + 1 ≤ lim.word := by omega
      have hp := hpword j hj.le
      have hpn := hpword (j+1) hj
      have hp0 : (0 : ℤ) ≤ (2 : ℤ)^j := by positivity
      have hpn0 : (0 : ℤ) ≤ (2 : ℤ)^(j+1) := by positivity
      have h2word : (2 : ℤ) ≤ lim.word := h2.resolve_right (by omega)
      have hcond : (2 : ℤ)^j ≤ s := by exact_mod_cast (Nat.le_of_not_gt (fun h => (Nat.not_le_of_gt hj) (Nat.size_le.mpr h)))
      refine ⟨by light_side [pow_succ], by light_side [hcond], ?_⟩
      unfold blockBitsStep
      light_set ((j+1 : ℕ) : ℤ)
      light_set ((2 : ℤ)^(j+1)) using pow_succ
      rfl
    · intro σ hins
      change σ = _ at hins
      subst σ
      have hp0 : (0 : ℤ) ≤ (2 : ℤ)^Nat.size s := by positivity
      have hcond : (s : ℤ) < (2 : ℤ)^Nat.size s := by exact_mod_cast Nat.lt_size_self s
      refine ⟨by light_side, by light_side [not_le.mpr hcond], rfl⟩
    · simp [blockBitsStep, Cond.cost, Expr.cost]
      omega
  refine Ends.pieceThen hloop ?_ (by unfold blockBitsTime; simp [Expr.cost])
  intro σ hins
  change σ = _ at hins
  subst σ
  light_set (Nat.size s : ℤ) using blockBitsTime
  exact ⟨rfl,rfl⟩


/-- Arguments are the output and numerator addresses, payload length,
normalization factor, table address, and runtime block size. -/
def prepareFoldedNormalizeBody (pBits pPow pNorm : ℕ) : Stmt :=
  .call pBits [v 6] 7 ;;
  .call pPow [v 5, v 7, k 2] 8 ;;
  .call pNorm [v 0, v 1, v 2, v 3, v 4, v 5, v 7] 9 ;;
  .set 0 (v 9)

def prepareFoldedNormalizeTime (len s : ℕ) : ℕ :=
  blockBitsTime s + powTableTime (Nat.size s) + normalizePairedCountsTime len (Nat.size s) + 19

theorem prepareFoldedNormalizeScaled_meets
    {lim : Limits} {P : Program} {pEntry pBits pPow pNorm pQuot d fr lo hi powers scale : ℕ}
    {x : OracleInst} {μ₀ μ : ℕ → ℤ}
    (hentry : P[pEntry]? = some (prepareFoldedNormalizeBody pBits pPow pNorm))
    (hbitsEntry : P[pBits]? = some blockBitsBody)
    (hpowEntry : P[pPow]? = some powTableBody)
    (hnormEntry : P[pNorm]? = some (normalizePairedCountsBody pQuot))
    (hquotEntry : P[pQuot]? = some exactQuotientBody)
    (hdepth : d+1 < lim.depth)
    (hscale : 0 < scale)
    (hscaled : ∀ i < x.len, μ (lo+i) + μ (hi+i) =
      (scale : ℤ) * (blockMajorModularCount x.n x.s x.p x.AB x.BC x.AC i : ℤ))
    (hdst : fr+x.len ≤ lim.space)
    (hlo : lo+x.len ≤ lim.space) (hhi : hi+x.len ≤ lim.space)
    (hpows : powers+Nat.size x.s ≤ lim.space)
    (hsepL : Apart fr x.len lo x.len) (hsepR : Apart fr x.len hi x.len)
    (hsepP : Apart fr x.len powers (Nat.size x.s))
    (hpLo : Apart powers (Nat.size x.s) lo x.len)
    (hpHi : Apart powers (Nat.size x.s) hi x.len)
    (hpFr : fr ≤ powers)
    (hwords : (lim.space : ℤ) ≤ lim.word) (hblock : 0 < x.s)
    (hmax : (scale : ℤ)*(2 : ℤ)^Nat.size x.s ≤ lim.word)
    (hkept : Kept μ₀ μ fr) :
    Meets lim P pEntry d [fr,lo,hi,x.len,(scale : ℤ),powers,x.s] μ
      (prepareFoldedNormalizeTime x.len x.s)
      (foldedScratchOracleTask.Post x μ₀ fr) := by
  apply Meets.of_body hentry
  have hs : (1 : ℤ) ≤ scale := by exact_mod_cast hscale
  have hp : (1 : ℤ) ≤ 2^Nat.size x.s := one_le_pow₀ (by decide)
  have hpowword : (2 : ℤ)^Nat.size x.s ≤ lim.word := by
    exact (le_mul_of_one_le_left (by positivity) hs).trans hmax
  have hscaleword : (scale : ℤ) ≤ lim.word := by
    exact (le_mul_of_one_le_right (by positivity) hp).trans hmax
  have hscalepos : (0 : ℤ) ≤ scale := by exact_mod_cast hscale.le
  have hblockword : (x.s : ℤ) ≤ lim.word :=
    (by exact_mod_cast (Nat.lt_size_self x.s).le : (x.s : ℤ) ≤ (2 : ℤ)^Nat.size x.s).trans hpowword
  have hbitsword : (Nat.size x.s : ℤ) ≤ lim.word := by omega
  have hbasetwo : (2 : ℤ) ≤ lim.word := by
    by_cases h : 2 ≤ lim.word
    · exact h
    · have zero : Nat.size x.s = 0 := by
        by_contra nh
        have hp' : (2 : ℤ)^1 ≤ (2 : ℤ)^Nat.size x.s := pow_le_pow_right₀ (by decide) (by omega)
        have : (2 : ℤ) ≤ (2 : ℤ)^Nat.size x.s := by simpa using hp'
        omega
      have : x.s = 0 := by simpa [zero] using Nat.lt_size_self x.s
      omega
  unfold prepareFoldedNormalizeBody
  have hb := blockBits_meets (d := d+1) hbitsEntry hpowword hbitsword (μ := μ)
  light_call hb using prepareFoldedNormalizeTime with ret μ₁ hbit
  obtain ⟨hbret,hbmem⟩ := hbit
  subst ret μ₁
  have hpowBound (j : ℕ) (hj : j ≤ Nat.size x.s) : ((2^j : ℕ) : ℤ) ≤ lim.word :=
    (by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hj :
      ((2^j : ℕ) : ℤ) ≤ (2 : ℤ)^Nat.size x.s).trans hpowword
  have ht := powTable_meets (d := d+1) hpowEntry hwords hpows hpowBound (μ := μ)
  light_call ht using prepareFoldedNormalizeTime with out μ₂ htable
  obtain ⟨hseg,hframe⟩ := htable
  have hscaled' (i : ℕ) (hi' : i < x.len) : μ₂ (lo+i) + μ₂ (hi+i) =
      (scale : ℤ) * (blockMajorModularCount x.n x.s x.p x.AB x.BC x.AC i : ℤ) := by
    rw [hframe _ (by omega), hframe _ (by omega), hscaled i hi']
  have hkept' : Kept μ₀ μ₂ fr := fun i hi => (hframe _ (Or.inl (hi.trans_le hpFr))).trans (hkept i hi)
  have hn := normalizeFullFoldBlockMajorScaled_meets hnormEntry hquotEntry hdepth hscale hscaled' hseg
    hdst hlo hhi hpows hsepL hsepR hsepP hwords hmax hkept'
  light_call hn using prepareFoldedNormalizeTime with result μ₃ hresult
  have hret : result = (x.len : ℤ) := hresult.1
  have hlenword : (x.len : ℤ) ≤ lim.word := by omega
  light_set (x.len : ℤ) using hret, prepareFoldedNormalizeTime
  simpa [hret, frame, setLocal] using hresult

theorem prepareFoldedNormalize_meets
    {lim : Limits} {P : Program} {pEntry pBits pPow pNorm pQuot d fr lo hi powers depth : ℕ}
    {x : OracleInst} {μ₀ μ : ℕ → ℤ}
    (hentry : P[pEntry]? = some (prepareFoldedNormalizeBody pBits pPow pNorm))
    (hbitsEntry : P[pBits]? = some blockBitsBody)
    (hpowEntry : P[pPow]? = some powTableBody)
    (hnormEntry : P[pNorm]? = some (normalizePairedCountsBody pQuot))
    (hquotEntry : P[pQuot]? = some exactQuotientBody)
    (hdepth : d+1 < lim.depth)
    (hscaled : ∀ i < x.len, μ (lo+i) + μ (hi+i) =
      (4 : ℤ)^depth * (blockMajorModularCount x.n x.s x.p x.AB x.BC x.AC i : ℤ))
    (hdst : fr+x.len ≤ lim.space)
    (hlo : lo+x.len ≤ lim.space) (hhi : hi+x.len ≤ lim.space)
    (hpows : powers+Nat.size x.s ≤ lim.space)
    (hsepL : Apart fr x.len lo x.len) (hsepR : Apart fr x.len hi x.len)
    (hsepP : Apart fr x.len powers (Nat.size x.s))
    (hpLo : Apart powers (Nat.size x.s) lo x.len)
    (hpHi : Apart powers (Nat.size x.s) hi x.len)
    (hpFr : fr ≤ powers)
    (hwords : (lim.space : ℤ) ≤ lim.word) (hblock : 0 < x.s)
    (hmax : (4 : ℤ)^depth*(2 : ℤ)^Nat.size x.s ≤ lim.word)
    (hkept : Kept μ₀ μ fr) :
    Meets lim P pEntry d [fr,lo,hi,x.len,(4 : ℤ)^depth,powers,x.s] μ
      (prepareFoldedNormalizeTime x.len x.s)
      (foldedScratchOracleTask.Post x μ₀ fr) := by
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    (prepareFoldedNormalizeScaled_meets (scale := 4^depth) hentry hbitsEntry hpowEntry hnormEntry
      hquotEntry hdepth (by positivity) (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hscaled)
      hdst hlo hhi hpows hsepL hsepR hsepP hpLo hpHi hpFr hwords hblock
      (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hmax) hkept)

end APSPResearch

end

/-! ### merged from `SelectorMachineRates` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
Operation and word bounds for the actual fixed-code selector generator and
interpreter. These bounds charge traversal and emitted instructions, in
addition to algebraic scalar operations.
-/

namespace APSPResearch

namespace SelectorGeneratorConfig

theorem recordCount_le (a b r n : ℕ) (ha : a ≤ r) (hb : b ≤ r) :
    recordCount a b n ≤ ((1+2*b)*n+1)*r^n := by
  induction n with
  | zero => simp [recordCount]
  | succ n ih =>
    rw [recordCount]
    calc
      _ ≤ b*(((1+2*b)*n+1)*r^n)+(1+2*b)*a^(n+1) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ ih) le_rfl
      _ ≤ r*(((1+2*b)*n+1)*r^n)+(1+2*b)*r^(n+1) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ hb)
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha _))
      _ = ((1+2*b)*(n+1)+1)*r^(n+1) := by rw [pow_succ]; ring

/-- Per-rank coefficient for generating the record stream and running the
interpreter for one transform. -/
def machineCoefficient (b n : ℕ) : ℕ :=
  (29*b+77)*(5*(n+1)) + 26*((1+2*b)*n+1) + 8

theorem evaluatorFuel_le {w a b : ℕ} (c : SelectorGeneratorConfig w a b)
    (weight : Fin a → Fin b → ℤ) (base inputBase inputStride r : ℕ)
    (hr : 0 < r) (ha : a ≤ r) (hb : b ≤ r) :
    c.generatorFuel weight base inputBase inputStride + 26*recordCount a b c.depth+5 ≤
      machineCoefficient b c.depth * r^c.depth := by
  have hv := SelectorBuildTask.visitFuel_le a b r c.depth hr ha hb
  have hg := (c.generatorFuel_le weight base inputBase inputStride).trans <|
    Nat.add_le_add_right (Nat.mul_le_mul_left (29*b+77) hv) 3
  have hc := Nat.mul_le_mul_left 26 (recordCount_le a b r c.depth ha hb)
  have h8 : 8 ≤ 8*r^c.depth := by
    simpa using Nat.mul_le_mul_left 8 (Nat.succ_le_of_lt (pow_pos hr c.depth))
  unfold machineCoefficient
  rw [Nat.add_mul,Nat.add_mul]
  calc
    _ ≤ ((29*b+77)*(5*(c.depth+1)*r^c.depth)+3) +
        26*(((1+2*b)*c.depth+1)*r^c.depth)+5 := Nat.add_le_add_right (Nat.add_le_add hg hc) 5
    _ = (29*b+77)*(5*(c.depth+1))*r^c.depth +
        (26*((1+2*b)*c.depth+1))*r^c.depth+8 := by ring
    _ ≤ _ := Nat.add_le_add_left h8 _

end SelectorGeneratorConfig

/-- All exact transform outputs fit a signed machine word once the width
covers the fixed per-level growth and the input magnitude. -/
theorem selectorTransform_wordExact {w a b n : ℕ}
    (weight : Fin a → Fin b → ℤ) (input : (Fin n → Fin b) → ℤ) (W U : ℕ)
    (hweight : ∀ i j, (weight i j).natAbs ≤ W)
    (hinput : ∀ u, (input u).natAbs ≤ U) (hw : 0 < w)
    (hwidth : (Nat.log 2 (b*W)).succ*n+(Nat.log 2 U).succ ≤ w-1) (out : Fin n → Fin a) :
    (BitVec.ofInt w (alignedTensorLinearPower weight n input out)).toInt =
      alignedTensorLinearPower weight n input out := by
  have toAbs {x : ℤ} {v : ℕ} (h : x.natAbs ≤ v) : |x| ≤ (v : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast h
  have h := alignedTensorLinearPower_abs_le weight W U (by positivity)
    (fun i j => toAbs (hweight i j)) n input (fun u => toAbs (hinput u)) out
  simp only [Fintype.card_fin] at h
  rw [← Int.natCast_natAbs] at h
  have hmag : (alignedTensorLinearPower weight n input out).natAbs ≤ (b*W)^n*U := by
    exact_mod_cast h
  have hs := (alignedTensorGrowth_lt_word (b*W) n U _ hmag).trans_le
    (Nat.pow_le_pow_right (by decide) hwidth)
  have ht : |alignedTensorLinearPower weight n input out| < (2 : ℤ)^(w-1) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hs
  exact BitVec.toInt_ofInt_eq_self hw (abs_lt.mp ht).1.le (abs_lt.mp ht).2

/-- Choose depth from the original inner dimension. This converts the cost
of actual generator and interpreter execution to the rank-rate ledger. -/
theorem selectorEvaluatorFuel_logRate {w a b k r inner : ℕ}
    (c : SelectorGeneratorConfig w a b) (weight : Fin a → Fin b → ℤ)
    (base inputBase inputStride : ℕ) (W : ℝ)
    (hdepth : c.depth = (Nat.log k inner).succ)
    (hi : 0 < inner) (hr : 0 < r) (ha : a ≤ r) (hb : b ≤ r)
    (hW : 0 ≤ W) (hrank : (r : ℝ) ≤ (k : ℝ)^W) :
    ((c.generatorFuel weight base inputBase inputStride +
      26*SelectorGeneratorConfig.recordCount a b c.depth+5 : ℕ) : ℝ) ≤
      SelectorGeneratorConfig.machineCoefficient b c.depth * (k : ℝ)^W * (inner : ℝ)^W := by
  have hpad : k^c.depth ≤ k*inner := by
    rw [hdepth, pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hi.ne')
  calc
    _ ≤ ((SelectorGeneratorConfig.machineCoefficient b c.depth * r^c.depth : ℕ) : ℝ) := by
      exact_mod_cast c.evaluatorFuel_le weight base inputBase inputStride r hr ha hb
    _ ≤ _ := by
      push_cast
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (alignedRankPower_le_rate k r c.depth inner W hW (by positivity) hrank (by exact_mod_cast hpad))
        (by positivity)


/-- The same generated program yields the exact signed transform outputs.
All layout assumptions are inherited from its prepared execution interface. -/
theorem selectorPreparedEvaluator_continue_signed {w a b : ℕ}
    (c : SelectorGeneratorConfig w a b) (weight : Fin a → Fin b → ℤ)
    (before after : List EndStatement.Instr) (m : ℤ → BitVec w)
    (base inputBase inputStride t : ℕ) (input : ℕ → ℤ)
    (readable : ℕ → Prop) (scratch : ℤ → Prop)
    (hArena : c.RecordArena readable scratch)
    (hSafe : c.SafeFor weight readable scratch (SelectorBuildTask.visitFuel a b c.depth)
      (c.initialTasks base inputBase inputStride))
    (hstack : SelectorStackLoaded m c.stack (c.initialTasks base inputBase inputStride))
    (hregs : c.Registers m) (htab : c.Tables m) (hInput : c.RecordInputs readable input weight m)
    (hcursor : m 0 = BitVec.ofInt w c.records)
    (hreserve : c.records+6*(1+2*(b:ℤ))*(SelectorBuildTask.visitFuel a b c.depth) < (2:ℤ)^(w-1))
    (hxtra : 45 < c.stack) (hrstart : m 44 = BitVec.ofInt w c.records)
    (hrcount : m 45 = BitVec.ofInt w (-(SelectorGeneratorConfig.recordCount a b c.depth:ℤ)))
    (hzd : 44 ≤ c.zero ∧ c.zero < c.stack)
    (hid : ∀ i, readable i → 44 ≤ (i:ℤ) ∧ (i:ℤ) < c.stack)
    (hcd : ∀ i : Fin a, ∀ j : Fin b,
      44 ≤ c.coefficient+i.val*b+j.val ∧ c.coefficient+i.val*b+j.val < c.stack)
    (hfit : ∀ r ∈ c.generatedRecords weight base inputBase inputStride, r.Fits w)
    (hdisjoint : ∀ r ∈ c.generatedRecords weight base inputBase inputStride,
      ¬(c.records ≤ r.dst ∧ r.dst < c.records+6*((c.generatedRecords weight base inputBase inputStride).length:ℤ)))
    (hout : ∀ out : Fin c.depth → Fin a,
      let dst := selectorTraceAddress a b c.depth base (finFunctionFinEquiv out)
      12 ≤ dst ∧ (dst:ℤ) ≠ c.temp)
    (W U : ℕ) (hweight : ∀ i j, (weight i j).natAbs ≤ W)
    (hinput : ∀ v : Fin c.depth → Fin b,
      (input (inputBase+inputStride*(finFunctionFinEquiv v).val)).natAbs ≤ U)
    (hwidth : (Nat.log 2 (b*W)).succ*c.depth+(Nat.log 2 U).succ ≤ w-1) :
    let P := before ++ selectorPreparedEvaluator before.length ++ after
    let count := SelectorGeneratorConfig.recordCount a b c.depth
    let fuel := c.generatorFuel weight base inputBase inputStride+26*count+5
    ∃ next, EndStatement.exec P (t+fuel) before.length m =
        EndStatement.exec P t (before.length+219) next ∧
      ∀ out : Fin c.depth → Fin a,
        (next (selectorTraceAddress a b c.depth base (finFunctionFinEquiv out))).toInt =
          alignedTensorLinearPower weight c.depth
            (fun word => input (inputBase+inputStride*(finFunctionFinEquiv word).val)) out := by
  obtain ⟨next,he,hv⟩ := selectorPreparedEvaluator_continue c weight before after m
    base inputBase inputStride t input readable scratch hArena hSafe hstack hregs htab hInput
    hcursor hreserve hxtra hrstart hrcount hzd hid hcd hfit hdisjoint hout
  refine ⟨next,he,?_⟩
  intro out
  rw [hv]
  exact selectorTransform_wordExact weight _ W U hweight hinput (by have := c.wordWidth; omega)
    hwidth out

/-- Three explicit transform charges and one scalar-multiplication pass.
The coefficient uses the three input radices of the transforms. -/
def selectorBilinearMachineCoefficient (i k j r n : ℕ) : ℕ :=
  SelectorGeneratorConfig.machineCoefficient (i*k) n +
    SelectorGeneratorConfig.machineCoefficient (k*j) n +
    SelectorGeneratorConfig.machineCoefficient r n

/-- A rectangular multiplication can charge all the verified generator/
interpreter executions at the same rank-powered rate. The supplied pointwise
pass and decoder cost can be bounded by a further linear rank term. -/
theorem selectorBilinearMachineFuel_logRate {w i k j r inner : ℕ}
    (cL : SelectorGeneratorConfig w r (i*k)) (cR : SelectorGeneratorConfig w r (k*j))
    (cO : SelectorGeneratorConfig w (i*j) r)
    (left : Fin r → Fin (i*k) → ℤ) (right : Fin r → Fin (k*j) → ℤ)
    (output : Fin (i*j) → Fin r → ℤ)
    (lBase lInput lStride rBase rInput rStride oBase oInput oStride extra extraRate : ℕ)
    (W : ℝ)
    (hL : cL.depth = (Nat.log k inner).succ) (hR : cR.depth = cL.depth) (hO : cO.depth = cL.depth)
    (hinner : 0 < inner) (hik : i*k ≤ r) (hkj : k*j ≤ r) (hij : i*j ≤ r)
    (hr : 0 < r) (hw : 0 ≤ W) (hrank : (r : ℝ) ≤ (k : ℝ)^W)
    (hextra : extra ≤ extraRate * r^cL.depth) :
    let n := cL.depth
    let lCost := cL.generatorFuel left lBase lInput lStride +
      26*SelectorGeneratorConfig.recordCount r (i*k) n+5
    let rCost := cR.generatorFuel right rBase rInput rStride +
      26*SelectorGeneratorConfig.recordCount r (k*j) n+5
    let oCost := cO.generatorFuel output oBase oInput oStride +
      26*SelectorGeneratorConfig.recordCount (i*j) r n+5
    ((lCost+rCost+oCost+extra : ℕ) : ℝ) ≤
      (selectorBilinearMachineCoefficient i k j r n+extraRate : ℕ) * (k : ℝ)^W * (inner : ℝ)^W := by
  dsimp only
  have hleft := cL.evaluatorFuel_le left lBase lInput lStride r hr le_rfl hik
  have hright := cR.evaluatorFuel_le right rBase rInput rStride r hr le_rfl hkj
  have hout := cO.evaluatorFuel_le output oBase oInput oStride r hr hij le_rfl
  rw [hR] at hright
  rw [hO] at hout
  have hsum := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hleft hright) hout) hextra
  have hp : k^cL.depth ≤ k*inner := by
    rw [hL,pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hinner.ne')
  calc
    _ ≤ (((selectorBilinearMachineCoefficient i k j r cL.depth+extraRate) * r^cL.depth : ℕ) : ℝ) := by
      exact_mod_cast (by simpa only [selectorBilinearMachineCoefficient, Nat.add_mul] using hsum)
    _ ≤ _ := by
      push_cast
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (alignedRankPower_le_rate k r cL.depth inner W hw (by positivity) hrank (by exact_mod_cast hp))
        (by positivity)


/-- A prepared serialized rectangular program runs on the fixed interpreter
and produces all scaled matrix entries as exactly decoded signed words. -/
theorem ScaledIntegerSelectorFormula.interpreter_continue_signed {i k j r n w : ℕ}
    (F : ScaledIntegerSelectorFormula i k j r) (base : ℕ)
    (A : Matrix (Fin n → Fin i) (Fin n → Fin k) ℤ)
    (B : Matrix (Fin n → Fin k) (Fin n → Fin j) ℤ)
    (layout : SelectorTraceRAMLayout ((Fin n → Fin (i*k)) ⊕ (Fin n → Fin (k*j))))
    (before after : List EndStatement.Instr) (t : ℕ)
    (m : ℤ → BitVec w) (mem : ℕ → ℤ) (p : ℤ) (hw : 0 < w) (hp : 12 ≤ p)
    (hend : p+6*((selectorProgramRecords layout (F.formula.selectorTrace n base)).length : ℤ) < (2 : ℤ)^(w-1))
    (hptr : m 0 = BitVec.ofInt w p) (hone : m 1 = 1)
    (hcount : m 2 = BitVec.ofInt w (-((selectorProgramRecords layout (F.formula.selectorTrace n base)).length : ℤ)))
    (hjump : (m 3).toInt < 0)
    (hfit : ∀ record ∈ selectorProgramRecords layout (F.formula.selectorTrace n base), record.Fits w)
    (hloaded : selectorRecordsLoaded m p (selectorProgramRecords layout (F.formula.selectorTrace n base)))
    (hdisjoint : ∀ record ∈ selectorProgramRecords layout (F.formula.selectorTrace n base),
      ¬(p ≤ record.dst ∧ record.dst < p+6*((selectorProgramRecords layout (F.formula.selectorTrace n base)).length : ℤ)))
    (safe : layout.Safe (F.formula.selectorTrace n base))
    (supplied : layout.Supplied (F.formula.selectorTrace n base) (selectorTraceReadMatrices A B) m)
    (hmem : ∀ a, a ≠ layout.scratch → m a = BitVec.ofInt w (mem a))
    (hout : ∀ (u : Fin n → Fin i) (v : Fin n → Fin j),
      let dst := selectorTraceMatrixOutput (k := k) (r := r) n base u v
      12 ≤ dst ∧ dst ≠ layout.scratch)
    (W U V : ℕ)
    (hL : ∀ t p, (F.formula.leftWeight t p).natAbs ≤ W)
    (hR : ∀ t q, (F.formula.rightWeight t q).natAbs ≤ W)
    (hO : ∀ p t, (F.formula.outputWeight p t).natAbs ≤ W)
    (hA : ∀ u v, (A u v).natAbs ≤ U) (hB : ∀ u v, (B u v).natAbs ≤ V)
    (hbits : (Nat.log 2 ((i*k*W)*(k*j*W)*(r*W))).succ*n+(Nat.log 2 (U*V)).succ ≤ w-1) :
    let P := before ++ selectorInterpreter before.length ++ after
    let fuel := 26*(selectorProgramRecords layout (F.formula.selectorTrace n base)).length+2
    ∃ result, EndStatement.exec P (t+fuel) before.length m =
      EndStatement.exec P t (before.length+27) result ∧
      ∀ (u : Fin n → Fin i) (v : Fin n → Fin j),
        let dst := selectorTraceMatrixOutput (k := k) (r := r) n base u v
        (result dst).toInt = F.formula.evalPowerArray n A B u v ∧
        (result dst).toInt / F.scale^n = (A*B) u v := by
  obtain ⟨result,he,hresult⟩ := selectorInterpreter_compiled_continue layout
    (F.formula.selectorTrace n base) (selectorTraceReadMatrices A B)
    before after t m mem p hw hp hend hptr hone hcount hjump hfit hloaded hdisjoint safe supplied hmem
  refine ⟨result,he,?_⟩
  intro u v
  dsimp only
  rw [hresult _ (hout u v).1 (hout u v).2, F.formula.selectorTrace_run]
  have hmag := F.formula.selectorTrace_value_nabs_le n A B W U V hL hR hO hA hB u v
  have hword := (alignedTensorGrowth_lt_word _ n (U*V) _ hmag).trans_le
    (Nat.pow_le_pow_right (by decide) hbits)
  have hs : |F.formula.evalPowerArray n A B u v| < (2 : ℤ)^(w-1) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hword
  rw [BitVec.toInt_ofInt_eq_self hw (abs_lt.mp hs).1.le (abs_lt.mp hs).2]
  exact ⟨rfl,F.eval_exact n A B u v⟩

/-- Charge the actual fixed interpreter's fuel at the exponent certified by
the rank witness. Input record generation is charged separately. -/
theorem ScaledIntegerSelectorFormula.interpreter_logRate {i k j r inner : ℕ}
    (F : ScaledIntegerSelectorFormula i k j r) (base : ℕ) (W : ℝ)
    (layout : SelectorTraceRAMLayout (((Fin (Nat.log k inner).succ → Fin (i*k))) ⊕
      (Fin (Nat.log k inner).succ → Fin (k*j))))
    (hi : 0 < inner) (hl : 0 < i*k) (hj : 0 < k*j) (hr : 0 < r)
    (hik : i*k ≤ r) (hkj : k*j ≤ r) (hij : i*j ≤ r)
    (hW : 0 ≤ W) (hrank : (r : ℝ) ≤ (k : ℝ)^W) :
    let n := (Nat.log k inner).succ
    ((26*(selectorProgramRecords layout (F.formula.selectorTrace n base)).length+2 : ℕ) : ℝ) ≤
      (52*(2*(i*k+k*j+r)*n+4)+2 : ℕ) * (k : ℝ)^W * (inner : ℝ)^W := by
  dsimp only
  let n := (Nat.log k inner).succ
  have htime := F.formula.selectorInterpreter_time n base layout hl hj hr hik hkj
  have hcost := alignedBilinearPowerScalarWork_le i k j r n hik hkj hij
  have hr1 : 1 ≤ r^n := Nat.succ_le_of_lt (pow_pos hr n)
  have hbudget : 52*(alignedBilinearPowerScalarWork i k j r n+3*r^n)+2 ≤
      (52*(2*(i*k+k*j+r)*n+4)+2)*r^n := by
    calc
      _ ≤ 52*((2*(i*k+k*j+r)*n+1)*r^n+3*r^n)+2*r^n :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_right hcost _))
          (by simpa using Nat.mul_le_mul_left 2 hr1)
      _ = _ := by ring
  have hp : k^n ≤ k*inner := by
    unfold n
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hi.ne')
  calc
    _ ≤ (((52*(2*(i*k+k*j+r)*n+4)+2)*r^n : ℕ) : ℝ) := by
      exact_mod_cast htime.trans hbudget
    _ ≤ _ := by
      change (((52*(2*(i*k+k*j+r)*n+4)+2)*r^n : ℕ) : ℝ) ≤
        (52*(2*(i*k+k*j+r)*n+4)+2 : ℕ) * (k : ℝ)^W * (inner : ℝ)^W
      have hrate := alignedRankPower_le_rate k r n inner W hW (by positivity) hrank (by exact_mod_cast hp)
      have hc : (0 : ℝ) ≤ ((52*(2*(i*k+k*j+r)*n+4)+2 : ℕ) : ℝ) := by positivity
      simpa only [Nat.cast_mul, Nat.cast_pow, mul_assoc] using mul_le_mul_of_nonneg_left hrate hc


/-- A common exponent charge for signed output decoding. The same sign-plus-
magnitude width covers the actual numerator and the table of divisor powers. -/
theorem selectorDecode_wordFit {i k j r n w : ℕ} (F : ScaledIntegerSelectorFormula i k j r)
    (A : Matrix (Fin n → Fin i) (Fin n → Fin k) ℤ)
    (B : Matrix (Fin n → Fin k) (Fin n → Fin j) ℤ)
    (W U V : ℕ)
    (hL : ∀ t p, (F.formula.leftWeight t p).natAbs ≤ W)
    (hR : ∀ t q, (F.formula.rightWeight t q).natAbs ≤ W)
    (hO : ∀ p t, (F.formula.outputWeight p t).natAbs ≤ W)
    (hA : ∀ u v, (A u v).natAbs ≤ U) (hB : ∀ u v, (B u v).natAbs ≤ V)
    (u : Fin n → Fin i) (v : Fin n → Fin j)
    (hnum : (Nat.log 2 ((i*k*W)*(k*j*W)*(r*W))).succ*n+(Nat.log 2 (U*V)).succ ≤ w-1)
    (hdivisor : (Nat.log 2 F.scale.natAbs).succ*n + (Nat.log 2 k).succ*n +
      (Nat.log 2 (U*V)).succ ≤ w-1) :
    let bits := (Nat.log 2 k).succ*n+(Nat.log 2 (U*V)).succ
    ((A*B) u v).natAbs < 2^bits ∧
      ((F.formula.evalPowerArray n A B u v).natAbs : ℤ) < (2 : ℤ)^(w-1) ∧
      ((F.scale.natAbs^n * 2^(bits-1) : ℕ) : ℤ) < (2 : ℤ)^(w-1) := by
  let bits := (Nat.log 2 k).succ*n+(Nat.log 2 (U*V)).succ
  have habs {z : ℤ} {M : ℕ} (hz : z.natAbs ≤ M) : |z| ≤ (M : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hz
  have hmat : ((A*B) u v).natAbs ≤ k^n*(U*V) := by
    have hm : |(A*B) u v| ≤ (k : ℤ)^n*((U : ℤ)*V) := by
      rw [Matrix.mul_apply]
      calc
        _ ≤ ∑ q, |A u q * B q v| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _q : Fin n → Fin k, (U : ℤ)*V := by
          apply Finset.sum_le_sum
          intro q _
          rw [abs_mul]
          exact mul_le_mul (habs (hA u q)) (habs (hB q v)) (abs_nonneg _) (by positivity)
        _ = _ := by simp
    rw [← Int.natCast_natAbs] at hm
    exact_mod_cast hm
  have hm := alignedTensorGrowth_lt_word k n (U*V) _ hmat
  have hs := F.formula.selectorTrace_value_nabs_le n A B W U V hL hR hO hA hB u v
  have hn := (alignedTensorGrowth_lt_word _ n (U*V) _ hs).trans_le
    (Nat.pow_le_pow_right (by decide) hnum)
  have hdbase : F.scale.natAbs ≤ 2^(Nat.log 2 F.scale.natAbs).succ :=
    (Nat.lt_pow_succ_log_self (by decide) _).le
  have hd :
      F.scale.natAbs^n*2^(bits-1) < 2^(w-1) := by
    calc
      _ ≤ (2^(Nat.log 2 F.scale.natAbs).succ)^n*2^(bits-1) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hdbase _)
      _ = 2^((Nat.log 2 F.scale.natAbs).succ*n+(bits-1)) := by rw [← pow_mul, ← pow_add]
      _ < _ := Nat.pow_lt_pow_right (by decide) (by dsimp [bits] at *; omega)
  exact ⟨hm,by exact_mod_cast hn,by exact_mod_cast hd⟩

/-- Lift a per-tile whole-machine time bound to the startup and selected-row
rates of the witness. The tile fuel may include generation and integer decoding. -/
theorem selectorTiledMachineRate (rows jobs inner fuel : ℕ) (a b W C : ℝ)
    (hi : 0 < inner) (ha : 0 ≤ a) (hb : 0 ≤ b) (hC : 0 ≤ C)
    (hjobs : (inner : ℝ)^b ≤ jobs)
    (hfuel : (fuel : ℝ) ≤ C*(inner : ℝ)^W) :
    (((rows ⌈/⌉ ⌊(inner : ℝ)^a⌋₊)*(jobs ⌈/⌉ ⌊(inner : ℝ)^b⌋₊)*fuel : ℕ) : ℝ) ≤
      8*C*(jobs : ℝ)*((inner : ℝ)^(W-b)+(rows : ℝ)*(inner : ℝ)^(W-b-a)) := by
  push_cast
  refine (mul_le_mul_of_nonneg_left hfuel (by positivity)).trans ?_
  exact alignedRectangularTileCountWork_le rows jobs inner a b W C (by exact_mod_cast hi) ha hb hC hjobs


/-- Sum the tile cost over occupied groups using common upper bounds on
the per-base startup factor and the per-request read factor. -/
theorem selectorGroupedTileWork_le {ι : Type} (groups : Finset ι)
    (rows inner fuel : ι → ℕ) (jobs : ℕ) (a b W C startup read : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hC : 0 ≤ C)
    (hi : ∀ i ∈ groups, 0 < inner i)
    (hjobs : ∀ i ∈ groups, (inner i : ℝ)^b ≤ jobs)
    (hfuel : ∀ i ∈ groups, (fuel i : ℝ) ≤ C*(inner i : ℝ)^W)
    (hstartup : ∀ i ∈ groups, (inner i : ℝ)^(W-b) ≤ (inner i : ℝ)*startup)
    (hread : ∀ i ∈ groups, (inner i : ℝ)^(W-b-a) ≤ read) :
    (∑ i ∈ groups,
      (((rows i ⌈/⌉ ⌊(inner i : ℝ)^a⌋₊)*(jobs ⌈/⌉ ⌊(inner i : ℝ)^b⌋₊)*fuel i : ℕ) : ℝ)) ≤
      8*C*(jobs : ℝ)*((∑ i ∈ groups, (inner i : ℝ))*startup +
        (∑ i ∈ groups, (rows i : ℝ))*read) := by
  calc
    _ ≤ ∑ i ∈ groups, 8*C*(jobs : ℝ)*((inner i : ℝ)*startup + (rows i : ℝ)*read) := by
      apply Finset.sum_le_sum
      intro i hm
      refine (selectorTiledMachineRate (rows i) jobs (inner i) (fuel i) a b W C
        (hi i hm) ha hb hC (hjobs i hm) (hfuel i hm)).trans ?_
      exact mul_le_mul_of_nonneg_left
        (add_le_add (hstartup i hm) (mul_le_mul_of_nonneg_left (hread i hm) (by positivity)))
        (by positivity)
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul]


/-- A single cap on group sizes suffices for both overhead factors and column
capacity. The total counts may include repeated base memberships. -/
theorem selectorGroupedTileWork_le_of_cap {ι : Type} (groups : Finset ι)
    (rows inner fuel : ι → ℕ) (jobs : ℕ) (a b W C cap bases requests : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hC : 0 ≤ C) (hcap : 0 ≤ cap)
    (hs : 0 ≤ W-b-1) (hr : 0 ≤ W-b-a)
    (hi : ∀ i ∈ groups, 0 < inner i)
    (hsize : ∀ i ∈ groups, (inner i : ℝ) ≤ cap)
    (hjobs : cap^b ≤ jobs)
    (hfuel : ∀ i ∈ groups, (fuel i : ℝ) ≤ C*(inner i : ℝ)^W)
    (hbases : (∑ i ∈ groups, (inner i : ℝ)) ≤ bases)
    (hrequests : (∑ i ∈ groups, (rows i : ℝ)) ≤ requests) :
    (∑ i ∈ groups,
      (((rows i ⌈/⌉ ⌊(inner i : ℝ)^a⌋₊)*(jobs ⌈/⌉ ⌊(inner i : ℝ)^b⌋₊)*fuel i : ℕ) : ℝ)) ≤
      8*C*(jobs : ℝ)*(bases*cap^(W-b-1) + requests*cap^(W-b-a)) := by
  refine (selectorGroupedTileWork_le groups rows inner fuel jobs a b W C
    (cap^(W-b-1)) (cap^(W-b-a)) ha hb hC hi ?_ hfuel ?_ ?_).trans ?_
  · intro i hm
    exact (Real.rpow_le_rpow (by positivity) (hsize i hm) hb).trans hjobs
  · intro i hm
    have hp : (0 : ℝ) < inner i := by exact_mod_cast hi i hm
    calc
      (inner i : ℝ)^(W-b) = (inner i : ℝ)*(inner i : ℝ)^(W-b-1) := by
        have he : W-b = 1+(W-b-1) := by ring
        rw [he, Real.rpow_add hp, Real.rpow_one]
        congr 2 <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hp.le (hsize i hm) hs) hp.le
  · intro i hm
    exact Real.rpow_le_rpow (by positivity) (hsize i hm) hr
  · exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_right hbases (Real.rpow_nonneg hcap _))
      (mul_le_mul_of_nonneg_right hrequests (Real.rpow_nonneg hcap _))) (by positivity)


/-- Express the grouped startup and read bounds on the common schedule scale. -/
theorem selectorGroupedTileWork_le_schedule {ι : Type} (groups : Finset ι)
    (rows inner fuel : ι → ℕ) (jobs : ℕ) (a b W C D Z B R : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hC : 0 ≤ C) (hD : 0 < D)
    (hs : 0 ≤ W-b-1) (hr : 0 ≤ W-b-a)
    (hi : ∀ i ∈ groups, 0 < inner i)
    (hsize : ∀ i ∈ groups, (inner i : ℝ) ≤ D^Z)
    (hjobs : D^(Z*b) ≤ jobs)
    (hfuel : ∀ i ∈ groups, (fuel i : ℝ) ≤ C*(inner i : ℝ)^W)
    (hbases : (∑ i ∈ groups, (inner i : ℝ)) ≤ D^B)
    (hrequests : (∑ i ∈ groups, (rows i : ℝ)) ≤ D^R) :
    (∑ i ∈ groups,
      (((rows i ⌈/⌉ ⌊(inner i : ℝ)^a⌋₊)*(jobs ⌈/⌉ ⌊(inner i : ℝ)^b⌋₊)*fuel i : ℕ) : ℝ)) ≤
      8*C*(jobs : ℝ)*(D^(B+Z*(W-b-1)) + D^(R+Z*(W-b-a))) := by
  have hcols : (D^Z)^b ≤ jobs := by
    rw [← Real.rpow_mul hD.le]
    exact hjobs
  have h := selectorGroupedTileWork_le_of_cap groups rows inner fuel jobs a b W C
    (D^Z) (D^B) (D^R) ha hb hC (Real.rpow_nonneg hD.le _) hs hr
    hi hsize hcols hfuel hbases hrequests
  simpa only [Real.rpow_mul hD.le, Real.rpow_add hD] using h


/-- Close both schedule costs against one budget, including a polynomial
upper bound on the number of job columns. -/
theorem selectorGroupedTileWork_le_budget {ι : Type} (groups : Finset ι)
    (rows inner fuel : ι → ℕ) (jobs : ℕ) (a b W C D Z B R J budget : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hC : 0 ≤ C) (hD : 1 ≤ D)
    (hs : 0 ≤ W-b-1) (hr : 0 ≤ W-b-a)
    (hi : ∀ i ∈ groups, 0 < inner i)
    (hsize : ∀ i ∈ groups, (inner i : ℝ) ≤ D^Z)
    (hjobs : D^(Z*b) ≤ jobs) (hjobsUpper : (jobs : ℝ) ≤ D^J)
    (hfuel : ∀ i ∈ groups, (fuel i : ℝ) ≤ C*(inner i : ℝ)^W)
    (hbases : (∑ i ∈ groups, (inner i : ℝ)) ≤ D^B)
    (hrequests : (∑ i ∈ groups, (rows i : ℝ)) ≤ D^R)
    (hstartup : J+B+Z*(W-b-1) ≤ budget) (hread : J+R+Z*(W-b-a) ≤ budget) :
    (∑ i ∈ groups,
      (((rows i ⌈/⌉ ⌊(inner i : ℝ)^a⌋₊)*(jobs ⌈/⌉ ⌊(inner i : ℝ)^b⌋₊)*fuel i : ℕ) : ℝ)) ≤
      16*C*D^budget := by
  have hpos : 0 < D := lt_of_lt_of_le zero_lt_one hD
  refine (selectorGroupedTileWork_le_schedule groups rows inner fuel jobs a b W C
    D Z B R ha hb hC hpos hs hr hi hsize hjobs hfuel hbases hrequests).trans ?_
  have hpower (x : ℝ) (hx : J+x ≤ budget) : (jobs : ℝ)*D^x ≤ D^budget := by
    calc
      _ ≤ D^J*D^x := mul_le_mul_of_nonneg_right hjobsUpper (Real.rpow_nonneg hpos.le _)
      _ = D^(J+x) := (Real.rpow_add hpos _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hD hx
  have hsum := add_le_add
    (hpower (B+Z*(W-b-1)) (by linarith))
    (hpower (R+Z*(W-b-a)) (by linarith))
  calc
    _ = 8*C*((jobs : ℝ)*D^(B+Z*(W-b-1)) + (jobs : ℝ)*D^(R+Z*(W-b-a))) := by ring
    _ ≤ 8*C*(D^budget + D^budget) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring


open Light

/-- A contiguous pointwise product is the middle pass of the rectangular
algorithm. Each operand transform stores its top-level output contiguously. -/
def selectorPointwiseBody : Stmt :=
  .for 4 (v 3) (.store (v 0 +' v 4) (M (v 1 +' v 4) *' M (v 2 +' v 4)))

def selectorPointwiseTime (len : ℕ) : ℕ := 24*len+6

theorem selectorPointwise_meets
    {lim : Limits} {P : Program} {p d dst left right len : ℕ} {μ : ℕ → ℤ}
    (hentry : P[p]? = some selectorPointwiseBody)
    (hspace : dst+len ≤ lim.space) (hl : left+len ≤ lim.space) (hr : right+len ≤ lim.space)
    (hsepL : Apart dst len left len) (hsepR : Apart dst len right len)
    (hwords : (lim.space : ℤ) ≤ lim.word)
    (hfit : ∀ i < len, |μ (left+i)*μ (right+i)| ≤ lim.word) :
    Meets lim P p d [dst,left,right,len] μ (selectorPointwiseTime len)
      (fun _ μ' => (∀ i < len, μ' (dst+i) = μ (left+i)*μ (right+i)) ∧
        SameOutside μ μ' dst len) := by
  apply Meets.of_body hentry
  let f (j : ℕ) := μ (left+j)*μ (right+j)
  let Inv (j : ℕ) (σ : State) : Prop :=
    σ = ⟨frame [(dst : ℤ),left,right,len,j], wrote μ dst f j⟩
  have hlen : (len : ℤ) ≤ lim.word := by omega
  unfold selectorPointwiseBody selectorPointwiseTime
  refine (Ends.for (Q := Inv len) Inv len 16 ?_ ?_ ?_ ?_ hlen ?_).mono le_rfl ?_
  · simp [Inv,update_frame_setLocal,wrote_zero]
  · intro j σ hj _ hσ
    change σ = _ at hσ
    subst σ
    have hL : wrote μ dst f j (left+j) = μ (left+j) := wrote_rest (by omega)
    have hR : wrote μ dst f j (right+j) = μ (right+j) := wrote_rest (by omega)
    obtain ⟨hlo,hhi⟩ := abs_le.mp (hfit j hj)
    light_store (dst+j) (f j) using hL,hR,f
    refine ⟨rfl,?_⟩
    simp only [Inv,update_frame_setLocal,← Nat.cast_succ]
    rw [wrote_succ]
    rfl
  · intro σ _ h
    exact h
  · intro j σ _ _ h
    change σ = _ at h
    subst σ
    simp
  · simp [Expr.cost,Nat.mul_comm]
  · intro σ h
    change σ = _ at h
    subst σ
    change (∀ i < len, wrote μ dst f len (dst+i) = f i) ∧
      SameOutside μ (wrote μ dst f len) dst len
    exact ⟨fun _ hi => wrote_done hi, sameOutside_wrote le_rfl⟩

/-- Witness-specific padded tile envelopes. The low selector has no extra
per-row exponent beyond the chosen positive rank loss. The high selector
has the additional one-tenth power on its per-row term. -/
theorem selectorTiledMachineRate_witness (rows jobs inner fuel : ℕ) (ε C : ℝ)
    (hi : 0 < inner) (hC : 0 ≤ C) :
    ((inner : ℝ)^(11 : ℝ) ≤ jobs → (fuel : ℝ) ≤ C*(inner : ℝ)^(121/10+ε) →
      (((rows ⌈/⌉ ⌊(inner : ℝ)^(11/10 : ℝ)⌋₊)*(jobs ⌈/⌉ ⌊(inner : ℝ)^(11 : ℝ)⌋₊)*fuel : ℕ) : ℝ) ≤
        8*C*(jobs : ℝ)*((inner : ℝ)^(11/10+ε)+(rows : ℝ)*(inner : ℝ)^ε)) ∧
    ((inner : ℝ)^(10 : ℝ) ≤ jobs → (fuel : ℝ) ≤ C*(inner : ℝ)^(11+ε) →
      (((rows ⌈/⌉ ⌊(inner : ℝ)^(9/10 : ℝ)⌋₊)*(jobs ⌈/⌉ ⌊(inner : ℝ)^(10 : ℝ)⌋₊)*fuel : ℕ) : ℝ) ≤
        8*C*(jobs : ℝ)*((inner : ℝ)^(1+ε)+(rows : ℝ)*(inner : ℝ)^(1/10+ε))) := by
  constructor <;> intro hcols hcost
  · have h := selectorTiledMachineRate rows jobs inner fuel (11/10) 11 (121/10+ε) C
      hi (by norm_num) (by norm_num) hC hcols hcost
    rwa [show (121/10+ε : ℝ)-11 = 11/10+ε by ring,
      show (11/10+ε : ℝ)-11/10 = ε by ring] at h
  · have h := selectorTiledMachineRate rows jobs inner fuel (9/10) 10 (11+ε) C
      hi (by norm_num) (by norm_num) hC hcols hcost
    rwa [show (11+ε : ℝ)-10 = 1+ε by ring,
      show (1+ε : ℝ)-9/10 = 1/10+ε by ring] at h


/-- Feed a scaled output word into the verified signed divider. Waiting for the
caller to prepare its registers is the only extra interface step; all value
and divisor-table bounds follow from the tile's shared word certificate. -/
theorem ScaledIntegerSelectorFormula.ramDecode_withWordBounds {i k j r n w : ℕ}
    (F : ScaledIntegerSelectorFormula i k j r)
    (A : Matrix (Fin n → Fin i) (Fin n → Fin k) ℤ)
    (B : Matrix (Fin n → Fin k) (Fin n → Fin j) ℤ)
    (u : Fin n → Fin i) (v : Fin n → Fin j)
    (before after : List EndStatement.Instr) (m : ℤ → BitVec w) (table : ℤ) (t : ℕ)
    (W U V : ℕ)
    (hL : ∀ t p, (F.formula.leftWeight t p).natAbs ≤ W)
    (hR : ∀ t q, (F.formula.rightWeight t q).natAbs ≤ W)
    (hO : ∀ p t, (F.formula.outputWeight p t).natAbs ≤ W)
    (hA : ∀ u v, (A u v).natAbs ≤ U) (hB : ∀ u v, (B u v).natAbs ≤ V)
    (hnum : (Nat.log 2 ((i*k*W)*(k*j*W)*(r*W))).succ*n+(Nat.log 2 (U*V)).succ ≤ w-1)
    (hdivisor : (Nat.log 2 F.scale.natAbs).succ*n + (Nat.log 2 k).succ*n +
      (Nat.log 2 (U*V)).succ ≤ w-1)
    (hw : 0 < w)
    (hq : m 0 = BitVec.ofInt w 0)
    (hvalue : m 1 = BitVec.ofInt w (F.formula.evalPowerArray n A B u v))
    (hscale : m 2 = BitVec.ofInt w ((F.scale.natAbs^n : ℕ) : ℤ))
    (h₁ : m 4 = BitVec.ofInt w 1) (h₀ : m 5 = 0)
    (hjump : (m 8).toInt < 0) (htable : 10 ≤ table)
    (letBits : ℕ) (hbitsEq : letBits = (Nat.log 2 k).succ*n+(Nat.log 2 (U*V)).succ)
    (hbits₁ : m 3 = BitVec.ofInt w (-(letBits : ℤ)))
    (hbits₂ : m 6 = BitVec.ofInt w (-(letBits : ℤ)))
    (hp : m 7 = BitVec.ofInt w (table+letBits-1))
    (hbits : (letBits : ℤ) ≤ (2 : ℤ)^(w-1))
    (haddr : table+letBits < (2 : ℤ)^(w-1)) :
    let P := before ++ wordDivisionSigned before.length ++ after
    ∃ result, EndStatement.exec P (t+(16*letBits+13)) before.length m =
      EndStatement.exec P t (before.length+33) result ∧ (result 0).toInt = (A*B) u v := by
  obtain ⟨hquot,hnumWord,hdivWord⟩ :=
    selectorDecode_wordFit F A B W U V hL hR hO hA hB u v hnum hdivisor
  subst letBits
  have hs : 0 < F.scale.natAbs := by have := F.scale_pos; omega
  have hs' : (F.scale.natAbs : ℤ) = F.scale := by have := F.scale_pos; omega
  refine F.formula.evalPowerArray_ram_decode F.scale.natAbs _ hs ?_ n A B u v before after m
    table t hw hquot hnumWord hdivWord hq hvalue hscale hbits₁ h₁ h₀ hbits₂ hp hjump hbits htable haddr
  simpa only [hs'] using F.coeff

end APSPResearch

end

/-! ### merged from `SelectorTileRAM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
Fixed code for loading a tensor transform's descriptor and composing both
input transforms, the rank-product pass, and the output transform.
-/

namespace APSPResearch

private def selectorSetDescriptorPtr (cell : ℤ) : List SelectorRegisterOp :=
  [.sub 20 20 20, .add 20 cell 20]

/-- Read the past-the-end descriptor pointer from a fixed caller cell, load
the transform arguments, and run the initialized evaluator. -/
def selectorTransformFromDescriptor (entry : ℕ) (cell : ℤ) : List EndStatement.Instr :=
  (selectorSetDescriptorPtr cell).map SelectorRegisterOp.instr ++ selectorLoadDescriptor ++
    selectorTransformEvaluator (entry+31)

@[simp] theorem selectorTransformFromDescriptor_length (entry : ℕ) (cell : ℤ) :
    (selectorTransformFromDescriptor entry cell).length = 296 := by
  simp [selectorTransformFromDescriptor,selectorSetDescriptorPtr,selectorLoadDescriptor_length,
    selectorTransformEvaluator_length]

private theorem selectorLoadDescriptorAt_continue {w a b : ℕ}
    (c : SelectorGeneratorConfig w a b)
    (before after : List EndStatement.Instr) (m : ℤ → BitVec w)
    (cell p : ℤ) (base ib stride t : ℕ)
    (hcell : 46 ≤ cell) (hp : 46 ≤ p) (hend : p+14 < (2:ℤ)^(w-1))
    (hptr : m cell = BitVec.ofInt w (p+14))
    (hdesc : ∀ i : Fin 14, m (p+i.val) = BitVec.ofInt w (c.descriptor base ib stride)[i.val]) :
    let pre := (selectorSetDescriptorPtr cell).map SelectorRegisterOp.instr ++ selectorLoadDescriptor
    let P := before ++ pre ++ after
    ∃ next, EndStatement.exec P (t+31) before.length m = EndStatement.exec P t (before.length+31) next ∧
      SelectorInitArguments c next base ib stride ∧ ∀ x : ℤ, (x < 0 ∨ 46 ≤ x) → next x = m x := by
  let setup := selectorSetDescriptorPtr cell
  let middle := setup.foldl SelectorRegisterOp.apply m
  let pre := before ++ setup.map SelectorRegisterOp.instr
  let P := pre ++ selectorLoadDescriptor ++ after
  have hp' : pre.length = before.length+2 := by simp [pre,setup,selectorSetDescriptorPtr]
  have hM (x : ℤ) (hx : x < 0 ∨ 46 ≤ x) : middle x = m x := by
    have hne : x ≠ 20 := by omega
    simp [middle,setup,selectorSetDescriptorPtr,SelectorRegisterOp.apply,hne]
  have hMptr : middle 20 = BitVec.ofInt w (p+14) := by
    have hne : cell ≠ 20 := by omega
    simp [middle,setup,selectorSetDescriptorPtr,SelectorRegisterOp.apply,hne,hptr]
  have hMdesc (i : Fin 14) :
      middle (p+i.val) = BitVec.ofInt w (c.descriptor base ib stride)[i.val] := by
    have hn : 0 ≤ (i.val : ℤ) := Nat.cast_nonneg _
    exact (hM _ (by omega)).trans (hdesc i)
  obtain ⟨next,he,hargs,_,hframe⟩ := selectorLoadDescriptor_continue
    c pre after middle p base ib stride t hp hend hMptr hMdesc
  have hsetup := SelectorRegisterOp.run_continue before (selectorLoadDescriptor ++ after) setup m (t+29)
  have hcode : before ++ setup.map SelectorRegisterOp.instr ++ (selectorLoadDescriptor ++ after) = P := by
    simp [P,pre,List.append_assoc]
  rw [hcode] at hsetup
  refine ⟨next,?_,hargs,?_⟩
  · have htime : t+29+setup.length = t+31 := by simp [setup,selectorSetDescriptorPtr]
    rw [htime] at hsetup
    change EndStatement.exec P (t+29) pre.length middle = EndStatement.exec P t (pre.length+29) next at he
    have hlen : before.length+setup.length = pre.length := by simp [pre]
    rw [hlen] at hsetup
    have h := hsetup.trans he
    simpa [P,pre,setup,selectorSetDescriptorPtr,hp',List.append_assoc,Nat.add_assoc] using h
  · intro x hx
    have hn : x ∉ selectorDescriptorRegisters := by
      simp only [selectorDescriptorRegisters,List.mem_cons,List.mem_nil_iff,or_false]
      omega
    exact (hframe _ (by omega) (by omega) hn).trans (hM x hx)

/-- Run the concrete descriptor loader and evaluator as one fragment. The
caller's transform contract is checked against the post-load ABI and frame. -/
theorem selectorTransformFromDescriptor_continue {w a b : ℕ} (c : SelectorGeneratorConfig w a b)
    (weight : Fin a → Fin b → ℤ) (before after : List EndStatement.Instr) (m : ℤ → BitVec w)
    (cell p : ℤ) (base ib stride t : ℕ)
    (hcell : 46 ≤ cell) (hp : 46 ≤ p) (hend : p+14 < (2:ℤ)^(w-1))
    (hptr : m cell = BitVec.ofInt w (p+14))
    (hdesc : ∀ i : Fin 14, m (p+i.val) = BitVec.ofInt w (c.descriptor base ib stride)[i.val])
    (postcondition : (ℤ → BitVec w) → Prop)
    (heval : ∀ (pre : List EndStatement.Instr) (mid : ℤ → BitVec w),
      SelectorInitArguments c mid base ib stride →
      (∀ x : ℤ, (x < 0 ∨ 46 ≤ x) → mid x = m x) →
      let P := pre ++ selectorTransformEvaluator pre.length ++ after
      ∃ next, EndStatement.exec P (t+selectorTransformFuel c weight base ib stride) pre.length mid =
        EndStatement.exec P t (pre.length+265) next ∧ postcondition next) :
    let P := before ++ selectorTransformFromDescriptor before.length cell ++ after
    ∃ next, EndStatement.exec P (t+(31+selectorTransformFuel c weight base ib stride)) before.length m =
        EndStatement.exec P t (before.length+296) next ∧ postcondition next := by
  let entry := before.length
  let preEval := before ++ (selectorSetDescriptorPtr cell).map SelectorRegisterOp.instr ++ selectorLoadDescriptor
  let nextCode := selectorTransformEvaluator (entry+31)
  let P := before ++ selectorTransformFromDescriptor entry cell ++ after
  let fuel := selectorTransformFuel c weight base ib stride
  have hpreEval : preEval.length = entry+31 := by
    simp [preEval,entry,selectorSetDescriptorPtr,selectorLoadDescriptor_length]
  obtain ⟨mid,hin,hargs,hmem⟩ := selectorLoadDescriptorAt_continue c before (nextCode ++ after)
    m cell p base ib stride (t+fuel) hcell hp hend hptr hdesc
  obtain ⟨next,hout,hpost⟩ := heval preEval mid hargs hmem
  have hi : EndStatement.exec P (t+(31+fuel)) entry m =
      EndStatement.exec P (t+fuel) preEval.length mid := by
    simpa [P,selectorTransformFromDescriptor,nextCode,List.append_assoc,hpreEval,entry,Nat.add_assoc,Nat.add_comm] using hin
  have hP : preEval ++ selectorTransformEvaluator preEval.length ++ after = P := by
    rw [hpreEval]
    simp [P,preEval,selectorTransformFromDescriptor,List.append_assoc]
  rw [hP,hpreEval] at hout
  refine ⟨next,hi.trans ?_,hpost⟩
  change EndStatement.exec P (t+fuel) preEval.length mid = EndStatement.exec P t (entry+296) next
  simpa only [hpreEval,fuel,Nat.add_assoc] using hout


/-- Diagonal positionwise products use contiguous accumulator output ranges.
All transform and pointwise descriptor addresses are fixed caller cells. -/
structure SelectorTileDispatch where
  left : ℤ
  right : ℤ
  products : ℤ
  output : ℤ

def selectorRectangularTileCore (entry : ℕ) (dispatch : SelectorTileDispatch) : List EndStatement.Instr :=
  selectorTransformFromDescriptor entry dispatch.left ++
  selectorTransformFromDescriptor (entry+296) dispatch.right ++
  selectorPointwiseFromDescriptor (entry+592) dispatch.products ++
  selectorTransformFromDescriptor (entry+610) dispatch.output

@[simp] theorem selectorRectangularTileCore_length (entry : ℕ) (dispatch : SelectorTileDispatch) :
    (selectorRectangularTileCore entry dispatch).length = 906 := by
  simp [selectorRectangularTileCore]

structure SelectorTilePhase {w a b : ℕ} (c : SelectorGeneratorConfig w a b) where
  table : SelectorDepthTableLayout c
  footprint : SelectorTransformFootprint c
  base : ℕ
  inputBase : ℕ
  stride : ℕ
  pointer : ℕ
  descriptor : ℕ
  pointerLower : 46 ≤ pointer
  descriptorLower : 46 ≤ descriptor
  descriptorUpper : (descriptor : ℤ)+14 < (2 : ℤ)^(w-1)
  reserve : c.records+6*(1+2*(b:ℤ))*(SelectorBuildTask.visitFuel a b c.depth) < (2:ℤ)^(w-1)
  zero : 46 ≤ c.zero ∧ c.zero < c.power
  work : footprint.workLo ≤ base ∧ base+selectorTraceSpace a b c.depth ≤ footprint.workHi
  input : footprint.inputLo ≤ inputBase ∧ selectorInputLimit b c.depth inputBase stride < footprint.inputHi

namespace SelectorTilePhase

variable {w a b : ℕ} {c : SelectorGeneratorConfig w a b}

def Protected (p : SelectorTilePhase c) (x : ℕ) : Prop :=
  SelectorTransformDataCell c x ∧ (x : ℤ) ≠ c.temp ∧
    (x < p.base ∨ p.base+selectorTraceSpace a b c.depth ≤ x)

/-- A cell beyond the transform's tables, stack, generated record stream,
and numeric workspace. -/
def ProtectedSuffix (p : SelectorTilePhase c) (x : ℕ) : Prop :=
  46 ≤ x ∧ c.offset+c.depth ≤ (x : ℤ) ∧ c.stack+6 ≤ (x : ℤ) ∧
    c.records+6*(1+2*(b:ℤ))*(SelectorBuildTask.visitFuel a b c.depth) ≤ (x : ℤ) ∧
    (x : ℤ) ≠ c.zero ∧ (x : ℤ) ≠ c.temp ∧ p.base+selectorTraceSpace a b c.depth ≤ x

structure StaticReady (p : SelectorTilePhase c) (weight : Fin a → Fin b → ℤ) (m : ℤ → BitVec w) : Prop where
  pointer : m p.pointer = BitVec.ofInt w ((p.descriptor : ℤ)+14)
  descriptor : ∀ i : Fin 14, m ((p.descriptor : ℤ)+i.val) =
    BitVec.ofInt w (c.descriptor p.base p.inputBase p.stride)[i.val]
  coefficients : ∀ i j, m (c.coefficient+i.val*b+j.val) = BitVec.ofInt w (weight i j)

def InputReady (p : SelectorTilePhase c) (input : ℕ → ℤ) (m : ℤ → BitVec w) : Prop :=
  ∀ i, p.footprint.readable i → m i = BitVec.ofInt w (input i)

def OutputReady (p : SelectorTilePhase c) (weight : Fin a → Fin b → ℤ) (input : ℕ → ℤ)
    (m : ℤ → BitVec w) : Prop :=
  ∀ out : Fin c.depth → Fin a,
    m (selectorTraceAddress a b c.depth p.base (finFunctionFinEquiv out)) =
      BitVec.ofInt w (alignedTensorLinearPower weight c.depth
        (fun word => input (p.inputBase+p.stride*(finFunctionFinEquiv word).val)) out)

def fuel (p : SelectorTilePhase c) (weight : Fin a → Fin b → ℤ) : ℕ :=
  31+selectorTransformFuel c weight p.base p.inputBase p.stride

theorem run (p : SelectorTilePhase c) (weight : Fin a → Fin b → ℤ) (input : ℕ → ℤ)
    (before after : List EndStatement.Instr) (m : ℤ → BitVec w) (t : ℕ)
    (hstatic : p.StaticReady weight m) (hin : p.InputReady input m) :
    let P := before ++ selectorTransformFromDescriptor before.length p.pointer ++ after
    ∃ next, EndStatement.exec P (t+p.fuel weight) before.length m =
        EndStatement.exec P t (before.length+296) next ∧
      p.OutputReady weight input next ∧ (∀ x, p.Protected x → next x = m x) ∧
      (∀ x : ℤ, x < 0 → next x = m x) ∧
      (∀ x, p.ProtectedSuffix x → next x = m x) := by
  refine selectorTransformFromDescriptor_continue c weight before after m p.pointer p.descriptor
    p.base p.inputBase p.stride t (by exact_mod_cast p.pointerLower) (by exact_mod_cast p.descriptorLower)
    p.descriptorUpper hstatic.pointer hstatic.descriptor _ ?_
  intro preEval mid hargs hframe
  have hinput (i : ℕ) (hi : p.footprint.readable i) : mid i = BitVec.ofInt w (input i) :=
    (hframe i (Or.inr (p.footprint.inputCells i hi).1)).trans (hin i hi)
  have hcoef (i : Fin a) (j : Fin b) :
      mid (c.coefficient+i.val*b+j.val) = BitVec.ofInt w (weight i j) :=
    (hframe _ (Or.inr (p.footprint.coefficientCells i j).1)).trans (hstatic.coefficients i j)
  obtain ⟨next,he,hout,hpres,hneg,hsuffix⟩ := selectorTransformEvaluator_footprint_frame c p.table p.footprint
    weight preEval after mid p.base p.inputBase p.stride t input hargs p.reserve p.zero p.work p.input hinput hcoef
  refine ⟨next,he,hout,?_,?_,?_⟩
  · intro x hx
    exact (hpres x hx.1 hx.2.1 hx.2.2).trans (hframe x (Or.inr hx.1.1))
  · intro x hx
    exact (hneg x hx).trans (hframe x (Or.inl hx))
  · rintro x ⟨hlo,hOffset,hStack,hCap,hZero,hTemp,hWork⟩
    exact (hsuffix x hlo hOffset hStack hCap hZero hTemp hWork).trans (hframe x (Or.inr (by omega)))

end SelectorTilePhase



/-- Runtime descriptor and address side conditions for the pointwise pass. -/
structure SelectorTileProductReady {w : ℕ} (m : ℤ → BitVec w)
    (desc : ℤ) (left right output : ℕ) (len : ℕ) : Prop where
  descLower : 8 ≤ desc
  leftPtr : m desc = BitVec.ofInt w left
  rightPtr : m (desc+1) = BitVec.ofInt w right
  outputPtr : m (desc+2) = BitVec.ofInt w output
  count : m (desc+3) = BitVec.ofInt w (-(len : ℤ))
  unit : m (desc+4) = 1
  jump : (m (desc+5)).toInt < 0
  leftLower : 8 ≤ left
  rightLower : 8 ≤ right
  outputLower : 8 ≤ output
  leftWord : (left : ℤ)+len < (2 : ℤ)^(w-1)
  rightWord : (right : ℤ)+len < (2 : ℤ)^(w-1)
  outputWord : (output : ℤ)+len < (2 : ℤ)^(w-1)
  leftApart : left+len ≤ output ∨ output+len ≤ left
  rightApart : right+len ≤ output ∨ output+len ≤ right

private theorem SelectorTileProductReady.run {w : ℕ}
    {m : ℤ → BitVec w} {desc : ℤ} {left right output len : ℕ}
    (h : SelectorTileProductReady m desc left right output len)
    (before after : List EndStatement.Instr) (t : ℕ) (hw : 0 < w) :
    let P := before ++ selectorPointwiseFromDescriptor before.length desc ++ after
    ∃ next, EndStatement.exec P (t+(10*len+9)) before.length m =
        EndStatement.exec P t (before.length+18) next ∧
      (∀ i : ℕ, i < len → next ((output : ℤ)+i) = m ((left : ℤ)+i)*m ((right : ℤ)+i)) ∧
      ∀ x : ℤ, (x < 0 ∨ 8 ≤ x) → (x < output ∨ (output : ℤ)+len ≤ x) → next x = m x := by
  exact selectorPointwiseFromDescriptor_continue before after m desc left right output len t hw
    h.descLower h.leftPtr h.rightPtr h.outputPtr h.count h.unit h.jump
    (by exact_mod_cast h.leftLower) (by exact_mod_cast h.rightLower) (by exact_mod_cast h.outputLower)
    h.leftWord h.rightWord h.outputWord
    (h.leftApart.imp (by exact_mod_cast ·) (by exact_mod_cast ·))
    (h.rightApart.imp (by exact_mod_cast ·) (by exact_mod_cast ·))

set_option maxHeartbeats 1000000 in
/-- Compose the three fixed transform calls with the executable pointwise
pass. The two setup implications express only live-memory compatibility
between the adjacent phases and do not assume their computational results. -/
theorem selectorRectangularTileCore_continue {w i k j r : ℕ}
    {cL : SelectorGeneratorConfig w r (i*k)} {cR : SelectorGeneratorConfig w r (k*j)}
    {cO : SelectorGeneratorConfig w (i*j) r}
    (pL : SelectorTilePhase cL) (pR : SelectorTilePhase cR) (pO : SelectorTilePhase cO)
    (f : RectangularBilinearFormula ℤ (Fin i) (Fin k) (Fin j) (Fin r))
    (inputL inputR inputO : ℕ → ℤ)
    (before after : List EndStatement.Instr) (m : ℤ → BitVec w) (t : ℕ)
    (prodDesc : ℤ) (leftOut rightOut prodOut prodLen : ℕ)
    (hLeft : pL.StaticReady (fun t p => f.leftWeight t (finProdFinEquiv.symm p)) m)
    (hInputL : pL.InputReady inputL m)
    (hRightSetup : ∀ mL, (∀ x, pL.Protected x → mL x = m x) →
      pR.StaticReady (fun t p => f.rightWeight t (finProdFinEquiv.symm p)) mL ∧ pR.InputReady inputR mL)
    (hProducts : ∀ mL mR,
      pL.OutputReady (fun t p => f.leftWeight t (finProdFinEquiv.symm p)) inputL mL →
      (∀ x, pL.Protected x → mL x = m x) →
      pR.OutputReady (fun t p => f.rightWeight t (finProdFinEquiv.symm p)) inputR mR →
      (∀ x, pR.Protected x → mR x = mL x) →
      SelectorTileProductReady mR prodDesc leftOut rightOut prodOut prodLen ∧
      (∀ i < prodLen, mR ((leftOut : ℤ)+i)*mR ((rightOut : ℤ)+i) = BitVec.ofInt w (inputO (prodOut+i))) ∧
      pO.StaticReady (fun p t => f.outputWeight (finProdFinEquiv.symm p) t) mR)
    (hOutputSetup : ∀ mR mP,
      pO.StaticReady (fun p t => f.outputWeight (finProdFinEquiv.symm p) t) mR →
      (∀ i : ℕ, i < prodLen → mP ((prodOut : ℤ)+i) = BitVec.ofInt w (inputO (prodOut+i))) →
      (∀ x : ℤ, 8 ≤ x → (x < prodOut ∨ (prodOut : ℤ)+prodLen ≤ x) → mP x = mR x) →
      pO.StaticReady (fun p t => f.outputWeight (finProdFinEquiv.symm p) t) mP ∧ pO.InputReady inputO mP) :
    let dispatch : SelectorTileDispatch := ⟨pL.pointer,pR.pointer,prodDesc,pO.pointer⟩
    let P := before ++ selectorRectangularTileCore before.length dispatch ++ after
    let fuel := pL.fuel (fun t p => f.leftWeight t (finProdFinEquiv.symm p)) +
      pR.fuel (fun t p => f.rightWeight t (finProdFinEquiv.symm p)) + (10*prodLen+9) +
      pO.fuel (fun p t => f.outputWeight (finProdFinEquiv.symm p) t)
    ∃ next, EndStatement.exec P (t+fuel) before.length m =
      EndStatement.exec P t (before.length+906) next ∧
      pO.OutputReady (fun p t => f.outputWeight (finProdFinEquiv.symm p) t) inputO next ∧
      (∀ x : ℕ, pL.Protected x → pR.Protected x → pO.Protected x →
        (x < prodOut ∨ prodOut+prodLen ≤ x) → next x = m x) ∧
      (∀ x : ℤ, x < 0 → next x = m x) ∧
      (∀ x : ℕ, pL.ProtectedSuffix x → pR.ProtectedSuffix x → pO.ProtectedSuffix x →
        prodOut+prodLen ≤ x → next x = m x) := by
  let left := fun t p => f.leftWeight t (finProdFinEquiv.symm p)
  let right := fun t p => f.rightWeight t (finProdFinEquiv.symm p)
  let output := fun p t => f.outputWeight (finProdFinEquiv.symm p) t
  let e := before.length
  let leftCode := selectorTransformFromDescriptor e pL.pointer
  let rightCode := selectorTransformFromDescriptor (e+296) pR.pointer
  let prodCode := selectorPointwiseFromDescriptor (e+592) prodDesc
  let outCode := selectorTransformFromDescriptor (e+610) pO.pointer
  let b₁ := before ++ leftCode
  let b₂ := b₁ ++ rightCode
  let b₃ := b₂ ++ prodCode
  let P := before ++ selectorRectangularTileCore e ⟨pL.pointer,pR.pointer,prodDesc,pO.pointer⟩ ++ after
  let Fl := pL.fuel left
  let Fr := pR.fuel right
  let Fp := 10*prodLen+9
  let Fo := pO.fuel output
  have hb₁ : b₁.length = e+296 := by simp [b₁,leftCode,e]
  have hb₂ : b₂.length = e+592 := by simp [b₂,hb₁,rightCode]
  have hb₃ : b₃.length = e+610 := by simp [b₃,hb₂,prodCode]
  obtain ⟨mL,hL,hvalsL,hframeL,hnegL,hsuffixL⟩ := pL.run left inputL before (rightCode++prodCode++outCode++after)
    m (t+Fo+Fp+Fr) hLeft hInputL
  obtain ⟨hstaticR,hinputR⟩ := hRightSetup mL hframeL
  obtain ⟨mR,hR,hvalsR,hframeR,hnegR,hsuffixR⟩ := pR.run right inputR b₁ (prodCode++outCode++after)
    mL (t+Fo+Fp) hstaticR hinputR
  obtain ⟨hprod,hmul,hstaticO⟩ := hProducts mL mR hvalsL hframeL hvalsR hframeR
  have hw : 0 < w := by have := cL.wordWidth; omega
  obtain ⟨mP,hP,hvalsP,hframeP⟩ := hprod.run b₂ (outCode++after) (t+Fo) hw
  obtain ⟨hstaticO',hinO⟩ := hOutputSetup mR mP hstaticO
    (fun i hi => (hvalsP i hi).trans (hmul i hi)) (fun x hx => hframeP x (Or.inr hx))
  obtain ⟨mO,hO,hvalsO,hframeO,hnegO,hsuffixO⟩ := pO.run output inputO b₃ after mP t hstaticO' hinO
  have hleft : EndStatement.exec P (t+Fo+Fp+Fr+Fl) e m =
      EndStatement.exec P (t+Fo+Fp+Fr) b₁.length mL := by
    simpa [P,b₁,e,leftCode,selectorRectangularTileCore,List.append_assoc,Fl] using hL
  have hright : EndStatement.exec P (t+Fo+Fp+Fr) b₁.length mL =
      EndStatement.exec P (t+Fo+Fp) b₂.length mR := by
    simpa [P,b₁,b₂,hb₁,hb₂,e,leftCode,rightCode,selectorRectangularTileCore,List.append_assoc,Fr,Nat.add_assoc] using hR
  have hprodRun : EndStatement.exec P (t+Fo+Fp) b₂.length mR =
      EndStatement.exec P (t+Fo) b₃.length mP := by
    simpa [P,b₁,b₂,b₃,hb₂,hb₃,e,leftCode,rightCode,prodCode,selectorRectangularTileCore,List.append_assoc,Fp,Nat.add_assoc] using hP
  have hout : EndStatement.exec P (t+Fo) b₃.length mP = EndStatement.exec P t (e+906) mO := by
    simpa [P,b₁,b₂,b₃,hb₃,e,leftCode,rightCode,prodCode,outCode,selectorRectangularTileCore,List.append_assoc,Fo,Nat.add_assoc] using hO
  refine ⟨mO,?_,hvalsO,?_,?_,?_⟩
  · change EndStatement.exec P (t+(Fl+Fr+Fp+Fo)) e m = EndStatement.exec P t (e+906) mO
    rw [show t+(Fl+Fr+Fp+Fo) = t+Fo+Fp+Fr+Fl by omega]
    exact hleft.trans (hright.trans (hprodRun.trans hout))
  · intro x hxL hxR hxO hxProd
    have hx : (8 : ℤ) ≤ x := (by norm_num : (8 : ℤ) ≤ 46).trans hxL.1.1
    exact (hframeO x hxO).trans
      ((hframeP x (Or.inr hx) (hxProd.imp (by exact_mod_cast ·) (by exact_mod_cast ·))).trans
        ((hframeR x hxR).trans (hframeL x hxL)))
  · intro x hx
    exact (hnegO x hx).trans ((hframeP x (Or.inl hx) (Or.inl (by omega))).trans
      ((hnegR x hx).trans (hnegL x hx)))
  · intro x hxL hxR hxO hxProd
    exact (hsuffixO x hxO).trans
      ((hframeP x (Or.inr (by have := hxL.1; omega)) (Or.inr (by exact_mod_cast hxProd))).trans
        ((hsuffixR x hxR).trans (hsuffixL x hxL)))


namespace SelectorTilePhase

variable {w a b : ℕ} {c : SelectorGeneratorConfig w a b}

theorem OutputReady.atIndex {p : SelectorTilePhase c} {weight : Fin a → Fin b → ℤ}
    {input : ℕ → ℤ} {m : ℤ → BitVec w} (h : p.OutputReady weight input m)
    (idx : Fin (a^c.depth)) :
    m ((p.base+selectorTraceOffset a b c.depth+idx.val : ℕ) : ℤ) =
      BitVec.ofInt w (alignedTensorLinearPower weight c.depth
        (fun word => input (p.inputBase+p.stride*(finFunctionFinEquiv word).val))
        (finFunctionFinEquiv.symm idx)) := by
  simpa only [selectorTraceAddress,Equiv.apply_symm_apply] using h (finFunctionFinEquiv.symm idx)

end SelectorTilePhase

set_option backward.isDefEq.respectTransparency false in
/-- The output transform's exact scaled matrix value follows from the
layout's product-source identity and the fixed bilinear formula. -/
theorem ScaledIntegerSelectorFormula.tileOutput_exact {w i k j r : ℕ}
    (F : ScaledIntegerSelectorFormula i k j r)
    (c : SelectorGeneratorConfig w (i*j) r) (p : SelectorTilePhase c)
    (input : ℕ → ℤ) (m : ℤ → BitVec w)
    (A : Matrix (Fin c.depth → Fin i) (Fin c.depth → Fin k) ℤ)
    (B : Matrix (Fin c.depth → Fin k) (Fin c.depth → Fin j) ℤ)
    (hready : p.OutputReady (fun p t => F.formula.outputWeight (finProdFinEquiv.symm p) t) input m)
    (hInput : ∀ t : Fin c.depth → Fin r,
      input (p.inputBase+p.stride*(finFunctionFinEquiv t).val) =
        alignedTensorLinearPower (fun t p => F.formula.leftWeight t (finProdFinEquiv.symm p)) c.depth
          (fun p => selectorTraceReadMatrices A B (Sum.inl p)) t *
        alignedTensorLinearPower (fun t p => F.formula.rightWeight t (finProdFinEquiv.symm p)) c.depth
          (fun p => selectorTraceReadMatrices A B (Sum.inr p)) t)
    (u : Fin c.depth → Fin i) (v : Fin c.depth → Fin j) :
    let out := fun s => finProdFinEquiv (u s,v s)
    m (selectorTraceAddress (i*j) r c.depth p.base (finFunctionFinEquiv out)) =
      BitVec.ofInt w (F.scale^c.depth*(A*B) u v) := by
  dsimp only
  rw [hready]
  congr 1
  simp_rw [hInput]
  have hscaled : F.formula.evalPower c.depth A B u v = F.scale^c.depth*(A*B) u v := by
    rw [F.formula.evalPower_eq,
      (F.formula.power c.depth).eval_scaled (F.scale^c.depth)
        (F.formula.power_coeff_scaled F.scale F.coeff c.depth)]
  rw [← hscaled]
  unfold RectangularBilinearFormula.evalPower
  simp only [selectorTraceReadMatrices,Sum.elim_inl,Sum.elim_inr]
  have hL (t : Fin c.depth → Fin r) :=
    alignedTensorLinearPower_reindex_input finProdFinEquiv F.formula.leftWeight c.depth
      (fun p => A (fun s => (p s).1) (fun s => (p s).2)) t
  have hR (t : Fin c.depth → Fin r) :=
    alignedTensorLinearPower_reindex_input finProdFinEquiv F.formula.rightWeight c.depth
      (fun q => B (fun s => (q s).1) (fun s => (q s).2)) t
  simp_rw [hL,hR]
  rw [alignedTensorLinearPower_apply,alignedTensorLinearPower_apply]
  simp only [Equiv.symm_apply_apply]


private def selectorTileDecodeSetup (desc : ℤ) : List SelectorRegisterOp :=
  [.sub 9 9 9, .add 0 9 9, .add 1 desc 9, .add 2 (desc+1) 9,
    .add 3 (desc+2) 9, .add 4 (desc+3) 9, .add 5 9 9,
    .add 6 (desc+2) 9, .add 7 (desc+4) 9, .add 8 (desc+5) 9]

/-- Decode one selected tile output. The immutable descriptor holds its
address, positive scale power, negative quotient bit count, one, past-table
pointer minus one, and negative jump flag. -/
def selectorTileDecode (entry : ℕ) (desc : ℤ) : List EndStatement.Instr :=
  (selectorTileDecodeSetup desc).map SelectorRegisterOp.instr ++ [.load 1 1] ++
    wordDivisionSigned (entry+11)

theorem selectorTileDecode_length (entry : ℕ) (desc : ℤ) :
    (selectorTileDecode entry desc).length = 44 := rfl

theorem selectorTileDecode_continue_frame {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (desc source table x y : ℤ) (d bits t : ℕ)
    (hw : 0 < w) (hdesc : 10 ≤ desc)
    (hSrc : m desc = BitVec.ofInt w source) (hsource : 10 ≤ source)
    (hsourceWord : source < (2 : ℤ)^(w-1)) (hvalue : m source = BitVec.ofInt w x)
    (hD : m (desc+1) = BitVec.ofInt w d) (hN : m (desc+2) = BitVec.ofInt w (-(bits : ℤ)))
    (hOne : m (desc+3) = 1) (hT : m (desc+4) = BitVec.ofInt w (table+bits-1))
    (hJump : (m (desc+5)).toInt < 0)
    (hdiv : x = (d : ℤ)*y) (hdpos : 0 < d) (hy : y.natAbs < 2^bits)
    (hn : (bits : ℤ) ≤ (2 : ℤ)^(w-1))
    (ha : 10 ≤ table) (ha' : table+bits < (2 : ℤ)^(w-1))
    (hx : (x.natAbs : ℤ) < (2 : ℤ)^(w-1))
    (hfit : ∀ e ∈ wordDivisionTable d bits, (e : ℤ) < (2 : ℤ)^(w-1)) :
    let P := before ++ selectorTileDecode before.length desc ++ after
    ∃ next, EndStatement.exec P (t+(16*bits+24)) before.length m =
        EndStatement.exec P t (before.length+44) next ∧ (next 0).toInt = y ∧
      (∀ z, (z < 0 ∨ 10 ≤ z) → (z < table ∨ table+bits ≤ z) → next z = m z) := by
  let setup := selectorTileDecodeSetup desc
  let pre := before ++ setup.map SelectorRegisterOp.instr
  let pre' := pre ++ [EndStatement.Instr.load 1 1]
  let P := before ++ selectorTileDecode before.length desc ++ after
  let mid := setup.foldl SelectorRegisterOp.apply m
  let ready := Function.update mid 1 (m source)
  have hpre : pre.length = before.length+10 := by simp [pre,setup,selectorTileDecodeSetup]
  have hpre' : pre'.length = before.length+11 := by simp [pre',hpre,Nat.add_assoc]
  have hP : pre' ++ wordDivisionSigned pre'.length ++ after = P := by
    rw [hpre']
    simp [P,pre',pre,setup,selectorTileDecode,List.append_assoc]
  have hsetup := SelectorRegisterOp.run_continue before
    ([EndStatement.Instr.load 1 1] ++ wordDivisionSigned (before.length+11) ++ after)
    setup m (t+(16*bits+14))
  have hcode : before ++ setup.map SelectorRegisterOp.instr ++
      ([EndStatement.Instr.load 1 1] ++ wordDivisionSigned (before.length+11) ++ after) = P := by
    simp [P,setup,selectorTileDecode,List.append_assoc]
  rw [hcode] at hsetup
  have hfirst : EndStatement.exec P (t+(16*bits+24)) before.length m =
      EndStatement.exec P (t+(16*bits+14)) pre.length mid := by
    have htime : t+(16*bits+14)+setup.length = t+(16*bits+24) := by simp [setup,selectorTileDecodeSetup]; omega
    have hlen : before.length+setup.length = pre.length := by simp [pre]
    rw [htime,hlen] at hsetup
    exact hsetup
  have hne (k : ℤ) (hk : 0 ≤ k) (j : ℤ) (hj : j < 10) : desc+k ≠ j := by omega
  have hsrcReg : mid 1 = BitVec.ofInt w source := by
    have hne₀ : desc ≠ 0 := by omega
    have hne₉ : desc ≠ 9 := by omega
    simp [mid,setup,selectorTileDecodeSetup,SelectorRegisterOp.apply,hne₀,hne₉,hSrc]
  have hvalue' : mid source = m source := by
    have hh (j : ℤ) (hj : j < 10) : source ≠ j := by omega
    simp [mid,setup,selectorTileDecodeSetup,SelectorRegisterOp.apply,hh]
  have hload : EndStatement.exec P (t+(16*bits+14)) pre.length mid =
      EndStatement.exec P (t+(16*bits+13)) pre'.length ready := by
    have hat : P.getD pre.length .reject = .load 1 1 := by
      rw [← hP]
      simp [pre',List.getD,List.append_assoc]
    rw [show t+(16*bits+14) = t+(16*bits+13)+1 by omega,EndStatement.exec,hat]
    have hpow : (0 : ℤ) ≤ (2 : ℤ)^(w-1) := by positivity
    have hsourceExact : (BitVec.ofInt w source).toInt = source :=
      BitVec.toInt_ofInt_eq_self hw (by omega) hsourceWord
    simp only [hsrcReg,hsourceExact,hvalue']
    change EndStatement.exec P (t+(16*bits+13)) (pre.length+1) _ =
      EndStatement.exec P (t+(16*bits+13)) pre'.length ready
    have hlen : pre'.length = pre.length+1 := by simp [pre']
    rw [hlen]
    congr 1
    funext address
    rw [show ready address = _ from Function.update_apply ..]
  have hq : ready 0 = BitVec.ofInt w 0 := by
    simp [ready,mid,setup,selectorTileDecodeSetup,SelectorRegisterOp.apply]
  have hr : ready 1 = BitVec.ofInt w x := by simp [ready,hvalue]
  have h₂ : ready 2 = BitVec.ofInt w d := by
    simp [ready,mid,setup,selectorTileDecodeSetup,SelectorRegisterOp.apply,hne,hD]
  have h₃ : ready 3 = BitVec.ofInt w (-(bits : ℤ)) := by
    simp [ready,mid,setup,selectorTileDecodeSetup,SelectorRegisterOp.apply,hne,hN]
  have h₄ : ready 4 = BitVec.ofInt w 1 := by
    simp [ready,mid,setup,selectorTileDecodeSetup,SelectorRegisterOp.apply,hne,hOne]
  have h₅ : ready 5 = 0 := by
    simp [ready,mid,setup,selectorTileDecodeSetup,SelectorRegisterOp.apply]
  have h₆ : ready 6 = BitVec.ofInt w (-(bits : ℤ)) := by
    simp [ready,mid,setup,selectorTileDecodeSetup,SelectorRegisterOp.apply,hne,hN]
  have h₇ : ready 7 = BitVec.ofInt w (table+bits-1) := by
    simp [ready,mid,setup,selectorTileDecodeSetup,SelectorRegisterOp.apply,hne,hT]
  have h₈ : (ready 8).toInt < 0 := by
    simpa [ready,mid,setup,selectorTileDecodeSetup,SelectorRegisterOp.apply,hne] using hJump
  obtain ⟨next,he,hval,hframe⟩ := wordDivisionSigned_continue_exact_frame pre' after ready table x y d bits t hw
    hdiv hdpos hy hq hr h₂ h₃ h₄ h₅ h₆ h₇ h₈ hn ha ha' hx hfit
  rw [hP] at he
  rw [show pre'.length+33 = before.length+44 by omega] at he
  have hmag : y.natAbs ≤ x.natAbs := by
    rw [hdiv, Int.natAbs_mul, Int.natAbs_natCast]
    simpa using Nat.mul_le_mul_right y.natAbs hdpos
  have habs : |y| < (2 : ℤ)^(w-1) := by
    rw [← Int.natCast_natAbs]
    exact (by exact_mod_cast hmag : (y.natAbs : ℤ) ≤ x.natAbs).trans_lt hx
  refine ⟨next,?_,?_,?_⟩
  · change EndStatement.exec P (t+(16*bits+24)) before.length m =
      EndStatement.exec P t (before.length+44) next
    exact hfirst.trans (hload.trans he)
  · rw [hval,BitVec.toInt_ofInt_eq_self hw (abs_lt.mp habs).1.le (abs_lt.mp habs).2]


  · intro z hz hsep
    have hz1 : z ≠ 1 := by omega
    have hdigit (a : ℤ) (ha : 0 ≤ a) (ha' : a < 10) : z ≠ a := by omega
    simpa [ready,hz1,mid,setup,selectorTileDecodeSetup,SelectorRegisterOp.apply,hdigit] using
      hframe z hz hsep

theorem selectorTileDecode_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (desc source table x y : ℤ) (d bits t : ℕ)
    (hw : 0 < w) (hdesc : 10 ≤ desc)
    (hSrc : m desc = BitVec.ofInt w source) (hsource : 10 ≤ source)
    (hsourceWord : source < (2 : ℤ)^(w-1)) (hvalue : m source = BitVec.ofInt w x)
    (hD : m (desc+1) = BitVec.ofInt w d) (hN : m (desc+2) = BitVec.ofInt w (-(bits : ℤ)))
    (hOne : m (desc+3) = 1) (hT : m (desc+4) = BitVec.ofInt w (table+bits-1))
    (hJump : (m (desc+5)).toInt < 0)
    (hdiv : x = (d : ℤ)*y) (hdpos : 0 < d) (hy : y.natAbs < 2^bits)
    (hn : (bits : ℤ) ≤ (2 : ℤ)^(w-1))
    (ha : 10 ≤ table) (ha' : table+bits < (2 : ℤ)^(w-1))
    (hx : (x.natAbs : ℤ) < (2 : ℤ)^(w-1))
    (hfit : ∀ e ∈ wordDivisionTable d bits, (e : ℤ) < (2 : ℤ)^(w-1)) :
    let P := before ++ selectorTileDecode before.length desc ++ after
    ∃ next, EndStatement.exec P (t+(16*bits+24)) before.length m =
        EndStatement.exec P t (before.length+44) next ∧ (next 0).toInt = y := by
  obtain ⟨next, he, hy', _⟩ :=
    selectorTileDecode_continue_frame before after m desc source table x y d bits t
      hw hdesc hSrc hsource hsourceWord hvalue hD hN hOne hT hJump hdiv hdpos hy hn ha ha' hx hfit
  exact ⟨next, he, hy'⟩


/-- Execute a tile, then decode its selected output directly into register
zero. The tile's other outputs remain in scaled form until they are read. -/
def selectorRectangularTileRead (entry : ℕ) (dispatch : SelectorTileDispatch) (decode : ℤ) :
    List EndStatement.Instr :=
  selectorRectangularTileCore entry dispatch ++ selectorTileDecode (entry+906) decode

theorem selectorRectangularTileRead_length (entry : ℕ) (dispatch : SelectorTileDispatch) (decode : ℤ) :
    (selectorRectangularTileRead entry dispatch decode).length = 950 := by
  simp [selectorRectangularTileRead,selectorTileDecode_length]

theorem selectorRectangularTileRead_continue {w : ℕ}
    (before after : List EndStatement.Instr) (m : ℤ → BitVec w)
    (dispatch : SelectorTileDispatch) (desc source table x y : ℤ) (fuel d bits t : ℕ)
    (hw : 0 < w) (hdesc : 10 ≤ desc)
    (hSrc : m desc = BitVec.ofInt w source) (hsource : 10 ≤ source)
    (hsourceWord : source < (2 : ℤ)^(w-1))
    (hD : m (desc+1) = BitVec.ofInt w d) (hN : m (desc+2) = BitVec.ofInt w (-(bits : ℤ)))
    (hOne : m (desc+3) = 1) (hT : m (desc+4) = BitVec.ofInt w (table+bits-1))
    (hJump : (m (desc+5)).toInt < 0)
    (hdiv : x = (d : ℤ)*y) (hdpos : 0 < d) (hy : y.natAbs < 2^bits)
    (hn : (bits : ℤ) ≤ (2 : ℤ)^(w-1))
    (ha : 10 ≤ table) (ha' : table+bits < (2 : ℤ)^(w-1))
    (hx : (x.natAbs : ℤ) < (2 : ℤ)^(w-1))
    (hfit : ∀ e ∈ wordDivisionTable d bits, (e : ℤ) < (2 : ℤ)^(w-1))
    (hcore :
      let code := selectorRectangularTileCore before.length dispatch
      let decode := selectorTileDecode (before.length+906) desc
      let P := before ++ code ++ (decode ++ after)
      ∃ mid, EndStatement.exec P (t+(16*bits+24)+fuel) before.length m =
          EndStatement.exec P (t+(16*bits+24)) (before.length+906) mid ∧
        mid source = BitVec.ofInt w x ∧
        ∀ p : ℤ, desc ≤ p → p < desc+6 → mid p = m p) :
    let P := before ++ selectorRectangularTileRead before.length dispatch desc ++ after
    ∃ next, EndStatement.exec P (t+(fuel+16*bits+24)) before.length m =
        EndStatement.exec P t (before.length+950) next ∧ (next 0).toInt = y := by
  let pre := before ++ selectorRectangularTileCore before.length dispatch
  let P := before ++ selectorRectangularTileRead before.length dispatch desc ++ after
  have hpre : pre.length = before.length+906 := by simp [pre]
  obtain ⟨mid,he,hvalue,hframe⟩ := hcore
  have hcode : pre ++ selectorTileDecode pre.length desc ++ after = P := by
    rw [hpre]
    simp [P,pre,selectorRectangularTileRead,List.append_assoc]
  have he' : EndStatement.exec P (t+(fuel+16*bits+24)) before.length m =
      EndStatement.exec P (t+(16*bits+24)) pre.length mid := by
    have htime : t+(fuel+16*bits+24) = t+(16*bits+24)+fuel := by omega
    simpa [P,selectorRectangularTileRead,List.append_assoc,hpre,htime] using he
  obtain ⟨next,hdecode,hresult⟩ := selectorTileDecode_continue pre after mid desc source table x y
    d bits t hw hdesc ((hframe _ (by omega) (by omega)).trans hSrc) hsource hsourceWord hvalue
    ((hframe _ (by omega) (by omega)).trans hD) ((hframe _ (by omega) (by omega)).trans hN)
    ((hframe _ (by omega) (by omega)).trans hOne) ((hframe _ (by omega) (by omega)).trans hT)
    (by rw [hframe _ (by omega) (by omega)]; exact hJump) hdiv hdpos hy hn ha ha' hx hfit
  rw [hcode, show pre.length+44 = before.length+950 by omega] at hdecode
  exact ⟨next,he'.trans hdecode,hresult⟩


namespace SelectorTilePhase

variable {w a b : ℕ} {c : SelectorGeneratorConfig w a b}

/-- The top-level transformed values are stored in ascending radix index. -/
def outputStart (p : SelectorTilePhase c) : ℕ :=
  p.base+selectorTraceOffset a b c.depth

def valueAt (p : SelectorTilePhase c) (weight : Fin a → Fin b → ℤ) (input : ℕ → ℤ)
    (i : Fin (a^c.depth)) : ℤ :=
  alignedTensorLinearPower weight c.depth
    (fun word => input (p.inputBase+p.stride*(finFunctionFinEquiv word).val)) (finFunctionFinEquiv.symm i)

end SelectorTilePhase

/-- The rank-product launch reads the pair of genuine transform outputs,
provided the right transform protects the contiguous left-output range. -/
theorem selectorTileProductValues
    {w r a b : ℕ} {cL : SelectorGeneratorConfig w r a} {cR : SelectorGeneratorConfig w r b}
    (pL : SelectorTilePhase cL) (pR : SelectorTilePhase cR)
    (weightL : Fin r → Fin a → ℤ) (weightR : Fin r → Fin b → ℤ)
    (inputL inputR : ℕ → ℤ) (mL mR : ℤ → BitVec w)
    (hdepth : cR.depth = cL.depth)
    (hleft : pL.OutputReady weightL inputL mL) (hright : pR.OutputReady weightR inputR mR)
    (hframe : ∀ x, pR.Protected x → mR x = mL x)
    (hprotect : ∀ i : Fin (r^cL.depth), pR.Protected (pL.outputStart+i.val))
    (i : Fin (r^cL.depth)) :
    let ir := Fin.cast (congrArg (fun n : ℕ => r^n) hdepth.symm) i
    mR ((pL.outputStart : ℤ)+i.val)*mR ((pR.outputStart : ℤ)+i.val) =
      BitVec.ofInt w (pL.valueAt weightL inputL i * pR.valueAt weightR inputR ir) := by
  let ir := Fin.cast (congrArg (fun n : ℕ => r^n) hdepth.symm) i
  have hL : mR ((pL.outputStart : ℤ)+i.val) = BitVec.ofInt w (pL.valueAt weightL inputL i) := by
    rw [← Nat.cast_add, hframe _ (hprotect i)]
    exact hleft.atIndex i
  have hR : mR ((pR.outputStart : ℤ)+i.val) = BitVec.ofInt w (pR.valueAt weightR inputR ir) := by
    rw [← Nat.cast_add]
    exact hright.atIndex ir
  dsimp only
  rw [hL,hR]
  exact (BitVec.ofInt_mul _ _).symm


/-- Charge the concrete tile dispatcher, both input and output transforms,
pointwise rank multiplication, and one selected signed read at the finite
formula's padded rank rate. The selected read adds the displayed bit charge. -/
theorem selectorTileReadFuel_logRate
    {w i k j r inner : ℕ}
    {cL : SelectorGeneratorConfig w r (i*k)} {cR : SelectorGeneratorConfig w r (k*j)}
    {cO : SelectorGeneratorConfig w (i*j) r}
    (pL : SelectorTilePhase cL) (pR : SelectorTilePhase cR) (pO : SelectorTilePhase cO)
    (f : RectangularBilinearFormula ℤ (Fin i) (Fin k) (Fin j) (Fin r))
    (W : ℝ) (bits : ℕ)
    (hL : cL.depth = (Nat.log k inner).succ) (hR : cR.depth = cL.depth) (hO : cO.depth = cL.depth)
    (hinner : 0 < inner) (hik : i*k ≤ r) (hkj : k*j ≤ r) (hij : i*j ≤ r)
    (hr : 0 < r) (hW : 0 ≤ W) (hrank : (r : ℝ) ≤ (k : ℝ)^W) :
    let n := cL.depth
    let Fl := pL.fuel (fun t p => f.leftWeight t (finProdFinEquiv.symm p))
    let Fr := pR.fuel (fun t p => f.rightWeight t (finProdFinEquiv.symm p))
    let Fo := pO.fuel (fun p t => f.outputWeight (finProdFinEquiv.symm p) t)
    ((Fl+Fr+(10*r^n+9)+Fo+(16*bits+24) : ℕ) : ℝ) ≤
      (selectorBilinearMachineCoefficient i k j r n+45*n+232+16*bits : ℕ) *
        (k : ℝ)^W*(inner : ℝ)^W := by
  dsimp only
  let extra := 45*cL.depth+222+16*bits+10*r^cL.depth
  have hrpow : 1 ≤ r^cL.depth := Nat.succ_le_of_lt (pow_pos hr _)
  have hextra : extra ≤ (45*cL.depth+232+16*bits)*r^cL.depth := by
    have hb := Nat.mul_le_mul_left (45*cL.depth+222+16*bits) hrpow
    dsimp [extra]
    rw [show 45*cL.depth+232+16*bits = (45*cL.depth+222+16*bits)+10 by omega,
      Nat.add_mul]
    omega
  have hf := selectorBilinearMachineFuel_logRate cL cR cO
    (fun t p => f.leftWeight t (finProdFinEquiv.symm p))
    (fun t p => f.rightWeight t (finProdFinEquiv.symm p))
    (fun p t => f.outputWeight (finProdFinEquiv.symm p) t)
    pL.base pL.inputBase pL.stride pR.base pR.inputBase pR.stride pO.base pO.inputBase pO.stride
    extra (45*cL.depth+232+16*bits) W hL hR hO hinner hik hkj hij hr hW hrank hextra
  dsimp only at hf
  simp only [SelectorTilePhase.fuel, selectorTransformFuel, hR, hO]
  have hcoef : selectorBilinearMachineCoefficient i k j r cL.depth + (45*cL.depth+232+16*bits) =
      selectorBilinearMachineCoefficient i k j r cL.depth+45*cL.depth+232+16*bits := by omega
  rw [hcoef] at hf
  refine le_trans (le_of_eq ?_) hf
  congr 1
  dsimp [extra]
  omega

end APSPResearch

end

/-! ### merged from `SelectorTileLayoutSafety` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- A contiguous interval is protected by one transform whenever it misses
its tables, stack, zero cell, temporary and work area. -/
structure SelectorTileProtectedInterval {w a b : ℕ} {c : SelectorGeneratorConfig w a b}
    (p : SelectorTilePhase c) (lo hi : ℕ) : Prop where
  lower : 46 ≤ lo
  belowStack : (hi:ℤ) ≤ c.stack
  awayTables : (hi:ℤ) ≤ c.power ∨ c.offset+c.depth ≤ lo
  awayZero : c.zero < lo ∨ (hi:ℤ) ≤ c.zero
  awayTemp : c.temp < lo ∨ (hi:ℤ) ≤ c.temp
  awayWork : hi ≤ p.base ∨ p.base+selectorTraceSpace a b c.depth ≤ lo

theorem SelectorTileProtectedInterval.protect {w a b : ℕ} {c : SelectorGeneratorConfig w a b}
    {p : SelectorTilePhase c} {lo hi : ℕ}
    (h : SelectorTileProtectedInterval p lo hi) {x : ℕ} (hl : lo ≤ x) (hh : x < hi) :
    p.Protected x := by
  have hl' : (lo:ℤ) ≤ x := by exact_mod_cast hl
  have hh' : (x:ℤ) < hi := by exact_mod_cast hh
  have hbase : 46 ≤ (x:ℤ) := by exact_mod_cast h.lower.trans hl
  exact ⟨⟨hbase,hh'.trans_le h.belowStack, h.awayTables.imp (by omega) (by omega),by
    obtain hf := h.awayZero
    omega⟩,by obtain hf := h.awayTemp; omega,h.awayWork.imp (by omega) (by omega)⟩

/-- The entry instruction can use a fixed pointer cell while the descriptor
and work buffers move with the runtime arena. -/
def SelectorTilePhase.withPointer {w a b : ℕ} {c : SelectorGeneratorConfig w a b}
    (p : SelectorTilePhase c) (cell : ℕ) (hcell : 46 ≤ cell) : SelectorTilePhase c :=
  { p with pointer := cell, pointerLower := hcell }

theorem SelectorTilePhase.StaticReady.withPointer {w a b : ℕ}
    {c : SelectorGeneratorConfig w a b} {p : SelectorTilePhase c}
    {weight : Fin a → Fin b → ℤ} {m : ℤ → BitVec w}
    (h : p.StaticReady weight m) (cell : ℕ) (hcell : 46 ≤ cell)
    (hptr : m cell = BitVec.ofInt w ((p.descriptor : ℤ)+14)) :
    (p.withPointer cell hcell).StaticReady weight m :=
  ⟨hptr,h.descriptor,h.coefficients⟩

theorem SelectorTileProtectedInterval.withPointer {w a b : ℕ}
    {c : SelectorGeneratorConfig w a b} {p : SelectorTilePhase c} {lo hi : ℕ}
    (h : SelectorTileProtectedInterval p lo hi) (cell : ℕ) (hcell : 46 ≤ cell) :
    SelectorTileProtectedInterval (p.withPointer cell hcell) lo hi :=
  ⟨h.lower,h.belowStack,h.awayTables,h.awayZero,h.awayTemp,h.awayWork⟩

/-- Each serialized transform descriptor and its coefficient cells belong
to the common static-data interval. -/
structure SelectorTilePhase.StaticSpan {w a b : ℕ} {c : SelectorGeneratorConfig w a b}
    (p : SelectorTilePhase c) (lo hi : ℕ) : Prop where
  pointer : lo ≤ p.pointer ∧ p.pointer < hi
  descriptor : lo ≤ p.descriptor ∧ p.descriptor+14 ≤ hi
  coefficients : ∀ i : Fin a, ∀ j : Fin b,
    (lo:ℤ) ≤ c.coefficient+i.val*b+j.val ∧ c.coefficient+i.val*b+j.val < hi

theorem SelectorTilePhase.StaticReady.transport {w a b : ℕ} {c : SelectorGeneratorConfig w a b}
    {p : SelectorTilePhase c} {weight : Fin a → Fin b → ℤ} {m m' : ℤ → BitVec w}
    {lo hi : ℕ} (h : p.StaticReady weight m) (span : p.StaticSpan lo hi)
    (frame : ∀ x : ℕ, lo ≤ x → x < hi → m' x = m x) : p.StaticReady weight m' := by
  refine ⟨(frame _ span.pointer.1 span.pointer.2).trans h.pointer,?_,?_⟩
  · intro i
    have hh : p.descriptor+i.val < hi := by have h := i.isLt; have h' := span.descriptor.2; omega
    have hf := frame (p.descriptor+i.val) (by have h := span.descriptor.1; omega) hh
    have hf' : m' ((p.descriptor:ℤ)+i.val) = m ((p.descriptor:ℤ)+i.val) := by
      simpa only [Nat.cast_add] using hf
    exact hf'.trans (h.descriptor i)
  · intro i j
    let x := c.coefficient+i.val*b+j.val
    have hx := span.coefficients i j
    have hn : 0 ≤ x := by dsimp [x]; omega
    have he : (x.toNat:ℤ) = x := Int.toNat_of_nonneg hn
    have hl : lo ≤ x.toNat := by exact_mod_cast (show (lo:ℤ) ≤ x.toNat by rw [he]; exact hx.1)
    have hh : x.toNat < hi := by exact_mod_cast (show (x.toNat:ℤ) < hi by rw [he]; exact hx.2)
    have hf := frame x.toNat hl hh
    change m' (x.toNat:ℤ) = m (x.toNat:ℤ) at hf
    rw [he] at hf
    exact hf.trans (h.coefficients i j)

structure SelectorTilePhase.StaticTablesSpan {w a b : ℕ} {c : SelectorGeneratorConfig w a b}
    (p : SelectorTilePhase c) (lo hi : ℕ) : Prop where
  descriptor : lo ≤ p.descriptor ∧ p.descriptor+14 ≤ hi
  coefficients : ∀ i : Fin a, ∀ j : Fin b,
    (lo:ℤ) ≤ c.coefficient+i.val*b+j.val ∧ c.coefficient+i.val*b+j.val < hi

theorem SelectorTilePhase.StaticReady.transportTables {w a b : ℕ} {c : SelectorGeneratorConfig w a b}
    {p : SelectorTilePhase c} {weight : Fin a → Fin b → ℤ} {m m' : ℤ → BitVec w}
    {lo hi : ℕ} (h : p.StaticReady weight m) (span : p.StaticTablesSpan lo hi)
    (pointerFrame : m' p.pointer = m p.pointer)
    (frame : ∀ x : ℕ, lo ≤ x → x < hi → m' x = m x) : p.StaticReady weight m' := by
  refine ⟨pointerFrame.trans h.pointer,?_,?_⟩
  · intro i
    have hh : p.descriptor+i.val < hi := by have h := i.isLt; have h' := span.descriptor.2; omega
    have hf := frame (p.descriptor+i.val) (by have h := span.descriptor.1; omega) hh
    have hf' : m' ((p.descriptor:ℤ)+i.val) = m ((p.descriptor:ℤ)+i.val) := by
      simpa only [Nat.cast_add] using hf
    exact hf'.trans (h.descriptor i)
  · intro i j
    let x := c.coefficient+i.val*b+j.val
    have hx := span.coefficients i j
    have hn : 0 ≤ x := by dsimp [x]; omega
    have he : (x.toNat:ℤ) = x := Int.toNat_of_nonneg hn
    have hl : lo ≤ x.toNat := by exact_mod_cast (show (lo:ℤ) ≤ x.toNat by rw [he]; exact hx.1)
    have hh : x.toNat < hi := by exact_mod_cast (show (x.toNat:ℤ) < hi by rw [he]; exact hx.2)
    have hf := frame x.toNat hl hh
    change m' (x.toNat:ℤ) = m (x.toNat:ℤ) at hf
    rw [he] at hf
    exact hf.trans (h.coefficients i j)

/-- A single packed transform header supplies the pointer and descriptor
coordinates consumed by the rectangular tile ABI. -/
theorem selectorTileStaticReady_of_metadata {w a b : ℕ} {c : SelectorGeneratorConfig w a b}
    (p : SelectorTilePhase c) (weight : Fin a → Fin b → ℤ) (m : ℤ → BitVec w)
    (hdesc : p.descriptor = p.pointer+1)
    (h : SelectorMetadataLoaded m p.pointer
      (c.descriptorWithPointer p.pointer p.base p.inputBase p.stride))
    (hc : ∀ i j, m (c.coefficient+i.val*b+j.val) = BitVec.ofInt w (weight i j)) :
    p.StaticReady weight m := by
  have h' : SelectorMetadataLoaded m p.pointer ([(p.pointer:ℤ)+15] ++
      c.descriptor p.base p.inputBase p.stride) := h
  obtain ⟨hp,hd⟩ := selectorMetadataLoaded_split m _ _ _ h'
  have hv : m p.pointer = BitVec.ofInt w ((p.pointer:ℤ)+15) := by
    simpa using hp ⟨0,by simp⟩
  refine ⟨?_,?_,hc⟩
  · rw [hv,hdesc]
    norm_cast
  · intro i
    rw [hdesc]
    simp only [Nat.cast_add,Nat.cast_one]
    exact hd (i.cast (by simp))

/-- Numeric address and non-overlap requirements of the rank-product
kernel, independent of the values stored in its six-word descriptor. -/
structure SelectorTileProductGeometry (w : ℕ) (desc left right output len : ℕ) : Prop where
  descLower : 8 ≤ desc
  leftLower : 8 ≤ left
  rightLower : 8 ≤ right
  outputLower : 8 ≤ output
  leftWord : (left:ℤ)+len < (2:ℤ)^(w-1)
  rightWord : (right:ℤ)+len < (2:ℤ)^(w-1)
  outputWord : (output:ℤ)+len < (2:ℤ)^(w-1)
  leftApart : left+len ≤ output ∨ output+len ≤ left
  rightApart : right+len ≤ output ∨ output+len ≤ right

theorem SelectorTileProductGeometry.ready {w desc left right output len : ℕ}
    {m : ℤ → BitVec w} (g : SelectorTileProductGeometry w desc left right output len)
    (hw : 0 < w) (h : SelectorMetadataLoaded m desc (selectorProductDescriptorWords left right output len)) :
    SelectorTileProductReady m desc left right output len := by
  have hcell (i : Fin 6) := h (i.cast (by simp))
  have hj : (m ((desc:ℤ)+5)).toInt < 0 := by
    have he : m ((desc:ℤ)+5) = BitVec.ofInt w (-1) := hcell 5
    have hp : (0:ℤ) < (2:ℤ)^(w-1) := by positivity
    rw [he,BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]
    decide
  refine ⟨by exact_mod_cast g.descLower,?_,hcell 1,hcell 2,hcell 3,hcell 4,hj,g.leftLower,g.rightLower,
    g.outputLower,g.leftWord,g.rightWord,g.outputWord,g.leftApart,g.rightApart⟩
  simpa [selectorProductDescriptorWords] using hcell 0


/-- The pointwise array interpreted as the input of the output transform. -/
def selectorTileProductInput {w r a b : ℕ}
    {cL : SelectorGeneratorConfig w r a} {cR : SelectorGeneratorConfig w r b}
    (pL : SelectorTilePhase cL) (pR : SelectorTilePhase cR)
    (weightL : Fin r → Fin a → ℤ) (weightR : Fin r → Fin b → ℤ)
    (inL inR : ℕ → ℤ) (depth : cR.depth = cL.depth) (base : ℕ) (x : ℕ) : ℤ :=
  if h : x-base < r^cL.depth then
    let i : Fin (r^cL.depth) := ⟨x-base,h⟩
    let ir := Fin.cast (congrArg (fun n : ℕ => r^n) depth.symm) i
    pL.valueAt weightL inL i * pR.valueAt weightR inR ir
  else 0

theorem selectorTileProductInput_at {w r a b : ℕ}
    {cL : SelectorGeneratorConfig w r a} {cR : SelectorGeneratorConfig w r b}
    (pL : SelectorTilePhase cL) (pR : SelectorTilePhase cR)
    (weightL : Fin r → Fin a → ℤ) (weightR : Fin r → Fin b → ℤ)
    (inL inR : ℕ → ℤ) (depth : cR.depth = cL.depth) (base : ℕ) (i : Fin (r^cL.depth)) :
    selectorTileProductInput pL pR weightL weightR inL inR depth base (base+i.val) =
      pL.valueAt weightL inL i *
        pR.valueAt weightR inR (Fin.cast (congrArg (fun n : ℕ => r^n) depth.symm) i) := by
  unfold selectorTileProductInput
  simp only [Nat.add_sub_cancel_left,dif_pos i.isLt]

/-- Placement conditions for one tile. Earlier phases preserve a shared
static interval. The right transform also preserves the left rank array. -/
structure SelectorRectangularTileLayout {w r a b d : ℕ}
    {cL : SelectorGeneratorConfig w r a} {cR : SelectorGeneratorConfig w r b}
    {cO : SelectorGeneratorConfig w d r}
    (pL : SelectorTilePhase cL) (pR : SelectorTilePhase cR) (pO : SelectorTilePhase cO) where
  staticLow : ℕ
  staticHigh : ℕ
  productDesc : ℕ
  productArray : ℕ
  sameDepth : cR.depth = cL.depth
  leftProtects : SelectorTileProtectedInterval pL staticLow staticHigh
  rightProtects : SelectorTileProtectedInterval pR staticLow staticHigh
  leftRankProtected : SelectorTileProtectedInterval pR pL.outputStart (pL.outputStart+r^cL.depth)
  rightStatic : pR.StaticTablesSpan staticLow staticHigh
  rightPointer : pL.Protected pR.pointer
  outputStatic : pO.StaticTablesSpan staticLow staticHigh
  outputPointerLeft : pL.Protected pO.pointer
  outputPointerRight : pR.Protected pO.pointer
  outputPointerAway : pO.pointer < productArray ∨ productArray+r^cL.depth ≤ pO.pointer
  rightInput : ∀ x, pR.footprint.readable x → staticLow ≤ x ∧ x < staticHigh
  productDescLeft : ∀ j < 6, pL.Protected (productDesc+j)
  productDescRight : ∀ j < 6, pR.Protected (productDesc+j)
  productApartStatic : staticHigh ≤ productArray ∨ productArray+r^cL.depth ≤ staticLow
  outputInputLow : pO.footprint.inputLo = productArray
  outputInputHigh : pO.footprint.inputHi = productArray+r^cL.depth
  productGeometry : SelectorTileProductGeometry w productDesc pL.outputStart pR.outputStart productArray (r^cL.depth)

theorem selectorRectangularTileCore_layout_continue {w i k j r : ℕ}
    {cL : SelectorGeneratorConfig w r (i*k)} {cR : SelectorGeneratorConfig w r (k*j)}
    {cO : SelectorGeneratorConfig w (i*j) r}
    (pL : SelectorTilePhase cL) (pR : SelectorTilePhase cR) (pO : SelectorTilePhase cO)
    (layout : SelectorRectangularTileLayout pL pR pO)
    (f : RectangularBilinearFormula ℤ (Fin i) (Fin k) (Fin j) (Fin r))
    (inputL inputR : ℕ → ℤ)
    (before after : List EndStatement.Instr) (m : ℤ → BitVec w) (t : ℕ)
    (hLeft : pL.StaticReady (fun t p => f.leftWeight t (finProdFinEquiv.symm p)) m)
    (hInputL : pL.InputReady inputL m)
    (hRight : pR.StaticReady (fun t p => f.rightWeight t (finProdFinEquiv.symm p)) m)
    (hInputR : pR.InputReady inputR m)
    (hOutput : pO.StaticReady (fun p t => f.outputWeight (finProdFinEquiv.symm p) t) m)
    (hProductDesc : SelectorMetadataLoaded m layout.productDesc
      (selectorProductDescriptorWords pL.outputStart pR.outputStart layout.productArray (r^cL.depth))) :
    let weightL := fun t p => f.leftWeight t (finProdFinEquiv.symm p)
    let weightR := fun t p => f.rightWeight t (finProdFinEquiv.symm p)
    let weightO := fun p t => f.outputWeight (finProdFinEquiv.symm p) t
    let inputO := selectorTileProductInput pL pR weightL weightR inputL inputR layout.sameDepth layout.productArray
    let dispatch : SelectorTileDispatch := ⟨pL.pointer,pR.pointer,layout.productDesc,pO.pointer⟩
    let P := before ++ selectorRectangularTileCore before.length dispatch ++ after
    let fuel := pL.fuel weightL+pR.fuel weightR+(10*r^cL.depth+9)+pO.fuel weightO
    ∃ out, EndStatement.exec P (t+fuel) before.length m =
        EndStatement.exec P t (before.length+906) out ∧
      pO.OutputReady weightO inputO out ∧
      (∀ x : ℕ, pL.Protected x → pR.Protected x → pO.Protected x →
        (x < layout.productArray ∨ layout.productArray+r^cL.depth ≤ x) → out x = m x) ∧
      (∀ x : ℤ, x < 0 → out x = m x) ∧
      (∀ x : ℕ, pL.ProtectedSuffix x → pR.ProtectedSuffix x → pO.ProtectedSuffix x →
        layout.productArray+r^cL.depth ≤ x → out x = m x) := by
  let weightL := fun t p => f.leftWeight t (finProdFinEquiv.symm p)
  let weightR := fun t p => f.rightWeight t (finProdFinEquiv.symm p)
  let inputO := selectorTileProductInput pL pR weightL weightR inputL inputR layout.sameDepth layout.productArray
  refine selectorRectangularTileCore_continue pL pR pO f inputL inputR inputO before after m t
    layout.productDesc pL.outputStart pR.outputStart layout.productArray (r^cL.depth) hLeft hInputL ?_ ?_ ?_
  · intro mL frame
    have preserve (x : ℕ) (hl : layout.staticLow ≤ x) (hh : x < layout.staticHigh) : mL x = m x :=
      frame x (layout.leftProtects.protect hl hh)
    exact ⟨hRight.transportTables layout.rightStatic (frame _ layout.rightPointer) preserve,
      fun x hx => (preserve x (layout.rightInput x hx).1 (layout.rightInput x hx).2).trans (hInputR x hx)⟩
  · intro mL mR hL frameL hR frameR
    have preserve (x : ℕ) (hl : layout.staticLow ≤ x) (hh : x < layout.staticHigh) : mR x = m x :=
      (frameR x (layout.rightProtects.protect hl hh)).trans (frameL x (layout.leftProtects.protect hl hh))
    have hdesc : SelectorMetadataLoaded mR layout.productDesc
        (selectorProductDescriptorWords pL.outputStart pR.outputStart layout.productArray (r^cL.depth)) := by
      intro j
      have hj : j.val < 6 := by simpa only [selectorProductDescriptorWords_length] using j.isLt
      have hf : mR ((layout.productDesc:ℤ)+j.val) = m ((layout.productDesc:ℤ)+j.val) := by
        rw [← Nat.cast_add]
        exact (frameR _ (layout.productDescRight j.val hj)).trans
          (frameL _ (layout.productDescLeft j.val hj))
      exact hf.trans (hProductDesc j)
    refine ⟨layout.productGeometry.ready (by have h := cL.wordWidth; omega) hdesc,?_,
      hOutput.transportTables layout.outputStatic
        ((frameR _ layout.outputPointerRight).trans (frameL _ layout.outputPointerLeft)) preserve⟩
    intro i hi
    let index : Fin (r^cL.depth) := ⟨i,hi⟩
    have hLeftLane (j : Fin (r^cL.depth)) : pR.Protected (pL.outputStart+j.val) :=
      layout.leftRankProtected.protect (by omega) (by have h := j.isLt; omega)
    have he := selectorTileProductValues pL pR weightL weightR inputL inputR mL mR
      layout.sameDepth hL hR frameR hLeftLane index
    rw [show inputO (layout.productArray+i) =
      pL.valueAt weightL inputL index *
        pR.valueAt weightR inputR (Fin.cast (congrArg (fun n : ℕ => r^n) layout.sameDepth.symm) index)
      from selectorTileProductInput_at pL pR weightL weightR inputL inputR layout.sameDepth layout.productArray index]
    exact he
  · intro mR mP hstatic hproducts hframe
    have preserve (x : ℕ) (hl : layout.staticLow ≤ x) (hh : x < layout.staticHigh) : mP x = mR x := by
      have hlo := layout.leftProtects.lower
      have hp : (8:ℤ) ≤ x := by exact_mod_cast (show 8 ≤ x by omega)
      have h := layout.productApartStatic
      have hx : x < layout.productArray ∨ layout.productArray+r^cL.depth ≤ x := by omega
      exact hframe x hp (hx.imp (by exact_mod_cast ·) (by push_cast; exact_mod_cast ·))
    have hptr : mP pO.pointer = mR pO.pointer :=
      hframe _ (by have h := pO.pointerLower; omega)
        (layout.outputPointerAway.imp (by exact_mod_cast ·) (by push_cast; exact_mod_cast ·))
    refine ⟨hstatic.transportTables layout.outputStatic hptr preserve,?_⟩
    intro x hx
    change pO.footprint.inputLo ≤ x ∧ x < pO.footprint.inputHi at hx
    rw [layout.outputInputLow,layout.outputInputHigh] at hx
    let i := x-layout.productArray
    have hi : i < r^cL.depth := by dsimp [i]; omega
    have he : layout.productArray+i = x := by dsimp [i]; omega
    have he' := hproducts i hi
    rwa [← Nat.cast_add,he] at he'

end APSPResearch

end

/-! ### merged from `SelectorTileArena` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- Adjacent, statically sized ranges for one rectangular tensor-power tile. -/
structure SelectorTileArena where
  start : ℕ
  rows : ℕ
  inner : ℕ
  cols : ℕ
  rank : ℕ
  depth : ℕ

namespace SelectorTileArena

def leftWidth (p : SelectorTileArena) := p.rows*p.inner
def rightWidth (p : SelectorTileArena) := p.inner*p.cols
def outWidth (p : SelectorTileArena) := p.rows*p.cols
def zero (p : SelectorTileArena) := p.start
def temp (p : SelectorTileArena) := p.start+1
def leftCoef (p : SelectorTileArena) := p.start+2
def rightCoef (p : SelectorTileArena) := p.leftCoef+p.rank*p.leftWidth
def outCoef (p : SelectorTileArena) := p.rightCoef+p.rank*p.rightWidth
def metadata (p : SelectorTileArena) : SelectorTileMetadataLayout := ⟨p.outCoef+p.outWidth*p.rank⟩
def leftInput (p : SelectorTileArena) := p.metadata.limit
def rightInput (p : SelectorTileArena) := p.leftInput+p.leftWidth^p.depth
def leftWork (p : SelectorTileArena) := p.rightInput+p.rightWidth^p.depth
def rightWork (p : SelectorTileArena) := p.leftWork+selectorTraceSpace p.rank p.leftWidth p.depth
def products (p : SelectorTileArena) := p.rightWork+selectorTraceSpace p.rank p.rightWidth p.depth
def outputWork (p : SelectorTileArena) := p.products+p.rank^p.depth
def power (p : SelectorTileArena) := p.outputWork+selectorTraceSpace p.outWidth p.rank p.depth
def space (p : SelectorTileArena) := p.power+p.depth
def offset (p : SelectorTileArena) := p.space+p.depth
def stack (p : SelectorTileArena) := p.offset+p.depth
def records (p : SelectorTileArena) := p.stack+6*(2*p.depth+1)
def reserve (p : SelectorTileArena) (a b : ℕ) := 6*(1+2*b)*SelectorBuildTask.visitFuel a b p.depth

/-- The three phases share the stack and records. The reserve sum bounds
the largest phase reserve. -/
def endAddress (p : SelectorTileArena) : ℕ :=
  p.records+(p.reserve p.rank p.leftWidth+p.reserve p.rank p.rightWidth+p.reserve p.outWidth p.rank)+
    (p.leftWidth+p.rightWidth+p.outWidth+p.rank)

structure Fits (p : SelectorTileArena) (w : ℕ) : Prop where
  width : 3 ≤ w
  low : 46 ≤ p.start
  rows : 0 < p.rows
  inner : 0 < p.inner
  cols : 0 < p.cols
  rank : 0 < p.rank
  top : (p.endAddress:ℤ) < (2:ℤ)^(w-1)

private theorem chain (p : SelectorTileArena) :
    p.start ≤ p.leftCoef ∧ p.leftCoef ≤ p.rightCoef ∧ p.rightCoef ≤ p.outCoef ∧
    p.outCoef ≤ p.metadata.start ∧ p.metadata.start ≤ p.leftInput ∧
    p.leftInput ≤ p.rightInput ∧ p.rightInput ≤ p.leftWork ∧ p.leftWork ≤ p.rightWork ∧
    p.rightWork ≤ p.products ∧ p.products ≤ p.outputWork ∧ p.outputWork ≤ p.power ∧
    p.power ≤ p.space ∧ p.space ≤ p.offset ∧ p.offset ≤ p.stack ∧ p.stack ≤ p.records ∧
    p.records ≤ p.endAddress := by
  simp [leftCoef,rightCoef,outCoef,metadata,leftInput,SelectorTileMetadataLayout.limit,
    rightInput,leftWork,rightWork,products,outputWork,power,space,offset,stack,records,endAddress]
  omega

theorem start_le_endAddress (p : SelectorTileArena) : p.start ≤ p.endAddress := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := p.chain
  omega

private theorem power_le_traceSpace (a b n : ℕ) : a^n ≤ selectorTraceSpace a b n := by
  cases n <;> simp [selectorTraceSpace]

private theorem outputEnd (a b n base : ℕ) :
    base+selectorTraceOffset a b n+a^n = base+selectorTraceSpace a b n := by
  cases n <;> simp [selectorTraceSpace,selectorTraceOffset,Nat.add_assoc]


private theorem tableAddress {w : ℕ} {p : SelectorTileArena} (h : p.Fits w)
    {t n : ℕ} (hlo : p.start ≤ t) (hhi : t+p.depth ≤ p.stack) (hn : n < p.depth) :
    (44:ℤ) ≤ (t:ℤ)+n ∧ (t:ℤ)+n < p.stack := by
  have h := h.low
  exact ⟨by exact_mod_cast (show 44 ≤ t+n by omega),
    by exact_mod_cast (show t+n < p.stack by omega)⟩

private def config {w : ℕ} (p : SelectorTileArena) (h : p.Fits w) (a b coeff : ℕ)
    (ha : 0 < a) (hb : b ≤ p.endAddress) (hpow : a^p.depth ≤ p.endAddress) :
    SelectorGeneratorConfig w a b := by
  have hh := p.chain
  have hlow := h.low
  have htop := h.top
  have hdepth : p.depth ≤ p.endAddress := by
    have hs : p.depth ≤ p.space := by simp [space]
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,h₁₃,h₁₄,h₁₅,h₁₆⟩ := hh
    omega
  have hstartPower : p.start ≤ p.power := by
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,_,_,_,_,_⟩ := hh
    omega
  have hsOrd : p.power ≤ p.space ∧ p.space ≤ p.offset ∧ p.offset ≤ p.stack := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,h₁₂,h₁₃,h₁₄,_,_⟩ := hh
    exact ⟨h₁₂,h₁₃,h₁₄⟩
  have h₁₂ := hsOrd.1
  have h₁₃ := hsOrd.2.1
  have h₁₄ := hsOrd.2.2
  refine ⟨p.depth,p.stack,p.records,p.temp,p.zero,coeff,p.power,p.space,p.offset,h.width,ha,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have hh : (b:ℤ) ≤ p.endAddress := by exact_mod_cast hb
    omega
  · have hh : ((a^p.depth:ℕ):ℤ) ≤ p.endAddress := by exact_mod_cast hpow
    exact hh.trans htop.le
  · have hh : (p.depth:ℤ) ≤ p.endAddress := by exact_mod_cast hdepth
    omega
  · exact_mod_cast (show 44 ≤ p.stack by omega)
  · simp [records,Nat.cast_add,Nat.cast_mul]
  · exact fun n hn => tableAddress h (by omega) (show p.space ≤ p.stack by omega) hn
  · exact fun n hn => tableAddress h (by omega) (show p.offset ≤ p.stack by omega) hn
  · exact fun n hn => tableAddress h (by omega) (show p.stack ≤ p.stack by rfl) hn

def leftConfig {w : ℕ} (p : SelectorTileArena) (h : p.Fits w) : SelectorGeneratorConfig w p.rank p.leftWidth :=
  p.config h _ _ p.leftCoef h.rank
    (by unfold endAddress; omega)
    (by have h₁ := power_le_traceSpace p.rank p.leftWidth p.depth
        have h₂ : selectorTraceSpace p.rank p.leftWidth p.depth ≤ p.rightWork := by simp [rightWork]
        obtain ⟨_,_,_,_,_,_,_,_,h₉,h₁₀,h₁₁,h₁₂,h₁₃,h₁₄,h₁₅,h₁₆⟩ := p.chain
        omega)

def rightConfig {w : ℕ} (p : SelectorTileArena) (h : p.Fits w) : SelectorGeneratorConfig w p.rank p.rightWidth :=
  p.config h _ _ p.rightCoef h.rank
    (by unfold endAddress; omega)
    (by have h₁ := power_le_traceSpace p.rank p.rightWidth p.depth
        have h₂ : selectorTraceSpace p.rank p.rightWidth p.depth ≤ p.products := by simp [products]
        obtain ⟨_,_,_,_,_,_,_,_,_,h₁₀,h₁₁,h₁₂,h₁₃,h₁₄,h₁₅,h₁₆⟩ := p.chain
        omega)

def outputConfig {w : ℕ} (p : SelectorTileArena) (h : p.Fits w) : SelectorGeneratorConfig w p.outWidth p.rank :=
  p.config h _ _ p.outCoef (Nat.mul_pos h.rows h.cols)
    (by unfold endAddress; omega)
    (by have h₁ := power_le_traceSpace p.outWidth p.rank p.depth
        have h₂ : selectorTraceSpace p.outWidth p.rank p.depth ≤ p.power := by simp [power]
        obtain ⟨_,_,_,_,_,_,_,_,_,_,_,h₁₂,h₁₃,h₁₄,h₁₅,h₁₆⟩ := p.chain
        omega)

private theorem beforePowerData {w : ℕ} {p : SelectorTileArena} {h : p.Fits w}
    {a b coef : ℕ} {aPos : 0 < a} {bFit : b ≤ p.endAddress} {aFit : a^p.depth ≤ p.endAddress}
    {x : ℕ} (hl : p.leftCoef ≤ x) (hh : x < p.power) :
    SelectorTransformDataCell (p.config h a b coef aPos bFit aFit) x := by
  have hlow := h.low
  obtain ⟨h₁,_,_,_,_,_,_,_,_,_,_,h₁₂,h₁₃,h₁₄,_,_⟩ := p.chain
  have hzero : p.start < p.leftCoef := by simp [leftCoef]
  change (46:ℤ) ≤ x ∧ (x:ℤ) < p.stack ∧ ((x:ℤ) < p.power ∨ (p.offset:ℤ)+p.depth ≤ x) ∧ (x:ℤ) ≠ p.start
  exact ⟨by exact_mod_cast (show 46 ≤ x by omega),by exact_mod_cast (show x < p.stack by omega),
    Or.inl (by exact_mod_cast hh),by exact_mod_cast (show x ≠ p.start by omega)⟩

private theorem pairs_lt {a b : ℕ} (i : Fin a) (j : Fin b) : i.val*b+j.val < a*b := by
  have hi : i.val+1 ≤ a := i.isLt
  have hh := Nat.mul_le_mul_right b hi
  rw [Nat.add_mul,one_mul] at hh
  have hj := j.isLt
  omega

private theorem selectorSpanEnd (b n x : ℕ) (hb : 0 < b) :
    selectorInputLimit b n x 1 < x+b^n := by
  have h : 0 < b^n := Nat.pow_pos hb
  simp only [selectorInputLimit,one_mul]
  omega


private def makePhase {w : ℕ} (p : SelectorTileArena) (h : p.Fits w)
    (a b coef input work ptr : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hB : b ≤ p.endAddress) (hA : a^p.depth ≤ p.endAddress)
    (hReserve : p.records+p.reserve a b ≤ p.endAddress)
    (hInLo : p.leftCoef ≤ input) (hInEnd : input+b^p.depth ≤ work)
    (hWorkEnd : work+selectorTraceSpace a b p.depth ≤ p.power)
    (hCoefLo : p.leftCoef ≤ coef) (hCoefEnd : coef+a*b ≤ work)
    (hPtrLo : p.leftCoef ≤ ptr) (hDescEnd : ptr+15 ≤ p.power) :
    SelectorTilePhase (p.config h a b coef ha hB hA) := by
  let c := p.config h a b coef ha hB hA
  have hlow := h.low
  have htop := h.top
  have hchain := p.chain
  have hPowerRec : p.power ≤ p.records := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,h₁₂,h₁₃,h₁₄,h₁₅,_⟩ := hchain
    omega
  have hWorkLo : p.leftCoef ≤ work := by omega
  have hTemp : c.temp < (work:ℤ) := by
    change (p.temp:ℤ) < work
    exact_mod_cast (show p.temp < work from (show p.temp < p.leftCoef by simp [temp,leftCoef]).trans_le hWorkLo)
  have hZero : c.zero < (work:ℤ) := by
    change (p.zero:ℤ) < work
    exact_mod_cast (show p.zero < work from (show p.zero < p.leftCoef by simp [zero,leftCoef]).trans_le hWorkLo)
  have hWorkRec : ((work+selectorTraceSpace a b p.depth:ℕ):ℤ) ≤ c.records := by
    change ((work+selectorTraceSpace a b p.depth:ℕ):ℤ) ≤ p.records
    exact_mod_cast hWorkEnd.trans hPowerRec
  have hrecReserve : ((p.records+p.reserve a b:ℕ):ℤ) < (2:ℤ)^(w-1) := by
    exact (show ((p.records+p.reserve a b:ℕ):ℤ) ≤ p.endAddress by exact_mod_cast hReserve).trans_lt htop
  refine {
    table := ⟨?_,?_,?_,?_⟩
    footprint := {
      inputLo := input
      inputHi := input+b^p.depth
      workLo := work
      workHi := work+selectorTraceSpace a b p.depth
      workLow := ?_
      workEnd := hWorkRec
      temporaryLow := ?_
      temporaryEnd := ?_
      temporaryOutside := fun h => (not_le.mpr hTemp) h.1
      zeroOutside := ?_
      inputOutside := ?_
      coefficientOutside := ?_
      inputCells := ?_
      coefficientCells := ?_ }
    base := work
    inputBase := input
    stride := 1
    pointer := ptr
    descriptor := ptr+1
    pointerLower := ?_
    descriptorLower := ?_
    descriptorUpper := ?_
    reserve := ?_
    zero := ?_
    work := ⟨le_rfl,le_rfl⟩
    input := ⟨le_rfl,selectorSpanEnd b p.depth input hb⟩
  }
  · change (46:ℤ) ≤ p.power
    exact_mod_cast (show 46 ≤ p.power by unfold leftCoef at hWorkLo; omega)
  · change (p.power:ℤ)+p.depth ≤ p.space
    simp [space]
  · change (p.space:ℤ)+p.depth ≤ p.offset
    simp [offset]
  · change (p.offset:ℤ)+p.depth ≤ p.stack
    simp [stack]
  · unfold leftCoef at hWorkLo
    omega
  · change (12:ℤ) ≤ p.temp
    exact_mod_cast (show 12 ≤ p.temp by simp [temp]; omega)
  · have hh : (work:ℤ) ≤ (work+selectorTraceSpace a b p.depth:ℕ) := by
      exact_mod_cast Nat.le_add_right work (selectorTraceSpace a b p.depth)
    exact hTemp.trans_le (hh.trans hWorkRec)
  · intro hz
    rcases hz with hz|hz
    · change (p.zero:ℤ) = p.temp at hz
      simp [zero,temp] at hz
    · exact (not_le.mpr hZero) hz.1
  · intro x hx hs
    have h₁ : p.leftCoef ≤ x := hInLo.trans hx.1
    have h₂ : x < work := hx.2.trans_le hInEnd
    rcases hs with hs|hs
    · change (x:ℤ) = p.temp at hs
      have hh : (p.leftCoef:ℤ) ≤ x := by exact_mod_cast h₁
      simp [leftCoef,temp] at hh hs
      omega
    · exact (not_le.mpr (show (x:ℤ) < work by exact_mod_cast h₂)) hs.1
  · intro i j hmem
    let x := coef+i.val*b+j.val
    have h₁ : p.leftCoef ≤ x := by dsimp [x]; omega
    have h₂ : x < work := by have hf := pairs_lt i j; dsimp [x]; omega
    have hx : c.coefficient+i.val*b+j.val = (x:ℤ) := by
      change (coef:ℤ)+i.val*b+j.val = (x:ℤ)
      simp [x]
    rw [hx] at hmem
    rcases hmem with he|he
    · change (x:ℤ) = p.temp at he
      have h' : (p.leftCoef:ℤ) ≤ x := by exact_mod_cast h₁
      simp [leftCoef,temp] at h' he
      omega
    · exact (not_le.mpr (show (x:ℤ) < work by exact_mod_cast h₂)) he.1
  · intro i hi
    have hlo : p.leftCoef ≤ i := hInLo.trans hi.1
    have hhi : i < p.power := by
      have h := hi.2
      omega
    exact beforePowerData hlo hhi
  · intro i j
    let x := coef+i.val*b+j.val
    have h₁ : p.leftCoef ≤ x := by dsimp [x]; omega
    have h₂ : x < p.power := by have ht := pairs_lt i j; dsimp [x]; omega
    have hx : c.coefficient+i.val*b+j.val = (x:ℤ) := by
      change (coef:ℤ)+i.val*b+j.val = (x:ℤ)
      simp [x]
    rw [hx]
    exact beforePowerData h₁ h₂
  · unfold leftCoef at hPtrLo
    omega
  · unfold leftCoef at hPtrLo
    omega
  · have he : ((ptr+1:ℕ):ℤ)+14 = ((ptr+15:ℕ):ℤ) := by push_cast; ring
    rw [he]
    exact (show ((ptr+15:ℕ):ℤ) ≤ p.records by exact_mod_cast hDescEnd.trans hPowerRec).trans_lt
      ((show (p.records:ℤ) ≤ p.endAddress by exact_mod_cast hchain.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2).trans_lt htop)
  · change (p.records:ℤ)+6*(1+2*(b:ℤ))*SelectorBuildTask.visitFuel a b p.depth < _
    simpa [reserve,Nat.cast_add,Nat.cast_mul] using hrecReserve
  · change (46:ℤ) ≤ p.start ∧ (p.start:ℤ) < p.power
    exact ⟨by exact_mod_cast hlow,by exact_mod_cast (show p.start < p.power by unfold leftCoef at hWorkLo; omega)⟩


private theorem leftPowBound (p : SelectorTileArena) : p.rank^p.depth ≤ p.endAddress := by
  have h₁ := power_le_traceSpace p.rank p.leftWidth p.depth
  have h₂ : selectorTraceSpace p.rank p.leftWidth p.depth ≤ p.rightWork := by simp [rightWork]
  obtain ⟨_,_,_,_,_,_,_,_,h₉,h₁₀,h₁₁,h₁₂,h₁₃,h₁₄,h₁₅,h₁₆⟩ := p.chain
  omega

private theorem outPowBound (p : SelectorTileArena) : p.outWidth^p.depth ≤ p.endAddress := by
  have h₁ := power_le_traceSpace p.outWidth p.rank p.depth
  have h₂ : selectorTraceSpace p.outWidth p.rank p.depth ≤ p.power := by simp [power]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,h₁₂,h₁₃,h₁₄,h₁₅,h₁₆⟩ := p.chain
  omega

def leftPhase {w : ℕ} (p : SelectorTileArena) (h : p.Fits w) : SelectorTilePhase (p.leftConfig h) := by
  have hChain := p.chain
  have h₁ := hChain.1
  have h₂ := hChain.2.1
  have h₃ := hChain.2.2.1
  have h₄ := hChain.2.2.2.1
  have h₅ := hChain.2.2.2.2.1
  have h₆ := hChain.2.2.2.2.2.1
  have h₇ := hChain.2.2.2.2.2.2.1
  have h₈ := hChain.2.2.2.2.2.2.2.1
  have h₉ := hChain.2.2.2.2.2.2.2.2.1
  have h₁₀ := hChain.2.2.2.2.2.2.2.2.2.1
  have h₁₁ := hChain.2.2.2.2.2.2.2.2.2.2.1
  have h₁₂ := hChain.2.2.2.2.2.2.2.2.2.2.2.1
  have h₁₃ := hChain.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h₁₄ := hChain.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h₁₅ := hChain.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h₁₆ := hChain.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine p.makePhase h p.rank p.leftWidth p.leftCoef p.leftInput p.leftWork p.metadata.leftPointer
    h.rank (Nat.mul_pos h.rows h.inner) (by unfold endAddress; omega) p.leftPowBound
    (by unfold endAddress; omega) (by omega) ?_ ?_ (by rfl) ?_ ?_ ?_
  · exact h₇
  · change p.rightWork ≤ p.power
    omega
  · change p.rightCoef ≤ p.leftWork
    omega
  · change p.leftCoef ≤ p.metadata.start
    omega
  · have he : p.leftInput = p.metadata.start+51 := rfl
    change p.metadata.start+15 ≤ p.power
    omega

def rightPhase {w : ℕ} (p : SelectorTileArena) (h : p.Fits w) : SelectorTilePhase (p.rightConfig h) := by
  have hChain := p.chain
  have h₁ := hChain.1
  have h₂ := hChain.2.1
  have h₃ := hChain.2.2.1
  have h₄ := hChain.2.2.2.1
  have h₅ := hChain.2.2.2.2.1
  have h₆ := hChain.2.2.2.2.2.1
  have h₇ := hChain.2.2.2.2.2.2.1
  have h₈ := hChain.2.2.2.2.2.2.2.1
  have h₉ := hChain.2.2.2.2.2.2.2.2.1
  have h₁₀ := hChain.2.2.2.2.2.2.2.2.2.1
  have h₁₁ := hChain.2.2.2.2.2.2.2.2.2.2.1
  have h₁₂ := hChain.2.2.2.2.2.2.2.2.2.2.2.1
  have h₁₃ := hChain.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h₁₄ := hChain.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h₁₅ := hChain.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h₁₆ := hChain.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine p.makePhase h p.rank p.rightWidth p.rightCoef p.rightInput p.rightWork p.metadata.rightPointer
    h.rank (Nat.mul_pos h.inner h.cols) (by unfold endAddress; omega) p.leftPowBound
    (by unfold endAddress; omega) (by omega) ?_ ?_ h₂ ?_ ?_ ?_
  · change p.leftWork ≤ p.rightWork
    exact h₈
  · change p.products ≤ p.power
    omega
  · change p.outCoef ≤ p.rightWork
    omega
  · change p.leftCoef ≤ p.metadata.start+15
    omega
  · have he : p.leftInput = p.metadata.start+51 := rfl
    change p.metadata.start+15+15 ≤ p.power
    omega

def outputPhase {w : ℕ} (p : SelectorTileArena) (h : p.Fits w) : SelectorTilePhase (p.outputConfig h) := by
  have hChain := p.chain
  have h₁ := hChain.1
  have h₂ := hChain.2.1
  have h₃ := hChain.2.2.1
  have h₄ := hChain.2.2.2.1
  have h₅ := hChain.2.2.2.2.1
  have h₆ := hChain.2.2.2.2.2.1
  have h₇ := hChain.2.2.2.2.2.2.1
  have h₈ := hChain.2.2.2.2.2.2.2.1
  have h₉ := hChain.2.2.2.2.2.2.2.2.1
  have h₁₀ := hChain.2.2.2.2.2.2.2.2.2.1
  have h₁₁ := hChain.2.2.2.2.2.2.2.2.2.2.1
  have h₁₂ := hChain.2.2.2.2.2.2.2.2.2.2.2.1
  have h₁₃ := hChain.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h₁₄ := hChain.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h₁₅ := hChain.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h₁₆ := hChain.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine p.makePhase h p.outWidth p.rank p.outCoef p.products p.outputWork p.metadata.outputPointer
    (Nat.mul_pos h.rows h.cols) h.rank (by unfold endAddress; omega) p.outPowBound
    (by unfold endAddress; omega) (by omega) (by rfl) (by rfl) (by omega) ?_ ?_ ?_
  · change p.metadata.start ≤ p.outputWork
    omega
  · change p.leftCoef ≤ p.metadata.start+36
    omega
  · have he : p.leftInput = p.metadata.start+51 := rfl
    change p.metadata.start+36+15 ≤ p.power
    omega

/-- The arithmetic arena satisfies the cross-phase memory requirements. -/
def layout {w : ℕ} (p : SelectorTileArena) (h : p.Fits w) :
    SelectorRectangularTileLayout (p.leftPhase h) (p.rightPhase h) (p.outputPhase h) := by
  let pL := p.leftPhase h
  let pR := p.rightPhase h
  have hlow := h.low
  have htop := h.top
  have hChain := p.chain
  have h₁ := hChain.1
  have h₂ := hChain.2.1
  have h₃ := hChain.2.2.1
  have h₄ := hChain.2.2.2.1
  have h₅ := hChain.2.2.2.2.1
  have h₆ := hChain.2.2.2.2.2.1
  have h₇ := hChain.2.2.2.2.2.2.1
  have h₈ := hChain.2.2.2.2.2.2.2.1
  have h₉ := hChain.2.2.2.2.2.2.2.2.1
  have h₁₀ := hChain.2.2.2.2.2.2.2.2.2.1
  have h₁₁ := hChain.2.2.2.2.2.2.2.2.2.2.1
  have h₁₂ := hChain.2.2.2.2.2.2.2.2.2.2.2.1
  have h₁₃ := hChain.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h₁₄ := hChain.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h₁₅ := hChain.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h₁₆ := hChain.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hRecTop : (p.records:ℤ) < (2:ℤ)^(w-1) :=
    (show (p.records:ℤ) ≤ p.endAddress by exact_mod_cast h₁₆).trans_lt htop
  have hMeta : p.leftInput = p.metadata.start+51 := rfl
  have hZero : p.zero < p.leftCoef := by simp [zero,leftCoef]
  have hTemp : p.temp < p.leftCoef := by simp [temp,leftCoef]
  have hOutL : pL.outputStart+p.rank^p.depth = p.rightWork :=
    outputEnd p.rank p.leftWidth p.depth p.leftWork
  have hOutR : pR.outputStart+p.rank^p.depth = p.products :=
    outputEnd p.rank p.rightWidth p.depth p.rightWork
  have hOutL' : p.leftWork ≤ pL.outputStart := Nat.le_add_right _ _
  have hOutR' : p.rightWork ≤ pR.outputStart := Nat.le_add_right _ _
  have hSharedLo : 46 ≤ p.leftCoef := by omega
  have hSharedStack : (p.leftWork:ℤ) ≤ p.stack := by exact_mod_cast (show p.leftWork ≤ p.stack by omega)
  have hSharedTables : (p.leftWork:ℤ) ≤ p.power := by exact_mod_cast (show p.leftWork ≤ p.power by omega)
  have hSharedZero : (p.zero:ℤ) < p.leftCoef := by exact_mod_cast hZero
  have hSharedTemp : (p.temp:ℤ) < p.leftCoef := by exact_mod_cast hTemp
  have hLeftStatic : SelectorTileProtectedInterval pL p.leftCoef p.leftWork :=
    ⟨hSharedLo,hSharedStack,Or.inl hSharedTables,Or.inl hSharedZero,Or.inl hSharedTemp,Or.inl (by rfl)⟩
  have hRightStatic : SelectorTileProtectedInterval pR p.leftCoef p.leftWork :=
    ⟨hSharedLo,hSharedStack,Or.inl hSharedTables,Or.inl hSharedZero,Or.inl hSharedTemp,Or.inl h₈⟩
  have hRightPtr : p.leftCoef ≤ pR.pointer ∧ pR.pointer < p.leftWork := by
    change p.leftCoef ≤ p.metadata.start+15 ∧ p.metadata.start+15 < p.leftWork
    omega
  have hOutputPtr : p.leftCoef ≤ (p.outputPhase h).pointer ∧ (p.outputPhase h).pointer < p.leftWork := by
    change p.leftCoef ≤ p.metadata.start+36 ∧ p.metadata.start+36 < p.leftWork
    omega
  have hProdStatic (j : ℕ) (hj : j < 6) :
      p.leftCoef ≤ p.metadata.products+j ∧ p.metadata.products+j < p.leftWork := by
    change p.leftCoef ≤ p.metadata.start+30+j ∧ p.metadata.start+30+j < p.leftWork
    omega
  refine {
    staticLow := p.leftCoef
    staticHigh := p.leftWork
    productDesc := p.metadata.products
    productArray := p.products
    sameDepth := rfl
    leftProtects := ⟨hSharedLo,hSharedStack,Or.inl hSharedTables,Or.inl hSharedZero,
      Or.inl hSharedTemp,Or.inl (by rfl)⟩
    rightProtects := ⟨hSharedLo,hSharedStack,Or.inl hSharedTables,Or.inl hSharedZero,
      Or.inl hSharedTemp,Or.inl h₈⟩
    leftRankProtected := ⟨?_,?_,?_,?_,?_,?_⟩
    rightStatic := ⟨?_,?_⟩
    rightPointer := hLeftStatic.protect hRightPtr.1 hRightPtr.2
    outputStatic := ⟨?_,?_⟩
    outputPointerLeft := hLeftStatic.protect hOutputPtr.1 hOutputPtr.2
    outputPointerRight := hRightStatic.protect hOutputPtr.1 hOutputPtr.2
    outputPointerAway := Or.inl (by omega)
    rightInput := ?_
    productDescLeft := fun j hj => hLeftStatic.protect (hProdStatic j hj).1 (hProdStatic j hj).2
    productDescRight := fun j hj => hRightStatic.protect (hProdStatic j hj).1 (hProdStatic j hj).2
    productApartStatic := Or.inl (by omega)
    outputInputLow := rfl
    outputInputHigh := rfl
    productGeometry := ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  }
  · change 46 ≤ pL.outputStart
    exact hSharedLo.trans (by omega)
  · change ((pL.outputStart+p.rank^p.depth:ℕ):ℤ) ≤ p.stack
    rw [hOutL]
    exact_mod_cast (show p.rightWork ≤ p.stack by omega)
  · left
    change ((pL.outputStart+p.rank^p.depth:ℕ):ℤ) ≤ p.power
    rw [hOutL]
    exact_mod_cast (show p.rightWork ≤ p.power by omega)
  · left
    change (p.zero:ℤ) < pL.outputStart
    exact_mod_cast (show p.zero < pL.outputStart by omega)
  · left
    change (p.temp:ℤ) < pL.outputStart
    exact_mod_cast (show p.temp < pL.outputStart by omega)
  · exact Or.inl hOutL.le
  · change p.leftCoef ≤ p.metadata.start+16 ∧ p.metadata.start+16+14 ≤ p.leftWork
    omega
  · intro i j
    have h := pairs_lt i j
    have h' : p.rightCoef+i.val*p.rightWidth+j.val < p.outCoef := by
      unfold outCoef
      omega
    change (p.leftCoef:ℤ) ≤ (p.rightCoef:ℤ)+i.val*p.rightWidth+j.val ∧
      (p.rightCoef:ℤ)+i.val*p.rightWidth+j.val < p.leftWork
    exact ⟨by exact_mod_cast (show p.leftCoef ≤ p.rightCoef+i.val*p.rightWidth+j.val by omega),
      by exact_mod_cast (show p.rightCoef+i.val*p.rightWidth+j.val < p.leftWork by omega)⟩
  · change p.leftCoef ≤ p.metadata.start+37 ∧ p.metadata.start+37+14 ≤ p.leftWork
    omega
  · intro i j
    have h := pairs_lt i j
    have h' : p.outCoef+i.val*p.rank+j.val < p.metadata.start := by
      change p.outCoef+i.val*p.rank+j.val < p.outCoef+p.outWidth*p.rank
      omega
    change (p.leftCoef:ℤ) ≤ (p.outCoef:ℤ)+i.val*p.rank+j.val ∧
      (p.outCoef:ℤ)+i.val*p.rank+j.val < p.leftWork
    exact ⟨by exact_mod_cast (show p.leftCoef ≤ p.outCoef+i.val*p.rank+j.val by omega),
      by exact_mod_cast (show p.outCoef+i.val*p.rank+j.val < p.leftWork by omega)⟩
  · intro x hx
    change p.rightInput ≤ x ∧ x < p.leftWork at hx
    omega
  · change 8 ≤ p.metadata.start+30
    omega
  · change 8 ≤ pL.outputStart
    omega
  · change 8 ≤ pR.outputStart
    omega
  · omega
  · have h : (pL.outputStart:ℤ)+(p.rank^p.depth:ℕ) ≤ p.records := by
      exact_mod_cast (show pL.outputStart+p.rank^p.depth ≤ p.records by rw [hOutL]; omega)
    exact h.trans_lt hRecTop
  · have h : (pR.outputStart:ℤ)+(p.rank^p.depth:ℕ) ≤ p.records := by
      exact_mod_cast (show pR.outputStart+p.rank^p.depth ≤ p.records by rw [hOutR]; omega)
    exact h.trans_lt hRecTop
  · have h : (p.products:ℤ)+(p.rank^p.depth:ℕ) ≤ p.records := by
      exact_mod_cast (show p.outputWork ≤ p.records by omega)
    exact h.trans_lt hRecTop
  · exact Or.inl (hOutL.trans_le h₉)
  · exact Or.inl hOutR.le

def leftHeader {w : ℕ} (p : SelectorTileArena) (h : p.Fits w) : List ℤ :=
  (p.leftConfig h).descriptorWithPointer p.metadata.leftPointer p.leftWork p.leftInput 1

def rightHeader {w : ℕ} (p : SelectorTileArena) (h : p.Fits w) : List ℤ :=
  (p.rightConfig h).descriptorWithPointer p.metadata.rightPointer p.rightWork p.rightInput 1

def productsHeader {w : ℕ} (p : SelectorTileArena) (h : p.Fits w) : List ℤ :=
  selectorProductDescriptorWords (p.leftPhase h).outputStart (p.rightPhase h).outputStart p.products
    (p.rank^p.depth)

def outputHeader {w : ℕ} (p : SelectorTileArena) (h : p.Fits w) : List ℤ :=
  (p.outputConfig h).descriptorWithPointer p.metadata.outputPointer p.outputWork p.products 1

def packedMetadata {w : ℕ} (p : SelectorTileArena) (h : p.Fits w) : List ℤ :=
  p.leftHeader h ++ p.rightHeader h ++ p.productsHeader h ++ p.outputHeader h

theorem packedMetadata_length {w : ℕ} (p : SelectorTileArena) (h : p.Fits w) :
    (p.packedMetadata h).length = 51 := by
  simp [packedMetadata,leftHeader,rightHeader,productsHeader,outputHeader]

theorem packedMetadata_split {w : ℕ} (p : SelectorTileArena) (h : p.Fits w) (m : ℤ → BitVec w)
    (hload : SelectorMetadataLoaded m p.metadata.start (p.packedMetadata h)) :
    SelectorMetadataLoaded m p.metadata.leftPointer (p.leftHeader h) ∧
    SelectorMetadataLoaded m p.metadata.rightPointer (p.rightHeader h) ∧
    SelectorMetadataLoaded m p.metadata.products (p.productsHeader h) ∧
    SelectorMetadataLoaded m p.metadata.outputPointer (p.outputHeader h) := by
  obtain ⟨hl,ht⟩ := selectorMetadataLoaded_split m (p.metadata.start:ℤ) (p.leftHeader h)
    (p.rightHeader h ++ p.productsHeader h ++ p.outputHeader h) hload
  have hRight : SelectorMetadataLoaded m p.metadata.rightPointer
      (p.rightHeader h ++ p.productsHeader h ++ p.outputHeader h) := by
    simpa [leftHeader,SelectorTileMetadataLayout.rightPointer,Nat.cast_add] using ht
  obtain ⟨hr,ht'⟩ := selectorMetadataLoaded_split m (p.metadata.rightPointer:ℤ) (p.rightHeader h)
    (p.productsHeader h ++ p.outputHeader h) hRight
  have hProduct : SelectorMetadataLoaded m p.metadata.products
      (p.productsHeader h ++ p.outputHeader h) := by
    simpa [rightHeader,SelectorTileMetadataLayout.products,SelectorTileMetadataLayout.rightPointer,
      Nat.cast_add,add_assoc] using ht'
  obtain ⟨hp,ho⟩ := selectorMetadataLoaded_split m (p.metadata.products:ℤ) (p.productsHeader h)
    (p.outputHeader h) hProduct
  refine ⟨hl,hr,hp,?_⟩
  simpa [productsHeader,SelectorTileMetadataLayout.products,SelectorTileMetadataLayout.outputPointer,
    Nat.cast_add,add_assoc] using ho

/-- Initial tile state needs only the packed descriptor words and coefficient
data. The handoff invariant is obtained from the arena geometry. -/
theorem staticReady_of_packed {w : ℕ} (p : SelectorTileArena) (h : p.Fits w) (m : ℤ → BitVec w)
    (weightL : Fin p.rank → Fin p.leftWidth → ℤ)
    (weightR : Fin p.rank → Fin p.rightWidth → ℤ)
    (weightO : Fin p.outWidth → Fin p.rank → ℤ)
    (hload : SelectorMetadataLoaded m p.metadata.start (p.packedMetadata h))
    (hcoefL : ∀ i j, m ((p.leftCoef:ℤ)+i.val*p.leftWidth+j.val) = BitVec.ofInt w (weightL i j))
    (hcoefR : ∀ i j, m ((p.rightCoef:ℤ)+i.val*p.rightWidth+j.val) = BitVec.ofInt w (weightR i j))
    (hcoefO : ∀ i j, m ((p.outCoef:ℤ)+i.val*p.rank+j.val) = BitVec.ofInt w (weightO i j)) :
    (p.leftPhase h).StaticReady weightL m ∧ (p.rightPhase h).StaticReady weightR m ∧
    (p.outputPhase h).StaticReady weightO m ∧
    SelectorMetadataLoaded m (p.layout h).productDesc
      (selectorProductDescriptorWords (p.leftPhase h).outputStart (p.rightPhase h).outputStart
        (p.layout h).productArray (p.rank^(p.leftConfig h).depth)) := by
  obtain ⟨hl,hr,hp,ho⟩ := p.packedMetadata_split h m hload
  exact ⟨selectorTileStaticReady_of_metadata _ weightL m rfl hl hcoefL,
    selectorTileStaticReady_of_metadata _ weightR m rfl hr hcoefR,
    selectorTileStaticReady_of_metadata _ weightO m rfl ho hcoefO,hp⟩

/-- The caller can keep batch metadata immediately below the arena. -/
theorem protects_prefix {w : ℕ} (p : SelectorTileArena) (h : p.Fits w) {lo : ℕ}
    (hlo : 46 ≤ lo) :
    SelectorTileProtectedInterval (p.leftPhase h) lo p.start ∧
    SelectorTileProtectedInterval (p.rightPhase h) lo p.start ∧
    SelectorTileProtectedInterval (p.outputPhase h) lo p.start ∧ p.start ≤ p.products := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,_,_⟩ := p.chain
  have hp : p.start ≤ p.power := by omega
  have hs : p.start ≤ p.stack := by omega
  have htmp : p.start ≤ p.temp := by simp [temp]
  have hl : p.start ≤ p.leftWork := by omega
  have hr : p.start ≤ p.rightWork := by omega
  have ho : p.start ≤ p.outputWork := by omega
  have hstack : (p.start : ℤ) ≤ (p.stack : ℤ) := by exact_mod_cast hs
  have hpower : (p.start : ℤ) ≤ (p.power : ℤ) := by exact_mod_cast hp
  have htemp : (p.start : ℤ) ≤ (p.temp : ℤ) := by exact_mod_cast htmp
  refine ⟨⟨hlo,?_,?_,?_,?_,hl |> Or.inl⟩,
    ⟨hlo,?_,?_,?_,?_,hr |> Or.inl⟩,
    ⟨hlo,?_,?_,?_,?_,ho |> Or.inl⟩,by omega⟩
  all_goals first
    | exact hstack
    | exact Or.inl hpower
    | exact Or.inr (le_refl (p.start : ℤ))
    | exact Or.inr htemp

/-- Coefficients, packed metadata and both input arrays precede all three
transform workspaces and are preserved by the tile core. -/
theorem protects_input_prefix {w : ℕ} (p : SelectorTileArena) (h : p.Fits w)
    {x : ℕ} (hlo : p.leftCoef ≤ x) (hhi : x < p.leftWork) :
    (p.leftPhase h).Protected x ∧ (p.rightPhase h).Protected x ∧
      (p.outputPhase h).Protected x ∧ x < p.products := by
  obtain ⟨_,_,_,_,_,_,_,_,hLR,hRP,hPO,hOP,_,_,_,_⟩ := p.chain
  have hp : x < p.power := by omega
  have ht : (x : ℤ) ≠ p.temp := by
    simp only [leftCoef] at hlo
    simp only [temp, Nat.cast_add, Nat.cast_one]
    omega
  refine ⟨⟨?_,ht,Or.inl hhi⟩,⟨?_,ht,Or.inl (by change x < p.rightWork; omega)⟩,
    ⟨?_,ht,Or.inl (by change x < p.outputWork; omega)⟩,by omega⟩
  all_goals apply beforePowerData hlo hp

/-- Every prepared selector word lies before the transform workspace. -/
theorem prepared_input_ranges {w : ℕ} (p : SelectorTileArena) (h : p.Fits w) :
    (∀ i : Fin (p.packedMetadata h).length,
      p.start ≤ p.metadata.start+i.val ∧ p.metadata.start+i.val < p.leftWork) ∧
    (∀ (i : Fin p.rank) (j : Fin p.leftWidth),
      p.start ≤ p.leftCoef+i.val*p.leftWidth+j.val ∧
        p.leftCoef+i.val*p.leftWidth+j.val < p.leftWork) ∧
    (∀ (i : Fin p.rank) (j : Fin p.rightWidth),
      p.start ≤ p.rightCoef+i.val*p.rightWidth+j.val ∧
        p.rightCoef+i.val*p.rightWidth+j.val < p.leftWork) ∧
    (∀ (i : Fin p.outWidth) (j : Fin p.rank),
      p.start ≤ p.outCoef+i.val*p.rank+j.val ∧
        p.outCoef+i.val*p.rank+j.val < p.leftWork) ∧
    (∀ x, (p.leftPhase h).footprint.readable x → p.start ≤ x ∧ x < p.leftWork) ∧
    (∀ x, (p.rightPhase h).footprint.readable x → p.start ≤ x ∧ x < p.leftWork) := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,_,_,_,_,_,_,_,_,_⟩ := p.chain
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i
    have hi : i.val < 51 := i.isLt.trans_le (p.packedMetadata_length h).le
    have hEnd : p.leftInput = p.metadata.start+51 := rfl
    omega
  · intro i j
    have h := pairs_lt i j
    unfold rightCoef at h2
    omega
  · intro i j
    have h := pairs_lt i j
    unfold outCoef at h3
    omega
  · intro i j
    have h := pairs_lt i j
    unfold metadata at h4
    change p.outCoef+p.outWidth*p.rank ≤ p.leftInput at h4
    omega
  · intro x hx
    change p.leftInput ≤ x ∧ x < p.rightInput at hx
    omega
  · intro x hx
    change p.rightInput ≤ x ∧ x < p.leftWork at hx
    omega

theorem leftWork_le_endAddress (p : SelectorTileArena) : p.leftWork ≤ p.endAddress := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := p.chain
  omega

/-- Every address beyond the arena is beyond each transform and the products. -/
theorem protects_suffix {w : ℕ} (p : SelectorTileArena) (h : p.Fits w)
    {x : ℕ} (hx : p.endAddress ≤ x) :
    (p.leftPhase h).ProtectedSuffix x ∧ (p.rightPhase h).ProtectedSuffix x ∧
      (p.outputPhase h).ProtectedSuffix x ∧ p.products+p.rank^p.depth ≤ x := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩ := p.chain
  have hlo := h.low
  have hOffset : p.offset+p.depth ≤ x := by simpa only [stack] using
    (show p.stack ≤ x by omega)
  have hStack : p.stack+6 ≤ x := by
    have hs : p.stack+6 ≤ p.records := by unfold records; omega
    omega
  have hTemp : (x : ℤ) ≠ (p.temp : ℤ) := by
    simp only [temp, Nat.cast_add, Nat.cast_one]
    have ht : p.start+2 ≤ p.leftWork := by
      change p.leftCoef ≤ p.leftWork
      omega
    omega
  have hZero : (x : ℤ) ≠ (p.zero : ℤ) := by
    simp only [zero]
    simp only [temp, Nat.cast_add, Nat.cast_one] at hTemp
    have ht : p.start+2 ≤ p.leftWork := by
      change p.leftCoef ≤ p.leftWork
      omega
    omega
  have hReserve (a b : ℕ) (hr : p.records+p.reserve a b ≤ x) :
      (p.records : ℤ)+6*(1+2*(b:ℤ))*(SelectorBuildTask.visitFuel a b p.depth) ≤ x := by
    simpa only [reserve,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using
      (show ((p.records+p.reserve a b : ℕ) : ℤ) ≤ x by exact_mod_cast hr)
  have hResL : p.records+p.reserve p.rank p.leftWidth ≤ x := by unfold endAddress at hx; omega
  have hResR : p.records+p.reserve p.rank p.rightWidth ≤ x := by unfold endAddress at hx; omega
  have hResO : p.records+p.reserve p.outWidth p.rank ≤ x := by unfold endAddress at hx; omega
  have hLeftEnd : p.leftWork+selectorTraceSpace p.rank p.leftWidth p.depth ≤ x := by
    change p.rightWork ≤ x
    omega
  have hRightEnd : p.rightWork+selectorTraceSpace p.rank p.rightWidth p.depth ≤ x := by
    change p.products ≤ x
    omega
  have hOutputEnd : p.outputWork+selectorTraceSpace p.outWidth p.rank p.depth ≤ x := by
    change p.power ≤ x
    omega
  have hProdEnd : p.products+p.rank^p.depth ≤ x := by
    change p.outputWork ≤ x
    omega
  have hOffset' : (p.offset : ℤ)+p.depth ≤ x := by exact_mod_cast hOffset
  have hStack' : (p.stack : ℤ)+6 ≤ x := by exact_mod_cast hStack
  refine ⟨⟨by omega,hOffset',hStack',hReserve _ _ hResL,hZero,hTemp,hLeftEnd⟩,
    ⟨by omega,hOffset',hStack',hReserve _ _ hResR,hZero,hTemp,hRightEnd⟩,
    ⟨by omega,hOffset',hStack',hReserve _ _ hResO,hZero,hTemp,hOutputEnd⟩,hProdEnd⟩

/-- Keep every instruction operand fixed while the arena and its buffers move. -/
def fixedDispatchLayout {w : ℕ} (p : SelectorTileArena) (h : p.Fits w)
    (hstart : 55 ≤ p.start) :
    SelectorRectangularTileLayout
      ((p.leftPhase h).withPointer 46 (by decide))
      ((p.rightPhase h).withPointer 47 (by decide))
      ((p.outputPhase h).withPointer 48 (by decide)) := by
  let old := p.layout h
  let hprefix := p.protects_prefix h (lo := 46) le_rfl
  have hl := hprefix.1
  have hr := hprefix.2.1
  have hproducts := hprefix.2.2.2
  refine {
    staticLow := old.staticLow
    staticHigh := old.staticHigh
    productDesc := 49
    productArray := old.productArray
    sameDepth := old.sameDepth
    leftProtects := old.leftProtects.withPointer 46 (by decide)
    rightProtects := old.rightProtects.withPointer 47 (by decide)
    leftRankProtected := old.leftRankProtected.withPointer 47 (by decide)
    rightStatic := ⟨old.rightStatic.descriptor,old.rightStatic.coefficients⟩
    rightPointer := hl.protect (x := 47) (by decide) (by omega)
    outputStatic := ⟨old.outputStatic.descriptor,old.outputStatic.coefficients⟩
    outputPointerLeft := hl.protect (x := 48) (by decide) (by omega)
    outputPointerRight := hr.protect (x := 48) (by decide) (by omega)
    outputPointerAway := Or.inl (by change 48 < p.products; omega)
    rightInput := old.rightInput
    productDescLeft := fun j hj => hl.protect (by omega) (by omega)
    productDescRight := fun j hj => hr.protect (by omega) (by omega)
    productApartStatic := old.productApartStatic
    outputInputLow := old.outputInputLow
    outputInputHigh := old.outputInputHigh
    productGeometry := ?_
  }
  rcases old.productGeometry with ⟨_,hl',hr',ho,hlw,hrw,how,hla,hra⟩
  exact ⟨by decide,hl',hr',ho,hlw,hrw,how,hla,hra⟩

/-- The fixed launch cells point into any well-formed runtime arena. -/
theorem fixedDispatch_staticReady {w : ℕ} (p : SelectorTileArena) (h : p.Fits w)
    {m : ℤ → BitVec w}
    (weightL : Fin p.rank → Fin p.leftWidth → ℤ)
    (weightR : Fin p.rank → Fin p.rightWidth → ℤ)
    (weightO : Fin p.outWidth → Fin p.rank → ℤ)
    (hload : SelectorMetadataLoaded m p.metadata.start (p.packedMetadata h))
    (hcoefL : ∀ i j, m ((p.leftCoef:ℤ)+i.val*p.leftWidth+j.val) = BitVec.ofInt w (weightL i j))
    (hcoefR : ∀ i j, m ((p.rightCoef:ℤ)+i.val*p.rightWidth+j.val) = BitVec.ofInt w (weightR i j))
    (hcoefO : ∀ i j, m ((p.outCoef:ℤ)+i.val*p.rank+j.val) = BitVec.ofInt w (weightO i j))
    (hL : m 46 = BitVec.ofInt w (((p.leftPhase h).descriptor : ℤ)+14))
    (hR : m 47 = BitVec.ofInt w (((p.rightPhase h).descriptor : ℤ)+14))
    (hO : m 48 = BitVec.ofInt w (((p.outputPhase h).descriptor : ℤ)+14)) :
    ((p.leftPhase h).withPointer 46 (by decide)).StaticReady weightL m ∧
    ((p.rightPhase h).withPointer 47 (by decide)).StaticReady weightR m ∧
    ((p.outputPhase h).withPointer 48 (by decide)).StaticReady weightO m := by
  obtain ⟨hl,hr,ho,_⟩ := p.staticReady_of_packed h m weightL weightR weightO hload hcoefL hcoefR hcoefO
  exact ⟨hl.withPointer 46 (by decide) hL,hr.withPointer 47 (by decide) hR,
    ho.withPointer 48 (by decide) hO⟩

/-- Changes below the arena preserve every prepared input of a tile launch. -/
theorem launchInputs_transport {w : ℕ} (p : SelectorTileArena) (h : p.Fits w)
    {m next : ℤ → BitVec w}
    (weightL : Fin p.rank → Fin p.leftWidth → ℤ)
    (weightR : Fin p.rank → Fin p.rightWidth → ℤ)
    (weightO : Fin p.outWidth → Fin p.rank → ℤ)
    (inputL inputR : ℕ → ℤ)
    (hload : SelectorMetadataLoaded m p.metadata.start (p.packedMetadata h))
    (hcoefL : ∀ i j, m ((p.leftCoef:ℤ)+i.val*p.leftWidth+j.val) = BitVec.ofInt w (weightL i j))
    (hcoefR : ∀ i j, m ((p.rightCoef:ℤ)+i.val*p.rightWidth+j.val) = BitVec.ofInt w (weightR i j))
    (hcoefO : ∀ i j, m ((p.outCoef:ℤ)+i.val*p.rank+j.val) = BitVec.ofInt w (weightO i j))
    (hinL : (p.leftPhase h).InputReady inputL m) (hinR : (p.rightPhase h).InputReady inputR m)
    (hframe : ∀ z : ℤ, (p.start : ℤ) ≤ z → next z = m z) :
    (p.leftPhase h).StaticReady weightL next ∧ (p.rightPhase h).StaticReady weightR next ∧
    (p.outputPhase h).StaticReady weightO next ∧
    SelectorMetadataLoaded next (p.layout h).productDesc
      (selectorProductDescriptorWords (p.leftPhase h).outputStart (p.rightPhase h).outputStart
        (p.layout h).productArray (p.rank^(p.leftConfig h).depth)) ∧
    (p.leftPhase h).InputReady inputL next ∧ (p.rightPhase h).InputReady inputR next := by
  obtain ⟨h0,h1,h2,h3,h4,h5,_⟩ := p.chain
  have hcoef (base i stride j : ℕ) (hb : p.start ≤ base) :
      next ((base : ℤ)+i*stride+j) = m ((base : ℤ)+i*stride+j) := by
    apply hframe
    have hp : 0 ≤ (i : ℤ)*stride := by positivity
    omega
  obtain ⟨hl,hr,ho,hp⟩ := p.staticReady_of_packed h next weightL weightR weightO
    (selectorMetadataLoaded_transport hload (fun z hz _ => hframe z (by omega)))
    (fun i j => (hcoef p.leftCoef i.val p.leftWidth j.val h0).trans (hcoefL i j))
    (fun i j => (hcoef p.rightCoef i.val p.rightWidth j.val (by omega)).trans (hcoefR i j))
    (fun i j => (hcoef p.outCoef i.val p.rank j.val (by omega)).trans (hcoefO i j))
  refine ⟨hl,hr,ho,hp,?_,?_⟩
  · intro x hx
    have hleft : p.leftInput ≤ x := hx.1
    exact (hframe x (by omega)).trans (hinL x hx)
  · intro x hx
    have hright : p.rightInput ≤ x := hx.1
    exact (hframe x (by omega)).trans (hinR x hx)

private theorem traceSpace_le (a b r n : ℕ) (ha : a ≤ r) (hb : b ≤ r) :
    selectorTraceSpace a b n ≤ (n+1)*r^n := by
  induction n with
  | zero => simp [selectorTraceSpace]
  | succ n ih =>
    rw [selectorTraceSpace]
    have hp := Nat.pow_le_pow_left ha (n+1)
    have hs := Nat.mul_le_mul hb ih
    have hnext : r*((n+1)*r^n)+r^(n+1) = (n+1+1)*r^(n+1) := by
      rw [pow_succ']
      ring
    exact (Nat.add_le_add hs hp).trans (by rw [hnext])

/-- This explicit polynomial-in-depth space bound also supplies a
sufficient address bit width for all three phases. -/
theorem endAddress_le (p : SelectorTileArena) (r : ℕ) (hr : 0 < r)
    (hl : p.leftWidth ≤ r) (hh : p.rightWidth ≤ r) (ho : p.outWidth ≤ r) (hq : p.rank ≤ r) :
    p.endAddress ≤ p.start+53+3*r*r+4*r+(21+90*(1+2*r))*((p.depth+1)*r^p.depth) := by
  let W := (p.depth+1)*r^p.depth
  have hW : p.depth+1 ≤ W := by
    exact Nat.le_mul_of_pos_right _ (Nat.pow_pos hr)
  have hWp : r^p.depth ≤ W := by
    exact Nat.le_mul_of_pos_left _ (by omega)
  have hli := (Nat.pow_le_pow_left hl p.depth).trans hWp
  have hri := (Nat.pow_le_pow_left hh p.depth).trans hWp
  have hprod := (Nat.pow_le_pow_left hq p.depth).trans hWp
  have hwl : selectorTraceSpace p.rank p.leftWidth p.depth ≤ W := traceSpace_le _ _ _ _ hq hl
  have hwr : selectorTraceSpace p.rank p.rightWidth p.depth ≤ W := traceSpace_le _ _ _ _ hq hh
  have hwo : selectorTraceSpace p.outWidth p.rank p.depth ≤ W := traceSpace_le _ _ _ _ ho hq
  have hv (a b : ℕ) (ha : a ≤ r) (hb : b ≤ r) :
      p.reserve a b ≤ 30*(1+2*r)*W := by
    unfold reserve
    have h := SelectorBuildTask.visitFuel_le a b r p.depth hr ha hb
    have hB : 6*(1+2*b) ≤ 6*(1+2*r) := by omega
    have he : 6*(1+2*r)*(5*W) = 30*(1+2*r)*W := by ring
    exact (Nat.mul_le_mul hB (show SelectorBuildTask.visitFuel a b p.depth ≤ 5*W from by
      simpa [W,Nat.mul_assoc] using h)).trans (by rw [he])
  have hvl := hv p.rank p.leftWidth hq hl
  have hvr := hv p.rank p.rightWidth hq hh
  have hvo := hv p.outWidth p.rank ho hq
  have hcl := Nat.mul_le_mul hq hl
  have hcr := Nat.mul_le_mul hq hh
  have hco := Nat.mul_le_mul ho hq
  have he : (21+90*(1+2*r))*W = 21*W+3*(30*(1+2*r)*W) := by ring
  change p.endAddress ≤ p.start+53+3*r*r+4*r+(21+90*(1+2*r))*W
  rw [he,Nat.mul_assoc 3 r r]
  unfold endAddress records stack offset space power outputWork products rightWork leftWork
    rightInput leftInput metadata SelectorTileMetadataLayout.limit outCoef rightCoef leftCoef
  dsimp only [W] at *
  omega

/-- Launch one tile using the concrete arena and packed metadata. -/
theorem run {w : ℕ} (p : SelectorTileArena) (h : p.Fits w)
    (f : RectangularBilinearFormula ℤ (Fin p.rows) (Fin p.inner) (Fin p.cols) (Fin p.rank))
    (inputL inputR : ℕ → ℤ)
    (before after : List EndStatement.Instr) (m : ℤ → BitVec w) (t : ℕ)
    (hload : SelectorMetadataLoaded m p.metadata.start (p.packedMetadata h))
    (hcoefL : ∀ (i : Fin p.rank) (j : Fin p.leftWidth), m ((p.leftCoef:ℤ)+i.val*p.leftWidth+j.val) =
      BitVec.ofInt w (f.leftWeight i (finProdFinEquiv.symm j)))
    (hcoefR : ∀ (i : Fin p.rank) (j : Fin p.rightWidth), m ((p.rightCoef:ℤ)+i.val*p.rightWidth+j.val) =
      BitVec.ofInt w (f.rightWeight i (finProdFinEquiv.symm j)))
    (hcoefO : ∀ (i : Fin p.outWidth) (j : Fin p.rank), m ((p.outCoef:ℤ)+i.val*p.rank+j.val) =
      BitVec.ofInt w (f.outputWeight (finProdFinEquiv.symm i) j))
    (hinL : (p.leftPhase h).InputReady inputL m) (hinR : (p.rightPhase h).InputReady inputR m) :
    let weightL := fun t j => f.leftWeight t (finProdFinEquiv.symm j)
    let weightR := fun t j => f.rightWeight t (finProdFinEquiv.symm j)
    let weightO := fun j t => f.outputWeight (finProdFinEquiv.symm j) t
    let pL := p.leftPhase h
    let pR := p.rightPhase h
    let pO := p.outputPhase h
    let inputO := selectorTileProductInput pL pR weightL weightR inputL inputR rfl p.products
    let dispatch : SelectorTileDispatch :=
      ⟨p.metadata.leftPointer,p.metadata.rightPointer,p.metadata.products,p.metadata.outputPointer⟩
    let P := before ++ selectorRectangularTileCore before.length dispatch ++ after
    let fuel := pL.fuel weightL+pR.fuel weightR+(10*p.rank^p.depth+9)+pO.fuel weightO
    ∃ next, EndStatement.exec P (t+fuel) before.length m =
        EndStatement.exec P t (before.length+906) next ∧
      pO.OutputReady weightO inputO next ∧
      ∀ x : ℕ, pL.Protected x → pR.Protected x → pO.Protected x →
        (x < p.products ∨ p.products+p.rank^p.depth ≤ x) → next x = m x := by
  obtain ⟨hl,hr,ho,hprod⟩ := p.staticReady_of_packed h m
    (fun i j => f.leftWeight i (finProdFinEquiv.symm j))
    (fun i j => f.rightWeight i (finProdFinEquiv.symm j))
    (fun i j => f.outputWeight (finProdFinEquiv.symm i) j) hload hcoefL hcoefR hcoefO
  obtain ⟨next,hrun,hOutput,hFrame,_⟩ :=
    selectorRectangularTileCore_layout_continue (p.leftPhase h) (p.rightPhase h) (p.outputPhase h)
      (p.layout h) f inputL inputR before after m t hl hinL hr hinR ho hprod
  exact ⟨next,hrun,hOutput,hFrame⟩

end SelectorTileArena
end APSPResearch

end

/-! ### merged from `SelectorTileDispatchRelay` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- Fixed caller cells for a tile whose metadata row is selected at runtime. -/
def selectorRuntimeTileDispatch : SelectorTileDispatch := ⟨46,47,49,48⟩

private def selectorRelayConstants : List SelectorRegisterOp :=
  [.add 2 1 1, .add 3 2 1, .add 3 3 3,
   .add 2 2 2, .add 2 2 2, .add 2 2 2, .sub 2 2 1]

private def selectorRelayPointerReads : List SelectorRegisterOp :=
  [.add 20 20 2, .load 47 20, .add 20 20 2, .add 20 20 3, .load 48 20]

private def selectorRelayPointers : List SelectorRegisterOp :=
  [.load 46 20] ++ selectorRelayConstants ++ selectorRelayPointerReads

private def selectorRelayProducts : List ℤ := [54,53,52,51,50,49]

/-- Load all fixed dispatch cells from the runtime metadata row in register
20. The metadata row is read-only. -/
def selectorTileDispatchRelay : List EndStatement.Instr :=
  [.one 1] ++ selectorRelayPointers.map SelectorRegisterOp.instr ++ selectorStackPopWords selectorRelayProducts

@[simp] theorem selectorTileDispatchRelay_length : selectorTileDispatchRelay.length = 26 := by
  simp [selectorTileDispatchRelay,selectorRelayPointers,selectorRelayConstants,selectorRelayPointerReads,selectorRelayProducts]

private theorem selectorRelayFrame {w : ℕ} (m : ℤ → BitVec w) (x : ℤ)
    (h2 : x ≠ 2) (h3 : x ≠ 3) (h20 : x ≠ 20) (h46 : x ≠ 46) (h47 : x ≠ 47) (h48 : x ≠ 48) :
    (selectorRelayPointers.foldl SelectorRegisterOp.apply m) x = m x := by
  simp [selectorRelayPointers,selectorRelayConstants,selectorRelayPointerReads,SelectorRegisterOp.apply,h2,h3,h20,h46,h47,h48]

private theorem selectorRelayPointers_data {w : ℕ} (m : ℤ → BitVec w) (p : ℤ)
    (hw : 0 < w) (hp : 55 ≤ p) (hend : p+36 < (2:ℤ)^(w-1))
    (hptr : m 20 = BitVec.ofInt w p) (hone : m 1 = 1) :
    let next := selectorRelayPointers.foldl SelectorRegisterOp.apply m
    next 46 = m p ∧ next 47 = m (p+15) ∧ next 48 = m (p+36) ∧
      next 20 = BitVec.ofInt w (p+36) := by
  have hNonneg : (0:ℤ) ≤ (2:ℤ)^(w-1) := by positivity
  have decode (i : ℤ) (hi : 0 ≤ i) (hi' : i ≤ 36) :
      (BitVec.ofInt w (p+i)).toInt = p+i :=
    BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)
  have hdecode : (m 20).toInt = p := by simpa [hptr] using decode 0 (by decide) (by decide)
  have hOne : (1:BitVec w) = BitVec.ofInt w 1 := rfl
  have hSix : (1:BitVec w)+1+1+((1:BitVec w)+1+1) = BitVec.ofInt w 6 := by
    simp only [hOne,← BitVec.ofInt_add]
    rfl
  have hFifteen :
      ((((1:BitVec w)+1+((1:BitVec w)+1))+((1:BitVec w)+1+((1:BitVec w)+1)))+
        (((1:BitVec w)+1+((1:BitVec w)+1))+((1:BitVec w)+1+((1:BitVec w)+1))))-1 =
        BitVec.ofInt w 15 := by
    simp only [hOne,BitVec.sub_eq_add_neg,← BitVec.ofInt_neg,← BitVec.ofInt_add]
    rfl
  have h15 : m 20+BitVec.ofInt w 15 = BitVec.ofInt w (p+15) := by
    rw [hptr,← BitVec.ofInt_add]
  have h30 : BitVec.ofInt w (p+15)+BitVec.ofInt w 15 = BitVec.ofInt w (p+30) := by
    rw [← BitVec.ofInt_add]
    congr 1
    omega
  have h36 : BitVec.ofInt w (p+30)+BitVec.ofInt w 6 = BitVec.ofInt w (p+36) := by
    rw [← BitVec.ofInt_add]
    congr 1
    omega
  let left := Function.update m 46 (m p)
  let k := selectorRelayConstants.foldl SelectorRegisterOp.apply left
  have hleft (x : ℤ) (hx : x ≠ 46) : left x = m x := Function.update_of_ne hx _ _
  have hk (x : ℤ) (hx : x ≠ 2) (hy : x ≠ 3) : k x = left x := by
    simp [k,selectorRelayConstants,SelectorRegisterOp.apply,hx,hy]
  have hk1 : left 1 = 1 := (hleft 1 (by decide)).trans hone
  have hk2 : k 2 = BitVec.ofInt w 15 := by
    simpa [k,selectorRelayConstants,SelectorRegisterOp.apply,hk1,BitVec.add_assoc] using hFifteen
  have hk3 : k 3 = BitVec.ofInt w 6 := by
    simpa [k,selectorRelayConstants,SelectorRegisterOp.apply,hk1,BitVec.add_assoc] using hSix
  let s15 := Function.update k 20 (BitVec.ofInt w (p+15))
  let gotR := Function.update s15 47 (m (p+15))
  let s30 := Function.update gotR 20 (BitVec.ofInt w (p+30))
  let s36 := Function.update s30 20 (BitVec.ofInt w (p+36))
  let done := Function.update s36 48 (m (p+36))
  have hLoad : (SelectorRegisterOp.load 46 20).apply m = left := by
    simp [SelectorRegisterOp.apply,hdecode,left]
  have ha : (SelectorRegisterOp.add 20 20 2).apply k = s15 := by
    simp only [SelectorRegisterOp.apply,s15,hk2,hk 20 (by decide) (by decide),
      hleft 20 (by decide),h15]
  have hb : (SelectorRegisterOp.load 47 20).apply s15 = gotR := by
    have h₁ : (s15 20).toInt = p+15 := by
      dsimp only [s15]
      rw [Function.update_self,decode _ (by decide) (by decide)]
    have h₂ : s15 (p+15) = m (p+15) := by
      exact (Function.update_of_ne (by omega : p+15 ≠ 20) _ _).trans
        ((hk _ (by omega) (by omega)).trans (hleft _ (by omega)))
    simp only [SelectorRegisterOp.apply,gotR,h₁,h₂]
  have hc : (SelectorRegisterOp.add 20 20 2).apply gotR = s30 := by
    have h₁ : gotR 20 = BitVec.ofInt w (p+15) := by
      simp [gotR,s15]
    have h₂ : gotR 2 = BitVec.ofInt w 15 := by simp [gotR,s15,hk2]
    simp only [SelectorRegisterOp.apply,s30,h₁,h₂,h30]
  have hd : (SelectorRegisterOp.add 20 20 3).apply s30 = s36 := by
    have h₁ : s30 20 = BitVec.ofInt w (p+30) := Function.update_self ..
    have h₂ : s30 3 = BitVec.ofInt w 6 := by simp [s30,gotR,s15,hk3]
    simp only [SelectorRegisterOp.apply,s36,h₁,h₂,h36]
  have he : (SelectorRegisterOp.load 48 20).apply s36 = done := by
    have h₁ : (s36 20).toInt = p+36 := by
      dsimp only [s36]
      rw [Function.update_self,decode _ (by decide) (by decide)]
    have h₂ : s36 (p+36) = m (p+36) := by
      have h20 : p+36 ≠ 20 := by omega
      have h47 : p+36 ≠ 47 := by omega
      simp only [s36,s30,gotR,s15,Function.update_of_ne h20,Function.update_of_ne h47]
      exact (hk _ (by omega) (by omega)).trans (hleft _ (by omega))
    simp only [SelectorRegisterOp.apply,done,h₁,h₂]
  have hdone : selectorRelayPointers.foldl SelectorRegisterOp.apply m = done := by
    simp only [selectorRelayPointers,selectorRelayPointerReads,List.foldl_append,List.foldl_cons,List.foldl_nil,
      hLoad,show selectorRelayConstants.foldl SelectorRegisterOp.apply left = k from rfl,ha,hb,hc,hd,he]
  change _ ∧ _ ∧ _ ∧ _
  rw [hdone]
  refine ⟨?_,?_,?_,?_⟩
  · simp [done,s36,s30,gotR,s15,hk 46 (by decide) (by decide),left]
  · simp [done,s36,s30,gotR]
  · simp [done]
  · simp [done,s36]

private theorem selectorRelayPopFrame {w : ℕ} (m : ℤ → BitVec w) (p x : ℤ)
    (regs : List ℤ) (hx : x ≠ 20) (hn : x ∉ regs) :
    selectorPopWordsState m p regs x = m x := by
  induction regs generalizing m p with
  | nil => rfl
  | cons r rs ih =>
    have hh : x ≠ r ∧ x ∉ rs := by simpa using hn
    rw [selectorPopWordsState,ih _ _ hh.2,Function.update_of_ne hh.1,Function.update_of_ne hx]

private theorem selectorRelayPopData {w : ℕ} (m : ℤ → BitVec w) (p : ℤ)
    (regs : List ℤ) (j : Fin regs.length) (hn : regs.Nodup)
    (hreg : ∀ r ∈ regs, r < 55 ∧ r ≠ 20) (hp : 55+(regs.length:ℤ) ≤ p) :
    selectorPopWordsState m p regs (regs.get j) = m (p-1-j.val) := by
  induction regs generalizing m p with
  | nil => exact j.elim0
  | cons r rs ih =>
    have hn' := List.nodup_cons.mp hn
    have hreg' (x : ℤ) (hx : x ∈ rs) := hreg x (List.mem_cons_of_mem _ hx)
    have hr := (hreg _ List.mem_cons_self).1
    have hlen : ((r::rs).length:ℤ) = (rs.length:ℤ)+1 := by simp
    let mid := Function.update (Function.update m 20 (BitVec.ofInt w (p-1))) r (m (p-1))
    refine Fin.cases ?_ (fun j => ?_) j
    · change selectorPopWordsState mid (p-1) rs r = m (p-1-0)
      rw [selectorRelayPopFrame mid _ r rs (hreg _ List.mem_cons_self).2 hn'.1,sub_zero]
      exact Function.update_self ..
    · rw [hlen] at hp
      change selectorPopWordsState mid (p-1) rs (rs.get j) = m _
      rw [ih mid (p-1) j hn'.2 hreg' (by omega)]
      have hj : (j.val:ℤ) < rs.length := by exact_mod_cast j.isLt
      have hv : mid (p-1-1-↑j.val) = m (p-1-1-↑j.val) := by
        simp only [mid,Function.update_of_ne (by omega : p-1-1-↑j.val ≠ r),
          Function.update_of_ne (by omega : p-1-1-↑j.val ≠ 20)]
      rw [hv]
      congr 1
      change p-1-1-(j.val:ℤ) = p-1-((j.val+1:ℕ):ℤ)
      push_cast
      omega

/-- The target dispatch cells are exactly the three pointers and the six
pointwise words from the selected metadata row. -/
structure SelectorTileDispatchRelayed {w : ℕ} (next initial : ℤ → BitVec w) (p : ℤ) : Prop where
  left : next 46 = initial p
  right : next 47 = initial (p+15)
  output : next 48 = initial (p+36)
  products : ∀ i : Fin 6, next (49+i.val) = initial (p+30+i.val)

theorem selectorTileDispatchRelay_continue {w : ℕ}
    (before after : List EndStatement.Instr) (m : ℤ → BitVec w) (p : ℤ) (t : ℕ)
    (hw : 0 < w) (hp : 55 ≤ p) (hend : p+36 < (2:ℤ)^(w-1))
    (hptr : m 20 = BitVec.ofInt w p) :
    let P := before ++ selectorTileDispatchRelay ++ after
    ∃ next, EndStatement.exec P (t+26) before.length m = EndStatement.exec P t (before.length+26) next ∧
      SelectorTileDispatchRelayed next m p ∧
      next 20 = BitVec.ofInt w (p+30) ∧
      (∀ x : ℤ, x ≠ 1 → x ≠ 2 → x ≠ 3 → x ≠ 20 → (x < 46 ∨ 55 ≤ x) → next x = m x) := by
  let e := before.length
  let P := before ++ selectorTileDispatchRelay ++ after
  let pre := before ++ [EndStatement.Instr.one 1]
  let pre' := pre ++ selectorRelayPointers.map SelectorRegisterOp.instr
  let tail := selectorStackPopWords selectorRelayProducts ++ after
  let mid := Function.update m 1 (1:BitVec w)
  let ready := selectorRelayPointers.foldl SelectorRegisterOp.apply mid
  let result := selectorPopWordsState ready (p+36) selectorRelayProducts
  have hpre : pre.length = e+1 := by simp [pre,e]
  have hpre' : pre'.length = e+14 := by simp [pre',hpre,selectorRelayPointers,selectorRelayConstants,selectorRelayPointerReads,Nat.add_assoc]
  have hFirst : EndStatement.exec P (t+26) e m = EndStatement.exec P (t+25) pre.length mid := by
    have hat : P.getD e .reject = .one 1 := by
      simp [P,e,selectorTileDispatchRelay,List.append_assoc,List.getD]
    rw [show t+26 = (t+25)+1 by omega,EndStatement.exec,hat,hpre]
    change EndStatement.exec P (t+25) (e+1) (fun x => if x=(1:ℤ) then 1 else m x) = _
    congr 1
    funext x
    rw [show mid x = _ from Function.update_apply ..]
  have hSecond : EndStatement.exec P (t+25) pre.length mid = EndStatement.exec P (t+12) pre'.length ready := by
    have h := SelectorRegisterOp.run_continue pre tail selectorRelayPointers mid (t+12)
    have hcode : pre ++ selectorRelayPointers.map SelectorRegisterOp.instr ++ tail = P := by
      simp [pre,P,selectorTileDispatchRelay,tail,List.append_assoc]
    rw [hcode] at h
    simpa only [show selectorRelayPointers.length = 13 from rfl,hpre,hpre',Nat.add_assoc,ready] using h
  have hmid20 : mid 20 = BitVec.ofInt w p :=
    (Function.update_of_ne (by decide : (20:ℤ) ≠ 1) _ _).trans hptr
  have hmid1 : mid 1 = 1 := Function.update_self ..
  obtain ⟨h46,h47,h48,h20⟩ := selectorRelayPointers_data mid p hw hp hend hmid20 hmid1
  have hunit : ready 1 = 1 :=
    (selectorRelayFrame mid 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hmid1
  have hregs (r : ℤ) (hr : r ∈ selectorRelayProducts) : r < 55 ∧ r ≠ 20 ∧ r ≠ 1 := by
    simp [selectorRelayProducts] at hr
    rcases hr with h|h|h|h|h|h <;> omega
  obtain ⟨he,hptr',hf⟩ := selectorStackPopWords_continue pre' after ready selectorRelayProducts
    (p+36) t hw (by simp [selectorRelayProducts]; omega) hend h20 hunit (fun x hx => (hregs x hx).2)
  have hThird : EndStatement.exec P (t+12) pre'.length ready = EndStatement.exec P t (e+26) result := by
    have hcode : pre' ++ selectorStackPopWords selectorRelayProducts ++ after = P := by
      simp [P,pre',pre,selectorTileDispatchRelay,List.append_assoc]
    rw [hcode] at he
    simpa [selectorRelayProducts,hpre',Nat.add_assoc,result] using he
  have hpure (x : ℤ) (hx : 55 ≤ x) : ready x = m x :=
    (selectorRelayFrame mid x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans
      (Function.update_of_ne (by omega) _ _)
  have hProducts (i : Fin 6) : result (49+i.val) = m (p+30+i.val) := by
    let j : Fin selectorRelayProducts.length := ⟨5-i.val,by change 5-i.val < 6; omega⟩
    have hr : selectorRelayProducts.get j = (49:ℤ)+i.val := by fin_cases i <;> rfl
    have hk : (j.val:ℤ) = 5-i.val := Int.ofNat_sub (by omega)
    have he : p+36-1-(j.val:ℤ) = p+30+i.val := by rw [hk]; omega
    have h := selectorRelayPopData ready (p+36) selectorRelayProducts j (by decide)
      (fun r hr => ⟨(hregs r hr).1,(hregs r hr).2.1⟩) (by simp [selectorRelayProducts]; omega)
    rw [hr,he] at h
    exact h.trans (hpure _ (by omega))
  refine ⟨result,hFirst.trans (hSecond.trans hThird),⟨?_,?_,?_,hProducts⟩,?_,?_⟩
  · exact (hf 46 (by decide) (by decide)).trans
      (h46.trans (Function.update_of_ne (by omega) _ _))
  · exact (hf 47 (by decide) (by decide)).trans
      (h47.trans (Function.update_of_ne (by omega) _ _))
  · exact (hf 48 (by decide) (by decide)).trans
      (h48.trans (Function.update_of_ne (by omega) _ _))
  · have hh : p+36-6 = p+30 := by omega
    simpa [selectorRelayProducts,hh,result] using hptr'
  · intro x h1 h2 h3 h20 hx
    have hn : x ∉ selectorRelayProducts := by
      simp [selectorRelayProducts]
      omega
    exact (hf x h20 hn).trans ((selectorRelayFrame mid x h2 h3 h20 (by omega) (by omega) (by omega)).trans
      (Function.update_of_ne h1 _ _))


/-- Interpret the relayed cells as the typed headers consumed by the
descriptor loader and the pointwise pass. -/
theorem SelectorTileDispatchRelayed.of_metadata {w aL bL aR bR aO bO : ℕ}
    {cL : SelectorGeneratorConfig w aL bL} {cR : SelectorGeneratorConfig w aR bR}
    {cO : SelectorGeneratorConfig w aO bO}
    {next m : ℤ → BitVec w} {p : ℤ} (h : SelectorTileDispatchRelayed next m p)
    (lBase lInput lStride rBase rInput rStride oBase oInput oStride : ℕ)
    (left right product count : ℕ)
    (hl : SelectorMetadataLoaded m p (cL.descriptorWithPointer p lBase lInput lStride))
    (hr : SelectorMetadataLoaded m (p+15) (cR.descriptorWithPointer (p+15) rBase rInput rStride))
    (ho : SelectorMetadataLoaded m (p+36) (cO.descriptorWithPointer (p+36) oBase oInput oStride))
    (hp : SelectorMetadataLoaded m (p+30) (selectorProductDescriptorWords left right product count)) :
    next 46 = BitVec.ofInt w (p+15) ∧ next 47 = BitVec.ofInt w (p+30) ∧ next 48 = BitVec.ofInt w (p+51) ∧
      SelectorMetadataLoaded next 49 (selectorProductDescriptorWords left right product count) := by
  have first {a b : ℕ} {c : SelectorGeneratorConfig w a b} {z : ℤ} {base ib stride : ℕ}
      (h : SelectorMetadataLoaded m z (c.descriptorWithPointer z base ib stride)) :
      m z = BitVec.ofInt w (z+15) := by
    have hv := h ⟨0,by simp⟩
    change m (z+0) = BitVec.ofInt w (z+15) at hv
    simpa only [add_zero] using hv
  have hr' : m (p+15) = BitVec.ofInt w (p+30) := by
    have hv := first hr
    rwa [show p+15+15 = p+30 by omega] at hv
  have ho' : m (p+36) = BitVec.ofInt w (p+51) := by
    have hv := first ho
    rwa [show p+36+15 = p+51 by omega] at hv
  refine ⟨h.left.trans (first hl),h.right.trans hr',h.output.trans ho',?_⟩
  intro i
  exact (h.products ⟨i.val, i.isLt⟩).trans (hp i)

/-- Register cells used by the relay are below 55. Larger control cells and
the complete runtime metadata row are preserved. -/
theorem selectorTileDispatchRelay_continue_highFrame {w : ℕ}
    (before after : List EndStatement.Instr) (m : ℤ → BitVec w) (p : ℤ) (t : ℕ)
    (hw : 0 < w) (hp : 55 ≤ p) (hend : p+36 < (2:ℤ)^(w-1))
    (hptr : m 20 = BitVec.ofInt w p) :
    let P := before ++ selectorTileDispatchRelay ++ after
    ∃ next, EndStatement.exec P (t+26) before.length m = EndStatement.exec P t (before.length+26) next ∧
      SelectorTileDispatchRelayed next m p ∧ (∀ x : ℤ, 55 ≤ x → next x = m x) ∧
      (∀ x : ℤ, x < 0 → next x = m x) := by
  obtain ⟨next,he,hd,_,hf⟩ := selectorTileDispatchRelay_continue before after m p t hw hp hend hptr
  refine ⟨next,he,hd,fun x hx => hf x (by omega) (by omega) (by omega) (by omega) (Or.inr hx),?_⟩
  intro x hx
  exact hf x (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))

end APSPResearch

end

/-! ### merged from `SelectorTileBatchRead` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-! Read a packed list of requested entries from one scaled rectangular tile. -/

namespace APSPResearch

open EndStatement

/-- The caller block contains input cursor, output cursor, negative length,
unit, jump flag, one reserved word, and the six-word division descriptor.
The loop sets the source field of that descriptor from each request. -/
def selectorTileBatchRead (entry : ℕ) (state : ℤ) : List Instr :=
  [.bltz (state+2) (entry+2), .bltz (state+4) (entry+52), .load (state+6) state] ++
  selectorTileDecode (entry+3) (state+6) ++
  [.store (state+1) 0, .add state state (state+3),
   .add (state+1) (state+1) (state+3), .add (state+2) (state+2) (state+3),
   .bltz (state+4) entry]

@[simp] theorem selectorTileBatchRead_length (entry : ℕ) (state : ℤ) :
    (selectorTileBatchRead entry state).length = 52 := rfl

structure SelectorTileBatchReadDivisor (w : ℕ) where
  table : ℤ
  divisor : ℕ
  bits : ℕ
  word : 0 < w
  divisorPos : 0 < divisor
  tableLower : 10 ≤ table
  tableUpper : table+bits < (2 : ℤ)^(w-1)
  bitsFit : (bits : ℤ) ≤ (2 : ℤ)^(w-1)
  tableFit : ∀ e ∈ wordDivisionTable divisor bits, (e : ℤ) < (2 : ℤ)^(w-1)

namespace SelectorTileBatchReadDivisor

def Protected {w : ℕ} (d : SelectorTileBatchReadDivisor w) (x : ℤ) : Prop :=
  10 ≤ x ∧ (x < d.table ∨ d.table+d.bits ≤ x)

structure Ready {w : ℕ} (d : SelectorTileBatchReadDivisor w)
    (state : ℤ) (m : ℤ → BitVec w) : Prop where
  divisor : m (state+7) = BitVec.ofInt w d.divisor
  bits : m (state+8) = BitVec.ofInt w (-(d.bits : ℤ))
  unit : m (state+9) = 1
  table : m (state+10) = BitVec.ofInt w (d.table+d.bits-1)
  jump : (m (state+11)).toInt < 0

end SelectorTileBatchReadDivisor

private theorem tileBatchUpdate {w : ℕ} (m : ℤ → BitVec w) (x : ℤ) (v : BitVec w) :
    (fun a => if a = x then v else m a) = Function.update m x v := by
  funext z
  rw [Function.update_apply]

private def tileBatchAdvance {w : ℕ} (m : ℤ → BitVec w) (state out : ℤ) : ℤ → BitVec w :=
  Function.update (Function.update (Function.update (Function.update m out (m 0))
    state (m state + 1)) (state+1) (m (state+1)+1)) (state+2) (m (state+2)+1)

private theorem selectorTileBatchRead_lookup (before after : List Instr) (state : ℤ)
    (i : ℕ) (hi : i < 52) :
    (before ++ selectorTileBatchRead before.length state ++ after).getD (before.length+i) .reject =
      (selectorTileBatchRead before.length state).getD i .reject := by
  simp only [List.getD,List.append_assoc,List.getElem?_append_right (by omega :
    before.length ≤ before.length+i),Nat.add_sub_cancel_left]
  rw [List.getElem?_append_left (by simpa using hi)]

private theorem selectorTileBatchRead_stop {w : ℕ} (before after : List Instr) (state : ℤ)
    (m : ℤ → BitVec w) (t : ℕ) (hcount : 0 ≤ (m (state+2)).toInt)
    (hjump : (m (state+4)).toInt < 0) :
    let P := before ++ selectorTileBatchRead before.length state ++ after
    exec P (t+2) before.length m = exec P t (before.length+52) m := by
  dsimp only
  have h₀ := selectorTileBatchRead_lookup before after state 0 (by decide)
  have h₁ := selectorTileBatchRead_lookup before after state 1 (by decide)
  change (before ++ selectorTileBatchRead before.length state ++ after).getD before.length .reject =
    .bltz (state+2) (before.length+2) at h₀
  change (before ++ selectorTileBatchRead before.length state ++ after).getD (before.length+1) .reject =
    .bltz (state+4) (before.length+52) at h₁
  rw [show t+2 = t+1+1 by omega, exec, h₀]
  simp only [if_neg (not_lt.mpr hcount)]
  rw [exec,h₁]
  simp only [if_pos hjump]

set_option maxHeartbeats 800000 in
private theorem selectorTileBatchRead_step {w : ℕ} (before after : List Instr)
    (d : SelectorTileBatchReadDivisor w) (state request output source x y : ℤ)
    (m : ℤ → BitVec w) (t : ℕ)
    (hstate : 10 ≤ state)
    (hstateFrame : ∀ z, state ≤ z → z < state+12 → d.Protected z)
    (houtside : state+12 ≤ output) (hsource : 10 ≤ source) (hsrcNe : source ≠ state+6)
    (hsourceWord : source < (2 : ℤ)^(w-1))
    (hrequest : (m state).toInt = request) (hout : (m (state+1)).toInt = output)
    (hreqVal : m request = BitVec.ofInt w source) (hsrcVal : m source = BitVec.ofInt w x)
    (hunit : m (state+3) = 1) (hcount : (m (state+2)).toInt < 0)
    (hjump : (m (state+4)).toInt < 0) (hd : d.Ready state m)
    (hdiv : x = (d.divisor : ℤ)*y) (hy : y.natAbs < 2^d.bits)
    (hx : (x.natAbs : ℤ) < (2 : ℤ)^(w-1)) :
    let P := before ++ selectorTileBatchRead before.length state ++ after
    ∃ next, exec P (t+(16*d.bits+31)) before.length m = exec P t before.length next ∧
      (next output).toInt = y ∧
      next state = m state+1 ∧ next (state+1) = m (state+1)+1 ∧
      next (state+2) = m (state+2)+1 ∧
      (∀ z, (z < 0 ∨ d.Protected z) → z ≠ output → z ≠ state → z ≠ state+1 →
        z ≠ state+2 → z ≠ state+6 → next z = m z) := by
  let e := before.length
  let preDecode := before ++ [.bltz (state+2) (e+2), .bltz (state+4) (e+52), .load (state+6) state]
  let postDecode := [.store (state+1) 0, .add state state (state+3),
    .add (state+1) (state+1) (state+3), .add (state+2) (state+2) (state+3), .bltz (state+4) e] ++ after
  let P := before ++ selectorTileBatchRead e state ++ after
  let m' := Function.update m (state+6) (m request)
  have hpref : preDecode.length = e+3 := by simp [preDecode,e]
  have hP : preDecode ++ selectorTileDecode preDecode.length (state+6) ++ postDecode = P := by
    simp [preDecode,postDecode,P,selectorTileBatchRead,e,List.append_assoc]
  have e0 := selectorTileBatchRead_lookup before after state 0 (by decide)
  have e2 := selectorTileBatchRead_lookup before after state 2 (by decide)
  change P.getD e .reject = .bltz (state+2) (e+2) at e0
  change P.getD (e+2) .reject = .load (state+6) state at e2
  have hstart : exec P (t+(16*d.bits+31)) e m = exec P (t+5+(16*d.bits+24)) preDecode.length m' := by
    rw [show t+(16*d.bits+31) = t+5+(16*d.bits+24)+1+1 by omega]
    rw [exec,e0]
    simp only [if_pos hcount]
    rw [exec,e2]
    simp only [hrequest,tileBatchUpdate]
    rw [hpref]
  have hread (z : ℤ) (hz : z ≠ state+6) : m' z = m z := Function.update_of_ne hz ..
  obtain ⟨mid, hmid, hval, hframe⟩ :=
    selectorTileDecode_continue_frame preDecode postDecode m' (state+6) source d.table x y d.divisor d.bits (t+5)
      d.word (by omega) (by simp [m',hreqVal]) hsource hsourceWord ((hread _ hsrcNe).trans hsrcVal)
      (by simpa [m',show state+6+1 = state+7 by omega,show state+7 ≠ state+6 by omega] using hd.divisor)
      (by simpa [m',show state+6+2 = state+8 by omega,show state+8 ≠ state+6 by omega] using hd.bits)
      (by simpa [m',show state+6+3 = state+9 by omega,show state+9 ≠ state+6 by omega] using hd.unit)
      (by simpa [m',show state+6+4 = state+10 by omega,show state+10 ≠ state+6 by omega] using hd.table)
      (by simpa [m',show state+6+5 = state+11 by omega,show state+11 ≠ state+6 by omega] using hd.jump)
      hdiv d.divisorPos hy d.bitsFit d.tableLower d.tableUpper hx d.tableFit
  rw [hP,hpref,show e+3+44 = e+47 by omega] at hmid
  have hsame (z : ℤ) (hz : z < 0 ∨ d.Protected z) (hne : z ≠ state+6) : mid z = m z := by
    have hbound : z < 0 ∨ 10 ≤ z := hz.imp id And.left
    have htable : z < d.table ∨ d.table+d.bits ≤ z := by
      rcases hz with hneg | hp
      · exact Or.inl (by have := d.tableLower; omega)
      · exact hp.2
    exact (hframe z hbound htable).trans (hread z hne)
  have hregs (k : ℤ) (hk0 : 0 ≤ k) (hk5 : k ≤ 4) : mid (state+k) = m (state+k) :=
    hsame _ (Or.inr (hstateFrame _ (by omega) (by omega))) (by omega)
  have hptr : (mid (state+1)).toInt = output := by rw [hregs 1 (by decide) (by decide),hout]
  have hu : mid (state+3) = 1 := by rw [hregs 3 (by decide) (by decide),hunit]
  have hj : (mid (state+4)).toInt < 0 := by rw [hregs 4 (by decide) (by decide)]; exact hjump
  have lookup (i : ℕ) (hi : i < 52) :
      P.getD (e+i) .reject = (selectorTileBatchRead e state).getD i .reject :=
    selectorTileBatchRead_lookup before after state i hi
  have e47 := lookup 47 (by decide)
  have e48 := lookup 48 (by decide)
  have e49 := lookup 49 (by decide)
  have e50 := lookup 50 (by decide)
  have e51 := lookup 51 (by decide)
  change P.getD (e+47) .reject = .store (state+1) 0 at e47
  change P.getD (e+48) .reject = .add state state (state+3) at e48
  change P.getD (e+49) .reject = .add (state+1) (state+1) (state+3) at e49
  change P.getD (e+50) .reject = .add (state+2) (state+2) (state+3) at e50
  change P.getD (e+51) .reject = .bltz (state+4) e at e51
  let next := tileBatchAdvance mid state output
  have hend : exec P (t+5) (e+47) mid = exec P t e next := by
    have sep (a : ℤ) (ha : a ≤ 4) : state+a ≠ output := by omega
    have sep' : state ≠ output := by omega
    have neq (a b : ℤ) (h : a ≠ b) : state+a ≠ state+b := by omega
    change exec P (t+4+1) (e+47) mid = _
    rw [exec,show P.getD (e+47) .reject = .store (state+1) 0 from e47]
    simp only [hptr,tileBatchUpdate]
    change exec P (t+3+1) (e+48) _ = _
    rw [exec,show P.getD (e+48) .reject = .add state state (state+3) from e48]
    simp only [tileBatchUpdate,Function.update_of_ne sep',Function.update_of_ne (sep 3 (by decide)),hu]
    change exec P (t+2+1) (e+49) _ = _
    rw [exec,show P.getD (e+49) .reject = .add (state+1) (state+1) (state+3) from e49]
    simp only [tileBatchUpdate,Function.update_of_ne (show state+1 ≠ state by omega),
      Function.update_of_ne (show state+3 ≠ state by omega),Function.update_of_ne (sep 1 (by decide)),
      Function.update_of_ne (sep 3 (by decide)),hu]
    change exec P (t+1+1) (e+50) _ = _
    rw [exec,show P.getD (e+50) .reject = .add (state+2) (state+2) (state+3) from e50]
    simp only [tileBatchUpdate,Function.update_of_ne (neq 2 1 (by decide)),
      Function.update_of_ne (neq 3 1 (by decide)),Function.update_of_ne (show state+2 ≠ state by omega),
      Function.update_of_ne (show state+3 ≠ state by omega),Function.update_of_ne (sep 2 (by decide)),
      Function.update_of_ne (sep 3 (by decide)),hu]
    rw [exec,show P.getD (e+51) .reject = .bltz (state+4) e from e51]
    simp only [Function.update_of_ne (neq 4 2 (by decide)),Function.update_of_ne (neq 4 1 (by decide)),
      Function.update_of_ne (show state+4 ≠ state by omega),
      Function.update_of_ne (sep 4 (by decide)),hj,ite_true]
    rfl
  rw [hpref] at hstart
  refine ⟨next,hstart.trans (hmid.trans hend),?_,?_,?_,?_,?_⟩
  · simpa [next,tileBatchAdvance,show output ≠ state by omega,show output ≠ state+1 by omega,
      show output ≠ state+2 by omega] using hval
  · simp [next,tileBatchAdvance,show state ≠ state+1 by omega, show state ≠ state+2 by omega,
      show mid state = m state by simpa using hregs 0 (by decide) (by decide)]
  · simp [next,tileBatchAdvance,show state+1 ≠ state+2 by omega,hregs 1 (by decide) (by decide)]
  · simp [next,tileBatchAdvance,hregs 2 (by decide) (by decide)]
  · intro z hz ho h0 h1 h2 h6
    simpa [next,tileBatchAdvance,ho,h0,h1,h2] using hsame z hz h6


/-- Prepared request table with immutable source addresses and scaled values. -/
structure SelectorTileBatch {w : ℕ} (d : SelectorTileBatchReadDivisor w) where
  state : ℤ
  requests : ℤ
  results : ℤ
  count : ℕ
  source : ℕ → ℤ
  value : ℕ → ℤ
  stateLower : 10 ≤ state
  stateFrame : ∀ z, state ≤ z → z < state+12 → d.Protected z
  requestLower : state+12 ≤ requests
  resultLower : requests+count ≤ results
  addressUpper : results+count < (2 : ℤ)^(w-1)
  requestFrame : ∀ j : ℕ, j < count → d.Protected (requests+j)
  resultFrame : ∀ j : ℕ, j < count → d.Protected (results+j)
  sourceFrame : ∀ j : ℕ, j < count → d.Protected (source j)
  sourceOutsideState : ∀ j : ℕ, j < count → source j < state ∨ state+12 ≤ source j
  sourceOutsideResults : ∀ j : ℕ, j < count → source j < results ∨ results+count ≤ source j
  sourceWord : ∀ j : ℕ, j < count → source j < (2 : ℤ)^(w-1)
  valueBits : ∀ j : ℕ, j < count → (value j).natAbs < 2^d.bits
  scaledWord : ∀ j : ℕ, j < count →
    (((d.divisor : ℤ)*value j).natAbs : ℤ) < (2 : ℤ)^(w-1)

namespace SelectorTileBatch

structure Ready {w : ℕ} {d : SelectorTileBatchReadDivisor w}
    (b : SelectorTileBatch d) (m : ℤ → BitVec w) (done : ℕ) : Prop where
  reqPtr : m b.state = BitVec.ofInt w (b.requests+done)
  outPtr : m (b.state+1) = BitVec.ofInt w (b.results+done)
  counter : m (b.state+2) = BitVec.ofInt w ((done : ℤ)-b.count)
  unit : m (b.state+3) = 1
  jump : (m (b.state+4)).toInt < 0
  division : d.Ready b.state m
  request : ∀ j : ℕ, j < b.count → m (b.requests+j) = BitVec.ofInt w (b.source j)
  scaled : ∀ j : ℕ, j < b.count → m (b.source j) = BitVec.ofInt w ((d.divisor : ℤ)*b.value j)
  output : ∀ j : ℕ, j < done → (m (b.results+j)).toInt = b.value j

end SelectorTileBatch


private theorem SelectorTileBatch.step {w : ℕ} {d : SelectorTileBatchReadDivisor w}
    (b : SelectorTileBatch d) (before after : List Instr)
    (m : ℤ → BitVec w) (j t : ℕ) (hj : j < b.count) (h : b.Ready m j) :
    let P := before ++ selectorTileBatchRead before.length b.state ++ after
    ∃ next, exec P (t+(16*d.bits+31)) before.length m = exec P t before.length next ∧
      b.Ready next (j+1) ∧
      (∀ z, (z < 0 ∨ d.Protected z) → z ≠ b.results+j → z ≠ b.state → z ≠ b.state+1 →
        z ≠ b.state+2 → z ≠ b.state+6 → next z = m z) := by
  have hpow : 0 < (2 : ℤ)^(w-1) := by positivity
  have hreq : (m b.state).toInt = b.requests+j := by
    rw [h.reqPtr,BitVec.toInt_ofInt_eq_self d.word] <;>
      have := b.addressUpper <;> have := b.resultLower <;>
      have := b.requestLower <;> have := b.stateLower <;> omega
  have hout : (m (b.state+1)).toInt = b.results+j := by
    rw [h.outPtr,BitVec.toInt_ofInt_eq_self d.word] <;>
      have := b.addressUpper <;> have := b.resultLower <;>
      have := b.requestLower <;> have := b.stateLower <;> omega
  have hcount : (m (b.state+2)).toInt < 0 := by
    rw [h.counter,BitVec.toInt_ofInt_eq_self d.word] <;>
      have := b.addressUpper <;> have := b.resultLower <;>
      have := b.requestLower <;> have := b.stateLower <;> omega
  have hsource := b.sourceOutsideState j hj
  have ho := b.resultLower
  have hr := b.requestLower
  obtain ⟨next,he,hval,hreqNext,houtNext,hcNext,hframe⟩ :=
    selectorTileBatchRead_step before after d b.state (b.requests+j) (b.results+j)
      (b.source j) ((d.divisor : ℤ)*b.value j) (b.value j) m t
      b.stateLower b.stateFrame (by omega) (b.sourceFrame j hj).1 (by omega) (b.sourceWord j hj)
      hreq hout (h.request j hj) (h.scaled j hj) h.unit hcount h.jump h.division
      rfl (b.valueBits j hj) (b.scaledWord j hj)
  have hreg (a : ℤ) (h₀ : 3 ≤ a) (h₁₁ : a ≤ 11) (hne : a ≠ 6) :
      next (b.state+a) = m (b.state+a) :=
    hframe _ (Or.inr (b.stateFrame _ (by omega) (by omega))) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hstep (z : ℤ) :
      BitVec.ofInt w z + 1 = BitVec.ofInt w (z+1) :=
    (BitVec.ofInt_add z 1).symm
  refine ⟨next,he,⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,hframe⟩
  · rw [hreqNext,h.reqPtr,hstep]
    congr 1
    omega
  · rw [houtNext,h.outPtr,hstep]
    congr 1
    omega
  · rw [hcNext,h.counter,hstep]
    congr 1
    omega
  · rw [hreg 3 (by decide) (by decide) (by decide),h.unit]
  · rw [hreg 4 (by decide) (by decide) (by decide)]
    exact h.jump
  · exact ⟨(hreg 7 (by decide) (by decide) (by decide)).trans h.division.divisor,
      (hreg 8 (by decide) (by decide) (by decide)).trans h.division.bits,
      (hreg 9 (by decide) (by decide) (by decide)).trans h.division.unit,
      (hreg 10 (by decide) (by decide) (by decide)).trans h.division.table,
      by rw [hreg 11 (by decide) (by decide) (by decide)]; exact h.division.jump⟩
  · intro k hk
    rw [hframe _ (Or.inr (b.requestFrame k hk)) (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact h.request k hk
  · intro k hk
    have hs := b.sourceOutsideState k hk
    have ht := b.sourceOutsideResults k hk
    rw [hframe _ (Or.inr (b.sourceFrame k hk)) (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact h.scaled k hk
  · intro k hk
    by_cases heq : k = j
    · subst k
      exact hval
    · rw [hframe _ (Or.inr (b.resultFrame k (by omega))) (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact h.output k (by omega)


/-- The actual fixed loop decodes each selected output exactly, with one division
and one write per request and no repeated multiplication work. -/
theorem SelectorTileBatch.continue {w : ℕ} {d : SelectorTileBatchReadDivisor w}
    (b : SelectorTileBatch d) (before after : List Instr) (m : ℤ → BitVec w) (t : ℕ)
    (ready : b.Ready m 0) :
    let P := before ++ selectorTileBatchRead before.length b.state ++ after
    ∃ next,
      exec P (t+(16*d.bits+31)*b.count+2) before.length m =
        exec P t (before.length+52) next ∧ b.Ready next b.count ∧
      (∀ z, (z < 0 ∨ d.Protected z) → (z < b.results ∨ b.results+b.count ≤ z) →
        z ≠ b.state → z ≠ b.state+1 → z ≠ b.state+2 → z ≠ b.state+6 → next z = m z) := by
  let P := before ++ selectorTileBatchRead before.length b.state ++ after
  let cost := 16*d.bits+31
  have run (remaining j : ℕ) (hcount : j+remaining = b.count) (m : ℤ → BitVec w)
      (hready : b.Ready m j) :
      ∃ next, exec P (t+cost*remaining+2) before.length m = exec P t (before.length+52) next ∧
        b.Ready next b.count ∧
        (∀ z, (z < 0 ∨ d.Protected z) → (z < b.results ∨ b.results+b.count ≤ z) →
          z ≠ b.state → z ≠ b.state+1 → z ≠ b.state+2 → z ≠ b.state+6 → next z = m z) := by
    induction remaining generalizing j m with
    | zero =>
      have hj : j = b.count := by omega
      subst j
      have hcounter : 0 ≤ (m (b.state+2)).toInt := by simp [hready.counter]
      refine ⟨m,?_,hready,fun _ _ _ _ _ _ _ => rfl⟩
      simpa [P] using selectorTileBatchRead_stop before after b.state m t hcounter hready.jump
    | succ remaining ih =>
      obtain ⟨mid,he,hm,hstep⟩ := b.step before after m j (t+cost*remaining+2) (by omega) hready
      obtain ⟨next,hend,hnext,hframe⟩ := ih (j+1) (by omega) mid hm
      refine ⟨next,?_,hnext,?_⟩
      · rw [show t+cost*(remaining+1)+2 = t+cost*remaining+2+cost by rw [Nat.mul_succ]; omega]
        exact he.trans hend
      · intro z hz hout h₀ h₁ h₂ h₆
        exact (hframe z hz hout h₀ h₁ h₂ h₆).trans (hstep z hz (by omega) h₀ h₁ h₂ h₆)
  exact run b.count 0 (by omega) m ready

/-- Single tile-core launch followed by the packed selected-output scan. -/
def selectorRectangularTileBatchRead (entry : ℕ) (dispatch : SelectorTileDispatch)
    (state : ℤ) : List Instr :=
  selectorRectangularTileCore entry dispatch ++ selectorTileBatchRead (entry+906) state

@[simp] theorem selectorRectangularTileBatchRead_length
    (entry : ℕ) (dispatch : SelectorTileDispatch) (state : ℤ) :
    (selectorRectangularTileBatchRead entry dispatch state).length = 958 := by
  simp [selectorRectangularTileBatchRead]

set_option maxRecDepth 4096 in
/-- Compose a verified tile-core launch with the fixed batch reader. The core
continuation establishes the request-table ABI in its final memory. -/
theorem selectorRectangularTileBatchRead_continue {w : ℕ} {d : SelectorTileBatchReadDivisor w}
    (b : SelectorTileBatch d) (dispatch : SelectorTileDispatch) (before after : List Instr)
    (m : ℤ → BitVec w) (coreFuel t : ℕ)
    (hcore :
      let P := before ++ selectorRectangularTileBatchRead before.length dispatch b.state ++ after
      ∃ mid, exec P (t+(16*d.bits+31)*b.count+2+coreFuel) before.length m =
        exec P (t+(16*d.bits+31)*b.count+2) (before.length+906) mid ∧ b.Ready mid 0) :
    let P := before ++ selectorRectangularTileBatchRead before.length dispatch b.state ++ after
    ∃ next, exec P (t+(16*d.bits+31)*b.count+2+coreFuel) before.length m =
      exec P t (before.length+958) next ∧ b.Ready next b.count := by
  let pre := before ++ selectorRectangularTileCore before.length dispatch
  have hp : pre.length = before.length+906 := by simp [pre,selectorRectangularTileCore_length]
  obtain ⟨mid,he,hr⟩ := hcore
  obtain ⟨next,hf,hready,_⟩ := b.continue pre after mid t hr
  rw [hp,show before.length+906+52 = before.length+958 by omega] at hf
  refine ⟨next,he.trans ?_,hready⟩
  simpa only [pre,List.append_assoc,selectorRectangularTileBatchRead] using hf

/-- Separately charge the shared tile startup and its requested output reads. -/
theorem selectorTileBatchReadFuel_logRate
    {w i k j r inner : ℕ}
    {cL : SelectorGeneratorConfig w r (i*k)} {cR : SelectorGeneratorConfig w r (k*j)}
    {cO : SelectorGeneratorConfig w (i*j) r}
    (pL : SelectorTilePhase cL) (pR : SelectorTilePhase cR) (pO : SelectorTilePhase cO)
    (f : RectangularBilinearFormula ℤ (Fin i) (Fin k) (Fin j) (Fin r))
    (W : ℝ) (bits requests : ℕ)
    (hL : cL.depth = (Nat.log k inner).succ) (hR : cR.depth = cL.depth) (hO : cO.depth = cL.depth)
    (hinner : 0 < inner) (hik : i*k ≤ r) (hkj : k*j ≤ r) (hij : i*j ≤ r)
    (hr : 0 < r) (hW : 0 ≤ W) (hrank : (r : ℝ) ≤ (k : ℝ)^W) :
    let n := cL.depth
    let Fl := pL.fuel (fun t p => f.leftWeight t (finProdFinEquiv.symm p))
    let Fr := pR.fuel (fun t p => f.rightWeight t (finProdFinEquiv.symm p))
    let Fo := pO.fuel (fun p t => f.outputWeight (finProdFinEquiv.symm p) t)
    ((Fl+Fr+(10*r^n+9)+Fo+((16*bits+31)*requests+2) : ℕ) : ℝ) ≤
      (selectorBilinearMachineCoefficient i k j r n+45*n+232 : ℕ) *
        (k : ℝ)^W*(inner : ℝ)^W + ((16*bits+31)*requests+2 : ℕ) := by
  dsimp only
  rw [Nat.cast_add]
  apply add_le_add_left
  have h := selectorTileReadFuel_logRate pL pR pO f W 0 hL hR hO hinner hik hkj hij hr hW hrank
  dsimp only at h
  simp only [Nat.mul_zero,Nat.add_zero] at h
  exact le_trans (by exact_mod_cast (Nat.le_add_right _ _)) h

end APSPResearch


end

/-! ### merged from `SelectorTileBatchLayout` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true
namespace APSPResearch

open EndStatement

/-- Immutable metadata needed by a batch, with its cursors still at zero. -/
structure SelectorTileBatch.Prepared {w : ℕ} {d : SelectorTileBatchReadDivisor w}
    (b : SelectorTileBatch d) (m : ℤ → BitVec w) : Prop where
  reqPtr : m b.state = BitVec.ofInt w b.requests
  outPtr : m (b.state+1) = BitVec.ofInt w b.results
  counter : m (b.state+2) = BitVec.ofInt w (-(b.count : ℤ))
  unit : m (b.state+3) = 1
  jump : (m (b.state+4)).toInt < 0
  division : d.Ready b.state m
  request : ∀ j : ℕ, j < b.count → m (b.requests+j) = BitVec.ofInt w (b.source j)

private theorem SelectorTileBatch.Prepared.transport {w : ℕ} {d : SelectorTileBatchReadDivisor w}
    (b : SelectorTileBatch d) {m next : ℤ → BitVec w} (hp : b.Prepared m)
    (hstate : ∀ k : ℕ, k < 12 → next (b.state+k) = m (b.state+k))
    (hrequests : ∀ k : ℕ, k < b.count → next (b.requests+k) = m (b.requests+k))
    (hscaled : ∀ k : ℕ, k < b.count → next (b.source k) =
      BitVec.ofInt w ((d.divisor : ℤ)*b.value k)) :
    b.Ready next 0 := by
  have hcell (k : ℤ) (hk : 0 ≤ k) (hlt : k < 12) : next (b.state+k) = m (b.state+k) := by
    have hk' : k.toNat < 12 := by omega
    simpa only [Int.toNat_of_nonneg hk] using hstate k.toNat hk'
  refine ⟨?_,?_,?_,?_,?_,?_,?_,hscaled,by omega⟩
  · simpa using (hcell 0 (by decide) (by decide)).trans (by simpa using hp.reqPtr)
  · simpa using (hcell 1 (by decide) (by decide)).trans hp.outPtr
  · simpa using (hcell 2 (by decide) (by decide)).trans hp.counter
  · exact (hcell 3 (by decide) (by decide)).trans hp.unit
  · rw [hcell 4 (by decide) (by decide)]
    exact hp.jump
  · exact ⟨(hcell 7 (by decide) (by decide)).trans hp.division.divisor,
      (hcell 8 (by decide) (by decide)).trans hp.division.bits,
      (hcell 9 (by decide) (by decide)).trans hp.division.unit,
      (hcell 10 (by decide) (by decide)).trans hp.division.table,
      by rw [hcell 11 (by decide) (by decide)]; exact hp.division.jump⟩
  · intro j hj
    exact (hrequests j hj).trans (hp.request j hj)


set_option maxRecDepth 4096 in
/-- Execute the geometric tile core once, then decode every requested matrix
entry from its exact scaled output using the fixed batch reader. -/
theorem selectorRectangularTileBatchRead_layout_continue {w i k j r : ℕ}
    {cL : SelectorGeneratorConfig w r (i*k)} {cR : SelectorGeneratorConfig w r (k*j)}
    {cO : SelectorGeneratorConfig w (i*j) r}
    (pL : SelectorTilePhase cL) (pR : SelectorTilePhase cR) (pO : SelectorTilePhase cO)
    (layout : SelectorRectangularTileLayout pL pR pO) (F : ScaledIntegerSelectorFormula i k j r)
    {d : SelectorTileBatchReadDivisor w} (b : SelectorTileBatch d)
    (inputL inputR : ℕ → ℤ)
    (A : Matrix (Fin cO.depth → Fin i) (Fin cO.depth → Fin k) ℤ)
    (B : Matrix (Fin cO.depth → Fin k) (Fin cO.depth → Fin j) ℤ)
    (rows : ℕ → (Fin cO.depth → Fin i)) (cols : ℕ → (Fin cO.depth → Fin j))
    (before after : List Instr) (m : ℤ → BitVec w) (t : ℕ)
    (hLeft : pL.StaticReady (fun t p => F.formula.leftWeight t (finProdFinEquiv.symm p)) m)
    (hInputL : pL.InputReady inputL m)
    (hRight : pR.StaticReady (fun t p => F.formula.rightWeight t (finProdFinEquiv.symm p)) m)
    (hInputR : pR.InputReady inputR m)
    (hOutput : pO.StaticReady (fun p t => F.formula.outputWeight (finProdFinEquiv.symm p) t) m)
    (hProductDesc : SelectorMetadataLoaded m layout.productDesc
      (selectorProductDescriptorWords pL.outputStart pR.outputStart layout.productArray (r^cL.depth)))
    (hPack : b.Prepared m)
    (metaLow metaHigh : ℕ)
    (hStaticState : ∀ a : ℕ, a < 12 → (metaLow : ℤ) ≤ b.state+a ∧ b.state+a < metaHigh)
    (hStaticRequests : ∀ a : ℕ, a < b.count → (metaLow : ℤ) ≤ b.requests+a ∧ b.requests+a < metaHigh)
    (hLeftProtects : SelectorTileProtectedInterval pL metaLow metaHigh)
    (hRightProtects : SelectorTileProtectedInterval pR metaLow metaHigh)
    (hOutputProtects : SelectorTileProtectedInterval pO metaLow metaHigh)
    (hProductApart : metaHigh ≤ layout.productArray ∨ layout.productArray+r^cL.depth ≤ metaLow)
    (hScale : (d.divisor : ℤ) = F.scale^cO.depth)
    (hSource : ∀ a : ℕ, a < b.count →
      b.source a = selectorTraceAddress (i*j) r cO.depth pO.base
        (finFunctionFinEquiv (fun s => finProdFinEquiv (rows a s,cols a s))))
    (hValue : ∀ a : ℕ, a < b.count → b.value a = (A*B) (rows a) (cols a))
    (hAligned : ∀ x : Fin cO.depth → Fin r,
      selectorTileProductInput pL pR
        (fun t p => F.formula.leftWeight t (finProdFinEquiv.symm p))
        (fun t p => F.formula.rightWeight t (finProdFinEquiv.symm p))
        inputL inputR layout.sameDepth layout.productArray
        (pO.inputBase+pO.stride*(finFunctionFinEquiv x).val) =
          alignedTensorLinearPower (fun t p => F.formula.leftWeight t (finProdFinEquiv.symm p))
            cO.depth (fun p => selectorTraceReadMatrices A B (Sum.inl p)) x *
          alignedTensorLinearPower (fun t p => F.formula.rightWeight t (finProdFinEquiv.symm p))
            cO.depth (fun p => selectorTraceReadMatrices A B (Sum.inr p)) x) :
    let dispatch : SelectorTileDispatch := ⟨pL.pointer,pR.pointer,layout.productDesc,pO.pointer⟩
    let coreFuel := pL.fuel (fun t p => F.formula.leftWeight t (finProdFinEquiv.symm p)) +
      pR.fuel (fun t p => F.formula.rightWeight t (finProdFinEquiv.symm p)) +
      (10*r^cL.depth+9) + pO.fuel (fun p t => F.formula.outputWeight (finProdFinEquiv.symm p) t)
    let P := before ++ selectorRectangularTileBatchRead before.length dispatch b.state ++ after
    ∃ next, exec P (t+(16*d.bits+31)*b.count+2+coreFuel) before.length m =
      exec P t (before.length+958) next ∧
      (∀ a : ℕ, a < b.count → (next (b.results+a)).toInt = (A*B) (rows a) (cols a)) ∧
      (∀ z : ℤ, (metaLow : ℤ) ≤ z → z < metaHigh → d.Protected z →
        (z < b.results ∨ b.results+b.count ≤ z) →
        z ≠ b.state → z ≠ b.state+1 → z ≠ b.state+2 → z ≠ b.state+6 → next z = m z) ∧
      (∀ z : ℤ, z < 0 → next z = m z) ∧
      (∀ x : ℕ, ((pL.Protected x ∧ pR.Protected x ∧ pO.Protected x ∧
          (x < layout.productArray ∨ layout.productArray+r^cL.depth ≤ x)) ∨
        (pL.ProtectedSuffix x ∧ pR.ProtectedSuffix x ∧ pO.ProtectedSuffix x ∧
          layout.productArray+r^cL.depth ≤ x)) →
        d.Protected x → ((x : ℤ) < b.results ∨ b.results+b.count ≤ (x : ℤ)) →
        (x : ℤ) ≠ b.state → (x : ℤ) ≠ b.state+1 →
        (x : ℤ) ≠ b.state+2 → (x : ℤ) ≠ b.state+6 → next x = m x) := by
  let dispatch : SelectorTileDispatch := ⟨pL.pointer,pR.pointer,layout.productDesc,pO.pointer⟩
  let postCore := selectorTileBatchRead (before.length+906) b.state ++ after
  have hPreservation {next : ℤ → BitVec w}
      (h : ∀ x : ℕ, pL.Protected x → pR.Protected x → pO.Protected x →
        (x < layout.productArray ∨ layout.productArray+r^cL.depth ≤ x) → next x = m x)
      (x : ℤ) (hlo : (metaLow : ℤ) ≤ x) (hhi : x < metaHigh) : next x = m x := by
    have hx0 : 0 ≤ x := by omega
    let xn := x.toNat
    have hx : (xn : ℤ) = x := Int.toNat_of_nonneg hx0
    have hl : metaLow ≤ xn := by omega
    have hh : xn < metaHigh := by omega
    calc
      next x = next xn := by rw [hx]
      _ = m xn := h xn (hLeftProtects.protect hl hh) (hRightProtects.protect hl hh)
        (hOutputProtects.protect hl hh) (by omega)
      _ = m x := by rw [hx]
  let pre := before ++ selectorRectangularTileCore before.length dispatch
  have hp : pre.length = before.length+906 := by simp [pre,selectorRectangularTileCore_length]
  obtain ⟨mid,hcore,hout,hframe,hNegCore,hSuffix⟩ := selectorRectangularTileCore_layout_continue
    pL pR pO layout F.formula inputL inputR before postCore m (t+(16*d.bits+31)*b.count+2)
    hLeft hInputL hRight hInputR hOutput hProductDesc
  have hready := hPack.transport b (next := mid)
    (fun a ha => hPreservation hframe _ (hStaticState a ha).1 (hStaticState a ha).2)
    (fun a ha => hPreservation hframe _ (hStaticRequests a ha).1 (hStaticRequests a ha).2) (by
      intro a ha
      rw [hSource a ha,hScale,hValue a ha]
      exact F.tileOutput_exact cO pO _ mid A B hout hAligned (rows a) (cols a))
  obtain ⟨next,he,hDone,hReadFrame⟩ := b.continue pre after mid t hready
  rw [hp,show before.length+906+52 = before.length+958 by omega] at he
  refine ⟨next,?_,fun a ha => (hDone.output a ha).trans (hValue a ha),?_,?_,?_⟩
  · simpa only [pre,selectorRectangularTileBatchRead,List.append_assoc,dispatch,postCore] using
      hcore.trans (by simpa only [pre,List.append_assoc] using he)
  · intro z hlo hhi hprotected hresult h0 h1 h2 h6
    exact (hReadFrame z (Or.inr hprotected) hresult h0 h1 h2 h6).trans (hPreservation hframe z hlo hhi)
  · intro z hz
    have hstate := b.stateLower
    have hreq := b.requestLower
    have hres := b.resultLower
    exact (hReadFrame z (Or.inl hz) (Or.inl (by omega)) (by omega) (by omega) (by omega)
      (by omega)).trans (hNegCore z hz)
  · intro x hProtection hDiv hResult h0 h1 h2 h6
    apply (hReadFrame x (Or.inr hDiv) hResult h0 h1 h2 h6).trans
    rcases hProtection with ⟨hL,hR,hO,hProd⟩ | ⟨hL,hR,hO,hProd⟩
    · exact hframe x hL hR hO hProd
    · exact hSuffix x hL hR hO hProd



set_option backward.isDefEq.respectTransparency false in
/-- The rank products presented to the output transform are exactly the dense
matrix tensor contractions when the arena input arrays follow radix order. -/
theorem SelectorTileArena.productInput_aligned {w : ℕ} (p : SelectorTileArena) (h : p.Fits w)
    (F : ScaledIntegerSelectorFormula p.rows p.inner p.cols p.rank)
    (inputL inputR : ℕ → ℤ)
    (A : Matrix (Fin p.depth → Fin p.rows) (Fin p.depth → Fin p.inner) ℤ)
    (B : Matrix (Fin p.depth → Fin p.inner) (Fin p.depth → Fin p.cols) ℤ)
    (hPackL : ∀ x : Fin p.depth → Fin p.leftWidth,
      inputL (p.leftInput+(finFunctionFinEquiv x).val) = selectorTraceReadMatrices A B (Sum.inl x))
    (hPackR : ∀ x : Fin p.depth → Fin p.rightWidth,
      inputR (p.rightInput+(finFunctionFinEquiv x).val) = selectorTraceReadMatrices A B (Sum.inr x))
    (x : Fin p.depth → Fin p.rank) :
    selectorTileProductInput (p.leftPhase h) (p.rightPhase h)
      (fun t a => F.formula.leftWeight t (finProdFinEquiv.symm a))
      (fun t a => F.formula.rightWeight t (finProdFinEquiv.symm a))
      inputL inputR (p.layout h).sameDepth (p.layout h).productArray
      ((p.outputPhase h).inputBase+(p.outputPhase h).stride*(finFunctionFinEquiv x).val) =
      alignedTensorLinearPower (fun t a => F.formula.leftWeight t (finProdFinEquiv.symm a))
        p.depth (fun a => selectorTraceReadMatrices A B (Sum.inl a)) x *
      alignedTensorLinearPower (fun t a => F.formula.rightWeight t (finProdFinEquiv.symm a))
        p.depth (fun a => selectorTraceReadMatrices A B (Sum.inr a)) x := by
  have ho : (p.outputPhase h).inputBase+(p.outputPhase h).stride*(finFunctionFinEquiv x).val =
      (p.layout h).productArray+(finFunctionFinEquiv x).val := by
    change p.products+1*(finFunctionFinEquiv x).val = p.products+(finFunctionFinEquiv x).val
    rw [one_mul]
  rw [ho]
  refine Eq.trans (selectorTileProductInput_at (p.leftPhase h) (p.rightPhase h)
    (fun t a => F.formula.leftWeight t (finProdFinEquiv.symm a))
    (fun t a => F.formula.rightWeight t (finProdFinEquiv.symm a))
    inputL inputR (p.layout h).sameDepth (p.layout h).productArray (finFunctionFinEquiv x)) ?_
  have hl (z : Fin p.depth → Fin p.leftWidth) :
      inputL ((p.leftPhase h).inputBase+(p.leftPhase h).stride*(finFunctionFinEquiv z).val) =
        selectorTraceReadMatrices A B (Sum.inl z) := by
    change inputL (p.leftInput+1*(finFunctionFinEquiv z).val) = _
    rw [one_mul,hPackL]
  have hr (z : Fin p.depth → Fin p.rightWidth) :
      inputR ((p.rightPhase h).inputBase+(p.rightPhase h).stride*(finFunctionFinEquiv z).val) =
        selectorTraceReadMatrices A B (Sum.inr z) := by
    change inputR (p.rightInput+1*(finFunctionFinEquiv z).val) = _
    rw [one_mul,hPackR]
  unfold SelectorTilePhase.valueAt
  have hl' : (fun word : Fin (p.leftConfig h).depth → Fin p.leftWidth =>
      inputL ((p.leftPhase h).inputBase+(p.leftPhase h).stride*(finFunctionFinEquiv word).val)) =
      fun a => selectorTraceReadMatrices A B (Sum.inl a) := funext hl
  have hr' : (fun word : Fin (p.rightConfig h).depth → Fin p.rightWidth =>
      inputR ((p.rightPhase h).inputBase+(p.rightPhase h).stride*(finFunctionFinEquiv word).val)) =
      fun a => selectorTraceReadMatrices A B (Sum.inr a) := funext hr
  let left : Fin p.rank → Fin p.leftWidth → ℤ :=
    fun t a => F.formula.leftWeight t (finProdFinEquiv.symm a)
  let right : Fin p.rank → Fin p.rightWidth → ℤ :=
    fun t a => F.formula.rightWeight t (finProdFinEquiv.symm a)
  let x' : Fin p.depth → Fin p.rank := finFunctionFinEquiv.symm (finFunctionFinEquiv x)
  change alignedTensorLinearPower left p.depth _ x' * alignedTensorLinearPower right p.depth _ x' =
    alignedTensorLinearPower left p.depth _ x * alignedTensorLinearPower right p.depth _ x
  have hx : x' = x := Equiv.symm_apply_apply finFunctionFinEquiv x
  rw [hx,hl',hr']


/-- Launch a prepared batch against the concrete arena after an operation
that changed only memory below it. -/
theorem SelectorTileArena.runBatchAfterPrefix {w : ℕ} (p : SelectorTileArena) (h : p.Fits w)
    (F : ScaledIntegerSelectorFormula p.rows p.inner p.cols p.rank)
    {d : SelectorTileBatchReadDivisor w} (b : SelectorTileBatch d)
    (inputL inputR : ℕ → ℤ)
    (A : Matrix (Fin p.depth → Fin p.rows) (Fin p.depth → Fin p.inner) ℤ)
    (B : Matrix (Fin p.depth → Fin p.inner) (Fin p.depth → Fin p.cols) ℤ)
    (rows : ℕ → (Fin p.depth → Fin p.rows)) (cols : ℕ → (Fin p.depth → Fin p.cols))
    (before after : List Instr) (m gathered : ℤ → BitVec w) (t : ℕ)
    (hload : SelectorMetadataLoaded m p.metadata.start (p.packedMetadata h))
    (hcoefL : ∀ (i : Fin p.rank) (j : Fin p.leftWidth),
      m ((p.leftCoef:ℤ)+i.val*p.leftWidth+j.val) = BitVec.ofInt w (F.formula.leftWeight i (finProdFinEquiv.symm j)))
    (hcoefR : ∀ (i : Fin p.rank) (j : Fin p.rightWidth),
      m ((p.rightCoef:ℤ)+i.val*p.rightWidth+j.val) = BitVec.ofInt w (F.formula.rightWeight i (finProdFinEquiv.symm j)))
    (hcoefO : ∀ (i : Fin p.outWidth) (j : Fin p.rank),
      m ((p.outCoef:ℤ)+i.val*p.rank+j.val) = BitVec.ofInt w (F.formula.outputWeight (finProdFinEquiv.symm i) j))
    (hinL : (p.leftPhase h).InputReady inputL m) (hinR : (p.rightPhase h).InputReady inputR m)
    (hFrame : ∀ z : ℤ, (p.start : ℤ) ≤ z → gathered z = m z)
    (hPrepared : b.Prepared gathered)
    (hMeta : 46 ≤ b.state) (hReqEnd : b.requests+b.count ≤ (p.start : ℤ))
    (hScale : (d.divisor : ℤ) = F.scale^p.depth)
    (hSource : ∀ a : ℕ, a < b.count →
      b.source a = selectorTraceAddress (p.rows*p.cols) p.rank p.depth p.outputWork
        (finFunctionFinEquiv (fun s => finProdFinEquiv (rows a s,cols a s))))
    (hValue : ∀ a : ℕ, a < b.count → b.value a = (A*B) (rows a) (cols a))
    (hPackL : ∀ x : Fin p.depth → Fin p.leftWidth,
      inputL (p.leftInput+(finFunctionFinEquiv x).val) = selectorTraceReadMatrices A B (Sum.inl x))
    (hPackR : ∀ x : Fin p.depth → Fin p.rightWidth,
      inputR (p.rightInput+(finFunctionFinEquiv x).val) = selectorTraceReadMatrices A B (Sum.inr x)) :
    let pL := p.leftPhase h
    let pR := p.rightPhase h
    let pO := p.outputPhase h
    let dispatch : SelectorTileDispatch := ⟨pL.pointer,pR.pointer,(p.layout h).productDesc,pO.pointer⟩
    let coreFuel := pL.fuel (fun t j => F.formula.leftWeight t (finProdFinEquiv.symm j)) +
      pR.fuel (fun t j => F.formula.rightWeight t (finProdFinEquiv.symm j)) +
      (10*p.rank^p.depth+9) + pO.fuel (fun j t => F.formula.outputWeight (finProdFinEquiv.symm j) t)
    let P := before ++ selectorRectangularTileBatchRead before.length dispatch b.state ++ after
    ∃ next, exec P (t+(16*d.bits+31)*b.count+2+coreFuel) before.length gathered =
      exec P t (before.length+958) next ∧
      (∀ a : ℕ, a < b.count → (next (b.results+a)).toInt = (A*B) (rows a) (cols a)) ∧
      (∀ z : ℤ, (b.state.toNat : ℤ) ≤ z → z < p.start → d.Protected z →
        (z < b.results ∨ b.results+b.count ≤ z) →
        z ≠ b.state → z ≠ b.state+1 → z ≠ b.state+2 → z ≠ b.state+6 → next z = gathered z) ∧
      (∀ z : ℤ, z < 0 → next z = gathered z) := by
  obtain ⟨hL,hR,hO,hProd,hInL,hInR⟩ := p.launchInputs_transport h
    _ _ _ inputL inputR hload hcoefL hcoefR hcoefO hinL hinR hFrame
  have hLow : 46 ≤ b.state.toNat := by omega
  obtain ⟨hpL,hpR,hpO,hpProd⟩ := p.protects_prefix h hLow
  have hLS := b.requestLower
  obtain ⟨next,hExec,hValues,hFrame',hNeg,_⟩ := selectorRectangularTileBatchRead_layout_continue
    (p.leftPhase h) (p.rightPhase h) (p.outputPhase h) (p.layout h) F b inputL inputR
    A B rows cols before after gathered t hL hInL hR hInR hO hProd hPrepared
    b.state.toNat p.start (by intro a ha; omega) (by intro a ha; omega)
    hpL hpR hpO (Or.inl hpProd) hScale hSource hValue
    (p.productInput_aligned h F inputL inputR A B hPackL hPackR)
  exact ⟨next,hExec,hValues,hFrame',hNeg⟩

set_option maxRecDepth 4096 in
set_option backward.isDefEq.respectTransparency false in
/-- The batch code has no arena-dependent instruction operands. Only the
memory contents of the fixed dispatch and reader control cells vary. -/
theorem SelectorTileArena.runBatchFixed {w : ℕ} (p : SelectorTileArena) (h : p.Fits w)
    (F : ScaledIntegerSelectorFormula p.rows p.inner p.cols p.rank)
    {d : SelectorTileBatchReadDivisor w} (b : SelectorTileBatch d)
    (inputL inputR : ℕ → ℤ)
    (A : Matrix (Fin p.depth → Fin p.rows) (Fin p.depth → Fin p.inner) ℤ)
    (B : Matrix (Fin p.depth → Fin p.inner) (Fin p.depth → Fin p.cols) ℤ)
    (rows : ℕ → (Fin p.depth → Fin p.rows)) (cols : ℕ → (Fin p.depth → Fin p.cols))
    (before after : List Instr) (m gathered : ℤ → BitVec w) (t : ℕ)
    (hload : SelectorMetadataLoaded m p.metadata.start (p.packedMetadata h))
    (hcoefL : ∀ (i : Fin p.rank) (j : Fin p.leftWidth),
      m ((p.leftCoef:ℤ)+i.val*p.leftWidth+j.val) = BitVec.ofInt w (F.formula.leftWeight i (finProdFinEquiv.symm j)))
    (hcoefR : ∀ (i : Fin p.rank) (j : Fin p.rightWidth),
      m ((p.rightCoef:ℤ)+i.val*p.rightWidth+j.val) = BitVec.ofInt w (F.formula.rightWeight i (finProdFinEquiv.symm j)))
    (hcoefO : ∀ (i : Fin p.outWidth) (j : Fin p.rank),
      m ((p.outCoef:ℤ)+i.val*p.rank+j.val) = BitVec.ofInt w (F.formula.outputWeight (finProdFinEquiv.symm i) j))
    (hinL : (p.leftPhase h).InputReady inputL m) (hinR : (p.rightPhase h).InputReady inputR m)
    (hStart : 55 ≤ p.start)
    (hPtrL : gathered 46 = BitVec.ofInt w (((p.leftPhase h).descriptor : ℤ)+14))
    (hPtrR : gathered 47 = BitVec.ofInt w (((p.rightPhase h).descriptor : ℤ)+14))
    (hPtrO : gathered 48 = BitVec.ofInt w (((p.outputPhase h).descriptor : ℤ)+14))
    (hProd : SelectorMetadataLoaded gathered 49
      (selectorProductDescriptorWords (p.leftPhase h).outputStart
        (p.rightPhase h).outputStart p.products (p.rank^p.depth)))
    (hFrame : ∀ z : ℤ, (p.start : ℤ) ≤ z → gathered z = m z)
    (hPrepared : b.Prepared gathered)
    (hMeta : b.state = 65) (hReqEnd : b.requests+b.count ≤ (p.start : ℤ))
    (hScale : (d.divisor : ℤ) = F.scale^p.depth)
    (hSource : ∀ a : ℕ, a < b.count →
      b.source a = selectorTraceAddress (p.rows*p.cols) p.rank p.depth p.outputWork
        (finFunctionFinEquiv (fun s => finProdFinEquiv (rows a s,cols a s))))
    (hValue : ∀ a : ℕ, a < b.count → b.value a = (A*B) (rows a) (cols a))
    (hPackL : ∀ x : Fin p.depth → Fin p.leftWidth,
      inputL (p.leftInput+(finFunctionFinEquiv x).val) = selectorTraceReadMatrices A B (Sum.inl x))
    (hPackR : ∀ x : Fin p.depth → Fin p.rightWidth,
      inputR (p.rightInput+(finFunctionFinEquiv x).val) = selectorTraceReadMatrices A B (Sum.inr x)) :
    let pL := p.leftPhase h
    let pR := p.rightPhase h
    let pO := p.outputPhase h
    let dispatch : SelectorTileDispatch := ⟨46,47,49,48⟩
    let coreFuel := pL.fuel (fun t j => F.formula.leftWeight t (finProdFinEquiv.symm j)) +
      pR.fuel (fun t j => F.formula.rightWeight t (finProdFinEquiv.symm j)) +
      (10*p.rank^p.depth+9) + pO.fuel (fun j t => F.formula.outputWeight (finProdFinEquiv.symm j) t)
    let P := before ++ selectorRectangularTileBatchRead before.length dispatch 65 ++ after
    ∃ next, exec P (t+(16*d.bits+31)*b.count+2+coreFuel) before.length gathered =
      exec P t (before.length+958) next ∧
      (∀ a : ℕ, a < b.count → (next (b.results+a)).toInt = (A*B) (rows a) (cols a)) ∧
      (∀ z : ℤ, 46 ≤ z → z < p.start → d.Protected z →
        (z < b.results ∨ b.results+b.count ≤ z) →
        z ≠ b.state → z ≠ b.state+1 → z ≠ b.state+2 → z ≠ b.state+6 → next z = gathered z) ∧
      (∀ z : ℤ, z < 0 → next z = gathered z) ∧
      (∀ x : ℕ, ((pL.Protected x ∧ pR.Protected x ∧ pO.Protected x ∧
          (x < p.products ∨ p.products+p.rank^p.depth ≤ x)) ∨
        (pL.ProtectedSuffix x ∧ pR.ProtectedSuffix x ∧ pO.ProtectedSuffix x ∧
          p.products+p.rank^p.depth ≤ x)) →
        d.Protected x → ((x : ℤ) < b.results ∨ b.results+b.count ≤ (x : ℤ)) →
        (x : ℤ) ≠ b.state → (x : ℤ) ≠ b.state+1 →
        (x : ℤ) ≠ b.state+2 → (x : ℤ) ≠ b.state+6 → next x = gathered x) := by
  obtain ⟨hL,hR,hO,_,hInL,hInR⟩ := p.launchInputs_transport h
    _ _ _ inputL inputR hload hcoefL hcoefR hcoefO hinL hinR hFrame
  obtain ⟨hpL,hpR,hpO,hpProd⟩ := p.protects_prefix h (lo := 46) le_rfl
  have hLS := b.requestLower
  have hCode := selectorRectangularTileBatchRead_layout_continue
    ((p.leftPhase h).withPointer 46 (by decide))
    ((p.rightPhase h).withPointer 47 (by decide))
    ((p.outputPhase h).withPointer 48 (by decide))
    (p.fixedDispatchLayout h hStart) F b inputL inputR A B rows cols before after gathered t
    (hL.withPointer 46 (by decide) hPtrL) hInL
    (hR.withPointer 47 (by decide) hPtrR) hInR
    (hO.withPointer 48 (by decide) hPtrO) hProd hPrepared 46 p.start
    (by intro a ha; omega) (by intro a ha; omega)
    (hpL.withPointer 46 (by decide)) (hpR.withPointer 47 (by decide)) (hpO.withPointer 48 (by decide))
    (Or.inl hpProd) hScale hSource hValue
    (p.productInput_aligned h F inputL inputR A B hPackL hPackR)
  have hDesc : (p.fixedDispatchLayout h hStart).productDesc = 49 := rfl
  have hDepth : (p.leftConfig h).depth = p.depth := rfl
  simpa only [hMeta,hDesc,hDepth,SelectorTilePhase.withPointer,SelectorTilePhase.fuel,
    SelectorTilePhase.Protected,SelectorTilePhase.ProtectedSuffix,
    SelectorTileArena.fixedDispatchLayout,SelectorTileArena.layout,
    Nat.cast_ofNat] using! hCode

end APSPResearch

end

/-! ### merged from `SelectorTileAddressRAM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- Registers 10–15 hold the row quotient, column quotient, tile stride,
row remainder, column remainder, and tile width. Pack addresses into 16 and 17. -/
def selectorTileAddressPack : List EndStatement.Instr :=
  [.mul 16 10 12, .add 16 16 11, .mul 17 13 15, .add 17 17 14]

theorem selectorTileAddressPack_continue {w : ℕ}
    (before after : List EndStatement.Instr) (t : ℕ) (m : ℤ → BitVec w)
    (rq cq stride rr cr width : ℕ)
    (hrq : m 10 = BitVec.ofInt w rq) (hcq : m 11 = BitVec.ofInt w cq)
    (hs : m 12 = BitVec.ofInt w stride) (hrr : m 13 = BitVec.ofInt w rr)
    (hcr : m 14 = BitVec.ofInt w cr) (hw : m 15 = BitVec.ofInt w width) :
    let P := before ++ selectorTileAddressPack ++ after
    EndStatement.exec P (t+4) before.length m =
      EndStatement.exec P t (before.length+4) (fun z =>
        if z = 17 then BitVec.ofInt w (rr*width+cr : ℕ)
        else if z = 16 then BitVec.ofInt w (rq*stride+cq : ℕ)
        else m z) := by
  dsimp only
  have hc (j : ℕ) (hj : j < 4) :
      (before ++ selectorTileAddressPack ++ after).getD (before.length+j) .reject =
        selectorTileAddressPack.getD j .reject := by
    rw [List.append_assoc, List.getD_append_right before _ _ _ (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left]
    have hj' : j < selectorTileAddressPack.length := by simpa [selectorTileAddressPack] using hj
    simp only [List.getD, List.getElem?_append_left hj']
  have h0 : _ = EndStatement.Instr.mul 16 10 12 := hc 0 (by decide)
  have h1 : _ = EndStatement.Instr.add 16 16 11 := hc 1 (by decide)
  have h2 : _ = EndStatement.Instr.mul 17 13 15 := hc 2 (by decide)
  have h3 : _ = EndStatement.Instr.add 17 17 14 := hc 3 (by decide)
  simp only [Nat.add_zero] at h0
  rw [show t+4 = (((t+1)+1)+1)+1 by omega]
  simp only [EndStatement.exec, h0, h1, h2, h3, Nat.add_assoc, Int.reduceEq,
    ite_false, ite_true, hrq, hcq, hs, hrr, hcr, hw]
  simp [BitVec.ofInt_add, BitVec.ofInt_mul]
  congr 1
  funext z
  by_cases h17 : z = 17 <;> by_cases h16 : z = 16 <;> simp [h17,h16]

/-- The finite tile geometry makes the packed machine words usable as
signed RAM addresses and confines the memory change to the two result cells. -/
theorem selectorTileAddressPack_continue_exact {w rows cols height width : ℕ}
    (before after : List EndStatement.Instr) (t : ℕ) (m : ℤ → BitVec w)
    (u : Fin rows) (v : Fin cols) (hh : 0 < height) (hw : 0 < width) (hword : 0 < w)
    (htileFit : (((rows ⌈/⌉ height)*(cols ⌈/⌉ width) : ℕ) : ℤ) ≤ 2^(w-1))
    (hoffFit : ((height*width : ℕ) : ℤ) ≤ 2^(w-1))
    (hrq : m 10 = BitVec.ofInt w (u.val/height : ℕ))
    (hcq : m 11 = BitVec.ofInt w (v.val/width : ℕ))
    (hs : m 12 = BitVec.ofInt w (cols ⌈/⌉ width : ℕ))
    (hrr : m 13 = BitVec.ofInt w (u.val%height : ℕ))
    (hcr : m 14 = BitVec.ofInt w (v.val%width : ℕ))
    (hwidth : m 15 = BitVec.ofInt w width) :
    let P := before ++ selectorTileAddressPack ++ after
    ∃ result, EndStatement.exec P (t+4) before.length m =
      EndStatement.exec P t (before.length+4) result ∧
      (result 16).toInt = (u.val/height*(cols ⌈/⌉ width) + v.val/width : ℕ) ∧
      (result 17).toInt = (u.val%height*width + v.val%width : ℕ) ∧
      ∀ z, z ≠ 16 → z ≠ 17 → result z = m z := by
  dsimp only
  obtain ⟨htile, hoff⟩ := selectorTileAddress_bounds hh hw u v
  have htile' : ((u.val/height*(cols ⌈/⌉ width) + v.val/width : ℕ) : ℤ) < 2^(w-1) :=
    (by exact_mod_cast htile : (_ : ℤ) < _).trans_le htileFit
  have hoff' : ((u.val%height*width + v.val%width : ℕ) : ℤ) < 2^(w-1) :=
    (by exact_mod_cast hoff : (_ : ℤ) < _).trans_le hoffFit
  have hp : (0 : ℤ) ≤ 2^(w-1) := by positivity
  refine ⟨_, selectorTileAddressPack_continue before after t m _ _ _ _ _ _
    hrq hcq hs hrr hcr hwidth, ?_, ?_, ?_⟩
  · simp only [Int.reduceEq, ite_false, ite_true]
    exact BitVec.toInt_ofInt_eq_self hword (le_trans (neg_nonpos.mpr hp) (Int.natCast_nonneg _)) htile'
  · simp only [ite_true]
    exact BitVec.toInt_ofInt_eq_self hword (le_trans (neg_nonpos.mpr hp) (Int.natCast_nonneg _)) hoff'
  · intro z hz16 hz17
    simp [hz16,hz17]

/-- Transfer the gathered Light memory segment to the request field of the
raw batch reader's invariant. Only the shared request segment needs to agree. -/
theorem selectorGatherTileReads_batchRequests {w : ℕ} {d : SelectorTileBatchReadDivisor w}
    (batch : SelectorTileBatch d) {μ : ℕ → ℤ} {m : ℤ → BitVec w}
    {dst tile : ℕ} {request offset : ℕ → ℕ}
    (hrequests : batch.requests = (dst : ℤ))
    (hsource : ∀ j < batch.count, batch.source j = ((tile+offset (request j) : ℕ) : ℤ))
    (hgather : ∀ j < batch.count, μ (dst+j) = ((tile+offset (request j) : ℕ) : ℤ))
    (hshared : ∀ j < batch.count, m ((dst+j : ℕ) : ℤ) = BitVec.ofInt w (μ (dst+j))) :
    ∀ j : ℕ, j < batch.count → m (batch.requests+j) = BitVec.ofInt w (batch.source j) := by
  intro j hj
  rw [hrequests, ← Int.natCast_add, hshared j hj, hgather j hj, hsource j hj]

/-- Gather one pointer using the request cursor, offset table base, tile
base, and destination cursor in registers 10 through 13. -/
def selectorGatherReadWord : List EndStatement.Instr :=
  [.load 18 10, .add 18 11 18, .load 18 18, .add 18 12 18, .store 13 18]

theorem selectorGatherReadWord_continue {w : ℕ}
    (before after : List EndStatement.Instr) (t : ℕ) (m : ℤ → BitVec w)
    (cursor offsets tile output request offset : ℤ) (hword : 0 < w)
    (hcursor : (m 10).toInt = cursor) (hbase : m 11 = BitVec.ofInt w offsets)
    (htile : m 12 = BitVec.ofInt w tile) (hout : (m 13).toInt = output)
    (hrequest : m cursor = BitVec.ofInt w request)
    (hoffset : m (offsets+request) = BitVec.ofInt w offset)
    (hprotect : offsets+request ≠ 18)
    (hlo : -(2 : ℤ)^(w-1) ≤ offsets+request) (hhi : offsets+request < 2^(w-1)) :
    let P := before ++ selectorGatherReadWord ++ after
    EndStatement.exec P (t+5) before.length m =
      EndStatement.exec P t (before.length+5) (fun z =>
        if z = output then BitVec.ofInt w (tile+offset)
        else if z = 18 then BitVec.ofInt w (tile+offset)
        else m z) := by
  dsimp only
  have hc (j : ℕ) (hj : j < 5) :
      (before ++ selectorGatherReadWord ++ after).getD (before.length+j) .reject =
        selectorGatherReadWord.getD j .reject := by
    simp only [List.getD, List.append_assoc,
      List.getElem?_append_right (Nat.le_add_right before.length j), Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left (by simpa [selectorGatherReadWord] using hj)]
  have h0 : _ = EndStatement.Instr.load 18 10 := hc 0 (by decide)
  have h1 : _ = EndStatement.Instr.add 18 11 18 := hc 1 (by decide)
  have h2 : _ = EndStatement.Instr.load 18 18 := hc 2 (by decide)
  have h3 : _ = EndStatement.Instr.add 18 12 18 := hc 3 (by decide)
  have h4 : _ = EndStatement.Instr.store 13 18 := hc 4 (by decide)
  simp only [Nat.add_zero] at h0
  rw [show t+5 = ((((t+1)+1)+1)+1)+1 by omega]
  simp only [EndStatement.exec, h0, h1, h2, h3, h4, Nat.add_assoc, Int.reduceEq,
    ite_false, ite_true, hcursor, hbase, htile, hout, hrequest,
    ← BitVec.ofInt_add, BitVec.toInt_ofInt_eq_self hword hlo hhi, hoffset]
  congr 1
  funext z
  by_cases ho : z = output <;> by_cases hs : z = 18 <;> simp [ho,hs,hprotect,BitVec.ofInt_add]

/-- Registers 14, 15, and 19 hold the negative remaining count, a
negative jump flag, and one. Advance both cursors after each gathered word. -/
def selectorGatherReadLoop (entry : ℕ) : List EndStatement.Instr :=
  [.bltz 14 (entry+2), .bltz 15 (entry+11)] ++ selectorGatherReadWord ++
    [.add 10 10 19, .add 13 13 19, .add 14 14 19, .bltz 15 entry]

@[simp] theorem selectorGatherReadLoop_length (entry : ℕ) :
    (selectorGatherReadLoop entry).length = 11 := rfl

theorem selectorGatherReadLoop_step {w : ℕ}
    (before after : List EndStatement.Instr) (t : ℕ) (m : ℤ → BitVec w)
    (cursor offsets tile output request offset : ℤ) (hword : 0 < w)
    (hcursor : (m 10).toInt = cursor) (hbase : m 11 = BitVec.ofInt w offsets)
    (htile : m 12 = BitVec.ofInt w tile) (hout : (m 13).toInt = output)
    (hrequest : m cursor = BitVec.ofInt w request)
    (hoffset : m (offsets+request) = BitVec.ofInt w offset)
    (hprotect : offsets+request ≠ 18)
    (hlo : -(2 : ℤ)^(w-1) ≤ offsets+request) (hhi : offsets+request < 2^(w-1))
    (hcount : (m 14).toInt < 0) (hjump : (m 15).toInt < 0)
    (houtFrame : output ≠ 10 ∧ output ≠ 13 ∧ output ≠ 14 ∧ output ≠ 15 ∧ output ≠ 19) :
    let P := before ++ selectorGatherReadLoop before.length ++ after
    EndStatement.exec P (t+10) before.length m =
      EndStatement.exec P t before.length (fun z =>
        if z = 14 then m 14 + m 19
        else if z = 13 then m 13 + m 19
        else if z = 10 then m 10 + m 19
        else if z = output ∨ z = 18 then BitVec.ofInt w (tile+offset)
        else m z) := by
  dsimp only
  let prefixCode := before ++ [.bltz 14 (before.length+2), .bltz 15 (before.length+11)]
  let suffixCode := [.add 10 10 19, .add 13 13 19, .add 14 14 19, .bltz 15 before.length] ++ after
  have hp : prefixCode.length = before.length+2 := by simp [prefixCode]
  have hpcode : before ++ selectorGatherReadLoop before.length ++ after =
      prefixCode ++ selectorGatherReadWord ++ suffixCode := by
    simp [selectorGatherReadLoop, prefixCode, suffixCode, List.append_assoc]
  have hc (j : ℕ) (hj : j < 11) :
      (before ++ selectorGatherReadLoop before.length ++ after).getD (before.length+j) .reject =
        (selectorGatherReadLoop before.length).getD j .reject := by
    simp only [List.getD, List.append_assoc,
      List.getElem?_append_right (Nat.le_add_right before.length j), Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left (by simpa using hj)]
  have h0 : _ = EndStatement.Instr.bltz 14 (before.length+2) := hc 0 (by decide)
  have h7 : _ = EndStatement.Instr.add 10 10 19 := hc 7 (by decide)
  have h8 : _ = EndStatement.Instr.add 13 13 19 := hc 8 (by decide)
  have h9 : _ = EndStatement.Instr.add 14 14 19 := hc 9 (by decide)
  have h10 : _ = EndStatement.Instr.bltz 15 before.length := hc 10 (by decide)
  simp only [Nat.add_zero] at h0
  rw [show t+10 = (t+4+5)+1 by omega, EndStatement.exec, h0]
  simp only [if_pos hcount]
  have hg := selectorGatherReadWord_continue prefixCode suffixCode (t+4) m cursor offsets tile
    output request offset hword hcursor hbase htile hout hrequest hoffset hprotect hlo hhi
  dsimp only at hg
  rw [hp, ← hpcode] at hg
  rw [hg, show before.length+2+5 = before.length+7 by omega,
    show t+4 = (((t+1)+1)+1)+1 by omega]
  rcases houtFrame with ⟨h10o,h13o,h14o,h15o,h19o⟩
  simp only [EndStatement.exec, h7,h8,h9,h10,Nat.add_assoc, Int.reduceEq,
    ite_true,ite_false, Ne.symm h10o, Ne.symm h13o, Ne.symm h14o, Ne.symm h15o,
    Ne.symm h19o, if_pos hjump]
  congr 1
  funext z
  simp only [ite_or]

/-- Iterate the fixed gather loop and leave its two exit tests in the fuel
budget. The invariant can retain the already written pointer prefix. -/
theorem selectorGatherReadLoop_continue {w : ℕ}
    (before after : List EndStatement.Instr) (count t : ℕ) (m : ℤ → BitVec w)
    (inv : ℕ → (ℤ → BitVec w) → Prop) (hinit : inv 0 m)
    (hstep : ∀ j < count, ∀ mem, inv j mem → ∀ fuel,
      ∃ next, inv (j+1) next ∧
        EndStatement.exec (before ++ selectorGatherReadLoop before.length ++ after)
          (fuel+10) before.length mem =
        EndStatement.exec (before ++ selectorGatherReadLoop before.length ++ after)
          fuel before.length next)
    (hexit : ∀ mem, inv count mem → 0 ≤ (mem 14).toInt ∧ (mem 15).toInt < 0) :
    let P := before ++ selectorGatherReadLoop before.length ++ after
    ∃ next, inv count next ∧ EndStatement.exec P (t+10*count+2) before.length m =
      EndStatement.exec P t (before.length+11) next := by
  let P := before ++ selectorGatherReadLoop before.length ++ after
  have h0 : P.getD before.length .reject = .bltz 14 (before.length+2) := by
    simp [P, selectorGatherReadLoop, List.append_assoc, List.getD_append_right]
  have h1 : P.getD (before.length+1) .reject = .bltz 15 (before.length+11) := by
    simp [P, selectorGatherReadLoop, List.append_assoc, List.getD_append_right]
  have hrun (remaining j : ℕ) (hj : j+remaining = count) (mem : ℤ → BitVec w)
      (hm : inv j mem) :
      ∃ next, inv count next ∧ EndStatement.exec P (t+10*remaining+2) before.length mem =
        EndStatement.exec P t (before.length+11) next := by
    induction remaining generalizing j mem with
    | zero =>
      have heq : j = count := by omega
      subst j
      obtain ⟨hn,hneg⟩ := hexit mem hm
      refine ⟨mem,hm,?_⟩
      rw [show t+10*0+2 = (t+1)+1 by omega]
      simp only [EndStatement.exec,h0,h1,if_neg (not_lt.mpr hn),if_pos hneg]
    | succ remaining ih =>
      obtain ⟨next,hinv,he⟩ := hstep j (by omega) mem hm (t+10*remaining+2)
      obtain ⟨result,hresult,he'⟩ := ih (j+1) (by omega) next hinv
      refine ⟨result,hresult,?_⟩
      rw [show t+10*(remaining+1)+2 = (t+10*remaining+2)+10 by omega]
      exact he.trans he'
  exact hrun count 0 (by omega) m hinit

/-- Gather a complete bucket from two disjoint input segments. The cursor
cells are prepared by the caller, and the output is in batch-reader order. -/
theorem selectorGatherReadLoop_continue_packed {w : ℕ}
    (before after : List EndStatement.Instr) (count t : ℕ) (m : ℤ → BitVec w)
    (ids offsets tile dst : ℤ) (request offset : ℕ → ℤ)
    (hword : 0 < w) (hcountFit : (count : ℤ) ≤ 2^(w-1))
    (hids : 20 ≤ ids) (hdst : 20 ≤ dst)
    (hiEnd : ids+count < 2^(w-1)) (hdEnd : dst+count < 2^(w-1))
    (hiApart : ids+count ≤ dst ∨ dst+count ≤ ids)
    (hrow : ∀ j < count, m (ids+j) = BitVec.ofInt w (request j))
    (hoff : ∀ j < count, m (offsets+request j) = BitVec.ofInt w (offset j))
    (hoffAddr : ∀ j < count, 20 ≤ offsets+request j ∧ offsets+request j < 2^(w-1) ∧
      (offsets+request j < dst ∨ dst+count ≤ offsets+request j))
    (h10 : m 10 = BitVec.ofInt w ids) (h11 : m 11 = BitVec.ofInt w offsets)
    (h12 : m 12 = BitVec.ofInt w tile) (h13 : m 13 = BitVec.ofInt w dst)
    (h14 : m 14 = BitVec.ofInt w (-(count : ℤ))) (h15 : (m 15).toInt < 0)
    (h19 : m 19 = BitVec.ofInt w 1) :
    let P := before ++ selectorGatherReadLoop before.length ++ after
    ∃ next, EndStatement.exec P (t+10*count+2) before.length m =
      EndStatement.exec P t (before.length+11) next ∧
      (∀ j < count, next (dst+j) = BitVec.ofInt w (tile+offset j)) ∧
      ∀ z, z ≠ 10 → z ≠ 13 → z ≠ 14 → z ≠ 18 →
        (z < dst ∨ dst+count ≤ z) → next z = m z := by
  let inv := fun (j : ℕ) (mem : ℤ → BitVec w) =>
    mem 10 = BitVec.ofInt w (ids+j) ∧ mem 13 = BitVec.ofInt w (dst+j) ∧
    mem 14 = BitVec.ofInt w ((j : ℤ)-count) ∧
    (∀ k : ℕ, k < j → mem (dst+k) = BitVec.ofInt w (tile+offset k)) ∧
    ∀ z, z ≠ 10 → z ≠ 13 → z ≠ 14 → z ≠ 18 →
      (z < dst ∨ dst+count ≤ z) → mem z = m z
  have hpow : (0 : ℤ) < 2^(w-1) := by positivity
  have hinit : inv 0 m := by
    refine ⟨by simpa using h10, by simpa using h13, by simpa using h14, ?_, ?_⟩
    · omega
    · intros
      rfl
  have hstep (j : ℕ) (hj : j < count) (mem : ℤ → BitVec w) (hm : inv j mem) (fuel : ℕ) :
      ∃ next, inv (j+1) next ∧
        EndStatement.exec (before ++ selectorGatherReadLoop before.length ++ after)
          (fuel+10) before.length mem =
        EndStatement.exec (before ++ selectorGatherReadLoop before.length ++ after)
          fuel before.length next := by
    obtain ⟨hcur,hout,hcounter,hprev,hframe⟩ := hm
    have input (z : ℤ) (hz : 20 ≤ z) (ha : z < dst ∨ dst+count ≤ z) :
        mem z = m z := hframe z (by omega) (by omega) (by omega) (by omega) ha
    have ctl (z : ℤ) (hz : z < 20) (h₀ : z ≠ 10) (h₁ : z ≠ 13)
        (h₂ : z ≠ 14) (h₃ : z ≠ 18) : mem z = m z :=
      hframe z h₀ h₁ h₂ h₃ (Or.inl (by omega))
    have hrow' := (input (ids+j) (by omega) (by omega)).trans (hrow j hj)
    obtain ⟨haddr,haddrFit,haddrApart⟩ := hoffAddr j hj
    have hoff' := (input _ haddr haddrApart).trans (hoff j hj)
    have hctr : (mem 14).toInt < 0 := by
      rw [hcounter, BitVec.toInt_ofInt_eq_self hword (by omega) (by omega)]
      omega
    have hunit := (ctl 19 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h19
    have hrun := selectorGatherReadLoop_step before after fuel mem (ids+j) offsets tile
      (dst+j) (request j) (offset j) hword
      (by rw [hcur, BitVec.toInt_ofInt_eq_self hword (by omega) (by omega)])
      ((ctl 11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h11)
      ((ctl 12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h12)
      (by rw [hout, BitVec.toInt_ofInt_eq_self hword (by omega) (by omega)])
      hrow' hoff' (by omega) (by omega) haddrFit hctr
      (by rw [ctl 15 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h15)
      (by omega)
    refine ⟨_, ?_, hrun⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [Int.reduceEq, ite_false, ite_true]
      rw [hcur,hunit,← BitVec.ofInt_add, Nat.cast_succ, add_assoc]
    · simp only [Int.reduceEq, ite_false, ite_true]
      rw [hout,hunit,← BitVec.ofInt_add, Nat.cast_succ, add_assoc]
    · simp only [ite_true, hcounter,hunit,← BitVec.ofInt_add, Nat.cast_succ]
      congr 1
      omega
    · intro k hk
      have hk10 : dst+(k : ℤ) ≠ 10 := by omega
      have hk13 : dst+(k : ℤ) ≠ 13 := by omega
      have hk14 : dst+(k : ℤ) ≠ 14 := by omega
      have hk18 : dst+(k : ℤ) ≠ 18 := by omega
      by_cases he : k = j
      · subst k
        simp [hk10,hk13,hk14]
      · have hne : dst+(k : ℤ) ≠ dst+j := by omega
        simp [hk10,hk13,hk14,hk18,hne,hprev k (by omega)]
    · intro z hz10 hz13 hz14 hz18 hz
      have hne : z ≠ dst+j := by omega
      simp [hz10,hz13,hz14,hz18,hne,hframe z hz10 hz13 hz14 hz18 hz]
  have hexit (mem : ℤ → BitVec w) (hm : inv count mem) :
      0 ≤ (mem 14).toInt ∧ (mem 15).toInt < 0 := by
    obtain ⟨_,_,hc,_,hf⟩ := hm
    exact ⟨by simp [hc], by rw [hf 15 (by decide) (by decide) (by decide) (by decide)
      (Or.inl (by omega))]; exact h15⟩
  obtain ⟨next,hn,he⟩ := selectorGatherReadLoop_continue before after count t m inv hinit hstep hexit
  exact ⟨next,he,hn.2.2.2.1,hn.2.2.2.2⟩

/-- The reader's metadata can be initialized before the gather. Its request
segment is filled by the gather and may initially contain arbitrary words. -/
theorem selectorGatheredBatch_prepared {w : ℕ} {d : SelectorTileBatchReadDivisor w}
    (b : SelectorTileBatch d) (m gathered : ℤ → BitVec w)
    (tile : ℤ) (offset : ℕ → ℤ) (hstate : 20 ≤ b.state)
    (hreq : m b.state = BitVec.ofInt w b.requests)
    (hout : m (b.state+1) = BitVec.ofInt w b.results)
    (hcount : m (b.state+2) = BitVec.ofInt w (-(b.count : ℤ)))
    (hunit : m (b.state+3) = 1) (hjump : (m (b.state+4)).toInt < 0)
    (hdiv : d.Ready b.state m)
    (hsource : ∀ j < b.count, b.source j = tile+offset j)
    (hrows : ∀ j : ℕ, j < b.count →
      gathered (b.requests+j) = BitVec.ofInt w (tile+offset j))
    (hframe : ∀ z, z ≠ 10 → z ≠ 13 → z ≠ 14 → z ≠ 18 →
      (z < b.requests ∨ b.requests+b.count ≤ z) → gathered z = m z) :
    b.Prepared gathered := by
  have hlimit := b.requestLower
  have hcell (k : ℤ) (hk : 0 ≤ k) (hk' : k < 12) :
      gathered (b.state+k) = m (b.state+k) :=
    hframe _ (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · simpa using (hcell 0 (by decide) (by decide)).trans (by simpa using hreq)
  · exact (hcell 1 (by decide) (by decide)).trans hout
  · exact (hcell 2 (by decide) (by decide)).trans hcount
  · exact (hcell 3 (by decide) (by decide)).trans hunit
  · rwa [hcell 4 (by decide) (by decide)]
  · exact ⟨(hcell 7 (by decide) (by decide)).trans hdiv.divisor,
      (hcell 8 (by decide) (by decide)).trans hdiv.bits,
      (hcell 9 (by decide) (by decide)).trans hdiv.unit,
      (hcell 10 (by decide) (by decide)).trans hdiv.table,
      by rw [hcell 11 (by decide) (by decide)]; exact hdiv.jump⟩
  · intro j hj
    rw [hrows j hj, hsource j hj]

/-- Gather request pointers, execute the shared tile, then decode the batch. -/
def selectorGatherAndRunTile (entry : ℕ) (dispatch : SelectorTileDispatch) (state : ℤ) :
    List EndStatement.Instr :=
  selectorGatherReadLoop entry ++ selectorRectangularTileBatchRead (entry+11) dispatch state

theorem selectorGatherAndRunTile_continue {w : ℕ} {d : SelectorTileBatchReadDivisor w}
    (b : SelectorTileBatch d) (dispatch : SelectorTileDispatch)
    (before after : List EndStatement.Instr) (coreFuel t : ℕ) (m : ℤ → BitVec w)
    (ids offsets tile dst : ℤ) (request offset : ℕ → ℤ)
    (hword : 0 < w) (hcountFit : (b.count : ℤ) ≤ 2^(w-1))
    (hids : 20 ≤ ids) (hdst : 20 ≤ dst)
    (hiEnd : ids+b.count < 2^(w-1)) (hdEnd : dst+b.count < 2^(w-1))
    (hiApart : ids+b.count ≤ dst ∨ dst+b.count ≤ ids)
    (hrow : ∀ j < b.count, m (ids+j) = BitVec.ofInt w (request j))
    (hoff : ∀ j < b.count, m (offsets+request j) = BitVec.ofInt w (offset j))
    (hoffAddr : ∀ j < b.count, 20 ≤ offsets+request j ∧ offsets+request j < 2^(w-1) ∧
      (offsets+request j < dst ∨ dst+b.count ≤ offsets+request j))
    (h10 : m 10 = BitVec.ofInt w ids) (h11 : m 11 = BitVec.ofInt w offsets)
    (h12 : m 12 = BitVec.ofInt w tile) (h13 : m 13 = BitVec.ofInt w dst)
    (h14 : m 14 = BitVec.ofInt w (-(b.count : ℤ))) (h15 : (m 15).toInt < 0)
    (h19 : m 19 = BitVec.ofInt w 1)
    (hrequestBase : dst = b.requests) (hstate : 20 ≤ b.state)
    (hreq : m b.state = BitVec.ofInt w b.requests)
    (hout : m (b.state+1) = BitVec.ofInt w b.results)
    (hcount : m (b.state+2) = BitVec.ofInt w (-(b.count : ℤ)))
    (hunit : m (b.state+3) = 1) (hjump : (m (b.state+4)).toInt < 0)
    (hdiv : d.Ready b.state m)
    (hsource : ∀ j < b.count, b.source j = tile+offset j)
    (Q : (ℤ → BitVec w) → Prop)
    (hlaunch : ∀ gathered, b.Prepared gathered →
      (∀ z, z ≠ 10 → z ≠ 13 → z ≠ 14 → z ≠ 18 →
        (z < dst ∨ dst+b.count ≤ z) → gathered z = m z) →
      let pre := before ++ selectorGatherReadLoop before.length
      let P := pre ++ selectorRectangularTileBatchRead pre.length dispatch b.state ++ after
      ∃ next, EndStatement.exec P (t+(16*d.bits+31)*b.count+2+coreFuel) pre.length gathered =
        EndStatement.exec P t (pre.length+958) next ∧ Q next) :
    let P := before ++ selectorGatherAndRunTile before.length dispatch b.state ++ after
    ∃ next, EndStatement.exec P
        ((t+(16*d.bits+31)*b.count+2+coreFuel)+10*b.count+2) before.length m =
      EndStatement.exec P t (before.length+969) next ∧ Q next := by
  let pre := before ++ selectorGatherReadLoop before.length
  let rest := selectorRectangularTileBatchRead (before.length+11) dispatch b.state
  have hp : pre.length = before.length+11 := by simp [pre]
  obtain ⟨gathered,hg,hrequests,hframe⟩ := selectorGatherReadLoop_continue_packed before
    (rest ++ after) b.count (t+(16*d.bits+31)*b.count+2+coreFuel) m
    ids offsets tile dst request offset hword hcountFit hids hdst hiEnd hdEnd hiApart
    hrow hoff hoffAddr h10 h11 h12 h13 h14 h15 h19
  have hpready := selectorGatheredBatch_prepared b m gathered tile offset hstate
    hreq hout hcount hunit hjump hdiv hsource
    (by simpa [hrequestBase] using hrequests) (by simpa [hrequestBase] using hframe)
  obtain ⟨next,he,hr⟩ := hlaunch gathered hpready hframe
  change EndStatement.exec (pre ++ selectorRectangularTileBatchRead pre.length dispatch b.state ++ after)
    _ pre.length gathered = EndStatement.exec _ t (pre.length+958) next at he
  rw [hp,show before.length+11+958 = before.length+969 by omega] at he
  refine ⟨next, ?_,hr⟩
  simpa only [pre,rest,selectorGatherAndRunTile,List.append_assoc] using hg.trans
    (by simpa only [pre,rest,List.append_assoc] using he)

/-- A gather leaves the entire tile input and descriptor interval intact
when the interval avoids the pointer output and reserved registers. -/
theorem selectorGather_preserves_tileInterval {w : ℕ}
    {m gathered : ℤ → BitVec w} {dst : ℤ} {count lo hi : ℕ}
    (hlo : 20 ≤ lo) (hapart : (hi : ℤ) ≤ dst ∨ dst+count ≤ (lo : ℤ))
    (hframe : ∀ z, z ≠ 10 → z ≠ 13 → z ≠ 14 → z ≠ 18 →
      (z < dst ∨ dst+count ≤ z) → gathered z = m z) :
    ∀ x : ℤ, (lo : ℤ) ≤ x → x < hi → gathered x = m x := by
  intro x hxlo hxhi
  exact hframe x (by omega) (by omega) (by omega) (by omega) (by omega)

theorem selectorGather_preserves_tilePhase {w a c : ℕ}
    {config : SelectorGeneratorConfig w a c} (p : SelectorTilePhase config)
    {m gathered : ℤ → BitVec w} {dst : ℤ} {count lo hi : ℕ}
    (weight : Fin a → Fin c → ℤ) (input : ℕ → ℤ)
    (hstatic : p.StaticReady weight m) (hinput : p.InputReady input m)
    (hspan : p.StaticSpan lo hi)
    (hinputSpan : ∀ x, p.footprint.readable x → lo ≤ x ∧ x < hi)
    (hlo : 20 ≤ lo) (hapart : (hi : ℤ) ≤ dst ∨ dst+count ≤ (lo : ℤ))
    (hframe : ∀ z, z ≠ 10 → z ≠ 13 → z ≠ 14 → z ≠ 18 →
      (z < dst ∨ dst+count ≤ z) → gathered z = m z) :
    p.StaticReady weight gathered ∧ p.InputReady input gathered := by
  have hregion := selectorGather_preserves_tileInterval hlo hapart hframe
  have hn (x : ℕ) (hl : lo ≤ x) (hh : x < hi) : gathered x = m x :=
    hregion x (by exact_mod_cast hl) (by exact_mod_cast hh)
  exact ⟨hstatic.transport hspan hn, fun x hx =>
    (hn x (hinputSpan x hx).1 (hinputSpan x hx).2).trans (hinput x hx)⟩

theorem selectorGather_preserves_tileMetadata {w : ℕ}
    {m gathered : ℤ → BitVec w} {dst base : ℤ} {count lo hi : ℕ} {words : List ℤ}
    (hloaded : SelectorMetadataLoaded m base words)
    (hspan : (lo : ℤ) ≤ base ∧ base+words.length ≤ (hi : ℤ))
    (hlo : 20 ≤ lo) (hapart : (hi : ℤ) ≤ dst ∨ dst+count ≤ (lo : ℤ))
    (hframe : ∀ z, z ≠ 10 → z ≠ 13 → z ≠ 14 → z ≠ 18 →
      (z < dst ∨ dst+count ≤ z) → gathered z = m z) :
    SelectorMetadataLoaded gathered base words := by
  have hregion := selectorGather_preserves_tileInterval hlo hapart hframe
  exact selectorMetadataLoaded_transport hloaded fun x hl hh =>
    hregion x (by omega) (by omega)

theorem SelectorTileArena.gatherAndRunBatch {w : ℕ} (p : SelectorTileArena) (h : p.Fits w)
    (F : ScaledIntegerSelectorFormula p.rows p.inner p.cols p.rank)
    {d : SelectorTileBatchReadDivisor w} (b : SelectorTileBatch d)
    (inputL inputR : ℕ → ℤ)
    (A : Matrix (Fin p.depth → Fin p.rows) (Fin p.depth → Fin p.inner) ℤ)
    (B : Matrix (Fin p.depth → Fin p.inner) (Fin p.depth → Fin p.cols) ℤ)
    (rows : ℕ → (Fin p.depth → Fin p.rows)) (cols : ℕ → (Fin p.depth → Fin p.cols))
    (before after : List EndStatement.Instr) (m : ℤ → BitVec w) (t : ℕ)
    (hload : SelectorMetadataLoaded m p.metadata.start (p.packedMetadata h))
    (hcoefL : ∀ (i : Fin p.rank) (j : Fin p.leftWidth),
      m ((p.leftCoef:ℤ)+i.val*p.leftWidth+j.val) = BitVec.ofInt w (F.formula.leftWeight i (finProdFinEquiv.symm j)))
    (hcoefR : ∀ (i : Fin p.rank) (j : Fin p.rightWidth),
      m ((p.rightCoef:ℤ)+i.val*p.rightWidth+j.val) = BitVec.ofInt w (F.formula.rightWeight i (finProdFinEquiv.symm j)))
    (hcoefO : ∀ (i : Fin p.outWidth) (j : Fin p.rank),
      m ((p.outCoef:ℤ)+i.val*p.rank+j.val) = BitVec.ofInt w (F.formula.outputWeight (finProdFinEquiv.symm i) j))
    (hinL : (p.leftPhase h).InputReady inputL m) (hinR : (p.rightPhase h).InputReady inputR m)
    (hMeta : 46 ≤ b.state) (hReqEnd : b.requests+b.count ≤ (p.start : ℤ))
    (hScale : (d.divisor : ℤ) = F.scale^p.depth)
    (hSource : ∀ a : ℕ, a < b.count →
      b.source a = selectorTraceAddress (p.rows*p.cols) p.rank p.depth p.outputWork
        (finFunctionFinEquiv (fun s => finProdFinEquiv (rows a s,cols a s))))
    (hValue : ∀ a : ℕ, a < b.count → b.value a = (A*B) (rows a) (cols a))
    (hPackL : ∀ x : Fin p.depth → Fin p.leftWidth,
      inputL (p.leftInput+(finFunctionFinEquiv x).val) = selectorTraceReadMatrices A B (Sum.inl x))
    (hPackR : ∀ x : Fin p.depth → Fin p.rightWidth,
      inputR (p.rightInput+(finFunctionFinEquiv x).val) = selectorTraceReadMatrices A B (Sum.inr x))
    (ids offsets tile : ℤ) (request offset : ℕ → ℤ)
    (hword : 0 < w) (hcountFit : (b.count : ℤ) ≤ 2^(w-1))
    (hids : 20 ≤ ids) (hdst : 20 ≤ b.requests)
    (hiEnd : ids+b.count < 2^(w-1)) (hdEnd : b.requests+b.count < 2^(w-1))
    (hiApart : ids+b.count ≤ b.requests ∨ b.requests+b.count ≤ ids)
    (hrow : ∀ j < b.count, m (ids+j) = BitVec.ofInt w (request j))
    (hoff : ∀ j < b.count, m (offsets+request j) = BitVec.ofInt w (offset j))
    (hoffAddr : ∀ j < b.count, 20 ≤ offsets+request j ∧ offsets+request j < 2^(w-1) ∧
      (offsets+request j < b.requests ∨ b.requests+b.count ≤ offsets+request j))
    (h10 : m 10 = BitVec.ofInt w ids) (h11 : m 11 = BitVec.ofInt w offsets)
    (h12 : m 12 = BitVec.ofInt w tile) (h13 : m 13 = BitVec.ofInt w b.requests)
    (h14 : m 14 = BitVec.ofInt w (-(b.count : ℤ))) (h15 : (m 15).toInt < 0)
    (h19 : m 19 = BitVec.ofInt w 1)
    (hreq : m b.state = BitVec.ofInt w b.requests)
    (hout : m (b.state+1) = BitVec.ofInt w b.results)
    (hcount : m (b.state+2) = BitVec.ofInt w (-(b.count : ℤ)))
    (hunit : m (b.state+3) = 1) (hjump : (m (b.state+4)).toInt < 0)
    (hdiv : d.Ready b.state m)
    (hsource : ∀ j < b.count, b.source j = tile+offset j) :
    let pL := p.leftPhase h
    let pR := p.rightPhase h
    let pO := p.outputPhase h
    let dispatch : SelectorTileDispatch := ⟨pL.pointer,pR.pointer,(p.layout h).productDesc,pO.pointer⟩
    let coreFuel := pL.fuel (fun t j => F.formula.leftWeight t (finProdFinEquiv.symm j)) +
      pR.fuel (fun t j => F.formula.rightWeight t (finProdFinEquiv.symm j)) +
      (10*p.rank^p.depth+9) + pO.fuel (fun j t => F.formula.outputWeight (finProdFinEquiv.symm j) t)
    let P := before ++ selectorGatherAndRunTile before.length dispatch b.state ++ after
    ∃ next, EndStatement.exec P ((t+(16*d.bits+31)*b.count+2+coreFuel)+10*b.count+2)
        before.length m = EndStatement.exec P t (before.length+969) next ∧
      (∀ a : ℕ, a < b.count → (next (b.results+a)).toInt = (A*B) (rows a) (cols a)) ∧
      (∀ z : ℤ, (b.state.toNat : ℤ) ≤ z → z < p.start → d.Protected z →
        (z < b.results ∨ b.results+b.count ≤ z) →
        (z < b.requests ∨ b.requests+b.count ≤ z) →
        z ≠ b.state → z ≠ b.state+1 → z ≠ b.state+2 → z ≠ b.state+6 → next z = m z) := by
  dsimp only
  refine selectorGatherAndRunTile_continue b _ before after _ t m ids offsets tile b.requests
    request offset hword hcountFit hids hdst hiEnd hdEnd hiApart hrow hoff hoffAddr
    h10 h11 h12 h13 h14 h15 h19 rfl (by omega) hreq hout hcount hunit hjump hdiv hsource _ ?_
  intro gathered hprepared hframe
  have hLow := h.low
  obtain ⟨next,he,hout,hpreserve,_⟩ := p.runBatchAfterPrefix h F b inputL inputR A B rows cols _ after m gathered t
    hload hcoefL hcoefR hcoefO hinL hinR
    (fun z hz => hframe z (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega)))
    hprepared hMeta hReqEnd hScale hSource hValue hPackL hPackR
  refine ⟨next,he,hout,?_⟩
  intro z hzlo hzhi hprotected hresults hrequests hz0 hz1 hz2 hz6
  exact (hpreserve z hzlo hzhi hprotected hresults hz0 hz1 hz2 hz6).trans
    (hframe z (by omega) (by omega) (by omega) (by omega) hrequests)

/-- Add one decoded contribution to its original request accumulator.
Registers 10, 11, and 12 hold the sorted ID cursor, value cursor, and
accumulator base. -/
def selectorScatterAddWord : List EndStatement.Instr :=
  [.load 18 10, .add 18 12 18, .load 16 18, .load 17 11, .add 16 16 17, .store 18 16]

theorem selectorScatterAddWord_continue {w : ℕ}
    (before after : List EndStatement.Instr) (t : ℕ) (m : ℤ → BitVec w)
    (idCursor valueCursor base request value : ℤ) (hw : 0 < w)
    (hid : (m 10).toInt = idCursor) (hv : (m 11).toInt = valueCursor)
    (hb : m 12 = BitVec.ofInt w base)
    (hreq : m idCursor = BitVec.ofInt w request)
    (hvalue : m valueCursor = BitVec.ofInt w value)
    (hvalueAddr : 20 ≤ valueCursor) (haddr : 20 ≤ base+request)
    (haddrFit : base+request < (2 : ℤ)^(w-1)) :
    let P := before ++ selectorScatterAddWord ++ after
    EndStatement.exec P (t+6) before.length m =
      EndStatement.exec P t (before.length+6) (fun z =>
        if z = base+request ∨ z = 16 then m (base+request) + BitVec.ofInt w value
        else if z = 17 then BitVec.ofInt w value
        else if z = 18 then BitVec.ofInt w (base+request)
        else m z) := by
  dsimp only
  have hc (j : ℕ) (hj : j < 6) :
      (before ++ selectorScatterAddWord ++ after).getD (before.length+j) .reject =
        selectorScatterAddWord.getD j .reject := by
    simp only [List.getD, List.append_assoc,
      List.getElem?_append_right (Nat.le_add_right before.length j), Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left (by simpa [selectorScatterAddWord] using hj)]
  have h0 : _ = EndStatement.Instr.load 18 10 := hc 0 (by decide)
  have h1 : _ = EndStatement.Instr.add 18 12 18 := hc 1 (by decide)
  have h2 : _ = EndStatement.Instr.load 16 18 := hc 2 (by decide)
  have h3 : _ = EndStatement.Instr.load 17 11 := hc 3 (by decide)
  have h4 : _ = EndStatement.Instr.add 16 16 17 := hc 4 (by decide)
  have h5 : _ = EndStatement.Instr.store 18 16 := hc 5 (by decide)
  have hpow : (0 : ℤ) ≤ 2^(w-1) := by positivity
  have hcast := BitVec.toInt_ofInt_eq_self hw (show -(2 : ℤ)^(w-1) ≤ base+request by omega) haddrFit
  have h18 : base+request ≠ 18 := by omega
  have hv16 : valueCursor ≠ 16 := by omega
  have hv18 : valueCursor ≠ 18 := by omega
  simp only [Nat.add_zero] at h0
  rw [show t+6 = (((((t+1)+1)+1)+1)+1)+1 by omega]
  simp only [EndStatement.exec,h0,h1,h2,h3,h4,h5,Nat.add_assoc,Int.reduceEq,ite_false,ite_true,
    hid,hv,hb,hreq,← BitVec.ofInt_add,hcast,h18,hv16,hv18,hvalue]
  congr 1
  funext z
  by_cases ht : z = base+request <;> by_cases h16 : z = 16 <;>
    by_cases h17 : z = 17 <;> by_cases h18' : z = 18 <;> simp [ht,h16,h17,h18']

/-- Walk the sorted ID and decoded value lists in lockstep, adding each
contribution to the current accumulator. -/
def selectorScatterAddLoop (entry : ℕ) : List EndStatement.Instr :=
  [.bltz 14 (entry+2), .bltz 15 (entry+12)] ++ selectorScatterAddWord ++
    [.add 10 10 19, .add 11 11 19, .add 14 14 19, .bltz 15 entry]

@[simp] theorem selectorScatterAddLoop_length (entry : ℕ) :
    (selectorScatterAddLoop entry).length = 12 := rfl

theorem selectorScatterAddLoop_step {w : ℕ}
    (before after : List EndStatement.Instr) (t : ℕ) (m : ℤ → BitVec w)
    (idCursor valueCursor base request value : ℤ) (hw : 0 < w)
    (hid : (m 10).toInt = idCursor) (hv : (m 11).toInt = valueCursor)
    (hb : m 12 = BitVec.ofInt w base)
    (hreq : m idCursor = BitVec.ofInt w request)
    (hvalue : m valueCursor = BitVec.ofInt w value)
    (hvalueAddr : 20 ≤ valueCursor) (haddr : 20 ≤ base+request)
    (haddrFit : base+request < (2 : ℤ)^(w-1))
    (hcount : (m 14).toInt < 0) (hjump : (m 15).toInt < 0) :
    let P := before ++ selectorScatterAddLoop before.length ++ after
    EndStatement.exec P (t+11) before.length m =
      EndStatement.exec P t before.length (fun z =>
        if z = 14 then m 14 + m 19
        else if z = 11 then m 11 + m 19
        else if z = 10 then m 10 + m 19
        else if z = base+request ∨ z = 16 then m (base+request) + BitVec.ofInt w value
        else if z = 17 then BitVec.ofInt w value
        else if z = 18 then BitVec.ofInt w (base+request)
        else m z) := by
  dsimp only
  let pre := before ++ [.bltz 14 (before.length+2), .bltz 15 (before.length+12)]
  let rest := [.add 10 10 19, .add 11 11 19, .add 14 14 19, .bltz 15 before.length] ++ after
  have hp : pre.length = before.length+2 := by simp [pre]
  have hcode : before ++ selectorScatterAddLoop before.length ++ after =
      pre ++ selectorScatterAddWord ++ rest := by
    simp [selectorScatterAddLoop, pre, rest, List.append_assoc]
  have hc (j : ℕ) (hj : j < 12) :
      (before ++ selectorScatterAddLoop before.length ++ after).getD (before.length+j) .reject =
        (selectorScatterAddLoop before.length).getD j .reject := by
    simp only [List.getD, List.append_assoc,
      List.getElem?_append_right (Nat.le_add_right before.length j), Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left (by simpa using hj)]
  have h0 : _ = EndStatement.Instr.bltz 14 (before.length+2) := hc 0 (by decide)
  have h8 : _ = EndStatement.Instr.add 10 10 19 := hc 8 (by decide)
  have h9 : _ = EndStatement.Instr.add 11 11 19 := hc 9 (by decide)
  have h10 : _ = EndStatement.Instr.add 14 14 19 := hc 10 (by decide)
  have h11 : _ = EndStatement.Instr.bltz 15 before.length := hc 11 (by decide)
  simp only [Nat.add_zero] at h0
  rw [show t+11 = (t+4+6)+1 by omega, EndStatement.exec, h0]
  simp only [if_pos hcount]
  have hg := selectorScatterAddWord_continue pre rest (t+4) m idCursor valueCursor base
    request value hw hid hv hb hreq hvalue hvalueAddr haddr haddrFit
  dsimp only at hg
  rw [hp, ← hcode] at hg
  rw [hg, show before.length+2+6 = before.length+8 by omega,
    show t+4 = (((t+1)+1)+1)+1 by omega]
  have ha10 : (10 : ℤ) ≠ base+request := by omega
  have ha11 : (11 : ℤ) ≠ base+request := by omega
  have ha14 : (14 : ℤ) ≠ base+request := by omega
  have ha15 : (15 : ℤ) ≠ base+request := by omega
  have ha19 : (19 : ℤ) ≠ base+request := by omega
  simp only [EndStatement.exec,h8,h9,h10,h11,Nat.add_assoc,Int.reduceEq,ite_false,ite_true,
    ha10,ha11,ha14,ha15,ha19,false_or,if_pos hjump]

/-- Iterate the fixed scatter loop and leave its two exit tests in the fuel
budget. The invariant can retain the accumulated contributions. -/
theorem selectorScatterAddLoop_continue {w : ℕ}
    (before after : List EndStatement.Instr) (count t : ℕ) (m : ℤ → BitVec w)
    (inv : ℕ → (ℤ → BitVec w) → Prop) (hinit : inv 0 m)
    (hstep : ∀ j < count, ∀ mem, inv j mem → ∀ fuel,
      ∃ next, inv (j+1) next ∧
        EndStatement.exec (before ++ selectorScatterAddLoop before.length ++ after)
          (fuel+11) before.length mem =
        EndStatement.exec (before ++ selectorScatterAddLoop before.length ++ after)
          fuel before.length next)
    (hexit : ∀ mem, inv count mem → 0 ≤ (mem 14).toInt ∧ (mem 15).toInt < 0) :
    let P := before ++ selectorScatterAddLoop before.length ++ after
    ∃ next, inv count next ∧ EndStatement.exec P (t+11*count+2) before.length m =
      EndStatement.exec P t (before.length+12) next := by
  let P := before ++ selectorScatterAddLoop before.length ++ after
  have h0 : P.getD before.length .reject = .bltz 14 (before.length+2) := by
    simp [P, selectorScatterAddLoop, List.append_assoc, List.getD_append_right]
  have h1 : P.getD (before.length+1) .reject = .bltz 15 (before.length+12) := by
    simp [P, selectorScatterAddLoop, List.append_assoc, List.getD_append_right]
  have hrun (remaining j : ℕ) (hj : j+remaining = count) (mem : ℤ → BitVec w)
      (hm : inv j mem) :
      ∃ next, inv count next ∧ EndStatement.exec P (t+11*remaining+2) before.length mem =
        EndStatement.exec P t (before.length+12) next := by
    induction remaining generalizing j mem with
    | zero =>
      have heq : j = count := by omega
      subst j
      obtain ⟨hn,hneg⟩ := hexit mem hm
      refine ⟨mem,hm,?_⟩
      rw [show t+11*0+2 = (t+1)+1 by omega]
      simp only [EndStatement.exec,h0,h1,if_neg (not_lt.mpr hn),if_pos hneg]
    | succ remaining ih =>
      obtain ⟨next,hinv,he⟩ := hstep j (by omega) mem hm (t+11*remaining+2)
      obtain ⟨result,hresult,he'⟩ := ih (j+1) (by omega) next hinv
      refine ⟨result,hresult,?_⟩
      rw [show t+11*(remaining+1)+2 = (t+11*remaining+2)+11 by omega]
      exact he.trans he'
  exact hrun count 0 (by omega) m hinit

/-- Accumulate a batch, retaining all contributions even when request IDs
repeat. The invariant is an integer prefix sum encoded as a machine word. -/
theorem selectorScatterAddLoop_continue_packed {w : ℕ}
    (before after : List EndStatement.Instr) (count t : ℕ) (m : ℤ → BitVec w)
    (ids values base : ℤ) (request value : ℕ → ℤ)
    (hw : 0 < w) (hcountFit : (count : ℤ) ≤ 2^(w-1))
    (hids : 20 ≤ ids) (hvalues : 20 ≤ values)
    (hiEnd : ids+count < 2^(w-1)) (hvEnd : values+count < 2^(w-1))
    (hrow : ∀ j < count, m (ids+j) = BitVec.ofInt w (request j))
    (hval : ∀ j < count, m (values+j) = BitVec.ofInt w (value j))
    (haddr : ∀ j < count, 20 ≤ base+request j ∧ base+request j < 2^(w-1))
    (hapart : ∀ j < count, (base+request j < ids ∨ ids+count ≤ base+request j) ∧
      (base+request j < values ∨ values+count ≤ base+request j))
    (h10 : m 10 = BitVec.ofInt w ids) (h11 : m 11 = BitVec.ofInt w values)
    (h12 : m 12 = BitVec.ofInt w base) (h14 : m 14 = BitVec.ofInt w (-(count : ℤ)))
    (h15 : (m 15).toInt < 0) (h19 : m 19 = BitVec.ofInt w 1) :
    let P := before ++ selectorScatterAddLoop before.length ++ after
    ∃ next, EndStatement.exec P (t+11*count+2) before.length m =
      EndStatement.exec P t (before.length+12) next ∧
      ∀ z : ℤ, (z < 0 ∨ 20 ≤ z) → next z =
        m z + BitVec.ofInt w (∑ j ∈ Finset.range count, if z = base+request j then value j else 0) := by
  let sumAt := fun (j : ℕ) (z : ℤ) =>
    ∑ k ∈ Finset.range j, if z = base+request k then value k else 0
  let inv := fun (j : ℕ) (mem : ℤ → BitVec w) =>
    mem 10 = BitVec.ofInt w (ids+j) ∧ mem 11 = BitVec.ofInt w (values+j) ∧
    mem 14 = BitVec.ofInt w ((j : ℤ)-count) ∧ mem 12 = m 12 ∧
    mem 15 = m 15 ∧ mem 19 = m 19 ∧
    ∀ z : ℤ, (z < 0 ∨ 20 ≤ z) → mem z = m z + BitVec.ofInt w (sumAt j z)
  have hpow : (0 : ℤ) < 2^(w-1) := by positivity
  have hinit : inv 0 m := by simp [inv,sumAt,h10,h11,h14]
  have hstep (j : ℕ) (hj : j < count) (mem : ℤ → BitVec w) (hm : inv j mem) (fuel : ℕ) :
      ∃ next, inv (j+1) next ∧
        EndStatement.exec (before ++ selectorScatterAddLoop before.length ++ after)
          (fuel+11) before.length mem =
        EndStatement.exec (before ++ selectorScatterAddLoop before.length ++ after)
          fuel before.length next := by
    obtain ⟨hcur,hvcur,hctr,hb,hneg,hone,hframe⟩ := hm
    have input (z : ℤ) (hz : 20 ≤ z) (hne : ∀ k < count, z ≠ base+request k) :
        mem z = m z := by
      rw [hframe z (Or.inr hz)]
      have hzero : sumAt j z = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        exact if_neg (hne k ((Finset.mem_range.mp hk).trans hj))
      simp [hzero]
    have hrow' := (input (ids+j) (by omega) (fun k hk => by
      have hh := (hapart k hk).1
      omega)).trans (hrow j hj)
    have hval' := (input (values+j) (by omega) (fun k hk => by
      have hh := (hapart k hk).2
      omega)).trans (hval j hj)
    obtain ⟨hl,hu⟩ := haddr j hj
    have hrun := selectorScatterAddLoop_step before after fuel mem (ids+j) (values+j)
      base (request j) (value j) hw
      (by rw [hcur, BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)])
      (by rw [hvcur, BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)])
      (hb.trans h12) hrow' hval' (by omega) hl hu
      (by rw [hctr, BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]; omega)
      (by rwa [hneg])
    refine ⟨_, ?_, hrun⟩
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · simp only [Int.reduceEq,ite_false,ite_true]
      rw [hcur,hone,h19,← BitVec.ofInt_add,Nat.cast_succ,add_assoc]
    · simp only [Int.reduceEq,ite_false,ite_true]
      rw [hvcur,hone,h19,← BitVec.ofInt_add,Nat.cast_succ,add_assoc]
    · simp only [ite_true]
      rw [hctr,hone,h19,← BitVec.ofInt_add,Nat.cast_succ]
      congr 1
      omega
    · simpa [show (12 : ℤ) ≠ base+request j by omega] using hb
    · simpa [show (15 : ℤ) ≠ base+request j by omega] using hneg
    · simpa [show (19 : ℤ) ≠ base+request j by omega] using hone
    · intro z hz
      have hz10 : z ≠ 10 := by omega
      have hz11 : z ≠ 11 := by omega
      have hz14 : z ≠ 14 := by omega
      have hz16 : z ≠ 16 := by omega
      have hz17 : z ≠ 17 := by omega
      have hz18 : z ≠ 18 := by omega
      have hs : sumAt (j+1) z = sumAt j z + (if z = base+request j then value j else 0) :=
        Finset.sum_range_succ _ j
      by_cases he : z = base+request j
      · subst z
        simp only [hz10,hz11,hz14,ite_false,or_true, true_or,ite_true] at *
        rw [hframe _ hz,hs,BitVec.ofInt_add,BitVec.add_assoc]
      · simp [he,hz10,hz11,hz14,hz16,hz17,hz18,hs,hframe z hz]
  have hexit (mem : ℤ → BitVec w) (hm : inv count mem) :
      0 ≤ (mem 14).toInt ∧ (mem 15).toInt < 0 := by
    obtain ⟨_,_,hc,_,hj,_⟩ := hm
    exact ⟨by simp [hc], by rwa [hj]⟩
  obtain ⟨next,hn,he⟩ := selectorScatterAddLoop_continue before after count t m inv hinit hstep hexit
  exact ⟨next,he,hn.2.2.2.2.2.2⟩

/-- A bound on the total absolute mass suffices to decode the accumulator
exactly, even when its intermediate machine-word representations wrap. -/
theorem selectorScatterAdd_signedReadback {w : ℕ} {old next : BitVec w}
    (count : ℕ) (base z : ℤ) (request value : ℕ → ℤ) (hw : 0 < w)
    (hnext : next = old + BitVec.ofInt w
      (∑ j ∈ Finset.range count, if z = base+request j then value j else 0))
    (hfit : |old.toInt| +
      (∑ j ∈ Finset.range count, if z = base+request j then |value j| else 0) < 2^(w-1)) :
    next.toInt = old.toInt + (∑ j ∈ Finset.range count, if z = base+request j then value j else 0) := by
  let term := fun j => if z = base+request j then value j else 0
  have habs : |old.toInt + ∑ j ∈ Finset.range count, term j| < 2^(w-1) := by
    refine (abs_add_le _ _).trans_lt ?_
    refine (add_le_add_right (Finset.abs_sum_le_sum_abs term (Finset.range count)) _).trans_lt ?_
    simpa [term,apply_ite] using hfit
  have hold : BitVec.ofInt w old.toInt = old := BitVec.ofInt_toInt
  rw [hnext]
  conv_lhs => rw [← hold, ← BitVec.ofInt_add]
  exact BitVec.toInt_ofInt_eq_self hw (abs_lt.mp habs).1.le (abs_lt.mp habs).2

/-- Charge only incidences of the requested ID in the magnitude bound. -/
theorem selectorScatterAdd_mass_le (count : ℕ) (base z bound : ℤ)
    (request value : ℕ → ℤ)
    (hvalue : ∀ j < count, z = base+request j → |value j| ≤ bound) :
    (∑ j ∈ Finset.range count, if z = base+request j then |value j| else 0) ≤
      (((Finset.range count).filter (fun j => z = base+request j)).card : ℤ)*bound := by
  rw [← Finset.sum_filter]
  calc
    _ ≤ ∑ _j ∈ (Finset.range count).filter (fun j => z = base+request j), bound := by
      apply Finset.sum_le_sum
      intro j hj
      exact hvalue j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) (Finset.mem_filter.mp hj).2
    _ = _ := by simp

def selectorLoadAndScatter (entry : ℕ) : List EndStatement.Instr :=
  selectorScatterLoadDescriptor ++ selectorScatterAddLoop (entry+12)

theorem selectorLoadAndScatter_continue {w : ℕ}
    (before after : List EndStatement.Instr) (count t : ℕ) (m : ℤ → BitVec w)
    (desc ids values base : ℤ) (request value : ℕ → ℤ)
    (hw : 0 < w) (hcountFit : (count : ℤ) ≤ 2^(w-1))
    (hids : 46 ≤ ids) (hvalues : 46 ≤ values)
    (hiEnd : ids+count < 2^(w-1)) (hvEnd : values+count < 2^(w-1))
    (hrow : ∀ j < count, m (ids+j) = BitVec.ofInt w (request j))
    (hval : ∀ j < count, m (values+j) = BitVec.ofInt w (value j))
    (haddr : ∀ j < count, 46 ≤ base+request j ∧ base+request j < 2^(w-1))
    (hapart : ∀ j < count, (base+request j < ids ∨ ids+count ≤ base+request j) ∧
      (base+request j < values ∨ values+count ≤ base+request j))
    (hdesc : 46 ≤ desc) (hend : desc+6 < (2 : ℤ)^(w-1))
    (hptr : m 20 = BitVec.ofInt w (desc+6)) (hone : m 1 = 1)
    (h0 : m desc = BitVec.ofInt w ids) (h1 : m (desc+1) = BitVec.ofInt w values)
    (h2 : m (desc+2) = BitVec.ofInt w base) (h3 : m (desc+3) = BitVec.ofInt w (-(count : ℤ)))
    (h4 : m (desc+4) = BitVec.ofInt w (-1)) (h5 : m (desc+5) = BitVec.ofInt w 1) :
    let P := before ++ selectorLoadAndScatter before.length ++ after
    ∃ next, EndStatement.exec P (t+11*count+14) before.length m =
      EndStatement.exec P t (before.length+24) next ∧
      ∀ z : ℤ, (z < 0 ∨ 46 ≤ z) → next z =
        m z + BitVec.ofInt w (∑ j ∈ Finset.range count, if z = base+request j then value j else 0) := by
  let pre := before ++ selectorScatterLoadDescriptor
  let tail := selectorScatterAddLoop (before.length+12) ++ after
  have hp : pre.length = before.length+12 := by
    rw [show pre = before ++ selectorScatterLoadDescriptor from rfl, List.length_append]
    rfl
  obtain ⟨mid,he,h10,h11,h12,h14,h15,h19,hframe⟩ :=
    selectorScatterLoadDescriptor_continue before tail m desc ids values base count
      (t+11*count+2) hw hdesc hend hptr hone h0 h1 h2 h3 h4 h5
  have hword : (0 : ℤ) < 2^(w-1) := by positivity
  have hjump : (mid 15).toInt < 0 := by
    rw [h15, BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]
    decide
  obtain ⟨next,hr,hs⟩ := selectorScatterAddLoop_continue_packed pre after count t mid
    ids values base request value hw hcountFit (by omega) (by omega) hiEnd hvEnd
    (fun j hj => (hframe _ (by omega)).trans (hrow j hj))
    (fun j hj => (hframe _ (by omega)).trans (hval j hj))
    (fun j hj => ⟨(by decide : (20 : ℤ) ≤ 46).trans (haddr j hj).1, (haddr j hj).2⟩)
    hapart h10 h11 h12 h14 hjump h19
  rw [hp,show before.length+12+12 = before.length+24 by omega] at hr
  refine ⟨next, ?_, fun z hz => (hs z (by omega)).trans ?_⟩
  · rw [show t+11*count+14 = (t+11*count+2)+12 by omega]
    simpa only [pre,tail,selectorLoadAndScatter,List.append_assoc] using he.trans
      (by simpa only [pre,tail,List.append_assoc] using hr)
  · rw [hframe z hz]

/-- The scatter mailbox at address 64 holds the past-the-end descriptor
pointer. Reload it after the tile reuses the machine's stack cursor. -/
def selectorScatterMailbox : List EndStatement.Instr :=
  [.one 20] ++ List.replicate 6 (.add 20 20 20) ++ [.load 20 20, .one 1]

@[simp] theorem selectorScatterMailbox_length : selectorScatterMailbox.length = 9 := rfl

theorem selectorScatterMailbox_continue {w : ℕ}
    (before after : List EndStatement.Instr) (t : ℕ) (m : ℤ → BitVec w)
    (descriptor : ℤ) (hw : 0 < w) (hfit : (64 : ℤ) < 2^(w-1))
    (hmail : m 64 = BitVec.ofInt w descriptor) :
    let P := before ++ selectorScatterMailbox ++ after
    ∃ next, EndStatement.exec P (t+9) before.length m =
      EndStatement.exec P t (before.length+9) next ∧ next 20 = BitVec.ofInt w descriptor ∧
      next 1 = 1 ∧ ∀ z : ℤ, z ≠ 20 → z ≠ 1 → next z = m z := by
  dsimp only
  have hc (j : ℕ) (hj : j < 9) :
      (before ++ selectorScatterMailbox ++ after).getD (before.length+j) .reject =
        selectorScatterMailbox.getD j .reject := by
    simp only [List.getD, List.append_assoc,
      List.getElem?_append_right (Nat.le_add_right before.length j), Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left (by simpa using hj)]
  have h0 : _ = EndStatement.Instr.one 20 := hc 0 (by decide)
  have h1 : _ = EndStatement.Instr.add 20 20 20 := hc 1 (by decide)
  have h2 : _ = EndStatement.Instr.add 20 20 20 := hc 2 (by decide)
  have h3 : _ = EndStatement.Instr.add 20 20 20 := hc 3 (by decide)
  have h4 : _ = EndStatement.Instr.add 20 20 20 := hc 4 (by decide)
  have h5 : _ = EndStatement.Instr.add 20 20 20 := hc 5 (by decide)
  have h6 : _ = EndStatement.Instr.add 20 20 20 := hc 6 (by decide)
  have h7 : _ = EndStatement.Instr.load 20 20 := hc 7 (by decide)
  have h8 : _ = EndStatement.Instr.one 1 := hc 8 (by decide)
  have hpos : (0 : ℤ) ≤ 2^(w-1) := by positivity
  have hcast := BitVec.toInt_ofInt_eq_self hw (show -(2 : ℤ)^(w-1) ≤ 64 by omega) hfit
  have hdouble (x : ℤ) : BitVec.ofInt w x + BitVec.ofInt w x = BitVec.ofInt w (x+x) :=
    (BitVec.ofInt_add _ _).symm
  simp only [Nat.add_zero] at h0
  let next := fun z => if z = 1 then (1 : BitVec w)
    else if z = 20 then BitVec.ofInt w descriptor else m z
  refine ⟨next,?_,by simp [next],by simp [next],?_⟩
  · rw [show t+9 = ((((((((t+1)+1)+1)+1)+1)+1)+1)+1)+1 by omega]
    rw [EndStatement.exec,h0]
    dsimp only
    rw [EndStatement.exec,h1]
    dsimp only
    simp only [ite_true, show (1 : BitVec w) = BitVec.ofInt w 1 from rfl, hdouble, Int.reduceAdd]
    rw [show before.length+1+1 = before.length+2 by omega]
    rw [EndStatement.exec,h2]
    dsimp only
    simp only [ite_true, show (1 : BitVec w) = BitVec.ofInt w 1 from rfl, hdouble, Int.reduceAdd]
    rw [show before.length+2+1 = before.length+3 by omega]
    rw [EndStatement.exec,h3]
    dsimp only
    simp only [ite_true, show (1 : BitVec w) = BitVec.ofInt w 1 from rfl, hdouble, Int.reduceAdd]
    rw [show before.length+3+1 = before.length+4 by omega]
    rw [EndStatement.exec,h4]
    dsimp only
    simp only [ite_true, show (1 : BitVec w) = BitVec.ofInt w 1 from rfl, hdouble, Int.reduceAdd]
    rw [show before.length+4+1 = before.length+5 by omega]
    rw [EndStatement.exec,h5]
    dsimp only
    simp only [ite_true, show (1 : BitVec w) = BitVec.ofInt w 1 from rfl, hdouble, Int.reduceAdd]
    rw [show before.length+5+1 = before.length+6 by omega]
    rw [EndStatement.exec,h6]
    dsimp only
    simp only [ite_true, show (1 : BitVec w) = BitVec.ofInt w 1 from rfl, hdouble, Int.reduceAdd]
    rw [show before.length+6+1 = before.length+7 by omega]
    rw [EndStatement.exec,h7]
    dsimp only
    simp only [ite_true, hcast, Int.reduceEq, ite_false, hmail]
    rw [show before.length+7+1 = before.length+8 by omega]
    rw [EndStatement.exec,h8]
    dsimp only
    congr 1
    funext z
    by_cases hz : z = 1 <;> by_cases ht : z = 20 <;> simp [next,hz,ht]
  · intro z hz20 hz1
    simp [next,hz20,hz1]

def selectorMailboxScatter (entry : ℕ) : List EndStatement.Instr :=
  selectorScatterMailbox ++ selectorLoadAndScatter (entry+9)

theorem selectorMailboxScatter_continue {w : ℕ}
    (before after : List EndStatement.Instr) (count t : ℕ) (m : ℤ → BitVec w)
    (desc ids values base : ℤ) (request value : ℕ → ℤ)
    (hw : 0 < w) (hcountFit : (count : ℤ) ≤ 2^(w-1))
    (hids : 46 ≤ ids) (hvalues : 46 ≤ values)
    (hiEnd : ids+count < 2^(w-1)) (hvEnd : values+count < 2^(w-1))
    (hrow : ∀ j < count, m (ids+j) = BitVec.ofInt w (request j))
    (hval : ∀ j < count, m (values+j) = BitVec.ofInt w (value j))
    (haddr : ∀ j < count, 46 ≤ base+request j ∧ base+request j < 2^(w-1))
    (hapart : ∀ j < count, (base+request j < ids ∨ ids+count ≤ base+request j) ∧
      (base+request j < values ∨ values+count ≤ base+request j))
    (hdesc : 46 ≤ desc) (hend : desc+6 < (2 : ℤ)^(w-1))
    (hmailFit : (64 : ℤ) < 2^(w-1))
    (hmail : m 64 = BitVec.ofInt w (desc+6))
    (h0 : m desc = BitVec.ofInt w ids) (h1 : m (desc+1) = BitVec.ofInt w values)
    (h2 : m (desc+2) = BitVec.ofInt w base) (h3 : m (desc+3) = BitVec.ofInt w (-(count : ℤ)))
    (h4 : m (desc+4) = BitVec.ofInt w (-1)) (h5 : m (desc+5) = BitVec.ofInt w 1) :
    let P := before ++ selectorMailboxScatter before.length ++ after
    ∃ next, EndStatement.exec P (t+11*count+23) before.length m =
      EndStatement.exec P t (before.length+33) next ∧
      ∀ z : ℤ, (z < 0 ∨ 46 ≤ z) → next z =
        m z + BitVec.ofInt w (∑ j ∈ Finset.range count, if z = base+request j then value j else 0) := by
  let pre := before ++ selectorScatterMailbox
  let tail := selectorLoadAndScatter (before.length+9) ++ after
  have hp : pre.length = before.length+9 := by simp [pre]
  obtain ⟨mid,he,hptr,hone,hframe⟩ := selectorScatterMailbox_continue before tail
    (t+11*count+14) m (desc+6) hw hmailFit hmail
  have hmem (z : ℤ) (hz : z < 0 ∨ 46 ≤ z) : mid z = m z :=
    hframe z (by omega) (by omega)
  obtain ⟨next,hs,hout⟩ := selectorLoadAndScatter_continue pre after count t mid
    desc ids values base request value hw hcountFit hids hvalues hiEnd hvEnd
    (fun j hj => (hmem _ (by omega)).trans (hrow j hj))
    (fun j hj => (hmem _ (by omega)).trans (hval j hj))
    haddr hapart hdesc hend hptr hone
    ((hmem _ (by omega)).trans h0) ((hmem _ (by omega)).trans h1)
    ((hmem _ (by omega)).trans h2) ((hmem _ (by omega)).trans h3)
    ((hmem _ (by omega)).trans h4) ((hmem _ (by omega)).trans h5)
  rw [hp,show before.length+9+24 = before.length+33 by omega] at hs
  refine ⟨next,?_,fun z hz => (hout z hz).trans ?_⟩
  · rw [show t+11*count+23 = (t+11*count+14)+9 by omega]
    simpa only [pre,tail,selectorMailboxScatter,List.append_assoc] using he.trans
      (by simpa only [pre,tail,List.append_assoc] using hs)
  · rw [hmem z hz]

def selectorGatherRunScatter (entry : ℕ) (dispatch : SelectorTileDispatch) (state : ℤ) :
    List EndStatement.Instr :=
  selectorGatherAndRunTile entry dispatch state ++ selectorMailboxScatter (entry+969)

/-- Caller cells preserved by the full gather and tile-read pass. -/
def SelectorTileBatch.scatterFrame {w : ℕ} {d : SelectorTileBatchReadDivisor w}
    (b : SelectorTileBatch d) (arenaStart : ℕ) (z : ℤ) : Prop :=
  (b.state.toNat : ℤ) ≤ z ∧ z < arenaStart ∧ d.Protected z ∧
    (z < b.results ∨ b.results+b.count ≤ z) ∧
    (z < b.requests ∨ b.requests+b.count ≤ z) ∧
    z ≠ b.state ∧ z ≠ b.state+1 ∧ z ≠ b.state+2 ∧ z ≠ b.state+6

/-- Run one prepared bucket from sorted IDs through to its request accumulators. -/
theorem SelectorTileArena.gatherRunScatter {w : ℕ} (p : SelectorTileArena) (h : p.Fits w)
    (F : ScaledIntegerSelectorFormula p.rows p.inner p.cols p.rank)
    {d : SelectorTileBatchReadDivisor w} (b : SelectorTileBatch d)
    (inputL inputR : ℕ → ℤ)
    (A : Matrix (Fin p.depth → Fin p.rows) (Fin p.depth → Fin p.inner) ℤ)
    (B : Matrix (Fin p.depth → Fin p.inner) (Fin p.depth → Fin p.cols) ℤ)
    (rows : ℕ → (Fin p.depth → Fin p.rows)) (cols : ℕ → (Fin p.depth → Fin p.cols))
    (before after : List EndStatement.Instr) (m : ℤ → BitVec w) (t : ℕ)
    (hload : SelectorMetadataLoaded m p.metadata.start (p.packedMetadata h))
    (hcoefL : ∀ (i : Fin p.rank) (j : Fin p.leftWidth),
      m ((p.leftCoef:ℤ)+i.val*p.leftWidth+j.val) = BitVec.ofInt w (F.formula.leftWeight i (finProdFinEquiv.symm j)))
    (hcoefR : ∀ (i : Fin p.rank) (j : Fin p.rightWidth),
      m ((p.rightCoef:ℤ)+i.val*p.rightWidth+j.val) = BitVec.ofInt w (F.formula.rightWeight i (finProdFinEquiv.symm j)))
    (hcoefO : ∀ (i : Fin p.outWidth) (j : Fin p.rank),
      m ((p.outCoef:ℤ)+i.val*p.rank+j.val) = BitVec.ofInt w (F.formula.outputWeight (finProdFinEquiv.symm i) j))
    (hinL : (p.leftPhase h).InputReady inputL m) (hinR : (p.rightPhase h).InputReady inputR m)
    (hMeta : 46 ≤ b.state) (hReqEnd : b.requests+b.count ≤ (p.start : ℤ))
    (hScale : (d.divisor : ℤ) = F.scale^p.depth)
    (hSource : ∀ a : ℕ, a < b.count →
      b.source a = selectorTraceAddress (p.rows*p.cols) p.rank p.depth p.outputWork
        (finFunctionFinEquiv (fun s => finProdFinEquiv (rows a s,cols a s))))
    (hValue : ∀ a : ℕ, a < b.count → b.value a = (A*B) (rows a) (cols a))
    (hPackL : ∀ x : Fin p.depth → Fin p.leftWidth,
      inputL (p.leftInput+(finFunctionFinEquiv x).val) = selectorTraceReadMatrices A B (Sum.inl x))
    (hPackR : ∀ x : Fin p.depth → Fin p.rightWidth,
      inputR (p.rightInput+(finFunctionFinEquiv x).val) = selectorTraceReadMatrices A B (Sum.inr x))
    (ids offsets tile : ℤ) (request offset : ℕ → ℤ)
    (hword : 0 < w) (hcountFit : (b.count : ℤ) ≤ 2^(w-1))
    (hids : 20 ≤ ids) (hdst : 20 ≤ b.requests)
    (hiEnd : ids+b.count < 2^(w-1)) (hdEnd : b.requests+b.count < 2^(w-1))
    (hiApart : ids+b.count ≤ b.requests ∨ b.requests+b.count ≤ ids)
    (hrow : ∀ j < b.count, m (ids+j) = BitVec.ofInt w (request j))
    (hoff : ∀ j < b.count, m (offsets+request j) = BitVec.ofInt w (offset j))
    (hoffAddr : ∀ j < b.count, 20 ≤ offsets+request j ∧ offsets+request j < 2^(w-1) ∧
      (offsets+request j < b.requests ∨ b.requests+b.count ≤ offsets+request j))
    (h10 : m 10 = BitVec.ofInt w ids) (h11 : m 11 = BitVec.ofInt w offsets)
    (h12 : m 12 = BitVec.ofInt w tile) (h13 : m 13 = BitVec.ofInt w b.requests)
    (h14 : m 14 = BitVec.ofInt w (-(b.count : ℤ))) (h15 : (m 15).toInt < 0)
    (h19 : m 19 = BitVec.ofInt w 1)
    (hreq : m b.state = BitVec.ofInt w b.requests)
    (hout : m (b.state+1) = BitVec.ofInt w b.results)
    (hcount : m (b.state+2) = BitVec.ofInt w (-(b.count : ℤ)))
    (hunit : m (b.state+3) = 1) (hjump : (m (b.state+4)).toInt < 0)
    (hdiv : d.Ready b.state m)
    (hsource : ∀ j < b.count, b.source j = tile+offset j)
    (desc base : ℤ) (hidsLow : 46 ≤ ids)
    (hScatterIds : ∀ j < b.count, b.scatterFrame p.start (ids+j))
    (hScatterTargets : ∀ j < b.count, b.scatterFrame p.start (base+request j))
    (hDesc : ∀ k : ℕ, k < 6 → b.scatterFrame p.start (desc+k))
    (hDescEnd : desc+6 < 2^(w-1))
    (hMailboxFrame : b.scatterFrame p.start 64)
    (hMailbox : m 64 = BitVec.ofInt w (desc+6))
    (hDesc0 : m desc = BitVec.ofInt w ids)
    (hDesc1 : m (desc+1) = BitVec.ofInt w b.results)
    (hDesc2 : m (desc+2) = BitVec.ofInt w base)
    (hDesc3 : m (desc+3) = BitVec.ofInt w (-(b.count : ℤ)))
    (hDesc4 : m (desc+4) = BitVec.ofInt w (-1))
    (hDesc5 : m (desc+5) = BitVec.ofInt w 1)
    (hApartIds : ∀ j < b.count, base+request j < ids ∨ ids+b.count ≤ base+request j) :
    let pL := p.leftPhase h
    let pR := p.rightPhase h
    let pO := p.outputPhase h
    let dispatch : SelectorTileDispatch := ⟨pL.pointer,pR.pointer,(p.layout h).productDesc,pO.pointer⟩
    let coreFuel := pL.fuel (fun t j => F.formula.leftWeight t (finProdFinEquiv.symm j)) +
      pR.fuel (fun t j => F.formula.rightWeight t (finProdFinEquiv.symm j)) +
      (10*p.rank^p.depth+9) + pO.fuel (fun j t => F.formula.outputWeight (finProdFinEquiv.symm j) t)
    let P := before ++ selectorGatherRunScatter before.length dispatch b.state ++ after
    ∃ next, EndStatement.exec P
        ((t+11*b.count+23)+(16*d.bits+31)*b.count+2+coreFuel+10*b.count+2) before.length m =
      EndStatement.exec P t (before.length+1002) next ∧
      ∀ z : ℤ, b.scatterFrame p.start z → next z =
        m z + BitVec.ofInt w (∑ j ∈ Finset.range b.count,
          if z = base+request j then (A*B) (rows j) (cols j) else 0) := by
  dsimp only
  let dispatch : SelectorTileDispatch :=
    ⟨(p.leftPhase h).pointer,(p.rightPhase h).pointer,(p.layout h).productDesc,(p.outputPhase h).pointer⟩
  let pre := before ++ selectorGatherAndRunTile before.length dispatch b.state
  let tail := selectorMailboxScatter (before.length+969) ++ after
  have hp : pre.length = before.length+969 := by
    simp [pre,selectorGatherAndRunTile]
  obtain ⟨mid,hg,hout,hframe⟩ := p.gatherAndRunBatch h F b inputL inputR A B rows cols
    before tail m (t+11*b.count+23) hload hcoefL hcoefR hcoefO hinL hinR hMeta hReqEnd
    hScale hSource hValue hPackL hPackR ids offsets tile request offset hword hcountFit
    hids hdst hiEnd hdEnd hiApart hrow hoff hoffAddr h10 h11 h12 h13 h14 h15 h19
    hreq hout hcount hunit hjump hdiv hsource
  have keep (z : ℤ) (hz : b.scatterFrame p.start z) : mid z = m z := by
    rcases hz with ⟨hLo,hHi,hPr,hRe,hRq,h0,h1,h2,h6⟩
    exact hframe z hLo hHi hPr hRe hRq h0 h1 h2 h6
  have hLower (z : ℤ) (hz : b.scatterFrame p.start z) : 46 ≤ z := by
    have hLow := hz.1
    omega
  have hUpper (z : ℤ) (hz : b.scatterFrame p.start z) : z < 2^(w-1) := by
    have hh := hz.2.1
    have ht := h.top
    have hstart := p.start_le_endAddress
    omega
  have hDescKeep (k : ℕ) (hk : k < 6) : mid (desc+k) = m (desc+k) :=
    keep _ (hDesc k hk)
  obtain ⟨next,hs,hfinal⟩ := selectorMailboxScatter_continue pre after b.count t mid
    desc ids b.results base request (fun j => (A*B) (rows j) (cols j)) hword hcountFit
    hidsLow (by
      have hr := b.resultLower
      have hs := b.requestLower
      omega)
    hiEnd b.addressUpper
    (fun j hj => (keep _ (hScatterIds j hj)).trans (hrow j hj))
    (fun j hj => by rw [← hout j hj, BitVec.ofInt_toInt])
    (fun j hj => ⟨hLower _ (hScatterTargets j hj), hUpper _ (hScatterTargets j hj)⟩)
    (fun j hj => ⟨hApartIds j hj,(hScatterTargets j hj).2.2.2.1⟩)
    (by simpa using hLower _ (hDesc 0 (by decide)))
    hDescEnd
    (hUpper _ hMailboxFrame) ((keep _ hMailboxFrame).trans hMailbox)
    ((show mid desc = m desc by simpa using hDescKeep 0 (by decide)).trans hDesc0)
    ((hDescKeep 1 (by decide)).trans hDesc1) ((hDescKeep 2 (by decide)).trans hDesc2)
    ((hDescKeep 3 (by decide)).trans hDesc3) ((hDescKeep 4 (by decide)).trans hDesc4)
    ((hDescKeep 5 (by decide)).trans hDesc5)
  rw [hp,show before.length+969+33 = before.length+1002 by omega] at hs
  refine ⟨next,?_,fun z hz => (hfinal z (Or.inr (hLower z hz))).trans ?_⟩
  · simpa only [pre,tail,dispatch,selectorGatherRunScatter,List.append_assoc] using
      hg.trans (by simpa only [pre,tail,dispatch,List.append_assoc] using hs)
  · rw [keep z hz]

theorem SelectorTileArena.gatherAndRunBatchFixed {w : ℕ} (p : SelectorTileArena) (h : p.Fits w)
    (F : ScaledIntegerSelectorFormula p.rows p.inner p.cols p.rank)
    {d : SelectorTileBatchReadDivisor w} (b : SelectorTileBatch d)
    (inputL inputR : ℕ → ℤ)
    (A : Matrix (Fin p.depth → Fin p.rows) (Fin p.depth → Fin p.inner) ℤ)
    (B : Matrix (Fin p.depth → Fin p.inner) (Fin p.depth → Fin p.cols) ℤ)
    (rows : ℕ → (Fin p.depth → Fin p.rows)) (cols : ℕ → (Fin p.depth → Fin p.cols))
    (before after : List EndStatement.Instr) (m : ℤ → BitVec w) (t : ℕ)
    (hload : SelectorMetadataLoaded m p.metadata.start (p.packedMetadata h))
    (hcoefL : ∀ (i : Fin p.rank) (j : Fin p.leftWidth),
      m ((p.leftCoef:ℤ)+i.val*p.leftWidth+j.val) = BitVec.ofInt w (F.formula.leftWeight i (finProdFinEquiv.symm j)))
    (hcoefR : ∀ (i : Fin p.rank) (j : Fin p.rightWidth),
      m ((p.rightCoef:ℤ)+i.val*p.rightWidth+j.val) = BitVec.ofInt w (F.formula.rightWeight i (finProdFinEquiv.symm j)))
    (hcoefO : ∀ (i : Fin p.outWidth) (j : Fin p.rank),
      m ((p.outCoef:ℤ)+i.val*p.rank+j.val) = BitVec.ofInt w (F.formula.outputWeight (finProdFinEquiv.symm i) j))
    (hinL : (p.leftPhase h).InputReady inputL m) (hinR : (p.rightPhase h).InputReady inputR m)
    (hStart : 55 ≤ p.start) (hMeta : b.state = 65)
    (hPtrL : m 46 = BitVec.ofInt w (((p.leftPhase h).descriptor : ℤ)+14))
    (hPtrR : m 47 = BitVec.ofInt w (((p.rightPhase h).descriptor : ℤ)+14))
    (hPtrO : m 48 = BitVec.ofInt w (((p.outputPhase h).descriptor : ℤ)+14))
    (hProd : SelectorMetadataLoaded m 49
      (selectorProductDescriptorWords (p.leftPhase h).outputStart
        (p.rightPhase h).outputStart p.products (p.rank^p.depth))) (hReqEnd : b.requests+b.count ≤ (p.start : ℤ))
    (hScale : (d.divisor : ℤ) = F.scale^p.depth)
    (hSource : ∀ a : ℕ, a < b.count →
      b.source a = selectorTraceAddress (p.rows*p.cols) p.rank p.depth p.outputWork
        (finFunctionFinEquiv (fun s => finProdFinEquiv (rows a s,cols a s))))
    (hValue : ∀ a : ℕ, a < b.count → b.value a = (A*B) (rows a) (cols a))
    (hPackL : ∀ x : Fin p.depth → Fin p.leftWidth,
      inputL (p.leftInput+(finFunctionFinEquiv x).val) = selectorTraceReadMatrices A B (Sum.inl x))
    (hPackR : ∀ x : Fin p.depth → Fin p.rightWidth,
      inputR (p.rightInput+(finFunctionFinEquiv x).val) = selectorTraceReadMatrices A B (Sum.inr x))
    (ids offsets tile : ℤ) (request offset : ℕ → ℤ)
    (hword : 0 < w) (hcountFit : (b.count : ℤ) ≤ 2^(w-1))
    (hids : 20 ≤ ids) (hdst : 20 ≤ b.requests)
    (hiEnd : ids+b.count < 2^(w-1)) (hdEnd : b.requests+b.count < 2^(w-1))
    (hiApart : ids+b.count ≤ b.requests ∨ b.requests+b.count ≤ ids)
    (hrow : ∀ j < b.count, m (ids+j) = BitVec.ofInt w (request j))
    (hoff : ∀ j < b.count, m (offsets+request j) = BitVec.ofInt w (offset j))
    (hoffAddr : ∀ j < b.count, 20 ≤ offsets+request j ∧ offsets+request j < 2^(w-1) ∧
      (offsets+request j < b.requests ∨ b.requests+b.count ≤ offsets+request j))
    (h10 : m 10 = BitVec.ofInt w ids) (h11 : m 11 = BitVec.ofInt w offsets)
    (h12 : m 12 = BitVec.ofInt w tile) (h13 : m 13 = BitVec.ofInt w b.requests)
    (h14 : m 14 = BitVec.ofInt w (-(b.count : ℤ))) (h15 : (m 15).toInt < 0)
    (h19 : m 19 = BitVec.ofInt w 1)
    (hreq : m b.state = BitVec.ofInt w b.requests)
    (hout : m (b.state+1) = BitVec.ofInt w b.results)
    (hcount : m (b.state+2) = BitVec.ofInt w (-(b.count : ℤ)))
    (hunit : m (b.state+3) = 1) (hjump : (m (b.state+4)).toInt < 0)
    (hdiv : d.Ready b.state m)
    (hsource : ∀ j < b.count, b.source j = tile+offset j) :
    let pL := p.leftPhase h
    let pR := p.rightPhase h
    let pO := p.outputPhase h
    let dispatch : SelectorTileDispatch := ⟨46,47,49,48⟩
    let coreFuel := pL.fuel (fun t j => F.formula.leftWeight t (finProdFinEquiv.symm j)) +
      pR.fuel (fun t j => F.formula.rightWeight t (finProdFinEquiv.symm j)) +
      (10*p.rank^p.depth+9) + pO.fuel (fun j t => F.formula.outputWeight (finProdFinEquiv.symm j) t)
    let P := before ++ selectorGatherAndRunTile before.length dispatch 65 ++ after
    ∃ next, EndStatement.exec P ((t+(16*d.bits+31)*b.count+2+coreFuel)+10*b.count+2)
        before.length m = EndStatement.exec P t (before.length+969) next ∧
      (∀ a : ℕ, a < b.count → (next (b.results+a)).toInt = (A*B) (rows a) (cols a)) ∧
      (∀ z : ℤ, 46 ≤ z → z < p.start → d.Protected z →
        (z < b.results ∨ b.results+b.count ≤ z) →
        (z < b.requests ∨ b.requests+b.count ≤ z) →
        z ≠ b.state → z ≠ b.state+1 → z ≠ b.state+2 → z ≠ b.state+6 → next z = m z) := by
  rw [← hMeta]
  dsimp only
  refine selectorGatherAndRunTile_continue b _ before after _ t m ids offsets tile b.requests
    request offset hword hcountFit hids hdst hiEnd hdEnd hiApart hrow hoff hoffAddr
    h10 h11 h12 h13 h14 h15 h19 rfl (by omega) hreq hout hcount hunit hjump hdiv hsource _ ?_
  intro gathered hprepared hframe
  have hLow := h.low
  have hReq := b.requestLower
  have hFixed (z : ℤ) (hz : 46 ≤ z) (hz' : z < 55) : gathered z = m z :=
    hframe z (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
  have hpMeta : SelectorMetadataLoaded gathered 49
      (selectorProductDescriptorWords (p.leftPhase h).outputStart
        (p.rightPhase h).outputStart p.products (p.rank^p.depth)) :=
    selectorMetadataLoaded_transport hProd (by
      intro x hxL hxU
      apply hFixed x (by omega)
      simpa using hxU)
  obtain ⟨next,he,hout,hpreserve,_⟩ := p.runBatchFixed h F b inputL inputR A B rows cols _ after m gathered t
    hload hcoefL hcoefR hcoefO hinL hinR hStart
    ((hFixed 46 (by decide) (by decide)).trans hPtrL)
    ((hFixed 47 (by decide) (by decide)).trans hPtrR)
    ((hFixed 48 (by decide) (by decide)).trans hPtrO) hpMeta
    (fun z hz => hframe z (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega)))
    hprepared hMeta hReqEnd hScale hSource hValue hPackL hPackR
  refine ⟨next, ?_,hout,?_⟩
  simpa only [hMeta] using he
  intro z hzlo hzhi hprotected hresults hrequests hz0 hz1 hz2 hz6
  exact (hpreserve z hzlo hzhi hprotected hresults hz0 hz1 hz2 hz6).trans
    (hframe z (by omega) (by omega) (by omega) (by omega) hrequests)

/-- The complete prepared-bucket evaluator with constant dispatch and
reader cell addresses. -/
theorem SelectorTileArena.gatherRunScatterFixed {w : ℕ} (p : SelectorTileArena) (h : p.Fits w)
    (F : ScaledIntegerSelectorFormula p.rows p.inner p.cols p.rank)
    {d : SelectorTileBatchReadDivisor w} (b : SelectorTileBatch d)
    (inputL inputR : ℕ → ℤ)
    (A : Matrix (Fin p.depth → Fin p.rows) (Fin p.depth → Fin p.inner) ℤ)
    (B : Matrix (Fin p.depth → Fin p.inner) (Fin p.depth → Fin p.cols) ℤ)
    (rows : ℕ → (Fin p.depth → Fin p.rows)) (cols : ℕ → (Fin p.depth → Fin p.cols))
    (before after : List EndStatement.Instr) (m : ℤ → BitVec w) (t : ℕ)
    (hload : SelectorMetadataLoaded m p.metadata.start (p.packedMetadata h))
    (hcoefL : ∀ (i : Fin p.rank) (j : Fin p.leftWidth),
      m ((p.leftCoef:ℤ)+i.val*p.leftWidth+j.val) = BitVec.ofInt w (F.formula.leftWeight i (finProdFinEquiv.symm j)))
    (hcoefR : ∀ (i : Fin p.rank) (j : Fin p.rightWidth),
      m ((p.rightCoef:ℤ)+i.val*p.rightWidth+j.val) = BitVec.ofInt w (F.formula.rightWeight i (finProdFinEquiv.symm j)))
    (hcoefO : ∀ (i : Fin p.outWidth) (j : Fin p.rank),
      m ((p.outCoef:ℤ)+i.val*p.rank+j.val) = BitVec.ofInt w (F.formula.outputWeight (finProdFinEquiv.symm i) j))
    (hinL : (p.leftPhase h).InputReady inputL m) (hinR : (p.rightPhase h).InputReady inputR m)
    (hStart : 55 ≤ p.start) (hMeta : b.state = 65)
    (hPtrL : m 46 = BitVec.ofInt w (((p.leftPhase h).descriptor : ℤ)+14))
    (hPtrR : m 47 = BitVec.ofInt w (((p.rightPhase h).descriptor : ℤ)+14))
    (hPtrO : m 48 = BitVec.ofInt w (((p.outputPhase h).descriptor : ℤ)+14))
    (hProd : SelectorMetadataLoaded m 49
      (selectorProductDescriptorWords (p.leftPhase h).outputStart
        (p.rightPhase h).outputStart p.products (p.rank^p.depth))) (hReqEnd : b.requests+b.count ≤ (p.start : ℤ))
    (hScale : (d.divisor : ℤ) = F.scale^p.depth)
    (hSource : ∀ a : ℕ, a < b.count →
      b.source a = selectorTraceAddress (p.rows*p.cols) p.rank p.depth p.outputWork
        (finFunctionFinEquiv (fun s => finProdFinEquiv (rows a s,cols a s))))
    (hValue : ∀ a : ℕ, a < b.count → b.value a = (A*B) (rows a) (cols a))
    (hPackL : ∀ x : Fin p.depth → Fin p.leftWidth,
      inputL (p.leftInput+(finFunctionFinEquiv x).val) = selectorTraceReadMatrices A B (Sum.inl x))
    (hPackR : ∀ x : Fin p.depth → Fin p.rightWidth,
      inputR (p.rightInput+(finFunctionFinEquiv x).val) = selectorTraceReadMatrices A B (Sum.inr x))
    (ids offsets tile : ℤ) (request offset : ℕ → ℤ)
    (hword : 0 < w) (hcountFit : (b.count : ℤ) ≤ 2^(w-1))
    (hids : 20 ≤ ids) (hdst : 20 ≤ b.requests)
    (hiEnd : ids+b.count < 2^(w-1)) (hdEnd : b.requests+b.count < 2^(w-1))
    (hiApart : ids+b.count ≤ b.requests ∨ b.requests+b.count ≤ ids)
    (hrow : ∀ j < b.count, m (ids+j) = BitVec.ofInt w (request j))
    (hoff : ∀ j < b.count, m (offsets+request j) = BitVec.ofInt w (offset j))
    (hoffAddr : ∀ j < b.count, 20 ≤ offsets+request j ∧ offsets+request j < 2^(w-1) ∧
      (offsets+request j < b.requests ∨ b.requests+b.count ≤ offsets+request j))
    (h10 : m 10 = BitVec.ofInt w ids) (h11 : m 11 = BitVec.ofInt w offsets)
    (h12 : m 12 = BitVec.ofInt w tile) (h13 : m 13 = BitVec.ofInt w b.requests)
    (h14 : m 14 = BitVec.ofInt w (-(b.count : ℤ))) (h15 : (m 15).toInt < 0)
    (h19 : m 19 = BitVec.ofInt w 1)
    (hreq : m b.state = BitVec.ofInt w b.requests)
    (hout : m (b.state+1) = BitVec.ofInt w b.results)
    (hcount : m (b.state+2) = BitVec.ofInt w (-(b.count : ℤ)))
    (hunit : m (b.state+3) = 1) (hjump : (m (b.state+4)).toInt < 0)
    (hdiv : d.Ready b.state m)
    (hsource : ∀ j < b.count, b.source j = tile+offset j)
    (desc base : ℤ) (hidsLow : 46 ≤ ids)
    (hScatterIds : ∀ j < b.count, b.scatterFrame p.start (ids+j))
    (hScatterTargets : ∀ j < b.count, b.scatterFrame p.start (base+request j))
    (hDesc : ∀ k : ℕ, k < 6 → b.scatterFrame p.start (desc+k))
    (hDescEnd : desc+6 < 2^(w-1))
    (hMailboxFrame : b.scatterFrame p.start 64)
    (hMailbox : m 64 = BitVec.ofInt w (desc+6))
    (hDesc0 : m desc = BitVec.ofInt w ids)
    (hDesc1 : m (desc+1) = BitVec.ofInt w b.results)
    (hDesc2 : m (desc+2) = BitVec.ofInt w base)
    (hDesc3 : m (desc+3) = BitVec.ofInt w (-(b.count : ℤ)))
    (hDesc4 : m (desc+4) = BitVec.ofInt w (-1))
    (hDesc5 : m (desc+5) = BitVec.ofInt w 1)
    (hApartIds : ∀ j < b.count, base+request j < ids ∨ ids+b.count ≤ base+request j) :
    let pL := p.leftPhase h
    let pR := p.rightPhase h
    let pO := p.outputPhase h
    let dispatch : SelectorTileDispatch := ⟨46,47,49,48⟩
    let coreFuel := pL.fuel (fun t j => F.formula.leftWeight t (finProdFinEquiv.symm j)) +
      pR.fuel (fun t j => F.formula.rightWeight t (finProdFinEquiv.symm j)) +
      (10*p.rank^p.depth+9) + pO.fuel (fun j t => F.formula.outputWeight (finProdFinEquiv.symm j) t)
    let P := before ++ selectorGatherRunScatter before.length dispatch 65 ++ after
    ∃ next, EndStatement.exec P
        ((t+11*b.count+23)+(16*d.bits+31)*b.count+2+coreFuel+10*b.count+2) before.length m =
      EndStatement.exec P t (before.length+1002) next ∧
      ∀ z : ℤ, b.scatterFrame p.start z → next z =
        m z + BitVec.ofInt w (∑ j ∈ Finset.range b.count,
          if z = base+request j then (A*B) (rows j) (cols j) else 0) := by
  dsimp only
  let dispatch : SelectorTileDispatch :=
    ⟨46,47,49,48⟩
  let pre := before ++ selectorGatherAndRunTile before.length dispatch 65
  let tail := selectorMailboxScatter (before.length+969) ++ after
  have hp : pre.length = before.length+969 := by
    simp [pre,selectorGatherAndRunTile]
  obtain ⟨mid,hg,hout,hframe⟩ := p.gatherAndRunBatchFixed h F b inputL inputR A B rows cols
    before tail m (t+11*b.count+23) hload hcoefL hcoefR hcoefO hinL hinR hStart hMeta hPtrL hPtrR hPtrO hProd hReqEnd
    hScale hSource hValue hPackL hPackR ids offsets tile request offset hword hcountFit
    hids hdst hiEnd hdEnd hiApart hrow hoff hoffAddr h10 h11 h12 h13 h14 h15 h19
    hreq hout hcount hunit hjump hdiv hsource
  have keep (z : ℤ) (hz : b.scatterFrame p.start z) : mid z = m z := by
    rcases hz with ⟨hLo,hHi,hPr,hRe,hRq,h0,h1,h2,h6⟩
    exact hframe z (by omega) hHi hPr hRe hRq h0 h1 h2 h6
  have hLower (z : ℤ) (hz : b.scatterFrame p.start z) : 46 ≤ z := by
    have hLow := hz.1
    omega
  have hUpper (z : ℤ) (hz : b.scatterFrame p.start z) : z < 2^(w-1) := by
    have hh := hz.2.1
    have ht := h.top
    have hstart := p.start_le_endAddress
    omega
  have hDescKeep (k : ℕ) (hk : k < 6) : mid (desc+k) = m (desc+k) :=
    keep _ (hDesc k hk)
  obtain ⟨next,hs,hfinal⟩ := selectorMailboxScatter_continue pre after b.count t mid
    desc ids b.results base request (fun j => (A*B) (rows j) (cols j)) hword hcountFit
    hidsLow (by
      have hr := b.resultLower
      have hs := b.requestLower
      omega)
    hiEnd b.addressUpper
    (fun j hj => (keep _ (hScatterIds j hj)).trans (hrow j hj))
    (fun j hj => by rw [← hout j hj, BitVec.ofInt_toInt])
    (fun j hj => ⟨hLower _ (hScatterTargets j hj), hUpper _ (hScatterTargets j hj)⟩)
    (fun j hj => ⟨hApartIds j hj,(hScatterTargets j hj).2.2.2.1⟩)
    (by simpa using hLower _ (hDesc 0 (by decide)))
    hDescEnd
    (hUpper _ hMailboxFrame) ((keep _ hMailboxFrame).trans hMailbox)
    ((show mid desc = m desc by simpa using hDescKeep 0 (by decide)).trans hDesc0)
    ((hDescKeep 1 (by decide)).trans hDesc1) ((hDescKeep 2 (by decide)).trans hDesc2)
    ((hDescKeep 3 (by decide)).trans hDesc3) ((hDescKeep 4 (by decide)).trans hDesc4)
    ((hDescKeep 5 (by decide)).trans hDesc5)
  rw [hp,show before.length+969+33 = before.length+1002 by omega] at hs
  refine ⟨next,?_,fun z hz => (hfinal z (Or.inr (hLower z hz))).trans ?_⟩
  · simpa only [pre,tail,dispatch,selectorGatherRunScatter,List.append_assoc] using
      hg.trans (by simpa only [pre,tail,dispatch,List.append_assoc] using hs)
  · rw [keep z hz]

end APSPResearch

end

/-! ### merged from `SelectorTileBatchSetup` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-! Materialize the fixed reader and gather state from a compact caller mailbox. -/

namespace APSPResearch

open EndStatement

/-- Runtime inputs in caller cells 55 through 63. Cell 64 remains the
independent scatter descriptor pointer. -/
structure SelectorTileBatchMailbox {w : ℕ} {d : SelectorTileBatchReadDivisor w}
    (b : SelectorTileBatch d) (ids offsets tile : ℤ) (m : ℤ → BitVec w) : Prop where
  ids : m 55 = BitVec.ofInt w ids
  offsets : m 56 = BitVec.ofInt w offsets
  tile : m 57 = BitVec.ofInt w tile
  requests : m 58 = BitVec.ofInt w b.requests
  results : m 59 = BitVec.ofInt w b.results
  count : m 60 = BitVec.ofInt w b.count
  divisor : m 61 = BitVec.ofInt w d.divisor
  bits : m 62 = BitVec.ofInt w d.bits
  table : m 63 = BitVec.ofInt w d.table

/-- Initialized reader header and reusable division descriptor, before its
request pointers have been gathered. -/
structure SelectorTileBatchHeader {w : ℕ} {d : SelectorTileBatchReadDivisor w}
    (b : SelectorTileBatch d) (m : ℤ → BitVec w) : Prop where
  reqPtr : m b.state = BitVec.ofInt w b.requests
  outPtr : m (b.state+1) = BitVec.ofInt w b.results
  counter : m (b.state+2) = BitVec.ofInt w (-(b.count : ℤ))
  unit : m (b.state+3) = 1
  jump : (m (b.state+4)).toInt < 0
  division : d.Ready b.state m

theorem SelectorTileBatchHeader.prepared {w : ℕ} {d : SelectorTileBatchReadDivisor w}
    {b : SelectorTileBatch d} {m : ℤ → BitVec w} (h : SelectorTileBatchHeader b m)
    (requests : ∀ j : ℕ, j < b.count → m (b.requests+j) = BitVec.ofInt w (b.source j)) :
    b.Prepared m :=
  ⟨h.reqPtr,h.outPtr,h.counter,h.unit,h.jump,h.division,requests⟩

private def selectorTileBatchSetupOps : List SelectorRegisterOp :=
  [.sub 70 70 70, .sub 69 70 68,
   .add 65 58 70, .add 66 59 70, .sub 67 70 60, .add 71 70 70,
   .add 72 61 70, .sub 73 70 62, .add 74 68 70,
   .add 75 63 62, .sub 75 75 68, .add 76 69 70]

/-- Initialize batch state 65–76, including the division table's last address,
from the actual runtime count, divisor, bit count, and table base. -/
def selectorTileBatchSetup : List Instr :=
  [.one 68] ++ selectorTileBatchSetupOps.map SelectorRegisterOp.instr

@[simp] theorem selectorTileBatchSetup_length : selectorTileBatchSetup.length = 13 := rfl

set_option maxHeartbeats 700000 in
theorem selectorTileBatchSetup_continue {w : ℕ} {d : SelectorTileBatchReadDivisor w}
    (b : SelectorTileBatch d) (before after : List Instr) (m : ℤ → BitVec w) (t : ℕ)
    (ids offsets tile : ℤ) (state : b.state = 65) (mail : SelectorTileBatchMailbox b ids offsets tile m) :
    let P := before ++ selectorTileBatchSetup ++ after
    ∃ next, exec P (t+13) before.length m = exec P t (before.length+13) next ∧
      SelectorTileBatchHeader b next ∧ next 70 = 0 ∧
      (∀ x : ℤ, x < 65 ∨ 77 ≤ x → next x = m x) := by
  let pre := before ++ [Instr.one 68]
  let ready := Function.update m 68 (1 : BitVec w)
  let nxt := selectorTileBatchSetupOps.foldl SelectorRegisterOp.apply ready
  let P := before ++ selectorTileBatchSetup ++ after
  have hstart : exec P (t+13) before.length m = exec P (t+12) pre.length ready := by
    have hi : P.getD before.length .reject = .one 68 := by
      simp [P, selectorTileBatchSetup, List.getD, List.append_assoc]
    rw [show t+13 = t+12+1 by omega,exec,hi]
    have hpre : pre.length = before.length+1 := by simp [pre]
    rw [hpre]
    have hmem : (fun x => if x = (68 : ℤ) then (1 : BitVec w) else m x) = ready := by
      funext x
      simp only [ready,Function.update_apply]
    exact congrArg (exec P (t+12) (before.length+1)) hmem
  have hend : exec P (t+12) pre.length ready = exec P t (before.length+13) nxt := by
    have hlen : selectorTileBatchSetupOps.length = 12 := rfl
    simpa only [hlen,pre,nxt,P,selectorTileBatchSetup,List.append_assoc,List.length_append,List.length_cons,
      List.length_nil,Nat.zero_add,Nat.add_assoc] using
        (SelectorRegisterOp.run_continue pre after selectorTileBatchSetupOps ready t)
  have hn (x : ℤ) (hx : x < 65 ∨ 77 ≤ x) (j : ℤ) (h₀ : 65 ≤ j) (h₁ : j < 77) : x ≠ j := by omega
  have hneg : (-1 : BitVec w).toInt = -1 := by
    change (-(1 : BitVec w)).toInt = -1
    rw [← show BitVec.ofInt w 1 = 1 from rfl, ← BitVec.ofInt_neg]
    have hpow : (0 : ℤ) < 2^(w-1) := by positivity
    exact BitVec.toInt_ofInt_eq_self d.word (by omega) (by omega)
  have negWord (x : ℤ) : - BitVec.ofInt w x = BitVec.ofInt w (-x) := (BitVec.ofInt_neg).symm
  have tableWord : BitVec.ofInt w d.table + BitVec.ofInt w d.bits - 1 =
      BitVec.ofInt w (d.table+d.bits-1) := by
    rw [← show BitVec.ofInt w 1 = 1 from rfl, ← BitVec.ofInt_add, BitVec.sub_eq_add_neg,
      ← BitVec.ofInt_neg, ← BitVec.ofInt_add]
    rfl
  have hx : ∀ x : ℤ, x < 65 ∨ 77 ≤ x → nxt x = m x := by
    intro x h
    simp [nxt,selectorTileBatchSetupOps,SelectorRegisterOp.apply,ready,hn x h]
  refine ⟨nxt,hstart.trans hend,?_,by simp [nxt,selectorTileBatchSetupOps,SelectorRegisterOp.apply],hx⟩
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simpa [state,nxt,selectorTileBatchSetupOps,SelectorRegisterOp.apply,ready] using mail.requests
  · simpa [state,nxt,selectorTileBatchSetupOps,SelectorRegisterOp.apply,ready] using mail.results
  · simp [state,nxt,selectorTileBatchSetupOps,SelectorRegisterOp.apply,ready,mail.count,negWord,
      -BitVec.ofInt_natCast]
  · simp [state,nxt,selectorTileBatchSetupOps,SelectorRegisterOp.apply,ready]
  · have h : nxt 69 = (-1 : BitVec w) := by
      simp [nxt,selectorTileBatchSetupOps,SelectorRegisterOp.apply,ready]
    rw [state,show (65 : ℤ)+4 = 69 by decide,h,hneg]
    decide
  · refine ⟨?_,?_,?_,?_,?_⟩
    · simpa [state,nxt,selectorTileBatchSetupOps,SelectorRegisterOp.apply,ready] using mail.divisor
    · simp [state,nxt,selectorTileBatchSetupOps,SelectorRegisterOp.apply,ready,mail.bits,negWord,
        -BitVec.ofInt_natCast]
    · simp [state,nxt,selectorTileBatchSetupOps,SelectorRegisterOp.apply,ready]
    · simpa [state,nxt,selectorTileBatchSetupOps,SelectorRegisterOp.apply,ready,mail.table,mail.bits,
        -BitVec.ofInt_natCast] using tableWord
    · have h : nxt 76 = (-1 : BitVec w) := by
        simp [nxt,selectorTileBatchSetupOps,SelectorRegisterOp.apply,ready]
      rw [state,show (65 : ℤ)+11 = 76 by decide,h,hneg]
      decide

private def selectorTileGatherSetupOps : List SelectorRegisterOp :=
  [.add 10 55 70, .add 11 56 70, .add 12 57 70, .add 13 65 70,
   .add 14 67 70, .add 15 69 70, .add 19 68 70]

/-- Load the gather's loop registers from the mailbox and initialized reader. -/
def selectorTileGatherSetup : List Instr :=
  selectorTileGatherSetupOps.map SelectorRegisterOp.instr

@[simp] theorem selectorTileGatherSetup_length : selectorTileGatherSetup.length = 7 := rfl


/-- Values in the fixed gather registers at loop entry. -/
structure SelectorTileGatherHeader {w : ℕ} {d : SelectorTileBatchReadDivisor w}
    (b : SelectorTileBatch d) (ids offsets tile : ℤ) (m : ℤ → BitVec w) : Prop where
  ids : m 10 = BitVec.ofInt w ids
  offsets : m 11 = BitVec.ofInt w offsets
  tile : m 12 = BitVec.ofInt w tile
  requests : m 13 = BitVec.ofInt w b.requests
  count : m 14 = BitVec.ofInt w (-(b.count : ℤ))
  jump : (m 15).toInt < 0
  unit : m 19 = BitVec.ofInt w 1

theorem selectorTileGatherSetup_continue {w : ℕ} {d : SelectorTileBatchReadDivisor w}
    (b : SelectorTileBatch d) (before after : List Instr) (m : ℤ → BitVec w) (t : ℕ)
    (ids offsets tile : ℤ) (state : b.state = 65)
    (mail : SelectorTileBatchMailbox b ids offsets tile m)
    (batch : SelectorTileBatchHeader b m) (zero : m 70 = 0) :
    let P := before ++ selectorTileGatherSetup ++ after
    ∃ next, exec P (t+7) before.length m = exec P t (before.length+7) next ∧
      SelectorTileGatherHeader b ids offsets tile next ∧
      (∀ x : ℤ, (x < 10 ∨ 16 ≤ x) → x ≠ 19 → next x = m x) := by
  let next := selectorTileGatherSetupOps.foldl SelectorRegisterOp.apply m
  have req : m 65 = BitVec.ofInt w b.requests := by simpa only [state] using batch.reqPtr
  have cnt : m 67 = BitVec.ofInt w (-(b.count : ℤ)) := by
    simpa only [state,Int.reduceAdd] using batch.counter
  have jmp : (m 69).toInt < 0 := by simpa only [state,Int.reduceAdd] using batch.jump
  have one : m 68 = BitVec.ofInt w 1 := by
    change m 68 = 1
    simpa only [state,Int.reduceAdd] using batch.unit
  refine ⟨next,SelectorRegisterOp.run_continue before after selectorTileGatherSetupOps m t,?_,?_⟩
  · refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · simpa [next,selectorTileGatherSetupOps,SelectorRegisterOp.apply,zero] using mail.ids
    · simpa [next,selectorTileGatherSetupOps,SelectorRegisterOp.apply,zero] using mail.offsets
    · simpa [next,selectorTileGatherSetupOps,SelectorRegisterOp.apply,zero] using mail.tile
    · simpa [next,selectorTileGatherSetupOps,SelectorRegisterOp.apply,zero] using req
    · simpa [next,selectorTileGatherSetupOps,SelectorRegisterOp.apply,zero] using cnt
    · simpa [next,selectorTileGatherSetupOps,SelectorRegisterOp.apply,zero] using jmp
    · simpa [next,selectorTileGatherSetupOps,SelectorRegisterOp.apply,zero] using one
  · intro x hx h19
    have hn (j : ℤ) (h₀ : 10 ≤ j) (h₁ : j < 16) : x ≠ j := by omega
    simp [next,selectorTileGatherSetupOps,SelectorRegisterOp.apply,hn,h19]


private theorem SelectorTileBatchHeader.transport {w : ℕ} {d : SelectorTileBatchReadDivisor w}
    {b : SelectorTileBatch d} {m next : ℤ → BitVec w} (hh : SelectorTileBatchHeader b m)
    (hf : ∀ j : ℤ, 0 ≤ j → j < 12 → next (b.state+j) = m (b.state+j)) :
    SelectorTileBatchHeader b next := by
  refine ⟨?_,(hf 1 (by decide) (by decide)).trans hh.outPtr,
    (hf 2 (by decide) (by decide)).trans hh.counter,(hf 3 (by decide) (by decide)).trans hh.unit,?_,?_⟩
  · simpa using (hf 0 (by decide) (by decide)).trans (by simpa using hh.reqPtr)
  · rw [hf 4 (by decide) (by decide)]
    exact hh.jump
  · exact ⟨(hf 7 (by decide) (by decide)).trans hh.division.divisor,
      (hf 8 (by decide) (by decide)).trans hh.division.bits,
      (hf 9 (by decide) (by decide)).trans hh.division.unit,
      (hf 10 (by decide) (by decide)).trans hh.division.table,
      by rw [hf 11 (by decide) (by decide)]; exact hh.division.jump⟩

/-- The compact setup consumes the mailbox and initializes both caller and gather
registers. Inputs and the independent scatter mailbox are preserved. -/
def selectorTilePrepareBatch : List Instr := selectorTileBatchSetup ++ selectorTileGatherSetup

@[simp] theorem selectorTilePrepareBatch_length : selectorTilePrepareBatch.length = 20 := rfl

theorem selectorTilePrepareBatch_continue {w : ℕ} {d : SelectorTileBatchReadDivisor w}
    (b : SelectorTileBatch d) (before after : List Instr) (m : ℤ → BitVec w) (t : ℕ)
    (ids offsets tile : ℤ) (state : b.state = 65)
    (mail : SelectorTileBatchMailbox b ids offsets tile m) :
    let P := before ++ selectorTilePrepareBatch ++ after
    ∃ next, exec P (t+20) before.length m = exec P t (before.length+20) next ∧
      SelectorTileBatchHeader b next ∧ SelectorTileGatherHeader b ids offsets tile next ∧
      (∀ x : ℤ, (x < 10 ∨ 16 ≤ x) → x ≠ 19 → (x < 65 ∨ 77 ≤ x) → next x = m x) := by
  let pre := before ++ selectorTileBatchSetup
  let P := before ++ selectorTilePrepareBatch ++ after
  have hpre : pre.length = before.length+13 := by simp [pre]
  obtain ⟨mid,hstart,hbatch,hzero,hframe⟩ := selectorTileBatchSetup_continue b before
    (selectorTileGatherSetup ++ after) m (t+7) ids offsets tile state mail
  have mframe (x : ℤ) (hx : x < 65) : mid x = m x := hframe x (Or.inl hx)
  have midMail : SelectorTileBatchMailbox b ids offsets tile mid :=
    ⟨(mframe 55 (by decide)).trans mail.ids,(mframe 56 (by decide)).trans mail.offsets,
      (mframe 57 (by decide)).trans mail.tile,(mframe 58 (by decide)).trans mail.requests,
      (mframe 59 (by decide)).trans mail.results,(mframe 60 (by decide)).trans mail.count,
      (mframe 61 (by decide)).trans mail.divisor,(mframe 62 (by decide)).trans mail.bits,
      (mframe 63 (by decide)).trans mail.table⟩
  obtain ⟨next,hend,hgather,hframe'⟩ :=
    selectorTileGatherSetup_continue b pre after mid t ids offsets tile state midMail hbatch hzero
  have hs : exec P (t+20) before.length m = exec P (t+7) (before.length+13) mid := by
    simpa only [P,selectorTilePrepareBatch,List.append_assoc] using hstart
  have he : exec P (t+7) pre.length mid = exec P t (pre.length+7) next := by
    simpa only [P,pre,selectorTilePrepareBatch,List.append_assoc] using hend
  rw [hpre,show before.length+13+7 = before.length+20 by omega] at he
  refine ⟨next,hs.trans he,hbatch.transport ?_,hgather,?_⟩
  · intro j hj hj'
    exact hframe' _ (Or.inr (by omega)) (by omega)
  · intro x hx h19 hy
    exact (hframe' x hx h19).trans (hframe x hy)

/-- Initialize the batch and gather all source addresses into its request array. -/
def selectorTilePrepareAndGather (entry : ℕ) : List Instr :=
  selectorTilePrepareBatch ++ selectorGatherReadLoop (entry+20)

@[simp] theorem selectorTilePrepareAndGather_length (entry : ℕ) :
    (selectorTilePrepareAndGather entry).length = 31 := rfl

theorem selectorTilePrepareAndGather_continue {w : ℕ} {d : SelectorTileBatchReadDivisor w}
    (b : SelectorTileBatch d) (before after : List Instr) (m : ℤ → BitVec w) (t : ℕ)
    (ids offsets tile : ℤ) (request offset : ℕ → ℤ) (state : b.state = 65)
    (mail : SelectorTileBatchMailbox b ids offsets tile m)
    (hids : 20 ≤ ids) (hiEnd : ids+b.count < (2 : ℤ)^(w-1))
    (hiApart : ids+b.count ≤ b.requests ∨ b.requests+b.count ≤ ids)
    (hrow : ∀ j < b.count, m (ids+j) = BitVec.ofInt w (request j))
    (hoff : ∀ j < b.count, m (offsets+request j) = BitVec.ofInt w (offset j))
    (hoffAddr : ∀ j < b.count, 20 ≤ offsets+request j ∧ offsets+request j < (2 : ℤ)^(w-1) ∧
      (offsets+request j < b.requests ∨ b.requests+b.count ≤ offsets+request j))
    (hrowApart : ∀ j < b.count, ids+j < 65 ∨ (77 : ℤ) ≤ ids+j)
    (hoffApart : ∀ j < b.count, offsets+request j < 65 ∨ (77 : ℤ) ≤ offsets+request j)
    (hsource : ∀ j < b.count, b.source j = tile+offset j) :
    let P := before ++ selectorTilePrepareAndGather before.length ++ after
    ∃ next, exec P (t+(10*b.count+2)+20) before.length m =
      exec P t (before.length+31) next ∧ b.Prepared next ∧
      (∀ x : ℤ, 20 ≤ x → (x < 65 ∨ 77 ≤ x) →
        (x < b.requests ∨ b.requests+b.count ≤ x) → next x = m x) ∧
      (∀ x : ℤ, x < 0 → next x = m x) := by
  let pre := before ++ selectorTilePrepareBatch
  let post := selectorGatherReadLoop (before.length+20) ++ after
  let P := before ++ selectorTilePrepareAndGather before.length ++ after
  have hpre : pre.length = before.length+20 := by simp [pre]
  have hcode : pre ++ selectorGatherReadLoop pre.length ++ after = P := by
    rw [hpre]
    simp only [pre,P,selectorTilePrepareAndGather,List.append_assoc]
  obtain ⟨mid,hinit,hb,hg,hframe⟩ := selectorTilePrepareBatch_continue b before
    post m (t+(10*b.count+2)) ids offsets tile state mail
  have hreqLow := b.requestLower
  have hrange := b.resultLower
  have hword := b.addressUpper
  have preserve (x : ℤ) (hx : 20 ≤ x) (ha : x < 65 ∨ 77 ≤ x) : mid x = m x :=
    hframe x (Or.inr (by omega)) (by omega) ha
  have hrow' (j : ℕ) (hj : j < b.count) : mid (ids+j) = BitVec.ofInt w (request j) :=
    (preserve _ (by omega) (hrowApart j hj)).trans (hrow j hj)
  have hoff' (j : ℕ) (hj : j < b.count) : mid (offsets+request j) = BitVec.ofInt w (offset j) :=
    (preserve _ (hoffAddr j hj).1 (hoffApart j hj)).trans (hoff j hj)
  obtain ⟨next,hscan,hrows,hframe'⟩ := selectorGatherReadLoop_continue_packed pre after b.count t mid
    ids offsets tile b.requests request offset d.word (by omega) hids (by omega)
    hiEnd (by omega) hiApart hrow' hoff' hoffAddr
    hg.ids hg.offsets hg.tile hg.requests hg.count hg.jump hg.unit
  rw [hcode,hpre,show before.length+20+11 = before.length+31 by omega] at hscan
  have hstart : exec P (t+(10*b.count+2)+20) before.length m =
      exec P (t+(10*b.count+2)) (before.length+20) mid := by
    simpa only [P,post,selectorTilePrepareAndGather,List.append_assoc] using hinit
  refine ⟨next,hstart.trans hscan,selectorGatheredBatch_prepared b mid next tile offset
    (by omega) hb.reqPtr hb.outPtr hb.counter hb.unit hb.jump hb.division hsource hrows hframe',?_,?_⟩
  · intro x hx hy hreq
    exact (hframe' x (by omega) (by omega) (by omega) (by omega) hreq).trans (preserve x hx hy)
  · intro x hx
    exact (hframe' x (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))).trans
      (hframe x (Or.inl (by omega)) (by omega) (Or.inl (by omega)))

end APSPResearch

end

/-! ### merged from `SelectorTileLaunchRelay` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open EndStatement

/-- Load the fixed dispatch cells of a packed runtime arena. Only the
metadata row pointer in register 20 is needed at entry. -/
theorem SelectorTileArena.relay_packed {w : ℕ} (p : SelectorTileArena) (h : p.Fits w)
    (before after : List Instr) (m : ℤ → BitVec w) (t : ℕ)
    (hStart : 55 ≤ p.start) (hPtr : m 20 = BitVec.ofInt w p.metadata.start)
    (hLoad : SelectorMetadataLoaded m p.metadata.start (p.packedMetadata h)) :
    let P := before ++ selectorTileDispatchRelay ++ after
    ∃ next, exec P (t+26) before.length m = exec P t (before.length+26) next ∧
      next 46 = BitVec.ofInt w (((p.leftPhase h).descriptor:ℤ)+14) ∧
      next 47 = BitVec.ofInt w (((p.rightPhase h).descriptor:ℤ)+14) ∧
      next 48 = BitVec.ofInt w (((p.outputPhase h).descriptor:ℤ)+14) ∧
      SelectorMetadataLoaded next 49
        (selectorProductDescriptorWords (p.leftPhase h).outputStart
          (p.rightPhase h).outputStart p.products (p.rank^p.depth)) ∧
      (∀ z : ℤ, 55 ≤ z → next z = m z) ∧
      (∀ z : ℤ, z < 0 → next z = m z) := by
  let q : ℤ := p.metadata.start
  have hp : 55 ≤ q := by
    change (55:ℤ) ≤ (p.metadata.start:ℕ)
    exact_mod_cast (show 55 ≤ p.metadata.start by
      simp only [SelectorTileArena.metadata,SelectorTileArena.outCoef,SelectorTileArena.rightCoef,
        SelectorTileArena.leftCoef]
      omega)
  have hend : q+36 < (2:ℤ)^(w-1) := by
    have hspace : p.metadata.start+36 ≤ p.endAddress := by
      simp only [SelectorTileArena.endAddress,SelectorTileArena.records,SelectorTileArena.stack,
        SelectorTileArena.offset,SelectorTileArena.space,SelectorTileArena.power,SelectorTileArena.outputWork,
        SelectorTileArena.products,SelectorTileArena.rightWork,SelectorTileArena.leftWork,
        SelectorTileArena.rightInput,SelectorTileArena.leftInput,SelectorTileMetadataLayout.limit]
      omega
    exact (show q+36 ≤ (p.endAddress:ℤ) by
      change (p.metadata.start:ℤ)+36 ≤ (p.endAddress:ℤ)
      exact_mod_cast hspace).trans_lt h.top
  obtain ⟨next,he,hrelay,hframe,hnegative⟩ := selectorTileDispatchRelay_continue_highFrame before after m q t
    (by have h := h.width; omega) hp hend hPtr
  obtain ⟨hl,hr,hp',ho⟩ := p.packedMetadata_split h m hLoad
  have hr' : SelectorMetadataLoaded m (q+15)
      ((p.rightConfig h).descriptorWithPointer (q+15) p.rightWork p.rightInput 1) := by
    simpa [SelectorTileArena.rightHeader,SelectorTileMetadataLayout.rightPointer,Nat.cast_add,q] using hr
  have ho' : SelectorMetadataLoaded m (q+36)
      ((p.outputConfig h).descriptorWithPointer (q+36) p.outputWork p.products 1) := by
    simpa [SelectorTileArena.outputHeader,SelectorTileMetadataLayout.outputPointer,Nat.cast_add,q] using ho
  have hp'' : SelectorMetadataLoaded m (q+30)
      (selectorProductDescriptorWords (p.leftPhase h).outputStart
        (p.rightPhase h).outputStart p.products (p.rank^p.depth)) := by
    simpa [SelectorTileArena.productsHeader,SelectorTileMetadataLayout.products,Nat.cast_add,q] using hp'
  have hl' : SelectorMetadataLoaded m q
      ((p.leftConfig h).descriptorWithPointer q p.leftWork p.leftInput 1) := hl
  obtain ⟨hL,hR,hO,hProd⟩ := hrelay.of_metadata p.leftWork p.leftInput 1 p.rightWork p.rightInput 1
    p.outputWork p.products 1 (p.leftPhase h).outputStart (p.rightPhase h).outputStart
    p.products (p.rank^p.depth) hl' hr' ho' hp''
  refine ⟨next,he,?_,?_,?_,hProd,hframe,hnegative⟩
  · have hdesc : (p.leftPhase h).descriptor = p.metadata.start+1 := rfl
    simpa [hdesc,Nat.cast_add,add_assoc,q] using hL
  · have hdesc : (p.rightPhase h).descriptor = p.metadata.start+16 := rfl
    simpa [hdesc,Nat.cast_add,add_assoc,q] using hR
  · have hdesc : (p.outputPhase h).descriptor = p.metadata.start+37 := rfl
    simpa [hdesc,Nat.cast_add,add_assoc,q] using hO


/-- Runtime launch from a metadata row and request mailbox. Its instruction
operands do not depend on the arena, descriptor addresses or request count. -/
def selectorTileRuntimeBatch (entry : ℕ) : List Instr :=
  [selectorTileDispatchRelay, selectorTilePrepareAndGather (entry+26),
    selectorRectangularTileBatchRead (entry+57) selectorRuntimeTileDispatch 65].flatten

theorem selectorTileRuntimeBatch_length (entry : ℕ) :
    (selectorTileRuntimeBatch entry).length = 1015 := by
  simp [selectorTileRuntimeBatch,selectorRectangularTileBatchRead]

def SelectorTileArena.runtimeCoreFuel {w : ℕ} (p : SelectorTileArena) (h : p.Fits w)
    (F : ScaledIntegerSelectorFormula p.rows p.inner p.cols p.rank) : ℕ :=
  (p.leftPhase h).fuel (fun t j => F.formula.leftWeight t (finProdFinEquiv.symm j)) +
  (p.rightPhase h).fuel (fun t j => F.formula.rightWeight t (finProdFinEquiv.symm j)) +
  (10*p.rank^p.depth+9) +
  (p.outputPhase h).fuel (fun j t => F.formula.outputWeight (finProdFinEquiv.symm j) t)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
/-- Relay one packed metadata row, initialize the reader, gather the
requested addresses, run the tile once, then decode all requested entries. -/
theorem SelectorTileArena.runBatchRuntime {w : ℕ} (p : SelectorTileArena) (h : p.Fits w)
    (F : ScaledIntegerSelectorFormula p.rows p.inner p.cols p.rank)
    {d : SelectorTileBatchReadDivisor w} (b : SelectorTileBatch d)
    (inputL inputR : ℕ → ℤ)
    (A : Matrix (Fin p.depth → Fin p.rows) (Fin p.depth → Fin p.inner) ℤ)
    (B : Matrix (Fin p.depth → Fin p.inner) (Fin p.depth → Fin p.cols) ℤ)
    (rows : ℕ → (Fin p.depth → Fin p.rows)) (cols : ℕ → (Fin p.depth → Fin p.cols))
    (before after : List Instr) (m : ℤ → BitVec w) (t : ℕ)
    (ids offsets tile : ℤ) (request offset : ℕ → ℤ)
    (hload : SelectorMetadataLoaded m p.metadata.start (p.packedMetadata h))
    (hPtr : m 20 = BitVec.ofInt w p.metadata.start)
    (hcoefL : ∀ (i : Fin p.rank) (j : Fin p.leftWidth),
      m ((p.leftCoef:ℤ)+i.val*p.leftWidth+j.val) = BitVec.ofInt w (F.formula.leftWeight i (finProdFinEquiv.symm j)))
    (hcoefR : ∀ (i : Fin p.rank) (j : Fin p.rightWidth),
      m ((p.rightCoef:ℤ)+i.val*p.rightWidth+j.val) = BitVec.ofInt w (F.formula.rightWeight i (finProdFinEquiv.symm j)))
    (hcoefO : ∀ (i : Fin p.outWidth) (j : Fin p.rank),
      m ((p.outCoef:ℤ)+i.val*p.rank+j.val) = BitVec.ofInt w (F.formula.outputWeight (finProdFinEquiv.symm i) j))
    (hinL : (p.leftPhase h).InputReady inputL m) (hinR : (p.rightPhase h).InputReady inputR m)
    (hMeta : b.state = 65) (hReqEnd : b.requests+b.count ≤ (p.start : ℤ))
    (mail : SelectorTileBatchMailbox b ids offsets tile m)
    (hids : 55 ≤ ids) (hiEnd : ids+b.count < (2 : ℤ)^(w-1))
    (hiApart : ids+b.count ≤ b.requests ∨ b.requests+b.count ≤ ids)
    (hrow : ∀ j < b.count, m (ids+j) = BitVec.ofInt w (request j))
    (hoff : ∀ j < b.count, m (offsets+request j) = BitVec.ofInt w (offset j))
    (hoffAddr : ∀ j < b.count, 55 ≤ offsets+request j ∧ offsets+request j < (2 : ℤ)^(w-1) ∧
      (offsets+request j < b.requests ∨ b.requests+b.count ≤ offsets+request j))
    (hrowApart : ∀ j < b.count, ids+j < 65 ∨ (77 : ℤ) ≤ ids+j)
    (hoffApart : ∀ j < b.count, offsets+request j < 65 ∨ (77 : ℤ) ≤ offsets+request j)
    (hGSource : ∀ j < b.count, b.source j = tile+offset j)
    (hScale : (d.divisor : ℤ) = F.scale^p.depth)
    (hSource : ∀ a : ℕ, a < b.count →
      b.source a = selectorTraceAddress (p.rows*p.cols) p.rank p.depth p.outputWork
        (finFunctionFinEquiv (fun s => finProdFinEquiv (rows a s,cols a s))))
    (hValue : ∀ a : ℕ, a < b.count → b.value a = (A*B) (rows a) (cols a))
    (hPackL : ∀ x : Fin p.depth → Fin p.leftWidth,
      inputL (p.leftInput+(finFunctionFinEquiv x).val) = selectorTraceReadMatrices A B (Sum.inl x))
    (hPackR : ∀ x : Fin p.depth → Fin p.rightWidth,
      inputR (p.rightInput+(finFunctionFinEquiv x).val) = selectorTraceReadMatrices A B (Sum.inr x)) :
    let P := before ++ selectorTileRuntimeBatch before.length ++ after
    let tileFuel := (16*d.bits+31)*b.count+2+p.runtimeCoreFuel h F
    let gatherFuel := (10*b.count+2)+20
    ∃ next, exec P (t+tileFuel+gatherFuel+26) before.length m =
      exec P t (before.length+1015) next ∧
      (∀ a : ℕ, a < b.count → (next (b.results+a)).toInt = (A*B) (rows a) (cols a)) ∧
      (∀ z : ℤ, 55 ≤ z → z < p.start → d.Protected z →
        (z < 65 ∨ 77 ≤ z) →
        (z < b.requests ∨ b.requests+b.count ≤ z) →
        (z < b.results ∨ b.results+b.count ≤ z) → next z = m z) ∧
      (∀ z : ℤ, z < 0 → next z = m z) ∧
      (∀ j : ℕ, j < b.count → next (b.requests+j) = BitVec.ofInt w (b.source j)) ∧
      (∀ x : ℕ, 77 ≤ x →
        ((p.leftPhase h).Protected x ∧ (p.rightPhase h).Protected x ∧ (p.outputPhase h).Protected x ∧
          (x < p.products ∨ p.products+p.rank^p.depth ≤ x) ∨ p.endAddress ≤ x) →
        d.Protected x → ((x : ℤ) < b.requests ∨ b.requests+b.count ≤ (x : ℤ)) →
        ((x : ℤ) < b.results ∨ b.results+b.count ≤ (x : ℤ)) → next x = m x) := by
  let e := before.length
  let preR := before ++ selectorTileDispatchRelay
  let preG := preR ++ selectorTilePrepareAndGather (e+26)
  let postG := selectorRectangularTileBatchRead (e+57) selectorRuntimeTileDispatch 65 ++ after
  let postR := selectorTilePrepareAndGather (e+26) ++ postG
  let P := before ++ selectorTileRuntimeBatch e ++ after
  let tileFuel := (16*d.bits+31)*b.count+2+p.runtimeCoreFuel h F
  let gatherFuel := (10*b.count+2)+20
  have hpreR : preR.length = e+26 := by simp [preR,e]
  have hpreG : preG.length = e+57 := by simp [preG,hpreR,Nat.add_assoc]
  have hReqLow := b.requestLower
  have hStart : 55 ≤ p.start := by omega
  obtain ⟨mid,heR,hL,hR,hO,hProd,hfR,hNegR⟩ :=
    p.relay_packed h before postR m (t+tileFuel+gatherFuel) hStart hPtr hload
  have hRelayedMail : SelectorTileBatchMailbox b ids offsets tile mid := by
    exact ⟨(hfR 55 (by decide)).trans mail.ids,(hfR 56 (by decide)).trans mail.offsets,
      (hfR 57 (by decide)).trans mail.tile,(hfR 58 (by decide)).trans mail.requests,
      (hfR 59 (by decide)).trans mail.results,(hfR 60 (by decide)).trans mail.count,
      (hfR 61 (by decide)).trans mail.divisor,(hfR 62 (by decide)).trans mail.bits,
      (hfR 63 (by decide)).trans mail.table⟩
  have hrow' (j : ℕ) (hj : j < b.count) : mid (ids+j) = BitVec.ofInt w (request j) :=
    (hfR _ (by omega)).trans (hrow j hj)
  have hoff' (j : ℕ) (hj : j < b.count) : mid (offsets+request j) = BitVec.ofInt w (offset j) :=
    (hfR _ (hoffAddr j hj).1).trans (hoff j hj)
  obtain ⟨gathered,heG,hPrepared,hfG,hNegG⟩ := selectorTilePrepareAndGather_continue b preR postG mid
    (t+tileFuel) ids offsets tile request offset hMeta hRelayedMail (by omega) hiEnd hiApart hrow' hoff'
    (fun j hj => ⟨by have h := (hoffAddr j hj).1; omega,(hoffAddr j hj).2⟩)
    hrowApart hoffApart hGSource
  have hCtl (x : ℤ) (hx : 46 ≤ x) (hx' : x < 55) : gathered x = mid x :=
    hfG x (by omega) (Or.inl (by omega)) (Or.inl (by omega))
  have hgL := (hCtl 46 (by decide) (by decide)).trans hL
  have hgR := (hCtl 47 (by decide) (by decide)).trans hR
  have hgO := (hCtl 48 (by decide) (by decide)).trans hO
  have hgProd : SelectorMetadataLoaded gathered 49
      (selectorProductDescriptorWords (p.leftPhase h).outputStart
        (p.rightPhase h).outputStart p.products (p.rank^p.depth)) := by
    intro i
    have hi : (i.val:ℤ) < 6 := by
      have h : i.val < 6 := by simpa only [selectorProductDescriptorWords_length] using i.isLt
      exact_mod_cast h
    exact (hCtl _ (by omega) (by omega)).trans (hProd i)
  have hFrame (z : ℤ) (hz : (p.start:ℤ) ≤ z) : gathered z = m z := by
    exact (hfG z (by omega) (Or.inr (by omega)) (Or.inr (by omega))).trans (hfR z (by omega))
  obtain ⟨next,heTile,hvalues,htileFrame,hNegTile,hPointwise⟩ :=
    p.runBatchFixed h F b inputL inputR A B rows cols preG after m gathered t
      hload hcoefL hcoefR hcoefO hinL hinR hStart hgL hgR hgO hgProd hFrame hPrepared
      hMeta hReqEnd hScale hSource hValue hPackL hPackR
  have hprogramR : before ++ selectorTileDispatchRelay ++ postR = P := by
    simp only [P,selectorTileRuntimeBatch,postR,postG,List.flatten_cons,List.flatten_nil,
      List.append_nil,List.append_assoc]
  have hprogramG : preR ++ selectorTilePrepareAndGather preR.length ++ postG = P := by
    rw [hpreR]
    simpa only [preR,postR,List.append_assoc] using hprogramR
  have hprogramTile : preG ++ selectorRectangularTileBatchRead preG.length selectorRuntimeTileDispatch 65 ++ after = P := by
    rw [hpreG]
    simpa only [preG,hpreR,postG,List.append_assoc] using hprogramG
  have hRelayEnd : exec P (t+tileFuel+gatherFuel+26) e m = exec P (t+tileFuel+gatherFuel) preR.length mid := by
    rw [hprogramR] at heR
    simpa only [hpreR] using heR
  have hGatherEnd : exec P (t+tileFuel+gatherFuel) preR.length mid = exec P (t+tileFuel) preG.length gathered := by
    rw [hprogramG] at heG
    simpa only [gatherFuel,hpreR,hpreG,Nat.add_assoc] using heG
  have hTileEnd : exec P (t+tileFuel) preG.length gathered = exec P t (e+1015) next := by
    have hc : exec (preG ++ selectorRectangularTileBatchRead preG.length selectorRuntimeTileDispatch 65 ++ after)
        (t+tileFuel) preG.length gathered =
        exec (preG ++ selectorRectangularTileBatchRead preG.length selectorRuntimeTileDispatch 65 ++ after)
          t (preG.length+958) next := by
      simpa only [tileFuel,SelectorTileArena.runtimeCoreFuel,selectorRuntimeTileDispatch,Nat.add_assoc] using heTile
    rw [hprogramTile,hpreG] at hc
    simpa only [hpreG,Nat.add_assoc] using hc
  refine ⟨next,hRelayEnd.trans (hGatherEnd.trans hTileEnd),hvalues,?_,?_,?_,?_⟩
  · intro z hLow hHigh hd hState hReq hRes
    exact (htileFrame z (by omega) hHigh hd hRes (by omega) (by omega) (by omega) (by omega)).trans
      ((hfG z (by omega) hState hReq).trans (hfR z hLow))
  · intro z hz
    exact (hNegTile z hz).trans ((hNegG z hz).trans (hNegR z hz))
  · intro j hj
    have hReqUpper : b.requests+(j : ℤ) < p.start := by omega
    have hRes := b.resultLower
    exact (htileFrame _ (by omega) hReqUpper (b.requestFrame j hj)
      (Or.inl (by omega)) (by omega) (by omega) (by omega) (by omega)).trans
      (hPrepared.request j hj)
  · intro x hx hProtect hDiv hReq hRes
    exact (hPointwise x (hProtect.imp id (fun hEnd => p.protects_suffix h hEnd)) hDiv hRes
      (by omega) (by omega) (by omega) (by omega)).trans
      ((hfG x (by omega) (Or.inr (by omega)) hReq).trans (hfR x (by omega)))


/-- The relay and reader setup cost a constant, and address gathering adds
ten RAM steps per request. The shared startup keeps the padded rank rate. -/
theorem SelectorTileArena.runtimeBatchFuel_logRate {w : ℕ}
    (p : SelectorTileArena) (h : p.Fits w)
    (F : ScaledIntegerSelectorFormula p.rows p.inner p.cols p.rank)
    (inner bits requests : ℕ) (W : ℝ)
    (hDepth : p.depth = (Nat.log p.inner inner).succ)
    (hInner : 0 < inner) (hLeft : p.leftWidth ≤ p.rank)
    (hRight : p.rightWidth ≤ p.rank) (hOutput : p.outWidth ≤ p.rank)
    (hW : 0 ≤ W) (hRank : (p.rank:ℝ) ≤ (p.inner:ℝ)^W) :
    ((p.runtimeCoreFuel h F+((16*bits+31)*requests+2)+((10*requests+2)+20)+26 : ℕ):ℝ) ≤
      (selectorBilinearMachineCoefficient p.rows p.inner p.cols p.rank p.depth+45*p.depth+232 : ℕ) *
        (p.inner:ℝ)^W*(inner:ℝ)^W + ((16*bits+41)*requests+50 : ℕ) := by
  have hb := selectorTileBatchReadFuel_logRate (p.leftPhase h) (p.rightPhase h) (p.outputPhase h)
    F.formula W bits requests hDepth rfl rfl hInner hLeft hRight hOutput h.rank hW hRank
  have hbase :
      ((p.runtimeCoreFuel h F+((16*bits+31)*requests+2) : ℕ):ℝ) ≤
      (selectorBilinearMachineCoefficient p.rows p.inner p.cols p.rank p.depth+45*p.depth+232 : ℕ) *
        (p.inner:ℝ)^W*(inner:ℝ)^W + ((16*bits+31)*requests+2 : ℕ) := hb
  calc
    _ ≤ (selectorBilinearMachineCoefficient p.rows p.inner p.cols p.rank p.depth+45*p.depth+232 : ℕ) *
          (p.inner:ℝ)^W*(inner:ℝ)^W + ((16*bits+31)*requests+2 : ℕ) + ((10*requests+2)+20 : ℕ) + 26 := by
      rw [Nat.cast_add,Nat.cast_add]
      simpa only [Nat.cast_ofNat] using add_le_add_left (add_le_add_left hbase ((10*requests+2+20:ℕ):ℝ)) (26:ℝ)
    _ = _ := by push_cast; ring

end APSPResearch

end

/-! ### merged from `SelectorTileRuntimeScatter` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-! Execute one rectangular selector batch and accumulate its requested
matrix entries in caller result cells. -/

namespace APSPResearch

open EndStatement

/-- A caller cell untouched by the runtime setup, tile, and selected reads. -/
def SelectorTileBatch.RuntimeCallerCell {w : ℕ} {d : SelectorTileBatchReadDivisor w}
    (b : SelectorTileBatch d) (arenaStart : ℕ) (z : ℤ) : Prop :=
  55 ≤ z ∧ z < arenaStart ∧ d.Protected z ∧ (z < 65 ∨ 77 ≤ z) ∧
    (z < b.requests ∨ b.requests+b.count ≤ z) ∧
    (z < b.results ∨ b.results+b.count ≤ z)

/-- Geometry for accumulating a single batch outside its tile workspace and
temporary arrays. IDs are allowed to repeat. -/
structure SelectorTileRuntimeScatter {w : ℕ} {d : SelectorTileBatchReadDivisor w}
    (b : SelectorTileBatch d) (arenaStart : ℕ) (ids : ℤ) (request : ℕ → ℤ) where
  desc : ℤ
  base : ℤ
  mailbox : b.RuntimeCallerCell arenaStart 64
  descriptor : ∀ k : ℕ, k < 6 → b.RuntimeCallerCell arenaStart (desc+k)
  idsProtected : ∀ k : ℕ, k < b.count → b.RuntimeCallerCell arenaStart (ids+k)
  targetProtected : ∀ k : ℕ, k < b.count → b.RuntimeCallerCell arenaStart (base+request k)
  apartIds : ∀ k : ℕ, k < b.count →
    base+request k < ids ∨ ids+b.count ≤ base+request k

/-- Scatter descriptor words and mailbox pointer in caller memory. -/
structure SelectorTileRuntimeScatter.Loaded {w : ℕ} {d : SelectorTileBatchReadDivisor w}
    {b : SelectorTileBatch d} {arenaStart : ℕ} {ids : ℤ} {request : ℕ → ℤ}
    (s : SelectorTileRuntimeScatter b arenaStart ids request) (m : ℤ → BitVec w) : Prop where
  mailbox : m 64 = BitVec.ofInt w (s.desc+6)
  ids : m s.desc = BitVec.ofInt w ids
  results : m (s.desc+1) = BitVec.ofInt w b.results
  base : m (s.desc+2) = BitVec.ofInt w s.base
  count : m (s.desc+3) = BitVec.ofInt w (-(b.count : ℤ))
  jump : m (s.desc+4) = BitVec.ofInt w (-1)
  unit : m (s.desc+5) = BitVec.ofInt w 1

/-- The fixed program initializes the tile and gather at runtime, computes
the tile once, decodes its selected entries, and scatters their contributions. -/
def selectorTileRuntimeBatchScatter (entry : ℕ) : List Instr :=
  selectorTileRuntimeBatch entry ++ selectorMailboxScatter (entry+1015)

@[simp] theorem selectorTileRuntimeBatchScatter_length (entry : ℕ) :
    (selectorTileRuntimeBatchScatter entry).length = 1048 := by
  simp [selectorTileRuntimeBatchScatter,selectorTileRuntimeBatch_length,
    selectorMailboxScatter,selectorLoadAndScatter,selectorScatterLoadDescriptor,selectorScatterLoadRegisters]

private theorem selectorRuntimeBatchScatterFuel (t core bits count : ℕ) :
    t+11*count+23+((16*bits+31)*count+2+core)+((10*count+2)+20)+26 =
      t+(core+(16*bits+52)*count+73) := by ring

/-- Accumulate one launched batch relative to its original caller memory. The
equation also gives a frame for later launches at addresses outside the scatter
targets and current working buffers. -/
theorem SelectorTileArena.runBatchScatterRuntime {w : ℕ} (p : SelectorTileArena) (h : p.Fits w)
    (F : ScaledIntegerSelectorFormula p.rows p.inner p.cols p.rank)
    {d : SelectorTileBatchReadDivisor w} (b : SelectorTileBatch d)
    (inputL inputR : ℕ → ℤ)
    (A : Matrix (Fin p.depth → Fin p.rows) (Fin p.depth → Fin p.inner) ℤ)
    (B : Matrix (Fin p.depth → Fin p.inner) (Fin p.depth → Fin p.cols) ℤ)
    (rows : ℕ → (Fin p.depth → Fin p.rows)) (cols : ℕ → (Fin p.depth → Fin p.cols))
    (before after : List Instr) (m : ℤ → BitVec w) (t : ℕ)
    (ids offsets tile : ℤ) (request offset : ℕ → ℤ)
    (hload : SelectorMetadataLoaded m p.metadata.start (p.packedMetadata h))
    (hPtr : m 20 = BitVec.ofInt w p.metadata.start)
    (hcoefL : ∀ (i : Fin p.rank) (j : Fin p.leftWidth),
      m ((p.leftCoef:ℤ)+i.val*p.leftWidth+j.val) = BitVec.ofInt w (F.formula.leftWeight i (finProdFinEquiv.symm j)))
    (hcoefR : ∀ (i : Fin p.rank) (j : Fin p.rightWidth),
      m ((p.rightCoef:ℤ)+i.val*p.rightWidth+j.val) = BitVec.ofInt w (F.formula.rightWeight i (finProdFinEquiv.symm j)))
    (hcoefO : ∀ (i : Fin p.outWidth) (j : Fin p.rank),
      m ((p.outCoef:ℤ)+i.val*p.rank+j.val) = BitVec.ofInt w (F.formula.outputWeight (finProdFinEquiv.symm i) j))
    (hinL : (p.leftPhase h).InputReady inputL m) (hinR : (p.rightPhase h).InputReady inputR m)
    (hMeta : b.state = 65) (hReqEnd : b.requests+b.count ≤ (p.start : ℤ))
    (mail : SelectorTileBatchMailbox b ids offsets tile m)
    (hids : 55 ≤ ids) (hiEnd : ids+b.count < (2 : ℤ)^(w-1))
    (hiApart : ids+b.count ≤ b.requests ∨ b.requests+b.count ≤ ids)
    (hrow : ∀ j < b.count, m (ids+j) = BitVec.ofInt w (request j))
    (hoff : ∀ j < b.count, m (offsets+request j) = BitVec.ofInt w (offset j))
    (hoffAddr : ∀ j < b.count, 55 ≤ offsets+request j ∧ offsets+request j < (2 : ℤ)^(w-1) ∧
      (offsets+request j < b.requests ∨ b.requests+b.count ≤ offsets+request j))
    (hrowApart : ∀ j < b.count, ids+j < 65 ∨ (77 : ℤ) ≤ ids+j)
    (hoffApart : ∀ j < b.count, offsets+request j < 65 ∨ (77 : ℤ) ≤ offsets+request j)
    (hGSource : ∀ j < b.count, b.source j = tile+offset j)
    (hScale : (d.divisor : ℤ) = F.scale^p.depth)
    (hSource : ∀ a : ℕ, a < b.count →
      b.source a = selectorTraceAddress (p.rows*p.cols) p.rank p.depth p.outputWork
        (finFunctionFinEquiv (fun s => finProdFinEquiv (rows a s,cols a s))))
    (hValue : ∀ a : ℕ, a < b.count → b.value a = (A*B) (rows a) (cols a))
    (hPackL : ∀ x : Fin p.depth → Fin p.leftWidth,
      inputL (p.leftInput+(finFunctionFinEquiv x).val) = selectorTraceReadMatrices A B (Sum.inl x))
    (hPackR : ∀ x : Fin p.depth → Fin p.rightWidth,
      inputR (p.rightInput+(finFunctionFinEquiv x).val) = selectorTraceReadMatrices A B (Sum.inr x))
    (s : SelectorTileRuntimeScatter b p.start ids request) (hs : s.Loaded m) :
    let P := before ++ selectorTileRuntimeBatchScatter before.length ++ after
    ∃ next, exec P (t+(p.runtimeCoreFuel h F+(16*d.bits+52)*b.count+73)) before.length m =
      exec P t (before.length+1048) next ∧
      (∀ z : ℤ, b.RuntimeCallerCell p.start z →
        next z = m z + BitVec.ofInt w
          (∑ j ∈ Finset.range b.count, if z = s.base+request j then (A*B) (rows j) (cols j) else 0)) ∧
      (∀ z : ℤ, z < 0 → next z = m z) := by
  let pre := before ++ selectorTileRuntimeBatch before.length
  let tail := selectorMailboxScatter (before.length+1015) ++ after
  have hpre : pre.length = before.length+1015 := by simp [pre,selectorTileRuntimeBatch_length]
  obtain ⟨mid,he,hvalues,hframe,hNegTile,_,_⟩ := p.runBatchRuntime h F b inputL inputR A B rows cols
    before tail m (t+11*b.count+23) ids offsets tile request offset
    hload hPtr hcoefL hcoefR hcoefO hinL hinR hMeta hReqEnd mail hids hiEnd hiApart hrow hoff
    hoffAddr hrowApart hoffApart hGSource hScale hSource hValue hPackL hPackR
  have keep (z : ℤ) (hz : b.RuntimeCallerCell p.start z) : mid z = m z :=
    hframe z hz.1 hz.2.1 hz.2.2.1 hz.2.2.2.1 hz.2.2.2.2.1 hz.2.2.2.2.2
  have lower (z : ℤ) (hz : b.RuntimeCallerCell p.start z) : 46 ≤ z := by
    have hl := hz.1
    omega
  have upper (z : ℤ) (hz : b.RuntimeCallerCell p.start z) : z < 2^(w-1) := by
    have hh := hz.2.1
    have ht := h.top
    have hstart := p.start_le_endAddress
    omega
  have hDescKeep (k : ℕ) (hk : k < 6) : mid (s.desc+k) = m (s.desc+k) :=
    keep _ (s.descriptor k hk)
  have hDescLower : 46 ≤ s.desc := by simpa using lower _ (s.descriptor 0 (by decide))
  have hDescEnd : s.desc+6 < (2 : ℤ)^(w-1) := by
    have hlast := (s.descriptor 5 (by decide)).2.1
    have ht := h.top
    have hstart := p.start_le_endAddress
    norm_num at hlast
    omega
  have hresult := b.resultLower
  have hrequest := b.requestLower
  have htop := b.addressUpper
  obtain ⟨next,hscatter,hfinal⟩ := selectorMailboxScatter_continue pre after b.count t mid
    s.desc ids b.results s.base request (fun j => (A*B) (rows j) (cols j))
    d.word (by omega) (by omega) (by omega) hiEnd b.addressUpper
    (fun j hj => (keep _ (s.idsProtected j hj)).trans (hrow j hj))
    (fun j hj => by rw [← hvalues j hj,BitVec.ofInt_toInt])
    (fun j hj => ⟨lower _ (s.targetProtected j hj),upper _ (s.targetProtected j hj)⟩)
    (fun j hj => ⟨s.apartIds j hj,(s.targetProtected j hj).2.2.2.2.2⟩)
    hDescLower hDescEnd (upper _ s.mailbox) ((keep _ s.mailbox).trans hs.mailbox)
    ((show mid s.desc = m s.desc by simpa using hDescKeep 0 (by decide)).trans hs.ids)
    ((hDescKeep 1 (by decide)).trans hs.results) ((hDescKeep 2 (by decide)).trans hs.base)
    ((hDescKeep 3 (by decide)).trans hs.count) ((hDescKeep 4 (by decide)).trans hs.jump)
    ((hDescKeep 5 (by decide)).trans hs.unit)
  rw [hpre,show before.length+1015+33 = before.length+1048 by omega] at hscatter
  refine ⟨next,?_,?_,?_⟩
  · have hrun := he.trans (by simpa only [pre,tail,List.append_assoc,Nat.add_assoc] using hscatter)
    rw [selectorRuntimeBatchScatterFuel] at hrun
    simpa only [selectorTileRuntimeBatchScatter,tail,List.append_assoc] using hrun
  · intro z hz
    rw [hfinal z (Or.inr (lower z hz)),keep z hz]
  · intro z hz
    rw [hfinal z (Or.inl hz),hNegTile z hz]
    have hSum : (∑ j ∈ Finset.range b.count,
      if z = s.base+request j then (A*B) (rows j) (cols j) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      exact if_neg (by have h := (s.targetProtected j (Finset.mem_range.mp hj)).1; omega)
    simp [hSum]

/-- When a later launch's caller cells are outside the current scatter targets,
the entire runtime batch preserves them. -/
theorem SelectorTileRuntimeScatter.frame {w : ℕ} {d : SelectorTileBatchReadDivisor w}
    {b : SelectorTileBatch d} {arenaStart : ℕ} {ids : ℤ} {request value : ℕ → ℤ}
    (s : SelectorTileRuntimeScatter b arenaStart ids request) {m next : ℤ → BitVec w}
    (h : ∀ z : ℤ, b.RuntimeCallerCell arenaStart z →
      next z = m z + BitVec.ofInt w
        (∑ j ∈ Finset.range b.count, if z = s.base+request j then value j else 0))
    (z : ℤ) (hz : b.RuntimeCallerCell arenaStart z)
    (hNotTarget : ∀ j < b.count, z ≠ s.base+request j) : next z = m z := by
  rw [h z hz]
  have hzSum : (∑ j ∈ Finset.range b.count, if z = s.base+request j then value j else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    exact if_neg (hNotTarget j (Finset.mem_range.mp hj))
  simp [hzSum]

/-- Transport the next launch's mailbox, ID and offset tables, and scatter
descriptor through the current batch. A scheduler supplies only the span
separation and the addresses for the next batch. -/
theorem SelectorTileRuntimeScatter.nextCallerInputs
    {w : ℕ} {d d' : SelectorTileBatchReadDivisor w}
    {b : SelectorTileBatch d} {b' : SelectorTileBatch d'}
    {arenaStart arenaStart' : ℕ} {ids ids' offsets' tile' : ℤ}
    {request request' value : ℕ → ℤ}
    (s : SelectorTileRuntimeScatter b arenaStart ids request)
    (s' : SelectorTileRuntimeScatter b' arenaStart' ids' request') {m next : ℤ → BitVec w}
    (h : ∀ z : ℤ, b.RuntimeCallerCell arenaStart z →
      next z = m z + BitVec.ofInt w
        (∑ j ∈ Finset.range b.count, if z = s.base+request j then value j else 0))
    (mail : SelectorTileBatchMailbox b' ids' offsets' tile' m)
    (desc : s'.Loaded m)
    (keep : ∀ x : ℤ,
      ((55 ≤ x ∧ x < 65) ∨ (s'.desc ≤ x ∧ x < s'.desc+6) ∨
        (ids' ≤ x ∧ x < ids'+b'.count) ∨ (∃ j < b'.count, x = offsets'+request' j)) →
      b.RuntimeCallerCell arenaStart x ∧ ∀ j < b.count, x ≠ s.base+request j) :
    SelectorTileBatchMailbox b' ids' offsets' tile' next ∧ s'.Loaded next ∧
      (∀ j < b'.count, next (ids'+j) = m (ids'+j)) ∧
      (∀ j < b'.count, next (offsets'+request' j) = m (offsets'+request' j)) := by
  have mframe (x : ℤ) (hlo : 55 ≤ x) (hhi : x < 65) : next x = m x := by
    obtain ⟨hp,ht⟩ := keep x (Or.inl ⟨hlo,hhi⟩)
    exact s.frame h x hp ht
  have dframe (k : ℤ) (hk : 0 ≤ k) (hk' : k < 6) : next (s'.desc+k) = m (s'.desc+k) := by
    obtain ⟨hp,ht⟩ := keep (s'.desc+k) (Or.inr (Or.inl ⟨by omega,by omega⟩))
    exact s.frame h _ hp ht
  refine ⟨⟨(mframe 55 (by decide) (by decide)).trans mail.ids,
      (mframe 56 (by decide) (by decide)).trans mail.offsets,
      (mframe 57 (by decide) (by decide)).trans mail.tile,
      (mframe 58 (by decide) (by decide)).trans mail.requests,
      (mframe 59 (by decide) (by decide)).trans mail.results,
      (mframe 60 (by decide) (by decide)).trans mail.count,
      (mframe 61 (by decide) (by decide)).trans mail.divisor,
      (mframe 62 (by decide) (by decide)).trans mail.bits,
      (mframe 63 (by decide) (by decide)).trans mail.table⟩,⟨?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · exact (mframe 64 (by decide) (by decide)).trans desc.mailbox
  · simpa using (dframe 0 (by decide) (by decide)).trans (by simpa using desc.ids)
  · exact (dframe 1 (by decide) (by decide)).trans desc.results
  · exact (dframe 2 (by decide) (by decide)).trans desc.base
  · exact (dframe 3 (by decide) (by decide)).trans desc.count
  · exact (dframe 4 (by decide) (by decide)).trans desc.jump
  · exact (dframe 5 (by decide) (by decide)).trans desc.unit
  · intro j hj
    obtain ⟨hp,ht⟩ := keep (ids'+j) (Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩)))
    exact s.frame h _ hp ht
  · intro j hj
    obtain ⟨hp,ht⟩ := keep (offsets'+request' j) (Or.inr (Or.inr (Or.inr ⟨j,hj,rfl⟩)))
    exact s.frame h _ hp ht

set_option backward.isDefEq.respectTransparency false in
/-- Charge one complete runtime batch, including gather, decoding and scatter,
with its shared tile startup charged exactly once. -/
theorem SelectorTileArena.runtimeBatchScatterFuel_logRate {w inner : ℕ}
    (p : SelectorTileArena) (h : p.Fits w)
    (F : ScaledIntegerSelectorFormula p.rows p.inner p.cols p.rank)
    (W : ℝ) (bits count : ℕ)
    (hDepth : p.depth = (Nat.log p.inner inner).succ) (hInner : 0 < inner)
    (hLeft : p.rows*p.inner ≤ p.rank) (hRight : p.inner*p.cols ≤ p.rank)
    (hOut : p.rows*p.cols ≤ p.rank) (hRank : 0 < p.rank)
    (hW : 0 ≤ W) (hRate : (p.rank : ℝ) ≤ (p.inner : ℝ)^W) :
    ((p.runtimeCoreFuel h F+(16*bits+52)*count+73 : ℕ) : ℝ) ≤
      (selectorBilinearMachineCoefficient p.rows p.inner p.cols p.rank p.depth+45*p.depth+232 : ℕ) *
        (p.inner : ℝ)^W*(inner : ℝ)^W + ((16*bits+52)*count+73 : ℕ) := by
  have hCore := selectorTileReadFuel_logRate (p.leftPhase h) (p.rightPhase h)
    (p.outputPhase h) F.formula W 0 hDepth rfl rfl hInner hLeft hRight hOut hRank hW hRate
  have hCore' :
      ((p.runtimeCoreFuel h F+24 : ℕ) : ℝ) ≤
        (selectorBilinearMachineCoefficient p.rows p.inner p.cols p.rank p.depth+45*p.depth+232 : ℕ) *
          (p.inner : ℝ)^W*(inner : ℝ)^W := by
    exact hCore
  have hStartup : ((p.runtimeCoreFuel h F : ℕ) : ℝ) ≤ _ :=
    le_trans (by exact_mod_cast (Nat.le_add_right _ 24)) hCore'
  rw [show p.runtimeCoreFuel h F+(16*bits+52)*count+73 =
    p.runtimeCoreFuel h F+((16*bits+52)*count+73) by omega,Nat.cast_add]
  exact add_le_add_left hStartup _

end APSPResearch

end

/-! ### merged from `SelectorTileBatchDispatch` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-! A fixed outer RAM loop over runtime selector batches. -/

namespace APSPResearch

open EndStatement

private def selectorBatchRowRegs : List ℤ := [20,55,56,57,58,59,60,61,62,63,64]

private def selectorBatchRelayOps (regs : List ℤ) : List SelectorRegisterOp :=
  regs.flatMap fun cell => [.load cell 77, .add 77 77 80]

/-- Copy one row into the fixed tile mailbox, advancing the persistent cursor
in cell 77. The eleven row words are metadata pointer, then cells 55–64. -/
def selectorBatchRowRelay : List Instr :=
  (selectorBatchRelayOps selectorBatchRowRegs).map SelectorRegisterOp.instr

@[simp] theorem selectorBatchRowRelay_length : selectorBatchRowRelay.length = 22 := rfl

private def selectorBatchRelayState {w : ℕ} (regs : List ℤ) (m : ℤ → BitVec w) : ℤ → BitVec w :=
  (selectorBatchRelayOps regs).foldl SelectorRegisterOp.apply m

private theorem selectorBatchRelayState_frame {w : ℕ} (regs : List ℤ)
    (m : ℤ → BitVec w) (z : ℤ) (hc : z ≠ 77) (hz : z ∉ regs) :
    selectorBatchRelayState regs m z = m z := by
  induction regs generalizing m with
  | nil => rfl
  | cons r rs ih =>
    have hr : z ≠ r := fun h => hz (by simp [h])
    have htail : z ∉ rs := fun h => hz (List.mem_cons_of_mem _ h)
    unfold selectorBatchRelayState at *
    simp only [selectorBatchRelayOps,List.flatMap_cons,List.cons_append,List.nil_append,List.foldl_cons]
    change List.foldl SelectorRegisterOp.apply _ (selectorBatchRelayOps rs) z = _
    rw [ih _ htail]
    simp only [SelectorRegisterOp.apply,Function.update_of_ne hc,Function.update_of_ne hr]

private theorem selectorBatchRelayState_data {w : ℕ} (regs : List ℤ)
    (m : ℤ → BitVec w) (p : ℤ)
    (hw : 0 < w) (hp : 81 ≤ p) (htop : p+regs.length < (2 : ℤ)^(w-1))
    (hnodup : regs.Nodup) (hregs : ∀ r ∈ regs, r < 77)
    (hptr : m 77 = BitVec.ofInt w p) (hunit : m 80 = 1) :
    let next := selectorBatchRelayState regs m
    next 77 = BitVec.ofInt w (p+regs.length) ∧
      ∀ j : Fin regs.length, next (regs.get j) = m (p+j.val) := by
  induction regs generalizing m p with
  | nil => exact ⟨by simpa [selectorBatchRelayState,selectorBatchRelayOps] using hptr, fun j => j.elim0⟩
  | cons r rs ih =>
    have hr := hregs r List.mem_cons_self
    have htail (x : ℤ) (hx : x ∈ rs) : x < 77 :=
      hregs x (List.mem_cons_of_mem _ hx)
    have hlen : ((r::rs).length : ℤ) = rs.length+1 := by simp
    have hpow : 0 < (2 : ℤ)^(w-1) := by positivity
    have hget : (BitVec.ofInt w p).toInt = p :=
      BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)
    let mid := Function.update (Function.update m r (m p)) 77 (BitVec.ofInt w (p+1))
    have hstep : selectorBatchRelayState (r::rs) m = selectorBatchRelayState rs mid := by
      have hunitCast : (1 : BitVec w) = BitVec.ofInt w 1 := rfl
      unfold selectorBatchRelayState
      simp only [selectorBatchRelayOps,List.flatMap_cons,List.cons_append,List.nil_append,List.foldl_cons,
        SelectorRegisterOp.apply,hget,Function.update_of_ne (by omega : (77 : ℤ) ≠ r),
        Function.update_of_ne (by omega : (80 : ℤ) ≠ r),hptr,hunit,hunitCast,← BitVec.ofInt_add,mid]
    have hmidOne : mid 80 = 1 := by
      simpa [mid,show (80 : ℤ) ≠ r by omega] using hunit
    have hdata := ih mid (p+1) (by omega) (by omega) (List.nodup_cons.mp hnodup).2 htail
      (Function.update_self ..) hmidOne
    dsimp only at hdata ⊢
    rw [hstep]
    refine ⟨?_,?_⟩
    · rw [hdata.1]
      congr 1
      omega
    · intro j
      refine Fin.cases ?_ (fun k => ?_) j
      · change selectorBatchRelayState rs mid r = m (p+0)
        rw [selectorBatchRelayState_frame _ _ _ (by omega) (List.nodup_cons.mp hnodup).1,add_zero]
        simp [mid,show r ≠ 77 by omega]
      · change selectorBatchRelayState rs mid (rs.get k) = m (p+(k.val+1:ℕ))
        rw [hdata.2 k]
        have ha : p+1+(k.val:ℤ) ≠ r := by omega
        have hb : p+1+(k.val:ℤ) ≠ 77 := by omega
        simp only [mid,Function.update_of_ne ha,Function.update_of_ne hb,Nat.cast_add,Nat.cast_one]
        congr 1
        omega

private theorem selectorBatchRowCell : ∀ k : Fin 10,
    selectorBatchRowRegs.get ⟨k.val+1,by have h := k.isLt; change k.val+1 < 11; omega⟩ = (55 : ℤ)+k.val := by decide

/-- Runtime relay records the eleven loaded words, the next descriptor address,
and a frame covering every other caller cell. -/
theorem selectorBatchRowRelay_continue {w : ℕ} (before after : List Instr)
    (m : ℤ → BitVec w) (p : ℤ) (t : ℕ)
    (hw : 0 < w) (hp : 81 ≤ p) (htop : p+11 < (2 : ℤ)^(w-1))
    (hptr : m 77 = BitVec.ofInt w p) (hunit : m 80 = 1) :
    let P := before ++ selectorBatchRowRelay ++ after
    ∃ next, exec P (t+22) before.length m = exec P t (before.length+22) next ∧
      next 77 = BitVec.ofInt w (p+11) ∧ next 20 = m p ∧
      (∀ k : Fin 10, next (55+k.val) = m (p+k.val+1)) ∧
      (∀ z : ℤ, z ≠ 77 → z ≠ 20 → (z < 55 ∨ 65 ≤ z) → next z = m z) := by
  have hlen : selectorBatchRowRegs.length = 11 := rfl
  have hregs : ∀ r ∈ selectorBatchRowRegs, r < 77 := by decide
  let next := selectorBatchRelayState selectorBatchRowRegs m
  obtain ⟨hnext,hloaded⟩ := selectorBatchRelayState_data selectorBatchRowRegs m p hw hp
    (by simpa only [hlen,Nat.cast_ofNat] using htop) (by decide) hregs hptr hunit
  refine ⟨next,SelectorRegisterOp.run_continue before after (selectorBatchRelayOps selectorBatchRowRegs) m t,
    hnext,?_,?_,?_⟩
  · have h' := hloaded ⟨0,by decide⟩
    change next 20 = m (p+0) at h'
    simpa using h' 
  · intro k
    have h' := hloaded ⟨k.val+1,by have := k.isLt; omega⟩
    rw [selectorBatchRowCell] at h'
    push_cast at h'
    simpa only [add_assoc,add_left_comm,add_comm] using h'
  · intro z h77 h20 hspan
    apply selectorBatchRelayState_frame _ _ _ h77
    simp [selectorBatchRowRegs]
    omega

/-- After the relay, form the negative of the selected request count before
choosing whether to run the rectangular evaluator. -/
def selectorBatchTestOps : List SelectorRegisterOp := [.sub 31 31 31,.sub 31 31 60]

private theorem selectorBatchTest_frame {w : ℕ} (m : ℤ → BitVec w) :
    let next := selectorBatchTestOps.foldl SelectorRegisterOp.apply m
    next 31 = -m 60 ∧ ∀ z : ℤ, z ≠ 31 → next z = m z := by
  dsimp only
  refine ⟨by simp [selectorBatchTestOps,SelectorRegisterOp.apply],?_⟩
  intro z hz
  simp [selectorBatchTestOps,SelectorRegisterOp.apply,hz]


private def selectorBatchHead (e : ℕ) : List Instr :=
  [.bltz 78 (e+2), .bltz 79 (e+1078)]

private def selectorBatchBranch (e : ℕ) : List Instr :=
  [.bltz 31 (e+28), .bltz 79 (e+1076)]

private def selectorBatchTail (e : ℕ) : List Instr :=
  [.add 78 78 80, .bltz 79 e]

/-- The outer fixed loop. Cells 77–80 hold its cursor, negative remaining
count, negative jump flag, and unit. A host must reserve or borrow these
cells, in addition to the selector tile's cells below 77. -/
def selectorTileBatchDispatch (e : ℕ) : List Instr :=
  [selectorBatchHead e, selectorBatchRowRelay, selectorBatchTestOps.map SelectorRegisterOp.instr,
    selectorBatchBranch e, selectorTileRuntimeBatchScatter (e+28), selectorBatchTail e].flatten

@[simp] theorem selectorTileBatchDispatch_length (e : ℕ) :
    (selectorTileBatchDispatch e).length = 1078 := by
  simp [selectorTileBatchDispatch,selectorBatchHead,selectorBatchTestOps,selectorBatchBranch,selectorBatchTail]

/-- Nonempty rows invoke one complete tile. Empty rows consume their
descriptor without doing matrix multiplication. -/
def selectorBatchDispatchCharge (requests coreFuel : ℕ) : ℕ :=
  if requests = 0 then 29 else coreFuel+28

private theorem batchFirstInstr (before after : List Instr) (i : Instr) :
    (before ++ [i] ++ after).getD before.length .reject = i := by
  simp [List.getD,List.append_assoc]

private theorem selectorBatchTail_continue {w : ℕ} (pre after : List Instr) (entry : ℕ)
    (m : ℤ → BitVec w) (t : ℕ) (hjump : (m 79).toInt < 0) :
    let P := pre ++ selectorBatchTail entry ++ after
    exec P (t+2) pre.length m = exec P t entry (Function.update m 78 (m 78+m 80)) := by
  dsimp only
  have at₀ : (pre ++ selectorBatchTail entry ++ after).getD pre.length .reject =
      .add 78 78 80 := by simp [selectorBatchTail,List.getD,List.append_assoc]
  have at₁ : (pre ++ selectorBatchTail entry ++ after).getD (pre.length+1) .reject =
      .bltz 79 entry := by simp [selectorBatchTail,List.getD,List.append_assoc]
  rw [show t+2 = t+1+1 by omega,exec,at₀]
  change exec _ (t+1) (pre.length+1) (fun z => if z = 78 then m 78+m 80 else m z) = _
  have hf : (fun z => if z = (78 : ℤ) then m 78+m 80 else m z) =
      Function.update m 78 (m 78+m 80) := by
    funext z
    rw [Function.update_apply]
  rw [hf,exec,at₁]
  simp [hjump]

/-- The two fields of a loaded row, plus the cursor and every non-mailbox
cell, are available to the per-batch continuation. -/
structure SelectorTileBatchRowReady {w : ℕ} (m ready : ℤ → BitVec w) (p : ℤ) : Prop where
  cursor : ready 77 = BitVec.ofInt w (p+11)
  metadata : ready 20 = m p
  mailbox : ∀ k : Fin 10, ready (55+k.val) = m (p+k.val+1)
  frame : ∀ z : ℤ, z ≠ 77 → z ≠ 20 → z ≠ 31 → (z < 55 ∨ 65 ≤ z) → ready z = m z


/-- A runtime tile leaves the outer descriptor cursor and loop controls live. -/
def SelectorTileBatchControlFrame {w : ℕ} (m next : ℤ → BitVec w) : Prop :=
  ∀ x : ℤ, 77 ≤ x → x ≤ 80 → next x = m x

/-- Advance the outer counter after one row. The source cursor was already
advanced by the relay, including for a skipped row. -/
def selectorBatchAdvance {w : ℕ} (m : ℤ → BitVec w) : ℤ → BitVec w :=
  Function.update m 78 (m 78+m 80)

/-- The same descriptor loop with a tile body supplied by the caller.
Absolute branch positions use the length of the linked body. -/
private def selectorBatchHeadWith (kernel : ℕ → List Instr) (e : ℕ) : List Instr :=
  [.bltz 78 (e+2), .bltz 79 (e+28+(kernel (e+28)).length+2)]

private def selectorBatchBranchWith (kernel : ℕ → List Instr) (e : ℕ) : List Instr :=
  [.bltz 31 (e+28), .bltz 79 (e+28+(kernel (e+28)).length)]

def selectorTileBatchDispatchWith (kernel : ℕ → List Instr) (e : ℕ) : List Instr :=
  [selectorBatchHeadWith kernel e,selectorBatchRowRelay,selectorBatchTestOps.map SelectorRegisterOp.instr,
    selectorBatchBranchWith kernel e,kernel (e+28),selectorBatchTail e].flatten

private theorem selectorBatchHeadWith_at0 (kernel : ℕ → List Instr) (before after : List Instr) :
    (before ++ selectorTileBatchDispatchWith kernel before.length ++ after).getD before.length .reject =
      .bltz 78 (before.length+2) := by
  simp [selectorTileBatchDispatchWith,selectorBatchHeadWith,List.getD,List.append_assoc]

private theorem selectorBatchHeadWith_at1 (kernel : ℕ → List Instr) (before after : List Instr) :
    (before ++ selectorTileBatchDispatchWith kernel before.length ++ after).getD (before.length+1) .reject =
      .bltz 79 (before.length+28+(kernel (before.length+28)).length+2) := by
  simp [selectorTileBatchDispatchWith,selectorBatchHeadWith,List.getD,List.append_assoc]

private theorem selectorBatchDispatchWith_stop {w : ℕ} (kernel : ℕ → List Instr) (before after : List Instr)
    (m : ℤ → BitVec w) (t : ℕ) (hcount : 0 ≤ (m 78).toInt) (hjump : (m 79).toInt < 0) :
    let P := before ++ selectorTileBatchDispatchWith kernel before.length ++ after
    exec P (t+2) before.length m = exec P t (before.length+28+(kernel (before.length+28)).length+2) m := by
  dsimp only
  rw [show t+2 = t+1+1 by omega,exec,selectorBatchHeadWith_at0]
  simp only [if_neg (not_lt.mpr hcount)]
  rw [exec,selectorBatchHeadWith_at1]
  simp only [if_pos hjump]

private theorem selectorTileBatchDispatchWith_fixed (e : ℕ) :
    selectorTileBatchDispatchWith selectorTileRuntimeBatchScatter e = selectorTileBatchDispatch e := by
  simp [selectorTileBatchDispatchWith,selectorTileBatchDispatch,selectorBatchHeadWith,selectorBatchHead,
    selectorBatchBranchWith,selectorBatchBranch,selectorTileRuntimeBatchScatter_length,Nat.add_assoc]

set_option maxRecDepth 4096 in
/-- Dispatch one runtime row. For a nonempty row the callback is the verified
tile-and-scatter continuation at its normal entry. An empty row branches
around that same code and advances the outer counter. -/
theorem selectorTileBatchDispatchWith_round {w : ℕ} (kernel : ℕ → List Instr) (before after : List Instr)
    (m : ℤ → BitVec w) (p : ℤ) (requests coreFuel t : ℕ) (Q : (ℤ → BitVec w) → Prop)
    (hw : 0 < w) (hp : 81 ≤ p) (htop : p+11 < (2 : ℤ)^(w-1))
    (hptr : m 77 = BitVec.ofInt w p) (hunit : m 80 = 1)
    (hcounter : (m 78).toInt < 0) (hjump : (m 79).toInt < 0)
    (hrequests : m (p+6) = BitVec.ofInt w requests)
    (hfit : (requests : ℤ) ≤ (2 : ℤ)^(w-1))
    (hlaunch : requests ≠ 0 → ∀ ready, SelectorTileBatchRowReady m ready p →
      ∀ pre post : List Instr,
      let P := pre ++ kernel pre.length ++ post
      ∃ out, exec P (t+2+coreFuel) pre.length ready = exec P (t+2) (pre.length+(kernel pre.length).length) out ∧
        SelectorTileBatchControlFrame ready out ∧ Q (selectorBatchAdvance out))
    (hskip : requests = 0 → ∀ ready, SelectorTileBatchRowReady m ready p →
      Q (selectorBatchAdvance ready)) :
    let P := before ++ selectorTileBatchDispatchWith kernel before.length ++ after
    ∃ out, exec P (t+selectorBatchDispatchCharge requests coreFuel) before.length m =
        exec P t before.length (selectorBatchAdvance out) ∧ Q (selectorBatchAdvance out) ∧
      out 77 = BitVec.ofInt w (p+11) ∧ out 78 = m 78 ∧ out 79 = m 79 ∧ out 80 = m 80 := by
  let e := before.length
  let preR := before ++ selectorBatchHeadWith kernel e
  let preT := preR ++ selectorBatchRowRelay
  let preB := preT ++ selectorBatchTestOps.map SelectorRegisterOp.instr
  let preC := preB ++ selectorBatchBranchWith kernel e
  let preEnd := preC ++ kernel (e+28)
  let postC := selectorBatchTail e ++ after
  let postB := kernel (e+28) ++ postC
  let postT := selectorBatchBranchWith kernel e ++ postB
  let postR := selectorBatchTestOps.map SelectorRegisterOp.instr ++ postT
  let P := before ++ selectorTileBatchDispatchWith kernel e ++ after
  let testTime := if requests = 0 then t+4 else t+3+coreFuel
  have hR : preR.length = e+2 := by simp [preR,selectorBatchHeadWith,e]
  have hT : preT.length = e+24 := by simp [preT,hR,Nat.add_assoc]
  have hB : preB.length = e+26 := by simp [preB,hT,selectorBatchTestOps,Nat.add_assoc]
  have hC : preC.length = e+28 := by simp [preC,hB,selectorBatchBranchWith,Nat.add_assoc]
  have hE : preEnd.length = e+28+(kernel (e+28)).length := by simp [preEnd,hC,Nat.add_assoc]
  have hProgR : preR ++ selectorBatchRowRelay ++ postR = P := by
    simp [preR,postR,postT,postB,postC,P,selectorTileBatchDispatchWith,List.append_assoc]
  have hProgT : preT ++ selectorBatchTestOps.map SelectorRegisterOp.instr ++ postT = P := by
    simpa only [preT,postR,List.append_assoc] using hProgR
  have hProgB : preB ++ selectorBatchBranchWith kernel e ++ postB = P := by
    simpa only [preB,postT,List.append_assoc] using hProgT
  have hProgC : preC ++ kernel preC.length ++ postC = P := by
    rw [hC]
    simpa only [preC,postB,List.append_assoc] using hProgB
  have hProgE : preEnd ++ selectorBatchTail e ++ after = P := by
    simpa only [preEnd,hC,postC,List.append_assoc] using hProgC
  obtain ⟨relayed,hrelay,hnewCursor,hmeta,hmail,hframe⟩ := selectorBatchRowRelay_continue
    preR postR m p (testTime+2) hw hp htop hptr hunit
  rw [hProgR,hR,show e+2+22 = e+24 by omega] at hrelay
  let ready := selectorBatchTestOps.foldl SelectorRegisterOp.apply relayed
  have hTest := SelectorRegisterOp.run_continue preT postT selectorBatchTestOps relayed testTime
  rw [hProgT,hT,show selectorBatchTestOps.length = 2 from rfl,show e+24+2 = e+26 by omega] at hTest
  have hReady : SelectorTileBatchRowReady m ready p := by
    have hf := (selectorBatchTest_frame relayed).2
    refine ⟨(hf 77 (by decide)).trans hnewCursor,(hf 20 (by decide)).trans hmeta,?_,?_⟩
    · intro k
      exact (hf _ (by omega)).trans (hmail k)
    · intro z hz77 hz20 hz31 hzspan
      exact (hf z hz31).trans (hframe z hz77 hz20 hzspan)
  have hReadyControls (x : ℤ) (hl : 78 ≤ x) (hh : x ≤ 80) : ready x = m x :=
    hReady.frame x (by omega) (by omega) (by omega) (Or.inr (by omega))
  have hcountWord : ready 31 = BitVec.ofInt w (-(requests : ℤ)) := by
    have h60 := hmail (⟨5,by decide⟩ : Fin 10)
    change relayed 60 = m (p+5+1) at h60
    rw [show p+5+1 = p+6 by omega,hrequests] at h60
    change (selectorBatchTestOps.foldl SelectorRegisterOp.apply relayed) 31 = _
    rw [(selectorBatchTest_frame relayed).1,h60,← BitVec.ofInt_neg]
  have hbranchWord : (ready 31).toInt = -(requests : ℤ) := by
    rw [hcountWord,BitVec.toInt_ofInt_eq_self hw (by omega)]
    have hpow : 0 < (2 : ℤ)^(w-1) := by positivity
    omega
  have ha₀ : P.getD (e+26) .reject = .bltz 31 (e+28) := by
    rw [← hB,← hProgB]
    simp [selectorBatchBranchWith,List.getD,List.append_assoc]
  have ha₁ : P.getD (e+27) .reject = .bltz 79 (e+28+(kernel (e+28)).length) := by
    rw [show e+27 = preB.length+1 by omega,← hProgB]
    simp [selectorBatchBranchWith,List.getD,List.append_assoc]
  have hhead : exec P (t+selectorBatchDispatchCharge requests coreFuel) e m =
      exec P (testTime+2+22) (e+2) m := by
    have ht : t+selectorBatchDispatchCharge requests coreFuel = testTime+2+22+1 := by
      by_cases h : requests = 0
      all_goals simp [selectorBatchDispatchCharge,testTime,h] <;> omega
    rw [ht,exec,selectorBatchHeadWith_at0 kernel]
    simp only [if_pos hcounter]
    rfl
  have hstart : exec P (t+selectorBatchDispatchCharge requests coreFuel) e m =
      exec P testTime (e+26) ready := hhead.trans (hrelay.trans hTest)
  by_cases hz : requests = 0
  · have hzero : ¬ (ready 31).toInt < 0 := by simp [hbranchWord,hz]
    have hJ : (ready 79).toInt < 0 := by rw [hReadyControls 79 (by decide) (by decide)]; exact hjump
    have hskipExec : exec P testTime (e+26) ready = exec P (t+2) (e+28+(kernel (e+28)).length) ready := by
      rw [show testTime = t+2+1+1 by simp [testTime,hz],exec,ha₀]
      simp only [if_neg hzero]
      rw [exec,ha₁]
      simp only [if_pos hJ]
    have htail := selectorBatchTail_continue preEnd after e ready t hJ
    rw [hProgE,hE] at htail
    exact ⟨ready,hstart.trans (hskipExec.trans htail),hskip hz ready hReady,hReady.cursor,
      hReadyControls 78 (by decide) (by decide),hReadyControls 79 (by decide) (by decide),
      hReadyControls 80 (by decide) (by decide)⟩
  · have hneg : (ready 31).toInt < 0 := by rw [hbranchWord]; omega
    have hbranch : exec P testTime (e+26) ready = exec P (t+2+coreFuel) (e+28) ready := by
      rw [show testTime = t+2+coreFuel+1 by simp [testTime,hz]; omega,exec,ha₀]
      simp only [if_pos hneg]
    obtain ⟨out,hkernel,hctl,hout⟩ := hlaunch hz ready hReady preC postC
    rw [hProgC,hC] at hkernel
    have hcontrols (x : ℤ) (hl : 78 ≤ x) (hh : x ≤ 80) : out x = m x :=
      (hctl x (by omega) hh).trans (hReadyControls x hl hh)
    have hJ : (out 79).toInt < 0 := by rw [hcontrols 79 (by decide) (by decide)]; exact hjump
    have htail := selectorBatchTail_continue preEnd after e out t hJ
    rw [hProgE,hE] at htail
    exact ⟨out,hstart.trans (hbranch.trans (hkernel.trans htail)),hout,
      (hctl 77 (by decide) (by decide)).trans hReady.cursor,
      hcontrols 78 (by decide) (by decide),hcontrols 79 (by decide) (by decide),
      hcontrols 80 (by decide) (by decide)⟩


set_option maxRecDepth 4096 in
/-- Dispatch one row with an upper bound on callback fuel. The callback may
return its unused fuel to the tail and the following rows. -/
theorem selectorTileBatchDispatchWith_roundSlack {w : ℕ} (kernel : ℕ → List Instr) (before after : List Instr)
    (m : ℤ → BitVec w) (p : ℤ) (requests coreFuel t : ℕ) (Q : (ℤ → BitVec w) → Prop)
    (hw : 0 < w) (hp : 81 ≤ p) (htop : p+11 < (2 : ℤ)^(w-1))
    (hptr : m 77 = BitVec.ofInt w p) (hunit : m 80 = 1)
    (hcounter : (m 78).toInt < 0) (hjump : (m 79).toInt < 0)
    (hrequests : m (p+6) = BitVec.ofInt w requests)
    (hfit : (requests : ℤ) ≤ (2 : ℤ)^(w-1))
    (hlaunch : requests ≠ 0 → ∀ ready, SelectorTileBatchRowReady m ready p →
      ready 31 = BitVec.ofInt w (-(requests : ℤ)) →
      ∀ pre post : List Instr,
      pre.length = before.length+28 →
      pre ++ kernel pre.length ++ post = before ++ selectorTileBatchDispatchWith kernel before.length ++ after →
      let P := pre ++ kernel pre.length ++ post
      ∃ out slack, slack ≤ coreFuel ∧
        exec P (t+2+coreFuel) pre.length ready =
          exec P (t+slack+2) (pre.length+(kernel pre.length).length) out ∧
        SelectorTileBatchControlFrame ready out ∧ Q (selectorBatchAdvance out))
    (hskip : requests = 0 → ∀ ready, SelectorTileBatchRowReady m ready p →
      ready 31 = BitVec.ofInt w (-(requests : ℤ)) →
      Q (selectorBatchAdvance ready)) :
    let P := before ++ selectorTileBatchDispatchWith kernel before.length ++ after
    ∃ out slack, slack ≤ selectorBatchDispatchCharge requests coreFuel ∧
      exec P (t+selectorBatchDispatchCharge requests coreFuel) before.length m =
        exec P (t+slack) before.length (selectorBatchAdvance out) ∧ Q (selectorBatchAdvance out) ∧
      out 77 = BitVec.ofInt w (p+11) ∧ out 78 = m 78 ∧ out 79 = m 79 ∧ out 80 = m 80 := by
  let e := before.length
  let preR := before ++ selectorBatchHeadWith kernel e
  let preT := preR ++ selectorBatchRowRelay
  let preB := preT ++ selectorBatchTestOps.map SelectorRegisterOp.instr
  let preC := preB ++ selectorBatchBranchWith kernel e
  let preEnd := preC ++ kernel (e+28)
  let postC := selectorBatchTail e ++ after
  let postB := kernel (e+28) ++ postC
  let postT := selectorBatchBranchWith kernel e ++ postB
  let postR := selectorBatchTestOps.map SelectorRegisterOp.instr ++ postT
  let P := before ++ selectorTileBatchDispatchWith kernel e ++ after
  let testTime := if requests = 0 then t+4 else t+3+coreFuel
  have hR : preR.length = e+2 := by simp [preR,selectorBatchHeadWith,e]
  have hT : preT.length = e+24 := by simp [preT,hR,Nat.add_assoc]
  have hB : preB.length = e+26 := by simp [preB,hT,selectorBatchTestOps,Nat.add_assoc]
  have hC : preC.length = e+28 := by simp [preC,hB,selectorBatchBranchWith,Nat.add_assoc]
  have hE : preEnd.length = e+28+(kernel (e+28)).length := by simp [preEnd,hC,Nat.add_assoc]
  have hProgR : preR ++ selectorBatchRowRelay ++ postR = P := by
    simp [preR,postR,postT,postB,postC,P,selectorTileBatchDispatchWith,List.append_assoc]
  have hProgT : preT ++ selectorBatchTestOps.map SelectorRegisterOp.instr ++ postT = P := by
    simpa only [preT,postR,List.append_assoc] using hProgR
  have hProgB : preB ++ selectorBatchBranchWith kernel e ++ postB = P := by
    simpa only [preB,postT,List.append_assoc] using hProgT
  have hProgC : preC ++ kernel preC.length ++ postC = P := by
    rw [hC]
    simpa only [preC,postB,List.append_assoc] using hProgB
  have hProgE : preEnd ++ selectorBatchTail e ++ after = P := by
    simpa only [preEnd,hC,postC,List.append_assoc] using hProgC
  obtain ⟨relayed,hrelay,hnewCursor,hmeta,hmail,hframe⟩ := selectorBatchRowRelay_continue
    preR postR m p (testTime+2) hw hp htop hptr hunit
  rw [hProgR,hR,show e+2+22 = e+24 by omega] at hrelay
  let ready := selectorBatchTestOps.foldl SelectorRegisterOp.apply relayed
  have hTest := SelectorRegisterOp.run_continue preT postT selectorBatchTestOps relayed testTime
  rw [hProgT,hT,show selectorBatchTestOps.length = 2 from rfl,show e+24+2 = e+26 by omega] at hTest
  have hReady : SelectorTileBatchRowReady m ready p := by
    have hf := (selectorBatchTest_frame relayed).2
    refine ⟨(hf 77 (by decide)).trans hnewCursor,(hf 20 (by decide)).trans hmeta,?_,?_⟩
    · intro k
      exact (hf _ (by omega)).trans (hmail k)
    · intro z hz77 hz20 hz31 hzspan
      exact (hf z hz31).trans (hframe z hz77 hz20 hzspan)
  have hReadyControls (x : ℤ) (hl : 78 ≤ x) (hh : x ≤ 80) : ready x = m x :=
    hReady.frame x (by omega) (by omega) (by omega) (Or.inr (by omega))
  have hcountWord : ready 31 = BitVec.ofInt w (-(requests : ℤ)) := by
    have h60 := hmail (⟨5,by decide⟩ : Fin 10)
    change relayed 60 = m (p+5+1) at h60
    rw [show p+5+1 = p+6 by omega,hrequests] at h60
    change (selectorBatchTestOps.foldl SelectorRegisterOp.apply relayed) 31 = _
    rw [(selectorBatchTest_frame relayed).1,h60,← BitVec.ofInt_neg]
  have hbranchWord : (ready 31).toInt = -(requests : ℤ) := by
    rw [hcountWord,BitVec.toInt_ofInt_eq_self hw (by omega)]
    have hpow : 0 < (2 : ℤ)^(w-1) := by positivity
    omega
  have ha₀ : P.getD (e+26) .reject = .bltz 31 (e+28) := by
    rw [← hB,← hProgB]
    simp [selectorBatchBranchWith,List.getD,List.append_assoc]
  have ha₁ : P.getD (e+27) .reject = .bltz 79 (e+28+(kernel (e+28)).length) := by
    rw [show e+27 = preB.length+1 by omega,← hProgB]
    simp [selectorBatchBranchWith,List.getD,List.append_assoc]
  have hhead : exec P (t+selectorBatchDispatchCharge requests coreFuel) e m =
      exec P (testTime+2+22) (e+2) m := by
    have ht : t+selectorBatchDispatchCharge requests coreFuel = testTime+2+22+1 := by
      by_cases h : requests = 0
      all_goals simp [selectorBatchDispatchCharge,testTime,h] <;> omega
    rw [ht,exec,selectorBatchHeadWith_at0 kernel]
    simp only [if_pos hcounter]
    rfl
  have hstart : exec P (t+selectorBatchDispatchCharge requests coreFuel) e m =
      exec P testTime (e+26) ready := hhead.trans (hrelay.trans hTest)
  by_cases hz : requests = 0
  · have hzero : ¬ (ready 31).toInt < 0 := by simp [hbranchWord,hz]
    have hJ : (ready 79).toInt < 0 := by rw [hReadyControls 79 (by decide) (by decide)]; exact hjump
    have hskipExec : exec P testTime (e+26) ready = exec P (t+2) (e+28+(kernel (e+28)).length) ready := by
      rw [show testTime = t+2+1+1 by simp [testTime,hz],exec,ha₀]
      simp only [if_neg hzero]
      rw [exec,ha₁]
      simp only [if_pos hJ]
    have htail := selectorBatchTail_continue preEnd after e ready t hJ
    rw [hProgE,hE] at htail
    exact ⟨ready,0,Nat.zero_le _,hstart.trans (hskipExec.trans htail),hskip hz ready hReady hcountWord,hReady.cursor,
      hReadyControls 78 (by decide) (by decide),hReadyControls 79 (by decide) (by decide),
      hReadyControls 80 (by decide) (by decide)⟩
  · have hneg : (ready 31).toInt < 0 := by rw [hbranchWord]; omega
    have hbranch : exec P testTime (e+26) ready = exec P (t+2+coreFuel) (e+28) ready := by
      rw [show testTime = t+2+coreFuel+1 by simp [testTime,hz]; omega,exec,ha₀]
      simp only [if_pos hneg]
    obtain ⟨out,slack,hSlack,hkernel,hctl,hout⟩ := hlaunch hz ready hReady hcountWord preC postC hC hProgC
    rw [hProgC,hC] at hkernel
    have hcontrols (x : ℤ) (hl : 78 ≤ x) (hh : x ≤ 80) : out x = m x :=
      (hctl x (by omega) hh).trans (hReadyControls x hl hh)
    have hJ : (out 79).toInt < 0 := by rw [hcontrols 79 (by decide) (by decide)]; exact hjump
    have htail := selectorBatchTail_continue preEnd after e out (t+slack) hJ
    rw [hProgE,hE] at htail
    refine ⟨out,slack,?_,hstart.trans (hbranch.trans (hkernel.trans htail)),hout,
      (hctl 77 (by decide) (by decide)).trans hReady.cursor,
      hcontrols 78 (by decide) (by decide),hcontrols 79 (by decide) (by decide),
      hcontrols 80 (by decide) (by decide)⟩
    simpa [selectorBatchDispatchCharge,hz] using hSlack.trans (Nat.le_add_right coreFuel 28)


/-- Execute the fixed dispatcher through every descriptor and charge the
sum of the actual per-row charges and the final two-instruction exit. -/
theorem selectorTileBatchDispatchWith_continue {w : ℕ} (kernel : ℕ → List Instr) (before after : List Instr)
    (m : ℤ → BitVec w) (total t : ℕ) (charge : ℕ → ℕ)
    (inv : ℕ → (ℤ → BitVec w) → Prop) (hinit : inv 0 m)
    (hstep : ∀ j < total, ∀ mem, inv j mem → ∀ fuel,
      ∃ next, inv (j+1) next ∧
        exec (before ++ selectorTileBatchDispatchWith kernel before.length ++ after)
          (fuel+charge j) before.length mem =
        exec (before ++ selectorTileBatchDispatchWith kernel before.length ++ after) fuel before.length next)
    (hexit : ∀ mem, inv total mem → 0 ≤ (mem 78).toInt ∧ (mem 79).toInt < 0) :
    let P := before ++ selectorTileBatchDispatchWith kernel before.length ++ after
    ∃ next, exec P (t+2+(∑ j ∈ Finset.range total, charge j)) before.length m =
      exec P t (before.length+28+(kernel (before.length+28)).length+2) next ∧ inv total next := by
  let P := before ++ selectorTileBatchDispatchWith kernel before.length ++ after
  have run (remaining j : ℕ) (hj : j+remaining = total) (mem : ℤ → BitVec w)
      (hm : inv j mem) :
      ∃ next, exec P (t+2+(∑ k ∈ Finset.Ico j total, charge k)) before.length mem =
        exec P t (before.length+28+(kernel (before.length+28)).length+2) next ∧ inv total next := by
    induction remaining generalizing j mem with
    | zero =>
      have heq : j = total := by omega
      subst j
      obtain ⟨hc,hq⟩ := hexit mem hm
      exact ⟨mem,by simpa [P] using selectorBatchDispatchWith_stop kernel before after mem t hc hq,hm⟩
    | succ remaining ih =>
      have hlt : j < total := by omega
      obtain ⟨mid,hmid,he⟩ := hstep j hlt mem hm (t+2+(∑ k ∈ Finset.Ico (j+1) total, charge k))
      obtain ⟨next,hend,hn⟩ := ih (j+1) (by omega) mid hmid
      refine ⟨next,?_,hn⟩
      rw [Finset.sum_eq_sum_Ico_succ_bot hlt charge]
      simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,P] using he.trans hend
  simpa only [Nat.Ico_zero_eq_range] using run total 0 (by omega) m hinit

/-- Compose all charged rounds, carrying forward unused time from
a variable-cost callback. -/
theorem selectorTileBatchDispatchWith_continueSlack {w : ℕ} (kernel : ℕ → List Instr)
    (before after : List Instr) (m : ℤ → BitVec w) (total t : ℕ) (charge : ℕ → ℕ)
    (inv : ℕ → (ℤ → BitVec w) → Prop) (hinit : inv 0 m)
    (hstep : ∀ j < total, ∀ mem, inv j mem → ∀ fuel,
      let P := before ++ selectorTileBatchDispatchWith kernel before.length ++ after
      ∃ next slack, slack ≤ charge j ∧ inv (j+1) next ∧
        exec P (fuel+charge j) before.length mem = exec P (fuel+slack) before.length next)
    (hexit : ∀ mem, inv total mem → 0 ≤ (mem 78).toInt ∧ (mem 79).toInt < 0) :
    let P := before ++ selectorTileBatchDispatchWith kernel before.length ++ after
    let budget := ∑ j ∈ Finset.range total, charge j
    ∃ next slack, slack ≤ budget ∧
      exec P (t+2+budget) before.length m =
        exec P (t+slack) (before.length+28+(kernel (before.length+28)).length+2) next ∧
      inv total next := by
  let P := before ++ selectorTileBatchDispatchWith kernel before.length ++ after
  have run (remaining j t : ℕ) (hj : j+remaining = total) (mem : ℤ → BitVec w) (hm : inv j mem) :
      let budget := ∑ k ∈ Finset.Ico j total, charge k
      ∃ next slack, slack ≤ budget ∧
        exec P (t+2+budget) before.length mem =
          exec P (t+slack) (before.length+28+(kernel (before.length+28)).length+2) next ∧
        inv total next := by
    induction remaining generalizing j t mem with
    | zero =>
      have heq : j = total := by omega
      subst j
      obtain ⟨hc,hq⟩ := hexit mem hm
      exact ⟨mem,0,Nat.zero_le _,by
        simpa [P] using selectorBatchDispatchWith_stop kernel before after mem t hc hq,hm⟩
    | succ remaining ih =>
      have hlt : j < total := by omega
      let rest := ∑ k ∈ Finset.Ico (j+1) total, charge k
      have hSum : (∑ k ∈ Finset.Ico j total, charge k) = charge j+rest :=
        Finset.sum_eq_sum_Ico_succ_bot hlt charge
      obtain ⟨mid,slack,hSlack,hMid,hFirst⟩ := hstep j hlt mem hm (t+2+rest)
      obtain ⟨next,leftover,hLeft,hEnd,hInv⟩ := ih (j+1) (t+slack) (by omega) mid hMid
      refine ⟨next,slack+leftover,?_,?_,hInv⟩
      · rw [hSum]
        exact Nat.add_le_add hSlack hLeft
      · rw [hSum]
        have hFirst' : exec P (t+2+(charge j+rest)) before.length mem =
            exec P (t+slack+2+rest) before.length mid := by
          simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,P] using hFirst
        simpa only [Nat.add_assoc] using hFirst'.trans hEnd
  simpa only [Nat.Ico_zero_eq_range] using run total 0 t (by omega) m hinit

set_option maxRecDepth 4096 in
/-- Dispatch one runtime row. For a nonempty row the callback is the verified
tile-and-scatter continuation at its normal entry. An empty row branches
around that same code and advances the outer counter. -/
theorem selectorTileBatchDispatch_round {w : ℕ} (before after : List Instr)
    (m : ℤ → BitVec w) (p : ℤ) (requests coreFuel t : ℕ) (Q : (ℤ → BitVec w) → Prop)
    (hw : 0 < w) (hp : 81 ≤ p) (htop : p+11 < (2 : ℤ)^(w-1))
    (hptr : m 77 = BitVec.ofInt w p) (hunit : m 80 = 1)
    (hcounter : (m 78).toInt < 0) (hjump : (m 79).toInt < 0)
    (hrequests : m (p+6) = BitVec.ofInt w requests)
    (hfit : (requests : ℤ) ≤ (2 : ℤ)^(w-1))
    (hlaunch : requests ≠ 0 → ∀ ready, SelectorTileBatchRowReady m ready p →
      ∀ pre post : List Instr,
      let P := pre ++ selectorTileRuntimeBatchScatter pre.length ++ post
      ∃ out, exec P (t+2+coreFuel) pre.length ready = exec P (t+2) (pre.length+1048) out ∧
        SelectorTileBatchControlFrame ready out ∧ Q (selectorBatchAdvance out))
    (hskip : requests = 0 → ∀ ready, SelectorTileBatchRowReady m ready p →
      Q (selectorBatchAdvance ready)) :
    let P := before ++ selectorTileBatchDispatch before.length ++ after
    ∃ out, exec P (t+selectorBatchDispatchCharge requests coreFuel) before.length m =
        exec P t before.length (selectorBatchAdvance out) ∧ Q (selectorBatchAdvance out) ∧
      out 77 = BitVec.ofInt w (p+11) ∧ out 78 = m 78 ∧ out 79 = m 79 ∧ out 80 = m 80 := by
  simpa only [selectorTileBatchDispatchWith_fixed,selectorTileRuntimeBatchScatter_length,Nat.add_assoc]
    using selectorTileBatchDispatchWith_round selectorTileRuntimeBatchScatter before after m p
      requests coreFuel t Q hw hp htop hptr hunit hcounter hjump hrequests hfit
      (by simpa only [selectorTileRuntimeBatchScatter_length] using hlaunch) hskip

/-- Execute the fixed dispatcher through every descriptor and charge the
sum of the actual per-row charges and the final two-instruction exit. -/
theorem selectorTileBatchDispatch_continue {w : ℕ} (before after : List Instr)
    (m : ℤ → BitVec w) (total t : ℕ) (charge : ℕ → ℕ)
    (inv : ℕ → (ℤ → BitVec w) → Prop) (hinit : inv 0 m)
    (hstep : ∀ j < total, ∀ mem, inv j mem → ∀ fuel,
      ∃ next, inv (j+1) next ∧
        exec (before ++ selectorTileBatchDispatch before.length ++ after)
          (fuel+charge j) before.length mem =
        exec (before ++ selectorTileBatchDispatch before.length ++ after) fuel before.length next)
    (hexit : ∀ mem, inv total mem → 0 ≤ (mem 78).toInt ∧ (mem 79).toInt < 0) :
    let P := before ++ selectorTileBatchDispatch before.length ++ after
    ∃ next, exec P (t+2+(∑ j ∈ Finset.range total, charge j)) before.length m =
      exec P t (before.length+1078) next ∧ inv total next := by
  simpa only [selectorTileBatchDispatchWith_fixed,selectorTileRuntimeBatchScatter_length,Nat.add_assoc]
    using selectorTileBatchDispatchWith_continue selectorTileRuntimeBatchScatter before after m total t
      charge inv hinit (by simpa only [selectorTileBatchDispatchWith_fixed] using hstep) hexit

namespace SelectorTileRuntimeScatter

/-- The full tile-and-scatter theorem yields the control frame required by
the outer loop whenever the arena and scatter layout reserve cells 77–80. -/
theorem controlsPreserved {w : ℕ} {d : SelectorTileBatchReadDivisor w}
    {b : SelectorTileBatch d} {arenaStart : ℕ} {ids : ℤ} {request value : ℕ → ℤ}
    (s : SelectorTileRuntimeScatter b arenaStart ids request) {m next : ℤ → BitVec w}
    (h : ∀ z : ℤ, b.RuntimeCallerCell arenaStart z →
      next z = m z + BitVec.ofInt w
        (∑ j ∈ Finset.range b.count, if z = s.base+request j then value j else 0))
    (hslot : ∀ z : ℤ, 77 ≤ z → z ≤ 80 → b.RuntimeCallerCell arenaStart z)
    (htarget : ∀ j < b.count, s.base+request j < 77 ∨ 80 < s.base+request j) :
    SelectorTileBatchControlFrame m next := by
  intro z h₇₇ h₈₀
  refine s.frame h z (hslot z h₇₇ h₈₀) ?_
  intro j hj
  have ha := htarget j hj
  omega

end SelectorTileRuntimeScatter

/-- Control words after consuming a prefix of the descriptor list. -/
structure SelectorTileBatchDispatchCursor {w : ℕ} (m : ℤ → BitVec w)
    (base : ℤ) (total j : ℕ) : Prop where
  cursor : m 77 = BitVec.ofInt w (base+11*(j : ℤ))
  remaining : m 78 = BitVec.ofInt w ((j : ℤ)-total)
  jump : (m 79).toInt < 0
  unit : m 80 = 1

/-- Run every packed descriptor with automatic cursor/count preservation.
Only the per-tile accumulator and immutable-data invariant is supplied by
the caller. The bound accounts for empty rows separately. -/
theorem selectorTileBatchDispatchWith_packed {w : ℕ} (kernel : ℕ → List Instr) (before after : List Instr)
    (m : ℤ → BitVec w) (base : ℤ) (total t : ℕ) (requests coreFuel : ℕ → ℕ)
    (inv : ℕ → (ℤ → BitVec w) → Prop)
    (hw : 0 < w) (hbase : 81 ≤ base) (htop : base+11*(total : ℤ) < (2 : ℤ)^(w-1))
    (hinit : inv 0 m) (hcursor : SelectorTileBatchDispatchCursor m base total 0)
    (hrequest : ∀ j < total, ∀ mem, inv j mem →
      mem (base+11*(j : ℤ)+6) = BitVec.ofInt w (requests j))
    (hfit : ∀ j < total, (requests j : ℤ) ≤ (2 : ℤ)^(w-1))
    (hlaunch : ∀ j < total, requests j ≠ 0 → ∀ mem, inv j mem →
      ∀ ready, SelectorTileBatchRowReady mem ready (base+11*(j : ℤ)) →
      ∀ (pre post : List Instr) (fuel : ℕ),
      let P := pre ++ kernel pre.length ++ post
      ∃ out, exec P (fuel+coreFuel j) pre.length ready = exec P fuel (pre.length+(kernel pre.length).length) out ∧
        SelectorTileBatchControlFrame ready out ∧ inv (j+1) (selectorBatchAdvance out))
    (hskip : ∀ j < total, requests j = 0 → ∀ mem, inv j mem →
      ∀ ready, SelectorTileBatchRowReady mem ready (base+11*(j : ℤ)) →
      inv (j+1) (selectorBatchAdvance ready)) :
    let P := before ++ selectorTileBatchDispatchWith kernel before.length ++ after
    ∃ next, exec P (t+2+(∑ j ∈ Finset.range total, selectorBatchDispatchCharge (requests j) (coreFuel j)))
        before.length m =
      exec P t (before.length+28+(kernel (before.length+28)).length+2) next ∧ inv total next ∧
      SelectorTileBatchDispatchCursor next base total total := by
  refine selectorTileBatchDispatchWith_continue kernel before after m total t
    (fun j => selectorBatchDispatchCharge (requests j) (coreFuel j))
    (fun j mem => inv j mem ∧ SelectorTileBatchDispatchCursor mem base total j)
    ⟨hinit,hcursor⟩ ?_ ?_
  · intro j hj mem hm fuel
    have hc : (mem 78).toInt < 0 := by
      rw [hm.2.remaining,BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]
      omega
    obtain ⟨out,he,hq,hcursor,hremain,hjump,hunit⟩ := selectorTileBatchDispatchWith_round kernel before after
      mem (base+11*(j : ℤ)) (requests j) (coreFuel j) fuel (inv (j+1))
      hw (by omega) (by omega) hm.2.cursor hm.2.unit hc hm.2.jump
      (hrequest j hj mem hm.1) (hfit j hj)
      (fun hr ready hReady pre post => hlaunch j hj hr mem hm.1 ready hReady pre post (fuel+2))
      (fun hr ready hReady => hskip j hj hr mem hm.1 ready hReady)
    refine ⟨selectorBatchAdvance out,⟨hq,?_,?_,?_,?_⟩,he⟩
    · rw [selectorBatchAdvance,Function.update_of_ne (by decide : (77 : ℤ) ≠ 78),hcursor]
      congr 1
      push_cast
      omega
    · rw [selectorBatchAdvance,Function.update_self,hremain,hm.2.remaining,hunit,hm.2.unit,
        ← show BitVec.ofInt w 1 = 1 from rfl,← BitVec.ofInt_add]
      congr 1
      push_cast
      omega
    · rw [selectorBatchAdvance,Function.update_of_ne (by decide : (79 : ℤ) ≠ 78),hjump]
      exact hm.2.jump
    · rw [selectorBatchAdvance,Function.update_of_ne (by decide : (80 : ℤ) ≠ 78),hunit]
      exact hm.2.unit
  · intro mem hm
    refine ⟨?_,hm.2.jump⟩
    simp [hm.2.remaining]


/-- Dispatch the packed rows while preserving the cursor and carrying unused tile fuel. -/
theorem selectorTileBatchDispatchWith_packedSlack {w : ℕ} (kernel : ℕ → List Instr) (before after : List Instr)
    (m : ℤ → BitVec w) (base : ℤ) (total t : ℕ) (requests coreFuel : ℕ → ℕ)
    (inv : ℕ → (ℤ → BitVec w) → Prop)
    (hw : 0 < w) (hbase : 81 ≤ base) (htop : base+11*(total : ℤ) < (2 : ℤ)^(w-1))
    (hinit : inv 0 m) (hcursor : SelectorTileBatchDispatchCursor m base total 0)
    (hrequest : ∀ j < total, ∀ mem, inv j mem →
      mem (base+11*(j : ℤ)+6) = BitVec.ofInt w (requests j))
    (hfit : ∀ j < total, (requests j : ℤ) ≤ (2 : ℤ)^(w-1))
    (hlaunch : ∀ j < total, requests j ≠ 0 → ∀ mem, inv j mem →
      SelectorTileBatchDispatchCursor mem base total j →
      ∀ ready, SelectorTileBatchRowReady mem ready (base+11*(j : ℤ)) →
      ready 31 = BitVec.ofInt w (-(requests j : ℤ)) →
      ∀ (pre post : List Instr) (fuel : ℕ),
      pre.length = before.length+28 →
      pre ++ kernel pre.length ++ post = before ++ selectorTileBatchDispatchWith kernel before.length ++ after →
      let P := pre ++ kernel pre.length ++ post
      ∃ out slack, slack ≤ coreFuel j ∧
        exec P (fuel+coreFuel j) pre.length ready =
          exec P (fuel+slack) (pre.length+(kernel pre.length).length) out ∧
        SelectorTileBatchControlFrame ready out ∧ inv (j+1) (selectorBatchAdvance out))
    (hskip : ∀ j < total, requests j = 0 → ∀ mem, inv j mem →
      SelectorTileBatchDispatchCursor mem base total j →
      ∀ ready, SelectorTileBatchRowReady mem ready (base+11*(j : ℤ)) →
      ready 31 = BitVec.ofInt w (-(requests j : ℤ)) →
      inv (j+1) (selectorBatchAdvance ready)) :
    let P := before ++ selectorTileBatchDispatchWith kernel before.length ++ after
    let budget := ∑ j ∈ Finset.range total, selectorBatchDispatchCharge (requests j) (coreFuel j)
    ∃ next slack, slack ≤ budget ∧
      exec P (t+2+budget) before.length m =
      exec P (t+slack) (before.length+28+(kernel (before.length+28)).length+2) next ∧ inv total next ∧
      SelectorTileBatchDispatchCursor next base total total := by
  refine selectorTileBatchDispatchWith_continueSlack kernel before after m total t
    (fun j => selectorBatchDispatchCharge (requests j) (coreFuel j))
    (fun j mem => inv j mem ∧ SelectorTileBatchDispatchCursor mem base total j)
    ⟨hinit,hcursor⟩ ?_ ?_
  · intro j hj mem hm fuel
    have hc : (mem 78).toInt < 0 := by
      rw [hm.2.remaining,BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]
      omega
    obtain ⟨out,slack,hSlack,he,hq,hcursor,hremain,hjump,hunit⟩ := selectorTileBatchDispatchWith_roundSlack kernel before after
      mem (base+11*(j : ℤ)) (requests j) (coreFuel j) fuel (inv (j+1))
      hw (by omega) (by omega) hm.2.cursor hm.2.unit hc hm.2.jump
      (hrequest j hj mem hm.1) (hfit j hj)
      (fun hr ready hReady hTest pre post hPos hCode => by
        simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
          hlaunch j hj hr mem hm.1 hm.2 ready hReady hTest pre post (fuel+2) hPos hCode)
      (fun hr ready hReady hTest => hskip j hj hr mem hm.1 hm.2 ready hReady hTest)
    refine ⟨selectorBatchAdvance out,slack,hSlack,⟨hq,?_,?_,?_,?_⟩,he⟩
    · rw [selectorBatchAdvance,Function.update_of_ne (by decide : (77 : ℤ) ≠ 78),hcursor]
      congr 1
      push_cast
      omega
    · rw [selectorBatchAdvance,Function.update_self,hremain,hm.2.remaining,hunit,hm.2.unit,
        ← show BitVec.ofInt w 1 = 1 from rfl,← BitVec.ofInt_add]
      congr 1
      push_cast
      omega
    · rw [selectorBatchAdvance,Function.update_of_ne (by decide : (79 : ℤ) ≠ 78),hjump]
      exact hm.2.jump
    · rw [selectorBatchAdvance,Function.update_of_ne (by decide : (80 : ℤ) ≠ 78),hunit]
      exact hm.2.unit
  · intro mem hm
    refine ⟨?_,hm.2.jump⟩
    simp [hm.2.remaining]


theorem selectorTileBatchDispatch_packed {w : ℕ} (before after : List Instr)
    (m : ℤ → BitVec w) (base : ℤ) (total t : ℕ) (requests coreFuel : ℕ → ℕ)
    (inv : ℕ → (ℤ → BitVec w) → Prop)
    (hw : 0 < w) (hbase : 81 ≤ base) (htop : base+11*(total : ℤ) < (2 : ℤ)^(w-1))
    (hinit : inv 0 m) (hcursor : SelectorTileBatchDispatchCursor m base total 0)
    (hrequest : ∀ j < total, ∀ mem, inv j mem →
      mem (base+11*(j : ℤ)+6) = BitVec.ofInt w (requests j))
    (hfit : ∀ j < total, (requests j : ℤ) ≤ (2 : ℤ)^(w-1))
    (hlaunch : ∀ j < total, requests j ≠ 0 → ∀ mem, inv j mem →
      ∀ ready, SelectorTileBatchRowReady mem ready (base+11*(j : ℤ)) →
      ∀ (pre post : List Instr) (fuel : ℕ),
      let P := pre ++ selectorTileRuntimeBatchScatter pre.length ++ post
      ∃ out, exec P (fuel+coreFuel j) pre.length ready = exec P fuel (pre.length+1048) out ∧
        SelectorTileBatchControlFrame ready out ∧ inv (j+1) (selectorBatchAdvance out))
    (hskip : ∀ j < total, requests j = 0 → ∀ mem, inv j mem →
      ∀ ready, SelectorTileBatchRowReady mem ready (base+11*(j : ℤ)) →
      inv (j+1) (selectorBatchAdvance ready)) :
    let P := before ++ selectorTileBatchDispatch before.length ++ after
    ∃ next, exec P (t+2+(∑ j ∈ Finset.range total, selectorBatchDispatchCharge (requests j) (coreFuel j)))
        before.length m =
      exec P t (before.length+1078) next ∧ inv total next ∧
      SelectorTileBatchDispatchCursor next base total total := by
  simpa only [selectorTileBatchDispatchWith_fixed,selectorTileRuntimeBatchScatter_length,Nat.add_assoc]
    using selectorTileBatchDispatchWith_packed selectorTileRuntimeBatchScatter before after m base total t
      requests coreFuel inv hw hbase htop hinit hcursor hrequest hfit
      (by simpa only [selectorTileRuntimeBatchScatter_length] using hlaunch) hskip

/-- Runtime descriptor in the packed dispatch table. The last word points
just past the independent scatter descriptor. -/
def selectorTileBatchRowWords {w : ℕ} {d : SelectorTileBatchReadDivisor w} (b : SelectorTileBatch d)
    (metadata ids offsets tile scatterEnd : ℤ) : List ℤ :=
  [metadata,ids,offsets,tile,b.requests,b.results,b.count,d.divisor,d.bits,d.table,scatterEnd]

@[simp] theorem selectorTileBatchRowWords_length {w : ℕ} {d : SelectorTileBatchReadDivisor w}
    (b : SelectorTileBatch d) (metadata ids offsets tile scatterEnd : ℤ) :
    (selectorTileBatchRowWords b metadata ids offsets tile scatterEnd).length = 11 := rfl

/-- A packed descriptor provides the request count used to test empty rows. -/
theorem selectorTileBatchRowWords_count {w : ℕ} {d : SelectorTileBatchReadDivisor w}
    {b : SelectorTileBatch d} {metadata ids offsets tile scatterEnd p : ℤ} {m : ℤ → BitVec w}
    (loaded : SelectorMetadataLoaded m p (selectorTileBatchRowWords b metadata ids offsets tile scatterEnd)) :
    m (p+6) = BitVec.ofInt w b.count := by
  exact loaded ⟨6,by simp⟩

/-- Relay and unpack a selected descriptor into exactly the three runtime
interfaces consumed by `runBatchScatterRuntime`. -/
theorem SelectorTileBatchRowReady.unpack {w : ℕ} {d : SelectorTileBatchReadDivisor w}
    {b : SelectorTileBatch d} {metadata ids offsets tile scatterEnd p : ℤ}
    {m ready : ℤ → BitVec w} (relay : SelectorTileBatchRowReady m ready p)
    (loaded : SelectorMetadataLoaded m p (selectorTileBatchRowWords b metadata ids offsets tile scatterEnd)) :
    ready 20 = BitVec.ofInt w metadata ∧ SelectorTileBatchMailbox b ids offsets tile ready ∧
      ready 64 = BitVec.ofInt w scatterEnd := by
  have cell (k : Fin 10) : ready (55+k.val) =
      BitVec.ofInt w ((selectorTileBatchRowWords b metadata ids offsets tile scatterEnd).get
        ⟨k.val+1,by simp; have := k.isLt; omega⟩) := by
    rw [relay.mailbox k]
    have h := loaded ⟨k.val+1,by simp; have := k.isLt; omega⟩
    push_cast at h
    simpa only [Int.natCast_succ,add_assoc] using h
  have first : m p = BitVec.ofInt w metadata := by
    have h := loaded ⟨0,by simp⟩
    change m (p+0) = BitVec.ofInt w metadata at h
    simpa using h
  exact ⟨relay.metadata.trans first,
    ⟨cell 0,cell 1,cell 2,cell 3,cell 4,cell 5,cell 6,cell 7,cell 8⟩,cell 9⟩


private def selectorBatchDispatchInitOps (baseCell countCell : ℤ) : List SelectorRegisterOp :=
  [.sub 79 79 79, .sub 78 79 countCell, .add 77 baseCell 79, .sub 79 79 80]

/-- Initialize the dispatcher from caller cells holding its descriptor base
and positive row count. The caller cells can be chosen at any fixed
addresses outside the four dispatch control words. -/
def selectorTileBatchDispatchInit (baseCell countCell : ℤ) : List Instr :=
  [.one 80] ++ (selectorBatchDispatchInitOps baseCell countCell).map SelectorRegisterOp.instr

@[simp] theorem selectorTileBatchDispatchInit_length (baseCell countCell : ℤ) :
    (selectorTileBatchDispatchInit baseCell countCell).length = 5 := rfl

theorem selectorTileBatchDispatchInit_continue {w : ℕ} (before after : List Instr)
    (m : ℤ → BitVec w) (baseCell countCell base : ℤ) (total t : ℕ) (hw : 0 < w)
    (hBaseCell : baseCell < 77 ∨ 80 < baseCell) (hCountCell : countCell < 77 ∨ 80 < countCell)
    (hb : m baseCell = BitVec.ofInt w base) (hc : m countCell = BitVec.ofInt w total) :
    let P := before ++ selectorTileBatchDispatchInit baseCell countCell ++ after
    ∃ next, exec P (t+5) before.length m = exec P t (before.length+5) next ∧
      SelectorTileBatchDispatchCursor next base total 0 ∧
      (∀ z : ℤ, z < 77 ∨ 80 < z → next z = m z) := by
  let pre := before ++ [Instr.one 80]
  let mid := Function.update m 80 (1 : BitVec w)
  let ready := (selectorBatchDispatchInitOps baseCell countCell).foldl SelectorRegisterOp.apply mid
  let P := before ++ selectorTileBatchDispatchInit baseCell countCell ++ after
  have hP : pre ++ (selectorBatchDispatchInitOps baseCell countCell).map SelectorRegisterOp.instr ++ after = P := by
    simp [P,pre,selectorTileBatchDispatchInit,List.append_assoc]
  have hp : pre.length = before.length+1 := by simp [pre]
  have h0 : P.getD before.length .reject = .one 80 := by
    simp [P,selectorTileBatchDispatchInit,List.getD,List.append_assoc]
  have he : exec P (t+5) before.length m = exec P (t+4) pre.length mid := by
    rw [show t+5 = t+4+1 by omega,exec,h0,hp]
    have hf : (fun x => if x = (80 : ℤ) then (1 : BitVec w) else m x) = mid := by
      funext x
      simp only [mid,Function.update_apply]
    exact congrArg (exec P (t+4) (before.length+1)) hf
  have he' := SelectorRegisterOp.run_continue pre after (selectorBatchDispatchInitOps baseCell countCell) mid t
  rw [hP,hp,show (selectorBatchDispatchInitOps baseCell countCell).length = 4 from rfl] at he'
  have hn (z : ℤ) (hz : z < 77 ∨ 80 < z) (k : ℤ) (hl : 77 ≤ k) (hh : k ≤ 80) : z ≠ k := by omega
  have hNotB := hn baseCell hBaseCell
  have hNotC := hn countCell hCountCell
  have hneg : (-(1 : BitVec w)).toInt = -1 := by
    rw [← show BitVec.ofInt w 1 = 1 from rfl,← BitVec.ofInt_neg]
    have hpos : 0 < (2 : ℤ)^(w-1) := by positivity
    exact BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)
  rw [hp] at he
  refine ⟨ready,he.trans he',⟨?_,?_,?_,?_⟩,?_⟩
  · simp [ready,selectorBatchDispatchInitOps,SelectorRegisterOp.apply,mid,hNotB,hb]
  · simp [ready,selectorBatchDispatchInitOps,SelectorRegisterOp.apply,mid,hNotC,hc,
      -BitVec.ofInt_natCast,← BitVec.ofInt_neg]
  · have hh : ready 79 = -(1 : BitVec w) := by
      simp [ready,selectorBatchDispatchInitOps,SelectorRegisterOp.apply,mid]
    rw [hh,hneg]
    decide
  · simp [ready,selectorBatchDispatchInitOps,SelectorRegisterOp.apply,mid]
  · intro z hz
    simp [ready,selectorBatchDispatchInitOps,SelectorRegisterOp.apply,mid,hn z hz]

end APSPResearch

end

/-! ### merged from `SelectorTileScheduledDispatch` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-! Concrete packed selector jobs for the runtime batch dispatcher. -/

namespace APSPResearch

open EndStatement

/-- Data and placement certificate for one job. A single dispatcher accepts
jobs with different tile shapes, formulae, depths, and division tables. -/
structure SelectorTileScheduledJob (w : ℕ) where
  p : SelectorTileArena
  h : p.Fits w
  F : ScaledIntegerSelectorFormula p.rows p.inner p.cols p.rank
  d : SelectorTileBatchReadDivisor w
  b : SelectorTileBatch d
  inputL : ℕ → ℤ
  inputR : ℕ → ℤ
  A : Matrix (Fin p.depth → Fin p.rows) (Fin p.depth → Fin p.inner) ℤ
  B : Matrix (Fin p.depth → Fin p.inner) (Fin p.depth → Fin p.cols) ℤ
  rows : ℕ → (Fin p.depth → Fin p.rows)
  cols : ℕ → (Fin p.depth → Fin p.cols)
  ids : ℤ
  offsets : ℤ
  tile : ℤ
  request : ℕ → ℤ
  offset : ℕ → ℤ
  state : b.state = 65
  reqEnd : b.requests+b.count ≤ (p.start : ℤ)
  arenaLower : 81 ≤ p.start
  idsLower : 81 ≤ ids
  idsEnd : ids+b.count < (2 : ℤ)^(w-1)
  idsApart : ids+b.count ≤ b.requests ∨ b.requests+b.count ≤ ids
  offsetsAddr : ∀ j < b.count, 81 ≤ offsets+request j ∧ offsets+request j < (2 : ℤ)^(w-1) ∧
    (offsets+request j < b.requests ∨ b.requests+b.count ≤ offsets+request j)
  gatherSource : ∀ j < b.count, b.source j = tile+offset j
  scale : (d.divisor : ℤ) = F.scale^p.depth
  source : ∀ a : ℕ, a < b.count →
    b.source a = selectorTraceAddress (p.rows*p.cols) p.rank p.depth p.outputWork
      (finFunctionFinEquiv (fun s => finProdFinEquiv (rows a s,cols a s)))
  value : ∀ a : ℕ, a < b.count → b.value a = (A*B) (rows a) (cols a)
  packL : ∀ x : Fin p.depth → Fin p.leftWidth,
    inputL (p.leftInput+(finFunctionFinEquiv x).val) = selectorTraceReadMatrices A B (Sum.inl x)
  packR : ∀ x : Fin p.depth → Fin p.rightWidth,
    inputR (p.rightInput+(finFunctionFinEquiv x).val) = selectorTraceReadMatrices A B (Sum.inr x)
  scatter : SelectorTileRuntimeScatter b p.start ids request
  scatterLower : 81 ≤ scatter.desc
  controls : ∀ z : ℤ, 77 ≤ z → z ≤ 80 → b.RuntimeCallerCell p.start z
  targetsApart : ∀ j < b.count, scatter.base+request j < 77 ∨ 80 < scatter.base+request j

namespace SelectorTileScheduledJob

variable {w : ℕ}

/-- The complete per-job descriptor in the packed outer table. -/
def rowWords (J : SelectorTileScheduledJob w) : List ℤ :=
  selectorTileBatchRowWords J.b J.p.metadata.start J.ids J.offsets J.tile (J.scatter.desc+6)

def fuel (J : SelectorTileScheduledJob w) : ℕ :=
  J.p.runtimeCoreFuel J.h J.F+(16*J.d.bits+52)*J.b.count+73

def contribution (J : SelectorTileScheduledJob w) (z : ℤ) : ℤ :=
  ∑ k ∈ Finset.range J.b.count,
    if z = J.scatter.base+J.request k then (J.A*J.B) (J.rows k) (J.cols k) else 0

/-- Packed job inputs in memory. The low mailbox is produced by the relay,
so it need not contain this job's fields beforehand. -/
structure Prepared (J : SelectorTileScheduledJob w) (m : ℤ → BitVec w) (row : ℤ) : Prop where
  descriptor : SelectorMetadataLoaded m row J.rowWords
  metadata : SelectorMetadataLoaded m J.p.metadata.start (J.p.packedMetadata J.h)
  coefL : ∀ (i : Fin J.p.rank) (j : Fin J.p.leftWidth),
    m ((J.p.leftCoef:ℤ)+i.val*J.p.leftWidth+j.val) =
      BitVec.ofInt w (J.F.formula.leftWeight i (finProdFinEquiv.symm j))
  coefR : ∀ (i : Fin J.p.rank) (j : Fin J.p.rightWidth),
    m ((J.p.rightCoef:ℤ)+i.val*J.p.rightWidth+j.val) =
      BitVec.ofInt w (J.F.formula.rightWeight i (finProdFinEquiv.symm j))
  coefO : ∀ (i : Fin J.p.outWidth) (j : Fin J.p.rank),
    m ((J.p.outCoef:ℤ)+i.val*J.p.rank+j.val) =
      BitVec.ofInt w (J.F.formula.outputWeight (finProdFinEquiv.symm i) j)
  inputL : (J.p.leftPhase J.h).InputReady J.inputL m
  inputR : (J.p.rightPhase J.h).InputReady J.inputR m
  ids : ∀ j < J.b.count, m (J.ids+j) = BitVec.ofInt w (J.request j)
  offsets : ∀ j < J.b.count, m (J.offsets+J.request j) = BitVec.ofInt w (J.offset j)
  scatterIds : m J.scatter.desc = BitVec.ofInt w J.ids
  scatterResults : m (J.scatter.desc+1) = BitVec.ofInt w J.b.results
  scatterBase : m (J.scatter.desc+2) = BitVec.ofInt w J.scatter.base
  scatterCount : m (J.scatter.desc+3) = BitVec.ofInt w (-(J.b.count : ℤ))
  scatterJump : m (J.scatter.desc+4) = BitVec.ofInt w (-1)
  scatterUnit : m (J.scatter.desc+5) = BitVec.ofInt w 1

/-- The relay recognizes either a zero size or a positive size using the
same bounded signed encoding as the tile runtime. -/
theorem batchCount_le_word (J : SelectorTileScheduledJob w) :
    (J.b.count : ℤ) ≤ (2 : ℤ)^(w-1) := by
  have a := J.b.addressUpper
  have b := J.b.resultLower
  have c := J.b.requestLower
  have d := J.b.stateLower
  omega

private theorem relayHigh {m ready : ℤ → BitVec w} {row : ℤ}
    (hr : SelectorTileBatchRowReady m ready row) (x : ℤ) (hx : 81 ≤ x) : ready x = m x :=
  hr.frame x (by omega) (by omega) (by omega) (Or.inr (by omega))

set_option maxHeartbeats 4000000 in
/-- Stop the linked tile at its selected-output readout. At this boundary
the original routed IDs and the decoded matrix entries are both available. -/
theorem runRelayedReadout (J : SelectorTileScheduledJob w) (before after : List Instr)
    (m ready : ℤ → BitVec w) (row : ℤ) (t : ℕ)
    (hp : J.Prepared m row) (hr : SelectorTileBatchRowReady m ready row) :
    let P := before ++ selectorTileRuntimeBatch before.length ++ after
    let fuel := (16*J.d.bits+31)*J.b.count+2+J.p.runtimeCoreFuel J.h J.F+
      ((10*J.b.count+2)+20)+26
    ∃ next, exec P (t+fuel) before.length ready = exec P t (before.length+1015) next ∧
      (∀ j < J.b.count,
        next (J.ids+j) = BitVec.ofInt w (J.request j) ∧
        (next (J.b.results+j)).toInt = (J.A*J.B) (J.rows j) (J.cols j)) ∧
      (∀ z, 81 ≤ z → J.b.RuntimeCallerCell J.p.start z → next z = m z) ∧
      (∀ z, z < 0 → next z = ready z) ∧
      SelectorTileBatchControlFrame ready next ∧
      (∀ j : ℕ, j < J.b.count → next (J.b.requests+j) = BitVec.ofInt w (J.b.source j)) ∧
      (∀ x : ℕ, (J.p.leftCoef ≤ x ∧ x < J.p.leftWork) ∨ J.p.endAddress ≤ x →
        J.d.Protected x → ((x : ℤ) < J.b.requests ∨ J.b.requests+J.b.count ≤ (x : ℤ)) →
        ((x : ℤ) < J.b.results ∨ J.b.results+J.b.count ≤ (x : ℤ)) → next x = m x) := by
  intro P fuel
  obtain ⟨hmeta,mail,_⟩ := hr.unpack hp.descriptor
  have hpstart := J.arenaLower
  have hleft : (81 : ℤ) ≤ J.p.leftCoef := by
    change (81 : ℤ) ≤ (J.p.start+2 : ℕ)
    omega
  have hright : (81 : ℤ) ≤ J.p.rightCoef := by
    have h : J.p.leftCoef ≤ J.p.rightCoef := Nat.le_add_right _ _
    omega
  have hout : (81 : ℤ) ≤ J.p.outCoef := by
    have h : J.p.rightCoef ≤ J.p.outCoef := Nat.le_add_right _ _
    omega
  have hmetadata : (81 : ℤ) ≤ J.p.metadata.start := by
    have h : J.p.outCoef ≤ J.p.metadata.start := Nat.le_add_right _ _
    omega
  have hrelayedMeta : SelectorMetadataLoaded ready J.p.metadata.start (J.p.packedMetadata J.h) :=
    fun i => (relayHigh hr _ (by omega)).trans (hp.metadata i)
  have hinputL (x : ℕ) (hx : (J.p.leftPhase J.h).footprint.readable x) :
      ready x = BitVec.ofInt w (J.inputL x) := by
    have hl : (81 : ℤ) ≤ J.p.leftInput := by
      have h : J.p.metadata.start ≤ J.p.leftInput := by simp [SelectorTileArena.leftInput,SelectorTileMetadataLayout.limit]
      omega
    have hx' : J.p.leftInput ≤ x := hx.1
    exact (relayHigh hr _ (by omega)).trans (hp.inputL x hx)
  have hinputR (x : ℕ) (hx : (J.p.rightPhase J.h).footprint.readable x) :
      ready x = BitVec.ofInt w (J.inputR x) := by
    have h : J.p.metadata.start ≤ J.p.leftInput := by simp [SelectorTileArena.leftInput,SelectorTileMetadataLayout.limit]
    have h' : J.p.leftInput ≤ J.p.rightInput := Nat.le_add_right _ _
    have hx' : J.p.rightInput ≤ x := hx.1
    exact (relayHigh hr _ (by omega)).trans (hp.inputR x hx)
  have hid := J.idsLower
  have hCoef (x a b c : ℕ) (hx : (81 : ℤ) ≤ x) :
      (81 : ℤ) ≤ (x : ℤ)+a*b+c := by
    have h₀ : (0 : ℤ) ≤ (a : ℤ)*b := by positivity
    omega
  obtain ⟨next,he,hvalues,hframe,hnegative,hRequest,hPointwise⟩ := J.p.runBatchRuntime J.h J.F J.b J.inputL J.inputR
    J.A J.B J.rows J.cols before after ready t J.ids J.offsets J.tile J.request J.offset
    hrelayedMeta hmeta
    (fun i j => (relayHigh hr _ (hCoef _ _ _ _ hleft)).trans (hp.coefL i j))
    (fun i j => (relayHigh hr _ (hCoef _ _ _ _ hright)).trans (hp.coefR i j))
    (fun i j => (relayHigh hr _ (hCoef _ _ _ _ hout)).trans (hp.coefO i j))
    hinputL hinputR J.state J.reqEnd mail (by omega) J.idsEnd J.idsApart
    (fun j hj => (relayHigh hr _ (by omega)).trans (hp.ids j hj))
    (fun j hj => (relayHigh hr _ (J.offsetsAddr j hj).1).trans (hp.offsets j hj))
    (fun j hj => ⟨by have h := (J.offsetsAddr j hj).1; omega,(J.offsetsAddr j hj).2⟩)
    (fun j hj => Or.inr (by omega))
    (fun j hj => Or.inr (by have h := (J.offsetsAddr j hj).1; omega))
    J.gatherSource J.scale J.source J.value J.packL J.packR
  refine ⟨next,?_,?_,?_,hnegative,?_,hRequest,?_⟩
  · simpa only [P,fuel,Nat.add_assoc] using he
  · intro j hj
    have hID := J.scatter.idsProtected j hj
    have hKeep := hframe _ hID.1 hID.2.1 hID.2.2.1 hID.2.2.2.1 hID.2.2.2.2.1 hID.2.2.2.2.2
    have hRelay : ready (J.ids+j) = m (J.ids+j) := relayHigh hr _ (by omega)
    exact ⟨hKeep.trans (hRelay.trans (hp.ids j hj)),hvalues j hj⟩

  · intro z hz hcell
    exact (hframe _ hcell.1 hcell.2.1 hcell.2.2.1 hcell.2.2.2.1
      hcell.2.2.2.2.1 hcell.2.2.2.2.2).trans (relayHigh hr z hz)

  · intro z hlo hhi
    have h := J.controls z hlo hhi
    exact hframe _ h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2
  · intro x hProtect hDiv hReq hRes
    have hStart : J.p.start ≤ x := by
      rcases hProtect with ⟨hlo,_⟩ | hEnd
      · simp only [SelectorTileArena.leftCoef] at hlo
        omega
      · exact J.p.start_le_endAddress.trans hEnd
    have hx : 81 ≤ (x : ℤ) := by
      have hs := J.arenaLower
      omega
    have hSafe :
        (J.p.leftPhase J.h).Protected x ∧ (J.p.rightPhase J.h).Protected x ∧
          (J.p.outputPhase J.h).Protected x ∧
          (x < J.p.products ∨ J.p.products+J.p.rank^J.p.depth ≤ x) ∨
        J.p.endAddress ≤ x := by
      refine hProtect.imp ?_ id
      rintro ⟨hlo,hhi⟩
      obtain ⟨hL,hR,hO,hProd⟩ := J.p.protects_input_prefix J.h hlo hhi
      exact ⟨hL,hR,hO,Or.inl hProd⟩
    exact (hPointwise x (by omega) hSafe hDiv hReq hRes).trans
      (relayHigh hr x (by omega))

/-- Run an actual selector tile and scatter batch after the concrete row
relay, preserving the fixed outer dispatcher controls. The accumulation
equation is relative to the memory before the relay at stable addresses. -/
theorem runRelayed (J : SelectorTileScheduledJob w) (before after : List Instr)
    (m ready : ℤ → BitVec w) (row : ℤ) (t : ℕ)
    (hp : J.Prepared m row) (hr : SelectorTileBatchRowReady m ready row) :
    let P := before ++ selectorTileRuntimeBatchScatter before.length ++ after
    ∃ next, exec P (t+J.fuel) before.length ready = exec P t (before.length+1048) next ∧
      SelectorTileBatchControlFrame ready next ∧
      (∀ z : ℤ, 81 ≤ z → J.b.RuntimeCallerCell J.p.start z →
        next z = m z + BitVec.ofInt w (J.contribution z)) ∧
      (∀ z : ℤ, z < 0 → next z = m z) := by
  obtain ⟨hmeta,mail,hptr⟩ := hr.unpack hp.descriptor
  have hpstart := J.arenaLower
  have hleft : (81 : ℤ) ≤ J.p.leftCoef := by
    change (81 : ℤ) ≤ (J.p.start+2 : ℕ)
    omega
  have hright : (81 : ℤ) ≤ J.p.rightCoef := by
    have h : J.p.leftCoef ≤ J.p.rightCoef := Nat.le_add_right _ _
    omega
  have hout : (81 : ℤ) ≤ J.p.outCoef := by
    have h : J.p.rightCoef ≤ J.p.outCoef := Nat.le_add_right _ _
    omega
  have hmetadata : (81 : ℤ) ≤ J.p.metadata.start := by
    have h : J.p.outCoef ≤ J.p.metadata.start := Nat.le_add_right _ _
    omega
  have hrelayedMeta : SelectorMetadataLoaded ready J.p.metadata.start (J.p.packedMetadata J.h) :=
    fun i => (relayHigh hr _ (by omega)).trans (hp.metadata i)
  have hinputL (x : ℕ) (hx : (J.p.leftPhase J.h).footprint.readable x) :
      ready x = BitVec.ofInt w (J.inputL x) := by
    have hl : (81 : ℤ) ≤ J.p.leftInput := by
      have h : J.p.metadata.start ≤ J.p.leftInput := by simp [SelectorTileArena.leftInput,SelectorTileMetadataLayout.limit]
      omega
    have hx' : J.p.leftInput ≤ x := hx.1
    exact (relayHigh hr _ (by omega)).trans (hp.inputL x hx)
  have hinputR (x : ℕ) (hx : (J.p.rightPhase J.h).footprint.readable x) :
      ready x = BitVec.ofInt w (J.inputR x) := by
    have h : J.p.metadata.start ≤ J.p.leftInput := by simp [SelectorTileArena.leftInput,SelectorTileMetadataLayout.limit]
    have h' : J.p.leftInput ≤ J.p.rightInput := Nat.le_add_right _ _
    have hx' : J.p.rightInput ≤ x := hx.1
    exact (relayHigh hr _ (by omega)).trans (hp.inputR x hx)
  have hid := J.idsLower
  have hdesc := J.scatterLower
  have hs : J.scatter.Loaded ready :=
    ⟨hptr,(relayHigh hr _ hdesc).trans hp.scatterIds,
      (relayHigh hr _ (by omega)).trans hp.scatterResults,
      (relayHigh hr _ (by omega)).trans hp.scatterBase,
      (relayHigh hr _ (by omega)).trans hp.scatterCount,
      (relayHigh hr _ (by omega)).trans hp.scatterJump,
      (relayHigh hr _ (by omega)).trans hp.scatterUnit⟩
  have hCoef (x a b c : ℕ) (hx : (81 : ℤ) ≤ x) :
      (81 : ℤ) ≤ (x : ℤ)+a*b+c := by
    have h₀ : (0 : ℤ) ≤ (a : ℤ)*b := by positivity
    omega
  obtain ⟨next,he,heffect,hnegative⟩ := J.p.runBatchScatterRuntime J.h J.F J.b J.inputL J.inputR
    J.A J.B J.rows J.cols before after ready t J.ids J.offsets J.tile J.request J.offset
    hrelayedMeta hmeta
    (fun i j => (relayHigh hr _ (hCoef _ _ _ _ hleft)).trans (hp.coefL i j))
    (fun i j => (relayHigh hr _ (hCoef _ _ _ _ hright)).trans (hp.coefR i j))
    (fun i j => (relayHigh hr _ (hCoef _ _ _ _ hout)).trans (hp.coefO i j))
    hinputL hinputR J.state J.reqEnd mail (by omega) J.idsEnd J.idsApart
    (fun j hj => (relayHigh hr _ (by omega)).trans (hp.ids j hj))
    (fun j hj => (relayHigh hr _ (J.offsetsAddr j hj).1).trans (hp.offsets j hj))
    (fun j hj => ⟨by have h := (J.offsetsAddr j hj).1; omega,(J.offsetsAddr j hj).2⟩)
    (fun j hj => Or.inr (by omega))
    (fun j hj => Or.inr (by have h := (J.offsetsAddr j hj).1; omega))
    J.gatherSource J.scale J.source J.value J.packL J.packR J.scatter hs
  refine ⟨next,he,J.scatter.controlsPreserved heffect J.controls J.targetsApart,?_,?_⟩
  · intro z hz hcell
    rw [heffect z hcell,relayHigh hr z hz]
    rfl
  · intro z hz
    exact (hnegative z hz).trans (hr.frame z (by omega) (by omega) (by omega) (Or.inl (by omega)))

/-- Exact immutable addresses used to establish the next scheduled job.
The relay's mailbox and all tile scratch areas are outside this predicate. -/
inductive ReadCell (J : SelectorTileScheduledJob w) (row : ℤ) : ℤ → Prop where
  | descriptor (i : Fin J.rowWords.length) : ReadCell J row (row+i.val)
  | metadata (i : Fin (J.p.packedMetadata J.h).length) :
      ReadCell J row ((J.p.metadata.start : ℤ)+i.val)
  | coefL (i : Fin J.p.rank) (j : Fin J.p.leftWidth) :
      ReadCell J row ((J.p.leftCoef:ℤ)+i.val*J.p.leftWidth+j.val)
  | coefR (i : Fin J.p.rank) (j : Fin J.p.rightWidth) :
      ReadCell J row ((J.p.rightCoef:ℤ)+i.val*J.p.rightWidth+j.val)
  | coefO (i : Fin J.p.outWidth) (j : Fin J.p.rank) :
      ReadCell J row ((J.p.outCoef:ℤ)+i.val*J.p.rank+j.val)
  | inputL (x : ℕ) (hx : (J.p.leftPhase J.h).footprint.readable x) : ReadCell J row x
  | inputR (x : ℕ) (hx : (J.p.rightPhase J.h).footprint.readable x) : ReadCell J row x
  | ids (j : ℕ) (hj : j < J.b.count) : ReadCell J row (J.ids+j)
  | offsets (j : ℕ) (hj : j < J.b.count) : ReadCell J row (J.offsets+J.request j)
  | scatter (k : Fin 6) : ReadCell J row (J.scatter.desc+k.val)

/-- The prepared job reads either its permanent descriptor and routing
data or the preloaded part of its own arena. -/
theorem ReadCell.region {J : SelectorTileScheduledJob w} {row z lowEnd : ℤ}
    (h : J.ReadCell row z) (hRow : 81 ≤ row) (hRowEnd : row+11 ≤ lowEnd)
    (hIDs : J.ids+J.b.count ≤ lowEnd) (hScatter : J.scatter.desc+6 ≤ lowEnd)
    (hOffsets : ∀ j < J.b.count, J.offsets+J.request j < lowEnd) :
    81 ≤ z ∧ (z < lowEnd ∨ (J.p.start : ℤ) ≤ z ∧ z < J.p.endAddress) := by
  have hStart := J.arenaLower
  have hArenaEnd := J.p.leftWork_le_endAddress
  obtain ⟨hMeta,hL,hR,hO,hIL,hIR⟩ := J.p.prepared_input_ranges J.h
  have hArena (x : ℕ) (hx : J.p.start ≤ x ∧ x < J.p.leftWork) :
      81 ≤ (x : ℤ) ∧ ((x : ℤ) < lowEnd ∨ (J.p.start : ℤ) ≤ x ∧ (x : ℤ) < J.p.endAddress) :=
    ⟨by omega,Or.inr ⟨by omega,by omega⟩⟩
  cases h with
  | descriptor i =>
    have hLen : J.rowWords.length = 11 := by simp [rowWords]
    have hi : i.val < 11 := i.isLt.trans_le hLen.le
    exact ⟨by omega,Or.inl (by omega)⟩
  | metadata i => simpa only [Nat.cast_add] using hArena _ (hMeta i)
  | coefL i j => simpa only [Nat.cast_add,Nat.cast_mul] using hArena _ (hL i j)
  | coefR i j => simpa only [Nat.cast_add,Nat.cast_mul] using hArena _ (hR i j)
  | coefO i j => simpa only [Nat.cast_add,Nat.cast_mul] using hArena _ (hO i j)
  | inputL x hx => exact hArena x (hIL x hx)
  | inputR x hx => exact hArena x (hIR x hx)
  | ids j hj => have := J.idsLower; exact ⟨by omega,Or.inl (by omega)⟩
  | offsets j hj => exact ⟨(J.offsetsAddr j hj).1,Or.inl (hOffsets j hj)⟩
  | scatter k => have := J.scatterLower; have := k.isLt; exact ⟨by omega,Or.inl (by omega)⟩

theorem Prepared.transport {J : SelectorTileScheduledJob w} {row : ℤ} {m next : ℤ → BitVec w}
    (h : J.Prepared m row) (frame : ∀ x, J.ReadCell row x → next x = m x) :
    J.Prepared next row := by
  refine ⟨fun i => (frame _ (.descriptor i)).trans (h.descriptor i),
    fun i => (frame _ (.metadata i)).trans (h.metadata i),
    fun i j => (frame _ (.coefL i j)).trans (h.coefL i j),
    fun i j => (frame _ (.coefR i j)).trans (h.coefR i j),
    fun i j => (frame _ (.coefO i j)).trans (h.coefO i j),
    fun x hx => (frame _ (.inputL x hx)).trans (h.inputL x hx),
    fun x hx => (frame _ (.inputR x hx)).trans (h.inputR x hx),
    fun j hj => (frame _ (.ids j hj)).trans (h.ids j hj),
    fun j hj => (frame _ (.offsets j hj)).trans (h.offsets j hj),
    ?_,?_,?_,?_,?_,?_⟩
  · exact (show next J.scatter.desc = m J.scatter.desc by
      simpa using frame _ (.scatter 0)).trans h.scatterIds
  · exact (frame _ (.scatter 1)).trans h.scatterResults
  · exact (frame _ (.scatter 2)).trans h.scatterBase
  · exact (frame _ (.scatter 3)).trans h.scatterCount
  · exact (frame _ (.scatter 4)).trans h.scatterJump
  · exact (frame _ (.scatter 5)).trans h.scatterUnit

theorem contribution_eq_zero (J : SelectorTileScheduledJob w) (z : ℤ)
    (h : ∀ k < J.b.count, z ≠ J.scatter.base+J.request k) :
    J.contribution z = 0 := by
  unfold contribution
  apply Finset.sum_eq_zero
  intro k hk
  exact if_neg (h k (Finset.mem_range.mp hk))

private theorem advanceHigh (m : ℤ → BitVec w) (x : ℤ) (hx : 81 ≤ x) :
    selectorBatchAdvance m x = m x :=
  Function.update_of_ne (by omega) ..

end SelectorTileScheduledJob


/-- Placement assumptions are shared across an entire packed schedule. A
future job's immutable cells must survive each earlier nonempty tile.
Tracked caller cells receive the sum of the per-job contributions. -/
structure SelectorTileScheduledLayout {w : ℕ} (jobs : ℕ → SelectorTileScheduledJob w)
    (base : ℤ) (total : ℕ) (tracked : Set ℤ) : Prop where
  baseLower : 81 ≤ base
  tableTop : base+11*(total : ℤ) < (2 : ℤ)^(w-1)
  futureHigh : ∀ j < total, ∀ z, (jobs j).ReadCell (base+11*(j : ℤ)) z → 81 ≤ z
  futureProtected : ∀ i j : ℕ, i < j → j < total → (jobs i).b.count ≠ 0 →
    ∀ z, (jobs j).ReadCell (base+11*(j : ℤ)) z →
      (jobs i).b.RuntimeCallerCell (jobs i).p.start z ∧
      ∀ k < (jobs i).b.count, z ≠ (jobs i).scatter.base+(jobs i).request k
  trackedHigh : ∀ z ∈ tracked, 81 ≤ z
  trackedProtected : ∀ j < total, (jobs j).b.count ≠ 0 →
    ∀ z ∈ tracked, (jobs j).b.RuntimeCallerCell (jobs j).p.start z

/-- Schedule heterogeneous jobs from one packed descriptor table. No
per-job execution or accumulator invariant is supplied to this theorem:
the tile and scatter semantics establish both. -/
theorem selectorTileScheduledDispatch_continue {w : ℕ}
    (jobs : ℕ → SelectorTileScheduledJob w) (base : ℤ) (total t : ℕ)
    (tracked : Set ℤ) (layout : SelectorTileScheduledLayout jobs base total tracked)
    (before after : List Instr) (m : ℤ → BitVec w) (hw : 0 < w)
    (hcursor : SelectorTileBatchDispatchCursor m base total 0)
    (hinit : ∀ j < total, (jobs j).Prepared m (base+11*(j : ℤ))) :
    let P := before ++ selectorTileBatchDispatch before.length ++ after
    ∃ next, exec P (t+2+(∑ j ∈ Finset.range total,
        selectorBatchDispatchCharge (jobs j).b.count (jobs j).fuel)) before.length m =
        exec P t (before.length+1078) next ∧ SelectorTileBatchDispatchCursor next base total total ∧
      (∀ z ∈ tracked, next z = m z + BitVec.ofInt w
        (∑ j ∈ Finset.range total, (jobs j).contribution z)) ∧
      (∀ z : ℤ, z < 0 → next z = m z) := by
  let inv (i : ℕ) (mem : ℤ → BitVec w) :=
    (∀ j, i ≤ j → j < total → (jobs j).Prepared mem (base+11*(j : ℤ))) ∧
    (∀ z ∈ tracked, mem z = m z + BitVec.ofInt w (∑ j ∈ Finset.range i, (jobs j).contribution z)) ∧
    (∀ z : ℤ, z < 0 → mem z = m z)
  have hinv : inv 0 m := ⟨fun j _ hj => hinit j hj, by simp, fun _ _ => rfl⟩
  have hreq (j : ℕ) (hj : j < total) (mem : ℤ → BitVec w) (hi : inv j mem) :
      mem (base+11*(j : ℤ)+6) = BitVec.ofInt w (jobs j).b.count :=
    selectorTileBatchRowWords_count (hi.1 j (by omega) hj).descriptor
  have hlaunch (j : ℕ) (hj : j < total) (hn : (jobs j).b.count ≠ 0)
      (mem : ℤ → BitVec w) (hi : inv j mem)
      (ready : ℤ → BitVec w) (hr : SelectorTileBatchRowReady mem ready (base+11*(j : ℤ)))
      (pre post : List Instr) (fuel : ℕ) :
      let P := pre ++ selectorTileRuntimeBatchScatter pre.length ++ post
      ∃ out, exec P (fuel+(jobs j).fuel) pre.length ready = exec P fuel (pre.length+1048) out ∧
        SelectorTileBatchControlFrame ready out ∧ inv (j+1) (selectorBatchAdvance out) := by
    obtain ⟨out,he,hctl,hout,hnegative⟩ := (jobs j).runRelayed pre post mem ready _ fuel (hi.1 j (by omega) hj) hr
    refine ⟨out,he,hctl,?_,?_,?_⟩
    · intro k hk hk'
      refine (hi.1 k (by omega) hk').transport ?_
      intro z hz
      have hzHigh := layout.futureHigh k hk' z hz
      obtain ⟨hp,ht⟩ := layout.futureProtected j k (by omega) hk' hn z hz
      rw [SelectorTileScheduledJob.advanceHigh _ _ hzHigh,hout z hzHigh hp,
        (jobs j).contribution_eq_zero z ht]
      simp
    · intro z hz
      rw [SelectorTileScheduledJob.advanceHigh _ _ (layout.trackedHigh z hz),
        hout z (layout.trackedHigh z hz) (layout.trackedProtected j hj hn z hz),
        hi.2.1 z hz,Finset.sum_range_succ,BitVec.ofInt_add,BitVec.add_assoc]
    · intro z hz
      exact (Function.update_of_ne (by omega) _ _).trans ((hnegative z hz).trans (hi.2.2 z hz))
  have hskip (j : ℕ) (hj : j < total) (hn : (jobs j).b.count = 0)
      (mem : ℤ → BitVec w) (hi : inv j mem)
      (ready : ℤ → BitVec w) (hr : SelectorTileBatchRowReady mem ready (base+11*(j : ℤ))) :
      inv (j+1) (selectorBatchAdvance ready) := by
    have hf (z : ℤ) (hz : 81 ≤ z) : selectorBatchAdvance ready z = mem z :=
      (SelectorTileScheduledJob.advanceHigh _ _ hz).trans (SelectorTileScheduledJob.relayHigh hr z hz)
    refine ⟨?_,?_,?_⟩
    · intro k hk hk'
      exact (hi.1 k (by omega) hk').transport (fun z hz => hf z (layout.futureHigh k hk' z hz))
    · intro z hz
      rw [hf z (layout.trackedHigh z hz),hi.2.1 z hz,Finset.sum_range_succ]
      simp [SelectorTileScheduledJob.contribution,hn]
    · intro z hz
      exact (Function.update_of_ne (by omega) _ _).trans
        ((hr.frame z (by omega) (by omega) (by omega) (Or.inl (by omega))).trans (hi.2.2 z hz))
  obtain ⟨next,he,hf,hctl⟩ := selectorTileBatchDispatch_packed before after m base total t
    (fun j => (jobs j).b.count) (fun j => (jobs j).fuel) inv hw layout.baseLower layout.tableTop
    hinv hcursor hreq (fun j _ => (jobs j).batchCount_le_word) hlaunch hskip
  exact ⟨next,he,hctl,hf.2⟩


/-- Bootstrap and run the packed schedule directly from the caller's base and
row-count words. -/
def selectorTileScheduledDispatch (entry : ℕ) (baseCell countCell : ℤ) : List Instr :=
  selectorTileBatchDispatchInit baseCell countCell ++ selectorTileBatchDispatch (entry+5)

@[simp] theorem selectorTileScheduledDispatch_length (entry : ℕ) (baseCell countCell : ℤ) :
    (selectorTileScheduledDispatch entry baseCell countCell).length = 1083 := by
  simp [selectorTileScheduledDispatch]

theorem selectorTileScheduledDispatch_fromCells {w : ℕ}
    (jobs : ℕ → SelectorTileScheduledJob w) (base : ℤ) (total t : ℕ)
    (tracked : Set ℤ) (layout : SelectorTileScheduledLayout jobs base total tracked)
    (before after : List Instr) (m : ℤ → BitVec w) (baseCell countCell : ℤ) (hw : 0 < w)
    (hBaseCell : baseCell < 77 ∨ 80 < baseCell) (hCountCell : countCell < 77 ∨ 80 < countCell)
    (hb : m baseCell = BitVec.ofInt w base) (hc : m countCell = BitVec.ofInt w total)
    (hinit : ∀ j < total, (jobs j).Prepared m (base+11*(j : ℤ))) :
    let P := before ++ selectorTileScheduledDispatch before.length baseCell countCell ++ after
    ∃ next, exec P (t+7+(∑ j ∈ Finset.range total,
        selectorBatchDispatchCharge (jobs j).b.count (jobs j).fuel)) before.length m =
        exec P t (before.length+1083) next ∧ SelectorTileBatchDispatchCursor next base total total ∧
      (∀ z ∈ tracked, next z = m z + BitVec.ofInt w
        (∑ j ∈ Finset.range total, (jobs j).contribution z)) ∧
      (∀ z : ℤ, z < 0 → next z = m z) := by
  let fuel := ∑ j ∈ Finset.range total, selectorBatchDispatchCharge (jobs j).b.count (jobs j).fuel
  let pre := before ++ selectorTileBatchDispatchInit baseCell countCell
  let post := selectorTileBatchDispatch (before.length+5) ++ after
  have hpre : pre.length = before.length+5 := by simp [pre]
  obtain ⟨ready,hprepare,hcursor,hframe⟩ := selectorTileBatchDispatchInit_continue
    before post m baseCell countCell base total (t+2+fuel) hw hBaseCell hCountCell hb hc
  have hPrepared (j : ℕ) (hj : j < total) : (jobs j).Prepared ready (base+11*(j : ℤ)) := by
    refine (hinit j hj).transport ?_
    intro z hz
    have hHigh := layout.futureHigh j hj z hz
    exact hframe z (Or.inr (by omega))
  obtain ⟨next,hrun,hctrl,hout,hnegative⟩ := selectorTileScheduledDispatch_continue jobs base total t tracked layout
    pre after ready hw hcursor hPrepared
  rw [hpre,show before.length+5+1078 = before.length+1083 by omega] at hrun
  have hfuel : t+2+fuel+5 = t+7+fuel := by omega
  rw [hfuel] at hprepare
  refine ⟨next,?_,hctrl,?_,?_⟩
  · simpa only [selectorTileScheduledDispatch,pre,post,List.append_assoc,fuel] using
      hprepare.trans (by simpa only [pre,post,List.append_assoc,fuel] using hrun)
  · intro z hz
    have hHigh := layout.trackedHigh z hz
    rw [hout z hz,hframe z (Or.inr (by omega))]
  · intro z hz
    exact (hnegative z hz).trans (hframe z (Or.inl (by omega)))

end APSPResearch

end

/-! ### merged from `SelectorHighScatterReadout` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- A row of the actual heterogeneous tile schedule, including the
finite bound for its position within that tile. -/
abbrev SelectorScheduledRow {w total : ℕ} (jobs : ℕ → SelectorTileScheduledJob w) :=
  Σ j : Fin total, Fin (jobs j.val).b.count

def SelectorScheduledRow.target {w total : ℕ} {jobs : ℕ → SelectorTileScheduledJob w}
    (r : SelectorScheduledRow (total := total) jobs) : ℤ :=
  (jobs r.1.val).scatter.base + (jobs r.1.val).request r.2.val

def SelectorScheduledRow.value {w total : ℕ} {jobs : ℕ → SelectorTileScheduledJob w}
    (r : SelectorScheduledRow (total := total) jobs) : ℤ :=
  ((jobs r.1.val).A * (jobs r.1.val).B) ((jobs r.1.val).rows r.2.val) ((jobs r.1.val).cols r.2.val)

/-- Convert the nested runtime scatter sum into a sum indexed by exactly
the physical rows targeting one accumulator. -/
theorem selectorHighScatter_sum {w total : ℕ} (jobs : ℕ → SelectorTileScheduledJob w) (z : ℤ) :
    (∑ j ∈ Finset.range total, (jobs j).contribution z) =
      ∑ r : {r : SelectorScheduledRow (total := total) jobs // r.target = z}, r.val.value := by
  classical
  calc
    _ = ∑ r : SelectorScheduledRow (total := total) jobs, if r.target = z then r.value else 0 := by
      rw [← Fin.sum_univ_eq_sum_range, Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro j _
      rw [SelectorTileScheduledJob.contribution, ← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro r _
      let row : SelectorScheduledRow (total := total) jobs := ⟨j,r⟩
      change (if z = row.target then row.value else 0) =
        (if row.target = z then row.value else 0)
      exact ite_congr (propext eq_comm) (fun _ => rfl) (fun _ => rfl)
    _ = _ := by
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype _ (by simp) _

open Classical in
/-- Physical row IDs need only certify the correspondence with the
owner-route rows. The existing coefficient readout then supplies the
entire integer contribution deposited at an accumulator. -/
theorem selectorHighScatter_ownerReadout
    {w total : ℕ} (jobs : ℕ → SelectorTileScheduledJob w) (z : ℤ)
    {B G Q L J : Type*} {K : G → Type*} [Fintype B] [Fintype G] [∀ g, Fintype (K g)] [DecidableEq G]
    (copied : G → B → Prop) (key : ∀ g, B → K g) (route : Q → Finset G) (request : Q → L)
    (select : Q → ∀ g, K g → Prop) (value : B → L → J → ℤ)
    (incident : Q → B → Prop) (owner : Q → B → G)
    (hcopy : ∀ q b, incident q b → copied (owner q b) b)
    (hselect : ∀ q group b, copied group b →
      (select q group (key group b) ↔ incident q b ∧ owner q b = group))
    (hroute : ∀ q group k, select q group k → group ∈ route q)
    (q : Q) (col : J)
    (rows : {r : SelectorScheduledRow (total := total) jobs // r.target = z} ≃ ↥(route q))
    (hvalue : ∀ r, let g := rows r
      r.val.value = alignedOwnerCoefficientProduct copied key route request select value g.val
        (request q) ⟨q, g.property, rfl⟩ col) :
    (∑ j ∈ Finset.range total, (jobs j).contribution z) =
      ∑ b, if incident q b then value b (request q) col else 0 := by
  rw [selectorHighScatter_sum]
  rw [← alignedOwnerCoefficientProduct_readout copied key route request select value incident owner
    hcopy hselect hroute q col]
  exact Fintype.sum_equiv rows _ _ hvalue

end APSPResearch

end

-- ported by pkg/scripts/port.py

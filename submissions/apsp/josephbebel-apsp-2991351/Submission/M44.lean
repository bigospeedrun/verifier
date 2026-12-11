import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Tactic.Basic
import Lean
import Submission.M29
import Submission.M32
import Submission.M36
import Submission.M4
import Submission.M41

set_option autoImplicit true
set_option maxHeartbeats 800000

/-! ### merged from `OracleWalshSparseRows` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Pack the sparse BC support for one middle coordinate across all native
endpoint rows. The running write count gives a compact representation even
when different rows have different numbers of live digits. -/
def oracleSparseLeftRowsBody (pRow : ℕ) : Stmt :=
  .set 7 (k 0) ;;
  .for 8 (v 1)
    (.call pRow [v 0 +' v 8 *' v 1 +' v 2,v 3,v 4,v 5 +' v 7,v 8 *' v 6,v 6] 9 ;;
      .set 7 (v 7 +' v 9)) ;;
  .set 0 (v 7)

def oracleSparseLeftRowSeed (μ : ℕ → ℤ) (operand n middle p : ℕ) (target : ℤ) (row : ℕ) : ℕ :=
  ((target-μ (operand+row*n+middle)) % (p : ℤ)).toNat

private theorem oracleSparseDigitCount_le {side p seed : ℕ}
    (hside : side ≤ p) : oracleSparseDigitCount side p seed ≤ 1 := by
  unfold oracleSparseDigitCount
  split_ifs with hs
  · rw [Nat.div_eq_of_lt (show side-1-seed < p by omega)]
  · omega

/-- When the modulus is at least the digit side, there is at most one live
digit per row. The code reads the cached residue column and writes its packed
rank list in linear fuel, without touching omitted digits or padding. -/
theorem oracleSparseLeftRows_meets
    {lim : Limits} {P : Program} {d entry pRow pSeed pEmit operand n middle p dst side : ℕ}
    {μ : ℕ → ℤ} (target : ℤ)
    (hentry : P[entry]? = some (oracleSparseLeftRowsBody pRow))
    (hrow : P[pRow]? = some (oracleSparseLeftSupportBody pSeed pEmit))
    (hseed : P[pSeed]? = some oracleSparseLeftSeedBody)
    (hemit : P[pEmit]? = some oracleSparseDigitEmitBody)
    (hdepth : d+1 < lim.depth)
    (hmiddle : middle < n) (hside : side ≤ p)
    (hoperand : operand+n*n ≤ lim.space) (hdst : dst+n ≤ lim.space)
    (hsep : Apart operand (n*n) dst n)
    (hspace : (lim.space : ℤ) ≤ lim.word)
    (hword : ((n*side+p : ℕ) : ℤ) ≤ lim.word)
    (htarget : 0 ≤ target ∧ target < (p : ℤ))
    (hcache : ∀ k < n*n, 0 ≤ μ (operand+k) ∧ μ (operand+k) < (p : ℤ)) :
    let seed := oracleSparseLeftRowSeed μ operand n middle p target
    let size row := oracleSparseDigitCount side p (seed row)
    let pref rows := ∑ row ∈ Finset.range rows, size row
    Meets lim P entry d [operand,n,middle,target,p,dst,side] μ (160*n+25) (fun ret mem =>
      ret = (pref n : ℤ) ∧
      (∀ row < n, ∀ j < size row, mem (dst+pref row+j) =
        ((row*side+oracleSparseDigit p (seed row) j : ℕ) : ℤ)) ∧
      SameOutside μ mem dst (pref n)) := by
  dsimp only
  apply Meets.of_body hentry
  let seed := oracleSparseLeftRowSeed μ operand n middle p target
  let size row := oracleSparseDigitCount side p (seed row)
  let prefixCount rows := ∑ row ∈ Finset.range rows, size row
  let args : List ℤ := [operand,n,middle,target,p,dst,side]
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
      SameOutside μ ν dst (prefixCount row)
  unfold oracleSparseLeftRowsBody
  change Ends lim P d _ ⟨frame args,μ⟩ _ _
  light_set (0 : ℤ) using args
  have hloop : Ends lim P d (.for 8 (v 1)
      (.call pRow [v 0 +' v 8 *' v 1 +' v 2,v 3,v 4,v 5 +' v 7,v 8 *' v 6,v 6] 9 ;;
        .set 7 (v 7 +' v 9)))
      ⟨frame (args ++ [0]),μ⟩ (160*n+6) (Inv n) := by
    refine Ends.for Inv n 150 ?_ ?_ ?_ ?_ hnW ?_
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
      have haddr : addr < lim.space := by dsimp [addr]; omega
      have hread : ν addr = μ addr := by
        apply hFrame
        unfold Outside Apart at *
        dsimp [addr]
        have := hcnt row
        omega
      have hRaw : 0 ≤ ν addr ∧ ν addr < (p : ℤ) := by
        rw [hread]
        simpa [addr,Nat.add_assoc] using hcache (row*n+middle) hk
      have hsCast : oracleSparseDigitCount side p ((target-ν addr) % (p : ℤ)).toNat = size row := by
        rw [hread]
        rfl
      have hcapacity : dst+prefixCount row+size row ≤ lim.space := by
        have := hcnt (row+1)
        rw [hstep] at this
        omega
      have hmulS : (row+1)*side ≤ n*side := Nat.mul_le_mul_right side (by omega)
      rw [Nat.add_mul,Nat.one_mul] at hmulS
      have hrowW : ((row*side+side+p : ℕ) : ℤ) ≤ lim.word := by omega
      have hrowExec := oracleSparseLeftSupport_meets (d := d+1) (dst := dst+prefixCount row)
        (rowOffset := row*side) (side := side) target hrow hseed hemit hdepth haddr hspace hrowW
        htarget hRaw (by rw [hsCast]; exact hcapacity)
      simp only [hread] at hrowExec
      change Meets lim P pRow (d+1) [addr,target,p,dst+prefixCount row,row*side,side] ν
        (oracleSparseDigitEmitTime side p (seed row)+50) _ at hrowExec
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
      change SameOutside ν mem' (dst+prefixCount row) (size row) at hKeep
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
          rw [hKeep _ (by unfold Outside; omega)]
          exact hArr r (by omega) j hj
      · intro k hk
        unfold Outside at *
        have hprefix := hstep row
        rw [hKeep _ (by omega)]
        exact hFrame _ (by omega)
    · intro σ _ h
      exact h
    · rintro row σ _ _ ⟨scratch,ν,rfl,_,_⟩
      light_side [args]
    · simp [Expr.cost]
      omega
  refine Ends.pieceThen hloop ?_ (by light_time)
  intro σ hInv
  obtain ⟨scratch,ν,rfl,hArr,hFrame⟩ := hInv
  have hcntW : (prefixCount n : ℤ) ≤ lim.word := by have := hcnt n; omega
  light_set (prefixCount n : ℤ) using args
  exact ⟨rfl,hArr,hFrame⟩

/-- The native seed produces precisely the BC nonzero positions.
The representative is obtained from the cached residue word. -/
theorem oracleSparseLeftRowSeed_support
    {μ : ℕ → ℤ} {operand n middle row p side digit : ℕ} [NeZero p] (target : ℤ) :
    digit < side ∧ (target : ZMod p) =
      (μ (operand+row*n+middle) : ZMod p)+(digit : ZMod p) ↔
      ∃ j < oracleSparseDigitCount side p (oracleSparseLeftRowSeed μ operand n middle p target row),
        oracleSparseDigit p (oracleSparseLeftRowSeed μ operand n middle p target row) j = digit := by
  have hseed : oracleSparseLeftRowSeed μ operand n middle p target row =
      ((target : ZMod p)-(μ (operand+row*n+middle) : ZMod p)).val := by
    unfold oracleSparseLeftRowSeed
    rw [← ZMod.val_intCast,Int.toNat_natCast,Int.cast_sub]
  rw [hseed]
  exact oracleSparseLeft_support _ _

end APSPResearch

end

/-! ### merged from `LowRunFactors` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open scoped BigOperators Matrix
open Polynomial
open APSP.PriceCertificate (binaryLocatorIndex binaryLocatorGood goodRestriction
  binaryLocatorIndex_left binaryLocatorIndex_right)

/-- The two inner halves of a selected locator. -/
abbrev LowRunSite (M : ℕ) := Fin M ⊕ Fin M

/-- Each word is in operand order: its own normal half, then its own
opposite half. -/
structure LowRunFactors (R : Type*) (M k : ℕ) where
  left : AlignedRawHalf M k → R
  right : AlignedRawHalf M k → R

private def lowRunSwap {M : ℕ} : LowRunSite M → Bool :=
  Sum.elim (fun _ => false) (fun _ => true)

private def lowRunNormal {R : Type*} [Zero R] [One R] {M k : ℕ}
    (i : LowRunSite M) (word : AlignedRawHalf M k) (letter : Fin 4) : R :=
  if letter = word.1 (.inl (Sum.elim id id i)) then 1 else 0

private def lowRunOpposite {R : Type*} [Zero R] [One R] {M k : ℕ}
    (i : LowRunSite M) (word : AlignedRawHalf M k) (letter : Fin 3) : R :=
  if letter = word.2 (.inl (Sum.elim id id i)) then 1 else 0

private def lowRunPairNormal {R : Type*} [Zero R] [One R] {M k : ℕ}
    (i : LowRunSite M) (a b : AlignedRawHalf M k) : Fin 4 → R :=
  if lowRunSwap i then lowRunNormal i b else lowRunNormal i a

private def lowRunPairOpposite {R : Type*} [Zero R] [One R] {M k : ℕ}
    (i : LowRunSite M) (a b : AlignedRawHalf M k) : Fin 3 → R :=
  if lowRunSwap i then lowRunOpposite i a else lowRunOpposite i b

private def lowRunOuterNormal {R : Type*} [Ring R] {M k : ℕ}
    (labels : Fin k → Bool × Bool) (word : AlignedRawHalf M k) (j : Fin k) : R :=
  alignedNormalForm (some (labels j)) (fun i => if i = word.1 (.inr j) then 1 else 0)

private def lowRunOuterOpposite {R : Type*} [Ring R] {M k : ℕ}
    (labels : Fin k → Bool × Bool) (word : AlignedRawHalf M k) (j : Fin k) : R :=
  alignedOppositeForm (some (labels j)) (fun i => if i = word.2 (.inr j) then 1 else 0)

/-- Attach the ordinary outer factors to their own raw operand. -/
def lowRunRawFactors {R : Type*} [CommRing R] {M k : ℕ}
    (left right : (Fin (M+k) → Fin 4) → (Fin (M+k) → Fin 3) → R)
    (QL QR : WalshBandBlock M k)
    (normalL normalR signsL signsR : Fin k → Bool) : LowRunFactors R M k :=
  let eL := (APSP.PriceCertificate.binaryLocatorIndex M k QL).symm
  let eR := (APSP.PriceCertificate.binaryLocatorIndex M k QR).symm
  let labelsL := fun j => (normalL j, signsL j)
  let labelsR := fun j => (normalR j, signsR j)
  ⟨fun a =>
    left (a.1 ∘ eL) (a.2 ∘ eR) *
      ((∏ j, lowRunOuterNormal labelsL a j) * ∏ j, lowRunOuterOpposite labelsR a j),
   fun b =>
    right (b.1 ∘ eR) (b.2 ∘ eL) *
      ((∏ j, lowRunOuterNormal labelsR b j) * ∏ j, lowRunOuterOpposite labelsL b j)⟩

/-- Read the actual signed-run arrays, and attach to each operand just the
ordinary outer factors belonging to that operand. -/
def walshLowRunFactors {R : Type*} [CommRing R] {M k : ℕ}
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : WalshBandTransform R M k) (QL QR : WalshBandBlock M k)
    (normalL normalR signsL signsR : Fin k → Bool) (run : ℤ) : LowRunFactors R M k :=
  lowRunRawFactors (walshGlobalOperand false good Γ Ξ left run)
    (walshGlobalOperand true good Γ Ξ right run) QL QR normalL normalR signsL signsR

/-- Inner kernel selected by one site, written as an integer-coefficient
basis evaluation over any commutative ring. -/
noncomputable def lowRunResidualPolynomial {R : Type*} [CommRing R] {M k : ℕ}
    (factors : LowRunFactors R M k) : R[X] :=
  ∑ a, ∑ b, C (factors.left a * factors.right b) *
    ∏ i : LowRunSite M,
      (X * C (alignedInnerKernel (lowRunPairNormal i a b) (lowRunPairOpposite i a b)) +
        C (alignedNormalForm none (lowRunPairNormal i a b) *
          alignedOppositeForm none (lowRunPairOpposite i a b)))

/-- The channel polynomial obtained by contracting the inner sites on
one operand only. -/
noncomputable def lowRunChannelPolynomial {R : Type*} [CommRing R] {M k : ℕ}
    (right : Bool) (operand : AlignedRawHalf M k → R)
    (channel : Finset (LowRunSite M)) : R[X] :=
  ∑ a, C (operand a) *
    ∏ i : LowRunSite M,
      if lowRunSwap i = right then
        alignedChannelNormal (decide (i ∈ channel)) (lowRunNormal i a)
      else
        alignedChannelOpposite (decide (i ∈ channel)) (lowRunOpposite i a)

private theorem lowRunSwap_false {P : Type*} (b : Bool) (a c : P) :
    (if b = false then a else c) = if b then c else a := by
  cases b <;> rfl

/-- For every degree below the cutoff, the actual signed-run coefficient
is a sum of products of separate left and right channel contractions. -/
theorem lowRunResidualPolynomial_coeff {R : Type*} [CommRing R] {M k : ℕ}
    (factors : LowRunFactors R M k) (degree cutoff : ℕ) (hd : degree < cutoff) :
    (lowRunResidualPolynomial factors).coeff degree =
      (∑ channel ∈ (Finset.univ : Finset (LowRunSite M)).powerset.filter
          (fun (s : Finset (LowRunSite M)) => s.card < cutoff),
        X^channel.card *
          (lowRunChannelPolynomial false factors.left channel *
           lowRunChannelPolynomial true factors.right channel)).coeff degree := by
  simpa [lowRunResidualPolynomial, lowRunPairNormal, lowRunPairOpposite, lowRunChannelPolynomial,
    lowRunSwap_false] using
    (alignedChannel_bilinearCoeff Finset.univ lowRunSwap factors.left factors.right
      lowRunNormal lowRunNormal lowRunOpposite lowRunOpposite degree cutoff hd)

/-- Write the readout in scalar coefficients without changing the
underlying coefficient ring or the cyclic modulus. -/
theorem lowRunResidualPolynomial_coeff_sum {R : Type*} [CommRing R] {M k : ℕ}
    (factors : LowRunFactors R M k) (degree cutoff : ℕ) (hd : degree < cutoff) :
    (lowRunResidualPolynomial factors).coeff degree =
      ∑ channel ∈ (Finset.univ : Finset (LowRunSite M)).powerset.filter
          (fun (s : Finset (LowRunSite M)) => s.card ≤ degree),
        ∑ i ∈ Finset.range (degree-channel.card+1),
          (lowRunChannelPolynomial false factors.left channel).coeff i *
            (lowRunChannelPolynomial true factors.right channel).coeff (degree-channel.card-i) := by
  rw [lowRunResidualPolynomial_coeff factors degree cutoff hd]
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow_mul']
  rw [Finset.sum_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro channel _
  by_cases h : channel.card ≤ degree
  · have hcut : channel.card < cutoff := lt_of_le_of_lt h hd
    rw [if_pos hcut, if_pos h, if_pos h, Polynomial.coeff_mul]
    exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (lowRunChannelPolynomial false factors.left channel).coeff i *
        (lowRunChannelPolynomial true factors.right channel).coeff j)
      (degree-channel.card)
  · simp [h]

private theorem lowRunCyclicCoeff_mul {q : ℕ} [NeZero q]
    (a b : AddMonoidAlgebra ℤ (ZMod q)) (ell : ZMod q) :
    (a*b).coeff ell = ∑ u : ZMod q, a.coeff u * b.coeff (ell-u) := by
  let pair : ZMod q ↪ ZMod q × ZMod q :=
    ⟨fun u => (u,ell-u), fun u v h => congrArg Prod.fst h⟩
  let pairs := Finset.univ.map pair
  have hp : ∀ p : ZMod q × ZMod q, p ∈ pairs ↔ p.1+p.2 = ell := by
    intro p
    constructor
    · intro h
      obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp h
      change u + (ell-u) = ell
      abel
    · intro h
      refine Finset.mem_map.mpr ⟨p.1,Finset.mem_univ _,?_⟩
      change (p.1,ell-p.1) = p
      refine Prod.ext rfl ?_
      change ell-p.1 = p.2
      exact (eq_sub_iff_add_eq.mpr (by simpa [add_comm] using h)).symm
  rw [AddMonoidAlgebra.coeff_mul_antidiag a b ell pairs (fun {p} => hp p)]
  exact Finset.sum_map Finset.univ pair _

/-- The cyclic coefficient of each low-run formal degree uses the full
length-q dot product of its two operand reads. -/
theorem lowRunResidualPolynomial_coeff_cyclic {q M k : ℕ} [NeZero q]
    (factors : LowRunFactors (AddMonoidAlgebra ℤ (ZMod q)) M k)
    (degree cutoff : ℕ) (hd : degree < cutoff) (ell : ZMod q) :
    ((lowRunResidualPolynomial factors).coeff degree).coeff ell =
      ∑ channel ∈ (Finset.univ : Finset (LowRunSite M)).powerset.filter
          (fun s : Finset (LowRunSite M) => s.card ≤ degree),
        ∑ i ∈ Finset.range (degree-channel.card+1),
          ∑ u : ZMod q,
            ((lowRunChannelPolynomial false factors.left channel).coeff i).coeff u *
              ((lowRunChannelPolynomial true factors.right channel).coeff (degree-channel.card-i)).coeff (ell-u) := by
  rw [lowRunResidualPolynomial_coeff_sum factors degree cutoff hd]
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, lowRunCyclicCoeff_mul]

/-- The alternating coefficient for one formal degree in the low part. -/
def lowRunResidualWeight (sites degree cutoff : ℕ) : ℤ :=
  (-1 : ℤ)^(cutoff-degree-1) * (sites-degree-1).choose (cutoff-degree-1)

/-- The alternating normalization applies over the cyclic coefficient
ring as well as over the integers. -/
theorem alignedResidualPolynomial_eval_ring {I R : Type*} [DecidableEq I] [CommRing R]
    (sites : Finset I) (cutoff : ℕ) (hcut : cutoff ≤ sites.card) (inner privateKernel : I → R) :
    (∑ u ∈ sites.powerset.filter (fun u => u.card < cutoff),
      (∏ i ∈ u, (inner i - privateKernel i)) * ∏ i ∈ sites \ u, privateKernel i) =
    ∑ d ∈ Finset.range cutoff, (lowRunResidualWeight sites.card d cutoff : R) *
      (∏ i ∈ sites, (X * C (inner i) + C (privateKernel i))).coeff d := by
  let small := sites.powerset.filter (fun u => u.card < cutoff)
  let tensor (s : Finset I) := (∏ i ∈ s, inner i) * ∏ i ∈ sites \ s, privateKernel i
  have hsum :
      (∑ u ∈ small, (∏ i ∈ u, (inner i - privateKernel i)) * ∏ i ∈ sites \ u, privateKernel i) =
        ∑ u ∈ small, ∑ s ∈ small,
          if s ⊆ u then (-1 : R)^(u.card-s.card) * tensor s else 0 := by
    apply Finset.sum_congr rfl
    intro u hu
    obtain ⟨hus,huc⟩ := Finset.mem_filter.mp hu
    have hus := Finset.mem_powerset.mp hus
    have hf : small.filter (· ⊆ u) = u.powerset := by
      ext s
      simp only [small, Finset.mem_powerset, Finset.mem_filter]
      exact ⟨fun h => h.2, fun hs => ⟨⟨hs.trans hus,(Finset.card_le_card hs).trans_lt huc⟩,hs⟩⟩
    rw [← Finset.sum_filter,hf]
    simp only [sub_eq_add_neg,Finset.prod_add,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro s hs
    have hsu := Finset.mem_powerset.mp hs
    have hd : Disjoint (sites \ u) (u \ s) :=
      Finset.disjoint_of_subset_right Finset.sdiff_subset disjoint_sdiff_self_left
    have hp : (∏ i ∈ u \ s, privateKernel i) * (∏ i ∈ sites \ u, privateKernel i) =
        ∏ i ∈ sites \ s, privateKernel i := by
      rw [mul_comm, ← Finset.prod_union hd, Finset.sdiff_union_sdiff_cancel hus hsu]
    rw [Finset.prod_neg,Finset.card_sdiff_of_subset hsu]
    unfold tensor
    rw [← hp]
    ring
  have hcoeff (s : Finset I) (hs : s ∈ small) :
      (∑ u ∈ small.filter (fun u => s ⊆ u), (-1 : R)^(u.card-s.card)) =
        (lowRunResidualWeight sites.card s.card cutoff : R) := by
    obtain ⟨hss,hsc⟩ := Finset.mem_filter.mp hs
    have hf : small.filter (fun u => s ⊆ u) =
        sites.powerset.filter (fun u => s ⊆ u ∧ u.card < cutoff) := by
      ext u
      simp only [small,Finset.mem_filter]
      tauto
    rw [hf]
    have hz := congrArg (Int.castRingHom R)
      (alignedResidual_coefficient sites s cutoff (Finset.mem_powerset.mp hss) hsc hcut)
    simpa only [map_sum,map_mul,map_pow,map_neg,map_one,Int.coe_castRingHom,
      lowRunResidualWeight, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] using hz
  have hfirst :
      (∑ u ∈ small, (∏ i ∈ u, (inner i - privateKernel i)) * ∏ i ∈ sites \ u, privateKernel i) =
        ∑ s ∈ small, (lowRunResidualWeight sites.card s.card cutoff : R) * tensor s := by
    rw [hsum,Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s hs
    rw [← Finset.sum_filter, ← Finset.sum_mul, hcoeff s hs]
  change (∑ u ∈ small, _) = _
  rw [hfirst]
  have hmap : ∀ s ∈ small, s.card ∈ Finset.range cutoff := fun _ hs =>
    Finset.mem_range.mpr (Finset.mem_filter.mp hs).2
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  apply Finset.sum_congr rfl
  intro d hd
  have hf : small.filter (fun s => s.card = d) = sites.powersetCard d := by
    ext s
    simp only [small,Finset.mem_filter,Finset.mem_powerset,Finset.mem_powersetCard]
    exact ⟨fun ⟨⟨hs,_⟩,he⟩ => ⟨hs,he⟩,
      fun ⟨hs,he⟩ => ⟨⟨hs,he ▸ Finset.mem_range.mp hd⟩,he⟩⟩
  rw [hf,alignedResidualPolynomial_coeff,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [(Finset.mem_powersetCard.mp hs).2]

open Classical in
/-- Partition the five-term leaves by the coordinates carrying a nonempty label.
The truncated tensor keeps precisely the leaves below the cutoff. -/
theorem alignedLowLeaf_sum {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]
    (x : I → Fin 4 → R) (y : I → Fin 3 → R) (cutoff : ℕ) :
    (∑ leaf : I → Option (Bool × Bool),
      if (Finset.univ.filter (fun i => leaf i ≠ none)).card < cutoff then
        ∏ i, alignedNormalForm (leaf i) (x i) * alignedOppositeForm (leaf i) (y i)
      else 0) =
    ∑ u ∈ (Finset.univ : Finset I).powerset.filter (fun u => u.card < cutoff),
      (∏ i ∈ u, (alignedInnerKernel (x i) (y i) -
        alignedNormalForm none (x i) * alignedOppositeForm none (y i))) *
      ∏ i ∈ Finset.univ \ u, alignedNormalForm none (x i) * alignedOppositeForm none (y i) := by
  let w (i : I) (label : Option (Bool × Bool)) :=
    alignedNormalForm label (x i) * alignedOppositeForm label (y i)
  let mask (leaf : I → Option (Bool × Bool)) := Finset.univ.filter fun i => leaf i ≠ none
  have hlocal (u : Finset I) (i : I) :
      (∑ label, if (label ≠ none ↔ i ∈ u) then w i label else 0) =
        if i ∈ u then alignedInnerKernel (x i) (y i) - w i none else w i none := by
    by_cases h : i ∈ u
    · simp only [h, iff_true, ite_true, ne_eq]
      rw [Fintype.sum_option]
      simp only [ite_false, not_true_eq_false, zero_add, Option.some_ne_none, not_false_eq_true, ite_true]
      have hfive := alignedFiveTerm (x i) (y i)
      change (∑ label, w i label) = _ at hfive
      rw [Fintype.sum_option] at hfive
      rw [← hfive, add_sub_cancel_left]
    · simp only [h, iff_false, not_not, ite_false]
      rw [Fintype.sum_option]
      simp
  have hmask (u : Finset I) :
      (∑ leaf : I → Option (Bool × Bool),
        if mask leaf = u then ∏ i, w i (leaf i) else 0) =
      ∏ i, if i ∈ u then alignedInnerKernel (x i) (y i) - w i none else w i none := by
    simp_rw [← hlocal]
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro leaf _
    have hiff : mask leaf = u ↔ ∀ i, (leaf i ≠ none ↔ i ∈ u) := by
      simp only [Finset.ext_iff, mask, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : mask leaf = u
    · simp only [h, ite_true, hiff.mp h]
    · rw [if_neg h]
      obtain ⟨i, hi⟩ := not_forall.mp (fun h' => h (hiff.mpr h'))
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  change (∑ leaf, if (mask leaf).card < cutoff then ∏ i, w i (leaf i) else 0) = _
  rw [← Finset.sum_filter]
  have hmap (leaf : I → Option (Bool × Bool))
      (h : leaf ∈ Finset.univ.filter (fun leaf => (mask leaf).card < cutoff)) :
      mask leaf ∈ (Finset.univ : Finset I).powerset.filter (fun u => u.card < cutoff) :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), (Finset.mem_filter.mp h).2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  apply Finset.sum_congr rfl
  intro u hu
  have hcut := (Finset.mem_filter.mp hu).2
  have hf : (Finset.univ.filter (fun leaf => (mask leaf).card < cutoff)).filter
      (fun leaf => mask leaf = u) = Finset.univ.filter (fun leaf => mask leaf = u) := by
    ext leaf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨And.right, fun h => ⟨h ▸ hcut, h⟩⟩
  rw [hf, Finset.sum_filter, hmask, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ u)]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sdiff_eq_filter, w]
  congr 1
  · apply Finset.prod_congr rfl
    intro i hi
    exact if_pos hi
  · apply Finset.prod_congr rfl
    intro i hi
    exact if_neg (Finset.mem_filter.mp hi).2

/-- The low contribution retaining fewer than the cutoff ordinary sites. -/
def lowRunNumerator {R : Type*} [CommRing R] {M k : ℕ}
    (factors : LowRunFactors R M k) (cutoff : ℕ) : R :=
  ∑ a, ∑ b, (factors.left a * factors.right b) *
    ∑ u ∈ (Finset.univ : Finset (LowRunSite M)).powerset.filter (fun u => u.card < cutoff),
      (∏ i ∈ u,
        (alignedInnerKernel (lowRunPairNormal i a b) (lowRunPairOpposite i a b) -
          alignedNormalForm none (lowRunPairNormal i a b) *
            alignedOppositeForm none (lowRunPairOpposite i a b))) *
      ∏ i ∈ Finset.univ \ u, alignedNormalForm none (lowRunPairNormal i a b) *
        alignedOppositeForm none (lowRunPairOpposite i a b)

open Classical in
/-- The low numerator is exactly the sum over the retained leaves of each
pair of signed-run words. -/
theorem lowRunNumerator_eq_leaf_sum {R : Type*} [CommRing R] {M k : ℕ}
    (factors : LowRunFactors R M k) (cutoff : ℕ) :
    lowRunNumerator factors cutoff =
      ∑ a, ∑ b, (factors.left a * factors.right b) *
        ∑ leaf : LowRunSite M → Option (Bool × Bool),
          if (Finset.univ.filter (fun i => leaf i ≠ none)).card < cutoff then
            ∏ i, alignedNormalForm (leaf i) (lowRunPairNormal i a b) *
              alignedOppositeForm (leaf i) (lowRunPairOpposite i a b)
          else 0 := by
  unfold lowRunNumerator
  simp_rw [alignedLowLeaf_sum]

/-- Read the low numerator using the anchored alternating weights. -/
theorem lowRunNumerator_eq {R : Type*} [CommRing R] {M k : ℕ}
    (factors : LowRunFactors R M k) (cutoff : ℕ)
    (hc : cutoff ≤ Fintype.card (LowRunSite M)) :
    lowRunNumerator factors cutoff =
      ∑ d ∈ Finset.range cutoff, (lowRunResidualWeight (Fintype.card (LowRunSite M)) d cutoff : R) *
        (lowRunResidualPolynomial factors).coeff d := by
  have hc' : cutoff ≤ (Finset.univ : Finset (LowRunSite M)).card := hc
  unfold lowRunNumerator lowRunResidualPolynomial
  simp_rw [alignedResidualPolynomial_eval_ring _ _ hc', Finset.mul_sum]
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range cutoff)]
  simp only [Finset.card_univ, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  ring

/-- Read an integer coefficient at the specified cyclic residue. -/
def lowRunCyclicObserve {q : ℕ} (residue : ZMod q) :
    AddMonoidAlgebra ℤ (ZMod q) →+ ℤ where
  toFun x := x.coeff residue
  map_zero' := rfl
  map_add' x y := by simp

/-- The observation supplied to the integer selector for one formal
degree and one cyclic residue. -/
noncomputable def lowRunChannelObserve {q : ℕ} (degree : ℕ) (residue : ZMod q) :
    (AddMonoidAlgebra ℤ (ZMod q))[X] →+ ℤ where
  toFun x := (x.coeff degree).coeff residue
  map_zero' := by simp
  map_add' x y := by simp

/-- One channel only needs the degrees below cutoff minus its own degree
shift, at each cyclic residue. -/
theorem lowRunChannelObservation_card (q cutoff channelSize : ℕ) [NeZero q] :
    Fintype.card (Fin (cutoff-channelSize) × ZMod q) = (cutoff-channelSize)*q := by
  simp [ZMod.card]

/-- The channels surviving the low cutoff, before selecting degrees. -/
def lowRunChannels (M cutoff : ℕ) : Finset (Finset (LowRunSite M)) :=
  (Finset.univ : Finset (LowRunSite M)).powerset.filter (fun s => s.card < cutoff)

theorem lowRunChannels_card (M cutoff : ℕ) :
    (lowRunChannels M cutoff).card =
      ∑ s ∈ Finset.range cutoff, (2*M).choose s := by
  have hm : Set.MapsTo Finset.card (lowRunChannels M cutoff : Set (Finset (LowRunSite M)))
      (Finset.range cutoff : Set ℕ) := fun u hu =>
    Finset.mem_range.mpr (Finset.mem_filter.mp hu).2
  rw [Finset.card_eq_sum_card_fiberwise hm]
  apply Finset.sum_congr rfl
  intro s hs
  have hf : (lowRunChannels M cutoff).filter (fun u => u.card = s) =
      (Finset.univ : Finset (LowRunSite M)).powersetCard s := by
    ext u
    simp only [lowRunChannels, Finset.powersetCard_eq_filter, Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ Finset.mem_range.mp hs⟩, h.2⟩⟩
  rw [hf, Finset.card_powersetCard, Finset.card_univ]
  simp [two_mul]

/-- A positive cutoff has an explicit finite entropy bound on its
channel count. A zero cutoff has an empty channel set. -/
theorem lowRunChannels_entropy_upper (M cutoff : ℕ) (ht : 0 < cutoff)
    (hhalf : cutoff - 1 ≤ M) :
    ((lowRunChannels M cutoff).card : ℝ) ≤
      (cutoff : ℝ) * Real.exp (APSP.PriceCertificate.selectionEntropy (2*M) (cutoff-1)) := by
  have he : (lowRunChannels M cutoff).card =
      APSP.PriceCertificate.binaryBallVolume (2*M) (cutoff-1) := by
    rw [lowRunChannels_card, APSP.PriceCertificate.binaryBallVolume_eq_sum_choose]
    rw [show cutoff-1+1 = cutoff by omega]
  rw [he]
  have h := APSP.PriceCertificate.binaryBallVolume_entropy_upper (2*M) (cutoff-1) (by omega)
  have hc : ((cutoff-1 : ℕ) : ℝ)+1 = (cutoff : ℝ) := by
    exact_mod_cast (show cutoff-1+1 = cutoff by omega)
  rw [hc] at h
  exact h

/-- Bound the cost of evaluating the entire observation schedule, given
a uniform cost bound for one integer observation of one channel. -/
theorem lowRunObservationWork_le (M cutoff q bound : ℕ) [NeZero q]
    (cost : Finset (LowRunSite M) → ℕ → ZMod q → ℕ)
    (hcost : ∀ s ∈ lowRunChannels M cutoff, ∀ d < cutoff-s.card, ∀ u, cost s d u ≤ bound) :
    (∑ s ∈ lowRunChannels M cutoff, ∑ d ∈ Finset.range (cutoff-s.card),
        ∑ u : ZMod q, cost s d u) ≤
      (∑ s ∈ Finset.range cutoff, (2*M).choose s) * (cutoff*q*bound) := by
  rw [← lowRunChannels_card]
  calc
    _ ≤ ∑ s ∈ lowRunChannels M cutoff, ∑ _d ∈ Finset.range (cutoff-s.card),
        ∑ _u : ZMod q, bound := by
      exact Finset.sum_le_sum fun s hs => Finset.sum_le_sum fun d hd =>
        Finset.sum_le_sum fun u _ => hcost s hs d (Finset.mem_range.mp hd) u
    _ ≤ ∑ _s ∈ lowRunChannels M cutoff, cutoff*q*bound := by
      apply Finset.sum_le_sum
      intro s _
      simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Finset.card_range]
      exact (Nat.mul_le_mul_right (q*bound) (Nat.sub_le cutoff s.card)).trans_eq (by ac_rfl)
    _ = _ := by simp

/-- Count the products in the cyclic dot products for one reconstructed
output coefficient. There is one extra weight multiplication per degree. -/
theorem lowRunReconstructionProducts_le (M cutoff q : ℕ) :
    (∑ d ∈ Finset.range cutoff,
      ((∑ s ∈ (Finset.univ : Finset (LowRunSite M)).powerset.filter (fun s => s.card ≤ d),
        (d-s.card+1)*q) + 1)) ≤
      cutoff * ((∑ s ∈ Finset.range cutoff, (2*M).choose s) * (cutoff*q) + 1) := by
  rw [← lowRunChannels_card]
  calc
    _ ≤ ∑ _d ∈ Finset.range cutoff, ((lowRunChannels M cutoff).card * (cutoff*q) + 1) := by
      apply Finset.sum_le_sum
      intro d hd
      apply Nat.add_le_add_right
      have hsub : (Finset.univ : Finset (LowRunSite M)).powerset.filter (fun s => s.card ≤ d) ⊆
          lowRunChannels M cutoff := by
        intro s hs
        obtain ⟨hs, hs'⟩ := Finset.mem_filter.mp hs
        exact Finset.mem_filter.mpr ⟨hs, hs'.trans_lt (Finset.mem_range.mp hd)⟩
      calc
        _ ≤ ∑ _s ∈ (Finset.univ : Finset (LowRunSite M)).powerset.filter (fun s => s.card ≤ d),
            cutoff*q := by
          apply Finset.sum_le_sum
          intro s _
          exact Nat.mul_le_mul_right q (by have := Finset.mem_range.mp hd; omega)
        _ ≤ _ := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          exact Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
    _ = _ := by simp

/-- Entropy charge for all integer selector calls for one operand,
with a common nonnegative scalar work bound per call. -/
theorem lowRunObservationWork_entropy_le (M cutoff q bound : ℕ) [NeZero q]
    (ht : 0 < cutoff) (hhalf : cutoff-1 ≤ M)
    (cost : Finset (LowRunSite M) → ℕ → ZMod q → ℕ)
    (hcost : ∀ s ∈ lowRunChannels M cutoff, ∀ d < cutoff-s.card, ∀ u, cost s d u ≤ bound) :
    ((∑ s ∈ lowRunChannels M cutoff, ∑ d ∈ Finset.range (cutoff-s.card),
        ∑ u : ZMod q, cost s d u : ℕ) : ℝ) ≤
      ((cutoff : ℝ) * Real.exp (APSP.PriceCertificate.selectionEntropy (2*M) (cutoff-1))) *
        ((cutoff : ℝ)*q*bound) := by
  have h := lowRunObservationWork_le M cutoff q bound cost hcost
  rw [← lowRunChannels_card] at h
  have h' : ((∑ s ∈ lowRunChannels M cutoff, ∑ d ∈ Finset.range (cutoff-s.card),
      ∑ u : ZMod q, cost s d u : ℕ) : ℝ) ≤
      ((lowRunChannels M cutoff).card : ℝ) * ((cutoff : ℝ)*q*bound) := by
    exact_mod_cast h
  exact h'.trans (mul_le_mul_of_nonneg_right (lowRunChannels_entropy_upper M cutoff ht hhalf)
    (by positivity))

/-- Reconstruct a selected cyclic coefficient of the low numerator from
the scheduled channel reads. Reads outside the schedule are irrelevant. -/
theorem lowRunNumerator_reconstruct {q M k : ℕ} [NeZero q]
    (factors : LowRunFactors (AddMonoidAlgebra ℤ (ZMod q)) M k)
    (cutoff : ℕ) (hc : cutoff ≤ Fintype.card (LowRunSite M)) (ell : ZMod q)
    (readL readR : Finset (LowRunSite M) → ℕ → ZMod q → ℤ)
    (hL : ∀ channel i u, i < cutoff-channel.card →
      readL channel i u = lowRunChannelObserve i u (lowRunChannelPolynomial false factors.left channel))
    (hR : ∀ channel i u, i < cutoff-channel.card →
      readR channel i u = lowRunChannelObserve i u (lowRunChannelPolynomial true factors.right channel)) :
    (lowRunNumerator factors cutoff).coeff ell =
      ∑ d ∈ Finset.range cutoff, lowRunResidualWeight (Fintype.card (LowRunSite M)) d cutoff *
        ∑ channel ∈ (Finset.univ : Finset (LowRunSite M)).powerset.filter
            (fun s : Finset (LowRunSite M) => s.card ≤ d),
          ∑ i ∈ Finset.range (d-channel.card+1), ∑ u : ZMod q,
            readL channel i u * readR channel (d-channel.card-i) (ell-u) := by
  rw [lowRunNumerator_eq factors cutoff hc]
  change lowRunCyclicObserve ell _ = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro d hd
  rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul, Int.cast_id]
  change lowRunResidualWeight _ d cutoff * ((lowRunResidualPolynomial factors).coeff d).coeff ell = _
  rw [lowRunResidualPolynomial_coeff_cyclic factors d cutoff (Finset.mem_range.mp hd) ell]
  congr 1
  apply Finset.sum_congr rfl
  intro channel hchannel
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro u _
  have hcard := (Finset.mem_filter.mp hchannel).2
  have hi' := Finset.mem_range.mp hi
  have hd' := Finset.mem_range.mp hd
  rw [hL _ _ _ (by omega), hR _ _ _ (by omega)]
  rfl

/-- The complementary contraction keeps leaves at or above the cutoff.
The count excludes the fixed outer coordinates of the locator. -/
noncomputable def highRunNumerator {R : Type*} [CommRing R] {M k : ℕ}
    (factors : LowRunFactors R M k) (cutoff : ℕ) : R :=
  ∑ a, ∑ b, (factors.left a * factors.right b) *
    ∑ leaf : LowRunSite M → Option (Bool × Bool),
      if cutoff ≤ (Finset.univ.filter (fun i => leaf i ≠ none)).card then
        ∏ i, alignedNormalForm (leaf i) (lowRunPairNormal i a b) *
          alignedOppositeForm (leaf i) (lowRunPairOpposite i a b)
      else 0

/-- The cutoff partitions the signed-run contraction exactly, including
at zero and at cutoffs larger than the number of inner sites. -/
theorem lowHighRunNumerator_sum {R : Type*} [CommRing R] {M k : ℕ}
    (factors : LowRunFactors R M k) (cutoff : ℕ) :
    lowRunNumerator factors cutoff + highRunNumerator factors cutoff =
      ∑ a, ∑ b, (factors.left a * factors.right b) *
        ∏ i, alignedInnerKernel (lowRunPairNormal i a b) (lowRunPairOpposite i a b) := by
  rw [lowRunNumerator_eq_leaf_sum, highRunNumerator, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  rw [← mul_add, ← Finset.sum_add_distrib, ← alignedFiveTerm_tensor]
  congr 1
  apply Finset.sum_congr rfl
  intro leaf _
  by_cases h : (Finset.univ.filter (fun i => leaf i ≠ none)).card < cutoff
  · simp [h, Nat.not_le_of_lt h]
  · simp [h, Nat.le_of_not_gt h]

open Classical in
/-- A wrong private-position pattern can contribute to both truncated
sums even when its full inner kernel is zero. Thus changing the mask on
one half of the low/high split requires its own cancellation argument. -/
theorem lowHighRunNumerator_cancellation_example :
    ∃ f : LowRunFactors ℤ 1 1, lowRunNumerator f 1 = -4 ∧ highRunNumerator f 1 = 4 := by
  let a : AlignedRawHalf 1 1 := (Sum.elim (fun _ => 0) (fun _ => 3), fun _ => 0)
  let b : AlignedRawHalf 1 1 := (Sum.elim (fun _ => 2) (fun _ => 0), fun _ => 0)
  let f : LowRunFactors ℤ 1 1 :=
    ⟨fun u => if u = a then 1 else 0, fun v => if v = b then 1 else 0⟩
  have hOnlyEmpty : ((Finset.univ : Finset (LowRunSite 1)).powerset.filter
      (fun u => u.card < 1)) = {∅} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Finset.mem_singleton]
    rw [Nat.lt_one_iff,Finset.card_eq_zero]
  have hLow : lowRunNumerator f 1 = -4 := by
    unfold lowRunNumerator
    simp_rw [hOnlyEmpty]
    simp [f, Fintype.prod_sum_type, Fin.prod_univ_one, lowRunPairNormal,
      lowRunPairOpposite, lowRunNormal, lowRunOpposite, lowRunSwap, alignedNormalForm,
      alignedOppositeForm, a, b]
    <;> norm_num
  have hTotal : lowRunNumerator f 1 + highRunNumerator f 1 = 0 := by
    rw [lowHighRunNumerator_sum]
    simp [f, Fintype.prod_sum_type, Fin.prod_univ_one, lowRunPairNormal,
      lowRunPairOpposite, lowRunNormal, lowRunOpposite, lowRunSwap, alignedInnerKernel, a, b]
  exact ⟨f,hLow,by omega⟩

private theorem lowRunInner_delta {R : Type*} [CommRing R] (a : Fin 4) (b : Fin 3) :
    alignedInnerKernel (fun i => if i = a then (1 : R) else 0)
      (fun i => if i = b then 1 else 0) = (alignedInnerCoefficient a b : R) := by
  fin_cases a <;> fin_cases b <;> norm_num [alignedInnerKernel, alignedInnerCoefficient]

private theorem lowRunOuter_delta {R : Type*} [CommRing R] (label : Bool × Bool)
    (a : Fin 4) (b : Fin 3) :
    alignedNormalForm (some label) (fun i => if i = a then (1 : R) else 0) *
      alignedOppositeForm (some label) (fun i => if i = b then 1 else 0) =
        (alignedOuterCoefficient label a b : R) := by
  obtain ⟨p,q⟩ := label
  cases p <;> cases q <;> fin_cases a <;> fin_cases b <;>
    norm_num [alignedNormalForm, alignedOppositeForm, alignedOuterCoefficient]

/-- Splitting an arbitrary raw run into its low numerator and high leaves
preserves its full contraction. Raw operands can already include crops and
translation routing. -/
theorem lowHighRawRun_sum {R : Type*} [CommRing R] {M k : ℕ}
    (left right : (Fin (M+k) → Fin 4) → (Fin (M+k) → Fin 3) → R)
    (QL QR : WalshBandBlock M k) (normalL normalR signsL signsR : Fin k → Bool)
    (cutoff : ℕ) :
    let f := lowRunRawFactors left right QL QR normalL normalR signsL signsR
    let eL := (APSP.PriceCertificate.binaryLocatorIndex M k QL).symm
    let eR := (APSP.PriceCertificate.binaryLocatorIndex M k QR).symm
    lowRunNumerator f cutoff + highRunNumerator f cutoff =
      ∑ l : AlignedRawHalf M k, ∑ r : AlignedRawHalf M k,
        (↑(walshHalfKernel normalL signsL l * walshHalfKernel normalR signsR r) : R) *
          (left (l.1 ∘ eL) (r.2 ∘ eR) * right (r.1 ∘ eR) (l.2 ∘ eL)) := by
  dsimp only
  rw [lowHighRunNumerator_sum]
  let swapOpp (p : AlignedRawHalf M k × AlignedRawHalf M k) :=
    ((p.1.1,p.2.2),(p.2.1,p.1.2))
  let e : (AlignedRawHalf M k × AlignedRawHalf M k) ≃
      (AlignedRawHalf M k × AlignedRawHalf M k) :=
    ⟨swapOpp, swapOpp, fun _ => rfl, fun _ => rfl⟩
  simp_rw [← Fintype.sum_prod_type']
  apply Fintype.sum_equiv e
  rintro ⟨a,b⟩
  dsimp only [e, Equiv.coe_fn_mk, swapOpp]
  simp only [lowRunRawFactors, Fintype.prod_sum_type,
    lowRunPairNormal, lowRunPairOpposite, lowRunSwap, Sum.elim_inl, Sum.elim_inr,
    Bool.false_eq_true, ite_false, ite_true]
  simp only [walshHalfKernel, Int.cast_mul, Int.cast_prod, lowRunOuterNormal, lowRunOuterOpposite]
  have hInnerL (i : Fin M) :
      alignedInnerKernel (lowRunNormal (.inl i) a) (lowRunOpposite (.inl i) b) =
        (alignedInnerCoefficient (a.1 (.inl i)) (b.2 (.inl i)) : R) :=
    lowRunInner_delta _ _
  have hInnerR (i : Fin M) :
      alignedInnerKernel (lowRunNormal (.inr i) b) (lowRunOpposite (.inr i) a) =
        (alignedInnerCoefficient (b.1 (.inl i)) (a.2 (.inl i)) : R) :=
    lowRunInner_delta _ _
  simp_rw [hInnerL, hInnerR]
  have hout (n s : Fin k → Bool) (u : Fin M ⊕ Fin k → Fin 4) (v : Fin M ⊕ Fin k → Fin 3) :
      (∏ j, (alignedOuterCoefficient (n j,s j) (u (.inr j)) (v (.inr j)) : R)) =
      (∏ j, alignedNormalForm (some (n j,s j)) (fun i => if i = u (.inr j) then 1 else 0)) *
      ∏ j, alignedOppositeForm (some (n j,s j)) (fun i => if i = v (.inr j) then 1 else 0) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun j _ => (lowRunOuter_delta _ _ _).symm)
  rw [hout, hout]
  ac_rfl

set_option maxHeartbeats 500000 in
open Classical in
/-- The high numerator of the signed-run split equals the cutoff dictionary
sum on the same raw operands. -/
theorem highRunNumerator_eq_dictionary {R : Type} [CommRing R] {M k : ℕ}
    (left right : WalshOperandWords (M+k) → R) (QL QR : WalshBandBlock M k)
    (normalL normalR signsL signsR : Fin k → Bool) (cutoff : ℕ) :
    let query := Sum.elim (highWalshQueryHalf QL normalL signsL)
      (highWalshQueryHalf QR normalR signsR)
    highRunNumerator
      (lowRunRawFactors (fun a b => left (a,b)) (fun a b => right (a,b))
        QL QR normalL normalR signsL signsR) cutoff =
    ∑ word, if AlignedDescends query word ∧
        cutoff ≤ (Finset.univ.filter (fun i => query i = none ∧ word i ≠ none)).card then
      highWalshLeftDictionary left word * highWalshRightDictionary right word else 0 := by
  dsimp only
  rw [highWalshDictionary_local_sum left right QL QR normalL normalR signsL signsR cutoff]
  unfold highRunNumerator
  let eL := APSP.PriceCertificate.binaryLocatorIndex M k QL
  let eR := APSP.PriceCertificate.binaryLocatorIndex M k QR
  let pack (n o : Fin M ⊕ Fin k ≃ Fin (M+k)) :
      AlignedRawHalf M k ≃ WalshOperandWords (M+k) :=
    Equiv.prodCongr (n.arrowCongr (Equiv.refl (Fin 4))) (o.arrowCongr (Equiv.refl (Fin 3)))
  simp_rw [← Fintype.sum_prod_type']
  apply Fintype.sum_equiv (Equiv.prodCongr (pack eL eR) (pack eR eL))
  rintro ⟨a,b⟩
  have hpack (w : AlignedRawHalf M k) (n o : Fin M ⊕ Fin k ≃ Fin (M+k)) :
      pack n o w = (w.1 ∘ n.symm, w.2 ∘ o.symm) := rfl
  have hLL (i : Fin M) : highWalshSiteEquiv QL QR (.inl (.inl i)) = .inl (eL (.inl i)) := rfl
  have hLR (i : Fin M) : highWalshSiteEquiv QL QR (.inl (.inr i)) = .inr (eR (.inl i)) := rfl
  have hRL (i : Fin k) : highWalshSiteEquiv QL QR (.inr (.inl i)) = .inl (eL (.inr i)) := rfl
  have hRR (i : Fin k) : highWalshSiteEquiv QL QR (.inr (.inr i)) = .inr (eR (.inr i)) := rfl
  simp only [Equiv.prodCongr_apply, Prod.map_apply, hpack, lowRunRawFactors, Fintype.prod_sum_type]
  simp only [hLL,hLR,hRL,hRR, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr,
    lowRunOuterNormal, lowRunOuterOpposite, highNormalWeight, highOppositeWeight]
  simp only [lowRunPairNormal, lowRunPairOpposite, lowRunSwap, Sum.elim_inl, Sum.elim_inr,
    Bool.false_eq_true, ite_false, ite_true]
  simp only [Finset.prod_mul_distrib, eL, eR]
  ac_rfl

open Classical in
/-- An additive observation of a high numerator can be taken separately
at each leaf, even when the table orders the sites differently. -/
theorem highRunNumerator_observe_reindex {I R : Type} [Fintype I] [DecidableEq I]
    [CommRing R] {M k : ℕ} (position : (Fin (M+k) ⊕ Fin (M+k)) ≃ I)
    (left right : WalshOperandWords (M+k) → R) (QL QR : WalshBandBlock M k)
    (normalL normalR signsL signsR : Fin k → Bool) (cutoff : ℕ) (observe : R →+ ℤ) :
    let q := Sum.elim (highWalshQueryHalf QL normalL signsL) (highWalshQueryHalf QR normalR signsR)
    let query := q ∘ position.symm
    observe (highRunNumerator
      (lowRunRawFactors (fun a b => left (a,b)) (fun a b => right (a,b))
        QL QR normalL normalR signsL signsR) cutoff) =
    ∑ word : I → Option (Bool × Bool),
      if AlignedDescends query word then
        if cutoff ≤ (Finset.univ.filter (fun i => query i = none ∧ word i ≠ none)).card then
          observe (highWalshLeftDictionary left (word ∘ position) *
            highWalshRightDictionary right (word ∘ position)) else 0
      else 0 := by
  dsimp only
  rw [highRunNumerator_eq_dictionary, map_sum]
  apply Fintype.sum_equiv (position.arrowCongr (Equiv.refl (Option (Bool × Bool))))
  intro word
  let q := Sum.elim (highWalshQueryHalf QL normalL signsL)
    (highWalshQueryHalf QR normalR signsR)
  have hdesc : AlignedDescends q word ↔
      AlignedDescends (q ∘ position.symm) (word ∘ position.symm) := by
    simpa only [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] using
      (highWalsh_descends_reindex position (q ∘ position.symm) (word ∘ position.symm))
  have hcard :
      (Finset.univ.filter (fun i => q i = none ∧ word i ≠ none)).card =
      (Finset.univ.filter (fun i => q (position.symm i) = none ∧ word (position.symm i) ≠ none)).card := by
    have hm :
        (Finset.univ.filter (fun i => q i = none ∧ word i ≠ none)).map position.toEmbedding =
        Finset.univ.filter (fun i => q (position.symm i) = none ∧ word (position.symm i) ≠ none) := by
      ext i
      obtain ⟨i,rfl⟩ := position.surjective i
      simp
    rw [← hm, Finset.card_map]
  have hcomp : (word ∘ position.symm) ∘ position = word := by
    funext i
    simp
  change observe (if AlignedDescends q word ∧
    cutoff ≤ (Finset.univ.filter (fun i => q i = none ∧ word i ≠ none)).card then
      highWalshLeftDictionary left word * highWalshRightDictionary right word else 0) =
    if AlignedDescends (q ∘ position.symm) (word ∘ position.symm) then
      if cutoff ≤ (Finset.univ.filter
        (fun i => q (position.symm i) = none ∧ word (position.symm i) ≠ none)).card then
        observe (highWalshLeftDictionary left ((word ∘ position.symm) ∘ position) *
          highWalshRightDictionary right ((word ∘ position.symm) ∘ position)) else 0
    else 0
  rw [hcomp]
  by_cases hd : AlignedDescends q word
  · have hg := hdesc.mp hd
    by_cases ht : cutoff ≤ (Finset.univ.filter (fun i => q i = none ∧ word i ≠ none)).card
    · have htg : cutoff ≤ (Finset.univ.filter
          (fun i => q (position.symm i) = none ∧ word (position.symm i) ≠ none)).card := hcard ▸ ht
      simp [hd, hg, ht, htg]
    · have htg : ¬cutoff ≤ (Finset.univ.filter
          (fun i => q (position.symm i) = none ∧ word (position.symm i) ≠ none)).card := hcard ▸ ht
      simp [hd, hg, ht, htg]
  · simp [hd, mt hdesc.mpr hd]

open Classical in
/-- The shared table reads the selected cyclic coefficient of the high
numerator, multiplied by the factorial of the query's private-site count. -/
theorem highRunNumerator_redistributed_coeff {I G : Type} [Fintype I] [LinearOrder I]
    {M k q : ℕ} [NeZero q] (position : (Fin (M+k) ⊕ Fin (M+k)) ≃ I)
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (QL QR : WalshBandBlock M k) (normalL normalR signsL signsR : Fin k → Bool)
    (a t : ℕ) (hat : a ≤ t)
    (left right : WalshOperandWords (M+k) → AddMonoidAlgebra ℤ (ZMod q)) (ell : ZMod q)
    (hc :
      let query := Sum.elim (highWalshQueryHalf QL normalL signsL)
        (highWalshQueryHalf QR normalR signsR) ∘ position.symm
      ∀ key : AlignedHighBoxKey (alignedBasePrivateSites query) a,
        AlignedBaseWithinCaps sites cap
          ((alignedDescendantEquiv query).symm ((alignedTargetOrderEquiv a).symm key).val).val) :
    let query := Sum.elim (highWalshQueryHalf QL normalL signsL)
      (highWalshQueryHalf QR normalR signsR) ∘ position.symm
    let value := fun leaf : I → Option (Bool × Bool) =>
      (highWalshLeftDictionary left (leaf ∘ position) *
        highWalshRightDictionary right (leaf ∘ position)).coeff ell
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let H := Fintype.card (alignedBasePrivateSites query)
    let seed := alignedSharedRedistributionSeed H (ordinaryLeafSites query).card a t value
    let table := alignedCappedZetaTable sites cap seed
    (∑ key : AlignedHighBoxKey (alignedBasePrivateSites query) a,
      let base := (alignedDescendantEquiv query).symm ((alignedTargetOrderEquiv a).symm key).val
      table.get (ranking ⟨base.val, hc key⟩)) =
      (H.factorial : ℤ) *
        (highRunNumerator (lowRunRawFactors (fun u v => left (u,v)) (fun u v => right (u,v))
          QL QR normalL normalR signsL signsR) t).coeff ell := by
  dsimp only
  let observe : AddMonoidAlgebra ℤ (ZMod q) →+ ℤ :=
    { toFun := fun x => x.coeff ell, map_zero' := rfl, map_add' := fun _ _ => rfl }
  refine (highWalshDictionary_redistribution_global position sites cap _ a t hat left right
    (fun x => x.coeff ell) hc).trans ?_
  congr 1
  exact (highRunNumerator_observe_reindex position left right QL QR normalL normalR signsL signsR
    t observe).symm

open Classical in
/-- Recover the full signed scalar run from its low numerator and the
factorial-scaled high table. This is the period-one normalization used
before summing runs and dividing out the Walsh scale. -/
theorem scalarRun_redistributed_split {I G : Type} [Fintype I] [LinearOrder I]
    {M k : ℕ} (position : (Fin (M+k) ⊕ Fin (M+k)) ≃ I)
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (QL QR : WalshBandBlock M k) (normalL normalR signsL signsR : Fin k → Bool)
    (a t : ℕ) (hat : a ≤ t)
    (left right : WalshOperandWords (M+k) → ℤ)
    (hc :
      let query := Sum.elim (highWalshQueryHalf QL normalL signsL)
        (highWalshQueryHalf QR normalR signsR) ∘ position.symm
      ∀ key : AlignedHighBoxKey (alignedBasePrivateSites query) a,
        AlignedBaseWithinCaps sites cap
          ((alignedDescendantEquiv query).symm ((alignedTargetOrderEquiv a).symm key).val).val) :
    let query := Sum.elim (highWalshQueryHalf QL normalL signsL)
      (highWalshQueryHalf QR normalR signsR) ∘ position.symm
    let value := fun leaf : I → Option (Bool × Bool) =>
      highWalshLeftDictionary left (leaf ∘ position) *
        highWalshRightDictionary right (leaf ∘ position)
    let rank := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let H := Fintype.card (alignedBasePrivateSites query)
    let seed := alignedSharedRedistributionSeed H (ordinaryLeafSites query).card a t value
    let table := alignedCappedZetaTable sites cap seed
    let factors := lowRunRawFactors (fun u v => left (u,v)) (fun u v => right (u,v))
      QL QR normalL normalR signsL signsR
    lowRunNumerator factors t +
      (∑ key : AlignedHighBoxKey (alignedBasePrivateSites query) a,
        let base := (alignedDescendantEquiv query).symm ((alignedTargetOrderEquiv a).symm key).val
        table.get (rank ⟨base.val, hc key⟩)) / (H.factorial : ℤ) =
      ∑ l : AlignedRawHalf M k, ∑ r : AlignedRawHalf M k,
        (walshHalfKernel normalL signsL l * walshHalfKernel normalR signsR r) *
          (left (l.1 ∘ (binaryLocatorIndex M k QL).symm, r.2 ∘ (binaryLocatorIndex M k QR).symm) *
           right (r.1 ∘ (binaryLocatorIndex M k QR).symm, l.2 ∘ (binaryLocatorIndex M k QL).symm)) := by
  intro query value rank H seed table factors
  have high := highWalshDictionary_redistribution_global position sites cap query a t hat
    left right id hc
  have observation := highRunNumerator_observe_reindex position left right QL QR
    normalL normalR signsL signsR t (AddMonoidHom.id ℤ)
  change highRunNumerator factors t =
    ∑ word : I → Option (Bool × Bool), if AlignedDescends query word then
      if t ≤ (Finset.univ.filter (fun i => query i = none ∧ word i ≠ none)).card then
        value word else 0 else 0 at observation
  simp only [id_eq] at high
  change _ = (H.factorial : ℤ) * _ at high
  rw [← observation] at high
  rw [high, Int.mul_ediv_cancel_left _ (by exact_mod_cast (Nat.factorial_ne_zero H))]
  exact lowHighRawRun_sum (fun u v => left (u,v)) (fun u v => right (u,v))
    QL QR normalL normalR signsL signsR t

open Classical in
/-- The batched owner selectors recover the requested high cyclic coefficient
for every row and job with the exact factorial scaling. -/
theorem ownerHighRunBatch_correct {I G : Type} [Fintype I] [LinearOrder I]
    {M k q groups rows jobs : ℕ} [NeZero q]
    (position : (Fin (M+k) ⊕ Fin (M+k)) ≃ I)
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (QL QR : Fin rows → WalshBandBlock M k) (normalL normalR signsL signsR : Fin rows → Fin k → Bool)
    (H baseline a t : ℕ) (hat : a ≤ t)
    (query : Fin rows → I → Option (Bool × Bool))
    (hquery : ∀ u, query u = Sum.elim (highWalshQueryHalf (QL u) (normalL u) (signsL u))
      (highWalshQueryHalf (QR u) (normalR u) (signsR u)) ∘ position.symm)
    (hH : ∀ u, Fintype.card (alignedBasePrivateSites (query u)) = H)
    (hBaseline : ∀ u, (ordinaryLeafSites (query u)).card = baseline)
    (hc : ∀ u (anchor : AlignedHighBoxKey (alignedBasePrivateSites (query u)) a),
      AlignedBaseWithinCaps sites cap
        ((alignedDescendantEquiv (query u)).symm ((alignedTargetOrderEquiv a).symm anchor).val).val)
    (bases : Fin groups → ℕ) (route : Fin rows → Finset (Fin groups))
    (tag : Fin rows → Fin q)
    (run : ∀ g m, Matrix (Fin m) (Fin (bases g)) ℤ →
      Matrix (Fin (bases g)) (Fin jobs) ℤ → Matrix (Fin m) (Fin jobs) ℤ)
    (hrun : ∀ g m (D : Matrix (Fin m) (Fin (bases g)) ℤ)
      (E : Matrix (Fin (bases g)) (Fin jobs) ℤ), run g m D E = D*E)
    (select : Fin rows → ∀ g, Fin (bases g) → Bool)
    (copies : Fin groups → List {base // AlignedBaseWithinCaps sites cap base})
    (hn : ∀ g, (copies g).Nodup) (key : ∀ g, {base // AlignedBaseWithinCaps sites cap base} → Fin (bases g))
    (left right : Fin jobs → WalshOperandWords (M+k) → AddMonoidAlgebra ℤ (ZMod q))
    (owner : Fin rows → {base // AlignedBaseWithinCaps sites cap base} → Fin groups)
    (hcopy : ∀ u b, b ∈ Set.range (alignedAnchorCappedBase sites cap (query u) a (hc u)) →
      b ∈ copies (owner u b))
    (hselect : ∀ u g b, b ∈ copies g → (select u g (key g b) = true ↔
      b ∈ Set.range (alignedAnchorCappedBase sites cap (query u) a (hc u)) ∧ owner u b = g))
    (hroute : ∀ u g b, select u g b = true → g ∈ route u)
    (u : Fin rows) (j : Fin jobs) :
    let raw := fun (c : Fin q) j (leaf : I → Option (Bool × Bool)) =>
      (highWalshLeftDictionary (left j) (leaf ∘ position) *
        highWalshRightDictionary (right j) (leaf ∘ position)).coeff (ZMod.finEquiv q c)
    let rank := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let tables := fun c j => alignedCappedZetaTable sites cap
      (alignedSharedRedistributionSeed H baseline a t (raw c j))
    let columns := compressedCoefficientMatrices bases copies key
      (fun x c j => (tables c j).get (rank x))
    ownerCoefficientBatchesIndexed bases route tag run select columns u j =
      (H.factorial : ℤ) *
        (highRunNumerator (lowRunRawFactors (fun a b => left j (a,b)) (fun a b => right j (a,b))
          (QL u) (QR u) (normalL u) (normalR u) (signsL u) (signsR u)) t).coeff
            (ZMod.finEquiv q (tag u)) := by
  dsimp only
  refine (ownerRedistributionBatch_correct sites cap query H baseline a t hat hH hBaseline hc
    bases route tag run hrun select copies hn key
    (fun c j leaf => (highWalshLeftDictionary (left j) (leaf ∘ position) *
      highWalshRightDictionary (right j) (leaf ∘ position)).coeff (ZMod.finEquiv q c))
    owner hcopy hselect hroute u j).trans ?_
  congr 1
  let observe : AddMonoidAlgebra ℤ (ZMod q) →+ ℤ :=
    { toFun := fun x => x.coeff (ZMod.finEquiv q (tag u)), map_zero' := rfl, map_add' := fun _ _ => rfl }
  refine (highWalshDictionary_cutoff_reindex position (query u) t (left j) (right j) observe).trans ?_
  rw [hquery u]
  exact (highRunNumerator_observe_reindex position (left j) (right j) (QL u) (QR u)
    (normalL u) (normalR u) (signsL u) (signsR u) t observe).symm

open Classical in
/-- Full-fold owner batches use one scalar coefficient class. Dividing
the routed high output by its factorial and adding the low numerator
recovers the signed run contraction at each query and job. -/
theorem ownerScalarHighRunBatch_correct {I G : Type} [Fintype I] [LinearOrder I]
    {M k groups rows jobs : ℕ}
    (position : (Fin (M+k) ⊕ Fin (M+k)) ≃ I)
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (QL QR : Fin rows → WalshBandBlock M k) (normalL normalR signsL signsR : Fin rows → Fin k → Bool)
    (H baseline a t : ℕ) (hat : a ≤ t)
    (query : Fin rows → I → Option (Bool × Bool))
    (hquery : ∀ u, query u = Sum.elim (highWalshQueryHalf (QL u) (normalL u) (signsL u))
      (highWalshQueryHalf (QR u) (normalR u) (signsR u)) ∘ position.symm)
    (hH : ∀ u, Fintype.card (alignedBasePrivateSites (query u)) = H)
    (hBaseline : ∀ u, (ordinaryLeafSites (query u)).card = baseline)
    (hc : ∀ u (anchor : AlignedHighBoxKey (alignedBasePrivateSites (query u)) a),
      AlignedBaseWithinCaps sites cap
        ((alignedDescendantEquiv (query u)).symm ((alignedTargetOrderEquiv a).symm anchor).val).val)
    (bases : Fin groups → ℕ) (route : Fin rows → Finset (Fin groups))
    (run : ∀ g m, Matrix (Fin m) (Fin (bases g)) ℤ →
      Matrix (Fin (bases g)) (Fin jobs) ℤ → Matrix (Fin m) (Fin jobs) ℤ)
    (hrun : ∀ g m (D : Matrix (Fin m) (Fin (bases g)) ℤ)
      (E : Matrix (Fin (bases g)) (Fin jobs) ℤ), run g m D E = D*E)
    (admit : Finset I → Prop) [DecidablePred admit]
    (ha : ∀ w, admit (alignedBasePrivateSites w) → AlignedBaseWithinCaps sites cap w)
    (groupWord : Fin groups → I → Option (Bool × Bool)) (l d changes : ℕ)
    (key : ∀ g, {base // AlignedBaseWithinCaps sites cap base} → Fin (bases g))
    (left right : Fin jobs → WalshOperandWords (M+k) → ℤ)
    (owner : Fin rows → {base // AlignedBaseWithinCaps sites cap base} → Fin groups)
    (test : Fin rows → Fin groups → {base // AlignedBaseWithinCaps sites cap base} → Bool)
    (hcopy : ∀ u b, b ∈ Set.range (alignedAnchorCappedBase sites cap (query u) a (hc u)) →
      AlignedOwnerCopyProfile admit (groupWord (owner u b)) b.val l d changes)
    (hownerRoute : ∀ u b, b ∈ Set.range (alignedAnchorCappedBase sites cap (query u) a (hc u)) →
      owner u b ∈ route u)
    (htest : ∀ u g b, AlignedOwnerCopyProfile admit (groupWord g) b.val l d changes →
      (test u g b = true ↔
        b ∈ Set.range (alignedAnchorCappedBase sites cap (query u) a (hc u)) ∧ owner u b = g))
    (hfiber : ∀ u g b c, AlignedOwnerCopyProfile admit (groupWord g) b.val l d changes →
      AlignedOwnerCopyProfile admit (groupWord g) c.val l d changes →
      key g b = key g c → test u g b = test u g c)
    (u : Fin rows) (j : Fin jobs) :
    let raw := fun (_ : Fin 1) j (leaf : I → Option (Bool × Bool)) =>
      highWalshLeftDictionary (left j) (leaf ∘ position) *
        highWalshRightDictionary (right j) (leaf ∘ position)
    let rank := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let copies := fun g => alignedOwnerCopyList sites cap admit (groupWord g) l d changes ha rank
    let representatives := fun g => compressedRepresentativeTable (key g) (copies g)
    let select := fun u => compressedOwnerSelector (fun g k => (representatives g)[k.val]) (test u)
    let tables := fun c j => alignedCappedZetaTable sites cap
      (alignedSharedRedistributionSeed H baseline a t (raw c j))
    let columns := compressedCoefficientMatrices bases copies key
      (fun x c j => (tables c j).get (rank x))
    let factors := lowRunRawFactors (fun a b => left j (a,b)) (fun a b => right j (a,b))
      (QL u) (QR u) (normalL u) (normalR u) (signsL u) (signsR u)
    lowRunNumerator factors t +
      ownerCoefficientBatchesIndexed bases route (fun _ => (0 : Fin 1)) run select columns u j /
        (H.factorial : ℤ) =
      ∑ l : AlignedRawHalf M k, ∑ r : AlignedRawHalf M k,
        (walshHalfKernel (normalL u) (signsL u) l * walshHalfKernel (normalR u) (signsR u) r) *
          (left j (l.1 ∘ (binaryLocatorIndex M k (QL u)).symm,
                   r.2 ∘ (binaryLocatorIndex M k (QR u)).symm) *
           right j (r.1 ∘ (binaryLocatorIndex M k (QR u)).symm,
                    l.2 ∘ (binaryLocatorIndex M k (QL u)).symm)) := by
  intro raw rank copies representatives select tables columns factors
  have batch := enumeratedOwnerRedistributionBatch_correct sites cap query H baseline a t hat
    hH hBaseline hc bases route (fun _ => (0 : Fin 1)) run hrun admit ha groupWord l d changes
    key raw owner test hcopy hownerRoute htest hfiber u j
  change ownerCoefficientBatchesIndexed bases route (fun _ => (0 : Fin 1)) run select columns u j =
    (H.factorial : ℤ) * _ at batch
  have hhigh :
      (∑ descendant ∈ Finset.univ.filter
        (fun v : alignedBasePrivateSites (query u) → Option (Bool × Bool) =>
          t ≤ (ordinaryLeafSites v).card),
        raw 0 j ((alignedDescendantEquiv (query u)).symm descendant).val) =
        highRunNumerator factors t := by
    refine (highWalshDictionary_cutoff_reindex position (query u) t (left j) (right j)
      (AddMonoidHom.id ℤ)).trans ?_
    rw [hquery u]
    exact (highRunNumerator_observe_reindex position (left j) (right j) (QL u) (QR u)
      (normalL u) (normalR u) (signsL u) (signsR u) t (AddMonoidHom.id ℤ)).symm
  rw [batch, hhigh, Int.mul_ediv_cancel_left _ (by exact_mod_cast Nat.factorial_ne_zero H)]
  exact lowHighRawRun_sum (fun a b => left j (a,b)) (fun a b => right j (a,b))
    (QL u) (QR u) (normalL u) (normalR u) (signsL u) (signsR u) t

abbrev LowRunOuterLetters (k : ℕ) := (i : Fin k ⊕ Fin k) → LowWindowLetter i

/-- Combine the inner raw words with the ordinary normal and opposite
letters of a single operand. -/
def lowRunJoinOuter {M k : ℕ} (inner : (Fin M → Fin 4) × (Fin M → Fin 3))
    (outer : LowRunOuterLetters k) : AlignedRawHalf M k :=
  (Sum.elim inner.1 (fun j => outer (.inl j)), Sum.elim inner.2 (fun j => outer (.inr j)))

private def lowRunOuterEquiv (M k : ℕ) :
    AlignedRawHalf M k ≃ (LowRunOuterLetters k × ((Fin M → Fin 4) × (Fin M → Fin 3))) where
  toFun w := (fun i => match i with | .inl j => w.1 (.inr j) | .inr j => w.2 (.inr j),
    (fun i => w.1 (.inl i), fun i => w.2 (.inl i)))
  invFun p := lowRunJoinOuter p.2 p.1
  left_inv := by
    intro w
    apply Prod.ext <;> funext i <;> cases i <;> rfl
  right_inv := by
    intro p
    apply Prod.ext
    · funext i
      cases i <;> rfl
    · rfl

/-- Contract only the inner channel factors, leaving the outer letters as
the coordinates of the raw selector input. -/
noncomputable def lowRunChannelRoot {R : Type*} [CommRing R] {M k : ℕ}
    (right : Bool) (raw : AlignedRawHalf M k → R) (channel : Finset (LowRunSite M))
    (outer : LowRunOuterLetters k) : R[X] :=
  ∑ inner : (Fin M → Fin 4) × (Fin M → Fin 3),
    let w := lowRunJoinOuter inner outer
    C (raw w) *
      ∏ i : LowRunSite M,
        if lowRunSwap i = right then
          alignedChannelNormal (decide (i ∈ channel)) (lowRunNormal i w)
        else
          alignedChannelOpposite (decide (i ∈ channel)) (lowRunOpposite i w)

/-- Applying the ordinary outer weights to the raw channel root gives the
same polynomial as attaching those weights before the inner contraction. -/
theorem lowRunChannelRoot_contract {R : Type*} [CommRing R] {M k : ℕ}
    (right : Bool) (raw : AlignedRawHalf M k → R) (channel : Finset (LowRunSite M))
    (labels : Fin k ⊕ Fin k → Bool × Bool) :
    (∑ outer, (∏ i, lowWindowMixedWeight (R := R[X]) labels i (outer i)) *
      lowRunChannelRoot right raw channel outer) =
    lowRunChannelPolynomial right
      (fun w => raw w *
        ((∏ j, lowRunOuterNormal (labels ∘ Sum.inl) w j) *
          ∏ j, lowRunOuterOpposite (labels ∘ Sum.inr) w j)) channel := by
  unfold lowRunChannelRoot lowRunChannelPolynomial
  simp_rw [Finset.mul_sum, ← Fintype.sum_prod_type']
  symm
  apply Fintype.sum_equiv (lowRunOuterEquiv M k)
  intro w
  let p := lowRunOuterEquiv M k w
  have hw : lowRunJoinOuter p.2 p.1 = w := (lowRunOuterEquiv M k).symm_apply_apply w
  change _ = (∏ i, lowWindowMixedWeight (R := R[X]) labels i (p.1 i)) *
    (C (raw (lowRunJoinOuter p.2 p.1)) * _)
  rw [hw]
  simp only [Fintype.prod_sum_type, lowWindowMixedWeight, lowRunOuterNormal, lowRunOuterOpposite,
    map_mul, map_prod, Function.comp_apply]
  have hn (j : Fin k) : p.1 (.inl j) = w.1 (.inr j) := rfl
  have ho (j : Fin k) : p.1 (.inr j) = w.2 (.inr j) := rfl
  simp_rw [hn,ho]
  have hN (j : Fin k) : C (alignedNormalForm (some (labels (.inl j)))
      (fun i => if i = w.1 (.inr j) then (1 : R) else 0)) =
      alignedNormalForm (some (labels (.inl j))) (fun i => if i = w.1 (.inr j) then 1 else 0) := by
    obtain ⟨a,b⟩ := labels (.inl j)
    cases a <;> cases b <;> simp [alignedNormalForm, apply_ite C]
  have hO (j : Fin k) : C (alignedOppositeForm (some (labels (.inr j)))
      (fun i => if i = w.2 (.inr j) then (1 : R) else 0)) =
      alignedOppositeForm (some (labels (.inr j))) (fun i => if i = w.2 (.inr j) then 1 else 0) := by
    obtain ⟨a,b⟩ := labels (.inr j)
    cases a <;> cases b <;> simp [alignedOppositeForm, apply_ite C]
  simp_rw [hN,hO]
  ac_rfl

open Classical in
/-- The capped outer selector reads the channel polynomial from raw
operand data. Inner contraction preserves the assumed outer rare support. -/
theorem lowRunChannelRoot_selector {R : Type*} [CommRing R] {M k : ℕ}
    (right : Bool) (raw : AlignedRawHalf M k → R) (channel : Finset (LowRunSite M))
    (labels : Fin k ⊕ Fin k → Bool × Bool) (cap : ℕ)
    (hraw : ∀ outer : LowRunOuterLetters k, cap <
      (Finset.univ.filter (fun i => lowWindowMixedRare i (outer i))).card →
      ∀ inner, raw (lowRunJoinOuter inner outer) = 0) :
    lowWindowMixedRead cap labels (lowRunChannelRoot right raw channel) =
    lowRunChannelPolynomial right
      (fun w => raw w *
        ((∏ j, lowRunOuterNormal (labels ∘ Sum.inl) w j) *
          ∏ j, lowRunOuterOpposite (labels ∘ Sum.inr) w j)) channel := by
  have hz (outer : LowRunOuterLetters k)
      (h : cap < (Finset.univ.filter (fun i => lowWindowMixedRare i (outer i))).card) :
      lowRunChannelRoot right raw channel outer = 0 := by
    unfold lowRunChannelRoot
    apply Finset.sum_eq_zero
    intro inner _
    dsimp only
    rw [hraw outer h inner, map_zero, zero_mul]
  exact (lowWindowMixedSelector_correct (N := Fin k) (O := Fin k) (R := R[X]) cap labels (lowRunChannelRoot right raw channel) hz).trans
    (lowRunChannelRoot_contract right raw channel labels)

open Classical in
/-- A scheduled subwindow can read the signed-run channel using only
its local raw rare cap. The outside letters are eliminated first. -/
theorem lowRunChannelRoot_subwindow {R : Type*} [CommRing R] {M k : ℕ}
    (right : Bool) (raw : AlignedRawHalf M k → R) (channel : Finset (LowRunSite M))
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside]
    (labels : Fin k ⊕ Fin k → Bool × Bool) (cap : ℕ)
    (hraw : ∀ word : (i : {i // inside i}) → LowWindowLetter i.val,
      cap < (Finset.univ.filter (fun i => lowWindowMixedRare i.val (word i))).card →
      ∀ outside inner, raw (lowRunJoinOuter inner ((lowWindowSplit inside).symm (word,outside))) = 0) :
    lowWindowRestrictedMixedRead inside cap labels (lowRunChannelRoot right raw channel) =
    lowRunChannelPolynomial right
      (fun w => raw w *
        ((∏ j, lowRunOuterNormal (labels ∘ Sum.inl) w j) *
          ∏ j, lowRunOuterOpposite (labels ∘ Sum.inr) w j)) channel := by
  have hz (word : (i : {i // inside i}) → LowWindowLetter i.val)
      (h : cap < (Finset.univ.filter (fun i => lowWindowMixedRare i.val (word i))).card) (outside) :
      lowRunChannelRoot right raw channel ((lowWindowSplit inside).symm (word,outside)) = 0 := by
    unfold lowRunChannelRoot
    apply Finset.sum_eq_zero
    intro inner _
    dsimp only
    rw [hraw word h outside inner, map_zero, zero_mul]
  exact (lowWindowRestrictedMixed_correct inside cap labels
    (lowRunChannelRoot right raw channel) hz).trans (lowRunChannelRoot_contract right raw channel labels)

/-- Every rare letter in a selected outer window comes from one of the
operand's two raw rare sets inside the containing regions. -/
theorem lowRunSubwindowRegionalRare_card_le {M k : ℕ}
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside]
    (normalRegion oppositeRegion : Finset (Fin M ⊕ Fin k))
    (hn : ∀ j : Fin k, inside (.inl j) → Sum.inr j ∈ normalRegion)
    (ho : ∀ j : Fin k, inside (.inr j) → Sum.inr j ∈ oppositeRegion)
    (word : (i : {i // inside i}) → LowWindowLetter i.val)
    (outside : (i : {i // ¬inside i}) → LowWindowLetter i.val)
    (inner : (Fin M → Fin 4) × (Fin M → Fin 3)) :
    let rawWord := lowRunJoinOuter inner ((lowWindowSplit inside).symm (word, outside))
    (Finset.univ.filter (fun i => lowWindowMixedRare i.val (word i))).card ≤
      (alignedNormalRare rawWord.1 ∩ normalRegion).card +
        (alignedOppositeRare rawWord.2 ∩ oppositeRegion).card := by
  dsimp only
  rw [← Finset.card_disjSum]
  let embed : Fin k ⊕ Fin k ↪ (Fin M ⊕ Fin k) ⊕ (Fin M ⊕ Fin k) :=
    Function.Embedding.sumMap
      (Function.Embedding.inr : Fin k ↪ Fin M ⊕ Fin k) Function.Embedding.inr
  refine Finset.card_le_card_of_injOn (fun i => embed i.val) ?_ ?_
  · rintro ⟨i, hi⟩ hm
    have hr := (Finset.mem_filter.mp hm).2
    cases i with
    | inl j =>
      refine Finset.inl_mem_disjSum.mpr (Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hn j hi⟩)
      have he := congrFun (congrArg Prod.fst
        ((lowWindowSplit inside).apply_symm_apply (word, outside))) ⟨Sum.inl j, hi⟩
      change ((lowWindowSplit inside).symm (word, outside)) (Sum.inl j) = _ at he
      change ((lowWindowSplit inside).symm (word, outside)) (Sum.inl j) = _
      exact he.trans hr
    | inr j =>
      refine Finset.inr_mem_disjSum.mpr (Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ho j hi⟩)
      have he := congrFun (congrArg Prod.fst
        ((lowWindowSplit inside).apply_symm_apply (word, outside))) ⟨Sum.inr j, hi⟩
      change ((lowWindowSplit inside).symm (word, outside)) (Sum.inr j) = _ at he
      change ((lowWindowSplit inside).symm (word, outside)) (Sum.inr j) = _
      exact he.trans hr
  · intro i _ j _ h
    exact Subtype.ext (embed.injective h)

/-- Every rare letter in a selected outer window comes from one of the
operand's two raw rare sets. -/
theorem lowRunSubwindowRare_card_le {M k : ℕ}
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside]
    (word : (i : {i // inside i}) → LowWindowLetter i.val)
    (outside : (i : {i // ¬inside i}) → LowWindowLetter i.val)
    (inner : (Fin M → Fin 4) × (Fin M → Fin 3)) :
    let rawWord := lowRunJoinOuter inner ((lowWindowSplit inside).symm (word, outside))
    (Finset.univ.filter (fun i => lowWindowMixedRare i.val (word i))).card ≤
      (alignedNormalRare rawWord.1).card + (alignedOppositeRare rawWord.2).card := by
  simpa using lowRunSubwindowRegionalRare_card_le inside Finset.univ Finset.univ
    (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _) word outside inner

open Classical in
/-- When the window lies in cropped regions, only the caps of those
regions are needed to read the channel. -/
theorem lowRunRegionCroppedChannel_subwindow {R : Type*} [CommRing R] {M k : ℕ}
    (right : Bool) (raw : AlignedRawHalf M k → R) (channel : Finset (LowRunSite M))
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside]
    (normalRegion oppositeRegion : Finset (Fin M ⊕ Fin k))
    (hn : ∀ j : Fin k, inside (.inl j) → Sum.inr j ∈ normalRegion)
    (ho : ∀ j : Fin k, inside (.inr j) → Sum.inr j ∈ oppositeRegion)
    (labels : Fin k ⊕ Fin k → Bool × Bool) (normalCap oppositeCap : ℕ)
    (hsupport : ∀ w, raw w ≠ 0 →
      (alignedNormalRare w.1 ∩ normalRegion).card ≤ normalCap ∧
      (alignedOppositeRare w.2 ∩ oppositeRegion).card ≤ oppositeCap) :
    lowWindowRestrictedMixedRead inside (normalCap + oppositeCap) labels
      (lowRunChannelRoot right raw channel) =
    lowRunChannelPolynomial right
      (fun w => raw w *
        ((∏ j, lowRunOuterNormal (labels ∘ Sum.inl) w j) *
          ∏ j, lowRunOuterOpposite (labels ∘ Sum.inr) w j)) channel := by
  apply lowRunChannelRoot_subwindow
  intro word h outside inner
  by_contra hz
  obtain ⟨hNormal, hOpposite⟩ := hsupport _ hz
  have hc := lowRunSubwindowRegionalRare_card_le inside normalRegion oppositeRegion
    hn ho word outside inner
  dsimp only at hc
  omega

/-- Apply all prescribed regional caps to a globally indexed operand. -/
def walshRegionalCrop {R : Type*} [Zero R] {L : ℕ} {Region : Type*}
    (regions : Finset Region) (sites : Region → Finset (Fin L))
    (normalCap oppositeCap : Region → ℕ)
    (operand : WalshOperandWords L → R) (word : WalshOperandWords L) : R :=
  if ∀ r ∈ regions, (alignedNormalRare word.1 ∩ sites r).card ≤ normalCap r ∧
      (alignedOppositeRare word.2 ∩ sites r).card ≤ oppositeCap r
    then operand word else 0

private theorem walshRegionalRare_card {I J A : Type*}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [DecidableEq A]
    (position : I ≃ J) (region : Finset J) (word : I → A) (rare : A) :
    ((Finset.univ.filter fun j => (word ∘ position.symm) j = rare) ∩ region).card =
      ((Finset.univ.filter fun i => word i = rare) ∩ region.map position.symm.toEmbedding).card := by
  have h : ((Finset.univ.filter fun j => (word ∘ position.symm) j = rare) ∩ region).map
      position.symm.toEmbedding =
      (Finset.univ.filter fun i => word i = rare) ∩ region.map position.symm.toEmbedding := by
    rw [Finset.map_inter]
    congr 1
    ext i
    simp
  rw [← h, Finset.card_map]

open Classical in
/-- Cropping the actual global operands region by region preserves each
routed contraction whose surviving normal words meet the scheduled caps. -/
theorem walshRegionalCrop_routedSum {R : Type*} [CommRing R] {M k : ℕ} {Region : Type*}
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : WalshBandTransform R M k) (QL QR : WalshBandBlock M k)
    (normalL normalR signsL signsR : Fin k → Bool)
    (l r : AlignedRawHalf M k) (regions : Finset Region)
    (sites : Region → Finset (Fin (M+k))) (capL capR : Region → ℕ)
    (keep : Prop) [Decidable keep] :
    let eL := (binaryLocatorIndex M k QL).symm
    let eR := (binaryLocatorIndex M k QR).symm
    let term := alignedRawPairTerm normalL normalR signsL signsR
      (walshGlobalPairRead good Γ Ξ left right QL QR) l r
    (keep → term ≠ 0 → ∀ j ∈ regions,
      (alignedNormalRare (l.1 ∘ eL) ∩ sites j).card ≤ capL j ∧
      (alignedNormalRare (r.1 ∘ eR) ∩ sites j).card ≤ capR j) →
    (∑ run ∈ Finset.Icc (-((M+k : ℕ) : ℤ)) (M+k : ℕ),
      if keep then
        (↑(walshHalfKernel normalL signsL l * walshHalfKernel normalR signsR r) : R) *
          (walshRegionalCrop regions sites capL capR
              (fun w => walshGlobalOperand false good Γ Ξ left run w.1 w.2)
              (l.1 ∘ eL, r.2 ∘ eR) *
            walshRegionalCrop regions sites capR capL
              (fun w => walshGlobalOperand true good Γ Ξ right run w.1 w.2)
              (r.1 ∘ eR, l.2 ∘ eL))
      else 0) = if keep then term else 0 := by
  dsimp only
  intro hs
  by_cases hk : keep
  · simp only [hk, ite_true]
    unfold walshRegionalCrop
    dsimp only
    split_ifs with hL hR hR
    · exact walshGlobalPairRunTerm_sum good Γ Ξ left right QL QR normalL normalR signsL signsR l r
    all_goals
      simp only [mul_zero, zero_mul, Finset.sum_const_zero]
      by_contra h
      have ht := hs hk (Ne.symm h)
      obtain ⟨hmL, hmR⟩ := walshRawPair_rare_match normalL normalR signsL signsR
        (walshGlobalPairRead good Γ Ξ left right QL QR) l r (Ne.symm h)
      have hc (Q : WalshBandBlock M k) (w : AlignedRawHalf M k)
          (hw : alignedOppositeRare w.2 = alignedNormalRare w.1) (j : Region) :
          (alignedOppositeRare (w.2 ∘ (binaryLocatorIndex M k Q).symm) ∩ sites j).card =
            (alignedNormalRare (w.1 ∘ (binaryLocatorIndex M k Q).symm) ∩ sites j).card := by
        change ((Finset.univ.filter _) ∩ _).card = ((Finset.univ.filter _) ∩ _).card
        rw [walshRegionalRare_card, walshRegionalRare_card]
        change (alignedOppositeRare w.2 ∩ _).card = (alignedNormalRare w.1 ∩ _).card
        rw [hw]
      first
      | exact hL (fun j hj => ⟨(ht j hj).1, (hc QR r hmR j).trans_le (ht j hj).2⟩)
      | exact hR (fun j hj => ⟨(ht j hj).2, (hc QL l hmL j).trans_le (ht j hj).1⟩)
  · simp [hk]

open Classical in
/-- The regional-cropped routed signed runs recover the scaled physical
component product for any two covering shift lists. -/
theorem walshRegionalRoutedRunBatch_correct {R : Type*} [CommRing R] {M k : ℕ} {Region : Type*}
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : WalshBandTransform R M k) (QL QR : WalshBandBlock M k)
    (hL : QL ∈ good) (hR : QR ∈ good)
    (hgL : binaryLocatorGood (Γ,Ξ) QL = true) (hgR : binaryLocatorGood (Γ,Ξ) QR = true)
    (hrL : goodRestriction (binaryLocatorIndex M k QL) Γ = true)
    (hrR : goodRestriction (binaryLocatorIndex M k QR) Γ = true)
    (normalL normalR aL aR : Fin k → Bool)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (capL capR : Region → ℕ)
    (coverL : ∀ q, ∃ s ∈ shiftsL, walshRegionalTranslationGood Γ QL regions sites capL
      (walshVectorEquiv M q) s = true)
    (coverR : ∀ q, ∃ t ∈ shiftsR, walshRegionalTranslationGood Γ QR regions sites capR
      (walshVectorEquiv M q) t = true) :
    let signsL := (walshVectorEquiv k).symm ((walshOuterRestriction Ξ QL)ᵀ *ᵥ walshVectorEquiv k aR)
    let signsR := (walshVectorEquiv k).symm ((walshOuterRestriction Ξ QR)ᵀ *ᵥ walshVectorEquiv k aL)
    (∑ i : Fin shiftsL.length, ∑ j : Fin shiftsR.length,
      let left' := walshMaskBand (walshTranslatedBand left (shiftsL.get i) (shiftsR.get j))
        (walshKeepRegionalTranslation Γ QL QR shiftsL shiftsR i j regions sites capL capR)
      let right' := walshTranslatedBand right (shiftsL.get i) (shiftsR.get j)
      let eL := (binaryLocatorIndex M k QL).symm
      let eR := (binaryLocatorIndex M k QR).symm
      ∑ l : AlignedRawHalf M k, ∑ r : AlignedRawHalf M k,
        ∑ run ∈ Finset.Icc (-((M+k : ℕ) : ℤ)) (M+k : ℕ),
          (↑(walshHalfKernel normalL signsL l * walshHalfKernel normalR signsR r) : R) *
            (walshRegionalCrop regions sites capL capR
                (fun w => walshGlobalOperand false good Γ Ξ (walshTransformBand left') run w.1 w.2)
                (l.1 ∘ eL, r.2 ∘ eR) *
              walshRegionalCrop regions sites capR capL
                (fun w => walshGlobalOperand true good Γ Ξ (walshTransformBand right') run w.1 w.2)
                (r.1 ∘ eR, l.2 ∘ eL))) =
      4^(M+k) * ∑ h, left QL normalL aL h * right QR normalR aR h := by
  dsimp only
  have htransform (band : WalshBandTransform R M k) (s t : Fin M → ZMod 2)
      (keep : ((Fin M → Bool) × (Fin M → Bool)) → Bool) :
      walshTransformBand (walshMaskBand (walshTranslatedBand band s t) keep) =
        walshMaskBand (walshTranslatedBand (walshTransformBand band) s t) keep := by
    funext Q n f h
    by_cases hh : keep h = true <;> simp [walshTransformBand, walshMaskBand, walshTranslatedBand, hh]
  have hshift (s t : Fin M → ZMod 2) :
      walshTransformBand (walshTranslatedBand right s t) =
        walshTranslatedBand (walshTransformBand right) s t := rfl
  have hterm (i : Fin shiftsL.length) (j : Fin shiftsR.length) (l r : AlignedRawHalf M k) :=
    walshRegionalCrop_routedSum good Γ Ξ
      (walshTransformBand (walshMaskBand (walshTranslatedBand left (shiftsL.get i) (shiftsR.get j))
        (walshKeepRegionalTranslation Γ QL QR shiftsL shiftsR i j regions sites capL capR)))
      (walshTransformBand (walshTranslatedBand right (shiftsL.get i) (shiftsR.get j)))
      QL QR normalL normalR
      ((walshVectorEquiv k).symm ((walshOuterRestriction Ξ QL)ᵀ *ᵥ walshVectorEquiv k aR))
      ((walshVectorEquiv k).symm ((walshOuterRestriction Ξ QR)ᵀ *ᵥ walshVectorEquiv k aL))
      l r regions sites capL capR True (fun _ hnz u hu => by
        rw [htransform, hshift] at hnz
        obtain ⟨hl, hr⟩ := walshMaskedRegionalTranslatedPair_caps good Γ Ξ
          (walshTransformBand left) (walshTransformBand right) QL QR hL hR hrL hrR
          normalL normalR _ _ l r shiftsL shiftsR i j regions sites capL capR hnz
        exact ⟨hl u hu, hr u hu⟩)
  simp only [ite_true] at hterm
  simp_rw [hterm, walshGlobalContraction_correct good Γ Ξ _ _ QL QR hL hR hgL hgR]
  simp only [← Finset.mul_sum]
  congr 1
  simpa [walshMaskBand, walshKeepRegionalTranslation, ite_mul] using
    walshTranslatedBand_routed_sum left right QL QR normalL normalR aL aR shiftsL shiftsR
      (fun h shift => walshRegionalTranslationGood Γ QL regions sites capL (walshVectorEquiv M h) shift)
      (fun h shift => walshRegionalTranslationGood Γ QR regions sites capR (walshVectorEquiv M h) shift)
      coverL coverR

/-- Full-catalog operands for a shift pair. Both the route and the
regional crop depend only on the source word and its physical band. -/
def walshRegionalSourceGatedOperands {R : Type*} [CommRing R] {M k : ℕ} {Region : Type*}
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : WalshBandTransform R M k)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (regions : Finset Region)
    (sites : Region → Finset (Fin (M+k))) (capL capR : Region → ℕ)
    (i : Fin shiftsL.length) (j : Fin shiftsR.length) (run : ℤ) :
    (WalshOperandWords (M+k) → R) × (WalshOperandWords (M+k) → R) :=
  let left' := walshRegionalSourceGatedBand false left Γ shiftsL shiftsR i j regions sites capL
  let right' := walshRegionalSourceGatedBand true right Γ shiftsL shiftsR i j regions sites capR
  ⟨walshRegionalCrop regions sites capL capR
    (fun w => walshGlobalOperand false good Γ Ξ left' run w.1 w.2),
    walshRegionalCrop regions sites capR capL
      (fun w => walshGlobalOperand true good Γ Ξ right' run w.1 w.2)⟩

open Classical in
/-- Use one source-local translation gate per operand while retaining the full catalog. -/
theorem walshRegionalSourceGatedRunBatch_correct {R : Type*} [CommRing R] {M k : ℕ} {Region : Type*}
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : WalshBandTransform R M k) (QL QR : WalshBandBlock M k)
    (hL : QL ∈ good) (hR : QR ∈ good)
    (hgL : binaryLocatorGood (Γ,Ξ) QL = true) (hgR : binaryLocatorGood (Γ,Ξ) QR = true)
    (hrL : goodRestriction (binaryLocatorIndex M k QL) Γ = true)
    (hrR : goodRestriction (binaryLocatorIndex M k QR) Γ = true)
    (normalL normalR aL aR : Fin k → Bool)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (capL capR : Region → ℕ)
    (coverL : ∀ q, ∃ s ∈ shiftsL, walshRegionalTranslationGood Γ QL regions sites capL
      (walshVectorEquiv M q) s = true)
    (coverR : ∀ q, ∃ t ∈ shiftsR, walshRegionalTranslationGood Γ QR regions sites capR
      (walshVectorEquiv M q) t = true) :
    let signsL := (walshVectorEquiv k).symm ((walshOuterRestriction Ξ QL)ᵀ *ᵥ walshVectorEquiv k aR)
    let signsR := (walshVectorEquiv k).symm ((walshOuterRestriction Ξ QR)ᵀ *ᵥ walshVectorEquiv k aL)
    (∑ i : Fin shiftsL.length, ∑ j : Fin shiftsR.length,
      let eL := (binaryLocatorIndex M k QL).symm
      let eR := (binaryLocatorIndex M k QR).symm
      ∑ l : AlignedRawHalf M k, ∑ r : AlignedRawHalf M k,
        ∑ run ∈ Finset.Icc (-((M+k : ℕ) : ℤ)) (M+k : ℕ),
          let raw := walshRegionalSourceGatedOperands good Γ Ξ left right
            shiftsL shiftsR regions sites capL capR i j run
          (↑(walshHalfKernel normalL signsL l * walshHalfKernel normalR signsR r) : R) *
            (raw.1 (l.1 ∘ eL, r.2 ∘ eR) * raw.2 (r.1 ∘ eR, l.2 ∘ eL))) =
      4^(M+k) * ∑ h, left QL normalL aL h * right QR normalR aR h := by
  simp only [walshRegionalSourceGatedOperands,walshRegionalSourceGatedBand,ite_true,ite_false,
    Bool.false_eq_true]
  let keepL (i : Fin shiftsL.length) (Q : WalshBandBlock M k) (h : Fin M → Bool) :=
    decide (APSP.PriceCertificate.routeTranslation shiftsL
      (fun q shift => walshRegionalTranslationGood Γ Q regions sites capL (walshVectorEquiv M q) shift)
      ((walshMiddleShift (shiftsL.get i)).symm h) = some i.val)
  let keepR (j : Fin shiftsR.length) (Q : WalshBandBlock M k) (h : Fin M → Bool) :=
    decide (APSP.PriceCertificate.routeTranslation shiftsR
      (fun q shift => walshRegionalTranslationGood Γ Q regions sites capR (walshVectorEquiv M q) shift)
      ((walshMiddleShift (shiftsR.get j)).symm h) = some j.val)
  let left' i j := walshTranslatedBand (walshTransformBand left) (shiftsL.get i) (shiftsR.get j)
  let right' i j := walshTranslatedBand (walshTransformBand right) (shiftsL.get i) (shiftsR.get j)
  let signsL := (walshVectorEquiv k).symm ((walshOuterRestriction Ξ QL)ᵀ *ᵥ walshVectorEquiv k aR)
  let signsR := (walshVectorEquiv k).symm ((walshOuterRestriction Ξ QR)ᵀ *ᵥ walshVectorEquiv k aL)
  have hgate (i : Fin shiftsL.length) (j : Fin shiftsR.length) :
      (fun h => keepL i QL h.1 && keepR j QR h.2) =
        walshKeepRegionalTranslation Γ QL QR shiftsL shiftsR i j regions sites capL capR := by
    funext h
    apply Bool.eq_iff_iff.mpr
    simp [keepL,keepR,walshKeepRegionalTranslation]
  have hsplit (i : Fin shiftsL.length) (j : Fin shiftsR.length) (l r : AlignedRawHalf M k) :=
    walshGlobalPairTerm_splitBlockGates good Γ Ξ (left' i j) (right' i j) QL QR hL hR
      normalL normalR signsL signsR l r (keepL i) (keepR j)
  simp_rw [hgate] at hsplit
  have hterm (i : Fin shiftsL.length) (j : Fin shiftsR.length) (l r : AlignedRawHalf M k) :=
    walshRegionalCrop_routedSum good Γ Ξ
      (walshMaskBandByBlock (left' i j) (fun Q h => keepL i Q h.1))
      (walshMaskBandByBlock (right' i j) (fun Q h => keepR j Q h.2))
      QL QR normalL normalR signsL signsR l r regions sites capL capR True (fun _ hnz u hu => by
        rw [hsplit i j l r] at hnz
        obtain ⟨hl, hr⟩ := walshMaskedRegionalTranslatedPair_caps good Γ Ξ
          (walshTransformBand left) (walshTransformBand right) QL QR hL hR hrL hrR
          normalL normalR signsL signsR l r shiftsL shiftsR i j regions sites capL capR hnz
        exact ⟨hl u hu, hr u hu⟩)
  simp only [ite_true] at hterm
  dsimp only [left', right', keepL, keepR, signsL, signsR] at hterm hsplit
  simp_rw [hterm, hsplit]
  have htransform (band : WalshBandTransform R M k) (s t : Fin M → ZMod 2)
      (keep : ((Fin M → Bool) × (Fin M → Bool)) → Bool) :
      walshTransformBand (walshMaskBand (walshTranslatedBand band s t) keep) =
        walshMaskBand (walshTranslatedBand (walshTransformBand band) s t) keep := by
    funext Q n f h
    by_cases hh : keep h = true <;> simp [walshTransformBand, walshMaskBand, walshTranslatedBand, hh]
  have hshift (s t : Fin M → ZMod 2) :
      walshTransformBand (walshTranslatedBand right s t) =
        walshTranslatedBand (walshTransformBand right) s t := rfl
  simp_rw [← htransform, ← hshift, walshGlobalContraction_correct good Γ Ξ _ _ QL QR hL hR hgL hgR]
  simp only [← Finset.mul_sum]
  congr 1
  simpa [walshMaskBand, walshKeepRegionalTranslation, ite_mul] using
    walshTranslatedBand_routed_sum left right QL QR normalL normalR aL aR shiftsL shiftsR
      (fun h shift => walshRegionalTranslationGood Γ QL regions sites capL (walshVectorEquiv M h) shift)
      (fun h shift => walshRegionalTranslationGood Γ QR regions sites capR (walshVectorEquiv M h) shift)
      coverL coverR

open Classical in
/-- Both cutoff summands can use the same full-catalog source-gated operands. -/
theorem walshRegionalSourceGatedLowHigh_correct {R : Type*} [CommRing R] {M k : ℕ} {Region : Type*}
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : WalshBandTransform R M k) (QL QR : WalshBandBlock M k)
    (hL : QL ∈ good) (hR : QR ∈ good)
    (hgL : binaryLocatorGood (Γ,Ξ) QL = true) (hgR : binaryLocatorGood (Γ,Ξ) QR = true)
    (hrL : goodRestriction (binaryLocatorIndex M k QL) Γ = true)
    (hrR : goodRestriction (binaryLocatorIndex M k QR) Γ = true)
    (normalL normalR aL aR : Fin k → Bool)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (capL capR : Region → ℕ)
    (cutoff : Fin shiftsL.length → Fin shiftsR.length → ℤ → ℕ)
    (coverL : ∀ q, ∃ s ∈ shiftsL, walshRegionalTranslationGood Γ QL regions sites capL
      (walshVectorEquiv M q) s = true)
    (coverR : ∀ q, ∃ t ∈ shiftsR, walshRegionalTranslationGood Γ QR regions sites capR
      (walshVectorEquiv M q) t = true) :
    let signsL := (walshVectorEquiv k).symm ((walshOuterRestriction Ξ QL)ᵀ *ᵥ walshVectorEquiv k aR)
    let signsR := (walshVectorEquiv k).symm ((walshOuterRestriction Ξ QR)ᵀ *ᵥ walshVectorEquiv k aL)
    (∑ i : Fin shiftsL.length, ∑ j : Fin shiftsR.length,
      ∑ run ∈ Finset.Icc (-((M+k : ℕ) : ℤ)) (M+k : ℕ),
        let raw := walshRegionalSourceGatedOperands good Γ Ξ left right
          shiftsL shiftsR regions sites capL capR i j run
        let factors := lowRunRawFactors (fun a b => raw.1 (a,b)) (fun a b => raw.2 (a,b))
          QL QR normalL normalR signsL signsR
        lowRunNumerator factors (cutoff i j run) + highRunNumerator factors (cutoff i j run)) =
      4^(M+k) * ∑ h, left QL normalL aL h * right QR normalR aR h := by
  dsimp only
  simp_rw [lowHighRawRun_sum]
  simp_rw [Finset.sum_comm (s := Finset.Icc (-((M+k : ℕ) : ℤ)) (M+k : ℕ))
    (t := (Finset.univ : Finset (AlignedRawHalf M k)))]
  exact walshRegionalSourceGatedRunBatch_correct good Γ Ξ left right QL QR hL hR hgL hgR hrL hrR
    normalL normalR aL aR shiftsL shiftsR regions sites capL capR coverL coverR

open Classical in
/-- The regional contraction can consume indexed reads from the cached
masked operand tables. -/
theorem walshRegionalCachedRunBatch_correct {R : Type} [CommRing R] {M k : ℕ} {Region : Type*}
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : WalshBandTransform R M k) (QL QR : WalshBandBlock M k)
    (hL : QL ∈ good) (hR : QR ∈ good)
    (hgL : binaryLocatorGood (Γ,Ξ) QL = true) (hgR : binaryLocatorGood (Γ,Ξ) QR = true)
    (hrL : goodRestriction (binaryLocatorIndex M k QL) Γ = true)
    (hrR : goodRestriction (binaryLocatorIndex M k QR) Γ = true)
    (normalL normalR aL aR : Fin k → Bool)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (capL capR : Region → ℕ)
    (coverL : ∀ q, ∃ s ∈ shiftsL, walshRegionalTranslationGood Γ QL regions sites capL
      (walshVectorEquiv M q) s = true)
    (coverR : ∀ q, ∃ t ∈ shiftsR, walshRegionalTranslationGood Γ QR regions sites capR
      (walshVectorEquiv M q) t = true) :
    let signsL := (walshVectorEquiv k).symm ((walshOuterRestriction Ξ QL)ᵀ *ᵥ walshVectorEquiv k aR)
    let signsR := (walshVectorEquiv k).symm ((walshOuterRestriction Ξ QR)ᵀ *ᵥ walshVectorEquiv k aL)
    let routesL := walshRegionalRouteTable Γ QL regions sites capL shiftsL
    let routesR := walshRegionalRouteTable Γ QR regions sites capR shiftsR
    (∑ i : Fin shiftsL.length, ∑ j : Fin shiftsR.length,
      let left' := walshIndexedOperandBand
        (fun Q => walshCachedRegionalOperandTable left Q routesL routesR shiftsL shiftsR i j)
      let right' := walshTranslatedBand right (shiftsL.get i) (shiftsR.get j)
      let eL := (binaryLocatorIndex M k QL).symm
      let eR := (binaryLocatorIndex M k QR).symm
      ∑ l : AlignedRawHalf M k, ∑ r : AlignedRawHalf M k,
        ∑ run ∈ Finset.Icc (-((M+k : ℕ) : ℤ)) (M+k : ℕ),
          (↑(walshHalfKernel normalL signsL l * walshHalfKernel normalR signsR r) : R) *
            (walshRegionalCrop regions sites capL capR
                (fun w => walshGlobalOperand false good Γ Ξ left' run w.1 w.2)
                (l.1 ∘ eL, r.2 ∘ eR) *
              walshRegionalCrop regions sites capR capL
                (fun w => walshGlobalOperand true good Γ Ξ (walshTransformBand right') run w.1 w.2)
                (r.1 ∘ eR, l.2 ∘ eL))) =
      4^(M+k) * ∑ h, left QL normalL aL h * right QR normalR aR h := by
  dsimp only
  simp_rw [walshIndexedCachedRegionalBand_correct]
  exact walshRegionalRoutedRunBatch_correct good Γ Ξ left right QL QR hL hR hgL hgR hrL hrR
    normalL normalR aL aR shiftsL shiftsR regions sites capL capR coverL coverR

/-- Encode a good block as the binary word of its physical membership bits. -/
def walshBlockCode (M k : ℕ) : WalshBandBlock M k ↪ ℕ where
  toFun Q := (walshWordIndex (M+k) (fun j => decide (j ∈ Q.val))).val
  inj' := by
    intro Q P h
    have he := (walshWordIndex (M+k)).injective (Fin.ext h)
    apply Subtype.ext
    ext j
    exact decide_eq_decide.mp (congrFun he j)

/-- Dense block order obtained by sorting the distinct membership codes. -/
def walshCatalogCodes {M k : ℕ} (good : Finset (WalshBandBlock M k)) : Vector ℕ good.card :=
  ⟨(good.map (walshBlockCode M k)).sort.toArray, by simp [Finset.length_sort]⟩

def walshCatalogBlock {M k : ℕ} (good : Finset (WalshBandBlock M k))
    (cached : Vector ℕ good.card) (hcached : cached = walshCatalogCodes good)
    (i : Fin good.card) : WalshBandBlock M k :=
  let code := (good.map (walshBlockCode M k)).orderIsoOfFin (Finset.card_map _) i
  let hread : cached.get i = code.val := by rw [hcached]; rfl
  let hbound : cached.get i < 2^(M+k) := by
    obtain ⟨Q, _, hQ⟩ := Finset.mem_map.mp code.property
    rw [hread, ← hQ]
    exact (walshWordIndex (M+k) (fun j => decide (j ∈ Q.val))).isLt
  let word := (walshWordIndex (M+k)).symm ⟨cached.get i, hbound⟩
  ⟨Finset.univ.filter (fun j => word j = true), by
    obtain ⟨Q, _, hQ⟩ := Finset.mem_map.mp code.property
    have hw : word = fun j => decide (j ∈ Q.val) := by
      apply (walshWordIndex (M+k)).injective
      rw [Equiv.apply_symm_apply]
      exact Fin.ext (hread.trans hQ.symm)
    rw [hw]
    simpa using Q.property⟩

/-- Search the stored block codes and reject an out-of-range index. -/
def walshCatalogSlot {M k n : ℕ} (codes : Vector ℕ n) (Q : WalshBandBlock M k) :
    Option (Fin n) := do
  let i ← sortedCodeLookup codes (walshBlockCode M k Q) 0 n (by omega)
  if h : i < n then some ⟨i,h⟩ else none

theorem walshCatalogSlot_correct {M k : ℕ} (good : Finset (WalshBandBlock M k))
    (Q : WalshBandBlock M k) (hQ : Q ∈ good) :
    ∃ i, walshCatalogSlot (walshCatalogCodes good) Q = some i ∧ walshCatalogBlock good (walshCatalogCodes good) rfl i = Q := by
  let codes := good.map (walshBlockCode M k)
  let order := codes.orderIsoOfFin (Finset.card_map _)
  let c : ↥codes := ⟨walshBlockCode M k Q, Finset.mem_map.mpr ⟨Q,hQ,rfl⟩⟩
  let i := order.symm c
  have hi : order i = c := order.apply_symm_apply c
  have hread (j : Fin good.card) : (walshCatalogCodes good).get j = (order j).val := rfl
  have hs : StrictMono (walshCatalogCodes good).get := by
    intro a b hab
    rw [hread, hread]
    exact order.strictMono hab
  have hsearch : sortedCodeLookup (walshCatalogCodes good) (walshBlockCode M k Q)
      0 good.card (by omega) = some i.val := by
    have htarget : (walshCatalogCodes good).get i = walshBlockCode M k Q := by
      rw [hread, hi]
    rw [← htarget]
    exact sortedCodeLookup_correct _ hs i 0 good.card (by omega) (Nat.zero_le _) (by simp [i.isLt])
  refine ⟨i, ?_, ?_⟩
  · simp [walshCatalogSlot, hsearch, i.isLt]
  · apply Subtype.ext
    change Finset.univ.filter (fun j =>
      (walshWordIndex (M+k)).symm ⟨(order i).val, _⟩ j = true) = Q.val
    have he : (⟨(order i).val, by
      rw [hi]
      exact (walshWordIndex (M+k) (fun j => decide (j ∈ Q.val))).isLt⟩ : Fin (2^(M+k))) =
        walshWordIndex (M+k) (fun j => decide (j ∈ Q.val)) := Fin.ext (congrArg Subtype.val hi)
    simp [he]

/-- The sorted catalog lookup uses at most one probe per binary digit of
the number of stored blocks. -/
theorem walshCatalogSlotProbes_le {M k : ℕ} (good : Finset (WalshBandBlock M k))
    (Q : WalshBandBlock M k) :
    sortedCodeLookupProbes (walshCatalogCodes good) (walshBlockCode M k Q)
      0 good.card (by omega) ≤ (Nat.log 2 good.card).succ :=
  sortedCodeLookupProbes_log_le _ _ _ _ _

open Classical in
/-- A finite catalog of materialized good-block tables suffices for the
masked operand in the regional signed-run contraction. -/
theorem walshRegionalCatalogRunBatch_correct {R : Type} [CommRing R] {M k blocks : ℕ} {Region : Type*}
    (good : Finset (WalshBandBlock M k))
    (block : Fin blocks → WalshBandBlock M k) (slot : WalshBandBlock M k → Option (Fin blocks))
    (hslot : ∀ Q ∈ good, ∃ u, slot Q = some u ∧ block u = Q)
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : WalshBandTransform R M k) (QL QR : WalshBandBlock M k)
    (hL : QL ∈ good) (hR : QR ∈ good)
    (hgL : binaryLocatorGood (Γ,Ξ) QL = true) (hgR : binaryLocatorGood (Γ,Ξ) QR = true)
    (hrL : goodRestriction (binaryLocatorIndex M k QL) Γ = true)
    (hrR : goodRestriction (binaryLocatorIndex M k QR) Γ = true)
    (normalL normalR aL aR : Fin k → Bool)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (capL capR : Region → ℕ)
    (coverL : ∀ q, ∃ s ∈ shiftsL, walshRegionalTranslationGood Γ QL regions sites capL
      (walshVectorEquiv M q) s = true)
    (coverR : ∀ q, ∃ t ∈ shiftsR, walshRegionalTranslationGood Γ QR regions sites capR
      (walshVectorEquiv M q) t = true) :
    let signsL := (walshVectorEquiv k).symm ((walshOuterRestriction Ξ QL)ᵀ *ᵥ walshVectorEquiv k aR)
    let signsR := (walshVectorEquiv k).symm ((walshOuterRestriction Ξ QR)ᵀ *ᵥ walshVectorEquiv k aL)
    let routesL := walshRegionalRouteTable Γ QL regions sites capL shiftsL
    let routesR := walshRegionalRouteTable Γ QR regions sites capR shiftsR
    (∑ i : Fin shiftsL.length, ∑ j : Fin shiftsR.length,
      let left' := walshCachedRegionalCatalogBand left block slot routesL routesR shiftsL shiftsR i j
      let right' := walshTranslatedBand right (shiftsL.get i) (shiftsR.get j)
      let eL := (binaryLocatorIndex M k QL).symm
      let eR := (binaryLocatorIndex M k QR).symm
      ∑ l : AlignedRawHalf M k, ∑ r : AlignedRawHalf M k,
        ∑ run ∈ Finset.Icc (-((M+k : ℕ) : ℤ)) (M+k : ℕ),
          (↑(walshHalfKernel normalL signsL l * walshHalfKernel normalR signsR r) : R) *
            (walshRegionalCrop regions sites capL capR
                (fun w => walshGlobalOperand false good Γ Ξ left' run w.1 w.2)
                (l.1 ∘ eL, r.2 ∘ eR) *
              walshRegionalCrop regions sites capR capL
                (fun w => walshGlobalOperand true good Γ Ξ (walshTransformBand right') run w.1 w.2)
                (r.1 ∘ eR, l.2 ∘ eL))) =
      4^(M+k) * ∑ h, left QL normalL aL h * right QR normalR aR h := by
  dsimp only
  simp_rw [walshCachedRegionalCatalogOperand_correct false good left block slot hslot Γ Ξ
    QL QR shiftsL shiftsR]
  exact walshRegionalRoutedRunBatch_correct good Γ Ξ left right QL QR hL hR hgL hgR hrL hrR
    normalL normalR aL aR shiftsL shiftsR regions sites capL capR coverL coverR

open Classical in
/-- The regional contraction using the sorted catalog's concrete block
decoder and binary lookup. -/
theorem walshRegionalSortedCatalogRunBatch_correct {R : Type} [CommRing R] {M k : ℕ} {Region : Type*}
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : WalshBandTransform R M k) (QL QR : WalshBandBlock M k)
    (hL : QL ∈ good) (hR : QR ∈ good)
    (hgL : binaryLocatorGood (Γ,Ξ) QL = true) (hgR : binaryLocatorGood (Γ,Ξ) QR = true)
    (hrL : goodRestriction (binaryLocatorIndex M k QL) Γ = true)
    (hrR : goodRestriction (binaryLocatorIndex M k QR) Γ = true)
    (normalL normalR aL aR : Fin k → Bool)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (capL capR : Region → ℕ)
    (coverL : ∀ q, ∃ s ∈ shiftsL, walshRegionalTranslationGood Γ QL regions sites capL
      (walshVectorEquiv M q) s = true)
    (coverR : ∀ q, ∃ t ∈ shiftsR, walshRegionalTranslationGood Γ QR regions sites capR
      (walshVectorEquiv M q) t = true) :
    let signsL := (walshVectorEquiv k).symm ((walshOuterRestriction Ξ QL)ᵀ *ᵥ walshVectorEquiv k aR)
    let signsR := (walshVectorEquiv k).symm ((walshOuterRestriction Ξ QR)ᵀ *ᵥ walshVectorEquiv k aL)
    let codes := walshCatalogCodes good
    let routesL := walshRegionalRouteTable Γ QL regions sites capL shiftsL
    let routesR := walshRegionalRouteTable Γ QR regions sites capR shiftsR
    (∑ i : Fin shiftsL.length, ∑ j : Fin shiftsR.length,
      let left' := walshCachedRegionalCatalogBand left
        (walshCatalogBlock good codes rfl) (walshCatalogSlot codes) routesL routesR shiftsL shiftsR i j
      let right' := walshTranslatedBand right (shiftsL.get i) (shiftsR.get j)
      let eL := (binaryLocatorIndex M k QL).symm
      let eR := (binaryLocatorIndex M k QR).symm
      ∑ l : AlignedRawHalf M k, ∑ r : AlignedRawHalf M k,
        ∑ run ∈ Finset.Icc (-((M+k : ℕ) : ℤ)) (M+k : ℕ),
          (↑(walshHalfKernel normalL signsL l * walshHalfKernel normalR signsR r) : R) *
            (walshRegionalCrop regions sites capL capR
                (fun w => walshGlobalOperand false good Γ Ξ left' run w.1 w.2)
                (l.1 ∘ eL, r.2 ∘ eR) *
              walshRegionalCrop regions sites capR capL
                (fun w => walshGlobalOperand true good Γ Ξ (walshTransformBand right') run w.1 w.2)
                (r.1 ∘ eR, l.2 ∘ eL))) =
      4^(M+k) * ∑ h, left QL normalL aL h * right QR normalR aR h := by
  exact walshRegionalCatalogRunBatch_correct good
    (walshCatalogBlock good (walshCatalogCodes good) rfl) (walshCatalogSlot (walshCatalogCodes good))
    (walshCatalogSlot_correct good) Γ Ξ left right QL QR hL hR hgL hgR hrL hrR
    normalL normalR aL aR shiftsL shiftsR regions sites capL capR coverL coverR

open Classical in
/-- Split each materialized regional run into the low and high numerators
at any scheduled cutoff, and recover the scaled component product. -/
theorem walshRegionalSortedCatalogLowHigh_correct {R : Type} [CommRing R] {M k : ℕ} {Region : Type*}
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : WalshBandTransform R M k) (QL QR : WalshBandBlock M k)
    (hL : QL ∈ good) (hR : QR ∈ good)
    (hgL : binaryLocatorGood (Γ,Ξ) QL = true) (hgR : binaryLocatorGood (Γ,Ξ) QR = true)
    (hrL : goodRestriction (binaryLocatorIndex M k QL) Γ = true)
    (hrR : goodRestriction (binaryLocatorIndex M k QR) Γ = true)
    (normalL normalR aL aR : Fin k → Bool)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (capL capR : Region → ℕ)
    (cutoff : Fin shiftsL.length → Fin shiftsR.length → ℤ → ℕ)
    (coverL : ∀ q, ∃ s ∈ shiftsL, walshRegionalTranslationGood Γ QL regions sites capL
      (walshVectorEquiv M q) s = true)
    (coverR : ∀ q, ∃ t ∈ shiftsR, walshRegionalTranslationGood Γ QR regions sites capR
      (walshVectorEquiv M q) t = true) :
    let signsL := (walshVectorEquiv k).symm ((walshOuterRestriction Ξ QL)ᵀ *ᵥ walshVectorEquiv k aR)
    let signsR := (walshVectorEquiv k).symm ((walshOuterRestriction Ξ QR)ᵀ *ᵥ walshVectorEquiv k aL)
    let codes := walshCatalogCodes good
    let routesL := walshRegionalRouteTable Γ QL regions sites capL shiftsL
    let routesR := walshRegionalRouteTable Γ QR regions sites capR shiftsR
    (∑ i : Fin shiftsL.length, ∑ j : Fin shiftsR.length,
      let left' := walshCachedRegionalCatalogBand left
        (walshCatalogBlock good codes rfl) (walshCatalogSlot codes) routesL routesR shiftsL shiftsR i j
      let right' := walshTranslatedBand right (shiftsL.get i) (shiftsR.get j)
      ∑ run ∈ Finset.Icc (-((M+k : ℕ) : ℤ)) (M+k : ℕ),
        let leftRaw := walshRegionalCrop regions sites capL capR
          (fun w => walshGlobalOperand false good Γ Ξ left' run w.1 w.2)
        let rightRaw := walshRegionalCrop regions sites capR capL
          (fun w => walshGlobalOperand true good Γ Ξ (walshTransformBand right') run w.1 w.2)
        let factors := lowRunRawFactors (fun a b => leftRaw (a,b)) (fun a b => rightRaw (a,b))
          QL QR normalL normalR signsL signsR
        lowRunNumerator factors (cutoff i j run) + highRunNumerator factors (cutoff i j run)) =
      4^(M+k) * ∑ h, left QL normalL aL h * right QR normalR aR h := by
  dsimp only
  simp_rw [lowHighRawRun_sum]
  simp_rw [Finset.sum_comm (s := Finset.Icc (-((M+k : ℕ) : ℤ)) (M+k : ℕ))
    (t := (Finset.univ : Finset (AlignedRawHalf M k)))]
  exact walshRegionalSortedCatalogRunBatch_correct good Γ Ξ left right QL QR hL hR hgL hgR hrL hrR
    normalL normalR aL aR shiftsL shiftsR regions sites capL capR coverL coverR

theorem walshRegionalSortedCatalogLowHigh_singleton_correct {R : Type} [CommRing R] {M k : ℕ} {Region : Type*}
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : WalshBandTransform R M k) (QL QR : WalshBandBlock M k)
    (hL : QL ∈ good) (hR : QR ∈ good)
    (hgL : binaryLocatorGood (Γ,Ξ) QL = true) (hgR : binaryLocatorGood (Γ,Ξ) QR = true)
    (hrL : goodRestriction (binaryLocatorIndex M k QL) Γ = true)
    (hrR : goodRestriction (binaryLocatorIndex M k QR) Γ = true)
    (normalL normalR aL aR : Fin k → Bool)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (capL capR : Region → ℕ)
    (cutoff : Fin shiftsL.length → Fin shiftsR.length → ℤ → ℕ)
    (coverL : ∀ q, ∃ s ∈ shiftsL, walshRegionalTranslationGood Γ QL regions sites capL
      (walshVectorEquiv M q) s = true)
    (coverR : ∀ q, ∃ t ∈ shiftsR, walshRegionalTranslationGood Γ QR regions sites capR
      (walshVectorEquiv M q) t = true) :
    let signsL := (walshVectorEquiv k).symm ((walshOuterRestriction Ξ QL)ᵀ *ᵥ walshVectorEquiv k aR)
    let signsR := (walshVectorEquiv k).symm ((walshOuterRestriction Ξ QR)ᵀ *ᵥ walshVectorEquiv k aL)
    let codes := walshCatalogCodes good
    let routesL := walshRegionalRouteTable Γ QL regions sites capL shiftsL
    let routesR := walshRegionalRouteTable Γ QR regions sites capR shiftsR
    (∑ i : Fin shiftsL.length, ∑ j : Fin shiftsR.length,
      let left' := walshCachedRegionalCatalogBand left
        (walshCatalogBlock good codes rfl) (walshCatalogSlot codes) routesL routesR shiftsL shiftsR i j
      let right' := walshTranslatedBand right (shiftsL.get i) (shiftsR.get j)
      ∑ run ∈ Finset.Icc (-((M+k : ℕ) : ℤ)) (M+k : ℕ),
        let leftRaw := walshRegionalCrop regions sites capL capR
          (fun w => walshGlobalOperand false {QL} Γ Ξ left' run w.1 w.2)
        let rightRaw := walshRegionalCrop regions sites capR capL
          (fun w => walshGlobalOperand true {QR} Γ Ξ (walshTransformBand right') run w.1 w.2)
        let factors := lowRunRawFactors (fun a b => leftRaw (a,b)) (fun a b => rightRaw (a,b))
          QL QR normalL normalR signsL signsR
        lowRunNumerator factors (cutoff i j run) + highRunNumerator factors (cutoff i j run)) =
      4^(M+k) * ∑ h, left QL normalL aL h * right QR normalR aR h := by
  refine Eq.trans ?_ (walshRegionalSortedCatalogLowHigh_correct good Γ Ξ left right QL QR
    hL hR hgL hgR hrL hrR normalL normalR aL aR shiftsL shiftsR regions sites capL capR
    cutoff coverL coverR)
  dsimp only
  simp_rw [lowHighRawRun_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun run _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun r _ => ?_
  simp only [walshRegionalCrop]
  split_ifs <;> first
    | exact (walshGlobalPairRunTerm_eq_singleton good Γ Ξ _ _ QL QR hL hR
        normalL normalR _ _ l r run).symm
    | simp

open Classical in
/-- A window contained in one of the globally cropped regions can use
that region's caps after translating from physical to locator indices. -/
theorem lowRunWalshRegionalCrop_subwindow {R : Type*} [CommRing R] {M k : ℕ}
    {Region : Type*} (right : Bool) (operand : WalshOperandWords (M+k) → R)
    (normalPosition oppositePosition : Fin M ⊕ Fin k ≃ Fin (M+k))
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k)))
    (normalCap oppositeCap : Region → ℕ) (rn ro : Region) (hrn : rn ∈ regions) (hro : ro ∈ regions)
    (channel : Finset (LowRunSite M))
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside]
    (hn : ∀ j : Fin k, inside (.inl j) → normalPosition (.inr j) ∈ sites rn)
    (ho : ∀ j : Fin k, inside (.inr j) → oppositePosition (.inr j) ∈ sites ro)
    (labels : Fin k ⊕ Fin k → Bool × Bool) :
    let raw : AlignedRawHalf M k → R := fun w =>
      walshRegionalCrop regions sites normalCap oppositeCap operand
        (w.1 ∘ normalPosition.symm, w.2 ∘ oppositePosition.symm)
    lowWindowRestrictedMixedRead inside (normalCap rn + oppositeCap ro) labels
      (lowRunChannelRoot right raw channel) =
    lowRunChannelPolynomial right
      (fun w => raw w *
        ((∏ j, lowRunOuterNormal (labels ∘ Sum.inl) w j) *
          ∏ j, lowRunOuterOpposite (labels ∘ Sum.inr) w j)) channel := by
  dsimp only
  let normalSites := (sites rn).map normalPosition.symm.toEmbedding
  let oppositeSites := (sites ro).map oppositePosition.symm.toEmbedding
  apply lowRunRegionCroppedChannel_subwindow right _ channel inside normalSites oppositeSites
  · intro j hj
    exact Finset.mem_map.mpr ⟨_, hn j hj, normalPosition.symm_apply_apply _⟩
  · intro j hj
    exact Finset.mem_map.mpr ⟨_, ho j hj, oppositePosition.symm_apply_apply _⟩
  · intro w h
    unfold walshRegionalCrop at h
    split at h
    · rename_i hc
      exact ⟨(walshRegionalRare_card normalPosition (sites rn) w.1 3).symm.trans_le (hc rn hrn).1,
        (walshRegionalRare_card oppositePosition (sites ro) w.2 2).symm.trans_le (hc ro hro).2⟩
    · exact (h rfl).elim

/-- Ordinary outer positions whose two physical locator coordinates
belong to the respective designated regions. -/
def lowRunRegionalOrdinarySites {M k : ℕ} (QL QR : WalshBandBlock M k)
    (normalSites oppositeSites : Finset (Fin (M+k))) : Finset (Fin k ⊕ Fin k) :=
  ((Finset.univ : Finset (Fin k)).filter
    (fun j => binaryLocatorIndex M k QL (.inr j) ∈ normalSites)).disjSum
    ((Finset.univ : Finset (Fin k)).filter
      (fun j => binaryLocatorIndex M k QR (.inr j) ∈ oppositeSites))

private theorem lowRunOrdinarySites_card {M k : ℕ} (Q : WalshBandBlock M k)
    (sites : Finset (Fin (M+k))) :
    ((Finset.univ : Finset (Fin k)).filter
      (fun j => binaryLocatorIndex M k Q (.inr j) ∈ sites)).card =
        sites.card - (sites ∩ Q.val).card := by
  let e := binaryLocatorIndex M k Q
  let embed : Fin k ↪ Fin (M+k) := Function.Embedding.inr.trans e.toEmbedding
  have hmap :
      ((Finset.univ : Finset (Fin k)).filter (fun j => e (.inr j) ∈ sites)).map embed =
        sites \ Q.val := by
    ext z
    obtain ⟨j, rfl⟩ := e.surjective z
    cases j with
    | inl j =>
      rw [Finset.mem_sdiff]
      constructor
      · intro hz
        obtain ⟨u, _, hu⟩ := Finset.mem_map.mp hz
        have hh : Sum.inr u = Sum.inl j := e.injective hu
        cases hh
      · intro hz
        exact (hz.2 (binaryLocatorIndex_left M k Q j)).elim
    | inr j =>
      rw [Finset.mem_sdiff]
      constructor
      · intro hz
        obtain ⟨u, hu, he⟩ := Finset.mem_map.mp hz
        have he' : e (.inr u) = e (.inr j) := he
        exact ⟨he' ▸ (Finset.mem_filter.mp hu).2, binaryLocatorIndex_right M k Q j⟩
      · intro hz
        exact Finset.mem_map.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz.1⟩, rfl⟩
  have hc := Finset.card_sdiff_add_card_inter sites Q.val
  rw [← hmap, Finset.card_map] at hc
  change ((Finset.univ : Finset (Fin k)).filter (fun j => e (.inr j) ∈ sites)).card = _
  omega

theorem lowRunRegionalOrdinarySites_card {M k : ℕ} (QL QR : WalshBandBlock M k)
    (normalSites oppositeSites : Finset (Fin (M+k))) :
    (lowRunRegionalOrdinarySites QL QR normalSites oppositeSites).card =
      (normalSites.card - (normalSites ∩ QL.val).card) +
        (oppositeSites.card - (oppositeSites ∩ QR.val).card) := by
  rw [lowRunRegionalOrdinarySites, Finset.card_disjSum, lowRunOrdinarySites_card,
    lowRunOrdinarySites_card]

/-- Choose the first window coordinates in the fixed order on ordinary sites. -/
def lowRunRegionalWindow {M k : ℕ} (QL QR : WalshBandBlock M k)
    (normalSites oppositeSites : Finset (Fin (M+k))) (size : ℕ) :
    Finset (Fin k ⊕ Fin k) :=
  let ordinary := lowRunRegionalOrdinarySites QL QR normalSites oppositeSites
  let rank : Fin k ⊕ Fin k ≃ Fin (k+k) := finSumFinEquiv
  (((ordinary.map rank.toEmbedding).sort.take size).toFinset).map rank.symm.toEmbedding

theorem lowRunRegionalWindow_spec {M k : ℕ} (QL QR : WalshBandBlock M k)
    (normalSites oppositeSites : Finset (Fin (M+k))) (size : ℕ)
    (hsize : size ≤ (normalSites.card - (normalSites ∩ QL.val).card) +
        (oppositeSites.card - (oppositeSites ∩ QR.val).card)) :
    let window := lowRunRegionalWindow QL QR normalSites oppositeSites size
    window.card = size ∧
      (∀ j, Sum.inl j ∈ window → binaryLocatorIndex M k QL (.inr j) ∈ normalSites) ∧
      (∀ j, Sum.inr j ∈ window → binaryLocatorIndex M k QR (.inr j) ∈ oppositeSites) := by
  dsimp only
  let ordinary := lowRunRegionalOrdinarySites QL QR normalSites oppositeSites
  let rank : Fin k ⊕ Fin k ≃ Fin (k+k) := finSumFinEquiv
  let ordered := (ordinary.map rank.toEmbedding).sort
  have hsub : lowRunRegionalWindow QL QR normalSites oppositeSites size ⊆ ordinary := by
    intro x hx
    obtain ⟨y, hy, hyx⟩ := Finset.mem_map.mp hx
    have hm : y ∈ ordinary.map rank.toEmbedding :=
      (Finset.mem_sort _).mp (List.mem_of_mem_take (List.mem_toFinset.mp hy))
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hm
    have he : z = x := (rank.symm_apply_apply z).symm.trans hyx
    exact he ▸ hz
  refine ⟨?_, ?_, ?_⟩
  · change (((ordered.take size).toFinset).map rank.symm.toEmbedding).card = size
    rw [Finset.card_map, List.toFinset_card_of_nodup ((Finset.sort_nodup _ _).take),
      List.length_take]
    simp only [ordered, Finset.length_sort, Finset.card_map]
    exact min_eq_left ((lowRunRegionalOrdinarySites_card QL QR normalSites oppositeSites).symm ▸ hsize)
  · intro j hj
    exact (Finset.mem_filter.mp (Finset.inl_mem_disjSum.mp (hsub hj))).2
  · intro j hj
    exact (Finset.mem_filter.mp (Finset.inr_mem_disjSum.mp (hsub hj))).2

/-- The scheduled window saves one label bit per selected ordinary
coordinate in the group key. -/
theorem lowRunRegionalWindow_groups {M k : ℕ} (QL QR : WalshBandBlock M k)
    (normalSites oppositeSites : Finset (Fin (M+k))) (size : ℕ)
    (hsize : size ≤ (normalSites.card - (normalSites ∩ QL.val).card) +
        (oppositeSites.card - (oppositeSites ∩ QR.val).card)) :
    let window := lowRunRegionalWindow QL QR normalSites oppositeSites size
    Fintype.card (LowWindowMixedGroup (fun i => i ∈ window)) = 2^size * 4^(2*k-size) := by
  dsimp only
  rw [lowWindowMixedGroup_card, Fintype.card_subtype_compl, Fintype.card_coe,
    (lowRunRegionalWindow_spec QL QR normalSites oppositeSites size hsize).1]
  simp [two_mul]

open Classical in
/-- Charge a tiled selector multiplication for each occupied window group.
The row-dependent charge counts each request exactly once. -/
theorem lowWindowOccupiedSelectorWork_le {Q G : Type*} [Fintype G] [DecidableEq G]
    (requests : Finset Q) (group : Q → G)
    (i k j r inner jobs : ℕ) (a b W : ℝ)
    (hk : 1 < k) (hinner : 0 < inner)
    (hik : i*k ≤ r) (hkj : k*j ≤ r) (hij : i*j ≤ r) (hr : 0 < r)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hW : 0 ≤ W) (hrank : (r : ℝ) ≤ (k : ℝ)^W)
    (hjobs : (inner : ℝ)^b ≤ jobs) :
    let n := (Nat.log k inner).succ
    let C : ℝ := ((2*(i*k+k*j+r)+1)*n+2 : ℕ) * (k : ℝ)^W
    (∑ g ∈ requests.image group, (tiledSelectorScalarWork i k j r n
        (requests.filter (fun q => group q = g)).card jobs
        ⌊(inner : ℝ)^a⌋₊ ⌊(inner : ℝ)^b⌋₊ : ℝ)) ≤
      8*C*(jobs : ℝ)*
        ((min requests.card (Fintype.card G) : ℝ)*(inner : ℝ)^(W-b) +
          (requests.card : ℝ)*(inner : ℝ)^(W-b-a)) := by
  dsimp only
  let n := (Nat.log k inner).succ
  let C : ℝ := ((2*(i*k+k*j+r)+1)*n+2 : ℕ) * (k : ℝ)^W
  let rows := fun g => (requests.filter (fun q => group q = g)).card
  have hrows : (∑ g ∈ requests.image group, (rows g : ℝ)) = requests.card := by
    exact_mod_cast (Finset.card_eq_sum_card_fiberwise
      (show Set.MapsTo group (requests : Set Q) (requests.image group : Set G) from
        fun q hq => Finset.mem_image_of_mem _ hq)).symm
  have hgroups : (requests.image group).card ≤ min requests.card (Fintype.card G) :=
    le_min Finset.card_image_le (Finset.card_le_univ _)
  have hgR : ((requests.image group).card : ℝ) ≤ (min requests.card (Fintype.card G) : ℝ) := by
    exact_mod_cast hgroups
  calc
    _ ≤ ∑ g ∈ requests.image group, 8*C*(jobs : ℝ)*
        ((inner : ℝ)^(W-b)+(rows g : ℝ)*(inner : ℝ)^(W-b-a)) :=
      Finset.sum_le_sum fun g _ => tiledSelectorScalarWork_log_le i k j r (rows g) inner jobs a b W
        hk hinner hik hkj hij hr ha hb hW hrank hjobs
    _ = 8*C*(jobs : ℝ)*(((requests.image group).card : ℝ)*(inner : ℝ)^(W-b) +
        (requests.card : ℝ)*(inner : ℝ)^(W-b-a)) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, hrows]
      simp
    _ ≤ _ := by
      gcongr

/-- The materialized selector has one coordinate per rare subset of
the scheduled window, including the empty subset. -/
theorem lowRunRegionalWindow_columns {M k : ℕ} (QL QR : WalshBandBlock M k)
    (normalSites oppositeSites : Finset (Fin (M+k))) (size cap : ℕ)
    (hsize : size ≤ (normalSites.card - (normalSites ∩ QL.val).card) +
        (oppositeSites.card - (oppositeSites ∩ QR.val).card)) :
    let window := lowRunRegionalWindow QL QR normalSites oppositeSites size
    Fintype.card (LowWindowCoordinate (↥window) cap) =
      APSP.PriceCertificate.binaryBallVolume size cap := by
  dsimp only
  rw [lowWindowCoordinate_card, Fintype.card_coe,
    (lowRunRegionalWindow_spec QL QR normalSites oppositeSites size hsize).1,
    APSP.PriceCertificate.binaryBallVolume_eq_sum_choose]

/-- The binomial column count has an explicit entropy upper bound in
the sub-half rare-cap regime. -/
theorem lowRunRegionalWindow_columns_entropy {M k : ℕ} (QL QR : WalshBandBlock M k)
    (normalSites oppositeSites : Finset (Fin (M+k))) (size cap : ℕ)
    (hsize : size ≤ (normalSites.card - (normalSites ∩ QL.val).card) +
        (oppositeSites.card - (oppositeSites ∩ QR.val).card))
    (hcap : cap ≤ size / 2) :
    let window := lowRunRegionalWindow QL QR normalSites oppositeSites size
    (Fintype.card (LowWindowCoordinate (↥window) cap) : ℝ) ≤
      ((cap : ℝ)+1) * Real.exp (APSP.PriceCertificate.selectionEntropy size cap) := by
  dsimp only
  rw [lowRunRegionalWindow_columns QL QR normalSites oppositeSites size cap hsize]
  exact APSP.PriceCertificate.binaryBallVolume_entropy_upper size cap hcap

open Classical in
/-- For each additive integer observation of the stored entries, the
verified tiled multiplier computes the same observation of every window
read. The input selector uses only integer zero and one. -/
theorem lowWindowGroupTiledObserved_correct
    {N O R : Type*} [Fintype N] [Fintype O] [DecidableEq N] [DecidableEq O] [CommRing R]
    {i base j rank rows inner jobs : ℕ}
    (F : ScaledIntegerSelectorFormula i base j rank) (a b : ℝ)
    (hk : 1 < base) (hinner : 0 < inner) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hi : (i : ℝ) = (base : ℝ)^a) (hj : (j : ℝ) = (base : ℝ)^b)
    (inside : N ⊕ O → Prop) [DecidablePred inside] (cap : ℕ)
    (coordinate : Fin inner ≃ LowWindowCoordinate {u // inside u} cap)
    (group : LowWindowMixedGroup inside)
    (labels : Fin rows → N ⊕ O → Bool × Bool)
    (hgroup : ∀ q, lowWindowMixedGroupKey inside (labels q) = group)
    (raw : Fin jobs → ((u : N ⊕ O) → LowWindowLetter u) → R) (observe : R →+ ℤ) :
    let anchor := lowWindowMixedGroupAnchor inside group
    let selector : Matrix (Fin rows) (Fin inner) ℤ :=
      fun q s => lowWindowSelectorRow cap
        (Finset.univ.filter fun u : {u // inside u} => lowWindowMixedActive (labels q) u.val = true)
        (coordinate s)
    let stored : Matrix (Fin inner) (Fin jobs) ℤ :=
      fun s job => observe (lowWindowStoredVector cap group.1
        (lowWindowForward (fun u => lowWindowMixedBasis u.val)
          (lowWindowRestrictedRaw inside (fun u => lowWindowMixedWeight anchor u.val) (raw job)))
        (coordinate s))
    let n := (Nat.log base inner).succ
    let height := ⌊(inner : ℝ)^a⌋₊
    let width := ⌊(inner : ℝ)^b⌋₊
    ∃ (hh : 0 < height) (hw : 0 < width) (hrows : height ≤ i^n) (hcols : width ≤ j^n),
      ∀ q job, F.tiledProduct n height width hh hw hrows hcols selector stored q job =
        observe (lowWindowRestrictedMixedRead inside cap (labels q) (raw job)) := by
  dsimp only
  let anchor := lowWindowMixedGroupAnchor inside group
  let active q := Finset.univ.filter fun u : {u // inside u} =>
    lowWindowMixedActive (labels q) u.val = true
  let data (s : LowWindowCoordinate {u // inside u} cap) (job : Fin jobs) :=
    lowWindowStoredVector cap group.1
      (lowWindowForward (fun u => lowWindowMixedBasis u.val)
        (lowWindowRestrictedRaw inside (fun u => lowWindowMixedWeight anchor u.val) (raw job))) s
  let A : Matrix (Fin rows) (Fin inner) ℤ := fun q s => lowWindowSelectorRow cap (active q) (coordinate s)
  let B : Matrix (Fin inner) (Fin jobs) ℤ := fun s job => observe (data (coordinate s) job)
  obtain ⟨hh, hw, hrows, hcols, hprod⟩ := F.tiledProduct_log_correct a b hk hinner ha hb hi hj A B
  refine ⟨hh, hw, hrows, hcols, ?_⟩
  intro q job
  change F.tiledProduct _ _ _ hh hw hrows hcols A B q job = _
  rw [hprod]
  have hread := lowWindowRestrictedMixedMatrix_group inside cap group labels raw ⟨q, hgroup q⟩ job
  dsimp only at hread
  rw [← hread]
  change (∑ s : Fin inner, lowWindowSelectorRow cap (active q) (coordinate s) *
    observe (data (coordinate s) job)) =
    observe (∑ s : LowWindowCoordinate {u // inside u} cap,
      lowWindowSelectorRow cap (active q) s * data s job)
  rw [coordinate.sum_comp (fun s => lowWindowSelectorRow cap (active q) s * observe (data s job)), map_sum]
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : s.val ⊆ active q <;> simp [lowWindowSelectorRow, h]

open Classical in
/-- The occupied-group charge for deterministic regional windows uses
the exact rare-subset column count and the concrete group-key count. -/
theorem lowRunRegionalWindow_selectorWork_le {M k : ℕ} {Q : Type*}
    (QL QR : WalshBandBlock M k) (normalSites oppositeSites : Finset (Fin (M+k)))
    (size cap : ℕ)
    (hsize : size ≤ (normalSites.card - (normalSites ∩ QL.val).card) +
        (oppositeSites.card - (oppositeSites ∩ QR.val).card))
    (requests : Finset Q) (labels : Q → Fin k ⊕ Fin k → Bool × Bool)
    (i base j r jobs : ℕ) (a b W : ℝ)
    (hk : 1 < base) (hik : i*base ≤ r) (hkj : base*j ≤ r) (hij : i*j ≤ r) (hr : 0 < r)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hW : 0 ≤ W) (hrank : (r : ℝ) ≤ (base : ℝ)^W)
    (hjobs : (APSP.PriceCertificate.binaryBallVolume size cap : ℝ)^b ≤ jobs) :
    let window := lowRunRegionalWindow QL QR normalSites oppositeSites size
    let group := fun q => lowWindowMixedGroupKey (fun u => u ∈ window) (labels q)
    let inner := Fintype.card (LowWindowCoordinate (↥window) cap)
    let n := (Nat.log base inner).succ
    let C : ℝ := ((2*(i*base+base*j+r)+1)*n+2 : ℕ) * (base : ℝ)^W
    (∑ g ∈ requests.image group, (tiledSelectorScalarWork i base j r n
        (requests.filter (fun q => group q = g)).card jobs
        ⌊(inner : ℝ)^a⌋₊ ⌊(inner : ℝ)^b⌋₊ : ℝ)) ≤
      8*C*(jobs : ℝ)*
        (((min requests.card (2^size * 4^(2*k-size)) : ℕ) : ℝ)*(inner : ℝ)^(W-b) +
          (requests.card : ℝ)*(inner : ℝ)^(W-b-a)) := by
  dsimp only
  rw [lowRunRegionalWindow_columns QL QR normalSites oppositeSites size cap hsize]
  have hw := lowWindowOccupiedSelectorWork_le requests
    (fun q => lowWindowMixedGroupKey (fun u => u ∈ lowRunRegionalWindow QL QR
      normalSites oppositeSites size) (labels q))
    i base j r (APSP.PriceCertificate.binaryBallVolume size cap) jobs a b W hk
      (APSP.PriceCertificate.binaryBallVolume_pos _ _) hik hkj hij hr ha hb hW hrank hjobs
  simpa only [lowRunRegionalWindow_groups QL QR normalSites oppositeSites size hsize, Nat.cast_min] using hw

open Classical in
/-- Evaluate the low numerator from two independently chosen outer windows
using the regional caps of the raw words that each operand actually stores. -/
theorem lowRunRegionalNumerator_windows {R : Type} [CommRing R] {M k : ℕ} {Region : Type*}
    (left right : WalshOperandWords (M+k) → R) (QL QR : WalshBandBlock M k)
    (normalL normalR signsL signsR : Fin k → Bool)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (capL capR : Region → ℕ)
    (rL rR : Region) (hrL : rL ∈ regions) (hrR : rR ∈ regions)
    (insideL insideR : Fin k ⊕ Fin k → Prop) [DecidablePred insideL] [DecidablePred insideR]
    (hLN : ∀ j, insideL (.inl j) → binaryLocatorIndex M k QL (.inr j) ∈ sites rL)
    (hLO : ∀ j, insideL (.inr j) → binaryLocatorIndex M k QR (.inr j) ∈ sites rR)
    (hRN : ∀ j, insideR (.inl j) → binaryLocatorIndex M k QR (.inr j) ∈ sites rR)
    (hRO : ∀ j, insideR (.inr j) → binaryLocatorIndex M k QL (.inr j) ∈ sites rL)
    (cutoff : ℕ) (hc : cutoff ≤ Fintype.card (LowRunSite M)) :
    let eL := (binaryLocatorIndex M k QL).symm
    let eR := (binaryLocatorIndex M k QR).symm
    let cropL := walshRegionalCrop regions sites capL capR left
    let cropR := walshRegionalCrop regions sites capR capL right
    let labelsL := fun j => (normalL j, signsL j)
    let labelsR := fun j => (normalR j, signsR j)
    let readL := fun channel => lowWindowRestrictedMixedRead insideL (capL rL + capR rR)
      (Sum.elim labelsL labelsR)
      (lowRunChannelRoot false (fun w => cropL (w.1 ∘ eL, w.2 ∘ eR)) channel)
    let readR := fun channel => lowWindowRestrictedMixedRead insideR (capR rR + capL rL)
      (Sum.elim labelsR labelsL)
      (lowRunChannelRoot true (fun w => cropR (w.1 ∘ eR, w.2 ∘ eL)) channel)
    let factors := lowRunRawFactors (fun a b => cropL (a,b)) (fun a b => cropR (a,b))
      QL QR normalL normalR signsL signsR
    lowRunNumerator factors cutoff =
      ∑ d ∈ Finset.range cutoff, (lowRunResidualWeight (Fintype.card (LowRunSite M)) d cutoff : R) *
        (∑ channel ∈ (Finset.univ : Finset (LowRunSite M)).powerset.filter
            (fun (s : Finset (LowRunSite M)) => s.card < cutoff),
          X^channel.card * (readL channel * readR channel)).coeff d := by
  dsimp only
  rw [lowRunNumerator_eq _ cutoff hc]
  apply Finset.sum_congr rfl
  intro d hd
  rw [lowRunResidualPolynomial_coeff _ d cutoff (Finset.mem_range.mp hd)]
  have hL (channel : Finset (LowRunSite M)) :=
    lowRunWalshRegionalCrop_subwindow false left (binaryLocatorIndex M k QL)
      (binaryLocatorIndex M k QR) regions sites capL capR rL rR hrL hrR channel insideL hLN hLO
        (Sum.elim (fun j => (normalL j, signsL j)) (fun j => (normalR j, signsR j)))
  have hR (channel : Finset (LowRunSite M)) :=
    lowRunWalshRegionalCrop_subwindow true right (binaryLocatorIndex M k QR)
      (binaryLocatorIndex M k QL) regions sites capR capL rR rL hrR hrL channel insideR hRN hRO
        (Sum.elim (fun j => (normalR j, signsR j)) (fun j => (normalL j, signsL j)))
  simp_rw [hL, hR]
  rfl

open Classical in
/-- The deterministic regional windows supply all four containment
conditions needed by the low numerator readout. -/
theorem lowRunRegionalNumerator_scheduledWindows {R : Type} [CommRing R] {M k : ℕ} {Region : Type*}
    (left right : WalshOperandWords (M+k) → R) (QL QR : WalshBandBlock M k)
    (normalL normalR signsL signsR : Fin k → Bool)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (capL capR : Region → ℕ)
    (rL rR : Region) (hrL : rL ∈ regions) (hrR : rR ∈ regions)
    (sizeL sizeR : ℕ)
    (hsizeL : sizeL ≤ ((sites rL).card - (sites rL ∩ QL.val).card) +
      ((sites rR).card - (sites rR ∩ QR.val).card))
    (hsizeR : sizeR ≤ ((sites rR).card - (sites rR ∩ QR.val).card) +
      ((sites rL).card - (sites rL ∩ QL.val).card))
    (cutoff : ℕ) (hc : cutoff ≤ Fintype.card (LowRunSite M)) :
    let insideL := fun j => j ∈ lowRunRegionalWindow QL QR (sites rL) (sites rR) sizeL
    let insideR := fun j => j ∈ lowRunRegionalWindow QR QL (sites rR) (sites rL) sizeR
    let eL := (binaryLocatorIndex M k QL).symm
    let eR := (binaryLocatorIndex M k QR).symm
    let cropL := walshRegionalCrop regions sites capL capR left
    let cropR := walshRegionalCrop regions sites capR capL right
    let labelsL := fun j => (normalL j, signsL j)
    let labelsR := fun j => (normalR j, signsR j)
    let readL := fun channel => lowWindowRestrictedMixedRead insideL (capL rL + capR rR)
      (Sum.elim labelsL labelsR)
      (lowRunChannelRoot false (fun w => cropL (w.1 ∘ eL, w.2 ∘ eR)) channel)
    let readR := fun channel => lowWindowRestrictedMixedRead insideR (capR rR + capL rL)
      (Sum.elim labelsR labelsL)
      (lowRunChannelRoot true (fun w => cropR (w.1 ∘ eR, w.2 ∘ eL)) channel)
    let factors := lowRunRawFactors (fun a b => cropL (a,b)) (fun a b => cropR (a,b))
      QL QR normalL normalR signsL signsR
    lowRunNumerator factors cutoff =
      ∑ d ∈ Finset.range cutoff, (lowRunResidualWeight (Fintype.card (LowRunSite M)) d cutoff : R) *
        (∑ channel ∈ (Finset.univ : Finset (LowRunSite M)).powerset.filter
            (fun (s : Finset (LowRunSite M)) => s.card < cutoff),
          X^channel.card * (readL channel * readR channel)).coeff d := by
  dsimp only
  obtain ⟨_, hLN, hLO⟩ := lowRunRegionalWindow_spec QL QR (sites rL) (sites rR) sizeL hsizeL
  obtain ⟨_, hRN, hRO⟩ := lowRunRegionalWindow_spec QR QL (sites rR) (sites rL) sizeR hsizeR
  exact lowRunRegionalNumerator_windows left right QL QR normalL normalR signsL signsR
    regions sites capL capR rL rR hrL hrR _ _ hLN hLO hRN hRO cutoff hc

open Classical in
/-- Independently cropped global operands can be read through the local
window selector after reindexing. The sum of the two crop caps is a
uniform cap for any chosen subwindow. -/
theorem lowRunCroppedChannel_subwindow {R : Type} [CommRing R] {M k : ℕ}
    (right : Bool) (operand : WalshOperandWords (M+k) → R)
    (position : Fin M ⊕ Fin k ≃ Fin (M+k)) (normalCap oppositeCap : ℕ)
    (channel : Finset (LowRunSite M))
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside]
    (labels : Fin k ⊕ Fin k → Bool × Bool) :
    let raw : AlignedRawHalf M k → R := fun w =>
      highWalshCrop normalCap oppositeCap operand (w.1 ∘ position.symm, w.2 ∘ position.symm)
    lowWindowRestrictedMixedRead inside (normalCap + oppositeCap) labels
      (lowRunChannelRoot right raw channel) =
    lowRunChannelPolynomial right
      (fun w => raw w *
        ((∏ j, lowRunOuterNormal (labels ∘ Sum.inl) w j) *
          ∏ j, lowRunOuterOpposite (labels ∘ Sum.inr) w j)) channel := by
  dsimp only
  apply lowRunChannelRoot_subwindow
  intro word h outside inner
  have hc := lowRunSubwindowRare_card_le inside word outside inner
  simp only [highWalshCrop, walshRare_normal_card, walshRare_opposite_card]
  split
  · rename_i hcaps
    obtain ⟨hn, ho⟩ := hcaps
    omega
  · rfl


/-- The channel's opposite word is fixed. Only the private normal word
remains to be transformed. -/
def lowRunPrivateOpposite {M : ℕ} (right : Bool) (channel : Finset (LowRunSite M))
    (i : Fin M) : Fin 3 :=
  if (if right then Sum.inl i else Sum.inr i) ∈ channel then 2 else 0

noncomputable def lowRunPrivateNormalWeight (rare : Bool) (a : Fin 4) : ℤ[X] :=
  alignedChannelNormal rare (fun j => if j = a then 1 else 0)

theorem lowRunChannelRoot_privateFactored {M k : ℕ} (right : Bool)
    (raw : AlignedRawHalf M k → ℤ) (channel : Finset (LowRunSite M))
    (outer : LowRunOuterLetters k) :
    lowRunChannelRoot right raw channel outer =
      C ((2 : ℤ)^((Finset.univ : Finset (Fin M)).filter
        (fun i => (if right then Sum.inl i else Sum.inr i) ∉ channel)).card) *
      ∑ normal : Fin M → Fin 4,
        C (raw (lowRunJoinOuter (normal,lowRunPrivateOpposite right channel) outer)) *
          ∏ i : Fin M,
            lowRunPrivateNormalWeight (decide ((if right then Sum.inr i else Sum.inl i) ∈ channel))
              (normal i) := by
  classical
  let opposite := lowRunPrivateOpposite right channel
  let common := (Finset.univ : Finset (Fin M)).filter
    (fun i => (if right then Sum.inl i else Sum.inr i) ∉ channel)
  have hOpp (opp : Fin M → Fin 3) :
      (∏ i : Fin M, alignedChannelOpposite
        (decide ((if right then Sum.inl i else Sum.inr i) ∈ channel))
        (fun j => if j = opp i then (1 : ℤ) else 0)) =
      if opp = opposite then C ((2 : ℤ)^common.card) else 0 := by
    by_cases he : opp = opposite
    · subst opp
      rw [if_pos rfl]
      have hEach (i : Fin M) : alignedChannelOpposite
          (decide ((if right then Sum.inl i else Sum.inr i) ∈ channel))
          (fun j => if j = opposite i then (1 : ℤ) else 0) =
          if i ∈ common then C 2 else 1 := by
        by_cases hi : (if right then Sum.inl i else Sum.inr i) ∈ channel
        · simp [opposite,common,lowRunPrivateOpposite,alignedChannelOpposite,alignedChannelForms,hi]
        · simp [opposite,common,lowRunPrivateOpposite,alignedChannelOpposite,alignedChannelForms,
            alignedOppositeForm,hi]
      simp_rw [hEach]
      rw [Finset.prod_ite]
      simp [common]
    · rw [if_neg he]
      obtain ⟨i,hi⟩ : ∃ i, opp i ≠ opposite i := by
        by_contra hn
        push_neg at hn
        exact he (funext hn)
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      by_cases hc : (if right then Sum.inl i else Sum.inr i) ∈ channel
      · have hi' : opp i ≠ 2 := by simpa [opposite,lowRunPrivateOpposite,hc] using hi
        simp [alignedChannelOpposite,alignedChannelForms,hc,Ne.symm hi']
      · have hi' : opp i ≠ 0 := by simpa [opposite,lowRunPrivateOpposite,hc] using hi
        simp [alignedChannelOpposite,alignedChannelForms,alignedOppositeForm,hc,Ne.symm hi']
  rw [Finset.mul_sum]
  unfold lowRunChannelRoot
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro normal _
  have hSplit (opp : Fin M → Fin 3) :
      (∏ i : LowRunSite M,
        if lowRunSwap i = right then alignedChannelNormal (decide (i ∈ channel))
          (lowRunNormal i (lowRunJoinOuter (normal,opp) outer))
        else alignedChannelOpposite (decide (i ∈ channel))
          (lowRunOpposite i (lowRunJoinOuter (normal,opp) outer))) =
      (∏ i : Fin M, lowRunPrivateNormalWeight
        (decide ((if right then Sum.inr i else Sum.inl i) ∈ channel)) (normal i)) *
      (∏ i : Fin M, alignedChannelOpposite
        (decide ((if right then Sum.inl i else Sum.inr i) ∈ channel))
        (fun j => if j = opp i then (1 : ℤ) else 0)) := by
    have hn (i : LowRunSite M) :
        lowRunNormal i (lowRunJoinOuter (normal,opp) outer) =
          (fun j => if j = normal (Sum.elim id id i) then (1 : ℤ) else 0) := rfl
    have ho (i : LowRunSite M) :
        lowRunOpposite i (lowRunJoinOuter (normal,opp) outer) =
          (fun j => if j = opp (Sum.elim id id i) then (1 : ℤ) else 0) := rfl
    rw [Fintype.prod_sum_type]
    cases right <;> simp [lowRunSwap,hn,ho,lowRunPrivateNormalWeight,mul_comm] <;> rfl
  simp only [hSplit,hOpp]
  rw [Finset.sum_eq_single opposite]
  · simp [common,opposite] <;> ring
  · intro b _ hb
    simp [hb]
  · simp

private theorem lowRunLocalForms_abs_sum_le (a : Fin 4) (b : Fin 3) :
    (∑ label : Option (Bool × Bool),
      |alignedNormalForm label (fun i => if i = a then (1 : ℤ) else 0) *
        alignedOppositeForm label (fun i => if i = b then (1 : ℤ) else 0)|) ≤ 4 := by
  revert a b
  decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
open Classical in
/-- Both sides of a signed-run cutoff obey the same bound. At one
private site, summing the absolute weights of all five labels costs
at most four, even before the cutoff is enforced. -/
theorem lowHighRunNumerator_abs_le {M k : ℕ}
    (factors : LowRunFactors ℤ M k) (cutoff : ℕ) (B : ℤ) (hB : 0 ≤ B)
    (hL : ∀ a, |factors.left a| ≤ B) (hR : ∀ b, |factors.right b| ≤ B) :
    let bound := (12 : ℤ)^(2*(M+k)) * B^2 * 4^(2*M)
    |lowRunNumerator factors cutoff| ≤ bound ∧ |highRunNumerator factors cutoff| ≤ bound := by
  let K (a b : AlignedRawHalf M k) (i : LowRunSite M) (label : Option (Bool × Bool)) :=
    alignedNormalForm label (lowRunPairNormal i a b : Fin 4 → ℤ) *
      alignedOppositeForm label (lowRunPairOpposite i a b : Fin 3 → ℤ)
  have hLocal a b (i : LowRunSite M) : (∑ label, |K a b i label|) ≤ 4 := by
    cases i with
    | inl i =>
        unfold K lowRunPairNormal lowRunPairOpposite
        simp only [lowRunSwap,Sum.elim_inl,Bool.false_eq_true,ite_false]
        exact lowRunLocalForms_abs_sum_le (a.1 (.inl i)) (b.2 (.inl i))
    | inr i =>
        unfold K lowRunPairNormal lowRunPairOpposite
        simp only [lowRunSwap,Sum.elim_inr,ite_true]
        exact lowRunLocalForms_abs_sum_le (b.1 (.inl i)) (a.2 (.inl i))
  have hLeaf (pick : (LowRunSite M → Option (Bool × Bool)) → Prop) [DecidablePred pick]
      (a b : AlignedRawHalf M k) :
      |∑ leaf, if pick leaf then ∏ i, K a b i (leaf i) else 0| ≤ (4 : ℤ)^(2*M) := calc
    _ ≤ ∑ leaf : LowRunSite M → Option (Bool × Bool), ∏ i, |K a b i (leaf i)| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
      intro leaf _
      by_cases h : pick leaf
      · simp [h,Finset.abs_prod]
      · simpa [h,← Finset.abs_prod] using abs_nonneg (∏ i, K a b i (leaf i))
    _ = ∏ i, ∑ label, |K a b i label| := (Fintype.prod_sum (fun (i : LowRunSite M) (label : Option (Bool × Bool)) => |K a b i label|)).symm
    _ ≤ ∏ _ : LowRunSite M, (4 : ℤ) :=
      Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
        (fun i _ => hLocal a b i)
    _ = _ := by simp [two_mul]
  have hHalf : (Fintype.card (AlignedRawHalf M k) : ℤ) = (12 : ℤ)^(M+k) := by
    simp only [AlignedRawHalf,Fintype.card_prod,Fintype.card_fun,Fintype.card_sum,Fintype.card_fin]
    push_cast
    rw [← mul_pow]
    norm_num
  have hSum (pick : (LowRunSite M → Option (Bool × Bool)) → Prop) [DecidablePred pick] :
      |∑ a, ∑ b, (factors.left a*factors.right b) *
        ∑ leaf, if pick leaf then ∏ i, K a b i (leaf i) else 0| ≤
        (12 : ℤ)^(2*(M+k))*B^2*4^(2*M) := calc
    _ ≤ ∑ _a : AlignedRawHalf M k, ∑ _b : AlignedRawHalf M k, B^2*(4 : ℤ)^(2*M) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
      rw [abs_mul,abs_mul,pow_two B]
      exact mul_le_mul (mul_le_mul (hL a) (hR b) (abs_nonneg _) hB) (hLeaf pick a b)
        (abs_nonneg _) (mul_nonneg hB hB)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hHalf]
      rw [two_mul,pow_add]
      ring
  rw [lowRunNumerator_eq_leaf_sum]
  exact ⟨hSum (fun leaf => (Finset.univ.filter (fun i => leaf i ≠ none)).card < cutoff),
    hSum (fun leaf => cutoff ≤ (Finset.univ.filter (fun i => leaf i ≠ none)).card)⟩

end APSPResearch

end

/-! ### merged from `SelectorLowDotRAM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Combine two batches of selected low operands with one signed dot product. -/
def selectorLowDotBody : Stmt :=
  .set 3 (k 0) ;;
  .for 4 (v 2) (.set 3 (v 3 +' M (v 0 +' v 4) *' M (v 1 +' v 4))) ;;
  .set 0 (v 3)

def selectorLowDotTime (count : ℕ) : ℕ := 48*count+25

theorem selectorLowDot_meets
    {lim : Limits} {P : Program} {d entry left right count : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some selectorLowDotBody)
    (hspace : (lim.space : ℤ) ≤ lim.word) (hleft : left+count ≤ lim.space)
    (hright : right+count ≤ lim.space)
    (hinputs : ∀ j < count, |μ (left+j)| ≤ lim.word ∧ |μ (right+j)| ≤ lim.word)
    (hacc : (∑ j ∈ Finset.range count, |μ (left+j)*μ (right+j)|) ≤ lim.word) :
    Meets lim P entry d [left,right,count] μ (selectorLowDotTime count) (fun ret mem =>
      ret = ∑ j ∈ Finset.range count, μ (left+j)*μ (right+j) ∧ mem = μ) := by
  let term (j : ℕ) := μ (left+j)*μ (right+j)
  let sum (j : ℕ) := ∑ i ∈ Finset.range j, term i
  have hsum (j : ℕ) (hj : j ≤ count) : |sum j| ≤ lim.word :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.mpr hj) (fun i _ _ => abs_nonneg (term i))).trans hacc)
  have hterm (j : ℕ) (hj : j < count) : |term j| ≤ lim.word :=
    (Finset.single_le_sum (fun i _ => abs_nonneg (term i)) (Finset.mem_range.mpr hj)).trans hacc
  have hcount : (count : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  let Inv (j : ℕ) (σ : State) := σ = ⟨frame [left,right,count,sum j,j],μ⟩
  unfold selectorLowDotBody selectorLowDotTime
  light_set (0 : ℤ)
  refine Ends.next (48*count+10)
    ((Ends.for (Q := Inv count) Inv count 38 ?_ ?_ ?_ ?_ hcount ?_).mono le_rfl ?_)
    (by light_time)
  · simp [Inv, sum, update_frame_setLocal]
  · intro j σ hj _ hInv
    subst σ
    have hL : ((left : ℤ)+(j : ℤ)).toNat = left+j := by omega
    have hR : ((right : ℤ)+(j : ℤ)).toNat = right+j := by omega
    have hstep : sum (j+1) = sum j + μ (left+j)*μ (right+j) := Finset.sum_range_succ _ _
    obtain ⟨hl,hr⟩ := hinputs j hj
    have hlW := abs_le.mp hl
    have hrW := abs_le.mp hr
    have hsum0 := abs_le.mp (hsum j hj.le)
    have hsum1 := abs_le.mp (hsum (j+1) (by omega))
    have ht := abs_le.mp (hterm j hj)
    dsimp only [term] at ht
    light_set (sum (j+1)) using hstep,hL,hR,term
    simp [Inv, update_frame_setLocal, setLocal]
  · intro _ _ h
    exact h
  · intro j σ _ _ h
    subst σ
    light_side
  · light_time
  · intro σ h
    subst σ
    have hw := abs_le.mp (hsum count le_rfl)
    exact Ends.setTo (sum count) ⟨rfl,rfl⟩ (by light_side) (by light_time)

/-- The scalar jobs for one requested low-run degree. Channels whose shift
already exceeds the degree have no jobs. -/
def selectorLowDotChannels (M degree : ℕ) : Finset (Finset (LowRunSite M)) :=
  (Finset.univ : Finset (LowRunSite M)).powerset.filter (fun channel => channel.card ≤ degree)

abbrev SelectorLowDotJob (M degree : ℕ) :=
  Σ channel : ↥(selectorLowDotChannels M degree), Fin (degree-channel.val.card+1)

theorem selectorLowDotJob_card_le (M degree : ℕ) :
    Fintype.card (SelectorLowDotJob M degree) ≤ (selectorLowDotChannels M degree).card*(degree+1) := by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : ↥(selectorLowDotChannels M degree), (degree+1) := by
      apply Finset.sum_le_sum
      intro channel _
      rw [Fintype.card_fin]
      omega
    _ = _ := by simp

theorem selectorLowDot_residualCoefficient_eq
    {left right count M k degree cutoff : ℕ} {μ : ℕ → ℤ}
    (factors : LowRunFactors ℤ M k) (hd : degree < cutoff)
    (order : Fin count ≃ SelectorLowDotJob M degree)
    (hLeftLoad : ∀ j : Fin count, μ (left+j.val) =
      (lowRunChannelPolynomial false factors.left (order j).1.val).coeff (order j).2.val)
    (hRightLoad : ∀ j : Fin count, μ (right+j.val) =
      (lowRunChannelPolynomial true factors.right (order j).1.val).coeff
        (degree-(order j).1.val.card-(order j).2.val)) :
    (∑ j ∈ Finset.range count, μ (left+j)*μ (right+j)) = (lowRunResidualPolynomial factors).coeff degree := by
  have hsum := lowRunResidualPolynomial_coeff_sum factors degree cutoff hd
  rw [hsum, ← Fin.sum_univ_eq_sum_range]
  simp only [hLeftLoad, hRightLoad]
  let term (job : SelectorLowDotJob M degree) :=
    (lowRunChannelPolynomial false factors.left job.1.val).coeff job.2.val *
      (lowRunChannelPolynomial true factors.right job.1.val).coeff (degree-job.1.val.card-job.2.val)
  change (∑ j, term (order j)) = _
  rw [order.sum_comp term, Fintype.sum_sigma]
  let channelTerm (channel : Finset (LowRunSite M)) : ℤ :=
    ∑ i ∈ Finset.range (degree-channel.card+1),
      (lowRunChannelPolynomial false factors.left channel).coeff i *
        (lowRunChannelPolynomial true factors.right channel).coeff (degree-channel.card-i)
  calc
    _ = ∑ channel : ↥(selectorLowDotChannels M degree), channelTerm channel.val := by
      apply Finset.sum_congr rfl
      intro channel _
      exact Fin.sum_univ_eq_sum_range (fun i : ℕ =>
        (lowRunChannelPolynomial false factors.left channel.val).coeff i *
          (lowRunChannelPolynomial true factors.right channel.val).coeff (degree-channel.val.card-i)) _
    _ = ∑ channel ∈ selectorLowDotChannels M degree, channelTerm channel := Finset.sum_coe_sort _ _
    _ = _ := rfl

/-- Once the selector has written the selected left and right coefficients
in the same job order, the RAM dot product returns the low-run coefficient. -/
theorem selectorLowDot_residualCoefficient_meets
    {lim : Limits} {P : Program} {d entry left right count M k degree cutoff : ℕ} {μ : ℕ → ℤ}
    (factors : LowRunFactors ℤ M k) (hd : degree < cutoff)
    (order : Fin count ≃ SelectorLowDotJob M degree)
    (he : P[entry]? = some selectorLowDotBody)
    (hspace : (lim.space : ℤ) ≤ lim.word) (hleft : left+count ≤ lim.space)
    (hright : right+count ≤ lim.space)
    (hinputs : ∀ j < count, |μ (left+j)| ≤ lim.word ∧ |μ (right+j)| ≤ lim.word)
    (hacc : (∑ j ∈ Finset.range count, |μ (left+j)*μ (right+j)|) ≤ lim.word)
    (hLeftLoad : ∀ j : Fin count, μ (left+j.val) =
      (lowRunChannelPolynomial false factors.left (order j).1.val).coeff (order j).2.val)
    (hRightLoad : ∀ j : Fin count, μ (right+j.val) =
      (lowRunChannelPolynomial true factors.right (order j).1.val).coeff
        (degree-(order j).1.val.card-(order j).2.val)) :
    Meets lim P entry d [left,right,count] μ (selectorLowDotTime count) (fun ret mem =>
      ret = (lowRunResidualPolynomial factors).coeff degree ∧ mem = μ) := by
  refine (selectorLowDot_meets he hspace hleft hright hinputs hacc).mono le_rfl ?_
  rintro ret mem ⟨hret,rfl⟩
  exact ⟨hret.trans (selectorLowDot_residualCoefficient_eq factors hd order hLeftLoad hRightLoad),rfl⟩

/-- The final low contraction uses the same RAM dot product, with the
alternating residual weights and the selected coefficient array. -/
theorem selectorLowDot_numerator_meets
    {lim : Limits} {P : Program} {d entry weights coefficients M k cutoff : ℕ} {μ : ℕ → ℤ}
    (factors : LowRunFactors ℤ M k) (hc : cutoff ≤ Fintype.card (LowRunSite M))
    (he : P[entry]? = some selectorLowDotBody)
    (hspace : (lim.space : ℤ) ≤ lim.word) (hweights : weights+cutoff ≤ lim.space)
    (hcoefficients : coefficients+cutoff ≤ lim.space)
    (hinputs : ∀ j < cutoff, |μ (weights+j)| ≤ lim.word ∧ |μ (coefficients+j)| ≤ lim.word)
    (hacc : (∑ j ∈ Finset.range cutoff, |μ (weights+j)*μ (coefficients+j)|) ≤ lim.word)
    (hWeightsLoad : ∀ j < cutoff,
      μ (weights+j) = lowRunResidualWeight (Fintype.card (LowRunSite M)) j cutoff)
    (hCoeffLoad : ∀ j < cutoff, μ (coefficients+j) = (lowRunResidualPolynomial factors).coeff j) :
    Meets lim P entry d [weights,coefficients,cutoff] μ (selectorLowDotTime cutoff) (fun ret mem =>
      ret = lowRunNumerator factors cutoff ∧ mem = μ) := by
  refine (selectorLowDot_meets he hspace hweights hcoefficients hinputs hacc).mono le_rfl ?_
  rintro ret mem ⟨hret,rfl⟩
  refine ⟨hret.trans ?_,rfl⟩
  rw [lowRunNumerator_eq factors cutoff hc]
  apply Finset.sum_congr rfl
  intro j hj
  rw [hWeightsLoad j (Finset.mem_range.mp hj), hCoeffLoad j (Finset.mem_range.mp hj)]
  simp only [Int.cast_id]

end APSPResearch

end

/-! ### merged from `SelectorLowCoefficientBatch` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Materialize one low coefficient per degree, using three parallel
descriptor columns for the selected pairs and their lengths. -/
def selectorLowCoefficientBatchBody (pDot : ℕ) : Stmt :=
  .for 5 (v 0) (
    .call pDot [M (v 1 +' v 5),M (v 2 +' v 5),M (v 3 +' v 5)] 6 ;;
    .store (v 4 +' v 5) (v 6)) ;;
  .set 0 (k 0)

def selectorLowCoefficientBatchTime (count : ℕ) (len : ℕ → ℕ) : ℕ :=
  (∑ i ∈ Finset.range count, (selectorLowDotTime (len i)+50))+20

theorem selectorLowCoefficientBatchTime_le (M cutoff : ℕ) (len : ℕ → ℕ)
    (order : ∀ i : Fin cutoff, Fin (len i.val) ≃ SelectorLowDotJob M i.val) :
    selectorLowCoefficientBatchTime cutoff len ≤
      cutoff*(48*((lowRunChannels M cutoff).card*cutoff)+75)+20 := by
  unfold selectorLowCoefficientBatchTime
  apply Nat.add_le_add_right
  calc
    _ ≤ ∑ _i ∈ Finset.range cutoff, (48*((lowRunChannels M cutoff).card*cutoff)+75) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have hcard := Fintype.card_congr (order ⟨i,hi'⟩)
      rw [Fintype.card_fin] at hcard
      have hsubset : selectorLowDotChannels M i ⊆ lowRunChannels M cutoff := by
        intro channel h
        obtain ⟨hm, hle⟩ := Finset.mem_filter.mp h
        exact Finset.mem_filter.mpr ⟨hm, hle.trans_lt hi'⟩
      have hlen : len i ≤ (lowRunChannels M cutoff).card*cutoff := by
        exact (hcard.le.trans (selectorLowDotJob_card_le M i)).trans
          (Nat.mul_le_mul (Finset.card_le_card hsubset) hi')
      unfold selectorLowDotTime
      omega
    _ = _ := by simp

theorem selectorLowCoefficientBatch_meets {lim : Limits} {P : Program}
    {d entry pDot count lefts rights lengths dst : ℕ} {μ : ℕ → ℤ}
    (left right len : ℕ → ℕ)
    (he : P[entry]? = some (selectorLowCoefficientBatchBody pDot))
    (hDot : P[pDot]? = some selectorLowDotBody)
    (hLeft : ∀ i < count, μ (lefts+i) = (left i : ℤ))
    (hRight : ∀ i < count, μ (rights+i) = (right i : ℤ))
    (hLen : ∀ i < count, μ (lengths+i) = (len i : ℤ))
    (hFit : ∀ i < count, left i+len i ≤ lim.space ∧ right i+len i ≤ lim.space)
    (hInputs : ∀ i < count, ∀ j < len i, |μ (left i+j)| ≤ lim.word ∧ |μ (right i+j)| ≤ lim.word)
    (hAcc : ∀ i < count, (∑ j ∈ Finset.range (len i), |μ (left i+j)*μ (right i+j)|) ≤ lim.word)
    (hLeftSpace : lefts+count ≤ lim.space) (hRightSpace : rights+count ≤ lim.space)
    (hLenSpace : lengths+count ≤ lim.space) (hDst : dst+count ≤ lim.space)
    (hLeftSep : Apart dst count lefts count) (hRightSep : Apart dst count rights count)
    (hLenSep : Apart dst count lengths count)
    (hOperandsSep : ∀ i < count, Apart dst count (left i) (len i) ∧ Apart dst count (right i) (len i))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hDepth : d < lim.depth) :
    Meets lim P entry d [count,lefts,rights,lengths,dst] μ (selectorLowCoefficientBatchTime count len)
      (fun _ out => (∀ i < count, out (dst+i) = ∑ j ∈ Finset.range (len i), μ (left i+j)*μ (right i+j)) ∧
        SameOutside μ out dst count) := by
  apply Meets.of_body he
  unfold selectorLowCoefficientBatchBody selectorLowCoefficientBatchTime Stmt.for
  let value := fun i => ∑ j ∈ Finset.range (len i), μ (left i+j)*μ (right i+j)
  have hvalue (i : ℕ) (hi : i < count) : |value i| ≤ lim.word :=
    (Finset.abs_sum_le_sum_abs _ _).trans (hAcc i hi)
  light_set (0 : ℤ)
  let S (i : ℕ) (scratch : ℤ) : State :=
    ⟨frame [count,lefts,rights,lengths,dst,i,scratch],wrote μ dst value i⟩
  let I (i : ℕ) (σ : State) : Prop := ∃ scratch, σ = S i scratch
  have hloop : Ends lim P d (.while (v 5 <' v 0) (
      (.call pDot [M (v 1 +' v 5),M (v 2 +' v 5),M (v 3 +' v 5)] 6 ;;
        .store (v 4 +' v 5) (v 6)) ;; .set 5 (v 5 +' k 1)))
      ⟨frame [count,lefts,rights,lengths,dst,0],μ⟩
      ((∑ i ∈ Finset.range count, (selectorLowDotTime (len i)+50))+10) (I count) := by
    refine (Ends.while (Q := I count) I count (fun i => selectorLowDotTime (len i)+40)
      ?_ ?_ ?_).mono ?_ (fun _ h => h)
    · refine ⟨0,?_⟩
      dsimp [S]
      rw [wrote_zero]
      exact congrArg (fun loc => State.mk loc μ)
        (frame_append_zeros [↑count,↑lefts,↑rights,↑lengths,↑dst,0] 1).symm
    · intro i σ hi hσ
      obtain ⟨scratch,rfl⟩ := hσ
      obtain ⟨hOL,hOR⟩ := hOperandsSep i hi
      have hLeftRead : wrote μ dst value i (lefts+i) = (left i : ℤ) :=
        (wrote_rest (by unfold Apart at hLeftSep; omega)).trans (hLeft i hi)
      have hRightRead : wrote μ dst value i (rights+i) = (right i : ℤ) :=
        (wrote_rest (by unfold Apart at hRightSep; omega)).trans (hRight i hi)
      have hLenRead : wrote μ dst value i (lengths+i) = (len i : ℤ) :=
        (wrote_rest (by unfold Apart at hLenSep; omega)).trans (hLen i hi)
      have hLeftCast : ((lefts : ℤ)+(i : ℤ)).toNat = lefts+i := by omega
      have hRightCast : ((rights : ℤ)+(i : ℤ)).toNat = rights+i := by omega
      have hLenCast : ((lengths : ℤ)+(i : ℤ)).toNat = lengths+i := by omega
      have hL (j : ℕ) (hj : j < len i) : wrote μ dst value i (left i+j) = μ (left i+j) :=
        wrote_rest (by unfold Apart at hOL; omega)
      have hR (j : ℕ) (hj : j < len i) : wrote μ dst value i (right i+j) = μ (right i+j) :=
        wrote_rest (by unfold Apart at hOR; omega)
      have hbound : ∑ j ∈ Finset.range (len i), |wrote μ dst value i (left i+j)*
          wrote μ dst value i (right i+j)| ≤ lim.word := by
        refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) (hAcc i hi)
        intro j hj
        rw [hL j (Finset.mem_range.mp hj),hR j (Finset.mem_range.mp hj)]
      have hRun := selectorLowDot_meets (d := d+1) hDot hSpace (hFit i hi).1 (hFit i hi).2
        (fun j hj => by rw [hL j hj,hR j hj]; exact hInputs i hi j hj) hbound
      have hv := hvalue i hi
      refine ⟨by light_side [S],by light_side [S],?_⟩
      refine Ends.next (selectorLowDotTime (len i)+32) ?_ (by omega)
      refine Ends.callToThen hRun ?_ (by light_side [S,hLeftCast,hRightCast,hLenCast,hLeftRead,hRightRead,hLenRead])
        hDepth (by light_time)
      rintro ret _ ⟨hRet,rfl⟩
      have hRet' : ret = value i := hRet.trans (Finset.sum_congr rfl (fun j hj => by
        rw [hL j (Finset.mem_range.mp hj),hR j (Finset.mem_range.mp hj)]))
      clear hRet
      subst ret
      have hv' := abs_le.mp hv
      dsimp only [value] at hv'
      refine Ends.storeTo (dst+i) (value i) ?_ (by light_side [S,value,hv,setLocal,Nat.cast_add])
        (by light_time)
      light_set ((i+1 : ℕ) : ℤ) using S,setLocal
      exact ⟨value i,by simp [S,setLocal,Nat.cast_add,wrote_succ,value]⟩
    · intro σ hσ
      obtain ⟨scratch,rfl⟩ := hσ
      exact ⟨by light_side [S],by light_side [S],⟨scratch,rfl⟩⟩
    · simp only [Cond.cost,Expr.cost]
      have hb : (∑ i ∈ Finset.range count, (1+1+1+1+(selectorLowDotTime (len i)+40))) ≤
          ∑ i ∈ Finset.range count, (selectorLowDotTime (len i)+50) := by
        apply Finset.sum_le_sum
        intro i _
        omega
      omega
  refine Ends.pieceThen hloop ?_ (by light_time)
  rintro _ ⟨scratch,rfl⟩
  exact Ends.setTo 0 ⟨fun j hj => wrote_done (μ := μ) (dst := dst) (f := value) hj,
    sameOutside_wrote (μ := μ) (dst := dst) (f := value) (j := count) le_rfl⟩
    (by light_side [S]) (by light_time)

/-- The batch's destination is ready for `selectorLowDot_numerator_meets`
when each degree's selected pairs are loaded in its authenticated order. -/
theorem selectorLowCoefficientBatch_residuals
    {lim : Limits} {P : Program} {d entry cutoff lefts rights lengths dst M k : ℕ} {μ : ℕ → ℤ}
    (factors : LowRunFactors ℤ M k) (left right len : ℕ → ℕ)
    (order : ∀ i : Fin cutoff, Fin (len i.val) ≃ SelectorLowDotJob M i.val)
    (hLeftLoad : ∀ (i : Fin cutoff) (j : Fin (len i.val)), μ (left i.val+j.val) =
      (lowRunChannelPolynomial false factors.left (order i j).1.val).coeff (order i j).2.val)
    (hRightLoad : ∀ (i : Fin cutoff) (j : Fin (len i.val)), μ (right i.val+j.val) =
      (lowRunChannelPolynomial true factors.right (order i j).1.val).coeff
        (i.val-(order i j).1.val.card-(order i j).2.val))
    (hBatch : Meets lim P entry d [cutoff,lefts,rights,lengths,dst] μ (selectorLowCoefficientBatchTime cutoff len)
      (fun _ out => (∀ i < cutoff, out (dst+i) = ∑ j ∈ Finset.range (len i), μ (left i+j)*μ (right i+j)) ∧
        SameOutside μ out dst cutoff)) :
    Meets lim P entry d [cutoff,lefts,rights,lengths,dst] μ (selectorLowCoefficientBatchTime cutoff len)
      (fun _ out => (∀ i < cutoff, out (dst+i) = (lowRunResidualPolynomial factors).coeff i) ∧
        SameOutside μ out dst cutoff) := by
  refine hBatch.mono le_rfl ?_
  rintro _ out ⟨hout,hkeep⟩
  refine ⟨?_,hkeep⟩
  intro i hi
  let degree : Fin cutoff := ⟨i,hi⟩
  exact (hout i hi).trans (selectorLowDot_residualCoefficient_eq factors hi (order degree)
    (hLeftLoad degree) (hRightLoad degree))

end APSPResearch

end

/-! ### merged from `SelectorOccupiedGroupBounds` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open scoped BigOperators

/-- Double-count the admissible pairs before any compression or bucketing. -/
theorem selectorSumFilteredPairs {A B : Type*} (left : Finset A) (right : Finset B)
    (contains : A → B → Prop) [DecidableRel contains] :
    (∑ a ∈ left, (right.filter (contains a)).card) =
      ∑ b ∈ right, (left.filter (fun a => contains a b)).card := by
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_comm

open Classical in
/-- Occupied compressed owner groups retain the pointwise group bound, and
their summed size is the number of copy destinations divided by the exact
hidden-label multiplicity. The request set is counted independently. -/
theorem selectorOccupiedCompressedBounds {I Q : Type*} [Fintype I] [DecidableEq I]
    (owners bases : Finset (I → Option (Bool × Bool))) (requests : Finset Q)
    (fits : (I → Option (Bool × Bool)) → (I → Option (Bool × Bool)) → Prop)
    (routes : Q → (I → Option (Bool × Bool)) → Prop)
    (l d j B R : ℕ)
    (hprofile : ∀ owner ∈ owners, ∀ b ∈ bases, fits owner b →
      AlignedOwnerCopyProfile (fun _ => True) owner b l d j)
    (hclosed : ∀ owner ∈ owners, ∀ b ∈ bases, fits owner b → ∀ w,
      alignedOwnerCompressionKey owner w = alignedOwnerCompressionKey owner b →
      w ∈ bases ∧ fits owner w)
    (hcopies : ∀ b ∈ bases, (owners.filter (fun owner => fits owner b)).card ≤ B)
    (hrequests : ∀ q ∈ requests, (owners.filter (routes q)).card ≤ R) :
    let compressed := fun owner =>
      (bases.filter (fits owner)).image (alignedOwnerCompressionKey owner)
    let occupied := owners.filter (fun owner => (compressed owner).Nonempty)
    let rows := fun owner => requests.filter (fun q => routes q owner)
    (∀ owner ∈ occupied, 0 < (compressed owner).card ∧
      (compressed owner).card ≤
        let o := (alignedBasePrivateSites owner).card
        o.choose d * (Fintype.card I-o).choose l * (Fintype.card I-o-l).choose j * 3 ^ j) ∧
    (∑ owner ∈ occupied, (compressed owner).card) * 4^d ≤ bases.card*B ∧
    (∑ owner ∈ occupied, (rows owner).card) ≤ requests.card*R := by
  intro compressed occupied rows
  have hsub : occupied ⊆ owners := Finset.filter_subset _ _
  refine ⟨?_, ?_, ?_⟩
  · intro owner ho
    refine ⟨Finset.card_pos.mpr (Finset.mem_filter.mp ho).2, ?_⟩
    refine (Finset.card_le_card (Finset.image_subset_image ?_)).trans
      (alignedOwnerCopyGroup_compressed_le (fun _ => True) owner l d j)
    intro b hb
    obtain ⟨hb, hf⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprofile owner (hsub ho) b hb hf⟩
  · rw [Finset.sum_mul]
    calc
      _ = ∑ owner ∈ occupied, (bases.filter (fits owner)).card := by
        apply Finset.sum_congr rfl
        intro owner ho
        exact (alignedOwnerCompression_image_card owner _ d
          (fun b hb w hw => by
            obtain ⟨hb, hf⟩ := Finset.mem_filter.mp hb
            exact Finset.mem_filter.mpr (hclosed owner (hsub ho) b hb hf w hw))
          (fun b hb => by
            obtain ⟨hb, hf⟩ := Finset.mem_filter.mp hb
            exact (hprofile owner (hsub ho) b hb hf).2.2.1)).symm
      _ = ∑ b ∈ bases, (occupied.filter (fun owner => fits owner b)).card :=
        selectorSumFilteredPairs _ _ fits
      _ ≤ ∑ _b ∈ bases, B :=
        Finset.sum_le_sum fun b hb =>
          (Finset.card_le_card (Finset.filter_subset_filter _ hsub)).trans (hcopies b hb)
      _ = _ := by simp
  · change (∑ owner ∈ occupied, (requests.filter (fun q => routes q owner)).card) ≤ _
    rw [selectorSumFilteredPairs occupied requests (fun owner q => routes q owner)]
    calc
      _ ≤ ∑ _q ∈ requests, R :=
        Finset.sum_le_sum fun q hq =>
          (Finset.card_le_card (Finset.filter_subset_filter _ hsub)).trans (hrequests q hq)
      _ = _ := by simp


open Classical in
/-- The actual sampler's mask and label events bound destinations counted as
owner words. Each owner word determines its own mask, so the map into the
sampled mask/label pairs preserves distinct destinations. -/
theorem selectorSampledProfileDestinations_card_le {I : Type*} [Fintype I] [DecidableEq I]
    (owners : Finset (I → Option (Bool × Bool))) (sampleMasks : Finset (Finset I))
    (sampleLabels : Finset I → Finset (I → Option (Bool × Bool)))
    (event : (I → Option (Bool × Bool)) ⊕ (I → Option (Bool × Bool)))
    (b l d j₀ j₁ maskCap labelCap : ℕ)
    (hmask : (sampleMasks ∩ alignedProfileMaskLimit b l d event).card ≤ maskCap)
    (hlabel : ∀ m ∈ sampleMasks ∩ alignedProfileMaskLimit b l d event,
      (sampleLabels m ∩ alignedProfileLabelLimit m j₀ j₁ event).card ≤ labelCap) :
    let hits := owners.filter fun owner =>
      let m := alignedBasePrivateSites owner
      m ∈ sampleMasks ∩ alignedProfileMaskLimit b l d event ∧
        owner ∈ sampleLabels m ∩ alignedProfileLabelLimit m j₀ j₁ event
    hits.card ≤ maskCap*labelCap := by
  intro hits
  refine (Finset.card_le_card_of_injOn
    (fun owner => (⟨alignedBasePrivateSites owner, owner⟩ :
      Σ _ : Finset I, I → Option (Bool × Bool))) ?_ ?_).trans
    (alignedTwoStageRoute_card_le sampleMasks (alignedProfileMaskLimit b l d event)
      sampleLabels (fun m => alignedProfileLabelLimit m j₀ j₁ event) maskCap labelCap hmask hlabel)
  · intro owner ho
    exact Finset.mem_sigma.mpr (Finset.mem_filter.mp ho).2
  · intro a _ c _ h
    exact congrArg Sigma.snd h

open Classical in
/-- Copy-profile membership matches the concrete lists sent to the sampler. -/
theorem selectorSampledCopyProfile_iff {I : Type*} [Fintype I] [DecidableEq I]
    (owner base : I → Option (Bool × Bool)) (b l d j₀ j₁ : ℕ) :
    (alignedBasePrivateSites owner ∈ alignedProfileMaskLimit b l d (.inl base) ∧
      owner ∈ alignedProfileLabelLimit (alignedBasePrivateSites owner) j₀ j₁ (.inl base)) ↔
      AlignedOwnerCopyProfile (fun _ => True) owner base l d (j₀+j₁) := by
  simp [alignedProfileMaskLimit, alignedProfileLabelLimit, alignedOwnerEditMasks_spec,
    AlignedOwnerCopyProfile, and_assoc]


set_option maxHeartbeats 700000 in
open Classical in
/-- Instantiate all three aggregate bounds with the sampled profile limits.
Query IDs may share a query word, so repeated requests are counted as rows.
Base admission is a private-mask predicate, preserving full compression fibers. -/
theorem selectorOccupiedSampledProfileBounds {I Q : Type*} [Fintype I] [DecidableEq I]
    (owners : Finset (I → Option (Bool × Bool))) (requests : Finset Q)
    (query : Q → I → Option (Bool × Bool)) (admit : Finset I → Prop)
    (sampleMasks : Finset (Finset I))
    (sampleLabels : Finset I → Finset (I → Option (Bool × Bool)))
    (b l d j₀ j₁ BM BL RM RL : ℕ)
    (hBM : ∀ base, admit (alignedBasePrivateSites base) →
      (sampleMasks ∩ alignedProfileMaskLimit b l d (.inl base)).card ≤ BM)
    (hBL : ∀ base, admit (alignedBasePrivateSites base) → ∀ m ∈
      sampleMasks ∩ alignedProfileMaskLimit b l d (.inl base),
      (sampleLabels m ∩ alignedProfileLabelLimit m j₀ j₁ (.inl base)).card ≤ BL)
    (hRM : ∀ q ∈ requests,
      (sampleMasks ∩ alignedProfileMaskLimit b l d (.inr (query q))).card ≤ RM)
    (hRL : ∀ q ∈ requests, ∀ m ∈ sampleMasks ∩ alignedProfileMaskLimit b l d (.inr (query q)),
      (sampleLabels m ∩ alignedProfileLabelLimit m j₀ j₁ (.inr (query q))).card ≤ RL) :
    let accepts := fun (event : (I → Option (Bool × Bool)) ⊕ (I → Option (Bool × Bool)))
        (owner : I → Option (Bool × Bool)) =>
      let m := alignedBasePrivateSites owner
      m ∈ sampleMasks ∩ alignedProfileMaskLimit b l d event ∧
        owner ∈ sampleLabels m ∩ alignedProfileLabelLimit m j₀ j₁ event
    let bases := Finset.univ.filter (fun base => admit (alignedBasePrivateSites base))
    let compressed := fun owner =>
      (bases.filter (fun base => accepts (.inl base) owner)).image (alignedOwnerCompressionKey owner)
    let occupied := owners.filter (fun owner => (compressed owner).Nonempty)
    let rows := fun owner => requests.filter (fun q => accepts (.inr (query q)) owner)
    (∀ owner ∈ occupied, 0 < (compressed owner).card ∧
      (compressed owner).card ≤
        let o := (alignedBasePrivateSites owner).card
        o.choose d * (Fintype.card I-o).choose l * (Fintype.card I-o-l).choose (j₀+j₁) * 3^(j₀+j₁)) ∧
    (∑ owner ∈ occupied, (compressed owner).card) * 4^d ≤ bases.card*(BM*BL) ∧
    (∑ owner ∈ occupied, (rows owner).card) ≤ requests.card*(RM*RL) := by
  intro accepts bases compressed occupied rows
  have hmatch (owner base : I → Option (Bool × Bool)) :
      accepts (.inl base) owner ↔
        alignedBasePrivateSites owner ∈ sampleMasks ∧
        owner ∈ sampleLabels (alignedBasePrivateSites owner) ∧
        AlignedOwnerCopyProfile (fun _ => True) owner base l d (j₀+j₁) := by
    dsimp only [accepts]
    simp only [Finset.mem_inter]
    rw [← selectorSampledCopyProfile_iff owner base b l d j₀ j₁]
    tauto
  have result := selectorOccupiedCompressedBounds owners bases requests
    (fun owner base => accepts (.inl base) owner) (fun q owner => accepts (.inr (query q)) owner)
    l d (j₀+j₁) (BM*BL) (RM*RL)
    (fun owner _ base _ h => ((hmatch owner base).mp h).2.2)
    (fun owner _ base hb h w he => by
      have hMasks := congrArg Prod.fst he
      change alignedBasePrivateSites w = alignedBasePrivateSites base at hMasks
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [hMasks]
        exact (Finset.mem_filter.mp hb).2
      · obtain ⟨hm, hl, hp⟩ := (hmatch owner base).mp h
        exact (hmatch owner w).mpr ⟨hm, hl,
          (alignedOwnerCopyProfile_iff_of_key _ owner w base l d (j₀+j₁) he).mpr hp⟩)
    (fun base hb => by
      simpa only [accepts] using selectorSampledProfileDestinations_card_le owners sampleMasks sampleLabels (.inl base)
        b l d j₀ j₁ BM BL (hBM base (Finset.mem_filter.mp hb).2) (hBL base (Finset.mem_filter.mp hb).2))
    (fun q hq => by
      simpa only [accepts] using selectorSampledProfileDestinations_card_le owners sampleMasks sampleLabels (.inr (query q))
        b l d j₀ j₁ RM RL (hRM q hq) (hRL q hq))
  simpa only [occupied, compressed, rows, accepts] using result


/-- For Cartesian block groups, each inner dimension is the product of local
dimensions and the sum over occupied groups is the product of local sums. -/
theorem selectorCartesianGroupCounts {J : Type*} [Fintype J] [DecidableEq J]
    {G : J → Type*} [∀ j, DecidableEq (G j)]
    (localGroups : ∀ j, Finset (G j)) (size : ∀ j, G j → ℕ)
    (pointwise total : J → ℕ)
    (hsize : ∀ j g, g ∈ localGroups j → 0 < size j g ∧ size j g ≤ pointwise j)
    (htotal : ∀ j, (∑ g ∈ localGroups j, size j g) ≤ total j) :
    let groups := Fintype.piFinset localGroups
    let inner := fun g : ∀ j, G j => ∏ j, size j (g j)
    (∀ g ∈ groups, 0 < inner g ∧ inner g ≤ ∏ j, pointwise j) ∧
    (∑ g ∈ groups, inner g) ≤ ∏ j, total j := by
  intro groups inner
  constructor
  · intro g hg
    exact ⟨Finset.prod_pos fun j _ => (hsize j (g j) (Fintype.mem_piFinset.mp hg j)).1,
      Finset.prod_le_prod' fun j _ => (hsize j (g j) (Fintype.mem_piFinset.mp hg j)).2⟩
  · change (∑ g ∈ Fintype.piFinset localGroups, ∏ j, size j (g j)) ≤ _
    rw [← Finset.prod_univ_sum]
    exact Finset.prod_le_prod' fun j _ => htotal j

open Classical in
/-- Partitioning by a request's single coefficient can repeat an owner
dimension in startup. It never duplicates routed rows across coefficients,
even if the input requests visit several owners. -/
theorem selectorCoefficientGroupCounts {G Q : Type*}
    (owners : Finset G) (requests : Finset Q) (q : ℕ)
    (active : Finset (G × Fin q)) (coeff : Q → Fin q)
    (size : G → ℕ) (routes : Q → G → Prop) (R : ℕ)
    (hactive : active ⊆ owners ×ˢ Finset.univ)
    (hrows : ∀ r ∈ requests, (owners.filter (routes r)).card ≤ R) :
    (∑ group ∈ active, size group.1) ≤ q * ∑ owner ∈ owners, size owner ∧
    (∑ group ∈ active,
      (requests.filter (fun r => routes r group.1 ∧ coeff r = group.2)).card) ≤ requests.card*R := by
  constructor
  · refine (Finset.sum_le_sum_of_subset hactive).trans ?_
    rw [Finset.sum_product]
    simp [Finset.mul_sum]
  · rw [selectorSumFilteredPairs active requests (fun group r =>
      routes r group.1 ∧ coeff r = group.2)]
    calc
      _ ≤ ∑ _r ∈ requests, R := by
        apply Finset.sum_le_sum
        intro r hr
        refine (Finset.card_le_card_of_injOn Prod.fst ?_ ?_).trans (hrows r hr)
        · intro group hg
          obtain ⟨hg, ht, _⟩ := Finset.mem_filter.mp hg
          exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp (hactive hg)).1, ht⟩
        · intro a ha c hc h
          exact Prod.ext h ((Finset.mem_filter.mp ha).2.2.symm.trans (Finset.mem_filter.mp hc).2.2)
      _ = _ := by simp

open Classical in
/-- The combined request route set is contained in the Cartesian product of
its local route sets. Additional cross-block filters can only reduce it. -/
theorem selectorCartesianRequestRoutes_card_le {J : Type*} [Fintype J] [DecidableEq J]
    {G : J → Type*} [∀ j, DecidableEq (G j)]
    (localGroups : ∀ j, Finset (G j)) (routes : (∀ j, G j) → Prop)
    (localRoutes : ∀ j, G j → Prop) (routeCap : J → ℕ)
    (hroute : ∀ g ∈ Fintype.piFinset localGroups, routes g → ∀ j, localRoutes j (g j))
    (hcap : ∀ j, ((localGroups j).filter (localRoutes j)).card ≤ routeCap j) :
    ((Fintype.piFinset localGroups).filter routes).card ≤ ∏ j, routeCap j := by
  calc
    _ ≤ (Fintype.piFinset fun j => (localGroups j).filter (localRoutes j)).card := by
      apply Finset.card_le_card
      intro g hg
      obtain ⟨hg,hr⟩ := Finset.mem_filter.mp hg
      exact Fintype.mem_piFinset.mpr fun j =>
        Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mp hg j,hroute g hg hr j⟩
    _ = ∏ j, ((localGroups j).filter (localRoutes j)).card := Fintype.card_piFinset _
    _ ≤ _ := Finset.prod_le_prod' fun j _ => hcap j

open Classical in
/-- Combine local block sizes, local request routing, and coefficient
partitioning into the three finite quantities used by the grouped ledger. -/
theorem selectorCartesianCoefficientCounts {J Q : Type*} [Fintype J] [DecidableEq J]
    {G : J → Type*} [∀ j, DecidableEq (G j)]
    (localGroups : ∀ j, Finset (G j)) (requests : Finset Q) (q : ℕ)
    (active : Finset ((∀ j, G j) × Fin q)) (coeff : Q → Fin q)
    (size : ∀ j, G j → ℕ) (routes : Q → (∀ j, G j) → Prop)
    (localRoutes : Q → ∀ j, G j → Prop) (pointwise total routeCap : J → ℕ)
    (hactive : active ⊆ (Fintype.piFinset localGroups) ×ˢ Finset.univ)
    (hsize : ∀ j g, g ∈ localGroups j → 0 < size j g ∧ size j g ≤ pointwise j)
    (htotal : ∀ j, (∑ g ∈ localGroups j, size j g) ≤ total j)
    (hroute : ∀ r ∈ requests, ∀ g ∈ Fintype.piFinset localGroups, routes r g →
      ∀ j, localRoutes r j (g j))
    (hcap : ∀ r ∈ requests, ∀ j, ((localGroups j).filter (localRoutes r j)).card ≤ routeCap j) :
    let inner := fun group : (∀ j, G j) × Fin q => ∏ j, size j (group.1 j)
    let rows := fun group : (∀ j, G j) × Fin q =>
      (requests.filter (fun r => routes r group.1 ∧ coeff r = group.2)).card
    (∀ g ∈ active, 0 < inner g ∧ inner g ≤ ∏ j, pointwise j) ∧
    (∑ g ∈ active, inner g) ≤ q*(∏ j, total j) ∧
    (∑ g ∈ active, rows g) ≤ requests.card*(∏ j, routeCap j) := by
  intro inner rows
  obtain ⟨hpoint,hbase⟩ := selectorCartesianGroupCounts localGroups size pointwise total hsize htotal
  obtain ⟨hcopies,hreads⟩ := selectorCoefficientGroupCounts (Fintype.piFinset localGroups)
    requests q active coeff (fun g => ∏ j, size j (g j)) routes (∏ j, routeCap j) hactive
    (fun r hr => selectorCartesianRequestRoutes_card_le localGroups (routes r) (localRoutes r)
      routeCap (hroute r hr) (hcap r hr))
  exact ⟨fun g hg => hpoint g.1 (Finset.mem_product.mp (hactive hg)).1,
    hcopies.trans (Nat.mul_le_mul_left q hbase),hreads⟩

/-- Product bounds multiply local capacities and add their exponents. -/
theorem selectorProdCounts_le_rpow {J : Type*} (blocks : Finset J)
    (count : J → ℕ) (exponent : J → ℝ) {D : ℝ} (hD : 0 < D)
    (hcount : ∀ j ∈ blocks, (count j : ℝ) ≤ D^(exponent j)) :
    ((∏ j ∈ blocks, count j : ℕ) : ℝ) ≤ D^(∑ j ∈ blocks, exponent j) := by
  classical
  rw [Nat.cast_prod]
  have heq (s : Finset J) : (∏ j ∈ s, D^(exponent j)) = D^(∑ j ∈ s, exponent j) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, Real.rpow_add hD]
  rw [← heq]
  exact Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) hcount

open Classical in
/-- Convert the Cartesian and coefficient counts to power bounds on the
common schedule scale. Request volume is charged once, after block routing. -/
theorem selectorCartesianCoefficientRates {J Q : Type*} [Fintype J] [DecidableEq J]
    {G : J → Type*} [∀ j, DecidableEq (G j)]
    (localGroups : ∀ j, Finset (G j)) (requests : Finset Q) (q : ℕ)
    (active : Finset ((∀ j, G j) × Fin q)) (coeff : Q → Fin q)
    (size : ∀ j, G j → ℕ) (routes : Q → (∀ j, G j) → Prop)
    (localRoutes : Q → ∀ j, G j → Prop) (pointwise total routeCap : J → ℕ)
    (hactive : active ⊆ (Fintype.piFinset localGroups) ×ˢ Finset.univ)
    (hsize : ∀ j g, g ∈ localGroups j → 0 < size j g ∧ size j g ≤ pointwise j)
    (htotal : ∀ j, (∑ g ∈ localGroups j, size j g) ≤ total j)
    (hroute : ∀ r ∈ requests, ∀ g ∈ Fintype.piFinset localGroups, routes r g →
      ∀ j, localRoutes r j (g j))
    (hcap : ∀ r ∈ requests, ∀ j, ((localGroups j).filter (localRoutes r j)).card ≤ routeCap j)
    (D coeffRate requestRate : ℝ) (Z B R : J → ℝ) (hD : 0 < D)
    (hpointwise : ∀ j, (pointwise j : ℝ) ≤ D^(Z j))
    (htotalRate : ∀ j, (total j : ℝ) ≤ D^(B j))
    (hrouteRate : ∀ j, (routeCap j : ℝ) ≤ D^(R j))
    (hcoeff : (q : ℝ) ≤ D^coeffRate) (hrequests : (requests.card : ℝ) ≤ D^requestRate) :
    let inner := fun group : (∀ j, G j) × Fin q => ∏ j, size j (group.1 j)
    let rows := fun group : (∀ j, G j) × Fin q =>
      (requests.filter (fun r => routes r group.1 ∧ coeff r = group.2)).card
    (∀ g ∈ active, 0 < inner g ∧ (inner g : ℝ) ≤ D^(∑ j, Z j)) ∧
    (∑ g ∈ active, (inner g : ℝ)) ≤ D^(coeffRate+∑ j, B j) ∧
    (∑ g ∈ active, (rows g : ℝ)) ≤ D^(requestRate+∑ j, R j) := by
  intro inner rows
  obtain ⟨hgroups,hbases,hreads⟩ := selectorCartesianCoefficientCounts localGroups requests
    q active coeff size routes localRoutes pointwise total routeCap hactive hsize htotal hroute hcap
  have hpoint := selectorProdCounts_le_rpow Finset.univ pointwise Z hD (fun j _ => hpointwise j)
  have hbase := selectorProdCounts_le_rpow Finset.univ total B hD (fun j _ => htotalRate j)
  have hread := selectorProdCounts_le_rpow Finset.univ routeCap R hD (fun j _ => hrouteRate j)
  refine ⟨?_,?_,?_⟩
  · intro g hg
    exact ⟨(hgroups g hg).1, (by exact_mod_cast (hgroups g hg).2 : (inner g : ℝ) ≤ (↑(∏ j, pointwise j) : ℝ)).trans hpoint⟩
  · have hfinite : (∑ g ∈ active, (inner g : ℝ)) ≤ (q : ℝ)*((∏ j, total j : ℕ) : ℝ) := by
      exact_mod_cast hbases
    rw [Real.rpow_add hD]
    exact hfinite.trans (mul_le_mul hcoeff hbase (by positivity) (by positivity))
  · have hfinite : (∑ g ∈ active, (rows g : ℝ)) ≤
        (requests.card : ℝ)*((∏ j, routeCap j : ℕ) : ℝ) := by
      exact_mod_cast hreads
    rw [Real.rpow_add hD]
    exact hfinite.trans (mul_le_mul hrequests hread (by positivity) (by positivity))

/-- For a routed mask the query label limit has a cardinality depending only
on the query profile and the number of resolved positions. -/
theorem selectorProfileQueryLabelLimit_card {I : Type*} [Fintype I] [DecidableEq I]
    (query : I → Option (Bool × Bool)) (mask : Finset I) (b l d j₀ j₁ : ℕ)
    (hm : mask ∈ alignedProfileMaskLimit b l d (.inr query)) (hl : l ≤ b)
    (hb : b ≤ (alignedBasePrivateSites query).card) :
    (alignedProfileLabelLimit mask j₀ j₁ (.inr query)).card =
      4^((alignedBasePrivateSites query).card-b+l-d) *
        (Fintype.card I-(alignedBasePrivateSites query).card).choose j₁ * 3^j₁ := by
  classical
  let q := alignedBasePrivateSites query
  let resolved := q.card-b+l-d
  change mask ∈ q.powersetCard (q.card-resolved) at hm
  obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp hm
  have hres : resolved ≤ q.card := by
    change b ≤ q.card at hb
    unfold resolved
    omega
  have hdiff : (q \ mask).card = resolved := by
    rw [Finset.card_sdiff_of_subset hsub, hcard]
    omega
  let labels := alignedProfileLabelLimit mask j₀ j₁ (.inr query)
  let T := {owner : I → Option (Bool × Bool) // alignedBasePrivateSites owner = mask ∧
    (alignedOwnerRelabelSites query owner query false).card = j₁}
  have he : (↥labels) ≃ T :=
    Equiv.subtypeEquivRight (fun owner => by simp [labels, alignedProfileLabelLimit])
  change labels.card = 4^resolved * (Fintype.card I-q.card).choose j₁ * 3^j₁
  calc
    _ = Nat.card T := by simpa [Nat.card_eq_fintype_card] using Nat.card_congr he
    _ = _ := alignedOwnerQueryLabelList_card query mask resolved j₁ hsub hdiff

/-- The concrete indexed profile route has a uniform cap from two exact
binomial counts and the verified sampler's bound. -/
theorem AlignedLocalOwnerProfile.route_card_le_explicit {I : Type*} [Fintype I] [LinearOrder I]
    (p : AlignedLocalOwnerProfile I) (query : I → Option (Bool × Bool))
    (hquery : query ∈ p.queries) (hq : (alignedBasePrivateSites query).card = p.queryPrivate)
    (hb : p.basePrivate ≤ p.queryPrivate) :
    let margin := 5*Fintype.card I+2
    let resolved := p.queryPrivate-p.basePrivate+p.remove-p.add
    let maskBound := alignedUniformSampleBound
      (p.basePrivate.choose p.remove*p.difference.choose p.add) margin (p.queryPrivate.choose resolved)
    let labelBound := alignedUniformSampleBound
      (4^p.remove*((p.difference-p.add).choose p.privateChanges *
        (Fintype.card I-p.queryPrivate).choose p.ordinaryChanges) *
        3^(p.privateChanges+p.ordinaryChanges)) margin
      (4^resolved*(Fintype.card I-p.queryPrivate).choose p.ordinaryChanges*3^p.ordinaryChanges)
    (p.route query).card ≤ maskBound*labelBound := by
  intro margin resolved maskBound labelBound
  have hres : resolved ≤ p.queryPrivate := by
    unfold resolved
    have h := p.removeFeasible
    omega
  have hmask : (alignedProfileMaskLimit p.basePrivate p.remove p.add (.inr query)).card =
      p.queryPrivate.choose resolved := by
    change ((alignedBasePrivateSites query).powersetCard
      ((alignedBasePrivateSites query).card -
        ((alignedBasePrivateSites query).card-p.basePrivate+p.remove-p.add))).card = _
    rw [Finset.card_powersetCard, hq]
    exact Nat.choose_symm hres
  rw [show maskBound = alignedUniformSampleBound (p.basePrivate.choose p.remove *
    p.difference.choose p.add) margin
    (alignedProfileMaskLimit p.basePrivate p.remove p.add (.inr query)).card by rw [hmask]]
  apply p.route_card_le query hquery labelBound
  intro m _ hm
  rw [selectorProfileQueryLabelLimit_card query m p.basePrivate p.remove p.add
    p.privateChanges p.ordinaryChanges hm p.removeFeasible (hq.symm ▸ hb), hq]

theorem selectorProfileBaseLabelLimit_card {I : Type*} [Fintype I] [DecidableEq I]
    (base : I → Option (Bool × Bool)) (mask : Finset I) (b l d j₀ j₁ : ℕ)
    (hm : mask ∈ alignedProfileMaskLimit b l d (.inl base)) :
    (alignedProfileLabelLimit mask j₀ j₁ (.inl base)).card =
      4^l * (Fintype.card I-(alignedBasePrivateSites base).card-d).choose (j₀+j₁) *
        3^(j₀+j₁) := by
  classical
  change mask ∈ alignedOwnerEditMasks (alignedBasePrivateSites base) l d at hm
  have hm' : ((alignedBasePrivateSites base \ mask).card = l) ∧
      ((mask \ alignedBasePrivateSites base).card = d) := (alignedOwnerEditMasks_spec _ _ _ _).mp hm
  let labels := alignedProfileLabelLimit mask j₀ j₁ (.inl base)
  let T := {owner : I → Option (Bool × Bool) // alignedBasePrivateSites owner = mask ∧
    (alignedOwnerRelabelSites (fun _ => none) owner base true).card = j₀+j₁}
  have he : (↥labels) ≃ T :=
    Equiv.subtypeEquivRight (fun owner => by simp [labels, alignedProfileLabelLimit])
  calc
    _ = Nat.card T := by simpa [Nat.card_eq_fintype_card] using Nat.card_congr he
    _ = _ := alignedOwnerBaseLabelList_card base mask l d (j₀+j₁) hm'.1 hm'.2

open Classical in
/-- Derive the number of sampled owner copies of a base from the actual
two-stage sampler and the exact base-side label count. -/
theorem AlignedLocalOwnerProfile.baseCopies_card_le_explicit {I : Type*} [Fintype I] [LinearOrder I]
    (p : AlignedLocalOwnerProfile I) (base : I → Option (Bool × Bool))
    (hb : base ∈ p.bases) :
    let margin := 5*Fintype.card I+2
    let masks := alignedProfileMaskSample p.incidences p.bases p.queries p.schedule
      p.basePrivate p.difference p.remove p.add margin
    let labels := fun m => alignedProfileLabelSample p.incidences p.bases p.queries m
      p.queryPrivate p.difference p.remove p.add p.privateChanges p.ordinaryChanges margin
    let hits := (Finset.univ : Finset (I → Option (Bool × Bool))).filter fun owner =>
      let m := alignedBasePrivateSites owner
      m ∈ masks ∩ alignedProfileMaskLimit p.basePrivate p.remove p.add (.inl base) ∧
        owner ∈ labels m ∩ alignedProfileLabelLimit m p.privateChanges p.ordinaryChanges (.inl base)
    let maskLimit := alignedOwnerEditMasks (alignedBasePrivateSites base) p.remove p.add
    let labelCount := 4^p.remove *
      (Fintype.card I-(alignedBasePrivateSites base).card-p.add).choose
        (p.privateChanges+p.ordinaryChanges)*3^(p.privateChanges+p.ordinaryChanges)
    hits.card ≤
      alignedUniformSampleBound (p.basePrivate.choose p.remove*p.difference.choose p.add)
        margin maskLimit.card *
      alignedUniformSampleBound
        (4^p.remove*((p.difference-p.add).choose p.privateChanges *
          (Fintype.card I-p.queryPrivate).choose p.ordinaryChanges) *
          3^(p.privateChanges+p.ordinaryChanges)) margin labelCount := by
  intro margin masks labels hits maskLimit labelCount
  have positive := alignedProfileCoverageDenominators_pos (Fintype.card I)
    p.basePrivate p.queryPrivate p.difference p.remove p.add p.privateChanges p.ordinaryChanges
    p.removeFeasible p.addFeasible p.privateChangesFeasible p.ordinaryChangesFeasible
  have hsample := alignedTwoStageOwnerSample_profileLimits p.incidences p.bases p.queries
    p.schedule p.scheduleNodup p.scheduleComplete p.basePrivate p.queryPrivate p.difference
    p.remove p.add p.privateChanges p.ordinaryChanges margin (by dsimp [margin]; omega)
    p.incidenceProfile positive.1 positive.2
    (alignedProfileEventCount_lt_exp p.incidences p.bases p.queries)
  have hEvent : Sum.inl base ∈ p.bases.disjSum p.queries := by simpa using hb
  apply selectorSampledProfileDestinations_card_le _ masks labels (.inl base)
    p.basePrivate p.remove p.add p.privateChanges p.ordinaryChanges
  · exact Nat.le_of_lt (hsample.2.2.1 _ hEvent)
  · intro m hm
    have h := Nat.le_of_lt (hsample.2.2.2 m _ hEvent)
    rw [selectorProfileBaseLabelLimit_card base m p.basePrivate p.remove p.add
      p.privateChanges p.ordinaryChanges (Finset.mem_inter.mp hm).2] at h
    exact h

open Classical in
/-- Both local multiplicities of the concrete sampler, with no supplied
per-mask or per-label cap. Admitted base masks and request words match the
profile used to construct the sampler. -/
theorem AlignedLocalOwnerProfile.occupiedCounts {I Q : Type*} [Fintype I] [LinearOrder I]
    (p : AlignedLocalOwnerProfile I) (owners : Finset (I → Option (Bool × Bool)))
    (requests : Finset Q) (query : Q → I → Option (Bool × Bool)) (admit : Finset I → Prop)
    (hbase : ∀ base, admit (alignedBasePrivateSites base) →
      base ∈ p.bases ∧ (alignedBasePrivateSites base).card = p.basePrivate)
    (hquery : ∀ r ∈ requests, query r ∈ p.queries ∧
      (alignedBasePrivateSites (query r)).card = p.queryPrivate)
    (hb : p.basePrivate ≤ p.queryPrivate) :
    let b := p.basePrivate
    let h := p.queryPrivate
    let l := p.remove
    let d := p.add
    let j₀ := p.privateChanges
    let j₁ := p.ordinaryChanges
    let margin := 5*Fintype.card I+2
    let masks := alignedProfileMaskSample p.incidences p.bases p.queries p.schedule
      b p.difference l d margin
    let labels := fun m => alignedProfileLabelSample p.incidences p.bases p.queries m
      h p.difference l d j₀ j₁ margin
    let accepts := fun event owner =>
      let m := alignedBasePrivateSites owner
      m ∈ masks ∩ alignedProfileMaskLimit b l d event ∧
        owner ∈ labels m ∩ alignedProfileLabelLimit m j₀ j₁ event
    let bases := Finset.univ.filter (fun base => admit (alignedBasePrivateSites base))
    let compressed := fun owner =>
      (bases.filter (fun base => accepts (.inl base) owner)).image (alignedOwnerCompressionKey owner)
    let occupied := owners.filter (fun owner => (compressed owner).Nonempty)
    let rows := fun owner => requests.filter (fun r => accepts (.inr (query r)) owner)
    let maskBound := alignedUniformSampleBound (b.choose l*p.difference.choose d) margin
    let labelBound := alignedUniformSampleBound
      (4^l*((p.difference-d).choose j₀ * (Fintype.card I-h).choose j₁)*3^(j₀+j₁)) margin
    let resolved := h-b+l-d
    let BM := maskBound (b.choose l*(Fintype.card I-b).choose d)
    let BL := labelBound (4^l*(Fintype.card I-b-d).choose (j₀+j₁)*3^(j₀+j₁))
    let RM := maskBound (h.choose resolved)
    let RL := labelBound (4^resolved*(Fintype.card I-h).choose j₁*3^j₁)
    (∀ owner ∈ occupied, 0 < (compressed owner).card ∧
      (compressed owner).card ≤
        let o := (alignedBasePrivateSites owner).card
        o.choose d * (Fintype.card I-o).choose l * (Fintype.card I-o-l).choose (j₀+j₁) * 3^(j₀+j₁)) ∧
    (∑ owner ∈ occupied, (compressed owner).card)*4^d ≤ bases.card*(BM*BL) ∧
    (∑ owner ∈ occupied, (rows owner).card) ≤ requests.card*(RM*RL) := by
  intro b h l d j₀ j₁ margin masks labels accepts bases compressed occupied rows
    maskBound labelBound resolved BM BL RM RL
  have positive := alignedProfileCoverageDenominators_pos (Fintype.card I)
    b h p.difference l d j₀ j₁
    p.removeFeasible p.addFeasible p.privateChangesFeasible p.ordinaryChangesFeasible
  have sample := alignedTwoStageOwnerSample_profileLimits p.incidences p.bases p.queries
    p.schedule p.scheduleNodup p.scheduleComplete b h p.difference l d j₀ j₁ margin
    (by dsimp [margin]; omega) p.incidenceProfile positive.1 positive.2
    (alignedProfileEventCount_lt_exp p.incidences p.bases p.queries)
  refine selectorOccupiedSampledProfileBounds owners requests query admit masks labels
    b l d j₀ j₁ BM BL RM RL ?_ ?_ ?_ ?_
  · intro base hadmit
    obtain ⟨hmem,hcard⟩ := hbase base hadmit
    have hevent : Sum.inl base ∈ p.bases.disjSum p.queries := by simpa using hmem
    have hx := Nat.le_of_lt (sample.2.2.1 _ hevent)
    change _ ≤ maskBound ((alignedOwnerEditMasks (alignedBasePrivateSites base) l d).card) at hx
    rw [alignedOwnerEditMasks_card, hcard] at hx
    exact hx
  · intro base hadmit m hm
    obtain ⟨hmem,hcard⟩ := hbase base hadmit
    have hevent : Sum.inl base ∈ p.bases.disjSum p.queries := by simpa using hmem
    have hx := Nat.le_of_lt (sample.2.2.2 m _ hevent)
    rw [selectorProfileBaseLabelLimit_card base m b l d j₀ j₁ (Finset.mem_inter.mp hm).2, hcard] at hx
    exact hx
  · intro r hr
    obtain ⟨hmem,hcard⟩ := hquery r hr
    have hevent : Sum.inr (query r) ∈ p.bases.disjSum p.queries := by simpa using hmem
    have hres : resolved ≤ h := by
      unfold resolved b h l d
      have hl := p.removeFeasible
      omega
    have hx := Nat.le_of_lt (sample.2.2.1 _ hevent)
    change _ ≤ maskBound (((alignedBasePrivateSites (query r)).powersetCard
      ((alignedBasePrivateSites (query r)).card-
        ((alignedBasePrivateSites (query r)).card-b+l-d))).card) at hx
    rw [Finset.card_powersetCard, hcard, Nat.choose_symm hres] at hx
    exact hx
  · intro r hr m hm
    obtain ⟨hmem,hcard⟩ := hquery r hr
    have hevent : Sum.inr (query r) ∈ p.bases.disjSum p.queries := by simpa using hmem
    have hx := Nat.le_of_lt (sample.2.2.2 m _ hevent)
    rw [selectorProfileQueryLabelLimit_card (query r) m b l d j₀ j₁ (Finset.mem_inter.mp hm).2
      p.removeFeasible (hcard.symm ▸ hb), hcard] at hx
    exact hx

/-- The integer sampler cap obeys the positive-part rate even if the
event's limit is smaller than the common eligibility lower bound. -/
theorem selectorUniformSampleBound_le_positiveRatio (eligible margin size : ℕ)
    (he : 0 < eligible) (hm : 0 < margin) :
    (alignedUniformSampleBound eligible margin size : ℝ) ≤
      6*(margin : ℝ)*max 1 ((size : ℝ)/eligible) := by
  by_cases hs : eligible ≤ size
  · have h := alignedUniformSampleBound_le_ratio eligible margin size he hm hs
    have hReal : (alignedUniformSampleBound eligible margin size : ℝ) ≤
        6*(margin : ℝ)*((size : ℝ)/eligible) := by
      have hc := (Rat.cast_le (K := ℝ)).mpr h
      push_cast at hc
      exact hc
    exact hReal.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
  · have heQ : (0 : ℚ) < eligible := by exact_mod_cast he
    have hsQ : (size : ℚ) ≤ eligible := by exact_mod_cast (le_of_not_ge hs)
    let rate := alignedUniformSampleRate eligible margin
    have hp : rate ≤ (margin : ℚ)/eligible := min_le_right _ _
    have hpSize := mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α := ℚ) size)
    have hSize : (margin : ℚ)/eligible * size ≤ margin := by
      simpa [div_mul_cancel₀ _ heQ.ne'] using
        mul_le_mul_of_nonneg_left hsQ (by positivity : 0 ≤ (margin : ℚ)/eligible)
    have hceil : ⌈rate * (size : ℚ)⌉₊ ≤ margin := Nat.ceil_le.mpr (hpSize.trans hSize)
    have hcap : alignedUniformSampleBound eligible margin size ≤ 6*margin := by
      unfold alignedUniformSampleBound
      change 2*(⌈rate * (size : ℚ)⌉₊+margin) ≤ 6*margin
      omega
    have hcapReal : (alignedUniformSampleBound eligible margin size : ℝ) ≤ 6*(margin : ℝ) := by
      exact_mod_cast hcap
    exact hcapReal.trans (by
      simpa using (mul_le_mul_of_nonneg_left (le_max_left 1 ((size : ℝ)/eligible))
        (show (0 : ℝ) ≤ 6*margin by positivity)))

/-- Turn an entropy-derived sampling ratio into the certificate's
nonnegative routing exponent, including ceiling overhead. -/
theorem selectorUniformSampleBound_le_rpow (eligible margin size : ℕ)
    (he : 0 < eligible) (hm : 0 < margin) {D E : ℝ} (hD : 1 ≤ D)
    (hratio : (size : ℝ)/eligible ≤ D^E) :
    (alignedUniformSampleBound eligible margin size : ℝ) ≤
      6*(margin : ℝ)*D^(max 0 E) := by
  refine (selectorUniformSampleBound_le_positiveRatio eligible margin size he hm).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply max_le
  · exact Real.one_le_rpow hD (le_max_left _ _)
  · exact hratio.trans (Real.rpow_le_rpow_of_exponent_le hD (le_max_right _ _))

/-- Entropy or other ratio estimates may carry finite multiplicative
constants. The sampler preserves these constants after clipping the rate. -/
theorem selectorUniformSampleBound_le_scaledRpow (eligible margin size : ℕ)
    (he : 0 < eligible) (hm : 0 < margin) {D E C : ℝ} (hD : 1 ≤ D) (hC : 1 ≤ C)
    (hratio : (size : ℝ)/eligible ≤ C*D^E) :
    (alignedUniformSampleBound eligible margin size : ℝ) ≤
      (6*(margin : ℝ)*C)*D^(max 0 E) := by
  rw [mul_assoc]
  refine (selectorUniformSampleBound_le_positiveRatio eligible margin size he hm).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply max_le
  · have h := Real.one_le_rpow hD (le_max_left 0 E)
    simpa using mul_le_mul hC h (by norm_num : (0 : ℝ) ≤ 1) (zero_le_one.trans hC)
  · exact hratio.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hD (le_max_right _ _)) (zero_le_one.trans hC))

/-- The two-stage sampler multiplies the finite constants and adds its
clipped exponents. The same estimate applies to base copies and queries. -/
theorem selectorTwoStageSampleBound_le_scaledRpow
    (eligibleMask eligibleLabel margin maskSize labelSize : ℕ)
    (heMask : 0 < eligibleMask) (heLabel : 0 < eligibleLabel) (hm : 0 < margin)
    {D EM EL CM CL : ℝ} (hD : 1 ≤ D) (hCM : 1 ≤ CM) (hCL : 1 ≤ CL)
    (hMask : (maskSize : ℝ)/eligibleMask ≤ CM*D^EM)
    (hLabel : (labelSize : ℝ)/eligibleLabel ≤ CL*D^EL) :
    ((alignedUniformSampleBound eligibleMask margin maskSize *
      alignedUniformSampleBound eligibleLabel margin labelSize : ℕ) : ℝ) ≤
      (6*(margin : ℝ))^2*CM*CL*D^(max 0 EM+max 0 EL) := by
  rw [Nat.cast_mul]
  calc
    _ ≤ ((6*(margin : ℝ)*CM)*D^(max 0 EM)) *
        ((6*(margin : ℝ)*CL)*D^(max 0 EL)) :=
      mul_le_mul
        (selectorUniformSampleBound_le_scaledRpow eligibleMask margin maskSize heMask hm hD hCM hMask)
        (selectorUniformSampleBound_le_scaledRpow eligibleLabel margin labelSize heLabel hm hD hCL hLabel)
        (Nat.cast_nonneg _) (by positivity)
    _ = _ := by rw [Real.rpow_add (zero_lt_one.trans_le hD)]; ring

/-- The actual query route list obeys the product of the mask and label
ratio rates for its local shell profile. -/
theorem AlignedLocalOwnerProfile.route_card_le_scaledRpow {I : Type*} [Fintype I] [LinearOrder I]
    (p : AlignedLocalOwnerProfile I) (query : I → Option (Bool × Bool))
    (hquery : query ∈ p.queries) (hq : (alignedBasePrivateSites query).card = p.queryPrivate)
    (hb : p.basePrivate ≤ p.queryPrivate)
    {D EM EL CM CL : ℝ} (hD : 1 ≤ D) (hCM : 1 ≤ CM) (hCL : 1 ≤ CL) :
    let margin := 5*Fintype.card I+2
    let resolved := p.queryPrivate-p.basePrivate+p.remove-p.add
    let eligibleMask := p.basePrivate.choose p.remove*p.difference.choose p.add
    let eligibleLabel := 4^p.remove*((p.difference-p.add).choose p.privateChanges *
        (Fintype.card I-p.queryPrivate).choose p.ordinaryChanges) *
        3^(p.privateChanges+p.ordinaryChanges)
    let maskSize := p.queryPrivate.choose resolved
    let labelSize := 4^resolved*(Fintype.card I-p.queryPrivate).choose p.ordinaryChanges*
      3^p.ordinaryChanges
    (maskSize : ℝ)/eligibleMask ≤ CM*D^EM →
    (labelSize : ℝ)/eligibleLabel ≤ CL*D^EL →
    ((p.route query).card : ℝ) ≤ (6*(margin : ℝ))^2*CM*CL*D^(max 0 EM+max 0 EL) := by
  intro margin resolved eligibleMask eligibleLabel maskSize labelSize hMask hLabel
  have positive := alignedProfileCoverageDenominators_pos (Fintype.card I)
    p.basePrivate p.queryPrivate p.difference p.remove p.add p.privateChanges p.ordinaryChanges
    p.removeFeasible p.addFeasible p.privateChangesFeasible p.ordinaryChangesFeasible
  have hRoute : ((p.route query).card : ℝ) ≤
      ((alignedUniformSampleBound eligibleMask margin maskSize *
        alignedUniformSampleBound eligibleLabel margin labelSize : ℕ) : ℝ) := by
    exact_mod_cast p.route_card_le_explicit query hquery hq hb
  exact hRoute.trans (selectorTwoStageSampleBound_le_scaledRpow eligibleMask eligibleLabel margin
    maskSize labelSize positive.1 positive.2 (by dsimp [margin]; omega) hD hCM hCL hMask hLabel)

end APSPResearch

end

/-! ### merged from `SelectorSubsetPairProducer` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp

/-- The executable Cartesian product of two prescribed-size subset families.
The inner callback receives the inner coordinates and can inspect the current
outer coordinates; the outer loop advances only after the inner loop ends. -/
theorem selectorVisitAllSubsetPairs_meets {lim : Limits} {P : Program}
    {d entry pInit pOuterLoop pNested pStep pPivot pSuffix pInner pInnerLoop pEmit
      k n outerPtr l m innerPtr ctx : ℕ} {μ : ℕ → ℤ}
    (hk : k ≤ n) (hl : l ≤ m)
    (work : ℕ → ℕ → ℕ) (acc : ℕ → ℕ → (ℕ → ℤ) → Prop)
    (hentry : P[entry]? = some (selectorInitVisitSubsetsBody pInit pOuterLoop))
    (hInit : P[pInit]? = some selectorSubsetSuffixBody)
    (hOuterLoop : P[pOuterLoop]? = some (selectorVisitSubsetsBody pNested pStep))
    (hNested : P[pNested]? = some (selectorVisitNestedSubsetsBody pInner))
    (hInner : P[pInner]? = some (selectorInitVisitSubsetsBody pInit pInnerLoop))
    (hInnerLoop : P[pInnerLoop]? = some (selectorVisitSubsetsBody pEmit pStep))
    (hStep : P[pStep]? = some (selectorSubsetStepBody pPivot pSuffix))
    (hPivot : P[pPivot]? = some selectorSubsetPivotBody)
    (hSuffix : P[pSuffix]? = some selectorSubsetSuffixBody)
    (hOuterSpace : outerPtr + k ≤ lim.space) (hInnerSpace : innerPtr + l ≤ lim.space)
    (hCtxSpace : ctx+3 ≤ lim.space)
    (hApart : Apart outerPtr k innerPtr l)
    (hn : (n : ℤ) ≤ lim.word) (hm : (m : ℤ) ≤ lim.word)
    (hw : (lim.space : ℤ) ≤ lim.word) (htwo : 2 ≤ lim.word)
    (hdepth : d+5 < lim.depth)
    (hInitial : acc 0 0 μ)
    (hContext : ∀ i < n.choose k, ∀ mem, acc i 0 mem →
      mem ctx = (l : ℤ) ∧ mem (ctx+1) = (m : ℤ) ∧ mem (ctx+2) = (innerPtr : ℤ))
    (hOuterStable : ∀ i ≤ n.choose k, ∀ mem out,
      acc i 0 mem → SameOutside mem out outerPtr k → acc i 0 out)
    (hInnerStable : ∀ i < n.choose k, ∀ j ≤ m.choose l, ∀ mem out,
      acc i j mem → SameOutside mem out innerPtr l → acc i j out)
    (hRow : ∀ i < n.choose k, ∀ mem, acc i (m.choose l) mem → acc (i+1) 0 mem)
    (hEmit : ∀ i < n.choose k, ∀ j < m.choose l, ∀ mem, acc i j mem →
      (∀ x < k, mem (outerPtr+x) = ((selectorSubsetSequence hk i).coords x : ℤ)) →
      (∀ x < l, mem (innerPtr+x) = ((selectorSubsetSequence hl j).coords x : ℤ)) →
      Meets lim P pEmit (d+5) [l,innerPtr,ctx] mem (work i j) fun _ out =>
        acc i (j+1) out ∧
        (∀ x < k, out (outerPtr+x) = ((selectorSubsetSequence hk i).coords x : ℤ)) ∧
        (∀ x < l, out (innerPtr+x) = ((selectorSubsetSequence hl j).coords x : ℤ))) :
    Meets lim P entry d [k,n,outerPtr,ctx] μ
      (16*k + (∑ i ∈ Finset.range (n.choose k),
        ((16*l+(∑ j ∈ Finset.range (m.choose l), (work i j+(60*l+95)+40))+65+25)+(60*k+95)+40)) + 65)
      fun _ out => acc (n.choose k) 0 out := by
  have hctxFit : (ctx : ℤ) ≤ lim.word := by omega
  have hinnerFit : (innerPtr : ℤ) ≤ lim.word := by omega
  have hlFit : (l : ℤ) ≤ lim.word := by omega
  have hone : 1 ≤ lim.word := by omega
  apply selectorVisitAllSubsets_meets
    (fun i => (16*l+(∑ j ∈ Finset.range (m.choose l), (work i j+(60*l+95)+40))+65)+25)
    (fun i mem => acc i 0 mem)
    hentry hInit hOuterLoop hStep hPivot hSuffix
    (fun mem hf => hOuterStable 0 (by omega) _ mem hInitial hf)
    hk hOuterSpace hn hctxFit hw hone (by omega) _ hOuterStable
  intro i hi mem ha hcoords
  obtain ⟨hsize, huniverse, hptr⟩ := hContext i hi mem ha
  apply selectorVisitNestedSubsets_meets hNested hsize huniverse hptr hCtxSpace
    hlFit hm hinnerFit hw htwo (by omega)
  let row := fun j out =>
    acc i j out ∧ ∀ x < k, out (outerPtr+x) = ((selectorSubsetSequence hk i).coords x : ℤ)
  have hstable j (hj : j ≤ m.choose l) mid out (h : row j mid)
      (hf : SameOutside mid out innerPtr l) : row j out := by
    refine ⟨hInnerStable i hi j hj mid out h.1 hf, fun x hx => ?_⟩
    rw [hf (outerPtr+x) (by unfold Apart at hApart; omega)]
    exact h.2 x hx
  refine (selectorVisitAllSubsets_meets (work i) row
    hInner hInit hInnerLoop hStep hPivot hSuffix
    (fun out hf => hstable 0 (by omega) mem out ⟨ha,hcoords⟩ hf)
    hl hInnerSpace hm hctxFit hw hone (by omega) ?_ hstable).mono (by omega) ?_
  · intro j hj mid hrow hinnerCoords
    exact (hEmit i hi j hj mid hrow.1 hrow.2 hinnerCoords).mono (by omega) fun _ out h =>
      ⟨⟨h.1,h.2.1⟩, h.2.2⟩
  · intro _ out h
    exact ⟨hRow i hi out h.1, h.2⟩


/-- Read the mask-route arguments from the context of an inner subset visit.
Offsets 0–2 are the nested loop controls. Offsets 3–15 are immutable here. -/
def selectorSubsetMaskVisitBody (pRoute : ℕ) : Stmt :=
  .call pRoute
    [M (v 2 +' k 3), M (v 2 +' k 4), M (v 2 +' k 5),
     v 0, v 1, M (v 2 +' k 6), M (v 2 +' k 7), M (v 2 +' k 8),
     M (v 2 +' k 9), M (v 2 +' k 10), M (v 2 +' k 11), M (v 2 +' k 12),
     M (v 2 +' k 13), M (v 2 +' k 14), M (v 2 +' k 15)] 0

theorem selectorSubsetMaskVisit_meets {lim : Limits} {P : Program}
    {d entry pRoute add innerPtr ctx T : ℕ} {μ : ℕ → ℤ} {Q : ℤ → (ℕ → ℤ) → Prop}
    (hentry : P[entry]? = some (selectorSubsetMaskVisitBody pRoute))
    (hSpace : ctx+16 ≤ lim.space) (hWord : (lim.space : ℤ) ≤ lim.word)
    (_hAdd : (add : ℤ) ≤ lim.word) (_hPtr : (innerPtr : ℤ) ≤ lim.word)
    (hOffsets : 15 ≤ lim.word) (hDepth : d < lim.depth)
    (hFields : ∀ j, 3 ≤ j → j ≤ 15 → |μ (ctx+j)| ≤ lim.word)
    (hRoute : Meets lim P pRoute (d+1)
      [μ (ctx+3), μ (ctx+4), μ (ctx+5), add, innerPtr, μ (ctx+6),
        μ (ctx+7), μ (ctx+8), μ (ctx+9), μ (ctx+10), μ (ctx+11),
        μ (ctx+12), μ (ctx+13), μ (ctx+14), μ (ctx+15)] μ T Q) :
    Meets lim P entry d [add,innerPtr,ctx] μ (T+64) Q := by
  apply Meets.of_body hentry
  unfold selectorSubsetMaskVisitBody
  refine Ends.callTo hRoute ?_ ?_ hDepth ?_
  · intro ret out h
    exact h
  · have h3 := hFields 3 (by decide) (by decide)
    have h4 := hFields 4 (by decide) (by decide)
    have h5 := hFields 5 (by decide) (by decide)
    have h6 := hFields 6 (by decide) (by decide)
    have h7 := hFields 7 (by decide) (by decide)
    have h8 := hFields 8 (by decide) (by decide)
    have h9 := hFields 9 (by decide) (by decide)
    have h10 := hFields 10 (by decide) (by decide)
    have h11 := hFields 11 (by decide) (by decide)
    have h12 := hFields 12 (by decide) (by decide)
    have h13 := hFields 13 (by decide) (by decide)
    have h14 := hFields 14 (by decide) (by decide)
    have h15 := hFields 15 (by decide) (by decide)
    have hIndex' (z : ℤ) (hz : 0 ≤ z) : ((ctx : ℤ)+z).toNat = ctx+z.toNat := by omega
    light_side [hIndex' _ (by decide : (0 : ℤ) ≤ 3), hIndex' _ (by decide : (0 : ℤ) ≤ 4),
      hIndex' _ (by decide : (0 : ℤ) ≤ 5), hIndex' _ (by decide : (0 : ℤ) ≤ 6),
      hIndex' _ (by decide : (0 : ℤ) ≤ 7), hIndex' _ (by decide : (0 : ℤ) ≤ 8),
      hIndex' _ (by decide : (0 : ℤ) ≤ 9), hIndex' _ (by decide : (0 : ℤ) ≤ 10),
      hIndex' _ (by decide : (0 : ℤ) ≤ 11), hIndex' _ (by decide : (0 : ℤ) ≤ 12),
      hIndex' _ (by decide : (0 : ℤ) ≤ 13), hIndex' _ (by decide : (0 : ℤ) ≤ 14),
      hIndex' _ (by decide : (0 : ℤ) ≤ 15)]
  · light_time


/-- A miss has tag zero. Only a positive tag triggers the route-record sink. -/
def selectorEmitMaskVisitBody (pVisit pSink : ℕ) : Stmt :=
  .call pVisit [v 0,v 1,v 2] 3 ;;
  .ite (k 0 <' v 3) (.call pSink [v 3,v 2] 0) (.set 0 (k 0))

theorem selectorEmitMaskVisit_meets {lim : Limits} {P : Program}
    {d entry pVisit pSink add innerPtr ctx lookupTime sinkTime : ℕ}
    {μ : ℕ → ℤ} (tag : ℤ) (R : (ℕ → ℤ) → Prop) (Q : ℤ → (ℕ → ℤ) → Prop)
    (hentry : P[entry]? = some (selectorEmitMaskVisitBody pVisit pSink))
    (_hAdd : (add : ℤ) ≤ lim.word) (_hPtr : (innerPtr : ℤ) ≤ lim.word)
    (_hCtx : (ctx : ℤ) ≤ lim.word) (_hTag : |tag| ≤ lim.word)
    (_hOne : 1 ≤ lim.word) (hDepth : d < lim.depth)
    (hVisit : Meets lim P pVisit (d+1) [add,innerPtr,ctx] μ lookupTime fun ret mid =>
      ret = tag ∧ R mid)
    (hMiss : ∀ mid, R mid → tag ≤ 0 → Q 0 mid)
    (hSink : ∀ mid, R mid → 0 < tag →
      Meets lim P pSink (d+1) [tag,ctx] mid sinkTime Q) :
    Meets lim P entry d [add,innerPtr,ctx] μ (lookupTime+sinkTime+35) Q := by
  apply Meets.of_body hentry
  unfold selectorEmitMaskVisitBody
  refine Ends.callToThen hVisit ?_ ?_ hDepth ?_
  · rintro ret mid ⟨hret,hm⟩
    subst ret
    refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
    · intro hpos
      have hp : 0 < tag := by simpa [Cond.Holds, Expr.val, frame, setLocal] using hpos
      exact Ends.callTo (hSink mid hm hp) (by simp [setLocal]) (by light_side [setLocal])
        hDepth (by light_time)
    · intro hnonpos
      have hnp : tag ≤ 0 := by
        simpa [Cond.Holds, Expr.val, frame, setLocal] using hnonpos
      exact Ends.setTo 0 (by simpa [setLocal] using hMiss mid hm hnp) (by light_side) (by light_time)
  · light_side
  · light_time

/-- Append a positive hit tag into the output stream. The context stores the
cursor address and the stream base in fields 16 and 17. -/
def selectorAppendMaskTagBody : Stmt :=
  .set 2 (M (v 1 +' k 16)) ;;
  .set 3 (M (v 2)) ;;
  .set 4 (M (v 1 +' k 17)) ;;
  .store (v 4 +' v 3) (v 0) ;;
  .store (v 2) (v 3 +' k 1) ;;
  .set 0 (k 0)

theorem selectorAppendMaskTag_meets {lim : Limits} {P : Program}
    {d entry ctx cursor dst used capacity : ℕ} {μ : ℕ → ℤ} {tag : ℤ}
    (hentry : P[entry]? = some selectorAppendMaskTagBody)
    (hctx : ctx+18 ≤ lim.space) (hcursor : cursor < lim.space)
    (hdst : dst+capacity ≤ lim.space) (hused : used < capacity)
    (hsep : cursor ≠ dst+used)
    (hCursorPtr : μ (ctx+16) = (cursor : ℤ))
    (hDestPtr : μ (ctx+17) = (dst : ℤ))
    (hCursor : μ cursor = (used : ℤ))
    (hword : (lim.space : ℤ) ≤ lim.word) (hoffset : 17 ≤ lim.word)
    (htag : |tag| ≤ lim.word) :
    Meets lim P entry d [tag,ctx] μ 45 fun ret out =>
      ret = 0 ∧ out = Function.update (Function.update μ (dst+used) tag)
        cursor ((used+1 : ℕ) : ℤ) := by
  apply Meets.of_body hentry
  unfold selectorAppendMaskTagBody
  have h16 : ((ctx : ℤ)+16).toNat = ctx+16 := by omega
  have h17 : ((ctx : ℤ)+17).toNat = ctx+17 := by omega
  light_set (cursor : ℤ) using hCursorPtr,h16
  light_set (used : ℤ) using hCursor
  light_set (dst : ℤ) using hDestPtr,h17
  light_store (dst+used) tag using Nat.cast_add
  light_store cursor ((used+1 : ℕ) : ℤ) using Nat.cast_add
  exact Ends.setTo 0 (by simp) (by light_side) (by light_time)

/-- An executable catalog visit leaves the stream alone on a miss and appends
one tag on a hit. Capacity is required only for a hit. -/
theorem selectorEmitMaskTag_meets {lim : Limits} {P : Program}
    {d entry pVisit pSink add innerPtr ctx lookupTime cursor dst used capacity : ℕ}
    {μ : ℕ → ℤ} (tag : ℤ) (R : (ℕ → ℤ) → Prop)
    (hentry : P[entry]? = some (selectorEmitMaskVisitBody pVisit pSink))
    (hsink : P[pSink]? = some selectorAppendMaskTagBody)
    (hctx : ctx+18 ≤ lim.space) (hcursor : cursor < lim.space)
    (hdst : dst+capacity ≤ lim.space) (hused : 0 < tag → used < capacity)
    (hsep : 0 < tag → cursor ≠ dst+used)
    (hadd : (add : ℤ) ≤ lim.word) (hptr : (innerPtr : ℤ) ≤ lim.word)
    (hword : (lim.space : ℤ) ≤ lim.word) (hoffset : 17 ≤ lim.word)
    (htag : |tag| ≤ lim.word) (hdepth : d < lim.depth)
    (hvisit : Meets lim P pVisit (d+1) [add,innerPtr,ctx] μ lookupTime fun ret mid =>
      ret = tag ∧ R mid)
    (hframe : ∀ mid, R mid → mid (ctx+16) = (cursor : ℤ) ∧
      mid (ctx+17) = (dst : ℤ) ∧ mid cursor = (used : ℤ)) :
    Meets lim P entry d [add,innerPtr,ctx] μ (lookupTime+45+35) fun ret out =>
      ret = 0 ∧ ∃ mid, R mid ∧ out =
        if 0 < tag then Function.update (Function.update mid (dst+used) tag)
          cursor ((used+1 : ℕ) : ℤ) else mid := by
  classical
  have hctxWord : (ctx : ℤ) ≤ lim.word := by omega
  refine selectorEmitMaskVisit_meets tag R _ hentry hadd hptr hctxWord htag
    (by omega) hdepth hvisit ?_ ?_
  · intro mid hm hn
    exact ⟨rfl,mid,hm,(if_neg (not_lt.mpr hn)).symm⟩
  · intro mid hm hp
    obtain ⟨hc,hd,hu⟩ := hframe mid hm
    exact (selectorAppendMaskTag_meets hsink hctx hcursor hdst (hused hp) (hsep hp)
      hc hd hu hword hoffset htag).mono (by omega) fun ret out h =>
      ⟨h.1,mid,hm,(if_pos hp).symm ▸ h.2⟩

/-- The live prefix of a tag stream and its runtime cursor. -/
def SelectorTagStream (cursor dst : ℕ) (tags : List ℤ) (mem : ℕ → ℤ) : Prop :=
  mem cursor = (tags.length : ℤ) ∧
    ∀ i (hi : i < tags.length), mem (dst+i) = tags[i]

theorem selectorTagStream_preserved {cursor dst base span : ℕ} {tags : List ℤ}
    {mem out : ℕ → ℤ} (h : SelectorTagStream cursor dst tags mem)
    (hframe : SameOutside mem out base span)
    (hcursor : cursor < base ∨ base+span ≤ cursor)
    (hstream : Apart dst tags.length base span) :
    SelectorTagStream cursor dst tags out := by
  refine ⟨(hframe cursor hcursor).trans h.1, fun i hi => ?_⟩
  exact (hframe (dst+i) (by unfold Apart at hstream; omega)).trans (h.2 i hi)

theorem selectorTagStream_append {cursor dst capacity : ℕ} {tags : List ℤ}
    {mem : ℕ → ℤ} (tag : ℤ) (h : SelectorTagStream cursor dst tags mem)
    (hroom : tags.length < capacity) (hsep : Apart cursor 1 dst capacity) :
    SelectorTagStream cursor dst (tags ++ [tag])
      (Function.update (Function.update mem (dst+tags.length) tag)
        cursor ((tags.length+1 : ℕ) : ℤ)) := by
  refine ⟨by simp, fun i hi => ?_⟩
  have hbound : i < tags.length+1 := by simpa using hi
  have hne : dst+i ≠ cursor := by unfold Apart at hsep; omega
  rw [Function.update_of_ne hne]
  by_cases hold : i < tags.length
  · rw [Function.update_of_ne (by omega), List.getElem_append_left hold]
    exact h.2 i hold
  · have he : i = tags.length := by omega
    subst i
    simp

/-- The prefix at a Cartesian loop boundary. The order is outer index first,
then inner index, with nonpositive tags filtered out. -/
def selectorTagPrefix (cols : ℕ) (tag : ℕ → ℕ → ℤ) (i j : ℕ) : List ℤ :=
  ((List.range i).flatMap fun row =>
    ((List.range cols).map (tag row)).filter (fun value => 0 < value)) ++
    (((List.range j).map (tag i)).filter (fun value => 0 < value))

theorem selectorTagPrefix_next (cols : ℕ) (tag : ℕ → ℕ → ℤ) (i j : ℕ) :
    selectorTagPrefix cols tag i (j+1) =
      selectorTagPrefix cols tag i j ++ (if 0 < tag i j then [tag i j] else []) := by
  unfold selectorTagPrefix
  rw [List.range_succ, List.map_append, List.filter_append, List.append_assoc]
  by_cases h : 0 < tag i j <;> simp [h]

theorem selectorTagPrefix_nextRow (cols : ℕ) (tag : ℕ → ℕ → ℤ) (i : ℕ) :
    selectorTagPrefix cols tag i cols = selectorTagPrefix cols tag (i+1) 0 := by
  simp [selectorTagPrefix, List.range_succ]

theorem selectorTagPrefix_length_le (cols : ℕ) (tag : ℕ → ℕ → ℤ) (i j : ℕ) :
    (selectorTagPrefix cols tag i j).length ≤ i*cols+j := by
  have step (row col : ℕ) :
      (selectorTagPrefix cols tag row (col+1)).length ≤
        (selectorTagPrefix cols tag row col).length+1 := by
    rw [selectorTagPrefix_next, List.length_append]
    split <;> simp
  have extend (row col : ℕ) :
      (selectorTagPrefix cols tag row col).length ≤
        (selectorTagPrefix cols tag row 0).length+col := by
    induction col with
    | zero => simp
    | succ col ih => have h := step row col; omega
  have rows : (selectorTagPrefix cols tag i 0).length ≤ i*cols := by
    induction i with
    | zero => simp [selectorTagPrefix]
    | succ row ih =>
      rw [← selectorTagPrefix_nextRow, Nat.succ_mul]
      have h := extend row cols
      omega
  have h := extend i j
  omega

/-- Even with miss filtering, the current stream is a prefix of the final
stream, so its exact final size is a sufficient capacity. -/
theorem selectorTagPrefix_length_add (cols : ℕ) (tag : ℕ → ℕ → ℤ)
    {rows i j : ℕ} (hi : i < rows) (hj : j < cols) (hp : 0 < tag i j) :
    (selectorTagPrefix cols tag i j).length <
      (selectorTagPrefix cols tag rows 0).length := by
  have step (row col : ℕ) :
      (selectorTagPrefix cols tag row col).length ≤
        (selectorTagPrefix cols tag row (col+1)).length := by
    rw [selectorTagPrefix_next, List.length_append]
    omega
  have hcols (row : ℕ) : Monotone fun col => (selectorTagPrefix cols tag row col).length :=
    monotone_nat_of_le_succ (step row)
  have hrows : Monotone fun row => (selectorTagPrefix cols tag row 0).length := by
    apply monotone_nat_of_le_succ
    intro row
    rw [← selectorTagPrefix_nextRow]
    exact hcols row (Nat.zero_le cols)
  have hnext : (selectorTagPrefix cols tag i (j+1)).length =
      (selectorTagPrefix cols tag i j).length+1 := by
    simp [selectorTagPrefix_next, hp]
  have hend : (selectorTagPrefix cols tag i (j+1)).length ≤
      (selectorTagPrefix cols tag i cols).length := hcols i (Nat.succ_le_of_lt hj)
  have hfinal : (selectorTagPrefix cols tag (i+1) 0).length ≤
      (selectorTagPrefix cols tag rows 0).length := hrows (Nat.succ_le_of_lt hi)
  rw [selectorTagPrefix_nextRow, hnext] at hend
  exact hend.trans hfinal

theorem selectorEmitMaskTag_stream {lim : Limits} {P : Program}
    {d entry pVisit pSink add innerPtr ctx lookupTime cursor dst capacity scratch span : ℕ}
    {μ : ℕ → ℤ} (tags : List ℤ) (tag : ℤ)
    (hentry : P[entry]? = some (selectorEmitMaskVisitBody pVisit pSink))
    (hsink : P[pSink]? = some selectorAppendMaskTagBody)
    (hctx : ctx+18 ≤ lim.space) (hcursor : cursor < lim.space)
    (hdst : dst+capacity ≤ lim.space) (hused : 0 < tag → tags.length < capacity)
    (hsep : Apart cursor 1 dst capacity)
    (hcursorScratch : Apart cursor 1 scratch span)
    (hdstScratch : Apart dst tags.length scratch span)
    (hctxScratch : Apart ctx 18 scratch span)
    (hCursorPtr : μ (ctx+16) = (cursor : ℤ))
    (hDestPtr : μ (ctx+17) = (dst : ℤ))
    (hstream : SelectorTagStream cursor dst tags μ)
    (hadd : (add : ℤ) ≤ lim.word) (hptr : (innerPtr : ℤ) ≤ lim.word)
    (hword : (lim.space : ℤ) ≤ lim.word) (hoffset : 17 ≤ lim.word)
    (htag : |tag| ≤ lim.word) (hdepth : d < lim.depth)
    (hvisit : Meets lim P pVisit (d+1) [add,innerPtr,ctx] μ lookupTime fun ret mid =>
      ret = tag ∧ SameOutside μ mid scratch span) :
    Meets lim P entry d [add,innerPtr,ctx] μ (lookupTime+45+35) fun ret out =>
      ret = 0 ∧ SelectorTagStream cursor dst
        (tags ++ (if 0 < tag then [tag] else [])) out ∧
      ∀ x, (x < scratch ∨ scratch+span ≤ x) →
        (0 < tag → x ≠ cursor ∧ x ≠ dst+tags.length) → out x = μ x := by
  have hc : cursor < scratch ∨ scratch+span ≤ cursor := by
    unfold Apart at hcursorScratch
    omega
  refine (selectorEmitMaskTag_meets tag (fun mid => SameOutside μ mid scratch span)
    hentry hsink hctx hcursor hdst hused
    (fun hp he => by have ht := hused hp; unfold Apart at hsep; omega)
    hadd hptr hword hoffset htag hdepth hvisit ?_).mono (by omega) ?_
  · intro mid hf
    refine ⟨(hf _ (by unfold Apart at hctxScratch; omega)).trans hCursorPtr,
      (hf _ (by unfold Apart at hctxScratch; omega)).trans hDestPtr, (hf _ hc).trans hstream.1⟩
  · rintro _ out ⟨rfl,mid,hf,he⟩
    have hs := selectorTagStream_preserved hstream hf hc hdstScratch
    by_cases hp : 0 < tag
    · rw [if_pos hp] at he ⊢
      subst out
      refine ⟨rfl,selectorTagStream_append tag hs (hused hp) hsep,?_⟩
      intro x hx hne
      rw [Function.update_of_ne (hne hp).1, Function.update_of_ne (hne hp).2]
      exact hf x hx
    · rw [if_neg hp] at he ⊢
      subst out
      exact ⟨rfl,by simpa using hs,fun x hx _ => hf x hx⟩

/-- Compose the Cartesian traversal with the stream invariant. The per-pair
proof supplies the hit lookup, while this theorem collects its ordered output. -/
theorem selectorVisitAllSubsetPairTags_meets {lim : Limits} {P : Program}
    {d entry pInit pOuterLoop pNested pStep pPivot pSuffix pInner pInnerLoop pEmit
      k n outerPtr l m innerPtr ctx cursor dst : ℕ} {μ : ℕ → ℤ}
    (hk : k ≤ n) (hl : l ≤ m)
    (work : ℕ → ℕ → ℕ) (tag : ℕ → ℕ → ℤ) (stable : (ℕ → ℤ) → Prop)
    (hentry : P[entry]? = some (selectorInitVisitSubsetsBody pInit pOuterLoop))
    (hInit : P[pInit]? = some selectorSubsetSuffixBody)
    (hOuterLoop : P[pOuterLoop]? = some (selectorVisitSubsetsBody pNested pStep))
    (hNested : P[pNested]? = some (selectorVisitNestedSubsetsBody pInner))
    (hInner : P[pInner]? = some (selectorInitVisitSubsetsBody pInit pInnerLoop))
    (hInnerLoop : P[pInnerLoop]? = some (selectorVisitSubsetsBody pEmit pStep))
    (hStep : P[pStep]? = some (selectorSubsetStepBody pPivot pSuffix))
    (hPivot : P[pPivot]? = some selectorSubsetPivotBody)
    (hSuffix : P[pSuffix]? = some selectorSubsetSuffixBody)
    (hOuterSpace : outerPtr+k ≤ lim.space) (hInnerSpace : innerPtr+l ≤ lim.space)
    (hCtxSpace : ctx+3 ≤ lim.space) (hApart : Apart outerPtr k innerPtr l)
    (hn : (n : ℤ) ≤ lim.word) (hm : (m : ℤ) ≤ lim.word)
    (hw : (lim.space : ℤ) ≤ lim.word) (htwo : 2 ≤ lim.word) (hdepth : d+5 < lim.depth)
    (hInitCursor : μ cursor = 0) (hInitial : stable μ)
    (hContext : ∀ mem, stable mem →
      mem ctx = (l : ℤ) ∧ mem (ctx+1) = (m : ℤ) ∧ mem (ctx+2) = (innerPtr : ℤ))
    (hOuterStable : ∀ mem out, stable mem → SameOutside mem out outerPtr k → stable out)
    (hInnerStable : ∀ mem out, stable mem → SameOutside mem out innerPtr l → stable out)
    (hOuterCursor : cursor < outerPtr ∨ outerPtr+k ≤ cursor)
    (hInnerCursor : cursor < innerPtr ∨ innerPtr+l ≤ cursor)
    (hOuterPrefix : ∀ i ≤ n.choose k,
      Apart dst (selectorTagPrefix (m.choose l) tag i 0).length outerPtr k)
    (hInnerPrefix : ∀ i < n.choose k, ∀ j ≤ m.choose l,
      Apart dst (selectorTagPrefix (m.choose l) tag i j).length innerPtr l)
    (hEmit : ∀ i < n.choose k, ∀ j < m.choose l, ∀ mem, stable mem →
      SelectorTagStream cursor dst (selectorTagPrefix (m.choose l) tag i j) mem →
      (∀ x < k, mem (outerPtr+x) = ((selectorSubsetSequence hk i).coords x : ℤ)) →
      (∀ x < l, mem (innerPtr+x) = ((selectorSubsetSequence hl j).coords x : ℤ)) →
      Meets lim P pEmit (d+5) [l,innerPtr,ctx] mem (work i j) fun _ out =>
        (stable out ∧ SelectorTagStream cursor dst
          (selectorTagPrefix (m.choose l) tag i j ++
            (if 0 < tag i j then [tag i j] else [])) out) ∧
        (∀ x < k, out (outerPtr+x) = ((selectorSubsetSequence hk i).coords x : ℤ)) ∧
        (∀ x < l, out (innerPtr+x) = ((selectorSubsetSequence hl j).coords x : ℤ))) :
    Meets lim P entry d [k,n,outerPtr,ctx] μ
      (16*k + (∑ i ∈ Finset.range (n.choose k),
        ((16*l+(∑ j ∈ Finset.range (m.choose l), (work i j+(60*l+95)+40))+65+25)+(60*k+95)+40)) + 65)
      fun _ out => stable out ∧
        SelectorTagStream cursor dst (selectorTagPrefix (m.choose l) tag (n.choose k) 0) out := by
  let acc := fun i j mem => stable mem ∧
    SelectorTagStream cursor dst (selectorTagPrefix (m.choose l) tag i j) mem
  apply selectorVisitAllSubsetPairs_meets hk hl work acc
    hentry hInit hOuterLoop hNested hInner hInnerLoop hStep hPivot hSuffix
    hOuterSpace hInnerSpace hCtxSpace hApart hn hm hw htwo hdepth
  · exact ⟨hInitial, by simpa [selectorTagPrefix, SelectorTagStream] using hInitCursor⟩
  · intro i hi mem h
    exact hContext mem h.1
  · intro i hi mem out h hf
    exact ⟨hOuterStable mem out h.1 hf,
      selectorTagStream_preserved h.2 hf hOuterCursor (hOuterPrefix i hi)⟩
  · intro i hi j hj mem out h hf
    exact ⟨hInnerStable mem out h.1 hf,
      selectorTagStream_preserved h.2 hf hInnerCursor (hInnerPrefix i hi j hj)⟩
  · intro i hi mem h
    simpa only [acc, ← selectorTagPrefix_nextRow] using h
  · intro i hi j hj mem h hOuter hInner
    exact (hEmit i hi j hj mem h.1 h.2 hOuter hInner).mono (by omega) fun _ out ho => by
      simpa only [acc, selectorTagPrefix_next] using ho

theorem selectorSubsetCatalogVisit_meets {lim : Limits} {P : Program}
    {d entry pRoute ctx pKey pFind pLookup pStep pMask pRank pCopy pApply pEdit radices
      levels count catalog powers payload originalPtr remove add delCoords delSites insCoords insSites mask delCount insCount size : ℕ}
    {μ : ℕ → ℤ} (delCoord delSite insCoord insSite : ℕ → ℕ) (original : ℕ → Prop)
    [DecidablePred original]
    (hentry : P[entry]? = some (selectorSubsetMaskVisitBody pRoute))
    (hRoute : P[pRoute]? = some (selectorRouteMaskCatalogBody pKey pFind))
    (hKey : P[pKey]? = some (selectorMaterializeOwnerMaskKeyBody pMask pRank))
    (hFind : P[pFind]? = some (selectorMaskCatalogFindBody pLookup))
    (hLookup : P[pLookup]? = some (selectorMaskLookupBody pStep))
    (hStep : P[pStep]? = some selectorMaskLookupStepBody)
    (hMask : P[pMask]? = some (selectorMaterializeOwnerMaskBody pCopy pApply))
    (hRank : P[pRank]? = some selectorKeyRankBody)
    (hRadices : ∀ i < size, μ (radices+i) = 2)
    (hRadicesSpace : radices+size ≤ lim.space)
    (hRadicesApart : Apart mask size radices size)
    (hCapacity : ((2^size : ℕ) : ℤ) ≤ lim.word)
    (hTwo : 2 ≤ lim.word)
    (hcopy : P[pCopy]? = some copyBody)
    (happly : P[pApply]? = some (selectorApplyOwnerEditsBody pEdit))
    (hcode : P[pEdit]? = some selectorApplyMaskEditsBody)
    (hOrig : ∀ x < size, μ (originalPtr+x) = if original x then 1 else 0)
    (hDelCoord : ∀ i < remove, μ (delCoords+i) = (delCoord i : ℤ))
    (hDelSites : ∀ i < delCount, μ (delSites+i) = (delSite i : ℤ))
    (hInsCoord : ∀ i < add, μ (insCoords+i) = (insCoord i : ℤ))
    (hInsSites : ∀ i < insCount, μ (insSites+i) = (insSite i : ℤ))
    (hdc : ∀ i < remove, delCoord i < delCount) (hds : ∀ i < delCount, delSite i < size)
    (hic : ∀ i < add, insCoord i < insCount) (his : ∀ i < insCount, insSite i < size)
    (hdcs : delCoords+remove ≤ lim.space) (hdss : delSites+delCount ≤ lim.space)
    (hics : insCoords+add ≤ lim.space) (hiss : insSites+insCount ≤ lim.space)
    (hms : mask+size ≤ lim.space) (hos : originalPtr+size ≤ lim.space)
    (hom : Apart originalPtr size mask size)
    (hmdc : Apart mask size delCoords remove) (hmds : Apart mask size delSites delCount)
    (hmic : Apart mask size insCoords add) (hmis : Apart mask size insSites insCount)
    (hw : (lim.space : ℤ) ≤ lim.word) (hone : 1 ≤ lim.word) (hdepth : d+4 < lim.depth)
    (hmono : ∀ i j, i ≤ j → j < count → μ (catalog+i) ≤ μ (catalog+j))
    (hbits : count < 2^levels) (hlevelFit : (levels : ℤ) ≤ lim.word)
    (hlookupFit : (count+2^levels : ℕ) ≤ lim.word)
    (hcat : catalog+count ≤ lim.space) (hpay : payload+count ≤ lim.space)
    (hpow : powers+levels ≤ lim.space)
    (hcatApart : Apart mask size catalog count)
    (hpayApart : Apart mask size payload count)
    (hpowApart : Apart mask size powers levels)
    (hPow : ∀ i < levels, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hcatWord : ∀ j < count, |μ (catalog+j)| ≤ lim.word)
    (hpayWord : ∀ j < count, |μ (payload+j)| ≤ lim.word)
    (hCtx : ctx+16 ≤ lim.space) (hOffsets : 15 ≤ lim.word)
    (hContext : ∀ j, 3 ≤ j → j ≤ 15 →
      μ (ctx+j) = ([remove, delCoords, delSites, insSites, mask, originalPtr,
        size, radices, levels, count, catalog, powers, payload] : List ℕ)[j-3]!)
    (hContextFit : ∀ j, 3 ≤ j → j ≤ 15 → |μ (ctx+j)| ≤ lim.word)
    (catalogMasks : ℕ → Finset (Fin size)) (routed : Finset (Fin size)) (tag : ℤ)
    (hRows : ∀ j < count, μ (catalog+j) = selectorFiniteMaskKey (catalogMasks j))
    (hRouted : ∀ x : Fin size, x ∈ routed ↔
      (original x.val ∧ ¬ ∃ i < remove, x.val = delSite (delCoord i)) ∨
        (∃ i < add, x.val = insSite (insCoord i)))
    (hPositive : ∀ j < count, 0 < μ (payload+j))
    (hTags : ∀ j < count, catalogMasks j = routed → μ (payload+j) = tag)
    (hConsistent : ∀ i < count, ∀ j < count, catalogMasks i = catalogMasks j →
      μ (payload+i) = μ (payload+j))
    (hMiss : (∀ j < count, catalogMasks j ≠ routed) → tag = 0) :
    Meets lim P entry d [add,insCoords,ctx] μ
      (35*(remove+add)+copyTime size+40*size+70*levels+280+64) fun ret out =>
      ret = tag ∧ SameOutside μ out mask size := by
  classical
  have hkey := selectorFiniteMaskKey_eq_digits routed
    (fun x => (original x ∧ ¬ ∃ i < remove, x = delSite (delCoord i)) ∨
      (∃ i < add, x = insSite (insCoord i))) hRouted
  have h3 := hContext 3 (by decide) (by decide)
  have h4 := hContext 4 (by decide) (by decide)
  have h5 := hContext 5 (by decide) (by decide)
  have h6 := hContext 6 (by decide) (by decide)
  have h7 := hContext 7 (by decide) (by decide)
  have h8 := hContext 8 (by decide) (by decide)
  have h9 := hContext 9 (by decide) (by decide)
  have h10 := hContext 10 (by decide) (by decide)
  have h11 := hContext 11 (by decide) (by decide)
  have h12 := hContext 12 (by decide) (by decide)
  have h13 := hContext 13 (by decide) (by decide)
  have h14 := hContext 14 (by decide) (by decide)
  have h15 := hContext 15 (by decide) (by decide)
  simp at h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  refine selectorSubsetMaskVisit_meets hentry hCtx hw (by omega) (by omega)
    hOffsets (by omega) hContextFit ?_
  rw [h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15]
  refine (selectorRouteMaskCatalog_meets delCoord delSite insCoord insSite original
    hRoute hKey hFind hLookup hStep hMask hRank hRadices hRadicesSpace hRadicesApart
    hCapacity hTwo hcopy happly hcode hOrig hDelCoord hDelSites hInsCoord hInsSites
    hdc hds hic his hdcs hdss hics hiss hms hos hom hmdc hmds hmic hmis hw hone
    (by omega) hmono hbits hlevelFit hlookupFit hcat hpay hpow hcatApart hpayApart
    hpowApart hPow hcatWord hpayWord).mono (by omega) ?_
  rintro ret out ⟨_,hf,cut,_,hb,hr⟩
  have hd := selectorMaskCatalog_decode μ catalogMasks routed _ ret hkey.symm hRows hmono
    hb hr hPositive hConsistent
  refine ⟨?_,hf⟩
  by_cases hex : ∃ j < count, catalogMasks j = routed
  · obtain ⟨j,hj,he⟩ := hex
    exact (hd.2.2 j hj he).trans (hTags j hj he)
  · have hm : ∀ j < count, catalogMasks j ≠ routed := fun j hj he => hex ⟨j,hj,he⟩
    exact (hd.2.1.mpr hm).trans (hMiss hm).symm

end APSPResearch

end

/-! ### merged from `SelectorTagStreamPacking` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp

/-- A compact positive-tag stream extended with zero tags to fill its tile axis. -/
def selectorPaddedTag (tags : List ℤ) (i : ℕ) : ℕ :=
  if h : i < tags.length then tags[i].toNat else 0

theorem selectorPaddedTag_cast_pos {tags : List ℤ} (hpos : ∀ i (hi : i < tags.length), 0 < tags[i])
    {i : ℕ} (hi : i < tags.length) : (selectorPaddedTag tags i : ℤ) = tags[i] := by
  simp only [selectorPaddedTag,dif_pos hi]
  exact Int.toNat_of_nonneg (hpos i hi).le

/-- Clear the unused suffix of a tag stream. Arguments are axis capacity,
live-count address, and tag-array base. -/
def selectorPadTagStreamBody : Stmt :=
  .set 3 (M (v 1)) ;;
  .set 4 (v 0 -' v 3) ;;
  .set 5 (v 2 +' v 3) ;;
  pass 6 (v 4) (v 5) (k 0) ;;
  .set 0 (k 0)

theorem selectorPadTagStream_meets {lim : Limits} {P : Program}
    {d entry cap cursor dst : ℕ} {μ : ℕ → ℤ} (tags : List ℤ)
    (hentry : P[entry]? = some selectorPadTagStreamBody)
    (hcount : μ cursor = (tags.length : ℤ))
    (htags : ∀ i (hi : i < tags.length), μ (dst+i) = tags[i])
    (hpos : ∀ i (hi : i < tags.length), 0 < tags[i])
    (hcap : tags.length ≤ cap) (hCursor : cursor < lim.space)
    (hDst : dst+cap ≤ lim.space) (hw : (lim.space : ℤ) ≤ lim.word) :
    Meets lim P entry d [cap,cursor,dst] μ (13*(cap-tags.length)+40) fun _ out =>
      (∀ i < cap, out (dst+i) = (selectorPaddedTag tags i : ℤ)) ∧
      ∀ x, x < dst+tags.length ∨ dst+cap ≤ x → out x = μ x := by
  apply Meets.of_body hentry
  unfold selectorPadTagStreamBody
  let len := tags.length
  let tail := cap-len
  let start := dst+len
  let f : ℕ → ℤ := fun _ => 0
  have hlen : len ≤ cap := hcap
  have hspace : start+tail = dst+cap := by dsimp [start,tail]; omega
  have hbound : start+tail ≤ lim.space := hspace.le.trans hDst
  have hlenWord : (len : ℤ) ≤ lim.word := by omega
  have htailWord : (tail : ℤ) ≤ lim.word := by dsimp [tail]; omega
  have hstartWord : (start : ℤ) ≤ lim.word := by omega
  refine Ends.setToThen (len : ℤ) ?_ ?_ ?_
  · refine Ends.setToThen (tail : ℤ) ?_ ?_ ?_
    · refine Ends.setToThen (start : ℤ) ?_ ?_ ?_
      · refine Ends.next (13*tail+6)
          (Ends.pass (c := 6) (x := 4) (y := 5) (n := tail) (dst := start) (e := k 0)
            f ?_ ?_ hw hbound (by light_side) (by light_side) (hT := by light_time)) ?_
        · intro i hi
          light_side [f]
        · refine Ends.setVal 0 ⟨?_,?_⟩ (by light_side) (by light_time)
          · intro i hi
            change wrote μ start f tail (dst+i) = (selectorPaddedTag tags i : ℤ)
            by_cases hl : i < len
            · have ha : dst+i < start := by dsimp [start]; omega
              rw [wrote_rest (Or.inl ha),htags i hl,selectorPaddedTag_cast_pos hpos hl]
            · have hi' : i-len < tail := by dsimp [tail]; omega
              have ha : dst+i = start+(i-len) := by dsimp [start]; omega
              rw [ha,wrote_done hi']
              simp [f,selectorPaddedTag,show ¬i < tags.length from hl]
          · intro x hx
            change wrote μ start f tail x = μ x
            apply wrote_rest
            change x < start ∨ start+tail ≤ x
            rw [hspace]
            exact hx
        · light_time [tail]
      · light_side [start]
      · light_time
    · light_side [tail,len,Nat.cast_sub hcap]
    · light_time
  · light_side [hcount,len]
  · light_time


/-- Tile packer from two variable-length positive streams. Arguments are
capacities, cursor addresses, stream bases, and compact packer buffers. -/
def selectorPackTagStreamsBody (pPad pCompact : ℕ) : Stmt :=
  .call pPad [v 0,v 2,v 4] 10 ;;
  .call pPad [v 1,v 3,v 5] 10 ;;
  .call pCompact [v 0,v 1,v 4,v 5,v 6,v 7,v 8,v 9] 0

/-- Clear the two tails using runtime cursors, then use the verified compact
tile packer to copy live entries and write zero for all padding. -/
theorem selectorPackTagStreams_meets {lim : Limits} {P : Program}
    {d entry pPad pCompact pExpand pRow pMaterialize pMap pPack rows cols
      rowCursor colCursor rowSrc colSrc rowDst colDst table dst : ℕ}
    {μ : ℕ → ℤ} (rt ct : List ℤ)
    (hentry : P[entry]? = some (selectorPackTagStreamsBody pPad pCompact))
    (hpad : P[pPad]? = some selectorPadTagStreamBody)
    (hcompact : P[pCompact]? = some (selectorPackCompactTileBody pExpand pMaterialize))
    (hexpand : P[pExpand]? = some (selectorExpandTileTagsBody pRow))
    (hrowCode : P[pRow]? = some selectorExpandTileTagRowBody)
    (hmat : P[pMaterialize]? = some (selectorMaterializeTileOperandBody pMap pPack))
    (hmap : P[pMap]? = some selectorTileOperandMapBody)
    (hpack : P[pPack]? = some selectorPackTileOperandBody)
    (hrowCount : μ rowCursor = (rt.length : ℤ)) (hcolCount : μ colCursor = (ct.length : ℤ))
    (hrow : ∀ i (hi : i < rt.length), μ (rowSrc+i) = rt[i])
    (hcol : ∀ j (hj : j < ct.length), μ (colSrc+j) = ct[j])
    (hrpos : ∀ i (hi : i < rt.length), 0 < rt[i])
    (hcpos : ∀ j (hj : j < ct.length), 0 < ct[j])
    (hrcap : rt.length ≤ rows) (hccap : ct.length ≤ cols)
    (hrcursor : rowCursor < lim.space) (hccursor : colCursor < lim.space)
    (hccKeep : colCursor < rowSrc+rt.length ∨ rowSrc+rows ≤ colCursor)
    (hTagAxes : Apart rowSrc rows colSrc cols)
    (hrword : ∀ i < rows, (selectorPaddedTag rt i : ℤ) ≤ lim.word)
    (hcword : ∀ j < cols, (selectorPaddedTag ct j : ℤ) ≤ lim.word)
    (hrs : rowSrc+rows ≤ lim.space) (hcs : colSrc+cols ≤ lim.space)
    (hr : rowDst+rows*cols ≤ lim.space) (hc : colDst+rows*cols ≤ lim.space)
    (ht : table+rows*cols ≤ lim.space) (hd : dst+rows*cols ≤ lim.space)
    (hrc : Apart rowDst (rows*cols) colDst (rows*cols))
    (hrr : Apart rowDst (rows*cols) rowSrc rows) (hrcS : Apart rowDst (rows*cols) colSrc cols)
    (hcrS : Apart colDst (rows*cols) rowSrc rows) (hcc : Apart colDst (rows*cols) colSrc cols)
    (htr : Apart table (rows*cols) rowDst (rows*cols)) (htc : Apart table (rows*cols) colDst (rows*cols))
    (hdt : Apart dst (rows*cols) table (rows*cols))
    (hcap : ∀ i < rows, ∀ j < cols, selectorPaddedTag rt i+selectorPaddedTag ct j ≤ lim.space)
    (hvalue : ∀ i < rows, ∀ j < cols, 0 < selectorPaddedTag rt i → 0 < selectorPaddedTag ct j →
      |μ (selectorPaddedTag rt i+selectorPaddedTag ct j-2)| ≤ lim.word)
    (hsrc : ∀ i < rows, ∀ j < cols, 0 < selectorPaddedTag rt i → 0 < selectorPaddedTag ct j →
      let x := selectorPaddedTag rt i+selectorPaddedTag ct j-2
      (x < rowDst ∨ rowDst+rows*cols ≤ x) ∧ (x < colDst ∨ colDst+rows*cols ≤ x) ∧
      (x < table ∨ table+rows*cols ≤ x) ∧ (x < dst ∨ dst+rows*cols ≤ x))
    (hsrcTags : ∀ i < rows, ∀ j < cols, 0 < selectorPaddedTag rt i → 0 < selectorPaddedTag ct j →
      let x := selectorPaddedTag rt i+selectorPaddedTag ct j-2
      (x < rowSrc+rt.length ∨ rowSrc+rows ≤ x) ∧ (x < colSrc+ct.length ∨ colSrc+cols ≤ x))
    (hw : (lim.space : ℤ) ≤ lim.word) (hone : 1 ≤ lim.word) (hdepth : d+2 < lim.depth) :
    Meets lim P entry d [rows,cols,rowCursor,colCursor,rowSrc,colSrc,rowDst,colDst,table,dst] μ
      (13*(rows-rt.length)+13*(cols-ct.length)+rows*(34*cols+70)+110*(rows*cols)+260) fun _ out =>
      (∀ i < rows, ∀ j < cols, out (dst+(i*cols+j)) =
        if i < rt.length ∧ j < ct.length then
          μ (selectorPaddedTag rt i+selectorPaddedTag ct j-2) else 0) ∧
      (∀ x, (x < rowSrc+rt.length ∨ rowSrc+rows ≤ x) → (x < colSrc+ct.length ∨ colSrc+cols ≤ x) →
        (x < rowDst ∨ rowDst+rows*cols ≤ x) → (x < colDst ∨ colDst+rows*cols ≤ x) →
        (x < table ∨ table+rows*cols ≤ x) → (x < dst ∨ dst+rows*cols ≤ x) → out x = μ x) := by
  apply Meets.of_body hentry
  unfold selectorPackTagStreamsBody
  let rTag := selectorPaddedTag rt
  let cTag := selectorPaddedTag ct
  refine Ends.callToThen (selectorPadTagStream_meets rt hpad hrowCount hrow hrpos hrcap hrcursor hrs hw)
    ?_ ?_ (by omega) ?_
  · rintro _ paddedRow ⟨hrVals,hrKeep⟩
    have hcCount := (hrKeep colCursor hccKeep).trans hcolCount
    have hcTags (j : ℕ) (hj : j < ct.length) : paddedRow (colSrc+j) = ct[j] :=
      (hrKeep _ (by unfold Apart at hTagAxes; omega)).trans (hcol j hj)
    refine Ends.callToThen (selectorPadTagStream_meets ct hpad hcCount hcTags hcpos hccap hccursor hcs hw)
      ?_ ?_ (by omega) ?_
    · rintro _ padded ⟨hcVals,hcKeep⟩
      have hrVals' (i : ℕ) (hi : i < rows) : padded (rowSrc+i) = (rTag i : ℤ) :=
        (hcKeep _ (by unfold Apart at hTagAxes; omega)).trans (hrVals i hi)
      have hdata (i : ℕ) (hi : i < rows) (j : ℕ) (hj : j < cols)
          (hl : 0 < rTag i) (hh : 0 < cTag j) :
          padded (rTag i+cTag j-2) = μ (rTag i+cTag j-2) := by
        obtain ⟨h₀,h₁⟩ := hsrcTags i hi j hj hl hh
        exact (hcKeep _ h₁).trans (hrKeep _ h₀)
      refine Ends.callTo (selectorPackCompactTile_meets rTag cTag hcompact hexpand hrowCode hmat hmap hpack
        hrVals' hcVals hrword hcword hrs hcs hr hc ht hd hrc hrr hrcS hcrS hcc htr htc hdt hcap
        (fun i hi j hj hl hh => by rw [hdata i hi j hj hl hh]; exact hvalue i hi j hj hl hh)
        hsrc hw hone (by omega)) ?_ ?_ (by omega) ?_
      · rintro _ out ⟨hpacked,hframe⟩
        refine ⟨?_,fun x xa xb xc xd xe xf => (hframe x xc xd xe xf).trans
          ((hcKeep x xb).trans (hrKeep x xa))⟩
        intro i hi j hj
        have hp := hpacked i hi j hj
        by_cases hir : i < rt.length
        · by_cases hjc : j < ct.length
          · have hr' : 0 < rTag i := by
              have h := hrpos i hir
              have eq : (rTag i : ℤ) = rt[i] := selectorPaddedTag_cast_pos hrpos hir
              omega
            have hc' : 0 < cTag j := by
              have h := hcpos j hjc
              have eq : (cTag j : ℤ) = ct[j] := selectorPaddedTag_cast_pos hcpos hjc
              omega
            rw [if_neg (by omega),hdata i hi j hj hr' hc'] at hp
            simpa only [hir,hjc,and_self,ite_true] using hp
          · have hcz : cTag j = 0 := by simp [cTag,selectorPaddedTag,hjc]
            simpa [hir,hjc,hcz] using hp
        · have hrz : rTag i = 0 := by simp [rTag,selectorPaddedTag,hir]
          simpa [hir,hrz] using hp
      · light_side
      · light_time
    · light_side
    · light_time
  · light_side
  · light_time

end APSPResearch

end

/-! ### merged from `SelectorRoutedTensorOffsets` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp

/-- Pairing and unpairing each tensor digit gives an injective row-major
index, so the inverse table can be written directly without collision. -/
theorem selectorTensorRowMajor_injective {a b n : ℕ} :
    Function.Injective (selectorTensorRowMajor (a := a) (b := b) (n := n)) := by
  intro u v h
  let left (w : Fin n → Fin (a*b)) : Fin n → Fin a :=
    fun s => (finProdFinEquiv.symm (w s)).1
  let right (w : Fin n → Fin (a*b)) : Fin n → Fin b :=
    fun s => (finProdFinEquiv.symm (w s)).2
  let pair (w : Fin n → Fin (a*b)) : Fin (a^n) × Fin (b^n) :=
    (finFunctionFinEquiv (left w),finFunctionFinEquiv (right w))
  have hv (w : Fin n → Fin (a*b)) :
      (finProdFinEquiv (pair w)).val = selectorTensorRowMajor w := by
    simp [pair,left,right,selectorTensorRowMajor,finProdFinEquiv,Nat.add_comm,Nat.mul_comm]
  have hp : pair u = pair v := finProdFinEquiv.injective (Fin.ext (by rw [hv,hv,h]))
  have hL : left u = left v := finFunctionFinEquiv.injective (congrArg Prod.fst hp)
  have hR : right u = right v := finFunctionFinEquiv.injective (congrArg Prod.snd hp)
  funext s
  exact finProdFinEquiv.symm.injective (Prod.ext (congrFun hL s) (congrFun hR s))

/-- Invert the runtime positive-address permutation, returning its original
tensor index at each compact row-major position. -/
def selectorTensorInverseMapBody : Stmt :=
  .for 4 (v 0) (
    .set 5 (M (v 2 +' v 4) -' v 1 -' k 1) ;;
    .store (v 3 +' v 5) (v 4)) ;;
  .set 0 (k 0)

def selectorTensorInverseMapTime (n : ℕ) : ℕ := 45*n+20

theorem selectorTensorInverseMap_meets {lim : Limits} {P : Program}
    {d entry a b n src map dst : ℕ} {μ : ℕ → ℤ}
    (hentry : P[entry]? = some selectorTensorInverseMapBody)
    (hMap : ∀ j < (a*b)^n, μ (map+j) = (selectorTensorOperandSource a b n src j : ℤ))
    (hSource : src+(a*b)^n ≤ lim.space)
    (hMapFit : map+(a*b)^n ≤ lim.space) (hDst : dst+(a*b)^n ≤ lim.space)
    (hApart : Apart dst ((a*b)^n) map ((a*b)^n))
    (hw : (lim.space : ℤ) ≤ lim.word) :
    Meets lim P entry d [(a*b)^n,src,map,dst] μ (selectorTensorInverseMapTime ((a*b)^n)) fun _ out =>
      (∀ word : Fin n → Fin (a*b), out (dst+selectorTensorRowMajor word) = (finFunctionFinEquiv word).val) ∧
      SameOutside μ out dst ((a*b)^n) := by
  apply Meets.of_body hentry
  unfold selectorTensorInverseMapBody selectorTensorInverseMapTime
  let count := (a*b)^n
  have hCountWord : ((a*b : ℤ)^n) ≤ lim.word := by
    have h : (((a*b)^n : ℕ) : ℤ) ≤ lim.word := by omega
    exact_mod_cast h
  let inv (j : ℕ) (mem : ℕ → ℤ) :=
    (∀ word : Fin n → Fin (a*b), (finFunctionFinEquiv word).val < j →
      mem (dst+selectorTensorRowMajor word) = ((finFunctionFinEquiv word).val : ℤ)) ∧
    SameOutside μ mem dst count
  refine Ends.next (45*count+10)
    (Ends.forScratch [5] inv count 35 ⟨by simp,SameOutside.refl⟩ ?_ ?_ ?_
      (by simp) (by simp) (by omega) ?_) ?_
  · intro j loc mem hj h
    obtain ⟨hPrefix,hFrame⟩ := h
    let ji : Fin count := ⟨j,hj⟩
    let word := finFunctionFinEquiv.symm ji
    have hrank : finFunctionFinEquiv word = ji := Equiv.apply_symm_apply _ _
    let off := selectorTensorRowMajor word
    have ht : off < count := selectorTensorRowMajor_lt _
    have haddr : selectorTensorOperandSource a b n src j = src+off+1 := by
      have hx := selectorTensorOperandSource_at src word
      rw [hrank] at hx
      exact hx
    have hkeep : mem (map+j) = μ (map+j) := hFrame _ (by unfold Outside; unfold Apart at hApart; omega)
    have hread : mem (map+j) = ((src+off+1 : ℕ) : ℤ) := by rw [hkeep,hMap j hj,haddr]
    light_set (off : ℤ) using hread,Nat.cast_add
    refine Ends.storeTo (dst+off) (j : ℤ) ?_ (by light_side [Nat.cast_add]) (by light_time)
    refine ⟨?_,?_⟩
    · intro word' hw'
      dsimp only
      by_cases he : (finFunctionFinEquiv word').val = j
      · have hsame : word' = word := finFunctionFinEquiv.injective (Fin.ext (by rw [hrank]; exact he))
        subst word'
        rw [hrank]
        exact Function.update_self ..
      · have hne : selectorTensorRowMajor word' ≠ off := by
          intro hEq
          have hs : word' = word := selectorTensorRowMajor_injective hEq
          rw [hs,hrank] at he
          exact he rfl
        exact (Function.update_of_ne (by omega) _ _).trans (hPrefix word' (by omega))
    · intro x hx
      unfold Outside at hx
      exact (Function.update_of_ne (by omega) _ _).trans (hFrame x hx)
  · intro loc mem hm
    exact Ends.setTo 0 ⟨fun word => hm.1 word (finFunctionFinEquiv word).isLt,hm.2⟩
      (by light_side) (by light_time)
  · intros
    light_side [count,Nat.cast_pow,Nat.cast_mul]
  · simp only [Expr.cost]
    have hh := Nat.mul_le_mul_left count (show 1+35+7 ≤ 45 by decide)
    omega
  · light_time [count]


/-- Assemble paired tensor digits from the independently compacted row and
column ranks. This is the scaled tile's output offset, without its base. -/
def selectorTensorOutputRank {a b n : ℕ} (row : Fin (a^n)) (col : Fin (b^n)) : Fin ((a*b)^n) :=
  finFunctionFinEquiv
    (fun s => finProdFinEquiv (finFunctionFinEquiv.symm row s,finFunctionFinEquiv.symm col s))

theorem selectorTensorInverseMap_at {a b n inv : ℕ} {μ : ℕ → ℤ}
    (h : ∀ word : Fin n → Fin (a*b), μ (inv+selectorTensorRowMajor word) = (finFunctionFinEquiv word).val)
    (row : Fin (a^n)) (col : Fin (b^n)) :
    μ (inv+(row.val*b^n+col.val)) = (selectorTensorOutputRank row col).val := by
  simpa only [selectorTensorRowMajor,Equiv.symm_apply_apply,Equiv.apply_symm_apply,selectorTensorOutputRank] using
    h (fun s => finProdFinEquiv (finFunctionFinEquiv.symm row s,finFunctionFinEquiv.symm col s))

/-- Compute an offset exactly for every request in a sorted bucket. Inputs
are the bucket size and ID base, two compact-rank tables indexed by original
request ID, the column dimension, inverse map, and offset table base. -/
def selectorRouteTensorOffsetsBody : Stmt :=
  .for 7 (v 0) (
    .set 8 (M (v 1 +' v 7)) ;;
    .set 9 (M (v 2 +' v 8)) ;;
    .set 10 (M (v 3 +' v 8)) ;;
    .store (v 6 +' v 8) (M (v 5 +' (v 9 *' v 4 +' v 10)))) ;;
  .set 0 (k 0)

def selectorRouteTensorOffsetsTime (requests : ℕ) : ℕ := 65*requests+20

set_option maxHeartbeats 1000000 in
/-- Only routed IDs are written. Repeated IDs are safe because their two
rank lookups and hence their tensor offsets are identical. -/
theorem selectorRouteTensorOffsets_exact_meets {lim : Limits} {P : Program}
    {d entry a b n count requestSpace ids rowTable colTable inverse offsets : ℕ}
    {μ : ℕ → ℤ} (request : ℕ → ℕ)
    (rowOf : ℕ → Fin (a^n)) (colOf : ℕ → Fin (b^n))
    (hentry : P[entry]? = some selectorRouteTensorOffsetsBody)
    (hIds : ∀ j < count, μ (ids+j) = (request j : ℤ))
    (hReq : ∀ j < count, request j < requestSpace)
    (hRows : ∀ k < requestSpace, μ (rowTable+k) = (rowOf k).val)
    (hCols : ∀ k < requestSpace, μ (colTable+k) = (colOf k).val)
    (hInverse : ∀ word : Fin n → Fin (a*b),
      μ (inverse+selectorTensorRowMajor word) = (finFunctionFinEquiv word).val)
    (ha : 0 < a) (hb : 0 < b)
    (hIdsFit : ids+count ≤ lim.space) (hRowsFit : rowTable+requestSpace ≤ lim.space)
    (hColsFit : colTable+requestSpace ≤ lim.space) (hInvFit : inverse+(a*b)^n ≤ lim.space)
    (hOffsetsFit : offsets+requestSpace ≤ lim.space)
    (hApartIds : Apart offsets requestSpace ids count)
    (hApartRows : Apart offsets requestSpace rowTable requestSpace)
    (hApartCols : Apart offsets requestSpace colTable requestSpace)
    (hApartInv : Apart offsets requestSpace inverse ((a*b)^n))
    (hw : (lim.space : ℤ) ≤ lim.word) :
    Meets lim P entry d [count,ids,rowTable,colTable,b^n,inverse,offsets] μ
      (selectorRouteTensorOffsetsTime count) fun _ out =>
      (∀ j < count, out (offsets+request j) =
        ((selectorTensorOutputRank (rowOf (request j)) (colOf (request j))).val : ℤ)) ∧
      (∀ z, (∀ j < count, z ≠ offsets+request j) → out z = μ z) := by
  apply Meets.of_body hentry
  unfold selectorRouteTensorOffsetsBody selectorRouteTensorOffsetsTime
  let result (k : ℕ) : ℤ := ((selectorTensorOutputRank (rowOf k) (colOf k)).val : ℤ)
  let inv (j : ℕ) (mem : ℕ → ℤ) :=
    (∀ k < j, mem (offsets+request k) = result (request k)) ∧
    (∀ z, (∀ k < j, z ≠ offsets+request k) → mem z = μ z)
  have hColumn : b^n ≤ (a*b)^n := by rw [mul_pow]; exact Nat.le_mul_of_pos_left _ (pow_pos ha n)
  have hColumnWord : ((b^n : ℕ) : ℤ) ≤ lim.word := by omega
  refine Ends.next (65*count+10)
    (Ends.forScratch [8,9,10] inv count 55 ⟨by simp,fun _ _ => rfl⟩ ?_ ?_ ?_
      (by simp) (by simp) (by omega) ?_) ?_
  · intro j loc mem hj h
    obtain ⟨hPrev,hKeep⟩ := h
    let id := request j
    let i := rowOf id
    let k := colOf id
    let idx := i.val*b^n+k.val
    have hid : id < requestSpace := hReq j hj
    have hRowNat : i.val < a^n := i.isLt
    have hColNat : k.val < b^n := k.isLt
    have hIdx : idx < (a*b)^n := by
      rw [mul_pow]
      have hM := Nat.mul_le_mul_right (b^n) (Nat.succ_le_of_lt i.isLt)
      rw [Nat.succ_mul] at hM
      dsimp only [idx]
      omega
    have hReadFrame (z : ℕ) (hz : Outside offsets requestSpace z) : mem z = μ z := by
      apply hKeep
      intro k hk
      have hfit := hReq k (hk.trans hj)
      unfold Outside at hz
      omega
    have hread : mem (ids+j) = (id : ℤ) :=
      (hReadFrame _ (by unfold Outside; unfold Apart at hApartIds; omega)).trans (hIds j hj)
    have hr : mem (rowTable+id) = (i.val : ℤ) :=
      (hReadFrame _ (by unfold Outside; unfold Apart at hApartRows; omega)).trans (hRows id hid)
    have hc : mem (colTable+id) = (k.val : ℤ) :=
      (hReadFrame _ (by unfold Outside; unfold Apart at hApartCols; omega)).trans (hCols id hid)
    have hv : mem (inverse+idx) = result id :=
      (hReadFrame _ (by unfold Outside; unfold Apart at hApartInv; omega)).trans (selectorTensorInverseMap_at hInverse i k)
    have hRowPow : a^n ≤ (a*b)^n := by rw [mul_pow]; exact Nat.le_mul_of_pos_right _ (pow_pos hb n)
    have hResultBound : (result id) ≤ lim.word := by
      have hlt := (selectorTensorOutputRank i k).isLt
      dsimp [result]
      omega
    have hProd : (i.val : ℤ)*(b : ℤ)^n ≤ lim.word := by
      have hh : ((i.val*b^n : ℕ) : ℤ) ≤ lim.word := by dsimp [idx] at hIdx; omega
      exact_mod_cast hh
    have hProd₀ : (0 : ℤ) ≤ (i.val : ℤ)*(b : ℤ)^n := by positivity
    have hcAddr : ((inverse : ℤ)+((i.val : ℤ)*(b : ℤ)^n+k.val)).toNat = inverse+idx := by
      have hx : (inverse : ℤ)+((i.val : ℤ)*(b : ℤ)^n+k.val) = ((inverse+idx : ℕ) : ℤ) := by
        simp [idx,Nat.cast_add,Nat.cast_mul,Nat.cast_pow]
      rw [hx,Int.toNat_natCast]
    have hIdxEq : (i.val : ℤ)*(b : ℤ)^n+k.val = (idx : ℤ) := by simp [idx,Nat.cast_add,Nat.cast_mul,Nat.cast_pow]
    have hRToNat : ((rowTable : ℤ)+(id : ℤ)).toNat = rowTable+id := by omega
    have hCToNat : ((colTable : ℤ)+(id : ℤ)).toNat = colTable+id := by omega
    have hIdxWord : (i.val : ℤ)*(b : ℤ)^n+k.val ≤ lim.word := by rw [hIdxEq]; omega
    have hIdxPos : 0 ≤ (i.val : ℤ)*(b : ℤ)^n+k.val := by positivity
    have hAddrLt : (inverse : ℤ)+((i.val : ℤ)*(b : ℤ)^n+k.val) < lim.space := by rw [hIdxEq]; omega
    light_set (id : ℤ) using hread,Nat.cast_add
    light_set (i.val : ℤ) using hr,hRToNat,Nat.cast_add
    light_set (k.val : ℤ) using hc,hCToNat,Nat.cast_add
    refine Ends.storeTo (offsets+id) (result id) ?_ ?_ (by light_time)
    · refine ⟨?_,?_⟩
      · intro ell hell
        dsimp only
        by_cases he : request ell = id
        · rw [he,Function.update_self]
        · have hne : offsets+request ell ≠ offsets+id := by omega
          have hnell : ell ≠ j := by
            intro hh
            subst ell
            exact he rfl
          have hjell : ell < j := by omega
          exact (Function.update_of_ne hne _ _).trans (hPrev ell hjell)
      · intro z hz
        exact (Function.update_of_ne (hz j (by omega)) _ _).trans
          (hKeep z (fun k hk => hz k (by omega)))
    · light_side [hcAddr,hv,Nat.cast_add,Nat.cast_pow]
  · intro loc mem hm
    exact Ends.setTo 0 hm (by light_side) (by light_time)
  · intros
    light_side
  · simp only [Expr.cost]
    have hh := Nat.mul_le_mul_left count (show 1+55+7 ≤ 65 by decide)
    omega
  · light_time

theorem selectorRouteTensorOffsets_meets {lim : Limits} {P : Program}
    {d entry a b n count requestSpace ids rowTable colTable inverse offsets : ℕ}
    {μ : ℕ → ℤ} (request : ℕ → ℕ)
    (rowOf : ℕ → Fin (a^n)) (colOf : ℕ → Fin (b^n))
    (hentry : P[entry]? = some selectorRouteTensorOffsetsBody)
    (hIds : ∀ j < count, μ (ids+j) = (request j : ℤ))
    (hReq : ∀ j < count, request j < requestSpace)
    (hRows : ∀ k < requestSpace, μ (rowTable+k) = (rowOf k).val)
    (hCols : ∀ k < requestSpace, μ (colTable+k) = (colOf k).val)
    (hInverse : ∀ word : Fin n → Fin (a*b),
      μ (inverse+selectorTensorRowMajor word) = (finFunctionFinEquiv word).val)
    (ha : 0 < a) (hb : 0 < b)
    (hIdsFit : ids+count ≤ lim.space) (hRowsFit : rowTable+requestSpace ≤ lim.space)
    (hColsFit : colTable+requestSpace ≤ lim.space) (hInvFit : inverse+(a*b)^n ≤ lim.space)
    (hOffsetsFit : offsets+requestSpace ≤ lim.space)
    (hApartIds : Apart offsets requestSpace ids count)
    (hApartRows : Apart offsets requestSpace rowTable requestSpace)
    (hApartCols : Apart offsets requestSpace colTable requestSpace)
    (hApartInv : Apart offsets requestSpace inverse ((a*b)^n))
    (hw : (lim.space : ℤ) ≤ lim.word) :
    Meets lim P entry d [count,ids,rowTable,colTable,b^n,inverse,offsets] μ
      (selectorRouteTensorOffsetsTime count) fun _ out =>
      (∀ j < count, out (offsets+request j) =
        ((selectorTensorOutputRank (rowOf (request j)) (colOf (request j))).val : ℤ)) ∧
      SameOutside μ out offsets requestSpace := by
  refine (selectorRouteTensorOffsets_exact_meets request rowOf colOf hentry hIds hReq hRows hCols
    hInverse ha hb hIdsFit hRowsFit hColsFit hInvFit hOffsetsFit hApartIds hApartRows hApartCols
    hApartInv hw).mono le_rfl ?_
  rintro _ out ⟨hOut,hFrame⟩
  exact ⟨hOut,fun z hz => hFrame z (fun j hj => by
    have h := hReq j hj
    unfold Outside at hz
    omega)⟩

/-- Build the paired-radix maps in scratch memory and route a batch's
compact row/column coordinates to the tile reader's offset table. -/
def selectorRouteTensorJobBody (pMap pInv pOffsets : ℕ) : Stmt :=
  .call pMap [v 0,v 1,v 2,v 3,k 0,v 5] 12 ;;
  .call pInv [v 4,k 0,v 5,v 6] 12 ;;
  .call pOffsets [v 7,v 8,v 9,v 10,v 3,v 6,v 11] 0

set_option maxHeartbeats 1000000 in
theorem selectorRouteTensorJob_meets {lim : Limits} {P : Program}
    {d entry pMap pStage pRow pCopy pInv pOffsets a b n count requestSpace
      ids rowTable colTable map inverse offsets : ℕ} {μ : ℕ → ℤ}
    (request : ℕ → ℕ) (rowOf : ℕ → Fin (a^n)) (colOf : ℕ → Fin (b^n))
    (hentry : P[entry]? = some (selectorRouteTensorJobBody pMap pInv pOffsets))
    (hmap : P[pMap]? = some (selectorTensorMapGenerateBody pStage))
    (hstage : P[pStage]? = some (selectorTensorMapStageBody pRow))
    (hrow : P[pRow]? = some (selectorTensorMapRowBody pCopy))
    (hcopy : P[pCopy]? = some selectorTensorMapCopyBody)
    (hinv : P[pInv]? = some selectorTensorInverseMapBody)
    (hoffsets : P[pOffsets]? = some selectorRouteTensorOffsetsBody)
    (hIds : ∀ j < count, μ (ids+j) = (request j : ℤ))
    (hReq : ∀ j < count, request j < requestSpace)
    (hRows : ∀ j < requestSpace, μ (rowTable+j) = (rowOf j).val)
    (hCols : ∀ j < requestSpace, μ (colTable+j) = (colOf j).val)
    (ha : 0 < a) (hb : 0 < b)
    (hN : (n : ℤ) ≤ lim.word) (hA : (a : ℤ) ≤ lim.word) (hB : (b : ℤ) ≤ lim.word)
    (hMul : ((a*b : ℕ) : ℤ) ≤ lim.word)
    (hIdsFit : ids+count ≤ lim.space) (hRowsFit : rowTable+requestSpace ≤ lim.space)
    (hColsFit : colTable+requestSpace ≤ lim.space)
    (hMapFit : map+(a*b)^n ≤ lim.space) (hInvFit : inverse+(a*b)^n ≤ lim.space)
    (hOffsetsFit : offsets+requestSpace ≤ lim.space)
    (hInvMap : Apart inverse ((a*b)^n) map ((a*b)^n))
    (hMapIds : Apart map ((a*b)^n) ids count)
    (hMapRows : Apart map ((a*b)^n) rowTable requestSpace)
    (hMapCols : Apart map ((a*b)^n) colTable requestSpace)
    (hInvIds : Apart inverse ((a*b)^n) ids count)
    (hInvRows : Apart inverse ((a*b)^n) rowTable requestSpace)
    (hInvCols : Apart inverse ((a*b)^n) colTable requestSpace)
    (hOffIds : Apart offsets requestSpace ids count)
    (hOffRows : Apart offsets requestSpace rowTable requestSpace)
    (hOffCols : Apart offsets requestSpace colTable requestSpace)
    (hOffInv : Apart offsets requestSpace inverse ((a*b)^n))
    (hw : (lim.space : ℤ) ≤ lim.word) (hdepth : d+3 < lim.depth) :
    Meets lim P entry d [n,a,b,b^n,(a*b)^n,map,inverse,count,ids,rowTable,colTable,offsets] μ
      (selectorTensorMapGenerateTime a b n + selectorTensorInverseMapTime ((a*b)^n) +
        selectorRouteTensorOffsetsTime count + 120) fun _ out =>
      (∀ j < count, out (offsets+request j) =
        ((selectorTensorOutputRank (rowOf (request j)) (colOf (request j))).val : ℤ)) ∧
      (∀ z, Outside map ((a*b)^n) z → Outside inverse ((a*b)^n) z →
        Outside offsets requestSpace z → out z = μ z) := by
  apply Meets.of_body hentry
  unfold selectorRouteTensorJobBody
  have hSource : 0+(a*b)^n ≤ lim.space := by omega
  have hStride : b^n ≤ (a*b)^n := by
    rw [mul_pow]
    exact Nat.le_mul_of_pos_left _ (pow_pos ha _)
  refine Ends.callToThen (selectorTensorMapGenerate_meets hmap hstage hrow hcopy ha hb
    hN hA hB hMul hMapFit hSource hw (by omega)) ?_ ?_ (by omega) ?_
  · rintro _ mem ⟨hMap,hFrame⟩
    refine Ends.callToThen (selectorTensorInverseMap_meets hinv hMap hSource hMapFit
      hInvFit hInvMap hw) ?_ ?_ (by omega) ?_
    · rintro _ mem' ⟨hInv,hFrame'⟩
      have hKeep {base len : ℕ} (hm : Apart map ((a*b)^n) base len)
          (hi : Apart inverse ((a*b)^n) base len) {j : ℕ} (hj : j < len) :
          mem' (base+j) = μ (base+j) := by
        unfold Apart at hm hi
        exact (hFrame' _ (by unfold Outside; omega)).trans
          (hFrame _ (by unfold Outside; omega))
      refine Ends.callTo (selectorRouteTensorOffsets_meets request rowOf colOf hoffsets
        (fun j hj => (hKeep hMapIds hInvIds hj).trans (hIds j hj)) hReq
        (fun j hj => (hKeep hMapRows hInvRows hj).trans (hRows j hj))
        (fun j hj => (hKeep hMapCols hInvCols hj).trans (hCols j hj))
        hInv ha hb hIdsFit hRowsFit hColsFit hInvFit hOffsetsFit hOffIds hOffRows hOffCols
        hOffInv hw) ?_ ?_ (by omega) ?_
      · rintro _ out ⟨hValues,hOffFrame⟩
        exact ⟨hValues, fun z hm hi ho =>
          (hOffFrame z ho).trans ((hFrame' z hi).trans (hFrame z hm))⟩
      · light_side
      · light_time
    · light_side
    · light_time
  · light_side
  · light_time

/-- The ID interval emitted by counting sort is ready to serve as the
request input of the offset kernel for the indicated bucket. -/
theorem selectorRouteTensorBucket_requests {keyOf : ℕ → ℕ} {mem : ℕ → ℤ}
    {n dst bucket : ℕ}
    (hsorted : ∀ i < n, mem (dst+sortPos keyOf n i) = (i : ℤ)) :
    let start := cntLt keyOf bucket n
    let count := cntLt keyOf (bucket+1) n - start
    let ids := dst+start
    let request := fun j => (mem (ids+j)).toNat
    ∀ j < count, request j < n ∧ keyOf (request j) = bucket ∧
      mem (ids+j) = (request j : ℤ) := by
  dsimp
  intro j hj
  obtain ⟨i, ⟨hi,hKey,_,hMem⟩⟩ :=
    (selectorBucket_request_at (b := bucket) (pos := cntLt keyOf bucket n+j)
      hsorted (by omega) (by omega)).exists
  rw [Nat.add_assoc, hMem]
  simpa using And.intro hi (And.intro hKey (show (i : ℤ) = (i : ℤ) from rfl))

end APSPResearch

end

/-! ### merged from `SelectorBucketTensorRoute` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp

/-- Adapt the counted bucket visitor's four arguments to the tensor offset
kernel. The inverse rank map and other geometry are shared across buckets. -/
def selectorBucketTensorRouteBody (pOffsets : ℕ) : Stmt :=
  .call pOffsets [v 3,v 2,M (v 0),M (v 0 +' k 1),M (v 0 +' k 2),
    M (v 0 +' k 3),M (v 0 +' k 4)] 0

def selectorBucketTensorRouteTime (count : ℕ) : ℕ :=
  selectorRouteTensorOffsetsTime count+50

def selectorBucketTensorContext (mem : ℕ → ℤ) (ctx rows cols stride inverse offsets : ℕ) : Prop :=
  mem ctx = (rows : ℤ) ∧ mem (ctx+1) = (cols : ℤ) ∧ mem (ctx+2) = (stride : ℤ) ∧
    mem (ctx+3) = (inverse : ℤ) ∧ mem (ctx+4) = (offsets : ℤ)

set_option maxHeartbeats 1300000 in
theorem selectorBucketTensorRoute_meets {lim : Limits} {P : Program}
    {d entry pOffsets a b n bucket count requestSpace ctx ids rows cols inverse offsets : ℕ}
    {μ : ℕ → ℤ} (request : ℕ → ℕ) (rowOf : ℕ → Fin (a^n)) (colOf : ℕ → Fin (b^n))
    (hEntry : P[entry]? = some (selectorBucketTensorRouteBody pOffsets))
    (hOffsets : P[pOffsets]? = some selectorRouteTensorOffsetsBody)
    (hCtx : selectorBucketTensorContext μ ctx rows cols (b^n) inverse offsets)
    (hIds : ∀ j < count, μ (ids+j) = (request j : ℤ))
    (hReq : ∀ j < count, request j < requestSpace)
    (hRows : ∀ i < requestSpace, μ (rows+i) = (rowOf i).val)
    (hCols : ∀ i < requestSpace, μ (cols+i) = (colOf i).val)
    (hInverse : ∀ word : Fin n → Fin (a*b),
      μ (inverse+selectorTensorRowMajor word) = (finFunctionFinEquiv word).val)
    (ha : 0 < a) (hb : 0 < b)
    (hCtxFit : ctx+5 ≤ lim.space) (hIdsFit : ids+count ≤ lim.space)
    (hRowsFit : rows+requestSpace ≤ lim.space) (hColsFit : cols+requestSpace ≤ lim.space)
    (hInvFit : inverse+(a*b)^n ≤ lim.space) (hOffFit : offsets+requestSpace ≤ lim.space)
    (hOffIds : Apart offsets requestSpace ids count)
    (hOffRows : Apart offsets requestSpace rows requestSpace)
    (hOffCols : Apart offsets requestSpace cols requestSpace)
    (hOffInv : Apart offsets requestSpace inverse ((a*b)^n))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hDepth : d < lim.depth) :
    Meets lim P entry d [ctx,bucket,ids,count] μ (selectorBucketTensorRouteTime count)
      (fun _ out =>
        (∀ j < count, out (offsets+request j) =
          ((selectorTensorOutputRank (rowOf (request j)) (colOf (request j))).val : ℤ)) ∧
        (∀ z, (∀ j < count, z ≠ offsets+request j) → out z = μ z)) := by
  apply Meets.of_body hEntry
  unfold selectorBucketTensorRouteBody selectorBucketTensorRouteTime
  have hStride : b^n ≤ (a*b)^n := by
    rw [mul_pow]
    exact Nat.le_mul_of_pos_left _ (pow_pos ha _)
  obtain ⟨h0,h1,h2,h3,h4⟩ := hCtx
  have hAddr (k : ℕ) : ((ctx : ℤ)+(k : ℤ)).toNat = ctx+k := by
    rw [← Nat.cast_add,Int.toNat_natCast]
  have h0' : μ (ctx : ℤ).toNat = (rows : ℤ) := by simpa using h0
  have h1' : μ ((ctx : ℤ)+1).toNat = (cols : ℤ) := (congrArg μ (hAddr 1)).trans h1
  have h2' : μ ((ctx : ℤ)+2).toNat = ((b^n : ℕ) : ℤ) := (congrArg μ (hAddr 2)).trans h2
  have h3' : μ ((ctx : ℤ)+3).toNat = (inverse : ℤ) := (congrArg μ (hAddr 3)).trans h3
  have h4' : μ ((ctx : ℤ)+4).toNat = (offsets : ℤ) := (congrArg μ (hAddr 4)).trans h4
  refine Ends.callTo (selectorRouteTensorOffsets_exact_meets request rowOf colOf hOffsets
    hIds hReq hRows hCols hInverse ha hb hIdsFit hRowsFit hColsFit hInvFit hOffFit
    hOffIds hOffRows hOffCols hOffInv hSpace) (fun _ _ h => h) ?_ hDepth (by light_time)
  simp [Limits.Addr,abs_le,-abs_mul, *]
  omega

private theorem selectorBucketTensorSlice_apart {base cap ids start count n : ℕ}
    (h : Apart base cap ids n) (hSlice : start+count ≤ n) :
    Apart base cap (ids+start) count := by
  unfold Apart at *
  omega

set_option maxHeartbeats 1700000 in
/-- Route every request in the stable counted order, using a shared inverse
map. The visitor skips empty groups and each request gets exactly one offset. -/
theorem selectorVisitTensorBuckets_meets {lim : Limits} {P : Program}
    {d entry pTile pOffsets a b depth buckets ptr ids ctx requests rows cols inverse offsets : ℕ}
    {μ : ℕ → ℤ} (keyOf : ℕ → ℕ) (rowOf : ℕ → Fin (a^depth)) (colOf : ℕ → Fin (b^depth))
    (hEntry : P[entry]? = some (selectorVisitBucketsBody pTile))
    (hTile : P[pTile]? = some (selectorBucketTensorRouteBody pOffsets))
    (hOffsets : P[pOffsets]? = some selectorRouteTensorOffsetsBody)
    (hKeys : ∀ i < requests, keyOf i < buckets)
    (hStart : ∀ j ≤ buckets, μ (ptr+j) = (cntLt keyOf j requests : ℤ))
    (hSorted : ∀ i < requests, μ (ids+sortPos keyOf requests i) = (i : ℤ))
    (hCtx : selectorBucketTensorContext μ ctx rows cols (b^depth) inverse offsets)
    (hRows : ∀ i < requests, μ (rows+i) = (rowOf i).val)
    (hCols : ∀ i < requests, μ (cols+i) = (colOf i).val)
    (hInverse : ∀ word : Fin depth → Fin (a*b),
      μ (inverse+selectorTensorRowMajor word) = (finFunctionFinEquiv word).val)
    (ha : 0 < a) (hb : 0 < b)
    (hPtrFit : ptr+buckets+1 ≤ lim.space) (hCtxFit : ctx+5 ≤ lim.space)
    (hIdsFit : ids+requests ≤ lim.space) (hRowsFit : rows+requests ≤ lim.space)
    (hColsFit : cols+requests ≤ lim.space) (hInvFit : inverse+(a*b)^depth ≤ lim.space)
    (hOffFit : offsets+requests ≤ lim.space)
    (hOffPtr : Apart offsets requests ptr (buckets+1))
    (hOffCtx : Apart offsets requests ctx 5)
    (hOffIds : Apart offsets requests ids requests)
    (hOffRows : Apart offsets requests rows requests)
    (hOffCols : Apart offsets requests cols requests)
    (hOffInv : Apart offsets requests inverse ((a*b)^depth))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hDepth : d+1 < lim.depth) :
    Meets lim P entry d [buckets,ptr,ids,ctx] μ (65*requests+150*buckets+10)
      (fun _ out =>
        (∀ i < requests, out (offsets+i) = ((selectorTensorOutputRank (rowOf i) (colOf i)).val : ℤ)) ∧
        SameOutside μ out offsets requests) := by
  let work := fun i => selectorBucketTensorRouteTime (cntEq keyOf i requests)
  let inv (j : ℕ) (mem : ℕ → ℤ) :=
    (∀ i < requests, keyOf i < j →
      mem (offsets+i) = ((selectorTensorOutputRank (rowOf i) (colOf i)).val : ℤ)) ∧
    SameOutside μ mem offsets requests
  have hKeep (mem : ℕ → ℤ) (hm : SameOutside μ mem offsets requests)
      {base len : ℕ} (hApart : Apart offsets requests base len) {i : ℕ} (hi : i < len) :
      mem (base+i) = μ (base+i) := by
    apply hm
    unfold Outside Apart at *
    omega
  have hSorted' (j : ℕ) (_ : j ≤ buckets) (mem : ℕ → ℤ) (hi : inv j mem) (i : ℕ) (hin : i < requests) :
      mem (ids+sortPos keyOf requests i) = (i : ℤ) := by
    have hPos : sortPos keyOf requests i < requests :=
      (sortPos_lt_cntLt_succ (kf := keyOf) hin).trans_le (cntLt_le (kf := keyOf) _ _)
    rw [hKeep mem hi.2 hOffIds hPos,hSorted i hin]
  refine (selectorVisitSortedBuckets_meets keyOf work inv hEntry ⟨by simp,SameOn.refl⟩ hKeys
    (fun j hj mem hi i hii => (hKeep mem hi.2 hOffPtr (by omega : i < buckets+1)).trans (hStart i hii))
    hSorted' hPtrFit hIdsFit hSpace (by omega) ?_ ?_).mono ?_ ?_
  · intro j hj mem hi hEmpty
    refine ⟨fun i hin hKey => ?_,hi.2⟩
    have hOld : keyOf i < j := by
      by_contra hex
      have hEq : keyOf i = j := by omega
      have hRange := (selectorSortPos_in_bucket_iff keyOf hin).2 hEq
      rw [cntLt_succ_left,hEmpty,Nat.add_zero] at hRange
      omega
    exact hi.1 i hin hOld
  · intro j hj mem hi hNonempty hBucket
    let start := cntLt keyOf j requests
    let count := cntEq keyOf j requests
    let idAt (q : ℕ) := (mem (ids+start+q)).toNat
    have hSlice : start+count ≤ requests := by
      dsimp [start,count]
      rw [← cntLt_succ_left]
      exact cntLt_le (kf := keyOf) _ _
    have hID (q : ℕ) (hq : q < count) :
        idAt q < requests ∧ keyOf (idAt q) = j ∧ sortPos keyOf requests (idAt q) = start+q ∧
          mem (ids+start+q) = (idAt q : ℤ) := by
      obtain ⟨i,hi',hKey,hPos,hword⟩ := (hBucket q hq).exists
      dsimp [idAt]
      rw [Nat.add_assoc]
      change mem (ids+(start+q)) = (i : ℤ) at hword
      rw [hword,Int.toNat_natCast]
      exact ⟨hi',hKey,hPos,rfl⟩
    have hReadCtx : selectorBucketTensorContext mem ctx rows cols (b^depth) inverse offsets := by
      obtain ⟨h0,h1,h2,h3,h4⟩ := hCtx
      exact ⟨(hKeep mem hi.2 hOffCtx (by decide : 0 < 5)).trans h0,
        (hKeep mem hi.2 hOffCtx (by decide : 1 < 5)).trans h1,
        (hKeep mem hi.2 hOffCtx (by decide : 2 < 5)).trans h2,
        (hKeep mem hi.2 hOffCtx (by decide : 3 < 5)).trans h3,
        (hKeep mem hi.2 hOffCtx (by decide : 4 < 5)).trans h4⟩
    have hReadInv (word : Fin depth → Fin (a*b)) :
        mem (inverse+selectorTensorRowMajor word) = (finFunctionFinEquiv word).val :=
      (hKeep mem hi.2 hOffInv (selectorTensorRowMajor_lt word)).trans (hInverse word)
    refine (selectorBucketTensorRoute_meets idAt rowOf colOf hTile hOffsets hReadCtx
      (fun q hq => (hID q hq).2.2.2) (fun q hq => (hID q hq).1)
      (fun i hin => (hKeep mem hi.2 hOffRows hin).trans (hRows i hin))
      (fun i hin => (hKeep mem hi.2 hOffCols hin).trans (hCols i hin))
      hReadInv ha hb hCtxFit (by omega) hRowsFit hColsFit hInvFit hOffFit
      (selectorBucketTensorSlice_apart hOffIds hSlice) hOffRows hOffCols hOffInv hSpace (by omega)).mono
        le_rfl ?_
    rintro _ out ⟨hOut,hOutside⟩
    refine ⟨?_,fun i ho => (hOutside i (fun q hq => by
      have hreq := (hID q hq).1
      unfold Outside at ho
      omega)).trans (hi.2 i ho)⟩
    intro i hin hKey
    by_cases hHere : keyOf i = j
    · have hRange := (selectorSortPos_in_bucket_iff keyOf hin).2 hHere
      let q := sortPos keyOf requests i-start
      have hEq : start+q = sortPos keyOf requests i := Nat.add_sub_of_le hRange.1
      have hq : q < count := by
        rw [cntLt_succ_left] at hRange
        have hUpper : sortPos keyOf requests i < start+count := hRange.2
        omega
      have hiEq : idAt q = i := by
        unfold idAt
        rw [Nat.add_assoc,hEq,hSorted' j hj.le mem hi i hin,Int.toNat_natCast]
      simpa only [hiEq] using hOut q hq
    · have hOld := hi.1 i hin (by omega)
      apply Eq.trans (hOutside (offsets+i) ?_) hOld
      intro q hq heq
      have he : i = idAt q := by omega
      exact hHere (he ▸ (hID q hq).2.1)
  · have ht := selectorVisitSortedBucketsTime_le keyOf work (fun _ => 70) 65 hKeys
      (fun _ _ _ => by unfold work selectorBucketTensorRouteTime selectorRouteTensorOffsetsTime; omega)
    refine ht.trans ?_
    have hs : (∑ i ∈ Finset.range buckets, if 0 < cntEq keyOf i requests then 70 else 0) ≤ 70*buckets := by
      calc
        _ ≤ ∑ _ ∈ Finset.range buckets, 70 := Finset.sum_le_sum (fun i _ => by split <;> omega)
        _ = _ := by simp [Nat.mul_comm]
    omega
  · rintro _ mem ⟨hAll,hFrame⟩
    exact ⟨fun i hi => hAll i hi (hKeys i hi),hFrame⟩

set_option maxHeartbeats 1500000 in
/-- The stable counting sort supplies the visitor's counters and IDs.
A single shared inverse tensor map serves every occupied group. -/
theorem selectorSortTensorBuckets_meets {lim : Limits} {P : Program}
    {d entry pBuckets pSort pVisit pTile pOffsets a b depth buckets ptr ids ctx requests
      src key protect rows cols inverse offsets : ℕ} {μ : ℕ → ℤ}
    (keyOf : ℕ → ℕ) (rowOf : ℕ → Fin (a^depth)) (colOf : ℕ → Fin (b^depth))
    (hEntry : P[entry]? = some (selectorSortAndVisitBody pBuckets pVisit))
    (hBuckets : P[pBuckets]? = some (selectorRequestBucketsBody pSort))
    (hSort : P[pSort]? = some countSortBody)
    (hVisit : P[pVisit]? = some (selectorVisitBucketsBody pTile))
    (hTile : P[pTile]? = some (selectorBucketTensorRouteBody pOffsets))
    (hOffsets : P[pOffsets]? = some selectorRouteTensorOffsetsBody)
    (hKeyValues : ∀ i < requests, μ (key+i) = (keyOf i : ℤ))
    (hKeys : ∀ i < requests, keyOf i < buckets)
    (hCtx : selectorBucketTensorContext μ ctx rows cols (b^depth) inverse offsets)
    (hRows : ∀ i < requests, μ (rows+i) = (rowOf i).val)
    (hCols : ∀ i < requests, μ (cols+i) = (colOf i).val)
    (hInverse : ∀ word : Fin depth → Fin (a*b),
      μ (inverse+selectorTensorRowMajor word) = (finFunctionFinEquiv word).val)
    (ha : 0 < a) (hb : 0 < b)
    (hSrcFit : src+requests ≤ lim.space) (hKeyFit : key+requests ≤ lim.space)
    (hPtrFit : ptr+buckets+1 ≤ lim.space) (hIdsFit : ids+requests ≤ lim.space)
    (hCtxKeep : ctx+5 ≤ protect) (hRowsKeep : rows+requests ≤ protect)
    (hColsKeep : cols+requests ≤ protect) (hInvKeep : inverse+(a*b)^depth ≤ protect)
    (hOffFit : offsets+requests ≤ lim.space)
    (hSrcIds : Apart src requests ids requests) (hSrcKeys : Apart src requests key requests)
    (hSrcPtr : Apart src requests ptr (buckets+1))
    (hIdsKeys : Apart ids requests key requests) (hIdsPtr : Apart ids requests ptr (buckets+1))
    (hKeysPtr : Apart key requests ptr (buckets+1))
    (hOffPtr : Apart offsets requests ptr (buckets+1))
    (hOffCtx : Apart offsets requests ctx 5)
    (hOffIds : Apart offsets requests ids requests)
    (hOffRows : Apart offsets requests rows requests)
    (hOffCols : Apart offsets requests cols requests)
    (hOffInv : Apart offsets requests inverse ((a*b)^depth))
    (hProtectSrc : protect ≤ src) (hProtectIds : protect ≤ ids) (hProtectPtr : protect ≤ ptr)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word) (hDepth : d+2 < lim.depth) :
    Meets lim P entry d [requests,src,ids,key,buckets,ptr,ctx] μ
      (13*requests+countSortTime requests buckets+(65*requests+150*buckets+10)+60)
      (fun _ out =>
        (∀ i < requests, out (offsets+i) = ((selectorTensorOutputRank (rowOf i) (colOf i)).val : ℤ)) ∧
        (∀ i < protect, Outside offsets requests i → out i = μ i) ∧
        (∀ i < requests, out (ids+sortPos keyOf requests i) = (i : ℤ)) ∧
        (∀ t ≤ buckets, out (ptr+t) = (cntLt keyOf t requests : ℤ)) ∧
        (∀ i < requests, out (rows+i) = ((rowOf i).val : ℤ)) ∧
        (∀ i < requests, out (cols+i) = ((colOf i).val : ℤ))) := by
  refine selectorSortAndVisit_meets hEntry
    (selectorRequestBuckets_meets hBuckets hSort hKeyValues hKeys hSrcFit hIdsFit hKeyFit
      (by omega) hSrcIds hSrcKeys hSrcPtr hIdsKeys hIdsPtr hKeysPtr hProtectSrc hProtectIds
      hProtectPtr hSpace hOne (by omega)) ?_ hSpace (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  intro mem hSorted hStart _ hKeep
  have hReadCtx : selectorBucketTensorContext mem ctx rows cols (b^depth) inverse offsets := by
    obtain ⟨h0,h1,h2,h3,h4⟩ := hCtx
    exact ⟨(hKeep _ (by omega)).trans h0,(hKeep _ (by omega)).trans h1,
      (hKeep _ (by omega)).trans h2,(hKeep _ (by omega)).trans h3,(hKeep _ (by omega)).trans h4⟩
  have hInv (word : Fin depth → Fin (a*b)) :
      mem (inverse+selectorTensorRowMajor word) = (finFunctionFinEquiv word).val := by
    have h := selectorTensorRowMajor_lt word
    exact (hKeep _ (by omega)).trans (hInverse word)
  refine (selectorVisitTensorBuckets_meets keyOf rowOf colOf hVisit hTile hOffsets hKeys hStart
    hSorted hReadCtx (fun i hi => (hKeep _ (by omega)).trans (hRows i hi))
    (fun i hi => (hKeep _ (by omega)).trans (hCols i hi)) hInv ha hb hPtrFit (by omega)
    hIdsFit (by omega) (by omega) (by omega) hOffFit hOffPtr hOffCtx hOffIds hOffRows
    hOffCols hOffInv hSpace (by omega)).mono le_rfl ?_
  rintro _ out ⟨hOffsetsOut,hFrame⟩
  refine ⟨hOffsetsOut,fun i hi ho => (hFrame i ho).trans (hKeep i hi),?_,?_,?_,?_⟩
  · intro i hi
    have hp := (sortPos_lt_cntLt_succ (kf := keyOf) hi).trans_le (cntLt_le (kf := keyOf) _ _)
    exact (hFrame _ (by unfold Apart at hOffIds; unfold Outside; omega)).trans (hSorted i hi)
  · intro t ht
    exact (hFrame _ (by unfold Apart at hOffPtr; unfold Outside; omega)).trans (hStart t ht)
  · intro i hi
    exact (hFrame _ (by unfold Apart at hOffRows; unfold Outside; omega)).trans
      ((hKeep _ (by omega)).trans (hRows i hi))
  · intro i hi
    exact (hFrame _ (by unfold Apart at hOffCols; unfold Outside; omega)).trans
      ((hKeep _ (by omega)).trans (hCols i hi))

end APSPResearch

end

/-! ### merged from `SelectorGroupRankColumns` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp

private theorem selectorCanonicalGroupCodeAt {maskCount : ℕ}
    (masks : Finset (Fin maskCount)) (labels : Fin maskCount → Finset ℕ) :
    let codes := alignedSampledGroupCodeVector masks labels
    StrictMono codes.get ∧
      ∀ g, codes.get (alignedSampledGroupRanks masks labels g) =
        alignedSampledGroupCode maskCount g.val := by
  let keys := (masks.sigma labels).map (alignedSampledGroupCode maskCount)
  let E := alignedSampledGroupRanks masks labels
  have hCode (i : Fin (masks.sigma labels).card) :
      (alignedSampledGroupCodeVector masks labels).get i =
        alignedSampledGroupCode maskCount (E.symm i).val := by
    change keys.sort[i.val]'(by simpa only [keys,Finset.length_sort,Finset.card_map] using i.isLt) =
      Nat.pairEquiv (Nat.pairEquiv.symm ((keys.orderIsoOfFin (Finset.card_map _)) i).val)
    rw [Equiv.apply_symm_apply]
    rfl
  refine ⟨?_,fun g => ?_⟩
  · intro a b hab
    change keys.sort[a.val]'(by simpa only [keys,Finset.length_sort,Finset.card_map] using a.isLt) <
      keys.sort[b.val]'(by simpa only [keys,Finset.length_sort,Finset.card_map] using b.isLt)
    change keys.orderEmbOfFin (Finset.card_map _) a < keys.orderEmbOfFin (Finset.card_map _) b
    exact (keys.orderEmbOfFin (Finset.card_map _)).strictMono hab
  · rw [hCode]
    change alignedSampledGroupCode maskCount (E.symm (E g)).val = _
    rw [Equiv.symm_apply_apply]

/-- Encode the two native mask/label fields in the ordering used by the
sampled-group catalog. This is the same pairing function as Lean's Nat.pair. -/
def selectorGroupPairCodeBody : Stmt :=
  .ite (v 0 <' v 1) (.set 0 (v 1 *' v 1 +' v 0))
    (.set 0 (v 0 *' v 0 +' v 0 +' v 1))

theorem selectorGroupPairCode_meets {lim : Limits} {P : Program}
    {d entry a b : ℕ} {μ : ℕ → ℤ}
    (hEntry : P[entry]? = some selectorGroupPairCodeBody)
    (hA : (a : ℤ) ≤ lim.word) (hB : (b : ℤ) ≤ lim.word)
    (hCode : (Nat.pair a b : ℤ) ≤ lim.word) :
    Meets lim P entry d [a,b] μ 35 (fun ret mem => ret = (Nat.pair a b : ℤ) ∧ mem = μ) := by
  apply Meets.of_body hEntry
  unfold selectorGroupPairCodeBody
  refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
  · intro h
    have hlt : a < b := by
      exact_mod_cast (show (a : ℤ) < (b : ℤ) by simpa [Cond.Holds,Expr.val,frame] using h)
    have hEq : (Nat.pair a b : ℤ) = (b : ℤ)*(b : ℤ)+(a : ℤ) := by
      simp [Nat.pair,hlt]
    have hSq : 0 ≤ (b : ℤ)*(b : ℤ) := by positivity
    refine Ends.setTo (Nat.pair a b : ℤ) ⟨rfl,rfl⟩ (by light_side [hEq]) (by light_time)
  · intro h
    have hlt : ¬ a < b := by
      exact_mod_cast (show ¬ (a : ℤ) < (b : ℤ) by simpa [Cond.Holds,Expr.val,frame] using h)
    have hEq : (Nat.pair a b : ℤ) = (a : ℤ)*(a : ℤ)+(a : ℤ)+(b : ℤ) := by
      simp [Nat.pair,hlt]
    have hSq : 0 ≤ (a : ℤ)*(a : ℤ) := by positivity
    refine Ends.setTo (Nat.pair a b : ℤ) ⟨rfl,rfl⟩ (by light_side [hEq]) (by light_time)

/-- One compact rank per packed mask/label pair, with no intermediate code
array; the code computed for one request is passed directly to lookup. -/
def selectorPackedGroupRanksBody (pPair pLookup : ℕ) : Stmt :=
  .for 7 (v 0) (
    .call pPair [M (v 4 +' k 2 *' v 7),M (v 4 +' k 2 *' v 7 +' k 1)] 8 ;;
    .call pLookup [v 1,v 2,v 3,v 8,v 5] 8 ;;
    .store (v 6 +' v 7) (v 8)) ;;
  .set 0 (k 0)

def selectorPackedGroupRanksTime (requests levels : ℕ) : ℕ :=
  requests*(70*levels+140)+20

set_option maxHeartbeats 1500000 in
theorem selectorPackedGroupRanks_meets {lim : Limits} {P : Program}
    {d entry pPair pLookup pStep requests levels catalog input powers dst maskCount : ℕ} {μ : ℕ → ℤ}
    (masks : Finset (Fin maskCount)) (labels : Fin maskCount → Finset ℕ)
    (group : Fin requests → (masks.sigma labels : Finset (Σ _ : Fin maskCount, ℕ)))
    (hEntry : P[entry]? = some (selectorPackedGroupRanksBody pPair pLookup))
    (hPair : P[pPair]? = some selectorGroupPairCodeBody)
    (hLookup : P[pLookup]? = some (selectorMaskLookupBody pStep))
    (hStep : P[pStep]? = some selectorMaskLookupStepBody)
    (hCatalog : ∀ i, μ (catalog+i.val) = ((alignedSampledGroupCodeVector masks labels).get i : ℤ) ∧
      ((alignedSampledGroupCodeVector masks labels).get i : ℤ) ≤ lim.word)
    (hInput : ∀ j : Fin requests, μ (input+2*j.val) = ((group j).val.1.val : ℤ) ∧
      μ (input+2*j.val+1) = ((group j).val.2 : ℤ) ∧
      ((group j).val.1.val : ℤ) ≤ lim.word ∧ ((group j).val.2 : ℤ) ≤ lim.word)
    (hPow : ∀ j < levels, μ (powers+j) = ((2^j : ℕ) : ℤ))
    (hBits : (masks.sigma labels).card < 2^levels)
    (hFit : (((masks.sigma labels).card+2^levels : ℕ) : ℤ) ≤ lim.word)
    (hCatalogFit : catalog+(masks.sigma labels).card ≤ lim.space)
    (hInputFit : input+2*requests ≤ lim.space)
    (hPowFit : powers+levels ≤ lim.space) (hDstFit : dst+requests ≤ lim.space)
    (hDstCatalog : Apart dst requests catalog (masks.sigma labels).card)
    (hDstInput : Apart dst requests input (2*requests)) (hDstPowers : Apart dst requests powers levels)
    (hw : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word) (hDepth : d+1 < lim.depth) :
    Meets lim P entry d [requests,levels,(masks.sigma labels).card,catalog,input,powers,dst] μ
      (selectorPackedGroupRanksTime requests levels) (fun _ out =>
        (∀ j : Fin requests, out (dst+j.val) = (alignedSampledGroupRanks masks labels (group j)).val) ∧
        SameOutside μ out dst requests) := by
  classical
  let count := (masks.sigma labels).card
  let codes := alignedSampledGroupCodeVector masks labels
  let E := alignedSampledGroupRanks masks labels
  let value (j : ℕ) : ℤ := if hj : j < requests then (E (group ⟨j,hj⟩)).val else 0
  let Inv (j : ℕ) (mem : ℕ → ℤ) := mem = wrote μ dst value j
  obtain ⟨hStrict,hCode⟩ := selectorCanonicalGroupCodeAt masks labels
  have hLevels : (levels : ℤ) ≤ lim.word := by omega
  have hReq : (requests : ℤ) ≤ lim.word := by omega
  apply Meets.of_body hEntry
  unfold selectorPackedGroupRanksBody selectorPackedGroupRanksTime
  refine Ends.next (requests*(70*levels+140)+10)
    (Ends.forScratch [8] Inv requests (70*levels+130) wrote_zero.symm ?_ ?_ ?_
      (by simp) (by simp) hReq ?_) ?_
  · intro j loc mem hj hInv
    unfold Inv at hInv
    subst mem
    let g := group ⟨j,hj⟩
    let rank := E g
    let target := Nat.pair g.val.1.val g.val.2
    have hRead {base span : ℕ} (hSep : Apart dst requests base span) {i : ℕ} (hi : i < span) :
        wrote μ dst value j (base+i) = μ (base+i) := by
      apply wrote_rest
      unfold Apart at hSep
      omega
    obtain ⟨hA,hB,hAW,hBW⟩ := hInput ⟨j,hj⟩
    have hReadA : wrote μ dst value j (input+2*j) = (g.val.1.val : ℤ) :=
      (hRead hDstInput (by omega : 2*j < 2*requests)).trans hA
    have hReadB :
        wrote μ dst value j (input+2*j+1) = (g.val.2 : ℤ) := by
      rw [Nat.add_assoc,hRead hDstInput (by omega : 2*j+1 < 2*requests),← Nat.add_assoc]
      exact hB
    have hAddrA : ((input : ℤ)+2*(j : ℤ)).toNat = input+2*j := by omega
    have hAddrB : ((input : ℤ)+2*(j : ℤ)+1).toNat = input+2*j+1 := by omega
    have hTarget : codes.get rank = target := hCode g
    have hTargetW : (target : ℤ) ≤ lim.word := by rw [← hTarget]; exact (hCatalog rank).2
    have hReadAZ : wrote μ dst value j ((input : ℤ)+2*(j : ℤ)).toNat = (g.val.1.val : ℤ) :=
      hAddrA ▸ hReadA
    have hReadBZ : wrote μ dst value j ((input : ℤ)+2*(j : ℤ)+1).toNat = (g.val.2 : ℤ) :=
      hAddrB ▸ hReadB
    have hPairExec := selectorGroupPairCode_meets (d := d+1) (a := g.val.1.val) (b := g.val.2)
      (μ := wrote μ dst value j) hPair
      hAW hBW hTargetW
    change (g.val.1.val : ℤ) ≤ lim.word at hAW
    change (g.val.2 : ℤ) ≤ lim.word at hBW
    light_call hPairExec using hAddrA,hAddrB,hReadA,hReadB,hReadAZ,hReadBZ with codeWord mid hPairPost
    obtain ⟨hRet,rfl⟩ := hPairPost
    change codeWord = (target : ℤ) at hRet
    have hLookupKeys (i : ℕ) (hi : i < count) :
        |wrote μ dst value j (catalog+i)| ≤ lim.word ∧
          (wrote μ dst value j (catalog+i) < (target : ℤ) ↔ i < rank.val) := by
      obtain ⟨hEq,hW⟩ := hCatalog ⟨i,hi⟩
      rw [hRead hDstCatalog hi,hEq,← hTarget,Nat.abs_cast]
      exact ⟨hW,by exact_mod_cast hStrict.lt_iff_lt (a := ⟨i,hi⟩) (b := rank)⟩
    have hTargetAbs : |(target : ℤ)| ≤ lim.word := by simpa using hTargetW
    have he := selectorMaskLookup_meets (d := d+1) hLookup hStep rank.isLt.le hBits hLevels
      hFit hCatalogFit hPowFit (fun i hi => (hRead hDstPowers hi).trans (hPow i hi))
      hLookupKeys hTargetAbs hw hOne hDepth
    light_call he using hRet with ret out hPost
    obtain ⟨rfl,rfl⟩ := hPost
    have hValue : value j = (rank.val : ℤ) := by simp only [value,dif_pos hj,rank,g]
    light_store (dst+j) (value j) using hValue,Nat.cast_add
    exact wrote_succ
  · intro loc mem hInv
    unfold Inv at hInv
    subst mem
    refine Ends.setTo 0 ⟨?_,fun _ hi => wrote_rest (μ := μ) (f := value) hi⟩
      (by light_side) (by light_time)
    intro j
    simpa only [value,dif_pos j.isLt,Fin.eta] using (wrote_done (μ := μ) (f := value) j.isLt)
  · intros
    light_side
  · simp only [Expr.cost]
    have hmul := Nat.mul_le_mul_left requests (show 1+(70*levels+130)+7 ≤ 70*levels+140 by omega)
    omega
  · light_time

end APSPResearch

end

/-! ### merged from `SelectorPackedRankRoute` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp

/-- The occupied group universe and its RAM inputs for one rank column. -/
structure SelectorPackedRankRouteColumn (requests : ℕ) where
  maskCount : ℕ
  masks : Finset (Fin maskCount)
  labels : Fin maskCount → Finset ℕ
  group : Fin requests → (masks.sigma labels : Finset (Σ _ : Fin maskCount, ℕ))
  levels : ℕ
  catalog : ℕ
  input : ℕ
  powers : ℕ
  output : ℕ

namespace SelectorPackedRankRouteColumn

def count {requests : ℕ} (C : SelectorPackedRankRouteColumn requests) : ℕ :=
  (C.masks.sigma C.labels).card

def rank {requests : ℕ} (C : SelectorPackedRankRouteColumn requests) (j : Fin requests) : Fin C.count :=
  alignedSampledGroupRanks C.masks C.labels (C.group j)

def tensorRank {requests capacity : ℕ} (C : SelectorPackedRankRouteColumn requests)
    (hPos : 0 < capacity) (hCap : C.count ≤ capacity) (j : ℕ) : Fin capacity :=
  if hj : j < requests then (C.rank ⟨j,hj⟩).castLE hCap else ⟨0,hPos⟩

theorem tensorRank_val {requests capacity : ℕ} (C : SelectorPackedRankRouteColumn requests)
    (hPos : 0 < capacity) (hCap : C.count ≤ capacity) (j : Fin requests) :
    (C.tensorRank hPos hCap j.val).val = (C.rank j).val := by
  simp only [tensorRank,dif_pos j.isLt,Fin.eta,Fin.val_castLE]

def Loaded {requests : ℕ} (C : SelectorPackedRankRouteColumn requests)
    (lim : Limits) (mem : ℕ → ℤ) : Prop :=
  (∀ i : Fin C.count, mem (C.catalog+i.val) =
    ((alignedSampledGroupCodeVector C.masks C.labels).get i : ℤ) ∧
    ((alignedSampledGroupCodeVector C.masks C.labels).get i : ℤ) ≤ lim.word) ∧
  (∀ j : Fin requests, mem (C.input+2*j.val) = ((C.group j).val.1.val : ℤ) ∧
    mem (C.input+2*j.val+1) = ((C.group j).val.2 : ℤ) ∧
    ((C.group j).val.1.val : ℤ) ≤ lim.word ∧ ((C.group j).val.2 : ℤ) ≤ lim.word) ∧
  (∀ j < C.levels, mem (C.powers+j) = ((2^j : ℕ) : ℤ))

structure Fits {requests : ℕ} (C : SelectorPackedRankRouteColumn requests) (lim : Limits) : Prop where
  bits : C.count < 2^C.levels
  word : ((C.count+2^C.levels : ℕ) : ℤ) ≤ lim.word
  catalog : C.catalog+C.count ≤ lim.space
  input : C.input+2*requests ≤ lim.space
  powers : C.powers+C.levels ≤ lim.space
  output : C.output+requests ≤ lim.space
  sepCatalog : Apart C.output requests C.catalog C.count
  sepInput : Apart C.output requests C.input (2*requests)
  sepPowers : Apart C.output requests C.powers C.levels

theorem Loaded.transport {requests : ℕ} {C : SelectorPackedRankRouteColumn requests}
    {lim : Limits} {mem out : ℕ → ℤ} (h : C.Loaded lim mem)
    (hframe : ∀ base len, (base = C.catalog ∧ len = C.count) ∨
      (base = C.input ∧ len = 2*requests) ∨ (base = C.powers ∧ len = C.levels) →
      ∀ i < len, out (base+i) = mem (base+i)) :
    C.Loaded lim out := by
  obtain ⟨hC,hI,hP⟩ := h
  refine ⟨fun i => ?_,fun j => ?_,fun i hi => ?_⟩
  · rw [hframe C.catalog C.count (Or.inl ⟨rfl,rfl⟩) i i.isLt]
    exact hC i
  · have h := j.isLt
    rw [hframe C.input (2*requests) (Or.inr (Or.inl ⟨rfl,rfl⟩)) (2*j.val) (by omega),
      Nat.add_assoc,hframe C.input (2*requests) (Or.inr (Or.inl ⟨rfl,rfl⟩)) (2*j.val+1) (by omega),
      ← Nat.add_assoc]
    exact hI j
  · rw [hframe C.powers C.levels (Or.inr (Or.inr ⟨rfl,rfl⟩)) i hi]
    exact hP i hi

theorem meets {lim : Limits} {P : Program} {d entry pPair pLookup pStep requests : ℕ}
    {μ : ℕ → ℤ} (C : SelectorPackedRankRouteColumn requests)
    (hEntry : P[entry]? = some (selectorPackedGroupRanksBody pPair pLookup))
    (hPair : P[pPair]? = some selectorGroupPairCodeBody)
    (hLookup : P[pLookup]? = some (selectorMaskLookupBody pStep))
    (hStep : P[pStep]? = some selectorMaskLookupStepBody)
    (hLoad : C.Loaded lim μ) (hFit : C.Fits lim)
    (hw : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word) (hDepth : d+1 < lim.depth) :
    Meets lim P entry d [requests,C.levels,C.count,C.catalog,C.input,C.powers,C.output] μ
      (selectorPackedGroupRanksTime requests C.levels) (fun _ out =>
        (∀ j : Fin requests, out (C.output+j.val) = (C.rank j).val) ∧
        SameOutside μ out C.output requests) :=
  selectorPackedGroupRanks_meets C.masks C.labels C.group hEntry hPair hLookup hStep
    hLoad.1 hLoad.2.1 hLoad.2.2 hFit.bits hFit.word hFit.catalog hFit.input hFit.powers hFit.output
    hFit.sepCatalog hFit.sepInput hFit.sepPowers hw hOne hDepth

end SelectorPackedRankRouteColumn

/-- Populate both compact rank columns, then stably count-sort and route
the original request IDs. All three calls reuse the caller's fixed geometry. -/
def selectorPackedRankRouteBody (pRank pSortRoute : ℕ) : Stmt :=
  .call pRank [v 0,v 7,v 8,v 9,v 10,v 11,v 12] 19 ;;
  .call pRank [v 0,v 13,v 14,v 15,v 16,v 17,v 18] 19 ;;
  .call pSortRoute [v 0,v 1,v 2,v 3,v 4,v 5,v 6] 0

def selectorPackedRankRouteTime (requests buckets levelsL levelsR : ℕ) : ℕ :=
  selectorPackedGroupRanksTime requests levelsL + selectorPackedGroupRanksTime requests levelsR +
    (13*requests+countSortTime requests buckets+(65*requests+150*buckets+10)+60) + 90

private theorem selectorPackedRankFrame {μ mem : ℕ → ℤ} {dst requests base span : ℕ}
    (hFrame : SameOutside μ mem dst requests) (hSep : Apart dst requests base span)
    (i : ℕ) (hi : i < span) : mem (base+i) = μ (base+i) := by
  apply hFrame
  unfold Outside Apart at *
  omega

private theorem selectorPackedRankOutside {dst requests base span : ℕ}
    (hSep : Apart dst requests base span) (i : ℕ) (hi : i < span) :
    Outside dst requests (base+i) := by
  unfold Apart at hSep
  unfold Outside
  omega

set_option maxHeartbeats 2300000 in
theorem selectorPackedRankRoute_meets {lim : Limits} {P : Program}
    {d entry pRank pPair pLookup pStep pSortRoute pBuckets pSort pVisit pTile pOffsets
      a b depth buckets ptr ids ctx requests src key protect inverse offsets : ℕ} {μ : ℕ → ℤ}
    (L R : SelectorPackedRankRouteColumn requests) (keyOf : ℕ → ℕ)
    (ha : 0 < a) (hb : 0 < b) (hRowCap : L.count ≤ a^depth) (hColCap : R.count ≤ b^depth)
    (hEntry : P[entry]? = some (selectorPackedRankRouteBody pRank pSortRoute))
    (hRank : P[pRank]? = some (selectorPackedGroupRanksBody pPair pLookup))
    (hPair : P[pPair]? = some selectorGroupPairCodeBody)
    (hLookup : P[pLookup]? = some (selectorMaskLookupBody pStep))
    (hStep : P[pStep]? = some selectorMaskLookupStepBody)
    (hSortRoute : P[pSortRoute]? = some (selectorSortAndVisitBody pBuckets pVisit))
    (hBuckets : P[pBuckets]? = some (selectorRequestBucketsBody pSort))
    (hSort : P[pSort]? = some countSortBody)
    (hVisit : P[pVisit]? = some (selectorVisitBucketsBody pTile))
    (hTile : P[pTile]? = some (selectorBucketTensorRouteBody pOffsets))
    (hOffsets : P[pOffsets]? = some selectorRouteTensorOffsetsBody)
    (hLLoad : L.Loaded lim μ) (hRLoad : R.Loaded lim μ)
    (hLFit : L.Fits lim) (hRFit : R.Fits lim)
    (hRL : Apart R.output requests L.output requests)
    (hLRCatalog : Apart L.output requests R.catalog R.count)
    (hRLCatalog : Apart R.output requests L.catalog L.count)
    (hKeepLCatalog : L.catalog+L.count ≤ protect)
    (hKeepRCatalog : R.catalog+R.count ≤ protect)
    (hOffLCatalog : Apart offsets requests L.catalog L.count)
    (hOffRCatalog : Apart offsets requests R.catalog R.count)
    (hLRInput : Apart L.output requests R.input (2*requests))
    (hLRPowers : Apart L.output requests R.powers R.levels)
    (hKeyValues : ∀ i < requests, μ (key+i) = (keyOf i : ℤ))
    (hKeys : ∀ i < requests, keyOf i < buckets)
    (hCtx : selectorBucketTensorContext μ ctx L.output R.output (b^depth) inverse offsets)
    (hInverse : ∀ word : Fin depth → Fin (a*b),
      μ (inverse+selectorTensorRowMajor word) = (finFunctionFinEquiv word).val)
    (hLKeys : Apart L.output requests key requests) (hRKeys : Apart R.output requests key requests)
    (hLCtx : Apart L.output requests ctx 5) (hRCtx : Apart R.output requests ctx 5)
    (hLInv : Apart L.output requests inverse ((a*b)^depth))
    (hRInv : Apart R.output requests inverse ((a*b)^depth))
    (hSrcFit : src+requests ≤ lim.space) (hKeyFit : key+requests ≤ lim.space)
    (hPtrFit : ptr+buckets+1 ≤ lim.space) (hIdsFit : ids+requests ≤ lim.space)
    (hCtxKeep : ctx+5 ≤ protect) (hRowsKeep : L.output+requests ≤ protect)
    (hColsKeep : R.output+requests ≤ protect) (hInvKeep : inverse+(a*b)^depth ≤ protect)
    (hOffFit : offsets+requests ≤ lim.space)
    (hSrcIds : Apart src requests ids requests) (hSrcKeys : Apart src requests key requests)
    (hSrcPtr : Apart src requests ptr (buckets+1))
    (hIdsKeys : Apart ids requests key requests) (hIdsPtr : Apart ids requests ptr (buckets+1))
    (hKeysPtr : Apart key requests ptr (buckets+1))
    (hOffPtr : Apart offsets requests ptr (buckets+1))
    (hOffCtx : Apart offsets requests ctx 5)
    (hOffIds : Apart offsets requests ids requests)
    (hOffRows : Apart offsets requests L.output requests)
    (hOffCols : Apart offsets requests R.output requests)
    (hOffInv : Apart offsets requests inverse ((a*b)^depth))
    (hProtectSrc : protect ≤ src) (hProtectIds : protect ≤ ids) (hProtectPtr : protect ≤ ptr)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word) (hDepth : d+3 < lim.depth) :
    Meets lim P entry d [requests,src,ids,key,buckets,ptr,ctx,L.levels,L.count,L.catalog,
      L.input,L.powers,L.output,R.levels,R.count,R.catalog,R.input,R.powers,R.output] μ
      (selectorPackedRankRouteTime requests buckets L.levels R.levels)
      (fun _ out =>
        (∀ j : Fin requests, out (offsets+j.val) =
          ((selectorTensorOutputRank
            ((L.rank j).castLE hRowCap : Fin (a^depth))
            ((R.rank j).castLE hColCap : Fin (b^depth))).val : ℤ)) ∧
        (∀ i < protect, Outside offsets requests i → Outside L.output requests i →
          Outside R.output requests i → out i = μ i) ∧
        (∀ i < L.count, out (L.catalog+i) = μ (L.catalog+i)) ∧
        (∀ i < R.count, out (R.catalog+i) = μ (R.catalog+i)) ∧
        (∀ i < requests, out (ids+sortPos keyOf requests i) = (i : ℤ)) ∧
        (∀ t ≤ buckets, out (ptr+t) = (cntLt keyOf t requests : ℤ)) ∧
        (∀ j : Fin requests, out (L.output+j.val) = ((L.rank j).val : ℤ)) ∧
        (∀ j : Fin requests, out (R.output+j.val) = ((R.rank j).val : ℤ))) := by
  let rowOf := L.tensorRank (pow_pos ha depth) hRowCap
  let colOf := R.tensorRank (pow_pos hb depth) hColCap
  have hLCnt : (L.count : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr (Nat.le_add_right L.count (2^L.levels))).trans hLFit.word
  have hRCnt : (R.count : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr (Nat.le_add_right R.count (2^R.levels))).trans hRFit.word
  have hLLevels := hLFit.powers
  have hRLevels := hRFit.powers
  have hLCatalog := hLFit.catalog
  have hRCatalog := hRFit.catalog
  have hLInput := hLFit.input
  have hRInput := hRFit.input
  have hLOutput := hLFit.output
  have hROutput := hRFit.output
  apply Meets.of_body hEntry
  unfold selectorPackedRankRouteBody selectorPackedRankRouteTime
  refine Ends.callToThen (L.meets hRank hPair hLookup hStep hLLoad hLFit hSpace hOne (by omega))
    ?_ ?_ (by omega) ?_
  · rintro _ memL ⟨hLValues,hLFrame⟩
    have hRLoad' : R.Loaded lim memL := by
      apply hRLoad.transport
      rintro _ _ (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) i hi
      · exact selectorPackedRankFrame hLFrame hLRCatalog i hi
      · exact selectorPackedRankFrame hLFrame hLRInput i hi
      · exact selectorPackedRankFrame hLFrame hLRPowers i hi
    refine Ends.callToThen (R.meets hRank hPair hLookup hStep hRLoad' hRFit hSpace hOne (by omega))
      ?_ ?_ (by omega) ?_
    · rintro _ memR ⟨hRValues,hRFrame⟩
      have hLC (i : ℕ) (hi : i < requests) : memR (L.output+i) = (rowOf i).val := by
        rw [selectorPackedRankFrame hRFrame hRL i hi,hLValues ⟨i,hi⟩]
        exact_mod_cast (L.tensorRank_val (pow_pos ha depth) hRowCap ⟨i,hi⟩).symm
      have hRC (i : ℕ) (hi : i < requests) : memR (R.output+i) = (colOf i).val := by
        rw [hRValues ⟨i,hi⟩]
        exact_mod_cast (R.tensorRank_val (pow_pos hb depth) hColCap ⟨i,hi⟩).symm
      have hKeep {base span : ℕ} (hL : Apart L.output requests base span)
          (hR : Apart R.output requests base span) (i : ℕ) (hi : i < span) :
          memR (base+i) = μ (base+i) :=
        (selectorPackedRankFrame hRFrame hR i hi).trans (selectorPackedRankFrame hLFrame hL i hi)
      have hCtx' : selectorBucketTensorContext memR ctx L.output R.output (b^depth) inverse offsets := by
        obtain ⟨h0,h1,h2,h3,h4⟩ := hCtx
        exact ⟨(hKeep hLCtx hRCtx 0 (by decide)).trans h0,
          (hKeep hLCtx hRCtx 1 (by decide)).trans h1,
          (hKeep hLCtx hRCtx 2 (by decide)).trans h2,
          (hKeep hLCtx hRCtx 3 (by decide)).trans h3,
          (hKeep hLCtx hRCtx 4 (by decide)).trans h4⟩
      have hInv' (word : Fin depth → Fin (a*b)) :
          memR (inverse+selectorTensorRowMajor word) = (finFunctionFinEquiv word).val :=
        (hKeep hLInv hRInv _ (selectorTensorRowMajor_lt word)).trans (hInverse word)
      refine Ends.callTo (selectorSortTensorBuckets_meets keyOf rowOf colOf hSortRoute hBuckets hSort
        hVisit hTile hOffsets (fun i hi => (hKeep hLKeys hRKeys i hi).trans (hKeyValues i hi))
        hKeys hCtx' hLC hRC hInv' ha hb hSrcFit hKeyFit hPtrFit hIdsFit hCtxKeep hRowsKeep
        hColsKeep hInvKeep hOffFit hSrcIds hSrcKeys hSrcPtr hIdsKeys hIdsPtr hKeysPtr
        hOffPtr hOffCtx hOffIds hOffRows hOffCols hOffInv hProtectSrc hProtectIds hProtectPtr
        hSpace hOne (by omega)) ?_ (by light_side) (by omega) (by light_time)
      rintro _ out ⟨hVal,hFrame,hSorted,hStarts,hRows,hCols⟩
      refine ⟨fun j => ?_,fun i hi ho hLo hRo =>
        (hFrame i hi ho).trans ((hRFrame i hRo).trans (hLFrame i hLo)), ?_, ?_,hSorted,hStarts,?_,?_⟩
      · have hLeft : rowOf j.val = (L.rank j).castLE hRowCap :=
          Fin.ext (L.tensorRank_val (pow_pos ha depth) hRowCap j)
        have hRight : colOf j.val = (R.rank j).castLE hColCap :=
          Fin.ext (R.tensorRank_val (pow_pos hb depth) hColCap j)
        simpa only [hLeft,hRight] using hVal j.val j.isLt
      · intro i hi
        exact (hFrame (L.catalog+i) (by omega) (selectorPackedRankOutside hOffLCatalog i hi)).trans
          (hKeep hLFit.sepCatalog hRLCatalog i hi)
      · intro i hi
        exact (hFrame (R.catalog+i) (by omega) (selectorPackedRankOutside hOffRCatalog i hi)).trans
          (hKeep hLRCatalog hRFit.sepCatalog i hi)
      · intro j
        exact (hRows j.val j.isLt).trans (by exact_mod_cast L.tensorRank_val (pow_pos ha depth) hRowCap j)
      · intro j
        exact (hCols j.val j.isLt).trans (by exact_mod_cast R.tensorRank_val (pow_pos hb depth) hColCap j)
    · light_side
    · light_time
  · light_side
  · light_time

end APSPResearch

end

/-! ### merged from `SelectorSharedTensorInverse` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp

/-- Exact positive-base powers. Every intermediate value is at most the
final power, so the final word bound suffices. -/
def selectorPositivePowerBody : Stmt :=
  .set 2 (k 1) ;;
  .for 3 (v 1) (.set 2 (v 2 *' v 0)) ;;
  .set 0 (v 2)

def selectorPositivePowerTime (exponent : ℕ) : ℕ := 24*exponent+14

theorem selectorPositivePower_meets {lim : Limits} {P : Program}
    {d entry base exponent : ℕ} {μ : ℕ → ℤ}
    (hEntry : P[entry]? = some selectorPositivePowerBody)
    (hPositive : 0 < base) (hBase : (base : ℤ) ≤ lim.word)
    (hExp : (exponent : ℤ) ≤ lim.word)
    (hPower : ((base^exponent : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P entry d [base,exponent] μ (selectorPositivePowerTime exponent)
      (fun ret out => ret = ((base^exponent : ℕ) : ℤ) ∧ out = μ) := by
  apply Meets.of_body hEntry
  let Inv (j : ℕ) (σ : State) := σ = ⟨frame [base,exponent,(base : ℤ)^j,j],μ⟩
  have hOne : (1 : ℤ) ≤ lim.word := by omega
  unfold selectorPositivePowerBody selectorPositivePowerTime
  light_set (1 : ℤ)
  have hLoop : Ends lim P d (.for 3 (v 1) (.set 2 (v 2 *' v 0)))
      ⟨frame [base,exponent,1],μ⟩ (24*exponent+8) (Inv exponent) := by
    refine Ends.for Inv exponent 12 ?_ ?_ ?_ ?_ hExp ?_
    · rw [update_frame_setLocal]
      simp [Inv,setLocal]
    · intro j σ hj _ h
      change σ = _ at h
      subst σ
      have hBound (i : ℕ) (hi : i ≤ exponent) : (base : ℤ)^i ≤ lim.word := by
        have h := Nat.pow_le_pow_right hPositive hi
        exact (by exact_mod_cast h : (base : ℤ)^i ≤ ((base^exponent : ℕ) : ℤ)).trans hPower
      have hb := hBound j hj.le
      have hNext := hBound (j+1) hj
      have hProd : (base : ℤ)^j*(base : ℤ) ≤ lim.word := by simpa only [pow_succ] using hNext
      have hp0 : 0 ≤ (base : ℤ)^j*(base : ℤ) := by positivity
      have hb0 : 0 ≤ (base : ℤ)^j := by positivity
      light_set ((base : ℤ)^(j+1)) using pow_succ
      simp [Inv,update_frame_setLocal,setLocal,Nat.cast_add]
    · intro σ _ h
      exact h
    · intro j σ _ _ h
      change σ = _ at h
      subst σ
      light_side
    · simp [Expr.cost]
      omega
  refine Ends.pieceThen hLoop ?_ (by light_time)
  intro σ h
  change σ = _ at h
  subst σ
  have hFinal : (base : ℤ)^exponent ≤ lim.word := by exact_mod_cast hPower
  have hNonneg : 0 ≤ (base : ℤ)^exponent := by positivity
  light_set ((base : ℤ)^exponent)
  simp

/-- Build the forward rank permutation, invert it, and emit the five-word
shared context expected by the counted tensor router. -/
def selectorSharedTensorInverseBody (pPower pMap pInverse : ℕ) : Stmt :=
  .call pPower [v 2,v 0] 9 ;;
  .call pPower [v 1 *' v 2,v 0] 10 ;;
  .call pMap [v 0,v 1,v 2,v 9,k 0,v 3] 11 ;;
  .call pInverse [v 10,k 0,v 3,v 4] 11 ;;
  .store (v 5) (v 6) ;;
  .store (v 5 +' k 1) (v 7) ;;
  .store (v 5 +' k 2) (v 9) ;;
  .store (v 5 +' k 3) (v 4) ;;
  .store (v 5 +' k 4) (v 8) ;;
  .set 0 (v 10)

def selectorSharedTensorInverseTime (a b depth : ℕ) : ℕ :=
  2*selectorPositivePowerTime depth + selectorTensorMapGenerateTime a b depth +
    selectorTensorInverseMapTime ((a*b)^depth)+120

set_option maxHeartbeats 1500000 in
theorem selectorSharedTensorInverse_meets {lim : Limits} {P : Program}
    {d entry pPower pMap pStage pRow pCopy pInverse a b depth map inverse ctx rows cols offsets : ℕ}
    {μ : ℕ → ℤ}
    (hEntry : P[entry]? = some (selectorSharedTensorInverseBody pPower pMap pInverse))
    (hPower : P[pPower]? = some selectorPositivePowerBody)
    (hMapCode : P[pMap]? = some (selectorTensorMapGenerateBody pStage))
    (hStage : P[pStage]? = some (selectorTensorMapStageBody pRow))
    (hRow : P[pRow]? = some (selectorTensorMapRowBody pCopy))
    (hCopy : P[pCopy]? = some selectorTensorMapCopyBody)
    (hInverse : P[pInverse]? = some selectorTensorInverseMapBody)
    (ha : 0 < a) (hb : 0 < b)
    (hA : (a : ℤ) ≤ lim.word) (hB : (b : ℤ) ≤ lim.word) (hD : (depth : ℤ) ≤ lim.word)
    (hAB : ((a*b : ℕ) : ℤ) ≤ lim.word)
    (hMapFit : map+(a*b)^depth ≤ lim.space) (hInvFit : inverse+(a*b)^depth ≤ lim.space)
    (hCtxFit : ctx+5 ≤ lim.space)
    (_hRows : rows ≤ lim.space) (_hCols : cols ≤ lim.space) (_hOffsets : offsets ≤ lim.space)
    (hInvMap : Apart inverse ((a*b)^depth) map ((a*b)^depth))
    (hInvCtx : Apart inverse ((a*b)^depth) ctx 5)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hDepth : d+3 < lim.depth) :
    Meets lim P entry d [depth,a,b,map,inverse,ctx,rows,cols,offsets] μ
      (selectorSharedTensorInverseTime a b depth) (fun ret out =>
        ret = (((a*b)^depth : ℕ) : ℤ) ∧ selectorBucketTensorContext out ctx rows cols (b^depth) inverse offsets ∧
        (∀ word : Fin depth → Fin (a*b),
          out (inverse+selectorTensorRowMajor word) = (finFunctionFinEquiv word).val) ∧
        (∀ i, Outside map ((a*b)^depth) i → Outside inverse ((a*b)^depth) i →
          Outside ctx 5 i → out i = μ i)) := by
  let count := (a*b)^depth
  have hCount : (count : ℤ) ≤ lim.word := by omega
  have hStride : b^depth ≤ count := by
    rw [show count = a^depth*b^depth by simp [count,mul_pow]]
    exact Nat.le_mul_of_pos_left _ (pow_pos ha _)
  have hStrideW : ((b^depth : ℕ) : ℤ) ≤ lim.word := by omega
  have hSource : 0+count ≤ lim.space := by omega
  have hMul0 : 0 ≤ (a : ℤ)*(b : ℤ) := by positivity
  have hMulW : (a : ℤ)*(b : ℤ) ≤ lim.word := by exact_mod_cast hAB
  apply Meets.of_body hEntry
  unfold selectorSharedTensorInverseBody selectorSharedTensorInverseTime
  have hbPow := selectorPositivePower_meets (d := d+1) (μ := μ) hPower hb hB hD hStrideW
  light_call hbPow using selectorPositivePowerTime with stride mem₁ hBPost
  obtain ⟨hStrideVal,hMem⟩ := hBPost
  subst mem₁
  have habPow := selectorPositivePower_meets (d := d+1) (μ := μ) hPower (Nat.mul_pos ha hb) hAB hD hCount
  light_call habPow using Nat.cast_mul,selectorPositivePowerTime with cap mem₂ hABPost
  obtain ⟨hCountVal,hMem⟩ := hABPost
  subst mem₂
  have hMap := selectorTensorMapGenerate_meets (d := d+1) (μ := μ) hMapCode hStage hRow hCopy
    ha hb hD hA hB hAB hMapFit hSource hSpace (by omega)
  light_call hMap using hStrideVal with _ mem₃ hMapPost
  obtain ⟨hMapVal,hMapFrame⟩ := hMapPost
  have hInv := selectorTensorInverseMap_meets (d := d+1) hInverse hMapVal hSource hMapFit hInvFit hInvMap hSpace
  light_call hInv using hCountVal,count with _ mem₄ hInvPost
  obtain ⟨hInvVal,hInvFrame⟩ := hInvPost
  light_store ctx (rows : ℤ)
  light_store (ctx+1) (cols : ℤ) using Nat.cast_add
  light_store (ctx+2) ((b^depth : ℕ) : ℤ) using hStrideVal,Nat.cast_add
  light_store (ctx+3) (inverse : ℤ) using Nat.cast_add
  light_store (ctx+4) (offsets : ℤ) using Nat.cast_add
  light_set (count : ℤ) using hCountVal,count
  dsimp only
  refine ⟨rfl,?_,?_,?_⟩
  · unfold selectorBucketTensorContext
    refine ⟨?_,?_,?_,?_,Function.update_self _ _ _⟩
    all_goals simp
  · intro word
    have hw := selectorTensorRowMajor_lt word
    have hOut : Outside ctx 5 (inverse+selectorTensorRowMajor word) := by
      unfold Outside
      unfold Apart at hInvCtx
      omega
    unfold Outside at hOut
    rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega),
      Function.update_of_ne (by omega),Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
    exact hInvVal word
  · intro i hm hi hc
    unfold Outside at hc
    rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega),
      Function.update_of_ne (by omega),Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
    exact (hInvFrame i hi).trans (hMapFrame i hm)

/-- Produce the map, inverse and context once, then run the packed-request
sort and route entry on the whole request set. -/
def selectorPreparedPackedRankRouteBody (pPrepare pRoute : ℕ) : Stmt :=
  .call pPrepare [v 19,v 20,v 21,v 22,v 23,v 6,v 12,v 18,v 24] 25 ;;
  .call pRoute [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,v 15,v 16,v 17,v 18] 0

def selectorPreparedPackedRankRouteTime (a b depth requests buckets levelsL levelsR : ℕ) : ℕ :=
  selectorSharedTensorInverseTime a b depth +
    selectorPackedRankRouteTime requests buckets levelsL levelsR+60

set_option maxHeartbeats 1900000 in
theorem selectorPreparedPackedRankRoute_meets {lim : Limits} {P : Program}
    {d entry pRank pPair pLookup pStep pSortRoute pBuckets pSort pVisit pTile pOffsets
      a b depth buckets ptr ids ctx requests src key protect inverse offsets prepareKeep map pPrepare pPower pMap pStage pRow pCopy pInverse pRoute : ℕ} {μ : ℕ → ℤ}
    (L R : SelectorPackedRankRouteColumn requests) (keyOf : ℕ → ℕ)
    (ha : 0 < a) (hb : 0 < b) (hRowCap : L.count ≤ a^depth) (hColCap : R.count ≤ b^depth)
    (hEntry : P[entry]? = some (selectorPreparedPackedRankRouteBody pPrepare pRoute))
    (hRoute : P[pRoute]? = some (selectorPackedRankRouteBody pRank pSortRoute))
    (hPrepare : P[pPrepare]? = some (selectorSharedTensorInverseBody pPower pMap pInverse))
    (hPower : P[pPower]? = some selectorPositivePowerBody)
    (hMapCode : P[pMap]? = some (selectorTensorMapGenerateBody pStage))
    (hStage : P[pStage]? = some (selectorTensorMapStageBody pRow))
    (hRow : P[pRow]? = some (selectorTensorMapRowBody pCopy))
    (hCopy : P[pCopy]? = some selectorTensorMapCopyBody)
    (hInverseCode : P[pInverse]? = some selectorTensorInverseMapBody)
    (hRank : P[pRank]? = some (selectorPackedGroupRanksBody pPair pLookup))
    (hPair : P[pPair]? = some selectorGroupPairCodeBody)
    (hLookup : P[pLookup]? = some (selectorMaskLookupBody pStep))
    (hStep : P[pStep]? = some selectorMaskLookupStepBody)
    (hSortRoute : P[pSortRoute]? = some (selectorSortAndVisitBody pBuckets pVisit))
    (hBuckets : P[pBuckets]? = some (selectorRequestBucketsBody pSort))
    (hSort : P[pSort]? = some countSortBody)
    (hVisit : P[pVisit]? = some (selectorVisitBucketsBody pTile))
    (hTile : P[pTile]? = some (selectorBucketTensorRouteBody pOffsets))
    (hOffsets : P[pOffsets]? = some selectorRouteTensorOffsetsBody)
    (hLLoad : L.Loaded lim μ) (hRLoad : R.Loaded lim μ)
    (hLFit : L.Fits lim) (hRFit : R.Fits lim)
    (hRL : Apart R.output requests L.output requests)
    (hLRCatalog : Apart L.output requests R.catalog R.count)
    (hRLCatalog : Apart R.output requests L.catalog L.count)
    (hKeepLCatalog : L.catalog+L.count ≤ protect)
    (hKeepRCatalog : R.catalog+R.count ≤ protect)
    (hOffLCatalog : Apart offsets requests L.catalog L.count)
    (hOffRCatalog : Apart offsets requests R.catalog R.count)
    (hLRInput : Apart L.output requests R.input (2*requests))
    (hLRPowers : Apart L.output requests R.powers R.levels)
    (hKeyValues : ∀ i < requests, μ (key+i) = (keyOf i : ℤ))
    (hKeys : ∀ i < requests, keyOf i < buckets)
    (hA : (a : ℤ) ≤ lim.word) (hB : (b : ℤ) ≤ lim.word) (hD : (depth : ℤ) ≤ lim.word)
    (hAB : ((a*b : ℕ) : ℤ) ≤ lim.word)
    (hMapFit : map+(a*b)^depth ≤ lim.space)
    (hInvMap : Apart inverse ((a*b)^depth) map ((a*b)^depth))
    (hInvCtx : Apart inverse ((a*b)^depth) ctx 5)
    (hKeepMap : prepareKeep ≤ map) (hKeepInv : prepareKeep ≤ inverse) (hKeepCtx : prepareKeep ≤ ctx)
    (hKeepLData : L.catalog+L.count ≤ prepareKeep ∧ L.input+2*requests ≤ prepareKeep ∧
      L.powers+L.levels ≤ prepareKeep)
    (hKeepRData : R.catalog+R.count ≤ prepareKeep ∧ R.input+2*requests ≤ prepareKeep ∧
      R.powers+R.levels ≤ prepareKeep)
    (hKeepKeys : key+requests ≤ prepareKeep)
    (hLKeys : Apart L.output requests key requests) (hRKeys : Apart R.output requests key requests)
    (hLCtx : Apart L.output requests ctx 5) (hRCtx : Apart R.output requests ctx 5)
    (hLInv : Apart L.output requests inverse ((a*b)^depth))
    (hRInv : Apart R.output requests inverse ((a*b)^depth))
    (hSrcFit : src+requests ≤ lim.space) (hKeyFit : key+requests ≤ lim.space)
    (hPtrFit : ptr+buckets+1 ≤ lim.space) (hIdsFit : ids+requests ≤ lim.space)
    (hCtxKeep : ctx+5 ≤ protect) (hRowsKeep : L.output+requests ≤ protect)
    (hColsKeep : R.output+requests ≤ protect) (hInvKeep : inverse+(a*b)^depth ≤ protect)
    (hOffFit : offsets+requests ≤ lim.space)
    (hSrcIds : Apart src requests ids requests) (hSrcKeys : Apart src requests key requests)
    (hSrcPtr : Apart src requests ptr (buckets+1))
    (hIdsKeys : Apart ids requests key requests) (hIdsPtr : Apart ids requests ptr (buckets+1))
    (hKeysPtr : Apart key requests ptr (buckets+1))
    (hOffPtr : Apart offsets requests ptr (buckets+1))
    (hOffCtx : Apart offsets requests ctx 5)
    (hOffIds : Apart offsets requests ids requests)
    (hOffRows : Apart offsets requests L.output requests)
    (hOffCols : Apart offsets requests R.output requests)
    (hOffInv : Apart offsets requests inverse ((a*b)^depth))
    (hProtectSrc : protect ≤ src) (hProtectIds : protect ≤ ids) (hProtectPtr : protect ≤ ptr)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word) (hDepth : d+4 < lim.depth) :
    Meets lim P entry d [requests,src,ids,key,buckets,ptr,ctx,L.levels,L.count,L.catalog,
      L.input,L.powers,L.output,R.levels,R.count,R.catalog,R.input,R.powers,R.output,depth,a,b,map,inverse,offsets] μ
      (selectorPreparedPackedRankRouteTime a b depth requests buckets L.levels R.levels)
      (fun _ out =>
        (∀ j : Fin requests, out (offsets+j.val) =
          ((selectorTensorOutputRank
            ((L.rank j).castLE hRowCap : Fin (a^depth))
            ((R.rank j).castLE hColCap : Fin (b^depth))).val : ℤ)) ∧
        (∀ i < min protect prepareKeep, Outside offsets requests i → Outside L.output requests i →
          Outside R.output requests i → out i = μ i) ∧
        (∀ i < L.count, out (L.catalog+i) = μ (L.catalog+i)) ∧
        (∀ i < R.count, out (R.catalog+i) = μ (R.catalog+i)) ∧
        (∀ i < requests, out (ids+sortPos keyOf requests i) = (i : ℤ)) ∧
        (∀ t ≤ buckets, out (ptr+t) = (cntLt keyOf t requests : ℤ)) ∧
        (∀ j : Fin requests, out (L.output+j.val) = ((L.rank j).val : ℤ)) ∧
        (∀ j : Fin requests, out (R.output+j.val) = ((R.rank j).val : ℤ))) := by
  have hLCnt : (L.count : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr (Nat.le_add_right L.count (2^L.levels))).trans hLFit.word
  have hRCnt : (R.count : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr (Nat.le_add_right R.count (2^R.levels))).trans hRFit.word
  have hLLevels := hLFit.powers
  have hRLevels := hRFit.powers
  have hLCatalog := hLFit.catalog
  have hRCatalog := hRFit.catalog
  have hLInput := hLFit.input
  have hRInput := hRFit.input
  have hLOutput := hLFit.output
  have hROutput := hRFit.output
  apply Meets.of_body hEntry
  unfold selectorPreparedPackedRankRouteBody selectorPreparedPackedRankRouteTime
  refine Ends.callToThen
    (selectorSharedTensorInverse_meets (rows := L.output) (cols := R.output) (offsets := offsets) hPrepare hPower hMapCode hStage hRow hCopy hInverseCode
      ha hb hA hB hD hAB hMapFit (by omega) (by omega) (by omega) (by omega) (by omega)
      hInvMap hInvCtx hSpace (by omega)) ?_ (by light_side) (by omega) (by light_time)
  rintro _ mem ⟨_,hCtx,hInverse,hFrame⟩
  have hKeep (i : ℕ) (hi : i < prepareKeep) : mem i = μ i := by
    apply hFrame i <;> (apply Or.inl; omega)
  have hPreserve (C : SelectorPackedRankRouteColumn requests)
      (hData : C.catalog+C.count ≤ prepareKeep ∧ C.input+2*requests ≤ prepareKeep ∧
        C.powers+C.levels ≤ prepareKeep) (hLoad : C.Loaded lim μ) :
      C.Loaded lim mem := by
    obtain ⟨hC,hI,hP⟩ := hData
    apply hLoad.transport
    rintro _ _ (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) i hi
    all_goals exact hKeep _ (by omega)
  refine Ends.callTo (selectorPackedRankRoute_meets L R keyOf ha hb hRowCap hColCap hRoute
    hRank hPair hLookup hStep hSortRoute hBuckets hSort hVisit hTile hOffsets
    (hPreserve L hKeepLData hLLoad) (hPreserve R hKeepRData hRLoad) hLFit hRFit hRL
    hLRCatalog hRLCatalog hKeepLCatalog hKeepRCatalog hOffLCatalog hOffRCatalog
    hLRInput hLRPowers (fun i hi => (hKeep _ (by omega)).trans (hKeyValues i hi))
    hKeys hCtx hInverse hLKeys hRKeys hLCtx hRCtx hLInv hRInv hSrcFit hKeyFit
    hPtrFit hIdsFit hCtxKeep hRowsKeep hColsKeep hInvKeep hOffFit hSrcIds hSrcKeys hSrcPtr
    hIdsKeys hIdsPtr hKeysPtr hOffPtr hOffCtx hOffIds hOffRows hOffCols hOffInv hProtectSrc
    hProtectIds hProtectPtr hSpace hOne (by omega)) ?_ (by light_side) (by omega) (by light_time)
  rintro _ out ⟨hValues,hOutFrame,hLCat,hRCat,hSorted,hStarts,hRows,hCols⟩
  refine ⟨hValues,fun i hi ho hl hr => (hOutFrame i (by omega) ho hl hr).trans (hKeep i (by omega)),?_ ,?_,hSorted,hStarts,hRows,hCols⟩
  · intro i hi
    exact (hLCat i hi).trans (hKeep _ (by have := hKeepLData.1; omega))
  · intro i hi
    exact (hRCat i hi).trans (hKeep _ (by have := hKeepRData.1; omega))

end APSPResearch

end

/-! ### merged from `SelectorDenseGroupKeys` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp

namespace SelectorPackedRankRouteColumn

/-- Extend the canonical rank by zero outside the request array. -/
def groupRank {requests : ℕ} (C : SelectorPackedRankRouteColumn requests) (j : ℕ) : ℕ :=
  if hj : j < requests then (C.rank ⟨j,hj⟩).val else 0

theorem groupRank_at {requests : ℕ} (C : SelectorPackedRankRouteColumn requests) (j : Fin requests) :
    C.groupRank j.val = (C.rank j).val := by
  simp only [groupRank,dif_pos j.isLt,Fin.eta]

end SelectorPackedRankRouteColumn

/-- Bucket key for one occurrence with two authenticated owner groups.
The groups naming a shared tile are distinct from coordinates inside it. -/
def selectorDenseGroupKey {requests : ℕ}
    (L R : SelectorPackedRankRouteColumn requests) (j : ℕ) : ℕ :=
  L.groupRank j * R.count + R.groupRank j

theorem selectorDenseGroupKey_lt {requests : ℕ}
    (L R : SelectorPackedRankRouteColumn requests) {j : ℕ} (hj : j < requests) :
    selectorDenseGroupKey L R j < L.count*R.count := by
  unfold selectorDenseGroupKey
  rw [L.groupRank_at ⟨j,hj⟩,R.groupRank_at ⟨j,hj⟩]
  exact selectorPairKey_lt (L.rank ⟨j,hj⟩).isLt (R.rank ⟨j,hj⟩).isLt

theorem selectorDenseGroupKey_eq_iff {requests : ℕ}
    (L R : SelectorPackedRankRouteColumn requests) (i j : Fin requests) :
    selectorDenseGroupKey L R i.val = selectorDenseGroupKey L R j.val ↔
      L.group i = L.group j ∧ R.group i = R.group j := by
  unfold selectorDenseGroupKey
  rw [L.groupRank_at i,L.groupRank_at j,R.groupRank_at i,R.groupRank_at j]
  refine (selectorPairKey_eq_iff (R.rank i).isLt (R.rank j).isLt).trans ?_
  constructor
  · rintro ⟨hl,hr⟩
    exact ⟨(alignedSampledGroupRanks L.masks L.labels).injective (Fin.ext hl),
      (alignedSampledGroupRanks R.masks R.labels).injective (Fin.ext hr)⟩
  · rintro ⟨hl,hr⟩
    exact ⟨congrArg (fun x => (alignedSampledGroupRanks L.masks L.labels x).val) hl,
      congrArg (fun x => (alignedSampledGroupRanks R.masks R.labels x).val) hr⟩

/-- Rank both packed owner-group columns, then write the dense key column.
This is the period-one schedule, where the cyclic field is constant. -/
def selectorDenseGroupKeysBody (pRank pPairKeys : ℕ) : Stmt :=
  .call pRank [v 0,v 1,v 2,v 3,v 4,v 5,v 6] 14 ;;
  .call pRank [v 0,v 7,v 8,v 9,v 10,v 11,v 12] 14 ;;
  .call pPairKeys [v 0,v 6,v 12,v 8,v 13] 14 ;;
  .set 0 (v 2 *' v 8)

def selectorDenseGroupKeysTime (requests levelsL levelsR : ℕ) : ℕ :=
  selectorPackedGroupRanksTime requests levelsL + selectorPackedGroupRanksTime requests levelsR +
    (30*requests+20)+70

private theorem selectorDenseKeys_mem {μ mem : ℕ → ℤ} {dst requests base len : ℕ}
    (hFrame : SameOutside μ mem dst requests) (hSep : Apart dst requests base len)
    (i : ℕ) (hi : i < len) : mem (base+i) = μ (base+i) := by
  apply hFrame
  unfold Apart at hSep
  unfold Outside
  omega

set_option maxHeartbeats 1700000 in
theorem selectorDenseGroupKeys_meets {lim : Limits} {P : Program}
    {d entry pRank pPairKeys pPair pLookup pStep requests key : ℕ} {μ : ℕ → ℤ}
    (L R : SelectorPackedRankRouteColumn requests)
    (hEntry : P[entry]? = some (selectorDenseGroupKeysBody pRank pPairKeys))
    (hRank : P[pRank]? = some (selectorPackedGroupRanksBody pPair pLookup))
    (hPairKeys : P[pPairKeys]? = some selectorPairKeysBody)
    (hPair : P[pPair]? = some selectorGroupPairCodeBody)
    (hLookup : P[pLookup]? = some (selectorMaskLookupBody pStep))
    (hStep : P[pStep]? = some selectorMaskLookupStepBody)
    (hLLoad : L.Loaded lim μ) (hRLoad : R.Loaded lim μ) (hLFit : L.Fits lim) (hRFit : R.Fits lim)
    (hRL : Apart R.output requests L.output requests)
    (hLC : Apart L.output requests R.catalog R.count)
    (hLI : Apart L.output requests R.input (2*requests))
    (hLP : Apart L.output requests R.powers R.levels)
    (hKeyFit : key+requests ≤ lim.space)
    (hKeyL : Apart key requests L.output requests) (hKeyR : Apart key requests R.output requests)
    (hBuckets : ((L.count*R.count : ℕ) : ℤ) ≤ lim.word)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word) (hDepth : d+2 < lim.depth) :
    Meets lim P entry d [requests,L.levels,L.count,L.catalog,L.input,L.powers,L.output,
      R.levels,R.count,R.catalog,R.input,R.powers,R.output,key] μ
      (selectorDenseGroupKeysTime requests L.levels R.levels) (fun ret out =>
        ret = ((L.count*R.count : ℕ) : ℤ) ∧
        (∀ j < requests, out (key+j) = (selectorDenseGroupKey L R j : ℤ)) ∧
        (∀ i, Outside key requests i → Outside L.output requests i → Outside R.output requests i →
          out i = μ i)) := by
  have hLCnt : (L.count : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr (Nat.le_add_right L.count (2^L.levels))).trans hLFit.word
  have hRCnt : (R.count : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr (Nat.le_add_right R.count (2^R.levels))).trans hRFit.word
  have hLLevels := hLFit.powers
  have hRLevels := hRFit.powers
  have hLCatalog := hLFit.catalog
  have hRCatalog := hRFit.catalog
  have hLInput := hLFit.input
  have hRInput := hRFit.input
  have hLOutput := hLFit.output
  have hROutput := hRFit.output
  have hProduct : (L.count : ℤ)*(R.count : ℤ) ≤ lim.word := by exact_mod_cast hBuckets
  have hProduct0 : 0 ≤ (L.count : ℤ)*(R.count : ℤ) := by positivity
  apply Meets.of_body hEntry
  unfold selectorDenseGroupKeysBody selectorDenseGroupKeysTime
  have hLeft := L.meets (d := d+1) hRank hPair hLookup hStep hLLoad hLFit hSpace hOne (by omega)
  light_call hLeft with _ memL hLPost
  obtain ⟨hLRank,hLFrame⟩ := hLPost
  have hRLoad' : R.Loaded lim memL := by
    apply hRLoad.transport
    rintro _ _ (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) i hi
    · exact selectorDenseKeys_mem hLFrame hLC i hi
    · exact selectorDenseKeys_mem hLFrame hLI i hi
    · exact selectorDenseKeys_mem hLFrame hLP i hi
  have hRight := R.meets (d := d+1) hRank hPair hLookup hStep hRLoad' hRFit hSpace hOne (by omega)
  light_call hRight with _ memR hRPost
  obtain ⟨hRRank,hRFrame⟩ := hRPost
  have hLeftIn (j : ℕ) (hj : j < requests) : memR (L.output+j) = (L.groupRank j : ℤ) := by
    rw [L.groupRank_at ⟨j,hj⟩,selectorDenseKeys_mem hRFrame hRL j hj]
    exact hLRank ⟨j,hj⟩
  have hRightIn (j : ℕ) (hj : j < requests) : memR (R.output+j) = (R.groupRank j : ℤ) := by
    rw [R.groupRank_at ⟨j,hj⟩]
    exact hRRank ⟨j,hj⟩
  have hKeyCap (j : ℕ) (hj : j < requests) :
      ((L.groupRank j*R.count+R.groupRank j : ℕ) : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr (selectorDenseGroupKey_lt L R hj).le).trans hBuckets
  have hLeftFit (j : ℕ) (hj : j < requests) : (L.groupRank j : ℤ) ≤ lim.word := by
    rw [L.groupRank_at ⟨j,hj⟩]
    exact (Nat.cast_le.mpr (L.rank ⟨j,hj⟩).isLt.le).trans hLCnt
  have hKeys := selectorPairKeys_meets (d := d+1) hPairKeys hLeftIn hRightIn hKeyCap hLeftFit
    hRCnt hLOutput hROutput hKeyFit hKeyL hKeyR hSpace
  light_call hKeys with _ out hKeyPost
  obtain ⟨hKeyValues,hFrame⟩ := hKeyPost
  light_set ((L.count*R.count : ℕ) : ℤ) using Nat.cast_mul
  exact ⟨rfl,hKeyValues,fun i hk hL hR => (hFrame i hk).trans ((hRFrame i hR).trans (hLFrame i hL))⟩

/-- A packed occurrence already names one occupied group. Use its catalog
rank as the bucket key and call the prepared router with that catalog's count.
The final four inputs describe the occupied catalog and its packed requests. -/
def selectorOccupiedGroupRouteBody (pRank pRoute : ℕ) : Stmt :=
  .call pRank [v 0,v 25,v 4,v 26,v 27,v 28,v 3] 29 ;;
  .call pRoute [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,
    v 13,v 14,v 15,v 16,v 17,v 18,v 19,v 20,v 21,v 22,v 23,v 24] 0

set_option maxHeartbeats 1800000 in
theorem selectorOccupiedGroupRoute_meets {lim : Limits} {P : Program}
    {d entry pRank pPair pLookup pStep pRoute requests src ids ptr ctx depth a b
      map inverse offsets : ℕ} {μ : ℕ → ℤ}
    (C L R : SelectorPackedRankRouteColumn requests) (Q : ℤ → (ℕ → ℤ) → Prop)
    (hEntry : P[entry]? = some (selectorOccupiedGroupRouteBody pRank pRoute))
    (hRank : P[pRank]? = some (selectorPackedGroupRanksBody pPair pLookup))
    (hPair : P[pPair]? = some selectorGroupPairCodeBody)
    (hLookup : P[pLookup]? = some (selectorMaskLookupBody pStep))
    (hStep : P[pStep]? = some selectorMaskLookupStepBody)
    (hLoad : C.Loaded lim μ) (hFit : C.Fits lim)
    (hArgs : ∀ z ∈ ([src,ids,ptr,ctx,L.levels,L.count,L.catalog,L.input,L.powers,L.output,
        R.levels,R.count,R.catalog,R.input,R.powers,R.output,depth,a,b,map,inverse,offsets] : List ℤ),
      |z| ≤ lim.word)
    (hw : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word) (hDepth : d+2 < lim.depth)
    (hRoute : ∀ mem,
      (∀ j < requests, mem (C.output+j) = (C.groupRank j : ℤ)) →
      (∀ j < requests, C.groupRank j < C.count) → SameOutside μ mem C.output requests →
      Meets lim P pRoute (d+1) [requests,src,ids,C.output,C.count,ptr,ctx,L.levels,L.count,L.catalog,
        L.input,L.powers,L.output,R.levels,R.count,R.catalog,R.input,R.powers,R.output,depth,a,b,map,
        inverse,offsets] mem
        (selectorPreparedPackedRankRouteTime a b depth requests C.count L.levels R.levels) Q) :
    Meets lim P entry d [requests,src,ids,C.output,C.count,ptr,ctx,L.levels,L.count,L.catalog,
      L.input,L.powers,L.output,R.levels,R.count,R.catalog,R.input,R.powers,R.output,depth,a,b,map,
      inverse,offsets,C.levels,C.catalog,C.input,C.powers] μ
      (selectorPackedGroupRanksTime requests C.levels +
        selectorPreparedPackedRankRouteTime a b depth requests C.count L.levels R.levels+60) Q := by
  have hCnt : (C.count : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr (Nat.le_add_right C.count (2^C.levels))).trans hFit.word
  have hLevels := hFit.powers
  have hCatalog := hFit.catalog
  have hInput := hFit.input
  have hOutput := hFit.output
  apply Meets.of_body hEntry
  unfold selectorOccupiedGroupRouteBody
  refine Ends.callToThen (C.meets hRank hPair hLookup hStep hLoad hFit hw hOne (by omega))
    ?_ (by light_side) (by omega) (by light_time)
  rintro _ mem ⟨hValues,hFrame⟩
  have hKeys (j : ℕ) (hj : j < requests) : mem (C.output+j) = (C.groupRank j : ℤ) := by
    rw [C.groupRank_at ⟨j,hj⟩]
    exact hValues ⟨j,hj⟩
  have hLt (j : ℕ) (hj : j < requests) : C.groupRank j < C.count := by
    rw [C.groupRank_at ⟨j,hj⟩]
    exact (C.rank ⟨j,hj⟩).isLt
  have hArg0 := hArgs (src : ℤ) (by simp)
  have hArg1 := hArgs (ids : ℤ) (by simp)
  have hArg2 := hArgs (ptr : ℤ) (by simp)
  have hArg3 := hArgs (ctx : ℤ) (by simp)
  have hArg4 := hArgs (L.levels : ℤ) (by simp)
  have hArg5 := hArgs (L.count : ℤ) (by simp)
  have hArg6 := hArgs (L.catalog : ℤ) (by simp)
  have hArg7 := hArgs (L.input : ℤ) (by simp)
  have hArg8 := hArgs (L.powers : ℤ) (by simp)
  have hArg9 := hArgs (L.output : ℤ) (by simp)
  have hArg10 := hArgs (R.levels : ℤ) (by simp)
  have hArg11 := hArgs (R.count : ℤ) (by simp)
  have hArg12 := hArgs (R.catalog : ℤ) (by simp)
  have hArg13 := hArgs (R.input : ℤ) (by simp)
  have hArg14 := hArgs (R.powers : ℤ) (by simp)
  have hArg15 := hArgs (R.output : ℤ) (by simp)
  have hArg16 := hArgs (depth : ℤ) (by simp)
  have hArg17 := hArgs (a : ℤ) (by simp)
  have hArg18 := hArgs (b : ℤ) (by simp)
  have hArg19 := hArgs (map : ℤ) (by simp)
  have hArg20 := hArgs (inverse : ℤ) (by simp)
  have hArg21 := hArgs (offsets : ℤ) (by simp)
  exact Ends.callTo (hRoute mem hKeys hLt hFrame) (fun _ _ h => h) (by light_side)
    (by omega) (by light_time)

set_option maxHeartbeats 2200000 in
/-- Execute the occupied-group version with the fully checked prepared
router. Only the occupied catalog size is charged by the counting sort. -/
theorem selectorOccupiedPackedRankRoute_meets {lim : Limits} {P : Program}
    {d entry pRank pPair pLookup pStep pSortRoute pBuckets pSort pVisit pTile pOffsets
      a b depth ptr ids ctx requests src protect inverse offsets prepareKeep map pPrepare pPower pMap pStage pRow pCopy pInverse pRoute pPrepared : ℕ} {μ : ℕ → ℤ}
    (C L R : SelectorPackedRankRouteColumn requests)
    (ha : 0 < a) (hb : 0 < b) (hRowCap : L.count ≤ a^depth) (hColCap : R.count ≤ b^depth)
    (hEntry : P[entry]? = some (selectorOccupiedGroupRouteBody pRank pPrepared))
    (hPrepared : P[pPrepared]? = some (selectorPreparedPackedRankRouteBody pPrepare pRoute))
    (hRoute : P[pRoute]? = some (selectorPackedRankRouteBody pRank pSortRoute))
    (hPrepare : P[pPrepare]? = some (selectorSharedTensorInverseBody pPower pMap pInverse))
    (hPower : P[pPower]? = some selectorPositivePowerBody)
    (hMapCode : P[pMap]? = some (selectorTensorMapGenerateBody pStage))
    (hStage : P[pStage]? = some (selectorTensorMapStageBody pRow))
    (hRow : P[pRow]? = some (selectorTensorMapRowBody pCopy))
    (hCopy : P[pCopy]? = some selectorTensorMapCopyBody)
    (hInverseCode : P[pInverse]? = some selectorTensorInverseMapBody)
    (hRank : P[pRank]? = some (selectorPackedGroupRanksBody pPair pLookup))
    (hPair : P[pPair]? = some selectorGroupPairCodeBody)
    (hLookup : P[pLookup]? = some (selectorMaskLookupBody pStep))
    (hStep : P[pStep]? = some selectorMaskLookupStepBody)
    (hSortRoute : P[pSortRoute]? = some (selectorSortAndVisitBody pBuckets pVisit))
    (hBuckets : P[pBuckets]? = some (selectorRequestBucketsBody pSort))
    (hSort : P[pSort]? = some countSortBody)
    (hVisit : P[pVisit]? = some (selectorVisitBucketsBody pTile))
    (hTile : P[pTile]? = some (selectorBucketTensorRouteBody pOffsets))
    (hOffsets : P[pOffsets]? = some selectorRouteTensorOffsetsBody)
    (hLLoad : L.Loaded lim μ) (hRLoad : R.Loaded lim μ)
    (hLFit : L.Fits lim) (hRFit : R.Fits lim)
    (hRL : Apart R.output requests L.output requests)
    (hLRCatalog : Apart L.output requests R.catalog R.count)
    (hRLCatalog : Apart R.output requests L.catalog L.count)
    (hKeepLCatalog : L.catalog+L.count ≤ protect)
    (hKeepRCatalog : R.catalog+R.count ≤ protect)
    (hOffLCatalog : Apart offsets requests L.catalog L.count)
    (hOffRCatalog : Apart offsets requests R.catalog R.count)
    (hLRInput : Apart L.output requests R.input (2*requests))
    (hLRPowers : Apart L.output requests R.powers R.levels)
    (hOccupied : C.Loaded lim μ) (hOccupiedFit : C.Fits lim)
    (hKeyLCat : Apart C.output requests L.catalog L.count)
    (hKeyLInput : Apart C.output requests L.input (2*requests))
    (hKeyLPowers : Apart C.output requests L.powers L.levels)
    (hKeyRCat : Apart C.output requests R.catalog R.count)
    (hKeyRInput : Apart C.output requests R.input (2*requests))
    (hKeyRPowers : Apart C.output requests R.powers R.levels)
    (hA : (a : ℤ) ≤ lim.word) (hB : (b : ℤ) ≤ lim.word) (hD : (depth : ℤ) ≤ lim.word)
    (hAB : ((a*b : ℕ) : ℤ) ≤ lim.word)
    (hMapFit : map+(a*b)^depth ≤ lim.space)
    (hInvMap : Apart inverse ((a*b)^depth) map ((a*b)^depth))
    (hInvCtx : Apart inverse ((a*b)^depth) ctx 5)
    (hKeepMap : prepareKeep ≤ map) (hKeepInv : prepareKeep ≤ inverse) (hKeepCtx : prepareKeep ≤ ctx)
    (hKeepLData : L.catalog+L.count ≤ prepareKeep ∧ L.input+2*requests ≤ prepareKeep ∧
      L.powers+L.levels ≤ prepareKeep)
    (hKeepRData : R.catalog+R.count ≤ prepareKeep ∧ R.input+2*requests ≤ prepareKeep ∧
      R.powers+R.levels ≤ prepareKeep)
    (hKeepKeys : C.output+requests ≤ prepareKeep)
    (hLKeys : Apart L.output requests C.output requests) (hRKeys : Apart R.output requests C.output requests)
    (hLCtx : Apart L.output requests ctx 5) (hRCtx : Apart R.output requests ctx 5)
    (hLInv : Apart L.output requests inverse ((a*b)^depth))
    (hRInv : Apart R.output requests inverse ((a*b)^depth))
    (hSrcFit : src+requests ≤ lim.space)
    (hPtrFit : ptr+C.count+1 ≤ lim.space) (hIdsFit : ids+requests ≤ lim.space)
    (hCtxKeep : ctx+5 ≤ protect) (hRowsKeep : L.output+requests ≤ protect)
    (hColsKeep : R.output+requests ≤ protect) (hInvKeep : inverse+(a*b)^depth ≤ protect)
    (hOffFit : offsets+requests ≤ lim.space)
    (hSrcIds : Apart src requests ids requests) (hSrcKeys : Apart src requests C.output requests)
    (hSrcPtr : Apart src requests ptr (C.count+1))
    (hIdsKeys : Apart ids requests C.output requests) (hIdsPtr : Apart ids requests ptr (C.count+1))
    (hKeysPtr : Apart C.output requests ptr (C.count+1))
    (hOffPtr : Apart offsets requests ptr (C.count+1))
    (hOffCtx : Apart offsets requests ctx 5)
    (hOffIds : Apart offsets requests ids requests)
    (hOffRows : Apart offsets requests L.output requests)
    (hOffCols : Apart offsets requests R.output requests)
    (hOffInv : Apart offsets requests inverse ((a*b)^depth))
    (hProtectSrc : protect ≤ src) (hProtectIds : protect ≤ ids) (hProtectPtr : protect ≤ ptr)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word) (hDepth : d+5 < lim.depth) :
    Meets lim P entry d [requests,src,ids,C.output,C.count,ptr,ctx,L.levels,L.count,L.catalog,
      L.input,L.powers,L.output,R.levels,R.count,R.catalog,R.input,R.powers,R.output,depth,a,b,map,inverse,offsets,C.levels,C.catalog,C.input,C.powers] μ
      (selectorPackedGroupRanksTime requests C.levels +
        selectorPreparedPackedRankRouteTime a b depth requests C.count L.levels R.levels+60)
      (fun _ out =>
        (∀ j : Fin requests, out (offsets+j.val) =
          ((selectorTensorOutputRank
            ((L.rank j).castLE hRowCap : Fin (a^depth))
            ((R.rank j).castLE hColCap : Fin (b^depth))).val : ℤ)) ∧
        (∀ i < min protect prepareKeep, Outside offsets requests i → Outside L.output requests i →
          Outside R.output requests i → Outside C.output requests i → out i = μ i) ∧
        (∀ i < L.count, out (L.catalog+i) = μ (L.catalog+i)) ∧
        (∀ i < R.count, out (R.catalog+i) = μ (R.catalog+i)) ∧
        (∀ i < requests, out (ids+sortPos C.groupRank requests i) = (i : ℤ)) ∧
        (∀ t ≤ C.count, out (ptr+t) = (cntLt C.groupRank t requests : ℤ)) ∧
        (∀ j : Fin requests, out (L.output+j.val) = ((L.rank j).val : ℤ)) ∧
        (∀ j : Fin requests, out (R.output+j.val) = ((R.rank j).val : ℤ))) := by
  have hLCnt : (L.count : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr (Nat.le_add_right L.count (2^L.levels))).trans hLFit.word
  have hRCnt : (R.count : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr (Nat.le_add_right R.count (2^R.levels))).trans hRFit.word
  have hLLevels := hLFit.powers
  have hRLevels := hRFit.powers
  have hLCatalog := hLFit.catalog
  have hRCatalog := hRFit.catalog
  have hLInput := hLFit.input
  have hRInput := hRFit.input
  have hLOutput := hLFit.output
  have hROutput := hRFit.output
  have hArgs (z : ℤ) (hz : z ∈ ([src,ids,ptr,ctx,L.levels,L.count,L.catalog,L.input,L.powers,L.output,
        R.levels,R.count,R.catalog,R.input,R.powers,R.output,depth,a,b,map,inverse,offsets] : List ℤ)) :
      |z| ≤ lim.word := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Nat.abs_cast] <;> omega
  refine selectorOccupiedGroupRoute_meets C L R _ hEntry hRank hPair hLookup hStep
    hOccupied hOccupiedFit hArgs hSpace hOne (by omega) ?_
  intro mem hKeyValues hKeys hFrame
  have hLLoad' : L.Loaded lim mem := by
    apply hLLoad.transport
    rintro _ _ (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) i hi
    · exact selectorDenseKeys_mem hFrame hKeyLCat i hi
    · exact selectorDenseKeys_mem hFrame hKeyLInput i hi
    · exact selectorDenseKeys_mem hFrame hKeyLPowers i hi
  have hRLoad' : R.Loaded lim mem := by
    apply hRLoad.transport
    rintro _ _ (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) i hi
    · exact selectorDenseKeys_mem hFrame hKeyRCat i hi
    · exact selectorDenseKeys_mem hFrame hKeyRInput i hi
    · exact selectorDenseKeys_mem hFrame hKeyRPowers i hi
  refine (selectorPreparedPackedRankRoute_meets L R C.groupRank ha hb hRowCap hColCap
    hPrepared hRoute hPrepare hPower hMapCode hStage hRow hCopy hInverseCode hRank hPair hLookup
    hStep hSortRoute hBuckets hSort hVisit hTile hOffsets hLLoad' hRLoad' hLFit hRFit hRL hLRCatalog
    hRLCatalog hKeepLCatalog hKeepRCatalog hOffLCatalog hOffRCatalog hLRInput hLRPowers hKeyValues
    hKeys hA hB hD hAB hMapFit hInvMap hInvCtx hKeepMap hKeepInv hKeepCtx hKeepLData hKeepRData
    hKeepKeys hLKeys hRKeys hLCtx hRCtx hLInv hRInv hSrcFit hOccupiedFit.output hPtrFit hIdsFit
    hCtxKeep hRowsKeep hColsKeep hInvKeep hOffFit hSrcIds hSrcKeys hSrcPtr hIdsKeys hIdsPtr hKeysPtr
    hOffPtr hOffCtx hOffIds hOffRows hOffCols hOffInv hProtectSrc hProtectIds hProtectPtr
    hSpace hOne hDepth).mono le_rfl ?_
  rintro _ out ⟨hVals,hKeep,hLCat,hRCat,hSorted,hStarts,hRows,hCols⟩
  exact ⟨hVals,fun i hi ho hl hr hk => (hKeep i hi ho hl hr).trans (hFrame i hk),
    fun i hi => (hLCat i hi).trans (selectorDenseKeys_mem hFrame hKeyLCat i hi),
    fun i hi => (hRCat i hi).trans (selectorDenseKeys_mem hFrame hKeyRCat i hi),hSorted,hStarts,hRows,hCols⟩

end APSPResearch

end

/-! ### merged from `SelectorHighIncidencePacking` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp

/-- Enumerate the admitted occupied-group IDs for a request. The coefficient
is checked at the incidence, so one request is charged to only its class. -/
noncomputable def selectorHighCoefficientRoutes {G Q : Type*} {q requests groups : ℕ}
    {reqs : Finset Q} {active : Finset (G × Fin q)}
    (req : Fin requests ≃ reqs) (group : Fin groups ≃ active)
    (coeff : Q → Fin q) (routes : Q → G → Prop) : Fin requests → Finset (Fin groups) := by
  classical
  exact fun r => Finset.univ.filter (fun g =>
    routes (req r).val (group g).val.1 ∧ coeff (req r).val = (group g).val.2)

theorem selectorHighCoefficientRoutes_mem {G Q : Type*} {q requests groups : ℕ}
    {reqs : Finset Q} {active : Finset (G × Fin q)}
    (req : Fin requests ≃ reqs) (group : Fin groups ≃ active)
    (coeff : Q → Fin q) (routes : Q → G → Prop) (r : Fin requests) (g : Fin groups) :
    g ∈ selectorHighCoefficientRoutes req group coeff routes r ↔
      routes (req r).val (group g).val.1 ∧ coeff (req r).val = (group g).val.2 := by
  simp [selectorHighCoefficientRoutes]

open Classical in
/-- The sparse occurrence list contains exactly the pairs counted in the
finite high-route ledger. Repeated original request IDs represent distinct
admitted groups, and a fixed request/group pair appears once. -/
theorem selectorHighCoefficientIncidences_length {G Q : Type*} {q requests groups : ℕ}
    {reqs : Finset Q} {active : Finset (G × Fin q)}
    (req : Fin requests ≃ reqs) (group : Fin groups ≃ active)
    (coeff : Q → Fin q) (routes : Q → G → Prop) :
    (ownerRouteIncidences (selectorHighCoefficientRoutes req group coeff routes)).length =
      ∑ g ∈ active, (reqs.filter (fun r => routes r g.1 ∧ coeff r = g.2)).card := by
  classical
  let route := selectorHighCoefficientRoutes req group coeff routes
  have hCard (r : Fin requests) :
      (route r).card = (active.filter fun g => routes (req r).val g.1 ∧ coeff (req r).val = g.2).card := by
    apply Finset.card_bij (fun g _ => (group g).val)
    · intro g hg
      exact Finset.mem_filter.mpr ⟨(group g).property,
        (selectorHighCoefficientRoutes_mem req group coeff routes r g).mp hg⟩
    · intro i _ j _ he
      exact group.injective (Subtype.ext he)
    · intro g hg
      obtain ⟨hg',hRoute⟩ := Finset.mem_filter.mp hg
      let gi := group.symm ⟨g,hg'⟩
      have hEq : group gi = ⟨g,hg'⟩ := group.apply_symm_apply _
      refine ⟨gi,?_,congrArg Subtype.val hEq⟩
      apply (selectorHighCoefficientRoutes_mem req group coeff routes r gi).mpr
      simpa only [hEq] using hRoute
  rw [ownerRouteIncidences_length,selectorSumFilteredPairs active reqs
    (fun g r => routes r g.1 ∧ coeff r = g.2)]
  calc
    _ = ∑ r : Fin requests, (active.filter fun g =>
        routes (req r).val g.1 ∧ coeff (req r).val = g.2).card := Finset.sum_congr rfl (fun r _ => hCard r)
    _ = ∑ r : reqs, (active.filter fun g => routes r.val g.1 ∧ coeff r.val = g.2).card :=
      Equiv.sum_comp req (fun r : reqs =>
        (active.filter fun g => routes r.val g.1 ∧ coeff r.val = g.2).card)
    _ = _ := by
      simpa only [Finset.attach_eq_univ] using Finset.sum_attach reqs
        (fun r => (active.filter fun g => routes r g.1 ∧ coeff r = g.2).card)

open Classical in
/-- The routed occurrence stream can be charged directly to the existing
Cartesian local bounds, with no allocation indexed by a Cartesian universe. -/
theorem selectorHighCoefficientIncidences_le
    {J Q : Type*} [Fintype J] [DecidableEq J] {G : J → Type*} [∀ j, DecidableEq (G j)]
    {q n groups : ℕ} {reqs : Finset Q} {active : Finset ((∀ j, G j) × Fin q)}
    (req : Fin n ≃ reqs) (group : Fin groups ≃ active)
    (localGroups : ∀ j, Finset (G j)) (coeff : Q → Fin q)
    (size : ∀ j, G j → ℕ) (routes : Q → (∀ j, G j) → Prop)
    (localRoutes : Q → ∀ j, G j → Prop) (pointwise total routeCap : J → ℕ)
    (hactive : active ⊆ (Fintype.piFinset localGroups) ×ˢ Finset.univ)
    (hsize : ∀ j g, g ∈ localGroups j → 0 < size j g ∧ size j g ≤ pointwise j)
    (htotal : ∀ j, (∑ g ∈ localGroups j, size j g) ≤ total j)
    (hroute : ∀ r ∈ reqs, ∀ g ∈ Fintype.piFinset localGroups, routes r g →
      ∀ j, localRoutes r j (g j))
    (hcap : ∀ r ∈ reqs, ∀ j, ((localGroups j).filter (localRoutes r j)).card ≤ routeCap j) :
    (ownerRouteIncidences (selectorHighCoefficientRoutes req group coeff routes)).length ≤
      reqs.card*(∏ j, routeCap j) := by
  rw [selectorHighCoefficientIncidences_length]
  exact (selectorCartesianCoefficientCounts localGroups reqs q active coeff size routes
    localRoutes pointwise total routeCap hactive hsize htotal hroute hcap).2.2

/-- Each occurrence carries its original request ID and occupied group ID.
Use the latter to gather that group's two descriptor words from the catalog;
no scan over possible inactive groups is performed. -/
def selectorHighIncidencePackBody : Stmt :=
  .for 4 (v 0) (
    .set 5 (M (v 1 +' k 2 *' v 4 +' k 1)) ;;
    .store (v 3 +' k 2 *' v 4) (M (v 2 +' k 2 *' v 5)) ;;
    .store (v 3 +' k 2 *' v 4 +' k 1) (M (v 2 +' k 2 *' v 5 +' k 1))) ;;
  .set 0 (k 0)

def selectorHighIncidencePackTime (occurrences : ℕ) : ℕ := 95*occurrences+20

set_option maxHeartbeats 1500000 in
theorem selectorHighIncidencePack_meets {lim : Limits} {P : Program}
    {d entry requests groups incidence payload dst : ℕ} {μ : ℕ → ℤ}
    (route : Fin requests → Finset (Fin groups))
    {maskCount : ℕ} (masks : Finset (Fin maskCount)) (labels : Fin maskCount → Finset ℕ)
    (tag : Fin groups → (masks.sigma labels : Finset (Σ _ : Fin maskCount, ℕ)))
    (hEntry : P[entry]? = some selectorHighIncidencePackBody)
    (hInput : ∀ i : Fin (ownerRouteIncidences route).length,
      μ (incidence+2*i.val) = ((ownerRouteIncidenceVector route).get i).1.val ∧
      μ (incidence+2*i.val+1) = ((ownerRouteIncidenceVector route).get i).2.val)
    (hPayload : ∀ g : Fin groups,
      μ (payload+2*g.val) = ((tag g).val.1.val : ℤ) ∧
      μ (payload+2*g.val+1) = ((tag g).val.2 : ℤ) ∧
      ((tag g).val.1.val : ℤ) ≤ lim.word ∧ ((tag g).val.2 : ℤ) ≤ lim.word)
    (hInc : incidence+2*(ownerRouteIncidences route).length ≤ lim.space)
    (hPay : payload+2*groups ≤ lim.space)
    (hDst : dst+2*(ownerRouteIncidences route).length ≤ lim.space)
    (hDstInc : Apart dst (2*(ownerRouteIncidences route).length) incidence (2*(ownerRouteIncidences route).length))
    (hDstPay : Apart dst (2*(ownerRouteIncidences route).length) payload (2*groups))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hTwo : (2 : ℤ) ≤ lim.word) :
    let entries := ownerRouteIncidenceVector route
    let occurrences := (ownerRouteIncidences route).length
    Meets lim P entry d [occurrences,incidence,payload,dst] μ (selectorHighIncidencePackTime occurrences)
      (fun _ out => (∀ i : Fin occurrences,
        let g := tag (entries.get i).2
        out (dst+2*i.val) = (g.val.1.val : ℤ) ∧ out (dst+2*i.val+1) = (g.val.2 : ℤ) ∧
        (g.val.1.val : ℤ) ≤ lim.word ∧ (g.val.2 : ℤ) ≤ lim.word) ∧
        SameOutside μ out dst (2*occurrences)) := by
  dsimp only
  apply Meets.of_body hEntry
  let entries := ownerRouteIncidenceVector route
  let count := (ownerRouteIncidences route).length
  let Inv (k : ℕ) (mem : ℕ → ℤ) :=
    (∀ i : Fin count, i.val < k → mem (dst+2*i.val) = ((tag (entries.get i).2).val.1.val : ℤ) ∧
      mem (dst+2*i.val+1) = ((tag (entries.get i).2).val.2 : ℤ)) ∧ SameOutside μ mem dst (2*count)
  have hCountW : (count : ℤ) ≤ lim.word := by omega
  unfold selectorHighIncidencePackBody selectorHighIncidencePackTime
  refine Ends.next (95*count+10) (Ends.forScratch [5] Inv count 82
    ⟨by simp,SameOn.refl⟩ ?_ ?_ ?_ (by simp) (by simp) hCountW ?_) ?_
  · intro i loc mem hi hInv
    obtain ⟨hDone,hFrame⟩ := hInv
    let g := (entries.get ⟨i,hi⟩).2
    have hGroup : g.val < groups := g.isLt
    have hID : mem (incidence+2*i+1) = (g.val : ℤ) :=
      (hFrame _ (by unfold Outside Apart at *; omega)).trans (hInput ⟨i,hi⟩).2
    obtain ⟨hMask,hLabel,hMaskW,hLabelW⟩ := hPayload g
    have hM : mem (payload+2*g.val) = ((tag g).val.1.val : ℤ) :=
      (hFrame _ (by unfold Outside Apart at *; omega)).trans hMask
    have hL : mem (payload+2*g.val+1) = ((tag g).val.2 : ℤ) :=
      (hFrame _ (by unfold Outside Apart at *; omega)).trans hLabel
    have hIAddr : ((incidence : ℤ)+2*(i : ℤ)+1).toNat = incidence+2*i+1 := by omega
    have hMAddr : ((payload : ℤ)+2*(g.val : ℤ)).toNat = payload+2*g.val := by omega
    have hLAddr : ((payload : ℤ)+2*(g.val : ℤ)+1).toNat = payload+2*g.val+1 := by omega
    have hIDZ := (congrArg mem hIAddr).trans hID
    have hMZ := (congrArg mem hMAddr).trans hM
    have hLZ := (congrArg mem hLAddr).trans hL
    have hNe : payload+2*g.val+1 ≠ dst+2*i := by unfold Apart at hDstPay; omega
    have hLKeep :
        Function.update mem (dst+2*i) ((tag g).val.1.val : ℤ) (payload+2*g.val+1) =
          ((tag g).val.2 : ℤ) := (Function.update_of_ne hNe _ _).trans hL
    have hLKeepZ :
        Function.update mem (dst+2*i) ((tag g).val.1.val : ℤ)
          ((payload : ℤ)+2*(g.val : ℤ)+1).toNat = ((tag g).val.2 : ℤ) := by
      rw [hLAddr,hLKeep]
    light_set (g.val : ℤ) using hIAddr,hID,hIDZ
    light_store (dst+2*i) ((tag g).val.1.val : ℤ) using hMAddr,hM,hMZ,Nat.cast_add,Nat.cast_mul
    light_store (dst+2*i+1) ((tag g).val.2 : ℤ) using hLAddr,hL,hLZ,hLKeep,hLKeepZ,Nat.cast_add,Nat.cast_mul
    refine ⟨?_,?_⟩
    · intro j hj
      dsimp only
      by_cases hEq : j.val = i
      · have hJ : j = ⟨i,hi⟩ := Fin.ext hEq
        subst j
        exact ⟨by rw [Function.update_of_ne (by omega),Function.update_self],Function.update_self _ _ _⟩
      · obtain ⟨hl,hr⟩ := hDone j (by omega)
        refine ⟨?_,?_⟩
        · rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
          exact hl
        · rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
          exact hr
    · intro z hz
      dsimp only
      unfold Outside at hz
      rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
      exact hFrame _ hz
  · intro loc mem hInv
    refine Ends.setTo 0 ⟨fun i => ?_,hInv.2⟩ (by light_side) (by light_time [count])
    exact ⟨(hInv.1 i i.isLt).1,(hInv.1 i i.isLt).2,(hPayload (entries.get i).2).2.2⟩
  · intros
    light_side
  · simp only [Expr.cost]
    have hh := Nat.mul_le_mul_left count (show 1+82+7 ≤ 95 by decide)
    omega
  · light_time [count]

/-- The descriptor column names the same active-group universe as the
incidence vector. The equivalence rules out collisions between groups. -/
def selectorHighIncidenceColumn {requests groups maskCount : ℕ}
    (route : Fin requests → Finset (Fin groups))
    (masks : Finset (Fin maskCount)) (labels : Fin maskCount → Finset ℕ)
    (tag : Fin groups ≃ (masks.sigma labels : Finset (Σ _ : Fin maskCount, ℕ)))
    (levels catalog input powers key : ℕ) : SelectorPackedRankRouteColumn (ownerRouteIncidences route).length where
  maskCount := maskCount
  masks := masks
  labels := labels
  group i := tag (ownerRouteIncidenceVector route |>.get i).2
  levels := levels
  catalog := catalog
  input := input
  powers := powers
  output := key

/-- Transfer the generated words to the exact input contract of the
occupied-group router, reusing its immutable sorted catalog and powers. -/
theorem selectorHighIncidenceColumn_loaded {lim : Limits}
    {requests groups maskCount levels catalog input powers key : ℕ} {μ out : ℕ → ℤ}
    (route : Fin requests → Finset (Fin groups))
    (masks : Finset (Fin maskCount)) (labels : Fin maskCount → Finset ℕ)
    (tag : Fin groups ≃ (masks.sigma labels : Finset (Σ _ : Fin maskCount, ℕ)))
    (hCatalog : ∀ i, μ (catalog+i.val) = ((alignedSampledGroupCodeVector masks labels).get i : ℤ) ∧
      ((alignedSampledGroupCodeVector masks labels).get i : ℤ) ≤ lim.word)
    (hPow : ∀ j < levels, μ (powers+j) = ((2^j : ℕ) : ℤ))
    (hFrame : SameOutside μ out input (2*(ownerRouteIncidences route).length))
    (hCatSep : Apart input (2*(ownerRouteIncidences route).length) catalog (masks.sigma labels).card)
    (hPowSep : Apart input (2*(ownerRouteIncidences route).length) powers levels)
    (hWords : ∀ i : Fin (ownerRouteIncidences route).length,
      let g := tag (ownerRouteIncidenceVector route |>.get i).2
      out (input+2*i.val) = (g.val.1.val : ℤ) ∧ out (input+2*i.val+1) = (g.val.2 : ℤ) ∧
      (g.val.1.val : ℤ) ≤ lim.word ∧ (g.val.2 : ℤ) ≤ lim.word) :
    (selectorHighIncidenceColumn route masks labels tag levels catalog input powers key).Loaded lim out := by
  simp only [SelectorPackedRankRouteColumn.Loaded,selectorHighIncidenceColumn,SelectorPackedRankRouteColumn.count]
  refine ⟨fun i => ?_,hWords,fun j hj => ?_⟩
  · have hi := i.isLt
    rw [hFrame (catalog+i.val) (by unfold Outside Apart at *; omega)]
    exact hCatalog i
  · rw [hFrame (powers+j) (by unfold Outside Apart at *; omega)]
    exact hPow j hj

theorem selectorHighIncidenceColumn_count {requests groups maskCount : ℕ}
    (route : Fin requests → Finset (Fin groups))
    (masks : Finset (Fin maskCount)) (labels : Fin maskCount → Finset ℕ)
    (tag : Fin groups ≃ (masks.sigma labels : Finset (Σ _ : Fin maskCount, ℕ)))
    (levels catalog input powers key : ℕ) :
    (selectorHighIncidenceColumn route masks labels tag levels catalog input powers key).count = groups := by
  have h := Fintype.card_congr tag.symm
  simpa [selectorHighIncidenceColumn,SelectorPackedRankRouteColumn.count] using h

set_option maxHeartbeats 1500000 in
/-- The executable gather prepares the occupied-group column, retaining the
original request IDs in the sparse incidence array for later scatter. -/
theorem selectorHighIncidencePack_column_meets {lim : Limits} {P : Program}
    {d entry requests groups incidence payload input levels catalog powers key maskCount : ℕ} {μ : ℕ → ℤ}
    (route : Fin requests → Finset (Fin groups))
    (masks : Finset (Fin maskCount)) (labels : Fin maskCount → Finset ℕ)
    (tag : Fin groups ≃ (masks.sigma labels : Finset (Σ _ : Fin maskCount, ℕ)))
    (hEntry : P[entry]? = some selectorHighIncidencePackBody)
    (hInput : ∀ i : Fin (ownerRouteIncidences route).length,
      μ (incidence+2*i.val) = ((ownerRouteIncidenceVector route).get i).1.val ∧
      μ (incidence+2*i.val+1) = ((ownerRouteIncidenceVector route).get i).2.val)
    (hPayload : ∀ g : Fin groups,
      μ (payload+2*g.val) = ((tag g).val.1.val : ℤ) ∧
      μ (payload+2*g.val+1) = ((tag g).val.2 : ℤ) ∧
      ((tag g).val.1.val : ℤ) ≤ lim.word ∧ ((tag g).val.2 : ℤ) ≤ lim.word)
    (hCatalog : ∀ i, μ (catalog+i.val) = ((alignedSampledGroupCodeVector masks labels).get i : ℤ) ∧
      ((alignedSampledGroupCodeVector masks labels).get i : ℤ) ≤ lim.word)
    (hPow : ∀ j < levels, μ (powers+j) = ((2^j : ℕ) : ℤ))
    (hInc : incidence+2*(ownerRouteIncidences route).length ≤ lim.space)
    (hPay : payload+2*groups ≤ lim.space)
    (hDst : input+2*(ownerRouteIncidences route).length ≤ lim.space)
    (hDstInc : Apart input (2*(ownerRouteIncidences route).length) incidence (2*(ownerRouteIncidences route).length))
    (hDstPay : Apart input (2*(ownerRouteIncidences route).length) payload (2*groups))
    (hCatSep : Apart input (2*(ownerRouteIncidences route).length) catalog (masks.sigma labels).card)
    (hPowSep : Apart input (2*(ownerRouteIncidences route).length) powers levels)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hTwo : (2 : ℤ) ≤ lim.word) :
    let occurrences := (ownerRouteIncidences route).length
    let C := selectorHighIncidenceColumn route masks labels tag levels catalog input powers key
    Meets lim P entry d [occurrences,incidence,payload,input] μ (selectorHighIncidencePackTime occurrences)
      (fun _ out => C.Loaded lim out ∧
        (∀ i : Fin occurrences, out (incidence+2*i.val) = ((ownerRouteIncidenceVector route).get i).1.val) ∧
        SameOutside μ out input (2*occurrences)) := by
  refine (selectorHighIncidencePack_meets route masks labels tag hEntry hInput hPayload
    hInc hPay hDst hDstInc hDstPay hSpace hTwo).mono le_rfl ?_
  rintro _ out ⟨hWords,hFrame⟩
  refine ⟨selectorHighIncidenceColumn_loaded route masks labels tag hCatalog hPow hFrame
    hCatSep hPowSep hWords,fun i => ?_,hFrame⟩
  have hi := i.isLt
  exact (hFrame _ (by unfold Outside Apart at *; omega)).trans (hInput i).1

end APSPResearch

end

/-! ### merged from `SelectorHighIncidenceEmit` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Expand a request's compact list of routed group IDs in place in the
incidence schedule, repeating the request ID once per admitted group. -/
def selectorEmitIncidenceRowBody : Stmt :=
  .for 4 (v 3) (
    .set 5 (v 0 +' k 2 *' v 4) ;;
    .store (v 5) (v 1) ;;
    .store (v 5 +' k 1) (M (v 2 +' v 4))) ;;
  .set 0 (v 3)

def selectorEmitIncidenceRowTime (count : ℕ) : ℕ := 60*count+20

theorem selectorEmitIncidenceRow_meets {lim : Limits} {P : Program}
    {d entry dst row src count : ℕ} {μ : ℕ → ℤ} (group : ℕ → ℕ)
    (he : P[entry]? = some selectorEmitIncidenceRowBody)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hTwo : 2 ≤ lim.word) (_hRow : (row : ℤ) ≤ lim.word)
    (hSrc : src+count ≤ lim.space) (hDst : dst+2*count ≤ lim.space)
    (hSep : Apart src count dst (2*count))
    (hInput : ∀ i < count, μ (src+i) = (group i : ℤ) ∧ (group i : ℤ) ≤ lim.word) :
    Meets lim P entry d [dst,row,src,count] μ (selectorEmitIncidenceRowTime count) (fun ret out =>
      ret = (count : ℤ) ∧ (∀ i < count,
        out (dst+2*i) = (row : ℤ) ∧ out (dst+2*i+1) = (group i : ℤ)) ∧
      SameOutside μ out dst (2*count)) := by
  apply Meets.of_body he
  let Inv (j : ℕ) (mem : ℕ → ℤ) :=
    (∀ i < j, mem (dst+2*i) = (row : ℤ) ∧ mem (dst+2*i+1) = (group i : ℤ)) ∧
    SameOutside μ mem dst (2*count)
  have hCount : (count : ℤ) ≤ lim.word := by omega
  unfold selectorEmitIncidenceRowBody selectorEmitIncidenceRowTime
  refine Ends.next (60*count+10) (Ends.forScratch [5] Inv count 50
    ⟨by simp,SameOn.refl⟩ ?_ ?_ (by intros; light_side) (by simp) (by simp) hCount ?_) ?_
  · intro j loc mem hj hInv
    let addr := dst+2*j
    obtain ⟨hDone,hFrame⟩ := hInv
    obtain ⟨hGroup,hGroupFit⟩ := hInput j hj
    have hWord : mem (src+j) = (group j : ℤ) :=
      (hFrame _ (by unfold Outside Apart at *; omega)).trans hGroup
    have hRead : mem ((src : ℤ)+(j : ℤ)).toNat = (group j : ℤ) := by
      rw [show ((src : ℤ)+(j : ℤ)).toNat = src+j by omega, hWord]
    have hKeep : addr ≠ src+j := by unfold addr Apart at *; omega
    have hAddr : addr+1 < lim.space := by unfold addr; omega
    light_set (addr : ℤ) using addr,Nat.cast_add,Nat.cast_mul
    light_store addr (row : ℤ) using addr,Nat.cast_add,Nat.cast_mul
    have hWord' : Function.update mem addr (row : ℤ) (src+j) = (group j : ℤ) :=
      (Function.update_of_ne (Ne.symm hKeep) ..).trans hWord
    have hRead' : Function.update mem addr (row : ℤ) ((src : ℤ)+(j : ℤ)).toNat = (group j : ℤ) := by
      rw [show ((src : ℤ)+(j : ℤ)).toNat = src+j by omega, hWord']
    light_store (addr+1) (group j : ℤ) using addr,Nat.cast_add,Nat.cast_mul,hRead',hWord'
    refine ⟨?_,?_⟩
    · intro i hi
      dsimp only
      obtain rfl | hlt : i = j ∨ i < j := by omega
      · exact ⟨by rw [Function.update_of_ne (by unfold addr; omega),Function.update_self],
          Function.update_self _ _ _⟩
      · obtain ⟨hl,hr⟩ := hDone i hlt
        refine ⟨?_,?_⟩ <;> rw [Function.update_of_ne (by unfold addr; omega),
          Function.update_of_ne (by unfold addr; omega)]
        · exact hl
        · exact hr
    · intro i hi
      unfold Outside at hi
      dsimp only
      rw [Function.update_of_ne (by unfold addr; omega),Function.update_of_ne (by unfold addr; omega)]
      exact hFrame i hi
  · intro loc mem h
    exact Ends.setTo (count : ℤ) ⟨rfl,h⟩ (by light_side) (by light_time)
  · simp only [Expr.cost]; omega
  · light_time

/-- Reuse the counted bucket visitor to expand a compact route slice. The
two context words hold the incidence destination and the group-ID base. -/
def selectorEmitIncidenceBucketBody (pRow : ℕ) : Stmt :=
  .call pRow [M (v 0) +' k 2 *' (v 2 -' M (v 0 +' k 1)),v 1,v 2,v 3] 0

theorem selectorEmitIncidenceBucket_meets {lim : Limits} {P : Program}
    {d entry pRow ctx dst row ids start count : ℕ} {μ : ℕ → ℤ} (group : ℕ → ℕ)
    (he : P[entry]? = some (selectorEmitIncidenceBucketBody pRow))
    (hCode : P[pRow]? = some selectorEmitIncidenceRowBody)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hTwo : 2 ≤ lim.word) (hRow : (row : ℤ) ≤ lim.word)
    (hDepth : d < lim.depth) (hCtx : ctx+2 ≤ lim.space)
    (hCtxDst : μ ctx = (dst : ℤ)) (hCtxIds : μ (ctx+1) = (ids : ℤ))
    (hSrc : ids+start+count ≤ lim.space) (hDst : dst+2*(start+count) ≤ lim.space)
    (hSep : Apart (ids+start) count (dst+2*start) (2*count))
    (hInput : ∀ i < count, μ (ids+start+i) = (group i : ℤ) ∧ (group i : ℤ) ≤ lim.word) :
    Meets lim P entry d [ctx,row,((ids+start : ℕ) : ℤ),count] μ (selectorEmitIncidenceRowTime count+50)
      (fun ret out => ret = (count : ℤ) ∧ (∀ i < count,
        out (dst+2*start+2*i) = (row : ℤ) ∧ out (dst+2*start+2*i+1) = (group i : ℤ)) ∧
        SameOutside μ out (dst+2*start) (2*count)) := by
  apply Meets.of_body he
  unfold selectorEmitIncidenceBucketBody
  have hDst' : dst+2*start+2*count ≤ lim.space := by omega
  have hStart : (((ids+start : ℕ) : ℤ)-(ids : ℤ)) = (start : ℤ) := by push_cast; ring
  have hDstCast : ((dst+2*start : ℕ) : ℤ) = (dst : ℤ)+2*(start : ℤ) := by push_cast; ring
  refine Ends.callTo (selectorEmitIncidenceRow_meets group hCode hSpace hTwo hRow hSrc hDst' hSep hInput)
    (fun _ _ h => h) ?_ hDepth (by light_time)
  have hCtxOne : ((ctx : ℤ)+1).toNat = ctx+1 := by omega
  light_side [hCtxOne, hCtxDst, hCtxIds, hStart, hDstCast, Nat.cast_add]

/-- Materialize all incidences from a compact route table with prefix
offsets. The visitor only scans the request rows and their actual groups. -/
theorem selectorEmitCompactIncidences_meets {lim : Limits} {P : Program}
    {d entry pBucket pRow rows ptr ids ctx dst occurrences : ℕ} {μ : ℕ → ℤ}
    (start rowOf group : ℕ → ℕ)
    (he : P[entry]? = some (selectorVisitBucketsBody pBucket))
    (hBucket : P[pBucket]? = some (selectorEmitIncidenceBucketBody pRow))
    (hCode : P[pRow]? = some selectorEmitIncidenceRowBody)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hTwo : 2 ≤ lim.word) (hDepth : d+1 < lim.depth)
    (hStart : start 0 = 0) (hEnd : start rows = occurrences) (hMono : Monotone start)
    (hRows : ∀ j < rows, ∀ i, start j ≤ i → i < start (j+1) → rowOf i = j)
    (hPtr : ∀ j ≤ rows, μ (ptr+j) = (start j : ℤ))
    (hInput : ∀ i < occurrences, μ (ids+i) = (group i : ℤ) ∧ (group i : ℤ) ≤ lim.word)
    (hCtxDst : μ ctx = (dst : ℤ)) (hCtxIds : μ (ctx+1) = (ids : ℤ))
    (hPtrSpace : ptr+rows+1 ≤ lim.space) (hIdsSpace : ids+occurrences ≤ lim.space)
    (hCtxSpace : ctx+2 ≤ lim.space) (hDstSpace : dst+2*occurrences ≤ lim.space)
    (hPtrSep : Apart dst (2*occurrences) ptr (rows+1))
    (hIdsSep : Apart dst (2*occurrences) ids occurrences)
    (hCtxSep : Apart dst (2*occurrences) ctx 2) :
    Meets lim P entry d [rows,ptr,ids,ctx] μ
      (selectorVisitBucketsTime rows start (fun j => selectorEmitIncidenceRowTime (start (j+1)-start j)+50))
      (fun _ out => (∀ i < occurrences,
        out (dst+2*i) = (rowOf i : ℤ) ∧ out (dst+2*i+1) = (group i : ℤ)) ∧
        SameOutside μ out dst (2*occurrences)) := by
  let Inv (j : ℕ) (out : ℕ → ℤ) :=
    (∀ i < start j, out (dst+2*i) = (rowOf i : ℤ) ∧ out (dst+2*i+1) = (group i : ℤ)) ∧
      SameOutside μ out dst (2*occurrences)
  refine (selectorVisitBuckets_meets start _ Inv he ?_ ?_ hMono hEnd.le hPtrSpace hIdsSpace
    hSpace (by omega) ?_ ?_).mono le_rfl ?_
  · exact ⟨by simp [hStart],SameOn.refl⟩
  · intro j hj mem hi i hile
    exact (hi.2 _ (by unfold Outside Apart at *; omega)).trans (hPtr i hile)
  · intro j _ mem hi hempty
    exact ⟨fun i h => hi.1 i (by omega),hi.2⟩
  · intro j hj mem hi hjlive
    let count := start (j+1)-start j
    have hsum : start j+count = start (j+1) := by unfold count; omega
    have hEndSlice : start j+count ≤ occurrences := hsum.trans_le ((hMono (by omega)).trans_eq hEnd)
    have hLoaded (i : ℕ) (hile : i < count) :
        mem (ids+start j+i) = (group (start j+i) : ℤ) ∧ (group (start j+i) : ℤ) ≤ lim.word := by
      have hh := hInput (start j+i) (by omega)
      exact ⟨(hi.2 _ (by unfold Outside Apart at *; omega)).trans (by simpa [Nat.add_assoc] using hh.1),hh.2⟩
    have hcall := selectorEmitIncidenceBucket_meets (d := d+1) (row := j) (count := count)
      (fun i => group (start j+i)) hBucket hCode hSpace hTwo (by omega) hDepth hCtxSpace
      ((hi.2 _ (by unfold Outside Apart at *; omega)).trans hCtxDst)
      ((hi.2 _ (by unfold Outside Apart at *; omega)).trans hCtxIds)
      (by omega) (by omega) (by unfold Apart at *; omega) hLoaded
    refine hcall.mono le_rfl ?_
    rintro _ out ⟨_, hnew, hframe⟩
    refine ⟨?_, hi.2.trans (fun i h => hframe i (by unfold Outside at *; omega))⟩
    intro i hlt
    by_cases hearly : i < start j
    · exact ⟨(hframe _ (by unfold Outside; omega)).trans (hi.1 i hearly).1,
        (hframe _ (by unfold Outside; omega)).trans (hi.1 i hearly).2⟩
    · have hpos : i-start j < count := by omega
      obtain ⟨hL,hR⟩ := hnew (i-start j) hpos
      have hr := hRows j hj i (by omega) hlt
      have hAddr : dst+2*start j+2*(i-start j) = dst+2*i := by omega
      have hIndex : start j+(i-start j) = i := by omega
      rw [hAddr, ← hr] at hL
      rw [hAddr, hIndex] at hR
      exact ⟨hL,hR⟩
  · rintro _ out ⟨h,hkeep⟩
    rw [hEnd] at h
    exact ⟨h,hkeep⟩

theorem selectorEmitCompactIncidencesTime_le {rows occurrences : ℕ} (start : ℕ → ℕ)
    (hStart : start 0 = 0) (hEnd : start rows = occurrences) (hMono : Monotone start) :
    selectorVisitBucketsTime rows start (fun j => selectorEmitIncidenceRowTime (start (j+1)-start j)+50) ≤
      60*occurrences+150*rows+10 := by
  have hsum (j : ℕ) : (∑ i ∈ Finset.range j, (start (i+1)-start i)) = start j := by
    induction j with
    | zero => simp [hStart]
    | succ j ih =>
      rw [Finset.sum_range_succ, ih]
      exact Nat.add_sub_of_le (hMono (Nat.le_succ j))
  unfold selectorVisitBucketsTime
  apply Nat.add_le_add_right
  calc
    _ ≤ ∑ j ∈ Finset.range rows, (60*(start (j+1)-start j)+150) := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hs : start j < start (j+1) <;> simp [hs,selectorEmitIncidenceRowTime]
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum rows, hEnd]; simp [Nat.mul_comm]

end APSPResearch

end

/-! ### merged from `SelectorHighIncidenceRoute` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp

/-- Gather the occupied descriptors before calling the complete rank router.
The two appended pointers address the compact incidence rows and group payload. -/
def selectorHighIncidenceRouteBody (pPack pOccupied : ℕ) : Stmt :=
  .call pPack [v 0,v 29,v 30,v 27] 31 ;;
  .call pOccupied [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,
    v 15,v 16,v 17,v 18,v 19,v 20,v 21,v 22,v 23,v 24,v 25,v 26,v 27,v 28] 0

private theorem selectorHighIncidenceOutside {dst span base len : ℕ}
    (hSep : Apart dst span base len) (i : ℕ) (hi : i < len) :
    Outside dst span (base+i) := by
  unfold Apart at hSep
  unfold Outside
  omega

set_option maxHeartbeats 4200000 in
theorem selectorHighIncidenceRoute_meets {lim : Limits} {P : Program}
    {d entry pRank pPair pLookup pStep pSortRoute pBuckets pSort pVisit pTile pOffsets
      a b depth ptr ids ctx src protect inverse offsets prepareKeep map pPrepare pPower pMap pStage pRow pCopy pInverse pRoute pPrepared pPack pOccupied requestCount groups incidence payload : ℕ} {μ : ℕ → ℤ}
    (route : Fin requestCount → Finset (Fin groups))
    (C L R : SelectorPackedRankRouteColumn (ownerRouteIncidences route).length)
    (tag : Fin groups ≃ (C.masks.sigma C.labels : Finset (Σ _ : Fin C.maskCount, ℕ)))
    (hGroup : ∀ i : Fin (ownerRouteIncidences route).length, C.group i = tag (ownerRouteIncidenceVector route |>.get i).2)
    (ha : 0 < a) (hb : 0 < b) (hRowCap : L.count ≤ a^depth) (hColCap : R.count ≤ b^depth)
    (hEntry : P[entry]? = some (selectorHighIncidenceRouteBody pPack pOccupied))
    (hPack : P[pPack]? = some selectorHighIncidencePackBody)
    (hEntryOccupied : P[pOccupied]? = some (selectorOccupiedGroupRouteBody pRank pPrepared))
    (hPrepared : P[pPrepared]? = some (selectorPreparedPackedRankRouteBody pPrepare pRoute))
    (hRoute : P[pRoute]? = some (selectorPackedRankRouteBody pRank pSortRoute))
    (hPrepare : P[pPrepare]? = some (selectorSharedTensorInverseBody pPower pMap pInverse))
    (hPower : P[pPower]? = some selectorPositivePowerBody)
    (hMapCode : P[pMap]? = some (selectorTensorMapGenerateBody pStage))
    (hStage : P[pStage]? = some (selectorTensorMapStageBody pRow))
    (hRow : P[pRow]? = some (selectorTensorMapRowBody pCopy))
    (hCopy : P[pCopy]? = some selectorTensorMapCopyBody)
    (hInverseCode : P[pInverse]? = some selectorTensorInverseMapBody)
    (hRank : P[pRank]? = some (selectorPackedGroupRanksBody pPair pLookup))
    (hPair : P[pPair]? = some selectorGroupPairCodeBody)
    (hLookup : P[pLookup]? = some (selectorMaskLookupBody pStep))
    (hStep : P[pStep]? = some selectorMaskLookupStepBody)
    (hSortRoute : P[pSortRoute]? = some (selectorSortAndVisitBody pBuckets pVisit))
    (hBuckets : P[pBuckets]? = some (selectorRequestBucketsBody pSort))
    (hSort : P[pSort]? = some countSortBody)
    (hVisit : P[pVisit]? = some (selectorVisitBucketsBody pTile))
    (hTile : P[pTile]? = some (selectorBucketTensorRouteBody pOffsets))
    (hOffsets : P[pOffsets]? = some selectorRouteTensorOffsetsBody)
    (hLLoad : L.Loaded lim μ) (hRLoad : R.Loaded lim μ)
    (hLFit : L.Fits lim) (hRFit : R.Fits lim)
    (hRL : Apart R.output (ownerRouteIncidences route).length L.output (ownerRouteIncidences route).length)
    (hLRCatalog : Apart L.output (ownerRouteIncidences route).length R.catalog R.count)
    (hRLCatalog : Apart R.output (ownerRouteIncidences route).length L.catalog L.count)
    (hKeepLCatalog : L.catalog+L.count ≤ protect)
    (hKeepRCatalog : R.catalog+R.count ≤ protect)
    (hOffLCatalog : Apart offsets (ownerRouteIncidences route).length L.catalog L.count)
    (hOffRCatalog : Apart offsets (ownerRouteIncidences route).length R.catalog R.count)
    (hLRInput : Apart L.output (ownerRouteIncidences route).length R.input (2*(ownerRouteIncidences route).length))
    (hLRPowers : Apart L.output (ownerRouteIncidences route).length R.powers R.levels)
    (hOccupiedFit : C.Fits lim)
    (hIncidence : ∀ i : Fin (ownerRouteIncidences route).length,
      μ (incidence+2*i.val) = ((ownerRouteIncidenceVector route).get i).1.val ∧
      μ (incidence+2*i.val+1) = ((ownerRouteIncidenceVector route).get i).2.val)
    (hPayload : ∀ g : Fin groups,
      μ (payload+2*g.val) = ((tag g).val.1.val : ℤ) ∧
      μ (payload+2*g.val+1) = ((tag g).val.2 : ℤ) ∧
      ((tag g).val.1.val : ℤ) ≤ lim.word ∧ ((tag g).val.2 : ℤ) ≤ lim.word)
    (hCatalog : ∀ i, μ (C.catalog+i.val) = ((alignedSampledGroupCodeVector C.masks C.labels).get i : ℤ) ∧
      ((alignedSampledGroupCodeVector C.masks C.labels).get i : ℤ) ≤ lim.word)
    (hPow : ∀ i < C.levels, μ (C.powers+i) = ((2^i : ℕ) : ℤ))
    (hPayloadFit : payload+2*groups ≤ lim.space)
    (hPackTwo : (2 : ℤ) ≤ lim.word)
    (hIncKeep : incidence+2*(ownerRouteIncidences route).length ≤ min protect prepareKeep)
    (hPackInc : Apart C.input (2*(ownerRouteIncidences route).length) incidence (2*(ownerRouteIncidences route).length))
    (hPackPayload : Apart C.input (2*(ownerRouteIncidences route).length) payload (2*groups))
    (hPackCatalog : Apart C.input (2*(ownerRouteIncidences route).length) C.catalog C.count)
    (hPackPowers : Apart C.input (2*(ownerRouteIncidences route).length) C.powers C.levels)
    (hPackL : let n := (ownerRouteIncidences route).length
      Apart C.input (2*n) L.catalog L.count ∧ Apart C.input (2*n) L.input (2*n) ∧
        Apart C.input (2*n) L.powers L.levels)
    (hPackR : let n := (ownerRouteIncidences route).length
      Apart C.input (2*n) R.catalog R.count ∧ Apart C.input (2*n) R.input (2*n) ∧
        Apart C.input (2*n) R.powers R.levels)
    (hIncOut : let n := (ownerRouteIncidences route).length
      Apart offsets n incidence (2*n) ∧ Apart L.output n incidence (2*n) ∧
        Apart R.output n incidence (2*n) ∧ Apart C.output n incidence (2*n))
    (hKeyLCat : Apart C.output (ownerRouteIncidences route).length L.catalog L.count)
    (hKeyLInput : Apart C.output (ownerRouteIncidences route).length L.input (2*(ownerRouteIncidences route).length))
    (hKeyLPowers : Apart C.output (ownerRouteIncidences route).length L.powers L.levels)
    (hKeyRCat : Apart C.output (ownerRouteIncidences route).length R.catalog R.count)
    (hKeyRInput : Apart C.output (ownerRouteIncidences route).length R.input (2*(ownerRouteIncidences route).length))
    (hKeyRPowers : Apart C.output (ownerRouteIncidences route).length R.powers R.levels)
    (hA : (a : ℤ) ≤ lim.word) (hB : (b : ℤ) ≤ lim.word) (hD : (depth : ℤ) ≤ lim.word)
    (hAB : ((a*b : ℕ) : ℤ) ≤ lim.word)
    (hMapFit : map+(a*b)^depth ≤ lim.space)
    (hInvMap : Apart inverse ((a*b)^depth) map ((a*b)^depth))
    (hInvCtx : Apart inverse ((a*b)^depth) ctx 5)
    (hKeepMap : prepareKeep ≤ map) (hKeepInv : prepareKeep ≤ inverse) (hKeepCtx : prepareKeep ≤ ctx)
    (hKeepLData : L.catalog+L.count ≤ prepareKeep ∧ L.input+2*(ownerRouteIncidences route).length ≤ prepareKeep ∧
      L.powers+L.levels ≤ prepareKeep)
    (hKeepRData : R.catalog+R.count ≤ prepareKeep ∧ R.input+2*(ownerRouteIncidences route).length ≤ prepareKeep ∧
      R.powers+R.levels ≤ prepareKeep)
    (hKeepKeys : C.output+(ownerRouteIncidences route).length ≤ prepareKeep)
    (hLKeys : Apart L.output (ownerRouteIncidences route).length C.output (ownerRouteIncidences route).length) (hRKeys : Apart R.output (ownerRouteIncidences route).length C.output (ownerRouteIncidences route).length)
    (hLCtx : Apart L.output (ownerRouteIncidences route).length ctx 5) (hRCtx : Apart R.output (ownerRouteIncidences route).length ctx 5)
    (hLInv : Apart L.output (ownerRouteIncidences route).length inverse ((a*b)^depth))
    (hRInv : Apart R.output (ownerRouteIncidences route).length inverse ((a*b)^depth))
    (hSrcFit : src+(ownerRouteIncidences route).length ≤ lim.space)
    (hPtrFit : ptr+C.count+1 ≤ lim.space) (hIdsFit : ids+(ownerRouteIncidences route).length ≤ lim.space)
    (hCtxKeep : ctx+5 ≤ protect) (hRowsKeep : L.output+(ownerRouteIncidences route).length ≤ protect)
    (hColsKeep : R.output+(ownerRouteIncidences route).length ≤ protect) (hInvKeep : inverse+(a*b)^depth ≤ protect)
    (hOffFit : offsets+(ownerRouteIncidences route).length ≤ lim.space)
    (hSrcIds : Apart src (ownerRouteIncidences route).length ids (ownerRouteIncidences route).length) (hSrcKeys : Apart src (ownerRouteIncidences route).length C.output (ownerRouteIncidences route).length)
    (hSrcPtr : Apart src (ownerRouteIncidences route).length ptr (C.count+1))
    (hIdsKeys : Apart ids (ownerRouteIncidences route).length C.output (ownerRouteIncidences route).length) (hIdsPtr : Apart ids (ownerRouteIncidences route).length ptr (C.count+1))
    (hKeysPtr : Apart C.output (ownerRouteIncidences route).length ptr (C.count+1))
    (hOffPtr : Apart offsets (ownerRouteIncidences route).length ptr (C.count+1))
    (hOffCtx : Apart offsets (ownerRouteIncidences route).length ctx 5)
    (hOffIds : Apart offsets (ownerRouteIncidences route).length ids (ownerRouteIncidences route).length)
    (hOffRows : Apart offsets (ownerRouteIncidences route).length L.output (ownerRouteIncidences route).length)
    (hOffCols : Apart offsets (ownerRouteIncidences route).length R.output (ownerRouteIncidences route).length)
    (hOffInv : Apart offsets (ownerRouteIncidences route).length inverse ((a*b)^depth))
    (hProtectSrc : protect ≤ src) (hProtectIds : protect ≤ ids) (hProtectPtr : protect ≤ ptr)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word) (hDepth : d+6 < lim.depth) :
    let requests := (ownerRouteIncidences route).length
    Meets lim P entry d [requests,src,ids,C.output,C.count,ptr,ctx,L.levels,L.count,L.catalog,
      L.input,L.powers,L.output,R.levels,R.count,R.catalog,R.input,R.powers,R.output,depth,a,b,map,inverse,offsets,C.levels,C.catalog,C.input,C.powers,incidence,payload] μ
      (selectorHighIncidencePackTime requests + (selectorPackedGroupRanksTime requests C.levels +
        selectorPreparedPackedRankRouteTime a b depth requests C.count L.levels R.levels+60)+80)
      (fun _ out =>
        (∀ j : Fin requests, out (offsets+j.val) =
          ((selectorTensorOutputRank
            ((L.rank j).castLE hRowCap : Fin (a^depth))
            ((R.rank j).castLE hColCap : Fin (b^depth))).val : ℤ)) ∧
        (∀ i < min protect prepareKeep, Outside offsets requests i → Outside L.output requests i →
          Outside R.output requests i → Outside C.output requests i → Outside C.input (2*requests) i → out i = μ i) ∧
        (∀ i < L.count, out (L.catalog+i) = μ (L.catalog+i)) ∧
        (∀ i < R.count, out (R.catalog+i) = μ (R.catalog+i)) ∧
        (∀ i : Fin requests, out (incidence+2*i.val) = ((ownerRouteIncidenceVector route).get i).1.val) ∧
        (∀ i < requests, out (ids+sortPos C.groupRank requests i) = (i : ℤ)) ∧
        (∀ t ≤ C.count, out (ptr+t) = (cntLt C.groupRank t requests : ℤ)) ∧
        (∀ j : Fin requests, out (L.output+j.val) = ((L.rank j).val : ℤ)) ∧
        (∀ j : Fin requests, out (R.output+j.val) = ((R.rank j).val : ℤ))) := by
  dsimp only
  let count := (ownerRouteIncidences route).length
  have hCCnt : (C.count : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr (Nat.le_add_right C.count (2^C.levels))).trans hOccupiedFit.word
  have hLCnt : (L.count : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr (Nat.le_add_right L.count (2^L.levels))).trans hLFit.word
  have hRCnt : (R.count : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr (Nat.le_add_right R.count (2^R.levels))).trans hRFit.word
  have hCLevels := hOccupiedFit.powers
  have hCCatalog := hOccupiedFit.catalog
  have hCInput := hOccupiedFit.input
  have hCOutput := hOccupiedFit.output
  have hLLevels := hLFit.powers
  have hRLevels := hRFit.powers
  have hLCatalog := hLFit.catalog
  have hRCatalog := hRFit.catalog
  have hLInput := hLFit.input
  have hRInput := hRFit.input
  have hLOutput := hLFit.output
  have hROutput := hRFit.output
  have hIncFit : incidence+2*count ≤ lim.space :=
    hIncKeep.trans ((min_le_left _ _).trans (hProtectSrc.trans
      ((Nat.le_add_right src count).trans hSrcFit)))
  have hPackExec := selectorHighIncidencePack_column_meets (d := d+1) (key := C.output)
    route C.masks C.labels tag hPack hIncidence hPayload hCatalog hPow hIncFit hPayloadFit
      hCInput hPackInc hPackPayload hPackCatalog hPackPowers hSpace hPackTwo
  apply Meets.of_body hEntry
  unfold selectorHighIncidenceRouteBody
  refine Ends.callToThen hPackExec ?_ (by light_side) (by omega) (by light_time)
  rintro _ mem ⟨hLoaded,hOriginal,hPackFrame⟩
  have hCLoad : C.Loaded lim mem := by
    obtain ⟨hCat,hPairs,hPowers⟩ := hLoaded
    refine ⟨hCat,fun i => ?_,hPowers⟩
    rw [hGroup i]
    exact hPairs i
  have hPreserve (column : SelectorPackedRankRouteColumn count)
      (hLoad : column.Loaded lim μ)
      (hSep : Apart C.input (2*count) column.catalog column.count ∧
        Apart C.input (2*count) column.input (2*count) ∧
        Apart C.input (2*count) column.powers column.levels) : column.Loaded lim mem := by
    apply hLoad.transport
    rintro _ _ (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) i hi
    · exact hPackFrame _ (selectorHighIncidenceOutside hSep.1 i hi)
    · exact hPackFrame _ (selectorHighIncidenceOutside hSep.2.1 i hi)
    · exact hPackFrame _ (selectorHighIncidenceOutside hSep.2.2 i hi)
  have he := selectorOccupiedPackedRankRoute_meets (d := d+1) C L R ha hb hRowCap hColCap
    hEntryOccupied hPrepared hRoute hPrepare hPower hMapCode hStage hRow hCopy hInverseCode hRank
    hPair hLookup hStep hSortRoute hBuckets hSort hVisit hTile hOffsets
    (hPreserve L hLLoad hPackL) (hPreserve R hRLoad hPackR)
    hLFit hRFit hRL hLRCatalog hRLCatalog hKeepLCatalog hKeepRCatalog hOffLCatalog hOffRCatalog
    hLRInput hLRPowers hCLoad hOccupiedFit hKeyLCat hKeyLInput hKeyLPowers hKeyRCat hKeyRInput hKeyRPowers
    hA hB hD hAB hMapFit hInvMap hInvCtx hKeepMap hKeepInv hKeepCtx hKeepLData hKeepRData hKeepKeys
    hLKeys hRKeys hLCtx hRCtx hLInv hRInv hSrcFit hPtrFit hIdsFit hCtxKeep hRowsKeep hColsKeep
    hInvKeep hOffFit hSrcIds hSrcKeys hSrcPtr hIdsKeys hIdsPtr hKeysPtr hOffPtr hOffCtx hOffIds
    hOffRows hOffCols hOffInv hProtectSrc hProtectIds hProtectPtr hSpace hOne hDepth
  refine Ends.callTo he ?_ (by light_side) (by omega) (by light_time)
  rintro _ out ⟨hVals,hFrame,hLCat,hRCat,hSorted,hStarts,hRows,hCols⟩
  refine ⟨hVals,fun i hi ho hl hr hk hp => (hFrame i hi ho hl hr hk).trans (hPackFrame i hp),
    fun i hi => (hLCat i hi).trans (hPackFrame _ (selectorHighIncidenceOutside hPackL.1 i hi)),
    fun i hi => (hRCat i hi).trans (hPackFrame _ (selectorHighIncidenceOutside hPackR.1 i hi)),?_,hSorted,hStarts,hRows,hCols⟩
  intro i
  have hi : 2*i.val < 2*count := Nat.mul_lt_mul_of_pos_left i.isLt (by decide)
  exact (hFrame (incidence+2*i.val) ((Nat.add_lt_add_left hi _).trans_le hIncKeep)
    (selectorHighIncidenceOutside hIncOut.1 _ hi) (selectorHighIncidenceOutside hIncOut.2.1 _ hi)
    (selectorHighIncidenceOutside hIncOut.2.2.1 _ hi)
    (selectorHighIncidenceOutside hIncOut.2.2.2 _ hi)).trans (hOriginal i)

end APSPResearch

end

/-! ### merged from `SelectorHighIncidenceCSR` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp

/-- Canonical CSR offsets sum the actual routed group counts in preceding
rows. The prefix is constant after the last request. -/
def selectorIncidenceCSRStart {rows groups : ℕ}
    (route : Fin rows → Finset (Fin groups)) (j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range j, if hi : i < rows then (route ⟨i,hi⟩).card else 0

theorem selectorIncidenceCSRStart_step {rows groups : ℕ}
    (route : Fin rows → Finset (Fin groups)) (j : Fin rows) :
    selectorIncidenceCSRStart route (j.val+1) =
      selectorIncidenceCSRStart route j.val + (route j).card := by
  rw [selectorIncidenceCSRStart,Finset.sum_range_succ,← selectorIncidenceCSRStart]
  simp only [dif_pos j.isLt,Fin.eta]

theorem selectorIncidenceCSRStart_mono {rows groups : ℕ}
    (route : Fin rows → Finset (Fin groups)) : Monotone (selectorIncidenceCSRStart route) := by
  intro j k hj
  unfold selectorIncidenceCSRStart
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hj) (fun _ _ _ => Nat.zero_le _)

private def selectorCSRIncidenceRow {rows groups : ℕ}
    (route : Fin rows → Finset (Fin groups)) (r : Fin rows) : List (Fin rows × Fin groups) :=
  (route r).sort.map (fun g => (r,g))

private def selectorCSRIncidencePrefix {rows groups : ℕ}
    (route : Fin rows → Finset (Fin groups)) (j : ℕ) : List (Fin rows × Fin groups) :=
  ((List.finRange rows).take j).flatMap (selectorCSRIncidenceRow route)

private theorem selectorCSRIncidencePrefix_step {rows groups : ℕ}
    (route : Fin rows → Finset (Fin groups)) (j : Fin rows) :
    selectorCSRIncidencePrefix route (j.val+1) =
      selectorCSRIncidencePrefix route j.val ++ selectorCSRIncidenceRow route j := by
  unfold selectorCSRIncidencePrefix
  have hj : j.val < (List.finRange rows).length := by simp [j.isLt]
  rw [List.take_succ_eq_append_getElem hj,List.flatMap_append]
  simp

private theorem selectorCSRIncidencePrefix_length {rows groups : ℕ}
    (route : Fin rows → Finset (Fin groups)) (j : ℕ) (hj : j ≤ rows) :
    (selectorCSRIncidencePrefix route j).length = selectorIncidenceCSRStart route j := by
  induction j with
  | zero => simp [selectorCSRIncidencePrefix,selectorIncidenceCSRStart]
  | succ j ih =>
    let r : Fin rows := ⟨j,by omega⟩
    change (selectorCSRIncidencePrefix route (r.val+1)).length = selectorIncidenceCSRStart route (r.val+1)
    rw [selectorCSRIncidencePrefix_step,selectorIncidenceCSRStart_step,List.length_append]
    rw [ih (by omega)]
    simp [selectorCSRIncidenceRow,r]

theorem selectorIncidenceCSRStart_end {rows groups : ℕ}
    (route : Fin rows → Finset (Fin groups)) :
    selectorIncidenceCSRStart route rows = (ownerRouteIncidences route).length := by
  rw [← selectorCSRIncidencePrefix_length route rows le_rfl]
  unfold selectorCSRIncidencePrefix ownerRouteIncidences
  rw [List.take_of_length_le (by simp : (List.finRange rows).length ≤ rows)]
  rfl

/-- Reading the row's sorted slice in CSR order gives the exact pair in
the canonical sparse incidence vector. -/
theorem selectorIncidenceCSR_get {rows groups : ℕ}
    (route : Fin rows → Finset (Fin groups)) (r : Fin rows) (j : Fin (route r).card) :
    (ownerRouteIncidences route)[selectorIncidenceCSRStart route r.val+j.val]? =
      some (r,(route r).sort[j.val]'(by simp [j.isLt])) := by
  let pre := selectorCSRIncidencePrefix route r.val
  let row := selectorCSRIncidenceRow route r
  let suffix := ((List.finRange rows).drop (r.val+1)).flatMap (selectorCSRIncidenceRow route)
  have hConcat : ownerRouteIncidences route = (pre++row)++suffix := by
    change ownerRouteIncidences route = (selectorCSRIncidencePrefix route r.val ++
      selectorCSRIncidenceRow route r) ++ suffix
    rw [← selectorCSRIncidencePrefix_step]
    unfold selectorCSRIncidencePrefix suffix ownerRouteIncidences
    rw [← List.flatMap_append,List.take_append_drop]
    rfl
  have hPrefixLen : pre.length = selectorIncidenceCSRStart route r.val :=
    selectorCSRIncidencePrefix_length route r.val r.isLt.le
  have hRowLen : row.length = (route r).card := by simp [row,selectorCSRIncidenceRow]
  rw [hConcat]
  have hIn : selectorIncidenceCSRStart route r.val+j.val < (pre++row).length := by
    rw [List.length_append,hPrefixLen,hRowLen]
    omega
  rw [List.getElem?_append_left hIn,List.getElem?_append_right (by omega),hPrefixLen,Nat.add_sub_cancel_left]
  have hInRow : j.val < row.length := hRowLen.symm ▸ j.isLt
  rw [List.getElem?_eq_getElem hInRow]
  simp [row,selectorCSRIncidenceRow]

private theorem selectorIncidenceCSR_locate {rows groups : ℕ}
    (route : Fin rows → Finset (Fin groups)) {i : ℕ}
    (hi : i < (ownerRouteIncidences route).length) :
    ∃ r : Fin rows, selectorIncidenceCSRStart route r.val ≤ i ∧
      i < selectorIncidenceCSRStart route (r.val+1) := by
  have hEx : ∃ j, i < selectorIncidenceCSRStart route j :=
    ⟨rows,(selectorIncidenceCSRStart_end route).symm ▸ hi⟩
  have hMin : Nat.find hEx ≤ rows := Nat.find_min' hEx ((selectorIncidenceCSRStart_end route).symm ▸ hi)
  have hPos : 0 < Nat.find hEx := by
    by_contra! hz
    have hn : i < selectorIncidenceCSRStart route (Nat.find hEx) := Nat.find_spec hEx
    have hz' : Nat.find hEx = 0 := by omega
    rw [hz'] at hn
    simp [selectorIncidenceCSRStart] at hn
  let r : Fin rows := ⟨Nat.find hEx-1,by omega⟩
  have hSucc : r.val+1 = Nat.find hEx := by dsimp [r]; omega
  refine ⟨r,?_ ,?_⟩
  · apply Nat.le_of_not_gt
    exact Nat.find_min hEx (by dsimp [r]; omega)
  · simpa only [hSucc] using Nat.find_spec hEx

set_option maxHeartbeats 1400000 in
/-- Authenticate the CSR emitter against the actual row-ordered incidence
vector. The source is one sorted group slice per request, including empties. -/
theorem selectorEmitCanonicalIncidences_meets {lim : Limits} {P : Program}
    {d entry pBucket pRow rows groups ptr ids ctx dst : ℕ} {μ : ℕ → ℤ}
    (route : Fin rows → Finset (Fin groups))
    (hEntry : P[entry]? = some (selectorVisitBucketsBody pBucket))
    (hBucket : P[pBucket]? = some (selectorEmitIncidenceBucketBody pRow))
    (hCode : P[pRow]? = some selectorEmitIncidenceRowBody)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hTwo : 2 ≤ lim.word) (hDepth : d+1 < lim.depth)
    (hPtr : ∀ j ≤ rows, μ (ptr+j) = (selectorIncidenceCSRStart route j : ℤ))
    (hInput : ∀ (r : Fin rows) (j : Fin (route r).card),
      let g := (route r).sort[j.val]'(by simp [j.isLt])
      μ (ids+selectorIncidenceCSRStart route r.val+j.val) = (g.val : ℤ) ∧ (g.val : ℤ) ≤ lim.word)
    (hCtxDst : μ ctx = (dst : ℤ)) (hCtxIds : μ (ctx+1) = (ids : ℤ))
    (hPtrSpace : ptr+rows+1 ≤ lim.space) (hIdsSpace : ids+(ownerRouteIncidences route).length ≤ lim.space)
    (hCtxSpace : ctx+2 ≤ lim.space) (hDstSpace : dst+2*(ownerRouteIncidences route).length ≤ lim.space)
    (hPtrSep : Apart dst (2*(ownerRouteIncidences route).length) ptr (rows+1))
    (hIdsSep : Apart dst (2*(ownerRouteIncidences route).length) ids (ownerRouteIncidences route).length)
    (hCtxSep : Apart dst (2*(ownerRouteIncidences route).length) ctx 2) :
    let occurrences := (ownerRouteIncidences route).length
    Meets lim P entry d [rows,ptr,ids,ctx] μ (60*occurrences+150*rows+10)
      (fun _ out => (∀ i : Fin occurrences,
        out (dst+2*i.val) = ((ownerRouteIncidenceVector route).get i).1.val ∧
        out (dst+2*i.val+1) = ((ownerRouteIncidenceVector route).get i).2.val) ∧
        SameOutside μ out dst (2*occurrences)) := by
  dsimp only
  let start := selectorIncidenceCSRStart route
  let list := ownerRouteIncidences route
  let occurrences := list.length
  let rowOf (i : ℕ) := ((list[i]?).map (fun e => e.1.val)).getD 0
  let group (i : ℕ) := ((list[i]?).map (fun e => e.2.val)).getD 0
  have hZero : start 0 = 0 := by simp [start,selectorIncidenceCSRStart]
  have hEnd : start rows = occurrences := selectorIncidenceCSRStart_end route
  have hSlice (r : Fin rows) (i : ℕ) (hlo : start r.val ≤ i) (hhi : i < start (r.val+1)) :
      rowOf i = r.val ∧ μ (ids+i) = (group i : ℤ) ∧ (group i : ℤ) ≤ lim.word := by
    have hStep : start (r.val+1) = start r.val+(route r).card := selectorIncidenceCSRStart_step route r
    let j : Fin (route r).card := ⟨i-start r.val,by omega⟩
    have hIndex : start r.val+j.val = i := Nat.add_sub_of_le hlo
    have hGet := selectorIncidenceCSR_get route r j
    change list[start r.val+j.val]? = _ at hGet
    rw [hIndex] at hGet
    have hRead := hInput r j
    change (_ = _) ∧ _ at hRead
    change μ (ids+start r.val+j.val) = _ ∧ _ at hRead
    rw [Nat.add_assoc,hIndex] at hRead
    simp only [rowOf,group,hGet,Option.map_some,Option.getD_some]
    exact ⟨True.intro,hRead⟩
  refine (selectorEmitCompactIncidences_meets start rowOf group hEntry hBucket hCode hSpace hTwo
    hDepth hZero hEnd (selectorIncidenceCSRStart_mono route)
    (fun j hj i hLo hHi => (hSlice ⟨j,hj⟩ i hLo hHi).1) hPtr
    (fun i hi => by
      obtain ⟨r,hLo,hHi⟩ := selectorIncidenceCSR_locate route hi
      exact (hSlice r i hLo hHi).2)
    hCtxDst hCtxIds hPtrSpace hIdsSpace hCtxSpace hDstSpace hPtrSep hIdsSep hCtxSep).mono
      (selectorEmitCompactIncidencesTime_le start hZero hEnd (selectorIncidenceCSRStart_mono route)) ?_
  rintro _ out ⟨hWords,hFrame⟩
  refine ⟨fun i => ?_,hFrame⟩
  have hGet : list[i.val]? = some ((ownerRouteIncidenceVector route).get i) := by
    rw [List.getElem?_eq_getElem i.isLt]
    rfl
  simpa only [rowOf,group,hGet,Option.map_some,Option.getD_some] using hWords i.val i.isLt

/-- Emit the standard compact incidence rows from canonical CSR and pass
them directly to the high-incidence route entry. -/
def selectorHighCSRRouteBody (pEmit pIncRoute : ℕ) : Stmt :=
  .call pEmit [v 31,v 32,v 33,v 34] 35 ;;
  .call pIncRoute [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,
    v 15,v 16,v 17,v 18,v 19,v 20,v 21,v 22,v 23,v 24,v 25,v 26,v 27,v 28,v 29,v 30] 0

set_option maxHeartbeats 4300000 in
theorem selectorHighCSRRoute_meets {lim : Limits} {P : Program}
    {d entry pRank pPair pLookup pStep pSortRoute pBuckets pSort pVisit pTile pOffsets
      a b depth ptr ids ctx src protect inverse offsets prepareKeep map pPrepare pPower pMap pStage pRow pCopy pInverse pRoute pPrepared pPack pOccupied requestCount groups incidence payload pEmit pBucket pEmitRow pIncRoute csrPtr csrIds csrCtx : ℕ} {μ : ℕ → ℤ}
    (route : Fin requestCount → Finset (Fin groups))
    (C L R : SelectorPackedRankRouteColumn (ownerRouteIncidences route).length)
    (tag : Fin groups ≃ (C.masks.sigma C.labels : Finset (Σ _ : Fin C.maskCount, ℕ)))
    (hGroup : ∀ i : Fin (ownerRouteIncidences route).length, C.group i = tag (ownerRouteIncidenceVector route |>.get i).2)
    (ha : 0 < a) (hb : 0 < b) (hRowCap : L.count ≤ a^depth) (hColCap : R.count ≤ b^depth)
    (hEntry : P[entry]? = some (selectorHighCSRRouteBody pEmit pIncRoute))
    (hIncRoute : P[pIncRoute]? = some (selectorHighIncidenceRouteBody pPack pOccupied))
    (hEmit : P[pEmit]? = some (selectorVisitBucketsBody pBucket))
    (hBucket : P[pBucket]? = some (selectorEmitIncidenceBucketBody pEmitRow))
    (hEmitRow : P[pEmitRow]? = some selectorEmitIncidenceRowBody)
    (hPack : P[pPack]? = some selectorHighIncidencePackBody)
    (hEntryOccupied : P[pOccupied]? = some (selectorOccupiedGroupRouteBody pRank pPrepared))
    (hPrepared : P[pPrepared]? = some (selectorPreparedPackedRankRouteBody pPrepare pRoute))
    (hRoute : P[pRoute]? = some (selectorPackedRankRouteBody pRank pSortRoute))
    (hPrepare : P[pPrepare]? = some (selectorSharedTensorInverseBody pPower pMap pInverse))
    (hPower : P[pPower]? = some selectorPositivePowerBody)
    (hMapCode : P[pMap]? = some (selectorTensorMapGenerateBody pStage))
    (hStage : P[pStage]? = some (selectorTensorMapStageBody pRow))
    (hRow : P[pRow]? = some (selectorTensorMapRowBody pCopy))
    (hCopy : P[pCopy]? = some selectorTensorMapCopyBody)
    (hInverseCode : P[pInverse]? = some selectorTensorInverseMapBody)
    (hRank : P[pRank]? = some (selectorPackedGroupRanksBody pPair pLookup))
    (hPair : P[pPair]? = some selectorGroupPairCodeBody)
    (hLookup : P[pLookup]? = some (selectorMaskLookupBody pStep))
    (hStep : P[pStep]? = some selectorMaskLookupStepBody)
    (hSortRoute : P[pSortRoute]? = some (selectorSortAndVisitBody pBuckets pVisit))
    (hBuckets : P[pBuckets]? = some (selectorRequestBucketsBody pSort))
    (hSort : P[pSort]? = some countSortBody)
    (hVisit : P[pVisit]? = some (selectorVisitBucketsBody pTile))
    (hTile : P[pTile]? = some (selectorBucketTensorRouteBody pOffsets))
    (hOffsets : P[pOffsets]? = some selectorRouteTensorOffsetsBody)
    (hLLoad : L.Loaded lim μ) (hRLoad : R.Loaded lim μ)
    (hLFit : L.Fits lim) (hRFit : R.Fits lim)
    (hRL : Apart R.output (ownerRouteIncidences route).length L.output (ownerRouteIncidences route).length)
    (hLRCatalog : Apart L.output (ownerRouteIncidences route).length R.catalog R.count)
    (hRLCatalog : Apart R.output (ownerRouteIncidences route).length L.catalog L.count)
    (hKeepLCatalog : L.catalog+L.count ≤ protect)
    (hKeepRCatalog : R.catalog+R.count ≤ protect)
    (hOffLCatalog : Apart offsets (ownerRouteIncidences route).length L.catalog L.count)
    (hOffRCatalog : Apart offsets (ownerRouteIncidences route).length R.catalog R.count)
    (hLRInput : Apart L.output (ownerRouteIncidences route).length R.input (2*(ownerRouteIncidences route).length))
    (hLRPowers : Apart L.output (ownerRouteIncidences route).length R.powers R.levels)
    (hOccupiedFit : C.Fits lim)
    (hCSRPtr : ∀ j ≤ requestCount, μ (csrPtr+j) = (selectorIncidenceCSRStart route j : ℤ))
    (hCSRInput : ∀ (r : Fin requestCount) (j : Fin (route r).card),
      let g := (route r).sort[j.val]'(by simp [j.isLt])
      μ (csrIds+selectorIncidenceCSRStart route r.val+j.val) = (g.val : ℤ) ∧ (g.val : ℤ) ≤ lim.word)
    (hCSRContextDst : μ csrCtx = (incidence : ℤ)) (hCSRContextIds : μ (csrCtx+1) = (csrIds : ℤ))
    (hCSRPtrFit : csrPtr+requestCount+1 ≤ lim.space)
    (hCSRIdsFit : csrIds+(ownerRouteIncidences route).length ≤ lim.space)
    (hCSRCtxFit : csrCtx+2 ≤ lim.space)
    (hIncCSRPtr : Apart incidence (2*(ownerRouteIncidences route).length) csrPtr (requestCount+1))
    (hIncCSRIds : Apart incidence (2*(ownerRouteIncidences route).length) csrIds (ownerRouteIncidences route).length)
    (hIncCSRCtx : Apart incidence (2*(ownerRouteIncidences route).length) csrCtx 2)
    (hCSRPreserve : let n := (ownerRouteIncidences route).length
      payload+2*groups ≤ incidence ∧ C.catalog+C.count ≤ incidence ∧ C.powers+C.levels ≤ incidence ∧
      L.catalog+L.count ≤ incidence ∧ L.input+2*n ≤ incidence ∧ L.powers+L.levels ≤ incidence ∧
      R.catalog+R.count ≤ incidence ∧ R.input+2*n ≤ incidence ∧ R.powers+R.levels ≤ incidence)
    (hPayload : ∀ g : Fin groups,
      μ (payload+2*g.val) = ((tag g).val.1.val : ℤ) ∧
      μ (payload+2*g.val+1) = ((tag g).val.2 : ℤ) ∧
      ((tag g).val.1.val : ℤ) ≤ lim.word ∧ ((tag g).val.2 : ℤ) ≤ lim.word)
    (hCatalog : ∀ i, μ (C.catalog+i.val) = ((alignedSampledGroupCodeVector C.masks C.labels).get i : ℤ) ∧
      ((alignedSampledGroupCodeVector C.masks C.labels).get i : ℤ) ≤ lim.word)
    (hPow : ∀ i < C.levels, μ (C.powers+i) = ((2^i : ℕ) : ℤ))
    (hPayloadFit : payload+2*groups ≤ lim.space)
    (hPackTwo : (2 : ℤ) ≤ lim.word)
    (hIncKeep : incidence+2*(ownerRouteIncidences route).length ≤ min protect prepareKeep)
    (hPackInc : Apart C.input (2*(ownerRouteIncidences route).length) incidence (2*(ownerRouteIncidences route).length))
    (hPackPayload : Apart C.input (2*(ownerRouteIncidences route).length) payload (2*groups))
    (hPackCatalog : Apart C.input (2*(ownerRouteIncidences route).length) C.catalog C.count)
    (hPackPowers : Apart C.input (2*(ownerRouteIncidences route).length) C.powers C.levels)
    (hPackL : let n := (ownerRouteIncidences route).length
      Apart C.input (2*n) L.catalog L.count ∧ Apart C.input (2*n) L.input (2*n) ∧
        Apart C.input (2*n) L.powers L.levels)
    (hPackR : let n := (ownerRouteIncidences route).length
      Apart C.input (2*n) R.catalog R.count ∧ Apart C.input (2*n) R.input (2*n) ∧
        Apart C.input (2*n) R.powers R.levels)
    (hIncOut : let n := (ownerRouteIncidences route).length
      Apart offsets n incidence (2*n) ∧ Apart L.output n incidence (2*n) ∧
        Apart R.output n incidence (2*n) ∧ Apart C.output n incidence (2*n))
    (hKeyLCat : Apart C.output (ownerRouteIncidences route).length L.catalog L.count)
    (hKeyLInput : Apart C.output (ownerRouteIncidences route).length L.input (2*(ownerRouteIncidences route).length))
    (hKeyLPowers : Apart C.output (ownerRouteIncidences route).length L.powers L.levels)
    (hKeyRCat : Apart C.output (ownerRouteIncidences route).length R.catalog R.count)
    (hKeyRInput : Apart C.output (ownerRouteIncidences route).length R.input (2*(ownerRouteIncidences route).length))
    (hKeyRPowers : Apart C.output (ownerRouteIncidences route).length R.powers R.levels)
    (hA : (a : ℤ) ≤ lim.word) (hB : (b : ℤ) ≤ lim.word) (hD : (depth : ℤ) ≤ lim.word)
    (hAB : ((a*b : ℕ) : ℤ) ≤ lim.word)
    (hMapFit : map+(a*b)^depth ≤ lim.space)
    (hInvMap : Apart inverse ((a*b)^depth) map ((a*b)^depth))
    (hInvCtx : Apart inverse ((a*b)^depth) ctx 5)
    (hKeepMap : prepareKeep ≤ map) (hKeepInv : prepareKeep ≤ inverse) (hKeepCtx : prepareKeep ≤ ctx)
    (hKeepLData : L.catalog+L.count ≤ prepareKeep ∧ L.input+2*(ownerRouteIncidences route).length ≤ prepareKeep ∧
      L.powers+L.levels ≤ prepareKeep)
    (hKeepRData : R.catalog+R.count ≤ prepareKeep ∧ R.input+2*(ownerRouteIncidences route).length ≤ prepareKeep ∧
      R.powers+R.levels ≤ prepareKeep)
    (hKeepKeys : C.output+(ownerRouteIncidences route).length ≤ prepareKeep)
    (hLKeys : Apart L.output (ownerRouteIncidences route).length C.output (ownerRouteIncidences route).length) (hRKeys : Apart R.output (ownerRouteIncidences route).length C.output (ownerRouteIncidences route).length)
    (hLCtx : Apart L.output (ownerRouteIncidences route).length ctx 5) (hRCtx : Apart R.output (ownerRouteIncidences route).length ctx 5)
    (hLInv : Apart L.output (ownerRouteIncidences route).length inverse ((a*b)^depth))
    (hRInv : Apart R.output (ownerRouteIncidences route).length inverse ((a*b)^depth))
    (hSrcFit : src+(ownerRouteIncidences route).length ≤ lim.space)
    (hPtrFit : ptr+C.count+1 ≤ lim.space) (hIdsFit : ids+(ownerRouteIncidences route).length ≤ lim.space)
    (hCtxKeep : ctx+5 ≤ protect) (hRowsKeep : L.output+(ownerRouteIncidences route).length ≤ protect)
    (hColsKeep : R.output+(ownerRouteIncidences route).length ≤ protect) (hInvKeep : inverse+(a*b)^depth ≤ protect)
    (hOffFit : offsets+(ownerRouteIncidences route).length ≤ lim.space)
    (hSrcIds : Apart src (ownerRouteIncidences route).length ids (ownerRouteIncidences route).length) (hSrcKeys : Apart src (ownerRouteIncidences route).length C.output (ownerRouteIncidences route).length)
    (hSrcPtr : Apart src (ownerRouteIncidences route).length ptr (C.count+1))
    (hIdsKeys : Apart ids (ownerRouteIncidences route).length C.output (ownerRouteIncidences route).length) (hIdsPtr : Apart ids (ownerRouteIncidences route).length ptr (C.count+1))
    (hKeysPtr : Apart C.output (ownerRouteIncidences route).length ptr (C.count+1))
    (hOffPtr : Apart offsets (ownerRouteIncidences route).length ptr (C.count+1))
    (hOffCtx : Apart offsets (ownerRouteIncidences route).length ctx 5)
    (hOffIds : Apart offsets (ownerRouteIncidences route).length ids (ownerRouteIncidences route).length)
    (hOffRows : Apart offsets (ownerRouteIncidences route).length L.output (ownerRouteIncidences route).length)
    (hOffCols : Apart offsets (ownerRouteIncidences route).length R.output (ownerRouteIncidences route).length)
    (hOffInv : Apart offsets (ownerRouteIncidences route).length inverse ((a*b)^depth))
    (hProtectSrc : protect ≤ src) (hProtectIds : protect ≤ ids) (hProtectPtr : protect ≤ ptr)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word) (hDepth : d+7 < lim.depth) :
    let requests := (ownerRouteIncidences route).length
    Meets lim P entry d [requests,src,ids,C.output,C.count,ptr,ctx,L.levels,L.count,L.catalog,
      L.input,L.powers,L.output,R.levels,R.count,R.catalog,R.input,R.powers,R.output,depth,a,b,map,inverse,offsets,C.levels,C.catalog,C.input,C.powers,incidence,payload,requestCount,csrPtr,csrIds,csrCtx] μ
      ((60*requests+150*requestCount+10)+(selectorHighIncidencePackTime requests + (selectorPackedGroupRanksTime requests C.levels +
        selectorPreparedPackedRankRouteTime a b depth requests C.count L.levels R.levels+60)+80)+90)
      (fun _ out =>
        (∀ j : Fin requests, out (offsets+j.val) =
          ((selectorTensorOutputRank
            ((L.rank j).castLE hRowCap : Fin (a^depth))
            ((R.rank j).castLE hColCap : Fin (b^depth))).val : ℤ)) ∧
        (∀ i < min protect prepareKeep, Outside offsets requests i → Outside L.output requests i →
          Outside R.output requests i → Outside C.output requests i → Outside C.input (2*requests) i →
          Outside incidence (2*requests) i → out i = μ i) ∧
        (∀ i < L.count, out (L.catalog+i) = μ (L.catalog+i)) ∧
        (∀ i < R.count, out (R.catalog+i) = μ (R.catalog+i)) ∧
        (∀ i : Fin requests, out (incidence+2*i.val) = ((ownerRouteIncidenceVector route).get i).1.val) ∧
        (∀ i < requests, out (ids+sortPos C.groupRank requests i) = (i : ℤ)) ∧
        (∀ t ≤ C.count, out (ptr+t) = (cntLt C.groupRank t requests : ℤ)) ∧
        (∀ j : Fin requests, out (L.output+j.val) = ((L.rank j).val : ℤ)) ∧
        (∀ j : Fin requests, out (R.output+j.val) = ((R.rank j).val : ℤ))) := by
  dsimp only
  let count := (ownerRouteIncidences route).length
  have hCCnt : (C.count : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr (Nat.le_add_right C.count (2^C.levels))).trans hOccupiedFit.word
  have hLCnt : (L.count : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr (Nat.le_add_right L.count (2^L.levels))).trans hLFit.word
  have hRCnt : (R.count : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr (Nat.le_add_right R.count (2^R.levels))).trans hRFit.word
  have hCLevels := hOccupiedFit.powers
  have hCCatalog := hOccupiedFit.catalog
  have hCInput := hOccupiedFit.input
  have hCOutput := hOccupiedFit.output
  have hLLevels := hLFit.powers
  have hRLevels := hRFit.powers
  have hLCatalog := hLFit.catalog
  have hRCatalog := hRFit.catalog
  have hLInput := hLFit.input
  have hRInput := hRFit.input
  have hLOutput := hLFit.output
  have hROutput := hRFit.output
  have hIncFit : incidence+2*count ≤ lim.space :=
    hIncKeep.trans ((min_le_left _ _).trans (hProtectSrc.trans
      ((Nat.le_add_right src count).trans hSrcFit)))
  have hEmitExec := selectorEmitCanonicalIncidences_meets (d := d+1) route hEmit hBucket hEmitRow
    hSpace hPackTwo (by omega) hCSRPtr hCSRInput hCSRContextDst hCSRContextIds
    hCSRPtrFit hCSRIdsFit hCSRCtxFit hIncFit hIncCSRPtr hIncCSRIds hIncCSRCtx
  apply Meets.of_body hEntry
  unfold selectorHighCSRRouteBody
  refine Ends.callToThen hEmitExec ?_ (by light_side) (by omega) (by light_time)
  rintro _ mem ⟨hIncidence,hEmitFrame⟩
  have hKeep (i : ℕ) (hi : i < incidence) : mem i = μ i := hEmitFrame _ (Or.inl hi)
  obtain ⟨hPayKeep,hCCatKeep,hCPowKeep,hLCatKeep,hLInputKeep,hLPowKeep,
    hRCatKeep,hRInputKeep,hRPowKeep⟩ := hCSRPreserve
  have hLoaded (column : SelectorPackedRankRouteColumn count) (hLoad : column.Loaded lim μ)
      (hCat : column.catalog+column.count ≤ incidence) (hInput : column.input+2*count ≤ incidence)
      (hPow : column.powers+column.levels ≤ incidence) : column.Loaded lim mem := by
    apply hLoad.transport
    rintro _ _ (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) i hi
    · exact hKeep _ ((Nat.add_lt_add_left hi _).trans_le hCat)
    · exact hKeep _ ((Nat.add_lt_add_left hi _).trans_le hInput)
    · exact hKeep _ ((Nat.add_lt_add_left hi _).trans_le hPow)
  have hPayload' (g : Fin groups) :
      mem (payload+2*g.val) = ((tag g).val.1.val : ℤ) ∧
      mem (payload+2*g.val+1) = ((tag g).val.2 : ℤ) ∧
      ((tag g).val.1.val : ℤ) ≤ lim.word ∧ ((tag g).val.2 : ℤ) ≤ lim.word := by
    have h := g.isLt
    rw [hKeep _ (by omega),hKeep _ (by omega)]
    exact hPayload g
  have hCat' (i : Fin C.count) :
      mem (C.catalog+i.val) = ((alignedSampledGroupCodeVector C.masks C.labels).get i : ℤ) ∧
      ((alignedSampledGroupCodeVector C.masks C.labels).get i : ℤ) ≤ lim.word := by
    rw [hKeep _ ((Nat.add_lt_add_left i.isLt _).trans_le hCCatKeep)]
    exact hCatalog i
  have hPow' (i : ℕ) (hi : i < C.levels) :
      mem (C.powers+i) = ((2^i : ℕ) : ℤ) := by
    rw [hKeep _ ((Nat.add_lt_add_left hi _).trans_le hCPowKeep)]
    exact hPow i hi
  have he := selectorHighIncidenceRoute_meets (d := d+1) route C L R tag hGroup ha hb hRowCap
    hColCap hIncRoute hPack hEntryOccupied hPrepared hRoute hPrepare hPower hMapCode hStage hRow
    hCopy hInverseCode hRank hPair hLookup hStep hSortRoute hBuckets hSort hVisit hTile hOffsets
    (hLoaded L hLLoad hLCatKeep hLInputKeep hLPowKeep) (hLoaded R hRLoad hRCatKeep hRInputKeep hRPowKeep)
    hLFit hRFit hRL hLRCatalog hRLCatalog hKeepLCatalog hKeepRCatalog hOffLCatalog hOffRCatalog
    hLRInput hLRPowers hOccupiedFit hIncidence hPayload' hCat' hPow' hPayloadFit hPackTwo hIncKeep
    hPackInc hPackPayload hPackCatalog hPackPowers hPackL hPackR hIncOut hKeyLCat hKeyLInput hKeyLPowers
    hKeyRCat hKeyRInput hKeyRPowers hA hB hD hAB hMapFit hInvMap hInvCtx hKeepMap hKeepInv hKeepCtx
    hKeepLData hKeepRData hKeepKeys hLKeys hRKeys hLCtx hRCtx hLInv hRInv hSrcFit hPtrFit hIdsFit
    hCtxKeep hRowsKeep hColsKeep hInvKeep hOffFit hSrcIds hSrcKeys hSrcPtr hIdsKeys hIdsPtr hKeysPtr
    hOffPtr hOffCtx hOffIds hOffRows hOffCols hOffInv hProtectSrc hProtectIds hProtectPtr hSpace hOne hDepth
  refine Ends.callTo he ?_ (by light_side) (by omega) (by light_time)
  rintro _ out ⟨hVal,hFrame,hLeft,hRight,hOriginal,hSorted,hStarts,hRows,hCols⟩
  exact ⟨hVal,fun i hi ho hl hr hk hp hc => (hFrame i hi ho hl hr hk hp).trans (hEmitFrame i hc),
    fun i hi => (hLeft i hi).trans (hKeep _ ((Nat.add_lt_add_left hi _).trans_le hLCatKeep)),
    fun i hi => (hRight i hi).trans (hKeep _ ((Nat.add_lt_add_left hi _).trans_le hRCatKeep)),hOriginal,hSorted,hStarts,hRows,hCols⟩

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerCSR` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp

/-- Convert the sparse directory of owner-route lists to CSR. Each input
row names a pointer and length; one copy appends its sorted group IDs. -/
def selectorHighOwnerCSRBody (pCopy : ℕ) : Stmt :=
  .store (v 1) (k 0) ;;
  .set 4 (k 0) ;;
  .set 5 (k 0) ;;
  .while (v 4 <' v 0) (
    .set 6 (v 3 +' k 2 *' v 4) ;;
    .set 7 (M (v 6 +' k 1)) ;;
    .call pCopy [M (v 6),v 2 +' v 5,v 7] 6 ;;
    .set 5 (v 5 +' v 7) ;;
    .set 4 (v 4 +' k 1) ;;
    .store (v 1 +' v 4) (v 5) ;;
    .set 6 (k 0) ;;
    .set 7 (k 0)) ;;
  .set 0 (v 5)

def selectorHighOwnerCSRTime (rows occurrences : ℕ) : ℕ :=
  16*occurrences+130*rows+40

set_option maxHeartbeats 2300000 in
theorem selectorHighOwnerCSR_meets {lim : Limits} {P : Program}
    {d entry pCopy rows groups ptr ids directory : ℕ} {μ : ℕ → ℤ}
    (route : Fin rows → Finset (Fin groups)) (source : Fin rows → ℕ)
    (he : P[entry]? = some (selectorHighOwnerCSRBody pCopy))
    (hCopy : P[pCopy]? = some copyBody)
    (hw : (lim.space : ℤ) ≤ lim.word) (hTwo : (2 : ℤ) ≤ lim.word) (hDepth : d < lim.depth)
    (hDirectory : ∀ r : Fin rows, μ (directory+2*r.val) = (source r : ℤ) ∧
      μ (directory+2*r.val+1) = ((route r).card : ℤ))
    (hSource : ∀ (r : Fin rows) (j : Fin (route r).card),
      let g := (route r).sort[j.val]'(by simp [j.isLt])
      μ (source r+j.val) = (g.val : ℤ) ∧ (g.val : ℤ) ≤ lim.word)
    (hDirFit : directory+2*rows ≤ lim.space)
    (hPtrFit : ptr+rows+1 ≤ lim.space)
    (hIdsFit : ids+(ownerRouteIncidences route).length ≤ lim.space)
    (hSourceFit : ∀ r : Fin rows, source r+(route r).card ≤ lim.space)
    (hPtrIds : Apart ptr (rows+1) ids (ownerRouteIncidences route).length)
    (hDirPtr : Apart directory (2*rows) ptr (rows+1))
    (hDirIds : Apart directory (2*rows) ids (ownerRouteIncidences route).length)
    (hSourcePtr : ∀ r : Fin rows, Apart (source r) (route r).card ptr (rows+1))
    (hSourceIds : ∀ r : Fin rows, Apart (source r) (route r).card ids (ownerRouteIncidences route).length) :
    let occurrences := (ownerRouteIncidences route).length
    Meets lim P entry d [rows,ptr,ids,directory] μ (selectorHighOwnerCSRTime rows occurrences)
      (fun ret out => ret = (occurrences : ℤ) ∧
        (∀ j ≤ rows, out (ptr+j) = (selectorIncidenceCSRStart route j : ℤ)) ∧
        (∀ (r : Fin rows) (j : Fin (route r).card),
          let g := (route r).sort[j.val]'(by simp [j.isLt])
          out (ids+selectorIncidenceCSRStart route r.val+j.val) = (g.val : ℤ) ∧
          (g.val : ℤ) ≤ lim.word) ∧
        SameOutside2 μ out ptr (rows+1) ids occurrences) := by
  dsimp only
  let count := (ownerRouteIncidences route).length
  let start := selectorIncidenceCSRStart route
  let len (j : ℕ) := if hj : j < rows then (route ⟨j,hj⟩).card else 0
  let W (j : ℕ) (mem : ℕ → ℤ) :=
    (∀ i ≤ j, mem (ptr+i) = (start i : ℤ)) ∧
    (∀ (r : Fin rows) (k : Fin (route r).card), r.val < j →
      let g := (route r).sort[k.val]'(by simp [k.isLt])
      mem (ids+start r.val+k.val) = (g.val : ℤ) ∧ (g.val : ℤ) ≤ lim.word) ∧
    SameOutside2 μ mem ptr (rows+1) ids count
  let Inv (j : ℕ) (σ : State) :=
    σ.loc = frame [rows,ptr,ids,directory,j,start j] ∧ W j σ.mem
  have hCount : start rows = count := selectorIncidenceCSRStart_end route
  have hMono := selectorIncidenceCSRStart_mono route
  have hZero : start 0 = 0 := by simp [start,selectorIncidenceCSRStart]
  have hRowsW : (rows : ℤ) ≤ lim.word := by omega
  have hStartBound (j : ℕ) (hj : j ≤ rows) : start j ≤ count := (hMono hj).trans_eq hCount
  have hSumLen : (∑ j ∈ Finset.range rows, len j) = count := hCount
  apply Meets.of_body he
  unfold selectorHighOwnerCSRBody selectorHighOwnerCSRTime
  light_store ptr (0 : ℤ)
  light_set (0 : ℤ)
  light_set (0 : ℤ)
  have hLoop : Ends lim P d
      (.while (v 4 <' v 0) (
        .set 6 (v 3 +' k 2 *' v 4) ;;
        .set 7 (M (v 6 +' k 1)) ;;
        .call pCopy [M (v 6),v 2 +' v 5,v 7] 6 ;;
        .set 5 (v 5 +' v 7) ;;
        .set 4 (v 4 +' k 1) ;;
        .store (v 1 +' v 4) (v 5) ;;
        .set 6 (k 0) ;;
        .set 7 (k 0)))
      ⟨frame [rows,ptr,ids,directory,0,0],Function.update μ ptr 0⟩
      (16*count+130*rows+20) (Inv rows) := by
    refine (Ends.while (Q := Inv rows) Inv rows (fun j => 16*len j+110) ?_ ?_ ?_).mono ?_
      (fun _ h => h)
    · refine ⟨by simp [hZero], ⟨?_,by simp,?_⟩⟩
      · intro i hi
        have he : i = 0 := by omega
        simp [he,hZero]
      · intro i hi
        exact Function.update_of_ne (by have h := hi.1; unfold Outside at h; omega) _ _
    · intro j σ hj hInv
      rcases σ with ⟨loc,mem⟩
      obtain ⟨hLoc,hPrefix,hValues,hFrame⟩ := hInv
      change loc = frame [rows,ptr,ids,directory,j,start j] at hLoc
      subst loc
      change SameOutside2 μ mem ptr (rows+1) ids count at hFrame
      let r : Fin rows := ⟨j,hj⟩
      let l := (route r).card
      let addr := directory+2*j
      let dst := ids+start j
      have hLen : len j = l := by simp [len,hj,l,r]
      have hStep : start (j+1) = start j+l := selectorIncidenceCSRStart_step route r
      have hBound := hStartBound (j+1) (by omega)
      have hSrcFit := hSourceFit r
      have hSrcPtr := hSourcePtr r
      have hSrcIds := hSourceIds r
      have hSrcLen : source r+l ≤ lim.space := hSrcFit
      have hDstLen : dst+l ≤ lim.space := by dsimp [dst]; omega
      have hCopySep : Apart (source r) l dst l := by
        unfold Apart at hSrcIds ⊢
        dsimp [dst]
        omega
      obtain ⟨hSrcRead,hLenRead⟩ := hDirectory r
      have hSrcMem : mem addr = (source r : ℤ) := by
        rw [hFrame _ ⟨?_,?_⟩]
        · exact hSrcRead
        · unfold Outside Apart at *; dsimp [addr]; omega
        · unfold Outside Apart at *; dsimp [addr]; omega
      have hLenMem : mem (addr+1) = (l : ℤ) := by
        rw [hFrame _ ⟨?_,?_⟩]
        · exact hLenRead
        · unfold Outside Apart at *; dsimp [addr]; omega
        · unfold Outside Apart at *; dsimp [addr]; omega
      have hLenZ : mem ((addr : ℤ)+1).toNat = (l : ℤ) := by
        rw [show ((addr : ℤ)+1).toNat = addr+1 by omega,hLenMem]
      have hAddr : addr+1 < lim.space := by dsimp [addr]; omega
      have hCase : dst = ids+start j := rfl
      have hStepZ : (start (j+1) : ℤ) = (start j : ℤ)+(l : ℤ) := by exact_mod_cast hStep
      refine ⟨by light_side,by light_side,?_⟩
      light_set (addr : ℤ) using addr,Nat.cast_add,Nat.cast_mul
      light_set (l : ℤ) using hLenMem,hLenZ,hLen
      have he := copy_meets (d := d+1) (μ := mem) hCopy hw hSrcLen hDstLen hCopySep
      light_call he using hSrcMem,hCase,Nat.cast_add,hLen with ret out hPost
      obtain ⟨hCopied,hCopyFrame⟩ := hPost
      light_set (start (j+1) : ℤ) using hStepZ,hLen
      light_set ((j+1 : ℕ) : ℤ) using hLen
      light_store (ptr+(j+1)) (start (j+1) : ℤ) using Nat.cast_add,hLen
      light_set (0 : ℤ) using hLen
      light_set (0 : ℤ) using hLen
      change _ ∧ _ ∧ _ ∧ _
      refine ⟨?_,?_,?_,?_⟩
      · simp [setLocal,Nat.cast_add]
        exact frame_append_zeros [↑rows,↑ptr,↑ids,↑directory,(j : ℤ)+1,↑(start (j+1))] 2
      · intro i hi
        dsimp only
        by_cases hEq : i = j+1
        · subst i
          exact Function.update_self _ _ _
        · rw [Function.update_of_ne (by omega),hCopyFrame _ (by unfold Outside Apart at *; dsimp [dst]; omega)]
          exact hPrefix i (by omega)
      · intro s k hs
        dsimp only
        have hLocal := k.isLt
        have hSpan : start (s.val+1) ≤ count := hStartBound _ (by omega)
        have hStepS : start (s.val+1) = start s.val+(route s).card := selectorIncidenceCSRStart_step route s
        rw [Function.update_of_ne (by unfold Apart at hPtrIds; omega)]
        by_cases hHere : s.val = j
        · have hEq : s = r := Fin.ext hHere
          subst s
          rw [show ids+start r.val+k.val = dst+k.val by rfl,hCopied _ k.isLt]
          have hRead := hSource r k
          rw [hFrame _ ⟨?_,?_⟩]
          · exact hRead
          · unfold Outside Apart at *; omega
          · unfold Outside Apart at *; omega
        · have hPrior := hMono (show s.val+1 ≤ j by omega)
          change start (s.val+1) ≤ start j at hPrior
          rw [hCopyFrame _ (by
            change Outside (ids+start j) l (ids+start s.val+k.val)
            unfold Outside
            omega)]
          exact hValues s k (by omega)
      · intro i hi
        dsimp only
        obtain ⟨hp,hd⟩ := hi
        rw [Function.update_of_ne (by unfold Outside at hp; omega),hCopyFrame _ (by unfold Outside at *; dsimp [dst]; omega)]
        exact hFrame i ⟨hp,hd⟩
    · intro σ h
      rcases σ with ⟨loc,mem⟩
      obtain ⟨hLoc,hMem⟩ := h
      change loc = frame [rows,ptr,ids,directory,rows,start rows] at hLoc
      subst loc
      exact ⟨by light_side,by light_side,rfl,hMem⟩
    · simp only [Cond.cost,Expr.cost,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
        Finset.card_range,nsmul_eq_mul,Nat.cast_id,hSumLen]
      omega
  refine Ends.pieceThen hLoop ?_ (by light_time [count])
  intro σ h
  rcases σ with ⟨loc,mem⟩
  obtain ⟨hLoc,hPrefix,hValues,hFrame⟩ := h
  change loc = frame [rows,ptr,ids,directory,rows,start rows] at hLoc
  subst loc
  have hCountW : (count : ℤ) ≤ lim.word := by omega
  light_set (count : ℤ) using hCount
  exact ⟨rfl,hPrefix,fun r k => hValues r k r.isLt,hFrame⟩

end APSPResearch

end

/-! ### merged from `SelectorHighOwnerCSRRoute` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp

/-- Build CSR in scratch, then enter the canonical emitter and router. -/
def selectorHighOwnerCSRRouteBody (pOwnerCSR pCSRRoute : ℕ) : Stmt :=
  .call pOwnerCSR [v 31,v 32,v 33,v 35] 36 ;;
  .call pCSRRoute [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,
    v 15,v 16,v 17,v 18,v 19,v 20,v 21,v 22,v 23,v 24,v 25,v 26,v 27,v 28,v 29,v 30,
    v 31,v 32,v 33,v 34] 0

set_option maxHeartbeats 4800000 in
theorem selectorHighOwnerCSRRoute_meets {lim : Limits} {P : Program}
    {d entry pRank pPair pLookup pStep pSortRoute pBuckets pSort pVisit pTile pOffsets
      a b depth ptr ids ctx src protect inverse offsets prepareKeep map pPrepare pPower pMap pStage pRow pCopy pInverse pRoute pPrepared pPack pOccupied requestCount groups incidence payload pEmit pBucket pEmitRow pIncRoute csrPtr csrIds csrCtx pCSRRoute pOwnerCSR pOwnerCopy directory csrKeep : ℕ} {μ : ℕ → ℤ}
    (route : Fin requestCount → Finset (Fin groups))
    (C L R : SelectorPackedRankRouteColumn (ownerRouteIncidences route).length)
    (tag : Fin groups ≃ (C.masks.sigma C.labels : Finset (Σ _ : Fin C.maskCount, ℕ)))
    (hGroup : ∀ i : Fin (ownerRouteIncidences route).length, C.group i = tag (ownerRouteIncidenceVector route |>.get i).2)
    (ha : 0 < a) (hb : 0 < b) (hRowCap : L.count ≤ a^depth) (hColCap : R.count ≤ b^depth)
    (hEntry : P[entry]? = some (selectorHighOwnerCSRRouteBody pOwnerCSR pCSRRoute))
    (hCSRRoute : P[pCSRRoute]? = some (selectorHighCSRRouteBody pEmit pIncRoute))
    (hOwner : P[pOwnerCSR]? = some (selectorHighOwnerCSRBody pOwnerCopy))
    (hOwnerCopy : P[pOwnerCopy]? = some copyBody)
    (hIncRoute : P[pIncRoute]? = some (selectorHighIncidenceRouteBody pPack pOccupied))
    (hEmit : P[pEmit]? = some (selectorVisitBucketsBody pBucket))
    (hBucket : P[pBucket]? = some (selectorEmitIncidenceBucketBody pEmitRow))
    (hEmitRow : P[pEmitRow]? = some selectorEmitIncidenceRowBody)
    (hPack : P[pPack]? = some selectorHighIncidencePackBody)
    (hEntryOccupied : P[pOccupied]? = some (selectorOccupiedGroupRouteBody pRank pPrepared))
    (hPrepared : P[pPrepared]? = some (selectorPreparedPackedRankRouteBody pPrepare pRoute))
    (hRoute : P[pRoute]? = some (selectorPackedRankRouteBody pRank pSortRoute))
    (hPrepare : P[pPrepare]? = some (selectorSharedTensorInverseBody pPower pMap pInverse))
    (hPower : P[pPower]? = some selectorPositivePowerBody)
    (hMapCode : P[pMap]? = some (selectorTensorMapGenerateBody pStage))
    (hStage : P[pStage]? = some (selectorTensorMapStageBody pRow))
    (hRow : P[pRow]? = some (selectorTensorMapRowBody pCopy))
    (hCopy : P[pCopy]? = some selectorTensorMapCopyBody)
    (hInverseCode : P[pInverse]? = some selectorTensorInverseMapBody)
    (hRank : P[pRank]? = some (selectorPackedGroupRanksBody pPair pLookup))
    (hPair : P[pPair]? = some selectorGroupPairCodeBody)
    (hLookup : P[pLookup]? = some (selectorMaskLookupBody pStep))
    (hStep : P[pStep]? = some selectorMaskLookupStepBody)
    (hSortRoute : P[pSortRoute]? = some (selectorSortAndVisitBody pBuckets pVisit))
    (hBuckets : P[pBuckets]? = some (selectorRequestBucketsBody pSort))
    (hSort : P[pSort]? = some countSortBody)
    (hVisit : P[pVisit]? = some (selectorVisitBucketsBody pTile))
    (hTile : P[pTile]? = some (selectorBucketTensorRouteBody pOffsets))
    (hOffsets : P[pOffsets]? = some selectorRouteTensorOffsetsBody)
    (hLLoad : L.Loaded lim μ) (hRLoad : R.Loaded lim μ)
    (hLFit : L.Fits lim) (hRFit : R.Fits lim)
    (hRL : Apart R.output (ownerRouteIncidences route).length L.output (ownerRouteIncidences route).length)
    (hLRCatalog : Apart L.output (ownerRouteIncidences route).length R.catalog R.count)
    (hRLCatalog : Apart R.output (ownerRouteIncidences route).length L.catalog L.count)
    (hKeepLCatalog : L.catalog+L.count ≤ protect)
    (hKeepRCatalog : R.catalog+R.count ≤ protect)
    (hOffLCatalog : Apart offsets (ownerRouteIncidences route).length L.catalog L.count)
    (hOffRCatalog : Apart offsets (ownerRouteIncidences route).length R.catalog R.count)
    (hLRInput : Apart L.output (ownerRouteIncidences route).length R.input (2*(ownerRouteIncidences route).length))
    (hLRPowers : Apart L.output (ownerRouteIncidences route).length R.powers R.levels)
    (hOccupiedFit : C.Fits lim)
    (source : Fin requestCount → ℕ)
    (hDirectory : ∀ r : Fin requestCount, μ (directory+2*r.val) = (source r : ℤ) ∧
      μ (directory+2*r.val+1) = ((route r).card : ℤ))
    (hSource : ∀ (r : Fin requestCount) (j : Fin (route r).card),
      let g := (route r).sort[j.val]'(by simp [j.isLt])
      μ (source r+j.val) = (g.val : ℤ) ∧ (g.val : ℤ) ≤ lim.word)
    (hDirFit : directory+2*requestCount ≤ lim.space)
    (hSourceFit : ∀ r : Fin requestCount, source r+(route r).card ≤ lim.space)
    (hPtrIds : Apart csrPtr (requestCount+1) csrIds (ownerRouteIncidences route).length)
    (hDirPtr : Apart directory (2*requestCount) csrPtr (requestCount+1))
    (hDirIds : Apart directory (2*requestCount) csrIds (ownerRouteIncidences route).length)
    (hSourcePtr : ∀ r, Apart (source r) (route r).card csrPtr (requestCount+1))
    (hSourceIds : ∀ r, Apart (source r) (route r).card csrIds (ownerRouteIncidences route).length)
    (hKeepPtr : csrKeep ≤ csrPtr) (hKeepIds : csrKeep ≤ csrIds) (hKeepCtx : csrCtx+2 ≤ csrKeep)
    (hKeepOwner : let n := (ownerRouteIncidences route).length
      payload+2*groups ≤ csrKeep ∧ C.catalog+C.count ≤ csrKeep ∧ C.powers+C.levels ≤ csrKeep ∧
      L.catalog+L.count ≤ csrKeep ∧ L.input+2*n ≤ csrKeep ∧ L.powers+L.levels ≤ csrKeep ∧
      R.catalog+R.count ≤ csrKeep ∧ R.input+2*n ≤ csrKeep ∧ R.powers+R.levels ≤ csrKeep)
    (hCSRContextDst : μ csrCtx = (incidence : ℤ)) (hCSRContextIds : μ (csrCtx+1) = (csrIds : ℤ))
    (hCSRPtrFit : csrPtr+requestCount+1 ≤ lim.space)
    (hCSRIdsFit : csrIds+(ownerRouteIncidences route).length ≤ lim.space)
    (hCSRCtxFit : csrCtx+2 ≤ lim.space)
    (hIncCSRPtr : Apart incidence (2*(ownerRouteIncidences route).length) csrPtr (requestCount+1))
    (hIncCSRIds : Apart incidence (2*(ownerRouteIncidences route).length) csrIds (ownerRouteIncidences route).length)
    (hIncCSRCtx : Apart incidence (2*(ownerRouteIncidences route).length) csrCtx 2)
    (hCSRPreserve : let n := (ownerRouteIncidences route).length
      payload+2*groups ≤ incidence ∧ C.catalog+C.count ≤ incidence ∧ C.powers+C.levels ≤ incidence ∧
      L.catalog+L.count ≤ incidence ∧ L.input+2*n ≤ incidence ∧ L.powers+L.levels ≤ incidence ∧
      R.catalog+R.count ≤ incidence ∧ R.input+2*n ≤ incidence ∧ R.powers+R.levels ≤ incidence)
    (hPayload : ∀ g : Fin groups,
      μ (payload+2*g.val) = ((tag g).val.1.val : ℤ) ∧
      μ (payload+2*g.val+1) = ((tag g).val.2 : ℤ) ∧
      ((tag g).val.1.val : ℤ) ≤ lim.word ∧ ((tag g).val.2 : ℤ) ≤ lim.word)
    (hCatalog : ∀ i, μ (C.catalog+i.val) = ((alignedSampledGroupCodeVector C.masks C.labels).get i : ℤ) ∧
      ((alignedSampledGroupCodeVector C.masks C.labels).get i : ℤ) ≤ lim.word)
    (hPow : ∀ i < C.levels, μ (C.powers+i) = ((2^i : ℕ) : ℤ))
    (hPayloadFit : payload+2*groups ≤ lim.space)
    (hPackTwo : (2 : ℤ) ≤ lim.word)
    (hIncKeep : incidence+2*(ownerRouteIncidences route).length ≤ min protect prepareKeep)
    (hPackInc : Apart C.input (2*(ownerRouteIncidences route).length) incidence (2*(ownerRouteIncidences route).length))
    (hPackPayload : Apart C.input (2*(ownerRouteIncidences route).length) payload (2*groups))
    (hPackCatalog : Apart C.input (2*(ownerRouteIncidences route).length) C.catalog C.count)
    (hPackPowers : Apart C.input (2*(ownerRouteIncidences route).length) C.powers C.levels)
    (hPackL : let n := (ownerRouteIncidences route).length
      Apart C.input (2*n) L.catalog L.count ∧ Apart C.input (2*n) L.input (2*n) ∧
        Apart C.input (2*n) L.powers L.levels)
    (hPackR : let n := (ownerRouteIncidences route).length
      Apart C.input (2*n) R.catalog R.count ∧ Apart C.input (2*n) R.input (2*n) ∧
        Apart C.input (2*n) R.powers R.levels)
    (hIncOut : let n := (ownerRouteIncidences route).length
      Apart offsets n incidence (2*n) ∧ Apart L.output n incidence (2*n) ∧
        Apart R.output n incidence (2*n) ∧ Apart C.output n incidence (2*n))
    (hKeyLCat : Apart C.output (ownerRouteIncidences route).length L.catalog L.count)
    (hKeyLInput : Apart C.output (ownerRouteIncidences route).length L.input (2*(ownerRouteIncidences route).length))
    (hKeyLPowers : Apart C.output (ownerRouteIncidences route).length L.powers L.levels)
    (hKeyRCat : Apart C.output (ownerRouteIncidences route).length R.catalog R.count)
    (hKeyRInput : Apart C.output (ownerRouteIncidences route).length R.input (2*(ownerRouteIncidences route).length))
    (hKeyRPowers : Apart C.output (ownerRouteIncidences route).length R.powers R.levels)
    (hA : (a : ℤ) ≤ lim.word) (hB : (b : ℤ) ≤ lim.word) (hD : (depth : ℤ) ≤ lim.word)
    (hAB : ((a*b : ℕ) : ℤ) ≤ lim.word)
    (hMapFit : map+(a*b)^depth ≤ lim.space)
    (hInvMap : Apart inverse ((a*b)^depth) map ((a*b)^depth))
    (hInvCtx : Apart inverse ((a*b)^depth) ctx 5)
    (hKeepMap : prepareKeep ≤ map) (hKeepInv : prepareKeep ≤ inverse) (hKeepCtx : prepareKeep ≤ ctx)
    (hKeepLData : L.catalog+L.count ≤ prepareKeep ∧ L.input+2*(ownerRouteIncidences route).length ≤ prepareKeep ∧
      L.powers+L.levels ≤ prepareKeep)
    (hKeepRData : R.catalog+R.count ≤ prepareKeep ∧ R.input+2*(ownerRouteIncidences route).length ≤ prepareKeep ∧
      R.powers+R.levels ≤ prepareKeep)
    (hKeepKeys : C.output+(ownerRouteIncidences route).length ≤ prepareKeep)
    (hLKeys : Apart L.output (ownerRouteIncidences route).length C.output (ownerRouteIncidences route).length) (hRKeys : Apart R.output (ownerRouteIncidences route).length C.output (ownerRouteIncidences route).length)
    (hLCtx : Apart L.output (ownerRouteIncidences route).length ctx 5) (hRCtx : Apart R.output (ownerRouteIncidences route).length ctx 5)
    (hLInv : Apart L.output (ownerRouteIncidences route).length inverse ((a*b)^depth))
    (hRInv : Apart R.output (ownerRouteIncidences route).length inverse ((a*b)^depth))
    (hSrcFit : src+(ownerRouteIncidences route).length ≤ lim.space)
    (hPtrFit : ptr+C.count+1 ≤ lim.space) (hIdsFit : ids+(ownerRouteIncidences route).length ≤ lim.space)
    (hCtxKeep : ctx+5 ≤ protect) (hRowsKeep : L.output+(ownerRouteIncidences route).length ≤ protect)
    (hColsKeep : R.output+(ownerRouteIncidences route).length ≤ protect) (hInvKeep : inverse+(a*b)^depth ≤ protect)
    (hOffFit : offsets+(ownerRouteIncidences route).length ≤ lim.space)
    (hSrcIds : Apart src (ownerRouteIncidences route).length ids (ownerRouteIncidences route).length) (hSrcKeys : Apart src (ownerRouteIncidences route).length C.output (ownerRouteIncidences route).length)
    (hSrcPtr : Apart src (ownerRouteIncidences route).length ptr (C.count+1))
    (hIdsKeys : Apart ids (ownerRouteIncidences route).length C.output (ownerRouteIncidences route).length) (hIdsPtr : Apart ids (ownerRouteIncidences route).length ptr (C.count+1))
    (hKeysPtr : Apart C.output (ownerRouteIncidences route).length ptr (C.count+1))
    (hOffPtr : Apart offsets (ownerRouteIncidences route).length ptr (C.count+1))
    (hOffCtx : Apart offsets (ownerRouteIncidences route).length ctx 5)
    (hOffIds : Apart offsets (ownerRouteIncidences route).length ids (ownerRouteIncidences route).length)
    (hOffRows : Apart offsets (ownerRouteIncidences route).length L.output (ownerRouteIncidences route).length)
    (hOffCols : Apart offsets (ownerRouteIncidences route).length R.output (ownerRouteIncidences route).length)
    (hOffInv : Apart offsets (ownerRouteIncidences route).length inverse ((a*b)^depth))
    (hProtectSrc : protect ≤ src) (hProtectIds : protect ≤ ids) (hProtectPtr : protect ≤ ptr)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word) (hDepth : d+8 < lim.depth) :
    let requests := (ownerRouteIncidences route).length
    Meets lim P entry d [requests,src,ids,C.output,C.count,ptr,ctx,L.levels,L.count,L.catalog,
      L.input,L.powers,L.output,R.levels,R.count,R.catalog,R.input,R.powers,R.output,depth,a,b,map,inverse,offsets,C.levels,C.catalog,C.input,C.powers,incidence,payload,requestCount,csrPtr,csrIds,csrCtx,directory] μ
      (selectorHighOwnerCSRTime requestCount requests+((60*requests+150*requestCount+10)+(selectorHighIncidencePackTime requests + (selectorPackedGroupRanksTime requests C.levels +
        selectorPreparedPackedRankRouteTime a b depth requests C.count L.levels R.levels+60)+80)+90)+100)
      (fun _ out =>
        (∀ j : Fin requests, out (offsets+j.val) =
          ((selectorTensorOutputRank
            ((L.rank j).castLE hRowCap : Fin (a^depth))
            ((R.rank j).castLE hColCap : Fin (b^depth))).val : ℤ)) ∧
        (∀ i < min protect prepareKeep, Outside offsets requests i → Outside L.output requests i →
          Outside R.output requests i → Outside C.output requests i → Outside C.input (2*requests) i →
          Outside incidence (2*requests) i → Outside csrPtr (requestCount+1) i →
          Outside csrIds requests i → out i = μ i) ∧
        (∀ i < L.count, out (L.catalog+i) = μ (L.catalog+i)) ∧
        (∀ i < R.count, out (R.catalog+i) = μ (R.catalog+i)) ∧
        (∀ i : Fin requests, out (incidence+2*i.val) = ((ownerRouteIncidenceVector route).get i).1.val) ∧
        (∀ i < requests, out (ids+sortPos C.groupRank requests i) = (i : ℤ)) ∧
        (∀ t ≤ C.count, out (ptr+t) = (cntLt C.groupRank t requests : ℤ)) ∧
        (∀ j : Fin requests, out (L.output+j.val) = ((L.rank j).val : ℤ)) ∧
        (∀ j : Fin requests, out (R.output+j.val) = ((R.rank j).val : ℤ))) := by
  dsimp only
  let count := (ownerRouteIncidences route).length
  have hCCnt : (C.count : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr (Nat.le_add_right C.count (2^C.levels))).trans hOccupiedFit.word
  have hLCnt : (L.count : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr (Nat.le_add_right L.count (2^L.levels))).trans hLFit.word
  have hRCnt : (R.count : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr (Nat.le_add_right R.count (2^R.levels))).trans hRFit.word
  have hCLevels := hOccupiedFit.powers
  have hCCatalog := hOccupiedFit.catalog
  have hCInput := hOccupiedFit.input
  have hCOutput := hOccupiedFit.output
  have hLLevels := hLFit.powers
  have hRLevels := hRFit.powers
  have hLCatalog := hLFit.catalog
  have hRCatalog := hRFit.catalog
  have hLInput := hLFit.input
  have hRInput := hRFit.input
  have hLOutput := hLFit.output
  have hROutput := hRFit.output
  have hIncFit : incidence+2*count ≤ lim.space :=
    hIncKeep.trans ((min_le_left _ _).trans (hProtectSrc.trans
      ((Nat.le_add_right src count).trans hSrcFit)))
  have hExec := selectorHighOwnerCSR_meets (d := d+1) route source hOwner hOwnerCopy hSpace hPackTwo
    (by omega) hDirectory hSource hDirFit hCSRPtrFit hCSRIdsFit hSourceFit hPtrIds hDirPtr hDirIds
    hSourcePtr hSourceIds
  apply Meets.of_body hEntry
  unfold selectorHighOwnerCSRRouteBody
  refine Ends.callToThen hExec ?_ (by light_side) (by omega) (by light_time)
  rintro _ mem ⟨_,hCSRPtr,hCSRInput,hCSRFrame⟩
  have hKeep (i : ℕ) (hi : i < csrKeep) : mem i = μ i :=
    hCSRFrame i ⟨Or.inl (hi.trans_le hKeepPtr),Or.inl (hi.trans_le hKeepIds)⟩
  obtain ⟨hPayKeep,hCCatKeep,hCPowKeep,hLCatKeep,hLInputKeep,hLPowKeep,
    hRCatKeep,hRInputKeep,hRPowKeep⟩ := hKeepOwner
  have hLoaded (column : SelectorPackedRankRouteColumn count) (hLoad : column.Loaded lim μ)
      (hCat : column.catalog+column.count ≤ csrKeep) (hInput : column.input+2*count ≤ csrKeep)
      (hPow : column.powers+column.levels ≤ csrKeep) : column.Loaded lim mem := by
    apply hLoad.transport
    rintro _ _ (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) i hi
    · exact hKeep _ ((Nat.add_lt_add_left hi _).trans_le hCat)
    · exact hKeep _ ((Nat.add_lt_add_left hi _).trans_le hInput)
    · exact hKeep _ ((Nat.add_lt_add_left hi _).trans_le hPow)
  have hPayload' (g : Fin groups) :
      mem (payload+2*g.val) = ((tag g).val.1.val : ℤ) ∧
      mem (payload+2*g.val+1) = ((tag g).val.2 : ℤ) ∧
      ((tag g).val.1.val : ℤ) ≤ lim.word ∧ ((tag g).val.2 : ℤ) ≤ lim.word := by
    have h := g.isLt
    rw [hKeep _ (by omega),hKeep _ (by omega)]
    exact hPayload g
  have hCat' (i : Fin C.count) :
      mem (C.catalog+i.val) = ((alignedSampledGroupCodeVector C.masks C.labels).get i : ℤ) ∧
      ((alignedSampledGroupCodeVector C.masks C.labels).get i : ℤ) ≤ lim.word := by
    rw [hKeep _ ((Nat.add_lt_add_left i.isLt _).trans_le hCCatKeep)]
    exact hCatalog i
  have hPow' (i : ℕ) (hi : i < C.levels) :
      mem (C.powers+i) = ((2^i : ℕ) : ℤ) := by
    rw [hKeep _ ((Nat.add_lt_add_left hi _).trans_le hCPowKeep)]
    exact hPow i hi
  have he := selectorHighCSRRoute_meets (d := d+1) route C L R tag hGroup ha hb hRowCap hColCap
    hCSRRoute hIncRoute hEmit hBucket hEmitRow hPack hEntryOccupied hPrepared hRoute hPrepare hPower
    hMapCode hStage hRow hCopy hInverseCode hRank hPair hLookup hStep hSortRoute hBuckets hSort hVisit
    hTile hOffsets (hLoaded L hLLoad hLCatKeep hLInputKeep hLPowKeep)
    (hLoaded R hRLoad hRCatKeep hRInputKeep hRPowKeep) hLFit hRFit hRL hLRCatalog hRLCatalog
    hKeepLCatalog hKeepRCatalog hOffLCatalog hOffRCatalog hLRInput hLRPowers hOccupiedFit
    hCSRPtr hCSRInput ((hKeep _ (by omega)).trans hCSRContextDst) ((hKeep _ (by omega)).trans hCSRContextIds)
    hCSRPtrFit hCSRIdsFit hCSRCtxFit hIncCSRPtr hIncCSRIds hIncCSRCtx hCSRPreserve
    hPayload' hCat' hPow' hPayloadFit hPackTwo hIncKeep hPackInc hPackPayload hPackCatalog hPackPowers
    hPackL hPackR hIncOut hKeyLCat hKeyLInput hKeyLPowers hKeyRCat hKeyRInput hKeyRPowers
    hA hB hD hAB hMapFit hInvMap hInvCtx hKeepMap hKeepInv hKeepCtx hKeepLData hKeepRData hKeepKeys
    hLKeys hRKeys hLCtx hRCtx hLInv hRInv hSrcFit hPtrFit hIdsFit hCtxKeep hRowsKeep hColsKeep hInvKeep
    hOffFit hSrcIds hSrcKeys hSrcPtr hIdsKeys hIdsPtr hKeysPtr hOffPtr hOffCtx hOffIds hOffRows
    hOffCols hOffInv hProtectSrc hProtectIds hProtectPtr hSpace hOne hDepth
  refine Ends.callTo he ?_ (by light_side) (by omega) (by light_time)
  rintro _ out ⟨hVal,hFrame,hLeft,hRight,hOriginal,hSorted,hStarts,hRows,hCols⟩
  exact ⟨hVal,fun i hi ho hl hr hk hp hc hPtr hIds =>
      (hFrame i hi ho hl hr hk hp hc).trans (hCSRFrame i ⟨hPtr,hIds⟩),
    fun i hi => (hLeft i hi).trans (hKeep _ ((Nat.add_lt_add_left hi _).trans_le hLCatKeep)),
    fun i hi => (hRight i hi).trans (hKeep _ ((Nat.add_lt_add_left hi _).trans_le hRCatKeep)),hOriginal,hSorted,hStarts,hRows,hCols⟩

end APSPResearch

end

/-! ### merged from `SelectorSparseTagSort` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp

/-- Read the incidence IDs in their stable sorted order, recover the positive
catalog tags, and write their zero-based group IDs. -/
def selectorSparseTagGatherBody : Stmt :=
  .for 4 (v 0) (.store (v 3 +' v 4) (M (v 2 +' M (v 1 +' v 4)) -' k 1)) ;;
  .set 0 (k 0)

def selectorSparseTagGatherTime (n : ℕ) : ℕ := 45*n+20

theorem selectorSparseTagGather_meets {lim : Limits} {P : Program}
    {d entry n order tags dst groups : ℕ} {μ : ℕ → ℤ}
    (item tag : ℕ → ℕ)
    (hEntry : P[entry]? = some selectorSparseTagGatherBody)
    (hOrder : ∀ i < n, μ (order+i) = (item i : ℤ) ∧ item i < n)
    (hTag : ∀ i < n, μ (tags+i) = (tag i : ℤ) ∧ 0 < tag i ∧ tag i ≤ groups)
    (hOrderFit : order+n ≤ lim.space) (hTagsFit : tags+n ≤ lim.space)
    (hDstFit : dst+n ≤ lim.space) (hGroups : (groups : ℤ) ≤ lim.word)
    (hDstOrder : Apart dst n order n) (hDstTags : Apart dst n tags n)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word) :
    Meets lim P entry d [n,order,tags,dst] μ (selectorSparseTagGatherTime n)
      (fun _ out => (∀ i < n, out (dst+i) = ((tag (item i)-1 : ℕ) : ℤ)) ∧
        SameOutside μ out dst n) := by
  apply Meets.of_body hEntry
  let value (i : ℕ) : ℤ := ((tag (item i)-1 : ℕ) : ℤ)
  let inv (j : ℕ) (mem : ℕ → ℤ) := mem = wrote μ dst value j
  have hn : (n : ℤ) ≤ lim.word := by omega
  unfold selectorSparseTagGatherBody selectorSparseTagGatherTime
  refine Ends.next (45*n+10)
    (Ends.forScratch [] inv n 32 wrote_zero.symm ?_ ?_ ?_
      (by simp) (by simp) hn ?_) ?_
  · intro j loc mem hj hm
    unfold inv at hm
    subst mem
    obtain ⟨hRead,hItem⟩ := hOrder j hj
    obtain ⟨hValue,hPos,hBound⟩ := hTag _ hItem
    have hRead' : wrote μ dst value j (order+j) = (item j : ℤ) :=
      (wrote_rest (by unfold Apart at hDstOrder; unfold Outside; omega)).trans hRead
    have hReadInt : wrote μ dst value j ((order : ℤ)+(j : ℤ)).toNat = (item j : ℤ) := by
      rw [← Nat.cast_add,Int.toNat_natCast,hRead']
    have hValue' : wrote μ dst value j (tags+item j) = (tag (item j) : ℤ) :=
      (wrote_rest (by unfold Apart at hDstTags; unfold Outside; omega)).trans hValue
    have hValueInt : wrote μ dst value j ((tags : ℤ)+(item j : ℤ)).toNat = (tag (item j) : ℤ) := by
      rw [← Nat.cast_add,Int.toNat_natCast,hValue']
    have hValueCast : value j = (tag (item j) : ℤ)-1 := by
      exact Nat.cast_sub hPos
    refine Ends.storeTo (dst+j) (value j) ?_ ?_ (by light_time)
    · exact wrote_succ (μ := μ) (dst := dst) (f := value) (j := j)
    · light_side [hRead',hReadInt,hValue',hValueInt,hValueCast,Nat.cast_add]
  · intro loc mem h
    unfold inv at h
    subst mem
    exact Ends.setTo 0 ⟨fun _ hi => wrote_done (μ := μ) (f := value) hi,
      fun _ hi => wrote_rest (μ := μ) (f := value) hi⟩ (by light_side) (by light_time)
  · intros
    light_side
  · simp only [Expr.cost]
    omega
  · light_time

/-- Stable radix sort with group as the low digit and request as the high
digit. The two key arrays hold positive catalog tags and original row IDs. -/
def selectorSparseTagSortBody (pFirst pSecond pGather : ℕ) : Stmt :=
  .call pFirst [v 0,v 3,v 4,v 5,v 2 +' k 1,v 6] 12 ;;
  .call pSecond [v 0,v 4,v 7,v 8,k 1,k 0,v 1,v 9] 12 ;;
  .call pGather [v 0,v 7,v 5,v 10] 0

def selectorSparseTagSortTime (n rows groups : ℕ) : ℕ :=
  13*n+countSortTime n (groups+1)+35+countSortTime n rows+selectorSparseTagGatherTime n+100

set_option maxHeartbeats 2100000 in
/-- Both phases preserve the occurrence multiset. No allocation is indexed
by the product of the row and group counts. -/
theorem selectorSparseTagSort_meets {lim : Limits} {P : Program}
    {d entry pFirst pSecond pGather n rows groups src mid tags counts order rowKeys ptr dst protect : ℕ}
    {μ : ℕ → ℤ} (row tag : ℕ → ℕ)
    (hEntry : P[entry]? = some (selectorSparseTagSortBody pFirst pSecond pGather))
    (hFirst : P[pFirst]? = some (selectorRequestBucketsBody pSecond))
    (hSecond : P[pSecond]? = some countSortBody)
    (hGather : P[pGather]? = some selectorSparseTagGatherBody)
    (hRow : ∀ i < n, μ (rowKeys+i) = (row i : ℤ) ∧ row i < rows)
    (hTag : ∀ i < n, μ (tags+i) = (tag i : ℤ) ∧ 0 < tag i ∧ tag i ≤ groups)
    (hSrcFit : src+n ≤ lim.space) (hMidFit : mid+n ≤ lim.space) (hTagFit : tags+n ≤ lim.space)
    (hCountsFit : counts+(groups+2) ≤ lim.space) (hRowFit : rowKeys+n ≤ protect)
    (hOrderFit : order+n ≤ lim.space) (hPtrFit : ptr+(rows+1) ≤ lim.space)
    (hDstFit : dst+n ≤ lim.space)
    (hSrcMid : Apart src n mid n) (hSrcTags : Apart src n tags n)
    (hSrcCounts : Apart src n counts (groups+2))
    (hMidTags : Apart mid n tags n) (hMidCounts : Apart mid n counts (groups+2))
    (hTagsCounts : Apart tags n counts (groups+2))
    (hMidOrder : Apart mid n order n) (hMidPtr : Apart mid n ptr (rows+1))
    (hOrderPtr : Apart order n ptr (rows+1))
    (hTagsOrder : Apart tags n order n) (hTagsPtr : Apart tags n ptr (rows+1))
    (hDstOrder : Apart dst n order n) (hDstTags : Apart dst n tags n)
    (hDstPtr : Apart dst n ptr (rows+1))
    (hProtectSrc : protect ≤ src) (hProtectMid : protect ≤ mid) (hProtectCounts : protect ≤ counts)
    (hProtectOrder : protect ≤ order) (hProtectPtr : protect ≤ ptr)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word) (hDepth : d+1 < lim.depth) :
    Meets lim P entry d [n,rows,groups,src,mid,tags,counts,order,rowKeys,ptr,dst] μ
      (selectorSparseTagSortTime n rows groups) (fun _ out =>
        ∃ π : List ℕ, π.Perm (List.range n) ∧
          (π.map fun i => row i*(groups+1)+tag i).Pairwise (· ≤ ·) ∧
          (∀ j ≤ rows, out (ptr+j) = (cntLt row j n : ℤ)) ∧
          (∀ i (hi : i < π.length), out (dst+i) = ((tag π[i]-1 : ℕ) : ℤ)) ∧
          (∀ i < protect, Outside dst n i → out i = μ i)) := by
  classical
  let original := List.range n
  have hGroupW : (groups : ℤ) ≤ lim.word := by omega
  have hTagLt (i : ℕ) (hi : i < n) : tag i < groups+1 := by have := (hTag i hi).2.2; omega
  have hGroupPass := selectorRequestBuckets_meets (d := d+1) (protect := protect)
    hFirst hSecond (fun i hi => (hTag i hi).1) hTagLt hSrcFit hMidFit hTagFit
    (by omega) hSrcMid hSrcTags hSrcCounts hMidTags hMidCounts hTagsCounts
    hProtectSrc hProtectMid hProtectCounts hSpace hOne (by omega)
  apply Meets.of_body hEntry
  unfold selectorSparseTagSortBody selectorSparseTagSortTime
  refine Ends.callToThen hGroupPass ?_ (by light_side) (by omega) (by light_time)
  rintro _ mem₁ ⟨hSorted,hCounts,hTagKeep,hKeep₁⟩
  have hSortedList (j : ℕ) (hj : j < original.length) :
      mem₁ (mid+sortPos (keyAt tag original) original.length j) = (original[j] : ℤ) := by
    have hjn : j < n := by simpa [original] using hj
    have hKey : ∀ i < n, keyAt tag original i = tag i := by
      intro i hi
      have hi' : i < original.length := by simpa [original] using hi
      rw [keyAt_eq tag hi']
      simp [original]
    have hc (t m : ℕ) (hm : m ≤ n) :
        cntLt (keyAt tag original) t m = cntLt tag t m :=
      cntLt_congr t (fun i hi => hKey i (hi.trans_le hm))
    have he : cntEq (keyAt tag original) (tag j) j = cntEq tag (tag j) j := by
      have h₁ := hc (tag j+1) j (by omega)
      rw [cntLt_succ_left, cntLt_succ_left, hc (tag j) j (by omega)] at h₁
      omega
    have hn : original.length = n := by simp [original]
    rw [hn,sortPos,hKey _ hjn,hc _ _ le_rfl,he,← sortPos]
    simpa [original] using hSorted j hjn
  obtain ⟨π₁,hStable₁,hSeg₁⟩ := exists_stablePass (kd := tag) hSortedList
  have hPerm₁ : π₁.Perm original := hStable₁.perm
  have hLength₁ : π₁.length = n := by simpa [original] using hPerm₁.length_eq
  have hLess₁ (i : ℕ) (hi : i < n) : π₁.getD i 0 < n := by
    rw [List.getD_eq_getElem _ _ (by omega : i < π₁.length)]
    exact List.mem_range.mp (hPerm₁.mem_iff.mp (List.getElem_mem _))
  let A : CountSort.Args := ⟨n,mid,order,rowKeys,1,0,rows,ptr⟩
  have hPre : CountSort.Pre lim mem₁ A (fun i => π₁.getD i 0) (keyAt row π₁) := by
    refine ⟨hSpace,hMidFit,hOrderFit,hPtrFit,?_,?_,?_,?_,hMidOrder,hMidPtr,hOrderPtr,?_,?_⟩
    · intro i hi
      exact hSeg₁.read (by dsimp [A] at hi; omega)
    · intro i hi
      have hh := hLess₁ i hi
      simp only [A,CountSort.Args.keyCell,Nat.mul_one,Nat.add_zero]
      omega
    · intro i hi
      have hh := hLess₁ i hi
      simp only [A,CountSort.Args.keyCell,Nat.mul_one,Nat.add_zero,keyAt]
      rw [hKeep₁ _ (by omega)]
      exact (hRow _ hh).1
    · intro i hi
      exact (hRow _ (hLess₁ i hi)).2
    · intro i hi
      have hh := hLess₁ i hi
      simp only [A,CountSort.Args.keyCell,Nat.mul_one,Nat.add_zero]
      unfold Outside; omega
    · intro i hi
      have hh := hLess₁ i hi
      simp only [A,CountSort.Args.keyCell,Nat.mul_one,Nat.add_zero]
      unfold Outside; omega
  refine Ends.callToThen (countSort_meets (d := d+1) hSecond hPre)
    ?_ (by light_side [A]) (by omega) (by light_time [A])
  rintro _ mem₂ ⟨hPlaced,hStarts,hKeep₂⟩
  have hSortedRow (j : ℕ) (hj : j < π₁.length) :
      mem₂ (order+sortPos (keyAt row π₁) π₁.length j) = (π₁[j] : ℤ) := by
    have hh := hPlaced j (show j < n by omega)
    change mem₂ (order+sortPos (keyAt row π₁) n j) = (π₁.getD j 0 : ℤ) at hh
    simpa only [hLength₁,List.getD_eq_getElem _ _ hj] using hh
  obtain ⟨π₂,hStable₂,hSeg₂⟩ := exists_stablePass (kd := row) hSortedRow
  have hPerm₂ : π₂.Perm original := hStable₂.perm.trans hPerm₁
  have hLength₂ : π₂.length = n := by simpa [original] using hPerm₂.length_eq
  have hTagSorted : (π₁.map tag).Pairwise (· ≤ ·) := by
    simpa using hStable₁.sorted (g := fun _ => 0) (B := 1) (by simp) (by simp)
  have hLex := hStable₂.sorted (g := tag) (B := groups+1)
    (fun i hi => hTagLt i (List.mem_range.mp (hPerm₁.mem_iff.mp hi))) hTagSorted
  have hStart' (j : ℕ) (hj : j ≤ rows) : mem₂ (ptr+j) = (cntLt row j n : ℤ) := by
    have hh := hStarts j hj
    change mem₂ (ptr+j) = (cntLt (keyAt row π₁) j n : ℤ) at hh
    rw [← hLength₁,cntLt_keyAt, hPerm₁.countP_eq] at hh
    have hOrig : cntLt (keyAt row original) j original.length = cntLt row j n := by
      have hEq : original.length = n := by simp [original]
      rw [hEq]
      apply cntLt_congr
      intro i hi
      rw [keyAt_eq row (by omega : i < original.length)]
      simp [original]
    rw [← cntLt_keyAt, hOrig] at hh
    exact hh
  have hOrder' (i : ℕ) (hi : i < n) : mem₂ (order+i) = (π₂.getD i 0 : ℤ) ∧ π₂.getD i 0 < n := by
    have hi' : i < π₂.length := by omega
    rw [List.getD_eq_getElem _ _ hi']
    exact ⟨by simpa only [List.getD_eq_getElem _ _ hi'] using hSeg₂.read hi',
      List.mem_range.mp (hPerm₂.mem_iff.mp (List.getElem_mem hi'))⟩
  have hTags' (i : ℕ) (hi : i < n) :
      mem₂ (tags+i) = (tag i : ℤ) ∧ 0 < tag i ∧ tag i ≤ groups := by
    obtain ⟨hval,hpos,hbound⟩ := hTag i hi
    refine ⟨?_,hpos,hbound⟩
    have hSame : SameOutside2 mem₁ mem₂ order n ptr (rows+1) := hKeep₂
    rw [hSame _ ⟨?_,?_⟩,hTagKeep i hi]
    · exact hval
    · unfold Outside Apart at *; omega
    · unfold Outside Apart at *; omega
  refine Ends.callTo (selectorSparseTagGather_meets (fun i => π₂.getD i 0) tag hGather
    hOrder' hTags' hOrderFit hTagFit hDstFit hGroupW hDstOrder hDstTags hSpace hOne)
    ?_ (by light_side) (by omega) (by light_time [A,selectorSparseTagGatherTime])
  rintro _ out ⟨hOut,hFrame⟩
  refine ⟨π₂,hPerm₂,hLex,?_,?_,?_⟩
  · intro j hj
    change out (ptr+j) = _
    rw [hFrame (ptr+j) (by unfold Apart at hDstPtr; unfold Outside; omega)]
    exact hStart' j hj
  · intro i hi
    rw [← List.getD_eq_getElem _ _ hi]
    exact hOut i (by omega)
  · intro i hi ho
    have hSame : SameOutside2 mem₁ mem₂ order n ptr (rows+1) := hKeep₂
    exact (hFrame _ ho).trans ((hSame _ ⟨Or.inl (hi.trans_le hProtectOrder),
      Or.inl (hi.trans_le hProtectPtr)⟩).trans (hKeep₁ i hi))

end APSPResearch

end

/-! ### merged from `FrontierAsmSubst` -/

section

-- Transitive stub substitution (`subst_auto src => dst`): every direct-sorry constant with a
-- type-equal `_final/_done/_closed/_of_parts/_proof` companion is replaced, recursively;
-- copies get the suffix `_sa`.
section SubstAuto
open Lean Elab Command Meta

/-- replacement candidates of a direct-sorry constant -/
def saCands (n : Name) : List Name :=
  match n with
  | .str p s => [.str p (s ++ "_final"), .str p (s ++ "_done"), .str p (s ++ "_closed"), .str p (s ++ "_of_parts"), .str p (s ++ "_proof")]
  | _ => []

def saHasSorry (ci : ConstantInfo) : Bool :=
  ci.type.getUsedConstants.contains ``sorryAx ||
    ((ci.value? (allowOpaque := true)).map (·.getUsedConstants.contains ``sorryAx)).getD false

/-- find a type-equal replacement for a direct-sorry constant -/
def saRep (n : Name) : MetaM (Option Name) := do
  let env ← getEnv
  let some ci := env.find? n | return none
  if !saHasSorry ci then return none
  for c in saCands n do
    if let some rc := env.find? c then
      if ci.levelParams.length == rc.levelParams.length then
        if ci.type == rc.type then return some c
        if (← try withTransparency .default (isDefEq ci.type rc.type) catch _ => pure false) then return some c
  return none

/-- transitive substitution: copies (suffix `_sa`) every theorem/def whose value reaches a replaced stub;
the replacement itself is substituted recursively. -/
partial def saGo (n : Name) : StateRefT (NameMap (Option Name)) MetaM (Option Name) := do
  if let some r := (← get).find? n then return r
  modify (·.insert n none)
  let env ← getEnv
  let some ci := env.find? n | return none
  if (`Mathlib).isPrefixOf n || (`Lean).isPrefixOf n || (`Std).isPrefixOf n || (`Init).isPrefixOf n then return none
  if let some r ← saRep n then
    let r' := (← saGo r).getD r
    modify (·.insert n (some r'))
    return some r'
  let some v := (match ci with | .thmInfo t => some t.value | .defnInfo d => some d.value | _ => none) | return none
  let mut tbl : NameMap Name := {}
  for c in v.getUsedConstants ++ ci.type.getUsedConstants do
    if let some r ← saGo c then tbl := tbl.insert c r
  if tbl.isEmpty then return none
  let new := n.appendAfter "_sa"
  let v' := v.replace fun e => match e with
    | .const c ls => (tbl.find? c).map (.const · ls)
    | _ => none
  -- types may cite replaced proofs (as proof arguments); they are defeq by proof irrelevance
  let ty' := ci.type.replace fun e => match e with
    | .const c ls => (tbl.find? c).map (.const · ls)
    | _ => none
  match ci with
  | .thmInfo _ => addDecl (.thmDecl { name := new, levelParams := ci.levelParams, type := ty', value := v' })
  | .defnInfo d => addDecl (.defnDecl { d with name := new, type := ty', value := v' })
  | _ => throwError "cannot substitute in {n}"
  modify (·.insert n (some new))
  return some new

elab "subst_auto " src:ident " => " dst:ident : command => do
  let s ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo src
  let some r ← liftTermElabM ((saGo s).run' {}) | throwError "{s} reaches no replaceable stub"
  let ns ← getCurrNamespace
  let some ci := (← getEnv).find? r | throwError "internal"
  liftCoreM <| addDecl (.thmDecl { name := ns ++ dst.getId, levelParams := ci.levelParams, type := ci.type, value := .const r (ci.levelParams.map .param) })
end SubstAuto

end

-- ported by pkg/scripts/port.py

import Submission.M33
import Submission.M37
import Submission.M39
import Submission.M4
import Submission.M43
import Submission.M62
import Submission.M63
import Submission.M64
import Submission.M67
import Submission.M68
import Submission.M69
import Submission.M70
import Submission.M71
import Submission.M72
import Submission.M73
import Submission.M74
import Submission.M75

set_option autoImplicit true
set_option maxHeartbeats 800000

/-! ### merged from `SelectorHighDictionaryLimitTables` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

def selectorHighDictionaryDigitLimitWithRadices (first second cut active pass digit : ℕ) : ℕ :=
  if digit < pass then 5
  else if digit = pass then active
  else if digit < cut then first else second

abbrev selectorHighDictionaryDigitLimit := selectorHighDictionaryDigitLimitWithRadices 4 3

theorem selectorHighDictionaryFiberDigitLimit (cut pass digit : ℕ) :
    selectorHighDictionaryDigitLimit cut 1 pass digit =
      if digit < pass then 5 else if digit = pass then 1 else if digit < cut then 4 else 3 := rfl

theorem selectorHighDictionaryOutputDigitLimit (cut pass digit : ℕ) :
    selectorHighDictionaryDigitLimit cut 5 pass digit =
      if digit ≤ pass then 5 else if digit < cut then 4 else 3 := by
  unfold selectorHighDictionaryDigitLimit selectorHighDictionaryDigitLimitWithRadices
  by_cases hlt : digit < pass
  · simp [hlt,hlt.le]
  · by_cases he : digit = pass
    · subst digit
      simp
    · simp [hlt,he,show ¬ digit ≤ pass by omega]

/-- Materialize one pass row. ABI [destination, width, pass, normal cut,
active digit limit]. The active limit is 1 for fibers and 5 for outputs. -/
def selectorHighDictionaryLimitRowWithRadicesBody (first second : ℕ) : Stmt :=
  .for 5 (v 1)
    (.ite (v 5 <' v 2) (.store (v 0 +' v 5) (k 5))
      (.ite (v 5 =' v 2) (.store (v 0 +' v 5) (v 4))
        (.ite (v 5 <' v 3) (.store (v 0 +' v 5) (k first))
          (.store (v 0 +' v 5) (k second))))) ;;
  .set 0 (k 0)

abbrev selectorHighDictionaryLimitRowBody := selectorHighDictionaryLimitRowWithRadicesBody 4 3

def selectorHighDictionaryLimitRowTime (n : ℕ) := 65*n+25

set_option maxHeartbeats 1400000 in
theorem selectorHighDictionaryLimitRowWithRadices_meets
    {lim : Limits} {P : Program} {d entry dst n pass cut active first second : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some (selectorHighDictionaryLimitRowWithRadicesBody first second))
    (hDst : dst+n ≤ lim.space) (hPass : pass < n) (_hCut : cut ≤ n) (_hActive : active ≤ 5)
    (_hFirst : first ≤ 5) (_hSecond : second ≤ 5)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFive : 5 ≤ lim.word) :
    Meets lim P entry d [dst,n,pass,cut,active] μ (selectorHighDictionaryLimitRowTime n)
      (fun ret out => ret = 0 ∧
        (∀ i < n, out (dst+i) = (selectorHighDictionaryDigitLimitWithRadices first second cut active pass i : ℤ)) ∧
        SameOutside μ out dst n) := by
  let f (i : ℕ) := (selectorHighDictionaryDigitLimitWithRadices first second cut active pass i : ℤ)
  have hN : (n : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorHighDictionaryLimitRowWithRadicesBody selectorHighDictionaryLimitRowTime
  refine Ends.next (65*n+12)
    (Ends.forScratch [] (fun i mem => mem = wrote μ dst f i) n 55
      wrote_zero.symm ?_ ?_ ?_ (by simp) (by simp) hN ?_) ?_
  · intro i loc mem hi hm
    subst mem
    refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
    · intro hOn
      have hLt : i < pass := by simpa [Cond.Holds,Expr.val,frame] using hOn
      have hf : f i = 5 := by simp [f,selectorHighDictionaryDigitLimitWithRadices,hLt]
      refine Ends.storeTo (dst+i) 5 ?_ (by light_side) (by light_time)
      rw [← hf]
      exact wrote_succ (μ := μ) (dst := dst) (f := f) (j := i)
    · intro hOff
      have hGe : ¬ i < pass := by simpa [Cond.Holds,Expr.val,frame] using hOff
      refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
      · intro hOn
        have hEq : i = pass := by simpa [Cond.Holds,Expr.val,frame] using hOn
        have hf : f i = (active : ℤ) := by simp [f,selectorHighDictionaryDigitLimitWithRadices,hEq]
        refine Ends.storeTo (dst+i) (active : ℤ) ?_ (by light_side) (by light_time)
        rw [← hf]
        exact wrote_succ (μ := μ) (dst := dst) (f := f) (j := i)
      · intro hOff'
        have hNe : i ≠ pass := by simpa [Cond.Holds,Expr.val,frame] using hOff'
        refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
        · intro hOn
          have hLt : i < cut := by simpa [Cond.Holds,Expr.val,frame] using hOn
          have hf : f i = (first : ℤ) := by simp [f,selectorHighDictionaryDigitLimitWithRadices,hGe,hNe,hLt]
          refine Ends.storeTo (dst+i) (first : ℤ) ?_ (by light_side) (by light_time)
          rw [← hf]
          exact wrote_succ (μ := μ) (dst := dst) (f := f) (j := i)
        · intro hOff''
          have hGe' : ¬ i < cut := by simpa [Cond.Holds,Expr.val,frame] using hOff''
          have hf : f i = (second : ℤ) := by simp [f,selectorHighDictionaryDigitLimitWithRadices,hGe,hNe,hGe']
          refine Ends.storeTo (dst+i) (second : ℤ) ?_ (by light_side) (by light_time)
          rw [← hf]
          exact wrote_succ (μ := μ) (dst := dst) (f := f) (j := i)
  · intro loc mem h
    subst mem
    exact Ends.setTo 0
      ⟨rfl,fun _ hi => wrote_done (μ := μ) (dst := dst) (f := f) hi,
        sameOutside_wrote (μ := μ) (dst := dst) (f := f) le_rfl⟩
      (by light_side) (by light_time)
  · intros
    light_side
  · light_time
  · light_time

theorem selectorHighDictionaryLimitRow_meets
    {lim : Limits} {P : Program} {d entry dst n pass cut active : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some selectorHighDictionaryLimitRowBody)
    (hDst : dst+n ≤ lim.space) (hPass : pass < n) (hCut : cut ≤ n) (hActive : active ≤ 5)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFive : 5 ≤ lim.word) :
    Meets lim P entry d [dst,n,pass,cut,active] μ (selectorHighDictionaryLimitRowTime n)
      (fun ret out => ret = 0 ∧
        (∀ i < n, out (dst+i) = (selectorHighDictionaryDigitLimit cut active pass i : ℤ)) ∧
        SameOutside μ out dst n) :=
  selectorHighDictionaryLimitRowWithRadices_meets he hDst hPass hCut hActive
    (by decide : 4 ≤ 5) (by decide : 3 ≤ 5) hSpace hFive

/-- Build all pass rows in row-major order. ABI [base, width, cut, active limit]. -/
def selectorHighDictionaryLimitSlabBody (pRow : ℕ) : Stmt :=
  .for 4 (v 1)
    (.call pRow [v 0 +' v 1 *' v 4,v 1,v 4,v 2,v 3] 5) ;;
  .set 0 (k 0)

def selectorHighDictionaryLimitSlabTime (n : ℕ) :=
  n*(selectorHighDictionaryLimitRowTime n+55)+25

set_option maxHeartbeats 1300000 in
theorem selectorHighDictionaryLimitSlabWithRadices_meets
    {lim : Limits} {P : Program} {d entry pRow dst n cut active first second : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some (selectorHighDictionaryLimitSlabBody pRow))
    (hRow : P[pRow]? = some (selectorHighDictionaryLimitRowWithRadicesBody first second))
    (hDepth : d < lim.depth)
    (hDst : dst+n*n ≤ lim.space) (hCut : cut ≤ n) (hActive : active ≤ 5)
    (hFirst : first ≤ 5) (hSecond : second ≤ 5)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFive : 5 ≤ lim.word) :
    Meets lim P entry d [dst,n,cut,active] μ (selectorHighDictionaryLimitSlabTime n)
      (fun ret out => ret = 0 ∧
        (∀ j < n, ∀ i < n, out (dst+n*j+i) = (selectorHighDictionaryDigitLimitWithRadices first second cut active j i : ℤ)) ∧
        SameOutside μ out dst (n*n)) := by
  let inv (j : ℕ) (mem : ℕ → ℤ) :=
    (∀ k < j, ∀ i < n, mem (dst+n*k+i) = (selectorHighDictionaryDigitLimitWithRadices first second cut active k i : ℤ)) ∧
    SameOutside μ mem dst (n*n)
  have hNN : n ≤ n*n := by cases n <;> simp [Nat.succ_mul]
  have hN : (n : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorHighDictionaryLimitSlabBody selectorHighDictionaryLimitSlabTime
  refine Ends.next (n*(selectorHighDictionaryLimitRowTime n+55)+12)
    (Ends.forScratch [5] inv n (selectorHighDictionaryLimitRowTime n+45)
      ⟨by simp,fun _ _ => rfl⟩ ?_ ?_ ?_ (by simp) (by simp) hN ?_) ?_
  · intro j loc mem hj hInv
    have hEnd := Nat.mul_le_mul_left n (Nat.succ_le_of_lt hj)
    rw [Nat.mul_succ] at hEnd
    refine Ends.callTo
      (selectorHighDictionaryLimitRowWithRadices_meets (d := d+1) (dst := dst+n*j) hRow
        (by omega) hj hCut hActive hFirst hSecond hSpace hFive)
      ?_ (by light_side [Nat.cast_add,Nat.cast_mul]) hDepth (by light_time)
    rintro ret out ⟨_,hNew,hFrame⟩
    refine ⟨?_,fun z hz => (hFrame z (by unfold Outside at *; omega)).trans (hInv.2 z hz)⟩
    intro k hk i hi
    by_cases hEq : k = j
    · subst k
      exact hNew i hi
    · have hPrev := Nat.mul_le_mul_left n (show k+1 ≤ j by omega)
      rw [Nat.mul_succ] at hPrev
      exact (hFrame _ (Or.inl (by omega))).trans (hInv.1 k (by omega) i hi)
  · intro _ _ h
    exact Ends.setTo 0 ⟨rfl,h.1,h.2⟩ (by light_side) (by light_time)
  · intros
    light_side
  · light_time
  · light_time

theorem selectorHighDictionaryLimitSlab_meets
    {lim : Limits} {P : Program} {d entry pRow dst n cut active : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some (selectorHighDictionaryLimitSlabBody pRow))
    (hRow : P[pRow]? = some selectorHighDictionaryLimitRowBody)
    (hDepth : d < lim.depth)
    (hDst : dst+n*n ≤ lim.space) (hCut : cut ≤ n) (hActive : active ≤ 5)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFive : 5 ≤ lim.word) :
    Meets lim P entry d [dst,n,cut,active] μ (selectorHighDictionaryLimitSlabTime n)
      (fun ret out => ret = 0 ∧
        (∀ j < n, ∀ i < n, out (dst+n*j+i) = (selectorHighDictionaryDigitLimit cut active j i : ℤ)) ∧
        SameOutside μ out dst (n*n)) :=
  selectorHighDictionaryLimitSlabWithRadices_meets he hRow hDepth hDst hCut hActive
    (by decide : 4 ≤ 5) (by decide : 3 ≤ 5) hSpace hFive

/-- Initialize both tables expected by the high dictionary schedule.
ABI [fiber limits, output limits, width, normal cut]. -/
def selectorHighDictionaryLimitTablesBody (pSlab : ℕ) : Stmt :=
  .call pSlab [v 0,v 2,v 3,k 1] 4 ;;
  .call pSlab [v 1,v 2,v 3,k 5] 0

def selectorHighDictionaryLimitTablesTime (n : ℕ) :=
  2*selectorHighDictionaryLimitSlabTime n+65

theorem selectorHighDictionaryLimitTablesWithRadices_meets
    {lim : Limits} {P : Program} {d entry pSlab pRow fibers outputs n cut first second : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some (selectorHighDictionaryLimitTablesBody pSlab))
    (hSlab : P[pSlab]? = some (selectorHighDictionaryLimitSlabBody pRow))
    (hRow : P[pRow]? = some (selectorHighDictionaryLimitRowWithRadicesBody first second))
    (hDepth : d+1 < lim.depth)
    (hFibers : fibers+n*n ≤ lim.space) (hOutputs : outputs+n*n ≤ lim.space)
    (hApart : Apart fibers (n*n) outputs (n*n))
    (hFirst : first ≤ 5) (hSecond : second ≤ 5)
    (hCut : cut ≤ n) (hSpace : (lim.space : ℤ) ≤ lim.word) (hFive : 5 ≤ lim.word) :
    Meets lim P entry d [fibers,outputs,n,cut] μ (selectorHighDictionaryLimitTablesTime n)
      (fun ret out => ret = 0 ∧
        (∀ j < n, ∀ i < n, out (fibers+n*j+i) = (selectorHighDictionaryDigitLimitWithRadices first second cut 1 j i : ℤ)) ∧
        (∀ j < n, ∀ i < n, out (outputs+n*j+i) = (selectorHighDictionaryDigitLimitWithRadices first second cut 5 j i : ℤ)) ∧
        SameOutside2 μ out fibers (n*n) outputs (n*n)) := by
  have hNN : n ≤ n*n := by cases n <;> simp [Nat.succ_mul]
  apply Meets.of_body he
  unfold selectorHighDictionaryLimitTablesBody selectorHighDictionaryLimitTablesTime
  refine Ends.callToThen
    (selectorHighDictionaryLimitSlabWithRadices_meets (d := d+1) (dst := fibers) hSlab hRow hDepth
      hFibers hCut (by decide : 1 ≤ 5) hFirst hSecond hSpace hFive)
    ?_ (by light_side) (by omega) (by light_time)
  rintro ret mid ⟨_,hF,hFrameF⟩
  refine Ends.callTo
    (selectorHighDictionaryLimitSlabWithRadices_meets (d := d+1) (dst := outputs) hSlab hRow hDepth
      hOutputs hCut (by decide : 5 ≤ 5) hFirst hSecond hSpace hFive)
    ?_ (by light_side) (by omega) (by light_time)
  rintro outRet out ⟨hRet,hO,hFrameO⟩
  refine ⟨hRet,?_,hO,fun z hz => (hFrameO z hz.2).trans (hFrameF z hz.1)⟩
  intro j hj i hi
  have hEnd := Nat.mul_le_mul_left n (Nat.succ_le_of_lt hj)
  rw [Nat.mul_succ] at hEnd
  exact (hFrameO _ (by unfold Apart Outside at *; omega)).trans (hF j hj i hi)

theorem selectorHighDictionaryLimitTables_meets
    {lim : Limits} {P : Program} {d entry pSlab pRow fibers outputs n cut : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some (selectorHighDictionaryLimitTablesBody pSlab))
    (hSlab : P[pSlab]? = some (selectorHighDictionaryLimitSlabBody pRow))
    (hRow : P[pRow]? = some selectorHighDictionaryLimitRowBody)
    (hDepth : d+1 < lim.depth)
    (hFibers : fibers+n*n ≤ lim.space) (hOutputs : outputs+n*n ≤ lim.space)
    (hApart : Apart fibers (n*n) outputs (n*n))
    (hCut : cut ≤ n) (hSpace : (lim.space : ℤ) ≤ lim.word) (hFive : 5 ≤ lim.word) :
    Meets lim P entry d [fibers,outputs,n,cut] μ (selectorHighDictionaryLimitTablesTime n)
      (fun ret out => ret = 0 ∧
        (∀ j < n, ∀ i < n, out (fibers+n*j+i) = (selectorHighDictionaryDigitLimit cut 1 j i : ℤ)) ∧
        (∀ j < n, ∀ i < n, out (outputs+n*j+i) = (selectorHighDictionaryDigitLimit cut 5 j i : ℤ)) ∧
        SameOutside2 μ out fibers (n*n) outputs (n*n)) :=
  selectorHighDictionaryLimitTablesWithRadices_meets he hSlab hRow hDepth hFibers hOutputs hApart
    (by decide : 4 ≤ 5) (by decide : 3 ≤ 5) hCut hSpace hFive

theorem selectorHighDictionaryLimitTablesTime_eq (n : ℕ) :
    selectorHighDictionaryLimitTablesTime n = 130*n^2+160*n+115 := by
  unfold selectorHighDictionaryLimitTablesTime selectorHighDictionaryLimitSlabTime
    selectorHighDictionaryLimitRowTime
  ring

/-- Whether this digit belongs to the normal side of the phase. -/
def selectorHighDictionaryLimitNormal (firstNormal : Bool) (cut digit : ℕ) : Bool :=
  if digit < cut then firstNormal else !firstNormal

def selectorHighDictionaryOrientedDigitLimit (firstNormal : Bool) (cut active pass digit : ℕ) : ℕ :=
  if digit < pass then 5
  else if digit = pass then active
  else if selectorHighDictionaryLimitNormal firstNormal cut digit then 4 else 3

theorem selectorHighDictionaryOrientedDigitLimit_eq_radices (firstNormal : Bool)
    (cut active pass digit : ℕ) :
    selectorHighDictionaryOrientedDigitLimit firstNormal cut active pass digit =
      selectorHighDictionaryDigitLimitWithRadices (if firstNormal then 4 else 3)
        (if firstNormal then 3 else 4) cut active pass digit := by
  cases firstNormal <;> by_cases h : digit < cut <;>
    simp [selectorHighDictionaryOrientedDigitLimit,selectorHighDictionaryDigitLimitWithRadices,
      selectorHighDictionaryLimitNormal,h]

/-- Select one of the two statically linked table initializers. Each uses
the same slab controller and its two-radix row writer. The last argument
is the runtime orientation bit, with 1 selecting normal-first. -/
def selectorHighDictionaryOrientedLimitTablesBody (pNormal pOpposite : ℕ) : Stmt :=
  .ite (v 4 =' k 1) (.call pNormal [v 0,v 1,v 2,v 3] 0)
    (.call pOpposite [v 0,v 1,v 2,v 3] 0)

def selectorHighDictionaryOrientedLimitTablesTime (n : ℕ) :=
  selectorHighDictionaryLimitTablesTime n+30

theorem selectorHighDictionaryOrientedLimitTables_meets
    {lim : Limits} {P : Program}
    {d entry pNormal pOpposite pSlabNormal pSlabOpposite pNormalRow pOppositeRow fibers outputs n cut : ℕ}
    {μ : ℕ → ℤ} (firstNormal : Bool)
    (he : P[entry]? = some (selectorHighDictionaryOrientedLimitTablesBody pNormal pOpposite))
    (hNormal : P[pNormal]? = some (selectorHighDictionaryLimitTablesBody pSlabNormal))
    (hOpposite : P[pOpposite]? = some (selectorHighDictionaryLimitTablesBody pSlabOpposite))
    (hNormalSlab : P[pSlabNormal]? = some (selectorHighDictionaryLimitSlabBody pNormalRow))
    (hOppositeSlab : P[pSlabOpposite]? = some (selectorHighDictionaryLimitSlabBody pOppositeRow))
    (hNormalRow : P[pNormalRow]? = some (selectorHighDictionaryLimitRowWithRadicesBody 4 3))
    (hOppositeRow : P[pOppositeRow]? = some (selectorHighDictionaryLimitRowWithRadicesBody 3 4))
    (hDepth : d+2 < lim.depth)
    (hFibers : fibers+n*n ≤ lim.space) (hOutputs : outputs+n*n ≤ lim.space)
    (hApart : Apart fibers (n*n) outputs (n*n))
    (hCut : cut ≤ n) (hSpace : (lim.space : ℤ) ≤ lim.word) (hFive : 5 ≤ lim.word) :
    Meets lim P entry d [fibers,outputs,n,cut,firstNormal.toNat] μ
      (selectorHighDictionaryOrientedLimitTablesTime n)
      (fun ret out => ret = 0 ∧
        (∀ j < n, ∀ i < n, out (fibers+n*j+i) = (selectorHighDictionaryOrientedDigitLimit firstNormal cut 1 j i : ℤ)) ∧
        (∀ j < n, ∀ i < n, out (outputs+n*j+i) = (selectorHighDictionaryOrientedDigitLimit firstNormal cut 5 j i : ℤ)) ∧
        SameOutside2 μ out fibers (n*n) outputs (n*n)) := by
  have hNN : n ≤ n*n := by cases n <;> simp [Nat.succ_mul]
  apply Meets.of_body he
  unfold selectorHighDictionaryOrientedLimitTablesBody selectorHighDictionaryOrientedLimitTablesTime
  have hBit : (firstNormal.toNat : ℤ) ≤ lim.word := by cases firstNormal <;> simp <;> omega
  refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
  · intro h
    have hFirst : firstNormal = true := by
      cases firstNormal <;> simp [Cond.Holds,Expr.val,frame] at h ⊢
    subst firstNormal
    refine Ends.callTo (selectorHighDictionaryLimitTables_meets (d := d+1) hNormal hNormalSlab
      hNormalRow hDepth hFibers hOutputs hApart hCut hSpace hFive)
      ?_ (by light_side) (by omega) (by light_time)
    rintro ret out ⟨hRet,hFiber,hOutput,hKeep⟩
    exact ⟨hRet,by simpa [selectorHighDictionaryOrientedDigitLimit_eq_radices] using hFiber,
      by simpa [selectorHighDictionaryOrientedDigitLimit_eq_radices] using hOutput,hKeep⟩
  · intro h
    have hFirst : firstNormal = false := by
      cases firstNormal <;> simp [Cond.Holds,Expr.val,frame] at h ⊢
    subst firstNormal
    refine Ends.callTo (selectorHighDictionaryLimitTablesWithRadices_meets (d := d+1)
      hOpposite hOppositeSlab hOppositeRow hDepth hFibers hOutputs hApart
      (by decide : 3 ≤ 5) (by decide : 4 ≤ 5) hCut hSpace hFive)
      ?_ (by light_side) (by omega) (by light_time)
    rintro ret out ⟨hRet,hFiber,hOutput,hKeep⟩
    exact ⟨hRet,by simpa [selectorHighDictionaryOrientedDigitLimit_eq_radices] using hFiber,
      by simpa [selectorHighDictionaryOrientedDigitLimit_eq_radices] using hOutput,hKeep⟩

end APSPResearch

end

/-! ### merged from `SelectorHighDictionaryEndpoint` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open scoped BigOperators

/-- The two halves of the canonical suffix have opposite orientations. -/
def selectorHighDictionaryHalfNormal (L : ℕ) (firstNormal : Bool) (i : Fin (L+L)) : Bool :=
  selectorHighDictionaryLimitNormal firstNormal L i.val

@[simp] theorem selectorHighDictionaryHalfNormal_inl {L : ℕ} (firstNormal : Bool) (i : Fin L) :
    selectorHighDictionaryHalfNormal L firstNormal (finSumFinEquiv (.inl i)) = firstNormal := by
  simp [selectorHighDictionaryHalfNormal,selectorHighDictionaryLimitNormal,i.isLt]

@[simp] theorem selectorHighDictionaryHalfNormal_inr {L : ℕ} (firstNormal : Bool) (i : Fin L) :
    selectorHighDictionaryHalfNormal L firstNormal (finSumFinEquiv (.inr i)) = !firstNormal := by
  simp [selectorHighDictionaryHalfNormal,selectorHighDictionaryLimitNormal]

abbrev SelectorHighDictionaryHalfWords (L : ℕ) (firstNormal : Bool) :=
  (Fin L → Fin (selectorHighDictionaryRawRadix firstNormal)) ×
    (Fin L → Fin (selectorHighDictionaryRawRadix (!firstNormal)))

/-- Reindex the dependent raw word into the two homogeneous half-words. -/
def selectorHighDictionaryHalfWordEquiv (L : ℕ) (firstNormal : Bool) :
    (∀ i : Fin (L+L), Fin (selectorHighDictionaryRawRadix
      (selectorHighDictionaryHalfNormal L firstNormal i))) ≃ SelectorHighDictionaryHalfWords L firstNormal := by
  let R (i : Fin (L+L)) := Fin (selectorHighDictionaryRawRadix
    (selectorHighDictionaryHalfNormal L firstNormal i))
  let e : Fin L ⊕ Fin L ≃ Fin (L+L) := finSumFinEquiv
  exact ((Equiv.piCongrLeft R e).symm.trans
    (Equiv.sumPiEquivProdPi (fun i => R (e i)))).trans
    (Equiv.prodCongr
      (Equiv.piCongrRight (fun i => finCongr (congrArg selectorHighDictionaryRawRadix
        (selectorHighDictionaryHalfNormal_inl firstNormal i))))
      (Equiv.piCongrRight (fun i => finCongr (congrArg selectorHighDictionaryRawRadix
        (selectorHighDictionaryHalfNormal_inr firstNormal i)))))

private theorem selectorHighDictionaryRawWeight_cast (b c : Bool) (h : b = c)
    (label : Option (Bool × Bool)) (a : Fin (selectorHighDictionaryRawRadix b)) :
    selectorHighDictionaryRawWeight b label a =
      selectorHighDictionaryRawWeight c label (a.cast (congrArg selectorHighDictionaryRawRadix h)) := by
  subst c
  rfl

theorem selectorHighDictionaryCanonicalValue_halves {L : ℕ} (firstNormal : Bool)
    (operand : SelectorHighDictionaryHalfWords L firstNormal → ℤ) (leaf : WalshSuffixLeaf L) :
    selectorHighDictionaryCanonicalValue (selectorHighDictionaryHalfNormal L firstNormal)
        (operand ∘ selectorHighDictionaryHalfWordEquiv L firstNormal) Finset.univ
        (leaf ∘ finSumFinEquiv.symm) =
      ∑ a, operand a *
        ((∏ i, selectorHighDictionaryRawWeight firstNormal (leaf (.inl i)) (a.1 i)) *
          ∏ i, selectorHighDictionaryRawWeight (!firstNormal) (leaf (.inr i)) (a.2 i)) := by
  classical
  unfold selectorHighDictionaryCanonicalValue
  rw [selectorHighDictionaryMixed_univ]
  apply Fintype.sum_equiv (selectorHighDictionaryHalfWordEquiv L firstNormal)
  intro w
  rw [Fin.prod_univ_add]
  congr 1
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    rw [← finSumFinEquiv_apply_left,Function.comp_apply,Equiv.symm_apply_apply]
    exact selectorHighDictionaryRawWeight_cast _ _ (selectorHighDictionaryHalfNormal_inl firstNormal i)
      (leaf (.inl i)) _
  · apply Finset.prod_congr rfl
    intro i _
    rw [← finSumFinEquiv_apply_right,Function.comp_apply,Equiv.symm_apply_apply]
    exact selectorHighDictionaryRawWeight_cast _ _ (selectorHighDictionaryHalfNormal_inr firstNormal i)
      (leaf (.inr i)) _

theorem selectorHighDictionaryCanonicalValue_left {L : ℕ}
    (operand : WalshOperandWords L → ℤ) (leaf : WalshSuffixLeaf L) :
    selectorHighDictionaryCanonicalValue (selectorHighDictionaryHalfNormal L true)
        (operand ∘ selectorHighDictionaryHalfWordEquiv L true) Finset.univ
        (leaf ∘ finSumFinEquiv.symm) = highWalshLeftDictionary operand leaf := by
  exact (selectorHighDictionaryCanonicalValue_halves true (show SelectorHighDictionaryHalfWords L true → ℤ from operand) leaf).trans rfl

theorem selectorHighDictionaryCanonicalValue_right {L : ℕ}
    (operand : WalshOperandWords L → ℤ) (leaf : WalshSuffixLeaf L) :
    selectorHighDictionaryCanonicalValue (selectorHighDictionaryHalfNormal L false)
        ((operand ∘ Prod.swap) ∘ selectorHighDictionaryHalfWordEquiv L false) Finset.univ
        (leaf ∘ finSumFinEquiv.symm) = highWalshRightDictionary operand leaf := by
  refine (selectorHighDictionaryCanonicalValue_halves false
    (show SelectorHighDictionaryHalfWords L false → ℤ from operand ∘ Prod.swap) leaf).trans ?_
  unfold highWalshRightDictionary
  apply Fintype.sum_equiv (Equiv.prodComm _ _)
  intro a
  rfl

end APSPResearch

end

/-! ### merged from `SelectorHighDictionaryRawRows` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

/-- Emit the two halves of a raw word in canonical ambient order. The
first and second radices are explicit to share the same code across
left and right. ABI [half length, first rank, second rank, first places,
second places, first radix, second radix, protected end, binary powers,
division bits, destination]. -/
def selectorHighDictionaryRawRowBody (pDecode : ℕ) : Stmt :=
  .call pDecode [v 0,v 1,v 3,v 5,v 7,v 8,v 9,v 10] 11 ;;
  .call pDecode [v 0,v 2,v 4,v 6,v 7,v 8,v 9,v 10 +' v 0] 0

def selectorHighDictionaryRawRowTime (L V bits : ℕ) :=
  2*selectorHighOwnerCatalogDecodeTime L (selectorHighOwnerCatalogDigitBudget V bits)+70

set_option maxHeartbeats 1500000 in
theorem selectorHighDictionaryRawRow_meets
    {lim : Limits} {P : Program}
    {d entry pDecode pDigit pDiv pMod pQuot L a b placesA placesB radixA radixB fr powers bits dst V : ℕ}
    {μ : ℕ → ℤ}
    (he : P[entry]? = some (selectorHighDictionaryRawRowBody pDecode))
    (hDecode : P[pDecode]? = some (selectorHighOwnerCatalogDecodeBody pDigit))
    (hDigit : P[pDigit]? = some (selectorHighOwnerCatalogDigitBody pDiv))
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hMod : P[pMod]? = some emodBody) (hQuot : P[pQuot]? = some exactQuotientBody)
    (hDepth : d+3 < lim.depth)
    (hPlacesA : ∀ i < L, Emod.Pre lim (radixA^i) V fr)
    (hPlacesB : ∀ i < L, Emod.Pre lim (radixB^i) V fr)
    (hRadixA : Emod.Pre lim radixA V fr) (hRadixB : Emod.Pre lim radixB V fr)
    (hRankA : a ≤ V) (hRankB : b ≤ V) (hBitsA : a < 2^bits) (hBitsB : b < 2^bits)
    (hPlaceWordA : ∀ i < L, ((radixA^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPlaceWordB : ∀ i < L, ((radixB^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hRadixWordA : (radixA : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hRadixWordB : (radixB : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPow : Seg μ powers (powList 2 bits)) (hRegion : powers+bits ≤ fr)
    (hPlacesFitA : placesA+L ≤ fr) (hPlacesFitB : placesB+L ≤ fr) (hDst : dst+(L+L) ≤ fr)
    (hSepPowers : Apart dst (L+L) powers bits)
    (hSepPlacesA : Apart dst (L+L) placesA L)
    (hSepPlacesB : Apart dst (L+L) placesB L)
    (hReadA : ∀ i < L, μ (placesA+i) = ((radixA^i : ℕ) : ℤ))
    (hReadB : ∀ i < L, μ (placesB+i) = ((radixB^i : ℕ) : ℤ)) :
    Meets lim P entry d [L,a,b,placesA,placesB,radixA,radixB,fr,powers,bits,dst] μ
      (selectorHighDictionaryRawRowTime L V bits)
      (fun _ out =>
        (∀ i < L, out (dst+i) = ((a/radixA^i%radixA : ℕ) : ℤ)) ∧
        (∀ i < L, out (dst+L+i) = ((b/radixB^i%radixB : ℕ) : ℤ)) ∧
        ∀ z < fr, Outside dst (L+L) z → out z = μ z) := by
  have hSpace := hRadixA.space
  have hFr := hRadixA.free
  have hVA := hRadixA.word
  have hVB := hRadixB.word
  have hVB' : (V : ℤ) ≤ lim.word := by omega
  have hBitsW : (bits : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorHighDictionaryRawRowBody selectorHighDictionaryRawRowTime
  refine Ends.callToThen
    (selectorHighOwnerCatalogDecode_meets (d := d+1) (dst := dst) hDecode hDigit hDiv hMod hQuot
      (by omega) hPlacesA hRadixA hRankA hBitsA hPlaceWordA hRadixWordA hPow hRegion
      hPlacesFitA (by omega) (by unfold Apart at *; omega) (by unfold Apart at *; omega) hReadA)
    ?_ (by light_side) (by omega) (by light_time)
  rintro ret mid ⟨hLeft,hFrameL⟩
  have hPow' : Seg mid powers (powList 2 bits) := by
    apply hPow.congr
    intro j hj
    rw [length_powList] at hj
    exact hFrameL _ (by omega) (by unfold Apart Outside at *; omega)
  have hReadB' (i : ℕ) (hi : i < L) : mid (placesB+i) = ((radixB^i : ℕ) : ℤ) :=
    (hFrameL _ (by omega) (by unfold Apart Outside at *; omega)).trans (hReadB i hi)
  refine Ends.callTo
    (selectorHighOwnerCatalogDecode_meets (d := d+1) (dst := dst+L) hDecode hDigit hDiv hMod hQuot
      (by omega) hPlacesB hRadixB hRankB hBitsB hPlaceWordB hRadixWordB hPow' hRegion
      hPlacesFitB (by omega) (by unfold Apart at *; omega) (by unfold Apart at *; omega) hReadB')
    ?_ (by light_side [Nat.cast_add]) (by omega) (by light_time)
  rintro done out ⟨hRight,hFrameR⟩
  exact ⟨fun i hi => (hFrameR _ (by omega) (Or.inl (by omega))).trans (hLeft i hi),
    hRight,fun z hz hs => (hFrameR z hz (by unfold Outside at *; omega)).trans
      (hFrameL z hz (by unfold Outside at *; omega))⟩

/-- Materialize all second ranks for a fixed first rank. The ABI is
the raw-row ABI with the second rank replaced by its count. -/
def selectorHighDictionaryRawRowsInnerBody (pRow : ℕ) : Stmt :=
  .for 11 (v 2)
    (.call pRow [v 0,v 1,v 11,v 3,v 4,v 5,v 6,v 7,v 8,v 9,
      v 10 +' (v 0 +' v 0) *' v 11] 12) ;;
  .set 0 (k 0)

def selectorHighDictionaryRawRowsInnerTime (rightCount rowFuel : ℕ) :=
  rightCount*(rowFuel+65)+25

set_option maxHeartbeats 1800000 in
theorem selectorHighDictionaryRawRowsInner_meets
    {lim : Limits} {P : Program}
    {d entry pRow L a rightCount placesA placesB radixA radixB fr powers bits dst rowFuel : ℕ}
    {μ : ℕ → ℤ} (inv : (ℕ → ℤ) → Prop)
    (he : P[entry]? = some (selectorHighDictionaryRawRowsInnerBody pRow))
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hFr : fr ≤ lim.space) (hDst : dst+(L+L)*rightCount ≤ fr)
    (hStride : ((L+L : ℕ) : ℤ) ≤ lim.word) (hCount : (rightCount : ℤ) ≤ lim.word)
    (hArgs : ∀ x ∈ [a,placesA,placesB,radixA,radixB,fr,powers,bits], (x : ℤ) ≤ lim.word)
    (hInit : inv μ)
    (hRow : ∀ j < rightCount, ∀ mem, inv mem →
      Meets lim P pRow (d+1)
        [L,a,j,placesA,placesB,radixA,radixB,fr,powers,bits,((dst+(L+L)*j : ℕ) : ℤ)] mem rowFuel
        (fun _ out => inv out ∧
          (∀ i < L, out (dst+(L+L)*j+i) = ((a/radixA^i%radixA : ℕ) : ℤ)) ∧
          (∀ i < L, out (dst+(L+L)*j+L+i) = ((j/radixB^i%radixB : ℕ) : ℤ)) ∧
          ∀ z < fr, Outside (dst+(L+L)*j) (L+L) z → out z = mem z)) :
    Meets lim P entry d [L,a,rightCount,placesA,placesB,radixA,radixB,fr,powers,bits,dst]
      μ (selectorHighDictionaryRawRowsInnerTime rightCount rowFuel)
      (fun ret out => ret = 0 ∧ inv out ∧
        (∀ j < rightCount, ∀ i < L, out (dst+(L+L)*j+i) = ((a/radixA^i%radixA : ℕ) : ℤ) ∧
          out (dst+(L+L)*j+L+i) = ((j/radixB^i%radixB : ℕ) : ℤ)) ∧
        ∀ z < fr, Outside dst ((L+L)*rightCount) z → out z = μ z) := by
  let state (seen : ℕ) (mem : ℕ → ℤ) := inv mem ∧
    (∀ j < seen, ∀ i < L, mem (dst+(L+L)*j+i) = ((a/radixA^i%radixA : ℕ) : ℤ) ∧
      mem (dst+(L+L)*j+L+i) = ((j/radixB^i%radixB : ℕ) : ℤ)) ∧
    ∀ z < fr, Outside dst ((L+L)*rightCount) z → mem z = μ z
  have hA := hArgs a (by simp)
  have hPA := hArgs placesA (by simp)
  have hPB := hArgs placesB (by simp)
  have hRA := hArgs radixA (by simp)
  have hRB := hArgs radixB (by simp)
  have hPW := hArgs powers (by simp)
  have hBW := hArgs bits (by simp)
  clear hArgs
  apply Meets.of_body he
  unfold selectorHighDictionaryRawRowsInnerBody selectorHighDictionaryRawRowsInnerTime
  refine Ends.next (rightCount*(rowFuel+65)+12)
    (Ends.forScratch [12] state rightCount (rowFuel+55) ⟨hInit,by simp,fun _ _ _ => rfl⟩
      ?_ ?_ ?_ (by simp) (by simp) hCount ?_) ?_
  · intro j loc mem hj hs
    have hEnd := Nat.mul_le_mul_left (L+L) (Nat.succ_le_of_lt hj)
    rw [Nat.mul_succ] at hEnd
    have hProd : (((L+L)*j : ℕ) : ℤ) ≤ lim.word := by omega
    have hProdZ : ((L : ℤ)+L)*j ≤ lim.word := by exact_mod_cast hProd
    have hTotalW : (dst : ℤ)+((L : ℤ)+L)*j ≤ lim.word := by
      exact_mod_cast (show ((dst+(L+L)*j : ℕ) : ℤ) ≤ lim.word by omega)
    have hProdNonneg : 0 ≤ ((L : ℤ)+L)*j := by positivity
    refine Ends.callTo (hRow j hj mem hs.1) ?_
      (by light_side [Nat.cast_add,Nat.cast_mul]) hDepth (by light_time)
    rintro ret out ⟨hNext,hA',hB',hFrame⟩
    refine ⟨hNext,?_,fun z hz ho =>
      (hFrame z hz (by unfold Outside at *; omega)).trans (hs.2.2 z hz ho)⟩
    intro r hr i hi
    by_cases heq : r = j
    · subst r
      exact ⟨hA' i hi,hB' i hi⟩
    · have hBefore : r < j := by omega
      have hEarlier := Nat.mul_le_mul_left (L+L) (Nat.succ_le_of_lt hBefore)
      rw [Nat.mul_succ] at hEarlier
      exact ⟨(hFrame _ (by omega) (Or.inl (by omega))).trans (hs.2.1 r hBefore i hi).1,
        (hFrame _ (by omega) (Or.inl (by omega))).trans (hs.2.1 r hBefore i hi).2⟩
  · intro _ _ hh
    exact Ends.setTo 0 ⟨rfl,hh.1,hh.2.1,hh.2.2⟩ (by light_side) (by light_time)
  · intros
    light_side
  · light_time
  · light_time

/-- Enumerate the left and right rank domains with right rank varying
fastest. Every pair writes one row of exactly twice the half length. -/
def selectorHighDictionaryRawRowsBody (pInner : ℕ) : Stmt :=
  .for 11 (v 1)
    (.call pInner [v 0,v 11,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,
      v 10 +' ((v 0 +' v 0) *' v 2) *' v 11] 12) ;;
  .set 0 (k 0)

def selectorHighDictionaryRawRowsTime (leftCount rightCount rowFuel : ℕ) :=
  leftCount*(selectorHighDictionaryRawRowsInnerTime rightCount rowFuel+65)+25

set_option maxHeartbeats 1900000 in
theorem selectorHighDictionaryRawRows_meets
    {lim : Limits} {P : Program}
    {d entry pInner pRow L leftCount rightCount placesA placesB radixA radixB fr powers bits dst rowFuel : ℕ}
    {μ : ℕ → ℤ} (inv : (ℕ → ℤ) → Prop)
    (he : P[entry]? = some (selectorHighDictionaryRawRowsBody pInner))
    (hInner : P[pInner]? = some (selectorHighDictionaryRawRowsInnerBody pRow))
    (hDepth : d+1 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hFr : fr ≤ lim.space) (hDst : dst+(L+L)*(leftCount*rightCount) ≤ fr)
    (hStride : ((L+L : ℕ) : ℤ) ≤ lim.word)
    (hInnerStride : (((L+L)*rightCount : ℕ) : ℤ) ≤ lim.word)
    (hLeft : (leftCount : ℤ) ≤ lim.word) (hRight : (rightCount : ℤ) ≤ lim.word)
    (hArgs : ∀ x ∈ [placesA,placesB,radixA,radixB,fr,powers,bits], (x : ℤ) ≤ lim.word)
    (hInit : inv μ)
    (hRow : ∀ a < leftCount, ∀ b < rightCount, ∀ mem, inv mem →
      let row := dst+(L+L)*(a*rightCount+b)
      Meets lim P pRow (d+2)
        [L,a,b,placesA,placesB,radixA,radixB,fr,powers,bits,row] mem rowFuel
        (fun _ out => inv out ∧
          (∀ i < L, out (row+i) = ((a/radixA^i%radixA : ℕ) : ℤ)) ∧
          (∀ i < L, out (row+L+i) = ((b/radixB^i%radixB : ℕ) : ℤ)) ∧
          ∀ z < fr, Outside row (L+L) z → out z = mem z)) :
    Meets lim P entry d [L,leftCount,rightCount,placesA,placesB,radixA,radixB,fr,powers,bits,dst]
      μ (selectorHighDictionaryRawRowsTime leftCount rightCount rowFuel)
      (fun ret out => ret = 0 ∧ inv out ∧
        (∀ a < leftCount, ∀ b < rightCount, ∀ i < L,
          out (dst+(L+L)*(a*rightCount+b)+i) = ((a/radixA^i%radixA : ℕ) : ℤ) ∧
          out (dst+(L+L)*(a*rightCount+b)+L+i) = ((b/radixB^i%radixB : ℕ) : ℤ)) ∧
        ∀ z < fr, Outside dst ((L+L)*(leftCount*rightCount)) z → out z = μ z) := by
  let width := L+L
  let stride := width*rightCount
  let state (seen : ℕ) (mem : ℕ → ℤ) := inv mem ∧
    (∀ a < seen, ∀ b < rightCount, ∀ i < L,
      mem (dst+stride*a+width*b+i) = ((a/radixA^i%radixA : ℕ) : ℤ) ∧
      mem (dst+stride*a+width*b+L+i) = ((b/radixB^i%radixB : ℕ) : ℤ)) ∧
    ∀ z < fr, Outside dst (stride*leftCount) z → mem z = μ z
  have hLayout : dst+stride*leftCount ≤ fr := by
    simpa [stride,width,Nat.mul_assoc,Nat.mul_comm rightCount leftCount] using hDst
  have hPA := hArgs placesA (by simp)
  have hPB := hArgs placesB (by simp)
  have hRA := hArgs radixA (by simp)
  have hRB := hArgs radixB (by simp)
  have hPW := hArgs powers (by simp)
  have hBW := hArgs bits (by simp)
  apply Meets.of_body he
  unfold selectorHighDictionaryRawRowsBody selectorHighDictionaryRawRowsTime
  refine Ends.next (leftCount*(selectorHighDictionaryRawRowsInnerTime rightCount rowFuel+65)+12)
    (Ends.forScratch [12] state leftCount (selectorHighDictionaryRawRowsInnerTime rightCount rowFuel+55)
      ⟨hInit,by simp,fun _ _ _ => rfl⟩ ?_ ?_ ?_ (by simp) (by simp) hLeft ?_) ?_
  · intro a loc mem ha hs
    let base := dst+stride*a
    have hEnd := Nat.mul_le_mul_left stride (Nat.succ_le_of_lt ha)
    rw [Nat.mul_succ] at hEnd
    have hBase : base+stride ≤ fr := by unfold base; omega
    have hA : (a : ℤ) ≤ lim.word := by omega
    have hInnerArgs : ∀ x ∈ [a,placesA,placesB,radixA,radixB,fr,powers,bits], (x : ℤ) ≤ lim.word := by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have hAddress (b : ℕ) : dst+(L+L)*(a*rightCount+b) = base+(L+L)*b := by
      unfold base stride width
      ring
    have hGo (b : ℕ) (hb : b < rightCount) (mem : ℕ → ℤ) (hm : inv mem) :=
      hRow a ha b hb mem hm
    simp only [hAddress] at hGo
    have hStrideNat : (stride : ℤ) ≤ lim.word := hInnerStride
    have hStrideZ : ((L : ℤ)+L)*rightCount ≤ lim.word := by exact_mod_cast hInnerStride
    have hStrideNN : 0 ≤ ((L : ℤ)+L)*rightCount := by positivity
    have hMul : ((stride*a : ℕ) : ℤ) ≤ lim.word := by omega
    have hMulZ : (((L : ℤ)+L)*rightCount)*a ≤ lim.word := by exact_mod_cast hMul
    have hTotalW : (dst : ℤ)+(((L : ℤ)+L)*rightCount)*a ≤ lim.word := by
      exact_mod_cast (show ((base : ℕ) : ℤ) ≤ lim.word by omega)
    have hMulNN : 0 ≤ (((L : ℤ)+L)*rightCount)*a := by positivity
    refine Ends.callTo
      (selectorHighDictionaryRawRowsInner_meets (d := d+1) (dst := base) inv hInner
        (by omega) hSpace hFr hBase hStride hRight hInnerArgs hs.1 hGo)
      ?_ (by light_side [base,stride,width,Nat.cast_add,Nat.cast_mul]) (by omega) (by light_time)
    rintro ret out ⟨_,hNext,hValues,hFrame⟩
    refine ⟨hNext,?_,fun z hz ho =>
      (hFrame z hz (by change Outside base stride z; unfold Outside at *; dsimp [base]; omega)).trans (hs.2.2 z hz ho)⟩
    intro r hr b hb i hi
    by_cases heq : r = a
    · subst r
      exact hValues b hb i hi
    · have hp : r < a := by omega
      have hrEnd := Nat.mul_le_mul_left stride (Nat.succ_le_of_lt hp)
      rw [Nat.mul_succ] at hrEnd
      have hbEnd := Nat.mul_le_mul_left width (Nat.succ_le_of_lt hb)
      rw [Nat.mul_succ] at hbEnd
      change width*b+width ≤ stride at hbEnd
      have hKeep (offset : ℕ) (ho : offset < width) :
          out (dst+stride*r+width*b+offset) = mem (dst+stride*r+width*b+offset) :=
        hFrame _ (by omega) (Or.inl (by unfold base; omega))
      refine ⟨(hKeep i (by unfold width; omega)).trans (hs.2.1 r hp b hb i hi).1,?_⟩
      simpa only [Nat.add_assoc] using
        (hKeep (L+i) (by unfold width; omega)).trans (by simpa only [Nat.add_assoc] using (hs.2.1 r hp b hb i hi).2)
  · intro _ _ hh
    refine Ends.setTo 0 ⟨rfl,hh.1,?_,?_⟩ (by light_side) (by light_time)
    · intro a ha b hb i hi
      have hEq : dst+(L+L)*(a*rightCount+b) = dst+stride*a+width*b := by
        unfold stride width
        ring
      rw [hEq]
      exact hh.2.1 a ha b hb i hi
    · simpa [stride,width,Nat.mul_assoc,Nat.mul_comm rightCount leftCount] using hh.2.2
  · intros
    light_side
  · light_time
  · light_time

theorem selectorHighDictionaryRawCount_eq (L : ℕ) (firstNormal : Bool) :
    selectorHighDictionaryRawRadix firstNormal^L *
      selectorHighDictionaryRawRadix (!firstNormal)^L = 12^L := by
  rw [← mul_pow]
  cases firstNormal <;> rfl

/-- Row-major order of the two half ranks, transported to the dependent
canonical raw alphabet. Every legitimate raw word occurs once. -/
def selectorHighDictionaryRawOrder (L : ℕ) (firstNormal : Bool) :
    Fin (12^L) ≃ (∀ i : Fin (L+L), Fin (selectorHighDictionaryRawRadix
      (selectorHighDictionaryHalfNormal L firstNormal i))) :=
  (finCongr (selectorHighDictionaryRawCount_eq L firstNormal).symm).trans
    (finProdFinEquiv.symm.trans
      ((Equiv.prodCongr finFunctionFinEquiv.symm finFunctionFinEquiv.symm).trans
        (selectorHighDictionaryHalfWordEquiv L firstNormal).symm))

theorem rawHalfWord_first_val {L : ℕ} (firstNormal : Bool)
    (w : SelectorHighDictionaryHalfWords L firstNormal) (i : Fin L) :
    (((selectorHighDictionaryHalfWordEquiv L firstNormal).symm w) (finSumFinEquiv (.inl i))).val =
      (w.1 i).val := by
  let R (i : Fin (L+L)) := Fin (selectorHighDictionaryRawRadix
    (selectorHighDictionaryHalfNormal L firstNormal i))
  let e : Fin L ⊕ Fin L ≃ Fin (L+L) := finSumFinEquiv
  change ((Equiv.piCongrLeft R e _ (e (.inl i))).val) = _
  rw [Equiv.piCongrLeft_apply_apply]
  rfl

theorem rawHalfWord_second_val {L : ℕ} (firstNormal : Bool)
    (w : SelectorHighDictionaryHalfWords L firstNormal) (i : Fin L) :
    (((selectorHighDictionaryHalfWordEquiv L firstNormal).symm w) (finSumFinEquiv (.inr i))).val =
      (w.2 i).val := by
  let R (i : Fin (L+L)) := Fin (selectorHighDictionaryRawRadix
    (selectorHighDictionaryHalfNormal L firstNormal i))
  let e : Fin L ⊕ Fin L ≃ Fin (L+L) := finSumFinEquiv
  change ((Equiv.piCongrLeft R e _ (e (.inr i))).val) = _
  rw [Equiv.piCongrLeft_apply_apply]
  rfl

/-- The two physical row slices agree exactly with the canonical mixed
radix digits, using the orientation-dependent right rank count. -/
theorem selectorHighDictionaryRawOrder_digit {L : ℕ} (firstNormal : Bool)
    (row : Fin (12^L)) (i : Fin L) :
    let ra := selectorHighDictionaryRawRadix firstNormal
    let rb := selectorHighDictionaryRawRadix (!firstNormal)
    ((selectorHighDictionaryRawOrder L firstNormal row (finSumFinEquiv (.inl i))).val =
      (row.val/rb^L)/ra^i.val%ra) ∧
    ((selectorHighDictionaryRawOrder L firstNormal row (finSumFinEquiv (.inr i))).val =
      (row.val%rb^L)/rb^i.val%rb) := by
  dsimp only
  unfold selectorHighDictionaryRawOrder
  simp only [Equiv.trans_apply,Equiv.prodCongr_apply,finProdFinEquiv_symm_apply]
  rw [rawHalfWord_first_val,rawHalfWord_second_val]
  exact ⟨rfl,rfl⟩

/-- Concrete raw-word bank producer for either orientation. Its nested
loop visits exactly 12^L pairs and emits the rank-map prepass's digit ABI. -/
theorem selectorHighDictionaryRawRowsConcrete_meets
    {lim : Limits} {P : Program}
    {d entry pInner pRow pDecode pDigit pDiv pMod pQuot L placesA placesB fr powers bits dst V : ℕ}
    {μ : ℕ → ℤ} (firstNormal : Bool)
    (he : P[entry]? = some (selectorHighDictionaryRawRowsBody pInner))
    (hInner : P[pInner]? = some (selectorHighDictionaryRawRowsInnerBody pRow))
    (hRow : P[pRow]? = some (selectorHighDictionaryRawRowBody pDecode))
    (hDecode : P[pDecode]? = some (selectorHighOwnerCatalogDecodeBody pDigit))
    (hDigit : P[pDigit]? = some (selectorHighOwnerCatalogDigitBody pDiv))
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hMod : P[pMod]? = some emodBody) (hQuot : P[pQuot]? = some exactQuotientBody)
    (hDepth : d+5 < lim.depth) :
    let ra := selectorHighDictionaryRawRadix firstNormal
    let rb := selectorHighDictionaryRawRadix (!firstNormal)
    let A := ra^L
    let B := rb^L
    (∀ i < L, Emod.Pre lim (ra^i) V fr) →
    (∀ i < L, Emod.Pre lim (rb^i) V fr) →
    Emod.Pre lim ra V fr → Emod.Pre lim rb V fr →
    12^L ≤ V+1 → 12^L ≤ 2^bits →
    (∀ i < L, ((ra^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word) →
    (∀ i < L, ((rb^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word) →
    (ra : ℤ)*(2 : ℤ)^bits ≤ lim.word → (rb : ℤ)*(2 : ℤ)^bits ≤ lim.word →
    Seg μ powers (powList 2 bits) → powers+bits ≤ fr →
    placesA+L ≤ fr → placesB+L ≤ fr → dst+(L+L)*12^L ≤ fr →
    Apart dst ((L+L)*12^L) powers bits →
    Apart dst ((L+L)*12^L) placesA L → Apart dst ((L+L)*12^L) placesB L →
    (∀ i < L, μ (placesA+i) = ((ra^i : ℕ) : ℤ)) →
    (∀ i < L, μ (placesB+i) = ((rb^i : ℕ) : ℤ)) →
    Meets lim P entry d [L,A,B,placesA,placesB,ra,rb,fr,powers,bits,dst] μ
      (selectorHighDictionaryRawRowsTime A B (selectorHighDictionaryRawRowTime L V bits))
      (fun ret out => ret = 0 ∧
        (∀ j : Fin (12^L), ∀ i : Fin (L+L), out (dst+(L+L)*j.val+i.val) =
          ((selectorHighDictionaryRawOrder L firstNormal j i).val : ℤ)) ∧
        ∀ z < fr, Outside dst ((L+L)*12^L) z → out z = μ z) := by
  intro ra rb A B hPlacesA hPlacesB hRadixA hRadixB hCount hBits hPlaceWordA hPlaceWordB
    hRadixWordA hRadixWordB hPow hPowRegion hFitA hFitB hDst hSepPow hSepA hSepB hReadA hReadB
  have hProd : A*B = 12^L := selectorHighDictionaryRawCount_eq L firstNormal
  have ha : 0 < A := pow_pos (selectorHighDictionaryRawRadix_pos firstNormal) _
  have hb : 0 < B := pow_pos (selectorHighDictionaryRawRadix_pos (!firstNormal)) _
  have hALe := (Nat.le_mul_of_pos_right A hb).trans_eq hProd
  have hBLe := (Nat.le_mul_of_pos_left B ha).trans_eq hProd
  have hSpace := hRadixA.space
  have hFr := hRadixA.free
  have hWordA := hRadixA.word
  have hWordB := hRadixB.word
  have hWidth : L+L ≤ (L+L)*12^L := Nat.le_mul_of_pos_right _ (by positivity)
  have hRightWidth := Nat.mul_le_mul_left (L+L) hBLe
  have hArgs : ∀ x ∈ [placesA,placesB,ra,rb,fr,powers,bits], (x : ℤ) ≤ lim.word := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  let inv (mem : ℕ → ℤ) := ∀ z < fr, Outside dst ((L+L)*12^L) z → mem z = μ z
  refine (selectorHighDictionaryRawRows_meets (dst := dst) inv he hInner (by omega)
    hSpace (by omega) (by rw [hProd]; exact hDst) (by omega) (by omega)
    (by omega) (by omega) hArgs (fun _ _ _ => rfl) ?_).mono le_rfl ?_
  · intro a ha' b hb' mem hInv row
    have hrank : a*B+b < 12^L := by
      have hRowEnd := Nat.mul_le_mul_right B (Nat.succ_le_of_lt ha')
      rw [Nat.succ_mul,hProd] at hRowEnd
      omega
    have hrEnd := Nat.mul_le_mul_left (L+L) (Nat.succ_le_of_lt hrank)
    rw [Nat.mul_succ] at hrEnd
    have hRowEnd : row+(L+L) ≤ fr := by unfold row; omega
    have hRowOutside (z : ℕ) (hz : Outside dst ((L+L)*12^L) z) : Outside row (L+L) z := by
      unfold Outside at *
      dsimp [row]
      omega
    have hPow' : Seg mem powers (powList 2 bits) := by
      apply hPow.congr
      intro i hi
      rw [length_powList] at hi
      exact hInv _ (by omega) (by unfold Outside Apart at *; omega)
    have hReadA' (i : ℕ) (hi : i < L) : mem (placesA+i) = ((ra^i : ℕ) : ℤ) :=
      (hInv _ (by omega) (by unfold Apart Outside at *; omega)).trans (hReadA i hi)
    have hReadB' (i : ℕ) (hi : i < L) : mem (placesB+i) = ((rb^i : ℕ) : ℤ) :=
      (hInv _ (by omega) (by unfold Apart Outside at *; omega)).trans (hReadB i hi)
    have hSepPow' : Apart row (L+L) powers bits := by unfold Apart at *; dsimp [row]; omega
    have hSepA' : Apart row (L+L) placesA L := by unfold Apart at *; dsimp [row]; omega
    have hSepB' : Apart row (L+L) placesB L := by unfold Apart at *; dsimp [row]; omega
    refine (selectorHighDictionaryRawRow_meets (d := d+2) hRow hDecode hDigit hDiv hMod hQuot
      (by omega) hPlacesA hPlacesB hRadixA hRadixB (by omega) (by omega) (by omega) (by omega)
      hPlaceWordA hPlaceWordB hRadixWordA hRadixWordB hPow' hPowRegion hFitA hFitB hRowEnd
      hSepPow' hSepA' hSepB' hReadA' hReadB').mono le_rfl ?_
    rintro ret out ⟨hLeft,hRight,hFrame⟩
    exact ⟨fun z hz ho => (hFrame z hz (hRowOutside z ho)).trans (hInv z hz ho),
      hLeft,hRight,hFrame⟩
  · rintro ret out ⟨hRet,hI,hValues,_⟩
    refine ⟨hRet,?_,hI⟩
    intro j i
    let a := j.val/B
    let b := j.val%B
    have hj := j.isLt
    have ha' : a < A := (Nat.div_lt_iff_lt_mul hb).mpr (by rwa [hProd])
    have hb' : b < B := Nat.mod_lt _ hb
    have hSplit : a*B+b = j.val := by dsimp [a,b]; rw [Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]
    let ih := finSumFinEquiv.symm i
    have hi : finSumFinEquiv ih = i := finSumFinEquiv.apply_symm_apply i
    rw [← hi]
    rcases ih with iL | iR
    · rw [finSumFinEquiv_apply_left]
      have hh := (hValues a ha' b hb' iL.val iL.isLt).1
      rw [hSplit] at hh
      exact hh.trans (congrArg (fun z : ℕ => (z : ℤ))
        (selectorHighDictionaryRawOrder_digit firstNormal j iL).1.symm)
    · rw [finSumFinEquiv_apply_right]
      have hh := (hValues a ha' b hb' iR.val iR.isLt).2
      rw [hSplit] at hh
      simpa only [Nat.add_assoc,finSumFinEquiv_apply_right,Fin.val_natAdd] using
        hh.trans (congrArg (fun z : ℕ => (z : ℤ))
          (selectorHighDictionaryRawOrder_digit firstNormal j iR).2.symm)

theorem selectorHighDictionaryRawRowsTime_eq (L : ℕ) (firstNormal : Bool) (rowFuel : ℕ) :
    selectorHighDictionaryRawRowsTime
      (selectorHighDictionaryRawRadix firstNormal^L)
      (selectorHighDictionaryRawRadix (!firstNormal)^L) rowFuel =
      12^L*(rowFuel+65)+90*(selectorHighDictionaryRawRadix firstNormal^L)+25 := by
  have hfactors := selectorHighDictionaryRawCount_eq L firstNormal
  unfold selectorHighDictionaryRawRowsTime selectorHighDictionaryRawRowsInnerTime
  rw [← hfactors]
  ring

end APSPResearch

end

/-! ### merged from `SelectorHighDictionaryRawPowers` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- The two radix-place tables and one shared binary powers table. The
binary span can cover both quotient extraction and signed-run weights.
ABI [first places, second places, binary powers, half length, binary length,
first radix, second radix]. -/
def selectorHighDictionaryRawPowersBody (pPow : ℕ) : Stmt :=
  .call pPow [v 0,v 3,v 5] 7 ;;
  .call pPow [v 1,v 3,v 6] 7 ;;
  .call pPow [v 2,v 4,k 2] 0

def selectorHighDictionaryRawPowersTime (L binLen : ℕ) :=
  2*powTableTime L+powTableTime binLen+75

theorem selectorHighDictionaryRawPowers_meets
    {lim : Limits} {P : Program} {d entry pPow placesA placesB powers L binLen ra rb : ℕ}
    {μ : ℕ → ℤ}
    (he : P[entry]? = some (selectorHighDictionaryRawPowersBody pPow))
    (hPow : P[pPow]? = some powTableBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hFour : 4 ≤ lim.word)
    (hRA : 0 < ra) (hRB : 0 < rb) (_hRAMax : ra ≤ 4) (_hRBMax : rb ≤ 4)
    (hFitA : placesA+L ≤ placesB) (hFitB : placesB+L ≤ powers)
    (hFitBinary : powers+binLen ≤ lim.space)
    (hBoundA : ((ra^L : ℕ) : ℤ) ≤ lim.word)
    (hBoundB : ((rb^L : ℕ) : ℤ) ≤ lim.word)
    (hBoundBinary : ((2^binLen : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P entry d [placesA,placesB,powers,L,binLen,ra,rb] μ
      (selectorHighDictionaryRawPowersTime L binLen)
      (fun _ out => Seg out placesA (powList ra L) ∧
        Seg out placesB (powList rb L) ∧ Seg out powers (powList 2 binLen) ∧
        ∀ z, Outside placesA L z → Outside placesB L z → Outside powers binLen z → out z = μ z) := by
  have hBound (r width j : ℕ) (hR : 0 < r) (hj : j ≤ width) (hW : ((r^width : ℕ) : ℤ) ≤ lim.word) :
      ((r^j : ℕ) : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr (Nat.pow_le_pow_right hR hj)).trans hW
  apply Meets.of_body he
  unfold selectorHighDictionaryRawPowersBody selectorHighDictionaryRawPowersTime
  refine Ends.callToThen (powTable_meets (d := d+1) (μ := μ) (dst := placesA) (L := L)
    hPow hSpace (by omega) (fun j hj => hBound ra L j hRA hj hBoundA))
    ?_ (by light_side) hDepth (by light_time)
  rintro aux mid ⟨hLeft,hFrameL⟩
  refine Ends.callToThen (powTable_meets (d := d+1) (μ := mid) (dst := placesB) (L := L)
    hPow hSpace (by omega) (fun j hj => hBound rb L j hRB hj hBoundB))
    ?_ (by light_side) hDepth (by light_time)
  rintro aux' middle ⟨hRight,hFrameR⟩
  refine Ends.callTo
    (powTable_meets (d := d+1) (μ := middle) (dst := powers) (b := 2) (L := binLen)
      hPow hSpace hFitBinary (fun j hj => hBound 2 binLen j (by decide) hj hBoundBinary))
    ?_ (by light_side) hDepth (by light_time)
  rintro ret out ⟨hBinary,hFrameP⟩
  refine ⟨hLeft.congr ?_,hRight.congr ?_,hBinary,fun z ha hb hp =>
    (hFrameP z hp).trans ((hFrameR z hb).trans (hFrameL z ha))⟩
  · intro i hi
    rw [length_powList] at hi
    exact (hFrameP _ (Or.inl (by omega))).trans (hFrameR _ (Or.inl (by omega)))
  · intro i hi
    rw [length_powList] at hi
    exact hFrameP _ (Or.inl (by omega))

theorem selectorHighDictionaryRawPowers_read {μ : ℕ → ℤ} {base radix len : ℕ}
    (h : Seg μ base (powList radix len)) (i : ℕ) (hi : i < len) :
    μ (base+i) = ((radix^i : ℕ) : ℤ) := by
  have hh := h i (by rw [length_powList]; exact hi)
  simpa [powList] using hh

theorem selectorHighDictionaryRawPowers_prefix {μ : ℕ → ℤ} {base radix len bits : ℕ}
    (h : Seg μ base (powList radix len)) (hBits : bits ≤ len) :
    Seg μ base (powList radix bits) := by
  intro i hi
  have hi' : i < bits := by simpa only [length_powList] using hi
  simpa [powList] using selectorHighDictionaryRawPowers_read h i (hi'.trans_le hBits)

end APSPResearch

end

/-! ### merged from `SelectorHighDictionaryStageZero` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open scoped BigOperators

/-- Put every raw digit at its ordinary letter. All resulting words
satisfy every private-site cap. -/
def selectorHighDictionaryRawEncoding {n : ℕ} {G : Type*}
    (sites : G → Finset (Fin n)) (cap : G → ℕ) (normal : Fin n → Bool) :
    (∀ i, Fin (selectorHighDictionaryRawRadix (normal i))) ↪
      {word // AlignedBaseWithinCaps sites cap word} := by
  let encode (a : ∀ i, Fin (selectorHighDictionaryRawRadix (normal i))) :=
    fun i => some (highZetaLabel ((a i).castLE (selectorHighDictionaryRawRadix_le (normal i))))
  refine ⟨fun a => ⟨encode a,by intro g; simp [encode]⟩,?_⟩
  intro a b he
  funext i
  have h := congrFun (congrArg Subtype.val he) i
  exact (selectorHighDictionaryDecodeRaw_encode (normal i) (a i)).symm.trans
    ((congrArg (selectorHighDictionaryDecodeRaw (normal i)) h).trans
      (selectorHighDictionaryDecodeRaw_encode (normal i) (b i)))

@[simp] theorem selectorHighDictionaryRawEncoding_decode {n : ℕ} {G : Type*}
    (sites : G → Finset (Fin n)) (cap : G → ℕ) (normal : Fin n → Bool)
    (w : ∀ i, Fin (selectorHighDictionaryRawRadix (normal i))) (i : Fin n) :
    selectorHighDictionaryDecodeRaw (normal i) ((selectorHighDictionaryRawEncoding sites cap normal w).val i) =
      w i := selectorHighDictionaryDecodeRaw_encode _ _

theorem selectorHighDictionaryRawEncoding_mem_range {n : ℕ} {G : Type*}
    (sites : G → Finset (Fin n)) (cap : G → ℕ) (normal : Fin n → Bool)
    (w : {word // AlignedBaseWithinCaps sites cap word}) :
    w ∈ Set.range (selectorHighDictionaryRawEncoding sites cap normal) ↔
      w ∈ Set.range (selectorHighDictionaryLayerEmbedding sites cap ∅
        (fun i => selectorHighDictionaryRawRadix (normal i))
        (fun i => selectorHighDictionaryRawRadix_le (normal i))) := by
  rw [selectorHighDictionaryLayerEmbedding_mem_range]
  constructor
  · rintro ⟨a,rfl⟩ i
    exact ⟨a i.val,rfl⟩
  · intro h
    let a := fun i : Fin n => Classical.choose (h ⟨i,Finset.notMem_empty i⟩)
    refine ⟨a,Subtype.ext ?_⟩
    funext i
    exact (Classical.choose_spec (h ⟨i,Finset.notMem_empty i⟩)).symm

/-- Zero-pad the stage-zero table over all capped leaves. The seed agrees
with the mixed semantic value exactly on the valid raw image. -/
noncomputable def selectorHighDictionaryStageZeroValue {n : ℕ} {G : Type*}
    (sites : G → Finset (Fin n)) (cap : G → ℕ) (normal : Fin n → Bool)
    (raw : (∀ i, Fin (selectorHighDictionaryRawRadix (normal i))) → ℤ)
    (w : {word // AlignedBaseWithinCaps sites cap word}) : ℤ := by
  classical
  exact if w ∈ Set.range (selectorHighDictionaryRawEncoding sites cap normal) then
    selectorHighDictionaryCanonicalValue normal raw ∅ w.val else 0

@[simp] theorem selectorHighDictionaryStageZeroValue_encode {n : ℕ} {G : Type*}
    (sites : G → Finset (Fin n)) (cap : G → ℕ) (normal : Fin n → Bool)
    (raw : (∀ i, Fin (selectorHighDictionaryRawRadix (normal i))) → ℤ)
    (w : ∀ i, Fin (selectorHighDictionaryRawRadix (normal i))) :
    selectorHighDictionaryStageZeroValue sites cap normal raw
      (selectorHighDictionaryRawEncoding sites cap normal w) = raw w := by
  unfold selectorHighDictionaryStageZeroValue
  rw [if_pos (Set.mem_range_self _)]
  simp [selectorHighDictionaryCanonicalValue]

theorem selectorHighDictionaryStageZeroValue_padding {n : ℕ} {G : Type*}
    (sites : G → Finset (Fin n)) (cap : G → ℕ) (normal : Fin n → Bool)
    (raw : (∀ i, Fin (selectorHighDictionaryRawRadix (normal i))) → ℤ)
    (w : {word // AlignedBaseWithinCaps sites cap word})
    (hw : w ∉ Set.range (selectorHighDictionaryRawEncoding sites cap normal)) :
    selectorHighDictionaryStageZeroValue sites cap normal raw w = 0 := by
  unfold selectorHighDictionaryStageZeroValue
  rw [if_neg hw]

/-- Place the padded initial values in the actual capped rank array. -/
noncomputable def selectorHighDictionaryStageZeroTable {n : ℕ} {G : Type*}
    (sites : G → Finset (Fin n)) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin n) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    (normal : Fin n → Bool)
    (raw : (∀ i, Fin (selectorHighDictionaryRawRadix (normal i))) → ℤ) :
    Fin (∑ code, alignedMaskBlockSize sites cap code) → ℤ :=
  fun j => selectorHighDictionaryStageZeroValue sites cap normal raw
    ((alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl).symm j)

/-- A zero-fill followed by one write for every raw word is a complete
stage-zero initialization contract, including the exact padded suffix. -/
theorem selectorHighDictionaryStageZeroTable_of_scatter {n : ℕ} {G : Type*}
    (sites : G → Finset (Fin n)) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin n) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    (normal : Fin n → Bool)
    (raw : (∀ i, Fin (selectorHighDictionaryRawRadix (normal i))) → ℤ)
    (read : Fin (∑ code, alignedMaskBlockSize sites cap code) → ℤ)
    (hWrite : ∀ w, read (alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
      (selectorHighDictionaryRawEncoding sites cap normal w)) = raw w)
    (hZero : ∀ j,
      (alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl).symm j ∉
        Set.range (selectorHighDictionaryRawEncoding sites cap normal) → read j = 0) :
    read = selectorHighDictionaryStageZeroTable sites cap normal raw := by
  let rank := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
  funext j
  change read j = selectorHighDictionaryStageZeroValue sites cap normal raw (rank.symm j)
  by_cases h : rank.symm j ∈ Set.range (selectorHighDictionaryRawEncoding sites cap normal)
  · obtain ⟨w,hw⟩ := h
    have hj : rank (selectorHighDictionaryRawEncoding sites cap normal w) = j := by
      rw [hw,Equiv.apply_symm_apply]
    rw [← hw,selectorHighDictionaryStageZeroValue_encode,← hWrite w,hj]
  · rw [selectorHighDictionaryStageZeroValue_padding _ _ _ _ _ h,hZero j h]

/-- The schedule uses this precise padded value at pass zero. -/
theorem selectorHighDictionaryStageValue_zero {n : ℕ} {G : Type*}
    (sites : G → Finset (Fin n)) (cap : G → ℕ) (normal : Fin n → Bool)
    (raw : (∀ i, Fin (selectorHighDictionaryRawRadix (normal i))) → ℤ)
    (w : {word // AlignedBaseWithinCaps sites cap word}) :
    selectorHighDictionaryStageValue sites cap normal raw 0 w =
      selectorHighDictionaryStageZeroValue sites cap normal raw w := by
  unfold selectorHighDictionaryStageValue selectorHighDictionaryStageZeroValue
  have hEmpty : selectorHighDictionaryProcessed n 0 = ∅ := by
    ext i
    simp [selectorHighDictionaryProcessed]
  rw [hEmpty]
  have hEq := selectorHighDictionaryRawEncoding_mem_range sites cap normal w
  classical
  by_cases h : w ∈ Set.range (selectorHighDictionaryRawEncoding sites cap normal)
  · rw [if_pos (hEq.mp h),if_pos h]
  · rw [if_neg (fun hw => h (hEq.mpr hw)),if_neg h]

end APSPResearch

end

/-! ### merged from `SelectorHighDictionaryPhysicalSeed` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light APSP.PriceCertificate

/-- The exact physical coefficient cell for one raw word and signed run.
The other cases are structural zeros. -/
noncomputable def selectorHighDictionaryPhysicalSource {M k : ℕ}
    (base : ℕ) (right : Bool) (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (run : ℤ) (word : WalshOperandWords (M+k)) : Option ℕ :=
  if walshGlobalRun right word.1 word.2 = run then
    if hc : (alignedNormalPrivate word.1).card = M then
      let Q : WalshBandBlock M k := ⟨alignedNormalPrivate word.1,hc⟩
      if hg : Q ∈ good then
        let normal := fun j : Fin k => decide (word.1 (binaryLocatorIndex M k Q (.inr j)) = 1)
        let freq := walshRawAddress Ξ word.2 1
        let middle := (walshRawAddress Γ word.1 3,walshRawAddress Γ word.2 2)
        some (walshPhysicalBandCell base good ⟨Q,hg⟩ normal freq
          (if right then middle.swap else middle))
      else none
    else none
  else none

theorem selectorHighDictionaryPhysicalSource_lt {M k : ℕ}
    (base : ℕ) (right : Bool) (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (run : ℤ) (word : WalshOperandWords (M+k)) (address : ℕ)
    (h : selectorHighDictionaryPhysicalSource base right good Γ Ξ run word = some address) :
    address < base+(2^M*2^M)*selectorPhysicalBandWidth good := by
  unfold selectorHighDictionaryPhysicalSource at h
  split at h
  · split at h
    · dsimp only at h
      split at h
      · simp only [Option.some.injEq] at h
        rw [← h]
        unfold walshPhysicalBandCell
        have hM := (walshMiddleLayout M (if right then
          ((walshRawAddress Γ word.1 3,walshRawAddress Γ word.2 2)).swap
          else (walshRawAddress Γ word.1 3,walshRawAddress Γ word.2 2))).isLt
        have hEnd := Nat.mul_le_mul_right (selectorPhysicalBandWidth good) (Nat.succ_le_of_lt hM)
        rw [Nat.succ_mul] at hEnd
        have hSuffix := (selectorPhysicalSortedSuffixRank good
          (⟨⟨alignedNormalPrivate word.1,by assumption⟩,by assumption⟩,
           fun j : Fin k => decide (word.1 (binaryLocatorIndex M k
             ⟨alignedNormalPrivate word.1,by assumption⟩ (.inr j)) = 1),
           walshRawAddress Ξ word.2 1)).isLt
        omega
      · contradiction
    · contradiction
  · contradiction

/-- A signed-run raw dictionary value is the authenticated coefficient
read at its physical address times the exact rare-normal power of two. -/
theorem selectorHighDictionaryPhysicalSource_correct {M k : ℕ}
    (μ : ℕ → ℤ) (base : ℕ) (right : Bool) (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (band : WalshBandTransform ℤ M k) (run : ℤ) (word : WalshOperandWords (M+k))
    (hBand : WalshPhysicalBandTableLoaded μ base good band) :
    walshGlobalOperand right good Γ Ξ band run word.1 word.2 =
      match selectorHighDictionaryPhysicalSource base right good Γ Ξ run word with
      | none => 0
      | some address => (2 : ℤ)^(alignedNormalRare word.1).card * μ address := by
  unfold selectorHighDictionaryPhysicalSource walshGlobalOperand
  by_cases hRun : walshGlobalRun right word.1 word.2 = run
  · rw [if_pos hRun,if_pos hRun]
    unfold walshGlobalRead
    by_cases hc : (alignedNormalPrivate word.1).card = M
    · rw [dif_pos hc,dif_pos hc]
      dsimp only
      by_cases hg : (⟨alignedNormalPrivate word.1,hc⟩ : WalshBandBlock M k) ∈ good
      · rw [if_pos hg,dif_pos hg]
        change _ = _ * μ _
        rw [hBand]
      · rw [if_neg hg,dif_neg hg,mul_zero]
    · rw [dif_neg hc,dif_neg hc,mul_zero]
  · rw [if_neg hRun,if_neg hRun]

/-- Translate canonical raw words back to the normal/opposite ABI. For
a right operand the normal half comes second in canonical order. -/
def selectorHighDictionaryPhysicalRawWord {L : ℕ} (right : Bool)
    (w : ∀ i, Fin (selectorHighDictionaryRawRadix
      (selectorHighDictionaryHalfNormal L (!right) i))) : WalshOperandWords L :=
  match right with
  | false => selectorHighDictionaryHalfWordEquiv L true w
  | true => (selectorHighDictionaryHalfWordEquiv L false w).swap

/-- Interpret the final coordinate layer in the same operand order used by
the Walsh observation sweep. The rank table can therefore be read directly. -/
theorem selectorHighDictionaryPhysicalCanonicalValue {L : ℕ}
    (right : Bool) (operand : WalshOperandWords L → ℤ)
    (leaf : Fin (L+L) → Option (Bool × Bool)) :
    selectorHighDictionaryCanonicalValue (selectorHighDictionaryHalfNormal L (!right))
      (operand ∘ selectorHighDictionaryPhysicalRawWord right) Finset.univ leaf =
      (if right then highWalshRightDictionary else highWalshLeftDictionary)
        operand (leaf ∘ finSumFinEquiv) := by
  have hLeaf : (leaf ∘ finSumFinEquiv) ∘ finSumFinEquiv.symm = leaf := by
    funext i
    simp
  cases right
  · change selectorHighDictionaryCanonicalValue (selectorHighDictionaryHalfNormal L true)
      (operand ∘ selectorHighDictionaryHalfWordEquiv L true) Finset.univ leaf =
      highWalshLeftDictionary operand (leaf ∘ finSumFinEquiv)
    simpa only [hLeaf] using selectorHighDictionaryCanonicalValue_left operand (leaf ∘ finSumFinEquiv)
  · change selectorHighDictionaryCanonicalValue (selectorHighDictionaryHalfNormal L false)
      ((operand ∘ Prod.swap) ∘ selectorHighDictionaryHalfWordEquiv L false) Finset.univ leaf =
      highWalshRightDictionary operand (leaf ∘ finSumFinEquiv)
    simpa only [hLeaf] using selectorHighDictionaryCanonicalValue_right operand (leaf ∘ finSumFinEquiv)

/-- Reinterpret the concrete schedule's final layer at the unchanged capped ranks. -/
theorem selectorHighDictionaryPhysicalRankedOutput {L : ℕ} {G : Type*}
    (sites : G → Finset (Fin (L+L))) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin (L+L)) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (right : Bool) (operand : WalshOperandWords L → ℤ) (mem : ℕ → ℤ) (base : ℕ) :
    let count := ∑ code, alignedMaskBlockSize sites cap code
    let rank := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    (∀ j : Fin count, mem (base+j.val) =
      selectorHighDictionaryCanonicalValue (selectorHighDictionaryHalfNormal L (!right))
        (operand ∘ selectorHighDictionaryPhysicalRawWord right) Finset.univ (rank.symm j).val) →
    ∀ j : Fin count, mem (base+j.val) =
      (if right then highWalshRightDictionary else highWalshLeftDictionary)
        operand ((rank.symm j).val ∘ finSumFinEquiv) := by
  intro count rank h j
  exact (h j).trans (selectorHighDictionaryPhysicalCanonicalValue right operand (rank.symm j).val)

theorem selectorHighDictionaryPhysicalStageZero_encoded {M k : ℕ} {G : Type*}
    (sites : G → Finset (Fin ((M+k)+(M+k)))) (cap : G → ℕ)
    (μ : ℕ → ℤ) (base : ℕ) (right : Bool) (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (band : WalshBandTransform ℤ M k) (run : ℤ)
    (w : ∀ i, Fin (selectorHighDictionaryRawRadix
      (selectorHighDictionaryHalfNormal (M+k) (!right) i)))
    (hBand : WalshPhysicalBandTableLoaded μ base good band) :
    let normal := selectorHighDictionaryHalfNormal (M+k) (!right)
    let raw := fun w =>
      let word := selectorHighDictionaryPhysicalRawWord right w
      walshGlobalOperand right good Γ Ξ band run word.1 word.2
    let word := selectorHighDictionaryPhysicalRawWord right w
    selectorHighDictionaryStageZeroValue sites cap normal raw
      (selectorHighDictionaryRawEncoding sites cap normal w) =
      match selectorHighDictionaryPhysicalSource base right good Γ Ξ run word with
      | none => 0
      | some address => (2 : ℤ)^(alignedNormalRare word.1).card * μ address := by
  dsimp only
  rw [selectorHighDictionaryStageZeroValue_encode]
  exact selectorHighDictionaryPhysicalSource_correct _ _ _ _ _ _ _ _ _ hBand

end APSPResearch

end

/-! ### merged from `SelectorHighDictionaryRawRank` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light
open scoped BigOperators

private theorem highDictionaryEmptyMaskRank {n : ℕ} :
    (alignedMaskCode (∅ : Finset (Fin n))).val = 0 := by
  unfold alignedMaskCode
  simp only [Equiv.trans_apply]
  rw [selectorAlignedWordRank_eq_native,finFunctionFinEquiv_apply]
  simp [finTwoEquiv]

/-- Stage-zero raw words live in the first, all-ordinary rank block.
Their offset is the ordinary base-four packing in ambient digit order,
including when some raw radices are three. -/
theorem selectorHighDictionaryRawEncoding_rank {n : ℕ} {G : Type*}
    (sites : G → Finset (Fin n)) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin n) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    (normal : Fin n → Bool)
    (w : ∀ i, Fin (selectorHighDictionaryRawRadix (normal i))) :
    (alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
      (selectorHighDictionaryRawEncoding sites cap normal w)).val =
      (finFunctionFinEquiv (fun i => (w i).castLE (selectorHighDictionaryRawRadix_le (normal i)))).val := by
  let word := selectorHighDictionaryRawEncoding sites cap normal w
  let key := alignedCappedBaseOffsetKey sites cap word
  have hMask : alignedBasePrivateSites word.val = ∅ := by
    ext i
    simp [alignedBasePrivateSites,word,selectorHighDictionaryRawEncoding]
  have hCode : key.1.val = 0 := by
    unfold key
    rw [selectorHighCappedKey_mask,hMask,highDictionaryEmptyMaskRank]
  have hAddr : (alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl word).val =
      (alignedBlockOffsets (alignedMaskBlockSize sites cap)).get key.1.castSucc + key.2.val := rfl
  rw [hAddr,show key.1.castSucc = 0 from Fin.ext hCode,alignedBlockOffsets_zero,zero_add]
  unfold key
  rw [selectorHighCappedKey_labels]
  let m := alignedBasePrivateSites word.val
  let e : Fin n ≃ Fin (Fintype.card (Fin n)-m.card) := finCongr (by simp [m,hMask])
  let site (i : Fin n) : Fin n := ((alignedOrdinarySiteRank m).symm (e i)).val
  have hStrict : StrictMono site := by
    intro i j hij
    apply selectorHighOrdinarySite_strictMono m
    exact hij
  have hSite : site = id := hStrict.eq_id
  rw [finFunctionFinEquiv_apply,finFunctionFinEquiv_apply]
  apply Fintype.sum_equiv e.symm
  intro i
  let j := e.symm i
  have hJ : e j = i := e.apply_symm_apply i
  have hAt : ((alignedOrdinarySiteRank m).symm i).val = j := by
    rw [← hJ]
    exact congrFun hSite j
  have hDigit : selectorHighOrdinaryDigits word.val i = (w j).castLE
      (selectorHighDictionaryRawRadix_le (normal j)) := by
    unfold selectorHighOrdinaryDigits
    change highZetaLabel.symm ((word.val (((alignedOrdinarySiteRank m).symm i).val)).getD _) = _
    rw [hAt]
    change highZetaLabel.symm (highZetaLabel _) = _
    exact highZetaLabel.symm_apply_apply _
  rw [hDigit]
  rfl

/-- The existing checked digit packer computes the actual capped
destination of a raw word. There is no private-mask lookup on this path. -/
theorem selectorHighDictionaryRawEncoding_rank_meets {n : ℕ} {G : Type*}
    {lim : Limits} {P : Program} {d entry src : ℕ} {μ : ℕ → ℤ}
    (sites : G → Finset (Fin n)) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin n) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    (normal : Fin n → Bool)
    (w : ∀ i, Fin (selectorHighDictionaryRawRadix (normal i)))
    (he : P[entry]? = some selectorHighZetaPackDigitsBody)
    (hSrc : src+n ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hFour : 4 ≤ lim.word) (hCap : ((4^n : ℕ) : ℤ) ≤ lim.word)
    (hDigits : ∀ i, μ (src+i.val) = ((w i).val : ℤ)) :
    Meets lim P entry d [n,4,src] μ (50*n+35)
      (fun ret out => ret = ((alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
          (selectorHighDictionaryRawEncoding sites cap normal w)).val : ℤ) ∧ out = μ) := by
  rw [selectorHighDictionaryRawEncoding_rank]
  exact selectorHighZetaPackDigits_meets
    (fun i => (w i).castLE (selectorHighDictionaryRawRadix_le (normal i))) he hSrc hSpace
    (by decide) hFour (by omega) hCap hDigits

end APSPResearch

end

/-! ### merged from `SelectorHighDictionarySeedScatter` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Clear the capped arena, then apply the actual weighted-reader job
to each operand descriptor with its canonical destination.
ABI [capped base, capped length, raw count, descriptor rows, rank map]. -/
def selectorHighDictionarySeedScatterBody (pFill pRead : ℕ) : Stmt :=
  .call pFill [v 0,v 1,k 0] 6 ;;
  .for 5 (v 2)
    (.call pRead [v 3,v 5,v 0 +' M (v 4 +' v 5)] 6) ;;
  .set 0 (k 0)

def selectorHighDictionarySeedScatterTime (capLen count fuel : ℕ) :=
  fillTime capLen+count*(walshWeightedReadJobTime fuel+55)+60

set_option maxHeartbeats 1900000 in
theorem selectorHighDictionarySeedScatter_meets
    {lim : Limits} {P : Program} {d entry pFill pRead pOperand dst capLen count rows map fr fuel : ℕ}
    {μ : ℕ → ℤ} (addr : Fin count ↪ Fin capLen) (value : Fin count → ℤ)
    (he : P[entry]? = some (selectorHighDictionarySeedScatterBody pFill pRead))
    (hFill : P[pFill]? = some fillBody)
    (hRead : P[pRead]? = some (walshWeightedReadJobBody pOperand))
    (hDepth : d+1 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 7 ≤ lim.word)
    (hFr : fr ≤ lim.space) (hDst : dst+capLen ≤ fr)
    (hRows : rows+7*count ≤ fr) (hMap : map+count ≤ fr)
    (_hDisjRows : Apart dst capLen rows (7*count)) (hDisjMap : Apart dst capLen map count)
    (hRank : ∀ i, μ (map+i.val) = ((addr i).val : ℤ))
    (hFit : ∀ i, |value i| ≤ lim.word)
    (hOperand : ∀ (i : Fin count) mem,
      (∀ z < fr, Outside dst capLen z → mem z = μ z) →
      Meets lim P pOperand (d+2) ((List.range 7).map fun j => mem (rows+7*i.val+j))
        mem fuel (fun ret out => ret = value i ∧ Kept mem out fr)) :
    Meets lim P entry d [dst,capLen,count,rows,map] μ (selectorHighDictionarySeedScatterTime capLen count fuel)
      (fun ret out => ret = 0 ∧
        (∀ i, out (dst+(addr i).val) = value i) ∧
        (∀ j : Fin capLen, j ∉ Set.range addr → out (dst+j.val) = 0) ∧
        ∀ z < fr, Outside dst capLen z → out z = μ z) := by
  let Inv (seen : ℕ) (mem : ℕ → ℤ) :=
    (∀ i : Fin count, i.val < seen → mem (dst+(addr i).val) = value i) ∧
    (∀ j : Fin capLen, (∀ i : Fin count, i.val < seen → addr i ≠ j) → mem (dst+j.val) = 0) ∧
    (∀ z < fr, Outside dst capLen z → mem z = μ z)
  have hCount : (count : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorHighDictionarySeedScatterBody selectorHighDictionarySeedScatterTime
  refine Ends.callToThen (fill_meets (d := d+1) (μ := μ) (x := 0) hFill hSpace (hDst.trans hFr))
    ?_ (by light_side) (by omega) (by light_time)
  rintro aux mid ⟨hZero,hFrame⟩
  let locals : List ℤ := [dst,capLen,count,rows,map,0,aux]
  change Ends _ _ _ _ ⟨frame locals,mid⟩ _ _
  refine Ends.next (count*(walshWeightedReadJobTime fuel+55)+15)
    (Ends.forScratch [6] Inv count (walshWeightedReadJobTime fuel+45)
      ?_ ?_ ?_ ?_ (by simp) (by simp) hCount ?_) ?_
  · refine ⟨by simp,?_,fun z _ hz => hFrame z hz⟩
    intro j _
    exact (hZero j.val (by simpa only [List.length_replicate] using j.isLt)).trans (List.getElem_replicate ..)
  · intro i loc mem hi hInv
    let j : Fin count := ⟨i,hi⟩
    have hBound := (addr j).isLt
    have hMapRead : mem (map+i) = ((addr j).val : ℤ) :=
      (hInv.2.2 _ (by omega) (by unfold Apart Outside at *; omega)).trans (hRank j)
    have hMapRead' : mem ((map : ℤ)+i).toNat = ((addr j).val : ℤ) := by
      rw [show ((map : ℤ)+i).toNat = map+i by omega]
      exact hMapRead
    refine Ends.callTo
      (walshWeightedReadJob_meets (d := d+1) (dst := dst+(addr j).val) hRead
        hDepth hSpace hFr (by omega) (by omega) hSmall (hFit j) (hOperand j mem hInv.2.2))
      ?_ (by light_side [locals,hMapRead',hMapRead,j,Nat.cast_add]) (by omega) (by light_time)
    rintro done out ⟨_,hAt,hKeep⟩
    refine ⟨?_,?_,fun z hz hOutside => (hKeep z hz (by unfold Outside at hOutside; omega)).trans
      (hInv.2.2 z hz hOutside)⟩
    · intro k hk
      by_cases heq : k = j
      · subst k
        exact hAt
      · have hNe : (addr k).val ≠ (addr j).val := fun hv => heq (addr.injective (Fin.ext hv))
        have hBefore : k.val < i := by
          have hv : k.val ≠ i := fun h => heq (Fin.ext h)
          omega
        have := (addr k).isLt
        exact (hKeep _ (by omega) (by omega)).trans (hInv.1 k hBefore)
    · intro k hk
      have hNe : (addr j).val ≠ k.val := fun hv => hk j (by change i < i+1; omega) (Fin.ext hv)
      have := k.isLt
      exact (hKeep _ (by omega) (by omega)).trans
        (hInv.2.1 k (fun r hr => hk r (by omega)))
  · intro _ _ h
    exact Ends.setTo 0 ⟨rfl,fun i => h.1 i i.isLt,
      fun j hj => h.2.1 j (fun i _ heq => hj ⟨i,heq⟩),h.2.2⟩ (by light_side) (by light_time)
  · intros
    light_side [locals]
  · light_time
  · light_time

/-- The physical weighted-reader scatter initializes exactly the complete
stage-zero table, including every padded cell. -/
theorem selectorHighDictionarySeedScatter_canonical_meets
    {lim : Limits} {P : Program} {d entry pFill pRead pOperand dst count rows map fr fuel n : ℕ}
    {μ : ℕ → ℤ} {G : Type*} (sites : G → Finset (Fin n)) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin n) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    (normal : Fin n → Bool)
    (raw : (∀ i, Fin (selectorHighDictionaryRawRadix (normal i))) → ℤ)
    (order : Fin count ≃ (∀ i, Fin (selectorHighDictionaryRawRadix (normal i))))
    (he : P[entry]? = some (selectorHighDictionarySeedScatterBody pFill pRead))
    (hFill : P[pFill]? = some fillBody)
    (hRead : P[pRead]? = some (walshWeightedReadJobBody pOperand))
    (hDepth : d+1 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 7 ≤ lim.word)
    (hFr : fr ≤ lim.space) (hRows : rows+7*count ≤ fr) (hMap : map+count ≤ fr) :
    let capLen := ∑ code, alignedMaskBlockSize sites cap code
    let rank := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    dst+capLen ≤ fr →
    Apart dst capLen rows (7*count) → Apart dst capLen map count →
    (∀ i : Fin count, μ (map+i.val) = ((rank (selectorHighDictionaryRawEncoding sites cap normal (order i))).val : ℤ)) →
    (∀ i : Fin count, |raw (order i)| ≤ lim.word) →
    (∀ (i : Fin count) mem, (∀ z < fr, Outside dst capLen z → mem z = μ z) →
      Meets lim P pOperand (d+2) ((List.range 7).map fun j => mem (rows+7*i.val+j))
        mem fuel (fun ret out => ret = raw (order i) ∧ Kept mem out fr)) →
    Meets lim P entry d [dst,capLen,count,rows,map] μ (selectorHighDictionarySeedScatterTime capLen count fuel)
      (fun ret out => ret = 0 ∧
        (∀ j : Fin capLen, out (dst+j.val) =
          selectorHighDictionaryStageValue sites cap normal raw 0 (rank.symm j)) ∧
        ∀ z < fr, Outside dst capLen z → out z = μ z) := by
  intro capLen rank hDst hSepRows hSepMap hAddress hFit hOperand
  let addr : Fin count ↪ Fin capLen :=
    (order.toEmbedding.trans (selectorHighDictionaryRawEncoding sites cap normal)).trans rank.toEmbedding
  refine (selectorHighDictionarySeedScatter_meets addr (raw ∘ order) he hFill hRead
    hDepth hSpace hSmall hFr hDst hRows hMap hSepRows hSepMap hAddress hFit hOperand).mono le_rfl ?_
  rintro ret out ⟨hRet,hWrite,hPad,hKeep⟩
  refine ⟨hRet,?_,hKeep⟩
  have hOut := selectorHighDictionaryStageZeroTable_of_scatter sites cap normal raw
    (fun j => out (dst+j.val)) ?_ ?_
  · intro j
    rw [selectorHighDictionaryStageValue_zero]
    exact congrFun hOut j
  · intro w
    have hAt := hWrite (order.symm w)
    simpa [addr] using hAt
  · intro j hj
    apply hPad j
    rintro ⟨i,hi⟩
    apply hj
    exact ⟨order i, by simpa [addr] using congrArg rank.symm hi⟩

end APSPResearch

end

/-! ### merged from `SelectorHighDictionarySeedMap` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

theorem selectorHighDictionarySeedMap_meets
    {lim : Limits} {P : Program} {d entry pPack digits map n count : ℕ} {μ : ℕ → ℤ}
    {G : Type*} (sites : G → Finset (Fin n)) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin n) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    (normal : Fin n → Bool)
    (word : Fin count → (∀ i, Fin (selectorHighDictionaryRawRadix (normal i))))
    (he : P[entry]? = some (selectorHighDictionarySeedMapBody pPack))
    (hPack : P[pPack]? = some selectorHighZetaPackDigitsBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hFour : 4 ≤ lim.word)
    (hN : (n : ℤ) ≤ lim.word) (hCap : ((4^n : ℕ) : ℤ) ≤ lim.word)
    (hDigits : digits+n*count ≤ lim.space) (hMap : map+count ≤ lim.space)
    (hSeparate : Apart map count digits (n*count))
    (hRead : ∀ j i, μ (digits+n*j.val+i.val) = (((word j i).val : ℕ) : ℤ)) :
    Meets lim P entry d [digits,map,n,count] μ (selectorHighDictionarySeedMapTime n count)
      (fun ret out => ret = 0 ∧
        (∀ j, out (map+j.val) = ((alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
          (selectorHighDictionaryRawEncoding sites cap normal (word j))).val : ℤ)) ∧
        SameOutside μ out map count) := by
  simp only [selectorHighDictionaryRawEncoding_rank]
  exact selectorHighDictionarySeedMap_baseFour_meets
    (fun j i => (word j i).castLE (selectorHighDictionaryRawRadix_le (normal i)))
    he hPack hDepth hSpace hFour hN hCap hDigits hMap hSeparate hRead

/-- Derive the capped rank map from the digit rows and use it immediately
in the exact padded seed scatter. Scatter ABI plus [digit rows, digits per row]. -/
def selectorHighDictionarySeedMappedBody (pMap pScatter : ℕ) : Stmt :=
  .call pMap [v 5,v 4,v 6,v 2] 7 ;;
  .call pScatter [v 0,v 1,v 2,v 3,v 4] 0

def selectorHighDictionarySeedMappedTime (n capLen count fuel : ℕ) :=
  selectorHighDictionarySeedMapTime n count+selectorHighDictionarySeedScatterTime capLen count fuel+65

set_option maxHeartbeats 1500000 in
theorem selectorHighDictionarySeedMapped_meets
    {lim : Limits} {P : Program} {d entry pMap pPack pScatter pFill pRead pOperand
      dst count rows map digits fr fuel n : ℕ} {μ : ℕ → ℤ}
    {G : Type*} (sites : G → Finset (Fin n)) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin n) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    (normal : Fin n → Bool)
    (raw : (∀ i, Fin (selectorHighDictionaryRawRadix (normal i))) → ℤ)
    (order : Fin count ≃ (∀ i, Fin (selectorHighDictionaryRawRadix (normal i))))
    (he : P[entry]? = some (selectorHighDictionarySeedMappedBody pMap pScatter))
    (hMapCode : P[pMap]? = some (selectorHighDictionarySeedMapBody pPack))
    (hPack : P[pPack]? = some selectorHighZetaPackDigitsBody)
    (hScatter : P[pScatter]? = some (selectorHighDictionarySeedScatterBody pFill pRead))
    (hFill : P[pFill]? = some fillBody)
    (hRead : P[pRead]? = some (walshWeightedReadJobBody pOperand))
    (hDepth : d+2 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 7 ≤ lim.word)
    (hN : (n : ℤ) ≤ lim.word) (hCap : ((4^n : ℕ) : ℤ) ≤ lim.word)
    (hFr : fr ≤ lim.space) (hRows : rows+7*count ≤ fr) (hMap : map+count ≤ fr)
    (hDigits : digits+n*count ≤ fr)
    (hSepDigits : Apart map count digits (n*count))
    (hReadDigits : ∀ j i, μ (digits+n*j.val+i.val) = (((order j i).val : ℕ) : ℤ)) :
    let capLen := ∑ code, alignedMaskBlockSize sites cap code
    let rank := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    dst+capLen ≤ fr →
    Apart dst capLen rows (7*count) → Apart dst capLen map count →
    (∀ i : Fin count, |raw (order i)| ≤ lim.word) →
    (∀ (i : Fin count) mem, (∀ z < fr, Outside dst capLen z → Outside map count z → mem z = μ z) →
      Meets lim P pOperand (d+3) ((List.range 7).map fun j => mem (rows+7*i.val+j))
        mem fuel (fun ret out => ret = raw (order i) ∧ Kept mem out fr)) →
    Meets lim P entry d [dst,capLen,count,rows,map,digits,n] μ
      (selectorHighDictionarySeedMappedTime n capLen count fuel)
      (fun ret out => ret = 0 ∧
        (∀ j : Fin capLen, out (dst+j.val) =
          selectorHighDictionaryStageValue sites cap normal raw 0 (rank.symm j)) ∧
        ∀ z < fr, Outside dst capLen z → Outside map count z → out z = μ z) := by
  intro capLen rank hDst hSepRows hSepMap hFit hOperand
  dsimp [capLen] at *
  have hCapLenW : (capLen : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorHighDictionarySeedMappedBody selectorHighDictionarySeedMappedTime
  refine Ends.callToThen
    (selectorHighDictionarySeedMap_meets (d := d+1) sites cap normal order hMapCode hPack
      (by omega) hSpace (by omega) hN hCap (hDigits.trans hFr) (hMap.trans hFr) hSepDigits hReadDigits)
    ?_ (by light_side [← Nat.cast_sum]) (by omega) (by light_time)
  rintro ret mid ⟨_,hMapReady,hFrameMap⟩
  refine Ends.callTo
    (selectorHighDictionarySeedScatter_canonical_meets (d := d+1) (fuel := fuel) (dst := dst) sites cap normal raw order
      hScatter hFill hRead hDepth hSpace hSmall hFr hRows hMap hDst hSepRows hSepMap
      hMapReady hFit ?_)
    ?_ (by light_side [← Nat.cast_sum]) (by omega) (by light_time)
  · intro i mem hMem
    exact hOperand i mem (fun z hz hd hm => (hMem z hz hd).trans (hFrameMap z hm))
  · rintro done out ⟨hDone,hValue,hFrame⟩
    exact ⟨hDone,hValue,fun z hz hd hm => (hFrame z hz hd).trans (hFrameMap z hm)⟩

end APSPResearch

end

/-! ### merged from `SelectorHighDictionarySeedRaw` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Produce the mixed-radix digit bank, derive its canonical destinations,
and write the padded weighted seed. Uses the raw-rows ABI followed by
[capped destination, capped count, raw count, weighted descriptors, map, row width]. -/
def selectorHighDictionarySeedRawBody (pRows pSeed : ℕ) : Stmt :=
  .call pRows [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10] 17 ;;
  .call pSeed [v 11,v 12,v 13,v 14,v 15,v 10,v 16] 0

set_option maxHeartbeats 1700000 in
theorem selectorHighDictionarySeedRaw_meets
    {lim : Limits} {P : Program} {d entry pRows pSeed pMap pPack pScatter pFill pRead pOperand
      L placesA placesB fr powers bits digits dst records map operandFuel rowsFuel : ℕ}
    {μ : ℕ → ℤ} {G : Type*} (sites : G → Finset (Fin (L+L))) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin (L+L)) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    (firstNormal : Bool)
    (raw : (∀ i, Fin (selectorHighDictionaryRawRadix
      (selectorHighDictionaryHalfNormal L firstNormal i))) → ℤ)
    (he : P[entry]? = some (selectorHighDictionarySeedRawBody pRows pSeed))
    (hSeed : P[pSeed]? = some (selectorHighDictionarySeedMappedBody pMap pScatter))
    (hMapCode : P[pMap]? = some (selectorHighDictionarySeedMapBody pPack))
    (hPack : P[pPack]? = some selectorHighZetaPackDigitsBody)
    (hScatter : P[pScatter]? = some (selectorHighDictionarySeedScatterBody pFill pRead))
    (hFill : P[pFill]? = some fillBody)
    (hRead : P[pRead]? = some (walshWeightedReadJobBody pOperand))
    (hDepth : d+3 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 7 ≤ lim.word)
    (hWidth : ((L+L : ℕ) : ℤ) ≤ lim.word) (hCap : ((4^(L+L) : ℕ) : ℤ) ≤ lim.word)
    (hFr : fr ≤ lim.space) (hRecords : records+7*12^L ≤ fr)
    (hMap : map+12^L ≤ fr) (hDigits : digits+(L+L)*12^L ≤ fr)
    (hSepDigits : Apart map (12^L) digits ((L+L)*12^L)) :
    let ra := selectorHighDictionaryRawRadix firstNormal
    let rb := selectorHighDictionaryRawRadix (!firstNormal)
    let count := 12^L
    let normal := selectorHighDictionaryHalfNormal L firstNormal
    let order := selectorHighDictionaryRawOrder L firstNormal
    let capLen := ∑ code, alignedMaskBlockSize sites cap code
    let rank := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    dst+capLen ≤ fr →
    Apart dst capLen records (7*count) → Apart dst capLen map count →
    Apart dst capLen digits ((L+L)*count) →
    (∀ x ∈ [placesA,placesB,powers,bits,ra^L,rb^L], (x : ℤ) ≤ lim.word) →
    (Meets lim P pRows (d+1) [L,ra^L,rb^L,placesA,placesB,ra,rb,fr,powers,bits,digits] μ rowsFuel
      (fun _ out =>
        (∀ j : Fin count, ∀ i : Fin (L+L), out (digits+(L+L)*j.val+i.val) =
          ((order j i).val : ℤ)) ∧
        ∀ z < fr, Outside digits ((L+L)*count) z → out z = μ z)) →
    (∀ i : Fin count, |raw (order i)| ≤ lim.word) →
    (∀ (i : Fin count) mem,
      (∀ j : Fin count, ∀ a : Fin (L+L), mem (digits+(L+L)*j.val+a.val) =
        ((order j a).val : ℤ)) →
      (∀ z < fr, Outside dst capLen z → Outside map count z →
        Outside digits ((L+L)*count) z → mem z = μ z) →
      Meets lim P pOperand (d+4) ((List.range 7).map fun j => mem (records+7*i.val+j))
        mem operandFuel (fun ret out => ret = raw (order i) ∧ Kept mem out fr)) →
    Meets lim P entry d [L,ra^L,rb^L,placesA,placesB,ra,rb,fr,powers,bits,digits,dst,capLen,count,
      records,map,((L+L : ℕ) : ℤ)] μ
      (rowsFuel+selectorHighDictionarySeedMappedTime (L+L) capLen count operandFuel+115)
      (fun ret out => ret = 0 ∧
        (∀ j : Fin capLen, out (dst+j.val) =
          selectorHighDictionaryStageValue sites cap normal raw 0 (rank.symm j)) ∧
        ∀ z < fr, Outside dst capLen z → Outside map count z →
          Outside digits ((L+L)*count) z → out z = μ z) := by
  intro ra rb count normal order capLen rank hDst hSepRows hSepMap hSepOutDigits hFitArgs hRun hFit hOperand
  dsimp [capLen,count] at *
  have hPA := hFitArgs placesA (by simp)
  have hPB := hFitArgs placesB (by simp)
  have hPow := hFitArgs powers (by simp)
  have hBits := hFitArgs bits (by simp)
  have hA := hFitArgs (ra^L) (by simp)
  have hB := hFitArgs (rb^L) (by simp)
  have hRA : ra ≤ 4 := selectorHighDictionaryRawRadix_le firstNormal
  have hRB : rb ≤ 4 := selectorHighDictionaryRawRadix_le (!firstNormal)
  have hCapLenW : (capLen : ℤ) ≤ lim.word := by dsimp [capLen]; omega
  have hCountW : ((12^L : ℕ) : ℤ) ≤ lim.word := by omega
  have hCountZ : (12 : ℤ)^L ≤ lim.word := by exact_mod_cast hCountW
  have hCountNonneg : 0 ≤ (12 : ℤ)^L := by positivity
  apply Meets.of_body he
  unfold selectorHighDictionarySeedRawBody
  refine Ends.callToThen hRun ?_ (by light_side [← Nat.cast_sum]) (by omega) (by light_time [capLen,count])
  rintro tmp mid ⟨hRows,hKeepRows⟩
  refine Ends.callTo
    (selectorHighDictionarySeedMapped_meets (d := d+1) (fuel := operandFuel)
      sites cap normal raw order hSeed hMapCode hPack hScatter hFill hRead
      hDepth hSpace hSmall hWidth hCap hFr hRecords hMap hDigits hSepDigits hRows
      hDst hSepRows hSepMap hFit ?_)
    ?_ (by light_side [← Nat.cast_sum]) (by omega) (by light_time [capLen,count])
  · intro i mem hKeep
    refine hOperand i mem ?_ (fun z hz hs hm hd => (hKeep z hz hs hm).trans (hKeepRows z hz hd))
    intro j a
    have hLast := Nat.mul_le_mul_left (L+L) (Nat.succ_le_of_lt j.isLt)
    rw [Nat.mul_succ] at hLast
    have hz : digits+(L+L)*j.val+a.val < digits+(L+L)*12^L := by omega
    have hO (loc len : ℕ) (hApart : Apart loc len digits ((L+L)*12^L)) :
        Outside loc len (digits+(L+L)*j.val+a.val) := by
      rcases hApart with hl | hr
      · exact Or.inr (by omega)
      · exact Or.inl (by omega)
    exact (hKeep _ (by omega) (hO _ _ hSepOutDigits) (hO _ _ hSepDigits)).trans (hRows j a)
  · rintro done out ⟨hRet,hSeedValue,hKeep⟩
    exact ⟨hRet,hSeedValue,fun z hz hs hm hd => (hKeep z hz hs hm).trans (hKeepRows z hz hd)⟩

end APSPResearch

end

/-! ### merged from `SelectorHighDictionaryRawDescriptors` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

def selectorHighDictionaryRawNormalPtr (right : Bool) (digits L row : ℕ) :=
  digits+(L+L)*row+(if right then L else 0)

def selectorHighDictionaryRawOppositePtr (right : Bool) (digits L row : ℕ) :=
  digits+(L+L)*row+(if right then 0 else L)

/-- The generated canonical row physically contains the normal and opposite
words needed by the signed-run reader, with the halves swapped on the right. -/
theorem selectorHighDictionaryRawDescriptor_digits {L : ℕ}
    (right : Bool) (μ : ℕ → ℤ) (digits : ℕ)
    (hRows : ∀ j : Fin (12^L), ∀ i : Fin (L+L), μ (digits+(L+L)*j.val+i.val) =
      ((selectorHighDictionaryRawOrder L (!right) j i).val : ℤ))
    (j : Fin (12^L)) (i : Fin L) :
    let w := selectorHighDictionaryPhysicalRawWord right (selectorHighDictionaryRawOrder L (!right) j)
    μ (selectorHighDictionaryRawNormalPtr right digits L j.val+i.val) = ((w.1 i).val : ℤ) ∧
      μ (selectorHighDictionaryRawOppositePtr right digits L j.val+i.val) = ((w.2 i).val : ℤ) := by
  cases right
  · let raw := selectorHighDictionaryRawOrder L true j
    let w := selectorHighDictionaryHalfWordEquiv L true raw
    have ha := rawHalfWord_first_val true w i
    have hb := rawHalfWord_second_val true w i
    dsimp only [w] at ha hb
    rw [Equiv.symm_apply_apply] at ha hb
    constructor
    · simpa [selectorHighDictionaryRawNormalPtr,selectorHighDictionaryPhysicalRawWord,w,raw,Bool.not] using
        (hRows j (finSumFinEquiv (.inl i))).trans (congrArg (fun z : ℕ => (z : ℤ)) ha)
    · simpa [selectorHighDictionaryRawOppositePtr,selectorHighDictionaryPhysicalRawWord,w,raw,Bool.not,
        Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
        (hRows j (finSumFinEquiv (.inr i))).trans (congrArg (fun z : ℕ => (z : ℤ)) hb)
  · let raw := selectorHighDictionaryRawOrder L false j
    let w := selectorHighDictionaryHalfWordEquiv L false raw
    have ha := rawHalfWord_first_val false w i
    have hb := rawHalfWord_second_val false w i
    dsimp only [w] at ha hb
    rw [Equiv.symm_apply_apply] at ha hb
    constructor
    · simpa [selectorHighDictionaryRawNormalPtr,selectorHighDictionaryPhysicalRawWord,w,raw,Bool.not,
        Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
        (hRows j (finSumFinEquiv (.inr i))).trans (congrArg (fun z : ℕ => (z : ℤ)) hb)
    · simpa [selectorHighDictionaryRawOppositePtr,selectorHighDictionaryPhysicalRawWord,w,raw,Bool.not] using
        (hRows j (finSumFinEquiv (.inl i))).trans (congrArg (fun z : ℕ => (z : ℤ)) ha)

/-- Write all signed-run descriptors by taking the two pointers directly
from each contiguous raw row. ABI [rows, digit bank, half length, count,
right bit, signed run, binary powers, physical lookup context]. -/
def selectorHighDictionaryRawDescriptorsBody (pRecord : ℕ) : Stmt :=
  .for 8 (v 3)
    (.set 9 (v 1 +' (v 2 +' v 2) *' v 8) ;;
      .call pRecord [v 0 +' k 7 *' v 8,
        v 9 +' v 4 *' v 2,v 9 +' (k 1 -' v 4) *' v 2,
        v 2,v 4,v 5,v 6,v 7] 10) ;;
  .set 0 (k 0)

def selectorHighDictionaryRawDescriptorsTime (count : ℕ) :=
  count*(selectorHighOperandRecordTime+95)+25

set_option maxHeartbeats 1600000 in
theorem selectorHighDictionaryRawDescriptors_meets
    {lim : Limits} {P : Program} {d entry pRecord rows digits L count powers ctx : ℕ}
    {μ : ℕ → ℤ} (right : Bool) (run : ℤ)
    (he : P[entry]? = some (selectorHighDictionaryRawDescriptorsBody pRecord))
    (hRecord : P[pRecord]? = some selectorHighOperandRecordBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 7 ≤ lim.word)
    (hRows : rows+7*count ≤ lim.space) (hDigits : digits+(L+L)*count ≤ lim.space)
    (hL : ((L+L : ℕ) : ℤ) ≤ lim.word) (hRun : |run| ≤ lim.word)
    (hPowers : powers ≤ lim.space) (hCtx : ctx ≤ lim.space) :
    Meets lim P entry d [rows,digits,L,count,walshLocatorBitWord right,run,powers,ctx] μ
      (selectorHighDictionaryRawDescriptorsTime count)
      (fun ret out => ret = 0 ∧
        (∀ i < count, Seg out (rows+7*i)
          (walshWeightedReadWords (selectorHighDictionaryRawNormalPtr right digits L i)
            (selectorHighDictionaryRawOppositePtr right digits L i) L right run powers ctx)) ∧
        SameOutside μ out rows (7*count)) := by
  let val (i : ℕ) := walshWeightedReadWords (selectorHighDictionaryRawNormalPtr right digits L i)
    (selectorHighDictionaryRawOppositePtr right digits L i) L right run powers ctx
  let inv (seen : ℕ) (mem : ℕ → ℤ) :=
    (∀ i < seen, Seg mem (rows+7*i) (val i)) ∧ SameOutside μ mem rows (7*count)
  have hCountW : (count : ℤ) ≤ lim.word := by omega
  have hRunW := abs_le.mp hRun
  have hBit : |walshLocatorBitWord right| ≤ lim.word := by
    cases right <;> simp [walshLocatorBitWord] <;> omega
  have hBitW := abs_le.mp hBit
  apply Meets.of_body he
  unfold selectorHighDictionaryRawDescriptorsBody selectorHighDictionaryRawDescriptorsTime
  refine Ends.next (count*(selectorHighOperandRecordTime+95)+12)
    (Ends.forScratch [9,10] inv count (selectorHighOperandRecordTime+85)
      ⟨by simp,fun _ _ => rfl⟩ ?_ ?_ ?_ (by simp) (by simp) hCountW ?_) ?_
  · intro j loc mem hj invJ
    let base := digits+(L+L)*j
    have hDigitEnd := Nat.mul_le_mul_left (L+L) (Nat.succ_le_of_lt hj)
    rw [Nat.mul_succ] at hDigitEnd
    have hProductW : (((L+L)*j : ℕ) : ℤ) ≤ lim.word := by omega
    have hProductZ : ((L : ℤ)+L)*j ≤ lim.word := by exact_mod_cast hProductW
    have hProductNonneg : 0 ≤ ((L : ℤ)+L)*j := by positivity
    have hBaseW : (base : ℤ) ≤ lim.word := by unfold base; omega
    have hBaseZ : (digits : ℤ)+((L : ℤ)+L)*j ≤ lim.word := by exact_mod_cast hBaseW
    have hEndW : (base : ℤ)+L ≤ lim.word := by unfold base; omega
    have hEndZ : (digits : ℤ)+((L : ℤ)+L)*j+L ≤ lim.word := by
      exact_mod_cast (show ((digits+(L+L)*j+L : ℕ) : ℤ) ≤ lim.word by omega)
    light_set (base : ℤ) using base,Nat.cast_add,Nat.cast_mul
    have hWord : ∀ x ∈ val j, |x| ≤ lim.word := by
      unfold val walshWeightedReadWords selectorHighDictionaryRawNormalPtr selectorHighDictionaryRawOppositePtr
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [abs_of_nonneg (Int.natCast_nonneg _)]
        cases right
        · exact hBaseW
        · change ((base+L : ℕ) : ℤ) ≤ lim.word
          exact_mod_cast hEndW
      · rw [abs_of_nonneg (Int.natCast_nonneg _)]
        cases right
        · change ((base+L : ℕ) : ℤ) ≤ lim.word
          exact_mod_cast hEndW
        · exact hBaseW
      · simp; omega
      · exact hBit
      · exact hRun
      · simp; omega
      · simp; omega
    refine Ends.callTo (selectorHighOperandRecord_meets (d := d+1) right run hRecord
      (show rows+7*j+7 ≤ lim.space by omega) hSpace hWord) ?_ ?_ hDepth (by light_time)
    · rintro ret out ⟨hSeg,hFrame⟩
      refine ⟨?_,fun z hz => (hFrame z (by unfold Outside at *; omega)).trans (invJ.2 z hz)⟩
      intro i hi
      by_cases h : i = j
      · subst i
        exact hSeg
      · have hEarlier : i < j := by omega
        apply (invJ.1 i hEarlier).congr
        intro k hk
        have hLen : (val i).length = 7 := rfl
        rw [hLen] at hk
        exact hFrame _ (Or.inl (by omega))
    · cases right <;>
        light_side [val,base,walshWeightedReadWords,walshLocatorBitWord,
          selectorHighDictionaryRawNormalPtr,selectorHighDictionaryRawOppositePtr,
          Nat.cast_add,Nat.cast_mul]
  · intro _ _ h
    exact Ends.setTo 0 ⟨rfl,h.1,h.2⟩ (by light_side) (by light_time)
  · intros
    light_side
  · light_time
  · light_time

end APSPResearch

end

/-! ### merged from `SelectorHighDictionarySeedPreparedRecords` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- The raw-seed entry ABI followed by the orientation bit, signed run, and
physical context. The descriptor tape is generated before the digit bank:
this pass computes its pointers without inspecting their targets. -/
def selectorHighDictionarySeedPreparedRecordsBody (pDesc pSeedRaw : ℕ) : Stmt :=
  .call pDesc [v 14,v 10,v 0,v 13,v 17,v 18,v 8,v 19] 20 ;;
  .call pSeedRaw [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,
    v 11,v 12,v 13,v 14,v 15,v 16] 0

set_option maxHeartbeats 1200000 in
theorem selectorHighDictionarySeedPreparedRecords_meets
    {lim : Limits} {P : Program} {d entry pDesc pSeedRaw pRecord
      L a b placesA placesB ra rb fr powers bits digits dst capLen count records map ctx fuel : ℕ}
    {μ : ℕ → ℤ} {post : ℤ → (ℕ → ℤ) → Prop} (right : Bool) (run : ℤ)
    (hEntry : P[entry]? = some (selectorHighDictionarySeedPreparedRecordsBody pDesc pSeedRaw))
    (hDesc : P[pDesc]? = some (selectorHighDictionaryRawDescriptorsBody pRecord))
    (hRecord : P[pRecord]? = some selectorHighOperandRecordBody)
    (hDepth : d+1 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSmall : 7 ≤ lim.word) (hRecords : records+7*count ≤ lim.space)
    (hDigits : digits+(L+L)*count ≤ lim.space)
    (hWidth : ((L+L : ℕ) : ℤ) ≤ lim.word) (hRun : |run| ≤ lim.word)
    (hPowers : powers ≤ lim.space) (hCtx : ctx ≤ lim.space)
    (hFit : ∀ x ∈ [a,b,placesA,placesB,ra,rb,fr,bits,dst,capLen,map], (x : ℤ) ≤ lim.word)
    (hSeed : ∀ mem,
      (∀ i < count, Seg mem (records+7*i)
        (walshWeightedReadWords (selectorHighDictionaryRawNormalPtr right digits L i)
          (selectorHighDictionaryRawOppositePtr right digits L i) L right run powers ctx)) →
      SameOutside μ mem records (7*count) →
      Meets lim P pSeedRaw (d+1) [L,a,b,placesA,placesB,ra,rb,fr,powers,bits,digits,
        dst,capLen,count,records,map,((L+L : ℕ) : ℤ)] mem fuel post) :
    Meets lim P entry d [L,a,b,placesA,placesB,ra,rb,fr,powers,bits,digits,dst,capLen,
      count,records,map,((L+L : ℕ) : ℤ),walshLocatorBitWord right,run,ctx] μ
      (selectorHighDictionaryRawDescriptorsTime count+fuel+125) post := by
  have ha := hFit a (by simp)
  have hb := hFit b (by simp)
  have hpa := hFit placesA (by simp)
  have hpb := hFit placesB (by simp)
  have hra := hFit ra (by simp)
  have hrb := hFit rb (by simp)
  have hfr := hFit fr (by simp)
  have hbits := hFit bits (by simp)
  have hdst := hFit dst (by simp)
  have hcap := hFit capLen (by simp)
  have hmap := hFit map (by simp)
  have hCount : (count : ℤ) ≤ lim.word := by omega
  have hRows : (records : ℤ) ≤ lim.word := by omega
  have hDig : (digits : ℤ) ≤ lim.word := by omega
  have hPow : (powers : ℤ) ≤ lim.word := by omega
  have hContext : (ctx : ℤ) ≤ lim.word := by omega
  have hRunFit := abs_le.mp hRun
  apply Meets.of_body hEntry
  unfold selectorHighDictionarySeedPreparedRecordsBody
  refine Ends.callToThen (selectorHighDictionaryRawDescriptors_meets (d := d+1)
    right run hDesc hRecord hDepth hSpace hSmall hRecords hDigits hWidth hRun hPowers hCtx)
    ?_ (by cases right <;> light_side [walshLocatorBitWord]) (by omega) (by light_time)
  rintro _ mem ⟨_,hLoaded,hFrame⟩
  refine Ends.callTo (hSeed mem hLoaded hFrame) ?_ (by light_side) (by omega) (by light_time)
  exact fun _ _ h => h

end APSPResearch

end

/-! ### merged from `SelectorHighDictionarySeedPowered` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light
open Classical

/-- Seed ABI including descriptor controls, followed by the shared binary power length. -/
def selectorHighDictionarySeedPoweredBody (pPowers pPrepared : ℕ) : Stmt :=
  .call pPowers [v 3,v 4,v 8,v 0,v 20,v 5,v 6] 21 ;;
  .call pPrepared [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,
    v 11,v 12,v 13,v 14,v 15,v 16,v 17,v 18,v 19] 0

set_option maxHeartbeats 1200000 in
theorem selectorHighDictionarySeedPowered_meets
    {lim : Limits} {P : Program} {d entry pPowers pPrepared pPow
      L a b placesA placesB ra rb fr powers bits digits dst capLen count records map ctx fuel binLen : ℕ}
    {μ : ℕ → ℤ} {post : ℤ → (ℕ → ℤ) → Prop} (right : Bool) (run : ℤ)
    (hEntry : P[entry]? = some (selectorHighDictionarySeedPoweredBody pPowers pPrepared))
    (hPowEntry : P[pPowers]? = some (selectorHighDictionaryRawPowersBody pPow))
    (hPow : P[pPow]? = some powTableBody)
    (hDepth : d+1 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSmall : 4 ≤ lim.word) (hRun : |run| ≤ lim.word)
    (hra : 0 < ra) (hrb : 0 < rb) (hra' : ra ≤ 4) (hrb' : rb ≤ 4)
    (hA : placesA+L ≤ placesB) (hB : placesB+L ≤ powers)
    (hP : powers+binLen ≤ lim.space)
    (hFitA : ((ra^L : ℕ) : ℤ) ≤ lim.word) (hFitB : ((rb^L : ℕ) : ℤ) ≤ lim.word)
    (hFitP : ((2^binLen : ℕ) : ℤ) ≤ lim.word)
    (hFit : ∀ x ∈ [L+L,a,b,fr,bits,digits,dst,capLen,count,records,map,ctx],
      (x : ℤ) ≤ lim.word)
    (hSeed : ∀ mem, Seg mem placesA (powList ra L) → Seg mem placesB (powList rb L) →
      Seg mem powers (powList 2 binLen) →
      (∀ z, Outside placesA L z → Outside placesB L z → Outside powers binLen z → mem z = μ z) →
      Meets lim P pPrepared (d+1) [L,a,b,placesA,placesB,ra,rb,fr,powers,bits,digits,
        dst,capLen,count,records,map,((L+L : ℕ) : ℤ),walshLocatorBitWord right,run,ctx] mem fuel post) :
    Meets lim P entry d [L,a,b,placesA,placesB,ra,rb,fr,powers,bits,digits,dst,capLen,count,
      records,map,((L+L : ℕ) : ℤ),walshLocatorBitWord right,run,ctx,binLen] μ
      (selectorHighDictionaryRawPowersTime L binLen+fuel+160) post := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at hFit
  obtain ⟨hLL,hfa,hfb,hfr,hbits,hdigits,hdst,hcap,hcount,hrecords,hmap,hctx⟩ := hFit
  have hRunFit := abs_le.mp hRun
  apply Meets.of_body hEntry
  unfold selectorHighDictionarySeedPoweredBody
  refine Ends.callToThen (selectorHighDictionaryRawPowers_meets (d := d+1)
    hPowEntry hPow hDepth hSpace hSmall hra hrb hra' hrb' hA hB hP hFitA hFitB hFitP)
    ?_ (by light_side) (by omega) (by light_time)
  rintro _ mem ⟨hpA,hpB,hpP,hFrame⟩
  refine Ends.callTo (hSeed mem hpA hpB hpP hFrame) ?_
    (by cases right <;> light_side [walshLocatorBitWord]) (by omega) (by light_time)
  exact fun _ _ h => h


set_option maxHeartbeats 1800000 in
theorem selectorHighDictionarySeedPhysicalReader_meets
    {lim : Limits} {P : Program}
    {d entry pCount pGood pRead pRelay digits powers ctx fr M k binLen goodFuel relayFuel : ℕ}
    {μ : ℕ → ℤ} (right : Bool) (run : ℤ)
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (band : WalshBandTransform ℤ M k)
    (j : Fin (12^(M+k)))
    (he : P[entry]? = some (walshGlobalOperandBody pCount pGood pRead))
    (hCount : P[pCount]? = some walshRawCountBody)
    (hReadCode : P[pRead]? = some (walshPhysicalOperandRelayBody pRelay))
    (hDepth : d+1 < lim.depth)
    (hRows : ∀ (a : Fin (12^(M+k))) (i : Fin ((M+k)+(M+k))),
      μ (digits+((M+k)+(M+k))*a.val+i.val) =
      (((selectorHighDictionaryRawOrder (M+k) (!right) a) i).val : ℤ))
    (hRegion : digits+((M+k)+(M+k))*12^(M+k) ≤ lim.space)
    (hPow : Seg μ powers (powList 2 binLen))
    (hLen : M+k < binLen) (hPowRegion : powers+binLen ≤ fr)
    (hFr : fr ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSmall : 30 ≤ lim.word) (hCtx : ctx+30 ≤ lim.space) (hRun : |run| ≤ lim.word)
    (hWeight : (2 : ℤ)^(M+k) ≤ lim.word) :
    let normalPtr := selectorHighDictionaryRawNormalPtr right digits (M+k) j.val
    let oppositePtr := selectorHighDictionaryRawOppositePtr right digits (M+k) j.val
    let w := selectorHighDictionaryPhysicalRawWord right
      (selectorHighDictionaryRawOrder (M+k) (!right) j)
    (walshGlobalGood good w.1 →
      |(2 : ℤ)^(alignedNormalRare w.1).card *
        walshGlobalRead right good Γ Ξ band w.1 w.2| ≤ lim.word) →
    Meets lim P pGood (d+1) [normalPtr,((M+k : ℕ) : ℤ),ctx] μ goodFuel
      (fun ret out => ret = (if walshGlobalGood good w.1 then 1 else 0) ∧ out = μ) →
    (walshGlobalGood good w.1 → Meets lim P pRelay (d+2)
      (walshPhysicalOperandRelayArgs normalPtr oppositePtr right (fun i => μ (ctx+i)))
      μ relayFuel (fun ret out => ret = walshGlobalRead right good Γ Ξ band w.1 w.2 ∧
        Kept μ out fr)) →
    Meets lim P entry d (walshWeightedReadWords normalPtr oppositePtr (M+k) right run powers ctx) μ
      (2*walshRawCountTime (M+k)+goodFuel+walshPhysicalOperandRelayTime relayFuel+150)
      (fun ret out => ret = walshGlobalOperand right good Γ Ξ band run w.1 w.2 ∧
        Kept μ out fr) := by
  intro normalPtr oppositePtr w hOutput hGood hRelay
  have hCell (i : Fin (M+k)) :=
    selectorHighDictionaryRawDescriptor_digits right μ digits hRows j i
  have hEnd := Nat.mul_le_mul_left ((M+k)+(M+k)) (Nat.succ_le_of_lt j.isLt)
  rw [Nat.mul_succ] at hEnd
  have hN : normalPtr+(M+k) ≤ lim.space := by
    dsimp [normalPtr,selectorHighDictionaryRawNormalPtr]
    cases right <;> simp <;> omega
  have hO : oppositePtr+(M+k) ≤ lim.space := by
    dsimp [oppositePtr,selectorHighDictionaryRawOppositePtr]
    cases right <;> simp <;> omega
  exact walshPhysicalWeightedOperand_meets right run good Γ Ξ band w.1 w.2
    he hCount hReadCode hDepth (fun i => (hCell i).1) (fun i => (hCell i).2)
    hN hO (fun i hi => by
      exact_mod_cast selectorHighDictionaryRawPowers_read hPow i (hi.trans_lt hLen))
    (by omega) hFr hSpace hSmall hCtx hRun hWeight hOutput hGood hRelay

end APSPResearch

end

/-! ### merged from `SelectorHighDictionarySeedLoadedReader` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Classical

set_option maxHeartbeats 1800000 in
/-- Run the concrete shared good-mask catalog directly on one generated raw
row, then run the physical read through the same authenticated context. -/
theorem selectorHighDictionarySeedLoadedReader_meets
    {lim : Limits} {P : Program}
    {d entry pCount pGood pRead pLookup pMask pKey pFind pSearch pStep
      digits powers ctx fr M k binLen maskCtx levels count keys maskPowers payload readFuel : ℕ}
    {μ : ℕ → ℤ} (right : Bool) (run : ℤ)
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (band : WalshBandTransform ℤ M k)
    (j : Fin (12^(M+k)))
    (he : P[entry]? = some (walshGlobalOperandBody pCount pGood pRead))
    (hCount : P[pCount]? = some walshRawCountBody)
    (hReadCode : P[pRead]? = some (walshLocatorPhysicalContextBody pLookup))
    (hGuard : P[pGood]? = some (walshLocatorGoodGuardBody pMask))
    (hMask : P[pMask]? = some (walshGlobalGoodCatalogBody pKey pFind))
    (hKey : P[pKey]? = some walshPrivateMaskKeyBody)
    (hFind : P[pFind]? = some (selectorMaskCatalogFindBody pSearch))
    (hSearch : P[pSearch]? = some (selectorMaskLookupBody pStep))
    (hStep : P[pStep]? = some selectorMaskLookupStepBody)
    (hDepth : d+4 < lim.depth)
    (hRows : ∀ (a : Fin (12^(M+k))) (i : Fin ((M+k)+(M+k))),
      μ (digits+((M+k)+(M+k))*a.val+i.val) =
        ((selectorHighDictionaryRawOrder (M+k) (!right) a i).val : ℤ))
    (hRegion : digits+((M+k)+(M+k))*12^(M+k) ≤ lim.space)
    (hPow : Seg μ powers (powList 2 binLen))
    (hLen : M+k < binLen) (hPowRegion : powers+binLen ≤ fr)
    (hFr : fr ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSmall : 43 ≤ lim.word) (hCtx : ctx+43 ≤ lim.space) (hRun : |run| ≤ lim.word)
    (hWeight : ((2^(M+k) : ℕ) : ℤ) ≤ lim.word)
    (hMaskCtx : μ (ctx+2) = (maskCtx : ℤ)) (hCatalog : maskCtx+5 ≤ lim.space)
    (hC0 : μ maskCtx = (levels : ℤ)) (hC1 : μ (maskCtx+1) = (count : ℤ))
    (hC2 : μ (maskCtx+2) = (keys : ℤ)) (hC3 : μ (maskCtx+3) = (maskPowers : ℤ))
    (hC4 : μ (maskCtx+4) = (payload : ℤ))
    (hMono : ∀ i j, i ≤ j → j < count → μ (keys+i) ≤ μ (keys+j))
    (hLevels : count < 2^levels) (hLevelFit : (levels : ℤ) ≤ lim.word)
    (hFit : (count+2^levels : ℕ) ≤ lim.word)
    (hKeys : keys+count ≤ lim.space) (hPay : payload+count ≤ lim.space)
    (hPowers : maskPowers+levels ≤ lim.space)
    (hCatalogPow : ∀ i < levels, μ (maskPowers+i) = ((2^i : ℕ) : ℤ))
    (hKeysFit : ∀ i < count, |μ (keys+i)| ≤ lim.word)
    (hPayload : ∀ i < count, |μ (payload+i)| ≤ lim.word)
    (hSound : ∀ i < count, ∃ Q : ↥good,
      μ (keys+i) = selectorFiniteMaskKey Q.val.val ∧
      μ (payload+i) = ((selectorPhysicalGoodRank good Q).val : ℤ)+1)
    (hComplete : ∀ Q : ↥good, ∃ i < count, μ (keys+i) = selectorFiniteMaskKey Q.val.val) :
    let normalPtr := selectorHighDictionaryRawNormalPtr right digits (M+k) j.val
    let oppositePtr := selectorHighDictionaryRawOppositePtr right digits (M+k) j.val
    let w := selectorHighDictionaryPhysicalRawWord right
      (selectorHighDictionaryRawOrder (M+k) (!right) j)
    (walshGlobalGood good w.1 →
      |(2 : ℤ)^(alignedNormalRare w.1).card *
        walshGlobalRead right good Γ Ξ band w.1 w.2| ≤ lim.word) →
    (walshGlobalGood good w.1 → Meets lim P pLookup (d+2)
      (walshLocatorPhysicalContextArgs normalPtr oppositePtr right (fun i => μ (ctx+i)))
      μ readFuel (fun ret out => ret = walshGlobalRead right good Γ Ξ band w.1 w.2 ∧
        Kept μ out fr)) →
    Meets lim P entry d (walshWeightedReadWords normalPtr oppositePtr (M+k) right run powers ctx) μ
      (2*walshRawCountTime (M+k)+(45*(M+k)+70*levels+130+25)+(readFuel+225)+150)
      (fun ret out => ret = walshGlobalOperand right good Γ Ξ band run w.1 w.2 ∧
        Kept μ out fr) := by
  intro normalPtr oppositePtr w hOutput hLookup
  have hCell (i : Fin (M+k)) :=
    selectorHighDictionaryRawDescriptor_digits right μ digits hRows j i
  have hEnd := Nat.mul_le_mul_left ((M+k)+(M+k)) (Nat.succ_le_of_lt j.isLt)
  rw [Nat.mul_succ] at hEnd
  have hN : normalPtr+(M+k) ≤ lim.space := by
    dsimp [normalPtr,selectorHighDictionaryRawNormalPtr]
    cases right <;> simp <;> omega
  have hO : oppositePtr+(M+k) ≤ lim.space := by
    dsimp [oppositePtr,selectorHighDictionaryRawOppositePtr]
    cases right <;> simp <;> omega
  have hMaskRun := walshPhysicalMaskCatalog_meets (d := d+2) w.1 good
    hMask hKey hFind hSearch hStep (by omega) (fun i => (hCell i).1) hN hCatalog hSpace
    (by omega) hWeight hC0 hC1 hC2 hC3 hC4 hMono hLevels hLevelFit hFit hKeys hPay
    hPowers hCatalogPow hKeysFit hPayload hSound hComplete
  exact walshLocatorGuardedWeightedOperand_meets right run good Γ Ξ band w.1 w.2
    he hCount hReadCode hGuard (by omega) hMaskCtx (fun i => (hCell i).1) (fun i => (hCell i).2)
    hN hO (fun i hi => by
      exact_mod_cast selectorHighDictionaryRawPowers_read hPow i (hi.trans_lt hLen))
    (by omega) hFr hSpace hSmall hCtx hRun (by exact_mod_cast hWeight)
    hOutput hMaskRun hLookup


/-- A scatter worker loads exactly the descriptor passed to the checked
physical reader, even after earlier seed entries have been written. -/
theorem selectorHighDictionarySeedReaderArgs_eq {μ mem : ℕ → ℤ}
    {records digits L count fr dst len map : ℕ} (right : Bool) (run : ℤ)
    {powers ctx : ℕ} (i : Fin count)
    (hRecords : records+7*count ≤ fr)
    (hDst : Apart dst len records (7*count))
    (hMap : Apart map count records (7*count))
    (hFrame : ∀ z < fr, records ≤ z → z < records+7*count →
      Outside dst len z → Outside map count z → mem z = μ z)
    (hSeg : Seg μ (records+7*i.val)
      (walshWeightedReadWords (selectorHighDictionaryRawNormalPtr right digits L i.val)
        (selectorHighDictionaryRawOppositePtr right digits L i.val) L right run powers ctx)) :
    (List.range 7).map (fun j => mem (records+7*i.val+j)) =
      walshWeightedReadWords (selectorHighDictionaryRawNormalPtr right digits L i.val)
        (selectorHighDictionaryRawOppositePtr right digits L i.val) L right run powers ctx := by
  apply List.ext_getElem
  · simp [walshWeightedReadWords]
  intro j hj hj'
  have hEnd : records+7*i.val+j < records+7*count := by
    have hi := i.isLt
    simp [walshWeightedReadWords] at hj'
    omega
  have hFrame' (p w : ℕ) (ha : Apart p w records (7*count)) :
      Outside p w (records+7*i.val+j) := by
    rcases ha with hl | hr
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)
  rw [List.getElem_map,List.getElem_range]
  exact (hFrame _ (by omega) (by omega) hEnd (hFrame' _ _ hDst) (hFrame' _ _ hMap)).trans (hSeg.get hj')


/-- Adapt the checked concrete physical band lookup to the seed reader's
loaded context, injecting the two live raw-row pointers. -/
theorem selectorHighDictionarySeedLookup_fromContext
    {lim : Limits} {P : Program} {d entry fuel : ℕ} {μ : ℕ → ℤ}
    {post : ℤ → (ℕ → ℤ) → Prop}
    {ctx normalPtr oppositePtr M k maskCtx gamma xi band bandWidth route arena side blocks block
      bands stride lookupCtx routeCtx shiftTableL shiftTableR powers leftTable rightTable shiftL
      shiftR routeFr decodePowers bits : ℕ} {right : Bool}
    (hContext : ∀ i < 43, i ≠ 0 → i ≠ 25 → i ≠ 4 → i ≠ 26 → i ≠ 31 →
      μ (ctx+i) = frame
        (walshLocatorPhysicalArgs normalPtr oppositePtr M k maskCtx gamma xi band
          bandWidth route arena side blocks block bands stride lookupCtx routeCtx shiftTableL
          shiftTableR powers leftTable rightTable shiftL shiftR routeFr decodePowers bits right) i)
    (hConcrete : Meets lim P entry d
      (walshLocatorPhysicalArgs normalPtr oppositePtr M k maskCtx gamma xi band
        bandWidth route arena side blocks block bands stride lookupCtx routeCtx shiftTableL
        shiftTableR powers leftTable rightTable shiftL shiftR routeFr decodePowers bits right)
      μ fuel post) :
    Meets lim P entry d
      (walshLocatorPhysicalContextArgs normalPtr oppositePtr right (fun i => μ (ctx+i)))
      μ fuel post := by
  rw [walshLocatorPhysicalContextArgs_eq normalPtr oppositePtr right _ _
    rfl rfl rfl rfl rfl rfl hContext]
  exact hConcrete

/-- Reuse the regional cap reader on the high dictionary's generated
raw rows. The same materialized descriptor is consumed by the seed worker. -/
theorem selectorHighDictionarySeedRegionalReader_meets
    {lim : Limits} {P : Program}
    {d entry pCaps pCap pCount pRead digits powers ctx fr M k count rows tick : ℕ}
    {μ : ℕ → ℤ} {Region : Type*}
    (right : Bool) (run : ℤ) (maskFamily : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2)) (band : WalshBandTransform ℤ M k)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k)))
    (capN capO : Region → ℕ) (index : Fin count ≃ ↥regions) (mask : Fin count → ℕ)
    (j : Fin (12^(M+k)))
    (he : P[entry]? = some (selectorLowRegionalCroppedOperandBody pCaps pRead))
    (hCaps : P[pCaps]? = some (selectorLowRegionalCapsBody pCap))
    (hCap : P[pCap]? = some (walshRegionalCapBody pCount))
    (hCount : P[pCount]? = some walshRegionalCountBody)
    (hDepth : d+2 < lim.depth)
    (hDigits : digits+((M+k)+(M+k))*12^(M+k) ≤ lim.space)
    (hRaw : ∀ (a : Fin (12^(M+k))) (i : Fin ((M+k)+(M+k))),
      μ (digits+((M+k)+(M+k))*a.val+i.val) =
        ((selectorHighDictionaryRawOrder (M+k) (!right) a i).val : ℤ))
    (hRows : rows+3*count ≤ lim.space) (hCtx : ctx+45 ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFortyFour : (44 : ℤ) ≤ lim.word)
    (hCountField : μ (ctx+43) = (count : ℤ)) (hRowsField : μ (ctx+44) = (rows : ℤ))
    (hMask : ∀ r, mask r+(M+k) ≤ lim.space)
    (hMaskData : ∀ (r : Fin count) (i : Fin (M+k)),
      μ (mask r+i.val) = walshLocatorBitWord (decide (i ∈ sites (index r).val)))
    (hRowsData : ∀ r : Fin count, Seg μ (rows+3*r.val) [mask r,capN (index r).val,capO (index r).val])
    (hCapN : ∀ r : Fin count, (capN (index r).val : ℤ) ≤ lim.word)
    (hCapO : ∀ r : Fin count, (capO (index r).val : ℤ) ≤ lim.word) :
    let normalPtr := selectorHighDictionaryRawNormalPtr right digits (M+k) j.val
    let oppositePtr := selectorHighDictionaryRawOppositePtr right digits (M+k) j.val
    let w := selectorHighDictionaryPhysicalRawWord right
      (selectorHighDictionaryRawOrder (M+k) (!right) j)
    let args := walshWeightedReadWords normalPtr oppositePtr (M+k) right run powers ctx
    (Meets lim P pRead (d+1) args μ tick (fun ret out =>
      ret = walshGlobalOperand right maskFamily Γ Ξ band run w.1 w.2 ∧ Kept μ out fr)) →
    Meets lim P entry d args μ (selectorLowRegionalCroppedOperandTime count (M+k) tick)
      (fun ret out => ret = walshRegionalCrop regions sites capN capO
        (fun u => walshGlobalOperand right maskFamily Γ Ξ band run u.1 u.2) w ∧ Kept μ out fr) := by
  intro normalPtr oppositePtr w args hRead
  have hCell (i : Fin (M+k)) :=
    selectorHighDictionaryRawDescriptor_digits right μ digits hRaw j i
  have hEnd := Nat.mul_le_mul_left ((M+k)+(M+k)) (Nat.succ_le_of_lt j.isLt)
  rw [Nat.mul_succ] at hEnd
  have hN : normalPtr+(M+k) ≤ lim.space := by
    dsimp [normalPtr,selectorHighDictionaryRawNormalPtr]
    cases right <;> simp <;> omega
  have hO : oppositePtr+(M+k) ≤ lim.space := by
    dsimp [oppositePtr,selectorHighDictionaryRawOppositePtr]
    cases right <;> simp <;> omega
  exact selectorLowRegionalCroppedOperand_meets right run maskFamily Γ Ξ band w.1 w.2
    regions sites capN capO index mask he hCaps hCap hCount hDepth hN hO hRows hCtx
    hSpace hFortyFour hCountField hRowsField (fun i => (hCell i).1) (fun i => (hCell i).2)
    hMask hMaskData hRowsData hCapN hCapO hRead

/-- The seed scatter may change its work arrays before a regional read.
The preserved backing spans recover the cap descriptors in that state. -/
theorem selectorHighDictionarySeedRegionalReader_fromBacking_meets
    {lim : Limits} {P : Program}
    {d entry pCaps pCap pCount pRead digits powers ctx fr M k count rows tick : ℕ}
    {μ mem : ℕ → ℤ} {Region : Type*}
    (right : Bool) (run : ℤ) (maskFamily : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2)) (band : WalshBandTransform ℤ M k)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k)))
    (capN capO : Region → ℕ) (index : Fin count ≃ ↥regions) (mask : Fin count → ℕ)
    (j : Fin (12^(M+k)))
    (he : P[entry]? = some (selectorLowRegionalCroppedOperandBody pCaps pRead))
    (hCaps : P[pCaps]? = some (selectorLowRegionalCapsBody pCap))
    (hCap : P[pCap]? = some (walshRegionalCapBody pCount))
    (hCount : P[pCount]? = some walshRegionalCountBody)
    (hDepth : d+2 < lim.depth)
    (hDigits : digits+((M+k)+(M+k))*12^(M+k) ≤ lim.space)
    (hRaw : ∀ (a : Fin (12^(M+k))) (i : Fin ((M+k)+(M+k))),
      mem (digits+((M+k)+(M+k))*a.val+i.val) =
        ((selectorHighDictionaryRawOrder (M+k) (!right) a i).val : ℤ))
    (hRows : rows+3*count ≤ lim.space) (hCtx : ctx+45 ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFortyFour : (44 : ℤ) ≤ lim.word)
    (hCountField : μ (ctx+43) = (count : ℤ)) (hRowsField : μ (ctx+44) = (rows : ℤ))
    (hMask : ∀ r, mask r+(M+k) ≤ lim.space)
    (hMaskData : ∀ (r : Fin count) (i : Fin (M+k)),
      μ (mask r+i.val) = walshLocatorBitWord (decide (i ∈ sites (index r).val)))
    (hRowsData : ∀ r : Fin count, Seg μ (rows+3*r.val) [mask r,capN (index r).val,capO (index r).val])
    (hCapN : ∀ r : Fin count, (capN (index r).val : ℤ) ≤ lim.word)
    (hCapO : ∀ r : Fin count, (capO (index r).val : ℤ) ≤ lim.word)
    (hBacking : ∀ p n, (p,n) ∈
      [(ctx,45),(rows,3*count)] ++ (List.ofFn fun r : Fin count => (mask r,M+k)) →
      ∀ off < n, mem (p+off) = μ (p+off)) :
    let normalPtr := selectorHighDictionaryRawNormalPtr right digits (M+k) j.val
    let oppositePtr := selectorHighDictionaryRawOppositePtr right digits (M+k) j.val
    let w := selectorHighDictionaryPhysicalRawWord right
      (selectorHighDictionaryRawOrder (M+k) (!right) j)
    let args := walshWeightedReadWords normalPtr oppositePtr (M+k) right run powers ctx
    (Meets lim P pRead (d+1) args mem tick (fun ret out =>
      ret = walshGlobalOperand right maskFamily Γ Ξ band run w.1 w.2 ∧ Kept mem out fr)) →
    Meets lim P entry d args mem (selectorLowRegionalCroppedOperandTime count (M+k) tick)
      (fun ret out => ret = walshRegionalCrop regions sites capN capO
        (fun u => walshGlobalOperand right maskFamily Γ Ξ band run u.1 u.2) w ∧ Kept mem out fr) := by
  intro normalPtr oppositePtr w args hRead
  have hKeepCtx := hBacking ctx 45 (by simp)
  have hKeepRows := hBacking rows (3*count) (by simp)
  have hKeepMask (r : Fin count) := hBacking (mask r) (M+k) (by simp)
  refine selectorHighDictionarySeedRegionalReader_meets right run maskFamily Γ Ξ band
    regions sites capN capO index mask j he hCaps hCap hCount hDepth hDigits hRaw hRows
    hCtx hSpace hFortyFour ((hKeepCtx 43 (by decide)).trans hCountField)
    ((hKeepCtx 44 (by decide)).trans hRowsField) hMask ?_ ?_ hCapN hCapO hRead
  · intro r i
    exact (hKeepMask r i.val i.isLt).trans (hMaskData r i)
  · intro r i hi
    have hIndex : i < 3 := by simpa using hi
    have hOff : 3*r.val+i < 3*count := by omega
    simpa only [Nat.add_assoc] using
      (hKeepRows (3*r.val+i) hOff).trans (by simpa only [Nat.add_assoc] using hRowsData r i hi)

end APSPResearch

end

/-! ### merged from `SelectorHighDictionarySeedLookupBudget` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Classical

/-- All raw words in one physical band share the same rank envelope.
The bound is independent of which normal word the guard accepts and of
the opposite word's frequency address. -/
theorem selectorHighDictionarySeedRankBounds
    {lim : Limits} {M k band bands bits V : ℕ}
    (good : Finset (WalshBandBlock M k))
    (hBand : band < bands)
    (hV : bands*selectorPhysicalBandWidth good ≤ V+1)
    (hBits : bands*selectorPhysicalBandWidth good ≤ 2^bits)
    (hWord : ((bands*selectorPhysicalBandWidth good : ℕ) : ℤ) ≤ lim.word)
    (normal : Fin (M+k) → Fin 4) (frequency : Fin k → Bool)
    (hc : (alignedNormalPrivate normal).card = M)
    (hg : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) ∈ good) :
    let rank := band*selectorPhysicalBandWidth good+
      (selectorPhysicalSortedSuffixRank good (walshAcceptedNormalSuffix good normal hc hg frequency)).val
    rank ≤ V ∧ rank < 2^bits ∧ (rank : ℤ) ≤ lim.word := by
  dsimp only
  have hs := (selectorPhysicalSortedSuffixRank good
    (walshAcceptedNormalSuffix good normal hc hg frequency)).isLt
  have hnext := Nat.mul_le_mul_right (selectorPhysicalBandWidth good) (Nat.succ_le_of_lt hBand)
  rw [Nat.succ_mul] at hnext
  have hr : band*selectorPhysicalBandWidth good+
      (selectorPhysicalSortedSuffixRank good (walshAcceptedNormalSuffix good normal hc hg frequency)).val <
      bands*selectorPhysicalBandWidth good := by omega
  exact ⟨by omega,hr.trans_le hBits,(Nat.cast_le.mpr hr.le).trans hWord⟩

/-- Uniform per-row fuel for the concrete accepted physical lookup. -/
def selectorHighDictionarySeedLookupFuel (M k levels bits : ℕ) : ℕ :=
  (45*(M+k)+70*levels+130+(90*(M+k)+25)+walshLocatorRankTime k (M+k)+75)+
    (216*bits+326+walshPhysicalLookupRelayTime
      (walshPreparedPhysicalLookupTime (walshRawPhysicalRouteFuel M k))+45)+55

theorem selectorHighDictionarySeedLookupFuel_le {M k levels bits rank : ℕ}
    (good : Finset (WalshBandBlock M k))
    (hrank : rank < 2^bits) :
    ((45*(M+k)+70*levels+130+(90*(M+k)+25)+walshLocatorRankTime k (M+k)+75)+
      (selectorBandRouteTime rank (selectorPhysicalBandWidth good) (2^k) bits+
      walshPhysicalLookupRelayTime (walshPreparedPhysicalLookupTime (walshRawPhysicalRouteFuel M k))+45)+55) ≤
    selectorHighDictionarySeedLookupFuel M k levels bits := by
  have hRoute := selectorBandRouteTime_le (width := selectorPhysicalBandWidth good)
    (labels := 2^k) (bits := bits) hrank
  unfold selectorHighDictionarySeedLookupFuel
  omega

theorem selectorHighDictionarySeedLookupFuel_weighted_eq (M k levels bits : ℕ) :
    2*walshRawCountTime (M+k)+(45*(M+k)+70*levels+130+25)+
      (selectorHighDictionarySeedLookupFuel M k levels bits+225)+150 =
      walshConcreteLocatorWeightedTime M k levels bits := by
  unfold selectorHighDictionarySeedLookupFuel walshConcreteLocatorWeightedTime
  dsimp only
  omega


/-- Use the uniform concrete weighted-reader fuel in a seed scatter worker
whose arguments are loaded from the generated descriptor row. -/
theorem selectorHighDictionarySeedConcreteWorker
    {lim : Limits} {P : Program} {d pOperand M k levels bits records digits fr dst len map powers ctx : ℕ}
    {μ mem : ℕ → ℤ} (right : Bool) (run : ℤ)
    (i : Fin (12^(M+k)))
    (hRecords : records+7*12^(M+k) ≤ fr)
    (hDst : Apart dst len records (7*12^(M+k)))
    (hMap : Apart map (12^(M+k)) records (7*12^(M+k)))
    (hFrame : ∀ z < fr, Outside dst len z → Outside map (12^(M+k)) z → mem z = μ z)
    (hSeg : Seg μ (records+7*i.val)
      (walshWeightedReadWords (selectorHighDictionaryRawNormalPtr right digits (M+k) i.val)
        (selectorHighDictionaryRawOppositePtr right digits (M+k) i.val) (M+k) right run powers ctx))
    {post : ℤ → (ℕ → ℤ) → Prop}
    (hWorker : Meets lim P pOperand d
      (walshWeightedReadWords (selectorHighDictionaryRawNormalPtr right digits (M+k) i.val)
        (selectorHighDictionaryRawOppositePtr right digits (M+k) i.val) (M+k) right run powers ctx)
      mem (walshConcreteLocatorWeightedTime M k levels bits) post) :
    Meets lim P pOperand d ((List.range 7).map fun j => mem (records+7*i.val+j))
      mem (walshConcreteLocatorWeightedTime M k levels bits) post := by
  rw [selectorHighDictionarySeedReaderArgs_eq right run i hRecords hDst hMap (fun z hz _ _ => hFrame z hz) hSeg]
  exact hWorker


/-- A single allocation check places both scalar-reader inputs below the
scratch boundary for every generated raw row. -/
theorem selectorHighDictionarySeedPointers_le
    {digits L count endAddr : ℕ} (right : Bool) (i : Fin count)
    (hDigits : digits+(L+L)*count ≤ endAddr) :
    selectorHighDictionaryRawNormalPtr right digits L i.val+L ≤ endAddr ∧
      selectorHighDictionaryRawOppositePtr right digits L i.val+L ≤ endAddr := by
  have hEnd := Nat.mul_le_mul_left (L+L) (Nat.succ_le_of_lt i.isLt)
  rw [Nat.mul_succ] at hEnd
  cases right <;> simp [selectorHighDictionaryRawNormalPtr,selectorHighDictionaryRawOppositePtr] <;> omega

end APSPResearch

end

/-! ### merged from `SelectorHighDictionarySeedBacking` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Layout of the regions written by the powered seed, before the dictionary
transform starts. The three power tables have their own individual lengths. -/
structure SelectorHighDictionarySeedWrites where
  placesA : ℕ
  placesB : ℕ
  L : ℕ
  powers : ℕ
  binLen : ℕ
  records : ℕ
  count : ℕ
  digits : ℕ
  map : ℕ
  dst : ℕ
  capLen : ℕ
  fr : ℕ

def SelectorHighDictionarySeedWrites.spans (s : SelectorHighDictionarySeedWrites) :
    List (ℕ × ℕ) :=
  [(s.placesA,s.L),(s.placesB,s.L),(s.powers,s.binLen),
    (s.records,7*s.count),(s.digits,(s.L+s.L)*s.count),(s.map,s.count),(s.dst,s.capLen)]

/-- The actual successive frame facts of power initialization, descriptor
materialization, and raw rows/map/scatter. -/
structure SelectorHighDictionarySeedFrame (s : SelectorHighDictionarySeedWrites)
    (initial powered described current : ℕ → ℤ) : Prop where
  powers : ∀ z, Outside s.placesA s.L z → Outside s.placesB s.L z →
    Outside s.powers s.binLen z → powered z = initial z
  records : SameOutside powered described s.records (7*s.count)
  raw : ∀ z < s.fr, Outside s.dst s.capLen z → Outside s.map s.count z →
    Outside s.digits ((s.L+s.L)*s.count) z → current z = described z

theorem SelectorHighDictionarySeedFrame.preserve
    {s : SelectorHighDictionarySeedWrites} {initial powered described current : ℕ → ℤ}
    (h : SelectorHighDictionarySeedFrame s initial powered described current)
    {z : ℕ} (hz : z < s.fr)
    (hOutside : ∀ p n, (p,n) ∈ s.spans → Outside p n z) :
    current z = initial z := by
  have H := fun p n hn => hOutside p n hn
  refine (h.raw z hz (H _ _ (by simp [SelectorHighDictionarySeedWrites.spans]))
    (H _ _ (by simp [SelectorHighDictionarySeedWrites.spans]))
    (H _ _ (by simp [SelectorHighDictionarySeedWrites.spans]))).trans ?_
  refine (h.records z (H _ _ (by simp [SelectorHighDictionarySeedWrites.spans]))).trans ?_
  exact h.powers z (H _ _ (by simp [SelectorHighDictionarySeedWrites.spans]))
    (H _ _ (by simp [SelectorHighDictionarySeedWrites.spans]))
    (H _ _ (by simp [SelectorHighDictionarySeedWrites.spans]))

/-- A layout checked once for the backing slabs proves every later lookup
cell is unchanged during all seed passes. -/
theorem SelectorHighDictionarySeedFrame.preserveRegions
    {s : SelectorHighDictionarySeedWrites} {initial powered described current : ℕ → ℤ}
    (h : SelectorHighDictionarySeedFrame s initial powered described current)
    (regions : List (ℕ × ℕ))
    (hRegion : ∀ p n, (p,n) ∈ regions → p+n ≤ s.fr ∧
      ∀ q k, (q,k) ∈ s.spans → Apart q k p n) :
    ∀ p n, (p,n) ∈ regions → ∀ off < n, current (p+off) = initial (p+off) := by
  intro p n hm off hOff
  obtain ⟨hf,hs⟩ := hRegion p n hm
  refine h.preserve (by omega) ?_
  intro q k hq
  rcases hs q k hq with hl | hr
  · exact Or.inr (by omega)
  · exact Or.inl (by omega)

/-- Binary powers just written by setup remain available to every
weighted lookup when the three later data arrays and descriptors are disjoint. -/
theorem SelectorHighDictionarySeedFrame.binary
    {s : SelectorHighDictionarySeedWrites} {initial powered described current : ℕ → ℤ}
    (h : SelectorHighDictionarySeedFrame s initial powered described current)
    (hPow : Seg powered s.powers (powList 2 s.binLen))
    (hFr : s.powers+s.binLen ≤ s.fr)
    (hSep : ∀ p n, (p,n) ∈ [(s.records,7*s.count),(s.digits,(s.L+s.L)*s.count),
      (s.map,s.count),(s.dst,s.capLen)] → Apart p n s.powers s.binLen) :
    Seg current s.powers (powList 2 s.binLen) := by
  refine hPow.congr ?_
  intro off hOff
  rw [length_powList] at hOff
  have H (p n : ℕ) (ha : Apart p n s.powers s.binLen) :
      Outside p n (s.powers+off) := by
    rcases ha with hl | hr
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)
  refine (h.raw _ (by omega) (H _ _ (hSep _ _ (by simp)))
    (H _ _ (hSep _ _ (by simp))) (H _ _ (hSep _ _ (by simp)))).trans ?_
  exact h.records _ (H _ _ (hSep _ _ (by simp)))

/-- Carry all reader slabs from the powered heap through subsequent seed writes. -/
theorem SelectorHighDictionarySeedFrame.preservePoweredRegions
    {s : SelectorHighDictionarySeedWrites} {initial powered described current : ℕ → ℤ}
    (h : SelectorHighDictionarySeedFrame s initial powered described current)
    (regions : List (ℕ × ℕ))
    (hRegion : ∀ p n, (p,n) ∈ regions → p+n ≤ s.fr ∧
      ∀ q k, (q,k) ∈ [(s.records,7*s.count),(s.digits,(s.L+s.L)*s.count),
        (s.map,s.count),(s.dst,s.capLen)] → Apart q k p n) :
    ∀ p n, (p,n) ∈ regions → ∀ off < n, current (p+off) = powered (p+off) := by
  intro p n hm off hOff
  obtain ⟨hf,hs⟩ := hRegion p n hm
  have H (q k : ℕ) (ha : Apart q k p n) :
      Outside q k (p+off) := by
    rcases ha with hl | hr
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)
  refine (h.raw _ (by omega) (H _ _ (hs _ _ (by simp)))
    (H _ _ (hs _ _ (by simp))) (H _ _ (hs _ _ (by simp)))).trans ?_
  exact h.records _ (H _ _ (hs _ _ (by simp)))

/-- Sequential allocation after a common static ceiling avoids pairwise
disjointness checks for the reader's immutable regions. -/
theorem SelectorHighDictionarySeedWrites.staticLayout
    (s : SelectorHighDictionarySeedWrites) (regions : List (ℕ × ℕ)) (ceiling : ℕ)
    (hRegions : ∀ p n, (p,n) ∈ regions → p+n ≤ ceiling)
    (hCeiling : ceiling ≤ s.fr)
    (hWrites : ∀ p n, (p,n) ∈ s.spans → ceiling ≤ p) :
    ∀ p n, (p,n) ∈ regions → p+n ≤ s.fr ∧
      ∀ q k, (q,k) ∈ s.spans → Apart q k p n := by
  intro p n hm
  have h := hRegions p n hm
  exact ⟨h.trans hCeiling,fun q k hq => Or.inr (h.trans (hWrites q k hq))⟩


/-- Run the actual powered entry and its actual descriptor pass. The seed
core receives both freshly initialized tables and freshly written records. -/
theorem selectorHighDictionarySeedPoweredRecords_meets
    {lim : Limits} {P : Program} {d entry pPowers pPrepared pPow pDesc pSeedRaw pRecord
      L a b placesA placesB ra rb fr powers bits digits dst capLen count records map ctx fuel binLen : ℕ}
    {μ : ℕ → ℤ} {post : ℤ → (ℕ → ℤ) → Prop} (right : Bool) (run : ℤ)
    (hEntry : P[entry]? = some (selectorHighDictionarySeedPoweredBody pPowers pPrepared))
    (hPowEntry : P[pPowers]? = some (selectorHighDictionaryRawPowersBody pPow))
    (hPow : P[pPow]? = some powTableBody)
    (hPrepared : P[pPrepared]? = some (selectorHighDictionarySeedPreparedRecordsBody pDesc pSeedRaw))
    (hDesc : P[pDesc]? = some (selectorHighDictionaryRawDescriptorsBody pRecord))
    (hRecord : P[pRecord]? = some selectorHighOperandRecordBody)
    (hDepth : d+2 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSmall : 7 ≤ lim.word) (hRun : |run| ≤ lim.word)
    (hra : 0 < ra) (hrb : 0 < rb) (hra' : ra ≤ 4) (hrb' : rb ≤ 4)
    (hA : placesA+L ≤ placesB) (hB : placesB+L ≤ powers)
    (hP : powers+binLen ≤ records) (hCtx : ctx ≤ lim.space)
    (hRecords : records+7*count ≤ lim.space) (hDigits : digits+(L+L)*count ≤ lim.space)
    (hFitA : ((ra^L : ℕ) : ℤ) ≤ lim.word) (hFitB : ((rb^L : ℕ) : ℤ) ≤ lim.word)
    (hFitP : ((2^binLen : ℕ) : ℤ) ≤ lim.word)
    (hFit : ∀ x ∈ [L+L,a,b,fr,bits,dst,capLen,map], (x : ℤ) ≤ lim.word)
    (hCore : ∀ powered described,
      Seg described placesA (powList ra L) →
      Seg described placesB (powList rb L) →
      Seg described powers (powList 2 binLen) →
      (∀ i < count, Seg described (records+7*i)
        (walshWeightedReadWords (selectorHighDictionaryRawNormalPtr right digits L i)
          (selectorHighDictionaryRawOppositePtr right digits L i) L right run powers ctx)) →
      (∀ z, Outside placesA L z → Outside placesB L z → Outside powers binLen z → powered z = μ z) →
      SameOutside powered described records (7*count) →
      Meets lim P pSeedRaw (d+2) [L,a,b,placesA,placesB,ra,rb,fr,powers,bits,digits,
        dst,capLen,count,records,map,((L+L : ℕ) : ℤ)] described fuel post) :
    Meets lim P entry d [L,a,b,placesA,placesB,ra,rb,fr,powers,bits,digits,dst,capLen,
      count,records,map,((L+L : ℕ) : ℤ),walshLocatorBitWord right,run,ctx,binLen] μ
      (selectorHighDictionaryRawPowersTime L binLen+
        (selectorHighDictionaryRawDescriptorsTime count+fuel+125)+160) post := by
  have hWidth := hFit (L+L) (by simp)
  refine selectorHighDictionarySeedPowered_meets right run hEntry hPowEntry hPow
    (by omega) hSpace (by omega) hRun hra hrb hra' hrb' hA hB (by omega)
    hFitA hFitB hFitP ?_ ?_
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at *
    grind
  · intro powered hPA hPB hPP hFrame
    refine selectorHighDictionarySeedPreparedRecords_meets right run hPrepared hDesc hRecord
      hDepth hSpace hSmall hRecords hDigits hWidth hRun (by omega) hCtx ?_ ?_
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at *
      grind
    · intro described hDescRows hSame
      refine hCore powered described (hPA.congr ?_) (hPB.congr ?_) (hPP.congr ?_)
        hDescRows hFrame hSame
      all_goals
        intro off hOff
        rw [length_powList] at hOff
        exact hSame _ (Or.inl (by omega))

end APSPResearch

end

/-! ### merged from `SelectorHighCappedDictionarySchedule` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2


private theorem dictionarySchedule_subApart {a len b off width w : ℕ}
    (h : Apart a len b width) (hFit : off+w ≤ width) : Apart a len (b+off) w := by
  rcases h with h|h <;> unfold Apart <;> omega (config := { splitDisjunctions := false })


private theorem dictionarySchedule_mem {a len j : ℕ} (hj : j < len) :
    ¬ Outside a len (a+j) := by
  rintro (h|h) <;> omega (config := { splitDisjunctions := false })

set_option maxRecDepth 1800 in
set_option maxHeartbeats 6500000 in
open Classical in
theorem selectorHighCappedDictionarySchedule_meets {G : Type} {n : ℕ} {lim : Limits} {P : Program}
    {d entry pPlan pRow pRanked pRecord pMark pMap pClass pTest pPointer pLocate pLookup pStep pDecode pDigit pDiv pMod pQuot pMerge pLinkRow pChildren pChild
      pKey pCompact pPair pPack pLinks pRank levels offsets powers slot p2 p4 fr bits
      maskTape labelTape decoded mask digits keys arena fiberLimits rows outputLimits marks maps expanded ctx cut V : ℕ} {μ : ℕ → ℤ}
    (sites : G → Finset (Fin n)) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin n) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (firstNormal : Bool) (pStage pPacked pLayer pGuard pJob pFiber pCoord : Bool → ℕ)
    (pTilePack pFill : ℕ)
    (he : P[entry]? = some (selectorHighDictionaryScheduleBody (pStage firstNormal) (pStage (!firstNormal))))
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
    (hDepth : d+10 < lim.depth) (hSlot : slot < lim.space)
    (hPowers : powers+levels ≤ lim.space) (hLevels : (levels : ℤ) ≤ lim.word)
    (hBinary : 2^Fintype.card (Fin n)+1 < 2^levels)
    (hFit : ((2^Fintype.card (Fin n)+1+2^levels : ℕ) : ℤ) ≤ lim.word)
    (hPowSearch : ∀ i < levels, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hPlaces2 : ∀ i < n, Emod.Pre lim (2^i) V fr)
    (hPlaces4 : ∀ i < n, Emod.Pre lim (4^i) V fr)
    (hRadix2 : Emod.Pre lim 2 V fr) (hRadix4 : Emod.Pre lim 4 V fr)
    (hPlace2Word : ∀ i < n, ((2^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPlace4Word : ∀ i < n, ((4^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hRadixWord : (4 : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPow : Seg μ powers (powList 2 bits)) (hRegion : powers+bits ≤ fr)
    (hPlaces2Fit : p2+n ≤ fr) (hPlaces4Fit : p4+n ≤ fr)
    (hMaskTapeFit : maskTape+n ≤ fr) (hLabelTapeFit : labelTape+n ≤ fr) (hDecoded : decoded+n ≤ fr)
    (hMaskPowers : Apart maskTape n powers bits) (hLabelsPowers : Apart labelTape n powers bits)
    (hMaskPlaces2 : Apart maskTape n p2 n) (hMaskPlaces4 : Apart maskTape n p4 n)
    (hLabelsPlaces4 : Apart labelTape n p4 n) (hLabelsMask : Apart labelTape n maskTape n)
    (hDecodedMask : Apart decoded n maskTape n) (hDecodedLabels : Apart decoded n labelTape n)
    (hData2 : ∀ i < n, μ (p2+i) = ((2^i : ℕ) : ℤ))
    (hData4 : ∀ i < n, μ (p4+i) = ((4^i : ℕ) : ℤ))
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
    (hCtx : ctx+2 ≤ fr) (hCut : (cut : ℤ) ≤ lim.word)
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
    (∀ k i : Fin n, μ (fiberLimits+n*k.val+i.val) =
        ((if i.val < k.val then 5 else (Function.update radix k 1) i : ℕ) : ℤ)) →
    (∀ k i : Fin n, μ (outputLimits+n*k.val+i.val) =
        ((if i.val < k.val+1 then 5 else radix i : ℕ) : ℤ)) →
    4^n ≤ V → 2*n+1 ≤ bits →
    (∀ j : Fin count, μ (arena+j.val) =
      selectorHighDictionaryStageValue sites cap normal raw 0 (ranking.symm j)) →
    Meets lim P entry d
      (selectorHighDictionaryScheduleArgs n count levels blocks offsets powers slot p2 p4 fr bits
        maskTape labelTape decoded mask digits keys arena fiberLimits rows outputLimits
        marks maps expanded ctx cut) μ
      (selectorHighDictionaryScheduleTime n count levels V bits)
      (fun ret out => ret = 0 ∧
        (∀ j : Fin count, out (arena+count*n+j.val) =
          selectorHighDictionaryCanonicalValue normal raw Finset.univ (ranking.symm j).val) ∧
        ∀ x, Outside arena (count*(n+1)) x → ¬ scratch x → out x = μ x) := by
  intro count blocks ranking normal radix planScratch scratch raw B hB hRaw hWord hArena hMarks
    hMaps hExpanded hRM hRP hMP hER hEM hEP hEC hEA hPA
    hScratchPlan hScratch hStatic hFL hOL hV hBits hInitial
  let value (k i : ℕ) : ℤ := if hi : i < count then
    selectorHighDictionaryStageValue sites cap normal raw k (ranking.symm ⟨i,hi⟩) else 0
  have hSpace := hRadix4.space
  have hFrSpace : fr ≤ lim.space := (Nat.le_add_right fr _).trans hRadix4.free
  have hOff' : offsets+(blocks+1) ≤ fr := hOff
  have hOffWord : (offsets : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr ((Nat.le_add_right offsets (blocks+1)).trans (hOff'.trans hFrSpace))).trans hSpace
  have hBlocks : (blocks : ℤ) ≤ lim.word := by omega (config := { splitDisjunctions := false })
  have hArg : ∀ x ∈ selectorHighDictionaryScheduleArgs n count levels blocks offsets powers slot p2 p4 fr
    bits maskTape labelTape decoded mask digits keys arena fiberLimits rows outputLimits marks maps
    expanded ctx cut, x ≤ lim.word := by
    intro x hx
    simp only [selectorHighDictionaryScheduleArgs,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | assumption | omega (config := { splitDisjunctions := false })
  refine (selectorHighDictionarySchedule_meets value scratch he (by omega) hSpace (by omega)
    (hArena.trans hFrSpace) (hFiberLimits.trans hFrSpace) (hOutputLimits.trans hFrSpace)
    hArg hScratch (fun i hi => by simpa only [value,dif_pos hi] using hInitial ⟨i,hi⟩) ?_).mono le_rfl ?_
  · intro k hk mem hInput hKeep
    let i : Fin n := ⟨k,hk⟩
    let processed := selectorHighDictionaryProcessed n k
    let src := arena+count*k
    let dst := arena+count*(k+1)
    let fLimits := fiberLimits+n*k
    let oLimits := outputLimits+n*k
    let keep (x : ℕ) := selectorHighDictionaryPlanFrame planScratch rows marks maps count x
    have hNotScratch (x : ℕ) (h : ¬ scratch x) : keep x := by
      exact ⟨Classical.byContradiction (fun z => h (Or.inr (Or.inl z))),
        Classical.byContradiction (fun z => h (Or.inr (Or.inr (Or.inl z)))),
        Classical.byContradiction (fun z => h (Or.inr (Or.inr (Or.inr (Or.inl z))))),
        fun z => h (Or.inl z)⟩
    have hRead (x : ℕ) (hx : Outside arena (count*(n+1)) x ∧ ¬ scratch x) : mem x = μ x :=
      hKeep x hx.1 hx.2
    have hPow' : Seg mem powers (powList 2 bits) := hPow.congr (by
      intro t ht
      rw [length_powList] at ht
      exact hRead _ (hStatic _ (Or.inl (dictionarySchedule_mem ht))))
    have hSearch (t : ℕ) (ht : t < levels) : mem (powers+t) = ((2^t : ℕ) : ℤ) :=
      (hRead _ (hStatic _ (Or.inr (Or.inl (dictionarySchedule_mem ht))))).trans (hPowSearch t ht)
    have h2 (t : ℕ) (ht : t < n) : mem (p2+t) = ((2^t : ℕ) : ℤ) :=
      (hRead _ (hStatic _ (Or.inr (Or.inr (Or.inl (dictionarySchedule_mem ht)))))).trans (hData2 t ht)
    have h4 (t : ℕ) (ht : t < n) : mem (p4+t) = ((4^t : ℕ) : ℤ) :=
      (hRead _ (hStatic _ (Or.inr (Or.inr (Or.inr (Or.inl (dictionarySchedule_mem ht))))))).trans (hData4 t ht)
    have hOffsets' (c : Fin (blocks+1)) :
        mem (offsets+c.val) = ((alignedBlockOffsets (alignedMaskBlockSize sites cap)).get c : ℤ) :=
      (hRead _ (hStatic _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (dictionarySchedule_mem c.isLt)))))))).trans
        (hOffsets c)
    have hNK := Nat.mul_le_mul_left n (show k+1 ≤ n by omega)
    rw [Nat.mul_add,Nat.mul_one] at hNK
    have hF (x : ℕ) (hx : ¬ Outside fLimits n x) : ¬ Outside fiberLimits (n*n) x := by
      intro h
      apply hx
      rcases h with h|h <;> unfold Outside fLimits <;> omega (config := { splitDisjunctions := false })
    have hO (x : ℕ) (hx : ¬ Outside oLimits n x) : ¬ Outside outputLimits (n*n) x := by
      intro h
      apply hx
      rcases h with h|h <;> unfold Outside oLimits <;> omega (config := { splitDisjunctions := false })
    have hFL' (j : Fin n) : mem (fLimits+j.val) =
        ((if j ∈ processed then 5 else (Function.update radix i 1) j : ℕ) : ℤ) := by
      have hh := hStatic _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl (hF _ (dictionarySchedule_mem j.isLt))))))))
      rw [hRead _ hh]
      simpa only [fLimits,processed,i,selectorHighDictionaryProcessed,Finset.mem_filter,Finset.mem_univ,true_and]
        using hFL i j
    have hOL' (j : Fin n) : mem (oLimits+j.val) =
        ((if j ∈ insert i processed then 5 else radix j : ℕ) : ℤ) := by
      have hh := hStatic _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inl (hO _ (dictionarySchedule_mem j.isLt)))))))))
      rw [hRead _ hh]
      rw [← selectorHighDictionaryProcessed_succ i]
      simpa only [oLimits,i,selectorHighDictionaryProcessed,Finset.mem_filter,Finset.mem_univ,true_and]
        using hOL i j
    have hCtxKeep (t : ℕ) (ht : t < 2) := hStatic (ctx+t)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (dictionarySchedule_mem ht))))))))
    have hCtxLive : keep ctx ∧ keep (ctx+1) :=
      ⟨hNotScratch ctx (by simpa using (hCtxKeep 0 (by decide)).2),
        hNotScratch _ (hCtxKeep 1 (by decide)).2⟩
    have hContext' : mem ctx = (rows : ℤ) ∧ mem (ctx+1) = (marks : ℤ) :=
      ⟨(hRead _ (by simpa using hCtxKeep 0 (by decide))).trans hContext.1,
        (hRead _ (hCtxKeep 1 (by decide))).trans hContext.2⟩
    have hSrcWidth := Nat.mul_le_mul_left count (show k+1 ≤ n+1 by omega)
    have hDstWidth := Nat.mul_le_mul_left count (show k+2 ≤ n+1 by omega)
    rw [Nat.mul_add,Nat.mul_one] at hSrcWidth
    rw [show k+2 = k+1+1 by rfl,Nat.mul_add,Nat.mul_one] at hDstWidth
    have hSrcFit : src+count ≤ fr := by dsimp [src]; omega (config := { splitDisjunctions := false })
    have hDstFit : dst+count ≤ fr := by dsimp [dst]; omega (config := { splitDisjunctions := false })
    have hInput' (j : Fin count) : mem (src+j.val) =
        selectorHighDictionaryStageValue sites cap normal raw k (ranking.symm j) := by
      simpa only [src,value,dif_pos j.isLt,Fin.eta] using hInput j.val j.isLt
    have hSrcKeep (j : ℕ) (hj : j < count) : keep (src+j) := by
      apply hNotScratch
      intro hS
      have h := hScratch _ hS
      rcases h with h|h <;> dsimp [src] at h <;> omega (config := { splitDisjunctions := false })
    have hMagnitude (j : ℕ) (hj : j < count) : |mem (src+j)| ≤ B*3^n := by
      rw [hInput' ⟨j,hj⟩]
      unfold selectorHighDictionaryStageValue
      split
      · refine (selectorHighDictionaryCanonicalValue_abs_le normal raw B hB hRaw _ _).trans ?_
        apply mul_le_mul_of_nonneg_left _ hB
        have hCard := Finset.card_le_univ (selectorHighDictionaryProcessed n k)
        exact pow_le_pow_right₀ (by decide) (by simpa only [Fintype.card_fin] using hCard)
      · rw [abs_zero]
        exact mul_nonneg hB (by positivity)
    have hStageWord : 3*(B*3^n) ≤ lim.word := by
      rw [pow_succ] at hWord
      simpa only [mul_assoc,mul_left_comm,mul_comm] using hWord
    have hKeyFits (j : Fin count) :
        let key := alignedCappedBaseOffsetKey sites cap (ranking.symm j)
        key.1.val ≤ V ∧ key.2.val ≤ V ∧ key.1.val < 2^bits ∧ key.2.val < 2^bits := by
      dsimp only
      obtain ⟨h1,h2,h3,h4⟩ := selectorHighDictionarySchedule_keyBounds sites cap (ranking.symm j)
      have hPow := Nat.pow_le_pow_right (by decide : 0 < 2) hBits
      exact ⟨h1.trans hV,h2.trans hV,h3.trans_le hPow,h4.trans_le hPow⟩
    have hPlanRun := selectorHighCappedDictionaryPlanSweep_meets (d := d+2) (μ := mem)
      (src := src) (fiberLimits := fLimits) (outputLimits := oLimits)
      sites cap i processed radix (fun j => selectorHighDictionaryRawRadix_le (normal j))
      hPlan hRow hRanked hMark hMap hClass hTest hPointer hl hLookup hs hd hDecode hDigit hDiv hm
      hq hMerge hLinkRow hRecord hChildren hChild hKey hCompact hPair hPack hLinks hRankLookup
      (by omega) hSlot hPowers hLevels hBinary hFit hSearch hPlaces2 hPlaces4 hRadix2 hRadix4
      hPlace2Word hPlace4Word hRadixWord hPow' hRegion hPlaces2Fit hPlaces4Fit hMaskTapeFit
      hLabelTapeFit hDecoded hMaskPowers hLabelsPowers hMaskPlaces2 hMaskPlaces4 hLabelsPlaces4
      hLabelsMask hDecodedMask hDecodedLabels h2 h4 hSlotPow hSlotP2 hSlotP4 hMask hDigits hKeys hDst
      hSmall hMaskCap hLabelCap hSep hMaskRaw hDigitsRaw hKeysRaw hKeysMask hKeysDigits hDstKeys
      hDstRaw hOff hDstOff hMaskOff hDigitsOff hKeysOff hRawOff hMaskTapeOff hLabelTapeOff hSlotOff
      (hSrcFit.trans hFrSpace) (by dsimp [fLimits]; omega (config := { splitDisjunctions := false }))
      (by dsimp [oLimits]; omega (config := { splitDisjunctions := false })) hFL' hOL' hOffsets'
      hMarks hMaps (hExpanded.trans hFrSpace) hRM hRP hMP hScratchPlan (by
        intro x hx
        apply hNotScratch
        apply (hStatic x ?_).2
        rcases hx with h|h|h|h|h|h|h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hF x h))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hO x h)))))))) hKeyFits
    have hStageRun := selectorHighDictionaryPlannedLayer_meets (d := d+1) (μ := mem) (V := V)
      (dst := dst) (ctx := ctx) (src := src) (fiberLimits := fLimits) (outputLimits := oLimits)
      (pPlan := pPlan) (levels := levels) (offsets := offsets) (powers := powers) (slot := slot)
      (p2 := p2) (p4 := p4) (fr := fr) (bits := bits) (maskTape := maskTape) (labelTape := labelTape)
      (decoded := decoded) (mask := mask) (digits := digits) (keys := keys)
      (rows := rows) (marks := marks) (maps := maps) (expanded := expanded)
      (normal i) (B*3^n) sites cap i processed radix (fun j => selectorHighDictionaryRawRadix_le (normal j))
      keep (hStageCode _) (hPackedCode _) hTilePack (hLayerCode _) (hGuardCode _) (hJobCode _)
      hFill (hFiberCode _) (hCoordCode _) (by omega) hSpace (by omega) hStageWord hFrSpace hCtx
      hCtxLive hContext' hDst hMarks hMaps hExpanded hSrcFit hDstFit
      (by simpa only [Nat.mul_comm] using hEC) (by simpa only [Nat.mul_comm] using hEM)
      (by change Apart expanded (count*5) rows (5*count); rw [Nat.mul_comm count 5]; exact hER)
      (by simpa only [Nat.mul_comm (5 : ℕ) count] using dictionarySchedule_subApart hEA hSrcWidth)
      (by simpa only [Nat.mul_comm] using hEP)
      (by simpa only [Nat.mul_comm (5 : ℕ) count] using (dictionarySchedule_subApart hEA hDstWidth).symm)
      (dictionarySchedule_subApart hPA hDstWidth).symm (fun j hj => ⟨hSrcKeep j hj,hMagnitude j hj⟩)
      (by
        intro x hx
        simp only [selectorHighDictionaryPlanRowArgs,List.mem_cons,List.not_mem_nil,or_false] at hx
        have hF' : fLimits+n ≤ fr := by dsimp [fLimits]; omega (config := { splitDisjunctions := false })
        have hO' : oLimits+n ≤ fr := by dsimp [oLimits]; omega (config := { splitDisjunctions := false })
        rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
          rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
          first | assumption | omega (config := { splitDisjunctions := false }))
      (by
        refine hPlanRun.mono le_rfl ?_
        rintro _ out ⟨hRecords,hMarksMaps,hFrame⟩
        refine ⟨?_,?_,hFrame⟩
        · intro j a
          exact hRecords j a
        · intro j
          obtain ⟨hm',hp'⟩ := hMarksMaps j
          constructor
          · have hr : ∀ j, (Function.update radix i 1) j ≤ 4 := by
              intro j
              by_cases h : j = i
              · subst j
                simp
              · simpa only [Function.update_of_ne h] using selectorHighDictionaryRawRadix_le (normal j)
            by_cases h : ranking.symm j ∈ Set.range
              (selectorHighDictionaryLayerEmbedding sites cap processed (Function.update radix i 1) hr)
            · rw [if_pos h] at hm' ⊢
              exact hm'
            · rw [if_neg h] at hm' ⊢
              exact hm'
          · by_cases h : ranking.symm j ∈ Set.range
              (selectorHighDictionaryLayerEmbedding sites cap (insert i processed) radix
                (fun j => selectorHighDictionaryRawRadix_le (normal j)))
            · rw [if_pos h] at hp' ⊢
              exact hp'
            · rw [if_neg h] at hp' ⊢
              exact hp')
    have hProg : pStage (normal i) = (if k < cut then pStage firstNormal else pStage (!firstNormal)) := by
      by_cases h : k < cut <;> simp [normal,i,h]
    rw [hProg,← selectorHighDictionaryPlannedLayerTime_eq] at hStageRun
    refine hStageRun.mono le_rfl ?_
    rintro _ out ⟨hOutput,hFrame⟩
    refine ⟨?_,?_⟩
    · intro j hj
      have h := selectorHighDictionaryStageValue_from_ranked_reads sites cap normal raw i src mem hInput' ⟨j,hj⟩
      simpa only [value,dif_pos hj,dst,i] using (hOutput ⟨j,hj⟩).trans h
    · intro x hx hS
      apply hFrame x ?_ (hNotScratch x hS) ?_ hx
      · exact not_le.mp (fun h => hS (Or.inl (Or.inl h)))
      · have hh : Outside expanded (5*count) x := Classical.byContradiction
          (fun h => hS (Or.inr (Or.inr (Or.inr (Or.inr h)))))
        simpa only [Nat.mul_comm (5 : ℕ) count] using hh
  · rintro ret out ⟨hRet,hData,hFrame⟩
    refine ⟨hRet,?_,hFrame⟩
    intro j
    have h := hData n le_rfl j.val j.isLt
    simpa only [value,dif_pos j.isLt,Fin.eta,selectorHighDictionaryStageValue_final] using h

end APSPResearch

end

/-! ### merged from `SelectorHighPreparedDictionarySchedule` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Prepare both orientation-specific limit slabs once, then run the
checked concrete dictionary coordinate schedule. -/
def selectorHighPreparedDictionaryScheduleBody (pLimit pRun : ℕ) : Stmt :=
  .call pLimit [v 18,v 20,v 0,v 25,v 26] 27 ;;
  .call pRun [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,
    v 13,v 14,v 15,v 16,v 17,v 18,v 19,v 20,v 21,v 22,v 23,v 24,v 25] 0

private theorem dictionaryLimitInside {base len i : ℕ} (h : i < len) :
    ¬ Outside base len (base+i) := by
  rintro (h'|h') <;> omega

set_option maxRecDepth 1800 in
set_option maxHeartbeats 4200000 in
open Classical in
theorem selectorHighPreparedDictionarySchedule_meets {G : Type} {n : ℕ} {lim : Limits} {P : Program}
    {d entry pRun pLimit pNormal pOpposite pSlabNormal pSlabOpposite pNormalRow pOppositeRow pPlan pRow pRanked pRecord pMark pMap pClass pTest pPointer pLocate pLookup pStep pDecode pDigit pDiv pMod pQuot pMerge pLinkRow pChildren pChild
      pKey pCompact pPair pPack pLinks pRank levels offsets powers slot p2 p4 fr bits
      maskTape labelTape decoded mask digits keys arena fiberLimits rows outputLimits marks maps expanded ctx cut V : ℕ} {μ : ℕ → ℤ}
    (sites : G → Finset (Fin n)) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin n) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (firstNormal : Bool) (pStage pPacked pLayer pGuard pJob pFiber pCoord : Bool → ℕ)
    (pTilePack pFill : ℕ)
    (he : P[entry]? = some (selectorHighPreparedDictionaryScheduleBody pLimit pRun))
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
    (hDepth : d+11 < lim.depth) (hSlot : slot < lim.space)
    (hPowers : powers+levels ≤ lim.space) (hLevels : (levels : ℤ) ≤ lim.word)
    (hBinary : 2^Fintype.card (Fin n)+1 < 2^levels)
    (hFit : ((2^Fintype.card (Fin n)+1+2^levels : ℕ) : ℤ) ≤ lim.word)
    (hPowSearch : ∀ i < levels, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hPlaces2 : ∀ i < n, Emod.Pre lim (2^i) V fr)
    (hPlaces4 : ∀ i < n, Emod.Pre lim (4^i) V fr)
    (hRadix2 : Emod.Pre lim 2 V fr) (hRadix4 : Emod.Pre lim 4 V fr)
    (hPlace2Word : ∀ i < n, ((2^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPlace4Word : ∀ i < n, ((4^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hRadixWord : (4 : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPow : Seg μ powers (powList 2 bits)) (hRegion : powers+bits ≤ fr)
    (hPlaces2Fit : p2+n ≤ fr) (hPlaces4Fit : p4+n ≤ fr)
    (hMaskTapeFit : maskTape+n ≤ fr) (hLabelTapeFit : labelTape+n ≤ fr) (hDecoded : decoded+n ≤ fr)
    (hMaskPowers : Apart maskTape n powers bits) (hLabelsPowers : Apart labelTape n powers bits)
    (hMaskPlaces2 : Apart maskTape n p2 n) (hMaskPlaces4 : Apart maskTape n p4 n)
    (hLabelsPlaces4 : Apart labelTape n p4 n) (hLabelsMask : Apart labelTape n maskTape n)
    (hDecodedMask : Apart decoded n maskTape n) (hDecodedLabels : Apart decoded n labelTape n)
    (hData2 : ∀ i < n, μ (p2+i) = ((2^i : ℕ) : ℤ))
    (hData4 : ∀ i < n, μ (p4+i) = ((4^i : ℕ) : ℤ))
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
    (∀ j : Fin count, μ (arena+j.val) =
      selectorHighDictionaryStageValue sites cap normal raw 0 (ranking.symm j)) →
    Meets lim P entry d
      (selectorHighDictionaryScheduleArgs n count levels blocks offsets powers slot p2 p4 fr bits
        maskTape labelTape decoded mask digits keys arena fiberLimits rows outputLimits
        marks maps expanded ctx cut ++ [(firstNormal.toNat : ℤ)]) μ
      (selectorHighDictionaryOrientedLimitTablesTime n+selectorHighDictionaryScheduleTime n count levels V bits+60)
      (fun ret out => ret = 0 ∧
        (∀ j : Fin count, out (arena+count*n+j.val) =
          selectorHighDictionaryCanonicalValue normal raw Finset.univ (ranking.symm j).val) ∧
        ∀ x, Outside arena (count*(n+1)) x → ¬ scratch x →
          Outside fiberLimits (n*n) x → Outside outputLimits (n*n) x → out x = μ x) := by
  intro count blocks ranking normal radix planScratch scratch raw B hB hRaw hWord hArena hMarks
    hMaps hExpanded hRM hRP hMP hER hEM hEP hEC hEA hPA
    hScratchPlan hScratch hStatic hLimitKeep hV hBits hInitial
  have hSpace := hRadix4.space
  have hFrSpace : fr ≤ lim.space := (Nat.le_add_right fr _).trans hRadix4.free
  have hMode : (firstNormal.toNat : ℤ) ≤ lim.word := by
    cases firstNormal <;> simp <;> omega (config := { splitDisjunctions := false })
  have hNV : (n : ℤ) ≤ lim.word := by omega (config := { splitDisjunctions := false })
  have hCutWord : (cut : ℤ) ≤ lim.word := by omega (config := { splitDisjunctions := false })
  have hCount : (count : ℤ) ≤ lim.word := by omega (config := { splitDisjunctions := false })
  have hBlockWord : (blocks : ℤ) ≤ lim.word := by omega (config := { splitDisjunctions := false })
  have hOff' : offsets+(blocks+1) ≤ fr := hOff
  have hOffWord : (offsets : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr ((Nat.le_add_right offsets (blocks+1)).trans (hOff'.trans hFrSpace))).trans hSpace
  have hLimitRun := selectorHighDictionaryOrientedLimitTables_meets (d := d+1) (μ := μ)
    firstNormal hLimit hNormal hOpposite hNormalSlab hOppositeSlab hNormalRow hOppositeRow
    (by omega) (hFiberLimits.trans hFrSpace) (hOutputLimits.trans hFrSpace) hLimitApart hCut hSpace (by omega)
  apply Meets.of_body he
  unfold selectorHighPreparedDictionaryScheduleBody
  light_call hLimitRun using selectorHighDictionaryScheduleArgs with ret mem hPost
  obtain ⟨_,hFiber,hOutput,hKeep⟩ := hPost
  have hRead (x : ℕ) (hx : Outside fiberLimits (n*n) x ∧ Outside outputLimits (n*n) x) : mem x = μ x :=
    hKeep x hx
  have hSearch (i : ℕ) (hi : i < levels) : mem (powers+i) = ((2^i : ℕ) : ℤ) :=
    (hRead _ (hLimitKeep _ (Or.inr (Or.inl (dictionaryLimitInside hi))))).trans (hPowSearch i hi)
  have hPow' : Seg mem powers (powList 2 bits) := hPow.congr (by
    intro i hi
    rw [length_powList] at hi
    exact hRead _ (hLimitKeep _ (Or.inl (dictionaryLimitInside hi))))
  have hData2' (i : ℕ) (hi : i < n) : mem (p2+i) = ((2^i : ℕ) : ℤ) :=
    (hRead _ (hLimitKeep _ (Or.inr (Or.inr (Or.inl (dictionaryLimitInside hi)))))).trans (hData2 i hi)
  have hData4' (i : ℕ) (hi : i < n) : mem (p4+i) = ((4^i : ℕ) : ℤ) :=
    (hRead _ (hLimitKeep _ (Or.inr (Or.inr (Or.inr (Or.inl (dictionaryLimitInside hi))))))).trans (hData4 i hi)
  have hOffsets' (j : Fin (blocks+1)) :
      mem (offsets+j.val) = ((alignedBlockOffsets (alignedMaskBlockSize sites cap)).get j : ℤ) :=
    (hRead _ (hLimitKeep _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (dictionaryLimitInside j.isLt)))))))).trans
      (hOffsets j)
  have hCtxKeep (i : ℕ) (hi : i < 2) :=
    hLimitKeep (ctx+i) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (dictionaryLimitInside hi)))))))
  have hCtx' : mem ctx = (rows : ℤ) ∧ mem (ctx+1) = (marks : ℤ) :=
    ⟨(hRead _ (by simpa only [Nat.add_zero] using hCtxKeep 0 (by decide))).trans hContext.1,
      (hRead _ (hCtxKeep 1 (by decide))).trans hContext.2⟩
  have hFiber' (k j : Fin n) : mem (fiberLimits+n*k.val+j.val) =
      ((if j.val < k.val then 5 else (Function.update radix k 1) j : ℕ) : ℤ) := by
    rw [hFiber k.val k.isLt j.val j.isLt]
    by_cases hlt : j.val < k.val
    · simp [selectorHighDictionaryOrientedDigitLimit,hlt]
    · by_cases he : j = k
      · subst j
        simp [selectorHighDictionaryOrientedDigitLimit]
      · have hn : j.val ≠ k.val := fun h => he (Fin.ext h)
        simp [selectorHighDictionaryOrientedDigitLimit,hlt,hn,Function.update_of_ne he,
          selectorHighDictionaryLimitNormal,radix,selectorHighDictionaryRawRadix,normal]
  have hOutput' (k j : Fin n) : mem (outputLimits+n*k.val+j.val) =
      ((if j.val < k.val+1 then 5 else radix j : ℕ) : ℤ) := by
    rw [hOutput k.val k.isLt j.val j.isLt]
    by_cases hlt : j.val < k.val
    · have hnext : j.val < k.val+1 := by omega (config := { splitDisjunctions := false })
      simp [selectorHighDictionaryOrientedDigitLimit,hlt,hnext]
    · by_cases he : j = k
      · subst j
        simp [selectorHighDictionaryOrientedDigitLimit]
      · have hn : j.val ≠ k.val := fun h => he (Fin.ext h)
        have hnext : ¬ j.val < k.val+1 :=
          Nat.not_lt.mpr (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne (Nat.le_of_not_gt hlt) (Ne.symm hn)))
        simp [selectorHighDictionaryOrientedDigitLimit,hlt,hn,hnext,
          selectorHighDictionaryLimitNormal,radix,selectorHighDictionaryRawRadix,normal]
  have hInitial' (j : Fin count) : mem (arena+j.val) =
      selectorHighDictionaryStageValue sites cap normal raw 0 (ranking.symm j) :=
    (hRead _ (hLimitKeep _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (dictionaryLimitInside j.isLt))))))))).trans (hInitial j)
  have hActual := selectorHighCappedDictionarySchedule_meets (d := d+1) (μ := mem)
    (arena := arena) (fiberLimits := fiberLimits) (outputLimits := outputLimits)
    (ctx := ctx) (cut := cut) (levels := levels) (bits := bits) (expanded := expanded)
    sites cap firstNormal pStage pPacked pLayer pGuard pJob pFiber pCoord pTilePack pFill hRun
    hStageCode hPackedCode hLayerCode hGuardCode hJobCode hFiberCode hCoordCode hTilePack hFill hPlan
    hRow hRanked hMark hMap hClass hTest hPointer hl hLookup hs hd hDecode hDigit hDiv hm hq hMerge
    hLinkRow hRecord hChildren hChild hKey hCompact hPair hPack hLinks hRankLookup (by omega)
    hSlot hPowers hLevels hBinary hFit hSearch hPlaces2 hPlaces4 hRadix2 hRadix4 hPlace2Word hPlace4Word
    hRadixWord hPow' hRegion hPlaces2Fit hPlaces4Fit hMaskTapeFit hLabelTapeFit hDecoded hMaskPowers
    hLabelsPowers hMaskPlaces2 hMaskPlaces4 hLabelsPlaces4 hLabelsMask hDecodedMask hDecodedLabels
    hData2' hData4' hSlotPow hSlotP2 hSlotP4 hMask hDigits hKeys hDst hSmall hMaskCap hLabelCap hSep
    hMaskRaw hDigitsRaw hKeysRaw hKeysMask hKeysDigits hDstKeys hDstRaw hOff hDstOff hMaskOff
    hDigitsOff hKeysOff hRawOff hMaskTapeOff hLabelTapeOff hSlotOff hOffsets'
    hFiberLimits hOutputLimits hCtx hCutWord hCtx'
    raw B hB hRaw hWord hArena hMarks hMaps hExpanded hRM hRP hMP hER hEM hEP hEC hEA hPA
    hScratchPlan hScratch hStatic hFiber' hOutput' hV hBits hInitial'
  have hCountSum : (∑ c, (alignedMaskBlockSize sites cap c : ℤ)) ≤ lim.word := by
    simpa [count] using hCount
  refine Ends.callTo hActual ?_
    (by light_side [selectorHighDictionaryScheduleArgs,count,blocks]) (by omega)
    (by light_time [count])
  rintro ret' out ⟨hRet,hDict,hFrame⟩
  exact ⟨hRet,hDict,fun x hA hS hF hO => (hFrame x hA hS).trans (hRead x ⟨hF,hO⟩)⟩

end APSPResearch

end

/-! ### merged from `SelectorHighSeededDictionaryEntry` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

def selectorHighSeededDictionaryLocalArgs (offset count : ℕ) : List Expr :=
  (List.range count).map fun i => v (offset+i)

/-- Run the powered seed, build the two full-width place tables, then
run the prepared dictionary sweep. The seed and sweep ABIs occupy
consecutive, read-only local slots. -/
def selectorHighSeededDictionaryEntryBody (pSeed pPow pSweep : ℕ) : Stmt :=
  .call pSeed (selectorHighSeededDictionaryLocalArgs 0 21) 48 ;;
  .call pPow [v 28,v 21,k 2] 48 ;;
  .call pPow [v 29,v 21,k 4] 48 ;;
  .call pSweep (selectorHighSeededDictionaryLocalArgs 21 27) 0

private theorem seededDictionaryLocals_safe (lim : Limits) (a : State) (offset count : ℕ) :
    ∀ e ∈ selectorHighSeededDictionaryLocalArgs offset count, e.Safe lim a := by
  intro e he
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp he
  trivial

private theorem seededDictionaryLocals_cost (offset count : ℕ) :
    ((selectorHighSeededDictionaryLocalArgs offset count).map Expr.cost).sum = count := by
  simp [selectorHighSeededDictionaryLocalArgs,List.map_map,Expr.cost,Function.comp_def]

theorem selectorHighSeededDictionarySeedArgs (seed sweep : List ℤ) (hLen : seed.length = 21)
    (μ : ℕ → ℤ) :
    ((selectorHighSeededDictionaryLocalArgs 0 21).map (·.val ⟨frame (seed++sweep),μ⟩)) = seed := by
  apply List.ext_getElem
  · simp [selectorHighSeededDictionaryLocalArgs,hLen]
  · intro i hi hj
    simp only [selectorHighSeededDictionaryLocalArgs,List.getElem_map,List.getElem_range,zero_add,Expr.val,frame]
    rw [List.getD_append _ _ _ _ hj,List.getD_eq_getElem _ _ hj]

private theorem seededDictionarySweepLoc {seed sweep : List ℤ} {i : ℕ}
    (hSeed : seed.length = 21) (hi : i < 27) (ret : ℤ) :
    frame (setLocal (seed++sweep) 48 ret) (21+i) = frame sweep i := by
  rw [← update_frame_setLocal,Function.update_of_ne (by omega)]
  unfold frame
  rw [List.getD_append_right _ _ _ _ (by omega),hSeed,Nat.add_sub_cancel_left]

private theorem seededDictionarySweepArgs (seed sweep : List ℤ)
    (hSeed : seed.length = 21) (hSweep : sweep.length = 27) (ret : ℤ) (μ : ℕ → ℤ) :
    ((selectorHighSeededDictionaryLocalArgs 21 27).map
      (·.val ⟨frame (setLocal (seed++sweep) 48 ret),μ⟩)) = sweep := by
  apply List.ext_getElem
  · simp [selectorHighSeededDictionaryLocalArgs,hSweep]
  · intro i hi hj
    have hi' : i < 27 := by omega
    simp only [selectorHighSeededDictionaryLocalArgs,List.getElem_map,List.getElem_range,Expr.val]
    rw [seededDictionarySweepLoc hSeed hi',frame,List.getD_eq_getElem _ _ hj]

/-- Recover the sweep ABI from the original frame after arbitrary
modifications to the return scratch and heap. -/
theorem selectorHighSeededDictionarySweepArgs_of_locals
    (seed sweep : List ℤ) (hSeed : seed.length = 21) (hSweep : sweep.length = 27)
    (before : State) (hLoc : ∀ i ≠ 48, before.loc i = frame (seed++sweep) i) :
    ((selectorHighSeededDictionaryLocalArgs 21 27).map (·.val before)) = sweep := by
  rw [← seededDictionarySweepArgs seed sweep hSeed hSweep 0 before.mem]
  apply List.map_congr_left
  intro e he
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
  have hi' := List.mem_range.mp hi
  simp only [Expr.val,← update_frame_setLocal,Function.update_of_ne (show 21+i ≠ 48 by omega),
    hLoc (21+i) (by omega)]

/-- The tight seed postcondition passes through both place-table writes
to the sweep caller. The sweep consumes the actual generated place tables. -/
theorem selectorHighSeededDictionaryEntry_meets
    {lim : Limits} {P : Program} {d entry pSeed pPow pSweep n p2 p4 tSeed tSweep : ℕ}
    {seed sweep : List ℤ} {μ : ℕ → ℤ} {QSeed Q : ℤ → (ℕ → ℤ) → Prop}
    (he : P[entry]? = some (selectorHighSeededDictionaryEntryBody pSeed pPow pSweep))
    (hPow : P[pPow]? = some powTableBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hFour : 4 ≤ lim.word)
    (hSeedLen : seed.length = 21) (hSweepLen : sweep.length = 27)
    (hn : frame sweep 0 = (n : ℤ)) (hP₂ : frame sweep 7 = (p2 : ℤ))
    (hP₄ : frame sweep 8 = (p4 : ℤ))
    (hFit₂ : p2+n ≤ lim.space) (hFit₄ : p4+n ≤ lim.space)
    (hApart : Apart p2 n p4 n)
    (hWord : (4^n : ℕ) ≤ lim.word)
    (hSeed : Meets lim P pSeed (d+1) seed μ tSeed QSeed)
    (hSweep : ∀ ret seeded mem, QSeed ret seeded →
      Seg mem p2 (powList 2 n) → Seg mem p4 (powList 4 n) →
      SameOutside2 seeded mem p2 n p4 n →
      Meets lim P pSweep (d+1) sweep mem tSweep Q) :
    Meets lim P entry d (seed++sweep) μ (tSeed+2*powTableTime n+tSweep+62) Q := by
  have hPowWord (b : ℕ) (hb : b ≤ 4) (i : ℕ) (hi : i ≤ n) :
      ((b^i : ℕ) : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr ((Nat.pow_le_pow_left hb _).trans (Nat.pow_le_pow_right (by decide) hi))).trans hWord
  apply Meets.of_body he
  unfold selectorHighSeededDictionaryEntryBody
  refine Ends.seq (tSeed+23) (2*powTableTime n+tSweep+39) ?_ (by omega)
  refine Ends.callTo hSeed ?_ ⟨seededDictionaryLocals_safe _ _ _ _,selectorHighSeededDictionarySeedArgs seed sweep hSeedLen μ⟩
    hDepth (by rw [seededDictionaryLocals_cost]; omega)
  intro ret seeded hSeedPost
  refine Ends.seq (powTableTime n+5) (powTableTime n+tSweep+34) ?_ (by omega)
  refine Ends.callTo (powTable_meets (d := d+1) hPow hSpace hFit₂ (hPowWord 2 (by decide)))
    ?_ ?_ hDepth (by simp [Expr.cost,Nat.add_comm])
  · intro ret₂ mid ⟨hTwo,hKeepTwo⟩
    have hReset (r s : ℤ) : frame (setLocal (setLocal (seed++sweep) 48 r) 48 s) =
        frame (setLocal (seed++sweep) 48 s) := by
      simp only [← update_frame_setLocal,Function.update_idem]
    refine Ends.seq (powTableTime n+5) (tSweep+29) ?_ (by omega)
    refine Ends.callTo (powTable_meets (d := d+1) hPow hSpace hFit₄ (hPowWord 4 (by decide)))
      ?_ ?_ hDepth (by simp [Expr.cost,Nat.add_comm])
    · intro ret₄ mem ⟨hFour,hKeepFour⟩
      have hTwo' : Seg mem p2 (powList 2 n) := hTwo.congr (by
        intro i hi
        rw [length_powList] at hi
        exact hKeepFour _ (by unfold Apart Outside at *; omega))
      have hFrame : SameOutside2 seeded mem p2 n p4 n :=
        fun z hz => (hKeepFour z hz.2).trans (hKeepTwo z hz.1)
      refine Ends.callTo (hSweep ret seeded mem hSeedPost hTwo' hFour hFrame) ?_
        ⟨seededDictionaryLocals_safe _ _ _ _,?_⟩ hDepth
        (by rw [seededDictionaryLocals_cost]; omega)
      · intro r out hOut
        change Q (frame (setLocal _ 0 r) 0) out
        simpa only [← update_frame_setLocal,Function.update_self] using hOut
      · have hFrameLoc : frame (setLocal (setLocal (setLocal (seed++sweep) 48 ret) 48 ret₂) 48 ret₄) =
            frame (setLocal (seed++sweep) 48 ret₄) := by
          simp only [← update_frame_setLocal,Function.update_idem]
        rw [hFrameLoc]
        exact seededDictionarySweepArgs seed sweep hSeedLen hSweepLen ret₄ mem
    · refine ⟨by light_side,?_⟩
      simp only [List.map_cons,List.map_nil,Expr.val]
      rw [hReset]
      rw [seededDictionarySweepLoc hSeedLen (i := 8) (by decide),
        seededDictionarySweepLoc hSeedLen (i := 0) (by decide),hP₄,hn]
  · refine ⟨by light_side,?_⟩
    simp only [List.map_cons,List.map_nil,Expr.val]
    rw [seededDictionarySweepLoc hSeedLen (i := 7) (by decide),
      seededDictionarySweepLoc hSeedLen (i := 0) (by decide),hP₂,hn]

/-- The full-width radix table preparation preserves the exact
stage-zero row at every capped rank. -/
theorem selectorHighSeededDictionary_placeTables_keepSeed
    {seeded mem : ℕ → ℤ} {n count p2 p4 arena : ℕ}
    (hFrame : SameOutside2 seeded mem p2 n p4 n)
    (hTwo : Apart arena count p2 n) (hFour : Apart arena count p4 n)
    (value : Fin count → ℤ)
    (hValue : ∀ j : Fin count, seeded (arena+j.val) = value j) :
    ∀ j : Fin count, mem (arena+j.val) = value j := by
  intro j
  have hj := j.isLt
  refine (hFrame _ ⟨?_,?_⟩).trans (hValue j)
  · unfold Apart Outside at *
    omega
  · unfold Apart Outside at *
    omega

private theorem seededDictionaryLocals_reads (a : State) (ready : Set ℤ) (offset count : ℕ) :
    ∀ e ∈ selectorHighSeededDictionaryLocalArgs offset count, OracleNativeExpressionReads a ready e := by
  intro e he
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp he
  trivial

private theorem seededDictionaryCall_keepsLocal
    {lim : Limits} {P : Program} {d t p slot j : ℕ} {args : List Expr} {before after : State}
    (h : Exec lim P d (.call p args slot) before after t) (hj : j ≠ slot) :
    after.loc j = before.loc j := by
  cases h with | call _ _ _ _ => exact Function.update_of_ne hj _ _

private theorem seededDictionaryPowerPost
    {lim : Limits} {P : Program} {d t p slot base dst len : ℕ}
    {args : List Expr} {before after : State}
    (h : Exec lim P d (.call p args slot) before after t)
    (hCode : P[p]? = some powTableBody) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hFit : dst+len ≤ lim.space)
    (hWord : ∀ i ≤ len, ((base^i : ℕ) : ℤ) ≤ lim.word)
    (hArgs : args.map (·.val before) = [dst,len,base]) :
    Seg after.mem dst (powList base len) ∧ SameOutside before.mem after.mem dst len := by
  refine oracleLightNativeCall_post (T := powTableTime len)
    (Q := fun _ mem => Seg mem dst (powList base len) ∧ SameOutside before.mem mem dst len) ?_ h
  rw [hArgs]
  exact powTable_meets hCode hSpace hFit hWord

set_option maxHeartbeats 900000 in
/-- Follow the same four calls in an actual execution. The sweep receives
both exact place tables, the original seed postcondition, and the ready
spans for every array produced by the preceding calls. -/
theorem selectorHighSeededDictionaryEntry_withExtra_initialized
    {lim : Limits} {P : Program} {d t pSeed pPow pSweep n p2 p4 arena count : ℕ}
    {a b : State} {ready : Set ℤ} {seedCode sweepCode : Stmt}
    (hSeedCode : P[pSeed]? = some seedCode) (hPow : P[pPow]? = some powTableBody)
    (hSweepCode : P[pSweep]? = some sweepCode)
    (QSeed : (ℕ → ℤ) → Prop) (additional : Set ℤ)
    (hn : a.loc 21 = (n : ℤ)) (hP₂ : a.loc 28 = (p2 : ℤ)) (hP₄ : a.loc 29 = (p4 : ℤ))
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hFit₂ : p2+n ≤ lim.space) (hFit₄ : p4+n ≤ lim.space)
    (hApart : Apart p2 n p4 n) (hWord : (4^n : ℕ) ≤ lim.word)
    (h : Exec lim P d (selectorHighSeededDictionaryEntryBody pSeed pPow pSweep) a b t)
    (hSeed : ∀ {seeded fuel},
      Exec lim P (d+1) seedCode
        ⟨frame ((selectorHighSeededDictionaryLocalArgs 0 21).map (·.val a)),a.mem⟩ seeded fuel →
      ∃ live, OracleNativeInitializedExec lim P (d+1) seedCode
        ⟨frame ((selectorHighSeededDictionaryLocalArgs 0 21).map (·.val a)),a.mem⟩ seeded fuel ready live ∧
        oracleLightDenseSpan live arena count ∧ additional ⊆ live ∧ QSeed seeded.mem)
    (hSweep : ∀ {seeded before out fuel live},
      QSeed seeded → ready ⊆ live → additional ⊆ live → oracleLightDenseSpan live arena count →
      oracleLightDenseSpan live p2 n → oracleLightDenseSpan live p4 n →
      Seg before.mem p2 (powList 2 n) → Seg before.mem p4 (powList 4 n) →
      SameOutside2 seeded before.mem p2 n p4 n →
      (∀ i ≠ 48, before.loc i = a.loc i) →
      Exec lim P (d+1) sweepCode
        ⟨frame ((selectorHighSeededDictionaryLocalArgs 21 27).map (·.val before)),before.mem⟩ out fuel →
      ∃ final, OracleNativeInitializedExec lim P (d+1) sweepCode
        ⟨frame ((selectorHighSeededDictionaryLocalArgs 21 27).map (·.val before)),before.mem⟩ out fuel live final ∧
        oracleLightDenseSpan final arena (count*(n+1) : ℕ)) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighSeededDictionaryEntryBody pSeed pPow pSweep)
      a b t ready final ∧ oracleLightDenseSpan final arena (count*(n+1) : ℕ) := by
  unfold selectorHighSeededDictionaryEntryBody at h ⊢
  cases h with | seq hS hTail =>
  cases hTail with | seq hTwo hTail =>
  cases hTail with | seq hFour hRun =>
  have hSLoc (i : ℕ) (hi : i ≠ 48) := seededDictionaryCall_keepsLocal hS hi
  have hTwoLoc (i : ℕ) (hi : i ≠ 48) := (seededDictionaryCall_keepsLocal hTwo hi).trans (hSLoc i hi)
  have hFourLoc (i : ℕ) (hi : i ≠ 48) := (seededDictionaryCall_keepsLocal hFour hi).trans (hTwoLoc i hi)
  have hPowWord (base : ℕ) (hBase : base ≤ 4) (i : ℕ) (hi : i ≤ n) :
      ((base^i : ℕ) : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr ((Nat.pow_le_pow_left hBase _).trans (Nat.pow_le_pow_right (by decide) hi))).trans hWord
  have hTwoPost := seededDictionaryPowerPost hTwo hPow hSpace hFit₂ (hPowWord 2 (by decide))
    (by simp [Expr.val,hSLoc 28 (by decide),hSLoc 21 (by decide),hP₂,hn])
  have hFourPost := seededDictionaryPowerPost hFour hPow hSpace hFit₄ (hPowWord 4 (by decide))
    (by simp [Expr.val,hTwoLoc 29 (by decide),hTwoLoc 21 (by decide),hP₄,hn])
  cases hS with | call hSSafe hSCode hSD hSExec =>
  rw [hSeedCode,Option.some.injEq] at hSCode
  subst hSCode
  obtain ⟨liveSeed,hSTrack,hSeedSpan,hExtra,hSeedPost⟩ := hSeed hSExec
  cases hTwo with | call hTwoSafe hTwoCode hTwoD hTwoExec =>
  rw [hPow,Option.some.injEq] at hTwoCode
  subst hTwoCode
  obtain ⟨liveTwo,hTwoTrack,hTwoSpan⟩ := oracleLightPowTable_initialized (r := liveSeed) hTwoExec
  have hTwoSpan' : oracleLightDenseSpan liveTwo p2 n := by
    simpa [oracleLightDenseSpan,frame,Expr.val,hSLoc 28 (by decide),hSLoc 21 (by decide),hP₂,hn] using hTwoSpan
  cases hFour with | call hFourSafe hFourCode hFourD hFourExec =>
  rw [hPow,Option.some.injEq] at hFourCode
  subst hFourCode
  obtain ⟨liveFour,hFourTrack,hFourSpan⟩ := oracleLightPowTable_initialized (r := liveTwo) hFourExec
  have hFourSpan' : oracleLightDenseSpan liveFour p4 n := by
    simpa [oracleLightDenseSpan,frame,Expr.val,hTwoLoc 29 (by decide),hTwoLoc 21 (by decide),hP₄,hn] using hFourSpan
  have hTwoValue := hTwoPost.1.congr (by
    intro j hj
    have hLt : j < n := by simpa only [length_powList] using hj
    apply hFourPost.2
    unfold Apart at hApart
    unfold Outside
    omega)
  cases hRun with | call hRunSafe hRunCode hRunD hRunExec =>
  rw [hSweepCode,Option.some.injEq] at hRunCode
  subst hRunCode
  obtain ⟨final,hRunTrack,hOutput⟩ := hSweep hSeedPost
    (hSTrack.keeps.trans (hTwoTrack.keeps.trans hFourTrack.keeps))
    (hExtra.trans (hTwoTrack.keeps.trans hFourTrack.keeps))
    (fun j hj hj' => hFourTrack.keeps (hTwoTrack.keeps (hSeedSpan j hj hj')))
    (fun j hj hj' => hFourTrack.keeps (hTwoSpan' j hj hj')) hFourSpan'
    hTwoValue hFourPost.1 (fun z hz => (hFourPost.2 z hz.2).trans (hTwoPost.2 z hz.1))
    hFourLoc hRunExec
  refine ⟨final,.seq (.call hSSafe (seededDictionaryLocals_reads _ _ _ _) hSeedCode hSD hSTrack)
    (.seq (.call hTwoSafe ?_ hPow hTwoD hTwoTrack)
      (.seq (.call hFourSafe ?_ hPow hFourD hFourTrack)
        (.call hRunSafe (seededDictionaryLocals_reads _ _ _ _) hSweepCode hRunD hRunTrack))),hOutput⟩
  · simp [OracleNativeExpressionReads]
  · simp [OracleNativeExpressionReads]

set_option maxHeartbeats 900000 in
/-- Follow the same four calls in an actual execution. The sweep receives
both exact place tables, the original seed postcondition, and the ready
spans for every array produced by the preceding calls. -/
theorem selectorHighSeededDictionaryEntry_initialized
    {lim : Limits} {P : Program} {d t pSeed pPow pSweep n p2 p4 arena count : ℕ}
    {a b : State} {ready : Set ℤ} {seedCode sweepCode : Stmt}
    (hSeedCode : P[pSeed]? = some seedCode) (hPow : P[pPow]? = some powTableBody)
    (hSweepCode : P[pSweep]? = some sweepCode)
    (QSeed : (ℕ → ℤ) → Prop)
    (hn : a.loc 21 = (n : ℤ)) (hP₂ : a.loc 28 = (p2 : ℤ)) (hP₄ : a.loc 29 = (p4 : ℤ))
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hFit₂ : p2+n ≤ lim.space) (hFit₄ : p4+n ≤ lim.space)
    (hApart : Apart p2 n p4 n) (hWord : (4^n : ℕ) ≤ lim.word)
    (h : Exec lim P d (selectorHighSeededDictionaryEntryBody pSeed pPow pSweep) a b t)
    (hSeed : ∀ {seeded fuel},
      Exec lim P (d+1) seedCode
        ⟨frame ((selectorHighSeededDictionaryLocalArgs 0 21).map (·.val a)),a.mem⟩ seeded fuel →
      ∃ live, OracleNativeInitializedExec lim P (d+1) seedCode
        ⟨frame ((selectorHighSeededDictionaryLocalArgs 0 21).map (·.val a)),a.mem⟩ seeded fuel ready live ∧
        oracleLightDenseSpan live arena count ∧ QSeed seeded.mem)
    (hSweep : ∀ {seeded before out fuel live},
      QSeed seeded → ready ⊆ live → oracleLightDenseSpan live arena count →
      oracleLightDenseSpan live p2 n → oracleLightDenseSpan live p4 n →
      Seg before.mem p2 (powList 2 n) → Seg before.mem p4 (powList 4 n) →
      SameOutside2 seeded before.mem p2 n p4 n →
      (∀ i ≠ 48, before.loc i = a.loc i) →
      Exec lim P (d+1) sweepCode
        ⟨frame ((selectorHighSeededDictionaryLocalArgs 21 27).map (·.val before)),before.mem⟩ out fuel →
      ∃ final, OracleNativeInitializedExec lim P (d+1) sweepCode
        ⟨frame ((selectorHighSeededDictionaryLocalArgs 21 27).map (·.val before)),before.mem⟩ out fuel live final ∧
        oracleLightDenseSpan final arena (count*(n+1) : ℕ)) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighSeededDictionaryEntryBody pSeed pPow pSweep)
      a b t ready final ∧ oracleLightDenseSpan final arena (count*(n+1) : ℕ) := by
  apply selectorHighSeededDictionaryEntry_withExtra_initialized hSeedCode hPow hSweepCode QSeed ∅
    hn hP₂ hP₄ hSpace hFit₂ hFit₄ hApart hWord h
  · intro seeded fuel hExec
    obtain ⟨live,hTrack,hArena,hPost⟩ := hSeed hExec
    exact ⟨live,hTrack,hArena,Set.empty_subset _,hPost⟩
  · intro seeded before out fuel live hPost hReady _ hArena hTwo hFour hTwoSeg hFourSeg hFrame hLoc hExec
    exact hSweep hPost hReady hArena hTwo hFour hTwoSeg hFourSeg hFrame hLoc hExec

end APSPResearch

end

/-! ### merged from `OracleLightHighSeededDictionaryPair` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- The observation header is followed by two consecutive 48-word
seeded dictionary invocations. Slots 4 and 5 are return scratch. -/
def oracleLightHighSeededDictionaryPairBody (pLeft pRight pObserve : ℕ) : Stmt :=
  oracleLightHighDictionaryPairBody pLeft pRight pObserve
    (selectorHighSeededDictionaryLocalArgs 7 48) (selectorHighSeededDictionaryLocalArgs 55 48)

def oracleLightHighSeededDictionaryPairArgs (count dst ctx : ℕ) (left right : List ℤ) : List ℤ :=
  [(count : ℤ),dst,ctx,0,0,0,0]++left++right

theorem selectorHighDictionaryLocalArgs_span
    (header middle suffix : List ℤ) (offset : ℕ) (hPrefix : header.length = offset)
    (a : State) (hLoc : ∀ i < middle.length, a.loc (offset+i) = frame (header++middle++suffix) (offset+i)) :
    ((selectorHighSeededDictionaryLocalArgs offset middle.length).map (·.val a)) = middle := by
  apply List.ext_getElem
  · simp [selectorHighSeededDictionaryLocalArgs]
  intro i hi hj
  simp only [selectorHighSeededDictionaryLocalArgs,List.getElem_map,List.getElem_range,Expr.val,hLoc i hj,frame]
  rw [List.getD_append _ _ _ _ (by simp; omega),List.getD_append_right _ _ _ _ (by omega),
    hPrefix,Nat.add_sub_cancel_left,List.getD_eq_getElem _ _ hj]

private theorem highSeededPairArgs_left
    (count dst ctx : ℕ) (left right : List ℤ) (hLeft : left.length = 48) (μ : ℕ → ℤ) :
    ((selectorHighSeededDictionaryLocalArgs 7 48).map
      (·.val ⟨frame (oracleLightHighSeededDictionaryPairArgs count dst ctx left right),μ⟩)) = left := by
  rw [← hLeft]
  exact selectorHighDictionaryLocalArgs_span [(count : ℤ),dst,ctx,0,0,0,0] left right 7 rfl _ (by intros; rfl)

private theorem highSeededPairArgs_right
    (count dst ctx : ℕ) (left right : List ℤ) (hLeft : left.length = 48)
    (hRight : right.length = 48) (ret : ℤ) (μ : ℕ → ℤ) :
    ((selectorHighSeededDictionaryLocalArgs 55 48).map
      (·.val ⟨frame (setLocal (oracleLightHighSeededDictionaryPairArgs count dst ctx left right) 4 ret),μ⟩)) = right := by
  rw [← hRight]
  refine selectorHighDictionaryLocalArgs_span ([(count : ℤ),dst,ctx,0,0,0,0]++left) right [] 55
    (by simp [hLeft]) _ ?_
  intro i _
  simp only [oracleLightHighSeededDictionaryPairArgs,List.append_nil,← update_frame_setLocal,
    Function.update_of_ne (show 55+i ≠ 4 by omega)]

private theorem highSeededPairArgs_safe (lim : Limits) (a : State) (off len : ℕ) :
    ∀ e ∈ selectorHighSeededDictionaryLocalArgs off len, e.Safe lim a := by
  intro e he
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp he
  trivial

open Classical in
/-- The two verified dictionary values meet at the same rank. The
observation call preserves the declared backing cells for its consumer. -/
theorem oracleLightHighSeededDictionaryPair_meets
    {I G : Type} [Fintype I] [LinearOrder I] {L : ℕ} {lim : Limits} {P : Program}
    {d entry pLeft pRight pObserve pJob ctx left right dst fr tLeft tRight : ℕ} {μ : ℕ → ℤ}
    (position : (Fin L ⊕ Fin L) ≃ I)
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (A B : WalshOperandWords L → ℤ) (leftArgs rightArgs : List ℤ) (keep : ℕ → Prop)
    (he : P[entry]? = some (oracleLightHighSeededDictionaryPairBody pLeft pRight pObserve))
    (ho : P[pObserve]? = some (walshDenseSweepBody pJob))
    (hj : P[pJob]? = some oracleLightHighObservationBody)
    (hDepth : d+1 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hFr : fr ≤ lim.space) (hCtx : ctx+2 ≤ fr)
    (hLeftLen : leftArgs.length = 48) (hRightLen : rightArgs.length = 48) :
    let count := ∑ code, alignedMaskBlockSize sites cap code
    let rank := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let u := fun j : Fin count => highWalshLeftDictionary A ((rank.symm j).val ∘ position)
    let v := fun j : Fin count => highWalshRightDictionary B ((rank.symm j).val ∘ position)
    left+count ≤ fr → right+count ≤ fr → dst+count ≤ fr →
    Apart dst count ctx 2 → Apart dst count left count → Apart dst count right count →
    (∀ z, keep z → z < fr ∧ Outside dst count z) →
    (∀ j : Fin count, |u j| ≤ lim.word ∧ |v j| ≤ lim.word ∧ |u j*v j| ≤ lim.word) →
    Meets lim P pLeft (d+1) leftArgs μ tLeft
      (fun _ out => (∀ j : Fin count, out (left+j.val) = u j) ∧ ∀ z, keep z → out z = μ z) →
    (∀ mem,
      (∀ j : Fin count, mem (left+j.val) = u j) → (∀ z, keep z → mem z = μ z) →
      Meets lim P pRight (d+1) rightArgs mem tRight
        (fun _ out => (∀ j : Fin count, out (left+j.val) = u j ∧ out (right+j.val) = v j) ∧
          out ctx = left ∧ out (ctx+1) = right ∧ ∀ z, keep z → out z = μ z)) →
    Meets lim P entry d (oracleLightHighSeededDictionaryPairArgs count dst ctx leftArgs rightArgs) μ
      (tLeft+tRight+walshDenseSweepTime count 45+106)
      (fun ret out => ret = count ∧ (∀ j : Fin count, out (dst+j.val) = u j*v j) ∧
        ∀ z, keep z → out z = μ z) := by
  intro count rank u v hLeft hRight hDst hDC hDL hDR hKeep hWord hLeftRun hRightRun
  refine (oracleLightHighDictionaryPair_meets (d := d)
    (a := oracleLightHighSeededDictionaryPairArgs count dst ctx leftArgs rightArgs) (μ := μ) (R := fun _ out =>
      (∀ j : Fin count, out (left+j.val) = u j ∧ out (right+j.val) = v j) ∧
      out ctx = left ∧ out (ctx+1) = right ∧ ∀ z, keep z → out z = μ z)
    (tRight := tRight) (tObserve := walshDenseSweepTime count 45)
    (Q := fun ret out => ret = count ∧ (∀ j : Fin count, out (dst+j.val) = u j*v j) ∧
      ∀ z, keep z → out z = μ z) he (by omega) hOne (highSeededPairArgs_safe _ _ _ _)
    (by rw [highSeededPairArgs_left _ _ _ _ _ hLeftLen]; exact hLeftRun) ?_ ?_).mono ?_ (fun _ _ h => h)
  · intro ret mem hMem
    refine ⟨highSeededPairArgs_safe _ _ _ _,?_⟩
    rw [highSeededPairArgs_right _ _ _ _ _ hLeftLen hRightLen]
    exact hRightRun mem hMem.1 hMem.2
  · intro ret mem hMem
    have hObserve := oracleLightHighDictionaryObservation_meets (d := d+1) position sites cap A B
      ho hj (by omega) hSpace hOne hFr hCtx hMem.2.1 hMem.2.2.1 hLeft hRight hDst hDC hDL hDR
      (fun j => ⟨(hMem.1 j).1,(hMem.1 j).2,(hWord j).1,(hWord j).2.1,(hWord j).2.2⟩)
    simp only [oracleLightHighSeededDictionaryPairArgs,frame,List.cons_append,List.nil_append]
    exact hObserve.mono le_rfl (fun _ _ h => ⟨h.1,h.2.1,fun z hz =>
      (h.2.2 z (hKeep z hz).1 (hKeep z hz).2).trans (hMem.2.2.2 z hz)⟩)
  · simp [selectorHighSeededDictionaryLocalArgs,List.map_map,Expr.cost,Function.comp_def]
    omega

private theorem highSeededPairLastLayer {live : Set ℤ} {arena count n : ℕ}
    (h : oracleLightDenseSpan live arena (count*(n+1) : ℕ)) :
    oracleLightDenseSpan live (arena+count*n : ℕ) count := by
  intro j hj hj'
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_add,mul_one] at h
  convert h ((count : ℤ)*n+j) (by positivity) (by omega) using 1
  push_cast
  ring

private theorem highSeededPairArgs_reads (a : State) (live : Set ℤ) (off len : ℕ) :
    ∀ e ∈ selectorHighSeededDictionaryLocalArgs off len, OracleNativeExpressionReads a live e := by
  intro e he
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp he
  trivial

/-- The sweep reads the final layers of the two seeded dictionaries. The
earlier coordinate layers can stay in the same arenas. -/
theorem oracleLightHighSeededDictionaryPair_initialized
    {lim : Limits} {P : Program} {d t pLeft pRight pObserve pJob ctx left right dst count n
      pLSeed pLPow pLSweep pRSeed pRPow pRSweep : ℕ}
    {μ : ℕ → ℤ} {out : State} {ready : Set ℤ}
    (leftArgs rightArgs : List ℤ) (hLeftLen : leftArgs.length = 48) (hRightLen : rightArgs.length = 48)
    (hLeft : P[pLeft]? = some (selectorHighSeededDictionaryEntryBody pLSeed pLPow pLSweep))
    (hRight : P[pRight]? = some (selectorHighSeededDictionaryEntryBody pRSeed pRPow pRSweep))
    (hObs : P[pObserve]? = some (walshDenseSweepBody pJob))
    (hJob : P[pJob]? = some oracleLightHighObservationBody)
    (hCtxReady : oracleLightDenseSpan ready ctx 2)
    (hApart : Apart dst count ctx 2)
    (h : Exec lim P d (oracleLightHighSeededDictionaryPairBody pLeft pRight pObserve)
      ⟨frame (oracleLightHighSeededDictionaryPairArgs count dst ctx leftArgs rightArgs),μ⟩ out t)
    (hInitL : ∀ {ret fuel},
      Exec lim P (d+1) (selectorHighSeededDictionaryEntryBody pLSeed pLPow pLSweep)
        ⟨frame leftArgs,μ⟩ ret fuel →
      ∃ next, OracleNativeInitializedExec lim P (d+1) (selectorHighSeededDictionaryEntryBody pLSeed pLPow pLSweep)
        ⟨frame leftArgs,μ⟩ ret fuel ready next ∧
        oracleLightDenseSpan next left (count*(n+1) : ℕ))
    (hInitR : ∀ {mem ret fuel live},
      ready ⊆ live → oracleLightDenseSpan live (left+count*n : ℕ) count →
      Exec lim P (d+1) (selectorHighSeededDictionaryEntryBody pRSeed pRPow pRSweep)
        ⟨frame rightArgs,mem⟩ ret fuel →
      ∃ next, OracleNativeInitializedExec lim P (d+1) (selectorHighSeededDictionaryEntryBody pRSeed pRPow pRSweep)
        ⟨frame rightArgs,mem⟩ ret fuel live next ∧
        oracleLightDenseSpan next right (count*(n+1) : ℕ) ∧
        ret.mem ctx = ((left+count*n : ℕ) : ℤ) ∧ ret.mem (ctx+1) = ((right+count*n : ℕ) : ℤ)) :
    ∃ final, OracleNativeInitializedExec lim P d (oracleLightHighSeededDictionaryPairBody pLeft pRight pObserve)
      ⟨frame (oracleLightHighSeededDictionaryPairArgs count dst ctx leftArgs rightArgs),μ⟩ out t ready final ∧
      oracleLightDenseSpan final dst count := by
  unfold oracleLightHighSeededDictionaryPairBody at h ⊢
  refine oracleLightHighDictionaryPair_initialized (left := left+count*n) (right := right+count*n)
    hLeft hRight hObs hJob (by rfl) (by rfl) (by rfl) hCtxReady hApart h
    (highSeededPairArgs_reads _ _ _ _) ?_ ?_
  · intro ret fuel hExec
    rw [highSeededPairArgs_left _ _ _ _ _ hLeftLen] at hExec ⊢
    obtain ⟨next,hTrack,hSpan⟩ := hInitL hExec
    exact ⟨next,hTrack,highSeededPairLastLayer hSpan⟩
  · intro before ret fuel live hIncl hLeftSpan hLoc hExec
    have hArgs : ((selectorHighSeededDictionaryLocalArgs 55 48).map (·.val before)) = rightArgs := by
      rw [← highSeededPairArgs_right count dst ctx leftArgs rightArgs hLeftLen hRightLen 0 before.mem]
      apply List.map_congr_left
      intro e he
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
      have hNe : 55+i ≠ 4 := by omega
      simp only [Expr.val,← update_frame_setLocal,Function.update_of_ne hNe,hLoc _ hNe]
    refine ⟨highSeededPairArgs_reads _ _ _ _,?_⟩
    rw [hArgs] at hExec ⊢
    obtain ⟨next,hTrack,hSpan,hl,hr⟩ := hInitR hIncl hLeftSpan hExec
    exact ⟨next,hTrack,highSeededPairLastLayer hSpan,hl,hr⟩

end APSPResearch

end

/-! ### merged from `OracleLightHighSeededZeta` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Produce the observation array once, then consume it directly in the
existing scaled seed and zeta worker. The 13-word zeta frame precedes
the 103-word seeded pair frame. -/
def oracleLightHighSeededZetaBody (pPair pZeta : ℕ) : Stmt :=
  .call pPair (selectorHighSeededDictionaryLocalArgs 13 103) 116 ;;
  .call pZeta (selectorHighSeededDictionaryLocalArgs 0 13) 0

private theorem highSeededZetaArgs_safe (lim : Limits) (a : State) (off len : ℕ) :
    ∀ e ∈ selectorHighSeededDictionaryLocalArgs off len, e.Safe lim a := by
  intro e he
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp he
  trivial

private theorem highSeededZetaArgs_reads (a : State) (live : Set ℤ) (off len : ℕ) :
    ∀ e ∈ selectorHighSeededDictionaryLocalArgs off len, OracleNativeExpressionReads a live e := by
  intro e he
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp he
  trivial

private theorem highSeededZetaArgs_pair (zeta pair : List ℤ)
    (hZeta : zeta.length = 13) (hPair : pair.length = 103) (μ : ℕ → ℤ) :
    ((selectorHighSeededDictionaryLocalArgs 13 103).map (·.val ⟨frame (zeta++pair),μ⟩)) = pair := by
  rw [← hPair]
  exact selectorHighDictionaryLocalArgs_span zeta pair [] 13 hZeta _
    (by intro i hi; simp only [List.append_nil])

private theorem highSeededZetaArgs_zeta (zeta pair : List ℤ)
    (hZeta : zeta.length = 13) (ret : ℤ) (μ : ℕ → ℤ) :
    ((selectorHighSeededDictionaryLocalArgs 0 13).map
      (·.val ⟨Function.update (frame (zeta++pair)) 116 ret,μ⟩)) = zeta := by
  rw [← hZeta]
  refine selectorHighDictionaryLocalArgs_span [] zeta pair 0 rfl _ ?_
  intro i hi
  have hNe : i ≠ 116 := by omega
  simp only [List.nil_append,zero_add,Function.update_of_ne hNe]

/-- The pair's exact observation postcondition supplies the input of the
existing zeta theorem. Both calls are charged exactly once. -/
theorem oracleLightHighSeededZeta_meets
    {lim : Limits} {P : Program} {d entry pPair pZeta tPair tZeta : ℕ}
    {μ : ℕ → ℤ} {Observed Zeta : ℤ → (ℕ → ℤ) → Prop}
    (zeta pair : List ℤ) (hZeta : zeta.length = 13) (hPair : pair.length = 103)
    (he : P[entry]? = some (oracleLightHighSeededZetaBody pPair pZeta))
    (hDepth : d < lim.depth)
    (hProduce : Meets lim P pPair (d+1) pair μ tPair Observed)
    (hRun : ∀ ret mem, Observed ret mem → Meets lim P pZeta (d+1) zeta mem tZeta Zeta) :
    Meets lim P entry d (zeta++pair) μ (tPair+tZeta+120) Zeta := by
  apply Meets.of_body he
  unfold oracleLightHighSeededZetaBody
  refine Ends.seq (tPair+105) (tZeta+15) ?_ (by omega)
  refine Ends.callTo hProduce ?_
    ⟨highSeededZetaArgs_safe _ _ _ _,highSeededZetaArgs_pair zeta pair hZeta hPair μ⟩ hDepth ?_
  · intro ret mem hMem
    refine Ends.callTo (hRun ret mem hMem) ?_ ⟨highSeededZetaArgs_safe _ _ _ _,?_⟩ hDepth ?_
    · intro r out hOut
      change Zeta (frame (setLocal _ 0 r) 0) out
      simpa only [← update_frame_setLocal,Function.update_self] using hOut
    · simpa only [← update_frame_setLocal] using highSeededZetaArgs_zeta zeta pair hZeta ret mem
    · simp [selectorHighSeededDictionaryLocalArgs,List.map_map,Expr.cost,Function.comp_def]
      omega
  · simp [selectorHighSeededDictionaryLocalArgs,List.map_map,Expr.cost,Function.comp_def]
    omega

/-- Follow the real pair and zeta calls. The first call's semantic
postcondition and newly initialized observation cells both reach the
consumer. -/
theorem oracleLightHighSeededZeta_initialized
    {lim : Limits} {P : Program} {d t pPair pZeta pLeft pRight pObserve tPair values count finalBase : ℕ}
    {μ : ℕ → ℤ} {out : State} {ready : Set ℤ}
    {Observed : ℤ → (ℕ → ℤ) → Prop} (Zeta : (ℕ → ℤ) → Prop)
    (zeta pair : List ℤ) (hZeta : zeta.length = 13) (hPair : pair.length = 103)
    (hPairCode : P[pPair]? = some (oracleLightHighSeededDictionaryPairBody pLeft pRight pObserve))
    (hZetaCode : P[pZeta]? = some oracleLightLCMSeedZetaBody)
    (h : Exec lim P d (oracleLightHighSeededZetaBody pPair pZeta)
      ⟨frame (zeta++pair),μ⟩ out t)
    (hProduce : Meets lim P pPair (d+1) pair μ tPair Observed)
    (hTrackPair : ∀ {mid fuel},
      Exec lim P (d+1) (oracleLightHighSeededDictionaryPairBody pLeft pRight pObserve)
        ⟨frame pair,μ⟩ mid fuel →
      ∃ live, OracleNativeInitializedExec lim P (d+1)
        (oracleLightHighSeededDictionaryPairBody pLeft pRight pObserve)
        ⟨frame pair,μ⟩ mid fuel ready live ∧ oracleLightDenseSpan live values count)
    (hTrackZeta : ∀ ret mem live,
      Observed ret mem → ready ⊆ live → oracleLightDenseSpan live values count →
      ∃ last fuel final, OracleNativeInitializedExec lim P (d+1) oracleLightLCMSeedZetaBody
        ⟨frame zeta,mem⟩ last fuel live final ∧
        oracleLightDenseSpan final finalBase count ∧ Zeta last.mem) :
    ∃ final, OracleNativeInitializedExec lim P d (oracleLightHighSeededZetaBody pPair pZeta)
      ⟨frame (zeta++pair),μ⟩ out t ready final ∧
      oracleLightDenseSpan final finalBase count ∧ Zeta out.mem := by
  unfold oracleLightHighSeededZetaBody at h ⊢
  cases h with | seq hFirst hSecond =>
  have hPost := oracleLightNativeCall_post (Q := Observed)
    (by rwa [highSeededZetaArgs_pair zeta pair hZeta hPair μ]) hFirst
  cases hFirst with | call hSafe hCode hDepth hRun =>
  rw [hPairCode,Option.some.injEq] at hCode
  subst hCode
  rw [highSeededZetaArgs_pair zeta pair hZeta hPair μ] at hRun
  obtain ⟨live,hFirstTrack,hReady⟩ := hTrackPair hRun
  obtain ⟨last,fuel,final,hLast,hSpan,hZetaPost⟩ :=
    hTrackZeta _ _ live hPost hFirstTrack.keeps hReady
  cases hSecond with | call hSafe' hCode' hDepth' hRun' =>
  rw [hZetaCode,Option.some.injEq] at hCode'
  subst hCode'
  rw [highSeededZetaArgs_zeta zeta pair hZeta] at hRun'
  obtain ⟨rfl,rfl⟩ := oracleNativeExec_unique hLast.exec hRun'
  refine ⟨final,.seq (.call (r' := live) hSafe (highSeededZetaArgs_reads _ _ _ _) hPairCode hDepth ?_)
    (.call (r := live) hSafe' (highSeededZetaArgs_reads _ _ _ _) hZetaCode hDepth' ?_),hSpan,hZetaPost⟩
  · rwa [highSeededZetaArgs_pair zeta pair hZeta hPair μ]
  · rwa [highSeededZetaArgs_zeta zeta pair hZeta]

/-- The four backing regions read by the scaled seed and the zeta passes. -/
def oracleLightHighSeededZetaBacking (powers bits orders count links linkLen zeroCell z : ℕ) : Prop :=
  ¬ Outside powers bits z ∨ ¬ Outside orders count z ∨ ¬ Outside links linkLen z ∨ z = zeroCell

/-- The pair postcondition preserves every zeta input except the
observation values it intentionally produces. Initialization follows
from the pair's enlarged live set. -/
theorem oracleLightHighSeededZetaBacking_fromPair
    {μ mem : ℕ → ℤ} {ready live : Set ℤ}
    {powers bits orders count links linkLen zeroCell values : ℕ}
    (order : Fin count → ℤ) (observe : Fin count → ℤ) (pointer : Fin linkLen → ℤ)
    (hKeep : ∀ z, oracleLightHighSeededZetaBacking powers bits orders count links linkLen zeroCell z →
      mem z = μ z)
    (hPow : Seg μ powers (powList 2 bits))
    (hOrders : ∀ j : Fin count, μ (orders+j.val) = order j)
    (hLinks : ∀ j : Fin linkLen, μ (links+j.val) = pointer j)
    (hZero : μ zeroCell = 0)
    (hObs : ∀ j : Fin count, mem (values+j.val) = observe j)
    (hIncl : ready ⊆ live)
    (hPowReady : oracleLightDenseSpan ready powers bits)
    (hOrderReady : oracleLightDenseSpan ready orders count)
    (hLinkReady : oracleLightDenseSpan ready links linkLen)
    (hZeroReady : (zeroCell : ℤ) ∈ ready)
    (hObsReady : oracleLightDenseSpan live values count) :
    Seg mem powers (powList 2 bits) ∧
    (∀ j : Fin count, mem (orders+j.val) = order j ∧ mem (values+j.val) = observe j) ∧
    (∀ j : Fin linkLen, mem (links+j.val) = pointer j) ∧ mem zeroCell = 0 ∧
    oracleLightDenseSpan live powers bits ∧ oracleLightDenseSpan live orders count ∧
    oracleLightDenseSpan live values count ∧ oracleLightDenseSpan live links linkLen ∧
    (zeroCell : ℤ) ∈ live := by
  have hInside {base len : ℕ} (j : Fin len) : ¬ Outside base len (base+j.val) := by
    have hj := j.isLt
    unfold Outside
    omega
  refine ⟨hPow.congr ?_,?_,?_,(hKeep _ (Or.inr (Or.inr (Or.inr rfl)))).trans hZero,
    fun j hj hj' => hIncl (hPowReady j hj hj'),
    fun j hj hj' => hIncl (hOrderReady j hj hj'),hObsReady,
    fun j hj hj' => hIncl (hLinkReady j hj hj'),hIncl hZeroReady⟩
  · intro j hj
    have hj' : j < bits := by simpa only [length_powList] using hj
    exact hKeep _ (Or.inl (hInside ⟨j,hj'⟩))
  · intro j
    exact ⟨(hKeep _ (Or.inr (Or.inl (hInside j)))).trans (hOrders j),hObs j⟩
  · intro j
    exact (hKeep _ (Or.inr (Or.inr (Or.inl (hInside j))))).trans (hLinks j)

open Classical in
/-- Instantiate the existing seed-and-zeta worker directly with the
pair's ranked observations and preserved inputs. -/
theorem oracleLightHighSeededZetaWorker_initialized {I G : Type} [Fintype I] [LinearOrder I]
    {lim : Limits} {suffix : Program} {d n powers scratch weightBase orders values t a dst links zeroCell : ℕ}
    {μ mem : ℕ → ℤ} {ready live : Set ℤ}
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (query : I → Option (Bool × Bool)) (observe : (I → Option (Bool × Bool)) → ℤ) (B : ℤ)
    (hn : 0 < n) :
    let count := ∑ code, alignedMaskBlockSize sites cap code
    let H := Fintype.card (alignedBasePrivateSites query)
    let baseline := (ordinaryLeafSites query).card
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let leaf := fun j : Fin count => (ranking.symm j).val
    let seed := alignedSharedScaledRedistributionSeed (Nat.lcmUpto H) baseline a t observe
    let fallback : {base // AlignedBaseWithinCaps sites cap base} :=
      ⟨fun _ => some (false,false),by intro group; simp⟩
    let lookup := fun base => if h : AlignedBaseWithinCaps sites cap base then ranking ⟨base,h⟩ else ranking fallback
    let schedule := (Finset.univ.sort : List I).reverse
    let passes := schedule.length
    let bits := walshRedistributionWeightBits H
    H ≤ 6*(Nat.log 2 n+1) →
    d+5 < lim.depth →
    scratch+(Nat.log 2 (2^(10*H)+1)+2) ≤ lim.space →
    powers+bits ≤ scratch →
    weightBase+(H+1)^2 ≤ scratch →
    Apart weightBase ((H+1)^2) powers bits →
    (lim.space : ℤ) ≤ lim.word → (2*n : ℤ)^132 ≤ lim.word →
    Seg μ powers (powList 2 bits) →
    a ≤ t → a ≤ H → (t : ℤ) ≤ lim.word →
    orders+count ≤ scratch → values+count ≤ scratch → dst+count ≤ lim.space →
    Apart orders count weightBase ((H+1)^2) → Apart values count weightBase ((H+1)^2) →
    Apart dst count orders count → Apart dst count values count →
    Apart dst (count*(passes+1)) weightBase ((H+1)^2) →
    Apart dst (count*(passes+1)) powers bits →
    (∀ j : Fin count, μ (orders+j.val) = (((ordinaryLeafSites (leaf j)).card-baseline : ℕ) : ℤ) ∧
      |observe (leaf j)| ≤ lim.word ∧ (Nat.lcmUpto H : ℤ)*|observe (leaf j)| ≤ lim.word) →
    links+5*count*passes ≤ scratch → dst+count*(passes+1) ≤ lim.space →
    Apart dst (count*(passes+1)) links (5*count*passes) →
    Apart links (5*count*passes) weightBase ((H+1)^2) →
    (5*count : ℕ) ≤ lim.word → (5 : ℤ) ≤ lim.word → (passes : ℤ)+1 ≤ lim.word →
    0 ≤ B → 5^passes*B ≤ lim.word →
    (zeroCell < scratch ∧ Outside dst (count*(passes+1)) zeroCell ∧
      Outside weightBase ((H+1)^2) zeroCell ∧ μ zeroCell = 0) →
    (∀ i : Fin count, |seed (leaf i)| ≤ B) →
    (∀ k (hk : k < passes) (i : Fin count) (j : Fin 5),
      μ (links+5*count*k+(5*i.val+j.val)) =
        (highZetaRankAddress leaf lookup schedule[k] (dst+count*k) zeroCell i j : ℤ)) →
    (∀ j : Fin count, mem (values+j.val) = observe (leaf j)) →
    (∀ z, oracleLightHighSeededZetaBacking powers bits orders count links (5*count*passes) zeroCell z →
      mem z = μ z) →
    ready ⊆ live →
    oracleLightDenseSpan ready powers bits → oracleLightDenseSpan ready orders count →
    oracleLightDenseSpan ready links (5*count*passes : ℕ) → (zeroCell : ℤ) ∈ ready →
    oracleLightDenseSpan live values count →
    ∃ out time final,
      time ≤ oracleLightLCMSeedEntryTime H count+selectorHighZetaScheduleTime count passes+40 ∧
      OracleNativeInitializedExec lim (oracleLightLCMSeedZetaProcedures ++ suffix) d oracleLightLCMSeedZetaBody
        ⟨frame [H,powers,bits,scratch,weightBase,count,orders,values,t,a,dst,passes,links],mem⟩ out time live final ∧
      oracleLightDenseSpan final (dst+count*passes : ℕ) count ∧
      (∀ i : Fin count, out.mem (dst+count*passes+i.val) =
        (alignedCappedZetaTable sites cap seed).get i) ∧
      (∀ z < scratch, Outside dst (count*(passes+1)) z →
        Outside weightBase ((H+1)^2) z → out.mem z = mem z) := by
  intro count H baseline ranking leaf seed fallback lookup schedule passes bits hH hDepth hFree
    hPowers hWeights hWP hSpace hWord hPow hat haH hT hOrders hValues hDst hOW hVW hDO hDV hDW hDP
    hRows hLinkEnd hArena hAL hLW hSmall hFive hPassWord hB hBudget hZero hSeed hLinks hObs hKeep
    hIncl hPowReady hOrderReady hLinkReady hZeroReady hObsReady
  obtain ⟨hPow',hRows',hLink',hZero',hPowLive,hOrderLive,hObsLive,hLinkLive,hZeroLive⟩ :=
    oracleLightHighSeededZetaBacking_fromPair (μ := μ) (mem := mem)
      (fun j => (((ordinaryLeafSites (leaf j)).card-baseline : ℕ) : ℤ))
      (fun j => observe (leaf j)) (fun j => μ (links+j.val))
      hKeep hPow (fun j => (hRows j).1) (fun _ => rfl) hZero.2.2.2 hObs
      hIncl hPowReady hOrderReady hLinkReady hZeroReady hObsReady
  refine oracleLightLCMCappedSeedZeta_initialized (suffix := suffix) sites cap query observe B hn
    hH hDepth hFree hPowers hWeights hWP hSpace hWord hPow' hat haH hT hOrders hValues hDst
    hOW hVW hDO hDV hDW hDP (fun j => ⟨(hRows' j).1,(hRows' j).2,(hRows j).2.1,(hRows j).2.2⟩)
    hLinkEnd hArena hAL hLW hSmall hFive hPassWord hB hBudget
    ⟨hZero.1,hZero.2.1,hZero.2.2.1,hZero'⟩ hSeed ?_ hPowLive hOrderLive hObsLive hLinkLive hZeroLive
  intro k hk i j
  have hRow : 5*i.val+j.val < 5*count := by have := i.isLt; have := j.isLt; omega
  have hLayer := Nat.mul_le_mul_left (5*count) (show k+1 ≤ passes from Nat.succ_le_of_lt hk)
  rw [Nat.mul_succ] at hLayer
  have hOffset : 5*count*k+(5*i.val+j.val) < 5*count*passes :=
    (Nat.add_lt_add_left hRow _).trans_le hLayer
  have hMem := hLink' ⟨_,hOffset⟩
  rw [← Nat.add_assoc] at hMem
  exact hMem.trans (hLinks k hk i j)

open Classical in
/-- The routed reads of the initialized final layer yield the
LCM-scaled high numerator at the canonical capped addresses. -/
theorem oracleLightHighSeededZeta_rankedReads {I G : Type} [Fintype I] [LinearOrder I]
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (query : I → Option (Bool × Bool)) (a t : ℕ) (hat : a ≤ t)
    (observe : (I → Option (Bool × Bool)) → ℤ)
    (base : ℕ) (mem : ℕ → ℤ) (ready : Set ℤ)
    (hc : ∀ key : AlignedHighBoxKey (alignedBasePrivateSites query) a,
      AlignedBaseWithinCaps sites cap
        ((alignedDescendantEquiv query).symm ((alignedTargetOrderEquiv a).symm key).val).val) :
    let count := ∑ code, alignedMaskBlockSize sites cap code
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let H := Fintype.card (alignedBasePrivateSites query)
    let seed := alignedSharedScaledRedistributionSeed (Nat.lcmUpto H) (ordinaryLeafSites query).card a t observe
    let addr := fun key => base+(ranking ⟨_,hc key⟩).val
    oracleLightDenseSpan ready base count →
    (∀ j : Fin count, mem (base+j.val) = (alignedCappedZetaTable sites cap seed).get j) →
    (∀ key, (addr key : ℤ) ∈ ready) ∧
    (∑ key, mem (addr key)) =
      (Nat.lcmUpto H : ℤ) *
        ∑ u ∈ Finset.univ.filter
          (fun u : alignedBasePrivateSites query → Option (Bool × Bool) =>
            t ≤ (ordinaryLeafSites u).card), observe ((alignedDescendantEquiv query).symm u).val := by
  intro count ranking H seed addr hReady hTable
  constructor
  · intro key
    let j := ranking ⟨_,hc key⟩
    change ((base+j.val : ℕ) : ℤ) ∈ ready
    push_cast
    exact hReady j.val (by positivity) (by exact_mod_cast j.isLt)
  · have hSum := alignedSharedRedistribution_lcmKeySum sites cap query a t hat observe hc
    dsimp only at hSum
    rw [← hSum]
    apply Finset.sum_congr rfl
    intro key _
    exact hTable (ranking ⟨_,hc key⟩)

end APSPResearch

end

/-! ### merged from `SelectorTranslatedNormalize` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light
open scoped Matrix
open APSP.PriceCertificate (binaryLocatorIndex binaryLocatorGood goodRestriction)

open Classical in
/-- Recover the integer locator product from separate low and high
regional sums, with every scheduled cutoff and run retained. -/
theorem selectorRegionalLowHigh_exactQuotient {M k : ℕ} {Region : Type*}
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : WalshBandTransform ℤ M k) (QL QR : WalshBandBlock M k)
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
    let factors (i : Fin shiftsL.length) (j : Fin shiftsR.length) (run : ℤ) :=
      let left' := walshCachedRegionalCatalogBand left
        (walshCatalogBlock good codes rfl) (walshCatalogSlot codes) routesL routesR shiftsL shiftsR i j
      let right' := walshTranslatedBand right (shiftsL.get i) (shiftsR.get j)
      let leftRaw := walshRegionalCrop regions sites capL capR
        (fun w => walshGlobalOperand false good Γ Ξ left' run w.1 w.2)
      let rightRaw := walshRegionalCrop regions sites capR capL
        (fun w => walshGlobalOperand true good Γ Ξ (walshTransformBand right') run w.1 w.2)
      lowRunRawFactors (fun a b => leftRaw (a,b)) (fun a b => rightRaw (a,b))
        QL QR normalL normalR signsL signsR
    let runs := Finset.Icc (-((M+k : ℕ) : ℤ)) (M+k : ℕ)
    let low := ∑ i : Fin shiftsL.length, ∑ j : Fin shiftsR.length, ∑ run ∈ runs,
      lowRunNumerator (factors i j run) (cutoff i j run)
    let high := ∑ i : Fin shiftsL.length, ∑ j : Fin shiftsR.length, ∑ run ∈ runs,
      highRunNumerator (factors i j run) (cutoff i j run)
    let expected := ∑ h, left QL normalL aL h * right QR normalR aR h
    low+high = 4^(M+k)*expected ∧ (low+high)/4^(M+k) = expected := by
  intro signsL signsR codes routesL routesR factors runs low high expected
  have hSum : low+high = 4^(M+k)*expected := by
    unfold low high
    simp only [← Finset.sum_add_distrib]
    exact walshRegionalSortedCatalogLowHigh_correct good Γ Ξ left right QL QR
      hL hR hgL hgR hrL hrR normalL normalR aL aR shiftsL shiftsR regions sites capL capR
      cutoff coverL coverR
  refine ⟨hSum,?_⟩
  rw [hSum,mul_comm,Int.mul_ediv_cancel]
  positivity

/-- Combine the signed contributions before calling the exact quotient
routine on the nonnegative scaled result. -/
def selectorTranslatedNormalizeBody (pQuot : ℕ) : Stmt :=
  .call pQuot [v 0 +' v 1,v 2,v 3,v 4] 0

theorem selectorTranslatedNormalize_meets
    {lim : Limits} {P : Program} {entry pQuot d scale powers bits expected : ℕ}
    {μ : ℕ → ℤ} {low high : ℤ}
    (he : P[entry]? = some (selectorTranslatedNormalizeBody pQuot))
    (hq : P[pQuot]? = some exactQuotientBody)
    (hDepth : d < lim.depth)
    (hScale : 0 < scale) (hExpected : expected < 2^bits)
    (hPowers : Seg μ powers (powList 2 bits))
    (hFit : powers+bits ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hWord : (scale : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hLow : |low| ≤ lim.word) (hHigh : |high| ≤ lim.word)
    (hSum : low+high = (scale : ℤ)*expected) :
    Meets lim P entry d [low,high,scale,powers,bits] μ (exactQuotientTime bits+25)
      (fun ret out => ret = (expected : ℤ) ∧ out = μ) := by
  have hUpper : (expected : ℤ) ≤ (2 : ℤ)^bits := by exact_mod_cast hExpected.le
  have hProduct : (scale : ℤ)*(expected : ℤ) ≤ lim.word :=
    (mul_le_mul_of_nonneg_left hUpper (by positivity)).trans hWord
  have hNonneg : 0 ≤ (scale : ℤ)*(expected : ℤ) := by positivity
  have hPower : (1 : ℤ) ≤ (2 : ℤ)^bits := one_le_pow₀ (by norm_num)
  have hScaleWord : (scale : ℤ) ≤ lim.word :=
    (le_mul_of_one_le_right (by positivity) hPower).trans hWord
  have hl := abs_le.mp hLow
  have hh := abs_le.mp hHigh
  have hCall := exactQuotient_meets (d := d+1) (quotient := expected)
    hq hScale hExpected hPowers hFit hSpace hWord
  apply Meets.of_body he
  unfold selectorTranslatedNormalizeBody
  exact Ends.callTo hCall (by simp) (by light_side) (by omega) (by light_time)

/-- Normalize the two numerator slots produced by the selector paths. -/
def selectorTranslatedNormalizeLoadBody (pNormalize : ℕ) : Stmt :=
  .call pNormalize [M (v 0),M (v 1),v 2,v 3,v 4] 0

theorem selectorTranslatedNormalizeLoad_meets
    {lim : Limits} {P : Program} {entry pNormalize pQuot d lo hi scale powers bits expected : ℕ}
    {μ : ℕ → ℤ}
    (he : P[entry]? = some (selectorTranslatedNormalizeLoadBody pNormalize))
    (hn : P[pNormalize]? = some (selectorTranslatedNormalizeBody pQuot))
    (hq : P[pQuot]? = some exactQuotientBody)
    (hDepth : d+1 < lim.depth)
    (hScale : 0 < scale) (hExpected : expected < 2^bits)
    (hPowers : Seg μ powers (powList 2 bits))
    (hFit : powers+bits ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hWord : (scale : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hLo : lo < lim.space) (hHi : hi < lim.space)
    (hLow : |μ lo| ≤ lim.word) (hHigh : |μ hi| ≤ lim.word)
    (hSum : μ lo+μ hi = (scale : ℤ)*expected) :
    Meets lim P entry d [lo,hi,scale,powers,bits] μ (exactQuotientTime bits+50)
      (fun ret out => ret = (expected : ℤ) ∧ out = μ) := by
  have hPower : (1 : ℤ) ≤ (2 : ℤ)^bits := one_le_pow₀ (by norm_num)
  have hScaleWord : (scale : ℤ) ≤ lim.word :=
    (le_mul_of_one_le_right (by positivity) hPower).trans hWord
  have hl := abs_le.mp hLow
  have hh := abs_le.mp hHigh
  have hCall := selectorTranslatedNormalize_meets (d := d+1)
    hn hq hDepth hScale hExpected hPowers hFit hSpace hWord hLow hHigh hSum
  apply Meets.of_body he
  unfold selectorTranslatedNormalizeLoadBody
  exact Ends.callTo hCall (by simp) (by light_side) (by omega) (by light_time)

/-- Run both selector paths for a shared request descriptor and
normalize the returned numerators. -/
def selectorTranslatedRequestBody (pLow pHigh pNormalize : ℕ) : Stmt :=
  .call pLow [v 0] 5 ;;
  .call pHigh [v 0] 6 ;;
  .call pNormalize [v 5,v 6,v 1,v 2,v 3] 0

theorem selectorTranslatedRequest_meets
    {lim : Limits} {P : Program}
    {entry pLow pHigh pNormalize pQuot d ctx scale powers bits expected lowTick highTick : ℕ}
    {μ : ℕ → ℤ} {low high : ℤ}
    (ready : (ℕ → ℤ) → Prop)
    (he : P[entry]? = some (selectorTranslatedRequestBody pLow pHigh pNormalize))
    (hn : P[pNormalize]? = some (selectorTranslatedNormalizeBody pQuot))
    (hq : P[pQuot]? = some exactQuotientBody)
    (hDepth : d+1 < lim.depth)
    (hScale : 0 < scale) (hExpected : expected < 2^bits)
    (hFit : powers+bits ≤ lim.space) (hCtx : ctx ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hWord : (scale : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hLow : |low| ≤ lim.word) (hHigh : |high| ≤ lim.word)
    (hSum : low+high = (scale : ℤ)*expected)
    (hRunLow : Meets lim P pLow (d+1) [ctx] μ lowTick
      (fun ret out => ret = low ∧ ready out))
    (hRunHigh : ∀ mem, ready mem → Meets lim P pHigh (d+1) [ctx] mem highTick
      (fun ret out => ret = high ∧ Seg out powers (powList 2 bits))) :
    Meets lim P entry d [ctx,scale,powers,bits] μ
      (lowTick+highTick+exactQuotientTime bits+100)
      (fun ret out => ret = (expected : ℤ) ∧ Seg out powers (powList 2 bits)) := by
  have hPower : (1 : ℤ) ≤ (2 : ℤ)^bits := one_le_pow₀ (by norm_num)
  have hScaleWord : (scale : ℤ) ≤ lim.word :=
    (le_mul_of_one_le_right (by positivity) hPower).trans hWord
  have hl := abs_le.mp hLow
  have hh := abs_le.mp hHigh
  apply Meets.of_body he
  unfold selectorTranslatedRequestBody
  light_call hRunLow with lowValue mid hPost
  obtain ⟨rfl,hReady⟩ := hPost
  have hRun := hRunHigh mid hReady
  light_call hRun with highValue last hPost
  obtain ⟨rfl,hPowers⟩ := hPost
  have hCall := selectorTranslatedNormalize_meets (d := d+1)
    hn hq hDepth hScale hExpected hPowers hFit hSpace hWord hLow hHigh hSum
  exact Ends.callTo hCall (fun _ _ ⟨hr,hm⟩ => ⟨hr,hm ▸ hPowers⟩)
    (by light_side) (by omega) (by light_time)

/-- Sum the signed partial numerators of the scheduled runs. -/
def selectorTranslatedRunSumBody : Stmt :=
  .set 3 (k 0) ;;
  .for 4 (v 1) (.set 3 (v 3 +' M (v 0 +' v 4))) ;;
  .set 0 (v 3)

def selectorTranslatedRunSumTime (count : ℕ) : ℕ := 36*count+25

theorem selectorTranslatedRunSum_meets
    {lim : Limits} {P : Program} {d entry base count : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some selectorTranslatedRunSumBody)
    (hspace : (lim.space : ℤ) ≤ lim.word) (hfit : base+count ≤ lim.space)
    (hacc : (∑ j ∈ Finset.range count, |μ (base+j)|) ≤ lim.word) :
    Meets lim P entry d [base,count] μ (selectorTranslatedRunSumTime count) (fun ret mem =>
      ret = ∑ j ∈ Finset.range count, μ (base+j) ∧ mem = μ) := by
  let term (j : ℕ) := μ (base+j)
  let sum (j : ℕ) := ∑ i ∈ Finset.range j, term i
  have hsum (j : ℕ) (hj : j ≤ count) : |sum j| ≤ lim.word :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.mpr hj) (fun i _ _ => abs_nonneg (term i))).trans hacc)
  have hterm (j : ℕ) (hj : j < count) : |term j| ≤ lim.word :=
    (Finset.single_le_sum (fun i _ => abs_nonneg (term i)) (Finset.mem_range.mpr hj)).trans hacc
  have hcount : (count : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  let Inv (j : ℕ) (σ : State) := σ = ⟨frame [base,count,0,sum j,j],μ⟩
  unfold selectorTranslatedRunSumBody selectorTranslatedRunSumTime
  light_set (0 : ℤ)
  refine Ends.next (36*count+10)
    ((Ends.for (Q := Inv count) Inv count 26 ?_ ?_ ?_ ?_ hcount ?_).mono le_rfl ?_)
    (by light_time)
  · simp [Inv, sum, update_frame_setLocal]
  · intro j σ hj _ hInv
    subst σ
    have hL : ((base : ℤ)+(j : ℤ)).toNat = base+j := by omega
    have hstep : sum (j+1) = sum j + μ (base+j) := Finset.sum_range_succ _ _
    have hsum0 := abs_le.mp (hsum j hj.le)
    have hsum1 := abs_le.mp (hsum (j+1) (by omega))
    have ht := abs_le.mp (hterm j hj)
    dsimp only [term] at ht
    light_set (sum (j+1)) using hstep,hL,term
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

/-- Finish a locator request from the two materialized numerator lists. -/
def selectorTranslatedRunFinishBody (pSum pNormalize : ℕ) : Stmt :=
  .call pSum [v 0,v 1] 7 ;;
  .call pSum [v 2,v 3] 8 ;;
  .call pNormalize [v 7,v 8,v 4,v 5,v 6] 0

theorem selectorTranslatedRunFinish_meets
    {lim : Limits} {P : Program} {entry pSum pNormalize pQuot d : ℕ}
    {lo ln hi hn scale powers bits expected : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some (selectorTranslatedRunFinishBody pSum pNormalize))
    (hs : P[pSum]? = some selectorTranslatedRunSumBody)
    (hNorm : P[pNormalize]? = some (selectorTranslatedNormalizeBody pQuot))
    (hq : P[pQuot]? = some exactQuotientBody)
    (hDepth : d+1 < lim.depth)
    (hScale : 0 < scale) (hExpected : expected < 2^bits)
    (hPowers : Seg μ powers (powList 2 bits))
    (hFit : powers+bits ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hWord : (scale : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hLo : lo+ln ≤ lim.space) (hHi : hi+hn ≤ lim.space)
    (hLowAbs : (∑ j ∈ Finset.range ln, |μ (lo+j)|) ≤ lim.word)
    (hHighAbs : (∑ j ∈ Finset.range hn, |μ (hi+j)|) ≤ lim.word)
    (hSum : (∑ j ∈ Finset.range ln, μ (lo+j))+(∑ j ∈ Finset.range hn, μ (hi+j)) =
      (scale : ℤ)*expected) :
    Meets lim P entry d [lo,ln,hi,hn,scale,powers,bits] μ
      (selectorTranslatedRunSumTime ln+selectorTranslatedRunSumTime hn+exactQuotientTime bits+100)
      (fun ret out => ret = (expected : ℤ) ∧ out = μ) := by
  have hLow := (Finset.abs_sum_le_sum_abs _ _).trans hLowAbs
  have hHigh := (Finset.abs_sum_le_sum_abs _ _).trans hHighAbs
  have hPower : (1 : ℤ) ≤ (2 : ℤ)^bits := one_le_pow₀ (by norm_num)
  have hScaleWord : (scale : ℤ) ≤ lim.word :=
    (le_mul_of_one_le_right (by positivity) hPower).trans hWord
  have hRunL := selectorTranslatedRunSum_meets (d := d+1) hs hSpace hLo hLowAbs
  have hRunH := selectorTranslatedRunSum_meets (d := d+1) hs hSpace hHi hHighAbs
  apply Meets.of_body he
  unfold selectorTranslatedRunFinishBody
  light_call hRunL with low mid hPost
  obtain ⟨rfl,rfl⟩ := hPost
  light_call hRunH with high last hPost
  obtain ⟨rfl,rfl⟩ := hPost
  have hl := abs_le.mp hLow
  have hh := abs_le.mp hHigh
  have hCall := selectorTranslatedNormalize_meets (d := d+1)
    hNorm hq hDepth hScale hExpected hPowers hFit hSpace hWord hLow hHigh hSum
  exact Ends.callTo hCall (by simp) (by light_side) (by omega) (by light_time)

/-- Flatten left translation, right translation, and signed-run ordinal
in the order consumed by the linear numerator scan. -/
def selectorTranslatedRunRank (left right runs : ℕ) :
    Fin left × Fin right × Fin runs ≃ Fin (left*(right*runs)) :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

theorem selectorTranslatedRunRank_val {left right runs : ℕ}
    (i : Fin left) (j : Fin right) (r : Fin runs) :
    (selectorTranslatedRunRank left right runs (i,j,r)).val =
      (i.val*right+j.val)*runs+r.val := by
  change r.val+runs*j.val+(right*runs)*i.val = _
  ring

theorem selectorTranslatedRunRank_sum {left right runs base : ℕ} {μ : ℕ → ℤ}
    (value : Fin left → Fin right → Fin runs → ℤ)
    (hPlaced : ∀ i j r, μ (base+(selectorTranslatedRunRank left right runs (i,j,r)).val) =
      value i j r) :
    (∑ t ∈ Finset.range (left*(right*runs)), μ (base+t)) =
      ∑ i, ∑ j, ∑ r, value i j r := by
  rw [← Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑ x : Fin left × Fin right × Fin runs, value x.1 x.2.1 x.2.2 := by
      symm
      exact Fintype.sum_equiv (selectorTranslatedRunRank left right runs)
        (fun x => value x.1 x.2.1 x.2.2) (fun t => μ (base+t.val))
        (fun x => (hPlaced x.1 x.2.1 x.2.2).symm)
    _ = _ := by simp only [Fintype.sum_prod_type]

/-- The run ordinal is its signed value shifted by the dimension. -/
theorem selectorTranslatedRunOrdinal_sum (dim : ℕ) (value : ℤ → ℤ) :
    (∑ r : Fin (2*dim+1), value ((r.val : ℤ)-dim)) =
      ∑ r ∈ Finset.Icc (-(dim : ℤ)) dim, value r := by
  apply Finset.sum_bij (fun r _ => (r.val : ℤ)-dim)
  · intro r _
    have hr := r.isLt
    exact Finset.mem_Icc.mpr (by omega)
  · intro a _ b _ hab
    exact Fin.ext (by omega)
  · intro r hr
    have hr' := Finset.mem_Icc.mp hr
    let i : Fin (2*dim+1) := ⟨(r+dim).toNat,by omega⟩
    exact ⟨i,Finset.mem_univ _,by dsimp [i]; omega⟩
  · intros
    rfl

/-- Materialize the producer's signed result for each packed run ordinal. -/
def selectorTranslatedRunProduceBody (pRun : ℕ) : Stmt :=
  .for 3 (v 0) (.call pRun [v 1,v 3] 4 ;; .store (v 2 +' v 3) (v 4)) ;;
  .set 0 (k 0)

theorem selectorTranslatedRunProduce_meets
    {lim : Limits} {P : Program} {entry pRun d count ctx dst : ℕ} {μ : ℕ → ℤ}
    (tick : ℕ) (value : ℕ → ℤ)
    (he : P[entry]? = some (selectorTranslatedRunProduceBody pRun))
    (hDepth : d < lim.depth) (hFit : dst+count ≤ lim.space) (hCtx : ctx ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hValue : ∀ i < count, |value i| ≤ lim.word)
    (hRun : ∀ i < count, Meets lim P pRun (d+1) [ctx,i] (wrote μ dst value i) tick
      (fun ret out => ret = value i ∧ out = wrote μ dst value i)) :
    Meets lim P entry d [count,ctx,dst] μ (count*(tick+50)+20)
      (fun _ out => (∀ i < count, out (dst+i) = value i) ∧ SameOutside μ out dst count) := by
  have hCount : (count : ℤ) ≤ lim.word := by omega
  let inv (i : ℕ) (mem : ℕ → ℤ) := mem = wrote μ dst value i
  apply Meets.of_body he
  unfold selectorTranslatedRunProduceBody
  refine Ends.next (count*(tick+50)+10) (Ends.forScratch [4] inv count (tick+40)
    (show μ = wrote μ dst value 0 by rw [wrote_zero]) ?_ ?_ ?_ (by simp) (by simp) hCount ?_) ?_
  · intro i loc mem hi hmem
    subst mem
    have hv := abs_le.mp (hValue i hi)
    refine Ends.callToThen (hRun i hi) ?_ (by light_side) hDepth (by light_time)
    rintro ret _ ⟨rfl,rfl⟩
    exact Ends.storeTo (dst+i) (value i) (by simp [inv,wrote_succ])
      (by light_side [Nat.cast_add]) (by light_time)
  · intro loc mem h
    subst mem
    exact Ends.setTo 0 ⟨fun _ h => wrote_done h,sameOutside_wrote le_rfl⟩
      (by light_side) (by light_time)
  · intros
    light_side
  · simp only [Expr.cost]
    have h := Nat.mul_le_mul_left count (show 1+(tick+40)+7 ≤ tick+50 by omega)
    omega
  · light_time

/-- Consume the separate regional lists in packed order. The input
identity is over signed runs, matching the regional Walsh theorem. -/
theorem selectorTranslatedRunFinish_ranked_meets
    {lim : Limits} {P : Program} {entry pSum pNormalize pQuot d : ℕ}
    {lo hi left right dim scale powers bits expected : ℕ} {μ : ℕ → ℤ}
    (low high : Fin left → Fin right → ℤ → ℤ)
    (he : P[entry]? = some (selectorTranslatedRunFinishBody pSum pNormalize))
    (hs : P[pSum]? = some selectorTranslatedRunSumBody)
    (hNorm : P[pNormalize]? = some (selectorTranslatedNormalizeBody pQuot))
    (hq : P[pQuot]? = some exactQuotientBody)
    (hDepth : d+1 < lim.depth)
    (hScale : 0 < scale) (hExpected : expected < 2^bits)
    (hPowers : Seg μ powers (powList 2 bits))
    (hFit : powers+bits ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hWord : (scale : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hLow : ∀ i j r, μ (lo+(selectorTranslatedRunRank left right (2*dim+1) (i,j,r)).val) =
      low i j ((r.val : ℤ)-dim))
    (hHigh : ∀ i j r, μ (hi+(selectorTranslatedRunRank left right (2*dim+1) (i,j,r)).val) =
      high i j ((r.val : ℤ)-dim))
    (hSum : (∑ i, ∑ j, ∑ r ∈ Finset.Icc (-(dim : ℤ)) dim, low i j r) +
      (∑ i, ∑ j, ∑ r ∈ Finset.Icc (-(dim : ℤ)) dim, high i j r) = (scale : ℤ)*expected) :
    let count := left*(right*(2*dim+1))
    lo+count ≤ lim.space → hi+count ≤ lim.space →
    (∑ t ∈ Finset.range count, |μ (lo+t)|) ≤ lim.word →
    (∑ t ∈ Finset.range count, |μ (hi+t)|) ≤ lim.word →
    Meets lim P entry d [lo,count,hi,count,scale,powers,bits] μ
      (2*selectorTranslatedRunSumTime count+exactQuotientTime bits+100)
      (fun ret out => ret = (expected : ℤ) ∧ out = μ) := by
  intro count hLo hHi hLowAbs hHighAbs
  have hL := selectorTranslatedRunRank_sum (fun i j r => low i j ((r.val : ℤ)-dim)) hLow
  have hH := selectorTranslatedRunRank_sum (fun i j r => high i j ((r.val : ℤ)-dim)) hHigh
  simp_rw [selectorTranslatedRunOrdinal_sum] at hL hH
  rw [two_mul]
  apply selectorTranslatedRunFinish_meets he hs hNorm hq hDepth hScale hExpected hPowers
    hFit hSpace hWord hLo hHi hLowAbs hHighAbs
  rw [hL,hH]
  exact hSum

end APSPResearch

end

/-! ### merged from `OracleLightHighSeededScatter` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2
open EndStatement

open APSP.PriceCertificate (binaryLocatorIndex)

private theorem highWalshQueryHalf_private_card {M k : ℕ}
    (Q : WalshBandBlock M k) (normal signs : Fin k → Bool) :
    (alignedBasePrivateSites (highWalshQueryHalf Q normal signs)).card = M := by
  classical
  rw [alignedBasePrivateSites,Finset.card_filter,← (binaryLocatorIndex M k Q).sum_comp,
    Fintype.sum_sum_type]
  simp [highWalshQueryHalf,Function.comp_apply]

/-- The dictionary layouts only permute the coordinates. Every signed run
therefore uses the same private count and the same ordinary baseline. -/
theorem highWalshQuery_sharedCounts {I : Type} [Fintype I] {M k : ℕ}
    (position : (Fin (M+k) ⊕ Fin (M+k)) ≃ I)
    (QL QR : WalshBandBlock M k) (normalL normalR signsL signsR : Fin k → Bool) :
    let query := Sum.elim (highWalshQueryHalf QL normalL signsL)
      (highWalshQueryHalf QR normalR signsR) ∘ position.symm
    Fintype.card (alignedBasePrivateSites query) = 2*M ∧ (ordinaryLeafSites query).card = 2*k := by
  classical
  intro query
  have hPrivate : (alignedBasePrivateSites query).card = 2*M := by
    rw [alignedBasePrivateSites,Finset.card_filter,← position.sum_comp,Fintype.sum_sum_type]
    simp only [query,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]
    rw [← Finset.card_filter,← Finset.card_filter]
    change (alignedBasePrivateSites (highWalshQueryHalf QL normalL signsL)).card+
      (alignedBasePrivateSites (highWalshQueryHalf QR normalR signsR)).card = 2*M
    rw [highWalshQueryHalf_private_card,highWalshQueryHalf_private_card]
    omega
  refine ⟨by simpa only [Fintype.card_coe] using hPrivate,?_⟩
  have hTotal := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset I))
    (p := fun i => query i = none)
  have hOrd : (Finset.univ.filter fun i => ¬query i = none) = ordinaryLeafSites query := by
    ext i
    cases h : query i <;> simp [ordinaryLeafSites,h]
  rw [hOrd] at hTotal
  change (alignedBasePrivateSites query).card + (ordinaryLeafSites query).card = _ at hTotal
  rw [hPrivate,Finset.card_univ,Fintype.card_congr position.symm,Fintype.card_sum,Fintype.card_fin] at hTotal
  omega

set_option maxHeartbeats 900000 in
set_option maxRecDepth 1800 in
open Classical in
/-- A physical tile schedule whose columns are drawn from the ranked
zeta tables deposits the LCM-scaled numerator at its target cell. -/
theorem selectorHighSeededScatter_numerator
    {I G Group Query Tag Job : Type} [Fintype I] [LinearOrder I]
    [Fintype Group] [DecidableEq Group] {K : Group → Type} [∀ g, Fintype (K g)]
    {w total : ℕ} (tiles : ℕ → SelectorTileScheduledJob w) (target : ℤ)
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (query : Query → I → Option (Bool × Bool)) (a t : ℕ) (hat : a ≤ t)
    (raw : Tag → Job → (I → Option (Bool × Bool)) → ℤ)
    (mem : ℕ → ℤ) (base : Tag → Job → ℕ)
    (q : Query) (col : Job)
    (hc : ∀ u (i : AlignedHighBoxKey (alignedBasePrivateSites (query u)) a),
      AlignedBaseWithinCaps sites cap
        ((alignedDescendantEquiv (query u)).symm ((alignedTargetOrderEquiv a).symm i).val).val)
    (copied : Group → {x // AlignedBaseWithinCaps sites cap x} → Prop)
    (key : ∀ g, {x // AlignedBaseWithinCaps sites cap x} → K g)
    (route : Query → Finset Group) (request : Query → Tag) (select : Query → ∀ g, K g → Prop)
    (owner : Query → {x // AlignedBaseWithinCaps sites cap x} → Group)
    (hCopy : ∀ u b, b ∈ Set.range (alignedAnchorCappedBase sites cap (query u) a (hc u)) →
      copied (owner u b) b)
    (hSelect : ∀ u g b, copied g b →
      (select u g (key g b) ↔ b ∈ Set.range (alignedAnchorCappedBase sites cap (query u) a (hc u)) ∧
        owner u b = g))
    (hRoute : ∀ u g k, select u g k → g ∈ route u)
    (rows : {r : SelectorScheduledRow (total := total) tiles // r.target = target} ≃ ↥(route q)) :
    let count := ∑ code, alignedMaskBlockSize sites cap code
    let rank := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let H := Fintype.card (alignedBasePrivateSites (query q))
    let observe := raw (request q) col
    let seed := alignedSharedScaledRedistributionSeed (Nat.lcmUpto H) (ordinaryLeafSites (query q)).card a t observe
    let value := fun b tag j => mem (base tag j+(rank b).val)
    (∀ i : Fin count, mem (base (request q) col+i.val) = (alignedCappedZetaTable sites cap seed).get i) →
    (∀ row, let g := rows row
      row.val.value = alignedOwnerCoefficientProduct copied key route request select value g.val
        (request q) ⟨q,g.property,rfl⟩ col) →
    (∑ v ∈ Finset.range total, (tiles v).contribution target) =
      (Nat.lcmUpto H : ℤ) *
        ∑ u ∈ Finset.univ.filter
          (fun u : alignedBasePrivateSites (query q) → Option (Bool × Bool) =>
            t ≤ (ordinaryLeafSites u).card), observe ((alignedDescendantEquiv (query q)).symm u).val := by
  intro count rank H observe seed value hTable hRows
  let anchor := alignedAnchorCappedBase sites cap (query q) a (hc q)
  let incident := fun u b => b ∈ Set.range (alignedAnchorCappedBase sites cap (query u) a (hc u))
  rw [selectorHighScatter_ownerReadout tiles target copied key route request select value incident owner
    hCopy hSelect hRoute q col rows hRows]
  calc
    _ = ∑ i, value (anchor i) (request q) col := by
      symm
      apply Fintype.sum_of_injective anchor anchor.injective
      · intro b hb
        have hMissing : ¬ incident q b := hb
        exact if_neg hMissing
      · intro i
        have hPresent : incident q (anchor i) := ⟨i,rfl⟩
        exact (if_pos hPresent).symm
    _ = _ := by
      have hSum := alignedSharedRedistribution_lcmKeySum sites cap (query q) a t hat observe (hc q)
      dsimp only at hSum
      rw [← hSum]
      apply Finset.sum_congr rfl
      intro i _
      exact hTable (rank (anchor i))

open Classical in
/-- At the full-fold scalar cost, the routed descendant sum is exactly
the high part of the signed run consumed by the quotient. -/
theorem selectorHighSeededScatter_scalarRun
    {I : Type} [Fintype I] [DecidableEq I] {M k : ℕ}
    (position : (Fin (M+k) ⊕ Fin (M+k)) ≃ I)
    (left right : WalshOperandWords (M+k) → ℤ) (QL QR : WalshBandBlock M k)
    (normalL normalR signsL signsR : Fin k → Bool) (cutoff : ℕ) (numerator : ℤ) :
    let query := Sum.elim (highWalshQueryHalf QL normalL signsL)
      (highWalshQueryHalf QR normalR signsR) ∘ position.symm
    let raw := fun word : I → Option (Bool × Bool) =>
      highWalshLeftDictionary left (word ∘ position) * highWalshRightDictionary right (word ∘ position)
    numerator = (Nat.lcmUpto (2*M) : ℤ) *
      (∑ u ∈ Finset.univ.filter
        (fun u : alignedBasePrivateSites query → Option (Bool × Bool) =>
          cutoff ≤ (ordinaryLeafSites u).card),
        raw ((alignedDescendantEquiv query).symm u).val) →
    numerator = (Nat.lcmUpto (2*M) : ℤ) *
      highRunNumerator (lowRunRawFactors (fun a b => left (a,b)) (fun a b => right (a,b))
        QL QR normalL normalR signsL signsR) cutoff := by
  intro query raw hNumerator
  rw [hNumerator]
  congr 1
  exact (highWalshDictionary_cutoff_reindex position query cutoff left right id).trans
    (highRunNumerator_observe_reindex position left right QL QR normalL normalR signsL signsR
      cutoff (AddMonoidHom.id ℤ)).symm

/-- The real tile dispatcher deposits the verified numerator on top of
the initial accumulator. No extra traversal of the tile rows is used. -/
theorem selectorHighSeededScatter_dispatch
    {w : ℕ} (tiles : ℕ → SelectorTileScheduledJob w) (base : ℤ) (total t : ℕ)
    (tracked : Set ℤ) (layout : SelectorTileScheduledLayout tiles base total tracked)
    (before after : List Instr) (m : ℤ → BitVec w) (baseCell countCell target high : ℤ) (hw : 0 < w)
    (hBaseCell : baseCell < 77 ∨ 80 < baseCell) (hCountCell : countCell < 77 ∨ 80 < countCell)
    (hb : m baseCell = BitVec.ofInt w base) (hc : m countCell = BitVec.ofInt w total)
    (hinit : ∀ j < total, (tiles j).Prepared m (base+11*(j : ℤ))) (hTarget : target ∈ tracked)
    (hHigh : (∑ j ∈ Finset.range total, (tiles j).contribution target) = high) :
    let P := before ++ selectorTileScheduledDispatch before.length baseCell countCell ++ after
    ∃ next, exec P (t+7+(∑ j ∈ Finset.range total,
        selectorBatchDispatchCharge (tiles j).b.count (tiles j).fuel)) before.length m =
        exec P t (before.length+1083) next ∧ SelectorTileBatchDispatchCursor next base total total ∧
      next target = m target + BitVec.ofInt w high ∧
      (∀ z : ℤ, z < 0 → next z = m z) := by
  obtain ⟨next,hRun,hCursor,hOut,hNegative⟩ := selectorTileScheduledDispatch_fromCells
    tiles base total t tracked layout before after m baseCell countCell hw hBaseCell hCountCell hb hc hinit
  exact ⟨next,hRun,hCursor,hHigh ▸ hOut target hTarget,hNegative⟩

/-- Reuse the ranked quotient reader for accumulated signed runs.
Both inputs carry the same LCM scale, so a single exact quotient
removes it together with the Walsh scale. -/
theorem selectorHighSeededScatter_finish_meets
    {lim : Limits} {P : Program} {entry pSum pNormalize pQuot d : ℕ}
    {lo hi left right dim H scale powers bits expected : ℕ} {μ : ℕ → ℤ}
    (low high : Fin left → Fin right → ℤ → ℤ)
    (he : P[entry]? = some (selectorTranslatedRunFinishBody pSum pNormalize))
    (hs : P[pSum]? = some selectorTranslatedRunSumBody)
    (hNorm : P[pNormalize]? = some (selectorTranslatedNormalizeBody pQuot))
    (hq : P[pQuot]? = some exactQuotientBody)
    (hDepth : d+1 < lim.depth) (hScale : 0 < scale) (hExpected : expected < 2^bits)
    (hPowers : Seg μ powers (powList 2 bits))
    (hFit : powers+bits ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hWord : ((Nat.lcmUpto H*scale : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hLow : ∀ i j r, μ (lo+(selectorTranslatedRunRank left right (2*dim+1) (i,j,r)).val) =
      (Nat.lcmUpto H : ℤ)*low i j ((r.val : ℤ)-dim))
    (hHigh : ∀ i j r, μ (hi+(selectorTranslatedRunRank left right (2*dim+1) (i,j,r)).val) =
      (Nat.lcmUpto H : ℤ)*high i j ((r.val : ℤ)-dim))
    (hRawSum : (∑ i, ∑ j, ∑ r ∈ Finset.Icc (-(dim : ℤ)) dim, low i j r) +
      (∑ i, ∑ j, ∑ r ∈ Finset.Icc (-(dim : ℤ)) dim, high i j r) = (scale : ℤ)*expected) :
    let count := left*(right*(2*dim+1))
    lo+count ≤ lim.space → hi+count ≤ lim.space →
    (∑ t ∈ Finset.range count, |μ (lo+t)|) ≤ lim.word →
    (∑ t ∈ Finset.range count, |μ (hi+t)|) ≤ lim.word →
    Meets lim P entry d [lo,count,hi,count,((Nat.lcmUpto H*scale : ℕ) : ℤ),powers,bits] μ
      (2*selectorTranslatedRunSumTime count+exactQuotientTime bits+100)
      (fun ret out => ret = (expected : ℤ) ∧ out = μ) := by
  apply selectorTranslatedRunFinish_ranked_meets
    (fun i j r => (Nat.lcmUpto H : ℤ)*low i j r)
    (fun i j r => (Nat.lcmUpto H : ℤ)*high i j r)
    he hs hNorm hq hDepth (Nat.mul_pos (Nat.lcmUpto_pos H) hScale) hExpected hPowers
    hFit hSpace hWord hLow hHigh
  simp_rw [← Finset.mul_sum]
  rw [← mul_add,hRawSum,Nat.cast_mul,mul_assoc]

/-- The low list contains raw coefficients, whereas the high list already
uses the trial's LCM. Multiply the low sum once before the exact quotient. -/
def selectorTranslatedRunLCMFinishBody (pSum pNormalize : ℕ) : Stmt :=
  .call pSum [v 0,v 1] 7 ;;
  .call pSum [v 2,v 3] 8 ;;
  .call pNormalize [v 9 *' v 7,v 8,v 4,v 5,v 6] 0

theorem selectorTranslatedRunLCMFinish_meets
    {lim : Limits} {P : Program} {entry pSum pNormalize pQuot d : ℕ}
    {lo ln hi hn H scale powers bits expected : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some (selectorTranslatedRunLCMFinishBody pSum pNormalize))
    (hs : P[pSum]? = some selectorTranslatedRunSumBody)
    (hNorm : P[pNormalize]? = some (selectorTranslatedNormalizeBody pQuot))
    (hq : P[pQuot]? = some exactQuotientBody)
    (hDepth : d+1 < lim.depth) (hScale : 0 < scale)
    (hExpected : expected < 2^bits)
    (hPowers : Seg μ powers (powList 2 bits))
    (hFit : powers+bits ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hWord : ((Nat.lcmUpto H*scale : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hLo : lo+ln ≤ lim.space) (hHi : hi+hn ≤ lim.space)
    (hLowAbs : (Nat.lcmUpto H : ℤ)*(∑ j ∈ Finset.range ln, |μ (lo+j)|) ≤ lim.word)
    (hHighAbs : (∑ j ∈ Finset.range hn, |μ (hi+j)|) ≤ lim.word)
    (hSum : (Nat.lcmUpto H : ℤ)*(∑ j ∈ Finset.range ln, μ (lo+j))+
      (∑ j ∈ Finset.range hn, μ (hi+j)) = ((Nat.lcmUpto H*scale : ℕ) : ℤ)*expected) :
    Meets lim P entry d [lo,ln,hi,hn,((Nat.lcmUpto H*scale : ℕ) : ℤ),powers,bits,0,0,Nat.lcmUpto H] μ
      (selectorTranslatedRunSumTime ln+selectorTranslatedRunSumTime hn+exactQuotientTime bits+110)
      (fun ret out => ret = (expected : ℤ) ∧ out = μ) := by
  have hLcm : (1 : ℤ) ≤ Nat.lcmUpto H := by exact_mod_cast Nat.lcmUpto_pos H
  have hAbs₀ : 0 ≤ ∑ j ∈ Finset.range ln, |μ (lo+j)| :=
    Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hRawLow := (le_mul_of_one_le_left hAbs₀ hLcm).trans hLowAbs
  have hLow : |(Nat.lcmUpto H : ℤ)*(∑ j ∈ Finset.range ln, μ (lo+j))| ≤ lim.word := by
    rw [abs_mul,abs_of_nonneg (by omega : (0 : ℤ) ≤ Nat.lcmUpto H)]
    exact (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by omega)).trans hLowAbs
  have hHigh := (Finset.abs_sum_le_sum_abs _ _).trans hHighAbs
  have hPower : (1 : ℤ) ≤ (2 : ℤ)^bits := one_le_pow₀ (by norm_num)
  have hScaleWord : ((Nat.lcmUpto H*scale : ℕ) : ℤ) ≤ lim.word :=
    (le_mul_of_one_le_right (by positivity) hPower).trans hWord
  have hRunL := selectorTranslatedRunSum_meets (d := d+1) hs hSpace hLo hRawLow
  have hRunH := selectorTranslatedRunSum_meets (d := d+1) hs hSpace hHi hHighAbs
  apply Meets.of_body he
  unfold selectorTranslatedRunLCMFinishBody
  light_call hRunL with low mid hPost
  obtain ⟨rfl,rfl⟩ := hPost
  light_call hRunH with high last hPost
  obtain ⟨rfl,rfl⟩ := hPost
  have hl := abs_le.mp hLow
  have hh := abs_le.mp hHigh
  have hCall := selectorTranslatedNormalize_meets (d := d+1) hNorm hq hDepth
    (Nat.mul_pos (Nat.lcmUpto_pos H) hScale) hExpected hPowers hFit hSpace hWord hLow hHigh hSum
  exact Ends.callTo hCall (by simp) (by light_side) (by omega) (by light_time)

/-- Feed ranked signed-run output from the low and high schedulers into
the LCM finish routine. The rank enumeration determines each address. -/
theorem selectorTranslatedRunLCMFinish_ranked_meets
    {lim : Limits} {P : Program} {entry pSum pNormalize pQuot d : ℕ}
    {lo hi left right dim H scale powers bits expected : ℕ} {μ : ℕ → ℤ}
    (low high : Fin left → Fin right → ℤ → ℤ)
    (he : P[entry]? = some (selectorTranslatedRunLCMFinishBody pSum pNormalize))
    (hs : P[pSum]? = some selectorTranslatedRunSumBody)
    (hNorm : P[pNormalize]? = some (selectorTranslatedNormalizeBody pQuot))
    (hq : P[pQuot]? = some exactQuotientBody)
    (hDepth : d+1 < lim.depth) (hScale : 0 < scale) (hExpected : expected < 2^bits)
    (hPowers : Seg μ powers (powList 2 bits))
    (hFit : powers+bits ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hWord : ((Nat.lcmUpto H*scale : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hLow : ∀ i j r, μ (lo+(selectorTranslatedRunRank left right (2*dim+1) (i,j,r)).val) =
      low i j ((r.val : ℤ)-dim))
    (hHigh : ∀ i j r, μ (hi+(selectorTranslatedRunRank left right (2*dim+1) (i,j,r)).val) =
      (Nat.lcmUpto H : ℤ)*high i j ((r.val : ℤ)-dim))
    (hRawSum : (∑ i, ∑ j, ∑ r ∈ Finset.Icc (-(dim : ℤ)) dim, low i j r) +
      (∑ i, ∑ j, ∑ r ∈ Finset.Icc (-(dim : ℤ)) dim, high i j r) = (scale : ℤ)*expected) :
    let count := left*(right*(2*dim+1))
    lo+count ≤ lim.space → hi+count ≤ lim.space →
    (Nat.lcmUpto H : ℤ)*(∑ t ∈ Finset.range count, |μ (lo+t)|) ≤ lim.word →
    (∑ t ∈ Finset.range count, |μ (hi+t)|) ≤ lim.word →
    Meets lim P entry d [lo,count,hi,count,((Nat.lcmUpto H*scale : ℕ) : ℤ),powers,bits,0,0,Nat.lcmUpto H] μ
      (2*selectorTranslatedRunSumTime count+exactQuotientTime bits+110)
      (fun ret out => ret = (expected : ℤ) ∧ out = μ) := by
  intro count hLo hHi hLowAbs hHighAbs
  have hL := selectorTranslatedRunRank_sum (fun i j r => low i j ((r.val : ℤ)-dim)) hLow
  have hH := selectorTranslatedRunRank_sum (fun i j r => (Nat.lcmUpto H : ℤ)*high i j ((r.val : ℤ)-dim)) hHigh
  simp_rw [selectorTranslatedRunOrdinal_sum] at hL
  rw [two_mul]
  apply selectorTranslatedRunLCMFinish_meets he hs hNorm hq hDepth hScale hExpected hPowers
    hFit hSpace hWord hLo hHi hLowAbs hHighAbs
  rw [hL,hH]
  simp_rw [← Finset.mul_sum,selectorTranslatedRunOrdinal_sum]
  rw [← mul_add,hRawSum,Nat.cast_mul,mul_assoc]

open scoped Matrix in
open APSP.PriceCertificate (binaryLocatorIndex binaryLocatorGood goodRestriction) in
open Classical in
/-- Normalize the packed regional run lists whose operands use the phase masks. -/
theorem selectorTranslatedRunLCMFinish_regionalSingleton_meets {M k : ℕ} {Region : Type*}
    {lim : Limits} {P : Program} {entry pSum pNormalize pQuot d : ℕ}
    {lo hi H powers bits expected : ℕ} {μ : ℕ → ℤ}
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : WalshBandTransform ℤ M k) (QL QR : WalshBandBlock M k)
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
    let factors (i : Fin shiftsL.length) (j : Fin shiftsR.length) (run : ℤ) :=
      let left' := walshCachedRegionalCatalogBand left
        (walshCatalogBlock good codes rfl) (walshCatalogSlot codes) routesL routesR shiftsL shiftsR i j
      let right' := walshTranslatedBand right (shiftsL.get i) (shiftsR.get j)
      let leftRaw := walshRegionalCrop regions sites capL capR
        (fun w => walshGlobalOperand false {QL} Γ Ξ left' run w.1 w.2)
      let rightRaw := walshRegionalCrop regions sites capR capL
        (fun w => walshGlobalOperand true {QR} Γ Ξ (walshTransformBand right') run w.1 w.2)
      lowRunRawFactors (fun a b => leftRaw (a,b)) (fun a b => rightRaw (a,b))
        QL QR normalL normalR signsL signsR
    let count := shiftsL.length*(shiftsR.length*(2*(M+k)+1))
    (he : P[entry]? = some (selectorTranslatedRunLCMFinishBody pSum pNormalize)) →
    (hs : P[pSum]? = some selectorTranslatedRunSumBody) →
    (hn : P[pNormalize]? = some (selectorTranslatedNormalizeBody pQuot)) →
    (hq : P[pQuot]? = some exactQuotientBody) →
    d+1 < lim.depth → expected < 2^bits →
    Seg μ powers (powList 2 bits) → powers+bits ≤ lim.space →
    (lim.space : ℤ) ≤ lim.word → ((Nat.lcmUpto H*4^(M+k) : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word →
    (∑ h, left QL normalL aL h * right QR normalR aR h) = (expected : ℤ) →
    (∀ i j r, μ (lo+(selectorTranslatedRunRank shiftsL.length shiftsR.length
      (2*(M+k)+1) (i,j,r)).val) =
        lowRunNumerator (factors i j ((r.val : ℤ)-(M+k))) (cutoff i j ((r.val : ℤ)-(M+k)))) →
    (∀ i j r, μ (hi+(selectorTranslatedRunRank shiftsL.length shiftsR.length
      (2*(M+k)+1) (i,j,r)).val) =
        (Nat.lcmUpto H : ℤ)*highRunNumerator (factors i j ((r.val : ℤ)-(M+k))) (cutoff i j ((r.val : ℤ)-(M+k)))) →
    lo+count ≤ lim.space → hi+count ≤ lim.space →
    (Nat.lcmUpto H : ℤ)*(∑ t ∈ Finset.range count, |μ (lo+t)|) ≤ lim.word →
    (∑ t ∈ Finset.range count, |μ (hi+t)|) ≤ lim.word →
    Meets lim P entry d [lo,count,hi,count,((Nat.lcmUpto H*4^(M+k) : ℕ) : ℤ),powers,bits,0,0,Nat.lcmUpto H] μ
      (2*selectorTranslatedRunSumTime count+exactQuotientTime bits+110)
      (fun ret out => ret = (expected : ℤ) ∧ out = μ) := by
  intro signsL signsR codes routesL routesR factors count he hs hn hq hDepth hExpected
    hPowers hFit hSpace hWord hResult hLow hHigh hLo hHi hLowAbs hHighAbs
  refine selectorTranslatedRunLCMFinish_ranked_meets
    (fun i j run => lowRunNumerator (factors i j run) (cutoff i j run))
    (fun i j run => highRunNumerator (factors i j run) (cutoff i j run))
    he hs hn hq hDepth (by positivity) hExpected hPowers hFit hSpace (by exact_mod_cast hWord)
    hLow hHigh ?_ hLo hHi hLowAbs hHighAbs
  simp only [← Finset.sum_add_distrib, Nat.cast_pow, Nat.cast_ofNat, ← hResult]
  exact walshRegionalSortedCatalogLowHigh_singleton_correct good Γ Ξ left right QL QR
    hL hR hgL hgR hrL hrR normalL normalR aL aR shiftsL shiftsR regions sites capL capR
    cutoff coverL coverR

/-- Scan and finish one pair of translated lists per block-major
request. A fixed power of the logarithmic list length fits the host
normalization slot uniformly in the prime phase. -/
theorem selectorTranslatedRunLCMFinish_fuel_le (degree bitScale : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (requests runs bits : ℕ) (phase : ℝ),
        requests ≤ walshNativeBlockCount n (fullFoldWitnessBlock n)*n*n →
        runs ≤ (Nat.log 2 n+1)^degree → bits ≤ bitScale*(Nat.log 2 n+1) →
        ((requests*(2*selectorTranslatedRunSumTime runs+exactQuotientTime bits+110) : ℕ) : ℝ) ≤
          C*(n : ℝ)^(3-(APSP.PriceCertificate.savedFullFoldPhaseSavings phase).get
            ⟨2, by simp [APSP.PriceCertificate.savedFullFoldPhaseSavings]⟩-
            fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds+1/(2*10^12)) := by
  let δ : ℝ := 1/10^13
  let B : ℝ := 2/Real.log 2
  let K : ℕ := 240+29*bitScale
  have hδ : 0 < δ := by norm_num [δ]
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hLog := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (isLittleO_log_rpow_rpow_atTop ((degree+1 : ℕ) : ℝ) hδ).eventuallyLE
  refine ⟨2*K*B^(degree+1),by positivity,?_⟩
  filter_upwards [hLog,Filter.eventually_ge_atTop (2 : ℕ)] with n hLog hn
  intro requests runs bits phase hRequests hRuns hBits
  let L := Nat.log 2 n+1
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hnPos := zero_lt_one.trans_le hnR
  have hL : (L : ℝ) ≤ B*Real.log n := by
    have h := APSP.PriceCertificate.equalityStageBudget_log_le (degree := 1) hn (show n ≤ n^1 by simp)
    norm_num [L,B] at h ⊢
    exact h
  have hSmall : (Real.log n)^(degree+1) ≤ (n : ℝ)^δ := by
    apply (le_abs_self _).trans
    simpa only [Real.rpow_natCast,Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hnPos.le δ)] using hLog
  have hPow : (L : ℝ)^(degree+1) ≤ B^(degree+1)*(n : ℝ)^δ := calc
    _ ≤ (B*Real.log n)^(degree+1) := pow_le_pow_left₀ (by positivity) hL _
    _ = B^(degree+1)*(Real.log n)^(degree+1) := mul_pow ..
    _ ≤ _ := mul_le_mul_of_nonneg_left hSmall (by positivity)
  have hLone : 1 ≤ L := by unfold L; omega
  have hRun' : runs ≤ L^(degree+1) :=
    hRuns.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hL' : L ≤ L^(degree+1) := by
    simpa only [pow_one] using
      (Nat.pow_le_pow_right (by omega : 0 < L) (show 1 ≤ degree+1 by omega))
  have hBits' := hBits.trans (Nat.mul_le_mul_left bitScale hL')
  have hCost : 2*selectorTranslatedRunSumTime runs+exactQuotientTime bits+110 ≤ K*L^(degree+1) := by
    unfold selectorTranslatedRunSumTime exactQuotientTime K
    rw [Nat.add_mul,Nat.mul_assoc]
    have hOne := hLone.trans hL'
    have hScaled := Nat.mul_le_mul_left 29 hBits'
    omega
  have hRows := (Nat.cast_le (α := ℝ)).mpr hRequests
  have hRows' := hRows.trans (selectorWitnessBlockMajorRequests_le hn1)
  calc
    _ ≤ (2*(n : ℝ)^(3-fullFoldWitnessBlockExponent))*(K*((L : ℝ)^(degree+1))) := by
      rw [Nat.cast_mul]
      exact mul_le_mul hRows' (by exact_mod_cast hCost) (Nat.cast_nonneg _) (by positivity)
    _ ≤ (2*(n : ℝ)^(3-fullFoldWitnessBlockExponent))*(K*(B^(degree+1)*(n : ℝ)^δ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPow (by positivity)) (by positivity)
    _ = (2*K*B^(degree+1))*(n : ℝ)^(3-fullFoldWitnessBlockExponent+δ) := by
      rw [Real.rpow_add hnPos]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hnR ?_) (by positivity)
      simp only [APSP.PriceCertificate.savedFullFoldPhaseSavings]
      norm_num [δ,fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds]

end APSPResearch

end

/-! ### merged from `OracleLightTranslatedCountFinish` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Consume the request-major low and high slabs in block-major order and
publish the normalized count directly at the scratch result pointer. -/
def oracleLightTranslatedCountFinishBody (pFinish : ℕ) : Stmt :=
  .for 9 (v 1)
    (.call pFinish [v 2 +' (v 9 *' v 4),v 4,v 3 +' (v 9 *' v 4),v 4,v 5,v 6,v 7,k 0,k 0,v 8] 10 ;;
      .store (v 0 +' v 9) (v 10)) ;;
  .set 0 (v 1)

def oracleLightTranslatedCountFinishTime (requests runs bits : ℕ) : ℕ :=
  requests*(2*selectorTranslatedRunSumTime runs+exactQuotientTime bits+175)+20

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
theorem oracleLightTranslatedCountFinish_meets
    {lim : Limits} {P : Program} {entry pFinish pSum pNormalize pQuot d fr lo hi runs H scale powers bits : ℕ}
    {x : OracleInst} {μ₀ μ : ℕ → ℤ}
    (he : P[entry]? = some (oracleLightTranslatedCountFinishBody pFinish))
    (hf : P[pFinish]? = some (selectorTranslatedRunLCMFinishBody pSum pNormalize))
    (hs : P[pSum]? = some selectorTranslatedRunSumBody)
    (hn : P[pNormalize]? = some (selectorTranslatedNormalizeBody pQuot))
    (hq : P[pQuot]? = some exactQuotientBody)
    (hDepth : d+2 < lim.depth) (hScale : 0 < scale) (hBlock : x.s < 2^bits)
    (hPowers : Seg μ powers (powList 2 bits))
    (hFit : powers+bits ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hWord : ((Nat.lcmUpto H*scale : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hDst : fr+x.len ≤ lim.space) (_hRuns : runs ≤ lim.space)
    (hLo : lo+x.len*runs ≤ lim.space) (hHi : hi+x.len*runs ≤ lim.space)
    (hSepLo : Apart fr x.len lo (x.len*runs))
    (hSepHi : Apart fr x.len hi (x.len*runs))
    (hSepPowers : Apart fr x.len powers bits)
    (hLowAbs : ∀ i < x.len,
      (Nat.lcmUpto H : ℤ)*(∑ j ∈ Finset.range runs, |μ (lo+i*runs+j)|) ≤ lim.word)
    (hHighAbs : ∀ i < x.len, (∑ j ∈ Finset.range runs, |μ (hi+i*runs+j)|) ≤ lim.word)
    (hSum : ∀ i < x.len,
      (Nat.lcmUpto H : ℤ)*(∑ j ∈ Finset.range runs, μ (lo+i*runs+j))+
      (∑ j ∈ Finset.range runs, μ (hi+i*runs+j)) = ((Nat.lcmUpto H*scale : ℕ) : ℤ)*
        (blockMajorModularCount x.n x.s x.p x.AB x.BC x.AC i : ℤ))
    (hKept : Kept μ₀ μ fr) :
    Meets lim P entry d [fr,x.len,lo,hi,runs,((Nat.lcmUpto H*scale : ℕ) : ℤ),powers,bits,Nat.lcmUpto H] μ
      (oracleLightTranslatedCountFinishTime x.len runs bits)
      (foldedScratchOracleTask.Post x μ₀ fr) := by
  let value (i : ℕ) := blockMajorModularCount x.n x.s x.p x.AB x.BC x.AC i
  let Inv (i : ℕ) (mem : ℕ → ℤ) :=
    (∀ j < i, mem (fr+j) = value j) ∧ SameOutside μ mem fr i
  have hLen : (x.len : ℤ) ≤ lim.word := by omega
  have hPow : (1 : ℤ) ≤ (2 : ℤ)^bits := one_le_pow₀ (by norm_num)
  have hLcm : (1 : ℤ) ≤ Nat.lcmUpto H := by exact_mod_cast Nat.lcmUpto_pos H
  have hDivWord : ((Nat.lcmUpto H*scale : ℕ) : ℤ) ≤ lim.word :=
    (le_mul_of_one_le_right (by positivity) hPow).trans hWord
  have hProbeWord : (2 : ℤ)^bits ≤ lim.word :=
    (le_mul_of_one_le_left (by positivity) (by exact_mod_cast Nat.mul_pos (Nat.lcmUpto_pos H) hScale)).trans hWord
  have hLcmWord : (Nat.lcmUpto H : ℤ) ≤ lim.word :=
    (by exact_mod_cast Nat.le_mul_of_pos_right (Nat.lcmUpto H) hScale :
      (Nat.lcmUpto H : ℤ) ≤ ((Nat.lcmUpto H*scale : ℕ) : ℤ)).trans hDivWord
  have hPerRequest : 1+(2*selectorTranslatedRunSumTime runs+exactQuotientTime bits+160)+7 ≤
      2*selectorTranslatedRunSumTime runs+exactQuotientTime bits+175 := by omega
  have hLoopTime : x.len*(1+(2*selectorTranslatedRunSumTime runs+exactQuotientTime bits+160)+7)+1+5 ≤
      x.len*(2*selectorTranslatedRunSumTime runs+exactQuotientTime bits+175)+10 := by
    have hm := Nat.mul_le_mul_left x.len hPerRequest
    omega
  apply Meets.of_body he
  unfold oracleLightTranslatedCountFinishBody oracleLightTranslatedCountFinishTime
  refine Ends.next (x.len*(2*selectorTranslatedRunSumTime runs+exactQuotientTime bits+175)+10)
    (Ends.forScratch [10] Inv x.len (2*selectorTranslatedRunSumTime runs+exactQuotientTime bits+160)
      ⟨fun _ h => (Nat.not_lt_zero _ h).elim,fun _ _ => rfl⟩
      ?_ ?_ ?_ (by simp) (by simp) hLen ?_) ?_
  · intro i loc mem hi' hInv
    have hPrefix := Nat.mul_le_mul_right runs (Nat.succ_le_of_lt hi')
    rw [Nat.succ_mul] at hPrefix
    have hOff : ((i*runs : ℕ) : ℤ) ≤ lim.word := by omega
    have hLoEnd : lo+i*runs+runs ≤ lim.space := by omega
    have hHiEnd : hi+i*runs+runs ≤ lim.space := by omega
    have hLoRead (j : ℕ) (hj : j < runs) : mem (lo+i*runs+j) = μ (lo+i*runs+j) := by
      apply hInv.2
      unfold Apart at hSepLo
      unfold Outside
      omega
    have hHiRead (j : ℕ) (hj : j < runs) : mem (hi+i*runs+j) = μ (hi+i*runs+j) := by
      apply hInv.2
      unfold Apart at hSepHi
      unfold Outside
      omega
    have hPows := hPowers.congr (fun j hj => hInv.2 _ (by
      rw [show (powList 2 bits).length = bits by simp] at hj
      unfold Outside
      unfold Apart at hSepPowers
      omega))
    have hVal : value i < 2^bits :=
      (blockMajorModularCount_bounds x.n x.s x.p x.AB x.BC x.AC i).2.trans_lt hBlock
    have hValWord : (value i : ℤ) ≤ lim.word := by
      exact (by exact_mod_cast hVal.le : (value i : ℤ) ≤ (2 : ℤ)^bits).trans hProbeWord
    have hLowAbs' : (Nat.lcmUpto H : ℤ)*(∑ j ∈ Finset.range runs, |mem (lo+i*runs+j)|) ≤ lim.word := by
      rw [Finset.sum_congr rfl (fun j hj => congrArg abs (hLoRead j (Finset.mem_range.mp hj)))]
      exact hLowAbs i hi'
    have hHighAbs' : (∑ j ∈ Finset.range runs, |mem (hi+i*runs+j)|) ≤ lim.word := by
      rw [Finset.sum_congr rfl (fun j hj => congrArg abs (hHiRead j (Finset.mem_range.mp hj)))]
      exact hHighAbs i hi'
    have hSum' : (Nat.lcmUpto H : ℤ)*(∑ j ∈ Finset.range runs, mem (lo+i*runs+j))+
        (∑ j ∈ Finset.range runs, mem (hi+i*runs+j)) =
        ((Nat.lcmUpto H*scale : ℕ) : ℤ)*(value i : ℤ) := by
      rw [Finset.sum_congr rfl (fun j hj => hLoRead j (Finset.mem_range.mp hj)),
        Finset.sum_congr rfl (fun j hj => hHiRead j (Finset.mem_range.mp hj))]
      exact hSum i hi'
    have hCall := selectorTranslatedRunLCMFinish_meets (d := d+1) hf hs hn hq (by omega)
      hScale hVal hPows hFit hSpace hWord hLoEnd hHiEnd hLowAbs' hHighAbs' hSum'
    light_call hCall using Nat.cast_add,Nat.cast_mul,hOff with ret out hPost
    obtain ⟨rfl,rfl⟩ := hPost
    refine Ends.storeTo (fr+i) (value i : ℤ) ?_ (by light_side [Nat.cast_add]) (by light_time)
    change Inv (i+1) (Function.update out (fr+i) (value i : ℤ))
    refine ⟨?_,?_⟩
    · intro j hj
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hEarlier
      · simp
      · rw [Function.update_of_ne (by omega)]
        exact hInv.1 j hEarlier
    · intro z hz
      unfold Outside at hz
      rw [Function.update_of_ne (by omega)]
      exact hInv.2 z (by unfold Outside; omega)
  · intro loc mem hDone
    refine Ends.setTo (x.len : ℤ) ?_ (by light_side) (by light_time)
    refine ⟨by simp,?_,?_⟩
    · intro i hi'
      have hi'' : i < x.len := by simpa only [upstreamCntList_length] using hi'
      simpa only [value,blockMajorModularCount_eq_cntOf,cntList,List.getElem_map,List.getElem_range] using
        hDone.1 i hi''
    · intro z hz
      exact (hDone.2 z (by unfold Outside; omega)).trans (hKept z hz)
  · intros
    light_side
  · simpa only [Expr.cost] using hLoopTime
  · omega

open Filter APSP.PriceCertificate in
/-- The exact output loop fits the same host phase as the per-request
normalizer, including the write to the oracle result. -/
theorem oracleLightTranslatedCountFinish_fuel_le (degree bitScale : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (requests runs bits : ℕ) (phase : ℝ),
        requests ≤ walshNativeBlockCount n (fullFoldWitnessBlock n)*n*n →
        runs ≤ (Nat.log 2 n+1)^degree → bits ≤ bitScale*(Nat.log 2 n+1) →
        (oracleLightTranslatedCountFinishTime requests runs bits : ℝ) ≤
          C*(n : ℝ)^(3-(savedFullFoldPhaseSavings phase).get
            ⟨2, by simp [savedFullFoldPhaseSavings]⟩-
            fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds+1/(2*10^12)) := by
  obtain ⟨C,hC,hBudget⟩ := selectorTranslatedRunLCMFinish_fuel_le degree bitScale
  refine ⟨2*C+20,by positivity,?_⟩
  filter_upwards [hBudget,eventually_ge_atTop (1 : ℕ)] with n hBudget hn
  intro requests runs bits phase hRequests hRuns hBits
  let r := 3-(savedFullFoldPhaseSavings phase).get ⟨2, by simp [savedFullFoldPhaseSavings]⟩-
    fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds+1/(2*10^12)
  have hr : 0 ≤ r := by
    dsimp [r,savedFullFoldPhaseSavings]
    norm_num [fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds]
  have hOne := Real.one_le_rpow (by exact_mod_cast hn : (1 : ℝ) ≤ n) hr
  have h := hBudget requests runs bits phase hRequests hRuns hBits
  change _ ≤ C*(n : ℝ)^r at h
  change _ ≤ (2*C+20)*(n : ℝ)^r
  have hTime : oracleLightTranslatedCountFinishTime requests runs bits ≤
      2*(requests*(2*selectorTranslatedRunSumTime runs+exactQuotientTime bits+110))+20 := by
    unfold oracleLightTranslatedCountFinishTime
    rw [Nat.mul_left_comm]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
  refine (Nat.cast_le.mpr hTime).trans ?_
  push_cast at h ⊢
  linarith only [h,hOne]

/-- Readiness of the input span suffices for the register-only sum
accumulator. The scan writes no heap cells. -/
theorem selectorTranslatedRunSum_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {σ out : State} {ready : Set ℤ}
    (h : Exec lim P d selectorTranslatedRunSumBody σ out t)
    (hInput : oracleLightDenseSpan ready (σ.loc 0) (σ.loc 1)) :
    ∃ final, OracleNativeInitializedExec lim P d selectorTranslatedRunSumBody σ out t ready final := by
  unfold selectorTranslatedRunSumBody at h ⊢
  cases h with | seq hZero hRest =>
  cases hZero with | set hZeroSafe =>
  cases hRest with | seq hFor hReturn =>
  cases hFor with | seq hIndex hLoop =>
  cases hIndex with | set hIndexSafe =>
  let inv (a : State) := a.loc 0 = σ.loc 0
  obtain ⟨final,hTrack,_,_⟩ := oracleLightDenseCountedLoop_initialized
    (known := ready) (ready := ready) (base := 0) (width := 0) (count := σ.loc 1)
    inv hLoop rfl (by decide)
    (by simp [inv,Function.update_of_ne]) Set.Subset.rfl
    (by simp [Expr.val]) (by simp [Function.update_of_ne])
    (by intro j hj hend; simp at hend; omega) (by
      intro a b fuel live hLoc hSub hi hEnd hLimit _ hRun
      cases hRun with | set hSafe =>
      change a.loc 0 = σ.loc 0 at hLoc
      have hRead := hSub (hInput (a.loc 4) hi hEnd)
      refine ⟨live,.set hSafe ?_,?_,?_,?_,?_⟩
      · simpa [OracleNativeExpressionReads,Expr.val,Op.eval,hLoc] using hRead
      · intro j hj hend; omega
      · simp
      · simpa using hLimit
      · simpa [inv,Function.update_of_ne] using hLoc)
  cases hReturn with | set hReturnSafe =>
  exact ⟨final,.seq (.set hZeroSafe trivial) (.seq (.seq (.set hIndexSafe trivial) hTrack)
    (.set hReturnSafe trivial))⟩

theorem selectorTranslatedRunLCMFinish_initialized
    {lim : Limits} {P : Program} {d t pSum pNormalize pQuot : ℕ} {σ out : State} {ready : Set ℤ}
    (hs : P[pSum]? = some selectorTranslatedRunSumBody)
    (hn : P[pNormalize]? = some (selectorTranslatedNormalizeBody pQuot))
    (hq : P[pQuot]? = some exactQuotientBody)
    (h : Exec lim P d (selectorTranslatedRunLCMFinishBody pSum pNormalize) σ out t)
    (hLo : oracleLightDenseSpan ready (σ.loc 0) (σ.loc 1))
    (hHi : oracleLightDenseSpan ready (σ.loc 2) (σ.loc 3))
    (hPowers : oracleLightDenseSpan ready (σ.loc 5) (σ.loc 6)) :
    ∃ final, OracleNativeInitializedExec lim P d
      (selectorTranslatedRunLCMFinishBody pSum pNormalize) σ out t ready final := by
  unfold selectorTranslatedRunLCMFinishBody at h ⊢
  cases h with | seq hLow hRest =>
  cases hLow with | call hSafeL hGetL hDepthL hScanL =>
  rw [hs,Option.some.injEq] at hGetL
  cases hGetL
  obtain ⟨liveL,hTrackL⟩ := selectorTranslatedRunSum_initialized hScanL
    (by simpa [frame,Expr.val] using hLo)
  cases hRest with | seq hHigh hNorm =>
  cases hHigh with | call hSafeH hGetH hDepthH hScanH =>
  rw [hs,Option.some.injEq] at hGetH
  cases hGetH
  obtain ⟨liveH,hTrackH⟩ := selectorTranslatedRunSum_initialized hScanH (ready := liveL)
    (by simpa [oracleLightDenseSpan,frame,Expr.val,Function.update_of_ne] using
      (fun i hi hend => hTrackL.keeps (hHi i hi hend) : oracleLightDenseSpan liveL (σ.loc 2) (σ.loc 3)))
  cases hNorm with | call hSafeN hGetN hDepthN hNormalize =>
  rw [hn,Option.some.injEq] at hGetN
  cases hGetN
  unfold selectorTranslatedNormalizeBody at hNormalize
  cases hNormalize with | call hSafeQ hGetQ hDepthQ hDivide =>
  rw [hq,Option.some.injEq] at hGetQ
  cases hGetQ
  have hPowLive : oracleLightDenseSpan liveH (σ.loc 5) (σ.loc 6) :=
    fun i hi hend => hTrackH.keeps (hTrackL.keeps (hPowers i hi hend))
  have hTrackQ := oracleLightExactQuotient_initialized hDivide (r := liveH)
    (by simpa [oracleLightDenseSpan,frame,Expr.val,Op.eval,Function.update_of_ne] using hPowLive)
  refine ⟨liveH,.seq (.call hSafeL ?_ hs hDepthL hTrackL)
    (.seq (.call hSafeH ?_ hs hDepthH hTrackH)
      (.call hSafeN ?_ hn hDepthN (.call hSafeQ ?_ hq hDepthQ hTrackQ)))⟩
  all_goals
    intro e he
    exact oracleNativeRegisterExpr_reads (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl|rfl|rfl|rfl <;> rfl) _ _

set_option maxHeartbeats 1200000 in
/-- The request loop reads only initialized numerator slabs and quotient
powers, and initializes every word in the block-major result segment. -/
theorem oracleLightTranslatedCountFinish_initialized
    {lim : Limits} {P : Program} {d t pFinish pSum pNormalize pQuot : ℕ} {σ out : State} {ready : Set ℤ}
    (hf : P[pFinish]? = some (selectorTranslatedRunLCMFinishBody pSum pNormalize))
    (hs : P[pSum]? = some selectorTranslatedRunSumBody)
    (hn : P[pNormalize]? = some (selectorTranslatedNormalizeBody pQuot))
    (hq : P[pQuot]? = some exactQuotientBody)
    (h : Exec lim P d (oracleLightTranslatedCountFinishBody pFinish) σ out t)
    (hRuns : 0 ≤ σ.loc 4)
    (hLo : oracleLightDenseSpan ready (σ.loc 2) (σ.loc 1*σ.loc 4))
    (hHi : oracleLightDenseSpan ready (σ.loc 3) (σ.loc 1*σ.loc 4))
    (hPowers : oracleLightDenseSpan ready (σ.loc 6) (σ.loc 7)) :
    ∃ final, OracleNativeInitializedExec lim P d (oracleLightTranslatedCountFinishBody pFinish)
      σ out t ready final ∧ oracleLightDenseSpan final (σ.loc 0) (σ.loc 1) := by
  unfold oracleLightTranslatedCountFinishBody at h ⊢
  cases h with | seq hFor hReturn =>
  cases hFor with | seq hIndex hLoop =>
  cases hIndex with | set hIndexSafe =>
  let inv (a : State) := ∀ j ≠ 9, j ≠ 10 → a.loc j = σ.loc j
  obtain ⟨final,hTracked,hSpan,_⟩ := oracleLightDenseCountedLoop_initialized
    (known := ready) (ready := ready) (base := σ.loc 0) (width := 1) (count := σ.loc 1)
    inv hLoop rfl (by decide)
    (by intro j hj _; simp [Function.update_of_ne hj]) Set.Subset.rfl
    (by simp [Expr.val]) (by simp [Function.update_of_ne])
    (by intro j hj hend; simp at hend; omega) (by
      intro a b fuel live hLoc hSub hi hI hLimit _ hRun
      have hSlot (j) (hj : j < 9) : a.loc j = σ.loc j := hLoc j (by omega) (by omega)
      have hSegment (base : ℤ) (hSource : oracleLightDenseSpan ready base (σ.loc 1*σ.loc 4)) :
          oracleLightDenseSpan live (base+a.loc 9*σ.loc 4) (σ.loc 4) := by
        intro i hi' hend
        have hNext := mul_le_mul_of_nonneg_right (show a.loc 9+1 ≤ σ.loc 1 by omega) hRuns
        rw [add_mul,one_mul] at hNext
        have h0 : 0 ≤ a.loc 9*σ.loc 4 := mul_nonneg hi hRuns
        have hMem := hSub (hSource (a.loc 9*σ.loc 4+i) (by omega) (by omega))
        simpa only [add_assoc] using hMem
      cases hRun with | seq hCall hStore =>
      cases hCall with | call hSafe hGet hDepth hSubRun =>
      rw [hf,Option.some.injEq] at hGet
      cases hGet
      obtain ⟨readied,hTrack⟩ := selectorTranslatedRunLCMFinish_initialized hs hn hq hSubRun
        (by simpa [frame,Expr.val,Op.eval,hSlot _ (by decide : 2 < 9),hSlot _ (by decide : 4 < 9)]
          using hSegment (σ.loc 2) hLo)
        (by simpa [frame,Expr.val,Op.eval,hSlot _ (by decide : 3 < 9),hSlot _ (by decide : 4 < 9)]
          using hSegment (σ.loc 3) hHi)
        (by simpa [oracleLightDenseSpan,frame,Expr.val,Op.eval,hSlot _ (by decide : 6 < 9),hSlot _ (by decide : 7 < 9)]
          using (fun i hi hend => hSub (hPowers i hi hend) : oracleLightDenseSpan live (σ.loc 6) (σ.loc 7)))
      cases hStore with | store hAddrSafe hValSafe hAddr =>
      have hCall' := OracleNativeInitializedExec.call (x := 10) hSafe (by
        intro e he
        exact oracleNativeRegisterExpr_reads (by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at he
          rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl) _ _) hf hDepth hTrack
      refine ⟨_,.seq hCall' (.store hAddrSafe hValSafe hAddr (by constructor <;> trivial) trivial),?_,?_,?_,?_⟩
      · intro i hi' hlt
        have : i = 0 := by omega
        subst i
        simp [Expr.val,Op.eval,Function.update_of_ne,hSlot _ (by decide : 0 < 9)]
      · simp
      · simpa [Function.update_of_ne] using hLimit
      · intro j hj hr
        simpa only [Function.update_of_ne hj,Function.update_of_ne hr] using hLoc j hj hr)
  cases hReturn with | set hReturnSafe =>
  exact ⟨final,.seq (.seq (.set hIndexSafe trivial) hTracked) (.set hReturnSafe trivial),
    by simpa only [one_mul] using hSpan⟩

/-- Combine the count semantics and initialized execution into the
scratch-oracle result consumed by the existing native dispatcher. -/
theorem oracleLightTranslatedCountFinish_ends
    {lim : Limits} {P : Program} {entry pFinish pSum pNormalize pQuot d fr lo hi runs H scale powers bits : ℕ}
    {x : OracleInst} {μ₀ μ : ℕ → ℤ} {ready : Set ℤ}
    (he : P[entry]? = some (oracleLightTranslatedCountFinishBody pFinish))
    (hf : P[pFinish]? = some (selectorTranslatedRunLCMFinishBody pSum pNormalize))
    (hs : P[pSum]? = some selectorTranslatedRunSumBody)
    (hn : P[pNormalize]? = some (selectorTranslatedNormalizeBody pQuot))
    (hq : P[pQuot]? = some exactQuotientBody)
    (hSemantic : Meets lim P entry d
      [fr,x.len,lo,hi,runs,((Nat.lcmUpto H*scale : ℕ) : ℤ),powers,bits,Nat.lcmUpto H] μ
      (oracleLightTranslatedCountFinishTime x.len runs bits) (foldedScratchOracleTask.Post x μ₀ fr))
    (hLo : oracleLightDenseSpan ready lo (x.len*runs : ℕ))
    (hHi : oracleLightDenseSpan ready hi (x.len*runs : ℕ))
    (hPowers : oracleLightDenseSpan ready powers bits) :
    let args : List ℤ := [fr,x.len,lo,hi,runs,((Nat.lcmUpto H*scale : ℕ) : ℤ),powers,bits,Nat.lcmUpto H]
    ∃ out t final, t ≤ oracleLightTranslatedCountFinishTime x.len runs bits ∧
      OracleNativeInitializedExec lim P d (oracleLightTranslatedCountFinishBody pFinish)
        ⟨frame args,μ⟩ out t ready final ∧
      oracleLightDenseSpan final fr x.len ∧ foldedScratchOracleTask.Post x μ₀ fr (out.loc 0) out.mem := by
  intro args
  obtain ⟨body,hBody,out,t,hExec,hTime,hPost⟩ := hSemantic
  rw [he,Option.some.injEq] at hBody
  cases hBody
  obtain ⟨final,hTracked,hSpan⟩ := oracleLightTranslatedCountFinish_initialized hf hs hn hq hExec
    (by simp [frame]) (by simpa [frame,Nat.cast_mul] using hLo)
    (by simpa [frame,Nat.cast_mul] using hHi) (by simpa [frame] using hPowers)
  exact ⟨out,t,final,hTime,hTracked,by simpa [frame] using hSpan,hPost⟩

end APSPResearch

end

/-! ### merged from `OracleWalshPhysicalRunCounts` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2 APSP.PriceCertificate
open scoped Matrix

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
open Classical in
/-- The exact run factors consumed by the regional schedulers contract to
the block-major oracle count at the physical suffix selected for this request. -/
theorem OraclePackedLayout.physicalRegionalRunCounts
    {x : OracleInst} {index k fr : ℕ} [NeZero x.p] {Region : Type*}
    (layout : OraclePackedLayout x index) {mem : ℕ → ℤ} (hPre : x.toTriInst.Pre mem fr) (hn : 0 < x.n)
    (shiftsL shiftsR : List (Fin layout.middleBits → ZMod 2))
    (regions : Finset Region) (sites : Region → Finset (Fin (layout.middleBits+k)))
    (capL capR : Region → ℕ)
    (cutoff : Fin shiftsL.length → Fin shiftsR.length → ℤ → ℕ) (phaseMasks : Bool := false) (sourceGates : Bool := false) :
    let M := layout.middleBits
    let good := selectorPhysicalGoodCatalog M k
    let order := selectorPhysicalSortedSuffixRank good
    let width := selectorPhysicalBandWidth good
    let hw := selectorPhysicalBandWidth_pos good (selectorPhysicalGoodCatalog_density M k)
    let pos := layout.positions mem hn
    let leftRank := (finProdFinEquiv pos.1).val
    let rightRank := (finProdFinEquiv pos.2).val
    let leftAddr := order.symm ⟨leftRank%width,Nat.mod_lt _ hw⟩
    let rightAddr := order.symm ⟨rightRank%width,Nat.mod_lt _ hw⟩
    let pair := deterministicBinaryLocatorMatrices M k Finset.univ
    let QL := leftAddr.1.val
    let QR := rightAddr.1.val
    let left := layout.physicalWalshBand false mem good order (leftRank/width)
    let right := layout.physicalWalshBand true mem good order (rightRank/width)
    let factors i j run := if sourceGates then
      selectorLowSourceGatedRegionalFoldFactors good pair.1 pair.2 left right QL QR
        leftAddr.2.1 rightAddr.2.1 leftAddr.2.2 rightAddr.2.2 shiftsL shiftsR regions sites capL capR i j run
      else selectorLowCachedRegionalFoldFactors good pair.1 pair.2 left right QL QR
      leftAddr.2.1 rightAddr.2.1 leftAddr.2.2 rightAddr.2.2 shiftsL shiftsR regions sites capL capR
      i j run phaseMasks
    let low := fun i j r => lowRunNumerator (factors i j r) (cutoff i j r)
    let high := fun i j r => highRunNumerator (factors i j r) (cutoff i j r)
    let runSet := Finset.Icc (-(M+k : ℕ) : ℤ) (M+k : ℕ)
    (∀ q, ∃ s ∈ shiftsL, walshRegionalTranslationGood pair.1 QL regions sites capL
      (walshVectorEquiv M q) s = true) →
    (∀ q, ∃ s ∈ shiftsR, walshRegionalTranslationGood pair.1 QR regions sites capR
      (walshVectorEquiv M q) s = true) →
    (∑ i, ∑ j, ∑ r ∈ runSet, low i j r) + (∑ i, ∑ j, ∑ r ∈ runSet, high i j r) =
      (4 : ℤ)^(M+k)*(blockMajorModularCount x.n x.s x.p x.AB x.BC x.AC index : ℤ) := by
  intro M good order width hw pos leftRank rightRank leftAddr rightAddr pair QL QR left right factors low high runSet
    hCoverL hCoverR
  have hL : QL ∈ good := leftAddr.1.property
  have hR : QR ∈ good := rightAddr.1.property
  have hgL : binaryLocatorGood pair QL = true := (Finset.mem_filter.mp hL).2
  have hgR : binaryLocatorGood pair QR = true := (Finset.mem_filter.mp hR).2
  have hrL := (binaryLocatorGood_iff_index pair QL _ (binaryLocatorIndex_left M k QL)
    (binaryLocatorIndex_right M k QL)).mp hgL
  have hrR := (binaryLocatorGood_iff_index pair QR _ (binaryLocatorIndex_left M k QR)
    (binaryLocatorIndex_right M k QR)).mp hgR
  rw [Bool.and_eq_true] at hrL hrR
  have hFold :
      (∑ i, ∑ j, ∑ r ∈ runSet, (low i j r + high i j r)) =
      (4 : ℤ)^(M+k) * ∑ h, left QL leftAddr.2.1 leftAddr.2.2 h *
        right QR rightAddr.2.1 rightAddr.2.2 h := by
    cases sourceGates
    · exact selectorLowCachedRegionalFold_lowHigh good pair.1 pair.2 left right QL QR hL hR
        hgL hgR hrL.1 hrR.1
        leftAddr.2.1 rightAddr.2.1 leftAddr.2.2 rightAddr.2.2 shiftsL shiftsR regions sites capL capR
        cutoff hCoverL hCoverR phaseMasks
    · exact walshRegionalSourceGatedLowHigh_correct good pair.1 pair.2 left right QL QR
        hL hR hgL hgR hrL.1 hrR.1 leftAddr.2.1 rightAddr.2.1 leftAddr.2.2 rightAddr.2.2
        shiftsL shiftsR regions sites capL capR cutoff hCoverL hCoverR
  let leaf : AlignedRawHalf M k × AlignedRawHalf M k → FoldLeaf k := fun _ _ => none
  let q := layout.physicalDeterministicRequest k mem hn order leaf
  have hCount := layout.physicalDeterministicRequest_count_fromMatrices k hPre hn 0 order leaf
  change q.low 0+q.high 0 = _ at hCount
  rw [q.low_add_high] at hCount
  simp only [← Finset.sum_add_distrib]
  exact hFold.trans hCount

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
/-- The physical crops and translation gates preserve the raw-factor bound. -/
theorem OraclePackedLayout.physicalRegionalRunFactors_abs_le
    {x : OracleInst} {index k : ℕ} [NeZero x.p] {Region : Type*}
    (layout : OraclePackedLayout x index) (source : ℕ → ℤ)
    (good : Finset (WalshBandBlock layout.middleBits k))
    (order : SelectorPhysicalSuffix good ≃ Fin (selectorPhysicalBandWidth good))
    (leftBand rightBand : ℕ)
    (Γ : Matrix (Fin layout.middleBits) (Fin (layout.middleBits+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (layout.middleBits+k)) (ZMod 2))
    (QL QR : WalshBandBlock layout.middleBits k)
    (normalL normalR aL aR : Fin k → Bool)
    (shiftsL shiftsR : List (Fin layout.middleBits → ZMod 2))
    (regions : Finset Region) (sites : Region → Finset (Fin (layout.middleBits+k)))
    (capL capR : Region → ℕ)
    (i : Fin shiftsL.length) (j : Fin shiftsR.length) (run : ℤ) (phaseMasks : Bool := false) (sourceGates : Bool := false) :
    let M := layout.middleBits
    let left := layout.physicalWalshBand false source good order leftBand
    let right := layout.physicalWalshBand true source good order rightBand
    let factors := if sourceGates then
      selectorLowSourceGatedRegionalFoldFactors good Γ Ξ left right QL QR normalL normalR aL aR
        shiftsL shiftsR regions sites capL capR i j run
      else selectorLowCachedRegionalFoldFactors good Γ Ξ left right QL QR normalL normalR aL aR
      shiftsL shiftsR regions sites capL capR i j run phaseMasks
    ∀ a, |factors.left a| ≤ (2 : ℤ)^(M+k)*2^k ∧
      |factors.right a| ≤ (2 : ℤ)^(M+k)*2^k := by
  intro M left right factors
  have hL Q normal freq h : |left Q normal freq h| ≤ (1 : ℤ) := by
    rcases layout.physicalWalshBand_zero_or_one false source good order leftBand Q normal freq h with h0|h1
    · change left Q normal freq h = 0 at h0
      simp [h0]
    · change left Q normal freq h = 1 at h1
      simp [h1]
  have hR Q normal freq h : |right Q normal freq h| ≤ (1 : ℤ) := by
    rcases layout.physicalWalshBand_zero_or_one true source good order rightBand Q normal freq h with h0|h1
    · change right Q normal freq h = 0 at h0
      simp [h0]
    · change right Q normal freq h = 1 at h1
      simp [h1]
  let codes := walshCatalogCodes good
  let routesL := walshRegionalRouteTable Γ QL regions sites capL shiftsL
  let routesR := walshRegionalRouteTable Γ QR regions sites capR shiftsR
  let leftCached := walshCachedRegionalCatalogBand left
    (walshCatalogBlock good codes rfl) (walshCatalogSlot codes) routesL routesR shiftsL shiftsR i j
  let rightShifted := walshTransformBand (walshTranslatedBand right (shiftsL.get i) (shiftsR.get j))
  have hLeftBound : ∀ Q n f h, |leftCached Q n f h| ≤ (2 : ℤ)^k := by
    intro Q n f h
    simpa only [Nat.mul_one,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using
      selectorWalshCachedRegionalCatalogBand_abs_le left
        (walshCatalogBlock good codes rfl) (walshCatalogSlot codes)
        routesL routesR shiftsL shiftsR i j 1 hL Q n f h
  have hShiftBound (band : WalshBandTransform ℤ M k)
      (hBand : ∀ Q n f h, |band Q n f h| ≤ (1 : ℤ)) (Q : WalshBandBlock M k) n f h :
      |walshTransformBand (walshTranslatedBand band (shiftsL.get i) (shiftsR.get j)) Q n f h| ≤ (2 : ℤ)^k := by
    unfold walshTransformBand
    simpa only [Nat.mul_one,Nat.cast_pow,Nat.cast_ofNat] using
      walshCoefficient_abs_le (fun a => walshTranslatedBand band (shiftsL.get i) (shiftsR.get j) Q n a h)
        f (B := 1) (fun a => hBand _ _ _ _)
  have hGateBound (side : Bool) (band : WalshBandTransform ℤ M k)
      (hBand : ∀ Q n f h, |band Q n f h| ≤ (1 : ℤ)) (cap : Region → ℕ)
      (Q : WalshBandBlock M k) n f h :
      |walshRegionalSourceGatedBand side band Γ shiftsL shiftsR i j regions sites cap Q n f h| ≤ (2 : ℤ)^k := by
    unfold walshRegionalSourceGatedBand walshMaskBandByBlock
    split_ifs <;> first
      | exact hShiftBound band hBand Q n f h
      | simpa only [abs_zero] using (pow_nonneg (by decide : (0 : ℤ) ≤ 2) k)
  let leftBand := if sourceGates then walshRegionalSourceGatedBand false left Γ shiftsL shiftsR i j
    regions sites capL else leftCached
  let rightBand := if sourceGates then walshRegionalSourceGatedBand true right Γ shiftsL shiftsR i j
    regions sites capR else rightShifted
  let maskL := if !sourceGates && phaseMasks then {QL} else good
  let maskR := if !sourceGates && phaseMasks then {QR} else good
  have hLeftInput : ∀ Q n f h, |leftBand Q n f h| ≤ (2 : ℤ)^k := by
    cases sourceGates
    · exact hLeftBound
    · exact hGateBound false left hL capL
  have hRightInput : ∀ Q n f h, |rightBand Q n f h| ≤ (2 : ℤ)^k := by
    cases sourceGates
    · exact hShiftBound right hR
    · exact hGateBound true right hR capR
  let l := walshRegionalCrop regions sites capL capR
    (fun w => walshGlobalOperand false maskL Γ Ξ leftBand run w.1 w.2)
  let r := walshRegionalCrop regions sites capR capL
    (fun w => walshGlobalOperand true maskR Γ Ξ rightBand run w.1 w.2)
  let B : ℤ := 2^(M+k)*2^k
  have hPos : 0 ≤ (2 : ℤ)^k := by positivity
  let signsL := (walshVectorEquiv k).symm ((walshOuterRestriction Ξ QL)ᵀ *ᵥ walshVectorEquiv k aR)
  let signsR := (walshVectorEquiv k).symm ((walshOuterRestriction Ξ QR)ᵀ *ᵥ walshVectorEquiv k aL)
  have hfactors : factors =
      lowRunRawFactors (fun a b => l (a,b)) (fun a b => r (a,b)) QL QR normalL normalR signsL signsR := by
    cases sourceGates <;> rfl
  have hf : ∀ a, |factors.left a| ≤ B ∧ |factors.right a| ≤ B := by
    rw [hfactors]
    exact selectorLowRunRawFactors_abs_le (fun a b => l (a,b)) (fun a b => r (a,b))
      QL QR normalL normalR signsL signsR B
      (fun a b => selectorWalshRegionalOperand_abs_le false maskL Γ Ξ _ run regions sites capL capR
        _ hPos hLeftInput (a,b))
      (fun a b => selectorWalshRegionalOperand_abs_le true maskR Γ Ξ _ run regions sites capR capL
        _ hPos hRightInput (a,b))
  exact hf

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
/-- The raw regional numerators of a physical band fit a uniform word
bound. The crop and the left translation gate only remove input terms. -/
theorem OraclePackedLayout.physicalRegionalRunNumerator_abs_le
    {x : OracleInst} {index k : ℕ} [NeZero x.p] {Region : Type*}
    (layout : OraclePackedLayout x index) (source : ℕ → ℤ)
    (good : Finset (WalshBandBlock layout.middleBits k))
    (order : SelectorPhysicalSuffix good ≃ Fin (selectorPhysicalBandWidth good))
    (leftBand rightBand : ℕ)
    (Γ : Matrix (Fin layout.middleBits) (Fin (layout.middleBits+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (layout.middleBits+k)) (ZMod 2))
    (QL QR : WalshBandBlock layout.middleBits k)
    (normalL normalR aL aR : Fin k → Bool)
    (shiftsL shiftsR : List (Fin layout.middleBits → ZMod 2))
    (regions : Finset Region) (sites : Region → Finset (Fin (layout.middleBits+k)))
    (capL capR : Region → ℕ)
    (i : Fin shiftsL.length) (j : Fin shiftsR.length) (run : ℤ) (cutoff : ℕ) (phaseMasks : Bool := false) (sourceGates : Bool := false) :
    let M := layout.middleBits
    let left := layout.physicalWalshBand false source good order leftBand
    let right := layout.physicalWalshBand true source good order rightBand
    let factors := if sourceGates then
      selectorLowSourceGatedRegionalFoldFactors good Γ Ξ left right QL QR normalL normalR aL aR
        shiftsL shiftsR regions sites capL capR i j run
      else selectorLowCachedRegionalFoldFactors good Γ Ξ left right QL QR normalL normalR aL aR
      shiftsL shiftsR regions sites capL capR i j run phaseMasks
    |lowRunNumerator factors cutoff| ≤ (2 : ℤ)^(14*(M+k)) ∧
      |highRunNumerator factors cutoff| ≤ (2 : ℤ)^(14*(M+k)) := by
  intro M left right factors
  let B : ℤ := 2^(M+k)*2^k
  have hf : ∀ a, |factors.left a| ≤ B ∧ |factors.right a| ≤ B :=
    layout.physicalRegionalRunFactors_abs_le source good order leftBand rightBand Γ Ξ QL QR
      normalL normalR aL aR shiftsL shiftsR regions sites capL capR i j run phaseMasks sourceGates
  obtain ⟨hLow,hHigh⟩ := lowHighRunNumerator_abs_le factors cutoff B
    (by unfold B; positivity) (fun a => (hf a).1) (fun a => (hf a).2)
  have hBase : (12 : ℤ)^(2*(M+k)) ≤ (2 : ℤ)^(8*(M+k)) := calc
    _ ≤ ((2 : ℤ)^4)^(2*(M+k)) :=
      pow_le_pow_left₀ (show (0 : ℤ) ≤ 12 by decide) (show (12 : ℤ) ≤ 2^4 by decide) _
    _ = _ := by
      rw [show 8*(M+k) = 4*(2*(M+k)) by omega]
      exact (pow_mul (2 : ℤ) 4 (2*(M+k))).symm
  have hAll : (12 : ℤ)^(2*(M+k))*B^2*4^(2*M) ≤ (2 : ℤ)^(14*(M+k)) := calc
    _ ≤ (2 : ℤ)^(8*(M+k))*B^2*4^(2*M) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBase (sq_nonneg B)) (by positivity)
    _ = (2 : ℤ)^(8*(M+k)+2*(M+k)+2*k+4*M) := by
      unfold B
      rw [mul_pow, ← pow_mul, ← pow_mul,show (4 : ℤ) = 2^2 by decide, ← pow_mul]
      simp only [pow_add]
      rw [Nat.mul_comm 2 (M+k),Nat.mul_comm 2 k]
      ring
    _ ≤ (2 : ℤ)^(14*(M+k)) := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by decide) (by omega)
  exact ⟨hLow.trans hAll,hHigh.trans hAll⟩

/-- The shared LCM and a complete request list of physical numerators
fit the same polynomial word envelope as the native accumulator. -/
theorem oracleLightPhysicalRunSlab_word {n M k runs : ℕ} (hn : 0 < n)
    (hM : M ≤ 3*(Nat.log 2 n+1)) (hDim : M+k ≤ 4*(Nat.log 2 n+1))
    (hRuns : runs ≤ 2^(16*(Nat.log 2 n+1))) :
    (Nat.lcmUpto (2*M) : ℤ)*runs*(2 : ℤ)^(14*(M+k)) ≤ (2*n : ℤ)^132 := by
  have hLcm := walshRedistribution_lcm_poly_le (H := 2*M) hn (by omega)
  have hBase : 2^(Nat.log 2 n+1) ≤ 2*n := by
    rw [pow_succ,Nat.mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  have hRuns' : runs ≤ (2*n)^16 := calc
    _ ≤ 2^(16*(Nat.log 2 n+1)) := hRuns
    _ = (2^(Nat.log 2 n+1))^16 := by rw [← pow_mul,Nat.mul_comm]
    _ ≤ _ := Nat.pow_le_pow_left hBase _
  have hDim' : 2^(14*(M+k)) ≤ (2*n)^56 := calc
    _ ≤ 2^((Nat.log 2 n+1)*56) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = (2^(Nat.log 2 n+1))^56 := pow_mul _ _ _
    _ ≤ _ := Nat.pow_le_pow_left hBase _
  have hNat : Nat.lcmUpto (2*M)*runs*2^(14*(M+k)) ≤ (2*n)^132 := calc
    _ ≤ (2*n)^60*(2*n)^16*(2*n)^56 := by gcongr
    _ = _ := by rw [← pow_add,← pow_add]
  exact_mod_cast hNat

/-- Translation lists of distinct shifts and the signed-run window fit
the word envelope even at their full alphabet cardinality. -/
theorem oracleLightPhysicalRunSlab_length_le {M k L left right : ℕ} (hL : 0 < L)
    (hM : M ≤ 3*L) (hDim : M+k ≤ 4*L)
    (hLeft : left ≤ 2^M) (hRight : right ≤ 2^M) :
    left*(right*(2*(M+k)+1)) ≤ 2^(16*L) := by
  have hRuns : 2*(M+k)+1 ≤ 2^(M+k+1) := calc
    _ ≤ 2*(M+k+1) := by omega
    _ ≤ 2*2^(M+k) := Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt Nat.lt_two_pow_self)
    _ = _ := by rw [pow_succ,Nat.mul_comm]
  calc
    _ ≤ 2^M*(2^M*2^(M+k+1)) := Nat.mul_le_mul hLeft (Nat.mul_le_mul hRight hRuns)
    _ = 2^(M+(M+(M+k+1))) := by rw [← pow_add,← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

/-- A two-region half-weight cover has at least a quarter of all shifts
available at each address, so its round count stays linear in request bits. -/
theorem walshTwoRegionTranslationRounds_half_le {a b capL capR requestBits : ℕ}
    (hL : a/2 ≤ capL) (hR : b/2 ≤ capR) :
    translationCoverRounds (2^(a+b)) (binaryBallVolume a capL*binaryBallVolume b capR) requestBits ≤
      5*requestBits := by
  let volume := binaryBallVolume a capL*binaryBallVolume b capR
  have hPos : 0 < volume := Nat.mul_pos (binaryBallVolume_pos _ _) (binaryBallVolume_pos _ _)
  have hVol : 2^(a+b) ≤ 4*volume := calc
    _ = 2^a*2^b := pow_add _ _ _
    _ ≤ (2*binaryBallVolume a capL)*(2*binaryBallVolume b capR) :=
      Nat.mul_le_mul (binaryBallVolume_half_lower _ _ hL) (binaryBallVolume_half_lower _ _ hR)
    _ = _ := by unfold volume; ring
  have hDiv : 2^(a+b)/volume ≤ 4 := by
    apply Nat.le_of_lt_succ
    exact (Nat.div_lt_iff_lt_mul hPos).mpr (by omega)
  change (2^(a+b)/volume+1)*requestBits ≤ 5*requestBits
  exact Nat.mul_le_mul_right _ (by omega)

/-- The canonical half-weight translation pair bound supplies the
logarithmic-power hypothesis of the count-finish clock. -/
theorem oracleLightPhysicalCanonicalRuns_log_le {M k L left right : ℕ} (hL : 2 ≤ L)
    (hM : M ≤ 3*L) (hDim : M+k ≤ 4*L)
    (hPairs : left*right ≤ 25*(2*M+k+1)^2) :
    left*(right*(2*(M+k)+1)) ≤ L^17 := by
  have hBits : 2*M+k+1 ≤ 8*L := by omega
  have hSigned : 2*(M+k)+1 ≤ 9*L := by omega
  have hPower : 14400 ≤ L^14 :=
    (by decide : 14400 ≤ 2^14).trans (Nat.pow_le_pow_left hL _)
  calc
    _ = (left*right)*(2*(M+k)+1) := by rw [Nat.mul_assoc]
    _ ≤ (25*(8*L)^2)*(9*L) :=
      Nat.mul_le_mul (hPairs.trans (Nat.mul_le_mul_left 25 (Nat.pow_le_pow_left hBits _))) hSigned
    _ = 14400*L^3 := by ring
    _ ≤ L^14*L^3 := Nat.mul_le_mul_right _ hPower
    _ = _ := by rw [← pow_add]

/-- Specialize both word guards of the count finish to the rounded
physical depth. The bound holds for every block-major request index. -/
theorem oracleLightPhysicalRunSlab_witness_word {x : OracleInst} {index runs : ℕ}
    (hp : 0 < x.p) (hn : 0 < x.n) (hs : x.s ≤ x.n)
    (hMiddle : 3*(oracleUnitPackedLayout x index hp).middleBits ≤ Nat.log 2 x.n+1)
    (hRuns : runs ≤ 2^(16*(Nat.log 2 x.n+1))) :
    let M := (oracleUnitPackedLayout x index hp).middleBits
    let k := ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊ - M
    (Nat.lcmUpto (2*M) : ℤ)*runs*(2 : ℤ)^(14*(M+k)) ≤ (2*x.n : ℤ)^132 ∧
    (4 : ℤ)^(M+k)*Nat.lcmUpto (2*M)*(2 : ℤ)^Nat.size x.s ≤ (2*x.n : ℤ)^132 := by
  intro M k
  let L := Nat.log 2 x.n+1
  change 3*M ≤ L at hMiddle
  have hM : M ≤ 3*L := by omega
  have hML : 3*(M : ℝ) ≤ (L : ℝ) := by exact_mod_cast hMiddle
  have hCeil : ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊ ≤ 4*L := by
    apply Nat.ceil_le.mpr
    push_cast
    nlinarith only [hML, Nat.cast_nonneg (α := ℝ) L]
  have hDim : M+k ≤ 4*L := by unfold k; omega
  exact ⟨oracleLightPhysicalRunSlab_word hn hM hDim hRuns,
    (walshLCMAccumulatorEnvelope (H := 2*M) (m := M) (k := k) hn (by omega) (by omega) hs).2⟩

open Filter in
/-- The small block exponent and the actual prime schedule together
bound the middle dimension more tightly than a general packed oracle. -/
theorem oracleLightHostPhysicalMiddle_le (threshold inflation degree : ℕ)
    (hThreshold : 2 ≤ threshold) (hInflation : 1 ≤ inflation) :
    ∀ᶠ n : ℕ in atTop, ∀ (x : OracleInst) (hp : 0 < x.p) (index : ℕ) (factors : List ℕ),
      x.n = n → x.s = fullFoldWitnessBlock n → 1 ≤ x.U → 3*x.U ≤ n^degree →
      x.p ≤ factors.prod → factors.length ≤ fullFoldWitnessPrimeRounds →
      (∀ q ∈ factors, q ∈ foldedPrimePoolList (2^Nat.clog 2
        (scheduleCutoffGuard threshold inflation (3*x.U) (fullFoldWitnessBlock n)
          fullFoldWitnessPrimeRounds))) →
      3*(oracleUnitPackedLayout x index hp).middleBits ≤ Nat.log 2 n+1 := by
  filter_upwards [oracleLightHostPhysicalTrialFourth_le threshold inflation degree
    hThreshold hInflation,eventually_ge_atTop (4 : ℕ)] with n hFourth hn
  intro x hp index factors hx hs hU hDegree hProd hLen hPool
  have hFit : oracleLightPhysicalTrialFits 4 x.n x.s x.p := by
    rw [hx,hs]
    exact ⟨hn,hFourth x.U x.p factors hU hDegree hProd hLen hPool⟩
  change 3*Nat.clog 4 (x.s*x.p) ≤ Nat.log 2 n+1
  simpa only [hx] using oracleLightPhysicalTrialFits_middle le_rfl hFit

/-- The schedulers may sum over the translation axes before writing
the signed-run slab, without changing the count identity. -/
theorem selectorTranslatedRunSum_collapse_axes {left right dim : ℕ}
    (value : Fin left → Fin right → ℤ → ℤ) :
    (∑ r ∈ Finset.Icc (-(dim : ℤ)) dim, ∑ i, ∑ j, value i j r) =
      ∑ i, ∑ j, ∑ r ∈ Finset.Icc (-(dim : ℤ)) dim, value i j r := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]

theorem selectorTranslatedRun_collapse_axes_abs_le {left right : ℕ}
    (value : Fin left → Fin right → ℤ) {B : ℤ}
    (hB : ∀ i j, |value i j| ≤ B) :
    |∑ i, ∑ j, value i j| ≤ (left : ℤ)*right*B := calc
  _ ≤ ∑ i, |∑ j, value i j| := Finset.abs_sum_le_sum_abs _ _
  _ ≤ ∑ _i : Fin left, ∑ _j : Fin right, B :=
    Finset.sum_le_sum (fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum (fun j _ => hB i j)))
  _ = _ := by simp; ring

/-- Instantiate the finish layout with one translation entry on each
axis when both producer slabs have already summed the shift pairs. -/
theorem selectorTranslatedRun_collapse_axes_count {left right dim : ℕ}
    (low high : Fin left → Fin right → ℤ → ℤ) (count : ℤ)
    (hCount : (∑ i, ∑ j, ∑ r ∈ Finset.Icc (-(dim : ℤ)) dim, low i j r) +
      (∑ i, ∑ j, ∑ r ∈ Finset.Icc (-(dim : ℤ)) dim, high i j r) = count) :
    (∑ _i : Fin 1, ∑ _j : Fin 1, ∑ r ∈ Finset.Icc (-(dim : ℤ)) dim, ∑ i, ∑ j, low i j r) +
      (∑ _i : Fin 1, ∑ _j : Fin 1, ∑ r ∈ Finset.Icc (-(dim : ℤ)) dim, ∑ i, ∑ j, high i j r) = count := by
  simpa only [Fin.sum_univ_one,selectorTranslatedRunSum_collapse_axes] using hCount

set_option maxHeartbeats 1000000 in
/-- Pass ranked scheduler output to the concrete count loop. The exact
run identities and per-coefficient bounds imply the slab invariants the
loop needs, without an independent assertion about sums of memory cells. -/
theorem oracleLightTranslatedCountFinish_fromRanked_ends
    {lim : Limits} {P : Program}
    {entry pFinish pSum pNormalize pQuot d fr lo hi H scale powers bits left right dim : ℕ}
    {x : OracleInst} {μ₀ μ : ℕ → ℤ} {ready : Set ℤ}
    (low high : Fin x.len → Fin left → Fin right → ℤ → ℤ) (B : ℤ)
    (he : P[entry]? = some (oracleLightTranslatedCountFinishBody pFinish))
    (hf : P[pFinish]? = some (selectorTranslatedRunLCMFinishBody pSum pNormalize))
    (hs : P[pSum]? = some selectorTranslatedRunSumBody)
    (hn : P[pNormalize]? = some (selectorTranslatedNormalizeBody pQuot))
    (hq : P[pQuot]? = some exactQuotientBody)
    (hDepth : d+2 < lim.depth) (hScale : 0 < scale) (hBlock : x.s < 2^bits)
    (hPowers : Seg μ powers (powList 2 bits))
    (hFit : powers+bits ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hWord : ((Nat.lcmUpto H*scale : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hDst : fr+x.len ≤ lim.space)
    (hKept : Kept μ₀ μ fr) :
    let runs := left*(right*(2*dim+1))
    runs ≤ lim.space →
    lo+x.len*runs ≤ lim.space → hi+x.len*runs ≤ lim.space →
    Apart fr x.len lo (x.len*runs) → Apart fr x.len hi (x.len*runs) →
    Apart fr x.len powers bits →
    oracleLightDenseSpan ready lo (x.len*runs : ℕ) →
    oracleLightDenseSpan ready hi (x.len*runs : ℕ) →
    oracleLightDenseSpan ready powers bits →
    (∀ q i j r, |low q i j r| ≤ B ∧ |high q i j r| ≤ B) →
    (Nat.lcmUpto H : ℤ)*runs*B ≤ lim.word →
    (∀ q i j r, μ (lo+q.val*runs+(selectorTranslatedRunRank left right (2*dim+1) (i,j,r)).val) =
      low q i j ((r.val : ℤ)-dim)) →
    (∀ q i j r, μ (hi+q.val*runs+(selectorTranslatedRunRank left right (2*dim+1) (i,j,r)).val) =
      (Nat.lcmUpto H : ℤ)*high q i j ((r.val : ℤ)-dim)) →
    (∀ q, let J := Finset.Icc (-(dim : ℤ)) dim
      (∑ i, ∑ j, ∑ r ∈ J, low q i j r)+(∑ i, ∑ j, ∑ r ∈ J, high q i j r) =
        (scale : ℤ)*(blockMajorModularCount x.n x.s x.p x.AB x.BC x.AC q.val : ℤ)) →
    let args : List ℤ := [fr,x.len,lo,hi,runs,((Nat.lcmUpto H*scale : ℕ) : ℤ),powers,bits,Nat.lcmUpto H]
    ∃ out t final, t ≤ oracleLightTranslatedCountFinishTime x.len runs bits ∧
      OracleNativeInitializedExec lim P d (oracleLightTranslatedCountFinishBody pFinish)
        ⟨frame args,μ⟩ out t ready final ∧
      oracleLightDenseSpan final fr x.len ∧ foldedScratchOracleTask.Post x μ₀ fr (out.loc 0) out.mem := by
  intro runs hRuns hLo hHi hSepLo hSepHi hSepP hLiveLo hLiveHi hLiveP hAbs hBound hLow hHigh hRawSum
  have hLcm : (0 : ℤ) ≤ Nat.lcmUpto H := by positivity
  have hLowAbs : ∀ q : Fin x.len,
      (Nat.lcmUpto H : ℤ)*(∑ t ∈ Finset.range runs, |μ (lo+q.val*runs+t)|) ≤ lim.word := by
    intro q
    have hTerms : (∑ t ∈ Finset.range runs, |μ (lo+q.val*runs+t)|) ≤ (runs : ℤ)*B := calc
      _ ≤ ∑ t ∈ Finset.range runs, B := by
        apply Finset.sum_le_sum
        intro t ht
        obtain ⟨⟨i,j,r⟩,heq⟩ := (selectorTranslatedRunRank left right (2*dim+1)).surjective
          ⟨t,Finset.mem_range.mp ht⟩
        rw [← show (selectorTranslatedRunRank left right (2*dim+1) (i,j,r)).val = t from
          congrArg Fin.val heq, hLow q i j r]
        exact (hAbs q i j _).1
      _ = _ := by simp
    exact (mul_le_mul_of_nonneg_left hTerms hLcm).trans (by rwa [← mul_assoc])
  have hHighAbs : ∀ q : Fin x.len,
      (∑ t ∈ Finset.range runs, |μ (hi+q.val*runs+t)|) ≤ lim.word := by
    intro q
    calc
      _ ≤ ∑ t ∈ Finset.range runs, (Nat.lcmUpto H : ℤ)*B := by
        apply Finset.sum_le_sum
        intro t ht
        obtain ⟨⟨i,j,r⟩,heq⟩ := (selectorTranslatedRunRank left right (2*dim+1)).surjective
          ⟨t,Finset.mem_range.mp ht⟩
        rw [← show (selectorTranslatedRunRank left right (2*dim+1) (i,j,r)).val = t from
          congrArg Fin.val heq, hHigh q i j r, abs_mul,abs_of_nonneg hLcm]
        exact mul_le_mul_of_nonneg_left (hAbs q i j _).2 hLcm
      _ = (Nat.lcmUpto H : ℤ)*runs*B := by simp; ring
      _ ≤ _ := hBound
  have hSum : ∀ q : Fin x.len,
      (Nat.lcmUpto H : ℤ)*(∑ t ∈ Finset.range runs, μ (lo+q.val*runs+t))+
        (∑ t ∈ Finset.range runs, μ (hi+q.val*runs+t)) = ((Nat.lcmUpto H*scale : ℕ) : ℤ)*
          (blockMajorModularCount x.n x.s x.p x.AB x.BC x.AC q.val : ℤ) := by
    intro q
    rw [selectorTranslatedRunRank_sum (fun i j r => low q i j ((r.val : ℤ)-dim)) (hLow q),
      selectorTranslatedRunRank_sum (fun i j r => (Nat.lcmUpto H : ℤ)*high q i j ((r.val : ℤ)-dim)) (hHigh q)]
    simp_rw [← Finset.mul_sum,selectorTranslatedRunOrdinal_sum]
    rw [← mul_add,hRawSum q,Nat.cast_mul,mul_assoc]
  have hSemantic := oracleLightTranslatedCountFinish_meets he hf hs hn hq hDepth hScale hBlock
    hPowers hFit hSpace hWord hDst hRuns hLo hHi hSepLo hSepHi hSepP
    (fun i hi => hLowAbs ⟨i,hi⟩) (fun i hi => hHighAbs ⟨i,hi⟩) (fun i hi => hSum ⟨i,hi⟩) hKept
  exact oracleLightTranslatedCountFinish_ends he hf hs hn hq hSemantic hLiveLo hLiveHi hLiveP

set_option maxHeartbeats 1000000 in
/-- Consume one numerator per request and signed run, with the two
translation axes already accumulated by the low and high schedulers. -/
theorem oracleLightTranslatedCountFinish_fromCollapsed_ends
    {lim : Limits} {P : Program}
    {entry pFinish pSum pNormalize pQuot d fr lo hi H scale powers bits left right dim : ℕ}
    {x : OracleInst} {μ₀ μ : ℕ → ℤ} {ready : Set ℤ}
    (low high : Fin x.len → Fin left → Fin right → ℤ → ℤ) (B : ℤ)
    (he : P[entry]? = some (oracleLightTranslatedCountFinishBody pFinish))
    (hf : P[pFinish]? = some (selectorTranslatedRunLCMFinishBody pSum pNormalize))
    (hs : P[pSum]? = some selectorTranslatedRunSumBody)
    (hn : P[pNormalize]? = some (selectorTranslatedNormalizeBody pQuot))
    (hq : P[pQuot]? = some exactQuotientBody)
    (hDepth : d+2 < lim.depth) (hScale : 0 < scale) (hBlock : x.s < 2^bits)
    (hPowers : Seg μ powers (powList 2 bits))
    (hFit : powers+bits ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hWord : ((Nat.lcmUpto H*scale : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hDst : fr+x.len ≤ lim.space) (hKept : Kept μ₀ μ fr) :
    let runs := 2*dim+1
    runs ≤ lim.space →
    lo+x.len*runs ≤ lim.space → hi+x.len*runs ≤ lim.space →
    Apart fr x.len lo (x.len*runs) → Apart fr x.len hi (x.len*runs) →
    Apart fr x.len powers bits →
    oracleLightDenseSpan ready lo (x.len*runs : ℕ) →
    oracleLightDenseSpan ready hi (x.len*runs : ℕ) →
    oracleLightDenseSpan ready powers bits →
    (∀ q i j r, |low q i j r| ≤ B ∧ |high q i j r| ≤ B) →
    (Nat.lcmUpto H : ℤ)*(left*(right*runs) : ℕ)*B ≤ lim.word →
    (∀ (q : Fin x.len) (r : Fin runs), μ (lo+q.val*runs+r.val) =
      ∑ i, ∑ j, low q i j ((r.val : ℤ)-dim)) →
    (∀ (q : Fin x.len) (r : Fin runs), μ (hi+q.val*runs+r.val) =
      (Nat.lcmUpto H : ℤ)*∑ i, ∑ j, high q i j ((r.val : ℤ)-dim)) →
    (∀ q, let J := Finset.Icc (-(dim : ℤ)) dim
      (∑ i, ∑ j, ∑ r ∈ J, low q i j r)+(∑ i, ∑ j, ∑ r ∈ J, high q i j r) =
        (scale : ℤ)*(blockMajorModularCount x.n x.s x.p x.AB x.BC x.AC q.val : ℤ)) →
    let args : List ℤ := [fr,x.len,lo,hi,runs,((Nat.lcmUpto H*scale : ℕ) : ℤ),powers,bits,Nat.lcmUpto H]
    ∃ out t final, t ≤ oracleLightTranslatedCountFinishTime x.len runs bits ∧
      OracleNativeInitializedExec lim P d (oracleLightTranslatedCountFinishBody pFinish)
        ⟨frame args,μ⟩ out t ready final ∧
      oracleLightDenseSpan final fr x.len ∧ foldedScratchOracleTask.Post x μ₀ fr (out.loc 0) out.mem := by
  intro runs hRuns hLo hHi hSepLo hSepHi hSepP hLiveLo hLiveHi hLiveP hAbs hBound hLow hHigh hRawSum
  let loSum (q : Fin x.len) (_ _ : Fin 1) (r : ℤ) := ∑ i, ∑ j, low q i j r
  let hiSum (q : Fin x.len) (_ _ : Fin 1) (r : ℤ) := ∑ i, ∑ j, high q i j r
  have hAbs' q (i j : Fin 1) (r : ℤ) :
      |loSum q i j r| ≤ (left : ℤ)*right*B ∧ |hiSum q i j r| ≤ (left : ℤ)*right*B :=
    ⟨selectorTranslatedRun_collapse_axes_abs_le _ (fun a b => (hAbs q a b r).1),
      selectorTranslatedRun_collapse_axes_abs_le _ (fun a b => (hAbs q a b r).2)⟩
  have hBound' : (Nat.lcmUpto H : ℤ)*(1*(1*runs) : ℕ)*((left : ℤ)*right*B) ≤ lim.word := by
    convert hBound using 1
    push_cast
    ring
  have hRank (i j : Fin 1) (r : Fin runs) :
      (selectorTranslatedRunRank 1 1 runs (i,j,r)).val = r.val := by
    rw [selectorTranslatedRunRank_val,show i.val = 0 by omega,show j.val = 0 by omega]
    simp
  simpa only [Nat.one_mul] using oracleLightTranslatedCountFinish_fromRanked_ends
    loSum hiSum ((left : ℤ)*right*B) he hf hs hn hq hDepth hScale hBlock hPowers hFit hSpace hWord hDst hKept
    (by simpa only [Nat.one_mul] using hRuns)
    (by simpa only [Nat.one_mul] using hLo) (by simpa only [Nat.one_mul] using hHi)
    (by simpa only [Nat.one_mul] using hSepLo) (by simpa only [Nat.one_mul] using hSepHi) hSepP
    (by simpa only [Nat.one_mul] using hLiveLo) (by simpa only [Nat.one_mul] using hLiveHi)
    hLiveP hAbs' hBound'
    (fun q i j r => by
      simp only [Nat.one_mul]
      rw [show (selectorTranslatedRunRank 1 1 (2*dim+1) (i,j,r)).val = r.val from hRank i j r]
      exact hLow q r)
    (fun q i j r => by
      simp only [Nat.one_mul]
      rw [show (selectorTranslatedRunRank 1 1 (2*dim+1) (i,j,r)).val = r.val from hRank i j r]
      exact hHigh q r)
    (fun q => selectorTranslatedRun_collapse_axes_count (low q) (high q) _ (hRawSum q))

/-- The data shared by the native low and high regional run schedulers. -/
structure PhysicalFullFoldRunPlan (M k : ℕ) (Region : Type*) where
  shiftsL : List (Fin M → ZMod 2)
  shiftsR : List (Fin M → ZMod 2)
  regions : Finset Region
  sites : Region → Finset (Fin (M+k))
  capL : Region → ℕ
  capR : Region → ℕ

/-- The run factors at the physical band and suffix selected by a
block-major request. Both scheduler outputs use this operand pair. -/
noncomputable def OraclePackedLayout.physicalFullFoldRunFactors
    {x : OracleInst} {index k : ℕ} [NeZero x.p] {Region : Type*}
    (layout : OraclePackedLayout x index) (source : ℕ → ℤ) (hn : 0 < x.n)
    (plan : PhysicalFullFoldRunPlan layout.middleBits k Region)
    (i : Fin plan.shiftsL.length) (j : Fin plan.shiftsR.length) (run : ℤ) (phaseMasks : Bool := false) (sourceGates : Bool := false) :
    LowRunFactors ℤ layout.middleBits k :=
  let M := layout.middleBits
  let good := selectorPhysicalGoodCatalog M k
  let order := selectorPhysicalSortedSuffixRank good
  let width := selectorPhysicalBandWidth good
  let hw := selectorPhysicalBandWidth_pos good (selectorPhysicalGoodCatalog_density M k)
  let pos := layout.positions source hn
  let l := (finProdFinEquiv pos.1).val
  let r := (finProdFinEquiv pos.2).val
  let QL := order.symm ⟨l%width,Nat.mod_lt _ hw⟩
  let QR := order.symm ⟨r%width,Nat.mod_lt _ hw⟩
  let pair := deterministicBinaryLocatorMatrices M k Finset.univ
  if sourceGates then
    selectorLowSourceGatedRegionalFoldFactors good pair.1 pair.2
      (layout.physicalWalshBand false source good order (l/width))
      (layout.physicalWalshBand true source good order (r/width))
      QL.1.val QR.1.val QL.2.1 QR.2.1 QL.2.2 QR.2.2
      plan.shiftsL plan.shiftsR plan.regions plan.sites plan.capL plan.capR i j run
  else selectorLowCachedRegionalFoldFactors good pair.1 pair.2
    (layout.physicalWalshBand false source good order (l/width))
    (layout.physicalWalshBand true source good order (r/width))
    QL.1.val QR.1.val QL.2.1 QR.2.1 QL.2.2 QR.2.2
    plan.shiftsL plan.shiftsR plan.regions plan.sites plan.capL plan.capR i j run phaseMasks

/-- At the canonical cutoff, the two source-gated slabs recover the
block-major count for the requested physical position. -/
theorem OraclePackedLayout.physicalSourceGatedRunFactors_count
    {x : OracleInst} {index k fr : ℕ} [NeZero x.p] {Region : Type*}
    (layout : OraclePackedLayout x index) {source : ℕ → ℤ}
    (hPre : x.toTriInst.Pre source fr) (hn : 0 < x.n)
    (plan : PhysicalFullFoldRunPlan layout.middleBits k Region) :
    let M := layout.middleBits
    let good := selectorPhysicalGoodCatalog M k
    let Γ := (deterministicBinaryLocatorMatrices M k Finset.univ).1
    (∀ Q ∈ good, ∀ q, ∃ s ∈ plan.shiftsL, walshRegionalTranslationGood Γ Q plan.regions plan.sites plan.capL
      (walshVectorEquiv M q) s = true) →
    (∀ Q ∈ good, ∀ q, ∃ s ∈ plan.shiftsR, walshRegionalTranslationGood Γ Q plan.regions plan.sites plan.capR
      (walshVectorEquiv M q) s = true) →
    let cutoff := selectorLowFullFoldCutoff M
    let f := fun i j r => layout.physicalFullFoldRunFactors source hn plan i j r (sourceGates := true)
    let runs := Finset.Icc (-(M+k : ℕ) : ℤ) (M+k : ℕ)
    (∑ i, ∑ j, ∑ r ∈ runs, lowRunNumerator (f i j r) cutoff) +
      (∑ i, ∑ j, ∑ r ∈ runs, highRunNumerator (f i j r) cutoff) =
      (4 : ℤ)^(M+k)*(blockMajorModularCount x.n x.s x.p x.AB x.BC x.AC index : ℤ) := by
  intro M good Γ hL hR cutoff f runs
  let order := selectorPhysicalSortedSuffixRank good
  let width := selectorPhysicalBandWidth good
  let hw := selectorPhysicalBandWidth_pos good (selectorPhysicalGoodCatalog_density M k)
  let pos := layout.positions source hn
  let QL := order.symm ⟨(finProdFinEquiv pos.1).val%width,Nat.mod_lt _ hw⟩
  let QR := order.symm ⟨(finProdFinEquiv pos.2).val%width,Nat.mod_lt _ hw⟩
  exact layout.physicalRegionalRunCounts hPre hn plan.shiftsL plan.shiftsR plan.regions plan.sites
    plan.capL plan.capR (fun _ _ _ => cutoff) false true (hL _ QL.1.property) (hR _ QR.1.property)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
/-- The canonical packed request supplies both channel coefficient bounds
from its binary physical bands. -/
theorem OraclePackedLayout.physicalFullFoldRunFactors_channel_abs_le
    {x : OracleInst} {index k : ℕ} [NeZero x.p] {Region : Type*}
    (layout : OraclePackedLayout x index) (source : ℕ → ℤ) (hn : 0 < x.n)
    (plan : PhysicalFullFoldRunPlan layout.middleBits k Region)
    (i : Fin plan.shiftsL.length) (j : Fin plan.shiftsR.length) (run : ℤ)
    (channel : Finset (LowRunSite layout.middleBits)) (degree : ℕ) (phaseMasks : Bool := false) (sourceGates : Bool := false) :
    let M := layout.middleBits
    let f := layout.physicalFullFoldRunFactors source hn plan i j run phaseMasks sourceGates
    let B := (12 : ℤ)^(M+k)*((2 : ℤ)^(M+k)*2^k)*2^(2*M)
    |(lowRunChannelPolynomial false f.left channel).coeff degree| ≤ B ∧
    |(lowRunChannelPolynomial true f.right channel).coeff degree| ≤ B := by
  intro M f B
  let good := selectorPhysicalGoodCatalog M k
  let order := selectorPhysicalSortedSuffixRank good
  let width := selectorPhysicalBandWidth good
  let hw := selectorPhysicalBandWidth_pos good (selectorPhysicalGoodCatalog_density M k)
  let pos := layout.positions source hn
  let l := (finProdFinEquiv pos.1).val
  let r := (finProdFinEquiv pos.2).val
  let QL := order.symm ⟨l%width,Nat.mod_lt _ hw⟩
  let QR := order.symm ⟨r%width,Nat.mod_lt _ hw⟩
  let pair := deterministicBinaryLocatorMatrices M k Finset.univ
  have hf := layout.physicalRegionalRunFactors_abs_le source good order (l/width) (r/width)
    pair.1 pair.2 QL.1.val QR.1.val QL.2.1 QR.2.1 QL.2.2 QR.2.2
    plan.shiftsL plan.shiftsR plan.regions plan.sites plan.capL plan.capR i j run phaseMasks sourceGates
  have hCard : (Fintype.card (AlignedRawHalf M k) : ℤ) = (12 : ℤ)^(M+k) := by
    simp only [AlignedRawHalf,Fintype.card_prod,Fintype.card_fun,Fintype.card_sum,Fintype.card_fin]
    push_cast
    rw [← mul_pow]
    norm_num
  constructor
  · have h := selectorLowRunChannelCoeff_abs_le false f.left channel degree _
      (fun a => (hf a).1)
    rw [hCard] at h
    exact h
  · have h := selectorLowRunChannelCoeff_abs_le true f.right channel degree _
      (fun a => (hf a).2)
    rw [hCard] at h
    exact h

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
/-- Supply the arithmetic and word bounds for the canonical physical
run plan with the same cutoff used by both native schedulers. -/
theorem OraclePackedLayout.physicalFullFoldRunFactors_spec
    {x : OracleInst} {index k fr : ℕ} [NeZero x.p] {Region : Type*}
    (layout : OraclePackedLayout x index) {source : ℕ → ℤ}
    (hPre : x.toTriInst.Pre source fr) (hn : 0 < x.n)
    (plan : PhysicalFullFoldRunPlan layout.middleBits k Region) (phaseMasks : Bool := false) (sourceGates : Bool := false) :
    let M := layout.middleBits
    let good := selectorPhysicalGoodCatalog M k
    let Γ := (deterministicBinaryLocatorMatrices M k Finset.univ).1
    (∀ Q ∈ good, ∀ q, ∃ s ∈ plan.shiftsL, walshRegionalTranslationGood Γ Q plan.regions plan.sites plan.capL
      (walshVectorEquiv M q) s = true) →
    (∀ Q ∈ good, ∀ q, ∃ s ∈ plan.shiftsR, walshRegionalTranslationGood Γ Q plan.regions plan.sites plan.capR
      (walshVectorEquiv M q) s = true) →
    let cutoff := selectorLowFullFoldCutoff M
    let low := fun i j r => lowRunNumerator (layout.physicalFullFoldRunFactors source hn plan i j r phaseMasks sourceGates) cutoff
    let high := fun i j r => highRunNumerator (layout.physicalFullFoldRunFactors source hn plan i j r phaseMasks sourceGates) cutoff
    let runs := Finset.Icc (-(M+k : ℕ) : ℤ) (M+k : ℕ)
    ((∑ i, ∑ j, ∑ r ∈ runs, low i j r)+(∑ i, ∑ j, ∑ r ∈ runs, high i j r) =
      (4 : ℤ)^(M+k)*(blockMajorModularCount x.n x.s x.p x.AB x.BC x.AC index : ℤ)) ∧
    (∀ i j r, |low i j r| ≤ (2 : ℤ)^(14*(M+k)) ∧ |high i j r| ≤ (2 : ℤ)^(14*(M+k))) := by
  intro M good Γ hL hR cutoff low high runs
  let order := selectorPhysicalSortedSuffixRank good
  let width := selectorPhysicalBandWidth good
  let hw := selectorPhysicalBandWidth_pos good (selectorPhysicalGoodCatalog_density M k)
  let pos := layout.positions source hn
  let l := (finProdFinEquiv pos.1).val
  let r := (finProdFinEquiv pos.2).val
  let QL := order.symm ⟨l%width,Nat.mod_lt _ hw⟩
  let QR := order.symm ⟨r%width,Nat.mod_lt _ hw⟩
  constructor
  · exact layout.physicalRegionalRunCounts hPre hn plan.shiftsL plan.shiftsR plan.regions plan.sites
      plan.capL plan.capR (fun _ _ _ => cutoff) phaseMasks sourceGates (hL _ QL.1.property) (hR _ QR.1.property)
  · intro i j run
    exact layout.physicalRegionalRunNumerator_abs_le source good order (l/width) (r/width)
      Γ (deterministicBinaryLocatorMatrices M k Finset.univ).2 QL.1.val QR.1.val
      QL.2.1 QR.2.1 QL.2.2 QR.2.2 plan.shiftsL plan.shiftsR plan.regions plan.sites
      plan.capL plan.capR i j run cutoff phaseMasks sourceGates

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
/-- Each stored signed-run cell fits the physical word envelope,
including the shared LCM multiplier on the high side. -/
theorem oracleLightPhysicalCollapsedRunCells_abs_le
    {x : OracleInst} [NeZero x.p] {source : ℕ → ℤ} {fr : ℕ} {Region : Type*}
    (hp : 0 < x.p) (hn : 0 < x.n)
    (hPre : x.toTriInst.Pre source fr) (hSmall : x.s ≤ x.n) (phaseMasks : Bool := true) (sourceGates : Bool := false) :
    let M := (oracleUnitPackedLayout x 0 hp).middleBits
    let k := ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊ - M
    let good := selectorPhysicalGoodCatalog M k
    let Γ := (deterministicBinaryLocatorMatrices M k Finset.univ).1
    ∀ (plan : PhysicalFullFoldRunPlan M k Region),
    3*M ≤ Nat.log 2 x.n+1 → plan.shiftsL.length ≤ 2^M → plan.shiftsR.length ≤ 2^M →
    (∀ Q ∈ good, ∀ q, ∃ s ∈ plan.shiftsL, walshRegionalTranslationGood Γ Q plan.regions plan.sites plan.capL
      (walshVectorEquiv M q) s = true) →
    (∀ Q ∈ good, ∀ q, ∃ s ∈ plan.shiftsR, walshRegionalTranslationGood Γ Q plan.regions plan.sites plan.capR
      (walshVectorEquiv M q) s = true) →
    ∀ (q : Fin x.len) (run : ℤ),
      let factors := fun i j =>
        (oracleUnitPackedLayout x q.val hp).physicalFullFoldRunFactors source hn plan i j run phaseMasks sourceGates
      let cutoff := selectorLowFullFoldCutoff M
      |∑ i, ∑ j, lowRunNumerator (factors i j) cutoff| ≤ (2*x.n : ℤ)^132 ∧
      |(Nat.lcmUpto (2*M) : ℤ)*∑ i, ∑ j, highRunNumerator (factors i j) cutoff| ≤ (2*x.n : ℤ)^132 := by
  intro M k good Γ plan hMiddle hLeft hRight hCoverL hCoverR q run factors cutoff
  let L := Nat.log 2 x.n+1
  let pairs := plan.shiftsL.length*plan.shiftsR.length
  let B : ℤ := 2^(14*(M+k))
  have hPairs : pairs ≤ 2^(16*L) := calc
    _ ≤ 2^M*2^M := Nat.mul_le_mul hLeft hRight
    _ = 2^(M+M) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hGuard := (oracleLightPhysicalRunSlab_witness_word (index := 0) hp hn hSmall hMiddle hPairs).1
  have hSpec := ((oracleUnitPackedLayout x q.val hp).physicalFullFoldRunFactors_spec
    hPre hn plan phaseMasks sourceGates hCoverL hCoverR).2
  have hLo := selectorTranslatedRun_collapse_axes_abs_le
    (fun i j => lowRunNumerator (factors i j) cutoff) (B := B)
    (fun i j => (hSpec i j run).1)
  have hHi := selectorTranslatedRun_collapse_axes_abs_le
    (fun i j => highRunNumerator (factors i j) cutoff) (B := B)
    (fun i j => (hSpec i j run).2)
  have hScale : (1 : ℤ) ≤ Nat.lcmUpto (2*M) := by exact_mod_cast Nat.lcmUpto_pos (2*M)
  change (Nat.lcmUpto (2*M) : ℤ)*pairs*B ≤ _ at hGuard
  have hGuard' : (Nat.lcmUpto (2*M) : ℤ)*((pairs : ℤ)*B) ≤ (2*x.n : ℤ)^132 := by
    rwa [← mul_assoc]
  have hNonneg : 0 ≤ (pairs : ℤ)*B :=
    mul_nonneg (Int.ofNat_zero_le pairs) (pow_nonneg (by decide : (0 : ℤ) ≤ 2) _)
  have hLCMNonneg : (0 : ℤ) ≤ Nat.lcmUpto (2*M) := Int.ofNat_zero_le _
  have hProduct : (plan.shiftsL.length : ℤ)*plan.shiftsR.length = (pairs : ℤ) :=
    (Nat.cast_mul _ _).symm
  have hProductB := le_of_eq (congrArg (fun z : ℤ => z*B) hProduct)
  have hUnscaled : (pairs : ℤ)*B ≤ (2*x.n : ℤ)^132 :=
    (le_mul_of_one_le_left hNonneg hScale).trans hGuard'
  change |∑ i, ∑ j, lowRunNumerator (factors i j) cutoff| ≤ _ ∧
    |(Nat.lcmUpto (2*M) : ℤ)*∑ i, ∑ j, highRunNumerator (factors i j) cutoff| ≤ _
  constructor
  · exact hLo.trans (hProductB.trans hUnscaled)
  · rw [abs_mul, abs_of_nonneg hLCMNonneg]
    exact (mul_le_mul_of_nonneg_left (hHi.trans hProductB) hLCMNonneg).trans hGuard'

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
/-- Finish a canonical physical oracle trial once the two native
schedulers have published their signed-run slabs. The layout, cutoff,
numerator identities and word bounds are fixed by the physical plan. -/
theorem oracleLightPhysicalCollapsedCountFinish_ends
    {lim : Limits} {P : Program} {entry pFinish pSum pNormalize pQuot d fr inputFr lo hi powers : ℕ}
    {x : OracleInst} [NeZero x.p] {source mem : ℕ → ℤ} {ready : Set ℤ} {Region : Type*}
    (hp : 0 < x.p) (hN : 0 < x.n) (hPre : x.toTriInst.Pre source inputFr) (hSmallBlock : x.s ≤ x.n)
    (he : P[entry]? = some (oracleLightTranslatedCountFinishBody pFinish))
    (hf : P[pFinish]? = some (selectorTranslatedRunLCMFinishBody pSum pNormalize))
    (hs : P[pSum]? = some selectorTranslatedRunSumBody)
    (hn : P[pNormalize]? = some (selectorTranslatedNormalizeBody pQuot))
    (hq : P[pQuot]? = some exactQuotientBody)
    (hDepth : d+2 < lim.depth) (hPowers : Seg mem powers (powList 2 (Nat.size x.s)))
    (hPowersFit : powers+Nat.size x.s ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hWord : (2*x.n : ℤ)^132 ≤ lim.word) (hDst : fr+x.len ≤ lim.space)
    (hKept : Kept source mem fr) (phaseMasks : Bool := false) (sourceGates : Bool := false) :
    let M := (oracleUnitPackedLayout x 0 hp).middleBits
    let k := ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊ - M
    let dim := M+k
    let runs := 2*dim+1
    let H := 2*M
    let scale := (4 : ℕ)^dim
    let bits := Nat.size x.s
    let good := selectorPhysicalGoodCatalog M k
    let Γ := (deterministicBinaryLocatorMatrices M k Finset.univ).1
    ∀ (plan : PhysicalFullFoldRunPlan M k Region),
    3*M ≤ Nat.log 2 x.n+1 → plan.shiftsL.length ≤ 2^M → plan.shiftsR.length ≤ 2^M →
    (∀ Q ∈ good, ∀ q, ∃ s ∈ plan.shiftsL, walshRegionalTranslationGood Γ Q plan.regions plan.sites plan.capL
      (walshVectorEquiv M q) s = true) →
    (∀ Q ∈ good, ∀ q, ∃ s ∈ plan.shiftsR, walshRegionalTranslationGood Γ Q plan.regions plan.sites plan.capR
      (walshVectorEquiv M q) s = true) →
    runs ≤ lim.space → lo+x.len*runs ≤ lim.space → hi+x.len*runs ≤ lim.space →
    Apart fr x.len lo (x.len*runs) → Apart fr x.len hi (x.len*runs) → Apart fr x.len powers bits →
    oracleLightDenseSpan ready lo (x.len*runs : ℕ) →
    oracleLightDenseSpan ready hi (x.len*runs : ℕ) →
    oracleLightDenseSpan ready powers bits →
    let factors (q : Fin x.len) i j r :=
      (oracleUnitPackedLayout x q.val hp).physicalFullFoldRunFactors source hN plan i j r phaseMasks sourceGates
    let cutoff := selectorLowFullFoldCutoff M
    (∀ (q : Fin x.len) (r : Fin runs), mem (lo+q.val*runs+r.val) =
      ∑ i, ∑ j, lowRunNumerator (factors q i j ((r.val : ℤ)-dim)) cutoff) →
    (∀ (q : Fin x.len) (r : Fin runs), mem (hi+q.val*runs+r.val) =
      (Nat.lcmUpto H : ℤ)*∑ i, ∑ j, highRunNumerator (factors q i j ((r.val : ℤ)-dim)) cutoff) →
    let args : List ℤ := [fr,x.len,lo,hi,runs,((Nat.lcmUpto H*scale : ℕ) : ℤ),powers,bits,Nat.lcmUpto H]
    ∃ out t final, t ≤ oracleLightTranslatedCountFinishTime x.len runs bits ∧
      OracleNativeInitializedExec lim P d (oracleLightTranslatedCountFinishBody pFinish)
        ⟨frame args,mem⟩ out t ready final ∧
      oracleLightDenseSpan final fr x.len ∧ foldedScratchOracleTask.Post x source fr (out.loc 0) out.mem := by
  intro M k dim runs H scale bits good Γ plan hMiddle hLeft hRight hCoverL hCoverR
    hRuns hLo hHi hSepLo hSepHi hSepP hLiveLo hLiveHi hLiveP factors cutoff hLow hHigh
  let L := Nat.log 2 x.n+1
  have hMR : 3*(M : ℝ) ≤ (L : ℝ) := by exact_mod_cast hMiddle
  have hCeil : ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊ ≤ 4*L := by
    apply Nat.ceil_le.mpr
    push_cast
    nlinarith only [hMR,Nat.cast_nonneg (α := ℝ) L]
  have hDim : dim ≤ 4*L := by unfold dim k; omega
  have hLength : plan.shiftsL.length*(plan.shiftsR.length*runs) ≤ 2^(16*L) :=
    oracleLightPhysicalRunSlab_length_le (by unfold L; omega) (by omega) hDim hLeft hRight
  obtain ⟨hSumWord,hQuotWord⟩ := oracleLightPhysicalRunSlab_witness_word
    (index := 0) hp hN hSmallBlock hMiddle hLength
  have hDen : ((Nat.lcmUpto H*scale : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word := by
    unfold H scale bits
    push_cast
    rw [mul_comm (Nat.lcmUpto (2*M) : ℤ)]
    exact hQuotWord.trans hWord
  let low (q : Fin x.len) (i : Fin plan.shiftsL.length) (j : Fin plan.shiftsR.length) (r : ℤ) :=
    lowRunNumerator (factors q i j r) cutoff
  let high (q : Fin x.len) (i : Fin plan.shiftsL.length) (j : Fin plan.shiftsR.length) (r : ℤ) :=
    highRunNumerator (factors q i j r) cutoff
  have hSpec (q : Fin x.len) := (oracleUnitPackedLayout x q.val hp).physicalFullFoldRunFactors_spec
    hPre hN plan phaseMasks sourceGates hCoverL hCoverR
  refine oracleLightTranslatedCountFinish_fromCollapsed_ends low high ((2 : ℤ)^(14*dim))
    he hf hs hn hq hDepth (by unfold scale; positivity) (Nat.lt_size_self x.s)
    hPowers hPowersFit hSpace hDen hDst hKept hRuns hLo hHi hSepLo hSepHi hSepP
    hLiveLo hLiveHi hLiveP (fun q => (hSpec q).2) (hSumWord.trans hWord)
    (fun q r => hLow q r) (fun q r => hHigh q r) ?_
  intro q
  unfold scale
  push_cast
  exact (hSpec q).1

open Filter in
/-- Include the actual translated count loop in the native prime-scheduled
clock. The setup certificate pays for the time preceding that loop. -/
theorem oracleLightScheduledCharge_withTranslatedFinish
    {Job : Type*} {baseTime evalTime : List ℕ → ℕ} (runs bits : ℕ → ℕ)
    (degree bitScale : ℕ)
    (hRuns : ∀ n, runs n ≤ (Nat.log 2 n+1)^degree)
    (hBits : ∀ n, bits n ≤ bitScale*(Nat.log 2 n+1))
    (hBase : WalshHostWorkBound Job baseTime (fun p => p ≠ 1))
    (hSkip : ∀ n U : ℕ, baseTime [n,U,fullFoldWitnessBlock n,1] = 0)
    (hTime : ∀ n U p : ℕ, p ≠ 1 →
      evalTime [n,U,fullFoldWitnessBlock n,p] ≤ baseTime [n,U,fullFoldWitnessBlock n,p] +
        oracleLightTranslatedCountFinishTime
          (walshNativeBlockCount n (fullFoldWitnessBlock n)*n*n) (runs n) (bits n)) :
    OracleLightScheduledCharge (oracleLightNonunitFuel evalTime) 0 := by
  have hBaseCharge := walshHostOracle_charge_of_work hBase (by
    intro n U p hp
    have hp' : p = 1 := by by_contra h; exact hp h
    subst p
    exact hSkip n U)
  intro threshold inflation inputDegree hThreshold hInflation
  obtain ⟨C,hC,hBase⟩ := hBaseCharge threshold inflation inputDegree hThreshold hInflation
  obtain ⟨D,hD,hFinish⟩ := oracleLightTranslatedCountFinish_fuel_le degree bitScale
  refine ⟨C+D,add_nonneg hC hD,?_⟩
  filter_upwards [hBase,hFinish] with n hBase hFinish
  intro U hU hUDegree s guard floor factors hLen hPool phase
  by_cases hp : factors.prod = 1
  · rw [hp]
    simp [oracleLightNonunitFuel]
    exact Finset.sum_nonneg (fun _ _ => by positivity)
  · have hb := hBase U hU hUDegree factors hLen hPool
    have hf := hFinish (walshNativeBlockCount n s*n*n) (runs n) (bits n) phase le_rfl (hRuns n) (hBits n)
    let slot : Fin (savedFullFoldPhaseSavings phase).length :=
      ⟨2,by simp [savedFullFoldPhaseSavings]⟩
    have hs : D*(n : ℝ)^(oraclePhaseRate phase slot-0) ≤
        ∑ i, D*(n : ℝ)^(oraclePhaseRate phase i-0) :=
      Finset.single_le_sum (f := fun i => D*(n : ℝ)^(oraclePhaseRate phase i-0))
        (fun _ _ => by positivity) (Finset.mem_univ slot)
    have ht : (oracleLightNonunitFuel evalTime [n,U,s,factors.prod] : ℝ) ≤
        (baseTime [n,U,s,factors.prod] : ℝ)+
          oracleLightTranslatedCountFinishTime (walshNativeBlockCount n s*n*n) (runs n) (bits n) := by
      change ((if factors.prod = 1 then 0 else evalTime [n,U,s,factors.prod] : ℕ) : ℝ) ≤ _
      rw [if_neg hp]
      exact_mod_cast hTime n U factors.prod hp
    have hf' : (oracleLightTranslatedCountFinishTime (walshNativeBlockCount n s*n*n) (runs n) (bits n) : ℝ) ≤
        D*(n : ℝ)^(oraclePhaseRate phase slot-0) := by
      simpa only [oraclePhaseRate,sub_zero,slot] using hf
    have hTotal := ht.trans (add_le_add hb (hf'.trans hs))
    simpa only [add_mul,Finset.sum_add_distrib] using hTotal

end APSPResearch

end

/-! ### merged from `OracleLightPackedKeySourceInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light APSP.PriceCertificate

/-- Decode the actual four packed masks and enumerate the sparse slot,
proving the canonical key payload's exact values and initialized regions. -/
theorem oracleLightSelectorLowKeyInputsFromMasks_initialized
    {lim : Limits} {P : Program} {d t entry pBits pLists powers n scratch : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (a b window : Fin n → Bool) (slot : Finset (Fin n))
    (he : P[entry]? = some (selectorLowKeyInputsFromMasksBody pBits pLists))
    (hBits : P[pBits]? = some walshPackedSelectorBitsBody)
    (hLists : P[pLists]? = some walshMaskLocatorListsBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (5 : ℤ) ≤ lim.word)
    (hPow : powers+n ≤ lim.space) (hScratch : scratch+6*n ≤ lim.space)
    (hSep : Apart powers n scratch (6*n)) (hBound : ((2^n : ℕ) : ℤ) ≤ lim.word)
    (hPower : ∀ i < n, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hPowerLive : OracleWalshInitializedRange r powers n)
    (h : Exec lim P d (selectorLowKeyInputsFromMasksBody pBits pLists)
      ⟨frame [(walshWordIndex n a).val,(walshWordIndex n b).val,(walshWordIndex n window).val,
        (walshWordIndex n (fun i => decide (i ∈ slot))).val,powers,n,scratch],μ⟩ out t) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowKeyInputsFromMasksBody pBits pLists)
      ⟨frame [(walshWordIndex n a).val,(walshWordIndex n b).val,(walshWordIndex n window).val,
        (walshWordIndex n (fun i => decide (i ∈ slot))).val,powers,n,scratch],μ⟩ out t r ready ∧
      OracleWalshInitializedRange ready scratch n ∧
      OracleWalshInitializedRange ready (((scratch+n : ℕ) : ℤ)) n ∧
      OracleWalshInitializedRange ready (((scratch+2*n : ℕ) : ℤ)) n ∧
      OracleWalshInitializedRange ready (((scratch+4*n : ℕ) : ℤ)) slot.card ∧
      (∀ i : Fin n,
        out.mem (scratch+i.val) = selectorLowCoordinateBit (a i) ∧
        out.mem (scratch+n+i.val) = selectorLowCoordinateBit (b i) ∧
        out.mem (scratch+2*n+i.val) = selectorLowCoordinateBit (window i)) ∧
      Seg out.mem (scratch+4*n) ((retainedIndices slot).map fun i => (i.val : ℤ)) ∧
      SameOutside μ out.mem scratch (6*n) ∧ t ≤ selectorLowKeyInputsFromMasksTime n := by
  obtain ⟨body,hCode,reference,_,hRef,hTime,hValues,hSites,hOutside⟩ :=
    selectorLowKeyInputsFromMasks_meets (d := d) a b window slot he hBits hLists
      hDepth hSpace hSmall hPow hScratch hSep hBound hPower
  rw [he,Option.some.injEq] at hCode
  subst body
  obtain ⟨rfl,rfl⟩ := oracleNativeExec_unique h hRef
  have runBits (col : ℕ) (hc : col < 6) (bits : Fin n → Bool)
      (mem : ℕ → ℤ) (after : State) (work : ℕ) (beforeLive : Set ℤ)
      (hp : ∀ i < n, mem (powers+i) = ((2^i : ℕ) : ℤ))
      (hl : OracleWalshInitializedRange beforeLive powers n)
      (hRun : Exec lim P (d+1) walshPackedSelectorBitsBody
        ⟨frame [(walshWordIndex n bits).val,powers,((scratch+col*n : ℕ) : ℤ),n],mem⟩ after work) :
      ∃ ready, OracleNativeInitializedExec lim P (d+1) walshPackedSelectorBitsBody
        ⟨frame [(walshWordIndex n bits).val,powers,((scratch+col*n : ℕ) : ℤ),n],mem⟩ after work beforeLive ready ∧
        OracleWalshInitializedRange ready (((scratch+col*n : ℕ) : ℤ)) n ∧
        (∀ i : Fin n, after.mem (scratch+col*n+i.val) = walshLocatorBitWord (bits i)) ∧
        (∀ i < n, after.mem (powers+i) = ((2^i : ℕ) : ℤ)) := by
    have hWidth := Nat.mul_le_mul_right n (show col+1 ≤ 6 by omega)
    rw [Nat.add_mul,Nat.one_mul] at hWidth
    have hApart : Apart powers n (scratch+col*n) n := by unfold Apart at *; omega
    obtain ⟨ready,ht,hr⟩ := oracleLightWalshPackedSelectorBits_initialized hRun (by exact hl)
    obtain ⟨code,hCode,reference,_,hRef,_,_,hVals,hFrame⟩ :=
      walshPackedSelectorBits_meets (d := d+1) bits hBits hp hPow
        (by omega) hApart hSpace (by omega) hBound
    rw [hBits,Option.some.injEq] at hCode
    subst code
    obtain ⟨rfl,rfl⟩ := oracleNativeExec_unique hRun hRef
    exact ⟨ready,ht,hr,hVals,fun i hi => (hFrame _ (by unfold Outside Apart at *; omega)).trans (hp i hi)⟩
  unfold selectorLowKeyInputsFromMasksBody at h ⊢
  cases h with | seq hA h =>
  cases h with | seq hB h =>
  cases h with | seq hW h =>
  cases h with | seq hS hList =>
  cases hA with | @call _ _ xA _ _ _ _ tA hsA hcA hdA hA =>
  cases hB with | @call _ _ xB _ _ _ _ tB hsB hcB hdB hB =>
  cases hW with | @call _ _ xW _ _ _ _ tW hsW hcW hdW hW =>
  cases hS with | @call _ _ xS _ _ _ _ tS hsS hcS hdS hS =>
  cases hList with | @call _ _ xList _ _ _ _ tList hsList hcList hdList hList =>
  rw [hBits,Option.some.injEq] at hcA hcB hcW hcS
  rw [hLists,Option.some.injEq] at hcList
  cases hcA
  cases hcB
  cases hcW
  cases hcS
  cases hcList
  obtain ⟨rA,htA,hlA,_,hpA⟩ := runBits 0 (by decide) a μ xA tA r hPower hPowerLive
    (by simpa [frame,Expr.val] using hA)
  obtain ⟨rB,htB,hlB,_,hpB⟩ := runBits 1 (by decide) b xA.mem xB tB rA hpA
    (hPowerLive.mono htA.keeps) (by simpa [frame,Expr.val,Op.eval,Function.update_of_ne,Nat.cast_add] using hB)
  obtain ⟨rW,htW,hlW,_,hpW⟩ := runBits 2 (by decide) window xB.mem xW tW rB hpB
    (hPowerLive.mono (htA.keeps.trans htB.keeps))
    (by simpa [frame,Expr.val,Op.eval,Function.update_of_ne,Nat.cast_add,Nat.cast_mul] using hW)
  obtain ⟨rS,htS,hlS,hMask,_⟩ := runBits 3 (by decide) (fun i => decide (i ∈ slot)) xW.mem xS tS rW hpW
    (hPowerLive.mono (htA.keeps.trans (htB.keeps.trans htW.keeps)))
    (by simpa [frame,Expr.val,Op.eval,Function.update_of_ne,Nat.cast_add,Nat.cast_mul] using hS)
  have hCard : slot.card ≤ n := by simpa using Finset.card_le_univ slot
  have hComp : slotᶜ.card ≤ n := by simpa using Finset.card_le_univ slotᶜ
  obtain ⟨ready,htList,hlSlot,_⟩ := oracleLightWalshMaskLocatorLists_initialized (chosen := scratch+4*n) (excluded := scratch+5*n) slot hlS
    (by unfold Apart; omega) (by unfold Apart; omega) hMask
    (by simpa [frame,Expr.val,Op.eval,Function.update_of_ne,Nat.cast_add,Nat.cast_mul] using hList)
  refine ⟨ready,.seq (r' := rA) (.call (σ' := xA) hsA ?_ hBits hdA ?_)
    (.seq (r' := rB) (.call (σ' := xB) hsB ?_ hBits hdB ?_)
      (.seq (r' := rW) (.call (σ' := xW) hsW ?_ hBits hdW ?_)
        (.seq (r' := rS) (.call (σ' := xS) hsS ?_ hBits hdS ?_)
          (.call (σ' := xList) hsList ?_ hLists hdList ?_)))),?_,?_,?_,hlSlot,hValues,hSites,hOutside,hTime⟩
  · simp [OracleNativeExpressionReads]
  · simpa [frame,Expr.val,Op.eval,Function.update_of_ne,Nat.cast_add,Nat.cast_mul] using htA
  · simp [OracleNativeExpressionReads]
  · simpa [frame,Expr.val,Op.eval,Function.update_of_ne,Nat.cast_add,Nat.cast_mul] using htB
  · simp [OracleNativeExpressionReads]
  · simpa [frame,Expr.val,Op.eval,Function.update_of_ne,Nat.cast_add,Nat.cast_mul] using htW
  · simp [OracleNativeExpressionReads]
  · simpa [frame,Expr.val,Op.eval,Function.update_of_ne,Nat.cast_add,Nat.cast_mul] using htS
  · simp [OracleNativeExpressionReads]
  · simpa [frame,Expr.val,Op.eval,Function.update_of_ne,Nat.cast_add,Nat.cast_mul] using htList
  · simpa using hlA.mono (htB.keeps.trans (htW.keeps.trans (htS.keeps.trans htList.keeps)))
  · simpa [Nat.cast_add] using hlB.mono (htW.keeps.trans (htS.keeps.trans htList.keeps))
  · simpa [Nat.cast_add,Nat.cast_mul] using hlW.mono (htS.keeps.trans htList.keeps)


/-- The decoded masks populate exactly the arrays expected by the packed
key producer, with the actual retained-site enumeration. -/
theorem oracleLightSelectorLowCanonicalKeyInputsFromMasks_initialized
    {lim : Limits} {P : Program} {d t entry pBits pLists powers k scratch : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside]
    (cap : ℕ) (labels : Fin k ⊕ Fin k → Bool × Bool)
    (slot : LowWindowCoordinate {i // inside i} cap)
    (he : P[entry]? = some (selectorLowKeyInputsFromMasksBody pBits pLists))
    (hBits : P[pBits]? = some walshPackedSelectorBitsBody)
    (hLists : P[pLists]? = some walshMaskLocatorListsBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (5 : ℤ) ≤ lim.word)
    (hPow : powers+(k+k) ≤ lim.space) (hScratch : scratch+6*(k+k) ≤ lim.space)
    (hSep : Apart powers (k+k) scratch (6*(k+k))) (hBound : ((2^(k+k) : ℕ) : ℤ) ≤ lim.word)
    (hPower : ∀ i < k+k, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hPowerLive : OracleWalshInitializedRange r powers (k+k : ℕ)) :
    let n := k+k
    let q := SelectorLowPackedKeyInput.ofMasks scratch inside cap labels slot
    let args : List ℤ :=
      [(walshWordIndex n (fun i => (labels (finSumFinEquiv.symm i)).1)).val,
        (walshWordIndex n (fun i => (labels (finSumFinEquiv.symm i)).2)).val,
        (walshWordIndex n (fun i => decide (inside (finSumFinEquiv.symm i)))).val,
        (walshWordIndex n (fun i => decide (i ∈ selectorLowFlatSlotMask slot))).val,
        powers,n,scratch]
    Exec lim P d (selectorLowKeyInputsFromMasksBody pBits pLists) ⟨frame args,μ⟩ out t →
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowKeyInputsFromMasksBody pBits pLists)
      ⟨frame args,μ⟩ out t r ready ∧ q.Loaded out.mem ∧
      OracleWalshInitializedRange ready q.labelsA n ∧
      OracleWalshInitializedRange ready q.labelsB n ∧
      OracleWalshInitializedRange ready q.window n ∧
      OracleWalshInitializedRange ready q.sites q.slots ∧
      SameOutside μ out.mem scratch (6*n) ∧ t ≤ selectorLowKeyInputsFromMasksTime n := by
  intro n q args h
  obtain ⟨ready,hTrack,hA,hB,hW,hS,hValues,hSites,hOutside,hCost⟩ :=
    oracleLightSelectorLowKeyInputsFromMasks_initialized
      (fun i => (labels (finSumFinEquiv.symm i)).1) (fun i => (labels (finSumFinEquiv.symm i)).2)
      (fun i => decide (inside (finSumFinEquiv.symm i))) (selectorLowFlatSlotMask slot)
      he hBits hLists hDepth hSpace hSmall hPow hScratch hSep hBound hPower hPowerLive h
  refine ⟨ready,hTrack,⟨hValues,?_⟩,hA,hB,hW,?_,hOutside,hCost⟩
  · intro j
    change Fin (retainedIndices (selectorLowFlatSlotMask slot)).length at j
    have hRead := hSites.get (i := j.val) (by simp)
    change out.mem (scratch+4*(k+k)+j.val) =
      (((selectorLowSparseSlotSites slot (selectorLowFlatSlotEnumeration slot)) j).val : ℤ)
    rw [selectorLowFlatSlotEnumeration_value]
    simpa [n,List.getElem_map] using hRead
  · simpa [q,SelectorLowPackedKeyInput.ofMasks,retainedIndices_length] using hS

private def packedKeyInputRegisters : List ℕ := (List.range 8).map (·+1)

/-- Write the pointer-based descriptor for a canonical packed key input. -/
def selectorLowPackedKeyInputWriteBody : Stmt :=
  selectorArenaEmit (v 0) 0 (packedKeyInputRegisters.map v)

theorem selectorLowPackedKeyInputWrite_meets
    {lim : Limits} {P : Program} {d entry dst powers radices k : ℕ} {μ : ℕ → ℤ}
    (q : SelectorLowPackedKeyInput k)
    (he : P[entry]? = some selectorLowPackedKeyInputWriteBody)
    (hDst : dst+8 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hWords : ∀ w ∈ q.args powers radices, |w| ≤ lim.word) :
    Meets lim P entry d ((dst : ℤ)::q.args powers radices) μ 42 (fun _ out =>
      Seg out dst (q.args powers radices) ∧ SameOutside μ out dst 8) := by
  have hLen : (packedKeyInputRegisters.map v).length = (q.args powers radices).length := rfl
  apply Meets.of_body he
  unfold selectorLowPackedKeyInputWriteBody
  refine (selectorArenaEmit_ends ((dst : ℤ)::q.args powers radices) (v 0) dst 0
    (packedKeyInputRegisters.map v) (q.args powers radices) μ hLen
    (by simpa [packedKeyInputRegisters] using hDst) hSpace (by intro; light_side) ?_).mono (by decide) ?_
  · intro i hi mem
    have hi' : i < (q.args powers radices).length := hLen ▸ hi
    have hFit := hWords (q.args powers radices)[i] (List.getElem_mem hi')
    simp [packedKeyInputRegisters,Expr.Gives,frame,List.getD_eq_getElem?_getD,hi',abs_le] at *
  · intro out ho
    simpa [packedKeyInputRegisters] using ho

theorem oracleLightSelectorLowPackedKeyInputWrite_initialized
    {lim : Limits} {P : Program} {d t entry dst powers radices k : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (q : SelectorLowPackedKeyInput k)
    (he : P[entry]? = some selectorLowPackedKeyInputWriteBody)
    (hDst : dst+8 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hWords : ∀ w ∈ q.args powers radices, |w| ≤ lim.word)
    (h : Exec lim P d selectorLowPackedKeyInputWriteBody
      ⟨frame ((dst : ℤ)::q.args powers radices),μ⟩ out t) :
    ∃ ready, OracleNativeInitializedExec lim P d selectorLowPackedKeyInputWriteBody
      ⟨frame ((dst : ℤ)::q.args powers radices),μ⟩ out t r ready ∧
      OracleWalshInitializedRange ready dst 8 ∧ Seg out.mem dst (q.args powers radices) ∧
      SameOutside μ out.mem dst 8 ∧ t ≤ 42 := by
  obtain ⟨ready,hTrack,hLive⟩ := oracleLightStoreRegisterList_initialized
    (r := r) (offset := 0) packedKeyInputRegisters h
  obtain ⟨body,hCode,reference,_,hRef,hTime,hPost⟩ :=
    selectorLowPackedKeyInputWrite_meets (d := d) (μ := μ) q he hDst hSpace hWords
  rw [he,Option.some.injEq] at hCode
  subst body
  obtain ⟨rfl,rfl⟩ := oracleNativeExec_unique h hRef
  exact ⟨ready,hTrack,by simpa [frame,packedKeyInputRegisters] using hLive,hPost.1,hPost.2,hTime⟩


/-- Decode and store a source descriptor before the sorted bucket gathers it.
The calling frame follows the existing packed-mask job frame. -/
def selectorLowPackedKeySourceRecordBody (pDecode pWrite : ℕ) : Stmt :=
  .set 9 (k 2 *' v 5) ;;
  .call pDecode [v 0,v 1,v 2,v 3,v 4,v 9,v 7] 10 ;;
  .call pWrite [v 8,v 7,v 7 +' v 9,v 7 +' k 2 *' v 9,v 7 +' k 4 *' v 9,
    v 6,v 5,v 4,v 4 +' v 9 +' k 1] 0

theorem oracleLightSelectorLowPackedKeySourceRecord_initialized
    {lim : Limits} {P : Program} {d t pDecode pWrite pBits pLists powers k scratch dst : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside]
    (cap : ℕ) (labels : Fin k ⊕ Fin k → Bool × Bool)
    (slot : LowWindowCoordinate {i // inside i} cap)
    (hDecode : P[pDecode]? = some (selectorLowKeyInputsFromMasksBody pBits pLists))
    (hWrite : P[pWrite]? = some selectorLowPackedKeyInputWriteBody)
    (hBits : P[pBits]? = some walshPackedSelectorBitsBody)
    (hLists : P[pLists]? = some walshMaskLocatorListsBody)
    (hDepth : d+1 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (5 : ℤ) ≤ lim.word)
    (hPow : powers+(k+k) ≤ lim.space) (hScratch : scratch+6*(k+k) ≤ lim.space)
    (hSep : Apart powers (k+k) scratch (6*(k+k))) (hBound : ((2^(k+k) : ℕ) : ℤ) ≤ lim.word)
    (hPower : ∀ i < k+k, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hPowerLive : OracleWalshInitializedRange r powers (k+k : ℕ))
    (hDst : dst+8 ≤ lim.space)
    (hDstSep : Apart scratch (6*(k+k)) dst 8)
    (hWords : ∀ w ∈ (SelectorLowPackedKeyInput.ofMasks scratch inside cap labels slot).args
      powers (powers+(k+k)+1), |w| ≤ lim.word) :
    let n := k+k
    let q := SelectorLowPackedKeyInput.ofMasks scratch inside cap labels slot
    let args := selectorLowPackedMaskKeyArgs powers scratch inside cap labels slot ++ [(dst : ℤ)]
    Exec lim P d (selectorLowPackedKeySourceRecordBody pDecode pWrite) ⟨frame args,μ⟩ out t →
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowPackedKeySourceRecordBody pDecode pWrite)
      ⟨frame args,μ⟩ out t r ready ∧ q.Loaded out.mem ∧
      OracleWalshInitializedRange ready q.labelsA n ∧
      OracleWalshInitializedRange ready q.labelsB n ∧
      OracleWalshInitializedRange ready q.window n ∧
      OracleWalshInitializedRange ready q.sites q.slots ∧
      OracleWalshInitializedRange ready dst 8 ∧ Seg out.mem dst (q.args powers (powers+n+1)) ∧
      (∀ z, Outside scratch (6*n) z → Outside dst 8 z → out.mem z = μ z) ∧
      t ≤ selectorLowKeyInputsFromMasksTime n+100 := by
  intro n q args h
  have hN : (2 : ℤ)*(k : ℤ) = (n : ℤ) := by dsimp [n]; omega
  have hSlots : q.slots ≤ n := by
    change (retainedIndices (selectorLowFlatSlotMask slot)).length ≤ n
    rw [retainedIndices_length]
    simpa [n] using Finset.card_le_univ (selectorLowFlatSlotMask slot)
  unfold selectorLowPackedKeySourceRecordBody at h ⊢
  cases h with | seq hDim h =>
  cases h with | seq hD hW =>
  cases hDim with | set hDim =>
  cases hD with | @call _ _ decoded _ _ _ _ td hDA hDC hDD hD =>
  cases hW with | @call _ _ written _ _ _ _ tw hWA hWC hWD hW =>
  rw [hDecode,Option.some.injEq] at hDC
  rw [hWrite,Option.some.injEq] at hWC
  cases hDC
  cases hWC
  obtain ⟨decodedLive,htD,hLoaded,hA,hB,hWin,hSites,hPreserve,hCostD⟩ :=
    oracleLightSelectorLowCanonicalKeyInputsFromMasks_initialized inside cap labels slot
      hDecode hBits hLists hDepth hSpace hSmall hPow hScratch hSep hBound hPower hPowerLive (by
        simpa [args,selectorLowPackedMaskKeyArgs,frame,Expr.val,Op.eval,Function.update_of_ne,hN,n] using hD)
  have hW' : Exec lim P (d+1) selectorLowPackedKeyInputWriteBody
      ⟨frame ((dst : ℤ)::q.args powers (powers+n+1)),decoded.mem⟩ written tw := by
    simpa [args,q,selectorLowPackedMaskKeyArgs,SelectorLowPackedKeyInput.args,
      SelectorLowPackedKeyInput.ofMasks,frame,Expr.val,Op.eval,Function.update_of_ne,hN,n,
      Nat.cast_add,Nat.cast_mul] using hW
  obtain ⟨ready,htW,hRowLive,hRow,hFrame,hCostW⟩ :=
    oracleLightSelectorLowPackedKeyInputWrite_initialized (r := decodedLive) q hWrite hDst hSpace hWords hW'
  refine ⟨ready,.seq (.set hDim (by trivial)) (.seq (r' := decodedLive)
    (.call (σ' := decoded) hDA (by simp [OracleNativeExpressionReads]) hDecode hDD ?_)
    (.call (σ' := written) hWA (by simp [OracleNativeExpressionReads]) hWrite hWD ?_)),
    hLoaded.frame ?_,hA.mono htW.keeps,hB.mono htW.keeps,hWin.mono htW.keeps,hSites.mono htW.keeps,
    hRowLive,hRow,?_,?_⟩
  · simpa [args,selectorLowPackedMaskKeyArgs,frame,Expr.val,Op.eval,Function.update_of_ne,hN,n] using htD
  · simpa [args,q,selectorLowPackedMaskKeyArgs,SelectorLowPackedKeyInput.args,
      SelectorLowPackedKeyInput.ofMasks,frame,Expr.val,Op.eval,Function.update_of_ne,hN,n,
      Nat.cast_add,Nat.cast_mul] using htW
  · intro z hz
    apply hFrame
    unfold SelectorLowPackedKeyInput.InputCell at hz
    change ¬ Outside scratch n z ∨ ¬ Outside (scratch+n) n z ∨
      ¬ Outside (scratch+2*n) n z ∨ ¬ Outside (scratch+4*n) q.slots z at hz
    unfold Apart at hDstSep
    unfold Outside at *
    omega
  · intro z hz hs
    exact (hFrame z hs).trans (hPreserve z hz)
  · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]
    change _ ≤ selectorLowKeyInputsFromMasksTime (k+k)+100
    omega

end APSPResearch

end

/-! ### merged from `OracleLightPrivateTransformInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

private def privateStageRound : Stmt :=
  .set 4 (M (v 0 +' v 3)) ;;
  .set 5 (M (v 0 +' v 2 +' v 3)) ;;
  .set 6 (M (v 0 +' k 2 *' v 2 +' v 3)) ;;
  .set 7 (M (v 0 +' k 3 *' v 2 +' v 3)) ;;
  .store (v 1 +' v 3) (v 7) ;;
  .store (v 1 +' v 2 +' v 3) (v 6 -' v 4 -' v 5) ;;
  .store (v 1 +' k 2 *' v 2 +' v 3) (v 6)

private theorem privateStageRound_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ}
    (h : Exec lim P d privateStageRound a b t)
    (hRead : OracleWalshInitializedRange r (a.loc 0) (4*a.loc 2))
    (hIndex : 0 ≤ a.loc 3) (hLt : a.loc 3 < a.loc 2) :
    ∃ ready, OracleNativeInitializedExec lim P d privateStageRound a b t r ready ∧
      a.loc 1+a.loc 3 ∈ ready ∧ a.loc 1+a.loc 2+a.loc 3 ∈ ready ∧
      a.loc 1+2*a.loc 2+a.loc 3 ∈ ready ∧
      (∀ z : ℕ, (z : ℤ) < a.loc 1 ∨ a.loc 1+3*a.loc 2 ≤ z → b.mem z = a.mem z) := by
  unfold privateStageRound at h ⊢
  cases h with | seq hA hTail =>
  cases hA with | set ha =>
  cases hTail with | seq hB hTail =>
  cases hB with | set hb =>
  cases hTail with | seq hC hTail =>
  cases hC with | set hc =>
  cases hTail with | seq hE hTail =>
  cases hE with | set he =>
  cases hTail with | seq hS0 hTail =>
  cases hS0 with | store h0a h0v h0s =>
  cases hTail with | seq hS1 hS2 =>
  cases hS1 with | store h1a h1v h1s =>
  cases hS2 with | store h2a h2v h2s =>
  refine ⟨_,.seq (.set ha ?_) (.seq (.set hb ?_) (.seq (.set hc ?_) (.seq (.set he ?_)
    (.seq (.store h0a h0v h0s (by trivial) (by trivial))
      (.seq (.store h1a h1v h1s (by trivial) (by trivial))
        (.store h2a h2v h2s (by trivial) (by trivial))))))),?_⟩
  · exact ⟨⟨trivial,trivial⟩,hRead (a.loc 3) hIndex (by omega)⟩
  · refine ⟨by trivial,?_⟩
    simpa [Expr.val,Op.eval,add_assoc] using
      hRead (a.loc 2+a.loc 3) (by omega) (by omega)
  · refine ⟨by trivial,?_⟩
    simpa [Expr.val,Op.eval,add_assoc] using
      hRead (2*a.loc 2+a.loc 3) (by omega) (by omega)
  · refine ⟨by trivial,?_⟩
    simpa [Expr.val,Op.eval,add_assoc] using
      hRead (3*a.loc 2+a.loc 3) (by omega) (by omega)
  · refine ⟨by simp [Expr.val,Op.eval],by simp [Expr.val,Op.eval],by simp [Expr.val,Op.eval],?_⟩
    intro z hz
    have ha0 : 0 ≤ a.loc 1+a.loc 3 := h0s.1
    have ha1 : 0 ≤ a.loc 1+a.loc 2+a.loc 3 := h1s.1
    have ha2 : 0 ≤ a.loc 1+2*a.loc 2+a.loc 3 := h2s.1
    have ne0 : z ≠ (a.loc 1+a.loc 3).toNat := by
      intro hEq
      omega
    have ne1 : z ≠ (a.loc 1+a.loc 2+a.loc 3).toNat := by
      intro hEq
      omega
    have ne2 : z ≠ (a.loc 1+2*a.loc 2+a.loc 3).toNat := by
      intro hEq
      omega
    simp [Expr.val,Op.eval,Function.update_of_ne ne0,Function.update_of_ne ne1,Function.update_of_ne ne2]

private theorem privateStageLoop_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {code : Stmt}
    {a b : State} {r : Set ℤ} {src dst width : ℤ}
    (h : Exec lim P d code a b t)
    (hCode : code = .while (v 3 <' v 2) (privateStageRound ;; .set 3 (v 3 +' k 1)))
    (hSrc : a.loc 0 = src) (hDst : a.loc 1 = dst) (hWidth : a.loc 2 = width)
    (hRead : OracleWalshInitializedRange r src (4*width))
    (hStart : 0 ≤ a.loc 3)
    (hPrefix : ∀ i : ℤ, 0 ≤ i → i < a.loc 3 →
      dst+i ∈ r ∧ dst+width+i ∈ r ∧ dst+2*width+i ∈ r) :
    ∃ ready, OracleNativeInitializedExec lim P d code a b t r ready ∧
      OracleWalshInitializedRange ready dst (3*width) ∧
      (∀ z : ℕ, (z : ℤ) < dst ∨ dst+3*width ≤ z → b.mem z = a.mem z) := by
  induction h generalizing r with
  | @whileFalse dep start c step hs hc =>
    cases hCode
    have hEnd : width ≤ start.loc 3 := by
      simp only [Cond.Holds,Expr.val,hWidth] at hc
      omega
    refine ⟨r,.whileFalse hs hc (by trivial),?_,fun _ _ => rfl⟩
    intro i hLo hHi
    by_cases h0 : i < width
    · exact (hPrefix i hLo (by omega)).1
    by_cases h1 : i < 2*width
    · have hh := (hPrefix (i-width) (by omega) (by omega)).2.1
      rwa [show dst+width+(i-width) = dst+i by omega] at hh
    · have hh := (hPrefix (i-2*width) (by omega) (by omega)).2.2
      rwa [show dst+2*width+(i-2*width) = dst+i by omega] at hh
  | @whileTrue dep start mid _ _ _ _ _ hs hc hRound _ _ ih =>
    cases hCode
    have hLt : start.loc 3 < width := by simpa [Cond.Holds,Expr.val,hWidth] using hc
    cases hRound with | seq hStep hInc =>
    have hLoc (j : ℕ) (h4 : j ≠ 4) (h5 : j ≠ 5) (h6 : j ≠ 6) (h7 : j ≠ 7) :=
      hStep.loc_eq_of_notMem_assigns (y := j) (by
        simp [privateStageRound,Stmt.assigns,h4,h5,h6,h7])
    obtain ⟨live,hTrack,hStore0,hStore1,hStore2,hFrame⟩ := privateStageRound_initialized hStep
      (by simpa only [hSrc,hWidth] using hRead) hStart (by simpa only [hWidth] using hLt)
    cases hInc with | set hInc =>
    have hNow : dst+start.loc 3 ∈ live ∧ dst+width+start.loc 3 ∈ live ∧
        dst+2*width+start.loc 3 ∈ live := by simpa only [hDst,hWidth] using And.intro hStore0 (And.intro hStore1 hStore2)
    have h0 := hLoc 0 (by decide) (by decide) (by decide) (by decide)
    have h1 := hLoc 1 (by decide) (by decide) (by decide) (by decide)
    have h2 := hLoc 2 (by decide) (by decide) (by decide) (by decide)
    have h3 := hLoc 3 (by decide) (by decide) (by decide) (by decide)
    obtain ⟨ready,hNext,hOut,hOutFrame⟩ := ih rfl
      (by simpa [Function.update_of_ne] using h0.trans hSrc)
      (by simpa [Function.update_of_ne] using h1.trans hDst)
      (by simpa [Function.update_of_ne] using h2.trans hWidth) (hRead.mono hTrack.keeps)
      (by simp [Expr.val,Op.eval,h3]; omega) (by
        intro i hLo hHi
        simp [Expr.val,Op.eval,h3] at hHi
        by_cases hi : i = start.loc 3
        · simpa only [hi] using hNow
        · obtain ⟨hA,hB,hC⟩ := hPrefix i hLo (by omega)
          exact ⟨hTrack.keeps hA,hTrack.keeps hB,hTrack.keeps hC⟩)
    refine ⟨ready,.whileTrue hs hc (by trivial) (.seq hTrack (.set hInc (by trivial))) hNext,hOut,?_⟩
    intro z hz
    exact (hOutFrame z hz).trans (hFrame z (by simpa only [hDst,hWidth] using hz))
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

/-- The executable four-to-three transform reads the four initialized
input streams and initializes all three output streams. -/
theorem oracleLightSelectorLowPrivateStage_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ}
    (h : Exec lim P d selectorLowPrivateStageBody a b t)
    (hRead : OracleWalshInitializedRange r (a.loc 0) (4*a.loc 2)) :
    ∃ ready, OracleNativeInitializedExec lim P d selectorLowPrivateStageBody a b t r ready ∧
      OracleWalshInitializedRange ready (a.loc 1) (3*a.loc 2) ∧
      (∀ z : ℕ, (z : ℤ) < a.loc 1 ∨ a.loc 1+3*a.loc 2 ≤ z → b.mem z = a.mem z) := by
  unfold selectorLowPrivateStageBody Stmt.for at h ⊢
  cases h with | seq hFor hRet =>
  cases hFor with | seq hInit hLoop =>
  cases hInit with | set hs =>
  cases hRet with | set hr =>
  obtain ⟨ready,hTrack,hOut,hFrame⟩ := privateStageLoop_initialized hLoop rfl rfl rfl rfl hRead
    (by simp [Expr.val]) (by intro i hLo hHi; simp [Expr.val] at hHi; omega)
  exact ⟨ready,.seq (.seq (.set hs trivial) hTrack) (.set hr trivial),hOut,hFrame⟩

private def privateLayerArgs : List Expr :=
  [v 0 +' v 4 *' (k 4 *' v 2),v 1 +' v 4 *' (k 3 *' v 2),v 2]

/-- Every block of the actual layer writes its three output streams,
which form a single initialized destination region. -/
theorem oracleLightSelectorLowPrivateLayer_initialized
    {lim : Limits} {P : Program} {d t pStage : ℕ} {a b : State} {r : Set ℤ}
    (hStage : P[pStage]? = some selectorLowPrivateStageBody)
    (h : Exec lim P d (selectorLowPrivateLayerBody pStage) a b t)
    (hWidth : 0 < a.loc 2)
    (hRead : OracleWalshInitializedRange r (a.loc 0) (a.loc 3*(4*a.loc 2))) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowPrivateLayerBody pStage) a b t r ready ∧
      OracleWalshInitializedRange ready (a.loc 1) (a.loc 3*(3*a.loc 2)) ∧
      (∀ z : ℕ, (z : ℤ) < a.loc 1 ∨ a.loc 1+a.loc 3*(3*a.loc 2) ≤ z → b.mem z = a.mem z) := by
  unfold selectorLowPrivateLayerBody at h ⊢
  cases h with | seq hFor hRet =>
  cases hRet with | set hs =>
  let want : ℤ → Set ℤ := fun i => {x | ∃ off : ℤ, 0 ≤ off ∧ off < 3*a.loc 2 ∧
    x = a.loc 1+i*(3*a.loc 2)+off}
  have hFor' : Exec lim P d (.for 4 (v 3) (.call pStage privateLayerArgs 5)) a _ _ := hFor
  let frameGood (mem : ℕ → ℤ) := ∀ z : ℕ,
    (z : ℤ) < a.loc 1 ∨ a.loc 1+a.loc 3*(3*a.loc 2) ≤ z → mem z = a.mem z
  obtain ⟨ready,hTrack,hOut,hFrame⟩ := oracleTrackedCallFor_withFrame_initialized (by decide) (by decide) (by decide)
    want frameGood hStage hFor' (ready := r) (fun _ _ => rfl) (by
      intro before after live work hLoc hKeep hLo hHi hStable hRun
      have h0 := hLoc 0 (by decide) (by decide)
      have h1 := hLoc 1 (by decide) (by decide)
      have h2 := hLoc 2 (by decide) (by decide)
      have hSrc : OracleWalshInitializedRange live
          (a.loc 0+before.loc 4*(4*a.loc 2)) (4*a.loc 2) := by
        intro off hoff hLt
        have hSum := mul_le_mul_of_nonneg_right (show before.loc 4+1 ≤ a.loc 3 by omega)
          (show 0 ≤ 4*a.loc 2 by omega)
        rw [add_mul,one_mul] at hSum
        exact hKeep (by simpa only [add_assoc] using (hRead (before.loc 4*(4*a.loc 2)+off)
          (by positivity) (by omega)))
      have hInput : OracleWalshInitializedRange live
          ((frame (privateLayerArgs.map (·.val before))) 0)
          (4*(frame (privateLayerArgs.map (·.val before))) 2) := by
        simpa [privateLayerArgs,frame,Expr.val,Op.eval,h0,h2] using hSrc
      obtain ⟨final,hTracked,hWritten,hPreserve⟩ := oracleLightSelectorLowPrivateStage_initialized hRun hInput
      refine ⟨?_,final,hTracked,?_,?_⟩
      · simp [privateLayerArgs,OracleNativeExpressionReads]
      · rintro x ⟨off,hoff,hLt,rfl⟩
        simpa [privateLayerArgs,frame,Expr.val,Op.eval,h1,h2] using
          hWritten off hoff (by simpa [privateLayerArgs,frame,Expr.val,h2] using hLt)
      · intro z hz
        refine (hPreserve z ?_).trans (hStable z hz)
        have hWords : (privateLayerArgs.map (·.val before)) =
            [a.loc 0+before.loc 4*(4*a.loc 2),a.loc 1+before.loc 4*(3*a.loc 2),a.loc 2] := by
          simp [privateLayerArgs,Expr.val,Op.eval,h0,h1,h2]
        rw [hWords]
        change (z : ℤ) < a.loc 1+before.loc 4*(3*a.loc 2) ∨
          a.loc 1+before.loc 4*(3*a.loc 2)+3*a.loc 2 ≤ z
        have hOffset : 0 ≤ before.loc 4*(3*a.loc 2) := by positivity
        have hEnd := mul_le_mul_of_nonneg_right (show before.loc 4+1 ≤ a.loc 3 by omega)
          (show 0 ≤ 3*a.loc 2 by omega)
        rw [add_mul,one_mul] at hEnd
        rcases hz with hz | hz
        · left
          omega
        · right
          omega)
  refine ⟨ready,.seq hTrack (.set hs trivial),?_,hFrame⟩
  refine oracleLightDenseSpan_of_rows (show 0 < 3*a.loc 2 by omega) ?_
  intro row hLo hHi off hOff hLt
  exact hOut row hLo hHi ⟨off,hOff,hLt,rfl⟩

private def privateDriverLoop (pLayer : ℕ) : Stmt :=
  .while (k 0 <' v 3)
    (.set 3 (v 3 -' k 1) ;;
     .call pLayer [v 0,v 1,v 4,M (v 2 +' v 3)] 6 ;;
     .set 5 (v 0) ;;
     .set 0 (v 1) ;;
     .set 1 (v 5) ;;
     .set 4 (k 3 *' v 4))

private theorem privateDriverLoop_initialized
    {lim : Limits} {P : Program} {d t pLayer pStage remaining : ℕ} {cap : ℤ}
    {a b : State} {r : Set ℤ} {code : Stmt}
    (hLayer : P[pLayer]? = some (selectorLowPrivateLayerBody pStage))
    (hStage : P[pStage]? = some selectorLowPrivateStageBody)
    (h : Exec lim P d code a b t) (hCode : code = privateDriverLoop pLayer)
    (hCount : a.loc 3 = (remaining : ℤ))
    (hWidth : 0 < a.loc 4) (hRoom : (4 : ℤ)^remaining*a.loc 4 ≤ cap)
    (hRead : OracleWalshInitializedRange r (a.loc 0) ((4 : ℤ)^remaining*a.loc 4))
    (hPowerLive : OracleWalshInitializedRange r (a.loc 2) remaining)
    (hPowers : ∀ j < remaining, a.mem (a.loc 2+(j : ℤ)).toNat = (4 : ℤ)^j)
    (hApart : ∀ j < remaining, let z : ℤ := ((a.loc 2+(j : ℤ)).toNat : ℕ);
      (z < a.loc 0 ∨ a.loc 0+cap ≤ z) ∧ (z < a.loc 1 ∨ a.loc 1+cap ≤ z)) :
    ∃ ready, OracleNativeInitializedExec lim P d code a b t r ready ∧
      OracleWalshInitializedRange ready (b.loc 0) (a.loc 4*3^remaining) := by
  unfold privateDriverLoop at hCode
  induction h generalizing r remaining with
  | @whileFalse dep start c step hs hc =>
    cases hCode
    have hN : remaining = 0 := by
      simp only [Cond.Holds,Expr.val,hCount] at hc
      omega
    subst remaining
    refine ⟨r,.whileFalse hs hc (by trivial),?_⟩
    simpa using hRead
  | @whileTrue dep start mid _ _ _ _ _ hs hc hRound _ _ ih =>
    cases hCode
    have hN : 0 < remaining := by
      simpa [Cond.Holds,Expr.val,hCount] using hc
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN)
    cases hRound with | seq hDec hTail =>
    cases hDec with | set hDec =>
    cases hTail with | seq hCall hTail =>
    cases hCall with | @call _ _ after _ _ _ _ work hArgs hBody hDepth hRun =>
    rw [hLayer,Option.some.injEq] at hBody
    cases hBody
    have hInputRun : Exec lim P (dep+1) (selectorLowPrivateLayerBody pStage)
        ⟨frame [start.loc 0,start.loc 1,start.loc 4,(4 : ℤ)^n],start.mem⟩ after work := by
      simpa [Expr.val,Op.eval,hCount,hPowers n (by omega : n < n+1)] using hRun
    have hSrc : OracleWalshInitializedRange r (start.loc 0) ((4 : ℤ)^n*(4*start.loc 4)) := by
      simpa [pow_succ,mul_assoc] using hRead
    obtain ⟨live,hTrack,hWrite,hPreserve⟩ :=
      oracleLightSelectorLowPrivateLayer_initialized hStage hInputRun hWidth hSrc
    have hCall' := OracleNativeInitializedExec.call (x := 6) hArgs (by
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      intro e he
      rcases he with rfl|rfl|rfl|rfl
      · trivial
      · trivial
      · trivial
      · refine ⟨by trivial,?_⟩
        simpa [Expr.val,Op.eval,hCount] using hPowerLive n (by positivity) (by omega))
      hLayer hDepth (by
        simpa [Expr.val,Op.eval,hCount,hPowers n (by omega : n < n+1)] using hTrack)
    cases hTail with | seq hSave hTail =>
    cases hSave with | set hSave =>
    cases hTail with | seq hSwapL hTail =>
    cases hSwapL with | set hSwapL =>
    cases hTail with | seq hSwapR hWidthInc =>
    cases hSwapR with | set hSwapR =>
    cases hWidthInc with | set hWidthInc =>
    have hNewRoom : (4 : ℤ)^n*(3*start.loc 4) ≤ cap := by
      have hLess := mul_le_mul_of_nonneg_left (show 3*start.loc 4 ≤ 4*start.loc 4 by omega)
        (show 0 ≤ (4 : ℤ)^n by positivity)
      exact hLess.trans (by simpa [pow_succ,mul_assoc] using hRoom)
    obtain ⟨ready,hNext,hOut⟩ := ih rfl (remaining := n)
      (by simp [Expr.val,Op.eval,hCount]) (by simp [Expr.val,Op.eval]; omega)
      (by simpa [Expr.val,Op.eval] using hNewRoom)
      (by simpa [Expr.val,Op.eval,frame] using hWrite)
      (by intro i hl hh; exact hTrack.keeps (hPowerLive i hl (by omega)))
      (by
        intro j hj
        have hF := (hApart j (by omega)).2
        have hOutMem : after.mem (start.loc 2+(j : ℤ)).toNat =
            start.mem (start.loc 2+(j : ℤ)).toNat := hPreserve _ (by
          rcases hF with hF | hF
          · exact Or.inl hF
          · right
            change start.loc 1+(4 : ℤ)^n*(3*start.loc 4) ≤
              (((start.loc 2+(j : ℤ)).toNat : ℕ) : ℤ)
            omega)
        simpa [Expr.val,Op.eval,hOutMem] using hPowers j (by omega))
      (by intro j hj; exact And.symm (hApart j (by omega)))
    refine ⟨ready,.whileTrue hs hc (by trivial) (.seq (.set hDec (by trivial))
      (.seq hCall' (.seq (.set hSave trivial) (.seq (.set hSwapL trivial)
        (.seq (.set hSwapR trivial) (.set hWidthInc (by trivial))))))) hNext,?_⟩
    simpa [Expr.val,Op.eval,pow_succ,mul_comm,mul_left_comm,mul_assoc] using hOut
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

/-- The native driver returns an initialized contiguous ternary output
after all ping-pong layers, using the preserved powers table. -/
theorem oracleLightSelectorLowPrivateDriver_initialized
    {lim : Limits} {P : Program} {d t pLayer pStage dim : ℕ}
    {a b : State} {r : Set ℤ}
    (hLayer : P[pLayer]? = some (selectorLowPrivateLayerBody pStage))
    (hStage : P[pStage]? = some selectorLowPrivateStageBody)
    (h : Exec lim P d (selectorLowPrivateDriverBody pLayer) a b t)
    (hCount : a.loc 3 = (dim : ℤ))
    (hRead : OracleWalshInitializedRange r (a.loc 0) ((4 : ℤ)^dim))
    (hPowerLive : OracleWalshInitializedRange r (a.loc 2) dim)
    (hPowers : ∀ j < dim, a.mem (a.loc 2+(j : ℤ)).toNat = (4 : ℤ)^j)
    (hApart : ∀ j < dim, let z : ℤ := ((a.loc 2+(j : ℤ)).toNat : ℕ);
      (z < a.loc 0 ∨ a.loc 0+(4 : ℤ)^dim ≤ z) ∧
      (z < a.loc 1 ∨ a.loc 1+(4 : ℤ)^dim ≤ z)) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowPrivateDriverBody pLayer) a b t r ready ∧
      OracleWalshInitializedRange ready (b.loc 0) ((3 : ℤ)^dim) := by
  unfold selectorLowPrivateDriverBody at h ⊢
  cases h with | seq hInit hLoop =>
  cases hInit with | set hInit =>
  obtain ⟨ready,hTrack,hOut⟩ := privateDriverLoop_initialized hLayer hStage hLoop rfl
    (by simpa [Function.update_of_ne] using hCount) (by simp [Expr.val])
    (by simp [Expr.val]) (by simpa [Expr.val] using hRead) hPowerLive hPowers hApart
  exact ⟨ready,.seq (.set hInit trivial) hTrack,by simpa [Expr.val] using hOut⟩

/-- Prepare the actual powers table and run the private transform.
The returned pointer addresses a fully initialized ternary buffer. -/
theorem oracleLightSelectorLowPrivateInit_initialized
    {lim : Limits} {P : Program} {d t pPow pDriver pLayer pStage src dst powers dim : ℕ}
    {μ : ℕ → ℤ} {b : State} {r : Set ℤ}
    (hPowCode : P[pPow]? = some powTableBody)
    (hDriver : P[pDriver]? = some (selectorLowPrivateDriverBody pLayer))
    (hLayer : P[pLayer]? = some (selectorLowPrivateLayerBody pStage))
    (hStage : P[pStage]? = some selectorLowPrivateStageBody)
    (hRead : OracleWalshInitializedRange r src ((4 : ℤ)^dim))
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hPow : powers+dim ≤ lim.space)
    (hBound : ∀ j ≤ dim, ((4^j : ℕ) : ℤ) ≤ lim.word)
    (hSrcSep : Apart src (4^dim) powers dim)
    (hDstSep : Apart dst (4^dim) powers dim)
    (h : Exec lim P d (selectorLowPrivateInitBody pPow pDriver) ⟨frame [src,dst,powers,dim],μ⟩ b t) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowPrivateInitBody pPow pDriver)
      ⟨frame [src,dst,powers,dim],μ⟩ b t r ready ∧
      OracleWalshInitializedRange ready (b.loc 0) ((3 : ℤ)^dim) := by
  unfold selectorLowPrivateInitBody at h ⊢
  cases h with | seq hPowerCall hRun =>
  cases hPowerCall with | @call _ _ powerOut _ _ _ _ powerTime hPowerArgs hPowerBody hPowerDep hPowerRun =>
  rw [hPowCode,Option.some.injEq] at hPowerBody
  cases hPowerBody
  obtain ⟨live,hPowTrack,hPowLive⟩ := oracleLightPowTable_initialized (r := r) hPowerRun
  obtain ⟨code,hCode,reference,_,hRef,_,hPost⟩ :=
    powTable_meets (d := d+1) (μ := μ) (b := 4) hPowCode hSpace hPow hBound
  rw [hPowCode, Option.some.injEq] at hCode
  subst code
  have hPowerRun' : Exec lim P (d+1) powTableBody ⟨frame [powers,dim,4],μ⟩ powerOut powerTime := by
    simpa [frame,Expr.val] using hPowerRun
  have hEq := (oracleNativeExec_unique hPowerRun' hRef).1
  subst reference
  cases hRun with | @call _ _ final _ _ _ _ runTime hArgs hCode hDep hRun =>
  rw [hDriver,Option.some.injEq] at hCode
  cases hCode
  have hDriverRun : Exec lim P (d+1) (selectorLowPrivateDriverBody pLayer)
      ⟨frame [src,dst,powers,dim],powerOut.mem⟩ final runTime := by
    simpa [frame,Expr.val,Function.update_of_ne] using hRun
  have hPowers' : OracleWalshInitializedRange live powers dim := by
    simpa [frame,Expr.val,OracleWalshInitializedRange] using hPowLive
  obtain ⟨ready,hTrack,hOut⟩ := oracleLightSelectorLowPrivateDriver_initialized hLayer hStage hDriverRun
    (dim := dim) rfl (hRead.mono hPowTrack.keeps) hPowers' (by
      intro j hj
      have hJ : j < (powList 4 dim).length := by simpa only [length_powList]
      change powerOut.mem ((powers : ℤ)+(j : ℤ)).toNat = (4 : ℤ)^j
      rw [← Nat.cast_add,Int.toNat_natCast]
      simpa [powList] using hPost.1.get hJ) (by
      intro j hj
      have hS := hSrcSep
      have hD := hDstSep
      unfold Apart at hS hD
      simp only [frame,List.getD_cons_zero,List.getD_cons_succ,← Nat.cast_add,Int.toNat_natCast]
      constructor
      · exact_mod_cast (show powers+j < src ∨ src+4^dim ≤ powers+j by omega)
      · exact_mod_cast (show powers+j < dst ∨ dst+4^dim ≤ powers+j by omega))
  refine ⟨ready,.seq (.call hPowerArgs (by simp [OracleNativeExpressionReads]) hPowCode hPowerDep hPowTrack)
    (.call hArgs (by simp [OracleNativeExpressionReads]) hDriver hDep ?_),hOut⟩
  simpa [frame,Expr.val,Function.update_of_ne] using hTrack

/-- Compose the actual row producer and private transform to initialize
the buffer consumed by a later matrix-product stage. -/
theorem oracleLightSelectorLowCartesianPrivateInput_initialized
    {lim : Limits} {P : Program}
    {d t pRead pTransform pJob pOperand pPow pDriver pLayer pStage ctx src dst powers dim fr fuel : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ} {operand : Stmt}
    (raw : ℕ → ℤ) (keep : ℕ → Prop)
    (hRead : P[pRead]? = some (walshDenseSweepBody pJob))
    (hJob : P[pJob]? = some (selectorLowOperandRowJobBody pOperand))
    (hOperand : P[pOperand]? = some operand)
    (hTransform : P[pTransform]? = some (selectorLowPrivateInitBody pPow pDriver))
    (hPowCode : P[pPow]? = some powTableBody)
    (hDriver : P[pDriver]? = some (selectorLowPrivateDriverBody pLayer))
    (hLayer : P[pLayer]? = some (selectorLowPrivateLayerBody pStage))
    (hStage : P[pStage]? = some selectorLowPrivateStageBody)
    (hDepth : d+2 < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFr : fr ≤ lim.space)
    (hSrc : src+4^dim ≤ fr) (hCtx : ctx+18 ≤ fr)
    (hCtxSep : Apart ctx 18 src (4^dim)) (hCtxKeep : ∀ j < 18, keep (ctx+j))
    (hPow : powers+dim ≤ lim.space)
    (hSrcPow : Apart src (4^dim) powers dim) (hDstPow : Apart dst (4^dim) powers dim)
    (hRaw : ∀ i < 4^dim, |raw i| ≤ lim.word)
    (hContext : OracleWalshInitializedRange r ctx 18)
    (h : Exec lim P d (selectorLowPrivateInputBody pRead pTransform)
      ⟨frame [ctx,src,dst,powers,dim,((4^dim : ℕ) : ℤ)],μ⟩ out t)
    (hReadSpec : ∀ i < 4^dim, ∀ mem,
      (∀ z < fr, Outside src (4^dim) z → keep z → mem z = μ z) →
      Meets lim P pOperand (d+3) (selectorLowOperandRowArgs μ ctx i) mem fuel
        (fun ret out => ret = raw i ∧ ∀ z < fr, keep z → out z = mem z))
    (hReadTrack : ∀ i < 4^dim, ∀ mem mid work live,
      r ⊆ live → (∀ z < fr, Outside src (4^dim) z → keep z → mem z = μ z) →
      Exec lim P (d+3) operand ⟨frame (selectorLowOperandRowArgs μ ctx i),mem⟩ mid work →
      ∃ ready, OracleNativeInitializedExec lim P (d+3) operand
        ⟨frame (selectorLowOperandRowArgs μ ctx i),mem⟩ mid work live ready) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowPrivateInputBody pRead pTransform)
      ⟨frame [ctx,src,dst,powers,dim,((4^dim : ℕ) : ℤ)],μ⟩ out t r ready ∧
      OracleWalshInitializedRange ready (out.loc 0) ((3 : ℤ)^dim) := by
  unfold selectorLowPrivateInputBody at h ⊢
  cases h with | seq hSweep hInit =>
  cases hSweep with | @call _ _ sweepOut _ _ _ _ sweepTime hSweepArgs hSweepCode hSweepDep hSweepRun =>
  rw [hRead,Option.some.injEq] at hSweepCode
  cases hSweepCode
  have hSweepRun' : Exec lim P (d+1) (walshDenseSweepBody pJob)
      ⟨frame [((4^dim : ℕ) : ℤ),src,1,ctx],μ⟩ sweepOut sweepTime := by
    simpa [frame,Expr.val] using hSweepRun
  obtain ⟨live,hSweepTrack,hSource,_⟩ := oracleLightSelectorLowCartesianOperandRow_initialized
    raw keep hJob hOperand (by omega) hSpace hFr hSrc hCtx hCtxSep hCtxKeep hRaw hContext
    hSweepRun' hReadSpec hReadTrack
  cases hInit with | @call _ _ initOut _ _ _ _ initTime hInitArgs hInitCode hInitDep hInitRun =>
  rw [hTransform,Option.some.injEq] at hInitCode
  cases hInitCode
  have hInitRun' : Exec lim P (d+1) (selectorLowPrivateInitBody pPow pDriver)
      ⟨frame [src,dst,powers,dim],sweepOut.mem⟩ initOut initTime := by
    simpa [frame,Expr.val,Function.update_of_ne] using hInitRun
  have hCap : ((4^dim : ℕ) : ℤ) ≤ lim.word := by omega
  have hBound (j : ℕ) (hj : j ≤ dim) : ((4^j : ℕ) : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) hj)).trans hCap
  obtain ⟨ready,hInitTrack,hOutput⟩ := oracleLightSelectorLowPrivateInit_initialized
    hPowCode hDriver hLayer hStage (by exact_mod_cast hSource) hSpace hPow hBound hSrcPow hDstPow hInitRun'
  refine ⟨ready,.seq (r' := live) (.call hSweepArgs (by simp [OracleNativeExpressionReads]) hRead hSweepDep ?_)
    (.call hInitArgs (by simp [OracleNativeExpressionReads]) hTransform hInitDep ?_),?_⟩
  · simpa [frame,Expr.val] using hSweepTrack
  · simpa [frame,Expr.val,Function.update_of_ne] using hInitTrack
  · simpa using hOutput

/-- Track the shared-context adapter as it saves the old rank, runs
the private input generation with the new rank, and restores the slot. -/
theorem oracleLightSelectorLowCartesianSharedInput_initialized
    {lim : Limits} {P : Program} {d t pInput : ℕ} {a b : State} {r : Set ℤ} {input : Stmt}
    (hInput : P[pInput]? = some input)
    (hContext : a.loc 1-18 ∈ r)
    (h : Exec lim P d (selectorLowCartesianSharedInputBody pInput) a b t)
    (outputLength : ℤ)
    (hContinue : ∀ after work,
      let args := [a.loc 1-18,a.loc 1,a.loc 2,a.loc 3,a.loc 4,a.loc 5]
      let mem := Function.update a.mem (a.loc 1-18).toNat (a.loc 0)
      Exec lim P (d+1) input ⟨frame args,mem⟩ after work →
      ∃ ready, OracleNativeInitializedExec lim P (d+1) input
        ⟨frame args,mem⟩ after work r ready ∧
        OracleWalshInitializedRange ready (after.loc 0) outputLength) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowCartesianSharedInputBody pInput)
      a b t r ready ∧ OracleWalshInitializedRange ready (b.loc 0) outputLength := by
  unfold selectorLowCartesianSharedInputBody at h ⊢
  cases h with | seq hSave hTail =>
  cases hSave with | set hSave =>
  cases hTail with | seq hRank hTail =>
  cases hRank with | store hRankAddr hRankVal hRankFit =>
  cases hTail with | seq hCall hRestore =>
  cases hCall with | @call _ _ target _ _ _ _ work hArgs hCode hDep hRun =>
  rw [hInput,Option.some.injEq] at hCode
  cases hCode
  obtain ⟨ready,hTrack,hOut⟩ := hContinue target work (by simpa [Expr.val,Op.eval] using hRun)
  cases hRestore with | store hRestoreAddr hRestoreVal hRestoreFit =>
  have hStore := OracleNativeInitializedExec.store (P := P) (d := d) (r := r)
    hRankAddr hRankVal hRankFit (by trivial) (by trivial)
  have hSame : insert (a.loc 1-18) r = r := Set.insert_eq_of_mem hContext
  change OracleNativeInitializedExec lim P d _ _ _ _ r (insert (a.loc 1-18) r) at hStore
  rw [hSame] at hStore
  refine ⟨insert (a.loc 1-18) ready,.seq (.set hSave ?_) (.seq hStore
    (.seq (r' := ready) (.call (σ' := target) hArgs (by simp [OracleNativeExpressionReads]) hInput hDep ?_) ?_)),?_⟩
  · exact ⟨by trivial,hContext⟩
  · simpa [Expr.val,Op.eval] using hTrack
  · exact .store hRestoreAddr hRestoreVal hRestoreFit (by trivial) (by trivial)
  · exact hOut.mono (Set.subset_insert _ _)

private def privateScatterAddress : Expr := v 3 +' M (v 1 +' v 4)
private def privateScatterStep : Stmt :=
  .store privateScatterAddress (M privateScatterAddress +' M (v 0 +' v 4))

private theorem privateScatterLoop_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ} {code : Stmt}
    {capacity : ℤ}
    (h : Exec lim P d code a b t)
    (hCode : code = .while (v 4 <' v 2) (privateScatterStep ;; .set 4 (v 4 +' k 1)))
    (hStart : 0 ≤ a.loc 4)
    (hSource : OracleWalshInitializedRange r (a.loc 0) (a.loc 2))
    (hRoutes : OracleWalshInitializedRange r (a.loc 1) (a.loc 2))
    (hDst : OracleWalshInitializedRange r (a.loc 3) capacity)
    (hAddr : 0 ≤ a.loc 1)
    (hBound : ∀ i : ℤ, 0 ≤ i → i < a.loc 2 →
      0 ≤ a.mem (a.loc 1+i).toNat ∧ a.mem (a.loc 1+i).toNat < capacity)
    (hApart : a.loc 1+a.loc 2 ≤ a.loc 3 ∨ a.loc 3+capacity ≤ a.loc 1) :
    OracleNativeInitializedExec lim P d code a b t r r := by
  induction h with
  | whileFalse hs hc =>
    cases hCode
    exact .whileFalse hs hc (by trivial)
  | @whileTrue dep start mid _ _ _ _ _ hs hc hRound _ _ ih =>
    cases hCode
    have hLt : start.loc 4 < start.loc 2 := hc
    cases hRound with | seq hStore hInc =>
    unfold privateScatterStep at hStore
    cases hStore with | store ha hv hFit =>
    cases hInc with | set hInc =>
    have hRoute := hRoutes (start.loc 4) hStart hLt
    have hSrc := hSource (start.loc 4) hStart hLt
    obtain ⟨hRank0,hRankLt⟩ := hBound (start.loc 4) hStart hLt
    have hCell := hDst _ hRank0 hRankLt
    have hAddressRead : OracleNativeExpressionReads start r privateScatterAddress := by
      exact ⟨trivial,⟨⟨trivial,trivial⟩,hRoute⟩⟩
    have hValueRead : OracleNativeExpressionReads start r
        (M privateScatterAddress +' M (v 0 +' v 4)) :=
      ⟨⟨hAddressRead,hCell⟩,⟨⟨trivial,trivial⟩,hSrc⟩⟩
    have hStore := OracleNativeInitializedExec.store (P := P) (d := dep) ha hv hFit hAddressRead hValueRead
    rw [Set.insert_eq_of_mem (show privateScatterAddress.val start ∈ r from hCell)] at hStore
    refine .whileTrue hs hc (by trivial) (.seq hStore (.set hInc (by trivial))) (ih rfl
      (by simp [Expr.val,Op.eval]; omega) hSource hRoutes hDst hAddr ?_ hApart)
    intro i hi hilt
    change i < start.loc 2 at hilt
    change 0 ≤ Function.update start.mem (privateScatterAddress.val start).toNat _
      (start.loc 1+i).toNat ∧ Function.update start.mem (privateScatterAddress.val start).toNat _
      (start.loc 1+i).toNat < capacity
    have hSafe : 0 ≤ privateScatterAddress.val start := hFit.1
    have hNe : (start.loc 1+i).toNat ≠ (privateScatterAddress.val start).toNat := by
      intro he
      change 0 ≤ start.loc 3+start.mem (start.loc 1+start.loc 4).toNat at hSafe
      change (start.loc 1+i).toNat =
        (start.loc 3+start.mem (start.loc 1+start.loc 4).toNat).toNat at he
      omega
    rw [Function.update_of_ne hNe]
    exact hBound i hi hilt
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

/-- Every scatter loads an initialized route, an initialized transformed
coefficient, and a previously initialized accumulation target. -/
theorem oracleLightSelectorLowPrivateScatter_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ} {capacity : ℤ}
    (h : Exec lim P d selectorLowPrivateScatterBody a b t)
    (hSource : OracleWalshInitializedRange r (a.loc 0) (a.loc 2))
    (hRoutes : OracleWalshInitializedRange r (a.loc 1) (a.loc 2))
    (hDst : OracleWalshInitializedRange r (a.loc 3) capacity)
    (hAddr : 0 ≤ a.loc 1)
    (hBound : ∀ i : ℤ, 0 ≤ i → i < a.loc 2 →
      0 ≤ a.mem (a.loc 1+i).toNat ∧ a.mem (a.loc 1+i).toNat < capacity)
    (hApart : a.loc 1+a.loc 2 ≤ a.loc 3 ∨ a.loc 3+capacity ≤ a.loc 1) :
    OracleNativeInitializedExec lim P d selectorLowPrivateScatterBody a b t r r := by
  unfold selectorLowPrivateScatterBody Stmt.for at h ⊢
  cases h with | seq hFor hRet =>
  cases hFor with | seq hInit hLoop =>
  cases hInit with | set hInit =>
  cases hRet with | set hRet =>
  exact .seq (.seq (.set hInit trivial) (privateScatterLoop_initialized hLoop rfl
    (by simp [Expr.val]) hSource hRoutes hDst hAddr hBound hApart)) (.set hRet trivial)

/-- The channel clearing routine initializes the destination it passes
to the read-modify-write scatter. -/
theorem oracleLightOracleOneFill_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ}
    (h : Exec lim P d oracleOneFillBody a b t) :
    ∃ ready, OracleNativeInitializedExec lim P d oracleOneFillBody a b t r ready ∧
      OracleWalshInitializedRange ready (a.loc 1) (a.loc 0) := by
  unfold oracleOneFillBody at h ⊢
  cases h with | seq hFill hRet =>
  cases hRet with | set hRet =>
  obtain ⟨ready,hTrack,hWrite⟩ := oracleTrackedStoreFor_initialized (by decide)
    (fun i => ({a.loc 1+i} : Set ℤ)) hFill (ready := r) (by
      intro next known hLoc _ _ _
      refine ⟨by trivial,by trivial,?_⟩
      simpa [Expr.val,Op.eval,hLoc 1 (by decide)] using
        Set.singleton_subset_iff.mpr (Set.mem_insert (a.loc 1+next.loc 3) known))
  exact ⟨ready,.seq hTrack (.set hRet trivial),
    fun i hi hI => hWrite i hi hI (Set.mem_singleton _)⟩

/-- The native channel consumes the transformed buffer and live route
column, clears the accumulation table, and writes the entire root span. -/
theorem oracleLightSelectorLowPrivateChannel_initialized
    {lim : Limits} {P : Program} {d t pInput pFill pScatter descriptors src dst powers dim routes
      target capacity inputFuel : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ} {input : Stmt}
    (hInput : P[pInput]? = some input)
    (hFill : P[pFill]? = some oracleOneFillBody)
    (hScatter : P[pScatter]? = some selectorLowPrivateScatterBody)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hTarget : target+capacity ≤ lim.space)
    (hApart : Apart routes (3^dim) target capacity)
    (hLiveRoutes : OracleWalshInitializedRange r routes ((3 : ℤ)^dim))
    (hBound : ∀ q < 3^dim, 0 ≤ μ (routes+q) ∧ μ (routes+q) < capacity)
    (hInputSpec : Meets lim P pInput (d+1)
      [descriptors,src,dst,powers,dim,((4^dim : ℕ) : ℤ)] μ inputFuel
      (fun _ mem => ∀ q < 3^dim, mem (routes+q) = μ (routes+q)))
    (hInputTrack : ∀ mid work,
      Exec lim P (d+1) input ⟨frame [descriptors,src,dst,powers,dim,((4^dim : ℕ) : ℤ)],μ⟩ mid work →
      ∃ live, OracleNativeInitializedExec lim P (d+1) input
        ⟨frame [descriptors,src,dst,powers,dim,((4^dim : ℕ) : ℤ)],μ⟩ mid work r live ∧
        OracleWalshInitializedRange live (mid.loc 0) ((3 : ℤ)^dim)) :
    let args : List ℤ := [↑descriptors,↑src,↑dst,↑powers,↑dim,((4^dim : ℕ) : ℤ),↑routes,↑target,
      ↑capacity,0,0,((3^dim : ℕ) : ℤ)]
    Exec lim P d (selectorLowPrivateChannelBody pInput pFill pScatter) ⟨frame args,μ⟩ out t →
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowPrivateChannelBody pInput pFill pScatter)
      ⟨frame args,μ⟩ out t r ready ∧ OracleWalshInitializedRange ready target capacity := by
  intro args h
  unfold selectorLowPrivateChannelBody at h ⊢
  cases h with | seq hRead hTail =>
  cases hRead with | @call _ _ mid _ _ _ _ readTime hReadArgs hReadCode hReadDepth hReadRun =>
  rw [hInput,Option.some.injEq] at hReadCode
  cases hReadCode
  obtain ⟨live,hReadTrack,hReadLive⟩ := hInputTrack mid readTime (by
    simpa [args,frame,Expr.val] using hReadRun)
  obtain ⟨body,hBody,reference,_,hReference,_,hStable⟩ := hInputSpec
  rw [hInput,Option.some.injEq] at hBody
  subst body
  have hReadRun' : Exec lim P (d+1) input ⟨frame [descriptors,src,dst,powers,dim,((4^dim : ℕ) : ℤ)],μ⟩ mid readTime := by
    simpa [args,frame,Expr.val] using hReadRun
  have hEq := (oracleNativeExec_unique hReadRun' hReference).1
  subst reference
  cases hTail with | seq hClear hScatterCall =>
  cases hClear with | @call _ _ cleared _ _ _ _ clearTime hClearArgs hClearCode hClearDepth hClearRun =>
  rw [hFill,Option.some.injEq] at hClearCode
  cases hClearCode
  have hClearRun' : Exec lim P (d+1) oracleOneFillBody ⟨frame [capacity,target,0],mid.mem⟩ cleared clearTime := by
    simpa [args,frame,Expr.val,Function.update_of_ne] using hClearRun
  obtain ⟨ready,hClearTrack,hClearLive⟩ := oracleLightOracleOneFill_initialized (r := live) hClearRun'
  obtain ⟨fillBody,hFillBody,refClear,_,hRefClear,_,hFillPost⟩ :=
    oracleOneFill_meets (d := d+1) (μ := mid.mem) (value := 0) hFill hSpace hTarget (by omega)
  rw [hFill,Option.some.injEq] at hFillBody
  subst fillBody
  have hFillEq := (oracleNativeExec_unique hClearRun' hRefClear).1
  subst refClear
  cases hScatterCall with | @call _ _ scatterOut _ _ _ _ scatterTime hScatterArgs hScatterCode hScatterDep hScatterRun =>
  rw [hScatter,Option.some.injEq] at hScatterCode
  cases hScatterCode
  have hScatterRun' : Exec lim P (d+1) selectorLowPrivateScatterBody
      ⟨frame [mid.loc 0,↑routes,((3^dim : ℕ) : ℤ),↑target],cleared.mem⟩ scatterOut scatterTime := by
    simpa [args,frame,Expr.val,Function.update_of_ne] using hScatterRun
  have hClearLive' : OracleWalshInitializedRange ready target capacity := by simpa [frame] using hClearLive
  have hTrack := oracleLightSelectorLowPrivateScatter_initialized hScatterRun'
    (by simpa [frame,Nat.cast_pow] using hReadLive.mono hClearTrack.keeps)
    (by simpa [frame,Nat.cast_pow] using hLiveRoutes.mono (hReadTrack.keeps.trans hClearTrack.keeps))
    (by simpa [frame] using hClearLive')
    (by simp [frame])
    (by
      intro i hi hI
      obtain ⟨q,rfl⟩ := Int.eq_ofNat_of_zero_le hi
      have hQ : q < 3^dim := by exact_mod_cast (show (q : ℤ) < ((3^dim : ℕ) : ℤ) from hI)
      change 0 ≤ cleared.mem ((routes : ℤ)+(q : ℤ)).toNat ∧
        cleared.mem ((routes : ℤ)+(q : ℤ)).toNat < capacity
      rw [← Nat.cast_add,Int.toNat_natCast]
      have hOutside : Outside target capacity (routes+q) := by unfold Outside Apart at *; omega
      rw [hFillPost.2.2 _ hOutside,hStable q hQ]
      exact hBound q hQ)
    (by
      change (routes : ℤ)+((3^dim : ℕ) : ℤ) ≤ target ∨ (target : ℤ)+capacity ≤ routes
      unfold Apart at hApart
      exact_mod_cast hApart)
  refine ⟨ready,.seq (r' := live)
    (.call (σ' := mid) hReadArgs (by simp [OracleNativeExpressionReads]) hInput hReadDepth ?_)
    (.seq (r' := ready) (.call (σ' := cleared) hClearArgs (by simp [OracleNativeExpressionReads])
      hFill hClearDepth ?_)
      (.call (σ' := scatterOut) hScatterArgs (by simp [OracleNativeExpressionReads]) hScatter hScatterDep ?_)),
    hClearLive'⟩
  · simpa [args,frame,Expr.val] using hReadTrack
  · simpa [args,frame,Expr.val,Function.update_of_ne] using hClearTrack
  · simpa [args,frame,Expr.val,Function.update_of_ne] using hTrack

private def privateRouteStep : Stmt :=
  .store (v 1 +' v 4) (M (v 0 +' v 4) +' v 3) ;;
  .store (v 1 +' v 2 +' v 4) (M (v 0 +' v 4)) ;;
  .store (v 1 +' v 2 +' v 2 +' v 4) (M (v 0 +' v 4) +' k 1)

private theorem privateRouteStep_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ}
    (h : Exec lim P d privateRouteStep a b t) (hCell : a.loc 0+a.loc 4 ∈ r) :
    ∃ ready, OracleNativeInitializedExec lim P d privateRouteStep a b t r ready ∧
      a.loc 1+a.loc 4 ∈ ready ∧ a.loc 1+a.loc 2+a.loc 4 ∈ ready ∧
      a.loc 1+a.loc 2+a.loc 2+a.loc 4 ∈ ready := by
  unfold privateRouteStep at h ⊢
  cases h with | seq hLeft hTail =>
  cases hLeft with | store ha hv hf =>
  cases hTail with | seq hMiddle hRight =>
  cases hMiddle with | store ha' hv' hf' =>
  cases hRight with | store ha'' hv'' hf'' =>
  have hRead0 : OracleNativeExpressionReads a r (M (v 0 +' v 4)) := ⟨⟨trivial,trivial⟩,hCell⟩
  have hFirst := OracleNativeInitializedExec.store (P := P) (d := d) (r := r) ha hv hf
    (by trivial) ⟨hRead0,trivial⟩
  have hR1 : a.loc 0+a.loc 4 ∈ insert (a.loc 1+a.loc 4) r := Set.mem_insert_of_mem _ hCell
  have hSecond := OracleNativeInitializedExec.store (P := P) (d := d)
    (r := insert (a.loc 1+a.loc 4) r) ha' hv' hf' (by trivial) ⟨⟨trivial,trivial⟩,hR1⟩
  have hR2 : a.loc 0+a.loc 4 ∈ insert (a.loc 1+a.loc 2+a.loc 4) (insert (a.loc 1+a.loc 4) r) :=
    Set.mem_insert_of_mem _ hR1
  have hThird := OracleNativeInitializedExec.store (P := P) (d := d)
    (r := insert (a.loc 1+a.loc 2+a.loc 4) (insert (a.loc 1+a.loc 4) r)) ha'' hv'' hf''
    (by trivial) ⟨⟨⟨trivial,trivial⟩,hR2⟩,trivial⟩
  exact ⟨_,.seq hFirst (.seq hSecond hThird),Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)),
    Set.mem_insert_of_mem _ (Set.mem_insert _ _),Set.mem_insert _ _⟩

private theorem privateRouteLayerLoop_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ} {code : Stmt}
    {src dst count : ℤ}
    (h : Exec lim P d code a b t)
    (hCode : code = .while (v 4 <' v 2) (privateRouteStep ;; .set 4 (v 4 +' k 1)))
    (hSrc : a.loc 0 = src) (hDst : a.loc 1 = dst) (hCount : a.loc 2 = count)
    (hRead : OracleWalshInitializedRange r src count) (hStart : 0 ≤ a.loc 4)
    (hPrefix : ∀ i : ℤ, 0 ≤ i → i < a.loc 4 →
      dst+i ∈ r ∧ dst+count+i ∈ r ∧ dst+count+count+i ∈ r) :
    ∃ ready, OracleNativeInitializedExec lim P d code a b t r ready ∧
      OracleWalshInitializedRange ready dst (3*count) := by
  induction h generalizing r with
  | @whileFalse dep start c step hs hc =>
    cases hCode
    have hEnd : count ≤ start.loc 4 := by
      simp only [Cond.Holds,Expr.val,hCount] at hc
      omega
    refine ⟨r,.whileFalse hs hc (by trivial),?_⟩
    intro i hLo hHi
    by_cases h0 : i < count
    · exact (hPrefix i hLo (by omega)).1
    by_cases h1 : i < 2*count
    · have hh := (hPrefix (i-count) (by omega) (by omega)).2.1
      rwa [show dst+count+(i-count) = dst+i by omega] at hh
    · have hh := (hPrefix (i-2*count) (by omega) (by omega)).2.2
      rwa [show dst+count+count+(i-2*count) = dst+i by omega] at hh
  | @whileTrue dep start mid _ _ _ _ _ hs hc hRound _ _ ih =>
    cases hCode
    have hLt : start.loc 4 < count := by simpa [Cond.Holds,Expr.val,hCount] using hc
    cases hRound with | seq hStep hInc =>
    have hLoc (j : ℕ) :=
      hStep.loc_eq_of_notMem_assigns (y := j) (by simp [privateRouteStep,Stmt.assigns])
    obtain ⟨live,hTrack,hStores⟩ := privateRouteStep_initialized hStep
      (by simpa only [hSrc] using hRead (start.loc 4) hStart hLt)
    cases hInc with | set hInc =>
    have hNow : dst+start.loc 4 ∈ live ∧ dst+count+start.loc 4 ∈ live ∧
        dst+count+count+start.loc 4 ∈ live := by simpa only [hDst,hCount] using hStores
    obtain ⟨ready,hNext,hOut⟩ := ih rfl
      (by simpa [Function.update_of_ne] using (hLoc 0).trans hSrc)
      (by simpa [Function.update_of_ne] using (hLoc 1).trans hDst)
      (by simpa [Function.update_of_ne] using (hLoc 2).trans hCount) (hRead.mono hTrack.keeps)
      (by simp [Expr.val,Op.eval,hLoc 4]; omega) (by
        intro i hLo hHi
        simp [Expr.val,Op.eval,hLoc 4] at hHi
        by_cases hi : i = start.loc 4
        · simpa only [hi] using hNow
        · obtain ⟨hA,hB,hC⟩ := hPrefix i hLo (by omega)
          exact ⟨hTrack.keeps hA,hTrack.keeps hB,hTrack.keeps hC⟩)
    exact ⟨ready,.whileTrue hs hc (by trivial) (.seq hTrack (.set hInc (by trivial))) hNext,hOut⟩
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

/-- A native route layer triples its initialized input column. -/
theorem oracleLightSelectorLowPrivateRouteLayer_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ}
    (h : Exec lim P d selectorLowPrivateRouteLayerBody a b t)
    (hRead : OracleWalshInitializedRange r (a.loc 0) (a.loc 2)) :
    ∃ ready, OracleNativeInitializedExec lim P d selectorLowPrivateRouteLayerBody a b t r ready ∧
      OracleWalshInitializedRange ready (a.loc 1) (3*a.loc 2) := by
  unfold selectorLowPrivateRouteLayerBody Stmt.for at h ⊢
  cases h with | seq hFor hRet =>
  cases hFor with | seq hInit hLoop =>
  cases hInit with | set hs =>
  cases hRet with | set hr =>
  obtain ⟨ready,hTrack,hOut⟩ := privateRouteLayerLoop_initialized hLoop rfl rfl rfl rfl hRead
    (by simp [Expr.val]) (by intro i hLo hHi; simp [Expr.val] at hHi; omega)
  exact ⟨ready,.seq (.seq (.set hs trivial) hTrack) (.set hr trivial),hOut⟩

private def privateRouteDriverLoop (pLayer : ℕ) : Stmt :=
  .while (k 0 <' v 2)
    (.call pLayer [v 0,v 1,v 4,v 5] 7 ;;
     .set 6 (v 0) ;;
     .set 0 (v 1) ;;
     .set 1 (v 6) ;;
     .set 2 (v 2 -' k 1) ;;
     .set 4 (k 3 *' v 4) ;;
     .set 5 (k 2 *' v 5))

private theorem privateRouteDriverLoop_initialized
    {lim : Limits} {P : Program} {d t pLayer remaining : ℕ}
    {a b : State} {r : Set ℤ} {code : Stmt}
    (hLayer : P[pLayer]? = some selectorLowPrivateRouteLayerBody)
    (h : Exec lim P d code a b t) (hCode : code = privateRouteDriverLoop pLayer)
    (hCount : a.loc 2 = (remaining : ℤ))
    (hRead : OracleWalshInitializedRange r (a.loc 0) (a.loc 4)) :
    ∃ ready, OracleNativeInitializedExec lim P d code a b t r ready ∧
      OracleWalshInitializedRange ready (b.loc 0) (a.loc 4*3^remaining) := by
  unfold privateRouteDriverLoop at hCode
  induction h generalizing r remaining with
  | @whileFalse dep start c step hs hc =>
    cases hCode
    have hN : remaining = 0 := by
      simp only [Cond.Holds,Expr.val,hCount] at hc
      omega
    subst remaining
    exact ⟨r,.whileFalse hs hc (by trivial),by simpa using hRead⟩
  | @whileTrue dep start mid _ _ _ _ _ hs hc hRound _ _ ih =>
    cases hCode
    have hN : 0 < remaining := by simpa [Cond.Holds,Expr.val,hCount] using hc
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN)
    cases hRound with | seq hLayerCall hTail =>
    cases hLayerCall with | @call _ _ layerOut _ _ _ _ _ hArgs hBody hDepth hRun =>
    rw [hLayer,Option.some.injEq] at hBody
    cases hBody
    obtain ⟨live,hTrack,hWritten⟩ := oracleLightSelectorLowPrivateRouteLayer_initialized (r := r)
      hRun (by simpa [frame,Expr.val] using hRead)
    cases hTail with | seq hSave hTail =>
    cases hSave with | set hSave =>
    cases hTail with | seq hSwapL hTail =>
    cases hSwapL with | set hSwapL =>
    cases hTail with | seq hSwapR hTail =>
    cases hSwapR with | set hSwapR =>
    cases hTail with | seq hDec hTail =>
    cases hDec with | set hDec =>
    cases hTail with | seq hInc hStride =>
    cases hInc with | set hInc =>
    cases hStride with | set hStride =>
    obtain ⟨ready,hNext,hOut⟩ := ih rfl (remaining := n)
      (by simp [Expr.val,Op.eval,hCount]) (by simpa [Expr.val,Op.eval,frame] using hWritten)
    refine ⟨ready,.whileTrue hs hc (by trivial)
      (.seq (.call (σ' := layerOut) hArgs (by simp [OracleNativeExpressionReads]) hLayer hDepth hTrack)
        (.seq (.set hSave trivial) (.seq (.set hSwapL trivial) (.seq (.set hSwapR trivial)
          (.seq (.set hDec (by trivial)) (.seq (.set hInc (by trivial)) (.set hStride (by trivial)))))))) hNext,?_⟩
    simpa [Expr.val,Op.eval,pow_succ,mul_comm,mul_left_comm,mul_assoc] using hOut
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

/-- The concrete route producer starts from its own zero and initializes
the complete ternary route column at its returned pointer. -/
theorem oracleLightSelectorLowPrivateRouteDriver_initialized
    {lim : Limits} {P : Program} {d t pLayer dim : ℕ} {a b : State} {r : Set ℤ}
    (hLayer : P[pLayer]? = some selectorLowPrivateRouteLayerBody)
    (h : Exec lim P d (selectorLowPrivateRouteDriverBody pLayer) a b t)
    (hCount : a.loc 2 = (dim : ℤ)) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowPrivateRouteDriverBody pLayer) a b t r ready ∧
      OracleWalshInitializedRange ready (b.loc 0) ((3 : ℤ)^dim) := by
  unfold selectorLowPrivateRouteDriverBody at h ⊢
  cases h with | seq hZero hTail =>
  cases hZero with | store ha hv hf =>
  cases hTail with | seq hWidth hTail =>
  cases hWidth with | set hWidth =>
  cases hTail with | seq hStride hLoop =>
  cases hStride with | set hStride =>
  have hOne : OracleWalshInitializedRange (insert (a.loc 0) r) (a.loc 0) 1 := by
    intro i hi hLt
    have hI : i = 0 := by omega
    simpa [hI] using (Set.mem_insert (a.loc 0) r)
  obtain ⟨ready,hTrack,hOut⟩ := privateRouteDriverLoop_initialized hLayer hLoop rfl
    (by simpa [Expr.val] using hCount) (by simpa [Expr.val] using hOne)
  exact ⟨ready,.seq (.store ha hv hf trivial trivial) (.seq (.set hWidth trivial) (.seq (.set hStride trivial) hTrack)),
    by simpa [Expr.val] using hOut⟩

/-- The routed channel receives the exact live column produced by the
real route driver and the caller frame preserved by that driver. -/
theorem oracleLightSelectorLowPrivateRoutedChannel_initialized
    {lim : Limits} {P : Program}
    {d t pRoute pLayer pChannel rsrc rdst M stride descriptors src dst powers target capacity : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ} {channel : Stmt}
    (hRoute : P[pRoute]? = some (selectorLowPrivateRouteDriverBody pLayer))
    (hLayer : P[pLayer]? = some selectorLowPrivateRouteLayerBody)
    (hChannel : P[pChannel]? = some channel)
    (hDepth : d+1 < lim.depth)
    (hSrc : rsrc+3^M ≤ lim.space) (hDst : rdst+3^M ≤ lim.space)
    (hSep : Apart rsrc (3^M) rdst (3^M))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (3 : ℤ) ≤ lim.word)
    (hStride : M < stride) (hBound : ((2^M*stride : ℕ) : ℤ) ≤ lim.word) :
    let routeBase := (selectorLowPrivateBuffers rsrc rdst M).1
    let args : List ℤ := [↑rsrc,↑rdst,↑M,↑stride,↑descriptors,↑src,↑dst,↑powers,((4^M : ℕ) : ℤ),
      ↑target,↑capacity,((3^M : ℕ) : ℤ)]
    let channelArgs : List ℤ := [↑descriptors,↑src,↑dst,↑powers,↑M,((4^M : ℕ) : ℤ),
      ↑routeBase,↑target,↑capacity,0,0,((3^M : ℕ) : ℤ)]
    Exec lim P d (selectorLowPrivateRoutedChannelBody pRoute pChannel) ⟨frame args,μ⟩ out t →
    (∀ (mem : ℕ → ℤ) after work live, r ⊆ live →
      OracleWalshInitializedRange live routeBase ((3 : ℤ)^M) →
      (∀ j : Fin (3^M), mem (routeBase+j.val) =
        (selectorLowPrivateRouteOffset stride M (selectorLowPrivateLabelsAt M j) : ℤ)) →
      (∀ z, Outside rsrc (3^M) z → Outside rdst (3^M) z → mem z = μ z) →
      Exec lim P (d+1) channel ⟨frame channelArgs,mem⟩ after work →
      ∃ ready, OracleNativeInitializedExec lim P (d+1) channel
        ⟨frame channelArgs,mem⟩ after work live ready ∧ OracleWalshInitializedRange ready target capacity) →
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowPrivateRoutedChannelBody pRoute pChannel)
      ⟨frame args,μ⟩ out t r ready ∧ OracleWalshInitializedRange ready target capacity := by
  intro routeBase args channelArgs h hContinue
  unfold selectorLowPrivateRoutedChannelBody at h ⊢
  cases h with | seq hMake hRead =>
  cases hMake with | @call _ _ mid _ _ _ _ makeTime hArgs hCode hDep hMakeRun =>
  rw [hRoute,Option.some.injEq] at hCode
  cases hCode
  have hMakeRun' : Exec lim P (d+1) (selectorLowPrivateRouteDriverBody pLayer)
      ⟨frame [rsrc,rdst,M,stride],μ⟩ mid makeTime := by
    simpa [args,frame,Expr.val] using hMakeRun
  obtain ⟨live,hTrack,hLive⟩ :=
    oracleLightSelectorLowPrivateRouteDriver_initialized (r := r) hLayer hMakeRun' (dim := M) rfl
  obtain ⟨body,hBody,reference,_,hRef,_,hPost⟩ :=
    selectorLowPrivateRouteDriver_meets (μ := μ) hRoute hLayer hDepth hSrc hDst hSep hSpace hSmall hStride hBound
  rw [hRoute,Option.some.injEq] at hBody
  subst body
  have hEq := (oracleNativeExec_unique hMakeRun' hRef).1
  subst reference
  obtain ⟨hRet,hValues,hFrame⟩ := hPost
  cases hRead with | @call _ _ channelOut _ _ _ _ readTime hReadArgs hReadCode hReadDep hReadRun =>
  rw [hChannel,Option.some.injEq] at hReadCode
  cases hReadCode
  have hReadRun' : Exec lim P (d+1) channel ⟨frame channelArgs,mid.mem⟩ channelOut readTime := by
    simpa [args,frame,Expr.val,channelArgs,routeBase,hRet,Function.update_of_ne] using hReadRun
  obtain ⟨ready,hReadTrack,hOut⟩ := hContinue mid.mem channelOut readTime live hTrack.keeps
    (by simpa [routeBase,hRet] using hLive) hValues hFrame hReadRun'
  refine ⟨ready,.seq (r' := live)
    (.call hArgs (by simp [OracleNativeExpressionReads]) hRoute hDep ?_)
    (.call hReadArgs (by simp [OracleNativeExpressionReads]) hChannel hReadDep ?_),hOut⟩
  · simpa [args,frame,Expr.val] using hTrack
  · simpa [args,frame,Expr.val,channelArgs,routeBase,hRet,Function.update_of_ne] using hReadTrack

/-- The outer block loader passes its exact initialized context row
and output pointer to the routed channel. -/
theorem oracleLightSelectorLowOuterBlock_initialized
    {lim : Limits} {P : Program} {d t pChannel context j target : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ} {channel : Stmt} {width : ℤ}
    (hChannel : P[pChannel]? = some channel)
    (hContext : OracleWalshInitializedRange r (((context+11*j : ℕ) : ℤ)) 11)
    (h : Exec lim P d (selectorLowOuterBlockBody pChannel) ⟨frame [context,j,target],μ⟩ out t)
    (hContinue : ∀ after work,
      Exec lim P (d+1) channel ⟨frame (selectorLowOuterBlockArgs μ context j target),μ⟩ after work →
      ∃ ready, OracleNativeInitializedExec lim P (d+1) channel
        ⟨frame (selectorLowOuterBlockArgs μ context j target),μ⟩ after work r ready ∧
        OracleWalshInitializedRange ready target width) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowOuterBlockBody pChannel)
      ⟨frame [context,j,target],μ⟩ out t r ready ∧ OracleWalshInitializedRange ready target width := by
  unfold selectorLowOuterBlockBody at h ⊢
  cases h with | seq hCalc hRead =>
  cases hCalc with | set hCalc =>
  cases hRead with | @call _ _ after _ _ _ _ work hArgs hCode hDep hRun =>
  rw [hChannel,Option.some.injEq] at hCode
  cases hCode
  have hArgsEq (i : ℤ) (hi : 0 ≤ i) :
      (((context : ℤ)+11*(j : ℤ))+i).toNat = context+11*j+i.toNat := by omega
  have hZero : ((context : ℤ)+11*(j : ℤ)).toNat = context+11*j := by
    simpa only [add_zero,Int.toNat_zero,Nat.add_zero] using hArgsEq 0 (by decide)
  have hRow : (context : ℤ)+11*j = (((context+11*j : ℕ) : ℤ)) := by
    push_cast
    rfl
  have hRun' := hRun
  simp [frame,Expr.val,Op.eval] at hRun'
  obtain ⟨ready,hTrack,hOut⟩ := hContinue after work (by
    simpa (disch := decide) [selectorLowOuterBlockArgs,hZero,hArgsEq] using hRun')
  refine ⟨ready,.seq (.set hCalc (by trivial)) (.call hArgs ?_ hChannel hDep ?_),hOut⟩
  · intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals
      first
      | trivial
      | exact ⟨trivial, by change (context : ℤ)+11*j ∈ r; rw [hRow]; simpa only [add_zero] using hContext 0 (by decide) (by decide)⟩
      | refine ⟨⟨trivial,trivial⟩,?_⟩
        change (context : ℤ)+11*j+_ ∈ r
        rw [hRow]
        first
        | exact hContext 1 (by decide) (by decide)
        | exact hContext 2 (by decide) (by decide)
        | exact hContext 3 (by decide) (by decide)
        | exact hContext 4 (by decide) (by decide)
        | exact hContext 5 (by decide) (by decide)
        | exact hContext 6 (by decide) (by decide)
        | exact hContext 7 (by decide) (by decide)
        | exact hContext 8 (by decide) (by decide)
        | exact hContext 9 (by decide) (by decide)
        | exact hContext 10 (by decide) (by decide)
  · simp [frame,Expr.val,Op.eval]
    simpa (disch := decide) [selectorLowOuterBlockArgs,hZero,hArgsEq] using hTrack

/-- Track the actual outer block sweep and combine initialized blocks
into the single packed root arena. The frame predicate is carried
between calls so each block sees authenticated context and input data. -/
theorem oracleLightSelectorLowOuterBlocks_initialized
    {lim : Limits} {P : Program} {d t pBlock : ℕ} {a b : State} {r : Set ℤ} {block : Stmt}
    {remaining : ℕ} (width : ℤ) (hWidth : 0 ≤ width)
    (inv : (ℕ → ℤ) → Prop)
    (hBlock : P[pBlock]? = some block)
    (h : Exec lim P d (selectorLowOuterBlocksBody pBlock) a b t)
    (hCount : a.loc 2 = (remaining : ℤ)) (hStepWidth : a.loc 3 = width) (hInv : inv a.mem)
    (hNext : ∀ (before after : State) work live,
      r ⊆ live → inv before.mem →
      Exec lim P (d+1) block ⟨frame [before.loc 0,before.loc 4,before.loc 1],before.mem⟩ after work →
      ∃ ready, OracleNativeInitializedExec lim P (d+1) block
        ⟨frame [before.loc 0,before.loc 4,before.loc 1],before.mem⟩ after work live ready ∧
        OracleWalshInitializedRange ready (before.loc 1) width ∧ inv after.mem) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowOuterBlocksBody pBlock) a b t r ready ∧
      OracleWalshInitializedRange ready (a.loc 1) ((remaining : ℤ)*width) ∧ inv b.mem := by
  suffices aux : ∀ work code start finish (known : Set ℤ) (left : ℕ),
      Exec lim P d code start finish work → code = selectorLowOuterBlocksBody pBlock →
      r ⊆ known → start.loc 2 = (left : ℤ) → start.loc 3 = width → inv start.mem →
      ∃ ready, OracleNativeInitializedExec lim P d code start finish work known ready ∧
        OracleWalshInitializedRange ready (start.loc 1) ((left : ℤ)*width) ∧ inv finish.mem by
    exact aux t _ a b r remaining h rfl Set.Subset.rfl hCount hStepWidth hInv
  clear h hCount hStepWidth hInv
  intro work code start finish known left hExec hCode hKeep hLeft hW hStable
  unfold selectorLowOuterBlocksBody at hCode
  induction hExec generalizing known left with
  | @whileFalse dep start c step hs hc =>
    cases hCode
    have hL : left = 0 := by simp only [Cond.Holds,Expr.val,hLeft] at hc; omega
    subst left
    exact ⟨known,.whileFalse hs hc (by trivial),by intro i hi hI; simp at hI; omega,hStable⟩
  | @whileTrue dep start mid _ _ _ _ _ hs hc hRound _ _ ih =>
    cases hCode
    have hL : 0 < left := by simpa [Cond.Holds,Expr.val,hLeft] using hc
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hL)
    cases hRound with | seq hCall hTail =>
    cases hCall with | @call _ _ next _ _ _ _ cost hArgs hCode hDep hRun =>
    rw [hBlock,Option.some.injEq] at hCode
    cases hCode
    obtain ⟨live,hTrack,hThis,hFrame⟩ := hNext start next cost known hKeep hStable
      (by simpa [Expr.val] using hRun)
    cases hTail with | seq hShift hTail =>
    cases hShift with | set hShift =>
    cases hTail with | seq hDec hIdx =>
    cases hDec with | set hDec =>
    cases hIdx with | set hIdx =>
    obtain ⟨ready,hTail,hRemaining,hInv'⟩ := ih hNext live n rfl (hKeep.trans hTrack.keeps)
      (by simp [Expr.val,Op.eval,hLeft]) (by simp [Function.update_of_ne,hW]) hFrame
    refine ⟨ready,.whileTrue hs hc (by trivial)
      (.seq (.call (σ' := next) hArgs (by simp [OracleNativeExpressionReads]) hBlock hDep ?_)
        (.seq (.set hShift (by trivial)) (.seq (.set hDec (by trivial)) (.set hIdx (by trivial)))))
      hTail,?_,hInv'⟩
    · simpa [Expr.val] using hTrack
    · intro i hi hI
      by_cases hSmall : i < width
      · exact hTail.keeps (hThis i hi hSmall)
      · have hRest : i-width < (n : ℤ)*width := by
          push_cast at hI
          rw [add_mul,one_mul] at hI
          omega
        have hCell := hRemaining (i-width) (by omega) hRest
        have hBase : start.loc 1+width+(i-width) = start.loc 1+i := by omega
        simpa [Expr.val,Op.eval,hW,hBase] using hCell
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

/-- The actual route and channel passes compose directly, leaving only
the private operand input producer at their common call site. -/
theorem oracleLightSelectorLowPrivateRoutedChannel_fromInput_initialized
    {lim : Limits} {P : Program}
    {d t pRoute pLayer pChannel pInput pFill pScatter inputFuel rsrc rdst M stride descriptors src dst powers target : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ} {input : Stmt}
    (hRoute : P[pRoute]? = some (selectorLowPrivateRouteDriverBody pLayer))
    (hLayer : P[pLayer]? = some selectorLowPrivateRouteLayerBody)
    (hChannel : P[pChannel]? = some (selectorLowPrivateChannelBody pInput pFill pScatter))
    (hInput : P[pInput]? = some input)
    (hFill : P[pFill]? = some oracleOneFillBody)
    (hScatter : P[pScatter]? = some selectorLowPrivateScatterBody)
    (hDepth : d+1 < lim.depth)
    (hSrc : rsrc+3^M ≤ lim.space) (hDst : rdst+3^M ≤ lim.space)
    (hSep : Apart rsrc (3^M) rdst (3^M))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (3 : ℤ) ≤ lim.word)
    (hStride : M < stride) (hBound : ((2^M*stride : ℕ) : ℤ) ≤ lim.word) :
    let capacity := 2^M*stride
    let routeBase := (selectorLowPrivateBuffers rsrc rdst M).1
    let args : List ℤ := [↑rsrc,↑rdst,↑M,↑stride,↑descriptors,↑src,↑dst,↑powers,((4^M : ℕ) : ℤ),
      ↑target,↑capacity,((3^M : ℕ) : ℤ)]
    target+capacity ≤ lim.space →
    Apart routeBase (3^M) target capacity →
    Exec lim P d (selectorLowPrivateRoutedChannelBody pRoute pChannel) ⟨frame args,μ⟩ out t →
    (∀ (mem : ℕ → ℤ), (∀ z, Outside rsrc (3^M) z → Outside rdst (3^M) z → mem z = μ z) →
      Meets lim P pInput (d+2) [descriptors,src,dst,powers,M,((4^M : ℕ) : ℤ)] mem inputFuel
        (fun _ after => ∀ q < 3^M, after (routeBase+q) = mem (routeBase+q))) →
    (∀ (mem : ℕ → ℤ) after work live, r ⊆ live →
      (∀ z, Outside rsrc (3^M) z → Outside rdst (3^M) z → mem z = μ z) →
      Exec lim P (d+2) input ⟨frame [descriptors,src,dst,powers,M,((4^M : ℕ) : ℤ)],mem⟩ after work →
      ∃ ready, OracleNativeInitializedExec lim P (d+2) input
        ⟨frame [descriptors,src,dst,powers,M,((4^M : ℕ) : ℤ)],mem⟩ after work live ready ∧
        OracleWalshInitializedRange ready (after.loc 0) ((3 : ℤ)^M)) →
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowPrivateRoutedChannelBody pRoute pChannel)
      ⟨frame args,μ⟩ out t r ready ∧ OracleWalshInitializedRange ready target capacity := by
  intro capacity routeBase args hTarget hApart hRun hSpec hInputTrack
  refine oracleLightSelectorLowPrivateRoutedChannel_initialized hRoute hLayer hChannel hDepth
    hSrc hDst hSep hSpace hSmall hStride hBound hRun ?_
  intro mem after work live hKeep hRoutes hValues hFrame hExec
  refine oracleLightSelectorLowPrivateChannel_initialized hInput hFill hScatter hSpace
    hTarget hApart hRoutes ?_ (hSpec mem hFrame) (fun mid time => hInputTrack mem mid time live hKeep hFrame) hExec
  intro q hq
  rw [hValues ⟨q,hq⟩]
  refine ⟨by positivity,?_⟩
  exact_mod_cast (selectorLowPrivateRouteOffset_lt hStride (selectorLowPrivateLabelsAt M ⟨q,hq⟩))

/-- Initialize all eleven fields loaded by one outer root block. -/
theorem oracleLightSelectorLowOuterContextRow_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ}
    (h : Exec lim P d selectorLowOuterContextRowBody a b t) :
    ∃ ready, OracleNativeInitializedExec lim P d selectorLowOuterContextRowBody a b t r ready ∧
      OracleWalshInitializedRange ready (a.loc 0) 11 := by
  obtain ⟨ready,hTrack,hSpan⟩ := oracleLightStoreRegisterList_initialized
    (r := r) (offset := 0) ((List.range 11).map (·+1)) h
  exact ⟨ready,hTrack,by simpa using hSpan⟩

private def outerContextArgs : List Expr :=
  [v 0 +' k 11 *' v 14,v 2,v 3,v 4,v 5,v 6 +' v 7 *' v 14,v 8,v 9,v 10,v 11,v 12,v 13]

/-- The actual context producer writes every row used by the root sweep. -/
theorem oracleLightSelectorLowOuterContext_initialized
    {lim : Limits} {P : Program} {d t pRow : ℕ} {a b : State} {r : Set ℤ}
    (hRow : P[pRow]? = some selectorLowOuterContextRowBody)
    (h : Exec lim P d (selectorLowOuterContextBody pRow) a b t) :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowOuterContextBody pRow) a b t r ready ∧
      OracleWalshInitializedRange ready (a.loc 0) (a.loc 1*11) := by
  unfold selectorLowOuterContextBody at h ⊢
  cases h with | seq hFor hRet =>
  cases hRet with | set hRet =>
  let want : ℤ → Set ℤ := fun i => {x | ∃ j : ℤ, 0 ≤ j ∧ j < 11 ∧ x = a.loc 0+i*11+j}
  have hFor' : Exec lim P d (.for 14 (v 1) (.call pRow outerContextArgs 15)) a _ _ := hFor
  obtain ⟨ready,hTrack,hRows⟩ := oracleTrackedCallFor_initialized (by decide) (by decide) (by decide)
    want hRow hFor' (ready := r) (by
      intro before after live work hLoc _ _ _ hRun
      have h0 := hLoc 0 (by decide) (by decide)
      obtain ⟨final,hTracked,hWritten⟩ := oracleLightSelectorLowOuterContextRow_initialized hRun
      refine ⟨?_,final,hTracked,?_⟩
      · simp [outerContextArgs,OracleNativeExpressionReads]
      · rintro x ⟨j,hJ,hLt,rfl⟩
        simpa [outerContextArgs,frame,Expr.val,Op.eval,h0,mul_comm] using hWritten j hJ hLt)
  refine ⟨ready,.seq hTrack (.set hRet trivial),oracleLightDenseSpan_of_rows (by decide : (0 : ℤ) < 11) ?_⟩
  intro i hi hI j hj hJ
  exact hRows i hi hI ⟨j,hj,hJ,rfl⟩

/-- The initialized outer-context table contains exactly the descriptor
rows consumed by the root sweep, with the surrounding memory preserved. -/
theorem oracleLightSelectorLowOuterContext_exact_initialized
    {lim : Limits} {P : Program}
    {d t entry pRow base count rsrc rdst dim stride descriptor step src dst powers : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (he : P[entry]? = some (selectorLowOuterContextBody pRow))
    (hRow : P[pRow]? = some selectorLowOuterContextRowBody)
    (hDepth : d < lim.depth)
    (hDst : base+11*count ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSmall : (11 : ℤ) ≤ lim.word) (hCount : (count : ℤ) ≤ lim.word)
    (hWords : ∀ j < count, ∀ w ∈
      selectorLowOuterContextWords rsrc rdst dim stride (descriptor+step*j) src dst powers,
      |w| ≤ lim.word) :
    let args : List ℤ := [↑base,↑count,↑rsrc,↑rdst,↑dim,↑stride,↑descriptor,↑step,↑src,↑dst,↑powers,
      ((4^dim : ℕ) : ℤ),((2^dim*stride : ℕ) : ℤ),((3^dim : ℕ) : ℤ)]
    Exec lim P d (selectorLowOuterContextBody pRow) ⟨frame args,μ⟩ out t →
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowOuterContextBody pRow)
      ⟨frame args,μ⟩ out t r ready ∧ OracleWalshInitializedRange ready base ((11*count : ℕ) : ℤ) ∧
      (∀ j < count, Seg out.mem (base+11*j)
        (selectorLowOuterContextWords rsrc rdst dim stride (descriptor+step*j) src dst powers)) ∧
      SameOutside μ out.mem base (11*count) := by
  intro args h
  obtain ⟨ready,hTrack,hSpan⟩ := oracleLightSelectorLowOuterContext_initialized (r := r) hRow h
  obtain ⟨body,hBody,reference,_,hRef,_,hPost⟩ :=
    selectorLowOuterContext_meets (μ := μ) he hRow hDepth hDst hSpace hSmall hCount hWords
  rw [he,Option.some.injEq] at hBody
  subst body
  have hEq : out = reference := (oracleNativeExec_unique h hRef).1
  subst reference
  exact ⟨ready,hTrack,by simpa [args,frame,Nat.cast_mul,mul_comm] using hSpan,hPost⟩

end APSPResearch

end

/-! ### merged from `SelectorLowCroppedPanelPipeline` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Polynomial APSP.PriceCertificate

set_option maxHeartbeats 900000 in
/-- Build the grouped stored panel from the actual rare-capped Cartesian
operand and channel roots. Only the physical digit and native table
reader contracts remain at the row interface. -/
theorem selectorLowBuiltCroppedGroupedPanel_meets {lim : Limits} {P : Program}
    {d entry pContext pRow pBatch pJobs pJob context base stride jobs dst inner cols M k pInput ctx
      pWords pCrop pNative pCaps pCap pCount wordsFr powers bits ranks srcN srcO scatterCtx dstN dstO
      weightPowers readerCtx rankBits maskLevels regionsCount capRows : ℕ} {μ : ℕ → ℤ} {Region : Type*}
    (right : Bool) (raw : AlignedRawHalf M k → ℤ) (opposite : Fin M → Fin 3)
    (run : ℤ) (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (band : WalshBandTransform ℤ M k) (QN QO : WalshBandBlock M k)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k)))
    (capN capO : Region → ℕ) (index : Fin regionsCount ≃ ↥regions)
    (mask : Fin regionsCount → ℕ)
    (hRaw : raw = selectorLowCroppedAlignedRaw right run good Γ Ξ band QN QO regions sites capN capO)
    (rootCode : SelectorLowPackedRootCode P) (jobCode : SelectorLowCanonicalJobCode P)
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside] (cap : ℕ)
    (group : LowWindowMixedGroup inside)
    (coordinate : Fin inner ≃ LowWindowCoordinate {u // inside u} cap)
    (scratch : ℕ) (degree : Fin cols → ℕ) (channel : Fin cols → Finset (LowRunSite M))
    (keep : ℕ → Prop)
    (L : SelectorLowPackedRootLayout lim M k context base stride
      (selectorLowGeneratedContextKeep keep context (4^k*3^k)) raw opposite)
    (A : SelectorLowCanonicalJobArena lim k
      (selectorLowCanonicalBatchKeep (selectorLowGeneratedContextKeep keep context (4^k*3^k))
        base ((4^k*3^k)*(2^M*stride)) dst (inner*cols)))
    (he : P[entry]? = some (selectorLowContextCanonicalBatchBody pContext pBatch))
    (hContext : P[pContext]? = some (selectorLowOuterContextBody pRow))
    (hContextRow : P[pRow]? = some selectorLowOuterContextRowBody)
    (hBatch : P[pBatch]? = some (selectorLowSharedRootsBatchBody rootCode.bins pJobs))
    (hContextKeep : ∀ i, keep i → Outside context (11*(4^k*3^k)) i)
    (hContextDst : Apart context (11*(4^k*3^k)) dst (inner*cols))
    (hDescriptor : ∀ a < 4^k*3^k, L.descriptors a = a)
    (inputCode : SelectorLowCartesianInputCode P pInput)
    (fuel : ℕ → ℕ)
    (hSharedInput : P[rootCode.input]? = some (selectorLowCartesianSharedInputBody pInput))
    (hSrc : L.src+4^M ≤ L.fr) (hDst : L.dst+4^M ≤ L.fr) (hPow : L.powers+M ≤ L.fr)
    (hRoute : (selectorLowPrivateBuffers L.rsrc L.rdst M).1+3^M ≤ L.fr)
    (hFr : L.fr ≤ lim.space)
    (hSep : Apart L.src (4^M) L.dst (4^M))
    (hSP : Apart L.src (4^M) L.powers M) (hDP : Apart L.dst (4^M) L.powers M)
    (hRS : Apart (selectorLowPrivateBuffers L.rsrc L.rdst M).1 (3^M) L.src (4^M))
    (hRD : Apart (selectorLowPrivateBuffers L.rsrc L.rdst M).1 (3^M) L.dst (4^M))
    (hRP : Apart (selectorLowPrivateBuffers L.rsrc L.rdst M).1 (3^M) L.powers M)
    (hCtx : ctx+18 = L.src) (hCtxKeep : ∀ j < 18, keep (ctx+j))
    (hCtxDst : Outside L.dst (4^M) ctx) (hCtxWord : |μ ctx| ≤ lim.word)
    (hFuel : ∀ a < 4^k*3^k, fuel a+165 ≤ L.fuel a)
    (hCropCharge : ∀ a < 4^k*3^k,
      selectorLowCartesianOperandTime M k a rankBits bits maskLevels+
        selectorLowRegionalCapsTime regionsCount (M+k)+90 ≤ fuel a)
    (hCropEntry : P[inputCode.operand]? = some (selectorLowCartesianOperandBody pWords pCrop))
    (hCropCode : P[pCrop]? = some (selectorLowRegionalCroppedOperandBody pCaps pNative))
    (hCaps : P[pCaps]? = some (selectorLowRegionalCapsBody pCap))
    (hCap : P[pCap]? = some (walshRegionalCapBody pCount))
    (hCount : P[pCount]? = some walshRegionalCountBody)
    (hFortyFour : (44 : ℤ) ≤ lim.word)
    (hNRoom : dstN+(M+k) ≤ lim.space) (hORoom : dstO+(M+k) ≤ lim.space)
    (hCapRows : capRows+3*regionsCount ≤ L.fr) (hCropCtx : readerCtx+45 ≤ L.fr)
    (hCountField : μ (readerCtx+43) = (regionsCount : ℤ))
    (hRowsField : μ (readerCtx+44) = (capRows : ℤ))
    (hMask : ∀ r, mask r+(M+k) ≤ L.fr)
    (hMasks : ∀ (r : Fin regionsCount) (j : Fin (M+k)),
      μ (mask r+j.val) = walshLocatorBitWord (decide (j ∈ sites (index r).val)))
    (hRowData : ∀ r : Fin regionsCount, Seg μ (capRows+3*r.val)
      [mask r,capN (index r).val,capO (index r).val])
    (hCapN : ∀ r : Fin regionsCount, (capN (index r).val : ℤ) ≤ lim.word)
    (hCapO : ∀ r : Fin regionsCount, (capO (index r).val : ℤ) ≤ lim.word)
    (hCropKeep : ∀ x, (readerCtx+43 ≤ x ∧ x < readerCtx+45) ∨
      (capRows ≤ x ∧ x < capRows+3*regionsCount) ∨
      (∃ r : Fin regionsCount, mask r ≤ x ∧ x < mask r+(M+k)) → keep x ∧ x ≠ ctx)
    (hScratch : ∀ z < L.fr, z < wordsFr ∧ Outside ranks 2 z ∧ Outside srcN (M+k) z ∧
      Outside srcO (M+k) z ∧ Outside dstN (M+k) z ∧ Outside dstO (M+k) z)
    (hTail : (List.range 17).map (fun j => μ (ctx+1+j)) =
      ([((selectorLowWordRank 3 M opposite).val : ℤ),((4^k : ℕ) : ℤ),((3^k : ℕ) : ℤ),wordsFr,
        powers,bits,ranks,srcN,srcO,M+k,scatterCtx,dstN,dstO,
        walshLocatorBitWord right,run,weightPowers,readerCtx] : List ℤ))
    (hInputRows : ∀ a < 4^k*3^k, ∀ (i : Fin (4^M)) mem,
      (∀ x, keep x → x ≠ ctx → mem x = μ x) →
      let w := lowRunJoinOuter ((selectorLowWordRank 4 M).symm i,opposite)
        (selectorLowSharedOuterWordAt k a)
      let n := w.1 ∘ (binaryLocatorIndex M k QN).symm
      let o := w.2 ∘ (binaryLocatorIndex M k QO).symm
      Meets lim P pWords (d+11)
        [a,i.val,(selectorLowWordRank 3 M opposite).val,((4^k : ℕ) : ℤ),((3^k : ℕ) : ℤ),wordsFr,
          powers,bits,ranks,srcN,srcO,M+k,scatterCtx] mem
        (selectorLowCartesianPackTime k a bits+
          selectorLowCartesianUnpackScatterTime (M+k) rankBits bits+80)
        (fun _ out =>
          (∀ j : Fin (M+k), out (dstN+j.val) = ((n j).val : ℤ)) ∧
          (∀ j : Fin (M+k), out (dstO+j.val) = ((o j).val : ℤ)) ∧
          ∀ z < wordsFr, Outside ranks 2 z → Outside srcN (M+k) z → Outside srcO (M+k) z →
            Outside dstN (M+k) z → Outside dstO (M+k) z → out z = mem z))
    (hNativeRead : ∀ a < 4^k*3^k, ∀ (i : Fin (4^M)) mem,
      (∀ x, keep x → x ≠ ctx → mem x = μ x) →
      let w := lowRunJoinOuter ((selectorLowWordRank 4 M).symm i,opposite)
        (selectorLowSharedOuterWordAt k a)
      let n := w.1 ∘ (binaryLocatorIndex M k QN).symm
      let o := w.2 ∘ (binaryLocatorIndex M k QO).symm
      ∀ mid, (∀ j : Fin (M+k), mid (dstN+j.val) = ((n j).val : ℤ)) →
        (∀ j : Fin (M+k), mid (dstO+j.val) = ((o j).val : ℤ)) → Kept mem mid L.fr →
        Meets lim P pNative (d+12)
          [dstN,dstO,((M+k : ℕ) : ℤ),walshLocatorBitWord right,run,weightPowers,readerCtx]
          mid (walshConcreteLocatorWeightedTime M k maskLevels bits)
          (fun ret out => ret = walshGlobalOperand right good Γ Ξ band run n o ∧ Kept mid out L.fr))
    (hJobs : P[pJobs]? = some (selectorLowOuterBlocksBody pJob))
    (hJob : P[pJob]? = some (selectorLowSharedRootJobBody jobCode.derived))
    (hDepth : d+13 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (19 : ℤ) ≤ lim.word)
    (hJobsFit : jobs+19*(inner*cols) ≤ lim.space) (hDstJobs : dst+(inner*cols) ≤ lim.space)
    (hRoot : base+(4^k*3^k)*(2^M*stride) ≤ lim.space)
    (hRootDst : Apart base ((4^k*3^k)*(2^M*stride)) dst (inner*cols))
    (hKeepDst : ∀ j < (inner*cols), ¬ keep (dst+j))
    : let request := fun i : Fin (inner*cols) =>
      selectorLowGroupedStoredRequest inside cap group coordinate
        (scratch+4*(k+k)*i.val) degree channel i
    (∀ i, lowRunPrivateOpposite right (request i).channel = opposite) →
    (∀ i, (request i).degree < stride) →
    (∀ i, (request i).terms ≤ A.capacity) →
    (∀ i, (request i).SumFits lim right raw) →
    (∀ i, (request i).src+4*(k+k) ≤ lim.space) →
    (∀ i, Apart (request i).src (4*(k+k)) A.flags (4*(k+k))) →
    (∀ i, ∀ j < 4*(k+k), keep ((request i).src+j)) →
    (∀ i : Fin (inner*cols), ∀ j < 19, keep (jobs+19*i.val+j)) →
    (∀ i, ∀ j : Fin (k+k), Seg μ ((request i).src+4*j.val)
      (selectorLowCoordinateFourBits (selectorLowCoordinateWindowSource (request i).inside
        (request i).cap (request i).group (request i).slot (SelectorLowCanonicalJobSpec.order j)))) →
    (∀ i : Fin (inner*cols), Seg μ (jobs+19*i.val) (A.args (request i) right base stride)) →
    Meets lim P entry d
      [context,base,((4^k*3^k : ℕ) : ℤ),((2^M*stride : ℕ) : ℤ),jobs,dst,(inner*cols),
        L.rsrc,L.rdst,M,stride,0,1,L.src,L.dst,L.powers,((4^M : ℕ) : ℤ),((3^M : ℕ) : ℤ)] μ
      (115*(4^k*3^k)+(L.time+((155*(k+k)+55)*(∑ i : Fin (inner*cols), (request i).terms)+
        (inner*cols)*(1220*(k+k)+805)+5)+40)+80)
      (fun _ out => (∀ (i : Fin inner) (j : Fin cols), out (dst+(i.val*cols+j.val)) =
          selectorLowGroupedDegreeStored inside cap coordinate group
            (fun col => lowRunChannelRoot right raw (channel col)) degree i j) ∧
        SelectorLowSharedRootsLoaded right raw opposite base stride out ∧
        ∀ z, keep z → out z = μ z) := by
  subst raw
  refine selectorLowBuiltCartesianGroupedPanel_meets right _ opposite rootCode jobCode inside cap group
    coordinate scratch degree channel keep L A he hContext hContextRow hBatch hContextKeep hContextDst
    hDescriptor inputCode fuel hSharedInput hSrc hDst hPow hRoute hFr hSep hSP hDP hRS hRD hRP hCtx hCtxKeep
    hCtxDst hCtxWord hFuel ?_ hJobs hJob (by omega) hSpace hSmall hJobsFit hDstJobs hRoot hRootDst hKeepDst
  intro a ha i hi mem hm
  let ii : Fin (4^M) := ⟨i,hi⟩
  have hPreserve (x : ℕ) (hx : (readerCtx+43 ≤ x ∧ x < readerCtx+45) ∨
      (capRows ≤ x ∧ x < capRows+3*regionsCount) ∨
      (∃ r : Fin regionsCount, mask r ≤ x ∧ x < mask r+(M+k))) : mem x = μ x :=
    hm x (hCropKeep x hx).1 (hCropKeep x hx).2
  have hFC := (hPreserve (readerCtx+43) (Or.inl ⟨by omega,by omega⟩)).trans hCountField
  have hFR := (hPreserve (readerCtx+44) (Or.inl ⟨by omega,by omega⟩)).trans hRowsField
  have hMaskMem (r : Fin regionsCount) (j : Fin (M+k)) :
      mem (mask r+j.val) = walshLocatorBitWord (decide (j ∈ sites (index r).val)) :=
    (hPreserve _ (Or.inr (Or.inr ⟨r,Nat.le_add_right ..,Nat.add_lt_add_left j.isLt _⟩))).trans (hMasks r j)
  have hRowsMem (r : Fin regionsCount) :
      Seg mem (capRows+3*r.val) [mask r,capN (index r).val,capO (index r).val] := by
    apply (hRowData r).congr
    intro j hj
    have hj' : j < 3 := hj
    have hr := r.isLt
    exact hPreserve _ (Or.inr (Or.inl ⟨by omega,by omega⟩))
  exact (selectorLowCroppedCartesianOperand_meets (d := d+10) ii opposite QN QO right run good Γ Ξ band
    regions sites capN capO index mask hCropCode hCaps hCap hCount hFr hSpace hFortyFour hNRoom hORoom
    hCapRows hCropCtx hFC hFR hMask hMaskMem hRowsMem hCapN hCapO hCropEntry (by omega)
    hScratch hTail (hInputRows a ha ii mem hm) (hNativeRead a ha ii mem hm)).mono
      (hCropCharge a ha) (fun _ _ h => h)

/-- Execute the grouped root/panel producer, then zero-pad and pack its
row-major result for the fixed rectangular tile reader. -/
def selectorLowCroppedPanelBuildPackBody (pPopulate pPadPack : ℕ) : Stmt :=
  .call pPopulate [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,v 15,
    v 16,v 17] 29 ;;
  .call pPadPack [v 18,v 19,v 20,v 21,v 22,v 5,v 23,v 24,v 25,v 26,v 27,v 28] 0

theorem selectorLowCroppedPanelBuildPack_meets {lim : Limits} {P : Program}
    {d entry pPopulate pPadPack jobs populationFuel context base stride rsrc rdst srcPrivate dstPrivate powers pPad pPadRow pCopy pFill pPack pGenerate pStage pRow pMapCopy pPackTile
      a b n compact padded table dst M k inner cols : ℕ} {μ : ℕ → ℤ}
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside] (cap : ℕ)
    (group : LowWindowMixedGroup inside)
    (coordinate : Fin inner ≃ LowWindowCoordinate {u // inside u} cap)
    (degree : Fin cols → ℕ) (channel : Fin cols → Finset (LowRunSite M))
    (right : Bool) (raw : AlignedRawHalf M k → ℤ)
    (keep : ℕ → Prop)
    (he : P[entry]? = some (selectorLowCroppedPanelBuildPackBody pPopulate pPadPack))
    (hPadPack : P[pPadPack]? = some (selectorLowGroupedStoredPadPackBody pPad pPack))
    (hPad : P[pPad]? = some (selectorLowGroupedStoredPadBody pPadRow))
    (hPadRow : P[pPadRow]? = some (selectorLowGroupedStoredPadRowBody pCopy pFill))
    (hCopy : P[pCopy]? = some copyBody) (hFill : P[pFill]? = some fillBody)
    (hPack : P[pPack]? = some (selectorGenerateAndPackTensorOperandBody pGenerate pPackTile))
    (hGenerate : P[pGenerate]? = some (selectorTensorMapGenerateBody pStage))
    (hStage : P[pStage]? = some (selectorTensorMapStageBody pRow))
    (hRow : P[pRow]? = some (selectorTensorMapRowBody pMapCopy))
    (hMapCopy : P[pMapCopy]? = some selectorTensorMapCopyBody)
    (hPackTile : P[pPackTile]? = some selectorPackTileOperandBody)
    (ha : 0 < a) (hb : 0 < b) (hN : (n : ℤ) ≤ lim.word)
    (hA : (a : ℤ) ≤ lim.word) (hB : (b : ℤ) ≤ lim.word) (hMul : ((a*b : ℕ) : ℤ) ≤ lim.word)
    (hInner : inner ≤ a^n) (hCols : cols ≤ b^n)
    (hTable : table+(a*b)^n ≤ lim.space) (hCompact : compact+inner*cols ≤ lim.space)
    (hSrc : padded+(a*b)^n ≤ lim.space) (hDst : dst+(a*b)^n ≤ lim.space)
    (hCompactSep : Apart compact (inner*cols) padded ((a*b)^n))
    (hSrcMap : Apart padded ((a*b)^n) table ((a*b)^n))
    (hDstMap : Apart dst ((a*b)^n) table ((a*b)^n))
    (hDstSrc : Apart dst ((a*b)^n) padded ((a*b)^n))
    (hValueFit : ∀ (i : Fin inner) (j : Fin cols),
      |selectorLowGroupedDegreeStored inside cap coordinate group
        (fun col => lowRunChannelRoot right raw (channel col)) degree i j| ≤ lim.word)
    (hKeep : ∀ z, keep z → Outside padded ((a*b)^n) z ∧
      Outside table ((a*b)^n) z ∧ Outside dst ((a*b)^n) z)
    (hPopulation : Meets lim P pPopulate (d+1)
      [context,base,((4^k*3^k : ℕ) : ℤ),((2^M*stride : ℕ) : ℤ),jobs,compact,inner*cols,
        rsrc,rdst,M,stride,0,1,srcPrivate,dstPrivate,powers,((4^M : ℕ) : ℤ),((3^M : ℕ) : ℤ)] μ populationFuel
      (fun _ out =>
        (∀ (i : Fin inner) (j : Fin cols), out (compact+(i.val*cols+j.val)) =
          selectorLowGroupedDegreeStored inside cap coordinate group
            (fun col => lowRunChannelRoot right raw (channel col)) degree i j) ∧
        ∀ z, keep z → out z = μ z))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hDepth : d+5 < lim.depth) :
    Meets lim P entry d
      [context,base,((4^k*3^k : ℕ) : ℤ),((2^M*stride : ℕ) : ℤ),jobs,compact,inner*cols,
        rsrc,rdst,M,stride,0,1,srcPrivate,dstPrivate,powers,((4^M : ℕ) : ℤ),((3^M : ℕ) : ℤ),
        n,a,b,a^n,b^n,inner,cols,padded,table,(a*b)^n,dst] μ
      (populationFuel+selectorLowGroupedStoredPadTime (a^n) (b^n)+
        selectorTensorMapGenerateTime a b n+45*((a*b)^n)+230) (fun _ out =>
        (∀ word : Fin n → Fin (a*b), out (dst+(finFunctionFinEquiv word).val) =
          match selectorLowPrefixLive (live := inner)
              (finFunctionFinEquiv (fun s => (finProdFinEquiv.symm (word s)).1)),
            selectorLowPrefixLive (live := cols)
              (finFunctionFinEquiv (fun s => (finProdFinEquiv.symm (word s)).2)) with
          | some r, some c => selectorLowGroupedDegreeStored inside cap coordinate group
              (fun col => lowRunChannelRoot right raw (channel col)) degree r c
          | _, _ => 0) ∧
        ∀ z, keep z → out z = μ z) := by
  have hOne : 1 ≤ lim.word := by
    exact (by exact_mod_cast (show 1 ≤ lim.space from
      (Nat.one_le_pow n _ (Nat.mul_pos ha hb)).trans (by omega)) : (1 : ℤ) ≤ lim.space).trans hSpace
  apply Meets.of_body he
  unfold selectorLowCroppedPanelBuildPackBody
  light_call hPopulation with ret mem hPost
  obtain ⟨hLive,hFrame⟩ := hPost
  have hWord (j : ℕ) (hj : j < inner*cols) : |mem (compact+j)| ≤ lim.word := by
    let p := (finProdFinEquiv : Fin inner × Fin cols ≃ Fin (inner*cols)).symm ⟨j,hj⟩
    have hRank : p.1.val*cols+p.2.val = j := by
      have heq := congrArg Fin.val ((finProdFinEquiv : Fin inner × Fin cols ≃
        Fin (inner*cols)).apply_symm_apply ⟨j,hj⟩)
      change p.2.val+cols*p.1.val = j at heq
      simpa only [Nat.mul_comm cols p.1.val,Nat.add_comm p.2.val] using heq
    rw [← hRank,hLive p.1 p.2]
    exact hValueFit p.1 p.2
  have hRun := selectorLowGroupedStoredPadPack_meets (d := d+1) (μ := mem)
    inside cap group coordinate degree channel right raw hPadPack hPad hPadRow hCopy hFill
    hPack hGenerate hStage hRow hMapCopy hPackTile ha hb hN hA hB hMul hInner hCols
    hTable hCompact hSrc hDst hCompactSep hSrcMap hDstMap hDstSrc hLive hWord hSpace (by omega)
  refine Ends.callTo hRun ?_ (by light_side) (by omega) (by light_time)
  intro _ out ⟨hPacked,hPackFrame⟩
  refine ⟨hPacked,fun z hz => ?_⟩
  obtain ⟨hp,ht,hd⟩ := hKeep z hz
  exact (hPackFrame z hp ht hd).trans (hFrame z hz)

/-- The exact cropped input charge can populate the root producer's
per-row fuel using the same quadratic logarithmic budget class. -/
theorem selectorLowCroppedCartesianOperandTime_le
    {n M k a rankBits bits maskLevels regions rankScale bitScale maskScale regionScale : ℕ}
    (ha : a < 4^k*3^k)
    (hM : M ≤ 3*(Nat.log 2 n+1)) (hk : k ≤ 3*(Nat.log 2 n+1))
    (hRankBits : rankBits ≤ rankScale*(Nat.log 2 n+1))
    (hBits : bits ≤ bitScale*(Nat.log 2 n+1))
    (hMask : maskLevels ≤ maskScale*(Nat.log 2 n+1))
    (hRegions : regions ≤ regionScale*(Nat.log 2 n+1)) :
    selectorLowCartesianOperandTime M k a rankBits bits maskLevels+
      selectorLowRegionalCapsTime regions (M+k)+90 ≤
      (13893+516*rankScale+593*bitScale+140*maskScale+875*regionScale)*(Nat.log 2 n+1)^2 := by
  let L := Nat.log 2 n+1
  have hBase := selectorLowCartesianOperandTime_le ha hM hk hRankBits hBits hMask
  have hCap := selectorLowRegionalCrop_time_le (regions := regions) (len := M+k) (readTick := 0)
    (L := L) (rScale := regionScale) (lenScale := 6) (readScale := 0)
    (by dsimp [L]; omega) hRegions (by dsimp [L]; omega) (by simp)
  have hCap' : selectorLowRegionalCapsTime regions (M+k)+90 ≤ (875*regionScale+120)*L^2 := by
    simpa only [selectorLowRegionalCroppedOperandTime, Nat.add_zero, Nat.zero_mul, Nat.reduceMul,
      Nat.reduceAdd, Nat.mul_comm regionScale 875] using hCap
  change selectorLowCartesianOperandTime M k a rankBits bits maskLevels+
      selectorLowRegionalCapsTime regions (M+k)+90 ≤
      (13893+516*rankScale+593*bitScale+140*maskScale+875*regionScale)*L^2
  change selectorLowCartesianOperandTime M k a rankBits bits maskLevels ≤
    (13773+516*rankScale+593*bitScale+140*maskScale)*L^2 at hBase
  calc
    _ ≤ (13773+516*rankScale+593*bitScale+140*maskScale)*L^2+(875*regionScale+120)*L^2 := by omega
    _ = _ := by ring

end APSPResearch

end

/-! ### merged from `SelectorLowGroupedStoredBuildPack` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Populate the canonical compact coefficient jobs, then produce the
padded tensor operand. -/
def selectorLowGroupedStoredBuildPackBody (pPopulate pPadPack : ℕ) : Stmt :=
  .call pPopulate [v 0,v 1,v 2 *' v 3,k 1,k 0] 13 ;;
  .call pPadPack [v 4,v 5,v 6,v 7,v 8,v 1,v 2,v 3,v 9,v 10,v 11,v 12] 0

theorem selectorLowGroupedStoredBuildPack_meets {lim : Limits} {P : Program}
    {d entry pPopulate pPadPack jobs populationFuel pPad pPadRow pCopy pFill pPack pGenerate pStage pRow pMapCopy pPackTile
      a b n compact padded table dst M k inner cols : ℕ} {μ : ℕ → ℤ}
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside] (cap : ℕ)
    (group : LowWindowMixedGroup inside)
    (coordinate : Fin inner ≃ LowWindowCoordinate {u // inside u} cap)
    (degree : Fin cols → ℕ) (channel : Fin cols → Finset (LowRunSite M))
    (right : Bool) (raw : AlignedRawHalf M k → ℤ)
    (keep : ℕ → Prop)
    (he : P[entry]? = some (selectorLowGroupedStoredBuildPackBody pPopulate pPadPack))
    (hPadPack : P[pPadPack]? = some (selectorLowGroupedStoredPadPackBody pPad pPack))
    (hPad : P[pPad]? = some (selectorLowGroupedStoredPadBody pPadRow))
    (hPadRow : P[pPadRow]? = some (selectorLowGroupedStoredPadRowBody pCopy pFill))
    (hCopy : P[pCopy]? = some copyBody) (hFill : P[pFill]? = some fillBody)
    (hPack : P[pPack]? = some (selectorGenerateAndPackTensorOperandBody pGenerate pPackTile))
    (hGenerate : P[pGenerate]? = some (selectorTensorMapGenerateBody pStage))
    (hStage : P[pStage]? = some (selectorTensorMapStageBody pRow))
    (hRow : P[pRow]? = some (selectorTensorMapRowBody pMapCopy))
    (hMapCopy : P[pMapCopy]? = some selectorTensorMapCopyBody)
    (hPackTile : P[pPackTile]? = some selectorPackTileOperandBody)
    (ha : 0 < a) (hb : 0 < b) (hN : (n : ℤ) ≤ lim.word)
    (hA : (a : ℤ) ≤ lim.word) (hB : (b : ℤ) ≤ lim.word) (hMul : ((a*b : ℕ) : ℤ) ≤ lim.word)
    (hInner : inner ≤ a^n) (hCols : cols ≤ b^n)
    (hTable : table+(a*b)^n ≤ lim.space) (hCompact : compact+inner*cols ≤ lim.space)
    (hSrc : padded+(a*b)^n ≤ lim.space) (hDst : dst+(a*b)^n ≤ lim.space)
    (hCompactSep : Apart compact (inner*cols) padded ((a*b)^n))
    (hSrcMap : Apart padded ((a*b)^n) table ((a*b)^n))
    (hDstMap : Apart dst ((a*b)^n) table ((a*b)^n))
    (hDstSrc : Apart dst ((a*b)^n) padded ((a*b)^n))
    (hValueFit : ∀ (i : Fin inner) (j : Fin cols),
      |selectorLowGroupedDegreeStored inside cap coordinate group
        (fun col => lowRunChannelRoot right raw (channel col)) degree i j| ≤ lim.word)
    (hKeep : ∀ z, keep z → Outside padded ((a*b)^n) z ∧
      Outside table ((a*b)^n) z ∧ Outside dst ((a*b)^n) z)
    (hPopulation : Meets lim P pPopulate (d+1) [jobs,compact,inner*cols,1,0] μ populationFuel
      (fun _ out =>
        (∀ (i : Fin inner) (j : Fin cols), out (compact+(i.val*cols+j.val)) =
          selectorLowGroupedDegreeStored inside cap coordinate group
            (fun col => lowRunChannelRoot right raw (channel col)) degree i j) ∧
        ∀ z, keep z → out z = μ z))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hDepth : d+5 < lim.depth) :
    Meets lim P entry d [jobs,compact,inner,cols,n,a,b,a^n,b^n,padded,table,(a*b)^n,dst] μ
      (populationFuel+selectorLowGroupedStoredPadTime (a^n) (b^n)+
        selectorTensorMapGenerateTime a b n+45*((a*b)^n)+200) (fun _ out =>
        (∀ word : Fin n → Fin (a*b), out (dst+(finFunctionFinEquiv word).val) =
          match selectorLowPrefixLive (live := inner)
              (finFunctionFinEquiv (fun s => (finProdFinEquiv.symm (word s)).1)),
            selectorLowPrefixLive (live := cols)
              (finFunctionFinEquiv (fun s => (finProdFinEquiv.symm (word s)).2)) with
          | some r, some c => selectorLowGroupedDegreeStored inside cap coordinate group
              (fun col => lowRunChannelRoot right raw (channel col)) degree r c
          | _, _ => 0) ∧
        ∀ z, keep z → out z = μ z) := by
  have hProd : (inner : ℤ)*cols ≤ lim.word := by
    exact (by exact_mod_cast (show inner*cols ≤ lim.space by omega) :
      (inner : ℤ)*cols ≤ lim.space).trans hSpace
  have hProd0 : 0 ≤ (inner : ℤ)*cols := by positivity
  have hOne : 1 ≤ lim.word := by
    exact (by exact_mod_cast (show 1 ≤ lim.space from
      (Nat.one_le_pow n _ (Nat.mul_pos ha hb)).trans (by omega)) : (1 : ℤ) ≤ lim.space).trans hSpace
  apply Meets.of_body he
  unfold selectorLowGroupedStoredBuildPackBody
  light_call hPopulation using Nat.cast_mul with ret mem hPost
  obtain ⟨hLive,hFrame⟩ := hPost
  have hWord (j : ℕ) (hj : j < inner*cols) : |mem (compact+j)| ≤ lim.word := by
    let p := (finProdFinEquiv : Fin inner × Fin cols ≃ Fin (inner*cols)).symm ⟨j,hj⟩
    have hRank : p.1.val*cols+p.2.val = j := by
      have heq := congrArg Fin.val ((finProdFinEquiv : Fin inner × Fin cols ≃
        Fin (inner*cols)).apply_symm_apply ⟨j,hj⟩)
      change p.2.val+cols*p.1.val = j at heq
      simpa only [Nat.mul_comm cols p.1.val,Nat.add_comm p.2.val] using heq
    rw [← hRank,hLive p.1 p.2]
    exact hValueFit p.1 p.2
  have hRun := selectorLowGroupedStoredPadPack_meets (d := d+1) (μ := mem)
    inside cap group coordinate degree channel right raw hPadPack hPad hPadRow hCopy hFill
    hPack hGenerate hStage hRow hMapCopy hPackTile ha hb hN hA hB hMul hInner hCols
    hTable hCompact hSrc hDst hCompactSep hSrcMap hDstMap hDstSrc hLive hWord hSpace (by omega)
  refine Ends.callTo hRun ?_ (by light_side) (by omega) (by light_time)
  intro _ out ⟨hPacked,hPackFrame⟩
  refine ⟨hPacked,fun z hz => ?_⟩
  obtain ⟨hp,ht,hd⟩ := hKeep z hz
  exact (hPackFrame z hp ht hd).trans (hFrame z hz)

end APSPResearch

end

-- ported by pkg/scripts/port.py

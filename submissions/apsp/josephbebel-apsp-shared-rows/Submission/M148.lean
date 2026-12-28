module

public import Submission.M109
public import Submission.M125
public meta import Submission.M3
public import Submission.M35
public meta import Submission.M8
set_option autoImplicit true
set_option maxHeartbeats 800000


section

-- proof-shrink (CSE: depth-sharing compression of theorem proofs)
set_option cse true
set_option cse.minSize 8

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink + linreal)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
set_option linreal true


@[expose] public section


/-!
# W7 RAM, stage "back-pointers": mapping batch outputs to original records (`ModSr2BatchOut`)

A batch child writes its solutions as five-word records `(s, i', d, j', l)` (`srSolWords`), with
`s` a slot, `i' < nI`, `j' < nJ` local names. `sr2bOutStmt` rewrites them **in place** into the
original records `(BP[s], OI + i', d, OJ + j', l)` where `BP` is the slot back-pointer array and
`OI = bP·nI`, `OJ = bQ·nJ` are the interval offsets. Cost `O(1)` per record.

`sr2bOut_ends` is the RAM contract; `sr2bRecs_eq_expand` shows the rewritten words are exactly
`(L.filterMap (sr2BatchExpand plan β)).flatMap srSolWords` for a list `L` of batch solutions, so
with `sr2Batch_list` (ModSr2Batch) the concatenated outputs list each original solution once.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Five-word records -/

/-- New record of a batch solution: `[BP[s], i' + OI, d, j' + OJ, l]`. -/
def sr2bRec {S nI nJ w : ℕ} (bp : Fin S → ℕ) (OI OJ : ℕ) (s : SrSol S nI nJ w) : List ℤ :=
  [((bp s.v : ℕ) : ℤ), ((s.i.val + OI : ℕ) : ℤ), (s.d.val : ℤ), ((s.j.val + OJ : ℕ) : ℤ),
    (s.l.val : ℤ)]

lemma sr2b_flatMap5_getD {α : Type*} (f : α → List ℤ) (hf : ∀ x, (f x).length = 5) :
    ∀ (L : List α) (t r : ℕ) (ht : t < L.length), r < 5 →
      (L.flatMap f).getD (5 * t + r) 0 = (f (L[t]'ht)).getD r 0
  | [], t, _, ht, _ => absurd ht (by simp)
  | x :: L, t, r, ht, hr => by
    cases t with
    | zero =>
      simp only [List.flatMap_cons, Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
      rw [List.getD_append _ _ _ _ (by rw [hf]; exact hr)]
    | succ t =>
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      rw [List.getD_append_right _ _ _ _ (by rw [hf]; omega), hf,
        show 5 * (t + 1) + r - 5 = 5 * t + r by omega]
      exact sr2b_flatMap5_getD f hf L t r (by simpa using ht) hr

lemma sr2b_flatMap5_length {α : Type*} (f : α → List ℤ) (hf : ∀ x, (f x).length = 5)
    (L : List α) : (L.flatMap f).length = 5 * L.length := by
  induction L with
  | nil => simp
  | cons x L ih => simp only [List.flatMap_cons, List.length_append, hf, ih, List.length_cons]; ring

/-! ## 2. Memory shape -/

/-- Memory after rewriting the first `j` records: the first `5 j` cells hold the words `W`. -/
def sr2bOutMem (μ : ℕ → ℤ) (base : ℕ) (W : List ℤ) (j : ℕ) : ℕ → ℤ :=
  fun a => if base ≤ a ∧ a < base + 5 * j then W.getD (a - base) 0 else μ a

lemma sr2bOutMem_zero (μ : ℕ → ℤ) (base : ℕ) (W : List ℤ) : sr2bOutMem μ base W 0 = μ := by
  funext a; simp only [sr2bOutMem]; split_ifs with h <;> [omega; rfl]

lemma sr2bOutMem_out {μ : ℕ → ℤ} {base : ℕ} {W : List ℤ} {j a : ℕ}
    (ha : a < base ∨ base + 5 * j ≤ a) : sr2bOutMem μ base W j a = μ a := by
  simp only [sr2bOutMem]; split_ifs with h <;> [omega; rfl]

lemma sr2bOutMem_succ (μ : ℕ → ℤ) (base : ℕ) (W : List ℤ) (j : ℕ)
    (h2 : μ (base + 5 * j + 2) = W.getD (5 * j + 2) 0)
    (h4 : μ (base + 5 * j + 4) = W.getD (5 * j + 4) 0) :
    Function.update (Function.update (Function.update (sr2bOutMem μ base W j) (base + 5 * j)
        (W.getD (5 * j) 0)) (base + 5 * j + 1) (W.getD (5 * j + 1) 0))
        (base + 5 * j + 3) (W.getD (5 * j + 3) 0) = sr2bOutMem μ base W (j + 1) := by
  funext a
  by_cases e3 : a = base + 5 * j + 3
  · subst e3; simp only [Function.update_self, sr2bOutMem]
    rw [if_pos (by omega), show base + 5 * j + 3 - base = 5 * j + 3 by omega]
  rw [Function.update_of_ne e3]
  by_cases e1 : a = base + 5 * j + 1
  · subst e1; simp only [Function.update_self, sr2bOutMem]
    rw [if_pos (by omega), show base + 5 * j + 1 - base = 5 * j + 1 by omega]
  rw [Function.update_of_ne e1]
  by_cases e0 : a = base + 5 * j
  · subst e0; simp only [Function.update_self, sr2bOutMem]
    rw [if_pos (by omega), show base + 5 * j - base = 5 * j by omega]
  rw [Function.update_of_ne e0]
  by_cases e2 : a = base + 5 * j + 2
  · subst e2; simp only [sr2bOutMem]
    rw [if_neg (by omega), if_pos (by omega), show base + 5 * j + 2 - base = 5 * j + 2 by omega, h2]
  by_cases e4 : a = base + 5 * j + 4
  · subst e4; simp only [sr2bOutMem]
    rw [if_neg (by omega), if_pos (by omega), show base + 5 * j + 4 - base = 5 * j + 4 by omega, h4]
  simp only [sr2bOutMem]
  split_ifs with h h' h' <;> first | rfl | omega

/-! ## 3. The in-place rewriting loop -/

/-- Rewrite `n` records at `base` in place. Locals: `rb = base`, `rn = n`, counter `rc`,
`rB = BP`, `rI = OI`, `rJ = OJ`. -/
def sr2bOutStmt (rb rn rc rB rI rJ : ℕ) : Stmt :=
  .set rc (k 0) ;;
  .while (v rc <' v rn)
    (.store (v rb +' k 5 *' v rc) (M (v rB +' M (v rb +' k 5 *' v rc))) ;;
     .store (v rb +' k 5 *' v rc +' k 1) (M (v rb +' k 5 *' v rc +' k 1) +' v rI) ;;
     .store (v rb +' k 5 *' v rc +' k 3) (M (v rb +' k 5 *' v rc +' k 3) +' v rJ) ;;
     .set rc (v rc +' k 1))

/-- **RAM contract of the back-pointer stage.** -/
theorem sr2bOut_ends {lim : Limits} {P : Program} {d : ℕ} {rb rn rc rB rI rJ : ℕ}
    {S nI nJ w base BP OI OJ : ℕ} {loc μ : ℕ → ℤ} (L : List (SrSol S nI nJ w)) (bp : Fin S → ℕ)
    (hrb : rb ≠ rc) (hrn : rn ≠ rc) (hrB : rB ≠ rc) (hrI : rI ≠ rc) (hrJ : rJ ≠ rc)
    (hb : loc rb = (base : ℤ)) (hn : loc rn = (L.length : ℤ)) (hB : loc rB = (BP : ℤ))
    (hI : loc rI = (OI : ℤ)) (hJ : loc rJ = (OJ : ℤ))
    (hseg : Seg μ base (L.flatMap srSolWords))
    (hbp : ∀ s : Fin S, μ (BP + s.val) = ((bp s : ℕ) : ℤ))
    (hdisj : BP + S ≤ base ∨ base + 5 * L.length ≤ BP)
    (hsp : base + 5 * L.length ≤ lim.space) (hspB : BP + S ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw5 : (5 : ℤ) ≤ lim.word)
    (hwI : ((nI + OI : ℕ) : ℤ) ≤ lim.word) (hwJ : ((nJ + OJ : ℕ) : ℤ) ≤ lim.word) :
    Ends lim P d (sr2bOutStmt rb rn rc rB rI rJ) ⟨loc, μ⟩ (100 * L.length + 10) fun σ =>
      σ.loc = Function.update loc rc (L.length : ℤ) ∧
      σ.mem = sr2bOutMem μ base (L.flatMap (sr2bRec bp OI OJ)) L.length ∧
      Seg σ.mem base (L.flatMap (sr2bRec bp OI OJ)) := by
  set W := L.flatMap (sr2bRec bp OI OJ) with hW
  have hrecLen : ∀ s : SrSol S nI nJ w, (sr2bRec bp OI OJ s).length = 5 := fun _ => rfl
  have hWlen : W.length = 5 * L.length := sr2b_flatMap5_length _ hrecLen L
  have hin : ∀ t (ht : t < L.length) r, r < 5 →
      μ (base + (5 * t + r)) = (srSolWords (L[t]'ht)).getD r 0 := by
    intro t ht r hr
    rw [hseg.getD (by rw [srSolWords_flatMap_length]; omega) 0]
    exact sr2b_flatMap5_getD srSolWords (fun _ => rfl) L t r ht hr
  have hout : ∀ t (ht : t < L.length) r, r < 5 →
      W.getD (5 * t + r) 0 = (sr2bRec bp OI OJ (L[t]'ht)).getD r 0 :=
    fun t ht r hr => sr2b_flatMap5_getD _ hrecLen L t r ht hr
  have hw1 : (1 : ℤ) ≤ lim.word := by omega
  unfold sr2bOutStmt
  refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega)) (by light_time)
  let I (j : ℕ) (σ : State) : Prop :=
    j ≤ L.length ∧ σ.loc = Function.update loc rc (j : ℤ) ∧ σ.mem = sr2bOutMem μ base W j
  refine (Ends.whileConst (Q := fun σ : State => σ.loc = Function.update loc rc (L.length : ℤ) ∧
      σ.mem = sr2bOutMem μ base W L.length) I L.length 80 ⟨Nat.zero_le _, by simp, (sr2bOutMem_zero μ base W).symm⟩
    ?_ ?_ (by simp only [Cond.cost, Expr.cost]; omega)).mono le_rfl ?_
  · intro j ⟨locj, μj⟩ hj ⟨_, hlocj, hμj⟩
    dsimp only at hlocj hμj
    subst hlocj hμj
    set s := L[j]'hj with hs
    have hc : Function.update loc rc (j : ℤ) rc = (j : ℤ) := by simp
    have hb' : Function.update loc rc (j : ℤ) rb = (base : ℤ) := by
      rw [Function.update_of_ne hrb]; exact hb
    have hn' : Function.update loc rc (j : ℤ) rn = (L.length : ℤ) := by
      rw [Function.update_of_ne hrn]; exact hn
    have hB' : Function.update loc rc (j : ℤ) rB = (BP : ℤ) := by
      rw [Function.update_of_ne hrB]; exact hB
    have hI' : Function.update loc rc (j : ℤ) rI = (OI : ℤ) := by
      rw [Function.update_of_ne hrI]; exact hI
    have hJ' : Function.update loc rc (j : ℤ) rJ = (OJ : ℤ) := by
      rw [Function.update_of_ne hrJ]; exact hJ
    refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, hc, hn']; omega, ?_⟩
    have hv0 := hin j hj 0 (by omega)
    have hv1 := hin j hj 1 (by omega)
    have hv2 := hin j hj 2 (by omega)
    have hv3 := hin j hj 3 (by omega)
    have hv4 := hin j hj 4 (by omega)
    simp only [srSolWords, ← hs] at hv0 hv1 hv2 hv3 hv4
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero] at hv0 hv1 hv2 hv3 hv4
    have hsv := s.v.isLt
    have hsi := s.i.isLt
    have hsj := s.j.isLt
    -- generic state facts
    set loc' := Function.update loc rc (j : ℤ)
    have a0 : ∀ μ' : ℕ → ℤ, SrGives lim ⟨loc', μ'⟩ (v rb +' k 5 *' v rc) ((base + 5 * j : ℕ) : ℤ) :=
      fun μ' => sr_gv_addN (sr_gv_var hb') (sr_gv_mulN (sr_gv_const (c := 5) hw5) (sr_gv_var hc)
        (by push_cast; omega)) (by push_cast; omega)
    have a1 : ∀ μ' : ℕ → ℤ, SrGives lim ⟨loc', μ'⟩ (v rb +' k 5 *' v rc +' k 1)
        ((base + 5 * j + 1 : ℕ) : ℤ) :=
      fun μ' => sr_gv_addN (a0 μ') (sr_gv_const (c := 1) hw1) (by push_cast; omega)
    have a3 : ∀ μ' : ℕ → ℤ, SrGives lim ⟨loc', μ'⟩ (v rb +' k 5 *' v rc +' k 3)
        ((base + 5 * j + 3 : ℕ) : ℤ) :=
      fun μ' => sr_gv_addN (a0 μ') (sr_gv_const (c := 3) (by omega)) (by push_cast; omega)
    -- store 1: back-pointer
    set μ0 := sr2bOutMem μ base W j with hμ0
    have m0 : μ0 (base + 5 * j) = ((s.v.val : ℕ) : ℤ) := by
      rw [hμ0, sr2bOutMem_out (Or.inr le_rfl)]; simpa using hv0
    have mB : μ0 (BP + s.v.val) = ((bp s.v : ℕ) : ℤ) := by
      rw [hμ0, sr2bOutMem_out (by omega)]; exact hbp s.v
    have g0 : SrGives lim ⟨loc', μ0⟩ (M (v rB +' M (v rb +' k 5 *' v rc))) ((bp s.v : ℕ) : ℤ) :=
      sr_gv_load (sr_gv_addN (sr_gv_var hB') (sr_gv_load (a0 μ0) (by omega) m0)
        (by push_cast; omega)) (by omega) mB
    refine sr_storeThen (base + 5 * j) ((bp s.v : ℕ) : ℤ) ?_ ⟨a0 μ0, g0, by omega⟩ (by light_time)
    -- store 2: first name offset
    set μ1 := Function.update μ0 (base + 5 * j) ((bp s.v : ℕ) : ℤ) with hμ1
    have m1 : μ1 (base + 5 * j + 1) = ((s.i.val : ℕ) : ℤ) := by
      rw [hμ1, Function.update_of_ne (by omega), hμ0, sr2bOutMem_out (Or.inr (by omega))]
      simpa [add_assoc] using hv1
    have g1 : SrGives lim ⟨loc', μ1⟩ (M (v rb +' k 5 *' v rc +' k 1) +' v rI)
        ((s.i.val + OI : ℕ) : ℤ) :=
      sr_gv_addN (sr_gv_load (a1 μ1) (by omega) m1) (sr_gv_var hI') (by push_cast; omega)
    refine sr_storeThen (base + 5 * j + 1) ((s.i.val + OI : ℕ) : ℤ) ?_ ⟨a1 μ1, g1, by omega⟩
      (by light_time)
    -- store 3: second name offset
    set μ2 := Function.update μ1 (base + 5 * j + 1) ((s.i.val + OI : ℕ) : ℤ) with hμ2
    have m2 : μ2 (base + 5 * j + 3) = ((s.j.val : ℕ) : ℤ) := by
      rw [hμ2, Function.update_of_ne (by omega), hμ1, Function.update_of_ne (by omega), hμ0,
        sr2bOutMem_out (Or.inr (by omega))]
      simpa [add_assoc] using hv3
    have g3 : SrGives lim ⟨loc', μ2⟩ (M (v rb +' k 5 *' v rc +' k 3) +' v rJ)
        ((s.j.val + OJ : ℕ) : ℤ) :=
      sr_gv_addN (sr_gv_load (a3 μ2) (by omega) m2) (sr_gv_var hJ') (by push_cast; omega)
    refine sr_storeThen (base + 5 * j + 3) ((s.j.val + OJ : ℕ) : ℤ) ?_ ⟨a3 μ2, g3, by omega⟩
      (by light_time)
    refine sr_set ((j + 1 : ℕ) : ℤ) ?_
      (sr_gv_addN (sr_gv_var hc) (sr_gv_const (c := 1) hw1) (by push_cast; omega)) (by light_time)
    refine ⟨by omega, by simp [loc'], ?_⟩
    have o0 := hout j hj 0 (by omega)
    have o1 := hout j hj 1 (by omega)
    have o2 := hout j hj 2 (by omega)
    have o3 := hout j hj 3 (by omega)
    have o4 := hout j hj 4 (by omega)
    simp only [sr2bRec, ← hs, List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero] at o0 o1 o2 o3 o4
    dsimp only
    rw [← sr2bOutMem_succ μ base W j (by rw [o2]; simpa [add_assoc] using hv2)
      (by rw [o4]; simpa [add_assoc] using hv4), o0, o1, o3]
  · intro ⟨locf, μf⟩ ⟨_, hlocf, hμf⟩
    dsimp only at hlocf hμf
    subst hlocf
    have hc : Function.update loc rc (L.length : ℤ) rc = (L.length : ℤ) := by simp
    have hn' : Function.update loc rc (L.length : ℤ) rn = (L.length : ℤ) := by
      rw [Function.update_of_ne hrn]; exact hn
    exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, hc, hn']; omega, rfl, hμf⟩
  · intro σ ⟨hl, hm⟩
    refine ⟨hl, hm, ?_⟩
    intro idx hidx
    rw [hm]
    simp only [sr2bOutMem]
    rw [if_pos (by omega), Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ hidx]

/-! ## 4. The rewritten words are the expanded original solutions -/

section Bridge
variable {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {S nI nJ a b : ℕ} {ι : Type}

lemma sr2bRec_eq_expand (plan : Sr2BatchPlan inst S nI nJ a b ι)
    (eyMask : Fin numI → Fin numJ → Bool) (β : ι) (bp : Fin S → ℕ)
    (hbp : ∀ s x, plan.slot β s = some x → bp s = x.1.val) (s' : SrSol S nI nJ w)
    (hs' : s' ∈ srListSolsMasked (sr2BatchChild plan β) (sr2BatchMask plan eyMask β)) :
    ∃ s, sr2BatchExpand plan β s' = some s ∧
      sr2bRec bp (plan.bP β * nI) (plan.bQ β * nJ) s' = srSolWords s := by
  rw [← sr2SolsBy_add] at hs'
  obtain ⟨x, i, j, hx, hi, hj, -, -, -, -, -, -⟩ := (mem_sr2Batch_sols plan eyMask _ β s').mp hs'
  refine ⟨⟨x.1, i, s'.d, j, s'.l⟩,
    (sr2BatchExpand_eq_some plan β s' _).mpr ⟨x, i, j, hx, hi, hj, rfl⟩, ?_⟩
  have ei := sr2Glob_eq_some.mp hi
  have ej := sr2Glob_eq_some.mp hj
  simp only [sr2bRec, srSolWords, hbp s'.v x hx, List.cons.injEq, and_true, true_and]
  constructor
  · rw [ei]; push_cast; ring
  · rw [ej]; push_cast; ring

/-- **Bridge**: the words written by `sr2bOutStmt` for a list of batch solutions are exactly the
five-word encoding of their expansions (`sr2BatchExpand`), hence of original solutions. -/
theorem sr2bRecs_eq_expand (plan : Sr2BatchPlan inst S nI nJ a b ι)
    (eyMask : Fin numI → Fin numJ → Bool) (β : ι) (bp : Fin S → ℕ)
    (hbp : ∀ s x, plan.slot β s = some x → bp s = x.1.val) :
    ∀ (L : List (SrSol S nI nJ w)),
      (∀ s' ∈ L, s' ∈ srListSolsMasked (sr2BatchChild plan β) (sr2BatchMask plan eyMask β)) →
      L.flatMap (sr2bRec bp (plan.bP β * nI) (plan.bQ β * nJ)) =
        (L.filterMap (sr2BatchExpand plan β)).flatMap srSolWords
  | [], _ => by simp
  | s' :: L, hL => by
    obtain ⟨s, he, hw⟩ := sr2bRec_eq_expand plan eyMask β bp hbp s' (hL s' List.mem_cons_self)
    rw [List.filterMap_cons_some he, List.flatMap_cons, List.flatMap_cons, hw,
      sr2bRecs_eq_expand plan eyMask β bp hbp L fun t ht => hL t (List.mem_cons_of_mem _ ht)]

end Bridge

end APSPResearch.Modular.SharedRows

end
end

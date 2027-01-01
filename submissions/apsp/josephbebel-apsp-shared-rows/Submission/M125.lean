module

public meta import Submission.M3
public import Submission.M71
public meta import Submission.M8
set_option autoImplicit true
set_option maxHeartbeats 800000


section

-- proof-shrink (CSE: depth-sharing compression of theorem proofs)
set_option cse true
set_option cse.minSize 8

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-!
# W7: the batching / padding lemma (`ModSr2Batch`)

Finite rule. Fix `S` rows per batch, per-row capacities `a, b`, and name-interval sizes
`nI, nJ`. Split the first and second name universes into `P = ⌈numI/nI⌉`, `Q = ⌈numJ/nJ⌉`
consecutive intervals. At row `v`, for each interval, split its records into pieces of at most
`a` (resp. `b`) records. Pair first and second pieces of that row, and group the resulting piece
pairs by the **two name intervals** into batches of at most `S` slots. Each batch has one common
table (the `nI × nJ` sub-table), its own mask restriction, and a row back-pointer per slot.

Main results.
* `Sr2BatchPlan`: abstract plan (piece maps, batch slots, exact cover / injectivity, piece caps).
* `sr2BatchChild`, `sr2BatchMask`, `sr2BatchExpand`: the batch instances and back-pointer map.
* `sr2Batch_sound`, `sr2Batch_complete`, `sr2Batch_inj`: every original pair belongs to exactly
  one batch solution, for **any** congruence predicate `ok` (`sr2SolsBy`).
* `sr2Batch_masked_card_sum`, `sr2Batch_reduced_card_sum`: the incidence counts sum exactly,
  without any multiplier, at every reduced order `w' ≤ w`.
* `sr2Batch_list`: concatenating per-batch outputs mapped through the back-pointers gives a
  duplicate-free list of exactly the original masked solutions (the RAM batcher's contract).
* `sr2BatchPlan_exists`: a concrete plan with
  `S·a·b·#batches ≤ S·a·b·P·Q + numR·(capA + a·P)·(capB + b·Q)`, i.e.
  `#batches ≤ PQ + S⁻¹ Σ_v (P + e_v/a)(Q + l_v/b)`.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators

/-! ## 0. Solutions under a generic congruence predicate -/

section Generic
variable {numR numI numJ w : ℕ}

/-- Masked solutions of `inst` whose residues satisfy the Boolean predicate `ok d l (T i j)`. -/
def sr2SolsBy (inst : SrListInst numR numI numJ w) (eyMask : Fin numI → Fin numJ → Bool)
    (ok : ZMod (2 ^ w) → ZMod (2 ^ w) → ZMod (2 ^ w) → Bool) :
    Finset (SrSol numR numI numJ w) :=
  Finset.univ.filter fun s =>
    eyMask s.i s.j = true ∧ s.d ∈ inst.E s.v s.i ∧ s.l ∈ inst.L s.v s.j ∧
      ok s.d s.l (inst.T s.i s.j) = true

@[simp] lemma mem_sr2SolsBy (inst : SrListInst numR numI numJ w)
    (eyMask : Fin numI → Fin numJ → Bool)
    (ok : ZMod (2 ^ w) → ZMod (2 ^ w) → ZMod (2 ^ w) → Bool) (s : SrSol numR numI numJ w) :
    s ∈ sr2SolsBy inst eyMask ok ↔
      eyMask s.i s.j = true ∧ s.d ∈ inst.E s.v s.i ∧ s.l ∈ inst.L s.v s.j ∧
        ok s.d s.l (inst.T s.i s.j) = true := by
  simp [sr2SolsBy]

/-- The exact predicate `d + l = T` gives `srListSolsMasked`. -/
theorem sr2SolsBy_add (inst : SrListInst numR numI numJ w)
    (eyMask : Fin numI → Fin numJ → Bool) :
    sr2SolsBy inst eyMask (fun d l t => decide (d + l = t)) = srListSolsMasked inst eyMask := by
  ext s; simp [mem_srListSolsMasked]

/-- The reduced predicate gives `reducedSolCountMasked`. -/
theorem sr2SolsBy_reduce_card (inst : SrListInst numR numI numJ w)
    (eyMask : Fin numI → Fin numJ → Bool) {w' : ℕ} (hw : w' ≤ w) :
    (sr2SolsBy inst eyMask
        (fun d l t => decide (reduceMod hw d + reduceMod hw l = reduceMod hw t))).card =
      reducedSolCountMasked inst eyMask hw := by
  unfold reducedSolCountMasked; congr 1; ext s; simp

end Generic

/-! ## 1. Interval addressing -/

/-- Global index of local name `i'` in interval `p` of size `m` (if it lies below `n`). -/
def sr2Glob (n m p : ℕ) (i' : Fin m) : Option (Fin n) :=
  if h : p * m + i'.val < n then some ⟨p * m + i'.val, h⟩ else none

lemma sr2_div_mod {m p r : ℕ} (hr : r < m) : (p * m + r) / m = p ∧ (p * m + r) % m = r := by
  have hm : 0 < m := by omega
  constructor
  · rw [mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hr, add_zero]
  · rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

lemma sr2Glob_eq_some {n m p : ℕ} {i' : Fin m} {i : Fin n} :
    sr2Glob n m p i' = some i ↔ i.val = p * m + i'.val := by
  unfold sr2Glob
  split_ifs with h
  · simp only [Option.some.injEq, Fin.ext_iff]; exact eq_comm
  · simp only [false_iff]
    intro hi; exact h (hi ▸ i.isLt)

lemma sr2Glob_div_mod {n m p : ℕ} {i' : Fin m} {i : Fin n} (h : sr2Glob n m p i' = some i) :
    i.val / m = p ∧ i.val % m = i'.val := by
  rw [sr2Glob_eq_some.mp h]; exact sr2_div_mod i'.isLt

lemma sr2Glob_self {n m : ℕ} (hm : 0 < m) (i : Fin n) :
    sr2Glob n m (i.val / m) ⟨i.val % m, Nat.mod_lt _ hm⟩ = some i :=
  sr2Glob_eq_some.mpr (Nat.div_add_mod' i.val m).symm

/-! ## 2. Abstract batch plan -/

section Plan
variable {numR numI numJ w : ℕ}

/-- Records `(i, d)` of row `v` in first-name interval `p` assigned to piece `k` by `pE`. -/
def sr2PieceRecE (inst : SrListInst numR numI numJ w) (nI : ℕ)
    (pE : Fin numR → Fin numI → ZMod (2 ^ w) → ℕ) (v : Fin numR) (p k : ℕ) :
    Finset (Fin numI × ZMod (2 ^ w)) :=
  Finset.univ.filter fun x => x.1.val / nI = p ∧ x.2 ∈ inst.E v x.1 ∧ pE v x.1 x.2 = k

/-- Records `(j, l)` of row `v` in second-name interval `q` assigned to piece `m` by `pL`. -/
def sr2PieceRecL (inst : SrListInst numR numI numJ w) (nJ : ℕ)
    (pL : Fin numR → Fin numJ → ZMod (2 ^ w) → ℕ) (v : Fin numR) (q m : ℕ) :
    Finset (Fin numJ × ZMod (2 ^ w)) :=
  Finset.univ.filter fun x => x.1.val / nJ = q ∧ x.2 ∈ inst.L v x.1 ∧ pL v x.1 x.2 = m

/-- **Batch plan** for the padding lemma. Batches are indexed by `ι`; batch `β` serves first-name
interval `bP β` and second-name interval `bQ β`; its slot `s : Fin S` holds a piece pair
`(v, k, m)` (row back-pointer `v`, first piece `k`, second piece `m`) or is empty.
Every original pair `(v, i, d, j, l)` lies in exactly one slot (`hcover`, `hslot_inj`), and
pieces respect the capacities `a, b` (`hcapE`, `hcapL`). -/
structure Sr2BatchPlan (inst : SrListInst numR numI numJ w) (S nI nJ a b : ℕ) (ι : Type) where
  hnI : 0 < nI
  hnJ : 0 < nJ
  pE : Fin numR → Fin numI → ZMod (2 ^ w) → ℕ
  pL : Fin numR → Fin numJ → ZMod (2 ^ w) → ℕ
  bP : ι → ℕ
  bQ : ι → ℕ
  slot : ι → Fin S → Option (Fin numR × ℕ × ℕ)
  hslot_inj : ∀ β β' s s' x, slot β s = some x → slot β' s' = some x →
    bP β = bP β' → bQ β = bQ β' → β = β' ∧ s = s'
  hcover : ∀ (v : Fin numR) (i : Fin numI) (d : ZMod (2 ^ w)) (j : Fin numJ) (l : ZMod (2 ^ w)),
    d ∈ inst.E v i → l ∈ inst.L v j →
    ∃ β s, bP β = i.val / nI ∧ bQ β = j.val / nJ ∧ slot β s = some (v, pE v i d, pL v j l)
  hcapE : ∀ v p k, (sr2PieceRecE inst nI pE v p k).card ≤ a
  hcapL : ∀ v q m, (sr2PieceRecL inst nJ pL v q m).card ≤ b

variable {inst : SrListInst numR numI numJ w} {S nI nJ a b : ℕ} {ι : Type}

/-- First lists of batch `β` at slot `s`, local first name `i'`: the slot's first piece. -/
def sr2BatchE (plan : Sr2BatchPlan inst S nI nJ a b ι) (β : ι) (s : Fin S) (i' : Fin nI) :
    Finset (ZMod (2 ^ w)) :=
  match plan.slot β s, sr2Glob numI nI (plan.bP β) i' with
  | some x, some i => (inst.E x.1 i).filter fun d => plan.pE x.1 i d = x.2.1
  | _, _ => ∅

/-- Second lists of batch `β` at slot `s`, local second name `j'`: the slot's second piece. -/
def sr2BatchL (plan : Sr2BatchPlan inst S nI nJ a b ι) (β : ι) (s : Fin S) (j' : Fin nJ) :
    Finset (ZMod (2 ^ w)) :=
  match plan.slot β s, sr2Glob numJ nJ (plan.bQ β) j' with
  | some x, some j => (inst.L x.1 j).filter fun l => plan.pL x.1 j l = x.2.2
  | _, _ => ∅

lemma mem_sr2BatchE (plan : Sr2BatchPlan inst S nI nJ a b ι) (β : ι) (s : Fin S) (i' : Fin nI)
    (d : ZMod (2 ^ w)) :
    d ∈ sr2BatchE plan β s i' ↔ ∃ x i, plan.slot β s = some x ∧
      sr2Glob numI nI (plan.bP β) i' = some i ∧ d ∈ inst.E x.1 i ∧ plan.pE x.1 i d = x.2.1 := by
  unfold sr2BatchE
  cases hx : plan.slot β s with
  | none => simp
  | some x =>
    cases hi : sr2Glob numI nI (plan.bP β) i' with
    | none => simp
    | some i => simp

lemma mem_sr2BatchL (plan : Sr2BatchPlan inst S nI nJ a b ι) (β : ι) (s : Fin S) (j' : Fin nJ)
    (l : ZMod (2 ^ w)) :
    l ∈ sr2BatchL plan β s j' ↔ ∃ x j, plan.slot β s = some x ∧
      sr2Glob numJ nJ (plan.bQ β) j' = some j ∧ l ∈ inst.L x.1 j ∧ plan.pL x.1 j l = x.2.2 := by
  unfold sr2BatchL
  cases hx : plan.slot β s with
  | none => simp
  | some x =>
    cases hj : sr2Glob numJ nJ (plan.bQ β) j' with
    | none => simp
    | some j => simp

/-- The per-slot first mass is at most the piece size. -/
lemma sr2BatchE_sum_le (plan : Sr2BatchPlan inst S nI nJ a b ι) (β : ι) (s : Fin S) :
    ∑ i' : Fin nI, (sr2BatchE plan β s i').card ≤ a := by
  cases hx : plan.slot β s with
  | none =>
    have : ∀ i' : Fin nI, sr2BatchE plan β s i' = ∅ := fun i' => by
      unfold sr2BatchE; rw [hx]
    simp [this]
  | some x =>
    by_cases hI : numI = 0
    · have : ∀ i' : Fin nI, sr2BatchE plan β s i' = ∅ := fun i' => by
        unfold sr2BatchE
        cases hi : sr2Glob numI nI (plan.bP β) i' with
        | none => rw [hx]
        | some i => exact absurd i.isLt (by omega)
      simp [this]
    · let dflt : Fin numI := ⟨0, Nat.pos_of_ne_zero hI⟩
      rw [← Finset.card_sigma]
      refine le_trans (Finset.card_le_card_of_injOn
        (fun y => ((sr2Glob numI nI (plan.bP β) y.1).getD dflt, y.2))
        (t := sr2PieceRecE inst nI plan.pE x.1 (plan.bP β) x.2.1) ?_ ?_) (plan.hcapE _ _ _)
      · intro y hy
        have hy' := (Finset.mem_sigma.mp hy).2
        rw [mem_sr2BatchE] at hy'
        obtain ⟨x', i, hx', hi, hd, hpe⟩ := hy'
        rw [hx] at hx'; cases hx'
        simp only [Finset.coe_filter, Set.mem_ofPred_eq, sr2PieceRecE, Finset.mem_univ,
          true_and, hi, Option.getD_some]
        exact ⟨(sr2Glob_div_mod hi).1, hd, hpe⟩
      · intro y₁ hy₁ y₂ hy₂ heq
        have h₁ := (Finset.mem_sigma.mp hy₁).2
        have h₂ := (Finset.mem_sigma.mp hy₂).2
        rw [mem_sr2BatchE] at h₁ h₂
        obtain ⟨_, i₁, _, hi₁, _, _⟩ := h₁
        obtain ⟨_, i₂, _, hi₂, _, _⟩ := h₂
        simp only [hi₁, hi₂, Option.getD_some, Prod.mk.injEq] at heq
        obtain ⟨hii, hdd⟩ := heq
        subst hii
        have e₁ := (sr2Glob_div_mod hi₁).2
        have e₂ := (sr2Glob_div_mod hi₂).2
        obtain ⟨y₁a, y₁b⟩ := y₁; obtain ⟨y₂a, y₂b⟩ := y₂
        have : y₁a = y₂a := Fin.ext (e₁.symm.trans e₂)
        subst this; simp only at hdd; subst hdd; rfl

lemma sr2BatchL_sum_le (plan : Sr2BatchPlan inst S nI nJ a b ι) (β : ι) (s : Fin S) :
    ∑ j' : Fin nJ, (sr2BatchL plan β s j').card ≤ b := by
  cases hx : plan.slot β s with
  | none =>
    have : ∀ j' : Fin nJ, sr2BatchL plan β s j' = ∅ := fun j' => by
      unfold sr2BatchL; rw [hx]
    simp [this]
  | some x =>
    by_cases hJ : numJ = 0
    · have : ∀ j' : Fin nJ, sr2BatchL plan β s j' = ∅ := fun j' => by
        unfold sr2BatchL
        cases hj : sr2Glob numJ nJ (plan.bQ β) j' with
        | none => rw [hx]
        | some j => exact absurd j.isLt (by omega)
      simp [this]
    · let dflt : Fin numJ := ⟨0, Nat.pos_of_ne_zero hJ⟩
      rw [← Finset.card_sigma]
      refine le_trans (Finset.card_le_card_of_injOn
        (fun y => ((sr2Glob numJ nJ (plan.bQ β) y.1).getD dflt, y.2))
        (t := sr2PieceRecL inst nJ plan.pL x.1 (plan.bQ β) x.2.2) ?_ ?_) (plan.hcapL _ _ _)
      · intro y hy
        have hy' := (Finset.mem_sigma.mp hy).2
        rw [mem_sr2BatchL] at hy'
        obtain ⟨x', j, hx', hj, hl, hpl⟩ := hy'
        rw [hx] at hx'; cases hx'
        simp only [Finset.coe_filter, Set.mem_ofPred_eq, sr2PieceRecL, Finset.mem_univ,
          true_and, hj, Option.getD_some]
        exact ⟨(sr2Glob_div_mod hj).1, hl, hpl⟩
      · intro y₁ hy₁ y₂ hy₂ heq
        have h₁ := (Finset.mem_sigma.mp hy₁).2
        have h₂ := (Finset.mem_sigma.mp hy₂).2
        rw [mem_sr2BatchL] at h₁ h₂
        obtain ⟨_, j₁, _, hj₁, _, _⟩ := h₁
        obtain ⟨_, j₂, _, hj₂, _, _⟩ := h₂
        simp only [hj₁, hj₂, Option.getD_some, Prod.mk.injEq] at heq
        obtain ⟨hjj, hll⟩ := heq
        subst hjj
        have e₁ := (sr2Glob_div_mod hj₁).2
        have e₂ := (sr2Glob_div_mod hj₂).2
        obtain ⟨y₁a, y₁b⟩ := y₁; obtain ⟨y₂a, y₂b⟩ := y₂
        have : y₁a = y₂a := Fin.ext (e₁.symm.trans e₂)
        subst this; simp only at hll; subst hll; rfl

/-- Common table of batch `β`: the `nI × nJ` sub-table of the two intervals (`0` outside). -/
def sr2BatchT (plan : Sr2BatchPlan inst S nI nJ a b ι) (β : ι) (i' : Fin nI) (j' : Fin nJ) :
    ZMod (2 ^ w) :=
  match sr2Glob numI nI (plan.bP β) i', sr2Glob numJ nJ (plan.bQ β) j' with
  | some i, some j => inst.T i j
  | _, _ => 0

/-- **Batch instance** `β`: `S` rows (slots), `nI` and `nJ` names, per-row caps `a, b`. -/
def sr2BatchChild (plan : Sr2BatchPlan inst S nI nJ a b ι) (β : ι) : SrListInst S nI nJ w where
  T := sr2BatchT plan β
  E := sr2BatchE plan β
  L := sr2BatchL plan β
  capA := a
  capB := b
  hcapA := sr2BatchE_sum_le plan β
  hcapB := sr2BatchL_sum_le plan β

/-- Mask of batch `β`: the restriction of `eyMask` (disabled outside the original ranges). -/
def sr2BatchMask (plan : Sr2BatchPlan inst S nI nJ a b ι) (eyMask : Fin numI → Fin numJ → Bool)
    (β : ι) (i' : Fin nI) (j' : Fin nJ) : Bool :=
  match sr2Glob numI nI (plan.bP β) i', sr2Glob numJ nJ (plan.bQ β) j' with
  | some i, some j => eyMask i j
  | _, _ => false

/-- Back-pointer map from a batch solution to the original solution. -/
def sr2BatchExpand (plan : Sr2BatchPlan inst S nI nJ a b ι) (β : ι) (s' : SrSol S nI nJ w) :
    Option (SrSol numR numI numJ w) :=
  match plan.slot β s'.v, sr2Glob numI nI (plan.bP β) s'.i, sr2Glob numJ nJ (plan.bQ β) s'.j with
  | some x, some i, some j => some ⟨x.1, i, s'.d, j, s'.l⟩
  | _, _, _ => none

lemma sr2BatchExpand_eq_some (plan : Sr2BatchPlan inst S nI nJ a b ι) (β : ι)
    (s' : SrSol S nI nJ w) (s : SrSol numR numI numJ w) :
    sr2BatchExpand plan β s' = some s ↔ ∃ x i j, plan.slot β s'.v = some x ∧
      sr2Glob numI nI (plan.bP β) s'.i = some i ∧ sr2Glob numJ nJ (plan.bQ β) s'.j = some j ∧
      s = ⟨x.1, i, s'.d, j, s'.l⟩ := by
  unfold sr2BatchExpand
  cases hx : plan.slot β s'.v with
  | none => simp
  | some x =>
    cases hi : sr2Glob numI nI (plan.bP β) s'.i with
    | none => simp
    | some i =>
      cases hj : sr2Glob numJ nJ (plan.bQ β) s'.j with
      | none => simp
      | some j => simp [eq_comm]

/-- Explicit membership in a batch's solution set. -/
lemma mem_sr2Batch_sols (plan : Sr2BatchPlan inst S nI nJ a b ι)
    (eyMask : Fin numI → Fin numJ → Bool)
    (ok : ZMod (2 ^ w) → ZMod (2 ^ w) → ZMod (2 ^ w) → Bool) (β : ι) (s' : SrSol S nI nJ w) :
    s' ∈ sr2SolsBy (sr2BatchChild plan β) (sr2BatchMask plan eyMask β) ok ↔
      ∃ x i j, plan.slot β s'.v = some x ∧
        sr2Glob numI nI (plan.bP β) s'.i = some i ∧ sr2Glob numJ nJ (plan.bQ β) s'.j = some j ∧
        eyMask i j = true ∧ s'.d ∈ inst.E x.1 i ∧ plan.pE x.1 i s'.d = x.2.1 ∧
        s'.l ∈ inst.L x.1 j ∧ plan.pL x.1 j s'.l = x.2.2 ∧ ok s'.d s'.l (inst.T i j) = true := by
  rw [mem_sr2SolsBy]
  change sr2BatchMask plan eyMask β s'.i s'.j = true ∧ s'.d ∈ sr2BatchE plan β s'.v s'.i ∧
    s'.l ∈ sr2BatchL plan β s'.v s'.j ∧ ok s'.d s'.l (sr2BatchT plan β s'.i s'.j) = true ↔ _
  rw [mem_sr2BatchE, mem_sr2BatchL]
  unfold sr2BatchMask sr2BatchT
  constructor
  · rintro ⟨hm, ⟨x, i, hx, hi, hd, hpe⟩, ⟨x', j, hx', hj, hl, hpl⟩, hok⟩
    rw [hx] at hx'; cases hx'
    rw [hi, hj] at hm hok
    exact ⟨x, i, j, hx, hi, hj, hm, hd, hpe, hl, hpl, hok⟩
  · rintro ⟨x, i, j, hx, hi, hj, hm, hd, hpe, hl, hpl, hok⟩
    exact ⟨by rw [hi, hj]; exact hm, ⟨x, i, hx, hi, hd, hpe⟩, ⟨x, j, hx, hj, hl, hpl⟩,
      by rw [hi, hj]; exact hok⟩

/-! ## 3. Exact partition of the pair incidences -/

variable (plan : Sr2BatchPlan inst S nI nJ a b ι) (eyMask : Fin numI → Fin numJ → Bool)
  (ok : ZMod (2 ^ w) → ZMod (2 ^ w) → ZMod (2 ^ w) → Bool)

/-- **Soundness**: every batch solution maps back to an original solution. -/
theorem sr2Batch_sound (β : ι) (s' : SrSol S nI nJ w)
    (hs' : s' ∈ sr2SolsBy (sr2BatchChild plan β) (sr2BatchMask plan eyMask β) ok) :
    ∃ s, sr2BatchExpand plan β s' = some s ∧ s ∈ sr2SolsBy inst eyMask ok := by
  obtain ⟨x, i, j, hx, hi, hj, hm, hd, _, hl, _, hok⟩ :=
    (mem_sr2Batch_sols plan eyMask ok β s').mp hs'
  exact ⟨⟨x.1, i, s'.d, j, s'.l⟩,
    (sr2BatchExpand_eq_some plan β s' _).mpr ⟨x, i, j, hx, hi, hj, rfl⟩,
    (mem_sr2SolsBy _ _ _ _).mpr ⟨hm, hd, hl, hok⟩⟩

/-- **Completeness**: every original solution is the image of a batch solution. -/
theorem sr2Batch_complete (s : SrSol numR numI numJ w) (hs : s ∈ sr2SolsBy inst eyMask ok) :
    ∃ β s', s' ∈ sr2SolsBy (sr2BatchChild plan β) (sr2BatchMask plan eyMask β) ok ∧
      sr2BatchExpand plan β s' = some s := by
  obtain ⟨hm, hd, hl, hok⟩ := (mem_sr2SolsBy _ _ _ _).mp hs
  obtain ⟨β, sl, hP, hQ, hslot⟩ := plan.hcover s.v s.i s.d s.j s.l hd hl
  have hi : sr2Glob numI nI (plan.bP β) ⟨s.i.val % nI, Nat.mod_lt _ plan.hnI⟩ = some s.i := by
    rw [hP]; exact sr2Glob_self plan.hnI s.i
  have hj : sr2Glob numJ nJ (plan.bQ β) ⟨s.j.val % nJ, Nat.mod_lt _ plan.hnJ⟩ = some s.j := by
    rw [hQ]; exact sr2Glob_self plan.hnJ s.j
  refine ⟨β, ⟨sl, ⟨s.i.val % nI, Nat.mod_lt _ plan.hnI⟩, s.d,
    ⟨s.j.val % nJ, Nat.mod_lt _ plan.hnJ⟩, s.l⟩, ?_, ?_⟩
  · exact (mem_sr2Batch_sols plan eyMask ok β _).mpr
      ⟨_, s.i, s.j, hslot, hi, hj, hm, hd, rfl, hl, rfl, hok⟩
  · exact (sr2BatchExpand_eq_some plan β _ s).mpr ⟨_, s.i, s.j, hslot, hi, hj, rfl⟩

/-- **Uniqueness**: two batch solutions with the same image coincide (same batch, same slot). -/
theorem sr2Batch_inj (β₁ β₂ : ι) (s₁ s₂ : SrSol S nI nJ w)
    (h₁ : s₁ ∈ sr2SolsBy (sr2BatchChild plan β₁) (sr2BatchMask plan eyMask β₁) ok)
    (h₂ : s₂ ∈ sr2SolsBy (sr2BatchChild plan β₂) (sr2BatchMask plan eyMask β₂) ok)
    (s : SrSol numR numI numJ w)
    (e₁ : sr2BatchExpand plan β₁ s₁ = some s) (e₂ : sr2BatchExpand plan β₂ s₂ = some s) :
    β₁ = β₂ ∧ s₁ = s₂ := by
  obtain ⟨x₁, i₁, j₁, hx₁, hi₁, hj₁, _, _, hpe₁, _, hpl₁, _⟩ :=
    (mem_sr2Batch_sols plan eyMask ok β₁ s₁).mp h₁
  obtain ⟨x₂, i₂, j₂, hx₂, hi₂, hj₂, _, _, hpe₂, _, hpl₂, _⟩ :=
    (mem_sr2Batch_sols plan eyMask ok β₂ s₂).mp h₂
  obtain ⟨y₁, a₁, c₁, hy₁, ha₁, hc₁, rfl⟩ := (sr2BatchExpand_eq_some plan β₁ s₁ s).mp e₁
  obtain ⟨y₂, a₂, c₂, hy₂, ha₂, hc₂, hs⟩ := (sr2BatchExpand_eq_some plan β₂ s₂ _).mp e₂
  rw [hx₁] at hy₁; cases hy₁
  rw [hx₂] at hy₂; cases hy₂
  rw [hi₁] at ha₁; cases ha₁
  rw [hj₁] at hc₁; cases hc₁
  rw [hi₂] at ha₂; cases ha₂
  rw [hj₂] at hc₂; cases hc₂
  simp only [SrSol.mk.injEq] at hs
  obtain ⟨hv, hii, hd, hjj, hl⟩ := hs
  subst hii; subst hjj
  obtain ⟨hP₁, hI₁⟩ := sr2Glob_div_mod hi₁
  obtain ⟨hP₂, hI₂⟩ := sr2Glob_div_mod hi₂
  obtain ⟨hQ₁, hJ₁⟩ := sr2Glob_div_mod hj₁
  obtain ⟨hQ₂, hJ₂⟩ := sr2Glob_div_mod hj₂
  have hx : x₁ = x₂ := by
    obtain ⟨v₁, k₁, m₁⟩ := x₁; obtain ⟨v₂, k₂, m₂⟩ := x₂
    simp only at hv hpe₁ hpe₂ hpl₁ hpl₂
    subst hv
    rw [hd] at hpe₁; rw [hl] at hpl₁
    rw [← hpe₁, ← hpe₂, ← hpl₁, ← hpl₂]
  subst hx
  obtain ⟨hβ, hsv⟩ := plan.hslot_inj β₁ β₂ s₁.v s₂.v x₁ hx₁ hx₂ (hP₁.symm.trans hP₂)
    (hQ₁.symm.trans hQ₂)
  refine ⟨hβ, ?_⟩
  obtain ⟨v₁', i₁', d₁', j₁', l₁'⟩ := s₁
  obtain ⟨v₂', i₂', d₂', j₂', l₂'⟩ := s₂
  simp only at hsv hd hl hI₁ hI₂ hJ₁ hJ₂ ⊢
  subst hsv; subst hd; subst hl
  have : i₁' = i₂' := Fin.ext (hI₁.symm.trans hI₂)
  subst this
  have : j₁' = j₂' := Fin.ext (hJ₁.symm.trans hJ₂)
  subst this
  rfl

/-- **Exact incidence partition** (no multiplier): the batch solution counts sum to the original
count, for any congruence predicate. -/
theorem sr2Batch_card_sum [Fintype ι] :
    ∑ β : ι, (sr2SolsBy (sr2BatchChild plan β) (sr2BatchMask plan eyMask β) ok).card =
      (sr2SolsBy inst eyMask ok).card := by
  classical
  rw [← Finset.card_sigma]
  refine Finset.card_bij
    (fun y hy => Classical.choose (sr2Batch_sound plan eyMask ok y.1 y.2
      (Finset.mem_sigma.mp hy).2)) ?_ ?_ ?_
  · intro y hy
    exact (Classical.choose_spec (sr2Batch_sound plan eyMask ok y.1 y.2
      (Finset.mem_sigma.mp hy).2)).2
  · intro y₁ hy₁ y₂ hy₂ heq
    have e₁ := (Classical.choose_spec (sr2Batch_sound plan eyMask ok y₁.1 y₁.2
      (Finset.mem_sigma.mp hy₁).2)).1
    have e₂ := (Classical.choose_spec (sr2Batch_sound plan eyMask ok y₂.1 y₂.2
      (Finset.mem_sigma.mp hy₂).2)).1
    rw [heq] at e₁
    obtain ⟨hβ, hs⟩ := sr2Batch_inj plan eyMask ok y₁.1 y₂.1 y₁.2 y₂.2
      (Finset.mem_sigma.mp hy₁).2 (Finset.mem_sigma.mp hy₂).2 _ e₁ e₂
    obtain ⟨b₁, t₁⟩ := y₁; obtain ⟨b₂, t₂⟩ := y₂
    simp only at hβ hs; subst hβ; subst hs; rfl
  · intro s hs
    obtain ⟨β, s', hs', he⟩ := sr2Batch_complete plan eyMask ok s hs
    refine ⟨⟨β, s'⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hs'⟩, ?_⟩
    have e := (Classical.choose_spec (sr2Batch_sound plan eyMask ok β s' hs')).1
    exact Option.some.inj (e.symm.trans he)

/-- Masked solution counts sum exactly over the batches. -/
theorem sr2Batch_masked_card_sum [Fintype ι] :
    ∑ β : ι, (srListSolsMasked (sr2BatchChild plan β) (sr2BatchMask plan eyMask β)).card =
      (srListSolsMasked inst eyMask).card := by
  simp only [← sr2SolsBy_add]
  exact sr2Batch_card_sum plan eyMask _

/-- **Reduced incidence counts `I_{w'}` sum exactly** over the batches (handoff: "preserving the
sum of the incidence counts"). -/
theorem sr2Batch_reduced_card_sum [Fintype ι] {w' : ℕ} (hw : w' ≤ w) :
    ∑ β : ι, reducedSolCountMasked (sr2BatchChild plan β) (sr2BatchMask plan eyMask β) hw =
      reducedSolCountMasked inst eyMask hw := by
  simp only [← sr2SolsBy_reduce_card]
  exact sr2Batch_card_sum plan eyMask _

/-- `filterMap` of a duplicate-free list stays duplicate-free if `f` is injective on the list. -/
lemma sr2_nodup_filterMap {α γ : Type*} {f : α → Option γ} :
    ∀ {l : List α}, l.Nodup →
      (∀ x ∈ l, ∀ y ∈ l, ∀ c, f x = some c → f y = some c → x = y) → (l.filterMap f).Nodup
  | [], _, _ => List.nodup_nil
  | x :: t, hnd, hinj => by
    have ht := (List.nodup_cons.mp hnd)
    have ih := sr2_nodup_filterMap ht.2 fun y hy z hz c h₁ h₂ =>
      hinj y (List.mem_cons_of_mem _ hy) z (List.mem_cons_of_mem _ hz) c h₁ h₂
    cases hfx : f x with
    | none => rw [List.filterMap_cons_none hfx]; exact ih
    | some c =>
      rw [List.filterMap_cons_some hfx]
      refine List.nodup_cons.mpr ⟨?_, ih⟩
      intro hc
      obtain ⟨y, hy, hfy⟩ := List.mem_filterMap.mp hc
      have := hinj x List.mem_cons_self y (List.mem_cons_of_mem _ hy) c hfx hfy
      subst this; exact ht.1 hy

/-- **Output assembly** (RAM batcher contract): concatenating the per-batch outputs mapped through
the row back-pointers is duplicate-free and lists exactly the original masked solutions. -/
theorem sr2Batch_list (bs : List ι) (hnd : bs.Nodup) (hall : ∀ β, β ∈ bs)
    (outs : ι → List (SrSol S nI nJ w))
    (hout : ∀ β, (outs β).Nodup ∧
      (outs β).toFinset = srListSolsMasked (sr2BatchChild plan β) (sr2BatchMask plan eyMask β)) :
    (bs.flatMap fun β => (outs β).filterMap (sr2BatchExpand plan β)).Nodup ∧
      (bs.flatMap fun β => (outs β).filterMap (sr2BatchExpand plan β)).toFinset =
        srListSolsMasked inst eyMask := by
  have hmem : ∀ β, ∀ s' ∈ outs β,
      s' ∈ sr2SolsBy (sr2BatchChild plan β) (sr2BatchMask plan eyMask β)
        (fun d l t => decide (d + l = t)) := by
    intro β s' hs'
    rw [sr2SolsBy_add, ← (hout β).2]; exact List.mem_toFinset.mpr hs'
  constructor
  · rw [List.nodup_flatMap]
    constructor
    · intro β _
      refine sr2_nodup_filterMap (hout β).1 fun x hx y hy c h₁ h₂ => ?_
      exact (sr2Batch_inj plan eyMask _ β β x y (hmem β x hx) (hmem β y hy) c h₁ h₂).2
    · refine List.Pairwise.imp_of_mem ?_ hnd
      intro β₁ β₂ _ _ hne
      intro c hc₁ hc₂
      obtain ⟨x, hx, h₁⟩ := List.mem_filterMap.mp hc₁
      obtain ⟨y, hy, h₂⟩ := List.mem_filterMap.mp hc₂
      exact hne (sr2Batch_inj plan eyMask _ β₁ β₂ x y (hmem β₁ x hx) (hmem β₂ y hy) c h₁ h₂).1
  · ext s
    rw [List.mem_toFinset, List.mem_flatMap, ← sr2SolsBy_add]
    constructor
    · rintro ⟨β, _, hs⟩
      obtain ⟨s', hs', he⟩ := List.mem_filterMap.mp hs
      obtain ⟨s₀, he₀, hs₀⟩ := sr2Batch_sound plan eyMask _ β s' (hmem β s' hs')
      rw [he] at he₀; cases he₀; exact hs₀
    · intro hs
      obtain ⟨β, s', hs', he⟩ := sr2Batch_complete plan eyMask _ s hs
      refine ⟨β, hall β, List.mem_filterMap.mpr ⟨s', ?_, he⟩⟩
      have : s' ∈ (outs β).toFinset := by
        rw [(hout β).2, ← sr2SolsBy_add]; exact hs'
      exact List.mem_toFinset.mp this

end Plan

end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink + linreal)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
set_option linreal true


@[expose] public section


/-!
# W7: a concrete batch plan and the batch-count bound (`ModSr2BatchPlan`)

Proves

  `S·a·b·#batches ≤ S·a·b·P·Q + Σ_v (e_v + a·P)(l_v + b·Q)`

(`#batches ≤ PQ + S⁻¹ Σ_v (P + e_v/a)(Q + l_v/b)`), with `P = ⌈numI/nI⌉`, `Q = ⌈numJ/nJ⌉`,
and its real-rate corollary `#batches ≤ 13 κ⁶ N^{ΔR+ΔA+ΔB}` for capacities that are within a
factor `κ` of the nominal powers (handoff "Rounding" step 3: η-reduced rates and a small constant
factor are allowed through `κ`).
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators

/-! ## 1. Ranks and pieces -/





lemma sr2_lt_ceil {x c a : ℕ} (ha : 0 < a) (hx : x < c) : x / a < (c + a - 1) / a := by
  rw [Nat.div_lt_iff_lt_mul ha]
  have h1 := Nat.div_add_mod (c + a - 1) a
  have h2 := Nat.mod_lt (c + a - 1) ha
  have h3 : c + a - 1 + 1 = c + a := by omega
  generalize (c + a - 1) / a = q at *
  generalize (c + a - 1) % a = r at *
  nlinarith


/-! ## 2. Records, pieces and piece pairs of the concrete plan -/

section Concrete
variable {numR numI numJ w : ℕ} (inst : SrListInst numR numI numJ w)

/-- Records `(i, d)` of row `v` in first-name interval `p`. -/
def sr2RecE (nI : ℕ) (v : Fin numR) (p : ℕ) : Finset (Fin numI × ZMod (2 ^ w)) :=
  Finset.univ.filter fun x => x.1.val / nI = p ∧ x.2 ∈ inst.E v x.1

/-- Records `(j, l)` of row `v` in second-name interval `q`. -/
def sr2RecL (nJ : ℕ) (v : Fin numR) (q : ℕ) : Finset (Fin numJ × ZMod (2 ^ w)) :=
  Finset.univ.filter fun x => x.1.val / nJ = q ∧ x.2 ∈ inst.L v x.1



/-- Number of first pieces at `(v, p)`: `⌈e_{v,p}/a⌉`. -/
def sr2CNE (nI a : ℕ) (v : Fin numR) (p : ℕ) : ℕ := ((sr2RecE inst nI v p).card + a - 1) / a

/-- Number of second pieces at `(v, q)`: `⌈l_{v,q}/b⌉`. -/
def sr2CNL (nJ b : ℕ) (v : Fin numR) (q : ℕ) : ℕ := ((sr2RecL inst nJ v q).card + b - 1) / b

/-- Piece pairs `(v, k, m)` of interval pair `(p, q)`. -/
def sr2CPairs (nI nJ a b p q : ℕ) : Finset (Fin numR × ℕ × ℕ) :=
  Finset.univ.biUnion fun v =>
    (Finset.range (sr2CNE inst nI a v p) ×ˢ Finset.range (sr2CNL inst nJ b v q)).image
      fun km => (v, km)



/-- Number of first-name intervals `P = ⌈numI/nI⌉`. -/
def sr2CP (numI nI : ℕ) : ℕ := (numI + nI - 1) / nI

/-- Number of batches of interval pair `(p, q)`: `⌈#pairs/S⌉`. -/
def sr2CNB (S nI nJ a b p q : ℕ) : ℕ := ((sr2CPairs inst nI nJ a b p q).card + S - 1) / S

/-- Batch index type: an interval pair and a batch number. -/
abbrev sr2CIdx (S nI nJ a b : ℕ) : Type :=
  Σ pq : Fin (sr2CP numI nI) × Fin (sr2CP numJ nJ),
    Fin (sr2CNB inst S nI nJ a b pq.1.val pq.2.val)





/-! ## 3. The batch-count bound -/









end Concrete

/-! ## 4. Rate corollaries -/





/-!
After transposition the root child has actual base-`N` rates `((1−t)/c − x, (1−y)/c, 1/c, x, 0)`
against the nominal family state `(1 − x, 1 − ν, 1 + J, x, 0)` with `J = (1−c)/c`. The padding
excesses are `ΔR = (1−c−t)/c`, `ΔA = (1−c+cν−y)/c`, `ΔB = 0` (same `X = x`, `G = 0`), i.e.
`1−c−t` and `1−c+cν−y` in base `n`; the baseline is paid in base `n` and only the child saving
is multiplied by `c`. -/



end APSPResearch.Modular.SharedRows

end
end

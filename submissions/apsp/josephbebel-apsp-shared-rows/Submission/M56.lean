module

public import Submission.M11
public import Submission.M13
public meta import Submission.M3
public import Submission.M38
public meta import Submission.M8
set_option autoImplicit true
set_option maxHeartbeats 800000


section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink + linreal)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
set_option linreal true


@[expose] public section


/-!
# R4-N3 tally: the counting facts behind "sort, then count new keys"

The tally program writes the key `(i n + j) n + k` of every triple, sorts the keys, and scans them
once: a key that differs from its predecessor is new and adds one to cell `key / n`.  This file
proves that the scan computes `tallyAt`.
-/

namespace APSPResearch
namespace Modular

open Light

/-- The key of a triple. -/
def tKey (n : ℕ) (t : ℕ × ℕ × ℕ) : ℤ := (((t.1 * n + t.2.1) * n + t.2.2 : ℕ) : ℤ)

/-- Distinct values among the first `idx` keys of `S` lying in cell `e`. -/
def cntTake (n : ℕ) (S : List ℤ) (idx e : ℕ) : ℕ :=
  ((S.take idx).toFinset.filter fun v => v / (n : ℤ) = (e : ℤ)).card

theorem mem_take_iff_prev {S : List ℤ} (hS : S.Pairwise (· ≤ ·)) {idx : ℕ} (hi : idx < S.length) :
    S[idx] ∈ S.take idx ↔ ∃ h : 0 < idx, S[idx - 1] = S[idx] := by
  constructor
  · intro hm
    obtain ⟨t, ht, hteq⟩ := List.getElem_of_mem hm
    simp only [List.length_take] at ht
    have ht' : t < idx := by omega
    rw [List.getElem_take] at hteq
    refine ⟨by omega, ?_⟩
    have h1 : S[t] ≤ S[idx - 1] := by
      rcases Nat.lt_or_ge t (idx - 1) with h | h
      · exact List.pairwise_iff_getElem.1 hS t (idx - 1) (by omega) (by omega) h
      · have : t = idx - 1 := by omega
        subst this; exact le_rfl
    have h2 : S[idx - 1] ≤ S[idx] :=
      List.pairwise_iff_getElem.1 hS (idx - 1) idx (by omega) hi (by omega)
    rw [hteq] at h1
    exact le_antisymm h2 h1
  · rintro ⟨h0, heq⟩
    rw [← heq]
    exact List.mem_iff_getElem.2 ⟨idx - 1, by simp; omega, by simp⟩

theorem cntTake_succ {n : ℕ} {S : List ℤ} {idx : ℕ}
    (hi : idx < S.length) (e : ℕ) :
    cntTake n S (idx + 1) e = cntTake n S idx e +
      (if S[idx] ∉ S.take idx ∧ S[idx] / (n : ℤ) = (e : ℤ) then 1 else 0) := by
  classical
  unfold cntTake
  rw [List.take_add_one, List.getElem?_eq_getElem hi]
  simp only [Option.toList_some, List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
    insert_empty_eq, Finset.union_singleton]
  rw [Finset.filter_insert]
  by_cases hm : S[idx] ∈ S.take idx
  · have : S[idx] ∈ (S.take idx).toFinset := List.mem_toFinset.2 hm
    by_cases hp : S[idx] / (n : ℤ) = (e : ℤ)
    · have hf : S[idx] ∈ (S.take idx).toFinset.filter fun v => v / (n : ℤ) = (e : ℤ) :=
        Finset.mem_filter.2 ⟨this, hp⟩
      simp [hp, hm, Finset.insert_eq_of_mem hf]
    · simp [hp]
  · by_cases hp : S[idx] / (n : ℤ) = (e : ℤ)
    · rw [if_pos hp, if_pos (⟨hm, hp⟩ : _ ∧ _), Finset.card_insert_of_notMem]
      simp [hm]
    · simp [hp]

theorem tKey_div {n : ℕ} {t : ℕ × ℕ × ℕ} (ht : t.2.2 < n) :
    tKey n t / (n : ℤ) = ((t.1 * n + t.2.1 : ℕ) : ℤ) := by
  unfold tKey
  rw [← Int.natCast_div]
  congr 1
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt ht, Nat.zero_add]

theorem tKey_inj {n : ℕ} {t u : ℕ × ℕ × ℕ} (ht : t.2.1 < n ∧ t.2.2 < n)
    (hu : u.2.1 < n ∧ u.2.2 < n) (h : tKey n t = tKey n u) : t = u := by
  unfold tKey at h
  have h' : (t.1 * n + t.2.1) * n + t.2.2 = (u.1 * n + u.2.1) * n + u.2.2 := by exact_mod_cast h
  have e1 : t.2.2 = u.2.2 := by
    have := congrArg (· % n) h'
    simp only [Nat.mul_add_mod_self_right] at this
    rwa [Nat.mod_eq_of_lt ht.2, Nat.mod_eq_of_lt hu.2] at this
  have h2 : t.1 * n + t.2.1 = u.1 * n + u.2.1 := by
    rw [e1] at h'
    exact Nat.eq_of_mul_eq_mul_right (by omega) (by omega : (t.1 * n + t.2.1) * n = (u.1 * n + u.2.1) * n)
  have e2 : t.2.1 = u.2.1 := by
    have := congrArg (· % n) h2
    simp only [Nat.mul_add_mod_self_right] at this
    rwa [Nat.mod_eq_of_lt ht.1, Nat.mod_eq_of_lt hu.1] at this
  have e3 : t.1 = u.1 := by
    rw [e2] at h2
    exact Nat.eq_of_mul_eq_mul_right (by omega) (by omega : t.1 * n = u.1 * n)
  obtain ⟨a, b, c⟩ := t
  obtain ⟨a', b', c'⟩ := u
  simp_all

theorem cntTake_full {n : ℕ} {L : List (ℕ × ℕ × ℕ)} {S : List ℤ}
    (hlt : ∀ t ∈ L, t.1 < n ∧ t.2.1 < n ∧ t.2.2 < n) (hP : S.Perm (L.map (tKey n)))
    {e : ℕ} (he : e < n * n) :
    cntTake n S S.length e = ((L.toFinset).filter fun t => t.1 = e / n ∧ t.2.1 = e % n).card := by
  classical
  unfold cntTake
  rw [List.take_length, List.toFinset_eq_of_perm _ _ hP, show (L.map (tKey n)).toFinset = L.toFinset.image (tKey n) from by ext; simp, Finset.filter_image,
    Finset.card_image_of_injOn]
  · congr 1
    apply Finset.filter_congr
    intro t ht
    have h := hlt t (List.mem_toFinset.1 ht)
    show tKey n t / (n : ℤ) = (e : ℤ) ↔ _
    rw [tKey_div h.2.2]
    have hn : 0 < n := by omega
    constructor
    · intro hq
      have hq' : t.1 * n + t.2.1 = e := by exact_mod_cast hq
      subst hq'
      refine ⟨?_, ?_⟩
      · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt h.2.1, Nat.zero_add]
      · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h.2.1]
    · rintro ⟨h1, h2⟩
      have : t.1 * n + t.2.1 = e := by rw [h1, h2, Nat.div_add_mod']
      exact_mod_cast this
  · intro t ht u hu h
    have h1 := hlt t (List.mem_toFinset.1 (Finset.mem_filter.1 ht).1)
    have h2 := hlt u (List.mem_toFinset.1 (Finset.mem_filter.1 hu).1)
    exact tKey_inj h1.2 h2.2 h



theorem encTriples_length (L : List (ℕ × ℕ × ℕ)) : (encTriples L).length = 3 * L.length := by
  induction L with
  | nil => simp [encTriples]
  | cons t L ih =>
    simp only [encTriples, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    rw [ih]; ring

theorem encTriples_get (L : List (ℕ × ℕ × ℕ)) {j : ℕ} (hj : j < L.length) :
    (encTriples L).getD (3 * j) 0 = (L[j].1 : ℤ) ∧ (encTriples L).getD (3 * j + 1) 0 = (L[j].2.1 : ℤ) ∧
      (encTriples L).getD (3 * j + 2) 0 = (L[j].2.2 : ℤ) := by
  induction L generalizing j with
  | nil => simp at hj
  | cons t L ih =>
    cases j with
    | zero => simp [encTriples]
    | succ j =>
      have h := ih (j := j) (by simpa using hj)
      have e : encTriples (t :: L) = [(t.1 : ℤ), t.2.1, t.2.2] ++ encTriples L := by
        simp [encTriples]
      rw [e]
      simp only [List.getD_eq_getElem?_getD] at h ⊢
      rw [show 3 * (j + 1) = 3 + 3 * j by ring, show 3 + 3 * j + 1 = 3 + (3 * j + 1) by ring,
        show 3 + 3 * j + 2 = 3 + (3 * j + 2) by ring]
      simp only [List.getElem?_append_right (by simp : [(t.1 : ℤ), t.2.1, t.2.2].length ≤ 3 + 3 * j),
        List.getElem?_append_right (by simp : [(t.1 : ℤ), t.2.1, t.2.2].length ≤ 3 + (3 * j + 1)),
        List.getElem?_append_right (by simp : [(t.1 : ℤ), t.2.1, t.2.2].length ≤ 3 + (3 * j + 2))]
      simpa using h

end Modular
end APSPResearch

end
end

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
# R4-N3 tally (native): `modTally_rate`

`tally(n, N, tr, out, fr)`:
1. `nn := n*n`; the key `(i n + j) n + k` of every triple goes to the cell `fr + t`;
2. merge sort of the `N` keys (scratch: the `N` cells from `fr + N`);
3. the `n²` tallies are set to 0;
4. one scan over the sorted keys with the current cell `c` and its bound `(c+1) n`: a key below the
   bound that differs from its predecessor adds one to cell `c`; a key at or above the bound moves
   to the next cell.  At most `N + n²` rounds.
-/

namespace APSPResearch
namespace Modular

open Light

/-! ## The program -/

/-- The key of triple number `v 5`. -/
def tallyKeyE : Expr :=
  ((M (v 2 +' (v 5 +' v 5 +' v 5)) *' v 0 +' M (v 2 +' (v 5 +' v 5 +' v 5) +' k 1)) *' v 0) +'
    M (v 2 +' (v 5 +' v 5 +' v 5) +' k 2)

/-- One round of the scan.  Locals: 5 position, 6 cell, 7 bound of the cell, 8 previous key. -/
def tallyScanRound : Stmt :=
  .ite (M (v 4 +' v 5) <' v 7)
    (.ite (M (v 4 +' v 5) =' v 8) .skip (.store (v 3 +' v 6) (M (v 3 +' v 6) +' k 1)) ;;
      .set 8 (M (v 4 +' v 5)) ;; .set 5 (v 5 +' k 1))
    (.set 6 (v 6 +' k 1) ;; .set 7 (v 7 +' v 0))

/-- `tally(n, N, tr, out, fr)`. -/
def tallyBody (pSort : ℕ) : Stmt :=
  .set 10 (v 0 *' v 0) ;;
  pass 5 (v 1) (v 4) tallyKeyE ;;
  .call pSort [v 1, v 4, v 4 +' v 1] 9 ;;
  pass 5 (v 10) (v 3) (k 0) ;;
  .set 5 (k 0) ;; .set 6 (k 0) ;; .set 7 (v 0) ;; .set 8 (k 0 -' k 1) ;;
  .while (v 5 <' v 1) tallyScanRound ;;
  .set 0 (k 0)

/-- The whole program: tally, then merge sort with its helpers. -/
def tallyProg : Program := [tallyBody 1, sortBody 1 2 3 4, halfBody, mergeBody, copyBody]

/-! ## The scan -/

/-- The previous key at position `idx`, `-1` at the start. -/
def prevKey (S : List ℤ) (idx : ℕ) : ℤ := if idx = 0 then -1 else S.getD (idx - 1) 0

/-- The scan state: position `idx`, cell `c` with bound `b = (c+1) n`. -/
def scanLocs (n N tr out fr : ℕ) (j9 : ℤ) (S : List ℤ) (idx c b : ℕ) : List ℤ :=
  [(n : ℤ), N, tr, out, fr, idx, c, b, prevKey S idx, j9, (n * n : ℕ)]

structure ScanInv (n N out fr : ℕ) (S : List ℤ) (μ : ℕ → ℤ) (idx c b : ℕ) (μ' : ℕ → ℤ) :
    Prop where
  idx_le : idx ≤ N
  c_lt : c < n * n
  b_eq : b = (c + 1) * n
  c_le : ∀ h : idx < S.length, ((c * n : ℕ) : ℤ) ≤ S[idx]
  seg : Seg μ' fr S
  cnt : ∀ e < n * n, μ' (out + e) = cntTake n S idx e
  same : SameOutside μ μ' out (n * n)

theorem cntTake_le (n : ℕ) (S : List ℤ) (idx e : ℕ) : cntTake n S idx e ≤ idx := by
  unfold cntTake
  calc _ ≤ (S.take idx).toFinset.card := Finset.card_filter_le _ _
    _ ≤ (S.take idx).length := List.toFinset_card_le _
    _ ≤ idx := by simp

theorem prevKey_succ {S : List ℤ} {idx : ℕ} (hi : idx < S.length) :
    prevKey S (idx + 1) = S[idx] := by
  simp [prevKey, List.getElem?_eq_getElem hi]

theorem prevKey_iff_mem {S : List ℤ} (hS : S.Pairwise (· ≤ ·)) {idx : ℕ} (hi : idx < S.length)
    (h0 : 0 ≤ S[idx]) : S[idx] = prevKey S idx ↔ S[idx] ∈ S.take idx := by
  rw [mem_take_iff_prev hS hi]
  unfold prevKey
  split_ifs with h
  · subst h; constructor
    · intro h; omega
    · rintro ⟨h, _⟩; omega
  · rw [List.getD_eq_getElem _ _ (by omega)]
    constructor
    · intro h'; exact ⟨by omega, h'.symm⟩
    · rintro ⟨_, h'⟩; exact h'.symm

theorem cnt_div_eq {n c : ℕ} {key : ℤ} (hn : 1 ≤ n) (h1 : ((c * n : ℕ) : ℤ) ≤ key)
    (h2 : key < (((c + 1) * n : ℕ) : ℤ)) : key / (n : ℤ) = (c : ℤ) := by
  rw [Int.ediv_eq_iff_of_pos (by omega)]
  push_cast at h1 h2
  constructor <;> nlinarith

theorem tally_round_ends {lim : Limits} {P : Program} {d : ℕ} {n N tr out fr : ℕ} {j9 : ℤ}
    {S : List ℤ} {μ μ' : ℕ → ℤ} {idx c b : ℕ}
    (hS : S.Pairwise (· ≤ ·)) (hlen : S.length = N)
    (hrange : ∀ v ∈ S, 0 ≤ v ∧ v < ((n * n * n : ℕ) : ℤ))
    (hout : out + n * n ≤ fr) (hspace : fr + N ≤ lim.space) (hw : (lim.space : ℤ) ≤ lim.word)
    (hword : ((n * n * n + n + N + 2 : ℕ) : ℤ) ≤ lim.word) (hn : 1 ≤ n)
    (hI : ScanInv n N out fr S μ idx c b μ') (hidx : idx < N) :
    Ends lim P d tallyScanRound ⟨frame (scanLocs n N tr out fr j9 S idx c b), μ'⟩
      tallyScanRound.blockCost fun σ' => ∃ idx' c' b' μ'',
        σ' = ⟨frame (scanLocs n N tr out fr j9 S idx' c' b'), μ''⟩ ∧
        ScanInv n N out fr S μ idx' c' b' μ'' ∧ (N - idx') + (n * n - c') < (N - idx) + (n * n - c) := by
  have hi : idx < S.length := by omega
  have hk : μ' (fr + idx) = S[idx] := hI.seg.get hi
  have hkr := hrange _ (List.getElem_mem hi)
  have hcn := hI.c_le hi
  have hb := hI.b_eq
  have hc := hI.c_lt
  have hnn : n * n * n = n * n * n := rfl
  have hcnle : (c + 1) * n ≤ n * n * n := by nlinarith
  have hcntle : ∀ e, cntTake n S idx e ≤ idx := cntTake_le n S idx
  have hcntc := hI.cnt c hc
  have hcc := hcntle c
  unfold tallyScanRound
  light_if hlt hge : S[idx] < (b : ℤ) using scanLocs, hk
  · light_if heq hne : S[idx] = prevKey S idx using scanLocs, hk
    · light_set S[idx] using scanLocs, hk
      light_set ((idx : ℤ) + 1) using scanLocs, hk
      have hmem := (prevKey_iff_mem hS hi hkr.1).1 heq
      refine ⟨idx + 1, c, b, μ', ?_, ⟨by omega, hc, hb, fun h => ?_, hI.seg, fun e he => ?_, hI.same⟩,
        by omega⟩
      · simp [scanLocs, prevKey_succ hi]
      · exact hcn.trans (List.pairwise_iff_getElem.1 hS idx (idx + 1) hi h (by omega))
      · rw [hI.cnt e he, cntTake_succ hi, if_neg (fun h => h.1 hmem)]; simp
    · have hnm : S[idx] ∉ S.take idx := fun h => hne ((prevKey_iff_mem hS hi hkr.1).2 h)
      have hdiv : S[idx] / (n : ℤ) = (c : ℤ) := cnt_div_eq hn hcn (by rw [← hb]; exact hlt)
      have hcw : ((cntTake n S idx c : ℕ) : ℤ) + 1 ≤ lim.word := by
        have : ((cntTake n S idx c : ℕ) : ℤ) ≤ idx := by exact_mod_cast hcc
        push_cast at hword; omega
      light_store (out + c) ((cntTake n S idx c : ℤ) + 1) using scanLocs, hk, hcntc
      have hk2 : Function.update μ' (out + c) ((cntTake n S idx c : ℤ) + 1) (fr + idx) = S[idx] := by
        rw [Function.update_of_ne (by omega)]; exact hk
      light_set S[idx] using scanLocs, hk2
      light_set ((idx : ℤ) + 1) using scanLocs, hk
      refine ⟨idx + 1, c, b, _, ?_, ⟨by omega, hc, hb, fun h => ?_, fun i hi' => ?_, fun e he => ?_,
        SameOn.write hI.same (show ¬ Outside out (n * n) (out + c) by omega)
          ((cntTake n S idx c : ℤ) + 1)⟩, by omega⟩
      · simp [scanLocs, prevKey_succ hi]
      · exact hcn.trans (List.pairwise_iff_getElem.1 hS idx (idx + 1) hi h (by omega))
      · rw [Function.update_of_ne (by omega)]; exact hI.seg i hi'
      · rw [cntTake_succ hi]
        by_cases hec : e = c
        · subst hec
          rw [Function.update_self, if_pos ⟨hnm, hdiv⟩]; push_cast; rfl
        · rw [Function.update_of_ne (by omega), hI.cnt e he, if_neg (fun h => hec (by
            have := h.2; rw [hdiv] at this; exact_mod_cast this.symm))]
          simp
  · have hge' : ((b : ℕ) : ℤ) ≤ S[idx] := by omega
    have hc1 : c + 1 < n * n := by
      have h1 : (((c + 1) * n : ℕ) : ℤ) < ((n * n * n : ℕ) : ℤ) := by rw [← hb]; omega
      have h2 : (c + 1) * n < n * n * n := by exact_mod_cast h1
      by_contra hcon
      have : n * n * n ≤ (c + 1) * n := Nat.mul_le_mul_right _ (by omega)
      omega
    have hbn : b + n ≤ n * n * n := by
      have : (c + 2) * n ≤ n * n * n := Nat.mul_le_mul_right _ (by omega)
      rw [hb]; nlinarith
    have hbnz : ((b : ℤ) + n) ≤ lim.word :=
      le_trans (by exact_mod_cast (show b + n ≤ n * n * n + n + N + 2 by omega)) hword
    light_set ((c : ℤ) + 1) using scanLocs, hk
    light_set ((b : ℤ) + n) using scanLocs, hk
    refine ⟨idx, c + 1, b + n, μ', ?_, ⟨by omega, hc1, by rw [hb]; ring, fun _ => ?_, hI.seg,
      hI.cnt, hI.same⟩, by omega⟩
    · simp [scanLocs]
    · have : (c + 1) * n = b := hb.symm
      rw [this]; exact hge'

/-- The cost of one round of the scan. -/
def tallyRoundCost : ℕ := tallyScanRound.blockCost

theorem tally_scan_ends {lim : Limits} {P : Program} {d : ℕ} {n N tr out fr : ℕ} {j9 : ℤ}
    {S : List ℤ} {μ : ℕ → ℤ}
    (hS : S.Pairwise (· ≤ ·)) (hlen : S.length = N)
    (hrange : ∀ v ∈ S, 0 ≤ v ∧ v < ((n * n * n : ℕ) : ℤ))
    (hout : out + n * n ≤ fr) (hspace : fr + N ≤ lim.space) (hw : (lim.space : ℤ) ≤ lim.word)
    (hword : ((n * n * n + n + N + 2 : ℕ) : ℤ) ≤ lim.word) (hn : 1 ≤ n)
    (hseg : Seg μ fr S) (hzero : ∀ e < n * n, μ (out + e) = 0) :
    Ends lim P d (.while (v 5 <' v 1) tallyScanRound)
      ⟨frame (scanLocs n N tr out fr j9 S 0 0 n), μ⟩
      ((N + n * n) * (4 + tallyRoundCost) + 4)
      fun σ => ∃ c b, σ.loc = frame (scanLocs n N tr out fr j9 S N c b) ∧
        (∀ e < n * n, σ.mem (out + e) = cntTake n S N e) ∧ SameOutside μ σ.mem out (n * n) := by
  refine Ends.whileVariant
    (fun σ => ∃ idx c b μ', σ = ⟨frame (scanLocs n N tr out fr j9 S idx c b), μ'⟩ ∧
      ScanInv n N out fr S μ idx c b μ')
    (fun σ => (N - (σ.loc 5).toNat) + (n * n - (σ.loc 6).toNat)) tallyRoundCost
    ⟨0, 0, n, μ, rfl, ⟨by omega, by nlinarith, by ring, fun h => by
      have := (hrange _ (List.getElem_mem h)).1; simpa using this, hseg,
      fun e he => by rw [hzero e he]; simp [cntTake], SameOn.refl⟩⟩ ?_ ?_ ?_ ?_
  · rintro _ ⟨idx, c, b, μ', rfl, -⟩
    simp
  · rintro _ ⟨idx, c, b, μ', rfl, hI⟩ hc
    have hidx : idx < N := by simpa [scanLocs] using hc
    refine (tally_round_ends hS hlen hrange hout hspace hw hword hn hI hidx).mono le_rfl ?_
    rintro _ ⟨idx', c', b', μ'', rfl, hI', hlt⟩
    refine ⟨⟨idx', c', b', μ'', rfl, hI'⟩, ?_⟩
    simpa [scanLocs] using hlt
  · rintro _ ⟨idx, c, b, μ', rfl, hI⟩ hc
    have hidx : idx = N := by
      have := hI.idx_le
      have : ¬ idx < N := by simpa [scanLocs] using hc
      omega
    subst hidx
    exact ⟨c, b, rfl, hI.cnt, hI.same⟩
  · simp [scanLocs, tallyRoundCost]

theorem tallyKeyE_gives {lim : Limits} {loc μ : ℕ → ℤ} {n tr j a b c : ℕ}
    (h0 : loc 0 = n) (h2 : loc 2 = tr) (h5 : loc 5 = j)
    (ha : μ (tr + 3 * j) = a) (hb : μ (tr + 3 * j + 1) = b) (hc : μ (tr + 3 * j + 2) = c)
    (han : a < n) (hbn : b < n) (hcn : c < n)
    (haddr : tr + 3 * j + 2 < lim.space) (hw : (lim.space : ℤ) ≤ lim.word)
    (hword : ((n * n * n : ℕ) : ℤ) ≤ lim.word) (h2w : 2 ≤ lim.word) :
    tallyKeyE.Gives lim ⟨loc, μ⟩ (tKey n (a, b, c)) := by
  have e0 : ((tr : ℤ) + ((j : ℤ) + j + j)).toNat = tr + 3 * j := by omega
  have e1 : ((tr : ℤ) + ((j : ℤ) + j + j) + 1).toNat = tr + 3 * j + 1 := by omega
  have e2 : ((tr : ℤ) + ((j : ℤ) + j + j) + 2).toNat = tr + 3 * j + 2 := by omega
  have p1 : a * n + b < n * n := by nlinarith
  have p2 : (a * n + b) * n + c < n * n * n := by nlinarith
  have p1' : a * n ≤ n * n := by nlinarith
  have q1 : ((a : ℤ) * n) ≤ n * n * n := by exact_mod_cast (by nlinarith : a * n ≤ n * n * n)
  have q2 : ((a : ℤ) * n + b) ≤ n * n * n := by exact_mod_cast (by nlinarith : a * n + b ≤ n * n * n)
  have q3 : ((a : ℤ) * n + b) * n ≤ n * n * n := by
    exact_mod_cast (by nlinarith : (a * n + b) * n ≤ n * n * n)
  have q4 : ((a : ℤ) * n + b) * n + c ≤ n * n * n := by exact_mod_cast p2.le
  push_cast at hword
  have z1 : (0 : ℤ) ≤ (a : ℤ) * n := by positivity
  have z3 : (0 : ℤ) ≤ ((a : ℤ) * n + b) * n := by positivity
  simp only [tallyKeyE, Expr.Gives, Expr.Safe, Expr.val, Op.eval, h0, h2, h5, e0, e1, e2, ha, hb, hc,
    Limits.Addr, tKey, abs_le, Nat.cast_one, Nat.cast_ofNat]
  push_cast
  simp only [true_and, and_true]
  clear p1 p2 p1' ha hb hc h0 h2 h5 e0 e1 e2
  and_intros <;> omega

@[simp] theorem tallyKeyE_cost : tallyKeyE.cost = 34 := rfl
@[simp] theorem tallyRoundCost_eq : tallyRoundCost = 33 := rfl

/-- Time of the tally program. -/
def tallyTime (n N : ℕ) : ℕ := 200 * (N + n * n) + sortTime N + 200

theorem tallyProg_procs (R : Program) : MergeSort.Procs (tallyProg ++ R) 1 2 3 4 :=
  ⟨by simp [tallyProg], by simp [tallyProg], by simp [tallyProg], by simp [tallyProg]⟩

theorem tally_meets {R : Program} {lim : Limits} {d : ℕ} (x : TallyInst) {μ : ℕ → ℤ} {fr : ℕ}
    (hpre : x.Pre μ fr) (hw : (lim.space : ℤ) ≤ lim.word)
    (hword : ((x.n * x.n * x.n + x.n + x.N + 2 : ℕ) : ℤ) ≤ lim.word) (h100 : (100 : ℤ) ≤ lim.word)
    (hspace : fr + 2 * x.N ≤ lim.space) (hdepth : d + Nat.clog 2 x.N + 2 ≤ lim.depth) :
    Meets lim (tallyProg ++ R) 0 d (tallyTask.args x ++ [(fr : ℤ)]) μ (tallyTime x.n x.N)
      (tallyTask.Post x μ fr) := by
  obtain ⟨n, N, tr, out, L⟩ := x
  obtain ⟨hn, hlen, hseg, hlt, hbelow, hbelowOut⟩ := hpre
  simp only at hn hlen hseg hlt hbelow hbelowOut hword hspace hdepth ⊢
  have C := tallyProg_procs R
  simp only [tallyTask, List.cons_append, List.nil_append]
  apply Meets.of_body (body := tallyBody 1) (by simp [tallyProg])
  unfold tallyBody tallyTime
  have hnnw : ((n * n : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by nlinarith :
    n * n ≤ n * n * n + n + N + 2)) hword
  have hnnw' : (n : ℤ) * n ≤ lim.word := by exact_mod_cast hnnw
  light_set ((n * n : ℕ) : ℤ)
  subst hlen
  have hencLen := encTriples_length L
  have hnnn : ((n * n * n : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (by omega : n * n * n ≤ n * n * n + n + L.length + 2)) hword
  let kf : ℕ → ℤ := fun j => tKey n (L.getD j (0, 0, 0))
  light_head
  refine Ends.next (L.length * (tallyKeyE.cost + 12) + 6)
    (Ends.pass (c := 5) (x := 1) (y := 4) (n := L.length) (dst := fr) kf ?_ ?_ hw (by omega)
      (by simp) (by simp) (hT := le_rfl)) ?_
  · intro j hj
    have hr := encTriples_get L hj
    have hm (r : ℕ) (hr3 : r < 3) : wrote μ fr kf j (tr + 3 * j + r) = (encTriples L).getD (3 * j + r) 0 := by
      rw [wrote_rest (by omega), ← hseg.getD (by omega) 0, Nat.add_assoc]
    have g := tallyKeyE_gives (lim := lim) (loc := Function.update (frame (setLocal
      [(n : ℤ), L.length, tr, out, fr] 10 ((n * n : ℕ) : ℤ))) 5 j) (n := n) (tr := tr) (j := j)
      (a := L[j].1) (b := L[j].2.1) (c := L[j].2.2) (by simp) (by simp) (by simp)
      (μ := wrote μ fr kf j)
      (by rw [show tr + 3 * j = tr + 3 * j + 0 by rfl, hm 0 (by omega)]; exact hr.1)
      (by rw [hm 1 (by omega)]; exact hr.2.1)
      (by rw [hm 2 (by omega)]; exact hr.2.2)
      (hlt _ (List.getElem_mem hj)).1 (hlt _ (List.getElem_mem hj)).2.1 (hlt _ (List.getElem_mem hj)).2.2
      (by omega) hw hnnn (by omega)
    refine ⟨g.1, g.2.trans ?_⟩
    simp [kf, List.getElem?_eq_getElem hj]
  · rw [update_frame_setLocal]
    have hsegK : Seg (wrote μ fr kf L.length) fr (L.map (tKey n)) :=
      seg_wrote (by simp) (fun i hi => by
        simp only [List.length_map] at hi
        simp [kf, List.getElem?_eq_getElem hi])
    have hsort := sort_meets C hw (by omega) hsegK (a := fr) (fr := fr + L.length) (by simp)
      (by simp; omega) (d + 1) (by simp; omega)
    simp only [List.length_map] at hsort
    light_call hsort with r μ₂ ⟨⟨S, hSseg, hSperm, hSsort⟩, hk₂⟩
    light_head
    refine Ends.next (n * n * ((k 0).cost + 12) + 6)
      (Ends.pass (c := 5) (x := 10) (y := 3) (n := n * n) (dst := out) (fun _ => 0) ?_ ?_ hw
        (by omega) (by simp) (by simp) (hT := le_rfl)) ?_
    · intro j hj; simp; omega
    · rw [update_frame_setLocal]
      light_set (0 : ℤ)
      light_set (0 : ℤ)
      light_set (n : ℤ)
      light_set (-1 : ℤ)
      have hSlen : S.length = L.length := by simpa using hSperm.length_eq
      have hrange : ∀ v ∈ S, 0 ≤ v ∧ v < ((n * n * n : ℕ) : ℤ) := by
        intro v hv
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 (hSperm.mem_iff.1 hv)
        obtain ⟨h1, h2, h3⟩ := hlt t ht
        refine ⟨Int.natCast_nonneg _, ?_⟩
        unfold tKey
        have : (t.1 * n + t.2.1) * n + t.2.2 < n * n * n := by nlinarith
        exact_mod_cast this
      have hseg3 : Seg (wrote μ₂ out (fun _ => 0) (n * n)) fr S := fun i hi => by
        rw [wrote_rest (by omega)]; exact hSseg i hi
      have hzero : ∀ e < n * n, wrote μ₂ out (fun _ => 0) (n * n) (out + e) = 0 :=
        fun e he => wrote_done he
      have hword' : ((n * n * n + n + S.length + 2 : ℕ) : ℤ) ≤ lim.word := by rwa [hSlen]
      have hscan := tally_scan_ends (P := tallyProg ++ R) (d := d) (tr := tr) (j9 := r) hSsort hSlen
        hrange hbelowOut (by omega) hw (by rw [hSlen] at hword'; exact hword) hn hseg3 hzero
      light_piece hscan with ⟨loc, mem⟩ ⟨c, b, hloc, hcnt, hsame⟩
      simp only at hloc hcnt hsame
      subst hloc
      light_set (0 : ℤ)
      refine ⟨fun i hi => ?_, ?_⟩
      · simp only [List.length_map, List.length_range] at hi
        show mem (out + i) = _
        rw [hcnt i hi, ← hSlen, cntTake_full hlt hSperm hi]
        simp [tallyAt]
      · intro x ⟨hx1, hx2⟩
        show mem x = μ x
        rw [hsame x hx2, wrote_rest hx2, hk₂ x ⟨by omega, by omega⟩, wrote_rest (by omega)]
    · light_time
  · light_time

end Modular
end APSPResearch

namespace APSPResearch
namespace Modular

open Light

/-- The need of the tally program: words up to `2^7 ((n+1)(N+1))^3`, `2N` scratch cells, and the
depth of the merge sort. -/
def tallyNeed : List ℕ → Need
  | [n, N] => ⟨2 ^ 7 * ((n + 1) * (N + 1)) ^ 3, 2 * N, Nat.clog 2 N + 2⟩
  | _ => ⟨0, 0, 0⟩

def tallyT : List ℕ → ℕ
  | [n, N] => tallyTime n N
  | _ => 0

theorem clog_le_log_succ (N : ℕ) : Nat.clog 2 N ≤ Nat.log 2 N + 1 :=
  Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by norm_num) N).le

theorem tallyNeed_poly : PolyNeedN tallyNeed := by
  refine ⟨7, 3, fun ps => ?_⟩
  match ps with
  | [n, N] =>
    simp only [tallyNeed, polyBound, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one]
    have h1 : 1 ≤ ((n + 1) * (N + 1)) ^ 3 := Nat.one_le_pow _ _ (by positivity)
    have h2 : N + 1 ≤ (n + 1) * (N + 1) := Nat.le_mul_of_pos_left _ (by omega)
    have h3 : (n + 1) * (N + 1) ≤ ((n + 1) * (N + 1)) ^ 3 :=
      Nat.le_self_pow (by norm_num) _
    have h4 := clog_le_log_succ N
    have h5 : Nat.log 2 N ≤ N := by
      rcases Nat.eq_zero_or_pos N with h | h
      · subst h; simp
      · exact (Nat.log_lt_self 2 (by omega)).le
    generalize ((n + 1) * (N + 1)) ^ 3 = X at h1 h3 ⊢
    generalize (n + 1) * (N + 1) = Y at h2 h3
    refine ⟨le_rfl, by omega, by omega⟩
  | [] => simp [tallyNeed]
  | [_] => simp [tallyNeed]
  | _ :: _ :: _ :: _ => simp [tallyNeed]

theorem tally_solves : SolvesN tallyTask tallyProg 0 tallyT tallyNeed := by
  refine ⟨tallyBody 1, rfl, fun R lim d x μ fr hpre hok => ?_⟩
  obtain ⟨hw, hc, hsp, hd⟩ := hok
  simp only [tallyTask, tallyNeed] at hw hc hsp hd
  have hn := hpre.n_pos
  have hX : x.n * x.n * x.n + x.n + x.N + 2 ≤ 2 ^ 7 * ((x.n + 1) * (x.N + 1)) ^ 3 := by
    have a1 : x.n * x.n * x.n ≤ ((x.n + 1) * (x.N + 1)) ^ 3 := by
      have : x.n ≤ (x.n + 1) * (x.N + 1) := by nlinarith
      calc x.n * x.n * x.n = x.n ^ 3 := by ring
        _ ≤ _ := Nat.pow_le_pow_left this 3
    have a2 : x.n + x.N + 2 ≤ 2 * ((x.n + 1) * (x.N + 1)) ^ 3 := by
      have : x.n + x.N + 2 ≤ 2 * ((x.n + 1) * (x.N + 1)) := by nlinarith
      have h3 : (x.n + 1) * (x.N + 1) ≤ ((x.n + 1) * (x.N + 1)) ^ 3 :=
        Nat.le_self_pow (by norm_num) _
      omega
    omega
  have hword : ((x.n * x.n * x.n + x.n + x.N + 2 : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast hX) hw
  have h100 : (100 : ℤ) ≤ lim.word := by
    have : (100 : ℕ) ≤ 2 ^ 7 * ((x.n + 1) * (x.N + 1)) ^ 3 := by
      have : 1 ≤ ((x.n + 1) * (x.N + 1)) ^ 3 := Nat.one_le_pow _ _ (by positivity)
      omega
    exact le_trans (by exact_mod_cast this) hw
  obtain ⟨body, hb, he⟩ := tally_meets (R := R) x hpre hsp hword h100 hc (by omega)
  simp [tallyProg] at hb
  subst hb
  exact he

theorem tallyT_le (n N : ℕ) :
    tallyT [n, N] ≤ 400 * ((N + n * n + 1) * (Nat.log 2 (N + n * n) + 1)) := by
  simp only [tallyT, tallyTime, sortTime]
  have h1 : Nat.clog 2 N ≤ Nat.log 2 (N + n * n) + 1 :=
    (clog_le_log_succ N).trans (by gcongr; omega)
  have h2 : N * Nat.clog 2 N ≤ (N + n * n + 1) * (Nat.log 2 (N + n * n) + 1) :=
    Nat.mul_le_mul (by omega) h1
  have h3 : N + n * n + 1 ≤ (N + n * n + 1) * (Nat.log 2 (N + n * n) + 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  omega

theorem modTally_rate_done : stub_pi% @modTally_rate.stmt :=
  ⟨tallyProg, 0, tallyT, tallyNeed, tally_solves, tallyNeed_poly, 400, tallyT_le⟩

end Modular
end APSPResearch

end
end

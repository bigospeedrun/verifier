module

public import Submission.M10
public import Submission.M110
public import Submission.M111
public import Submission.M117
public import Submission.M149
public meta import Submission.M3
public import Submission.M35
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
# Shared-rows 2.8532298, S1c: reads of the capped instance and the output (`ModSr2CapRecOut`)

The recovery loop runs on the reads `r < eOff numR` of the capped instance itself. A read `r`
belongs to row `sr2crRowOf csr r` (the `v` with `eOff v ≤ r < eOff (v+1)`); its key is
`(eI r, eD r)`. Here:
* `sr2crRowOf` and its characterisation;
* the `READ_BLK` builder `sr2crReadBlkBody` (`READ_BLK[r] := sr2crRowOf r`);
* the read facts that the output decoder `srKnownToSubSols_ends` needs (injective, sound,
  complete), and `sr2cr_decode_post`: decoder output ⇒ `sr2fsPost`-style list facts.
-/

namespace APSPResearch.Modular.SharedRows

open Light
open scoped BigOperators

section rowOf
variable {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}

theorem sr2cr_rowOf_ex (csr : SrListCsr inst μ) (r : Fin (csr.eOff numR)) :
    ∃ v, r.val < csr.eOff (v + 1) := by
  rcases Nat.eq_zero_or_pos numR with h | h
  · exfalso; have h1 := r.isLt; have h2 := csr.heOff_zero; subst h; omega
  · exact ⟨numR - 1, by rw [Nat.sub_add_cancel h]; exact r.isLt⟩

/-- The row of read `r`. -/
noncomputable def sr2crRowOfN (csr : SrListCsr inst μ) (r : Fin (csr.eOff numR)) : ℕ :=
  Nat.find (sr2cr_rowOf_ex csr r)

theorem sr2crRowOfN_lt (csr : SrListCsr inst μ) (r : Fin (csr.eOff numR)) :
    sr2crRowOfN csr r < numR := by
  have h0 : 0 < numR := by
    rcases Nat.eq_zero_or_pos numR with h | h
    · exfalso; have h1 := r.isLt; have h2 := csr.heOff_zero; subst h; omega
    · exact h
  have : sr2crRowOfN csr r ≤ numR - 1 :=
    Nat.find_min' (sr2cr_rowOf_ex csr r) (by rw [Nat.sub_add_cancel h0]; exact r.isLt)
  omega

/-- The row of read `r`, as an index. -/
noncomputable def sr2crRowOf (csr : SrListCsr inst μ) (r : Fin (csr.eOff numR)) : Fin numR :=
  ⟨sr2crRowOfN csr r, sr2crRowOfN_lt csr r⟩

theorem sr2crRowOf_range (csr : SrListCsr inst μ) (r : Fin (csr.eOff numR)) :
    csr.eOff (sr2crRowOf csr r).val ≤ r.val ∧ r.val < csr.eOff ((sr2crRowOf csr r).val + 1) := by
  refine ⟨?_, Nat.find_spec (sr2cr_rowOf_ex csr r)⟩
  show csr.eOff (Nat.find (sr2cr_rowOf_ex csr r)) ≤ r.val
  rcases Nat.eq_zero_or_pos (Nat.find (sr2cr_rowOf_ex csr r)) with h | h
  · rw [h, csr.heOff_zero]; exact Nat.zero_le _
  · have := Nat.find_min (sr2cr_rowOf_ex csr r) (show Nat.find (sr2cr_rowOf_ex csr r) - 1 <
      Nat.find (sr2cr_rowOf_ex csr r) by omega)
    rw [Nat.sub_add_cancel h] at this
    omega

/-- A read lies in exactly the range of its row. -/
theorem sr2crRowOf_eq (csr : SrListCsr inst μ) (r : Fin (csr.eOff numR)) {v : ℕ} (hv : v < numR)
    (h1 : csr.eOff v ≤ r.val) (h2 : r.val < csr.eOff (v + 1)) : (sr2crRowOf csr r).val = v := by
  have hle : sr2crRowOfN csr r ≤ v := Nat.find_min' (sr2cr_rowOf_ex csr r) h2
  obtain ⟨a1, _⟩ := sr2crRowOf_range csr r
  show sr2crRowOfN csr r = v
  by_contra hne
  have hlt : sr2crRowOfN csr r + 1 ≤ v := by omega
  have := sr2cr_eOff_mono csr hlt (by omega)
  have := (sr2crRowOf_range csr r).2
  show False
  simp only [sr2crRowOf] at this
  omega

/-- The read keys are injective. -/
theorem sr2cr_read_inj (csr : SrListCsr inst μ) :
    Function.Injective fun r : Fin (csr.eOff numR) =>
      (sr2crRowOf csr r, csr.eI r.val, csr.eD r.val) := by
  intro r1 r2 h
  simp only [Prod.mk.injEq] at h
  obtain ⟨hv, hi, hd⟩ := h
  obtain ⟨a1, b1⟩ := sr2crRowOf_range csr r1
  obtain ⟨a2, b2⟩ := sr2crRowOf_range csr r2
  rw [hv] at a1 b1
  exact Fin.ext (csr.he_nodup (sr2crRowOf csr r2) r1.val r2.val a1 b1 a2 b2 hi hd)

/-- Reads are sound. -/
theorem sr2cr_read_mem (csr : SrListCsr inst μ) (r : Fin (csr.eOff numR)) :
    csr.eD r.val ∈ inst.E (sr2crRowOf csr r) (csr.eI r.val) := by
  obtain ⟨a1, b1⟩ := sr2crRowOf_range csr r
  exact csr.he_sound _ r.val a1 b1

/-- Reads are complete. -/
theorem sr2cr_read_surj (csr : SrListCsr inst μ) (v : Fin numR) (i : Fin numI)
    (d : ZMod (2 ^ w)) (hd : d ∈ inst.E v i) :
    ∃ r : Fin (csr.eOff numR), sr2crRowOf csr r = v ∧ csr.eI r.val = i ∧ csr.eD r.val = d := by
  obtain ⟨p, h1, h2, h3, h4⟩ := csr.he_complete v i d hd
  have hp : p < csr.eOff numR := lt_of_lt_of_le h2 (sr2cr_eOff_mono csr (by omega) le_rfl)
  refine ⟨⟨p, hp⟩, Fin.ext (sr2crRowOf_eq csr ⟨p, hp⟩ v.isLt h1 h2), h3, h4⟩

end rowOf

/-! ## The `READ_BLK` builder -/

/-- `READ_BLK[p] := v` for `eOff v ≤ p < eOff (v+1)`. Args `[numR, E_OFF, RB]`. -/
def sr2crReadBlkBody : Stmt :=
  .set 3 (k 0) ;;
  .while (v 3 <' v 0)
    (.set 4 (M (v 1 +' v 3)) ;; .set 5 (M (v 1 +' v 3 +' k 1)) ;;
     .while (v 4 <' v 5) (.store (v 2 +' v 4) (v 3) ;; .set 4 (v 4 +' k 1)) ;;
     .set 3 (v 3 +' k 1)) ;;
  .set 0 (k 0)

/-- Steps of the builder. -/
def sr2crReadBlkSteps (numR nReads : ℕ) : ℕ := 40 * numR + 20 * nReads + 20

/-- `eOff` telescopes. -/
theorem sr2cr_eOff_tel {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) : ∀ n ≤ numR,
    sr2bOff (fun v => csr.eOff (v + 1) - csr.eOff v) n = csr.eOff n := by
  intro n hn
  induction n with
  | zero => simp [csr.heOff_zero]
  | succ n ih =>
    rw [sr2bOff_succ, ih (by omega)]
    have := csr.heOff_mono n (by omega)
    omega

set_option maxHeartbeats 4000000 in
theorem sr2crReadBlk_meets {lim : Limits} {P : Program} {p d : ℕ}
    {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) {RB : ℕ}
    (hp : P[p]? = some sr2crReadBlkBody)
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (hEsp : csr.E_OFF + numR + 1 ≤ lim.space) (hRsp : RB + csr.eOff numR ≤ lim.space)
    (hdisj : RB + csr.eOff numR ≤ csr.E_OFF ∨ csr.E_OFF + numR + 1 ≤ RB) :
    Meets lim P p d [(numR : ℤ), (csr.E_OFF : ℤ), (RB : ℤ)] μ
      (sr2crReadBlkSteps numR (csr.eOff numR))
      (fun _ μ' => (∀ r : Fin (csr.eOff numR), μ' (RB + r.val) = ((sr2crRowOf csr r).val : ℤ)) ∧
        ∀ a, (a < RB ∨ RB + csr.eOff numR ≤ a) → μ' a = μ a) := by
  have heoM : ∀ v ≤ numR, μ (csr.E_OFF + v) = (csr.eOff v : ℤ) := csr.heOff_mem
  have hmono : ∀ v ≤ numR, csr.eOff v ≤ csr.eOff numR := fun v hv => sr2cr_eOff_mono csr hv le_rfl
  set len : ℕ → ℕ := fun v => csr.eOff (v + 1) - csr.eOff v with hlen
  have htel := sr2cr_eOff_tel csr
  refine Meets.of_body hp ?_
  unfold sr2crReadBlkBody sr2crReadBlkSteps
  let L0 : List ℤ := [(numR : ℤ), (csr.E_OFF : ℤ), (RB : ℤ)]
  let I (v : ℕ) (σ : State) : Prop := ∃ (a b : ℤ) (μ' : ℕ → ℤ),
    σ = ⟨frame (L0 ++ [(v : ℤ), a, b]), μ'⟩ ∧
    (∀ v' < v, ∀ q, csr.eOff v' ≤ q → q < csr.eOff (v' + 1) → μ' (RB + q) = (v' : ℤ)) ∧
    ∀ a, (a < RB ∨ RB + csr.eOff v ≤ a) → μ' a = μ a
  have hloop : Ends lim P d (.while (v 3 <' v 0)
      (.set 4 (M (v 1 +' v 3)) ;; .set 5 (M (v 1 +' v 3 +' k 1)) ;;
       .while (v 4 <' v 5) (.store (v 2 +' v 4) (v 3) ;; .set 4 (v 4 +' k 1)) ;;
       .set 3 (v 3 +' k 1)))
      ⟨frame (L0 ++ [0, 0, 0]), μ⟩
      (∑ v ∈ Finset.range numR, (3 + 1 + (30 + 15 * len v)) + 4) (I numR) := by
    refine Ends.while I numR (fun v => 30 + 15 * len v)
      ⟨0, 0, μ, by simp, fun _ h => absurd h (by omega), fun _ _ => rfl⟩ ?_ ?_
    · intro vv σ hv hI
      obtain ⟨a, b, μ', rfl, hi1, hi2⟩ := hI
      have hm1 := csr.heOff_mono vv hv
      have hm2 := hmono (vv + 1) (by omega)
      have hA : μ' ((csr.E_OFF : ℤ) + (vv : ℤ)).toNat = (csr.eOff vv : ℤ) := by
        rw [show ((csr.E_OFF : ℤ) + (vv : ℤ)).toNat = csr.E_OFF + vv by omega,
          hi2 _ (by rcases hdisj with h | h <;> omega)]
        exact heoM vv (by omega)
      have hB : μ' ((csr.E_OFF : ℤ) + (vv : ℤ) + 1).toNat = (csr.eOff (vv + 1) : ℤ) := by
        rw [show ((csr.E_OFF : ℤ) + (vv : ℤ) + 1).toNat = csr.E_OFF + (vv + 1) by omega,
          hi2 _ (by rcases hdisj with h | h <;> omega)]
        exact heoM (vv + 1) (by omega)
      have hA2 : μ' (csr.E_OFF + vv) = (csr.eOff vv : ℤ) := by
        rw [← hA, show ((csr.E_OFF : ℤ) + (vv : ℤ)).toNat = csr.E_OFF + vv by omega]
      have hB2 : μ' (csr.E_OFF + vv + 1) = (csr.eOff (vv + 1) : ℤ) := by
        rw [← hB, show ((csr.E_OFF : ℤ) + (vv : ℤ) + 1).toNat = csr.E_OFF + vv + 1 by omega]
      refine ⟨by simp [Cond.Safe], by simp [Cond.Holds, L0]; exact_mod_cast hv, ?_⟩
      light_set (csr.eOff vv : ℤ) using hA, hA2, L0
      light_set (csr.eOff (vv + 1) : ℤ) using hB, hB2, L0
      let J (t : ℕ) (σ : State) : Prop := ∃ μ'' : ℕ → ℤ,
        σ = ⟨frame (setLocal (setLocal (L0 ++ [(vv : ℤ), a, b]) 4 (csr.eOff vv : ℤ)) 5
          (csr.eOff (vv + 1) : ℤ) |> fun l => setLocal l 4 ((csr.eOff vv + t : ℕ) : ℤ)), μ''⟩ ∧
        (∀ v' < vv, ∀ q, csr.eOff v' ≤ q → q < csr.eOff (v' + 1) → μ'' (RB + q) = (v' : ℤ)) ∧
        (∀ q, csr.eOff vv ≤ q → q < csr.eOff vv + t → μ'' (RB + q) = (vv : ℤ)) ∧
        ∀ a, (a < RB ∨ RB + (csr.eOff vv + t) ≤ a) → μ'' a = μ a
      have hin : Ends lim P d (.while (v 4 <' v 5) (.store (v 2 +' v 4) (v 3) ;; .set 4 (v 4 +' k 1)))
          ⟨frame (setLocal (setLocal (L0 ++ [(vv : ℤ), a, b]) 4 (csr.eOff vv : ℤ)) 5
            (csr.eOff (vv + 1) : ℤ)), μ'⟩
          (∑ t ∈ Finset.range (len vv), (3 + 1 + 10) + 4) (J (len vv)) := by
        refine Ends.while J (len vv) (fun _ => 10) ⟨μ', by simp [L0, setLocal], hi1,
          fun q h1 h2 => absurd h2 (by omega), fun a ha => hi2 a (by omega)⟩ ?_ ?_
        · intro t σ ht hJ
          obtain ⟨μ'', rfl, j1, j2, j3⟩ := hJ
          have hlt : csr.eOff vv + t < csr.eOff (vv + 1) := by simp only [hlen] at ht; omega
          refine ⟨by simp [Cond.Safe], by simp [Cond.Holds, L0, setLocal]; omega, ?_⟩
          light_store (RB + (csr.eOff vv + t)) (vv : ℤ) using L0, setLocal
          refine Ends.setTo ((csr.eOff vv + (t + 1) : ℕ) : ℤ) ?_ (by light_side [L0, setLocal])
            (by light_time)
          refine ⟨Function.update μ'' (RB + (csr.eOff vv + t)) (vv : ℤ), ?_, ?_, ?_, ?_⟩
          · simp [L0, setLocal]
          · intro v' hv' q hq1 hq2
            have : csr.eOff (v' + 1) ≤ csr.eOff vv := sr2cr_eOff_mono csr (by omega) (by omega)
            rw [Function.update_of_ne (by omega)]; exact j1 v' hv' q hq1 hq2
          · intro q hq1 hq2
            by_cases e : q = csr.eOff vv + t
            · subst e; exact Function.update_self _ _ _
            · rw [Function.update_of_ne (by omega)]; exact j2 q hq1 (by omega)
          · intro x hx
            rw [Function.update_of_ne (by omega)]; exact j3 x (by omega)
        · intro σ hJ
          obtain ⟨μ'', rfl, hJ⟩ := hJ
          refine ⟨by simp [Cond.Safe], by simp [Cond.Holds, L0, setLocal, hlen]; omega,
            ⟨μ'', rfl, hJ⟩⟩
      refine sr_next _ hin (by simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, Expr.cost]; omega) ?_
      rintro σ ⟨μ'', rfl, j1, j2, j3⟩
      refine Ends.setTo ((vv + 1 : ℕ) : ℤ) ?_ (by light_side [L0, setLocal]) (by
        simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, Expr.cost]; omega)
      refine ⟨(csr.eOff vv + len vv : ℕ), (csr.eOff (vv + 1) : ℤ), μ'', ?_, ?_, ?_⟩
      · simp [L0, setLocal]
      · intro v' hv' q hq1 hq2
        rcases Nat.lt_succ_iff_lt_or_eq.mp hv' with h | h
        · exact j1 v' h q hq1 hq2
        · subst h; exact j2 q hq1 (by simp only [hlen]; omega)
      · intro x hx
        exact j3 x (by simp only [hlen]; omega)
    · intro σ hI
      obtain ⟨a, b, μ', rfl, hI⟩ := hI
      exact ⟨by simp [Cond.Safe], by simp [Cond.Holds, L0], ⟨a, b, μ', rfl, hI⟩⟩
  have hsum : ∑ v ∈ Finset.range numR, (3 + 1 + (30 + 15 * len v)) + 4 =
      34 * numR + 15 * csr.eOff numR + 4 := by
    rw [← htel numR le_rfl]
    have : ∀ n, ∑ v ∈ Finset.range n, (3 + 1 + (30 + 15 * len v)) = 34 * n + 15 * sr2bOff len n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih, sr2bOff_succ]; ring
    rw [this]
  have hL : frame (L0 ++ [0, 0, 0]) = frame (setLocal L0 3 0) := by
    rw [show L0 ++ [0, 0, 0] = (L0 ++ [0]) ++ List.replicate 2 0 by simp [L0], frame_append_zeros]
    simp [L0, setLocal]
  light_set (0 : ℤ) using L0
  rw [← hL]
  refine sr_next _ hloop (by rw [hsum]; simp only [Expr.cost]; omega) ?_
  rintro σ ⟨a, b, μ', rfl, hi1, hi2⟩
  refine Ends.setTo (0 : ℤ) ?_ (by light_side [L0]) (by rw [hsum]; simp only [Expr.cost]; omega)
  refine ⟨fun r => ?_, hi2⟩
  obtain ⟨h1, h2⟩ := sr2crRowOf_range csr r
  exact hi1 _ (sr2crRowOf csr r).isLt r.val h1 h2

end APSPResearch.Modular.SharedRows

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
# Shared-rows 2.8532298, S1c step 2: flat RAM loops of the tally wrapper (`ModSr2CapRecTallyRam`)

Loops whose body is a block (no local changes), with every division precomputed in a table by
`srDivModTabBody`:
* `sr2ctPiBody`: `HS[j] := QT[p j]`, `POOL[j] := RT[p j] + nP·R2[QJ[j]]`.
* `sr2ctInitBody`: `BUCKETS[3x] := QX[x]`, `BUCKETS[3x+1] := BUCKETS[3x+2] := 0`.
* `sr2ctFillBody`: `DST[t] := base + step·t`.
* `sr2ctIdBody`: `DST[t] := t`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Division tables as a procedure -/

theorem sr2ctDivMod_meets {lim : Limits} {P : Program} {p dp n d QUOT REM : ℕ} {μ : ℕ → ℤ}
    (hp : P[p]? = some srDivModTabBody)
    (hd : 0 < d) (hsw : (lim.space : ℤ) ≤ lim.word) (hd_w : (d : ℤ) ≤ lim.word)
    (hQ_sp : QUOT + n ≤ lim.space) (hR_sp : REM + n ≤ lim.space)
    (hdisj : QUOT + n ≤ REM ∨ REM + n ≤ QUOT) :
    Meets lim P p dp [(n : ℤ), (d : ℤ), (QUOT : ℤ), (REM : ℤ)] μ (srDivModTabSteps n) fun _ μ' =>
      (∀ i < n, μ' (QUOT + i) = ((i / d : ℕ) : ℤ) ∧ μ' (REM + i) = ((i % d : ℕ) : ℤ)) ∧
      (∀ a, (a < QUOT ∨ QUOT + n ≤ a) → (a < REM ∨ REM + n ≤ a) → μ' a = μ a) :=
  Meets.of_body hp ((srDivModTab_ends hd hsw hd_w hQ_sp hR_sp hdisj).mono le_rfl
    fun _ h => ⟨h.2.1, h.2.2⟩)

/-! ## 2. Virtual pools and groups -/

/-- Args `[numJ, nP, POOL_IN, QT, RT, QJ, R2, HS, POOL]`. -/
def sr2ctPiBody : Stmt :=
  Stmt.for 9 (v 0)
    (.store (v 7 +' v 9) (M (v 3 +' M (v 2 +' v 9))) ;;
     .store (v 8 +' v 9) (M (v 4 +' M (v 2 +' v 9)) +' v 1 *' M (v 6 +' M (v 5 +' v 9)))) ;;
  .set 0 (k 0)

def sr2ctPiSteps (n : ℕ) : ℕ := 60 * n + 20

set_option maxHeartbeats 1600000 in
theorem sr2ctPi_meets {lim : Limits} {P : Program} {p d : ℕ} {μ : ℕ → ℤ}
    {numJ nP POOL_IN QT RT QJ R2 HS POOL : ℕ} (pv qv rv : ℕ → ℕ) (K2 : ℕ)
    (hp : P[p]? = some sr2ctPiBody) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hK2 : 0 < K2)
    (hpv : ∀ j < numJ, μ (POOL_IN + j) = (pv j : ℤ) ∧ pv j < nP)
    (htab : ∀ a < nP, μ (QT + a) = (qv a : ℤ) ∧ μ (RT + a) = (rv a : ℤ))
    (hqj : ∀ j < numJ, μ (QJ + j) = ((j / nP : ℕ) : ℤ))
    (hr2 : ∀ q < numJ, μ (R2 + q) = ((q % K2 : ℕ) : ℤ))
    (hw : ∀ a < nP, ((rv a + nP * K2 : ℕ) : ℤ) ≤ lim.word)
    (hsp : POOL_IN + numJ ≤ lim.space ∧ QT + nP ≤ lim.space ∧ RT + nP ≤ lim.space ∧
      QJ + numJ ≤ lim.space ∧ R2 + numJ ≤ lim.space ∧ HS + numJ ≤ lim.space ∧
      POOL + numJ ≤ lim.space)
    (hdisj : ∀ a, (HS ≤ a ∧ a < HS + numJ) ∨ (POOL ≤ a ∧ a < POOL + numJ) →
      (a < POOL_IN ∨ POOL_IN + numJ ≤ a) ∧ (a < QT ∨ QT + nP ≤ a) ∧ (a < RT ∨ RT + nP ≤ a) ∧
      (a < QJ ∨ QJ + numJ ≤ a) ∧ (a < R2 ∨ R2 + numJ ≤ a))
    (hHP : HS + numJ ≤ POOL ∨ POOL + numJ ≤ HS) :
    Meets lim P p d [(numJ : ℤ), (nP : ℤ), (POOL_IN : ℤ), (QT : ℤ), (RT : ℤ), (QJ : ℤ), (R2 : ℤ),
        (HS : ℤ), (POOL : ℤ)] μ (sr2ctPiSteps numJ)
      (fun r μ' => r = 0 ∧
        (∀ j < numJ, μ' (HS + j) = (qv (pv j) : ℤ) ∧
          μ' (POOL + j) = ((rv (pv j) + nP * (j / nP % K2) : ℕ) : ℤ)) ∧
        ∀ a, (a < HS ∨ HS + numJ ≤ a) → (a < POOL ∨ POOL + numJ ≤ a) → μ' a = μ a) := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := hsp
  refine Meets.of_body hp ?_
  unfold sr2ctPiBody sr2ctPiSteps
  let L0 : List ℤ := [(numJ : ℤ), (nP : ℤ), (POOL_IN : ℤ), (QT : ℤ), (RT : ℤ), (QJ : ℤ), (R2 : ℤ),
    (HS : ℤ), (POOL : ℤ)]
  let I : ℕ → (ℕ → ℤ) → Prop := fun j μ' =>
    (∀ j' < j, μ' (HS + j') = (qv (pv j') : ℤ) ∧
      μ' (POOL + j') = ((rv (pv j') + nP * (j' / nP % K2) : ℕ) : ℤ)) ∧
    ∀ a, (a < HS ∨ HS + j ≤ a) → (a < POOL ∨ POOL + j ≤ a) → μ' a = μ a
  have hnw : (numJ : ℤ) ≤ lim.word := by omega
  have hloop : Ends lim P d (Stmt.for 9 (v 0)
      (.store (v 7 +' v 9) (M (v 3 +' M (v 2 +' v 9))) ;;
       .store (v 8 +' v 9) (M (v 4 +' M (v 2 +' v 9)) +' v 1 *' M (v 6 +' M (v 5 +' v 9)))))
      ⟨frame L0, μ⟩ (60 * numJ + 15) fun σ => I numJ σ.mem := by
    refine Ends.forFrame I numJ ⟨fun _ h => absurd h (by omega), fun _ _ _ => rfl⟩ ?_
      (fun μ' h => h) ?_ hnw (by light_time)
    · intro j μ' hj ⟨hi1, hi2⟩
      have hout : ∀ a, ¬ ((HS ≤ a ∧ a < HS + numJ) ∨ (POOL ≤ a ∧ a < POOL + numJ)) → μ' a = μ a :=
        fun a ha => hi2 a (by omega) (by omega)
      obtain ⟨hp1, hp2⟩ := hpv j hj
      obtain ⟨ht1, ht2⟩ := htab (pv j) hp2
      have hqlt : j / nP < numJ := lt_of_le_of_lt (Nat.div_le_self _ _) hj
      have hqj' := hqj j hj
      have hmod : j / nP % K2 < K2 := Nat.mod_lt _ hK2
      have hr2' := hr2 (j / nP) hqlt
      generalize hq : j / nP = q at hqlt hqj' hmod hr2'
      generalize hc : q % K2 = c at hmod hr2'
      have m1 : μ' (POOL_IN + j) = (pv j : ℤ) := by
        rw [hout (POOL_IN + j) (fun h => by have := hdisj _ h; omega)]; exact hp1
      have m2 : μ' (QT + pv j) = (qv (pv j) : ℤ) := by
        rw [hout (QT + pv j) (fun h => by have := hdisj _ h; omega)]; exact ht1
      have m3 : μ' (QJ + j) = (q : ℤ) := by
        rw [hout (QJ + j) (fun h => by have := hdisj _ h; omega)]; exact hqj'
      set μ1 := Function.update μ' (HS + j) (qv (pv j) : ℤ) with hμ1
      have n1 : ∀ a, a ≠ HS + j → μ1 a = μ' a := fun a ha => Function.update_of_ne ha _ _
      have hHj := hdisj (HS + j) (Or.inl ⟨by omega, by omega⟩)
      have m4 : μ1 (POOL_IN + j) = (pv j : ℤ) := by
        rw [n1 (POOL_IN + j) (by omega)]; exact m1
      have m5 : μ1 (RT + pv j) = (rv (pv j) : ℤ) := by
        rw [n1 (RT + pv j) (by omega), hout (RT + pv j) (fun h => by have := hdisj _ h; omega)]
        exact ht2
      have m6 : μ1 (QJ + j) = (q : ℤ) := by
        rw [n1 (QJ + j) (by omega)]; exact m3
      have m7 : μ1 (R2 + q) = (c : ℤ) := by
        rw [n1 (R2 + q) (by omega),
          hout (R2 + q) (fun h => by have := hdisj _ h; omega)]; exact hr2'
      have m4' : Function.update μ' (HS + j) (qv (pv j) : ℤ) (POOL_IN + j) = (pv j : ℤ) := m4
      have m5' : Function.update μ' (HS + j) (qv (pv j) : ℤ) (RT + pv j) = (rv (pv j) : ℤ) := m5
      have m6' : Function.update μ' (HS + j) (qv (pv j) : ℤ) (QJ + j) = (q : ℤ) := m6
      have m7' : Function.update μ' (HS + j) (qv (pv j) : ℤ) (R2 + q) = (c : ℤ) := m7
      have hw1 := hw (pv j) hp2
      have hw2 : ((rv (pv j) + nP * c : ℕ) : ℤ) ≤ lim.word := by
        have : nP * c ≤ nP * K2 := Nat.mul_le_mul_left _ hmod.le
        exact le_trans (by exact_mod_cast (by omega : rv (pv j) + nP * c ≤ rv (pv j) + nP * K2)) hw1
      have hw2' : ((rv (pv j) : ℤ) + (nP : ℤ) * (c : ℤ)) ≤ lim.word := by
        push_cast at hw2 ⊢; exact hw2
      have hc0 : 0 ≤ (nP : ℤ) * (c : ℤ) := by positivity
      light_store (HS + j) (qv (pv j) : ℤ) using m1, m2, L0
      light_store (POOL + j) ((rv (pv j) + nP * c : ℕ) : ℤ) using m4, m5, m6, m7,
        m4', m5', m6', m7', L0
      refine ⟨by simp [L0], fun j' hj' => ?_, fun a h1 h2 => ?_⟩
      · dsimp only
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with h | h
        · have := hi1 j' h
          rw [Function.update_of_ne (show HS + j' ≠ POOL + j by rcases hHP with h | h <;> omega),
            Function.update_of_ne (show HS + j' ≠ HS + j by omega),
            Function.update_of_ne (show POOL + j' ≠ POOL + j by omega),
            Function.update_of_ne (show POOL + j' ≠ HS + j by rcases hHP with h | h <;> omega)]
          exact this
        · subst h
          rw [hq, hc]
          refine ⟨?_, Function.update_self _ _ _⟩
          rw [Function.update_of_ne (show HS + j' ≠ POOL + j' by rcases hHP with h | h <;> omega),
            Function.update_self]
      · dsimp only
        rw [Function.update_of_ne (show a ≠ POOL + j by omega),
          Function.update_of_ne (show a ≠ HS + j by omega)]
        exact hi2 a (by omega) (by omega)
    · intro j μ' _ _; light_side [L0]
  refine Ends.next _ (hloop.mono le_rfl fun σ h => ?_) (by omega)
  exact Ends.set (by simp; omega) (by simp) ⟨by simp, h.1, h.2⟩

/-! ## 3. Initial buckets -/

/-- Args `[n, QX, BUCKETS]`: `BUCKETS[3x] := QX[x]`, `BUCKETS[3x+1] := BUCKETS[3x+2] := 0`. -/
def sr2ctInitBody : Stmt :=
  Stmt.for 3 (v 0)
    (.store (v 2 +' k 3 *' v 3) (M (v 1 +' v 3)) ;;
     .store (v 2 +' k 3 *' v 3 +' k 1) (k 0) ;;
     .store (v 2 +' k 3 *' v 3 +' k 2) (k 0)) ;;
  .set 0 (k 0)

def sr2ctInitSteps (n : ℕ) : ℕ := 60 * n + 20

set_option maxHeartbeats 1600000 in
theorem sr2ctInit_meets {lim : Limits} {P : Program} {p d : ℕ} {μ : ℕ → ℤ} {n QX BUCKETS : ℕ}
    (qx : ℕ → ℕ) (hp : P[p]? = some sr2ctInitBody) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hqx : ∀ x < n, μ (QX + x) = (qx x : ℤ))
    (hsp : QX + n ≤ lim.space ∧ BUCKETS + 3 * n ≤ lim.space)
    (hdisj : QX + n ≤ BUCKETS ∨ BUCKETS + 3 * n ≤ QX) :
    Meets lim P p d [(n : ℤ), (QX : ℤ), (BUCKETS : ℤ)] μ (sr2ctInitSteps n)
      (fun r μ' => r = 0 ∧
        (∀ x < n, μ' (BUCKETS + 3 * x) = (qx x : ℤ) ∧ μ' (BUCKETS + 3 * x + 1) = 0 ∧
          μ' (BUCKETS + 3 * x + 2) = 0) ∧
        ∀ a, (a < BUCKETS ∨ BUCKETS + 3 * n ≤ a) → μ' a = μ a) := by
  obtain ⟨s1, s2⟩ := hsp
  refine Meets.of_body hp ?_
  unfold sr2ctInitBody sr2ctInitSteps
  let L0 : List ℤ := [(n : ℤ), (QX : ℤ), (BUCKETS : ℤ)]
  let I : ℕ → (ℕ → ℤ) → Prop := fun j μ' =>
    (∀ x < j, μ' (BUCKETS + 3 * x) = (qx x : ℤ) ∧ μ' (BUCKETS + 3 * x + 1) = 0 ∧
      μ' (BUCKETS + 3 * x + 2) = 0) ∧
    ∀ a, (a < BUCKETS ∨ BUCKETS + 3 * j ≤ a) → μ' a = μ a
  have hnw : (n : ℤ) ≤ lim.word := by omega
  have hloop : Ends lim P d (Stmt.for 3 (v 0)
      (.store (v 2 +' k 3 *' v 3) (M (v 1 +' v 3)) ;;
       .store (v 2 +' k 3 *' v 3 +' k 1) (k 0) ;;
       .store (v 2 +' k 3 *' v 3 +' k 2) (k 0)))
      ⟨frame L0, μ⟩ (60 * n + 15) fun σ => I n σ.mem := by
    refine Ends.forFrame I n ⟨fun _ h => absurd h (by omega), fun _ _ => rfl⟩ ?_
      (fun μ' h => h) ?_ hnw (by light_time)
    · intro j μ' hj ⟨hi1, hi2⟩
      have m1 : μ' (QX + j) = (qx j : ℤ) := by
        rw [hi2 _ (by omega)]; exact hqx j hj
      light_store (BUCKETS + 3 * j) (qx j : ℤ) using m1, L0
      light_store (BUCKETS + 3 * j + 1) (0 : ℤ) using L0
      light_store (BUCKETS + 3 * j + 2) (0 : ℤ) using L0
      refine ⟨by simp [L0], fun x hx => ?_, fun a h1 => ?_⟩
      · dsimp only
        rcases Nat.lt_succ_iff_lt_or_eq.mp hx with h | h
        · obtain ⟨e1, e2, e3⟩ := hi1 x h
          refine ⟨?_, ?_, ?_⟩
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega)]; exact e1
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega)]; exact e2
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega)]; exact e3
        · subst h
          refine ⟨?_, ?_, Function.update_self _ _ _⟩
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_self]
          · rw [Function.update_of_ne (by omega), Function.update_self]
      · dsimp only
        rw [Function.update_of_ne (show a ≠ BUCKETS + 3 * j + 2 by omega),
          Function.update_of_ne (show a ≠ BUCKETS + 3 * j + 1 by omega),
          Function.update_of_ne (show a ≠ BUCKETS + 3 * j by omega)]
        exact hi2 a (by omega)
    · intro j μ' _ _; light_side [L0]
  refine Ends.next _ (hloop.mono le_rfl fun σ h => ?_) (by omega)
  exact Ends.set (by simp; omega) (by simp) ⟨by simp, h.1, h.2⟩

/-! ## 4. Arithmetic progressions -/

/-- Args `[DST, n, base, step]`: `DST[t] := base + step·t`. -/
def sr2ctFillBody : Stmt :=
  Stmt.for 4 (v 1) (.store (v 0 +' v 4) (v 2 +' v 3 *' v 4)) ;;
  .set 0 (k 0)

def sr2ctFillSteps (n : ℕ) : ℕ := 30 * n + 20

set_option maxHeartbeats 800000 in
theorem sr2ctFill_meets {lim : Limits} {P : Program} {p d : ℕ} {μ : ℕ → ℤ} {DST n base step : ℕ}
    (hp : P[p]? = some sr2ctFillBody) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hsp : DST + n ≤ lim.space) (hw : ((base + step * n : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [(DST : ℤ), (n : ℤ), (base : ℤ), (step : ℤ)] μ (sr2ctFillSteps n)
      (fun r μ' => r = 0 ∧ (∀ t < n, μ' (DST + t) = ((base + step * t : ℕ) : ℤ)) ∧
        ∀ a, (a < DST ∨ DST + n ≤ a) → μ' a = μ a) := by
  refine Meets.of_body hp ?_
  unfold sr2ctFillBody sr2ctFillSteps
  let L0 : List ℤ := [(DST : ℤ), (n : ℤ), (base : ℤ), (step : ℤ)]
  let I : ℕ → (ℕ → ℤ) → Prop := fun j μ' =>
    (∀ t < j, μ' (DST + t) = ((base + step * t : ℕ) : ℤ)) ∧
    ∀ a, (a < DST ∨ DST + j ≤ a) → μ' a = μ a
  have hnw : (n : ℤ) ≤ lim.word := by omega
  have hw' : (base : ℤ) + (step : ℤ) * (n : ℤ) ≤ lim.word := by push_cast at hw; exact hw
  have hloop : Ends lim P d (Stmt.for 4 (v 1) (.store (v 0 +' v 4) (v 2 +' v 3 *' v 4)))
      ⟨frame L0, μ⟩ (30 * n + 15) fun σ => I n σ.mem := by
    refine Ends.forFrame I n ⟨fun _ h => absurd h (by omega), fun _ _ => rfl⟩ ?_
      (fun μ' h => h) ?_ hnw (by light_time)
    · intro j μ' hj ⟨hi1, hi2⟩
      have hsj : step * j ≤ step * n := Nat.mul_le_mul_left _ hj.le
      have hsj' : (step : ℤ) * (j : ℤ) ≤ (step : ℤ) * (n : ℤ) := by exact_mod_cast hsj
      have h0 : 0 ≤ (step : ℤ) * (j : ℤ) := by positivity
      light_store (DST + j) ((base + step * j : ℕ) : ℤ) using L0
      refine ⟨by simp [L0], fun t ht => ?_, fun a h1 => ?_⟩
      · dsimp only
        rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h | h
        · rw [Function.update_of_ne (show DST + t ≠ DST + j by omega)]; exact hi1 t h
        · subst h; exact Function.update_self _ _ _
      · dsimp only
        rw [Function.update_of_ne (show a ≠ DST + j by omega)]; exact hi2 a (by omega)
    · intro j μ' _ _; light_side [L0]
  refine Ends.next _ (hloop.mono le_rfl fun σ h => ?_) (by omega)
  exact Ends.set (by simp; omega) (by simp) ⟨by simp, h.1, h.2⟩

/-! ## 5. Scatter-add -/

/-- Args `[XT, QQ, RR, TG, BM, BK, BUCKETS]`: for `x < XT`, with `D x = BUCKETS + TG[QQ[x]] +
3·BM[RR[x]]`: `M[D x + 1] += BK[3x+1]`, `M[D x + 2] += BK[3x+2]`. -/
def sr2ctScatBody : Stmt :=
  Stmt.for 7 (v 0)
    (.store (v 6 +' M (v 3 +' M (v 1 +' v 7)) +' k 3 *' M (v 4 +' M (v 2 +' v 7)) +' k 1)
       (M (v 6 +' M (v 3 +' M (v 1 +' v 7)) +' k 3 *' M (v 4 +' M (v 2 +' v 7)) +' k 1) +'
        M (v 5 +' k 3 *' v 7 +' k 1)) ;;
     .store (v 6 +' M (v 3 +' M (v 1 +' v 7)) +' k 3 *' M (v 4 +' M (v 2 +' v 7)) +' k 2)
       (M (v 6 +' M (v 3 +' M (v 1 +' v 7)) +' k 3 *' M (v 4 +' M (v 2 +' v 7)) +' k 2) +'
        M (v 5 +' k 3 *' v 7 +' k 2))) ;;
  .set 0 (k 0)

def sr2ctScatSteps (n : ℕ) : ℕ := 150 * n + 20

/-- What the scatter added to cell `y` after `n` rounds. -/
def sr2ctScatAdd (μ : ℕ → ℤ) (BK : ℕ) (D : ℕ → ℕ) (n y : ℕ) : ℤ :=
  ∑ x ∈ Finset.range n, ((if y = D x + 1 then μ (BK + 3 * x + 1) else 0) +
    (if y = D x + 2 then μ (BK + 3 * x + 2) else 0))

theorem sr2ctScatAdd_succ (μ : ℕ → ℤ) (BK : ℕ) (D : ℕ → ℕ) (n y : ℕ) :
    sr2ctScatAdd μ BK D (n + 1) y = sr2ctScatAdd μ BK D n y +
      ((if y = D n + 1 then μ (BK + 3 * n + 1) else 0) +
        (if y = D n + 2 then μ (BK + 3 * n + 2) else 0)) := by
  unfold sr2ctScatAdd; rw [Finset.sum_range_succ]

theorem sr2ctScatAdd_out (μ : ℕ → ℤ) (BK : ℕ) (D : ℕ → ℕ) {n y : ℕ}
    (h : ∀ x < n, y ≠ D x + 1 ∧ y ≠ D x + 2) : sr2ctScatAdd μ BK D n y = 0 := by
  unfold sr2ctScatAdd
  refine Finset.sum_eq_zero fun x hx => ?_
  obtain ⟨h1, h2⟩ := h x (Finset.mem_range.mp hx)
  rw [if_neg h1, if_neg h2, add_zero]

theorem sr2ctScatAdd_nonneg (μ : ℕ → ℤ) (BK : ℕ) (D : ℕ → ℕ) {N : ℕ}
    (hnn : ∀ x < N, 0 ≤ μ (BK + 3 * x + 1) ∧ 0 ≤ μ (BK + 3 * x + 2)) (y : ℕ) :
    ∀ n ≤ N, 0 ≤ sr2ctScatAdd μ BK D n y ∧ ∀ m, n ≤ m → m ≤ N →
      sr2ctScatAdd μ BK D n y ≤ sr2ctScatAdd μ BK D m y := by
  have hstep : ∀ n < N, sr2ctScatAdd μ BK D n y ≤ sr2ctScatAdd μ BK D (n + 1) y := by
    intro n hn
    rw [sr2ctScatAdd_succ]
    obtain ⟨a, b⟩ := hnn n hn
    have : 0 ≤ (if y = D n + 1 then μ (BK + 3 * n + 1) else 0) +
        (if y = D n + 2 then μ (BK + 3 * n + 2) else 0) := by
      apply add_nonneg <;> split_ifs <;> first | exact le_rfl | assumption
    linarith
  intro n hn
  refine ⟨?_, fun m hnm hmN => ?_⟩
  · induction n with
    | zero => simp [sr2ctScatAdd]
    | succ n ih => exact le_trans (ih (by omega)) (hstep n (by omega))
  · induction m with
    | zero => have : n = 0 := by omega
              subst this; exact le_rfl
    | succ m ih =>
      rcases Nat.eq_or_lt_of_le hnm with h | h
      · rw [h]
      · exact le_trans (ih (by omega) (by omega)) (hstep m (by omega))

set_option maxHeartbeats 4000000 in
theorem sr2ctScat_meets {lim : Limits} {P : Program} {p d : ℕ} {μ : ℕ → ℤ}
    {XT QQ RR TG BM BK BUCKETS WB WS : ℕ} (qq rr tg bm : ℕ → ℕ)
    (hp : P[p]? = some sr2ctScatBody) (hsw : (lim.space : ℤ) ≤ lim.word)
    (htab : ∀ x < XT, μ (QQ + x) = (qq x : ℤ) ∧ μ (RR + x) = (rr x : ℤ) ∧
      μ (TG + qq x) = (tg (qq x) : ℤ) ∧ μ (BM + rr x) = (bm (rr x) : ℤ))
    (hrd : ∀ x < XT, ∀ a, (a = QQ + x ∨ a = RR + x ∨ a = TG + qq x ∨ a = BM + rr x ∨
      a = BK + 3 * x + 1 ∨ a = BK + 3 * x + 2) → a < lim.space ∧ (a < WB ∨ WB + WS ≤ a))
    (hin : ∀ x < XT, WB ≤ BUCKETS + tg (qq x) + 3 * bm (rr x) + 1 ∧
      BUCKETS + tg (qq x) + 3 * bm (rr x) + 2 < WB + WS)
    (hWS : WB + WS ≤ lim.space)
    (hnn : ∀ x < XT, 0 ≤ μ (BK + 3 * x + 1) ∧ 0 ≤ μ (BK + 3 * x + 2))
    (hwd : ∀ y, WB ≤ y → y < WB + WS → 0 ≤ μ y ∧
      μ y + sr2ctScatAdd μ BK (fun x => BUCKETS + tg (qq x) + 3 * bm (rr x)) XT y ≤ lim.word) :
    Meets lim P p d [(XT : ℤ), (QQ : ℤ), (RR : ℤ), (TG : ℤ), (BM : ℤ), (BK : ℤ), (BUCKETS : ℤ)] μ
      (sr2ctScatSteps XT)
      (fun r μ' => r = 0 ∧ ∀ y, μ' y = μ y +
        sr2ctScatAdd μ BK (fun x => BUCKETS + tg (qq x) + 3 * bm (rr x)) XT y) := by
  set D : ℕ → ℕ := fun x => BUCKETS + tg (qq x) + 3 * bm (rr x) with hD
  refine Meets.of_body hp ?_
  unfold sr2ctScatBody sr2ctScatSteps
  let L0 : List ℤ := [(XT : ℤ), (QQ : ℤ), (RR : ℤ), (TG : ℤ), (BM : ℤ), (BK : ℤ), (BUCKETS : ℤ)]
  let I : ℕ → (ℕ → ℤ) → Prop := fun j μ' => ∀ y, μ' y = μ y + sr2ctScatAdd μ BK D j y
  have hnw : (XT : ℤ) ≤ lim.word := by
    rcases Nat.eq_zero_or_pos XT with h | h
    · rw [h]; push_cast; omega
    · have := (hrd (XT - 1) (by omega) (QQ + (XT - 1)) (Or.inl rfl)).1; omega
  have hkeep : ∀ j ≤ XT, ∀ a, (a < WB ∨ WB + WS ≤ a) → sr2ctScatAdd μ BK D j a = 0 := by
    intro j hj a ha
    refine sr2ctScatAdd_out μ BK D fun x hx => ?_
    have := hin x (by omega)
    simp only [hD]; omega
  have hloop : Ends lim P d (Stmt.for 7 (v 0)
      (.store (v 6 +' M (v 3 +' M (v 1 +' v 7)) +' k 3 *' M (v 4 +' M (v 2 +' v 7)) +' k 1)
         (M (v 6 +' M (v 3 +' M (v 1 +' v 7)) +' k 3 *' M (v 4 +' M (v 2 +' v 7)) +' k 1) +'
          M (v 5 +' k 3 *' v 7 +' k 1)) ;;
       .store (v 6 +' M (v 3 +' M (v 1 +' v 7)) +' k 3 *' M (v 4 +' M (v 2 +' v 7)) +' k 2)
         (M (v 6 +' M (v 3 +' M (v 1 +' v 7)) +' k 3 *' M (v 4 +' M (v 2 +' v 7)) +' k 2) +'
          M (v 5 +' k 3 *' v 7 +' k 2))))
      ⟨frame L0, μ⟩ (150 * XT + 15) fun σ => I XT σ.mem := by
    refine Ends.forFrame I XT (fun y => by simp [sr2ctScatAdd]) ?_
      (fun μ' h => h) ?_ hnw (by light_time)
    · intro j μ' hj hI
      obtain ⟨t1, t2, t3, t4⟩ := htab j hj
      have rd : ∀ a, (a = QQ + j ∨ a = RR + j ∨ a = TG + qq j ∨ a = BM + rr j ∨
          a = BK + 3 * j + 1 ∨ a = BK + 3 * j + 2) → μ' a = μ a := fun a ha => by
        rw [hI a, hkeep j hj.le a (hrd j hj a ha).2, add_zero]
      have sp := fun a ha => (hrd j hj a ha).1
      have m1 : μ' (QQ + j) = (qq j : ℤ) := by rw [rd _ (Or.inl rfl)]; exact t1
      have m2 : μ' (RR + j) = (rr j : ℤ) := by rw [rd _ (Or.inr (Or.inl rfl))]; exact t2
      have m3 : μ' (TG + qq j) = (tg (qq j) : ℤ) := by
        rw [rd _ (Or.inr (Or.inr (Or.inl rfl)))]; exact t3
      have m4 : μ' (BM + rr j) = (bm (rr j) : ℤ) := by
        rw [rd _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))]; exact t4
      have m5 : μ' (BK + 3 * j + 1) = μ (BK + 3 * j + 1) :=
        rd _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      have m6 : μ' (BK + 3 * j + 2) = μ (BK + 3 * j + 2) :=
        rd _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
      have s1 := sp _ (Or.inl rfl)
      have s2 := sp _ (Or.inr (Or.inl rfl))
      have s3 := sp _ (Or.inr (Or.inr (Or.inl rfl)))
      have s4 := sp _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      have s5 := sp _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      have s6 := sp _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
      have hDj := hin j hj
      have e1 : ((BUCKETS : ℤ) + (tg (qq j) : ℤ) + 3 * (bm (rr j) : ℤ) + 1).toNat = D j + 1 := by
        simp only [hD]; omega
      have e2 : ((BUCKETS : ℤ) + (tg (qq j) : ℤ) + 3 * (bm (rr j) : ℤ) + 2).toNat = D j + 2 := by
        simp only [hD]; omega
      have e3 : ((BK : ℤ) + 3 * (j : ℤ) + 1).toNat = BK + 3 * j + 1 := by omega
      have e4 : ((BK : ℤ) + 3 * (j : ℤ) + 2).toNat = BK + 3 * j + 2 := by omega
      -- word bounds
      obtain ⟨hn1, hn2⟩ := hnn j hj
      have hmono := sr2ctScatAdd_nonneg μ BK D hnn
      have b1 : 0 ≤ μ' (D j + 1) ∧ μ' (D j + 1) + μ (BK + 3 * j + 1) ≤ lim.word := by
        obtain ⟨w1, w2⟩ := hwd (D j + 1) (by simp only [hD]; omega) (by simp only [hD]; omega)
        obtain ⟨z1, z2⟩ := hmono (D j + 1) (j + 1) (by omega)
        have := z2 XT (by omega) le_rfl
        rw [sr2ctScatAdd_succ, if_pos rfl, if_neg (by omega), add_zero] at this
        have h0 := (hmono (D j + 1) j hj.le).1
        rw [hI]; constructor <;> linarith
      have b2 : 0 ≤ μ' (D j + 2) ∧ μ' (D j + 2) + μ (BK + 3 * j + 2) ≤ lim.word := by
        obtain ⟨w1, w2⟩ := hwd (D j + 2) (by simp only [hD]; omega) (by simp only [hD]; omega)
        obtain ⟨z1, z2⟩ := hmono (D j + 2) (j + 1) (by omega)
        have := z2 XT (by omega) le_rfl
        rw [sr2ctScatAdd_succ, if_neg (by omega), if_pos rfl, zero_add] at this
        have h0 := (hmono (D j + 2) j hj.le).1
        rw [hI]; constructor <;> linarith
      set V1 := μ' (D j + 1) + μ (BK + 3 * j + 1) with hV1
      set V2 := μ' (D j + 2) + μ (BK + 3 * j + 2) with hV2
      refine Ends.storeToThen (D j + 1) V1 ?_ ?_ (by light_time)
      · refine Ends.storeTo (D j + 2) V2 ⟨by simp [L0], fun y => ?_⟩ ?_ (by light_time)
        · dsimp only
          rw [sr2ctScatAdd_succ, ← add_assoc, ← hI y]
          by_cases hy2 : y = D j + 2
          · subst hy2
            rw [Function.update_self, if_neg (by omega), if_pos rfl, zero_add, hV2]
          · rw [Function.update_of_ne hy2]
            by_cases hy1 : y = D j + 1
            · subst hy1; rw [Function.update_self, if_pos rfl, if_neg (by omega), add_zero, hV1]
            · rw [Function.update_of_ne hy1, if_neg hy1, if_neg hy2]; ring
        · have m7 : Function.update μ' (D j + 1) V1 (D j + 2) = μ' (D j + 2) :=
            Function.update_of_ne (by omega) _ _
          have m8 : Function.update μ' (D j + 1) V1 (BK + 3 * j + 2) = μ' (BK + 3 * j + 2) :=
            Function.update_of_ne (by rcases (hrd j hj _ (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inr rfl)))))).2 with h | h <;> omega) _ _
          have m9 : Function.update μ' (D j + 1) V1 (QQ + j) = μ' (QQ + j) :=
            Function.update_of_ne (by rcases (hrd j hj _ (Or.inl rfl)).2 with h | h <;> omega) _ _
          have m10 : Function.update μ' (D j + 1) V1 (RR + j) = μ' (RR + j) :=
            Function.update_of_ne (by rcases (hrd j hj _ (Or.inr (Or.inl rfl))).2 with h | h
              <;> omega) _ _
          have m11 : Function.update μ' (D j + 1) V1 (TG + qq j) = μ' (TG + qq j) :=
            Function.update_of_ne (by rcases (hrd j hj _ (Or.inr (Or.inr (Or.inl rfl)))).2 with
              h | h <;> omega) _ _
          have m12 : Function.update μ' (D j + 1) V1 (BM + rr j) = μ' (BM + rr j) :=
            Function.update_of_ne (by rcases (hrd j hj _ (Or.inr (Or.inr (Or.inr (Or.inl
              rfl))))).2 with h | h <;> omega) _ _
          light_side [L0, m7, m8, m9, m10, m11, m12, m1, m2, m3, m4, m6, e2, e4, hV2]
      · light_side [L0, m1, m2, m3, m4, m5, e1, e3, hV1]
    · intro j μ' _ _; light_side [L0]
  refine Ends.next _ (hloop.mono le_rfl fun σ h => ?_) (by omega)
  exact Ends.set (by simp; omega) (by simp) ⟨by simp, h⟩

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
# Shared-rows 2.8532298, S1c step 2: scatter targets of the virtual reads (`ModSr2CapRecTallyTg`)

For split records `(rv, ·, ·, hsel)` at `ROWS + 4ρ`, the virtual reads of row `ρ` are the copies
of the reads `eOff (rv ρ) + t`, at positions `off ρ + t` (`off = sr2bOff (sr2crELen …)`, the
offsets written by `sr2crSplitE`). `sr2ctTgBody` writes `TG[off ρ + t] := nP3·(eOff (rv ρ) + t) +
M3·hsel ρ`; with `nP3 = 3·nP`, `M3 = 3·Mx` this is `3·(r·nP + h·Mx)`, the bucket of the original
read `r` and the first pool of group `h`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Args `[nRows, ROWS, E_OFF, TG, nP3, M3]`. Returns the number of virtual reads. -/
def sr2ctTgBody (pFill : ℕ) : Stmt :=
  .set 7 (k 0) ;;
  .set 6 (k 0) ;;
  .while (v 6 <' v 0)
    (.set 8 (M (v 1 +' k 4 *' v 6)) ;;
     .set 9 (M (v 2 +' v 8)) ;;
     .set 10 (M (v 2 +' v 8 +' k 1) -' v 9) ;;
     .set 11 (M (v 1 +' k 4 *' v 6 +' k 3)) ;;
     .call pFill [v 3 +' v 7, v 10, v 4 *' v 9 +' v 5 *' v 11, v 4] 12 ;;
     .set 7 (v 7 +' v 10) ;;
     .set 6 (v 6 +' k 1)) ;;
  .set 0 (v 7)

def sr2ctTgSteps (nRows tot : ℕ) : ℕ := 120 * nRows + 40 * tot + 40

set_option maxHeartbeats 1600000 in
theorem sr2ctTg_meets {lim : Limits} {P : Program} {p pFill d : ℕ}
    {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) {nRows ROWS TG nP3 M3 : ℕ} (rv hsel : ℕ → ℕ)
    (hp : P[p]? = some (sr2ctTgBody pFill)) (hpf : P[pFill]? = some sr2ctFillBody)
    (hd : d + 1 < lim.depth)
    (hrows : ∀ ρ < nRows, μ (ROWS + 4 * ρ) = (rv ρ : ℤ) ∧ μ (ROWS + 4 * ρ + 3) = (hsel ρ : ℤ) ∧
      rv ρ < numR)
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (hROWS : ROWS + 4 * nRows ≤ lim.space)
    (hEOsp : csr.E_OFF + numR + 1 ≤ lim.space)
    (hO : TG + sr2bOff (sr2crELen csr.eOff rv) nRows ≤ lim.space)
    (hw : ∀ ρ < nRows, ((nP3 * csr.eOff numR + M3 * hsel ρ : ℕ) : ℤ) ≤ lim.word)
    (hdisj : ∀ a, TG ≤ a ∧ a < TG + sr2bOff (sr2crELen csr.eOff rv) nRows →
      (a < ROWS ∨ ROWS + 4 * nRows ≤ a) ∧ (a < csr.E_OFF ∨ csr.E_OFF + numR + 1 ≤ a)) :
    Meets lim P p d [(nRows : ℤ), (ROWS : ℤ), (csr.E_OFF : ℤ), (TG : ℤ), (nP3 : ℤ), (M3 : ℤ)] μ
      (sr2ctTgSteps nRows (sr2bOff (sr2crELen csr.eOff rv) nRows))
      (fun r μ' => r = (sr2bOff (sr2crELen csr.eOff rv) nRows : ℤ) ∧
        (∀ ρ < nRows, ∀ t < sr2crELen csr.eOff rv ρ,
          μ' (TG + (sr2bOff (sr2crELen csr.eOff rv) ρ + t)) =
            ((nP3 * (csr.eOff (rv ρ) + t) + M3 * hsel ρ : ℕ) : ℤ)) ∧
        ∀ a, (a < TG ∨ TG + sr2bOff (sr2crELen csr.eOff rv) nRows ≤ a) → μ' a = μ a) := by
  set off := sr2bOff (sr2crELen csr.eOff rv) with hoff
  have heoM : ∀ v ≤ numR, μ (csr.E_OFF + v) = (csr.eOff v : ℤ) := csr.heOff_mem
  have hoffM : ∀ ρ ≤ nRows, off ρ ≤ off nRows := fun ρ h => sr2bOff_mono _ h
  have hoffS : ∀ ρ, off (ρ + 1) = off ρ + sr2crELen csr.eOff rv ρ := fun ρ => sr2bOff_succ _ ρ
  have hrow_le : ∀ ρ < nRows, csr.eOff (rv ρ) + sr2crELen csr.eOff rv ρ ≤ csr.eOff numR ∧
      csr.eOff (rv ρ) ≤ csr.eOff (rv ρ + 1) := by
    intro ρ hρ
    have h1 := (hrows ρ hρ).2.2
    have := sr2cr_eOff_mono csr (show rv ρ ≤ rv ρ + 1 by omega) (by omega)
    have := sr2cr_eOff_mono csr (show rv ρ + 1 ≤ numR by omega) le_rfl
    unfold sr2crELen; omega
  refine Meets.of_body hp ?_
  unfold sr2ctTgBody
  let L0 : List ℤ := [(nRows : ℤ), (ROWS : ℤ), (csr.E_OFF : ℤ), (TG : ℤ), (nP3 : ℤ), (M3 : ℤ)]
  let I (ρ : ℕ) (σ : State) : Prop := ∃ (a b c e g : ℤ) (μ' : ℕ → ℤ),
    σ = ⟨frame (L0 ++ [(ρ : ℤ), (off ρ : ℤ), a, b, c, e, g]), μ'⟩ ∧
    (∀ ρ' < ρ, ∀ t < sr2crELen csr.eOff rv ρ',
      μ' (TG + (off ρ' + t)) = ((nP3 * (csr.eOff (rv ρ') + t) + M3 * hsel ρ' : ℕ) : ℤ)) ∧
    ∀ x, (x < TG ∨ TG + off ρ ≤ x) → μ' x = μ x
  have hloop : Ends lim P d (.while (v 6 <' v 0)
    (.set 8 (M (v 1 +' k 4 *' v 6)) ;;
     .set 9 (M (v 2 +' v 8)) ;;
     .set 10 (M (v 2 +' v 8 +' k 1) -' v 9) ;;
     .set 11 (M (v 1 +' k 4 *' v 6 +' k 3)) ;;
     .call pFill [v 3 +' v 7, v 10, v 4 *' v 9 +' v 5 *' v 11, v 4] 12 ;;
     .set 7 (v 7 +' v 10) ;;
     .set 6 (v 6 +' k 1)))
      ⟨frame (L0 ++ [0, 0, 0, 0, 0, 0, 0]), μ⟩
      (∑ ρ ∈ Finset.range nRows, (3 + 1 + (100 + 40 * sr2crELen csr.eOff rv ρ)) + 4) (I nRows) := by
    refine Ends.while I nRows (fun ρ => 100 + 40 * sr2crELen csr.eOff rv ρ)
      ⟨0, 0, 0, 0, 0, μ, by simp [off], fun _ h => absurd h (by omega), fun _ _ => rfl⟩ ?_ ?_
    · intro ρ σ hρ hI
      obtain ⟨a, b, c, e, g, μ', rfl, hi1, hi2⟩ := hI
      have hρn := hoffM ρ (by omega)
      have hρ1 := hoffM (ρ + 1) (by omega)
      have hS := hoffS ρ
      obtain ⟨hrl, hrm⟩ := hrow_le ρ hρ
      obtain ⟨hR0, hR3, hRlt⟩ := hrows ρ hρ
      have hlen' : csr.eOff (rv ρ + 1) = csr.eOff (rv ρ) + sr2crELen csr.eOff rv ρ := by
        simp only [sr2crELen]; omega
      have hwρ := hw ρ hρ
      generalize hlenG : sr2crELen csr.eOff rv ρ = len at hS hrl hlen' ⊢
      have hkeep : ∀ x, ¬ (TG ≤ x ∧ x < TG + off nRows) → μ' x = μ x := by
        intro x hx
        exact hi2 x (by omega)
      have hR : μ' (ROWS + 4 * ρ) = (rv ρ : ℤ) := by
        rw [hkeep _ (fun h => by have := hdisj _ h; omega)]; exact hR0
      have hH : μ' (ROWS + 4 * ρ + 3) = (hsel ρ : ℤ) := by
        rw [hkeep _ (fun h => by have := hdisj _ h; omega)]; exact hR3
      have hA : μ' (csr.E_OFF + rv ρ) = (csr.eOff (rv ρ) : ℤ) := by
        rw [hkeep _ (fun h => by have := hdisj _ h; omega)]; exact heoM _ (by omega)
      have hB : μ' (csr.E_OFF + rv ρ + 1) = (csr.eOff (rv ρ + 1) : ℤ) := by
        rw [hkeep _ (fun h => by have := hdisj _ h; omega)]
        rw [show csr.E_OFF + rv ρ + 1 = csr.E_OFF + (rv ρ + 1) by omega]
        exact heoM _ (by omega)
      refine ⟨by simp [Cond.Safe], by simp [Cond.Holds, L0]; exact_mod_cast hρ, ?_⟩
      have hR' : μ' ((ROWS : ℤ) + 4 * (ρ : ℤ)).toNat = (rv ρ : ℤ) := by
        rw [show ((ROWS : ℤ) + 4 * (ρ : ℤ)).toNat = ROWS + 4 * ρ by omega]; exact hR
      have hH' : μ' ((ROWS : ℤ) + 4 * (ρ : ℤ) + 3).toNat = (hsel ρ : ℤ) := by
        rw [show ((ROWS : ℤ) + 4 * (ρ : ℤ) + 3).toNat = ROWS + 4 * ρ + 3 by omega]; exact hH
      have hA' : μ' ((csr.E_OFF : ℤ) + (rv ρ : ℤ)).toNat = (csr.eOff (rv ρ) : ℤ) := by
        rw [show ((csr.E_OFF : ℤ) + (rv ρ : ℤ)).toNat = csr.E_OFF + rv ρ by omega]; exact hA
      have hB' : μ' ((csr.E_OFF : ℤ) + (rv ρ : ℤ) + 1).toNat = (csr.eOff (rv ρ + 1) : ℤ) := by
        rw [show ((csr.E_OFF : ℤ) + (rv ρ : ℤ) + 1).toNat = csr.E_OFF + rv ρ + 1 by omega]; exact hB
      have hmul1 : nP3 * csr.eOff (rv ρ) ≤ nP3 * csr.eOff numR := Nat.mul_le_mul_left _ (by omega)
      have hmul2 : nP3 * (csr.eOff (rv ρ) + len) ≤ nP3 * csr.eOff numR :=
        Nat.mul_le_mul_left _ (by omega)
      have hbw : ((nP3 * csr.eOff (rv ρ) + M3 * hsel ρ + nP3 * len : ℕ) : ℤ) ≤ lim.word := by
        refine le_trans ?_ hwρ; exact_mod_cast (by rw [Nat.mul_add] at hmul2; omega)
      have hbw' : (nP3 : ℤ) * (csr.eOff (rv ρ) : ℤ) + (M3 : ℤ) * (hsel ρ : ℤ) ≤ lim.word := by
        have : ((nP3 * csr.eOff (rv ρ) + M3 * hsel ρ : ℕ) : ℤ) ≤ lim.word :=
          le_trans (by exact_mod_cast (by omega)) hbw
        push_cast at this; exact this
      light_set (rv ρ : ℤ) using hR', L0
      light_set (csr.eOff (rv ρ) : ℤ) using hA', L0
      light_set (len : ℤ) using hB', hA', hlen', L0
      light_set (hsel ρ : ℤ) using hH', L0
      refine Ends.callToThen (sr2ctFill_meets (d := d + 1) (DST := TG + off ρ) (n := len)
        (base := nP3 * csr.eOff (rv ρ) + M3 * hsel ρ) (step := nP3) (μ := μ') hpf hsw
        (by omega) hbw) ?_
        (by light_side [L0]) (by omega) (by simp [sr2ctFillSteps]; omega)
      rintro r μ2 ⟨rfl, hf1, hf2⟩
      light_set ((off ρ + len : ℕ) : ℤ) using L0, sr2ctFillSteps
      refine Ends.setTo ((ρ + 1 : ℕ) : ℤ) ?_ (by light_side [L0]) (by simp [sr2ctFillSteps]; omega)
      refine ⟨(rv ρ : ℤ), (csr.eOff (rv ρ) : ℤ), (len : ℤ), (hsel ρ : ℤ), 0, μ2, ?_, ?_, ?_⟩
      · simp only [L0, setLocal, List.cons_append, List.nil_append, hS]
      · intro ρ' hρ' t ht
        rcases Nat.lt_succ_iff_lt_or_eq.mp hρ' with h | h
        · have hx1 := hoffS ρ'
          have hx3 : off (ρ' + 1) ≤ off ρ := sr2bOff_mono _ (by omega)
          rw [hf2 _ (by omega)]
          exact hi1 ρ' h t ht
        · subst h
          rw [hlenG] at ht
          rw [← Nat.add_assoc, hf1 t ht]
          congr 1; ring
      · intro x hx
        rw [hf2 x (by omega)]; exact hi2 x (by omega)
    · intro σ hI
      obtain ⟨a, b, c, e, g, μ', rfl, hinv⟩ := hI
      exact ⟨by simp [Cond.Safe], by simp [Cond.Holds, L0], ⟨a, b, c, e, g, μ', rfl, hinv⟩⟩
  have hsum : ∑ ρ ∈ Finset.range nRows, (3 + 1 + (100 + 40 * sr2crELen csr.eOff rv ρ)) + 4 =
      104 * nRows + 40 * off nRows + 4 := by
    have : ∀ n, ∑ ρ ∈ Finset.range n, (3 + 1 + (100 + 40 * sr2crELen csr.eOff rv ρ)) =
        104 * n + 40 * off n := by
      intro n
      induction n with
      | zero => simp [hoff]
      | succ n ih => rw [Finset.sum_range_succ, ih, hoffS n]; ring
    rw [this]
  have hL : frame (L0 ++ [0, 0, 0, 0, 0, 0, 0]) = frame (setLocal (setLocal L0 7 0) 6 0) := by
    rw [show L0 ++ [0, 0, 0, 0, 0, 0, 0] = (L0 ++ [0, 0]) ++ List.replicate 5 0 by simp [L0],
      frame_append_zeros]
    simp [L0, setLocal]
  unfold sr2ctTgSteps
  light_set (0 : ℤ) using L0
  light_set (0 : ℤ) using L0
  rw [← hL]
  refine sr_next _ hloop (by rw [hsum]; simp only [Expr.cost]; omega) ?_
  rintro σ ⟨a, b, c, e, g, μ', rfl, hi1, hi2⟩
  refine Ends.setTo (off nRows : ℤ) ?_ (by light_side [L0]) (by rw [hsum]; simp only [Expr.cost]; omega)
  exact ⟨by simp [L0], hi1, hi2⟩

end APSPResearch.Modular.SharedRows

end
end

module

public import Submission.M109
public meta import Submission.M3
public import Submission.M35
public import Submission.M38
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
# Shared-Rows Root Codec Sub-Module (Pure Bridge + `T_TAB` & `E` Encoders)

1. `rootInstOfListInst`, `srDecodeTriples`, `srDecodeTriples_mem_iff_listSols`,
   `srDecodeTriples_nodup`.
2. `srEncodeTStmt` + `srEncodeT_ends`: builds `EY`-masked transposed `T_TAB` in `O(n^2)` steps.
3. `srEncodeEStmt` + `srEncodeE_ends`: builds `E_OFF`, `E_I`, `E_D` from `RQ` and `Z` in `O(n^2)` steps.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Pure-Math Root Codec Helpers -/

/-- Root `SrListInst` associated with a `ListInst` (`q = 2 ^ w`). -/
def rootInstOfListInst (x : ListInst) (w : ℕ) : SrListInst x.n x.n x.n w :=
  SrListInst.ofRoot
    (fun row i => ((mget x.Z x.n row.val i.val).toNat : ZMod (2 ^ w)))
    (fun row j => ((mget x.X x.n row.val j.val).toNat : ZMod (2 ^ w)))
    (fun j i =>
      if mget x.EY x.n j.val i.val = 1 then
        ((mget x.Y x.n j.val i.val).toNat : ZMod (2 ^ w))
      else 0)
    (fun row i => decide (mget x.RQ x.n row.val i.val = 1))
    (fun row j => decide (mget x.EX x.n row.val j.val = 1))

lemma rootCodec_neg_zmod_val {w a : ℕ} (ha : a < 2 ^ w) :
    (-(a : ZMod (2 ^ w))).val = if a = 0 then 0 else 2 ^ w - a := by
  by_cases ha0 : a = 0
  · subst ha0; simp
  · simp only [ha0, ↓reduceIte]
    have hlt : 2 ^ w - a < 2 ^ w := by omega
    have heq : (-(a : ZMod (2 ^ w))) = ((2 ^ w - a : ℕ) : ZMod (2 ^ w)) := by
      apply neg_eq_of_add_eq_zero_right
      rw [← Nat.cast_add, show a + (2 ^ w - a) = 2 ^ w by omega, ZMod.natCast_self]
    rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

lemma rootCodec_mget_mem {μ : ℕ → ℤ} {base n i j : ℕ} {L : List ℤ}
    (hlen : L.length = n * n) (hseg : Seg μ base L) (hi : i < n) (hj : j < n) :
    μ (base + (i * n + j)) = mget L n i j := by
  have hidx : i * n + j < L.length := by
    rw [hlen]
    have : (i + 1) * n ≤ n * n := Nat.mul_le_mul_right n hi
    linarith
  have h1 := hseg (i * n + j) hidx
  unfold mget
  rw [List.getD_eq_getElem _ _ hidx]
  exact h1

lemma rootCodec_mget_in {L : List ℤ} {n q i j : ℕ}
    (hlen : L.length = n * n) (hin : AllIn L q) (hi : i < n) (hj : j < n) :
    0 ≤ mget L n i j ∧ mget L n i j < (q : ℤ) := by
  have hidx : i * n + j < L.length := by
    rw [hlen]
    have : (i + 1) * n ≤ n * n := Nat.mul_le_mul_right n hi
    linarith
  unfold mget
  rw [List.getD_eq_getElem _ _ hidx]
  exact hin _ (List.getElem_mem hidx)

lemma rootCodec_zmod_eq_iff_mod {w a b c : ℕ} :
    ((a : ZMod (2 ^ w)) + (b : ZMod (2 ^ w)) = (c : ZMod (2 ^ w))) ↔
      ((a : ℤ) + (b : ℤ) - (c : ℤ)) % ((2 ^ w : ℕ) : ℤ) = 0 := by
  have h1 : ((a : ZMod (2 ^ w)) + (b : ZMod (2 ^ w)) = (c : ZMod (2 ^ w))) ↔
      (((a : ℤ) + (b : ℤ) - (c : ℤ) : ℤ) : ZMod (2 ^ w)) = 0 := by
    push_cast
    exact ⟨fun h => sub_eq_zero.mpr h, fun h => sub_eq_zero.mp h⟩
  rw [h1, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.dvd_iff_emod_eq_zero]

/-- Filter and project 5-word `SrSol` records to 3-word `listTask` triples `(v, i, j)`. -/
def srDecodeTriples {w : ℕ} (x : ListInst) (L : List (SrSol x.n x.n x.n w)) :
    List (ℕ × ℕ × ℕ) :=
  L.filterMap fun s =>
    if mget x.EX x.n s.v.val s.j.val = 1 ∧
       mget x.EY x.n s.j.val s.i.val = 1 ∧
       mget x.RQ x.n s.v.val s.i.val = 1 then
      some (s.v.val, s.i.val, s.j.val)
    else none

lemma srDecodeTriples_mem_iff_listSols {x : ListInst} {w : ℕ} {μ : ℕ → ℤ} {fr : ℕ}
    (hpre : x.Pre μ fr) (hq : x.q = 2 ^ w) {L : List (SrSol x.n x.n x.n w)}
    (hcov : ∀ s, s ∈ L ↔ s ∈ srListSols (rootInstOfListInst x w)) (t : ℕ × ℕ × ℕ) :
    t ∈ srDecodeTriples x L ↔ t ∈ listSols x := by
  rcases t with ⟨row, i, j⟩
  unfold srDecodeTriples listSols
  simp only [List.mem_filterMap, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨s, hsL, hsome⟩
    split_ifs at hsome with hmask
    · injection hsome with hteq
      rcases Prod.mk.inj hteq with ⟨rfl, hteq2⟩
      rcases Prod.mk.inj hteq2 with ⟨rfl, rfl⟩
      have hsRoot := (mem_srListSols_ofRoot _ _ _ _ _ s).mp ((hcov s).mp hsL)
      have hXnn := (rootCodec_mget_in hpre.lenX hpre.inX s.v.isLt s.j.isLt).1
      have hYnn := (rootCodec_mget_in hpre.lenY hpre.inY s.j.isLt s.i.isLt).1
      have hZnn := (rootCodec_mget_in hpre.lenZ hpre.inZ s.v.isLt s.i.isLt).1
      have hsum := hsRoot.2.2.2.2
      simp only [hmask.2.1, ↓reduceIte] at hsum
      rw [rootCodec_zmod_eq_iff_mod] at hsum
      rw [Int.toNat_of_nonneg hXnn, Int.toNat_of_nonneg hYnn, Int.toNat_of_nonneg hZnn] at hsum
      exact ⟨⟨s.v.isLt, s.i.isLt, s.j.isLt⟩, hmask.2.2, hmask.1, hmask.2.1, hq ▸ hsum⟩
  · rintro ⟨⟨hv, hi, hj⟩, hRQ, hEX, hEY, hmod⟩
    let vF : Fin x.n := ⟨row, hv⟩
    let iF : Fin x.n := ⟨i, hi⟩
    let jF : Fin x.n := ⟨j, hj⟩
    let s : SrSol x.n x.n x.n w :=
      ⟨vF, iF, ((mget x.Z x.n row i).toNat : ZMod (2 ^ w)),
       jF, -((mget x.X x.n row j).toNat : ZMod (2 ^ w))⟩
    have hXnn := (rootCodec_mget_in hpre.lenX hpre.inX hv hj).1
    have hYnn := (rootCodec_mget_in hpre.lenY hpre.inY hj hi).1
    have hZnn := (rootCodec_mget_in hpre.lenZ hpre.inZ hv hi).1
    have hsum : ((mget x.X x.n row j).toNat : ZMod (2 ^ w)) +
        ((mget x.Y x.n j i).toNat : ZMod (2 ^ w)) =
        ((mget x.Z x.n row i).toNat : ZMod (2 ^ w)) := by
      rw [rootCodec_zmod_eq_iff_mod, Int.toNat_of_nonneg hXnn, Int.toNat_of_nonneg hYnn,
        Int.toNat_of_nonneg hZnn]
      exact hq ▸ hmod
    have hsMem : s ∈ srListSols (rootInstOfListInst x w) := by
      unfold rootInstOfListInst
      rw [mem_srListSols_ofRoot]
      refine ⟨by simp [s, vF, iF, hRQ], rfl, by simp [s, vF, jF, hEX], rfl, ?_⟩
      simpa [s, vF, iF, jF, hEY] using hsum
    refine ⟨s, (hcov s).mpr hsMem, ?_⟩
    simp [s, vF, iF, jF, hEX, hEY, hRQ]

lemma srDecodeTriples_nodup {x : ListInst} {w : ℕ} {L : List (SrSol x.n x.n x.n w)}
    (hnodup : L.Nodup)
    (hsound : ∀ s ∈ L, s ∈ srListSols (rootInstOfListInst x w)) :
    (srDecodeTriples x L).Nodup := by
  induction L with
  | nil => simp [srDecodeTriples]
  | cons s rest ih =>
    rw [List.nodup_cons] at hnodup
    have ih' := ih hnodup.2 fun t ht => hsound t (List.mem_cons_of_mem s ht)
    unfold srDecodeTriples at ih' ⊢
    simp only [List.filterMap_cons]
    split_ifs with hmask
    · rw [List.nodup_cons]
      refine ⟨?_, ih'⟩
      intro hmem
      rcases List.mem_filterMap.mp hmem with ⟨t, ht, hsome⟩
      split_ifs at hsome with hmask_t
      injection hsome with hteq
      rcases Prod.mk.inj hteq with ⟨hv, hteq2⟩
      rcases Prod.mk.inj hteq2 with ⟨hi, hj⟩
      have hsRoot := (mem_srListSols_ofRoot _ _ _ _ _ s).mp (hsound s (List.mem_cons_self ..))
      have htRoot := (mem_srListSols_ofRoot _ _ _ _ _ t).mp (hsound t (List.mem_cons_of_mem s ht))
      have hseq : t = s := by
        ext
        · exact hv
        · exact hi
        · rw [htRoot.2.1, hsRoot.2.1, Fin.ext hv, Fin.ext hi]
        · exact hj
        · rw [htRoot.2.2.2.1, hsRoot.2.2.2.1, Fin.ext hv, Fin.ext hj]
      exact hnodup.1 (hseq ▸ ht)
    · exact ih'

/-! ## 2. Phase 1 (`srEncodeTStmt` + `srEncodeT_ends`) -/

/-- Phase 1 of `srEncodeRootCsrBody`: fill `T_TAB[i * n + j] := if EY[j * n + i] = 1 then Y[j * n + i] else 0`.
Locals: `0: n`, `3: yAddr`, `6: eyAddr`, `8: T_TAB`, scratch `14: i`, `15: j`, `16: val`. -/
def srEncodeTStmt : Stmt :=
  .set 14 (k 0) ;;
  .while (v 14 <' v 0)
    (.set 15 (k 0) ;;
     .while (v 15 <' v 0)
       (.ite (M (v 6 +' v 15 *' v 0 +' v 14) =' k 1)
          (.set 16 (M (v 3 +' v 15 *' v 0 +' v 14)))
          (.set 16 (k 0)) ;;
        .store (v 8 +' v 14 *' v 0 +' v 15) (v 16) ;;
        .set 15 (v 15 +' k 1)) ;;
     .set 14 (v 14 +' k 1))

lemma srEncodeT_ends {lim : Limits} {P : Program} {d w : ℕ}
    {x : ListInst} {loc μ : ℕ → ℤ} {fr T_TAB : ℕ}
    (hpre : x.Pre μ fr) (hq : x.q = 2 ^ w)
    (h0 : loc 0 = (x.n : ℤ)) (h3 : loc 3 = (x.y : ℤ))
    (h6 : loc 6 = (x.ey : ℤ)) (h8 : loc 8 = (T_TAB : ℤ))
    (hspT : T_TAB + x.n * x.n ≤ lim.space)
    (hspIn : x.y + x.n * x.n ≤ lim.space ∧ x.ey + x.n * x.n ≤ lim.space)
    (hdisj : (x.y + x.n * x.n ≤ T_TAB ∨ T_TAB + x.n * x.n ≤ x.y) ∧
             (x.ey + x.n * x.n ≤ T_TAB ∨ T_TAB + x.n * x.n ≤ x.ey))
    (hsw : (lim.space : ℤ) ≤ lim.word) (hwq : ((2 ^ w : ℕ) : ℤ) ≤ lim.word) :
    Ends lim P d srEncodeTStmt ⟨loc, μ⟩ (50 * x.n * x.n + 20 * x.n + 20) fun σ =>
      (∀ r < 14, σ.loc r = loc r) ∧
      (∀ a, a < T_TAB ∨ T_TAB + x.n * x.n ≤ a → σ.mem a = μ a) ∧
      (∀ (i j : Fin x.n),
        σ.mem (T_TAB + i.val * x.n + j.val) = (((rootInstOfListInst x w).T i j).val : ℤ)) := by
  have hw1 : (1 : ℤ) ≤ lim.word := by
    have : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by norm_num); omega
  unfold srEncodeTStmt
  refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (by omega)) (by light_time)
  let I (i : ℕ) (σ : State) : Prop :=
    i ≤ x.n ∧ (∀ r < 14, σ.loc r = loc r) ∧ σ.loc 14 = (i : ℤ) ∧
    (∀ a, a < T_TAB ∨ T_TAB + i * x.n ≤ a → σ.mem a = μ a) ∧
    (∀ (i' j' : Fin x.n), i'.val < i →
      σ.mem (T_TAB + i'.val * x.n + j'.val) = (((rootInstOfListInst x w).T i' j').val : ℤ))
  refine (Ends.while (Q := I x.n) I x.n (fun _ => 45 * x.n + 15) ?_ ?_ ?_).mono ?_ ?_
  · refine ⟨Nat.zero_le _, fun r hr => by simp [Function.update_of_ne (by omega : r ≠ 14)],
      by simp, fun _ _ => rfl, fun _ _ hi => by omega⟩
  · intro i ⟨loci, μi⟩ hi ⟨_, hloc, h14, hpres, hdone⟩
    dsimp only at hloc h14 hpres hdone
    have h0i : loci 0 = (x.n : ℤ) := by rw [hloc 0 (by omega), h0]
    refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h14, h0i]; omega, ?_⟩
    refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (by omega)) (by light_time)
    let J (j : ℕ) (σ : State) : Prop :=
      j ≤ x.n ∧ (∀ r < 14, σ.loc r = loc r) ∧ σ.loc 14 = (i : ℤ) ∧ σ.loc 15 = (j : ℤ) ∧
      (∀ a, a < T_TAB ∨ T_TAB + i * x.n + j ≤ a → σ.mem a = μ a) ∧
      (∀ (i' j' : Fin x.n), i'.val < i →
        σ.mem (T_TAB + i'.val * x.n + j'.val) = (((rootInstOfListInst x w).T i' j').val : ℤ)) ∧
      (∀ (j' : Fin x.n), j'.val < j →
        σ.mem (T_TAB + i * x.n + j'.val) = (((rootInstOfListInst x w).T ⟨i, hi⟩ j').val : ℤ))
    refine sr_next (45 * x.n + 6)
      ((Ends.while (Q := J x.n) J x.n (fun _ => 40) ?_ ?_ ?_).mono ?_ fun σ hJ => hJ)
      (by simp only [Expr.cost]; omega) fun ⟨locf, μf⟩ ⟨_, hlocf, h14f, _, hpresf, hdonef, hrowf⟩ => ?_
    · refine ⟨Nat.zero_le _, fun r hr => by simp [Function.update_of_ne (by omega : r ≠ 15), hloc r hr],
        by simp [h14], by simp, fun a ha => hpres a (by omega), hdone, fun _ hj => by omega⟩
    · intro j ⟨locj, μj⟩ hj ⟨_, hlocj, h14j, h15j, hpresj, hdonej, hrowj⟩
      dsimp only at hlocj h14j h15j hpresj hdonej hrowj
      have h0j : locj 0 = (x.n : ℤ) := by rw [hlocj 0 (by omega), h0]
      have h3j : locj 3 = (x.y : ℤ) := by rw [hlocj 3 (by omega), h3]
      have h6j : locj 6 = (x.ey : ℤ) := by rw [hlocj 6 (by omega), h6]
      have h8j : locj 8 = (T_TAB : ℤ) := by rw [hlocj 8 (by omega), h8]
      refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h15j, h0j]; omega, ?_⟩
      have hji_lt : j * x.n + i < x.n * x.n := by
        have : (j + 1) * x.n ≤ x.n * x.n := Nat.mul_le_mul_right x.n hj; linarith
      have hij_lt : i * x.n + j < x.n * x.n := by
        have : (i + 1) * x.n ≤ x.n * x.n := Nat.mul_le_mul_right x.n hi; linarith
      have hey_addr : SrGives lim ⟨locj, μj⟩ (v 6 +' v 15 *' v 0 +' v 14) ((x.ey + j * x.n + i : ℕ) : ℤ) := by
        have hm : SrGives lim ⟨locj, μj⟩ (v 15 *' v 0) ((j * x.n : ℕ) : ℤ) :=
          sr_gv_mulN (sr_gv_var h15j) (sr_gv_var h0j) (by omega)
        have ha1 : SrGives lim ⟨locj, μj⟩ (v 6 +' v 15 *' v 0) ((x.ey + j * x.n : ℕ) : ℤ) :=
          sr_gv_addN (sr_gv_var h6j) hm (by omega)
        exact sr_gv_addN ha1 (sr_gv_var h14j) (by omega)
      have hey_val : μj (x.ey + j * x.n + i) = mget x.EY x.n j i := by
        have hpres_ey : μj (x.ey + j * x.n + i) = μ (x.ey + j * x.n + i) :=
          hpresj _ (by rcases hdisj.2 with h | h <;> omega)
        rw [hpres_ey, add_assoc]
        exact rootCodec_mget_mem hpre.lenEY hpre.segEY hj hi
      have hey_gv : SrGives lim ⟨locj, μj⟩ (M (v 6 +' v 15 *' v 0 +' v 14)) (mget x.EY x.n j i) :=
        sr_gv_load hey_addr (by omega) hey_val
      set tVal : ℤ := (((rootInstOfListInst x w).T ⟨i, hi⟩ ⟨j, hj⟩).val : ℤ)
      have hT_eq : tVal = if mget x.EY x.n j i = 1 then mget x.Y x.n j i else 0 := by
        dsimp only [tVal, rootInstOfListInst, SrListInst.ofRoot]
        split_ifs with hEY
        · have hYin := rootCodec_mget_in hpre.lenY hpre.inY hj hi
          have hYlt : (mget x.Y x.n j i).toNat < 2 ^ w := by omega
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hYlt, Int.toNat_of_nonneg hYin.1]
        · simp
      have hite_ends : Ends lim P d
          (.ite (M (v 6 +' v 15 *' v 0 +' v 14) =' k 1)
            (.set 16 (M (v 3 +' v 15 *' v 0 +' v 14)))
            (.set 16 (k 0)))
          ⟨locj, μj⟩ 24 fun σ' => σ' = ⟨Function.update locj 16 tVal, μj⟩ := by
        refine Ends.ite 12 ⟨hey_gv.1, by simp [Expr.Safe]; omega⟩ (fun h1 => ?_) (fun h0' => ?_) (by simp only [Cond.cost, Expr.cost]; omega)
        · have hEY1 : mget x.EY x.n j i = 1 := by
            rw [Cond.Holds] at h1; rw [hey_gv.2] at h1; exact h1
          have hy_addr : SrGives lim ⟨locj, μj⟩ (v 3 +' v 15 *' v 0 +' v 14) ((x.y + j * x.n + i : ℕ) : ℤ) := by
            have hm : SrGives lim ⟨locj, μj⟩ (v 15 *' v 0) ((j * x.n : ℕ) : ℤ) :=
              sr_gv_mulN (sr_gv_var h15j) (sr_gv_var h0j) (by omega)
            have ha1 : SrGives lim ⟨locj, μj⟩ (v 3 +' v 15 *' v 0) ((x.y + j * x.n : ℕ) : ℤ) :=
              sr_gv_addN (sr_gv_var h3j) hm (by omega)
            exact sr_gv_addN ha1 (sr_gv_var h14j) (by omega)
          have hy_val : μj (x.y + j * x.n + i) = mget x.Y x.n j i := by
            have hpres_y : μj (x.y + j * x.n + i) = μ (x.y + j * x.n + i) :=
              hpresj _ (by rcases hdisj.1 with h | h <;> omega)
            rw [hpres_y, add_assoc]
            exact rootCodec_mget_mem hpre.lenY hpre.segY hj hi
          refine sr_set tVal rfl ?_ (by light_time)
          rw [hT_eq]; simp only [hEY1, ↓reduceIte]
          exact sr_gv_load hy_addr (by omega) hy_val
        · have hEY0 : mget x.EY x.n j i ≠ 1 := by
            rw [Cond.Holds] at h0'; rw [hey_gv.2] at h0'; exact h0'
          refine sr_set tVal rfl ?_ (by light_time)
          rw [hT_eq]; simp only [hEY0, ↓reduceIte]
          exact sr_gv_const (c := 0) (by omega)
      refine sr_next 24 hite_ends (by omega) fun σ' hσ' => ?_
      subst hσ'
      set locj1 := Function.update locj 16 tVal
      have ha_t : SrGives lim ⟨locj1, μj⟩ (v 8 +' v 14 *' v 0 +' v 15) ((T_TAB + i * x.n + j : ℕ) : ℤ) := by
        have hm : SrGives lim ⟨locj1, μj⟩ (v 14 *' v 0) ((i * x.n : ℕ) : ℤ) :=
          sr_gv_mulN (sr_gv_var (show locj1 14 = (i : ℤ) by simp [locj1, h14j]))
            (sr_gv_var (show locj1 0 = (x.n : ℤ) by simp [locj1, h0j])) (by omega)
        have ha1 : SrGives lim ⟨locj1, μj⟩ (v 8 +' v 14 *' v 0) ((T_TAB + i * x.n : ℕ) : ℤ) :=
          sr_gv_addN (sr_gv_var (show locj1 8 = (T_TAB : ℤ) by simp [locj1, h8j])) hm (by omega)
        exact sr_gv_addN ha1 (sr_gv_var (show locj1 15 = (j : ℤ) by simp [locj1, h15j])) (by omega)
      refine sr_storeThen (T_TAB + i * x.n + j) tVal ?_
        ⟨ha_t, sr_gv_var (show locj1 16 = tVal by simp [locj1]), by omega⟩ (by light_time)
      have h15' : SrGives lim ⟨locj1, Function.update μj (T_TAB + i * x.n + j) tVal⟩ (v 15 +' k 1) ((j + 1 : ℕ) : ℤ) :=
        sr_gv_addN (sr_gv_var (show locj1 15 = (j : ℤ) by simp [locj1, h15j]))
          (sr_gv_const (c := 1) (by omega)) (by omega)
      refine sr_set ((j + 1 : ℕ) : ℤ) ?_ h15' (by light_time)
      refine ⟨by omega,
        fun r hr => by simp [locj1, Function.update_of_ne (by omega : r ≠ 15), Function.update_of_ne (by omega : r ≠ 16), hlocj r hr],
        by simp [locj1, h14j], by simp,
        fun a ha => by dsimp only; rw [Function.update_of_ne (by omega)]; exact hpresj a (by omega),
        fun i' j' hi' => by
          dsimp only
          have hne : T_TAB + i'.val * x.n + j'.val ≠ T_TAB + i * x.n + j := by
            have : (i'.val + 1) * x.n ≤ i * x.n := Nat.mul_le_mul_right x.n hi'
            have := j'.isLt; linarith
          rw [Function.update_of_ne hne]; exact hdonej i' j' hi',
        fun j' hj' => by
          dsimp only
          by_cases hjj : j'.val = j
          · have hfeq : j' = ⟨j, hj⟩ := Fin.ext hjj; subst hfeq; simp [tVal]
          · rw [Function.update_of_ne (by omega)]; exact hrowj j' (by omega)⟩
    · intro ⟨locf, μf⟩ hJ
      have ⟨_, hlocf, _, h15f, _, _, _⟩ := hJ; dsimp only at hlocf h15f
      have h0f : locf 0 = (x.n : ℤ) := by rw [hlocf 0 (by omega), h0]
      exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h15f, h0f]; omega, hJ⟩
    · have hcc : (v 15 <' v 0).cost = 3 := rfl
      simp only [hcc, Finset.sum_const, Finset.card_range, smul_eq_mul]; omega
    · dsimp only at hlocf h14f hpresf hdonef hrowf
      have hnn : x.n ≤ x.n * x.n := Nat.le_mul_self x.n
      have h14' : SrGives lim ⟨locf, μf⟩ (v 14 +' k 1) ((i + 1 : ℕ) : ℤ) :=
        sr_gv_addN (sr_gv_var h14f) (sr_gv_const (c := 1) (by omega)) (by omega)
      refine sr_set ((i + 1 : ℕ) : ℤ) ?_ h14' (by light_time)
      refine ⟨by omega,
        fun r hr => by simp [Function.update_of_ne (by omega : r ≠ 14), hlocf r hr],
        by simp,
        fun a ha => by
          have : (i + 1) * x.n = i * x.n + x.n := Nat.succ_mul i x.n
          exact hpresf a (by omega),
        fun i' j' hi' => by
          by_cases hii : i'.val = i
          · have hfeq : i' = ⟨i, hi⟩ := Fin.ext hii; subst hfeq; exact hrowf j' j'.isLt
          · exact hdonef i' j' (by omega)⟩
  · intro ⟨locf, μf⟩ hI
    have ⟨_, hlocf, h14f, _, _⟩ := hI; dsimp only at hlocf h14f
    have h0f : locf 0 = (x.n : ℤ) := by rw [hlocf 0 (by omega), h0]
    exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h14f, h0f]; omega, hI⟩
  · have hcc : (v 14 <' v 0).cost = 3 := rfl
    simp only [hcc, Finset.sum_const, Finset.card_range, smul_eq_mul, Expr.cost]
    have hmul : x.n * (3 + 1 + (45 * x.n + 15)) = 45 * (x.n * x.n) + 19 * x.n := by ring
    have h50 : 50 * x.n * x.n = 50 * (x.n * x.n) := by ring
    omega
  · intro σ ⟨_, hloc, _, hpres, hdone⟩
    exact ⟨hloc, hpres, fun i j => hdone i j i.isLt⟩

/-! ## 3. Phase 2 (`srEncodeEStmt` + `srEncodeE_ends`) -/

/-- Phase 2 of `srEncodeRootCsrBody`: build `E_OFF`, `E_I`, `E_D` from `RQ` and `Z`.
Locals: `0: n`, `4: zAddr`, `7: rqAddr`, `9: E_OFF`, `10: E_I`, `11: E_D`,
scratch `14: row`, `15: i`, `16: ePos`. -/
def srEncodeEStmt : Stmt :=
  .set 16 (k 0) ;;
  .set 14 (k 0) ;;
  .while (v 14 <' v 0)
    (.store (v 9 +' v 14) (v 16) ;;
     .set 15 (k 0) ;;
     .while (v 15 <' v 0)
       (.ite (M (v 7 +' v 14 *' v 0 +' v 15) =' k 1)
          (.store (v 10 +' v 16) (v 15) ;;
           .store (v 11 +' v 16) (M (v 4 +' v 14 *' v 0 +' v 15)) ;;
           .set 16 (v 16 +' k 1))
          .skip ;;
        .set 15 (v 15 +' k 1)) ;;
     .set 14 (v 14 +' k 1)) ;;
  .store (v 9 +' v 0) (v 16)

/-- Pure specification of `eOff row`: number of `(row', i)` with `row' < row` and `RQ[row', i] = 1`. -/
def rootECountRow (x : ListInst) (row iMax : ℕ) : ℕ :=
  ((List.range iMax).filter fun i => decide (mget x.RQ x.n row i = 1)).length

def rootEOff (x : ListInst) (row : ℕ) : ℕ :=
  ∑ row' ∈ Finset.range row, rootECountRow x row' x.n

lemma rootECountRow_succ (x : ListInst) (row i : ℕ) :
    rootECountRow x row (i + 1) =
      rootECountRow x row i + if mget x.RQ x.n row i = 1 then 1 else 0 := by
  unfold rootECountRow
  rw [List.range_succ, List.filter_append, List.length_append]
  by_cases h : mget x.RQ x.n row i = 1 <;> simp [h]

lemma rootECountRow_le (x : ListInst) (row iMax : ℕ) : rootECountRow x row iMax ≤ iMax := by
  unfold rootECountRow
  exact le_trans (List.length_filter_le _ _) (by simp)

lemma rootEOff_zero (x : ListInst) : rootEOff x 0 = 0 := by simp [rootEOff]

lemma rootEOff_succ (x : ListInst) (row : ℕ) :
    rootEOff x (row + 1) = rootEOff x row + rootECountRow x row x.n := by
  simp [rootEOff, Finset.sum_range_succ]

lemma rootEOff_mono_le (x : ListInst) {a b : ℕ} (hab : a ≤ b) : rootEOff x a ≤ rootEOff x b := by
  induction b with
  | zero => have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab; rw [ha0]
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · rw [rootEOff_succ]; exact le_trans (ih (by omega)) (Nat.le_add_right _ _)

lemma rootEOff_le (x : ListInst) (row : ℕ) : rootEOff x row ≤ row * x.n := by
  induction row with
  | zero => simp [rootEOff]
  | succ row ih =>
    rw [rootEOff_succ, Nat.succ_mul]
    exact Nat.add_le_add ih (rootECountRow_le x row x.n)

lemma srEncodeE_ends {lim : Limits} {P : Program} {d w : ℕ}
    {x : ListInst} {loc μ : ℕ → ℤ} {fr E_OFF E_I E_D : ℕ}
    (hpre : x.Pre μ fr) (hq : x.q = 2 ^ w)
    (h0 : loc 0 = (x.n : ℤ)) (h4 : loc 4 = (x.z : ℤ)) (h7 : loc 7 = (x.rq : ℤ))
    (h9 : loc 9 = (E_OFF : ℤ)) (h10 : loc 10 = (E_I : ℤ)) (h11 : loc 11 = (E_D : ℤ))
    (hspE : E_OFF + x.n + 1 ≤ lim.space ∧ E_I + x.n * x.n ≤ lim.space ∧ E_D + x.n * x.n ≤ lim.space)
    (hspIn : x.z + x.n * x.n ≤ lim.space ∧ x.rq + x.n * x.n ≤ lim.space)
    (hdisjOut :
      (E_OFF + x.n + 1 ≤ E_I ∨ E_I + x.n * x.n ≤ E_OFF) ∧
      (E_OFF + x.n + 1 ≤ E_D ∨ E_D + x.n * x.n ≤ E_OFF) ∧
      (E_I + x.n * x.n ≤ E_D ∨ E_D + x.n * x.n ≤ E_I))
    (hdisjIn :
      (x.z + x.n * x.n ≤ E_OFF ∨ E_OFF + x.n + 1 ≤ x.z) ∧
      (x.z + x.n * x.n ≤ E_I ∨ E_I + x.n * x.n ≤ x.z) ∧
      (x.z + x.n * x.n ≤ E_D ∨ E_D + x.n * x.n ≤ x.z) ∧
      (x.rq + x.n * x.n ≤ E_OFF ∨ E_OFF + x.n + 1 ≤ x.rq) ∧
      (x.rq + x.n * x.n ≤ E_I ∨ E_I + x.n * x.n ≤ x.rq) ∧
      (x.rq + x.n * x.n ≤ E_D ∨ E_D + x.n * x.n ≤ x.rq))
    (hsw : (lim.space : ℤ) ≤ lim.word) (hwq : ((2 ^ w : ℕ) : ℤ) ≤ lim.word) :
    Ends lim P d srEncodeEStmt ⟨loc, μ⟩ (55 * x.n * x.n + 25 * x.n + 30) fun σ =>
      (∀ r < 14, σ.loc r = loc r) ∧
      (∀ a, (a < E_OFF ∨ E_OFF + x.n + 1 ≤ a) →
            (a < E_I ∨ E_I + x.n * x.n ≤ a) →
            (a < E_D ∨ E_D + x.n * x.n ≤ a) → σ.mem a = μ a) ∧
      (∀ row ≤ x.n, σ.mem (E_OFF + row) = (rootEOff x row : ℤ)) ∧
      ∃ (eI : ℕ → Fin x.n) (eD : ℕ → ZMod (2 ^ w)),
        (∀ p < rootEOff x x.n, σ.mem (E_I + p) = ((eI p).val : ℤ) ∧ σ.mem (E_D + p) = ((eD p).val : ℤ)) ∧
        (∀ (row : Fin x.n) (p : ℕ), rootEOff x row.val ≤ p → p < rootEOff x (row.val + 1) →
          eD p ∈ (rootInstOfListInst x w).E row (eI p)) ∧
        (∀ (row : Fin x.n) (p₁ p₂ : ℕ),
          rootEOff x row.val ≤ p₁ → p₁ < p₂ → p₂ < rootEOff x (row.val + 1) → (eI p₁).val < (eI p₂).val) ∧
        (∀ (row : Fin x.n) (i : Fin x.n) (d : ZMod (2 ^ w)),
          d ∈ (rootInstOfListInst x w).E row i →
            ∃ p, rootEOff x row.val ≤ p ∧ p < rootEOff x (row.val + 1) ∧ eI p = i ∧ eD p = d) := by
  have hn_pos := hpre.n_pos
  have hw1 : (1 : ℤ) ≤ lim.word := by
    have : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by norm_num); omega
  unfold srEncodeEStmt
  refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (by omega)) (by light_time)
  refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (by omega)) (by light_time)
  let Inv (row : ℕ) (σ : State) : Prop :=
    row ≤ x.n ∧ (∀ r < 14, σ.loc r = loc r) ∧ σ.loc 14 = (row : ℤ) ∧ σ.loc 16 = (rootEOff x row : ℤ) ∧
    (∀ a, (a < E_OFF ∨ E_OFF + row ≤ a) → (a < E_I ∨ E_I + rootEOff x row ≤ a) →
          (a < E_D ∨ E_D + rootEOff x row ≤ a) → σ.mem a = μ a) ∧
    (∀ row' < row, σ.mem (E_OFF + row') = (rootEOff x row' : ℤ)) ∧
    ∃ (eI : ℕ → Fin x.n) (eD : ℕ → ZMod (2 ^ w)),
      (∀ p < rootEOff x row, σ.mem (E_I + p) = ((eI p).val : ℤ) ∧ σ.mem (E_D + p) = ((eD p).val : ℤ)) ∧
      (∀ (row' : Fin x.n), row'.val < row → ∀ p, rootEOff x row'.val ≤ p → p < rootEOff x (row'.val + 1) →
        eD p ∈ (rootInstOfListInst x w).E row' (eI p)) ∧
      (∀ (row' : Fin x.n), row'.val < row → ∀ p₁ p₂,
        rootEOff x row'.val ≤ p₁ → p₁ < p₂ → p₂ < rootEOff x (row'.val + 1) → (eI p₁).val < (eI p₂).val) ∧
      (∀ (row' : Fin x.n), row'.val < row → ∀ (i : Fin x.n) (d : ZMod (2 ^ w)),
        d ∈ (rootInstOfListInst x w).E row' i →
          ∃ p, rootEOff x row'.val ≤ p ∧ p < rootEOff x (row'.val + 1) ∧ eI p = i ∧ eD p = d)
  refine sr_next (55 * x.n * x.n + 25 * x.n + 10)
    ((Ends.while (Q := Inv x.n) Inv x.n (fun _ => 50 * x.n + 20) ?_ ?_ ?_).mono ?_ fun σ h => h)
    (by simp only [Expr.cost]; omega) fun ⟨locf, μf⟩ ⟨_, hlocf, _, h16f, hpresf, hofff, eI, eD, hmem, hsound, hstrict, hcomp⟩ => ?_
  · refine ⟨Nat.zero_le _, fun r hr => by simp [Function.update_of_ne (by omega : r ≠ 14), Function.update_of_ne (by omega : r ≠ 16)],
      by simp, by simp [rootEOff_zero], fun _ _ _ _ => rfl, fun _ hv => by omega,
      fun _ => ⟨0, hn_pos⟩, fun _ => 0,
      fun p hp => by rw [rootEOff_zero] at hp; omega,
      fun _ hv => by omega, fun _ hv => by omega, fun _ hv => by omega⟩
  · intro row ⟨locv, μv⟩ hv ⟨_, hlocv, h14v, h16v, hpresv, hoffv, eI0, eD0, hmem0, hsound0, hstrict0, hcomp0⟩
    dsimp only at hlocv h14v h16v hpresv hoffv hmem0 hsound0 hstrict0 hcomp0
    have h0v : locv 0 = (x.n : ℤ) := by rw [hlocv 0 (by omega), h0]
    have h9v : locv 9 = (E_OFF : ℤ) := by rw [hlocv 9 (by omega), h9]
    have heOff_le : rootEOff x row ≤ row * x.n := rootEOff_le x row
    have hvn_le : row * x.n ≤ x.n * x.n := Nat.mul_le_mul_right x.n (le_of_lt hv)
    refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h14v, h0v]; omega, ?_⟩
    have ha_off : SrGives lim ⟨locv, μv⟩ (v 9 +' v 14) ((E_OFF + row : ℕ) : ℤ) :=
      sr_gv_addN (sr_gv_var h9v) (sr_gv_var h14v) (by omega)
    refine sr_storeThen (E_OFF + row) (rootEOff x row : ℤ) ?_ ⟨ha_off, sr_gv_var h16v, by omega⟩ (by light_time)
    set μv1 := Function.update μv (E_OFF + row) (rootEOff x row : ℤ)
    refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (by omega)) (by light_time)
    let J (i : ℕ) (σ : State) : Prop :=
      i ≤ x.n ∧ (∀ r < 14, σ.loc r = loc r) ∧ σ.loc 14 = (row : ℤ) ∧ σ.loc 15 = (i : ℤ) ∧
      σ.loc 16 = ((rootEOff x row + rootECountRow x row i : ℕ) : ℤ) ∧
      (∀ a, (a < E_OFF ∨ E_OFF + row + 1 ≤ a) →
            (a < E_I ∨ E_I + (rootEOff x row + rootECountRow x row i) ≤ a) →
            (a < E_D ∨ E_D + (rootEOff x row + rootECountRow x row i) ≤ a) → σ.mem a = μ a) ∧
      (∀ row' ≤ row, σ.mem (E_OFF + row') = (rootEOff x row' : ℤ)) ∧
      ∃ (eI : ℕ → Fin x.n) (eD : ℕ → ZMod (2 ^ w)),
        (∀ p < rootEOff x row + rootECountRow x row i,
          σ.mem (E_I + p) = ((eI p).val : ℤ) ∧ σ.mem (E_D + p) = ((eD p).val : ℤ)) ∧
        (∀ p < rootEOff x row, eI p = eI0 p ∧ eD p = eD0 p) ∧
        (∀ p, rootEOff x row ≤ p → p < rootEOff x row + rootECountRow x row i →
          (eI p).val < i ∧ eD p ∈ (rootInstOfListInst x w).E ⟨row, hv⟩ (eI p)) ∧
        (∀ p₁ p₂, rootEOff x row ≤ p₁ → p₁ < p₂ → p₂ < rootEOff x row + rootECountRow x row i →
          (eI p₁).val < (eI p₂).val) ∧
        (∀ (i' : Fin x.n) (d : ZMod (2 ^ w)), i'.val < i →
          d ∈ (rootInstOfListInst x w).E ⟨row, hv⟩ i' →
            ∃ p, rootEOff x row ≤ p ∧ p < rootEOff x row + rootECountRow x row i ∧ eI p = i' ∧ eD p = d)
    refine sr_next (50 * x.n + 6)
      ((Ends.while (Q := J x.n) J x.n (fun _ => 45) ?_ ?_ ?_).mono ?_ fun σ h => h)
      (by simp only [Expr.cost]; omega) fun ⟨locf, μf⟩ ⟨_, hlocf, h14f, _, h16f, hpresf, hofff, eIf, eDf, hmemf, hagree, hcur_snd, hcur_str, hcur_cmp⟩ => ?_
    · refine ⟨Nat.zero_le _, fun r hr => by simp [Function.update_of_ne (by omega : r ≠ 15), hlocv r hr],
        by simp [h14v], by simp, by simp [rootECountRow, h16v],
        fun a ha1 ha2 ha3 => by
          dsimp only [μv1]; rw [Function.update_of_ne (by omega)]
          exact hpresv a (by omega) (by simpa [rootECountRow] using ha2) (by simpa [rootECountRow] using ha3),
        fun row' hv' => by
          dsimp only [μv1]
          by_cases hvv : row' = row
          · subst hvv; simp
          · rw [Function.update_of_ne (by omega)]; exact hoffv row' (by omega),
        eI0, eD0,
        fun p hp => by
          simp only [rootECountRow, List.range_zero, List.filter_nil, List.length_nil, add_zero] at hp
          dsimp only [μv1]
          have hneI : E_I + p ≠ E_OFF + row := by rcases hdisjOut.1 with h | h <;> omega
          have hneD : E_D + p ≠ E_OFF + row := by rcases hdisjOut.2.1 with h | h <;> omega
          rw [Function.update_of_ne hneI, Function.update_of_ne hneD]; exact hmem0 p hp,
        fun _ _ => ⟨rfl, rfl⟩,
        fun _ h1 h2 => by simp [rootECountRow] at h2; omega,
        fun _ _ h1 h2 h3 => by simp [rootECountRow] at h3; omega,
        fun _ _ hi' => by omega⟩
    · intro i ⟨loci, μi⟩ hi ⟨_, hloci, h14i, h15i, h16i, hpresi, hoffi, eIi, eDi, hmemi, hagreei, hcsnd, hcstr, hccmp⟩
      dsimp only at hloci h14i h15i h16i hpresi hoffi hmemi hagreei hcsnd hcstr hccmp
      have h0i : loci 0 = (x.n : ℤ) := by rw [hloci 0 (by omega), h0]
      have h4i : loci 4 = (x.z : ℤ) := by rw [hloci 4 (by omega), h4]
      have h7i : loci 7 = (x.rq : ℤ) := by rw [hloci 7 (by omega), h7]
      have h10i : loci 10 = (E_I : ℤ) := by rw [hloci 10 (by omega), h10]
      have h11i : loci 11 = (E_D : ℤ) := by rw [hloci 11 (by omega), h11]
      set curPos := rootEOff x row + rootECountRow x row i
      have hcur_lt : curPos < x.n * x.n := by
        have hcnt : rootECountRow x row i ≤ i := rootECountRow_le x row i
        have h1 : (row + 1) * x.n ≤ x.n * x.n := Nat.mul_le_mul_right x.n hv
        dsimp only [curPos]; linarith
      have hvi_lt : row * x.n + i < x.n * x.n := by
        have h1 : (row + 1) * x.n ≤ x.n * x.n := Nat.mul_le_mul_right x.n hv; linarith
      refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h15i, h0i]; omega, ?_⟩
      have hrq_addr : SrGives lim ⟨loci, μi⟩ (v 7 +' v 14 *' v 0 +' v 15) ((x.rq + row * x.n + i : ℕ) : ℤ) := by
        have hm : SrGives lim ⟨loci, μi⟩ (v 14 *' v 0) ((row * x.n : ℕ) : ℤ) :=
          sr_gv_mulN (sr_gv_var h14i) (sr_gv_var h0i) (by omega)
        have ha1 : SrGives lim ⟨loci, μi⟩ (v 7 +' v 14 *' v 0) ((x.rq + row * x.n : ℕ) : ℤ) :=
          sr_gv_addN (sr_gv_var h7i) hm (by omega)
        exact sr_gv_addN ha1 (sr_gv_var h15i) (by omega)
      have hrq_val : μi (x.rq + row * x.n + i) = mget x.RQ x.n row i := by
        have hp := hpresi (x.rq + row * x.n + i)
          (by rcases hdisjIn.2.2.2.1 with h | h <;> omega)
          (by rcases hdisjIn.2.2.2.2.1 with h | h <;> omega)
          (by rcases hdisjIn.2.2.2.2.2 with h | h <;> omega)
        rw [hp, add_assoc]; exact rootCodec_mget_mem hpre.lenRQ hpre.segRQ hv hi
      have hrq_gv : SrGives lim ⟨loci, μi⟩ (M (v 7 +' v 14 *' v 0 +' v 15)) (mget x.RQ x.n row i) :=
        sr_gv_load hrq_addr (by omega) hrq_val
      let Q1 (σ' : State) : Prop :=
        (∀ r < 14, σ'.loc r = loc r) ∧ σ'.loc 14 = (row : ℤ) ∧ σ'.loc 15 = (i : ℤ) ∧
        σ'.loc 16 = ((rootEOff x row + rootECountRow x row (i + 1) : ℕ) : ℤ) ∧
        (∀ a, (a < E_OFF ∨ E_OFF + row + 1 ≤ a) →
              (a < E_I ∨ E_I + (rootEOff x row + rootECountRow x row (i + 1)) ≤ a) →
              (a < E_D ∨ E_D + (rootEOff x row + rootECountRow x row (i + 1)) ≤ a) → σ'.mem a = μ a) ∧
        (∀ row' ≤ row, σ'.mem (E_OFF + row') = (rootEOff x row' : ℤ)) ∧
        ∃ (eI : ℕ → Fin x.n) (eD : ℕ → ZMod (2 ^ w)),
          (∀ p < rootEOff x row + rootECountRow x row (i + 1),
            σ'.mem (E_I + p) = ((eI p).val : ℤ) ∧ σ'.mem (E_D + p) = ((eD p).val : ℤ)) ∧
          (∀ p < rootEOff x row, eI p = eI0 p ∧ eD p = eD0 p) ∧
          (∀ p, rootEOff x row ≤ p → p < rootEOff x row + rootECountRow x row (i + 1) →
            (eI p).val < i + 1 ∧ eD p ∈ (rootInstOfListInst x w).E ⟨row, hv⟩ (eI p)) ∧
          (∀ p₁ p₂, rootEOff x row ≤ p₁ → p₁ < p₂ → p₂ < rootEOff x row + rootECountRow x row (i + 1) →
            (eI p₁).val < (eI p₂).val) ∧
          (∀ (i' : Fin x.n) (d : ZMod (2 ^ w)), i'.val < i + 1 →
            d ∈ (rootInstOfListInst x w).E ⟨row, hv⟩ i' →
              ∃ p, rootEOff x row ≤ p ∧ p < rootEOff x row + rootECountRow x row (i + 1) ∧ eI p = i' ∧ eD p = d)
      refine sr_next (Q1 := Q1) 36 (Ends.ite 24 ⟨hrq_gv.1, by simp [Expr.Safe]; omega⟩ (fun h1 => ?_) (fun h0' => ?_) (by simp only [Cond.cost, Expr.cost]; omega))
        (by omega) fun ⟨loc', μ'⟩ hQ' => ?_
      · have hRQ1 : mget x.RQ x.n row i = 1 := by rw [Cond.Holds] at h1; rw [hrq_gv.2] at h1; exact h1
        have hpos_succ : rootEOff x row + rootECountRow x row (i + 1) = curPos + 1 := by
          rw [rootECountRow_succ]; simp only [hRQ1, ↓reduceIte]; dsimp only [curPos]; omega
        have ha_ei : SrGives lim ⟨loci, μi⟩ (v 10 +' v 16) ((E_I + curPos : ℕ) : ℤ) :=
          sr_gv_addN (sr_gv_var h10i) (sr_gv_var h16i) (by omega)
        refine sr_storeThen (E_I + curPos) (i : ℤ) ?_ ⟨ha_ei, sr_gv_var h15i, by omega⟩ (by light_time)
        set μi1 := Function.update μi (E_I + curPos) (i : ℤ)
        have hz_addr : SrGives lim ⟨loci, μi1⟩ (v 4 +' v 14 *' v 0 +' v 15) ((x.z + row * x.n + i : ℕ) : ℤ) := by
          have hm : SrGives lim ⟨loci, μi1⟩ (v 14 *' v 0) ((row * x.n : ℕ) : ℤ) :=
            sr_gv_mulN (sr_gv_var h14i) (sr_gv_var h0i) (by omega)
          have ha1 : SrGives lim ⟨loci, μi1⟩ (v 4 +' v 14 *' v 0) ((x.z + row * x.n : ℕ) : ℤ) :=
            sr_gv_addN (sr_gv_var h4i) hm (by omega)
          exact sr_gv_addN ha1 (sr_gv_var h15i) (by omega)
        have hz_val : μi1 (x.z + row * x.n + i) = mget x.Z x.n row i := by
          dsimp only [μi1]
          rw [Function.update_of_ne (by rcases hdisjIn.2.1 with h | h <;> omega)]
          have hp := hpresi (x.z + row * x.n + i)
            (by rcases hdisjIn.1 with h | h <;> omega)
            (by rcases hdisjIn.2.1 with h | h <;> omega)
            (by rcases hdisjIn.2.2.1 with h | h <;> omega)
          rw [hp, add_assoc]; exact rootCodec_mget_mem hpre.lenZ hpre.segZ hv hi
        have ha_ed : SrGives lim ⟨loci, μi1⟩ (v 11 +' v 16) ((E_D + curPos : ℕ) : ℤ) :=
          sr_gv_addN (sr_gv_var h11i) (sr_gv_var h16i) (by omega)
        refine sr_storeThen (E_D + curPos) (mget x.Z x.n row i) ?_
          ⟨ha_ed, sr_gv_load hz_addr (by omega) hz_val, by omega⟩ (by simp only [Expr.cost]; omega)
        set μi2 := Function.update μi1 (E_D + curPos) (mget x.Z x.n row i)
        have h16' : SrGives lim ⟨loci, μi2⟩ (v 16 +' k 1) ((curPos + 1 : ℕ) : ℤ) :=
          sr_gv_addN (sr_gv_var h16i) (sr_gv_const (c := 1) (by omega)) (by omega)
        refine sr_set ((curPos + 1 : ℕ) : ℤ) ?_ h16' (by light_time)
        have hZin := rootCodec_mget_in hpre.lenZ hpre.inZ hv hi
        set dZ : ZMod (2 ^ w) := ((mget x.Z x.n row i).toNat : ZMod (2 ^ w))
        have hdZ_val : (dZ.val : ℤ) = mget x.Z x.n row i := by
          dsimp only [dZ]
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Int.toNat_of_nonneg hZin.1]
        refine ⟨fun r hr => by simp [Function.update_of_ne (by omega : r ≠ 16), hloci r hr],
          by simp [h14i], by simp [h15i], by simp [hpos_succ],
          fun a ha1 ha2 ha3 => by
            dsimp only [μi2, μi1]
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
            exact hpresi a ha1 (by omega) (by omega),
          fun row' hv' => by
            dsimp only [μi2, μi1]
            have hneD : E_OFF + row' ≠ E_D + curPos := by rcases hdisjOut.2.1 with h | h <;> omega
            have hneI : E_OFF + row' ≠ E_I + curPos := by rcases hdisjOut.1 with h | h <;> omega
            rw [Function.update_of_ne hneD, Function.update_of_ne hneI]; exact hoffi row' hv',
          Function.update eIi curPos ⟨i, hi⟩, Function.update eDi curPos dZ, ?_, ?_, ?_, ?_, ?_⟩
        · intro p hp
          rw [hpos_succ] at hp
          dsimp only [μi2, μi1]
          by_cases hpc : p = curPos
          · subst hpc
            have hne : E_I + curPos ≠ E_D + curPos := by rcases hdisjOut.2.2 with h | h <;> omega
            refine ⟨by rw [Function.update_of_ne hne, Function.update_self]; simp,
                    by rw [Function.update_self, Function.update_self, hdZ_val]⟩
          · have hlt : p < curPos := by omega
            have hneID : E_I + p ≠ E_D + curPos := by rcases hdisjOut.2.2 with h | h <;> omega
            have hneDI : E_D + p ≠ E_I + curPos := by rcases hdisjOut.2.2 with h | h <;> omega
            refine ⟨by rw [Function.update_of_ne hneID, Function.update_of_ne (by omega), Function.update_of_ne hpc]; exact (hmemi p hlt).1,
                    by rw [Function.update_of_ne (by omega), Function.update_of_ne hneDI, Function.update_of_ne hpc]; exact (hmemi p hlt).2⟩
        · intro p hp
          have hne : p ≠ curPos := by dsimp only [curPos]; omega
          rw [Function.update_of_ne hne, Function.update_of_ne hne]; exact hagreei p hp
        · intro p hp1 hp2
          rw [hpos_succ] at hp2
          by_cases hpc : p = curPos
          · subst hpc; simp [rootInstOfListInst, SrListInst.ofRoot, hRQ1, dZ]
          · rw [Function.update_of_ne hpc, Function.update_of_ne hpc]
            have := hcsnd p hp1 (by omega); exact ⟨by omega, this.2⟩
        · intro p₁ p₂ hp1 hp12 hp2
          rw [hpos_succ] at hp2
          by_cases hp2c : p₂ = curPos
          · subst hp2c
            rw [Function.update_self, Function.update_of_ne (by omega)]
            exact (hcsnd p₁ hp1 hp12).1
          · rw [Function.update_of_ne (by omega), Function.update_of_ne hp2c]
            exact hcstr p₁ p₂ hp1 hp12 (by omega)
        · intro i' d hi' hd
          by_cases hii : i'.val = i
          · have hfeq : i' = ⟨i, hi⟩ := Fin.ext hii; subst hfeq
            have hd_eq : d = dZ := by simpa [rootInstOfListInst, SrListInst.ofRoot, hRQ1, dZ] using hd
            refine ⟨curPos, by dsimp only [curPos]; omega, by rw [hpos_succ]; omega, by simp, by simp [hd_eq]⟩
          · obtain ⟨p, hp1, hp2, hpI, hpD⟩ := hccmp i' d (by omega) hd
            refine ⟨p, hp1, by rw [hpos_succ]; omega, by rw [Function.update_of_ne (by omega)]; exact hpI,
              by rw [Function.update_of_ne (by omega)]; exact hpD⟩
      · have hRQ0 : mget x.RQ x.n row i ≠ 1 := by rw [Cond.Holds] at h0'; rw [hrq_gv.2] at h0'; exact h0'
        have hpos_same : rootEOff x row + rootECountRow x row (i + 1) = curPos := by
          rw [rootECountRow_succ]; simp only [hRQ0, ↓reduceIte]; dsimp only [curPos]; omega
        refine Ends.skip ⟨hloci, h14i, h15i, by rw [hpos_same]; exact h16i,
          by rw [hpos_same]; exact hpresi, hoffi, eIi, eDi,
          by rw [hpos_same]; exact hmemi, hagreei,
          fun p hp1 hp2 => by rw [hpos_same] at hp2; have := hcsnd p hp1 hp2; exact ⟨by omega, this.2⟩,
          by rw [hpos_same]; exact hcstr,
          fun i' d hi' hd => by
            by_cases hii : i'.val = i
            · have hfeq : i' = ⟨i, hi⟩ := Fin.ext hii; subst hfeq
              simp [rootInstOfListInst, SrListInst.ofRoot, hRQ0] at hd
            · rw [hpos_same]; exact hccmp i' d (by omega) hd⟩
      · rcases hQ' with ⟨hloc', h14', h15', h16', hpres', hoff', eI', eD', hmem', hagree', hcsnd', hcstr', hccmp'⟩
        dsimp only at hloc' h14' h15' h16' hpres' hoff'
        have h15'' : SrGives lim ⟨loc', μ'⟩ (v 15 +' k 1) ((i + 1 : ℕ) : ℤ) :=
          sr_gv_addN (sr_gv_var h15') (sr_gv_const (c := 1) (by omega)) (by omega)
        refine sr_set ((i + 1 : ℕ) : ℤ) ?_ h15'' (by light_time)
        exact ⟨hi, fun r hr => by simp [Function.update_of_ne (by omega : r ≠ 15), hloc' r hr],
          by simp [h14'], by simp, by simp [h16'], hpres', hoff', eI', eD', hmem', hagree', hcsnd', hcstr', hccmp'⟩
    · intro ⟨locf, μf⟩ hJ
      have ⟨_, hlocf, _, h15f, _, _, _, _⟩ := hJ; dsimp only at hlocf h15f
      have h0f : locf 0 = (x.n : ℤ) := by rw [hlocf 0 (by omega), h0]
      exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h15f, h0f]; omega, hJ⟩
    · have hcc : (v 15 <' v 0).cost = 3 := rfl
      simp only [hcc, Finset.sum_const, Finset.card_range, smul_eq_mul]; omega
    · dsimp only at hlocf h14f h16f hpresf hofff hmemf hagree hcur_snd hcur_str hcur_cmp
      have h14' : SrGives lim ⟨locf, μf⟩ (v 14 +' k 1) ((row + 1 : ℕ) : ℤ) :=
        sr_gv_addN (sr_gv_var h14f) (sr_gv_const (c := 1) (by omega)) (by omega)
      refine sr_set ((row + 1 : ℕ) : ℤ) ?_ h14' (by light_time)
      have hsucc : rootEOff x (row + 1) = rootEOff x row + rootECountRow x row x.n := rootEOff_succ x row
      refine ⟨by omega, fun r hr => by simp [Function.update_of_ne (by omega : r ≠ 14), hlocf r hr],
        by simp, by simp [h16f, hsucc],
        fun a ha1 ha2 ha3 => hpresf a ha1 (by rw [← hsucc]; exact ha2) (by rw [← hsucc]; exact ha3),
        fun row' hv' => hofff row' (by omega), eIf, eDf,
        by rw [hsucc]; exact hmemf, ?_, ?_, ?_⟩
      · intro row' hv' p hp1 hp2
        by_cases hvv : row'.val = row
        · have hfeq : row' = ⟨row, hv⟩ := Fin.ext hvv; subst hfeq
          rw [hsucc] at hp2; exact (hcur_snd p hp1 hp2).2
        · have hp_lt : p < rootEOff x row := lt_of_lt_of_le hp2 (rootEOff_mono_le x (by omega))
          rw [(hagree p hp_lt).1, (hagree p hp_lt).2]
          exact hsound0 row' (by omega) p hp1 hp2
      · intro row' hv' p₁ p₂ hp1 hp12 hp2
        by_cases hvv : row'.val = row
        · have hfeq : row' = ⟨row, hv⟩ := Fin.ext hvv; subst hfeq
          rw [hsucc] at hp2; exact hcur_str p₁ p₂ hp1 hp12 hp2
        · have hp2_lt : p₂ < rootEOff x row := lt_of_lt_of_le hp2 (rootEOff_mono_le x (by omega))
          have hp1_lt : p₁ < rootEOff x row := lt_trans hp12 hp2_lt
          rw [(hagree p₁ hp1_lt).1, (hagree p₂ hp2_lt).1]
          exact hstrict0 row' (by omega) p₁ p₂ hp1 hp12 hp2
      · intro row' hv' i' d hd
        by_cases hvv : row'.val = row
        · have hfeq : row' = ⟨row, hv⟩ := Fin.ext hvv; subst hfeq
          rw [hsucc]; exact hcur_cmp i' d i'.isLt hd
        · obtain ⟨p, hp1, hp2, hpI, hpD⟩ := hcomp0 row' (by omega) i' d hd
          have hp_lt : p < rootEOff x row := lt_of_lt_of_le hp2 (rootEOff_mono_le x (by omega))
          exact ⟨p, hp1, hp2, by rw [(hagree p hp_lt).1]; exact hpI, by rw [(hagree p hp_lt).2]; exact hpD⟩
  · intro ⟨locf, μf⟩ hI
    have ⟨_, hlocf, h14f, _, _, _, _⟩ := hI; dsimp only at hlocf h14f
    have h0f : locf 0 = (x.n : ℤ) := by rw [hlocf 0 (by omega), h0]
    exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h14f, h0f]; omega, hI⟩
  · have hcc : (v 14 <' v 0).cost = 3 := rfl
    simp only [hcc, Finset.sum_const, Finset.card_range, smul_eq_mul]; nlinarith
  · dsimp only at hlocf h16f hpresf hofff hmem hsound hstrict hcomp
    have h0f : locf 0 = (x.n : ℤ) := by rw [hlocf 0 (by omega), h0]
    have h9f : locf 9 = (E_OFF : ℤ) := by rw [hlocf 9 (by omega), h9]
    have ha_end : SrGives lim ⟨locf, μf⟩ (v 9 +' v 0) ((E_OFF + x.n : ℕ) : ℤ) :=
      sr_gv_addN (sr_gv_var h9f) (sr_gv_var h0f) (by omega)
    have htot_le : rootEOff x x.n ≤ x.n * x.n := rootEOff_le x x.n
    refine sr_store (E_OFF + x.n) (rootEOff x x.n : ℤ) ?_ ⟨ha_end, sr_gv_var h16f, by omega⟩ (by light_time)
    refine ⟨hlocf,
      fun a ha1 ha2 ha3 => by
        dsimp only; rw [Function.update_of_ne (by omega)]
        exact hpresf a (by omega) (by omega) (by omega),
      fun row hv => by
        dsimp only
        by_cases hvn : row = x.n
        · subst hvn; simp
        · rw [Function.update_of_ne (by omega)]; exact hofff row (by omega),
      eI, eD,
      fun p hp => by
        dsimp only
        have hneI : E_I + p ≠ E_OFF + x.n := by rcases hdisjOut.1 with h | h <;> omega
        have hneD : E_D + p ≠ E_OFF + x.n := by rcases hdisjOut.2.1 with h | h <;> omega
        rw [Function.update_of_ne hneI, Function.update_of_ne hneD]; exact hmem p hp,
      fun row => hsound row row.isLt, fun row => hstrict row row.isLt, fun row => hcomp row row.isLt⟩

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
# Shared-Rows Root Codec (`listTask` ↔ `SrListCsr`)

1. `srEncodeLStmt` + `srEncodeL_ends`: builds `L_OFF`, `L_VAL` (with `-X[v, j] mod 2^w`) in `O(n^2)`.
2. `srEncodeRootCsrBody` + `srEncodeRootCsr_ends`: builds a valid `SrListCsr` for
   `rootInstOfListInst x w` (handling `EX`, `EY`, `RQ`) in `O(n^2)` steps.
3. `srDecodeSolsToListTaskBody` + `srDecodeSolsToListTask_ends` +
   `srDecodeSolsToListTask_listTask_post`: decodes 5-word `SrSol` records `(v, i, d, j, l)` into
   3-word `listTask` triples `(v, i, j)` in `O(nSols)` steps.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Phase 3 (`srEncodeLStmt` + `srEncodeL_ends`) -/

/-- Phase 3 of `srEncodeRootCsrBody`: build `L_OFF`, `L_VAL` from `EX` and `X` (negating mod `q`).
Locals: `0: n`, `1: q`, `2: xAddr`, `5: exAddr`, `12: L_OFF`, `13: L_VAL`,
scratch `14: row`, `15: j`, `16: lPos`, `17: xv`, `18: negx`. -/
def srEncodeLStmt : Stmt :=
  .set 16 (k 0) ;;
  .set 14 (k 0) ;;
  .while (v 14 <' v 0)
    (.set 15 (k 0) ;;
     .while (v 15 <' v 0)
       (.store (v 12 +' v 14 *' v 0 +' v 15) (v 16) ;;
        .ite (M (v 5 +' v 14 *' v 0 +' v 15) =' k 1)
          (.set 17 (M (v 2 +' v 14 *' v 0 +' v 15)) ;;
           .ite (v 17 =' k 0) (.set 18 (k 0)) (.set 18 (v 1 -' v 17)) ;;
           .store (v 13 +' v 16) (v 18) ;;
           .set 16 (v 16 +' k 1))
          .skip ;;
        .set 15 (v 15 +' k 1)) ;;
     .set 14 (v 14 +' k 1)) ;;
  .store (v 12 +' v 0 *' v 0) (v 16)

/-- Pure specification of `lOff idx`: number of `k < idx` with `EX[k / n, k % n] = 1`. -/
def rootLOff (x : ListInst) (idx : ℕ) : ℕ :=
  ((List.range idx).filter fun idx' => decide (mget x.EX x.n (idx' / x.n) (idx' % x.n) = 1)).length

lemma rootLOff_zero (x : ListInst) : rootLOff x 0 = 0 := by simp [rootLOff]

lemma rootLOff_succ (x : ListInst) (idx : ℕ) :
    rootLOff x (idx + 1) =
      rootLOff x idx + if mget x.EX x.n (idx / x.n) (idx % x.n) = 1 then 1 else 0 := by
  unfold rootLOff
  rw [List.range_succ, List.filter_append, List.length_append]
  by_cases h : mget x.EX x.n (idx / x.n) (idx % x.n) = 1 <;> simp [h]

lemma rootLOff_mono_le (x : ListInst) {a b : ℕ} (hab : a ≤ b) : rootLOff x a ≤ rootLOff x b := by
  induction b with
  | zero => have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab; rw [ha0]
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · rw [rootLOff_succ]; exact le_trans (ih (by omega)) (Nat.le_add_right _ _)

lemma rootLOff_le (x : ListInst) (idx : ℕ) : rootLOff x idx ≤ idx := by
  unfold rootLOff
  exact le_trans (List.length_filter_le _ _) (by simp)

lemma rootLOff_succ_vj (x : ListInst) {row j : ℕ} (hj : j < x.n) :
    rootLOff x (row * x.n + j + 1) =
      rootLOff x (row * x.n + j) + if mget x.EX x.n row j = 1 then 1 else 0 := by
  rw [rootLOff_succ]
  have hn : 0 < x.n := by omega
  have hdiv : (row * x.n + j) / x.n = row := by
    rw [mul_comm row x.n, Nat.mul_add_div hn, Nat.div_eq_of_lt hj, add_zero]
  have hmod : (row * x.n + j) % x.n = j := by
    rw [mul_comm row x.n, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  rw [hdiv, hmod]

lemma srEncodeL_ends {lim : Limits} {P : Program} {d w : ℕ}
    {x : ListInst} {loc μ : ℕ → ℤ} {fr L_OFF L_VAL : ℕ}
    (hpre : x.Pre μ fr) (hq : x.q = 2 ^ w)
    (h0 : loc 0 = (x.n : ℤ)) (h1 : loc 1 = ((2 ^ w : ℕ) : ℤ))
    (h2 : loc 2 = (x.x : ℤ)) (h5 : loc 5 = (x.ex : ℤ))
    (h12 : loc 12 = (L_OFF : ℤ)) (h13 : loc 13 = (L_VAL : ℤ))
    (hspL : L_OFF + x.n * x.n + 1 ≤ lim.space ∧ L_VAL + x.n * x.n ≤ lim.space)
    (hspIn : x.x + x.n * x.n ≤ lim.space ∧ x.ex + x.n * x.n ≤ lim.space)
    (hdisjOut : L_OFF + x.n * x.n + 1 ≤ L_VAL ∨ L_VAL + x.n * x.n ≤ L_OFF)
    (hdisjIn :
      (x.x + x.n * x.n ≤ L_OFF ∨ L_OFF + x.n * x.n + 1 ≤ x.x) ∧
      (x.x + x.n * x.n ≤ L_VAL ∨ L_VAL + x.n * x.n ≤ x.x) ∧
      (x.ex + x.n * x.n ≤ L_OFF ∨ L_OFF + x.n * x.n + 1 ≤ x.ex) ∧
      (x.ex + x.n * x.n ≤ L_VAL ∨ L_VAL + x.n * x.n ≤ x.ex))
    (hsw : (lim.space : ℤ) ≤ lim.word) (hwq : ((2 ^ w : ℕ) : ℤ) ≤ lim.word) :
    Ends lim P d srEncodeLStmt ⟨loc, μ⟩ (75 * x.n * x.n + 25 * x.n + 30) fun σ =>
      (∀ r < 14, σ.loc r = loc r) ∧
      (∀ a, (a < L_OFF ∨ L_OFF + x.n * x.n + 1 ≤ a) →
            (a < L_VAL ∨ L_VAL + x.n * x.n ≤ a) → σ.mem a = μ a) ∧
      (∀ idx ≤ x.n * x.n, σ.mem (L_OFF + idx) = (rootLOff x idx : ℤ)) ∧
      (∀ (row j : Fin x.n), mget x.EX x.n row.val j.val = 1 →
        σ.mem (L_VAL + rootLOff x (row.val * x.n + j.val)) =
          (((-((mget x.X x.n row.val j.val).toNat : ZMod (2 ^ w))).val) : ℤ)) := by
  have hw1 : (1 : ℤ) ≤ lim.word := by
    have : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by norm_num); omega
  unfold srEncodeLStmt
  refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (by omega)) (by light_time)
  refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (by omega)) (by light_time)
  let Inv (row : ℕ) (σ : State) : Prop :=
    row ≤ x.n ∧ (∀ r < 14, σ.loc r = loc r) ∧ σ.loc 14 = (row : ℤ) ∧ σ.loc 16 = (rootLOff x (row * x.n) : ℤ) ∧
    (∀ a, (a < L_OFF ∨ L_OFF + row * x.n ≤ a) →
          (a < L_VAL ∨ L_VAL + rootLOff x (row * x.n) ≤ a) → σ.mem a = μ a) ∧
    (∀ idx < row * x.n, σ.mem (L_OFF + idx) = (rootLOff x idx : ℤ)) ∧
    (∀ (row' j' : Fin x.n), row'.val < row → mget x.EX x.n row'.val j'.val = 1 →
      σ.mem (L_VAL + rootLOff x (row'.val * x.n + j'.val)) =
        (((-((mget x.X x.n row'.val j'.val).toNat : ZMod (2 ^ w))).val) : ℤ))
  refine sr_next (75 * x.n * x.n + 25 * x.n + 10)
    ((Ends.while (Q := Inv x.n) Inv x.n (fun _ => 70 * x.n + 20) ?_ ?_ ?_).mono ?_ fun σ h => h)
    (by simp only [Expr.cost]; omega) fun ⟨locf, μf⟩ ⟨_, hlocf, _, h16f, hpresf, hofff, hvalf⟩ => ?_
  · refine ⟨Nat.zero_le _, fun r hr => by simp [Function.update_of_ne (by omega : r ≠ 14), Function.update_of_ne (by omega : r ≠ 16)],
      by simp, by simp [rootLOff_zero], fun _ _ _ => rfl, fun _ h => by omega, fun _ _ hv => by omega⟩
  · intro row ⟨locv, μv⟩ hv ⟨_, hlocv, h14v, h16v, hpresv, hoffv, hvalv⟩
    dsimp only at hlocv h14v h16v hpresv hoffv hvalv
    have h0v : locv 0 = (x.n : ℤ) := by rw [hlocv 0 (by omega), h0]
    refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h14v, h0v]; omega, ?_⟩
    refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (by omega)) (by light_time)
    let J (j : ℕ) (σ : State) : Prop :=
      j ≤ x.n ∧ (∀ r < 14, σ.loc r = loc r) ∧ σ.loc 14 = (row : ℤ) ∧ σ.loc 15 = (j : ℤ) ∧
      σ.loc 16 = (rootLOff x (row * x.n + j) : ℤ) ∧
      (∀ a, (a < L_OFF ∨ L_OFF + row * x.n + j ≤ a) →
            (a < L_VAL ∨ L_VAL + rootLOff x (row * x.n + j) ≤ a) → σ.mem a = μ a) ∧
      (∀ idx < row * x.n + j, σ.mem (L_OFF + idx) = (rootLOff x idx : ℤ)) ∧
      (∀ (row' j' : Fin x.n), row'.val < row → mget x.EX x.n row'.val j'.val = 1 →
        σ.mem (L_VAL + rootLOff x (row'.val * x.n + j'.val)) =
          (((-((mget x.X x.n row'.val j'.val).toNat : ZMod (2 ^ w))).val) : ℤ)) ∧
      (∀ (j' : Fin x.n), j'.val < j → mget x.EX x.n row j'.val = 1 →
        σ.mem (L_VAL + rootLOff x (row * x.n + j'.val)) =
          (((-((mget x.X x.n row j'.val).toNat : ZMod (2 ^ w))).val) : ℤ))
    refine sr_next (70 * x.n + 6)
      ((Ends.while (Q := J x.n) J x.n (fun _ => 65) ?_ ?_ ?_).mono ?_ fun σ h => h)
      (by simp only [Expr.cost]; omega) fun ⟨locf, μf⟩ ⟨_, hlocf, h14f, _, h16f, hpresf, hofff, hvalf, hrowf⟩ => ?_
    · refine ⟨Nat.zero_le _, fun r hr => by simp [Function.update_of_ne (by omega : r ≠ 15), hlocv r hr],
        by simp [h14v], by simp, by simpa using h16v,
        fun a ha1 ha2 => hpresv a (by omega) (by simpa using ha2),
        fun idx hidx => hoffv idx (by omega), hvalv, fun _ hj => by omega⟩
    · intro j ⟨locj, μj⟩ hj ⟨_, hlocj, h14j, h15j, h16j, hpresj, hoffj, hvalj, hrowj⟩
      dsimp only at hlocj h14j h15j h16j hpresj hoffj hvalj hrowj
      have h0j : locj 0 = (x.n : ℤ) := by rw [hlocj 0 (by omega), h0]
      have h1j : locj 1 = ((2 ^ w : ℕ) : ℤ) := by rw [hlocj 1 (by omega), h1]
      have h2j : locj 2 = (x.x : ℤ) := by rw [hlocj 2 (by omega), h2]
      have h5j : locj 5 = (x.ex : ℤ) := by rw [hlocj 5 (by omega), h5]
      have h12j : locj 12 = (L_OFF : ℤ) := by rw [hlocj 12 (by omega), h12]
      have h13j : locj 13 = (L_VAL : ℤ) := by rw [hlocj 13 (by omega), h13]
      have hvj_lt : row * x.n + j < x.n * x.n := by
        have : (row + 1) * x.n ≤ x.n * x.n := Nat.mul_le_mul_right x.n hv; linarith
      set curPos := rootLOff x (row * x.n + j)
      have hcur_le : curPos ≤ row * x.n + j := rootLOff_le x (row * x.n + j)
      refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h15j, h0j]; omega, ?_⟩
      have ha_loff : SrGives lim ⟨locj, μj⟩ (v 12 +' v 14 *' v 0 +' v 15) ((L_OFF + row * x.n + j : ℕ) : ℤ) := by
        have hm : SrGives lim ⟨locj, μj⟩ (v 14 *' v 0) ((row * x.n : ℕ) : ℤ) :=
          sr_gv_mulN (sr_gv_var h14j) (sr_gv_var h0j) (by omega)
        have ha1 : SrGives lim ⟨locj, μj⟩ (v 12 +' v 14 *' v 0) ((L_OFF + row * x.n : ℕ) : ℤ) :=
          sr_gv_addN (sr_gv_var h12j) hm (by omega)
        exact sr_gv_addN ha1 (sr_gv_var h15j) (by omega)
      refine sr_storeThen (L_OFF + row * x.n + j) (curPos : ℤ) ?_ ⟨ha_loff, sr_gv_var h16j, by omega⟩ (by light_time)
      set μj1 := Function.update μj (L_OFF + row * x.n + j) (curPos : ℤ)
      have hex_addr : SrGives lim ⟨locj, μj1⟩ (v 5 +' v 14 *' v 0 +' v 15) ((x.ex + row * x.n + j : ℕ) : ℤ) := by
        have hm : SrGives lim ⟨locj, μj1⟩ (v 14 *' v 0) ((row * x.n : ℕ) : ℤ) :=
          sr_gv_mulN (sr_gv_var h14j) (sr_gv_var h0j) (by omega)
        have ha1 : SrGives lim ⟨locj, μj1⟩ (v 5 +' v 14 *' v 0) ((x.ex + row * x.n : ℕ) : ℤ) :=
          sr_gv_addN (sr_gv_var h5j) hm (by omega)
        exact sr_gv_addN ha1 (sr_gv_var h15j) (by omega)
      have hex_val : μj1 (x.ex + row * x.n + j) = mget x.EX x.n row j := by
        dsimp only [μj1]
        rw [Function.update_of_ne (by rcases hdisjIn.2.2.1 with h | h <;> omega)]
        have hp := hpresj (x.ex + row * x.n + j)
          (by rcases hdisjIn.2.2.1 with h | h <;> omega)
          (by rcases hdisjIn.2.2.2 with h | h <;> omega)
        rw [hp, add_assoc]; exact rootCodec_mget_mem hpre.lenEX hpre.segEX hv hj
      have hex_gv : SrGives lim ⟨locj, μj1⟩ (M (v 5 +' v 14 *' v 0 +' v 15)) (mget x.EX x.n row j) :=
        sr_gv_load hex_addr (by omega) hex_val
      let Q1 (σ' : State) : Prop :=
        (∀ r < 14, σ'.loc r = loc r) ∧ σ'.loc 14 = (row : ℤ) ∧ σ'.loc 15 = (j : ℤ) ∧
        σ'.loc 16 = (rootLOff x (row * x.n + j + 1) : ℤ) ∧
        (∀ a, (a < L_OFF ∨ L_OFF + row * x.n + j + 1 ≤ a) →
              (a < L_VAL ∨ L_VAL + rootLOff x (row * x.n + j + 1) ≤ a) → σ'.mem a = μ a) ∧
        (∀ idx < row * x.n + j + 1, σ'.mem (L_OFF + idx) = (rootLOff x idx : ℤ)) ∧
        (∀ (row' j' : Fin x.n), row'.val < row → mget x.EX x.n row'.val j'.val = 1 →
          σ'.mem (L_VAL + rootLOff x (row'.val * x.n + j'.val)) =
            (((-((mget x.X x.n row'.val j'.val).toNat : ZMod (2 ^ w))).val) : ℤ)) ∧
        (∀ (j' : Fin x.n), j'.val < j + 1 → mget x.EX x.n row j'.val = 1 →
          σ'.mem (L_VAL + rootLOff x (row * x.n + j'.val)) =
            (((-((mget x.X x.n row j'.val).toNat : ZMod (2 ^ w))).val) : ℤ))
      refine sr_next (Q1 := Q1) 46 (Ends.ite 34 ⟨hex_gv.1, by simp [Expr.Safe]; omega⟩ (fun h1 => ?_) (fun h0' => ?_) (by simp only [Cond.cost, Expr.cost]; omega))
        (by simp only [Expr.cost]; omega) fun ⟨loc', μ'⟩ hQ' => ?_
      · have hEX1 : mget x.EX x.n row j = 1 := by rw [Cond.Holds] at h1; rw [hex_gv.2] at h1; exact h1
        have hpos_succ : rootLOff x (row * x.n + j + 1) = curPos + 1 := by
          rw [rootLOff_succ_vj x hj]; simp only [hEX1, ↓reduceIte]; rfl
        have hx_addr : SrGives lim ⟨locj, μj1⟩ (v 2 +' v 14 *' v 0 +' v 15) ((x.x + row * x.n + j : ℕ) : ℤ) := by
          have hm : SrGives lim ⟨locj, μj1⟩ (v 14 *' v 0) ((row * x.n : ℕ) : ℤ) :=
            sr_gv_mulN (sr_gv_var h14j) (sr_gv_var h0j) (by omega)
          have ha1 : SrGives lim ⟨locj, μj1⟩ (v 2 +' v 14 *' v 0) ((x.x + row * x.n : ℕ) : ℤ) :=
            sr_gv_addN (sr_gv_var h2j) hm (by omega)
          exact sr_gv_addN ha1 (sr_gv_var h15j) (by omega)
        have hx_val : μj1 (x.x + row * x.n + j) = mget x.X x.n row j := by
          dsimp only [μj1]
          rw [Function.update_of_ne (by rcases hdisjIn.1 with h | h <;> omega)]
          have hp := hpresj (x.x + row * x.n + j)
            (by rcases hdisjIn.1 with h | h <;> omega)
            (by rcases hdisjIn.2.1 with h | h <;> omega)
          rw [hp, add_assoc]; exact rootCodec_mget_mem hpre.lenX hpre.segX hv hj
        have hXin := rootCodec_mget_in hpre.lenX hpre.inX hv hj
        set xvNat : ℕ := (mget x.X x.n row j).toNat
        have hxv_eq : (xvNat : ℤ) = mget x.X x.n row j := Int.toNat_of_nonneg hXin.1
        have hxv_lt : xvNat < 2 ^ w := by omega
        refine sr_setThen (xvNat : ℤ) ?_ (by rw [hxv_eq]; exact sr_gv_load hx_addr (by omega) hx_val) (by light_time)
        set locj1 := Function.update locj 17 (xvNat : ℤ)
        set negVal : ℕ := (-(xvNat : ZMod (2 ^ w))).val
        have hneg_eq : negVal = if xvNat = 0 then 0 else 2 ^ w - xvNat := rootCodec_neg_zmod_val hxv_lt
        have hite_neg : Ends lim P d
            (.ite (v 17 =' k 0) (.set 18 (k 0)) (.set 18 (v 1 -' v 17)))
            ⟨locj1, μj1⟩ 14 fun σ' => σ' = ⟨Function.update locj1 18 (negVal : ℤ), μj1⟩ := by
          refine Ends.ite 8 ⟨trivial, by simp [Expr.Safe]; omega⟩ (fun hz => ?_) (fun hnz => ?_) (by simp only [Cond.cost, Expr.cost]; omega)
          · have hxv0 : xvNat = 0 := by simp only [Cond.Holds, Expr.val, locj1, Function.update_self] at hz; omega
            refine sr_set (negVal : ℤ) rfl ?_ (by light_time)
            rw [hneg_eq]; simp only [hxv0, ↓reduceIte]; exact sr_gv_const (c := 0) (by omega)
          · have hxv_ne : xvNat ≠ 0 := by simp only [Cond.Holds, Expr.val, locj1, Function.update_self] at hnz; omega
            refine sr_set (negVal : ℤ) rfl ?_ (by light_time)
            rw [hneg_eq]; simp only [hxv_ne, ↓reduceIte]
            exact sr_gv_subN (sr_gv_var (show locj1 1 = ((2 ^ w : ℕ) : ℤ) by simp [locj1, h1j]))
              (sr_gv_var (show locj1 17 = (xvNat : ℤ) by simp [locj1])) (by omega) (by omega)
        refine sr_next 14 hite_neg (by simp only [Expr.cost]; omega) fun σ' hσ' => ?_
        subst hσ'
        set locj2 := Function.update locj1 18 (negVal : ℤ)
        have ha_lv : SrGives lim ⟨locj2, μj1⟩ (v 13 +' v 16) ((L_VAL + curPos : ℕ) : ℤ) :=
          sr_gv_addN (sr_gv_var (show locj2 13 = (L_VAL : ℤ) by simp [locj2, locj1, h13j]))
            (sr_gv_var (show locj2 16 = (curPos : ℤ) by simp [locj2, locj1, h16j])) (by omega)
        refine sr_storeThen (L_VAL + curPos) (negVal : ℤ) ?_
          ⟨ha_lv, sr_gv_var (show locj2 18 = (negVal : ℤ) by simp [locj2]), by omega⟩ (by light_time)
        set μj2 := Function.update μj1 (L_VAL + curPos) (negVal : ℤ)
        have h16' : SrGives lim ⟨locj2, μj2⟩ (v 16 +' k 1) ((curPos + 1 : ℕ) : ℤ) :=
          sr_gv_addN (sr_gv_var (show locj2 16 = (curPos : ℤ) by simp [locj2, locj1, h16j]))
            (sr_gv_const (c := 1) (by omega)) (by omega)
        refine sr_set ((curPos + 1 : ℕ) : ℤ) ?_ h16' (by light_time)
        refine ⟨fun r hr => by simp [locj2, locj1, Function.update_of_ne (by omega : r ≠ 16),
            Function.update_of_ne (by omega : r ≠ 18), Function.update_of_ne (by omega : r ≠ 17), hlocj r hr],
          by simp [locj2, locj1, h14j], by simp [locj2, locj1, h15j], by simp [hpos_succ],
          fun a ha1 ha2 => by
            dsimp only [μj2, μj1]
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
            exact hpresj a (by omega) (by omega),
          fun idx hidx => by
            dsimp only [μj2, μj1]
            have hneLV : L_OFF + idx ≠ L_VAL + curPos := by rcases hdisjOut with h | h <;> omega
            rw [Function.update_of_ne hneLV]
            by_cases hi_eq : idx = row * x.n + j
            · subst hi_eq; rw [show L_OFF + (row * x.n + j) = L_OFF + row * x.n + j by omega, Function.update_self]
            · rw [Function.update_of_ne (by omega)]; exact hoffj idx (by omega),
          fun row' j' hv' hEX' => by
            dsimp only [μj2, μj1]
            have hlt_idx : row'.val * x.n + j'.val + 1 ≤ row * x.n + j := by
              have : (row'.val + 1) * x.n ≤ row * x.n := Nat.mul_le_mul_right x.n hv'
              have := j'.isLt; linarith
            have hlt_pos : rootLOff x (row'.val * x.n + j'.val) < curPos := by
              have h1 := rootLOff_succ_vj x (row := row'.val) j'.isLt
              have h2 := rootLOff_mono_le x hlt_idx
              dsimp only [curPos]; simp only [hEX', ↓reduceIte] at h1; omega
            have hneLO : L_VAL + rootLOff x (row'.val * x.n + j'.val) ≠ L_OFF + row * x.n + j := by
              rcases hdisjOut with h | h <;> omega
            rw [Function.update_of_ne (by omega), Function.update_of_ne hneLO]
            exact hvalj row' j' hv' hEX',
          fun j' hj' hEX' => by
            dsimp only [μj2, μj1]
            by_cases hjj : j'.val = j
            · subst hjj; simp [curPos, negVal, xvNat]
            · have hlt_idx : row * x.n + j'.val + 1 ≤ row * x.n + j := by omega
              have hlt_pos : rootLOff x (row * x.n + j'.val) < curPos := by
                have h1 := rootLOff_succ_vj x (row := row) j'.isLt
                have h2 := rootLOff_mono_le x hlt_idx
                dsimp only [curPos]; simp only [hEX', ↓reduceIte] at h1; omega
              have hneLO : L_VAL + rootLOff x (row * x.n + j'.val) ≠ L_OFF + row * x.n + j := by
                rcases hdisjOut with h | h <;> omega
              rw [Function.update_of_ne (by omega), Function.update_of_ne hneLO]
              exact hrowj j' (by omega) hEX'⟩
      · have hEX0 : mget x.EX x.n row j ≠ 1 := by rw [Cond.Holds] at h0'; rw [hex_gv.2] at h0'; exact h0'
        have hpos_same : rootLOff x (row * x.n + j + 1) = curPos := by
          rw [rootLOff_succ_vj x hj]; simp only [hEX0, ↓reduceIte, add_zero]; rfl
        refine Ends.skip ⟨hlocj, h14j, h15j, by rw [hpos_same]; exact h16j,
          fun a ha1 ha2 => by
            dsimp only [μj1]; rw [Function.update_of_ne (by omega)]
            exact hpresj a (by omega) (by rw [← hpos_same]; exact ha2),
          fun idx hidx => by
            dsimp only [μj1]
            by_cases hi_eq : idx = row * x.n + j
            · subst hi_eq; rw [show L_OFF + (row * x.n + j) = L_OFF + row * x.n + j by omega, Function.update_self]
            · rw [Function.update_of_ne (by omega)]; exact hoffj idx (by omega),
          fun row' j' hv' hEX' => by
            dsimp only [μj1]
            have hlt_pos : rootLOff x (row'.val * x.n + j'.val) < x.n * x.n := by
              have : (row'.val + 1) * x.n ≤ x.n * x.n := Nat.mul_le_mul_right x.n row'.isLt
              have := j'.isLt; exact lt_of_le_of_lt (rootLOff_le x _) (by linarith)
            have hneLO : L_VAL + rootLOff x (row'.val * x.n + j'.val) ≠ L_OFF + row * x.n + j := by
              rcases hdisjOut with h | h <;> omega
            rw [Function.update_of_ne hneLO]; exact hvalj row' j' hv' hEX',
          fun j' hj' hEX' => by
            by_cases hjj : j'.val = j
            · rw [hjj] at hEX'; exact absurd hEX' hEX0
            · dsimp only [μj1]
              have hlt_pos : rootLOff x (row * x.n + j'.val) < x.n * x.n := by
                have : (row + 1) * x.n ≤ x.n * x.n := Nat.mul_le_mul_right x.n hv
                have := j'.isLt; exact lt_of_le_of_lt (rootLOff_le x _) (by linarith)
              have hneLO : L_VAL + rootLOff x (row * x.n + j'.val) ≠ L_OFF + row * x.n + j := by
                rcases hdisjOut with h | h <;> omega
              rw [Function.update_of_ne hneLO]; exact hrowj j' (by omega) hEX'⟩
      · rcases hQ' with ⟨hloc', h14', h15', h16', hpres', hoff', hval', hrow'⟩
        dsimp only at hloc' h14' h15' h16' hpres' hoff'
        have h15'' : SrGives lim ⟨loc', μ'⟩ (v 15 +' k 1) ((j + 1 : ℕ) : ℤ) :=
          sr_gv_addN (sr_gv_var h15') (sr_gv_const (c := 1) (by omega)) (by omega)
        refine sr_set ((j + 1 : ℕ) : ℤ) ?_ h15'' (by light_time)
        exact ⟨hj, fun r hr => by simp [Function.update_of_ne (by omega : r ≠ 15), hloc' r hr],
          by simp [h14'], by simp, by simp [h16', add_assoc],
          by simpa [add_assoc] using hpres', by simpa [add_assoc] using hoff', hval', hrow'⟩
    · intro ⟨locf, μf⟩ hJ
      have ⟨_, hlocf, _, h15f, _, _, _, _, _⟩ := hJ; dsimp only at hlocf h15f
      have h0f : locf 0 = (x.n : ℤ) := by rw [hlocf 0 (by omega), h0]
      exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h15f, h0f]; omega, hJ⟩
    · have hcc : (v 15 <' v 0).cost = 3 := rfl
      simp only [hcc, Finset.sum_const, Finset.card_range, smul_eq_mul]; omega
    · dsimp only at hlocf h14f h16f hpresf hofff hvalf hrowf
      have hnn : x.n ≤ x.n * x.n := Nat.le_mul_self x.n
      have h14' : SrGives lim ⟨locf, μf⟩ (v 14 +' k 1) ((row + 1 : ℕ) : ℤ) :=
        sr_gv_addN (sr_gv_var h14f) (sr_gv_const (c := 1) (by omega)) (by omega)
      refine sr_set ((row + 1 : ℕ) : ℤ) ?_ h14' (by light_time)
      have hmul : (row + 1) * x.n = row * x.n + x.n := Nat.succ_mul row x.n
      refine ⟨by omega, fun r hr => by simp [Function.update_of_ne (by omega : r ≠ 14), hlocf r hr],
        by simp, by simp [hmul, h16f],
        fun a ha1 ha2 => hpresf a (by rw [hmul] at ha1; omega) (by rw [← hmul]; exact ha2),
        fun idx hidx => hofff idx (by omega),
        fun row' j' hv' hEX' => by
          by_cases hvv : row'.val = row
          · rw [hvv] at hEX' ⊢; exact hrowf j' j'.isLt hEX'
          · exact hvalf row' j' (by omega) hEX'⟩
  · intro ⟨locf, μf⟩ hI
    have ⟨_, hlocf, h14f, _, _, _, _⟩ := hI; dsimp only at hlocf h14f
    have h0f : locf 0 = (x.n : ℤ) := by rw [hlocf 0 (by omega), h0]
    exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h14f, h0f]; omega, hI⟩
  · have hcc : (v 14 <' v 0).cost = 3 := rfl
    simp only [hcc, Finset.sum_const, Finset.card_range, smul_eq_mul]; nlinarith
  · dsimp only at hlocf h16f hpresf hofff hvalf
    have h0f : locf 0 = (x.n : ℤ) := by rw [hlocf 0 (by omega), h0]
    have h12f : locf 12 = (L_OFF : ℤ) := by rw [hlocf 12 (by omega), h12]
    have ha_end : SrGives lim ⟨locf, μf⟩ (v 12 +' v 0 *' v 0) ((L_OFF + x.n * x.n : ℕ) : ℤ) :=
      sr_gv_addN (sr_gv_var h12f) (sr_gv_mulN (sr_gv_var h0f) (sr_gv_var h0f) (by omega)) (by omega)
    have htot_le : rootLOff x (x.n * x.n) ≤ x.n * x.n := rootLOff_le x (x.n * x.n)
    refine sr_store (L_OFF + x.n * x.n) (rootLOff x (x.n * x.n) : ℤ) ?_
      ⟨ha_end, sr_gv_var h16f, by omega⟩ (by light_time)
    refine ⟨hlocf,
      fun a ha1 ha2 => by
        dsimp only; rw [Function.update_of_ne (by omega)]
        exact hpresf a (by omega) (by omega),
      fun idx hidx => by
        dsimp only
        by_cases hlast : idx = x.n * x.n
        · subst hlast; simp
        · rw [Function.update_of_ne (by omega)]; exact hofff idx (by omega),
      fun row j hEX => by
        dsimp only
        have hlt_pos : rootLOff x (row.val * x.n + j.val) < x.n * x.n := by
          have : (row.val + 1) * x.n ≤ x.n * x.n := Nat.mul_le_mul_right x.n row.isLt
          have := j.isLt; exact lt_of_le_of_lt (rootLOff_le x _) (by linarith)
        have hne : L_VAL + rootLOff x (row.val * x.n + j.val) ≠ L_OFF + x.n * x.n := by
          rcases hdisjOut with h | h <;> omega
        rw [Function.update_of_ne hne]; exact hvalf row j row.isLt hEX⟩

/-! ## 2. Combined Root CSR Encoder (`srEncodeRootCsrBody` + `srEncodeRootCsr_ends`) -/

/-- Full root CSR encoder body (`O(n^2)` steps).
Locals: `0: n`, `1: q`, `2: xAddr`, `3: yAddr`, `4: zAddr`, `5: exAddr`, `6: eyAddr`,
`7: rqAddr`, `8: T_TAB`, `9: E_OFF`, `10: E_I`, `11: E_D`, `12: L_OFF`, `13: L_VAL`. -/
def srEncodeRootCsrBody : Stmt :=
  srEncodeTStmt ;; srEncodeEStmt ;; srEncodeLStmt

def srEncodeRootCsrSteps (n : ℕ) : ℕ := 190 * n * n + 80 * n + 100

/-- Pairwise disjointness and bounds for the 6 output CSR buffers against the 6 input arrays. -/
structure SrRootCsrLayout (x : ListInst) (T_TAB E_OFF E_I E_D L_OFF L_VAL space : ℕ) : Prop where
  spIn : x.x + x.n * x.n ≤ space ∧ x.y + x.n * x.n ≤ space ∧ x.z + x.n * x.n ≤ space ∧
         x.ex + x.n * x.n ≤ space ∧ x.ey + x.n * x.n ≤ space ∧ x.rq + x.n * x.n ≤ space
  spOut : T_TAB + x.n * x.n ≤ space ∧ E_OFF + x.n + 1 ≤ space ∧ E_I + x.n * x.n ≤ space ∧
          E_D + x.n * x.n ≤ space ∧ L_OFF + x.n * x.n + 1 ≤ space ∧ L_VAL + x.n * x.n ≤ space
  disjOut :
    (T_TAB + x.n * x.n ≤ E_OFF ∨ E_OFF + x.n + 1 ≤ T_TAB) ∧ (T_TAB + x.n * x.n ≤ E_I ∨ E_I + x.n * x.n ≤ T_TAB) ∧
    (T_TAB + x.n * x.n ≤ E_D ∨ E_D + x.n * x.n ≤ T_TAB) ∧ (T_TAB + x.n * x.n ≤ L_OFF ∨ L_OFF + x.n * x.n + 1 ≤ T_TAB) ∧
    (T_TAB + x.n * x.n ≤ L_VAL ∨ L_VAL + x.n * x.n ≤ T_TAB) ∧ (E_OFF + x.n + 1 ≤ E_I ∨ E_I + x.n * x.n ≤ E_OFF) ∧
    (E_OFF + x.n + 1 ≤ E_D ∨ E_D + x.n * x.n ≤ E_OFF) ∧ (E_OFF + x.n + 1 ≤ L_OFF ∨ L_OFF + x.n * x.n + 1 ≤ E_OFF) ∧
    (E_OFF + x.n + 1 ≤ L_VAL ∨ L_VAL + x.n * x.n ≤ E_OFF) ∧ (E_I + x.n * x.n ≤ E_D ∨ E_D + x.n * x.n ≤ E_I) ∧
    (E_I + x.n * x.n ≤ L_OFF ∨ L_OFF + x.n * x.n + 1 ≤ E_I) ∧ (E_I + x.n * x.n ≤ L_VAL ∨ L_VAL + x.n * x.n ≤ E_I) ∧
    (E_D + x.n * x.n ≤ L_OFF ∨ L_OFF + x.n * x.n + 1 ≤ E_D) ∧ (E_D + x.n * x.n ≤ L_VAL ∨ L_VAL + x.n * x.n ≤ E_D) ∧
    (L_OFF + x.n * x.n + 1 ≤ L_VAL ∨ L_VAL + x.n * x.n ≤ L_OFF)
  disjIn : ∀ inB ∈ [x.x, x.y, x.z, x.ex, x.ey, x.rq],
    (inB + x.n * x.n ≤ T_TAB ∨ T_TAB + x.n * x.n ≤ inB) ∧ (inB + x.n * x.n ≤ E_OFF ∨ E_OFF + x.n + 1 ≤ inB) ∧
    (inB + x.n * x.n ≤ E_I ∨ E_I + x.n * x.n ≤ inB) ∧ (inB + x.n * x.n ≤ E_D ∨ E_D + x.n * x.n ≤ inB) ∧
    (inB + x.n * x.n ≤ L_OFF ∨ L_OFF + x.n * x.n + 1 ≤ inB) ∧ (inB + x.n * x.n ≤ L_VAL ∨ L_VAL + x.n * x.n ≤ inB)

/-- **Root CSR Encoder Theorem**: `srEncodeRootCsrBody` builds a valid `SrListCsr` for
`rootInstOfListInst x w` in `O(n^2)` steps, preserving memory outside the 6 output buffers. -/
theorem srEncodeRootCsr_ends {lim : Limits} {P : Program} {d w : ℕ}
    {x : ListInst} {loc μ : ℕ → ℤ} {fr T_TAB E_OFF E_I E_D L_OFF L_VAL : ℕ}
    (hpre : x.Pre μ fr) (hq : x.q = 2 ^ w)
    (hlay : SrRootCsrLayout x T_TAB E_OFF E_I E_D L_OFF L_VAL lim.space)
    (h0 : loc 0 = (x.n : ℤ)) (h1 : loc 1 = ((2 ^ w : ℕ) : ℤ))
    (h2 : loc 2 = (x.x : ℤ)) (h3 : loc 3 = (x.y : ℤ)) (h4 : loc 4 = (x.z : ℤ))
    (h5 : loc 5 = (x.ex : ℤ)) (h6 : loc 6 = (x.ey : ℤ)) (h7 : loc 7 = (x.rq : ℤ))
    (h8 : loc 8 = (T_TAB : ℤ)) (h9 : loc 9 = (E_OFF : ℤ)) (h10 : loc 10 = (E_I : ℤ))
    (h11 : loc 11 = (E_D : ℤ)) (h12 : loc 12 = (L_OFF : ℤ)) (h13 : loc 13 = (L_VAL : ℤ))
    (hsw : (lim.space : ℤ) ≤ lim.word) (hwq : ((2 ^ w : ℕ) : ℤ) ≤ lim.word) :
    Ends lim P d srEncodeRootCsrBody ⟨loc, μ⟩ (srEncodeRootCsrSteps x.n) fun σ =>
      (∀ r < 14, σ.loc r = loc r) ∧
      (∀ a, (a < T_TAB ∨ T_TAB + x.n * x.n ≤ a) →
            (a < E_OFF ∨ E_OFF + x.n + 1 ≤ a) →
            (a < E_I ∨ E_I + x.n * x.n ≤ a) →
            (a < E_D ∨ E_D + x.n * x.n ≤ a) →
            (a < L_OFF ∨ L_OFF + x.n * x.n + 1 ≤ a) →
            (a < L_VAL ∨ L_VAL + x.n * x.n ≤ a) → σ.mem a = μ a) ∧
      ∃ csr : SrListCsr (rootInstOfListInst x w) σ.mem,
        csr.T_TAB = T_TAB ∧ csr.E_OFF = E_OFF ∧ csr.E_I = E_I ∧
        csr.E_D = E_D ∧ csr.L_OFF = L_OFF ∧ csr.L_VAL = L_VAL := by
  have hdX := hlay.disjIn x.x (by simp); have hdY := hlay.disjIn x.y (by simp)
  have hdZ := hlay.disjIn x.z (by simp); have hdEX := hlay.disjIn x.ex (by simp)
  have hdEY := hlay.disjIn x.ey (by simp); have hdRQ := hlay.disjIn x.rq (by simp)
  unfold srEncodeRootCsrBody srEncodeRootCsrSteps
  have hmul1 : 50 * x.n * x.n + 20 * x.n + 20 ≤ 190 * x.n * x.n + 80 * x.n + 100 := by nlinarith
  refine sr_next (50 * x.n * x.n + 20 * x.n + 20)
    (srEncodeT_ends hpre hq h0 h3 h6 h8 hlay.spOut.1 ⟨hlay.spIn.2.1, hlay.spIn.2.2.2.2.1⟩
      ⟨hdY.1, hdEY.1⟩ hsw hwq)
    hmul1 fun ⟨loc1, μ1⟩ ⟨hloc1, hpres1, hT1⟩ => ?_
  dsimp only at hloc1 hpres1 hT1
  have hpre1 : x.Pre μ1 fr :=
    { hpre with
      segX := fun idx hidx => by rw [hpre.lenX] at hidx; rw [hpres1 _ (by rcases hdX.1 with h | h <;> omega)]; exact hpre.segX idx (by rwa [hpre.lenX])
      segY := fun idx hidx => by rw [hpre.lenY] at hidx; rw [hpres1 _ (by rcases hdY.1 with h | h <;> omega)]; exact hpre.segY idx (by rwa [hpre.lenY])
      segZ := fun idx hidx => by rw [hpre.lenZ] at hidx; rw [hpres1 _ (by rcases hdZ.1 with h | h <;> omega)]; exact hpre.segZ idx (by rwa [hpre.lenZ])
      segEX := fun idx hidx => by rw [hpre.lenEX] at hidx; rw [hpres1 _ (by rcases hdEX.1 with h | h <;> omega)]; exact hpre.segEX idx (by rwa [hpre.lenEX])
      segEY := fun idx hidx => by rw [hpre.lenEY] at hidx; rw [hpres1 _ (by rcases hdEY.1 with h | h <;> omega)]; exact hpre.segEY idx (by rwa [hpre.lenEY])
      segRQ := fun idx hidx => by rw [hpre.lenRQ] at hidx; rw [hpres1 _ (by rcases hdRQ.1 with h | h <;> omega)]; exact hpre.segRQ idx (by rwa [hpre.lenRQ]) }
  have hmul2 : 55 * x.n * x.n + 25 * x.n + 30 ≤
      190 * x.n * x.n + 80 * x.n + 100 - (50 * x.n * x.n + 20 * x.n + 20) := by
    have : 50 * x.n * x.n + 20 * x.n + 20 + (55 * x.n * x.n + 25 * x.n + 30) ≤ 190 * x.n * x.n + 80 * x.n + 100 := by nlinarith
    omega
  refine sr_next (55 * x.n * x.n + 25 * x.n + 30)
    (srEncodeE_ends hpre1 hq (by rw [hloc1 0 (by omega), h0]) (by rw [hloc1 4 (by omega), h4])
      (by rw [hloc1 7 (by omega), h7]) (by rw [hloc1 9 (by omega), h9])
      (by rw [hloc1 10 (by omega), h10]) (by rw [hloc1 11 (by omega), h11])
      ⟨hlay.spOut.2.1, hlay.spOut.2.2.1, hlay.spOut.2.2.2.1⟩ ⟨hlay.spIn.2.2.1, hlay.spIn.2.2.2.2.2⟩
      ⟨hlay.disjOut.2.2.2.2.2.1, hlay.disjOut.2.2.2.2.2.2.1, hlay.disjOut.2.2.2.2.2.2.2.2.2.1⟩
      ⟨hdZ.2.1, hdZ.2.2.1, hdZ.2.2.2.1, hdRQ.2.1, hdRQ.2.2.1, hdRQ.2.2.2.1⟩ hsw hwq)
    hmul2 fun ⟨loc2, μ2⟩ ⟨hloc2, hpres2, heOff2, eI, eD, heMem2, heSnd2, heStr2, heCmp2⟩ => ?_
  dsimp only at hloc2 hpres2 heOff2 heMem2 heSnd2 heStr2 heCmp2
  have hpre2 : x.Pre μ2 fr :=
    { hpre1 with
      segX := fun idx hidx => by rw [hpre1.lenX] at hidx; rw [hpres2 _ (by rcases hdX.2.1 with h | h <;> omega) (by rcases hdX.2.2.1 with h | h <;> omega) (by rcases hdX.2.2.2.1 with h | h <;> omega)]; exact hpre1.segX idx (by rwa [hpre1.lenX])
      segY := fun idx hidx => by rw [hpre1.lenY] at hidx; rw [hpres2 _ (by rcases hdY.2.1 with h | h <;> omega) (by rcases hdY.2.2.1 with h | h <;> omega) (by rcases hdY.2.2.2.1 with h | h <;> omega)]; exact hpre1.segY idx (by rwa [hpre1.lenY])
      segZ := fun idx hidx => by rw [hpre1.lenZ] at hidx; rw [hpres2 _ (by rcases hdZ.2.1 with h | h <;> omega) (by rcases hdZ.2.2.1 with h | h <;> omega) (by rcases hdZ.2.2.2.1 with h | h <;> omega)]; exact hpre1.segZ idx (by rwa [hpre1.lenZ])
      segEX := fun idx hidx => by rw [hpre1.lenEX] at hidx; rw [hpres2 _ (by rcases hdEX.2.1 with h | h <;> omega) (by rcases hdEX.2.2.1 with h | h <;> omega) (by rcases hdEX.2.2.2.1 with h | h <;> omega)]; exact hpre1.segEX idx (by rwa [hpre1.lenEX])
      segEY := fun idx hidx => by rw [hpre1.lenEY] at hidx; rw [hpres2 _ (by rcases hdEY.2.1 with h | h <;> omega) (by rcases hdEY.2.2.1 with h | h <;> omega) (by rcases hdEY.2.2.2.1 with h | h <;> omega)]; exact hpre1.segEY idx (by rwa [hpre1.lenEY])
      segRQ := fun idx hidx => by rw [hpre1.lenRQ] at hidx; rw [hpres2 _ (by rcases hdRQ.2.1 with h | h <;> omega) (by rcases hdRQ.2.2.1 with h | h <;> omega) (by rcases hdRQ.2.2.2.1 with h | h <;> omega)]; exact hpre1.segRQ idx (by rwa [hpre1.lenRQ]) }
  have hmul3 : 75 * x.n * x.n + 25 * x.n + 30 ≤
      190 * x.n * x.n + 80 * x.n + 100 - (50 * x.n * x.n + 20 * x.n + 20) - (55 * x.n * x.n + 25 * x.n + 30) := by
    have : 50 * x.n * x.n + 20 * x.n + 20 + (55 * x.n * x.n + 25 * x.n + 30) + (75 * x.n * x.n + 25 * x.n + 30) ≤ 190 * x.n * x.n + 80 * x.n + 100 := by nlinarith
    omega
  refine (srEncodeL_ends hpre2 hq (by rw [hloc2 0 (by omega), hloc1 0 (by omega), h0])
      (by rw [hloc2 1 (by omega), hloc1 1 (by omega), h1])
      (by rw [hloc2 2 (by omega), hloc1 2 (by omega), h2])
      (by rw [hloc2 5 (by omega), hloc1 5 (by omega), h5])
      (by rw [hloc2 12 (by omega), hloc1 12 (by omega), h12])
      (by rw [hloc2 13 (by omega), hloc1 13 (by omega), h13])
      ⟨hlay.spOut.2.2.2.2.1, hlay.spOut.2.2.2.2.2⟩
      ⟨hlay.spIn.1, hlay.spIn.2.2.2.1⟩
      hlay.disjOut.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      ⟨hdX.2.2.2.2.1, hdX.2.2.2.2.2, hdEX.2.2.2.2.1, hdEX.2.2.2.2.2⟩ hsw hwq).mono hmul3 ?_
  intro ⟨loc3, μ3⟩ ⟨hloc3, hpres3, hlOff3, hlVal3⟩
  dsimp only at hloc3 hpres3 hlOff3 hlVal3 ⊢
  have heTot_le : rootEOff x x.n ≤ x.n * x.n := rootEOff_le x x.n
  refine ⟨fun r hr => by rw [hloc3 r hr, hloc2 r hr, hloc1 r hr],
    fun a hT hEO hEI hED hLO hLV => by rw [hpres3 a hLO hLV, hpres2 a hEO hEI hED, hpres1 a hT],
    ⟨{ T_TAB := T_TAB, E_OFF := E_OFF, E_I := E_I, E_D := E_D, L_OFF := L_OFF, L_VAL := L_VAL,
       eOff := rootEOff x, eI := eI, eD := eD, lOff := rootLOff x,
       hT := fun i j => by
         have hij : i.val * x.n + j.val < x.n * x.n := by
           have : (i.val + 1) * x.n ≤ x.n * x.n := Nat.mul_le_mul_right x.n i.isLt
           have := j.isLt; linarith
         rw [hpres3 _ (by rcases hlay.disjOut.2.2.2.1 with h | h <;> omega)
               (by rcases hlay.disjOut.2.2.2.2.1 with h | h <;> omega),
             hpres2 _ (by rcases hlay.disjOut.1 with h | h <;> omega)
               (by rcases hlay.disjOut.2.1 with h | h <;> omega)
               (by rcases hlay.disjOut.2.2.1 with h | h <;> omega)]
         exact hT1 i j,
       heOff_zero := rootEOff_zero x,
       heOff_mono := fun row _ => by rw [rootEOff_succ]; exact Nat.le_add_right _ _,
       heOff_mem := fun row hv => by
         rw [hpres3 _ (by rcases hlay.disjOut.2.2.2.2.2.2.2.1 with h | h <;> omega)
               (by rcases hlay.disjOut.2.2.2.2.2.2.2.2.1 with h | h <;> omega)]
         exact heOff2 row hv,
       he_mem := fun p hp => by
         refine ⟨?_, ?_⟩
         · rw [hpres3 _ (by rcases hlay.disjOut.2.2.2.2.2.2.2.2.2.2.1 with h | h <;> omega)
                 (by rcases hlay.disjOut.2.2.2.2.2.2.2.2.2.2.2.1 with h | h <;> omega)]
           exact (heMem2 p hp).1
         · rw [hpres3 _ (by rcases hlay.disjOut.2.2.2.2.2.2.2.2.2.2.2.2.1 with h | h <;> omega)
                 (by rcases hlay.disjOut.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with h | h <;> omega)]
           exact (heMem2 p hp).2,
       he_sound := heSnd2,
       he_nodup := fun row p₁ p₂ h1 h2 h3 h4 hI _ => by
         by_contra hne
         rcases lt_or_gt_of_ne hne with hlt | hgt
         · have := heStr2 row p₁ p₂ h1 hlt h4; rw [hI] at this; omega
         · have := heStr2 row p₂ p₁ h3 hgt h2; rw [hI] at this; omega,
       he_complete := heCmp2,
       hlOff_zero := rootLOff_zero x,
       hlOff_mono := fun idx _ => by rw [rootLOff_succ]; exact Nat.le_add_right _ _,
       hlOff_mem := hlOff3,
       hl_len := fun row j => by
         rw [rootLOff_succ_vj x j.isLt]
         have hpow : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by norm_num)
         split_ifs <;> omega,
       hl_sorted := fun row j p₁ p₂ h1 h12 h2 => by
         rw [rootLOff_succ_vj x j.isLt] at h2
         split_ifs at h2 <;> omega,
       hl_mem_iff := fun row j l => by
         simp only [rootInstOfListInst, SrListInst.ofRoot, rootLOff_succ_vj x j.isLt]
         by_cases hEX : mget x.EX x.n row.val j.val = 1
         · simp only [hEX, decide_true, ↓reduceIte, Finset.mem_singleton]
           constructor
           · intro hl; subst hl
             refine ⟨rootLOff x (row.val * x.n + j.val), le_rfl, by omega, hlVal3 row j hEX⟩
           · rintro ⟨p, hp1, hp2, hmem⟩
             have hpeq : p = rootLOff x (row.val * x.n + j.val) := by omega
             subst hpeq
             rw [hlVal3 row j hEX] at hmem
             have hval_eq : l.val = (-((mget x.X x.n row.val j.val).toNat : ZMod (2 ^ w))).val := by omega
             exact ZMod.val_injective (2 ^ w) hval_eq
         · simp only [hEX, decide_false, Bool.false_eq_true, ↓reduceIte, Finset.notMem_empty,
             add_zero, false_iff, not_exists]
           intro p ⟨hp1, hp2, _⟩; omega },
      rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-! ## 3. Light-RAM Solution Decoder (`srDecodeSolsToListTaskBody`) -/

/-- Decodes 5-word `SrSol` records `(v, i, d, j, l)` into 3-word `listTask` triples `(v, i, j)`
passing `EX[v, j] = 1 ∧ EY[j, i] = 1 ∧ RQ[v, i] = 1`, stores the count at `outLenAddr`, and
returns the count in local `0`.
Locals: `0: n`, `1: exAddr`, `2: eyAddr`, `3: rqAddr`, `4: solsIn`, `5: nSols`,
`6: outAddr`, `7: outLenAddr`, scratch `8: idx`, `9: outCnt`, `10: base`, `11: sv`, `12: si`, `13: sj`. -/
def srDecodeSolsToListTaskBody : Stmt :=
  .set 8 (k 0) ;;
  .set 9 (k 0) ;;
  .while (v 8 <' v 5)
    (.set 10 (v 4 +' k 5 *' v 8) ;;
     .set 11 (M (v 10)) ;;
     .set 12 (M (v 10 +' k 1)) ;;
     .set 13 (M (v 10 +' k 3)) ;;
     .ite (M (v 1 +' v 11 *' v 0 +' v 13) =' k 1)
       (.ite (M (v 2 +' v 13 *' v 0 +' v 12) =' k 1)
         (.ite (M (v 3 +' v 11 *' v 0 +' v 12) =' k 1)
           (.store (v 6 +' k 3 *' v 9) (v 11) ;;
            .store (v 6 +' k 3 *' v 9 +' k 1) (v 12) ;;
            .store (v 6 +' k 3 *' v 9 +' k 2) (v 13) ;;
            .set 9 (v 9 +' k 1))
           .skip)
         .skip)
       .skip ;;
     .set 8 (v 8 +' k 1)) ;;
  .store (v 7) (v 9) ;;
  .set 0 (v 9)

def srDecodeSolsToListTaskSteps (nSols : ℕ) : ℕ := 110 * nSols + 35

private lemma encTriples_length (L : List (ℕ × ℕ × ℕ)) :
    (encTriples L).length = 3 * L.length := by
  induction L with
  | nil => simp [encTriples]
  | cons t rest ih =>
    simp only [encTriples, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at ih ⊢
    omega

private lemma seg_append_triple {μ : ℕ → ℤ} {base : ℕ}
    {acc : List (ℕ × ℕ × ℕ)} {a b c : ℕ}
    (hseg : Seg μ base (encTriples acc)) :
    let cnt := acc.length
    let μ' :=
      Function.update
        (Function.update
          (Function.update μ (base + 3 * cnt) (a : ℤ))
          (base + 3 * cnt + 1) (b : ℤ))
        (base + 3 * cnt + 2) (c : ℤ)
    Seg μ' base (encTriples (acc ++ [(a, b, c)])) := by
  intro cnt μ' idx hidx
  have hlen : (encTriples acc).length = 3 * cnt := encTriples_length acc
  unfold encTriples at hlen hidx ⊢
  simp only [List.flatMap_append, List.flatMap_singleton] at hidx ⊢
  by_cases hlt : idx < 3 * cnt
  · rw [List.getElem_append_left (by omega)]
    have hmem : μ' (base + idx) = μ (base + idx) := by
      dsimp only [μ']; repeat rw [Function.update_of_ne (by omega)]
    rw [hmem]; exact hseg idx (by rw [encTriples_length]; omega)
  · rw [List.getElem_append_right (by omega)]
    have hr : idx - 3 * cnt = 0 ∨ idx - 3 * cnt = 1 ∨ idx - 3 * cnt = 2 := by
      simp only [List.length_append, hlen, List.length_cons, List.length_nil] at hidx; omega
    rcases hr with h | h | h
    · rw [show base + idx = base + 3 * cnt by omega]; dsimp only [μ']; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]; simp [hlen, h]
    · rw [show base + idx = base + 3 * cnt + 1 by omega]; dsimp only [μ']; rw [Function.update_of_ne (by omega), Function.update_self]; simp [hlen, h]
    · rw [show base + idx = base + 3 * cnt + 2 by omega]; dsimp only [μ']; rw [Function.update_self]; simp [hlen, h]

private lemma srDecodeTriples_take_succ {w : ℕ} (x : ListInst)
    (L : List (SrSol x.n x.n x.n w)) {idx : ℕ} (hk : idx < L.length) :
    srDecodeTriples x (L.take (idx + 1)) =
      srDecodeTriples x (L.take idx) ++
        let s := L[idx]'hk
        if mget x.EX x.n s.v.val s.j.val = 1 ∧
           mget x.EY x.n s.j.val s.i.val = 1 ∧
           mget x.RQ x.n s.v.val s.i.val = 1 then
          [(s.v.val, s.i.val, s.j.val)]
        else [] := by
  unfold srDecodeTriples
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.filterMap_append]
  simp only [List.filterMap_cons, List.filterMap_nil]
  split_ifs <;> simp

/-- **Solution Decoder Theorem**: converts 5-word `SrSol` records into 3-word `listTask` triples
in `O(nSols)` steps, writes `outLenAddr`, returns `outCnt` in local `0`, and preserves memory
everywhere outside `[outAddr, outAddr + 3 * maxOut)` and `{outLenAddr}`. -/
theorem srDecodeSolsToListTask_ends {lim : Limits} {P : Program} {d w : ℕ}
    {x : ListInst} {loc μ : ℕ → ℤ} {fr solsIn outAddr outLenAddr maxOut : ℕ}
    {L : List (SrSol x.n x.n x.n w)}
    (hpre : x.Pre μ fr)
    (h0 : loc 0 = (x.n : ℤ)) (h1 : loc 1 = (x.ex : ℤ)) (h2 : loc 2 = (x.ey : ℤ))
    (h3 : loc 3 = (x.rq : ℤ)) (h4 : loc 4 = (solsIn : ℤ)) (h5 : loc 5 = (L.length : ℤ))
    (h6 : loc 6 = (outAddr : ℤ)) (h7 : loc 7 = (outLenAddr : ℤ))
    (hsegSols : Seg μ solsIn (L.flatMap srSolWords))
    (hroom : (srDecodeTriples x L).length ≤ maxOut)
    (hspIn : x.ex + x.n * x.n ≤ lim.space ∧ x.ey + x.n * x.n ≤ lim.space ∧
             x.rq + x.n * x.n ≤ lim.space ∧ solsIn + 5 * L.length ≤ lim.space)
    (hspOut : outAddr + 3 * maxOut ≤ lim.space ∧ outLenAddr < lim.space)
    (hdisjOut : outLenAddr < outAddr ∨ outAddr + 3 * maxOut ≤ outLenAddr)
    (hdisjIn :
      (x.ex + x.n * x.n ≤ outAddr ∨ outAddr + 3 * maxOut ≤ x.ex) ∧
      (x.ey + x.n * x.n ≤ outAddr ∨ outAddr + 3 * maxOut ≤ x.ey) ∧
      (x.rq + x.n * x.n ≤ outAddr ∨ outAddr + 3 * maxOut ≤ x.rq) ∧
      (solsIn + 5 * L.length ≤ outAddr ∨ outAddr + 3 * maxOut ≤ solsIn))
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw5 : (5 : ℤ) ≤ lim.word) :
    Ends lim P d srDecodeSolsToListTaskBody ⟨loc, μ⟩ (srDecodeSolsToListTaskSteps L.length) fun σ =>
      σ.loc 0 = ((srDecodeTriples x L).length : ℤ) ∧
      σ.mem outLenAddr = ((srDecodeTriples x L).length : ℤ) ∧
      Seg σ.mem outAddr (encTriples (srDecodeTriples x L)) ∧
      (∀ a, (a < outAddr ∨ outAddr + 3 * maxOut ≤ a) → a ≠ outLenAddr → σ.mem a = μ a) := by
  have hsol_pt : ∀ t (ht : t < L.length),
      let s := L[t]'ht
      μ (solsIn + 5 * t) = (s.v.val : ℤ) ∧ μ (solsIn + 5 * t + 1) = (s.i.val : ℤ) ∧
      μ (solsIn + 5 * t + 3) = (s.j.val : ℤ) := by
    intro t ht
    have hlen := srSolWords_flatMap_length L
    have hget : ∀ (M : List (SrSol x.n x.n x.n w)) (idx r : ℕ) (hk : idx < M.length) (hr : r < 5),
        (M.flatMap srSolWords)[5 * idx + r]'(by rw [srSolWords_flatMap_length]; omega) =
          (srSolWords (M[idx]'hk))[r]'(by rw [srSolWords_length]; exact hr) := by
      intro M; induction M with
      | nil => intro idx _ hk; simp at hk
      | cons s rest ih =>
        intro idx r hk hr; cases idx with
        | zero => simp only [Nat.mul_zero, Nat.zero_add, List.flatMap_cons, List.getElem_cons_zero]; rw [List.getElem_append_left (by rw [srSolWords_length]; exact hr)]
        | succ k' =>
          simp only [List.flatMap_cons, List.getElem_cons_succ]; rw [List.getElem_append_right (by rw [srSolWords_length]; omega)]
          simp only [srSolWords_length, show 5 * (k' + 1) + r - 5 = 5 * k' + r by omega]; exact ih k' r (by simpa using hk) hr
    refine ⟨?_, ?_, ?_⟩
    · have := hsegSols (5 * t + 0) (by omega); rw [hget L t 0 ht (by omega)] at this; simpa [srSolWords] using this
    · have := hsegSols (5 * t + 1) (by omega); rw [hget L t 1 ht (by omega)] at this; simpa [srSolWords, add_assoc] using this
    · have := hsegSols (5 * t + 3) (by omega); rw [hget L t 3 ht (by omega)] at this; simpa [srSolWords, add_assoc] using this
  unfold srDecodeSolsToListTaskBody srDecodeSolsToListTaskSteps
  refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (by omega)) (by light_time)
  refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (by omega)) (by light_time)
  let I (idx : ℕ) (σ : State) : Prop :=
    idx ≤ L.length ∧ (∀ r < 8, σ.loc r = loc r) ∧
    σ.loc 8 = (idx : ℤ) ∧ σ.loc 9 = ((srDecodeTriples x (L.take idx)).length : ℤ) ∧
    Seg σ.mem outAddr (encTriples (srDecodeTriples x (L.take idx))) ∧
    (∀ a, a < outAddr ∨ outAddr + 3 * (srDecodeTriples x (L.take idx)).length ≤ a → σ.mem a = μ a)
  have htake_le : ∀ idx ≤ L.length, (srDecodeTriples x (L.take idx)).length ≤ (srDecodeTriples x L).length := by
    intro idx _
    have hsplit : L = L.take idx ++ L.drop idx := (List.take_append_drop idx L).symm
    conv_rhs => rw [hsplit]
    unfold srDecodeTriples
    rw [List.filterMap_append, List.length_append]
    exact Nat.le_add_right _ _
  refine sr_next (110 * L.length + 10)
    ((Ends.while (Q := I L.length) I L.length (fun _ => 100) ?_ ?_ ?_).mono ?_ fun σ h => h)
    (by simp only [Expr.cost]; omega) fun ⟨locf, μf⟩ ⟨_, hlocf, _, h9f, hsegf, hpresf⟩ => ?_
  · refine ⟨Nat.zero_le _,
      fun r hr => by simp [Function.update_of_ne (by omega : r ≠ 9), Function.update_of_ne (by omega : r ≠ 8)],
      by simp, by simp [srDecodeTriples], fun idx hidx => by simp [srDecodeTriples, encTriples] at hidx,
      fun _ _ => rfl⟩
  · intro idx ⟨lock, μk⟩ hk ⟨_, hlock, h8k, h9k, hsegk, hpresk⟩
    dsimp only at hlock h8k h9k hsegk hpresk
    have h0k : lock 0 = (x.n : ℤ) := by rw [hlock 0 (by omega), h0]
    have h1k : lock 1 = (x.ex : ℤ) := by rw [hlock 1 (by omega), h1]
    have h2k : lock 2 = (x.ey : ℤ) := by rw [hlock 2 (by omega), h2]
    have h3k : lock 3 = (x.rq : ℤ) := by rw [hlock 3 (by omega), h3]
    have h4k : lock 4 = (solsIn : ℤ) := by rw [hlock 4 (by omega), h4]
    have h5k : lock 5 = (L.length : ℤ) := by rw [hlock 5 (by omega), h5]
    have h6k : lock 6 = (outAddr : ℤ) := by rw [hlock 6 (by omega), h6]
    set s := L[idx]'hk
    set cnt := (srDecodeTriples x (L.take idx)).length
    have hcnt_le : cnt ≤ maxOut := le_trans (htake_le idx (le_of_lt hk)) hroom
    refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h8k, h5k]; omega, ?_⟩
    have hbase : SrGives lim ⟨lock, μk⟩ (v 4 +' k 5 *' v 8) ((solsIn + 5 * idx : ℕ) : ℤ) :=
      sr_gv_addN (sr_gv_var h4k) (sr_gv_mulN (sr_gv_const (c := 5) (by omega)) (sr_gv_var h8k) (by omega)) (by omega)
    refine sr_setThen ((solsIn + 5 * idx : ℕ) : ℤ) ?_ hbase (by light_time)
    set l1 := Function.update lock 10 ((solsIn + 5 * idx : ℕ) : ℤ)
    have hpt := hsol_pt idx hk
    have hmem_v : μk (solsIn + 5 * idx) = (s.v.val : ℤ) := by
      rw [hpresk _ (by rcases hdisjIn.2.2.2 with h | h <;> omega)]; exact hpt.1
    refine sr_setThen (s.v.val : ℤ) ?_
      (sr_gv_load (sr_gv_var (show l1 10 = ((solsIn + 5 * idx : ℕ) : ℤ) by simp [l1])) (by omega) hmem_v) (by light_time)
    set l2 := Function.update l1 11 (s.v.val : ℤ)
    have hmem_i : μk (solsIn + 5 * idx + 1) = (s.i.val : ℤ) := by
      rw [hpresk _ (by rcases hdisjIn.2.2.2 with h | h <;> omega)]; exact hpt.2.1
    refine sr_setThen (s.i.val : ℤ) ?_
      (sr_gv_load (sr_gv_addN (sr_gv_var (show l2 10 = ((solsIn + 5 * idx : ℕ) : ℤ) by simp [l2, l1]))
        (sr_gv_const (c := 1) (by omega)) (by omega)) (by omega) hmem_i) (by light_time)
    set l3 := Function.update l2 12 (s.i.val : ℤ)
    have hmem_j : μk (solsIn + 5 * idx + 3) = (s.j.val : ℤ) := by
      rw [hpresk _ (by rcases hdisjIn.2.2.2 with h | h <;> omega)]; exact hpt.2.2
    refine sr_setThen (s.j.val : ℤ) ?_
      (sr_gv_load (sr_gv_addN (sr_gv_var (show l3 10 = ((solsIn + 5 * idx : ℕ) : ℤ) by simp [l3, l2, l1]))
        (sr_gv_const (c := 3) (by omega)) (by omega)) (by omega) hmem_j) (by light_time)
    set l4 := Function.update l3 13 (s.j.val : ℤ)
    have hvj_lt : s.v.val * x.n + s.j.val < x.n * x.n := by
      have : (s.v.val + 1) * x.n ≤ x.n * x.n := Nat.mul_le_mul_right x.n s.v.isLt
      have := s.j.isLt; linarith
    have hji_lt : s.j.val * x.n + s.i.val < x.n * x.n := by
      have : (s.j.val + 1) * x.n ≤ x.n * x.n := Nat.mul_le_mul_right x.n s.j.isLt
      have := s.i.isLt; linarith
    have hvi_lt : s.v.val * x.n + s.i.val < x.n * x.n := by
      have : (s.v.val + 1) * x.n ≤ x.n * x.n := Nat.mul_le_mul_right x.n s.v.isLt
      have := s.i.isLt; linarith
    have hex_gv : SrGives lim ⟨l4, μk⟩ (M (v 1 +' v 11 *' v 0 +' v 13)) (mget x.EX x.n s.v.val s.j.val) := by
      have hm : SrGives lim ⟨l4, μk⟩ (v 11 *' v 0) ((s.v.val * x.n : ℕ) : ℤ) :=
        sr_gv_mulN (sr_gv_var (show l4 11 = (s.v.val : ℤ) by simp [l4, l3, l2]))
          (sr_gv_var (show l4 0 = (x.n : ℤ) by simp [l4, l3, l2, l1, h0k])) (by omega)
      have ha1 : SrGives lim ⟨l4, μk⟩ (v 1 +' v 11 *' v 0) ((x.ex + s.v.val * x.n : ℕ) : ℤ) :=
        sr_gv_addN (sr_gv_var (show l4 1 = (x.ex : ℤ) by simp [l4, l3, l2, l1, h1k])) hm (by omega)
      have ha2 : SrGives lim ⟨l4, μk⟩ (v 1 +' v 11 *' v 0 +' v 13) ((x.ex + s.v.val * x.n + s.j.val : ℕ) : ℤ) :=
        sr_gv_addN ha1 (sr_gv_var (show l4 13 = (s.j.val : ℤ) by simp [l4])) (by omega)
      have hmv : μk (x.ex + s.v.val * x.n + s.j.val) = mget x.EX x.n s.v.val s.j.val := by
        rw [hpresk _ (by rcases hdisjIn.1 with h | h <;> omega), add_assoc]
        exact rootCodec_mget_mem hpre.lenEX hpre.segEX s.v.isLt s.j.isLt
      exact sr_gv_load ha2 (by omega) hmv
    have hey_gv : SrGives lim ⟨l4, μk⟩ (M (v 2 +' v 13 *' v 0 +' v 12)) (mget x.EY x.n s.j.val s.i.val) := by
      have hm : SrGives lim ⟨l4, μk⟩ (v 13 *' v 0) ((s.j.val * x.n : ℕ) : ℤ) :=
        sr_gv_mulN (sr_gv_var (show l4 13 = (s.j.val : ℤ) by simp [l4]))
          (sr_gv_var (show l4 0 = (x.n : ℤ) by simp [l4, l3, l2, l1, h0k])) (by omega)
      have ha1 : SrGives lim ⟨l4, μk⟩ (v 2 +' v 13 *' v 0) ((x.ey + s.j.val * x.n : ℕ) : ℤ) :=
        sr_gv_addN (sr_gv_var (show l4 2 = (x.ey : ℤ) by simp [l4, l3, l2, l1, h2k])) hm (by omega)
      have ha2 : SrGives lim ⟨l4, μk⟩ (v 2 +' v 13 *' v 0 +' v 12) ((x.ey + s.j.val * x.n + s.i.val : ℕ) : ℤ) :=
        sr_gv_addN ha1 (sr_gv_var (show l4 12 = (s.i.val : ℤ) by simp [l4, l3])) (by omega)
      have hmv : μk (x.ey + s.j.val * x.n + s.i.val) = mget x.EY x.n s.j.val s.i.val := by
        rw [hpresk _ (by rcases hdisjIn.2.1 with h | h <;> omega), add_assoc]
        exact rootCodec_mget_mem hpre.lenEY hpre.segEY s.j.isLt s.i.isLt
      exact sr_gv_load ha2 (by omega) hmv
    have hrq_gv : SrGives lim ⟨l4, μk⟩ (M (v 3 +' v 11 *' v 0 +' v 12)) (mget x.RQ x.n s.v.val s.i.val) := by
      have hm : SrGives lim ⟨l4, μk⟩ (v 11 *' v 0) ((s.v.val * x.n : ℕ) : ℤ) :=
        sr_gv_mulN (sr_gv_var (show l4 11 = (s.v.val : ℤ) by simp [l4, l3, l2]))
          (sr_gv_var (show l4 0 = (x.n : ℤ) by simp [l4, l3, l2, l1, h0k])) (by omega)
      have ha1 : SrGives lim ⟨l4, μk⟩ (v 3 +' v 11 *' v 0) ((x.rq + s.v.val * x.n : ℕ) : ℤ) :=
        sr_gv_addN (sr_gv_var (show l4 3 = (x.rq : ℤ) by simp [l4, l3, l2, l1, h3k])) hm (by omega)
      have ha2 : SrGives lim ⟨l4, μk⟩ (v 3 +' v 11 *' v 0 +' v 12) ((x.rq + s.v.val * x.n + s.i.val : ℕ) : ℤ) :=
        sr_gv_addN ha1 (sr_gv_var (show l4 12 = (s.i.val : ℤ) by simp [l4, l3])) (by omega)
      have hmv : μk (x.rq + s.v.val * x.n + s.i.val) = mget x.RQ x.n s.v.val s.i.val := by
        rw [hpresk _ (by rcases hdisjIn.2.2.1 with h | h <;> omega), add_assoc]
        exact rootCodec_mget_mem hpre.lenRQ hpre.segRQ s.v.isLt s.i.isLt
      exact sr_gv_load ha2 (by omega) hmv
    let Q1 (σ' : State) : Prop :=
      (∀ r < 8, σ'.loc r = loc r) ∧ σ'.loc 8 = (idx : ℤ) ∧
      σ'.loc 9 = ((srDecodeTriples x (L.take (idx + 1))).length : ℤ) ∧
      Seg σ'.mem outAddr (encTriples (srDecodeTriples x (L.take (idx + 1)))) ∧
      (∀ a, a < outAddr ∨ outAddr + 3 * (srDecodeTriples x (L.take (idx + 1))).length ≤ a → σ'.mem a = μ a)
    have hskip_ok : ¬ (mget x.EX x.n s.v.val s.j.val = 1 ∧
        mget x.EY x.n s.j.val s.i.val = 1 ∧ mget x.RQ x.n s.v.val s.i.val = 1) →
        Q1 ⟨l4, μk⟩ := by
      intro hno
      have hstep : srDecodeTriples x (L.take (idx + 1)) = srDecodeTriples x (L.take idx) := by
        rw [srDecodeTriples_take_succ x L hk]; dsimp only
        rw [show L[idx]'hk = s from rfl]; simp only [hno, ↓reduceIte, List.append_nil]
      refine ⟨fun r hr => by simp [l4, l3, l2, l1, Function.update_of_ne (by omega : r ≠ 13),
          Function.update_of_ne (by omega : r ≠ 12), Function.update_of_ne (by omega : r ≠ 11),
          Function.update_of_ne (by omega : r ≠ 10), hlock r hr],
        by simp [l4, l3, l2, l1, h8k], by rw [hstep]; simp [l4, l3, l2, l1, h9k, cnt],
        by rw [hstep]; exact hsegk, by rw [hstep]; exact hpresk⟩
    refine sr_next (Q1 := Q1) 66
      (Ends.ite 54 ⟨hex_gv.1, by simp [Expr.Safe]; omega⟩
        (fun hEX => Ends.ite 42 ⟨hey_gv.1, by simp [Expr.Safe]; omega⟩
          (fun hEY => Ends.ite 30 ⟨hrq_gv.1, by simp [Expr.Safe]; omega⟩
            (fun hRQ => ?_)
            (fun hRQ0 => Ends.skip (hskip_ok fun h => hRQ0 (by rw [Cond.Holds, hrq_gv.2]; exact h.2.2)))
            (by simp only [Cond.cost, Expr.cost]; omega))
          (fun hEY0 => Ends.skip (hskip_ok fun h => hEY0 (by rw [Cond.Holds, hey_gv.2]; exact h.2.1)))
          (by simp only [Cond.cost, Expr.cost]; omega))
        (fun hEX0 => Ends.skip (hskip_ok fun h => hEX0 (by rw [Cond.Holds, hex_gv.2]; exact h.1)))
        (by simp only [Cond.cost, Expr.cost]; omega))
      (by simp only [Expr.cost]; omega) fun ⟨loc', μ'⟩ ⟨hloc', h8', h9', hseg', hpres'⟩ => ?_
    · have hmask : mget x.EX x.n s.v.val s.j.val = 1 ∧
          mget x.EY x.n s.j.val s.i.val = 1 ∧ mget x.RQ x.n s.v.val s.i.val = 1 :=
        ⟨by rw [Cond.Holds, hex_gv.2] at hEX; exact hEX,
         by rw [Cond.Holds, hey_gv.2] at hEY; exact hEY,
         by rw [Cond.Holds, hrq_gv.2] at hRQ; exact hRQ⟩
      have hstep : srDecodeTriples x (L.take (idx + 1)) =
          srDecodeTriples x (L.take idx) ++ [(s.v.val, s.i.val, s.j.val)] := by
        rw [srDecodeTriples_take_succ x L hk]; dsimp only
        rw [show L[idx]'hk = s from rfl]; simp [hmask]
      have hcnt1_le : cnt + 1 ≤ maxOut := by
        have hle := htake_le (idx + 1) hk
        rw [hstep, List.length_append, List.length_singleton] at hle
        exact le_trans hle hroom
      have ha0 : SrGives lim ⟨l4, μk⟩ (v 6 +' k 3 *' v 9) ((outAddr + 3 * cnt : ℕ) : ℤ) :=
        sr_gv_addN (sr_gv_var (show l4 6 = (outAddr : ℤ) by simp [l4, l3, l2, l1, h6k]))
          (sr_gv_mulN (sr_gv_const (c := 3) (by omega))
            (sr_gv_var (show l4 9 = (cnt : ℤ) by simp [l4, l3, l2, l1, h9k])) (by omega)) (by omega)
      refine sr_storeThen (outAddr + 3 * cnt) (s.v.val : ℤ) ?_
        ⟨ha0, sr_gv_var (show l4 11 = (s.v.val : ℤ) by simp [l4, l3, l2]), by omega⟩ (by light_time)
      set μ1 := Function.update μk (outAddr + 3 * cnt) (s.v.val : ℤ)
      have ha1 : SrGives lim ⟨l4, μ1⟩ (v 6 +' k 3 *' v 9 +' k 1) ((outAddr + 3 * cnt + 1 : ℕ) : ℤ) :=
        sr_gv_addN ha0 (sr_gv_const (c := 1) (by omega)) (by omega)
      refine sr_storeThen (outAddr + 3 * cnt + 1) (s.i.val : ℤ) ?_
        ⟨ha1, sr_gv_var (show l4 12 = (s.i.val : ℤ) by simp [l4, l3]), by omega⟩ (by light_time)
      set μ2 := Function.update μ1 (outAddr + 3 * cnt + 1) (s.i.val : ℤ)
      have ha2 : SrGives lim ⟨l4, μ2⟩ (v 6 +' k 3 *' v 9 +' k 2) ((outAddr + 3 * cnt + 2 : ℕ) : ℤ) :=
        sr_gv_addN ha0 (sr_gv_const (c := 2) (by omega)) (by omega)
      refine sr_storeThen (outAddr + 3 * cnt + 2) (s.j.val : ℤ) ?_
        ⟨ha2, sr_gv_var (show l4 13 = (s.j.val : ℤ) by simp [l4]), by omega⟩ (by light_time)
      set μ3 := Function.update μ2 (outAddr + 3 * cnt + 2) (s.j.val : ℤ)
      have h9' : SrGives lim ⟨l4, μ3⟩ (v 9 +' k 1) ((cnt + 1 : ℕ) : ℤ) :=
        sr_gv_addN (sr_gv_var (show l4 9 = (cnt : ℤ) by simp [l4, l3, l2, l1, h9k]))
          (sr_gv_const (c := 1) (by omega)) (by omega)
      refine sr_set ((cnt + 1 : ℕ) : ℤ) ?_ h9' (by light_time)
      refine ⟨fun r hr => by simp [l4, l3, l2, l1, Function.update_of_ne (by omega : r ≠ 9),
          Function.update_of_ne (by omega : r ≠ 13), Function.update_of_ne (by omega : r ≠ 12),
          Function.update_of_ne (by omega : r ≠ 11), Function.update_of_ne (by omega : r ≠ 10), hlock r hr],
        by simp [l4, l3, l2, l1, h8k],
        by rw [hstep, List.length_append, List.length_singleton]; simp [cnt],
        by rw [hstep]; exact seg_append_triple hsegk,
        fun a ha => by
          rw [hstep, List.length_append, List.length_singleton] at ha
          dsimp only [μ3, μ2, μ1]
          repeat rw [Function.update_of_ne (by omega)]
          exact hpresk a (by omega)⟩
    · dsimp only at hloc' h8' h9' hseg' hpres'
      have h8'' : SrGives lim ⟨loc', μ'⟩ (v 8 +' k 1) ((idx + 1 : ℕ) : ℤ) :=
        sr_gv_addN (sr_gv_var h8') (sr_gv_const (c := 1) (by omega)) (by omega)
      refine sr_set ((idx + 1 : ℕ) : ℤ) ?_ h8'' (by light_time)
      exact ⟨hk, fun r hr => by simp [Function.update_of_ne (by omega : r ≠ 8), hloc' r hr],
        by simp, by simp [h9'], hseg', hpres'⟩
  · intro ⟨locf, μf⟩ hI
    have ⟨_, hlocf, h8f, _, _, _⟩ := hI; dsimp only at hlocf h8f
    have h5f : locf 5 = (L.length : ℤ) := by rw [hlocf 5 (by omega), h5]
    exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h8f, h5f]; omega, hI⟩
  · have hcc : (v 8 <' v 5).cost = 3 := rfl
    simp only [hcc, Finset.sum_const, Finset.card_range, smul_eq_mul]; omega
  · dsimp only at hlocf h9f hsegf hpresf
    rw [List.take_length] at h9f hsegf hpresf
    have h7f : locf 7 = (outLenAddr : ℤ) := by rw [hlocf 7 (by omega), h7]
    refine sr_storeThen outLenAddr ((srDecodeTriples x L).length : ℤ) ?_
      ⟨sr_gv_var h7f, sr_gv_var h9f, hspOut.2⟩ (by light_time)
    refine sr_set ((srDecodeTriples x L).length : ℤ) ?_ (sr_gv_var h9f) (by light_time)
    refine ⟨by simp, by simp, ?_, ?_⟩
    · intro idx hidx
      have hlen : (encTriples (srDecodeTriples x L)).length = 3 * (srDecodeTriples x L).length :=
        encTriples_length _
      dsimp only
      rw [Function.update_of_ne (by rcases hdisjOut with h | h <;> omega)]
      exact hsegf idx hidx
    · intro a ha hne
      dsimp only
      rw [Function.update_of_ne hne]
      exact hpresf a (by omega)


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
# Shared-Rows Small-`n` / Unconditional `listTask` Fallback
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Pure Helpers -/

lemma sr_log2_two_pow (w : ℕ) : Nat.log2 (2 ^ w) = w := by
  have h1 : 2 ^ w ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by norm_num))
  have hle : w ≤ Nat.log2 (2 ^ w) := (Nat.le_log2 h1).mpr le_rfl
  have hlt : Nat.log2 (2 ^ w) < w + 1 :=
    (Nat.log2_lt h1).mpr (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self w))
  omega

lemma sr_card_rootListSols_le (x : ListInst) (w : ℕ) :
    (srListSols (rootInstOfListInst x w)).card ≤ x.n * x.n * x.n := by
  let f : SrSol x.n x.n x.n w → Fin x.n × Fin x.n × Fin x.n := fun s => (s.v, s.i, s.j)
  have hinj : Set.InjOn f (srListSols (rootInstOfListInst x w) : Set (SrSol x.n x.n x.n w)) := by
    intro s hs t ht hEq
    have hs' := (mem_srListSols_ofRoot _ _ _ _ _ s).mp hs
    have ht' := (mem_srListSols_ofRoot _ _ _ _ _ t).mp ht
    rcases Prod.mk.inj hEq with ⟨hv, hEq2⟩
    rcases Prod.mk.inj hEq2 with ⟨hi, hj⟩
    ext
    · exact congrArg Fin.val hv
    · exact congrArg Fin.val hi
    · rw [hs'.2.1, ht'.2.1, hv, hi]
    · exact congrArg Fin.val hj
    · rw [hs'.2.2.2.1, ht'.2.2.2.1, hv, hj]
  have hle : (srListSols (rootInstOfListInst x w)).card ≤
      (Finset.univ : Finset (Fin x.n × Fin x.n × Fin x.n)).card :=
    Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
  simpa [Fintype.card_prod, Fintype.card_fin, mul_assoc] using hle

lemma sr_decodeTriples_length_eq_card {x : ListInst} {w : ℕ} {μ : ℕ → ℤ} {fr : ℕ}
    (hpre : x.Pre μ fr) (hq : x.q = 2 ^ w) {L : List (SrSol x.n x.n x.n w)}
    (hnd : L.Nodup) (hcov : ∀ s, s ∈ L ↔ s ∈ srListSols (rootInstOfListInst x w)) :
    (srDecodeTriples x L).length = (listSols x).card := by
  have hndD : (srDecodeTriples x L).Nodup :=
    srDecodeTriples_nodup hnd fun s hs => (hcov s).mp hs
  have hfin : (srDecodeTriples x L).toFinset = listSols x := by
    ext t
    rw [List.mem_toFinset]
    exact srDecodeTriples_mem_iff_listSols hpre hq hcov t
  rw [← hfin, List.toFinset_card_of_nodup hndD]

lemma sr_lOff_le_mul_pow {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w}
    {μ : ℕ → ℤ} (csr : SrListCsr inst μ) (hJ : 0 < numJ) :
    ∀ k ≤ numR * numJ, csr.lOff k ≤ k * 2 ^ w := by
  intro k hk
  induction k with
  | zero => rw [csr.hlOff_zero]; simp
  | succ m ih =>
    have hm := ih (by omega)
    have hrow : m / numJ < numR := Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
    have hcol : m % numJ < numJ := Nat.mod_lt m hJ
    have hdm : (m / numJ) * numJ + m % numJ = m := by
      rw [mul_comm]; exact Nat.div_add_mod m numJ
    have hlen := csr.hl_len ⟨m / numJ, hrow⟩ ⟨m % numJ, hcol⟩
    dsimp only at hlen
    rw [hdm] at hlen
    have hmul : (m + 1) * 2 ^ w = m * 2 ^ w + 2 ^ w := Nat.succ_mul m (2 ^ w)
    omega

/-! ## 2. Bit-Width Loop (`w + 1` from `q = 2^w`) -/

/-- Computes `w + 1` in `v 12` from `v 1 = 2^w` using repeated doubling in `v 13`. -/
def srLog2Pow2Stmt : Stmt :=
  .set 12 (k 1) ;;
  .set 13 (k 1) ;;
  .while (v 13 <' v 1)
    (.set 13 (v 13 +' v 13) ;;
     .set 12 (v 12 +' k 1))

lemma srLog2Pow2_ends {lim : Limits} {P : Program} {d w : ℕ}
    {loc μ : ℕ → ℤ} (h1 : loc 1 = ((2 ^ w : ℕ) : ℤ))
    (hw : ((2 ^ w : ℕ) : ℤ) ≤ lim.word) :
    Ends lim P d srLog2Pow2Stmt ⟨loc, μ⟩ (25 * w + 25) fun σ =>
      σ.mem = μ ∧ (∀ r < 12, σ.loc r = loc r) ∧ σ.loc 12 = ((w + 1 : ℕ) : ℤ) := by
  have hw1 : (1 : ℤ) ≤ lim.word := by
    have : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by norm_num); omega
  unfold srLog2Pow2Stmt
  refine sr_setThen (1 : ℤ) ?_ (sr_gv_const hw1) (by light_time)
  refine sr_setThen (1 : ℤ) ?_ (sr_gv_const hw1) (by light_time)
  let I (k : ℕ) (σ : State) : Prop :=
    k ≤ w ∧ σ.mem = μ ∧ (∀ r < 12, σ.loc r = loc r) ∧
    σ.loc 12 = ((k + 1 : ℕ) : ℤ) ∧ σ.loc 13 = ((2 ^ k : ℕ) : ℤ)
  refine (Ends.whileConst (Q := I w) I w 16 ?start ?round ?done
    (by simp [Cond.cost, Expr.cost]; omega)).mono le_rfl ?_
  case start =>
    refine ⟨Nat.zero_le _, rfl,
      fun r hr => by simp [Function.update_of_ne (by omega : r ≠ 13),
        Function.update_of_ne (by omega : r ≠ 12)],
      by simp, by simp⟩
  case round =>
    intro j ⟨locj, μj⟩ hj ⟨_, hμj, hlocj, h12j, h13j⟩
    dsimp only at hμj hlocj h12j h13j
    have h1j : locj 1 = ((2 ^ w : ℕ) : ℤ) := by rw [hlocj 1 (by omega), h1]
    have hlt : 2 ^ j < 2 ^ w := Nat.pow_lt_pow_right (by norm_num) hj
    have hle1 : 2 ^ (j + 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hj
    have h2j : 2 ^ j + 2 ^ j = 2 ^ (j + 1) := by rw [pow_succ]; ring
    refine ⟨⟨trivial, trivial⟩, by simp [Cond.Holds, Expr.val, h13j, h1j]; exact_mod_cast hlt, ?_⟩
    have h13' : SrGives lim ⟨locj, μj⟩ (v 13 +' v 13) ((2 ^ (j + 1) : ℕ) : ℤ) := by
      have := sr_gv_addN (lim := lim) (σ := ⟨locj, μj⟩) (sr_gv_var h13j) (sr_gv_var h13j) (by omega)
      simpa [h2j] using this
    refine sr_setThen ((2 ^ (j + 1) : ℕ) : ℤ) ?_ h13' (by light_time)
    have h12' : SrGives lim ⟨Function.update locj 13 ((2 ^ (j + 1) : ℕ) : ℤ), μj⟩
        (v 12 +' k 1) ((j + 2 : ℕ) : ℤ) := by
      have h12u : Function.update locj 13 ((2 ^ (j + 1) : ℕ) : ℤ) 12 = ((j + 1 : ℕ) : ℤ) := by
        simp [h12j]
      have hwj2 : ((j + 2 : ℕ) : ℤ) ≤ lim.word := by
        have : j + 2 ≤ 2 ^ (j + 1) := by
          clear * -
          induction j with
          | zero => decide
          | succ m ih => rw [pow_succ]; omega
        have : j + 2 ≤ 2 ^ w := le_trans this hle1
        omega
      simpa [Nat.add_assoc] using sr_gv_addN (sr_gv_var h12u) (sr_gv_const hw1) hwj2
    refine sr_set ((j + 2 : ℕ) : ℤ) ?_ h12' (by light_time)
    refine ⟨hj, hμj,
      fun r hr => by simp [Function.update_of_ne (by omega : r ≠ 12),
        Function.update_of_ne (by omega : r ≠ 13), hlocj r hr],
      by simp; omega, by simp⟩
  case done =>
    intro ⟨locf, μf⟩ hI
    have ⟨_, _, hlocf, _, h13f⟩ := hI
    dsimp only at hlocf h13f
    have h1f : locf 1 = ((2 ^ w : ℕ) : ℤ) := by rw [hlocf 1 (by omega), h1]
    exact ⟨⟨trivial, trivial⟩, by simp [Cond.Holds, Expr.val, h13f, h1f], hI⟩
  · intro σ ⟨_, hμ, hloc, h12, _⟩
    exact ⟨hμ, hloc, h12⟩

/-! ## 3. Unconditional `listTask` Fallback Program (`srListTaskFallbackBody`) -/

/-- Unconditional Light-RAM fallback solver for `listTask`:
composes `srEncodeRootCsrBody` (`iEnc`) → `srDirectDictBody` (`iDict`) →
`srDecodeSolsToListTaskBody` (`iDec`) using a monotonic scratch arena above `fr`.
Entry locals (from `listTask.args x ++ [fr]`):
`0: n, 1: q, 2: K, 3: x, 4: y, 5: z, 6: ex, 7: ey, 8: rq, 9: out, 10: outLen, 11: fr`. -/
def srListTaskFallbackBody (iEnc iDict iDec : ℕ) : Stmt :=
  srLog2Pow2Stmt ;;
  .set 13 (v 0 *' v 0) ;;
  .set 14 (v 11) ;;
  .set 15 (v 14 +' v 13) ;;
  .set 16 (v 15 +' v 0 +' k 1) ;;
  .set 17 (v 16 +' v 13) ;;
  .set 18 (v 17 +' v 13) ;;
  .set 19 (v 18 +' v 13 +' k 1) ;;
  .set 20 (v 19 +' v 13 *' v 1 +' v 1 +' v 1) ;;
  .set 21 (v 20 +' v 12) ;;
  .set 22 (v 21 +' k 5 *' v 0 *' v 13) ;;
  .call iEnc [v 0, v 1, v 3, v 4, v 5, v 6, v 7, v 8, v 14, v 15, v 16, v 17, v 18, v 19] 24 ;;
  .call iDict [v 0, v 0, v 1, v 12, v 14, v 15, v 16, v 17, v 18, v 19, v 20, v 21] 23 ;;
  .call iDec [v 0, v 6, v 7, v 8, v 21, v 23, v 9, v 22] 0


/-- Total scratch cells above `fr` required by `srListTaskFallbackBody`. -/
def srListTaskFallbackCells (n q : ℕ) : ℕ :=
  5 * n * n * n + 4 * n * n + n * n * q + n + 3 * q + 16

/-- Exact step budget of `srListTaskFallbackBody` in `O(n^3 (log₂ q + 1))`. -/
def srListTaskFallbackSteps (n q : ℕ) : ℕ :=
  let w := Nat.log2 q
  25 * w + srEncodeRootCsrSteps n + srDirectDictSteps n n n w +
    srDecodeSolsToListTaskSteps (n * n * n) + 250


/-- `TaskN` resource need for `srListTaskFallbackProg`. -/
def srListTaskFallbackNeed (ps : List ℕ) : Need where
  word := 2 * ps.getD 1 0 + 64
  cells := srListTaskFallbackCells (ps.getD 0 0) (ps.getD 1 0)
  depth := 6

private lemma sr_getD_le_prod_succ (ps : List ℕ) (i : ℕ) :
    ps.getD i 0 + 1 ≤ (ps.map (· + 1)).prod := by
  by_cases hi : i < ps.length
  · rw [List.getD_eq_getElem _ _ hi]
    have hmem : ps[i] + 1 ∈ ps.map (· + 1) := List.mem_map.mpr ⟨ps[i], List.getElem_mem hi, rfl⟩
    have hpos : ∀ a ∈ ps.map (· + 1), 1 ≤ a := by
      intro a ha
      rcases List.mem_map.mp ha with ⟨b, _, rfl⟩
      omega
    generalize hL : ps.map (· + 1) = L at hmem hpos ⊢
    clear hL
    induction L with
    | nil => cases hmem
    | cons hd tl ih =>
      simp only [List.prod_cons, List.mem_cons] at hmem ⊢
      rcases hmem with rfl | htl
      · have htl_pos : 1 ≤ tl.prod := by
          clear * - hpos
          induction tl with
          | nil => simp
          | cons x xs ihx =>
            simp only [List.prod_cons]
            have h1 := hpos x (by simp)
            have h2 := ihx (fun a ha => hpos a (by simp only [List.mem_cons] at ha ⊢; tauto))
            nlinarith
        nlinarith
      · have hhd_pos := hpos hd (by simp)
        have hle := ih htl (fun a ha => hpos a (by simp [ha]))
        nlinarith
  · rw [List.getD_eq_default _ _ (by omega)]
    clear hi
    induction ps with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.map_cons, List.prod_cons]
      nlinarith

/-- `srListTaskFallbackNeed` is polynomial in `[n, q, K]`. -/
theorem srListTaskFallbackNeed_poly : PolyNeedN srListTaskFallbackNeed := by
  refine ⟨8, 3, fun ps => ?_⟩
  set P := (ps.map (· + 1)).prod
  have h0 : ps.getD 0 0 + 1 ≤ P := sr_getD_le_prod_succ ps 0
  have h1 : ps.getD 1 0 + 1 ≤ P := sr_getD_le_prod_succ ps 1
  have hP1 : 1 ≤ P := by omega
  have hP2 : P ≤ P ^ 2 := by nlinarith
  have hP3 : P ^ 2 ≤ P ^ 3 := by nlinarith
  have hn : ps.getD 0 0 ≤ P := by omega
  have hq : ps.getD 1 0 ≤ P := by omega
  have hn2 : ps.getD 0 0 * ps.getD 0 0 ≤ P ^ 2 := by nlinarith
  have hn3 : ps.getD 0 0 * ps.getD 0 0 * ps.getD 0 0 ≤ P ^ 3 := by nlinarith
  have hn2q : ps.getD 0 0 * ps.getD 0 0 * ps.getD 1 0 ≤ P ^ 3 := by nlinarith
  have hpb : 256 * P ^ 3 = polyBound 8 3 ps := by unfold polyBound; dsimp only [P]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · change 2 * ps.getD 1 0 + 64 ≤ polyBound 8 3 ps; nlinarith
  · change srListTaskFallbackCells (ps.getD 0 0) (ps.getD 1 0) ≤ polyBound 8 3 ps
    unfold srListTaskFallbackCells; nlinarith
  · change 6 ≤ polyBound 8 3 ps; nlinarith


/-! ## 4. Main Verification Theorem (`srListTaskFallback_ends` & `srListTaskFallback_solves`) -/

set_option maxHeartbeats 1200000 in
/-- **Modular Light-RAM Verification of `srListTaskFallbackBody`**:
works inside any program `P` containing `srPow2Body`, `srBinSearchBody`, `srDirectDictBody`,
`srEncodeRootCsrBody`, and `srDecodeSolsToListTaskBody`, establishing `listTask.Post`
unconditionally for all `n ≥ 1` and all power-of-two `q = 2^w`. -/
theorem srListTaskFallback_ends {lim : Limits} {P : Program} {dp iPow2 iBin iDict iEnc iDec : ℕ}
    {x : ListInst} {μ : ℕ → ℤ} {fr : ℕ}
    (hPow2 : P[iPow2]? = some srPow2Body)
    (hBin : P[iBin]? = some srBinSearchBody)
    (hDict : P[iDict]? = some (srDirectDictBody iPow2 iBin))
    (hEnc : P[iEnc]? = some srEncodeRootCsrBody)
    (hDec : P[iDec]? = some srDecodeSolsToListTaskBody)
    (hpre : x.Pre μ fr)
    (hdp : dp + 4 ≤ lim.depth)
    (hsp : fr + srListTaskFallbackCells x.n x.q ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (hwq : ((2 * x.q + 64 : ℕ) : ℤ) ≤ lim.word) :
    Ends lim P dp (srListTaskFallbackBody iEnc iDict iDec)
      ⟨frame (listTask.args x ++ [(fr : ℤ)]), μ⟩
      (srListTaskFallbackSteps x.n x.q)
      fun σ => listTask.Post x μ fr (σ.loc 0) σ.mem := by
  obtain ⟨w, hq⟩ := hpre.q_pow
  have hq_pos : 1 ≤ x.q := by rw [hq]; exact Nat.one_le_pow w 2 (by norm_num)
  have hw_log : Nat.log2 x.q = w := by rw [hq]; exact sr_log2_two_pow w
  have hw_lt_q : w < x.q := by rw [hq]; exact Nat.lt_two_pow_self
  have h2w1 : 2 ^ (w + 1) = 2 * x.q := by rw [hq, pow_succ]; ring
  have hw2w : ((2 ^ w : ℕ) : ℤ) ≤ lim.word := by omega
  have hw2w1 : ((2 ^ (w + 1) : ℕ) : ℤ) ≤ lim.word := by omega
  have hw1 : (1 : ℤ) ≤ lim.word := by omega
  have hw5 : (5 : ℤ) ≤ lim.word := by omega
  have hn1 : 1 ≤ x.n := hpre.n_pos
  set nn := x.n * x.n
  set n3 := x.n * nn
  have hn3_eq : n3 = x.n * x.n * x.n := by dsimp only [n3, nn]; ring
  have hnn_le_nnq : nn ≤ nn * x.q := Nat.le_mul_of_pos_right nn hq_pos
  set T_TAB := fr
  set E_OFF := T_TAB + nn
  set E_I := E_OFF + x.n + 1
  set E_D := E_I + nn
  set L_OFF := E_D + nn
  set L_VAL := L_OFF + nn + 1
  set POW2 := L_VAL + nn * x.q + 2 * x.q
  set SOLS_OUT := POW2 + (w + 1)
  set OUT_LEN_CELL := SOLS_OUT + 5 * n3
  have hout_sp : OUT_LEN_CELL + 1 ≤ lim.space := by
    dsimp only [OUT_LEN_CELL, SOLS_OUT, POW2, L_VAL, L_OFF, E_D, E_I, E_OFF, T_TAB, n3, nn]
    unfold srListTaskFallbackCells at hsp
    have h1 : 5 * x.n * x.n * x.n = 5 * (x.n * (x.n * x.n)) := by ring
    have h2 : 4 * x.n * x.n = 4 * (x.n * x.n) := by ring
    omega
  have h5n_le : 5 * x.n ≤ 5 * n3 := by
    have : x.n ≤ n3 := by dsimp only [n3, nn]; nlinarith
    omega
  have hbelowIn :
      x.x + nn ≤ fr ∧ x.y + nn ≤ fr ∧ x.z + nn ≤ fr ∧
      x.ex + nn ≤ fr ∧ x.ey + nn ≤ fr ∧ x.rq + nn ≤ fr := by
    have hbO := hpre.belowOut
    exact ⟨le_trans hpre.belowX (by omega), le_trans hpre.belowY (by omega),
      le_trans hpre.belowZ (by omega), le_trans hpre.belowEX (by omega),
      le_trans hpre.belowEY (by omega), le_trans hpre.belowRQ (by omega)⟩
  unfold srListTaskFallbackBody srListTaskFallbackSteps
  dsimp only
  rw [hw_log]
  -- 1. Compute w + 1 into v 12
  refine sr_next (25 * w + 25)
    (srLog2Pow2_ends (w := w) (by simp [listTask, frame, hq]) hw2w)
    (by omega) fun ⟨loc0, μ0⟩ ⟨hμ0, hloc0, h12_0⟩ => ?_
  dsimp only at hμ0 hloc0 h12_0; subst μ0
  have hl0 : loc0 0 = (x.n : ℤ) := by rw [hloc0 0 (by omega)]; rfl
  have hl1 : loc0 1 = (x.q : ℤ) := by rw [hloc0 1 (by omega)]; rfl
  have hl3 : loc0 3 = (x.x : ℤ) := by rw [hloc0 3 (by omega)]; rfl
  have hl4 : loc0 4 = (x.y : ℤ) := by rw [hloc0 4 (by omega)]; rfl
  have hl5 : loc0 5 = (x.z : ℤ) := by rw [hloc0 5 (by omega)]; rfl
  have hl6 : loc0 6 = (x.ex : ℤ) := by rw [hloc0 6 (by omega)]; rfl
  have hl7 : loc0 7 = (x.ey : ℤ) := by rw [hloc0 7 (by omega)]; rfl
  have hl8 : loc0 8 = (x.rq : ℤ) := by rw [hloc0 8 (by omega)]; rfl
  have hl9 : loc0 9 = (x.out : ℤ) := by rw [hloc0 9 (by omega)]; rfl
  have hl11 : loc0 11 = (fr : ℤ) := by rw [hloc0 11 (by omega)]; rfl
  -- 2. Compute monotonic arena pointers in v 13 .. v 22
  refine sr_setThen (nn : ℤ) ?_
    (sr_gv_mulN (sr_gv_var hl0) (sr_gv_var hl0) (by omega)) (by light_time)
  set loc1 := Function.update loc0 13 (nn : ℤ)
  refine sr_setThen (T_TAB : ℤ) ?_
    (sr_gv_var (show loc1 11 = (T_TAB : ℤ) by simp [loc1, hl11, T_TAB])) (by light_time)
  set loc2 := Function.update loc1 14 (T_TAB : ℤ)
  refine sr_setThen (E_OFF : ℤ) ?_
    (sr_gv_addN (sr_gv_var (show loc2 14 = (T_TAB : ℤ) by simp [loc2]))
      (sr_gv_var (show loc2 13 = (nn : ℤ) by simp [loc2, loc1])) (by omega)) (by light_time)
  set loc3 := Function.update loc2 15 (E_OFF : ℤ)
  refine sr_setThen (E_I : ℤ) ?_
    (sr_gv_addN
      (sr_gv_addN (sr_gv_var (show loc3 15 = (E_OFF : ℤ) by simp [loc3]))
        (sr_gv_var (show loc3 0 = (x.n : ℤ) by simp [loc3, loc2, loc1, hl0])) (by omega))
      (sr_gv_const hw1) (by omega)) (by light_time)
  set loc4 := Function.update loc3 16 (E_I : ℤ)
  refine sr_setThen (E_D : ℤ) ?_
    (sr_gv_addN (sr_gv_var (show loc4 16 = (E_I : ℤ) by simp [loc4]))
      (sr_gv_var (show loc4 13 = (nn : ℤ) by simp [loc4, loc3, loc2, loc1])) (by omega)) (by light_time)
  set loc5 := Function.update loc4 17 (E_D : ℤ)
  refine sr_setThen (L_OFF : ℤ) ?_
    (sr_gv_addN (sr_gv_var (show loc5 17 = (E_D : ℤ) by simp [loc5]))
      (sr_gv_var (show loc5 13 = (nn : ℤ) by simp [loc5, loc4, loc3, loc2, loc1])) (by omega)) (by light_time)
  set loc6 := Function.update loc5 18 (L_OFF : ℤ)
  refine sr_setThen (L_VAL : ℤ) ?_
    (sr_gv_addN
      (sr_gv_addN (sr_gv_var (show loc6 18 = (L_OFF : ℤ) by simp [loc6]))
        (sr_gv_var (show loc6 13 = (nn : ℤ) by simp [loc6, loc5, loc4, loc3, loc2, loc1])) (by omega))
      (sr_gv_const hw1) (by omega)) (by light_time)
  set loc7 := Function.update loc6 19 (L_VAL : ℤ)
  have hpow2_eq : L_VAL + nn * x.q + x.q + x.q = POW2 := by dsimp only [POW2]; omega
  refine sr_setThen (POW2 : ℤ) ?_
    (by
      have hm := sr_gv_mulN (lim := lim) (σ := ⟨loc7, μ⟩)
        (sr_gv_var (show loc7 13 = (nn : ℤ) by simp [loc7, loc6, loc5, loc4, loc3, loc2, loc1]))
        (sr_gv_var (show loc7 1 = (x.q : ℤ) by simp [loc7, loc6, loc5, loc4, loc3, loc2, loc1, hl1]))
        (by dsimp only [OUT_LEN_CELL, SOLS_OUT, POW2] at hout_sp; clear * - hout_sp hsw; omega)
      have h1 := sr_gv_addN (lim := lim) (σ := ⟨loc7, μ⟩) (sr_gv_var (show loc7 19 = (L_VAL : ℤ) by simp [loc7])) hm
        (by dsimp only [OUT_LEN_CELL, SOLS_OUT, POW2] at hout_sp; clear * - hout_sp hsw; omega)
      have h2 := sr_gv_addN (lim := lim) (σ := ⟨loc7, μ⟩) h1
        (sr_gv_var (show loc7 1 = (x.q : ℤ) by simp [loc7, loc6, loc5, loc4, loc3, loc2, loc1, hl1]))
        (by dsimp only [OUT_LEN_CELL, SOLS_OUT, POW2] at hout_sp; clear * - hout_sp hsw; omega)
      have h3 := sr_gv_addN (lim := lim) (σ := ⟨loc7, μ⟩) h2
        (sr_gv_var (show loc7 1 = (x.q : ℤ) by simp [loc7, loc6, loc5, loc4, loc3, loc2, loc1, hl1]))
        (by rw [hpow2_eq]; dsimp only [OUT_LEN_CELL, SOLS_OUT] at hout_sp; clear * - hout_sp hsw; omega)
      rw [hpow2_eq] at h3; exact h3) (by light_time)
  set loc8 := Function.update loc7 20 (POW2 : ℤ)
  refine sr_setThen (SOLS_OUT : ℤ) ?_
    (sr_gv_addN (sr_gv_var (show loc8 20 = (POW2 : ℤ) by simp [loc8]))
      (sr_gv_var (show loc8 12 = ((w + 1 : ℕ) : ℤ) by simp [loc8, loc7, loc6, loc5, loc4, loc3, loc2, loc1, h12_0]))
      (by omega)) (by light_time)
  set loc9 := Function.update loc8 21 (SOLS_OUT : ℤ)
  have houtlen_eq : SOLS_OUT + 5 * x.n * nn = OUT_LEN_CELL := by dsimp only [OUT_LEN_CELL, n3]; ring
  refine sr_setThen (OUT_LEN_CELL : ℤ) ?_
    (by
      have hm1 := sr_gv_mulN (lim := lim) (σ := ⟨loc9, μ⟩) (sr_gv_const hw5)
        (sr_gv_var (show loc9 0 = (x.n : ℤ) by simp [loc9, loc8, loc7, loc6, loc5, loc4, loc3, loc2, loc1, hl0]))
        (by
          have h5n_le' : 5 * x.n ≤ OUT_LEN_CELL := by
            dsimp only [OUT_LEN_CELL]; omega
          exact le_trans (Int.ofNat_le.mpr (le_trans h5n_le' (Nat.le_of_succ_le hout_sp))) hsw)
      have hm2 := sr_gv_mulN (lim := lim) (σ := ⟨loc9, μ⟩) hm1
        (sr_gv_var (show loc9 13 = (nn : ℤ) by simp [loc9, loc8, loc7, loc6, loc5, loc4, loc3, loc2, loc1]))
        (by
          have h5eq : 5 * x.n * nn = 5 * n3 := by dsimp only [n3]; ring
          rw [h5eq]; dsimp only [OUT_LEN_CELL] at hout_sp; clear * - hout_sp hsw; omega)
      have ha := sr_gv_addN (lim := lim) (σ := ⟨loc9, μ⟩) (sr_gv_var (show loc9 21 = (SOLS_OUT : ℤ) by simp [loc9])) hm2
        (by rw [houtlen_eq]; clear * - hout_sp hsw; omega)
      rw [houtlen_eq] at ha; exact ha) (by light_time)
  set loc10 := Function.update loc9 22 (OUT_LEN_CELL : ℤ)
  -- 3. Call iEnc (srEncodeRootCsrBody)
  have hlay : SrRootCsrLayout x T_TAB E_OFF E_I E_D L_OFF L_VAL lim.space :=
    { spIn := ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      spOut := ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      disjOut := ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
      disjIn := fun inB hinB => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hinB
        rcases hinB with rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ }
  have hEnc_meets : Meets lim P iEnc (dp + 1)
      [(x.n : ℤ), x.q, x.x, x.y, x.z, x.ex, x.ey, x.rq, T_TAB, E_OFF, E_I, E_D, L_OFF, L_VAL]
      μ (srEncodeRootCsrSteps x.n) fun _ μ1 =>
        (∀ a < fr, μ1 a = μ a) ∧
        ∃ csr : SrListCsr (rootInstOfListInst x w) μ1,
          csr.T_TAB = T_TAB ∧ csr.E_OFF = E_OFF ∧ csr.E_I = E_I ∧
          csr.E_D = E_D ∧ csr.L_OFF = L_OFF ∧ csr.L_VAL = L_VAL := by
    refine Meets.of_body hEnc ?_
    refine (srEncodeRootCsr_ends hpre hq hlay
      (by simp [frame]) (by simp [frame, hq]) (by simp [frame]) (by simp [frame])
      (by simp [frame]) (by simp [frame]) (by simp [frame]) (by simp [frame])
      (by simp [frame]) (by simp [frame]) (by simp [frame]) (by simp [frame])
      (by simp [frame]) (by simp [frame]) hsw hw2w).mono le_rfl ?_
    intro σ ⟨_, hpres, hcsr⟩
    exact ⟨fun a ha => hpres a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hcsr⟩
  refine Ends.callThen hEnc_meets ?_
    (by simp [loc10, loc9, loc8, loc7, loc6, loc5, loc4, loc3, loc2, loc1, Expr.Safe, Expr.val,
      hl0, hl1, hl3, hl4, hl5, hl6, hl7, hl8]) (by omega)
    (by simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost]; omega)
  rintro rEnc μ1 ⟨hpres1, csr, hT, hEo, hEi, hEd, hLo, hLv⟩
  set loc11 := Function.update loc10 24 rEnc
  -- 4. Call iDict (srDirectDictBody)
  have heOff_le : csr.eOff x.n ≤ nn := by
    have := csr.eOff_le x.n le_rfl
    simpa [rootInstOfListInst, SrListInst.ofRoot, nn] using this
  have hlOff_le : csr.lOff (x.n * x.n) ≤ nn * x.q := by
    have := sr_lOff_le_mul_pow csr (by omega) (x.n * x.n) le_rfl
    rwa [← hq] at this
  have hcapA_eq : (rootInstOfListInst x w).capA = x.n := rfl
  have hDict_meets : Meets lim P iDict (dp + 1)
      [(x.n : ℤ), x.n, x.q, ((w + 1 : ℕ) : ℤ),
       T_TAB, E_OFF, E_I, E_D, L_OFF, L_VAL, POW2, SOLS_OUT]
      μ1 (srDirectDictSteps x.n x.n x.n w) fun r μ2 =>
        ∃ outList : List (SrSol x.n x.n x.n w),
          outList.Nodup ∧
          outList.toFinset = srListSols (rootInstOfListInst x w) ∧
          r = (outList.length : ℤ) ∧
          Seg μ2 SOLS_OUT (outList.flatMap srSolWords) ∧
          (∀ a < fr, μ2 a = μ1 a) := by
    refine Meets.of_body hDict ?_
    have hD := srDirectDict_ends (dp := dp + 1) csr (POW2 := POW2) (SOLS_OUT := SOLS_OUT)
      hPow2 hBin (by omega) hsw hw5 hw2w1
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by rw [hcapA_eq]; omega)
      (fun a ha1 ha2 => ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩)
      (fun a ha1 ha2 => ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩)
    rw [hT, hEo, hEi, hEd, hLo, hLv, hcapA_eq, ← hq] at hD
    refine hD.mono le_rfl ?_
    rintro σ ⟨outList, hnd, hfin, hr, hseg, hpres⟩
    exact ⟨outList, hnd, hfin, hr, hseg, fun a ha => hpres a (by omega) (by omega)⟩
  refine Ends.callThen hDict_meets ?_
    (by simp [loc11, loc10, loc9, loc8, loc7, loc6, loc5, loc4, loc3, loc2, loc1, Expr.Safe, Expr.val,
      hl0, hl1, h12_0]) (by omega)
    (by simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost]; omega)
  rintro rDict μ2 ⟨outList, hnd, hfin, hrDict, hsegSols, hpres2⟩
  set loc12 := Function.update loc11 23 rDict
  -- 5. Call iDec (srDecodeSolsToListTaskBody)
  have hpre2 : x.Pre μ2 fr :=
    { hpre with
      segX := fun idx hidx => by
        rw [hpre.lenX] at hidx
        rw [hpres2 _ (by omega), hpres1 _ (by omega)]
        exact hpre.segX idx (by rwa [hpre.lenX])
      segY := fun idx hidx => by
        rw [hpre.lenY] at hidx
        rw [hpres2 _ (by omega), hpres1 _ (by omega)]
        exact hpre.segY idx (by rwa [hpre.lenY])
      segZ := fun idx hidx => by
        rw [hpre.lenZ] at hidx
        rw [hpres2 _ (by omega), hpres1 _ (by omega)]
        exact hpre.segZ idx (by rwa [hpre.lenZ])
      segEX := fun idx hidx => by
        rw [hpre.lenEX] at hidx
        rw [hpres2 _ (by omega), hpres1 _ (by omega)]
        exact hpre.segEX idx (by rwa [hpre.lenEX])
      segEY := fun idx hidx => by
        rw [hpre.lenEY] at hidx
        rw [hpres2 _ (by omega), hpres1 _ (by omega)]
        exact hpre.segEY idx (by rwa [hpre.lenEY])
      segRQ := fun idx hidx => by
        rw [hpre.lenRQ] at hidx
        rw [hpres2 _ (by omega), hpres1 _ (by omega)]
        exact hpre.segRQ idx (by rwa [hpre.lenRQ]) }
  have hcov : ∀ s, s ∈ outList ↔ s ∈ srListSols (rootInstOfListInst x w) := fun s => by
    rw [← List.mem_toFinset, hfin]
  have houtLen_le : outList.length ≤ x.n * x.n * x.n := by
    rw [← List.toFinset_card_of_nodup hnd, hfin]
    exact sr_card_rootListSols_le x w
  have hdecLen_eq : (srDecodeTriples x outList).length = (listSols x).card :=
    sr_decodeTriples_length_eq_card hpre hq hnd hcov
  have hroom_div : (srDecodeTriples x outList).length ≤ x.outLen / 3 := by
    have := hpre.room; omega
  have h3max_le : 3 * (x.outLen / 3) ≤ x.outLen := by omega
  have hbelowOut := hpre.belowOut
  have hDec_meets : Meets lim P iDec (dp + 1)
      [(x.n : ℤ), x.ex, x.ey, x.rq, SOLS_OUT, (outList.length : ℤ), x.out, OUT_LEN_CELL]
      μ2 (srDecodeSolsToListTaskSteps (x.n * x.n * x.n)) fun r μ3 =>
        r = ((srDecodeTriples x outList).length : ℤ) ∧
        Seg μ3 x.out (encTriples (srDecodeTriples x outList)) ∧
        (∀ a, (a < x.out ∨ x.out + x.outLen ≤ a) → a ≠ OUT_LEN_CELL → μ3 a = μ2 a) := by
    refine Meets.of_body hDec ?_
    have hD := srDecodeSolsToListTask_ends (P := P) (d := dp + 1) (w := w)
      (loc := frame [(x.n : ℤ), x.ex, x.ey, x.rq, SOLS_OUT, (outList.length : ℤ), x.out, OUT_LEN_CELL])
      (solsIn := SOLS_OUT) (outAddr := x.out) (outLenAddr := OUT_LEN_CELL) (maxOut := x.outLen / 3)
      hpre2 (by simp [frame]) (by simp [frame]) (by simp [frame]) (by simp [frame])
      (by simp [frame]) (by simp [frame]) (by simp [frame]) (by simp [frame])
      hsegSols hroom_div
      ⟨by omega, by omega, by omega, by omega⟩
      ⟨by omega, by omega⟩ (by omega)
      ⟨by have := hpre.belowEX; omega, by have := hpre.belowEY; omega,
       by have := hpre.belowRQ; omega, by omega⟩
      hsw hw5
    have hstep_le : srDecodeSolsToListTaskSteps outList.length ≤
        srDecodeSolsToListTaskSteps (x.n * x.n * x.n) := by
      unfold srDecodeSolsToListTaskSteps; omega
    refine hD.mono hstep_le ?_
    intro σ ⟨h0, _, hseg, hpres⟩
    exact ⟨h0, hseg, fun a ha hne => hpres a (by omega) hne⟩
  refine Ends.callLast hDec_meets ?_
    (by simp [loc12, loc11, loc10, loc9, loc8, loc7, loc6, loc5, loc4, loc3, loc2, loc1,
      Expr.Safe, Expr.val, hl0, hl6, hl7, hl8, hl9, hrDict]) (by omega)
    (by simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost]; omega)
  rintro rDec μ3 ⟨hrDec, hseg3, hpres3⟩
  have hpres_all : ∀ a, (a < x.out ∨ x.out + x.outLen ≤ a) → a ≠ OUT_LEN_CELL →
      a < fr → μ3 a = μ a := by
    intro a ha hne hlt
    rw [hpres3 a ha hne, hpres2 a hlt, hpres1 a hlt]
  have hpost : listTask.Post x μ fr ((srDecodeTriples x outList).length : ℤ) μ3 := by
    refine ⟨srDecodeTriples x outList,
      srDecodeTriples_nodup hnd (fun s hs => (hcov s).mp hs),
      srDecodeTriples_mem_iff_listSols hpre hq hcov, rfl, hseg3, ?_⟩
    intro a ⟨ha_lt, ha_out⟩
    exact hpres_all a ha_out (by omega) ha_lt
  simpa [hrDec] using hpost


end APSPResearch.Modular.SharedRows

end
end

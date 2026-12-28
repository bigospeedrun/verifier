module

public import Submission.M10
public import Submission.M20
public meta import Submission.M3
public import Submission.M35
public import Submission.M39
public import Submission.M70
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
# Shared-Rows Direct Dictionary Base: CSR Layout, Binary Search & In-Place Swap

1. `srZModSubVal`, `srSolWords`, `SrListCsr` (row-level CSR layout for `SrListInst`),
   `SrListCsr.row_eLen_le`, `SrListCsr.eOff_le`.
2. `srPow2Body` / `srPow2_meets`: builds `POW2[b] = 2^b` (`b < K`) in `O(K)` steps.
3. `srBinSearchBody` / `srBinSearch_meets`: division-free descending binary-lifting search
   on a strictly increasing slice `ARR[lo..hi)` (`hi - lo ≤ 2^K`) in `O(K)` steps.
4. `srSwapSolsInPlaceBody` / `srSwapSolsInPlace_meets`: in-place swap of `(i, d) ↔ (j, l)` in
   a 5-word-per-solution buffer `SOLS_OUT[0..5*cnt)` in `O(cnt)` steps.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Light

/-- Assignment `x := e ;; s` evaluating `e` to a clean value `val` (for arbitrary `loc`). -/
lemma sr_setToThen {lim : Limits} {P : Program} {d x T : ℕ} {e : Expr} {s : Stmt}
    {loc μ : ℕ → ℤ} {Q : State → Prop} (val : ℤ)
    (hs : Ends lim P d s ⟨Function.update loc x val, μ⟩ (T - (e.cost + 1)) Q)
    (he : e.Safe lim ⟨loc, μ⟩ ∧ e.val ⟨loc, μ⟩ = val) (hc : e.cost + 1 ≤ T) :
    Ends lim P d (.set x e ;; s) ⟨loc, μ⟩ T Q :=
  Ends.setThen (he.2 ▸ hs) he.1 hc

/-- Store `M[ea] := ev ;; s` evaluating `ea` to `a : ℕ` and `ev` to `val` (for arbitrary `loc`). -/
lemma sr_storeToThen {lim : Limits} {P : Program} {d T : ℕ} (a : ℕ) (val : ℤ)
    {ea ev : Expr} {s : Stmt} {loc μ : ℕ → ℤ} {Q : State → Prop}
    (hs : Ends lim P d s ⟨loc, Function.update μ a val⟩ (T - (ea.cost + ev.cost + 1)) Q)
    (h : ea.Safe lim ⟨loc, μ⟩ ∧ ea.val ⟨loc, μ⟩ = (a : ℤ) ∧
         ev.Safe lim ⟨loc, μ⟩ ∧ ev.val ⟨loc, μ⟩ = val ∧ a < lim.space)
    (hc : ea.cost + ev.cost + 1 ≤ T) :
    Ends lim P d (.store ea ev ;; s) ⟨loc, μ⟩ T Q := by
  refine Ends.storeThen ?_ ⟨h.1, h.2.2.1, ?_⟩ hc
  · rw [h.2.1, h.2.2.2.1, Int.toNat_natCast]; exact hs
  · rw [h.2.1]; exact ⟨Int.natCast_nonneg a, by exact_mod_cast h.2.2.2.2⟩

/-! ## 1. Pure-Math Helpers & CSR Layout -/

/-- Subtraction in `ZMod (2 ^ w)` expressed without division on `.val ∈ [0, 2 ^ w)`. -/
lemma srZModSubVal {w : ℕ} (a b : ZMod (2 ^ w)) :
    (a - b).val = if a.val < b.val then a.val + 2 ^ w - b.val else a.val - b.val := by
  have ha : a.val < 2 ^ w := ZMod.val_lt a
  have hb : b.val < 2 ^ w := ZMod.val_lt b
  set r : ℕ := if a.val < b.val then a.val + 2 ^ w - b.val else a.val - b.val
  have hr_lt : r < 2 ^ w := by dsimp only [r]; split_ifs <;> omega
  have hr_eq : (r : ZMod (2 ^ w)) = a - b := by
    apply eq_sub_of_add_eq
    have hsum : (r + b.val : ℕ) % 2 ^ w = a.val := by
      dsimp only [r]; split_ifs with hlt
      · have h1 : a.val + 2 ^ w - b.val + b.val = a.val + 2 ^ w := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
      · have h1 : a.val - b.val + b.val = a.val := by omega
        rw [h1, Nat.mod_eq_of_lt ha]
    have hcast : ((r + b.val : ℕ) : ZMod (2 ^ w)) = (a.val : ZMod (2 ^ w)) := by
      rw [← ZMod.natCast_mod, hsum]
    simpa [Nat.cast_add, ZMod.natCast_zmod_val] using hcast
  rw [← hr_eq, ZMod.val_natCast, Nat.mod_eq_of_lt hr_lt]

/-- 5-word encoding `[v, i, d, j, l]` of a solution `s : SrSol numR numI numJ w`. -/
def srSolWords {numR numI numJ w : ℕ} (s : SrSol numR numI numJ w) : List ℤ :=
  [(s.v.val : ℤ), (s.i.val : ℤ), (s.d.val : ℤ), (s.j.val : ℤ), (s.l.val : ℤ)]

lemma srSolWords_length {numR numI numJ w : ℕ} (s : SrSol numR numI numJ w) :
    (srSolWords s).length = 5 := rfl

lemma srSolWords_flatMap_length {numR numI numJ w : ℕ} (L : List (SrSol numR numI numJ w)) :
    (L.flatMap srSolWords).length = 5 * L.length := by
  induction L with
  | nil => simp
  | cons s rest ih =>
    simp only [List.flatMap_cons, List.length_append, srSolWords_length, ih, List.length_cons]
    omega

/-- CSR-encoded memory layout of `inst : SrListInst numR numI numJ w`. -/
structure SrListCsr {numR numI numJ w : ℕ} (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) where
  T_TAB : ℕ
  E_OFF : ℕ
  E_I : ℕ
  E_D : ℕ
  L_OFF : ℕ
  L_VAL : ℕ
  eOff : ℕ → ℕ
  eI : ℕ → Fin numI
  eD : ℕ → ZMod (2 ^ w)
  lOff : ℕ → ℕ
  hT : ∀ (i : Fin numI) (j : Fin numJ),
    μ (T_TAB + i.val * numJ + j.val) = ((inst.T i j).val : ℤ)
  heOff_zero : eOff 0 = 0
  heOff_mono : ∀ v < numR, eOff v ≤ eOff (v + 1)
  heOff_mem : ∀ v ≤ numR, μ (E_OFF + v) = (eOff v : ℤ)
  he_mem : ∀ p < eOff numR,
    μ (E_I + p) = ((eI p).val : ℤ) ∧ μ (E_D + p) = ((eD p).val : ℤ)
  he_sound : ∀ (v : Fin numR) (p : ℕ),
    eOff v.val ≤ p → p < eOff (v.val + 1) → eD p ∈ inst.E v (eI p)
  he_nodup : ∀ (v : Fin numR) (p₁ p₂ : ℕ),
    eOff v.val ≤ p₁ → p₁ < eOff (v.val + 1) →
    eOff v.val ≤ p₂ → p₂ < eOff (v.val + 1) →
    eI p₁ = eI p₂ → eD p₁ = eD p₂ → p₁ = p₂
  he_complete : ∀ (v : Fin numR) (i : Fin numI) (d : ZMod (2 ^ w)),
    d ∈ inst.E v i → ∃ p, eOff v.val ≤ p ∧ p < eOff (v.val + 1) ∧ eI p = i ∧ eD p = d
  hlOff_zero : lOff 0 = 0
  hlOff_mono : ∀ idx < numR * numJ, lOff idx ≤ lOff (idx + 1)
  hlOff_mem : ∀ idx ≤ numR * numJ, μ (L_OFF + idx) = (lOff idx : ℤ)
  hl_len : ∀ (v : Fin numR) (j : Fin numJ),
    lOff (v.val * numJ + j.val + 1) - lOff (v.val * numJ + j.val) ≤ 2 ^ w
  hl_sorted : ∀ (v : Fin numR) (j : Fin numJ) (p₁ p₂ : ℕ),
    lOff (v.val * numJ + j.val) ≤ p₁ → p₁ < p₂ → p₂ < lOff (v.val * numJ + j.val + 1) →
    μ (L_VAL + p₁) < μ (L_VAL + p₂)
  hl_mem_iff : ∀ (v : Fin numR) (j : Fin numJ) (l : ZMod (2 ^ w)),
    l ∈ inst.L v j ↔
      ∃ p, lOff (v.val * numJ + j.val) ≤ p ∧ p < lOff (v.val * numJ + j.val + 1) ∧
        μ (L_VAL + p) = (l.val : ℤ)

/-- Total `E`-row slice size equals `∑ i, (inst.E v i).card ≤ inst.capA`. -/
lemma SrListCsr.row_eLen_le {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w}
    {μ : ℕ → ℤ} (csr : SrListCsr inst μ) (v : Fin numR) :
    csr.eOff (v.val + 1) - csr.eOff v.val ≤ inst.capA := by
  let S : Finset (Fin numI × ZMod (2 ^ w)) :=
    Finset.univ.filter fun q => q.2 ∈ inst.E v q.1
  have hcardS : S.card = ∑ i : Fin numI, (inst.E v i).card := by
    rw [Finset.card_filter]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.card_filter]
    congr 1; ext d; simp
  have hle : csr.eOff (v.val + 1) - csr.eOff v.val ≤ S.card := by
    let rng := Finset.Ico (csr.eOff v.val) (csr.eOff (v.val + 1))
    have hcard_rng : rng.card = csr.eOff (v.val + 1) - csr.eOff v.val := Nat.card_Ico _ _
    rw [← hcard_rng]
    refine Finset.card_le_card_of_injOn (fun p => (csr.eI p, csr.eD p)) ?_ ?_
    · intro p hp
      rcases Finset.mem_Ico.mp hp with ⟨hlo, hhi⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, csr.he_sound v p hlo hhi⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      rcases Finset.mem_Ico.mp hp₁ with ⟨h1, h2⟩
      rcases Finset.mem_Ico.mp hp₂ with ⟨h3, h4⟩
      exact csr.he_nodup v p₁ p₂ h1 h2 h3 h4 (congrArg Prod.fst heq) (congrArg Prod.snd heq)
  exact le_trans hle (hcardS ▸ inst.hcapA v)

/-- Total CSR `E` entries across all rows is at most `numR * inst.capA`. -/
lemma SrListCsr.eOff_le {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w}
    {μ : ℕ → ℤ} (csr : SrListCsr inst μ) :
    ∀ k ≤ numR, csr.eOff k ≤ k * inst.capA := by
  intro k hk
  induction k with
  | zero => rw [csr.heOff_zero]; simp
  | succ k ih =>
    have hle := ih (Nat.le_of_succ_le hk)
    have hrow := csr.row_eLen_le ⟨k, hk⟩
    dsimp only at hrow
    have hmono := csr.heOff_mono k hk
    have hmul : (k + 1) * inst.capA = k * inst.capA + inst.capA := Nat.succ_mul k inst.capA
    omega

lemma SrListCsr.eOff_mono_le {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w}
    {μ : ℕ → ℤ} (csr : SrListCsr inst μ) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ numR) :
    csr.eOff a ≤ csr.eOff b := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; exact le_rfl
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact le_trans (ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le hb)) (csr.heOff_mono b hb)

lemma SrListCsr.lOff_mono_le {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w}
    {μ : ℕ → ℤ} (csr : SrListCsr inst μ) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ numR * numJ) :
    csr.lOff a ≤ csr.lOff b := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; exact le_rfl
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact le_trans (ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le hb)) (csr.hlOff_mono b hb)

/-! ## 2. Power-of-Two Table (`srPow2Body`) -/

/-- `srPow2(POW2, K)`: fills `mem[POW2 + b] := 2^b` for `b < K`.
Locals: `0: POW2`, `1: K`, `2: b`, `3: cur`. -/
def srPow2Body : Stmt :=
  .set 2 (k 0) ;;
  .set 3 (k 1) ;;
  .while (v 2 <' v 1)
    (.store (v 0 +' v 2) (v 3) ;;
     .set 3 (v 3 +' v 3) ;;
     .set 2 (v 2 +' k 1)) ;;
  .set 0 (k 0)

def srPow2Steps (K : ℕ) : ℕ := 30 * K + 30

theorem srPow2_meets {lim : Limits} {P : Program} {d p : ℕ}
    (hp : P[p]? = some srPow2Body) {μ : ℕ → ℤ} {POW2 K : ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hsp : POW2 + K ≤ lim.space)
    (hpow : ((2 ^ K : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [(POW2 : ℤ), (K : ℤ)] μ (srPow2Steps K) fun r μ' =>
      r = 0 ∧
      (∀ b < K, μ' (POW2 + b) = ((2 ^ b : ℕ) : ℤ)) ∧
      (∀ a, a < POW2 ∨ POW2 + K ≤ a → μ' a = μ a) := by
  apply Meets.of_body hp
  unfold srPow2Body srPow2Steps
  have hw1 : (1 : ℤ) ≤ lim.word := by
    have : 1 ≤ 2 ^ K := Nat.one_le_pow K 2 (by norm_num); omega
  light_set (0 : ℤ)
  light_set (1 : ℤ)
  let I (b : ℕ) (σ : State) : Prop :=
    σ.loc 0 = (POW2 : ℤ) ∧ σ.loc 1 = (K : ℤ) ∧
    σ.loc 2 = (b : ℤ) ∧ σ.loc 3 = ((2 ^ b : ℕ) : ℤ) ∧
    (∀ j < b, σ.mem (POW2 + j) = ((2 ^ j : ℕ) : ℤ)) ∧
    (∀ a, a < POW2 ∨ POW2 + b ≤ a → σ.mem a = μ a)
  refine Ends.next (K * (3 + 1 + 20) + (3 + 1))
    (Ends.whileConst I K 20 ?start ?round ?done (by simp [Cond.cost, Expr.cost]))
    (by simp only [Expr.cost]; omega)
  case start =>
    refine ⟨by simp [frame, setLocal], by simp [frame, setLocal],
      by simp [frame, setLocal], by simp [frame, setLocal],
      fun j hj => by omega, fun _ _ => rfl⟩
  case round =>
    intro b ⟨locb, μb⟩ hb ⟨h0, h1, h2, h3, hdone, hpres⟩
    dsimp only at h0 h1 h2 h3 hdone hpres
    have hpow_b1 : 2 ^ (b + 1) ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hb
    have h2b_le : (2 : ℤ) ^ b + (2 : ℤ) ^ b ≤ lim.word := by
      have h1' : ((2 ^ (b + 1) : ℕ) : ℤ) ≤ lim.word := by omega
      have h2' : (2 : ℤ) ^ b + (2 : ℤ) ^ b = ((2 ^ (b + 1) : ℕ) : ℤ) := by
        rw [pow_succ]; push_cast; ring
      omega
    have h2b_nn : (0 : ℤ) ≤ (2 : ℤ) ^ b := by positivity
    refine ⟨by simp [Cond.Safe, Expr.Safe], by simp [Cond.Holds, Expr.val, h2, h1]; omega, ?_⟩
    refine Ends.storeThen ?_
      (by simp [Expr.Safe, Expr.val, Op.eval, Limits.Addr, h0, h2, abs_le]; omega)
      (by simp only [Expr.cost]; omega)
    refine Ends.setThen ?_
      (by simp [Expr.Safe, Expr.val, Op.eval, h3, abs_le]; omega)
      (by simp only [Expr.cost]; omega)
    refine Ends.setLast ?_
      (by simp [Expr.Safe, Expr.val, Op.eval, h2, abs_le]; omega)
      (by simp only [Expr.cost]; omega)
    refine ⟨by simp [h0], by simp [h1], by simp [Expr.val, Op.eval, h2], ?_, ?_, ?_⟩
    · simp only [Function.update_of_ne (by decide : (3 : ℕ) ≠ 2), Function.update_self,
        Expr.val, Op.eval, h3, pow_succ, Nat.cast_mul, Nat.cast_ofNat]; ring
    · intro j hj
      dsimp only
      by_cases hjb : j = b
      · subst hjb; simp [Expr.val, Op.eval, h0, h2, h3]
      · rw [Function.update_of_ne (by simp [Expr.val, Op.eval, h0, h2]; omega)]
        exact hdone j (by omega)
    · intro a ha
      dsimp only
      rw [Function.update_of_ne (by simp [Expr.val, Op.eval, h0, h2]; omega)]
      exact hpres a (by omega)
  case done =>
    intro ⟨locf, μf⟩ ⟨h0, h1, h2, _, hdone, hpres⟩
    dsimp only at h0 h1 h2 hdone hpres
    refine ⟨by simp [Cond.Safe, Expr.Safe], by simp [Cond.Holds, Expr.val, h2, h1], ?_⟩
    refine Ends.setLast ?_ (by simp [Expr.Safe]; omega) (by simp only [Expr.cost]; omega)
    exact ⟨by simp [Expr.val], hdone, hpres⟩

/-! ## 3. Descending Binary-Lifting Search (`srBinSearchBody`) -/

/-- `srBinSearch(ARR, lo, hi, tgt, POW2, K)`:
returns `1` iff `tgt` occurs in the strictly increasing slice `ARR[lo..hi)` (where `hi - lo ≤ 2^K`
and `POW2[b] = 2^b` for `b < K`), else `0`. Preserves all memory.
Locals: `0: ARR`, `1: lo`, `2: hi`, `3: tgt`, `4: POW2`, `5: K`, `6: pos`, `7: b`, `8: step`, `9: cand`. -/
def srBinSearchBody : Stmt :=
  .ite (v 1 <' v 2)
    (.set 6 (v 1) ;;
     .set 7 (v 5) ;;
     .while (k 0 <' v 7)
       (.set 7 (v 7 -' k 1) ;;
        .set 8 (M (v 4 +' v 7)) ;;
        .set 9 (v 6 +' v 8) ;;
        .ite (v 9 <' v 2)
          (.ite (v 3 <' M (v 0 +' v 9)) .skip (.set 6 (v 9)))
          .skip) ;;
     .ite (M (v 0 +' v 6) =' v 3) (.set 0 (k 1)) (.set 0 (k 0)))
    (.set 0 (k 0))

def srBinSearchSteps (K : ℕ) : ℕ := 50 * K + 60

theorem srBinSearch_meets {lim : Limits} {P : Program} {d p : ℕ}
    (hp : P[p]? = some srBinSearchBody) {μ : ℕ → ℤ} {ARR lo hi POW2 K : ℕ} {tgt : ℤ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw1 : (1 : ℤ) ≤ lim.word)
    (hlo_hi : lo ≤ hi) (hhi_sp : ARR + hi ≤ lim.space) (hpow_sp : POW2 + K ≤ lim.space)
    (hpow_w : ((2 ^ K : ℕ) : ℤ) ≤ lim.word) (hlim_lo : hi + 2 ^ K ≤ lim.space)
    (hlen : hi - lo ≤ 2 ^ K)
    (hpow : ∀ b < K, μ (POW2 + b) = ((2 ^ b : ℕ) : ℤ))
    (hsort : ∀ p₁ p₂, lo ≤ p₁ → p₁ < p₂ → p₂ < hi → μ (ARR + p₁) < μ (ARR + p₂)) :
    Meets lim P p d [(ARR : ℤ), lo, hi, tgt, POW2, K] μ (srBinSearchSteps K) fun r μ' =>
      μ' = μ ∧
      (r = 1 ↔ ∃ idx, lo ≤ idx ∧ idx < hi ∧ μ (ARR + idx) = tgt) ∧
      (r = 0 ∨ r = 1) := by
  apply Meets.of_body hp
  unfold srBinSearchBody srBinSearchSteps
  refine Ends.iteLast (fun hlt => ?_) (fun hge => ?_) (by simp [Cond.Safe, Expr.Safe])
    (by simp only [Cond.cost, Expr.cost]; omega)
  · have hlt' : lo < hi := by simp [Cond.Holds, Expr.val, frame] at hlt; omega
    refine Ends.setThen ?_ (by simp [Expr.Safe]) (by simp only [Cond.cost, Expr.cost]; omega)
    refine Ends.setThen ?_ (by simp [Expr.Safe]) (by simp only [Cond.cost, Expr.cost]; omega)
    let I (t : ℕ) (σ : State) : Prop :=
      t ≤ K ∧ σ.mem = μ ∧
      σ.loc 0 = (ARR : ℤ) ∧ σ.loc 1 = (lo : ℤ) ∧ σ.loc 2 = (hi : ℤ) ∧
      σ.loc 3 = tgt ∧ σ.loc 4 = (POW2 : ℤ) ∧ σ.loc 5 = (K : ℤ) ∧
      σ.loc 7 = ((K - t : ℕ) : ℤ) ∧
      ∃ pos : ℕ, σ.loc 6 = (pos : ℤ) ∧ lo ≤ pos ∧ pos < hi ∧
        (∀ idx, lo ≤ idx → idx < hi → μ (ARR + idx) = tgt → pos ≤ idx ∧ idx < pos + 2 ^ (K - t))
    refine Ends.next (K * (3 + 1 + 40) + (3 + 1))
      (Ends.whileConst I K 40 ?start ?round ?done (by simp [Cond.cost, Expr.cost]))
      (by simp only [Cond.cost, Expr.cost]; omega)
    case start =>
      refine ⟨Nat.zero_le _, rfl,
        by simp [Expr.val, frame], by simp [Expr.val, frame], by simp [Expr.val, frame],
        by simp [Expr.val, frame], by simp [Expr.val, frame], by simp [Expr.val, frame],
        by simp [Expr.val, frame], lo, by simp [Expr.val, frame], le_rfl, hlt',
        fun idx h1 h2 _ => ⟨h1, by simp only [Nat.sub_zero]; omega⟩⟩
    case round =>
      intro t ⟨loct, μt⟩ ht ⟨_, hmem, h0, h1, h2, h3, h4, h5, h7, pos, h6, hpos_lo, hpos_hi, hinv⟩
      dsimp only at hmem h0 h1 h2 h3 h4 h5 h6 h7
      subst μt
      have hb_lt : K - (t + 1) < K := by omega
      have hpow_step : μ (POW2 + (K - (t + 1))) = ((2 ^ (K - (t + 1)) : ℕ) : ℤ) := hpow _ hb_lt
      have hpow_le : 2 ^ (K - (t + 1)) ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) (le_of_lt hb_lt)
      have hpow_split : 2 ^ (K - t) = 2 ^ (K - (t + 1)) + 2 ^ (K - (t + 1)) := by
        have h1' : K - t = (K - (t + 1)) + 1 := by omega
        rw [h1', pow_succ]; ring
      refine ⟨by simp [Cond.Safe, Expr.Safe]; omega,
        by simp [Cond.Holds, Expr.val, h7]; omega, ?_⟩
      refine Ends.setThen ?_
        (by simp [Expr.Safe, Expr.val, Op.eval, h7, abs_le]; omega)
        (by simp only [Expr.cost]; omega)
      have h7' : (loct 7 - 1 : ℤ) = ((K - (t + 1) : ℕ) : ℤ) := by rw [h7]; omega
      refine Ends.setThen ?_
        (by simp [Expr.Safe, Expr.val, Op.eval, Limits.Addr, h4, h7', abs_le]; omega)
        (by simp only [Expr.cost]; omega)
      have hstep_nn : (0 : ℤ) ≤ (2 : ℤ) ^ (K - (t + 1)) := by positivity
      have hstep_le_w : (2 : ℤ) ^ (K - (t + 1)) ≤ ((2 ^ K : ℕ) : ℤ) := by exact_mod_cast hpow_le
      refine Ends.setThen ?_
        (by simp [Expr.Safe, Expr.val, Op.eval, h4, h6, h7', hpow_step, abs_le]; omega)
        (by simp only [Expr.cost]; omega)
      refine Ends.iteLast (fun hc_lt => ?_) (fun hc_ge => ?_)
        (by simp [Cond.Safe, Expr.Safe]) (by simp only [Cond.cost, Expr.cost]; omega)
      · have hcand_lt : pos + 2 ^ (K - (t + 1)) < hi := by
          simp [Cond.Holds, Expr.val, Op.eval, h2, h4, h6, h7', hpow_step] at hc_lt
          exact_mod_cast hc_lt
        have hcand_lt_z : (pos : ℤ) + (2 : ℤ) ^ (K - (t + 1)) < (hi : ℤ) := by exact_mod_cast hcand_lt
        have hcand_toNat : ((ARR : ℤ) + ((pos : ℤ) + (2 : ℤ) ^ (K - (t + 1)))).toNat =
            ARR + (pos + 2 ^ (K - (t + 1))) := by
          have : (ARR : ℤ) + ((pos : ℤ) + (2 : ℤ) ^ (K - (t + 1))) =
              ((ARR + (pos + 2 ^ (K - (t + 1))) : ℕ) : ℤ) := by push_cast; ring
          rw [this, Int.toNat_natCast]
        refine Ends.iteLast (fun htgt_lt => ?_) (fun htgt_ge => ?_)
          (by simp [Cond.Safe, Expr.Safe, Expr.val, Op.eval, Limits.Addr, h0, h4, h6, h7', hpow_step, abs_le]; omega)
          (by simp only [Cond.cost, Expr.cost]; omega)
        · have htgt_lt' : tgt < μ (ARR + (pos + 2 ^ (K - (t + 1)))) := by
            simp [Cond.Holds, Expr.val, Op.eval, h0, h3, h4, h6, h7', hpow_step, hcand_toNat] at htgt_lt
            exact htgt_lt
          refine Ends.skip ?_
          refine ⟨by omega, rfl, by simp [h0], by simp [h1], by simp [h2], by simp [h3],
            by simp [h4], by simp [h5], by simp [Expr.val, Op.eval, h7'], pos, by simp [h6],
            hpos_lo, hpos_hi, fun idx hidx1 hidx2 hidx_eq => ?_⟩
          obtain ⟨hge_p, _⟩ := hinv idx hidx1 hidx2 hidx_eq
          refine ⟨hge_p, ?_⟩
          by_contra hnot
          have hge_c : pos + 2 ^ (K - (t + 1)) ≤ idx := by omega
          rcases Nat.eq_or_lt_of_le hge_c with rfl | hlt_c
          · omega
          · have := hsort (pos + 2 ^ (K - (t + 1))) idx (by omega) hlt_c hidx2; omega
        · have htgt_ge' : μ (ARR + (pos + 2 ^ (K - (t + 1)))) ≤ tgt := by
            simp [Cond.Holds, Expr.val, Op.eval, h0, h3, h4, h6, h7', hpow_step, hcand_toNat] at htgt_ge
            exact htgt_ge
          refine Ends.setLast ?_ (by simp [Expr.Safe]) (by simp only [Cond.cost, Expr.cost]; omega)
          refine ⟨by omega, rfl, by simp [h0], by simp [h1], by simp [h2], by simp [h3],
            by simp [h4], by simp [h5], by simp [Expr.val, Op.eval, h7'],
            pos + 2 ^ (K - (t + 1)),
            by simp [Expr.val, Op.eval, h4, h6, h7', hpow_step],
            Nat.le_add_right_of_le hpos_lo, hcand_lt, fun idx hidx1 hidx2 hidx_eq => ?_⟩
          obtain ⟨_, hlt_p⟩ := hinv idx hidx1 hidx2 hidx_eq
          refine ⟨?_, by omega⟩
          by_contra hnot
          have hlt_c : idx < pos + 2 ^ (K - (t + 1)) := by omega
          have := hsort idx (pos + 2 ^ (K - (t + 1))) hidx1 hlt_c hcand_lt; omega
      · have hcand_ge : hi ≤ pos + 2 ^ (K - (t + 1)) := by
          simp [Cond.Holds, Expr.val, Op.eval, h2, h4, h6, h7', hpow_step] at hc_ge
          exact_mod_cast hc_ge
        refine Ends.skip ?_
        refine ⟨by omega, rfl, by simp [h0], by simp [h1], by simp [h2], by simp [h3],
          by simp [h4], by simp [h5], by simp [Expr.val, Op.eval, h7'], pos, by simp [h6],
          hpos_lo, hpos_hi, fun idx hidx1 hidx2 hidx_eq => ?_⟩
        obtain ⟨hge_p, _⟩ := hinv idx hidx1 hidx2 hidx_eq
        exact ⟨hge_p, by omega⟩
    case done =>
      intro ⟨locf, μf⟩ ⟨_, hmem, h0, _, _, h3, _, _, h7, pos, h6, hpos_lo, hpos_hi, hinv⟩
      dsimp only at hmem h0 h3 h6 h7
      subst μf
      have h7_zero : locf 7 = 0 := by simpa using h7
      refine ⟨by simp [Cond.Safe, Expr.Safe]; omega,
        by simp [Cond.Holds, Expr.val, h7_zero], ?_⟩
      refine Ends.iteLast (fun heq => ?_) (fun hne => ?_)
        (by simp [Cond.Safe, Expr.Safe, Expr.val, Op.eval, Limits.Addr, h0, h6, abs_le]; omega)
        (by simp only [Cond.cost, Expr.cost]; omega)
      · have heq' : μ (ARR + pos) = tgt := by
          simpa [Cond.Holds, Expr.val, Op.eval, h0, h3, h6] using heq
        refine Ends.setLast ?_ (by simp [Expr.Safe]; omega) (by simp only [Cond.cost, Expr.cost]; omega)
        exact ⟨rfl, ⟨fun _ => ⟨pos, hpos_lo, hpos_hi, heq'⟩, fun _ => by simp [Expr.val]⟩,
          Or.inr (by simp [Expr.val])⟩
      · have hne' : μ (ARR + pos) ≠ tgt := by
          simpa [Cond.Holds, Expr.val, Op.eval, h0, h3, h6] using hne
        refine Ends.setLast ?_ (by simp [Expr.Safe]; omega) (by simp only [Cond.cost, Expr.cost]; omega)
        refine ⟨rfl, ⟨fun h => by simp [Expr.val] at h, fun ⟨idx, h1, h2, h3'⟩ => ?_⟩,
          Or.inl (by simp [Expr.val])⟩
        obtain ⟨ha, hb⟩ := hinv idx h1 h2 h3'
        have hidx : idx = pos := by simp at hb; omega
        subst hidx; exact absurd h3' hne'
  · have heq : lo = hi := by simp [Cond.Holds, Expr.val, frame] at hge; omega
    refine Ends.setLast ?_ (by simp [Expr.Safe]; omega) (by simp only [Cond.cost, Expr.cost]; omega)
    exact ⟨rfl, ⟨fun h => by simp [Expr.val] at h, fun ⟨idx, h1, h2, _⟩ => by omega⟩,
      Or.inl (by simp [Expr.val])⟩

/-! ## 4. In-Place Solution Swap (`srSwapSolsInPlaceBody`) -/







/-! ## 5. Direct Dictionary Solution-List Helpers -/

/-- Solutions emitted for a fixed `(v, i, d)` across `j < jMax`. -/
def srDictJSols {numR numI numJ w : ℕ} (inst : SrListInst numR numI numJ w)
    (v : Fin numR) (i : Fin numI) (d : ZMod (2 ^ w)) (jMax : ℕ) :
    List (SrSol numR numI numJ w) :=
  ((List.range jMax).filterMap fun j =>
    if hj : j < numJ then
      let jF : Fin numJ := ⟨j, hj⟩
      let l := inst.T i jF - d
      if l ∈ inst.L v jF then some ⟨v, i, d, jF, l⟩ else none
    else none)

lemma srDictJSols_succ {numR numI numJ w : ℕ} (inst : SrListInst numR numI numJ w)
    (v : Fin numR) (i : Fin numI) (d : ZMod (2 ^ w)) {j : ℕ} (hj : j < numJ) :
    srDictJSols inst v i d (j + 1) =
      srDictJSols inst v i d j ++
        if inst.T i ⟨j, hj⟩ - d ∈ inst.L v ⟨j, hj⟩ then
          [⟨v, i, d, ⟨j, hj⟩, inst.T i ⟨j, hj⟩ - d⟩]
        else [] := by
  unfold srDictJSols
  rw [List.range_succ, List.filterMap_append]
  simp only [List.filterMap_cons, List.filterMap_nil, hj, ↓reduceDIte]
  split_ifs <;> simp

lemma srDictJSols_length_le {numR numI numJ w : ℕ} (inst : SrListInst numR numI numJ w)
    (v : Fin numR) (i : Fin numI) (d : ZMod (2 ^ w)) (jMax : ℕ) :
    (srDictJSols inst v i d jMax).length ≤ jMax := by
  unfold srDictJSols
  exact le_trans (List.length_filterMap_le _ _) (by simp)

lemma srDictJSols_mem_iff {numR numI numJ w : ℕ} (inst : SrListInst numR numI numJ w)
    (v : Fin numR) (i : Fin numI) (d : ZMod (2 ^ w)) (s : SrSol numR numI numJ w) :
    s ∈ srDictJSols inst v i d numJ ↔
      s.v = v ∧ s.i = i ∧ s.d = d ∧ s.l ∈ inst.L v s.j ∧ s.d + s.l = inst.T i s.j := by
  unfold srDictJSols
  simp only [List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨j, hj, hsome⟩
    simp only [hj, ↓reduceDIte] at hsome
    by_cases hl : inst.T i ⟨j, hj⟩ - d ∈ inst.L v ⟨j, hj⟩
    · simp only [hl, ↓reduceIte, Option.some.injEq] at hsome
      subst hsome
      exact ⟨rfl, rfl, rfl, hl, by ring⟩
    · simp [hl] at hsome
  · rintro ⟨rfl, rfl, rfl, hl, hsum⟩
    have hl_eq : s.l = inst.T s.i s.j - s.d := eq_sub_of_add_eq' hsum
    refine ⟨s.j.val, s.j.isLt, ?_⟩
    simp only [s.j.isLt, ↓reduceDIte, Fin.eta, hl_eq ▸ hl, ↓reduceIte, Option.some.injEq]
    cases s; simp only [SrSol.mk.injEq, true_and]; exact hl_eq.symm

lemma srDictJSols_nodup {numR numI numJ w : ℕ} (inst : SrListInst numR numI numJ w)
    (v : Fin numR) (i : Fin numI) (d : ZMod (2 ^ w)) (jMax : ℕ) :
    (srDictJSols inst v i d jMax).Nodup := by
  induction jMax with
  | zero => simp [srDictJSols]
  | succ j ih =>
    by_cases hj : j < numJ
    · rw [srDictJSols_succ inst v i d hj]
      split_ifs with hl
      · rw [List.nodup_append]
        refine ⟨ih, List.nodup_singleton _, fun a ha b hb heq => ?_⟩
        simp only [List.mem_singleton] at hb; subst hb; subst heq
        unfold srDictJSols at ha
        rcases List.mem_filterMap.mp ha with ⟨j', hj', hs⟩
        have hj'_lt_j : j' < j := List.mem_range.mp hj'
        have hj'_lt : j' < numJ := by omega
        simp only [hj'_lt, ↓reduceDIte] at hs
        split_ifs at hs with hl'
        injection hs with hsol
        have hj_eq : j' = j := by
          simpa using congrArg (fun x : SrSol numR numI numJ w => x.j.val) hsol
        omega
      · simpa using ih
    · unfold srDictJSols at ih ⊢
      rw [List.range_succ, List.filterMap_append]
      simp [hj, ih]

/-- Helper: memory update of 5 consecutive words at `base + 5 * k` extends `Seg` by `srSolWords s`. -/
lemma sr_seg_append_sol {numR numI numJ w : ℕ} {μ : ℕ → ℤ} {base : ℕ}
    {acc : List (SrSol numR numI numJ w)} {s : SrSol numR numI numJ w}
    (hseg : Seg μ base (acc.flatMap srSolWords)) :
    let k := acc.length
    let μ' :=
      Function.update
        (Function.update
          (Function.update
            (Function.update
              (Function.update μ (base + 5 * k) (s.v.val : ℤ))
              (base + 5 * k + 1) (s.i.val : ℤ))
            (base + 5 * k + 2) (s.d.val : ℤ))
          (base + 5 * k + 3) (s.j.val : ℤ))
        (base + 5 * k + 4) (s.l.val : ℤ)
    Seg μ' base ((acc ++ [s]).flatMap srSolWords) := by
  intro k μ'
  rw [List.flatMap_append, List.flatMap_singleton]
  intro t ht
  have hlen : (acc.flatMap srSolWords).length = 5 * k := srSolWords_flatMap_length acc
  by_cases hlt : t < 5 * k
  · rw [List.getElem_append_left (by omega)]
    have hmem : μ' (base + t) = μ (base + t) := by
      dsimp only [μ']
      repeat rw [Function.update_of_ne (by omega)]
    rw [hmem]; exact hseg t (by omega)
  · rw [List.getElem_append_right (by omega)]
    have hrem : t - (acc.flatMap srSolWords).length < 5 := by
      rw [List.length_append, srSolWords_length] at ht; omega
    have hr_eq : t - (acc.flatMap srSolWords).length = t - 5 * k := by omega
    simp only [hr_eq]
    have ht_cases : t - 5 * k = 0 ∨ t - 5 * k = 1 ∨ t - 5 * k = 2 ∨ t - 5 * k = 3 ∨ t - 5 * k = 4 := by
      omega
    rcases ht_cases with h | h | h | h | h
    · have ht0 : base + t = base + 5 * k := by omega
      rw [ht0]; simp only [h, srSolWords, List.getElem_cons_zero]
      dsimp only [μ']; repeat rw [Function.update_of_ne (by omega)]; simp
    · have ht1 : base + t = base + 5 * k + 1 := by omega
      rw [ht1]; simp only [h, srSolWords, List.getElem_cons_succ, List.getElem_cons_zero]
      dsimp only [μ']; repeat rw [Function.update_of_ne (by omega)]; simp
    · have ht2 : base + t = base + 5 * k + 2 := by omega
      rw [ht2]; simp only [h, srSolWords, List.getElem_cons_succ, List.getElem_cons_zero]
      dsimp only [μ']; repeat rw [Function.update_of_ne (by omega)]; simp
    · have ht3 : base + t = base + 5 * k + 3 := by omega
      rw [ht3]; simp only [h, srSolWords, List.getElem_cons_succ, List.getElem_cons_zero]
      dsimp only [μ']; rw [Function.update_of_ne (by omega), Function.update_self]
    · have ht4 : base + t = base + 5 * k + 4 := by omega
      rw [ht4]; simp only [h, srSolWords, List.getElem_cons_succ, List.getElem_cons_zero]
      dsimp only [μ']; rw [Function.update_self]

def srDictRowSols {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) (v : Fin numR) (pStart len : ℕ) :
    List (SrSol numR numI numJ w) :=
  (List.range len).flatMap fun k => srDictJSols inst v (csr.eI (pStart + k)) (csr.eD (pStart + k)) numJ

def srDictAllSols {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) (vMax : ℕ) : List (SrSol numR numI numJ w) :=
  (List.range vMax).flatMap fun v =>
    if hv : v < numR then
      srDictRowSols csr ⟨v, hv⟩ (csr.eOff v) (csr.eOff (v + 1) - csr.eOff v)
    else []

lemma srDictRowSols_length_le {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w}
    {μ : ℕ → ℤ} (csr : SrListCsr inst μ) (v : Fin numR) (pStart len : ℕ) :
    (srDictRowSols csr v pStart len).length ≤ len * numJ := by
  induction len with
  | zero => simp [srDictRowSols]
  | succ k ih =>
    unfold srDictRowSols at ih ⊢
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append]
    have h1 := srDictJSols_length_le inst v (csr.eI (pStart + k)) (csr.eD (pStart + k)) numJ
    rw [Nat.succ_mul]; omega

lemma srDictAllSols_length_le {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w}
    {μ : ℕ → ℤ} (csr : SrListCsr inst μ) (vMax : ℕ) (hvMax : vMax ≤ numR) :
    (srDictAllSols csr vMax).length ≤ vMax * inst.capA * numJ := by
  induction vMax with
  | zero => simp [srDictAllSols]
  | succ v ih =>
    unfold srDictAllSols at ih ⊢
    have hv_lt : v < numR := hvMax
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append]
    simp only [hv_lt, ↓reduceDIte]
    have hih := ih (Nat.le_of_succ_le hvMax)
    have hrow := srDictRowSols_length_le csr ⟨v, hvMax⟩ (csr.eOff v) (csr.eOff (v + 1) - csr.eOff v)
    have hcap := csr.row_eLen_le ⟨v, hvMax⟩
    dsimp only at hcap
    have hmul : (csr.eOff (v + 1) - csr.eOff v) * numJ ≤ inst.capA * numJ :=
      Nat.mul_le_mul_right numJ hcap
    have hsucc : (v + 1) * inst.capA * numJ = v * inst.capA * numJ + inst.capA * numJ := by ring
    omega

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
# Shared-Rows Direct Dictionary Solver: Light-RAM Native Procedures

1. **`srDirectDictBody` / `srDirectDict_ends`**:
   Emits the exact duplicate-free solution set `srListSols inst` into `SOLS_OUT` (5 words per
   solution) in `O(numR * capA * numJ * (w + 1) + numR + w + 1)` steps (saving `G` against `F`).
2. **`srDirectDictSwappedBody` / `srDirectDictSwapped_ends`**:
   Runs `srDirectDictBody` on `SrListCsr inst.swap` and swaps `(i, d) ↔ (j, l)` in-place in
   `SOLS_OUT`, emitting exact `srListSols inst` in `O(numR * capB * numI * (w + 1) + numR + w + 1)`
   steps (saving `X` against `F`).
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Light

/-! ## 1. Direct Dictionary Procedures & Solution Lists -/

/-- Inner `j`-loop of `srDirectDictBody`: probes `L(v, j)` for `T[i, j] - d (mod Q)` for all
`j < numJ`, appending `[v, i, d, j, tgt]` at `SOLS_OUT + 5 * cnt`.
Locals: `0: numR`, `1: numJ`, `2: Q`, `3: K`, `4: T_TAB`, `5: E_OFF`, `6: E_I`, `7: E_D`,
`8: L_OFF`, `9: L_VAL`, `10: POW2`, `11: SOLS_OUT`, `12: cnt`, `13: v`, `14: p`, `15: pEnd`,
`16: i`, `17: d`, `18: j`, `19: tVal`, `20: tgt`, `21: lIdx`, `22: lLo`, `23: lHi`, `24: found`, `25: outPos`. -/
def srDictJLoop (iBin : ℕ) : Stmt :=
  .set 18 (k 0) ;;
  .while (v 18 <' v 1)
    (.set 19 (M (v 4 +' v 16 *' v 1 +' v 18)) ;;
     .ite (v 19 <' v 17)
       (.set 20 (v 19 +' v 2 -' v 17))
       (.set 20 (v 19 -' v 17)) ;;
     .set 21 (v 13 *' v 1 +' v 18) ;;
     .set 22 (M (v 8 +' v 21)) ;;
     .set 23 (M (v 8 +' v 21 +' k 1)) ;;
     .call iBin [v 9, v 22, v 23, v 20, v 10, v 3] 24 ;;
     .ite (v 24 =' k 1)
       (.set 25 (v 11 +' k 5 *' v 12) ;;
        .store (v 25) (v 13) ;;
        .store (v 25 +' k 1) (v 16) ;;
        .store (v 25 +' k 2) (v 17) ;;
        .store (v 25 +' k 3) (v 18) ;;
        .store (v 25 +' k 4) (v 20) ;;
        .set 12 (v 12 +' k 1))
       .skip ;;
     .set 18 (v 18 +' k 1))

/-- **Direct Dictionary Solver (`srDirectDictBody`)**:
emits the exact solution list `srListSols inst` into `SOLS_OUT` (5 words per solution) and
returns `cnt = (srListSols inst).card` in `v 0`.
Args (`0..11`): `numR, numJ, Q, K, T_TAB, E_OFF, E_I, E_D, L_OFF, L_VAL, POW2, SOLS_OUT`. -/
def srDirectDictBody (iPow2 iBin : ℕ) : Stmt :=
  .call iPow2 [v 10, v 3] 12 ;;
  .set 12 (k 0) ;;
  .set 13 (k 0) ;;
  .while (v 13 <' v 0)
    (.set 14 (M (v 5 +' v 13)) ;;
     .set 15 (M (v 5 +' v 13 +' k 1)) ;;
     .while (v 14 <' v 15)
       (.set 16 (M (v 6 +' v 14)) ;;
        .set 17 (M (v 7 +' v 14)) ;;
        srDictJLoop iBin ;;
        .set 14 (v 14 +' k 1)) ;;
     .set 13 (v 13 +' k 1)) ;;
  .set 0 (v 12)

/-- Step budget for `srDirectDictBody`: `O(numR * capA * numJ * (w + 1) + numR + w + 1)`. -/
def srDirectDictSteps (numR capA numJ w : ℕ) : ℕ :=
  srPow2Steps (w + 1) + numR * (capA * (numJ * (srBinSearchSteps (w + 1) + 120) + 50) + 40) + 60



/-! ## 2. Inner `j`-Loop Verification -/

set_option maxHeartbeats 1200000 in
private theorem srDictJLoop_ends {lim : Limits} {P : Program} {dp iBin numR numI numJ w : ℕ}
    {inst : SrListInst numR numI numJ w} {μ0 μ : ℕ → ℤ} {loc : ℕ → ℤ}
    {csr : SrListCsr inst μ0} {POW2 SOLS_OUT : ℕ}
    {vF : Fin numR} {iF : Fin numI} {dVal : ZMod (2 ^ w)}
    {acc : List (SrSol numR numI numJ w)}
    (hBin : P[iBin]? = some srBinSearchBody) (hdp : dp < lim.depth)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw5 : (5 : ℤ) ≤ lim.word)
    (hpow_w : ((2 ^ (w + 1) : ℕ) : ℤ) ≤ lim.word)
    (hT_sp : csr.T_TAB + numI * numJ ≤ lim.space) (hL_off_sp : csr.L_OFF + numR * numJ + 1 ≤ lim.space)
    (hL_val_sp : csr.L_VAL + csr.lOff (numR * numJ) + 2 ^ (w + 1) ≤ lim.space)
    (hpow_sp : POW2 + (w + 1) ≤ lim.space) (hout_sp : SOLS_OUT + 5 * (acc.length + numJ) ≤ lim.space)
    (hdisj_T : ∀ a, csr.T_TAB ≤ a → a < csr.T_TAB + numI * numJ →
      a < SOLS_OUT ∨ SOLS_OUT + 5 * (acc.length + numJ) ≤ a)
    (hdisj_Lo : ∀ a, csr.L_OFF ≤ a → a < csr.L_OFF + numR * numJ + 1 →
      a < SOLS_OUT ∨ SOLS_OUT + 5 * (acc.length + numJ) ≤ a)
    (hdisj_Lv : ∀ a, csr.L_VAL ≤ a → a < csr.L_VAL + csr.lOff (numR * numJ) →
      a < SOLS_OUT ∨ SOLS_OUT + 5 * (acc.length + numJ) ≤ a)
    (hdisj_P : ∀ a, POW2 ≤ a → a < POW2 + (w + 1) →
      a < SOLS_OUT ∨ SOLS_OUT + 5 * (acc.length + numJ) ≤ a)
    (hT_mem : ∀ (i : Fin numI) (j : Fin numJ), μ (csr.T_TAB + i.val * numJ + j.val) = μ0 (csr.T_TAB + i.val * numJ + j.val))
    (hLo_mem : ∀ idx ≤ numR * numJ, μ (csr.L_OFF + idx) = μ0 (csr.L_OFF + idx))
    (hLv_mem : ∀ p < csr.lOff (numR * numJ), μ (csr.L_VAL + p) = μ0 (csr.L_VAL + p))
    (hpow : ∀ b < w + 1, μ (POW2 + b) = ((2 ^ b : ℕ) : ℤ))
    (hseg : Seg μ SOLS_OUT (acc.flatMap srSolWords))
    (hloc1 : loc 1 = (numJ : ℤ)) (hloc2 : loc 2 = ((2 ^ w : ℕ) : ℤ))
    (hloc3 : loc 3 = ((w + 1 : ℕ) : ℤ)) (hloc4 : loc 4 = (csr.T_TAB : ℤ))
    (hloc8 : loc 8 = (csr.L_OFF : ℤ)) (hloc9 : loc 9 = (csr.L_VAL : ℤ))
    (hloc10 : loc 10 = (POW2 : ℤ)) (hloc11 : loc 11 = (SOLS_OUT : ℤ))
    (hloc12 : loc 12 = (acc.length : ℤ)) (hloc13 : loc 13 = (vF.val : ℤ))
    (hloc16 : loc 16 = (iF.val : ℤ)) (hloc17 : loc 17 = (dVal.val : ℤ)) :
    Ends lim P dp (srDictJLoop iBin) ⟨loc, μ⟩ (numJ * (srBinSearchSteps (w + 1) + 110) + 20)
      fun σ =>
        let sols := srDictJSols inst vF iF dVal numJ
        (∀ r < 18, r ≠ 12 → σ.loc r = loc r) ∧
        σ.loc 12 = ((acc.length + sols.length : ℕ) : ℤ) ∧
        Seg σ.mem SOLS_OUT ((acc ++ sols).flatMap srSolWords) ∧
        (∀ a, a < SOLS_OUT + 5 * acc.length ∨ SOLS_OUT + 5 * (acc.length + sols.length) ≤ a →
          σ.mem a = μ a) := by
  unfold srDictJLoop
  have hQ_le : 2 * 2 ^ w = 2 ^ (w + 1) := by rw [pow_succ]; ring
  have hw1 : (1 : ℤ) ≤ lim.word := by omega
  refine sr_setToThen (0 : ℤ) ?_ (by simp [Expr.Safe, Expr.val]; omega) (by simp only [Expr.cost]; omega)
  let I (j : ℕ) (σ : State) : Prop :=
    let cur := srDictJSols inst vF iF dVal j
    j ≤ numJ ∧
    (∀ r < 18, r ≠ 12 → σ.loc r = loc r) ∧
    σ.loc 12 = ((acc.length + cur.length : ℕ) : ℤ) ∧
    σ.loc 18 = (j : ℤ) ∧
    Seg σ.mem SOLS_OUT ((acc ++ cur).flatMap srSolWords) ∧
    (∀ a, a < SOLS_OUT + 5 * acc.length ∨ SOLS_OUT + 5 * (acc.length + cur.length) ≤ a →
      σ.mem a = μ a)
  refine (Ends.whileConst (Q := I numJ) I numJ (srBinSearchSteps (w + 1) + 100) ?start ?round ?done
    (by
      have h1 : numJ * ((v 18 <' v 1).cost + 1 + (srBinSearchSteps (w + 1) + 100)) ≤
          numJ * (srBinSearchSteps (w + 1) + 110) :=
        Nat.mul_le_mul_left numJ (by simp [Cond.cost, Expr.cost]; omega)
      simp only [Cond.cost, Expr.cost] at h1 ⊢; omega)).mono le_rfl ?_
  case start =>
    refine ⟨Nat.zero_le _, fun r hr h12 => by simp [Function.update_of_ne (by omega : r ≠ 18)],
      by simp [srDictJSols, hloc12], by simp, by simpa [srDictJSols] using hseg,
      fun _ _ => rfl⟩
  case round =>
    intro j ⟨locj, μj⟩ hj ⟨_, hloc_eq, h12j, h18j, hsegj, hpresj⟩
    dsimp only at hloc_eq h12j h18j hsegj hpresj
    set cur := srDictJSols inst vF iF dVal j
    have hcur_le : cur.length ≤ j := srDictJSols_length_le inst vF iF dVal j
    let jF : Fin numJ := ⟨j, hj⟩
    have h1j : locj 1 = (numJ : ℤ) := by rw [hloc_eq 1 (by omega) (by omega), hloc1]
    have h2j : locj 2 = ((2 ^ w : ℕ) : ℤ) := by rw [hloc_eq 2 (by omega) (by omega), hloc2]
    have h3j : locj 3 = ((w + 1 : ℕ) : ℤ) := by rw [hloc_eq 3 (by omega) (by omega), hloc3]
    have h4j : locj 4 = (csr.T_TAB : ℤ) := by rw [hloc_eq 4 (by omega) (by omega), hloc4]
    have h8j : locj 8 = (csr.L_OFF : ℤ) := by rw [hloc_eq 8 (by omega) (by omega), hloc8]
    have h9j : locj 9 = (csr.L_VAL : ℤ) := by rw [hloc_eq 9 (by omega) (by omega), hloc9]
    have h10j : locj 10 = (POW2 : ℤ) := by rw [hloc_eq 10 (by omega) (by omega), hloc10]
    have h11j : locj 11 = (SOLS_OUT : ℤ) := by rw [hloc_eq 11 (by omega) (by omega), hloc11]
    have h13j : locj 13 = (vF.val : ℤ) := by rw [hloc_eq 13 (by omega) (by omega), hloc13]
    have h16j : locj 16 = (iF.val : ℤ) := by rw [hloc_eq 16 (by omega) (by omega), hloc16]
    have h17j : locj 17 = (dVal.val : ℤ) := by rw [hloc_eq 17 (by omega) (by omega), hloc17]
    have hi_mul_j : iF.val * numJ + j < numI * numJ := by
      have : (iF.val + 1) * numJ ≤ numI * numJ := Nat.mul_le_mul_right numJ iF.isLt
      rw [Nat.succ_mul] at this; omega
    have hv_mul_j : vF.val * numJ + j < numR * numJ := by
      have : (vF.val + 1) * numJ ≤ numR * numJ := Nat.mul_le_mul_right numJ vF.isLt
      rw [Nat.succ_mul] at this; omega
    have hT_val : μj (csr.T_TAB + iF.val * numJ + j) = ((inst.T iF jF).val : ℤ) := by
      have hdis := hdisj_T (csr.T_TAB + iF.val * numJ + j) (by omega) (by omega)
      rw [hpresj _ (by omega), hT_mem iF jF, csr.hT iF jF]
    have hLo_val : μj (csr.L_OFF + (vF.val * numJ + j)) = (csr.lOff (vF.val * numJ + j) : ℤ) := by
      have hdis := hdisj_Lo (csr.L_OFF + (vF.val * numJ + j)) (by omega) (by omega)
      rw [hpresj _ (by omega), hLo_mem _ (by omega), csr.hlOff_mem _ (by omega)]
    have hHi_val : μj (csr.L_OFF + (vF.val * numJ + j) + 1) = (csr.lOff (vF.val * numJ + j + 1) : ℤ) := by
      have hdis := hdisj_Lo (csr.L_OFF + (vF.val * numJ + j) + 1) (by omega) (by omega)
      rw [hpresj _ (by omega), show csr.L_OFF + (vF.val * numJ + j) + 1 = csr.L_OFF + (vF.val * numJ + j + 1) by omega,
        hLo_mem _ (by omega), csr.hlOff_mem _ (by omega)]
    have hlo_le_hi : csr.lOff (vF.val * numJ + j) ≤ csr.lOff (vF.val * numJ + j + 1) :=
      csr.hlOff_mono _ hv_mul_j
    have hhi_le_tot : csr.lOff (vF.val * numJ + j + 1) ≤ csr.lOff (numR * numJ) :=
      csr.lOff_mono_le (by omega) le_rfl
    set tN : ℕ := (inst.T iF jF).val
    set dN : ℕ := dVal.val
    have hT_lt : tN < 2 ^ w := ZMod.val_lt _
    have hd_lt : dN < 2 ^ w := ZMod.val_lt _
    have hT_toNat : ((csr.T_TAB : ℤ) + (iF.val : ℤ) * (numJ : ℤ) + (j : ℤ)).toNat =
        csr.T_TAB + iF.val * numJ + j := by
      have : (csr.T_TAB : ℤ) + (iF.val : ℤ) * (numJ : ℤ) + (j : ℤ) =
          ((csr.T_TAB + iF.val * numJ + j : ℕ) : ℤ) := by push_cast; ring
      rw [this, Int.toNat_natCast]
    have hi_mul_z : (iF.val : ℤ) * (numJ : ℤ) ≤ ((numI * numJ : ℕ) : ℤ) := by
      exact_mod_cast Nat.mul_le_mul_right numJ (le_of_lt iF.isLt)
    have hv_mul_z : (vF.val : ℤ) * (numJ : ℤ) ≤ ((numR * numJ : ℕ) : ℤ) := by
      exact_mod_cast Nat.mul_le_mul_right numJ (le_of_lt vF.isLt)
    refine ⟨by simp [Cond.Safe, Expr.Safe], by simp [Cond.Holds, Expr.val, h18j, h1j]; omega, ?_⟩
    -- 1. set 19 := M (T_TAB + i * numJ + j)
    refine sr_setToThen (tN : ℤ) ?_
      (by simp [Expr.Safe, Expr.val, Op.eval, Limits.Addr, h4j, h16j, h1j, h18j, hT_toNat, hT_val, tN, abs_le]; omega)
      (by simp only [Expr.cost]; omega)
    set l1 := Function.update locj 19 (tN : ℤ)
    -- 2. compute tgt = (T - d) mod Q into loc 20
    have hl_val_eq : ((inst.T iF jF - dVal).val : ℤ) =
        if tN < dN then (tN : ℤ) + ((2 ^ w : ℕ) : ℤ) - (dN : ℤ)
        else (tN : ℤ) - (dN : ℤ) := by
      rw [srZModSubVal]; dsimp only [tN, dN]; split_ifs <;> omega
    have hQ_nn : (0 : ℤ) ≤ (2 : ℤ) ^ w := by positivity
    have hQ_le_w : (2 : ℤ) ^ w + (2 : ℤ) ^ w ≤ lim.word := by
      have : (2 : ℤ) ^ w + (2 : ℤ) ^ w = ((2 ^ (w + 1) : ℕ) : ℤ) := by rw [pow_succ]; push_cast; ring
      omega
    have hT_lt_z : (tN : ℤ) < (2 : ℤ) ^ w := by exact_mod_cast hT_lt
    have hd_lt_z : (dN : ℤ) < (2 : ℤ) ^ w := by exact_mod_cast hd_lt
    have h17j' : locj 17 = (dN : ℤ) := h17j
    let tgtPost (σ' : State) : Prop :=
      σ'.mem = μj ∧ σ'.loc = Function.update l1 20 ((inst.T iF jF - dVal).val : ℤ)
    refine Ends.pieceThen (T₁ := 12) (R := tgtPost) ?_ ?_ (by simp only [Expr.cost]; omega)
    · refine Ends.iteLast (fun hlt => ?_) (fun hge => ?_)
        (by simp [Cond.Safe, Expr.Safe]) (by simp only [Cond.cost, Expr.cost]; omega)
      · have hlt' : tN < dN := by
          simp [l1, Cond.Holds, Expr.val, h17j'] at hlt; omega
        refine Ends.setLast ?_
          (by simp [l1, Expr.Safe, Expr.val, Op.eval, h2j, h17j', abs_le]; omega)
          (by simp only [Cond.cost, Expr.cost]; omega)
        refine ⟨rfl, ?_⟩
        simp [l1, Expr.val, Op.eval, h2j, h17j', hl_val_eq, hlt']
      · have hge' : ¬ (tN < dN) := by
          simp [l1, Cond.Holds, Expr.val, h17j'] at hge; omega
        refine Ends.setLast ?_
          (by simp [l1, Expr.Safe, Expr.val, Op.eval, h17j', abs_le]; omega)
          (by simp only [Cond.cost, Expr.cost]; omega)
        refine ⟨rfl, ?_⟩
        simp [l1, Expr.val, Op.eval, h17j', hl_val_eq, hge']
    · rintro ⟨loca, μa⟩ ⟨hμa, hloca⟩
      dsimp only at hμa hloca; subst μa; subst loca
      set l2 := Function.update l1 20 ((inst.T iF jF - dVal).val : ℤ)
      -- 3. set 21 := v * numJ + j, set 22 := M (L_OFF + lIdx), set 23 := M (L_OFF + lIdx + 1)
      have hv_j_eq : (vF.val : ℤ) * (numJ : ℤ) + (j : ℤ) = ((vF.val * numJ + j : ℕ) : ℤ) := by
        push_cast; ring
      refine sr_setToThen ((vF.val * numJ + j : ℕ) : ℤ) ?_
        ⟨by simp [l2, l1, Expr.Safe, Expr.val, Op.eval, h13j, h1j, h18j, abs_le]; omega,
         by simp [l2, l1, Expr.val, Op.eval, h13j, h1j, h18j]⟩ (by simp only [Expr.cost]; omega)
      set l3 := Function.update l2 21 ((vF.val * numJ + j : ℕ) : ℤ)
      have hLo_toNat : ((csr.L_OFF : ℤ) + ((vF.val : ℤ) * (numJ : ℤ) + (j : ℤ))).toNat =
          csr.L_OFF + (vF.val * numJ + j) := by rw [hv_j_eq]; omega
      have hHi_toNat : ((csr.L_OFF : ℤ) + ((vF.val : ℤ) * (numJ : ℤ) + (j : ℤ)) + 1).toNat =
          csr.L_OFF + (vF.val * numJ + j) + 1 := by rw [hv_j_eq]; omega
      refine sr_setToThen (csr.lOff (vF.val * numJ + j) : ℤ) ?_
        (by simp [l3, l2, l1, Expr.Safe, Expr.val, Op.eval, Limits.Addr, h8j, hLo_toNat, hLo_val, abs_le]; omega)
        (by simp only [Expr.cost]; omega)
      set l4 := Function.update l3 22 (csr.lOff (vF.val * numJ + j) : ℤ)
      refine sr_setToThen (csr.lOff (vF.val * numJ + j + 1) : ℤ) ?_
        (by simp [l4, l3, l2, l1, Expr.Safe, Expr.val, Op.eval, Limits.Addr, h8j, hHi_toNat, hHi_val, abs_le]; omega)
        (by simp only [Expr.cost]; omega)
      set l5 := Function.update l4 23 (csr.lOff (vF.val * numJ + j + 1) : ℤ)
      -- 4. call iBin
      have hcall : Meets lim P iBin (dp + 1)
          [(csr.L_VAL : ℤ), csr.lOff (vF.val * numJ + j), csr.lOff (vF.val * numJ + j + 1),
           ((inst.T iF jF - dVal).val : ℤ), POW2, w + 1]
          μj (srBinSearchSteps (w + 1)) fun r μ' =>
            μ' = μj ∧
            (r = 1 ↔ ∃ idx, csr.lOff (vF.val * numJ + j) ≤ idx ∧
              idx < csr.lOff (vF.val * numJ + j + 1) ∧
              μj (csr.L_VAL + idx) = ((inst.T iF jF - dVal).val : ℤ)) ∧
            (r = 0 ∨ r = 1) := by
        have h2w : 2 ^ (w + 1) = 2 * 2 ^ w := by rw [pow_succ]; ring
        refine srBinSearch_meets hBin hsw hw1 hlo_le_hi (by clear * - hL_val_sp hhi_le_tot h2w; omega)
          hpow_sp hpow_w (by clear * - hL_val_sp hhi_le_tot h2w; rw [h2w]; omega)
          (le_trans (csr.hl_len vF jF) (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ w)))
          (fun b hb => by
            have hdis := hdisj_P (POW2 + b) (Nat.le_add_right POW2 b) (Nat.add_lt_add_left hb POW2)
            rw [hpresj _ (by clear * - hdis hcur_le hj; omega)]; exact hpow b hb)
          (fun p₁ p₂ h1 h2 h3 => by
            have hd1 := hdisj_Lv (csr.L_VAL + p₁) (Nat.le_add_right _ _) (by clear * - h2 h3 hhi_le_tot; omega)
            have hd2 := hdisj_Lv (csr.L_VAL + p₂) (Nat.le_add_right _ _) (by clear * - h3 hhi_le_tot; omega)
            rw [hpresj _ (by clear * - hd1 hcur_le hj; omega), hpresj _ (by clear * - hd2 hcur_le hj; omega),
              hLv_mem p₁ (by clear * - h2 h3 hhi_le_tot; omega), hLv_mem p₂ (by clear * - h3 hhi_le_tot; omega)]
            exact csr.hl_sorted vF jF p₁ p₂ h1 h2 h3)
      refine Ends.callThen hcall ?_
        (by simp [l5, l4, l3, l2, l1, Expr.Safe, Expr.val, h9j, h10j, h3j]) hdp
        (by simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost]; omega)
      rintro r μb ⟨hμb, hr_iff, _⟩
      subst μb
      set l6 := Function.update l5 24 r
      have hr_in_L : r = 1 ↔ (inst.T iF jF - dVal) ∈ inst.L vF jF := by
        rw [hr_iff, csr.hl_mem_iff vF jF (inst.T iF jF - dVal)]
        constructor <;> rintro ⟨idx, h1, h2, h3⟩ <;> refine ⟨idx, h1, h2, ?_⟩
        · change csr.lOff (vF.val * numJ + j) ≤ idx at h1
          change idx < csr.lOff (vF.val * numJ + j + 1) at h2
          have hd := hdisj_Lv (csr.L_VAL + idx) (Nat.le_add_right _ _) (by clear * - h2 hhi_le_tot; omega)
          rwa [hpresj _ (by clear * - hd hcur_le hj; omega), hLv_mem idx (by clear * - h2 hhi_le_tot; omega)] at h3
        · change csr.lOff (vF.val * numJ + j) ≤ idx at h1
          change idx < csr.lOff (vF.val * numJ + j + 1) at h2
          have hd := hdisj_Lv (csr.L_VAL + idx) (Nat.le_add_right _ _) (by clear * - h2 hhi_le_tot; omega)
          rw [hpresj _ (by clear * - hd hcur_le hj; omega), hLv_mem idx (by clear * - h2 hhi_le_tot; omega)]; exact h3
      refine Ends.iteThen (fun hfound => ?_) (fun hnot => ?_)
        (by simp [Cond.Safe, Expr.Safe]; omega)
        (by simp only [List.map, List.sum_cons, List.sum_nil, Cond.cost, Expr.cost]; omega)
      · have hr1 : r = 1 := by simp [l6, Cond.Holds, Expr.val] at hfound; exact hfound
        have hinL : inst.T iF jF - dVal ∈ inst.L vF jF := hr_in_L.mp hr1
        have hcur_succ : srDictJSols inst vF iF dVal (j + 1) =
            cur ++ [⟨vF, iF, dVal, jF, inst.T iF jF - dVal⟩] := by
          rw [srDictJSols_succ inst vF iF dVal hj]; dsimp only [jF] at hinL; simp only [hinL, ↓reduceIte]; rfl
        set pos := SOLS_OUT + 5 * (acc.length + cur.length)
        have hpos_sp : pos + 5 ≤ lim.space := by dsimp only [pos]; clear * - hout_sp hcur_le hj; omega
        have h5ac : |(acc.length : ℤ) + (cur.length : ℤ)| = (acc.length : ℤ) + (cur.length : ℤ) :=
          abs_of_nonneg (by positivity)
        refine Ends.seqAssoc ?_
        refine sr_setToThen (pos : ℤ) ?_
          ⟨by simp [l6, l5, l4, l3, l2, l1, Expr.Safe, Expr.val, Op.eval, h11j, h12j, h5ac, abs_le]; omega,
           by simp [l6, l5, l4, l3, l2, l1, Expr.val, Op.eval, h11j, h12j, pos]⟩
          (by simp only [List.map, List.sum_cons, List.sum_nil, Cond.cost, Expr.cost]; omega)
        set l7 := Function.update l6 25 (pos : ℤ)
        refine Ends.seqAssoc ?_
        refine sr_storeToThen pos (vF.val : ℤ) ?_
          (by simp [l7, l6, l5, l4, l3, l2, l1, Expr.Safe, Expr.val, h13j]; omega)
          (by simp only [List.map, List.sum_cons, List.sum_nil, Cond.cost, Expr.cost]; omega)
        set μ1 := Function.update μj pos (vF.val : ℤ)
        refine Ends.seqAssoc ?_
        refine sr_storeToThen (pos + 1) (iF.val : ℤ) ?_
          (by simp [l7, l6, l5, l4, l3, l2, l1, Expr.Safe, Expr.val, Op.eval, h16j, abs_le]; omega)
          (by simp only [List.map, List.sum_cons, List.sum_nil, Cond.cost, Expr.cost]; omega)
        set μ2 := Function.update μ1 (pos + 1) (iF.val : ℤ)
        refine Ends.seqAssoc ?_
        refine sr_storeToThen (pos + 2) (dN : ℤ) ?_
          (by simp [l7, l6, l5, l4, l3, l2, l1, Expr.Safe, Expr.val, Op.eval, h17j', abs_le]; omega)
          (by simp only [List.map, List.sum_cons, List.sum_nil, Cond.cost, Expr.cost]; omega)
        set μ3 := Function.update μ2 (pos + 2) (dN : ℤ)
        refine Ends.seqAssoc ?_
        refine sr_storeToThen (pos + 3) (j : ℤ) ?_
          (by simp [l7, l6, l5, l4, l3, l2, l1, Expr.Safe, Expr.val, Op.eval, h18j, abs_le]; omega)
          (by simp only [List.map, List.sum_cons, List.sum_nil, Cond.cost, Expr.cost]; omega)
        set μ4 := Function.update μ3 (pos + 3) (j : ℤ)
        refine Ends.seqAssoc ?_
        refine sr_storeToThen (pos + 4) ((inst.T iF jF - dVal).val : ℤ) ?_
          (by simp [l7, l6, l5, l4, l3, l2, l1, Expr.Safe, Expr.val, Op.eval, abs_le]; omega)
          (by simp only [List.map, List.sum_cons, List.sum_nil, Cond.cost, Expr.cost]; omega)
        set μ5 := Function.update μ4 (pos + 4) ((inst.T iF jF - dVal).val : ℤ)
        refine sr_setToThen ((acc.length + cur.length + 1 : ℕ) : ℤ) ?_
          (by simp [l7, l6, l5, l4, l3, l2, l1, Expr.Safe, Expr.val, Op.eval, h12j, abs_le]; omega)
          (by simp only [List.map, List.sum_cons, List.sum_nil, Cond.cost, Expr.cost]; omega)
        set l8 := Function.update l7 12 ((acc.length + cur.length + 1 : ℕ) : ℤ)
        refine Ends.setLast ?_
          (by simp [l8, l7, l6, l5, l4, l3, l2, l1, Expr.Safe, Expr.val, Op.eval, h18j, abs_le]; omega)
          (by simp only [List.map, List.sum_cons, List.sum_nil, Cond.cost, Expr.cost]; omega)
        let newSol : SrSol numR numI numJ w := ⟨vF, iF, dVal, jF, inst.T iF jF - dVal⟩
        have hseg_new : Seg μ5 SOLS_OUT (((acc ++ cur) ++ [newSol]).flatMap srSolWords) := by
          simpa only [List.length_append, pos, μ5, μ4, μ3, μ2, μ1, newSol, jF, dN] using
            sr_seg_append_sol (s := newSol) hsegj
        refine ⟨by omega,
          fun r hr h12 => by
            simp [l8, l7, l6, l5, l4, l3, l2, l1, Function.update_of_ne (by omega : r ≠ 18),
              Function.update_of_ne (by omega : r ≠ 12), Function.update_of_ne (by omega : r ≠ 25),
              Function.update_of_ne (by omega : r ≠ 24), Function.update_of_ne (by omega : r ≠ 23),
              Function.update_of_ne (by omega : r ≠ 22), Function.update_of_ne (by omega : r ≠ 21),
              Function.update_of_ne (by omega : r ≠ 20), Function.update_of_ne (by omega : r ≠ 19),
              hloc_eq r hr h12],
          by simp [l8, hcur_succ, add_assoc],
          by simp [l8, l7, l6, l5, l4, l3, l2, l1, Expr.val, Op.eval, h18j],
          by rw [hcur_succ, ← List.append_assoc]; exact hseg_new,
          fun a ha => by
            rw [hcur_succ, List.length_append, List.length_singleton] at ha
            dsimp only [μ5, μ4, μ3, μ2, μ1, pos]; repeat rw [Function.update_of_ne (by omega)]
            exact hpresj a (by omega)⟩
      · have hr0 : r ≠ 1 := by simp [l6, Cond.Holds, Expr.val] at hnot; exact hnot
        have hnotL : inst.T iF jF - dVal ∉ inst.L vF jF := fun h => hr0 (hr_in_L.mpr h)
        have hcur_succ : srDictJSols inst vF iF dVal (j + 1) = cur := by
          rw [srDictJSols_succ inst vF iF dVal hj]; dsimp only [jF] at hnotL; simp only [hnotL, ↓reduceIte, List.append_nil]; rfl
        refine Ends.skipThen ?_
        refine Ends.setLast ?_
          (by simp [l6, l5, l4, l3, l2, l1, Expr.Safe, Expr.val, Op.eval, h18j, abs_le]; omega)
          (by simp only [List.map, List.sum_cons, List.sum_nil, Cond.cost, Expr.cost]; omega)
        refine ⟨by omega,
          fun r hr h12 => by
            simp [l6, l5, l4, l3, l2, l1, Function.update_of_ne (by omega : r ≠ 18),
              Function.update_of_ne (by omega : r ≠ 24), Function.update_of_ne (by omega : r ≠ 23),
              Function.update_of_ne (by omega : r ≠ 22), Function.update_of_ne (by omega : r ≠ 21),
              Function.update_of_ne (by omega : r ≠ 20), Function.update_of_ne (by omega : r ≠ 19),
              hloc_eq r hr h12],
          by simp [l6, l5, l4, l3, l2, l1, hcur_succ, h12j],
          by simp [l6, l5, l4, l3, l2, l1, Expr.val, Op.eval, h18j],
          by simpa [hcur_succ] using hsegj, by simpa [hcur_succ] using hpresj⟩
  case done =>
    intro ⟨locf, μf⟩ hI
    have ⟨_, hloc_eq, _, h18f, _, _⟩ := hI
    dsimp only at hloc_eq h18f
    have h1f : locf 1 = (numJ : ℤ) := by rw [hloc_eq 1 (by omega) (by omega), hloc1]
    exact ⟨by simp [Cond.Safe, Expr.Safe], by simp [Cond.Holds, Expr.val, h18f, h1f], hI⟩
  · intro σ ⟨_, hloc_eq, h12f, _, hsegf, hpresf⟩
    exact ⟨hloc_eq, h12f, hsegf, hpresf⟩

/-! ## 3. Full Direct Dictionary Verification (`srDirectDict_ends` & `srDirectDictSwapped_ends`) -/

private lemma srDictAllSols_mem_iff {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w}
    {μ : ℕ → ℤ} (csr : SrListCsr inst μ) (s : SrSol numR numI numJ w) :
    s ∈ srDictAllSols csr numR ↔ s ∈ srListSols inst := by
  rw [mem_srListSols]
  unfold srDictAllSols srDictRowSols
  simp only [List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨v, hv, hs⟩
    simp only [hv, ↓reduceDIte] at hs
    rcases List.mem_flatMap.mp hs with ⟨k, hk, hs'⟩
    have hk' : k < csr.eOff (v + 1) - csr.eOff v := List.mem_range.mp hk
    rcases (srDictJSols_mem_iff inst ⟨v, hv⟩ _ _ s).mp hs' with ⟨hv_eq, hi_eq, hd_eq, hl, hsum⟩
    rw [hv_eq, hi_eq, hd_eq]; rw [hd_eq] at hsum
    exact ⟨csr.he_sound ⟨v, hv⟩ (csr.eOff v + k) (by dsimp only; omega) (by dsimp only; omega),
      hl, hsum⟩
  · rintro ⟨hd, hl, hsum⟩
    obtain ⟨p, hlo, hhi, hi_eq, hd_eq⟩ := csr.he_complete s.v s.i s.d hd
    refine ⟨s.v.val, s.v.isLt, ?_⟩
    simp only [s.v.isLt, ↓reduceDIte]
    refine List.mem_flatMap.mpr ⟨p - csr.eOff s.v.val, List.mem_range.mpr (by omega), ?_⟩
    have hp : csr.eOff s.v.val + (p - csr.eOff s.v.val) = p := by omega
    rw [hp, hi_eq, hd_eq]
    exact (srDictJSols_mem_iff inst s.v s.i s.d s).mpr ⟨rfl, rfl, rfl, hl, hsum⟩

private lemma srDictAllSols_nodup {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w}
    {μ : ℕ → ℤ} (csr : SrListCsr inst μ) :
    (srDictAllSols csr numR).Nodup := by
  unfold srDictAllSols
  rw [List.nodup_flatMap]
  refine ⟨fun v hv => ?_, ?_⟩
  · have hv' : v < numR := List.mem_range.mp hv
    simp only [hv', ↓reduceDIte]
    unfold srDictRowSols
    rw [List.nodup_flatMap]
    refine ⟨fun k _ => srDictJSols_nodup inst ⟨v, hv'⟩ _ _ numJ, ?_⟩
    refine List.pairwise_iff_getElem.mpr fun a b ha hb hab => ?_
    intro s hsa hsb
    simp only [List.getElem_range] at hsa hsb
    have ha' := (srDictJSols_mem_iff inst ⟨v, hv'⟩ _ _ s).mp hsa
    have hb' := (srDictJSols_mem_iff inst ⟨v, hv'⟩ _ _ s).mp hsb
    have hlen : a < csr.eOff (v + 1) - csr.eOff v ∧ b < csr.eOff (v + 1) - csr.eOff v := by
      simp at ha hb; exact ⟨ha, hb⟩
    have heq := csr.he_nodup ⟨v, hv'⟩ (csr.eOff v + a) (csr.eOff v + b)
      (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
      (ha'.2.1.symm.trans hb'.2.1) (ha'.2.2.1.symm.trans hb'.2.2.1)
    omega
  · refine List.pairwise_iff_getElem.mpr fun a b ha hb hab => ?_
    intro s hsa hsb
    simp only [List.getElem_range] at hsa hsb
    have ha' : a < numR := by simp at ha; exact ha
    have hb' : b < numR := by simp at hb; exact hb
    simp only [ha', hb', ↓reduceDIte] at hsa hsb
    rcases List.mem_flatMap.mp hsa with ⟨_, _, hsa'⟩
    rcases List.mem_flatMap.mp hsb with ⟨_, _, hsb'⟩
    have hv1 := ((srDictJSols_mem_iff inst ⟨a, ha'⟩ _ _ s).mp hsa').1
    have hv2 := ((srDictJSols_mem_iff inst ⟨b, hb'⟩ _ _ s).mp hsb').1
    have : a = b := congrArg Fin.val (hv1.symm.trans hv2)
    omega

set_option maxHeartbeats 1600000 in
theorem srDirectDict_ends {lim : Limits} {P : Program} {dp iPow2 iBin numR numI numJ w : ℕ}
    {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) {POW2 SOLS_OUT : ℕ}
    (hPow2 : P[iPow2]? = some srPow2Body) (hBin : P[iBin]? = some srBinSearchBody)
    (hdp : dp < lim.depth) (hsw : (lim.space : ℤ) ≤ lim.word) (hw5 : (5 : ℤ) ≤ lim.word)
    (hpow_w : ((2 ^ (w + 1) : ℕ) : ℤ) ≤ lim.word)
    (hT_sp : csr.T_TAB + numI * numJ ≤ lim.space) (hEo_sp : csr.E_OFF + numR + 1 ≤ lim.space)
    (hEi_sp : csr.E_I + csr.eOff numR ≤ lim.space) (hEd_sp : csr.E_D + csr.eOff numR ≤ lim.space)
    (hLo_sp : csr.L_OFF + numR * numJ + 1 ≤ lim.space)
    (hLv_sp : csr.L_VAL + csr.lOff (numR * numJ) + 2 ^ (w + 1) ≤ lim.space)
    (hpow_sp : POW2 + (w + 1) ≤ lim.space) (hout_sp : SOLS_OUT + 5 * (numR * inst.capA * numJ) ≤ lim.space)
    (hdisj_pow : ∀ a, POW2 ≤ a → a < POW2 + (w + 1) →
      (a < csr.T_TAB ∨ csr.T_TAB + numI * numJ ≤ a) ∧
      (a < csr.E_OFF ∨ csr.E_OFF + numR + 1 ≤ a) ∧
      (a < csr.E_I ∨ csr.E_I + csr.eOff numR ≤ a) ∧
      (a < csr.E_D ∨ csr.E_D + csr.eOff numR ≤ a) ∧
      (a < csr.L_OFF ∨ csr.L_OFF + numR * numJ + 1 ≤ a) ∧
      (a < csr.L_VAL ∨ csr.L_VAL + csr.lOff (numR * numJ) ≤ a) ∧
      (a < SOLS_OUT ∨ SOLS_OUT + 5 * (numR * inst.capA * numJ) ≤ a))
    (hdisj_out : ∀ a, SOLS_OUT ≤ a → a < SOLS_OUT + 5 * (numR * inst.capA * numJ) →
      (a < csr.T_TAB ∨ csr.T_TAB + numI * numJ ≤ a) ∧
      (a < csr.E_OFF ∨ csr.E_OFF + numR + 1 ≤ a) ∧
      (a < csr.E_I ∨ csr.E_I + csr.eOff numR ≤ a) ∧
      (a < csr.E_D ∨ csr.E_D + csr.eOff numR ≤ a) ∧
      (a < csr.L_OFF ∨ csr.L_OFF + numR * numJ + 1 ≤ a) ∧
      (a < csr.L_VAL ∨ csr.L_VAL + csr.lOff (numR * numJ) ≤ a)) :
    Ends lim P dp (srDirectDictBody iPow2 iBin)
      ⟨frame [(numR : ℤ), numJ, (2 ^ w : ℕ), (w + 1 : ℕ),
              csr.T_TAB, csr.E_OFF, csr.E_I, csr.E_D,
              csr.L_OFF, csr.L_VAL, POW2, SOLS_OUT], μ⟩
      (srDirectDictSteps numR inst.capA numJ w)
      fun σ =>
        ∃ outList : List (SrSol numR numI numJ w),
          outList.Nodup ∧
          outList.toFinset = srListSols inst ∧
          σ.loc 0 = (outList.length : ℤ) ∧
          Seg σ.mem SOLS_OUT (outList.flatMap srSolWords) ∧
          (∀ a, (a < POW2 ∨ POW2 + (w + 1) ≤ a) →
                (a < SOLS_OUT ∨ SOLS_OUT + 5 * outList.length ≤ a) → σ.mem a = μ a) := by
  unfold srDirectDictBody srDirectDictSteps
  have hw1 : (1 : ℤ) ≤ lim.word := by omega
  let initL : List ℤ := [(numR : ℤ), numJ, (2 ^ w : ℕ), (w + 1 : ℕ),
    csr.T_TAB, csr.E_OFF, csr.E_I, csr.E_D, csr.L_OFF, csr.L_VAL, POW2, SOLS_OUT]
  -- 1. Build POW2[0..w+1)
  refine Ends.callThen (srPow2_meets hPow2 hsw hpow_sp hpow_w) ?_
    (by simp [Expr.Safe, Expr.val, frame]) hdp
    (by simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost]; omega)
  rintro _ μ1 ⟨_, hpow1, hpres1⟩
  -- 2. cnt := 0, v := 0
  refine sr_setToThen (0 : ℤ) ?_ (by simp [Expr.Safe, Expr.val]; omega)
    (by simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost]; omega)
  refine sr_setToThen (0 : ℤ) ?_ (by simp [Expr.Safe, Expr.val]; omega)
    (by simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost]; omega)
  let I (v : ℕ) (σ : State) : Prop :=
    let acc := srDictAllSols csr v
    v ≤ numR ∧
    (∀ r < 12, σ.loc r = frame initL r) ∧
    σ.loc 12 = (acc.length : ℤ) ∧
    σ.loc 13 = (v : ℤ) ∧
    Seg σ.mem SOLS_OUT (acc.flatMap srSolWords) ∧
    (∀ a, a < SOLS_OUT ∨ SOLS_OUT + 5 * acc.length ≤ a → σ.mem a = μ1 a)
  let rowBudget := inst.capA * (numJ * (srBinSearchSteps (w + 1) + 120) + 50) + 30
  refine Ends.next (numR * (3 + 1 + rowBudget) + (3 + 1))
    (Ends.whileConst I numR rowBudget ?start ?round ?done (by simp [Cond.cost, Expr.cost]))
    (by
      have h1 : numR * (3 + 1 + rowBudget) ≤ numR * (inst.capA * (numJ * (srBinSearchSteps (w + 1) + 120) + 50) + 40) :=
        Nat.mul_le_mul_left numR (by dsimp only [rowBudget]; omega)
      simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost]; omega)
  case start =>
    refine ⟨Nat.zero_le _, fun r hr => by
        simp [initL, Function.update_of_ne (by omega : r ≠ 13),
          Function.update_of_ne (by omega : r ≠ 12), frame],
      by simp [srDictAllSols], by simp, by simp [srDictAllSols], fun _ _ => rfl⟩
  case round =>
    intro v ⟨locv, μv⟩ hv ⟨_, hlocv, h12v, h13v, hsegv, hpresv⟩
    dsimp only at hlocv h12v h13v hsegv hpresv
    set accV := srDictAllSols csr v
    have haccV_le : accV.length ≤ v * inst.capA * numJ := srDictAllSols_length_le csr v (le_of_lt hv)
    let vF : Fin numR := ⟨v, hv⟩
    have h0v : locv 0 = (numR : ℤ) := by simpa [initL, frame] using hlocv 0 (by omega)
    have h5v : locv 5 = (csr.E_OFF : ℤ) := by simpa [initL, frame] using hlocv 5 (by omega)
    have hEo_v : μv (csr.E_OFF + v) = (csr.eOff v : ℤ) := by
      have hdis1 : csr.E_OFF + v < SOLS_OUT ∨ SOLS_OUT + 5 * accV.length ≤ csr.E_OFF + v := by
        by_cases h : SOLS_OUT ≤ csr.E_OFF + v ∧ csr.E_OFF + v < SOLS_OUT + 5 * (numR * inst.capA * numJ)
        · exfalso; have := (hdisj_out _ h.1 h.2).2.1; omega
        · have : accV.length ≤ numR * inst.capA * numJ :=
            le_trans haccV_le (Nat.mul_le_mul_right numJ (Nat.mul_le_mul_right inst.capA (le_of_lt hv)))
          omega
      have hdis2 : csr.E_OFF + v < POW2 ∨ POW2 + (w + 1) ≤ csr.E_OFF + v := by
        by_cases h : POW2 ≤ csr.E_OFF + v ∧ csr.E_OFF + v < POW2 + (w + 1)
        · exfalso; have := (hdisj_pow _ h.1 h.2).2.1; omega
        · omega
      rw [hpresv _ hdis1, hpres1 _ hdis2, csr.heOff_mem v (le_of_lt hv)]
    have hEo_v1 : μv (csr.E_OFF + v + 1) = (csr.eOff (v + 1) : ℤ) := by
      have hdis1 : csr.E_OFF + v + 1 < SOLS_OUT ∨ SOLS_OUT + 5 * accV.length ≤ csr.E_OFF + v + 1 := by
        by_cases h : SOLS_OUT ≤ csr.E_OFF + v + 1 ∧ csr.E_OFF + v + 1 < SOLS_OUT + 5 * (numR * inst.capA * numJ)
        · exfalso; have := (hdisj_out _ h.1 h.2).2.1; omega
        · have : accV.length ≤ numR * inst.capA * numJ :=
            le_trans haccV_le (Nat.mul_le_mul_right numJ (Nat.mul_le_mul_right inst.capA (le_of_lt hv)))
          omega
      have hdis2 : csr.E_OFF + v + 1 < POW2 ∨ POW2 + (w + 1) ≤ csr.E_OFF + v + 1 := by
        by_cases h : POW2 ≤ csr.E_OFF + v + 1 ∧ csr.E_OFF + v + 1 < POW2 + (w + 1)
        · exfalso; have := (hdisj_pow _ h.1 h.2).2.1; omega
        · omega
      rw [hpresv _ hdis1, hpres1 _ hdis2, show csr.E_OFF + v + 1 = csr.E_OFF + (v + 1) by omega,
        csr.heOff_mem (v + 1) hv]
    have hev_le : csr.eOff v ≤ csr.eOff (v + 1) := csr.heOff_mono v hv
    have hrow_len_le : csr.eOff (v + 1) - csr.eOff v ≤ inst.capA := csr.row_eLen_le vF
    refine ⟨by simp [Cond.Safe, Expr.Safe], by simp [Cond.Holds, Expr.val, h13v, h0v]; omega, ?_⟩
    have hEo_to0 : ((csr.E_OFF : ℤ) + (v : ℤ)).toNat = csr.E_OFF + v := by omega
    have hEo_to1 : ((csr.E_OFF : ℤ) + (v : ℤ) + 1).toNat = csr.E_OFF + v + 1 := by omega
    refine sr_setToThen (csr.eOff v : ℤ) ?_
      (by simp [Expr.Safe, Expr.val, Op.eval, Limits.Addr, h5v, h13v, hEo_to0, hEo_v, abs_le]; omega)
      (by simp only [Expr.cost]; omega)
    set lv1 := Function.update locv 14 (csr.eOff v : ℤ)
    refine sr_setToThen (csr.eOff (v + 1) : ℤ) ?_
      (by simp [lv1, Expr.Safe, Expr.val, Op.eval, Limits.Addr, h5v, h13v, hEo_to1, hEo_v1, abs_le]; omega)
      (by simp only [Expr.cost]; omega)
    set lv2 := Function.update lv1 15 (csr.eOff (v + 1) : ℤ)
    set rowLen := csr.eOff (v + 1) - csr.eOff v
    let J (k : ℕ) (σ : State) : Prop :=
      let rowAcc := srDictRowSols csr vF (csr.eOff v) k
      k ≤ rowLen ∧
      (∀ r < 12, σ.loc r = frame initL r) ∧
      σ.loc 12 = ((accV.length + rowAcc.length : ℕ) : ℤ) ∧
      σ.loc 13 = (v : ℤ) ∧
      σ.loc 14 = ((csr.eOff v + k : ℕ) : ℤ) ∧
      σ.loc 15 = (csr.eOff (v + 1) : ℤ) ∧
      Seg σ.mem SOLS_OUT ((accV ++ rowAcc).flatMap srSolWords) ∧
      (∀ a, a < SOLS_OUT + 5 * accV.length ∨ SOLS_OUT + 5 * (accV.length + rowAcc.length) ≤ a →
        σ.mem a = μv a)
    let pStep := numJ * (srBinSearchSteps (w + 1) + 110) + 40
    refine Ends.next (rowLen * (3 + 1 + pStep) + (3 + 1))
      (Ends.whileConst J rowLen pStep ?pStart ?pRound ?pDone (by simp [Cond.cost, Expr.cost]))
      (by
        have h1' : numJ * (srBinSearchSteps (w + 1) + 110) ≤ numJ * (srBinSearchSteps (w + 1) + 120) :=
          Nat.mul_le_mul_left numJ (by omega)
        have h1 : rowLen * (3 + 1 + pStep) ≤ inst.capA * (numJ * (srBinSearchSteps (w + 1) + 120) + 50) :=
          Nat.mul_le_mul hrow_len_le (by dsimp only [pStep]; omega)
        dsimp only [rowBudget]; simp only [Expr.cost]; omega)
    case pStart =>
      refine ⟨Nat.zero_le _, fun r hr => by
          simp [lv2, lv1, Function.update_of_ne (by omega : r ≠ 15),
            Function.update_of_ne (by omega : r ≠ 14), hlocv r hr],
        by simp [lv2, lv1, srDictRowSols, h12v], by simp [lv2, lv1, h13v],
        by simp [lv2, lv1], by simp [lv2],
        by simpa [srDictRowSols] using hsegv, fun _ _ => rfl⟩
    case pRound =>
      intro k ⟨lock, μk⟩ hk ⟨_, hlock, h12k, h13k, h14k, h15k, hsegk, hpresk⟩
      dsimp only at hlock h12k h13k h14k h15k hsegk hpresk
      set rowAcc := srDictRowSols csr vF (csr.eOff v) k
      have hrowAcc_le : rowAcc.length ≤ k * numJ := srDictRowSols_length_le csr vF (csr.eOff v) k
      have htot_k : accV.length + rowAcc.length + numJ ≤ numR * inst.capA * numJ := by
        have h1 : accV.length + rowAcc.length + numJ ≤ v * inst.capA * numJ + (k + 1) * numJ := by
          rw [Nat.succ_mul]; omega
        have h2 : (k + 1) * numJ ≤ inst.capA * numJ := Nat.mul_le_mul_right numJ (by omega)
        have h3 : (v + 1) * inst.capA * numJ ≤ numR * inst.capA * numJ :=
          Nat.mul_le_mul_right numJ (Nat.mul_le_mul_right inst.capA hv)
        have h4 : (v + 1) * inst.capA * numJ = v * inst.capA * numJ + inst.capA * numJ := by ring
        omega
      have hp_lt_tot : csr.eOff v + k < csr.eOff numR :=
        lt_of_lt_of_le (by omega) (csr.eOff_mono_le (a := v + 1) hv le_rfl)
      have h6k : lock 6 = (csr.E_I : ℤ) := by simpa [initL, frame] using hlock 6 (by omega)
      have h7k : lock 7 = (csr.E_D : ℤ) := by simpa [initL, frame] using hlock 7 (by omega)
      have hpres_all : ∀ a, a < SOLS_OUT ∨ SOLS_OUT + 5 * (numR * inst.capA * numJ) ≤ a →
          μk a = μ1 a := fun a ha => by rw [hpresk a (by omega), hpresv a (by omega)]
      have hEi_val : μk (csr.E_I + (csr.eOff v + k)) = ((csr.eI (csr.eOff v + k)).val : ℤ) := by
        have hd1 : csr.E_I + (csr.eOff v + k) < SOLS_OUT ∨ SOLS_OUT + 5 * (numR * inst.capA * numJ) ≤ csr.E_I + (csr.eOff v + k) := by
          by_cases h : SOLS_OUT ≤ csr.E_I + (csr.eOff v + k) ∧ csr.E_I + (csr.eOff v + k) < SOLS_OUT + 5 * (numR * inst.capA * numJ)
          · exfalso; have := (hdisj_out _ h.1 h.2).2.2.1; omega
          · omega
        have hd2 : csr.E_I + (csr.eOff v + k) < POW2 ∨ POW2 + (w + 1) ≤ csr.E_I + (csr.eOff v + k) := by
          by_cases h : POW2 ≤ csr.E_I + (csr.eOff v + k) ∧ csr.E_I + (csr.eOff v + k) < POW2 + (w + 1)
          · exfalso; have := (hdisj_pow _ h.1 h.2).2.2.1; omega
          · omega
        rw [hpres_all _ hd1, hpres1 _ hd2, (csr.he_mem _ hp_lt_tot).1]
      have hEd_val : μk (csr.E_D + (csr.eOff v + k)) = ((csr.eD (csr.eOff v + k)).val : ℤ) := by
        have hd1 : csr.E_D + (csr.eOff v + k) < SOLS_OUT ∨ SOLS_OUT + 5 * (numR * inst.capA * numJ) ≤ csr.E_D + (csr.eOff v + k) := by
          by_cases h : SOLS_OUT ≤ csr.E_D + (csr.eOff v + k) ∧ csr.E_D + (csr.eOff v + k) < SOLS_OUT + 5 * (numR * inst.capA * numJ)
          · exfalso; have := (hdisj_out _ h.1 h.2).2.2.2.1; omega
          · omega
        have hd2 : csr.E_D + (csr.eOff v + k) < POW2 ∨ POW2 + (w + 1) ≤ csr.E_D + (csr.eOff v + k) := by
          by_cases h : POW2 ≤ csr.E_D + (csr.eOff v + k) ∧ csr.E_D + (csr.eOff v + k) < POW2 + (w + 1)
          · exfalso; have := (hdisj_pow _ h.1 h.2).2.2.2.1; omega
          · omega
        rw [hpres_all _ hd1, hpres1 _ hd2, (csr.he_mem _ hp_lt_tot).2]
      refine ⟨by simp [Cond.Safe, Expr.Safe], by simp [Cond.Holds, Expr.val, h14k, h15k]; omega, ?_⟩
      have hEi_to : ((csr.E_I : ℤ) + ((csr.eOff v : ℤ) + (k : ℤ))).toNat = csr.E_I + (csr.eOff v + k) := by omega
      have hEd_to : ((csr.E_D : ℤ) + ((csr.eOff v : ℤ) + (k : ℤ))).toNat = csr.E_D + (csr.eOff v + k) := by omega
      refine sr_setToThen ((csr.eI (csr.eOff v + k)).val : ℤ) ?_
        (by simp [Expr.Safe, Expr.val, Op.eval, Limits.Addr, h6k, h14k, hEi_to, hEi_val, abs_le]; omega)
        (by simp only [Expr.cost]; omega)
      set lk1 := Function.update lock 16 ((csr.eI (csr.eOff v + k)).val : ℤ)
      refine sr_setToThen ((csr.eD (csr.eOff v + k)).val : ℤ) ?_
        (by simp [lk1, Expr.Safe, Expr.val, Op.eval, Limits.Addr, h7k, h14k, hEd_to, hEd_val, abs_le]; omega)
        (by simp only [Expr.cost]; omega)
      set lk2 := Function.update lk1 17 ((csr.eD (csr.eOff v + k)).val : ℤ)
      refine Ends.pieceThen (srDictJLoop_ends (acc := accV ++ rowAcc) (csr := csr)
        (vF := vF) (iF := csr.eI (csr.eOff v + k)) (dVal := csr.eD (csr.eOff v + k))
        hBin hdp hsw hw5 hpow_w hT_sp hLo_sp hLv_sp hpow_sp
        (by rw [List.length_append]; omega)
        (fun a ha1 ha2 => by
          by_cases h : SOLS_OUT ≤ a ∧ a < SOLS_OUT + 5 * (numR * inst.capA * numJ)
          · exfalso; have := (hdisj_out a h.1 h.2).1; omega
          · rw [List.length_append]; omega)
        (fun a ha1 ha2 => by
          by_cases h : SOLS_OUT ≤ a ∧ a < SOLS_OUT + 5 * (numR * inst.capA * numJ)
          · exfalso; have := (hdisj_out a h.1 h.2).2.2.2.2.1; omega
          · rw [List.length_append]; omega)
        (fun a ha1 ha2 => by
          by_cases h : SOLS_OUT ≤ a ∧ a < SOLS_OUT + 5 * (numR * inst.capA * numJ)
          · exfalso; have := (hdisj_out a h.1 h.2).2.2.2.2.2; omega
          · rw [List.length_append]; omega)
        (fun a ha1 ha2 => by
          have := (hdisj_pow a ha1 ha2).2.2.2.2.2.2
          rw [List.length_append]; omega)
        (fun i j => by
          have hlt : i.val * numJ + j.val < numI * numJ := by
            have := Nat.mul_le_mul_right numJ i.isLt; rw [Nat.succ_mul] at this; omega
          have hd1 : csr.T_TAB + i.val * numJ + j.val < SOLS_OUT ∨ SOLS_OUT + 5 * (numR * inst.capA * numJ) ≤ csr.T_TAB + i.val * numJ + j.val := by
            by_cases h : SOLS_OUT ≤ csr.T_TAB + i.val * numJ + j.val ∧ csr.T_TAB + i.val * numJ + j.val < SOLS_OUT + 5 * (numR * inst.capA * numJ)
            · exfalso; have := (hdisj_out _ h.1 h.2).1; omega
            · omega
          have hd2 : csr.T_TAB + i.val * numJ + j.val < POW2 ∨ POW2 + (w + 1) ≤ csr.T_TAB + i.val * numJ + j.val := by
            by_cases h : POW2 ≤ csr.T_TAB + i.val * numJ + j.val ∧ csr.T_TAB + i.val * numJ + j.val < POW2 + (w + 1)
            · exfalso; have := (hdisj_pow _ h.1 h.2).1; omega
            · omega
          rw [hpres_all _ hd1, hpres1 _ hd2])
        (fun idx hidx => by
          have hd1 : csr.L_OFF + idx < SOLS_OUT ∨ SOLS_OUT + 5 * (numR * inst.capA * numJ) ≤ csr.L_OFF + idx := by
            by_cases h : SOLS_OUT ≤ csr.L_OFF + idx ∧ csr.L_OFF + idx < SOLS_OUT + 5 * (numR * inst.capA * numJ)
            · exfalso; have := (hdisj_out _ h.1 h.2).2.2.2.2.1; omega
            · omega
          have hd2 : csr.L_OFF + idx < POW2 ∨ POW2 + (w + 1) ≤ csr.L_OFF + idx := by
            by_cases h : POW2 ≤ csr.L_OFF + idx ∧ csr.L_OFF + idx < POW2 + (w + 1)
            · exfalso; have := (hdisj_pow _ h.1 h.2).2.2.2.2.1; omega
            · omega
          rw [hpres_all _ hd1, hpres1 _ hd2])
        (fun p hp => by
          have hd1 : csr.L_VAL + p < SOLS_OUT ∨ SOLS_OUT + 5 * (numR * inst.capA * numJ) ≤ csr.L_VAL + p := by
            by_cases h : SOLS_OUT ≤ csr.L_VAL + p ∧ csr.L_VAL + p < SOLS_OUT + 5 * (numR * inst.capA * numJ)
            · exfalso; have := (hdisj_out _ h.1 h.2).2.2.2.2.2; omega
            · omega
          have hd2 : csr.L_VAL + p < POW2 ∨ POW2 + (w + 1) ≤ csr.L_VAL + p := by
            by_cases h : POW2 ≤ csr.L_VAL + p ∧ csr.L_VAL + p < POW2 + (w + 1)
            · exfalso; have := (hdisj_pow _ h.1 h.2).2.2.2.2.2.1; omega
            · omega
          rw [hpres_all _ hd1, hpres1 _ hd2])
        (fun b hb => by
          have hd := (hdisj_pow (POW2 + b) (by omega) (by omega)).2.2.2.2.2.2
          rw [hpres_all _ hd]; exact hpow1 b hb)
        hsegk
        (by simpa [lk2, lk1, initL, frame] using hlock 1 (by omega))
        (by simpa [lk2, lk1, initL, frame] using hlock 2 (by omega))
        (by simpa [lk2, lk1, initL, frame] using hlock 3 (by omega))
        (by simpa [lk2, lk1, initL, frame] using hlock 4 (by omega))
        (by simpa [lk2, lk1, initL, frame] using hlock 8 (by omega))
        (by simpa [lk2, lk1, initL, frame] using hlock 9 (by omega))
        (by simpa [lk2, lk1, initL, frame] using hlock 10 (by omega))
        (by simpa [lk2, lk1, initL, frame] using hlock 11 (by omega))
        (by rw [List.length_append]; simpa [lk2, lk1] using h12k)
        (by simpa [lk2, lk1] using h13k)
        (by simp [lk2, lk1]) (by simp [lk2]))
        ?_ (by dsimp only [pStep]; simp only [Expr.cost]; omega)
      rintro ⟨locm, μm⟩ ⟨hlocm, h12m, hsegm, hpresm⟩
      dsimp only at hlocm h12m hsegm hpresm
      have h14m : locm 14 = ((csr.eOff v + k : ℕ) : ℤ) := by
        rw [hlocm 14 (by omega) (by omega)]; simp [lk2, lk1, h14k]
      have hrow_succ : srDictRowSols csr vF (csr.eOff v) (k + 1) =
          rowAcc ++ srDictJSols inst vF (csr.eI (csr.eOff v + k)) (csr.eD (csr.eOff v + k)) numJ := by
        unfold srDictRowSols; rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]; rfl
      refine Ends.setLast ?_
        (by simp [Expr.Safe, Expr.val, Op.eval, h14m, abs_le]; omega)
        (by dsimp only [pStep]; simp only [Expr.cost]; omega)
      refine ⟨by omega,
        fun r hr => by
          dsimp only
          rw [Function.update_of_ne (by omega : r ≠ 14), hlocm r (by omega) (by omega)]
          simp [lk2, lk1, Function.update_of_ne (by omega : r ≠ 17),
            Function.update_of_ne (by omega : r ≠ 16), hlock r hr],
        by dsimp only
           rw [Function.update_of_ne (by omega : (12 : ℕ) ≠ 14), h12m, hrow_succ]
           simp [List.length_append, add_assoc],
        by dsimp only
           rw [Function.update_of_ne (by omega : (13 : ℕ) ≠ 14), hlocm 13 (by omega) (by omega)]
           simp [lk2, lk1, h13k],
        by simp [Expr.val, Op.eval, h14m]; omega,
        by dsimp only
           rw [Function.update_of_ne (by omega : (15 : ℕ) ≠ 14), hlocm 15 (by omega) (by omega)]
           simp [lk2, lk1, h15k],
        by rw [hrow_succ, ← List.append_assoc]; exact hsegm,
        fun a ha => by
          dsimp only; rw [hrow_succ, List.length_append] at ha
          rw [hpresm a (by rw [List.length_append]; omega)]
          exact hpresk a (by omega)⟩
    case pDone =>
      intro ⟨locf, μf⟩ ⟨_, hlocf, h12f, h13f, h14f, h15f, hsegf, hpresf⟩
      dsimp only at hlocf h12f h13f h14f h15f hsegf hpresf
      refine ⟨by simp [Cond.Safe, Expr.Safe], by simp [Cond.Holds, Expr.val, h14f, h15f]; omega, ?_⟩
      have hall_succ : srDictAllSols csr (v + 1) =
          accV ++ srDictRowSols csr vF (csr.eOff v) rowLen := by
        unfold srDictAllSols
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
        simp only [hv, ↓reduceDIte]; rfl
      refine Ends.setLast ?_
        (by simp [Expr.Safe, Expr.val, Op.eval, h13f, abs_le]; omega)
        (by
          have h1' : numJ * (srBinSearchSteps (w + 1) + 110) ≤ numJ * (srBinSearchSteps (w + 1) + 120) :=
            Nat.mul_le_mul_left numJ (by omega)
          have h1 : rowLen * (3 + 1 + pStep) ≤ inst.capA * (numJ * (srBinSearchSteps (w + 1) + 120) + 50) :=
            Nat.mul_le_mul hrow_len_le (by dsimp only [pStep]; omega)
          dsimp only [rowBudget]; simp only [Expr.cost]; omega)
      refine ⟨by omega,
        fun r hr => by dsimp only; rw [Function.update_of_ne (by omega : r ≠ 13)]; exact hlocf r hr,
        by dsimp only; rw [Function.update_of_ne (by omega : (12 : ℕ) ≠ 13), h12f, hall_succ, List.length_append],
        by simp [Expr.val, Op.eval, h13f],
        by rw [hall_succ]; exact hsegf,
        fun a ha => by
          dsimp only; rw [hall_succ, List.length_append] at ha
          rw [hpresf a (by omega), hpresv a (by omega)]⟩
  case done =>
    intro ⟨locf, μf⟩ ⟨_, hlocf, h12f, h13f, hsegf, hpresf⟩
    dsimp only at hlocf h12f h13f hsegf hpresf
    have h0f : locf 0 = (numR : ℤ) := by simpa [initL, frame] using hlocf 0 (by omega)
    refine ⟨by simp [Cond.Safe, Expr.Safe], by simp [Cond.Holds, Expr.val, h13f, h0f], ?_⟩
    refine Ends.setLast ?_ (by simp [Expr.Safe])
      (by
        have h1 : numR * (3 + 1 + rowBudget) ≤ numR * (inst.capA * (numJ * (srBinSearchSteps (w + 1) + 120) + 50) + 40) :=
          Nat.mul_le_mul_left numR (by dsimp only [rowBudget]; omega)
        simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost]; omega)
    refine ⟨srDictAllSols csr numR, srDictAllSols_nodup csr, ?_,
      by simp [Expr.val, h12f], hsegf,
      fun a ha1 ha2 => by dsimp only; rw [hpresf a ha2, hpres1 a ha1]⟩
    ext s; rw [List.mem_toFinset, srDictAllSols_mem_iff]


end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Shared-Rows 3-Key Canonical Transporter Sub-Checks (`srCanonPart1`, `srCanonPart2`)

1. `srZModSuccSubVal`: division-free subtraction in `ZMod (m + 1)`.
2. `SrTransporterTabs`: precomputed `O(1)`-probe lookup tables (`CX_TAB`, `CK_TAB`, `F_TAB`, `O_TAB`).
3. `srCanonPart1` / `srCanonPart1_ends`: checks `D.lbl = lblD`, `R.inv = D.inv`, `R.lbl = lblR`,
   loads `du, dv, ru, rv`, and checks `F_TAB` & `O_TAB` in `O(1)` steps.
4. `srCanonPart2` / `srCanonPart2_ends`: computes canonical transporter differences `(δx, δk)`
   modulo `(qX + 1, qK + 1)` via `CX_TAB` & `CK_TAB` and checks `(δx, δk) = (dx, dk)` in `O(1)` steps.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Light

/-- Canonical linear order on `ZMod (m + 1)` inherited from `Fin (m + 1)`. -/
instance instLinearOrderZModSucc (m : ℕ) : LinearOrder (ZMod (m + 1)) :=
  inferInstanceAs (LinearOrder (Fin (m + 1)))


/-- Precomputed `O(1)`-probe lookup tables for a `TransporterAction` over
`X = ZMod (qX + 1)`, `K = ZMod (qK + 1)`, `U = Fin nU`, `V = Fin nV`. -/
structure SrTransporterTabs {qX qK nU nV : ℕ}
    (A : TransporterAction (ZMod (qX + 1)) (ZMod (qK + 1)) (Fin nU) (Fin nV)) (μ : ℕ → ℤ) where
  CX_TAB : ℕ
  CK_TAB : ℕ
  F_TAB : ℕ
  O_TAB : ℕ
  hCX : ∀ u : Fin nU, μ (CX_TAB + u.val) = ((canonX A u).val : ℤ)
  hCK : ∀ (u : Fin nU) (v : Fin nV), μ (CK_TAB + u.val * nV + v.val) = ((canonK A u v).val : ℤ)
  hF : ∀ (dx : ZMod (qX + 1)) (u : Fin nU),
    μ (F_TAB + dx.val * nU + u.val) = ((A.F dx u).val : ℤ)
  hO : ∀ (dx : ZMod (qX + 1)) (dk : ZMod (qK + 1)) (v : Fin nV),
    μ (O_TAB + (dx.val * (qK + 1) + dk.val) * nV + v.val) = ((A.O dx dk v).val : ℤ)









end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Shared-Rows 3-Key Producer Subtraction & Canonical Transporter Filter: Light-RAM Native

1.
2.
3. **Canonical Transporter Filter (`srCanonicalTransporterBody` / `srCanonicalTransporter_ends`)**:
   Computes canonical transporter differences `(δx, δk)` modulo `(qX + 1, qK + 1)` and filters
   candidate donor/receiver pairs `(D, R)` matching a prescribed `TransporterTuple` in `O(1)`
   table probes (6 loads) per candidate (`O(nCands)` total steps), proving exact equivalence with
   `accepts` and zero self-loops / foreign-pair soundness via `accepts_imp_isForeignPair`.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Light

/-! ## 1. 3-Key Producer Memory Layout & Two-Mark Tally Subtraction -/

/-- Explicit memory layout for a `ThreeKeyProducer` over finite index domains with two-mark
tallies `M = ℤ × ℤ`, tying `POOL[j]`, `SLOT[j]`, `POINT_BIN`, `POINT_ROW`, `POINT_PHASE`,
`LEFT_MID`, `DECODE`, `Q_READ`, `Q_POOL`, `RAW_OUT`, and `DEBIT_IN` to `P`. -/
structure SrThreeKeyMem {nB nP nS nJ nBin nRow nMid nR qPh : ℕ}
    (P : ThreeKeyProducer (Fin nB) (Fin nP) (Fin nS) (Fin nJ) (Fin nBin) (Fin nRow) (Fin nMid)
      (Fin nR) (ZMod (qPh + 1)) (ℤ × ℤ))
    (nQueries nDebits : ℕ) (μ : ℕ → ℤ) where
  POOL : ℕ
  SLOT : ℕ
  POINT_BIN : ℕ
  POINT_ROW : ℕ
  POINT_PHASE : ℕ
  LEFT_MID : ℕ
  DECODE : ℕ
  Q_READ : ℕ
  Q_POOL : ℕ
  RAW_OUT : ℕ
  DEBIT_IN : ℕ
  qRead : Fin nQueries → Fin nR
  qPool : Fin nQueries → Fin nP
  dIdx : Fin nDebits → Fin nQueries
  dCnt : Fin nDebits → ℤ
  dSum : Fin nDebits → ℤ
  hPOOL : ∀ j : Fin nJ, μ (POOL + j.val) = ((P.pool j).val : ℤ)
  hSLOT : ∀ j : Fin nJ, μ (SLOT + j.val) = ((P.slot j).val : ℤ)
  hPOINT_BIN : ∀ (b : Fin nB) (a : Fin nP),
    μ (POINT_BIN + b.val * nP + a.val) = ((P.pointBin (b, a)).val : ℤ)
  hPOINT_ROW : ∀ (b : Fin nB) (a : Fin nP),
    μ (POINT_ROW + b.val * nP + a.val) = ((P.pointFullRow (b, a)).val : ℤ)
  hPOINT_PHASE : ∀ (b : Fin nB) (a : Fin nP),
    μ (POINT_PHASE + b.val * nP + a.val) = ((P.pointPhase (b, a)).val : ℤ)
  hLEFT_MID : ∀ (b : Fin nB) (j : Fin nJ),
    μ (LEFT_MID + b.val * nJ + j.val) = ((P.leftMiddle b j).val : ℤ)
  hDECODE : ∀ (bin : Fin nBin) (mid : Fin nMid),
    μ (DECODE + bin.val * nMid + mid.val) =
      match P.decode bin mid with | some j => (j.val : ℤ) | none => -1
  hQ_READ : ∀ q : Fin nQueries, μ (Q_READ + q.val) = ((qRead q).val : ℤ)
  hQ_POOL : ∀ q : Fin nQueries, μ (Q_POOL + q.val) = ((qPool q).val : ℤ)
  hRAW_OUT : ∀ q : Fin nQueries,
    μ (RAW_OUT + 2 * q.val) = (rawProductAnswer P (qRead q) (qPool q)).1 ∧
    μ (RAW_OUT + 2 * q.val + 1) = (rawProductAnswer P (qRead q) (qPool q)).2
  hDEBIT_IN : ∀ t : Fin nDebits,
    μ (DEBIT_IN + 3 * t.val) = ((dIdx t).val : ℤ) ∧
    μ (DEBIT_IN + 3 * t.val + 1) = dCnt t ∧
    μ (DEBIT_IN + 3 * t.val + 2) = dSum t








/-! ## 2. Canonical Transporter Filter (`srCanonicalTransporterBody`) -/


/-- Step budget for `srCanonicalTransporterBody`: `O(nCands)` (`O(1)` per candidate). -/
def srCanonicalTransporterSteps (nCands : ℕ) : ℕ := 240 * nCands + 80






end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
1. **Cyclic Sorted Load Balancing (`srCyclicBalanceBody` + `srCyclicBalance_ends`)**:
   Assigns `nItems` sorted-weight items cyclically across `m` buckets and accumulates bucket loads
   in `O(nItems + m)` steps, with `srCyclicBalance_sorted_bound` applying `cyclic_sorted_balance`.
2. **Heavy-Donor Row Splitting (`srRowSplitBody` + `srRowSplit_ends`)**:
   Splits heavy donor rows into cap-`capB` contiguous chunks while duplicating row demands via
   `ORIG_ROW` in `O(numR + totalMass)` steps, yielding an exact pairwise-disjoint partition of
   every row's donor slice (`srRowSplit_partition_exact`, mirroring `rowSplit_partition_solutions`).
-/

namespace APSPResearch.Modular.SharedRows

open Light
open scoped BigOperators

/-! ## 1. Cyclic Sorted Load Balancing (`srCyclicBalanceBody` + `srCyclicBalance_ends`) -/





/-! ## 2. Heavy-Donor Row Splitting (`srRowSplitBody` + `srRowSplit_ends`) -/


def srRowSplitSteps (numR totalMass : ℕ) : ℕ := 60 * numR + 40 * totalMass + 40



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
# Shared-Rows Light-RAM Runtime Order Reduction (`ModSrRuntimeReduce`)
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Light

/-- Exact value of `reduceMod hw x` as `x.val % 2 ^ w'`. -/
lemma reduceMod_val {w' w : ℕ} (hw : w' ≤ w) (x : ZMod (2 ^ w)) :
    (reduceMod hw x).val = x.val % 2 ^ w' := by
  have h1 : reduceMod hw x = (x.val : ZMod (2 ^ w')) := by
    have hx : x = (x.val : ZMod (2 ^ w)) := (ZMod.natCast_zmod_val x).symm
    conv_lhs => rw [hx]
    exact map_natCast (reduceMod hw) x.val
  rw [h1, ZMod.val_natCast]



/-- Step budget for `srReduceOrderBody`: `O(|T| + |E| + |L| + numR * numJ)`. -/
def srReduceOrderSteps (nT nE nSlices nL : ℕ) : ℕ :=
  40 * nT + 40 * nE + 80 * nSlices + 80 * nL + 100

/-- Functional specification of deduplicated reduced residues for slice `[lo, lo + k)`. -/
def srDedupSlice (f : ℕ → ℕ) (lo : ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 =>
    let prev := srDedupSlice f lo k
    let r := f (lo + k)
    if r ∈ prev then prev else prev ++ [r]

lemma srDedupSlice_nodup (f : ℕ → ℕ) (lo k : ℕ) : (srDedupSlice f lo k).Nodup := by
  induction k with
  | zero => simp [srDedupSlice]
  | succ k ih =>
    unfold srDedupSlice; dsimp only; split_ifs with h
    · exact ih
    · exact List.nodup_append.mpr ⟨ih, List.nodup_singleton _, fun x hx y hy => by
        simp only [List.mem_singleton] at hy; subst hy; exact fun heq => h (heq ▸ hx)⟩

lemma srDedupSlice_length_le (f : ℕ → ℕ) (lo k : ℕ) : (srDedupSlice f lo k).length ≤ k := by
  induction k with
  | zero => simp [srDedupSlice]
  | succ k ih =>
    by_cases h : f (lo + k) ∈ srDedupSlice f lo k
    · simp only [srDedupSlice, h, ↓reduceIte]; omega
    · simp only [srDedupSlice, h, ↓reduceIte, List.length_append, List.length_singleton]; omega

lemma srDedupSlice_mem_iff (f : ℕ → ℕ) (lo k r : ℕ) :
    r ∈ srDedupSlice f lo k ↔ ∃ p, lo ≤ p ∧ p < lo + k ∧ f p = r := by
  induction k with
  | zero => simp [srDedupSlice]; omega
  | succ k ih =>
    unfold srDedupSlice; dsimp only; split_ifs with h
    · rw [ih]; constructor
      · rintro ⟨p, h1, h2, h3⟩; exact ⟨p, h1, by omega, h3⟩
      · rintro ⟨p, h1, h2, h3⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp h2) with hlt | rfl
        · exact ⟨p, h1, hlt, h3⟩
        · exact ih.mp (h3 ▸ h)
    · rw [List.mem_append, List.mem_singleton, ih]; constructor
      · rintro (⟨p, h1, h2, h3⟩ | rfl)
        · exact ⟨p, h1, by omega, h3⟩
        · exact ⟨lo + k, by omega, by omega, rfl⟩
      · rintro ⟨p, h1, h2, h3⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp h2) with hlt | rfl
        · exact Or.inl ⟨p, h1, hlt, h3⟩
        · exact Or.inr h3.symm



/-- Cumulative reduced donor count after processing the first `s` slices. -/
def srReduceLOff (lOff : ℕ → ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | s + 1 => srReduceLOff lOff f s + (srDedupSlice f (lOff s) (lOff (s + 1) - lOff s)).length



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
# Shared-Rows Real Conflict Histograms, Multi-Test Phase Budget & Light-RAM Folder (`ModSrRealPhaseSub`)

1. **Pure-Math Demand Histogram & Mass/Folding Bounds (`srDemHist`)**:
   - `srDemHist inst eyMask wr v j δ`: exact count of `(i, d)` with `eyMask i j = true`,
     `d ∈ inst.E v i`, and `(inst.T i j - d) ≡ δ (mod 2^wr)`.
   - `srDemHist_sum_le`, `srDemHist_sum_le_capA`: exact mass bound `∑ δ, srDemHist ≤ ∑ i, |E(v,i)| ≤ capA`.
   - `srDemHist_fold_eq`: exact folding identity from full order `2^w` to any divisor order `2^wr | 2^w`.
2. **Multi-Test Phase Budget & Linear Batch Packing (`srRealPhase_group_bounds`, `srLinearBatchPacking_bound`)**:
   - `SrConflictEdge` & `srConflictEdgeToPhaseEdge`: exact `PhaseEdge nPts (2^w)` from folded
     demand histograms.
   - `srRealPhase_group_bounds`: full-order signed-visit bound, per-group reduced-order
     `∑_{τ ∈ G_b} 2^{w_b} * I_τ(ξ*) ≤ 2 * m * T_b`, and analytic batch multiplier sum
     `∑_{τ ∈ G_b} a_τ ≤ (1 + 2 * m) * |G_b|`.
   - `srLinearBatchPacking_bound`: exact two-cap packing bound
     `∑_i b_i ≤ 2 * N_rect + 2 * r * I_τ / (J_0 * A * S) ≤ (2 * C_B) * a_τ * N_rect`.
3. **Light-RAM Reduced-Order Histogram Folder (`srFoldHistModBody`, `srFoldHistMod_ends`)**:
   - Division-free Light-RAM folder reducing `H_FULL[0..nRows * Q)` modulo any divisor `R_DIV ∣ Q`
     into `H_RED[0..nRows * R_DIV)` in `O(nRows * Q)` steps.
-/

namespace APSPResearch.Modular.SharedRows

open Light
open scoped BigOperators

/-! ## 1. Pure-Math Demand Histogram, Mass Bound & Folding Identity -/

/-- Exact demand histogram at reduced order `2^wr`: count of `(i, d)` with `eyMask i j = true`,
`d ∈ inst.E v i`, and `(inst.T i j - d) ≡ δ (mod 2^wr)`. -/
def srDemHist {numR numI numJ w : ℕ}
    (inst : SrListInst numR numI numJ w)
    (eyMask : Fin numI → Fin numJ → Bool)
    (wr : ℕ) (v : Fin numR) (j : Fin numJ) (δ : ZMod (2 ^ wr)) : ℕ :=
  ∑ i : Fin numI,
    if eyMask i j = true then
      ((inst.E v i).filter fun d => ((inst.T i j - d).val : ZMod (2 ^ wr)) = δ).card
    else 0

lemma srDemHist_castHom_eq {w wr : ℕ} (hwr : wr ≤ w) (x : ZMod (2 ^ w)) :
    ((x.val : ℕ) : ZMod (2 ^ wr)) =
      ZMod.castHom (Nat.pow_dvd_pow 2 hwr) (ZMod (2 ^ wr)) x := by
  conv_rhs => rw [← ZMod.natCast_zmod_val x]
  simp

/-- **Demand Histogram Mass Bound**: summing `srDemHist` over all `δ : ZMod (2^wr)` is at most
the total row demand mass `∑ i, (inst.E v i).card`. -/
theorem srDemHist_sum_le {numR numI numJ w : ℕ}
    (inst : SrListInst numR numI numJ w)
    (eyMask : Fin numI → Fin numJ → Bool)
    (wr : ℕ) (v : Fin numR) (j : Fin numJ) :
    ∑ δ : ZMod (2 ^ wr), srDemHist inst eyMask wr v j δ ≤
      ∑ i : Fin numI, (inst.E v i).card := by
  unfold srDemHist
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hm : eyMask i j = true
  · simp only [hm, ↓reduceIte]
    have hcard := Finset.card_eq_sum_card_fiberwise
      (s := inst.E v i) (t := (Finset.univ : Finset (ZMod (2 ^ wr))))
      (f := fun d => ((inst.T i j - d).val : ZMod (2 ^ wr)))
      (fun _ _ => Finset.mem_univ _)
    omega
  · simp [hm]

/-- **Demand Histogram Cap Bound**: `∑ δ, srDemHist ≤ inst.capA`. -/
theorem srDemHist_sum_le_capA {numR numI numJ w : ℕ}
    (inst : SrListInst numR numI numJ w)
    (eyMask : Fin numI → Fin numJ → Bool)
    (wr : ℕ) (v : Fin numR) (j : Fin numJ) :
    ∑ δ : ZMod (2 ^ wr), srDemHist inst eyMask wr v j δ ≤ inst.capA :=
  le_trans (srDemHist_sum_le inst eyMask wr v j) (inst.hcapA v)

/-- **Exact Reduced-Order Folding Identity**: folding the full-order `2^w` demand histogram
modulo `2^wr` (`wr ≤ w`) reproduces `srDemHist inst eyMask wr`. -/
theorem srDemHist_fold_eq {numR numI numJ w wr : ℕ} (hwr : wr ≤ w)
    (inst : SrListInst numR numI numJ w)
    (eyMask : Fin numI → Fin numJ → Bool)
    (v : Fin numR) (j : Fin numJ) (δ : ZMod (2 ^ wr)) :
    srDemHist inst eyMask wr v j δ =
      ∑ c ∈ Finset.range (2 ^ (w - wr)),
        srDemHist inst eyMask w v j ((c * 2 ^ wr + δ.val : ℕ) : ZMod (2 ^ w)) := by
  unfold srDemHist
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hm : eyMask i j = true
  · simp only [hm, ↓reduceIte]
    have hpow : 2 ^ (w - wr) * 2 ^ wr = 2 ^ w := by rw [← pow_add, Nat.sub_add_cancel hwr]
    have hQr_pos : 0 < 2 ^ wr := Nat.two_pow_pos wr
    have hδ_lt : δ.val < 2 ^ wr := ZMod.val_lt δ
    have hbi_eq : ∀ c ∈ Finset.range (2 ^ (w - wr)),
        ((c * 2 ^ wr + δ.val : ℕ) : ZMod (2 ^ w)).val = c * 2 ^ wr + δ.val := by
      intro c hc
      rw [Finset.mem_range] at hc
      have hlt : c * 2 ^ wr + δ.val < 2 ^ w := by
        have h1 : (c + 1) * 2 ^ wr ≤ 2 ^ (w - wr) * 2 ^ wr := Nat.mul_le_mul_right _ hc
        rw [Nat.succ_mul, hpow] at h1; omega
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    have hcard := Finset.card_eq_sum_card_fiberwise
      (s := (inst.E v i).filter fun d => ((inst.T i j - d).val : ZMod (2 ^ wr)) = δ)
      (t := Finset.range (2 ^ (w - wr)))
      (f := fun d => (inst.T i j - d).val / 2 ^ wr)
      (fun d _ => by
        rw [Finset.mem_coe, Finset.mem_range]
        exact Nat.div_lt_of_lt_mul (by rw [mul_comm, hpow]; exact ZMod.val_lt _))
    rw [hcard]
    refine Finset.sum_congr rfl fun c hc => ?_
    congr 1; ext d
    simp only [Finset.mem_filter, ZMod.natCast_zmod_val]
    constructor
    · rintro ⟨⟨hdE, hmod⟩, hdiv⟩
      refine ⟨hdE, ?_⟩
      have hmod' : (inst.T i j - d).val % 2 ^ wr = δ.val := by
        have := congrArg ZMod.val hmod
        rwa [ZMod.val_natCast] at this
      apply ZMod.val_injective (2 ^ w)
      rw [hbi_eq c hc, ← hdiv, ← hmod', mul_comm, Nat.div_add_mod]
    · rintro ⟨hdE, heq⟩
      have hv_eq : (inst.T i j - d).val = c * 2 ^ wr + δ.val := by
        have := congrArg ZMod.val heq
        rwa [hbi_eq c hc] at this
      refine ⟨⟨hdE, ?_⟩, ?_⟩
      · apply ZMod.val_injective (2 ^ wr)
        rw [ZMod.val_natCast, hv_eq, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hδ_lt]
      · rw [hv_eq, mul_comm, Nat.mul_add_div hQr_pos, Nat.div_eq_of_lt hδ_lt, add_zero]
  · simp [hm]

/-! ## 2. Multi-Test Conflict Objective & `srRealPhase_group_bounds` -/

/-- A foreign conflict edge `e` between distinct physical points `src ≠ dst` in `Fin nPts`,
associated with receiver row `row`, column `col`, donor residue `l`, and tuple tag `tag`. -/
structure SrConflictEdge (nPts numR numI numJ w : ℕ) (Tag : Type*) where
  src : Fin nPts
  dst : Fin nPts
  hne : dst ≠ src
  row : Fin numR
  col : Fin numJ
  l : ZMod (2 ^ w)
  tag : Tag

/-- Convert a `SrConflictEdge` at reduced order `2^wr` (`wr ≤ w`) into a `PhaseEdge nPts (2^w)`
whose cost on phase difference `d = ξ dst - ξ src` is
`srDemHist inst eyMask wr e.row e.col (-l + d mod 2^wr)`. -/
def srConflictEdgeToPhaseEdge {nPts numR numI numJ w : ℕ} {Tag : Type*}
    (inst : SrListInst numR numI numJ w)
    (eyMask : Fin numI → Fin numJ → Bool)
    (wr : ℕ) (e : SrConflictEdge nPts numR numI numJ w Tag) :
    PhaseEdge nPts (2 ^ w) where
  a := e.dst
  b := e.src
  hne := e.hne
  cost d := srDemHist inst eyMask wr e.row e.col ((((-e.l).val + d.val : ℕ) : ZMod (2 ^ wr)))









/-! ## 4. Light-RAM Reduced-Order Histogram Folder (`srFoldHistModBody`) -/

/-- Inner loop of `srFoldHistModBody`: sums `H_FULL[v * Q + c * R_DIV + r]` over `c < Q / R_DIV`.
Registers: `1: Q, 2: R_DIV, 3: H_FULL, 4: H_RED, 5: v, 6: r, 7: acc, 8: off`. -/
def srFoldInnerStmt : Stmt :=
  .set 7 (k 0) ;; .set 8 (v 6) ;;
  .while (v 8 <' v 1)
    (.set 7 (v 7 +' M (v 3 +' v 5 *' v 1 +' v 8)) ;;
     .set 8 (v 8 +' v 2)) ;;
  .store (v 4 +' v 5 *' v 2 +' v 6) (v 7)

/-- Middle loop of `srFoldHistModBody`: iterates `r = 0 .. R_DIV - 1` for fixed row `v`. -/
def srFoldRowStmt : Stmt :=
  .set 6 (k 0) ;;
  .while (v 6 <' v 2)
    (srFoldInnerStmt ;; .set 6 (v 6 +' k 1))

/-- **Light-RAM Reduced-Order Histogram Folder (`srFoldHistModBody`)**:
Args (`0..4`): `0: nRows`, `1: Q`, `2: R_DIV`, `3: H_FULL`, `4: H_RED`.
Folds `H_FULL[0..nRows * Q)` modulo any divisor `R_DIV ∣ Q` into `H_RED[0..nRows * R_DIV)`
in `O(nRows * Q)` division-free Light-RAM steps. -/
def srFoldHistModBody : Stmt :=
  .set 5 (k 0) ;;
  .while (v 5 <' v 0)
    (srFoldRowStmt ;; .set 5 (v 5 +' k 1))

/-- Step budget for `srFoldHistModBody`: `O(nRows * Q)`. -/
def srFoldHistModSteps (nRows Q : ℕ) : ℕ :=
  80 * (nRows * Q + nRows + 1)

private lemma srFoldInner_ends {lim : Limits} {P : Program}
    {d nRows Q R_DIV qDiv H_FULL H_RED vIdx rIdx : ℕ} {loc μ : ℕ → ℤ}
    (h1 : loc 1 = (Q : ℤ)) (h2 : loc 2 = (R_DIV : ℤ))
    (h3 : loc 3 = (H_FULL : ℤ)) (h4 : loc 4 = (H_RED : ℤ))
    (h5 : loc 5 = (vIdx : ℤ)) (h6 : loc 6 = (rIdx : ℤ))
    (hv : vIdx < nRows) (hr : rIdx < R_DIV) (hQeq : Q = qDiv * R_DIV)
    (hsp_full : H_FULL + nRows * Q ≤ lim.space)
    (hsp_red : H_RED + nRows * R_DIV ≤ lim.space)
    (hspw : (lim.space : ℤ) ≤ lim.word)
    (hdisj : H_FULL + nRows * Q ≤ H_RED ∨ H_RED + nRows * R_DIV ≤ H_FULL)
    (hnonneg : ∀ c < qDiv, 0 ≤ μ (H_FULL + vIdx * Q + (c * R_DIV + rIdx)))
    (hsum_bound : (∑ c ∈ Finset.range qDiv, μ (H_FULL + vIdx * Q + (c * R_DIV + rIdx))) ≤ lim.word) :
    Ends lim P d srFoldInnerStmt ⟨loc, μ⟩ (28 * qDiv + 30) fun σ =>
      (∀ r < 7, σ.loc r = loc r) ∧
      σ.mem (H_RED + vIdx * R_DIV + rIdx) =
        ∑ c ∈ Finset.range qDiv, μ (H_FULL + vIdx * Q + (c * R_DIV + rIdx)) ∧
      (∀ a, a ≠ H_RED + vIdx * R_DIV + rIdx → σ.mem a = μ a) := by
  have hvQ : vIdx * Q + Q ≤ nRows * Q := by
    have := Nat.mul_le_mul_right Q hv; rw [Nat.succ_mul] at this; exact this
  have hvR : vIdx * R_DIV + R_DIV ≤ nRows * R_DIV := by
    have := Nat.mul_le_mul_right R_DIV hv; rw [Nat.succ_mul] at this; exact this
  unfold srFoldInnerStmt
  refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega)) (by light_time)
  set l1 := Function.update loc 7 (0 : ℤ)
  refine sr_setThen (rIdx : ℤ) ?_ (sr_gv_var (show l1 6 = (rIdx : ℤ) by simp [l1, h6])) (by light_time)
  set l2 := Function.update l1 8 (rIdx : ℤ)
  let pSum (c : ℕ) : ℤ := ∑ k ∈ Finset.range c, μ (H_FULL + vIdx * Q + (k * R_DIV + rIdx))
  have hpSum_bounds : ∀ c ≤ qDiv, 0 ≤ pSum c ∧ pSum c ≤ lim.word := by
    intro c hc
    have hnn : 0 ≤ pSum c := Finset.sum_nonneg fun k hk => hnonneg k (by rw [Finset.mem_range] at hk; omega)
    have hle : pSum c ≤ pSum qDiv := by
      dsimp only [pSum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hc)
        (fun k hk _ => hnonneg k (Finset.mem_range.mp hk))
    exact ⟨hnn, le_trans hle hsum_bound⟩
  let I (c : ℕ) (σ : State) : Prop :=
    c ≤ qDiv ∧ σ.mem = μ ∧ (∀ r < 7, σ.loc r = loc r) ∧
    σ.loc 7 = pSum c ∧ σ.loc 8 = ((c * R_DIV + rIdx : ℕ) : ℤ)
  refine Ends.pieceThen (T₁ := qDiv * (3 + 1 + 22) + (3 + 1)) (R := I qDiv)
    (Ends.whileConst I qDiv 22 ?s ?r ?d (by simp [Cond.cost, Expr.cost])) ?_
    (by simp only [Expr.cost]; omega)
  case s =>
    exact ⟨Nat.zero_le _, rfl,
      fun r hr' => by simp [l2, l1, Function.update_of_ne (by omega : r ≠ 8), Function.update_of_ne (by omega : r ≠ 7)],
      by simp [l2, l1, pSum], by simp [l2]⟩
  case r =>
    intro c ⟨locc, μc⟩ hc ⟨_, hmemc, hlocc, h7c, h8c⟩
    dsimp only at hmemc hlocc h7c h8c; subst μc
    have h1c := (hlocc 1 (by omega)).trans h1
    have h2c := (hlocc 2 (by omega)).trans h2
    have h3c := (hlocc 3 (by omega)).trans h3
    have h5c := (hlocc 5 (by omega)).trans h5
    have hcoff_lt : c * R_DIV + rIdx < Q := by
      have h1' : (c + 1) * R_DIV ≤ qDiv * R_DIV := Nat.mul_le_mul_right _ hc
      rw [Nat.succ_mul, ← hQeq] at h1'; omega
    refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h8c, h1c]; omega, ?_⟩
    have haddr : SrGives lim ⟨locc, μ⟩ (v 3 +' v 5 *' v 1 +' v 8) ((H_FULL + vIdx * Q + (c * R_DIV + rIdx) : ℕ) : ℤ) :=
      sr_gv_addN (sr_gv_addN (sr_gv_var h3c) (sr_gv_mulN (sr_gv_var h5c) (sr_gv_var h1c) (by omega)) (by omega))
        (sr_gv_var h8c) (by omega)
    have hload : SrGives lim ⟨locc, μ⟩ (M (v 3 +' v 5 *' v 1 +' v 8)) (μ (H_FULL + vIdx * Q + (c * R_DIV + rIdx))) :=
      sr_gv_load haddr (by omega) rfl
    have hpNext : pSum (c + 1) = pSum c + μ (H_FULL + vIdx * Q + (c * R_DIV + rIdx)) := by
      dsimp only [pSum]; rw [Finset.sum_range_succ]
    have hpb := hpSum_bounds (c + 1) hc
    have hadd7 : SrGives lim ⟨locc, μ⟩ (v 7 +' M (v 3 +' v 5 *' v 1 +' v 8)) (pSum (c + 1)) := by
      have hvload : Expr.val ⟨locc, μ⟩ (M (v 3 +' v 5 *' v 1 +' v 8)) =
          μ (H_FULL + vIdx * Q + (c * R_DIV + rIdx)) := hload.2
      refine ⟨⟨trivial, hload.1, ?_⟩, ?_⟩
      · rw [hvload]; simp only [Op.eval, Expr.val, h7c, ← hpNext, abs_le]; omega
      · change Op.eval Op.add (Expr.val ⟨locc, μ⟩ (v 7))
            (Expr.val ⟨locc, μ⟩ (M (v 3 +' v 5 *' v 1 +' v 8))) = pSum (c + 1)
        rw [hvload]; simp only [Op.eval, Expr.val, h7c, hpNext]
    refine sr_setThen (pSum (c + 1)) ?_ hadd7 (by simp only [Expr.cost]; omega)
    set locc1 := Function.update locc 7 (pSum (c + 1))
    have hnext_off : (c + 1) * R_DIV + rIdx = (c * R_DIV + rIdx) + R_DIV := by ring
    have hnext_le : (c + 1) * R_DIV + rIdx ≤ Q + R_DIV := by omega
    have hR_le_Q : R_DIV ≤ Q := by
      have : 1 ≤ qDiv := by omega
      have := Nat.mul_le_mul_right R_DIV this; omega
    have hadd8 : SrGives lim ⟨locc1, μ⟩ (v 8 +' v 2) (((c + 1) * R_DIV + rIdx : ℕ) : ℤ) := by
      rw [hnext_off]
      exact sr_gv_addN (sr_gv_var (show locc1 8 = ((c * R_DIV + rIdx : ℕ) : ℤ) by simp [locc1, h8c]))
        (sr_gv_var (show locc1 2 = (R_DIV : ℤ) by simp [locc1, h2c]))
        (by have : Q + R_DIV ≤ lim.space := by
              have h1' : Q ≤ nRows * Q := Nat.le_mul_of_pos_left Q (by omega)
              have h2' : R_DIV ≤ nRows * R_DIV := Nat.le_mul_of_pos_left R_DIV (by omega)
              rcases hdisj with h | h <;> omega
            omega)
    refine sr_set (((c + 1) * R_DIV + rIdx : ℕ) : ℤ) ?_ hadd8 (by simp only [Expr.cost]; omega)
    exact ⟨hc, rfl,
      fun r hr' => by simp [locc1, Function.update_of_ne (by omega : r ≠ 8), Function.update_of_ne (by omega : r ≠ 7), hlocc r hr'],
      by simp [locc1], by simp⟩
  case d =>
    intro ⟨locf, μf⟩ hI
    have ⟨_, _, hlocf, _, h8f⟩ := hI; dsimp only at hlocf h8f
    have h1f := (hlocf 1 (by omega)).trans h1
    exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h8f, h1f]; rw [hQeq]; omega, hI⟩
  rintro ⟨locf, μf⟩ ⟨_, hmemf, hlocf, h7f, _⟩
  dsimp only at hmemf hlocf h7f; subst μf
  have h2f := (hlocf 2 (by omega)).trans h2
  have h4f := (hlocf 4 (by omega)).trans h4
  have h5f := (hlocf 5 (by omega)).trans h5
  have h6f := (hlocf 6 (by omega)).trans h6
  have hdst : SrGives lim ⟨locf, μ⟩ (v 4 +' v 5 *' v 2 +' v 6) ((H_RED + vIdx * R_DIV + rIdx : ℕ) : ℤ) :=
    sr_gv_addN (sr_gv_addN (sr_gv_var h4f) (sr_gv_mulN (sr_gv_var h5f) (sr_gv_var h2f) (by omega)) (by omega))
      (sr_gv_var h6f) (by omega)
  refine sr_store (H_RED + vIdx * R_DIV + rIdx) (pSum qDiv) ?_ ⟨hdst, sr_gv_var h7f, by omega⟩
    (by simp only [Expr.cost]; omega)
  exact ⟨hlocf, by simp [pSum], fun a ha => by dsimp only; rw [Function.update_of_ne ha]⟩

private lemma srFoldRow_ends {lim : Limits} {P : Program}
    {d nRows Q R_DIV qDiv H_FULL H_RED vIdx : ℕ} {loc μ : ℕ → ℤ}
    (h1 : loc 1 = (Q : ℤ)) (h2 : loc 2 = (R_DIV : ℤ))
    (h3 : loc 3 = (H_FULL : ℤ)) (h4 : loc 4 = (H_RED : ℤ))
    (h5 : loc 5 = (vIdx : ℤ))
    (hv : vIdx < nRows) (hQeq : Q = qDiv * R_DIV)
    (hsp_full : H_FULL + nRows * Q ≤ lim.space)
    (hsp_red : H_RED + nRows * R_DIV ≤ lim.space)
    (hspw : (lim.space : ℤ) ≤ lim.word)
    (hdisj : H_FULL + nRows * Q ≤ H_RED ∨ H_RED + nRows * R_DIV ≤ H_FULL)
    (hnonneg : ∀ r < R_DIV, ∀ c < qDiv, 0 ≤ μ (H_FULL + vIdx * Q + (c * R_DIV + r)))
    (hsum_bound : ∀ r < R_DIV,
      (∑ c ∈ Finset.range qDiv, μ (H_FULL + vIdx * Q + (c * R_DIV + r))) ≤ lim.word) :
    Ends lim P d srFoldRowStmt ⟨loc, μ⟩ (28 * Q + 38 * R_DIV + 16) fun σ =>
      (∀ r < 6, σ.loc r = loc r) ∧
      (∀ r < R_DIV, σ.mem (H_RED + vIdx * R_DIV + r) =
        ∑ c ∈ Finset.range qDiv, μ (H_FULL + vIdx * Q + (c * R_DIV + r))) ∧
      (∀ a, a < H_RED + vIdx * R_DIV ∨ H_RED + vIdx * R_DIV + R_DIV ≤ a → σ.mem a = μ a) := by
  have hvR : vIdx * R_DIV + R_DIV ≤ nRows * R_DIV := by
    have := Nat.mul_le_mul_right R_DIV hv; rw [Nat.succ_mul] at this; exact this
  unfold srFoldRowStmt
  refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega)) (by light_time)
  let I (r : ℕ) (σ : State) : Prop :=
    r ≤ R_DIV ∧ (∀ k < 6, σ.loc k = loc k) ∧ σ.loc 6 = (r : ℤ) ∧
    (∀ r' < r, σ.mem (H_RED + vIdx * R_DIV + r') =
      ∑ c ∈ Finset.range qDiv, μ (H_FULL + vIdx * Q + (c * R_DIV + r'))) ∧
    (∀ a, a < H_RED + vIdx * R_DIV ∨ H_RED + vIdx * R_DIV + r ≤ a → σ.mem a = μ a)
  refine Ends.mono (T := R_DIV * (3 + 1 + (28 * qDiv + 34)) + (3 + 1)) (Q := I R_DIV)
    (Ends.whileConst I R_DIV (28 * qDiv + 34) ?s ?r ?d (by simp [Cond.cost, Expr.cost]))
    (by have hmul : R_DIV * (3 + 1 + (28 * qDiv + 34)) = 28 * (qDiv * R_DIV) + 38 * R_DIV := by ring
        rw [hmul, ← hQeq]; simp only [Expr.cost]; omega)
    (fun σ ⟨_, hloc, _, hdone, hpres⟩ => ⟨hloc, hdone, hpres⟩)
  case s =>
    exact ⟨Nat.zero_le _, fun k hk => by simp [Function.update_of_ne (by omega : k ≠ 6)],
      by simp, fun _ hr => by omega, fun _ _ => rfl⟩
  case r =>
    intro r ⟨locr, μr⟩ hr ⟨_, hlocr, h6r, hdone, hpres⟩
    dsimp only at hlocr h6r hdone hpres
    have h1r := (hlocr 1 (by omega)).trans h1
    have h2r := (hlocr 2 (by omega)).trans h2
    have h3r := (hlocr 3 (by omega)).trans h3
    have h4r := (hlocr 4 (by omega)).trans h4
    have h5r := (hlocr 5 (by omega)).trans h5
    refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h6r, h2r]; omega, ?_⟩
    have hμr_full : ∀ c < qDiv, μr (H_FULL + vIdx * Q + (c * R_DIV + r)) =
        μ (H_FULL + vIdx * Q + (c * R_DIV + r)) := fun c hc => by
      have hvQ : vIdx * Q + Q ≤ nRows * Q := by
        have := Nat.mul_le_mul_right Q hv; rw [Nat.succ_mul] at this; exact this
      have hcoff : c * R_DIV + r < Q := by
        have h1' : (c + 1) * R_DIV ≤ qDiv * R_DIV := Nat.mul_le_mul_right _ hc
        rw [Nat.succ_mul, ← hQeq] at h1'; omega
      exact hpres _ (by rcases hdisj with h | h <;> omega)
    refine sr_next (28 * qDiv + 30)
      (srFoldInner_ends (qDiv := qDiv) h1r h2r h3r h4r h5r h6r hv hr hQeq hsp_full hsp_red hspw hdisj
        (fun c hc => by rw [hμr_full c hc]; exact hnonneg r hr c hc)
        (by rw [Finset.sum_congr rfl fun c hc => hμr_full c (Finset.mem_range.mp hc)]; exact hsum_bound r hr))
      (by omega) ?_
    rintro ⟨loc1, μ1⟩ ⟨hloc1, hwr1, hpres1⟩
    dsimp only at hloc1 hwr1 hpres1
    have hwr1' : μ1 (H_RED + vIdx * R_DIV + r) =
        ∑ c ∈ Finset.range qDiv, μ (H_FULL + vIdx * Q + (c * R_DIV + r)) := by
      rw [hwr1]; exact Finset.sum_congr rfl fun c hc => hμr_full c (Finset.mem_range.mp hc)
    have h6_1 : loc1 6 = (r : ℤ) := (hloc1 6 (by omega)).trans h6r
    refine sr_set ((r + 1 : ℕ) : ℤ) ?_
      (sr_gv_addN (sr_gv_var h6_1) (sr_gv_const (c := 1) (by omega)) (by omega))
      (by simp only [Expr.cost]; omega)
    refine ⟨hr, fun k hk => by simp [Function.update_of_ne (by omega : k ≠ 6), hloc1 k (by omega), hlocr k hk],
      by simp, fun r' hr' => ?_, fun a ha => ?_⟩
    · dsimp only
      by_cases hrr' : r' = r
      · subst hrr'; exact hwr1'
      · rw [hpres1 _ (by omega)]; exact hdone r' (by omega)
    · dsimp only; rw [hpres1 a (by omega)]; exact hpres a (by omega)
  case d =>
    intro ⟨locf, μf⟩ hI
    have ⟨_, hlocf, h6f, _, _⟩ := hI; dsimp only at hlocf h6f
    exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h6f, (hlocf 2 (by omega)).trans h2]; omega, hI⟩

/-- **Exact Light-RAM Specification of `srFoldHistModBody` (`O(nRows * Q)` steps)**:
folds `H_FULL[0..nRows * Q)` modulo any divisor `R_DIV ∣ Q` (`0 < Q`) into
`H_RED[0..nRows * R_DIV)` in `srFoldHistModSteps nRows Q` steps, preserving all memory outside
`[H_RED, H_RED + nRows * R_DIV)`. -/
theorem srFoldHistMod_ends {lim : Limits} {P : Program}
    {d nRows Q R_DIV H_FULL H_RED : ℕ} {μ : ℕ → ℤ}
    (hQpos : 0 < Q) (hdvd : R_DIV ∣ Q)
    (hsp_full : H_FULL + nRows * Q ≤ lim.space)
    (hsp_red : H_RED + nRows * R_DIV ≤ lim.space)
    (hspw : (lim.space : ℤ) ≤ lim.word)
    (hdisj : H_FULL + nRows * Q ≤ H_RED ∨ H_RED + nRows * R_DIV ≤ H_FULL)
    (hnonneg : ∀ v < nRows, ∀ t < Q, 0 ≤ μ (H_FULL + v * Q + t))
    (hsum_bound : ∀ v < nRows, ∀ r < R_DIV,
      (∑ c ∈ Finset.range (Q / R_DIV), μ (H_FULL + v * Q + (c * R_DIV + r))) ≤ lim.word) :
    Ends lim P d srFoldHistModBody
      ⟨frame [(nRows : ℤ), (Q : ℤ), (R_DIV : ℤ), (H_FULL : ℤ), (H_RED : ℤ)], μ⟩
      (srFoldHistModSteps nRows Q) fun σ =>
        (∀ v < nRows, ∀ r < R_DIV,
          σ.mem (H_RED + v * R_DIV + r) =
            ∑ c ∈ Finset.range (Q / R_DIV), μ (H_FULL + v * Q + (c * R_DIV + r))) ∧
        (∀ a, a < H_RED ∨ H_RED + nRows * R_DIV ≤ a → σ.mem a = μ a) := by
  have hQeq : Q = (Q / R_DIV) * R_DIV := (Nat.div_mul_cancel hdvd).symm
  have hR_le_Q : R_DIV ≤ Q := Nat.le_of_dvd hQpos hdvd
  let initL : List ℤ := [(nRows : ℤ), (Q : ℤ), (R_DIV : ℤ), (H_FULL : ℤ), (H_RED : ℤ)]
  unfold srFoldHistModBody srFoldHistModSteps
  refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega)) (by light_time)
  let I (v : ℕ) (σ : State) : Prop :=
    v ≤ nRows ∧ (∀ k < 5, σ.loc k = frame initL k) ∧ σ.loc 5 = (v : ℤ) ∧
    (∀ v' < v, ∀ r < R_DIV,
      σ.mem (H_RED + v' * R_DIV + r) =
        ∑ c ∈ Finset.range (Q / R_DIV), μ (H_FULL + v' * Q + (c * R_DIV + r))) ∧
    (∀ a, a < H_RED ∨ H_RED + v * R_DIV ≤ a → σ.mem a = μ a)
  refine Ends.mono (T := nRows * (3 + 1 + (28 * Q + 38 * R_DIV + 22)) + (3 + 1)) (Q := I nRows)
    (Ends.whileConst I nRows (28 * Q + 38 * R_DIV + 22) ?s ?r ?d (by simp [Cond.cost, Expr.cost]))
    (by have h1 : 3 + 1 + (28 * Q + 38 * R_DIV + 22) ≤ 66 * Q + 26 := by omega
        have h2 : nRows * (3 + 1 + (28 * Q + 38 * R_DIV + 22)) ≤ nRows * (66 * Q + 26) :=
          Nat.mul_le_mul_left _ h1
        have h3 : nRows * (66 * Q + 26) = 66 * (nRows * Q) + 26 * nRows := by ring
        simp only [Expr.cost]; omega)
    (fun σ ⟨_, _, _, hdone, hpres⟩ => ⟨hdone, hpres⟩)
  case s =>
    exact ⟨Nat.zero_le _, fun k hk => by simp [Function.update_of_ne (by omega : k ≠ 5), initL],
      by simp, fun _ hv => by omega, fun _ _ => rfl⟩
  case r =>
    intro v ⟨locv, μv⟩ hv ⟨_, hlocv, h5v, hdone, hpres⟩
    dsimp only at hlocv h5v hdone hpres
    have h0v : locv 0 = (nRows : ℤ) := (hlocv 0 (by omega)).trans (by simp [initL, frame])
    have h1v : locv 1 = (Q : ℤ) := (hlocv 1 (by omega)).trans (by simp [initL, frame])
    have h2v : locv 2 = (R_DIV : ℤ) := (hlocv 2 (by omega)).trans (by simp [initL, frame])
    have h3v : locv 3 = (H_FULL : ℤ) := (hlocv 3 (by omega)).trans (by simp [initL, frame])
    have h4v : locv 4 = (H_RED : ℤ) := (hlocv 4 (by omega)).trans (by simp [initL, frame])
    have hvR : v * R_DIV + R_DIV ≤ nRows * R_DIV := by
      have := Nat.mul_le_mul_right R_DIV hv; rw [Nat.succ_mul] at this; exact this
    have hvQ : v * Q + Q ≤ nRows * Q := by
      have := Nat.mul_le_mul_right Q hv; rw [Nat.succ_mul] at this; exact this
    have hμv_full : ∀ r < R_DIV, ∀ c < Q / R_DIV,
        μv (H_FULL + v * Q + (c * R_DIV + r)) = μ (H_FULL + v * Q + (c * R_DIV + r)) := fun r hr c hc => by
      have hcoff : c * R_DIV + r < Q := by
        have h1' : (c + 1) * R_DIV ≤ (Q / R_DIV) * R_DIV := Nat.mul_le_mul_right _ hc
        rw [Nat.succ_mul, ← hQeq] at h1'; omega
      exact hpres _ (by rcases hdisj with h | h <;> omega)
    refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h5v, h0v]; omega, ?_⟩
    refine sr_next (28 * Q + 38 * R_DIV + 16)
      (srFoldRow_ends (qDiv := Q / R_DIV) h1v h2v h3v h4v h5v hv hQeq hsp_full hsp_red hspw hdisj
        (fun r hr c hc => by
          rw [hμv_full r hr c hc]
          have hcoff : c * R_DIV + r < Q := by
            have h1' : (c + 1) * R_DIV ≤ (Q / R_DIV) * R_DIV := Nat.mul_le_mul_right _ hc
            rw [Nat.succ_mul, ← hQeq] at h1'; omega
          exact hnonneg v hv (c * R_DIV + r) hcoff)
        (fun r hr => by
          rw [Finset.sum_congr rfl fun c hc => hμv_full r hr c (Finset.mem_range.mp hc)]
          exact hsum_bound v hv r hr))
      (by omega) ?_
    rintro ⟨loc1, μ1⟩ ⟨hloc1, hrow1, hpres1⟩
    dsimp only at hloc1 hrow1 hpres1
    have h5_1 : loc1 5 = (v : ℤ) := (hloc1 5 (by omega)).trans h5v
    have h1_w : (1 : ℤ) ≤ lim.word := by
      have : 1 ≤ nRows * Q := Nat.mul_pos (by omega) hQpos
      omega
    have hv1_w : ((v + 1 : ℕ) : ℤ) ≤ lim.word := by
      have : v + 1 ≤ nRows * Q := le_trans hv (Nat.le_mul_of_pos_right _ hQpos)
      omega
    refine sr_set ((v + 1 : ℕ) : ℤ) ?_
      (sr_gv_addN (sr_gv_var h5_1) (sr_gv_const (c := 1) h1_w) hv1_w)
      (by simp only [Expr.cost]; omega)
    refine ⟨hv, fun k hk => by simp [Function.update_of_ne (by omega : k ≠ 5), hloc1 k (by omega), hlocv k hk],
      by simp, fun v' hv' r hr => ?_, fun a ha => ?_⟩
    · dsimp only
      by_cases hvv' : v' = v
      · subst hvv'
        rw [hrow1 r hr]
        exact Finset.sum_congr rfl fun c hc => hμv_full r hr c (Finset.mem_range.mp hc)
      · have hv'_lt : v' < v := by omega
        have hv'R : v' * R_DIV + r < v * R_DIV := by
          have := Nat.mul_le_mul_right R_DIV hv'_lt; rw [Nat.succ_mul] at this; omega
        rw [hpres1 _ (by omega)]; exact hdone v' hv'_lt r hr
    · dsimp only
      have hmul_succ : (v + 1) * R_DIV = v * R_DIV + R_DIV := by ring
      rw [hmul_succ] at ha
      rw [hpres1 a (by omega)]; exact hpres a (by omega)
  case d =>
    intro ⟨locf, μf⟩ hI
    have ⟨_, hlocf, h5f, _, _⟩ := hI; dsimp only at hlocf h5f
    have h0f : locf 0 = (nRows : ℤ) := (hlocf 0 (by omega)).trans (by simp [initL, frame])
    exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h5f, h0f]; omega, hI⟩

/-- **Corollary: `srFoldHistModBody` folds `srDemHist` from `2^w` to `2^wr` (`wr ≤ w`)**. -/
theorem srFoldHistMod_demHist {lim : Limits} {P : Program}
    {d numR numI numJ w wr H_FULL H_RED : ℕ} (hwr : wr ≤ w)
    (inst : SrListInst numR numI numJ w)
    (eyMask : Fin numI → Fin numJ → Bool) {μ : ℕ → ℤ}
    (hFull : ∀ (v : Fin numR) (j : Fin numJ) (δ : ZMod (2 ^ w)),
      μ (H_FULL + (v.val * numJ + j.val) * 2 ^ w + δ.val) =
        (srDemHist inst eyMask w v j δ : ℤ))
    (hsp_full : H_FULL + (numR * numJ) * 2 ^ w ≤ lim.space)
    (hsp_red : H_RED + (numR * numJ) * 2 ^ wr ≤ lim.space)
    (hspw : (lim.space : ℤ) ≤ lim.word)
    (hcap_w : (inst.capA : ℤ) ≤ lim.word)
    (hdisj : H_FULL + (numR * numJ) * 2 ^ w ≤ H_RED ∨
      H_RED + (numR * numJ) * 2 ^ wr ≤ H_FULL) :
    Ends lim P d srFoldHistModBody
      ⟨frame [((numR * numJ : ℕ) : ℤ), ((2 ^ w : ℕ) : ℤ), ((2 ^ wr : ℕ) : ℤ),
              (H_FULL : ℤ), (H_RED : ℤ)], μ⟩
      (srFoldHistModSteps (numR * numJ) (2 ^ w)) fun σ =>
        (∀ (v : Fin numR) (j : Fin numJ) (δ : ZMod (2 ^ wr)),
          σ.mem (H_RED + (v.val * numJ + j.val) * 2 ^ wr + δ.val) =
            (srDemHist inst eyMask wr v j δ : ℤ)) ∧
        (∀ a, a < H_RED ∨ H_RED + (numR * numJ) * 2 ^ wr ≤ a → σ.mem a = μ a) := by
  have hdvd : 2 ^ wr ∣ 2 ^ w := Nat.pow_dvd_pow 2 hwr
  have hqdiv : 2 ^ w / 2 ^ wr = 2 ^ (w - wr) := by
    have hpow : 2 ^ (w - wr) * 2 ^ wr = 2 ^ w := by rw [← pow_add, Nat.sub_add_cancel hwr]
    rw [← hpow, Nat.mul_div_cancel _ (Nat.two_pow_pos wr)]
  have hrow_decomp : ∀ row < numR * numJ,
      ∃ (v : Fin numR) (j : Fin numJ), row = v.val * numJ + j.val := fun row hrow => by
    have hJ : 0 < numJ := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hrow; omega
    exact ⟨⟨row / numJ, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hrow)⟩,
      ⟨row % numJ, Nat.mod_lt _ hJ⟩, by dsimp only; rw [mul_comm, Nat.div_add_mod]⟩
  refine (srFoldHistMod_ends (Nat.two_pow_pos w) hdvd hsp_full hsp_red hspw hdisj ?_ ?_).mono le_rfl ?_
  · intro row hrow t ht
    obtain ⟨v, j, rfl⟩ := hrow_decomp row hrow
    have ht_eq : ((t : ZMod (2 ^ w)).val) = t := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt ht]
    have h := hFull v j (t : ZMod (2 ^ w))
    rw [ht_eq] at h; rw [h]; exact Int.natCast_nonneg _
  · intro row hrow r hr
    obtain ⟨v, j, rfl⟩ := hrow_decomp row hrow
    let δ : ZMod (2 ^ wr) := (r : ZMod (2 ^ wr))
    have hδ_val : δ.val = r := by dsimp only [δ]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hr]
    rw [hqdiv]
    have hsum_eq : (∑ c ∈ Finset.range (2 ^ (w - wr)),
          μ (H_FULL + (v.val * numJ + j.val) * 2 ^ w + (c * 2 ^ wr + r))) =
        (srDemHist inst eyMask wr v j δ : ℤ) := by
      rw [srDemHist_fold_eq hwr inst eyMask v j δ, Nat.cast_sum]
      refine Finset.sum_congr rfl fun c hc => ?_
      rw [Finset.mem_range] at hc
      have hpow : 2 ^ (w - wr) * 2 ^ wr = 2 ^ w := by rw [← pow_add, Nat.sub_add_cancel hwr]
      have hlt : c * 2 ^ wr + r < 2 ^ w := by
        have h1 : (c + 1) * 2 ^ wr ≤ 2 ^ (w - wr) * 2 ^ wr := Nat.mul_le_mul_right _ hc
        rw [Nat.succ_mul, hpow] at h1; omega
      have hval : ((c * 2 ^ wr + δ.val : ℕ) : ZMod (2 ^ w)).val = c * 2 ^ wr + r := by
        rw [hδ_val, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      have hf := hFull v j ((c * 2 ^ wr + δ.val : ℕ) : ZMod (2 ^ w))
      rwa [hval] at hf
    rw [hsum_eq]
    have hle : srDemHist inst eyMask wr v j δ ≤ inst.capA :=
      le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ δ))
        (srDemHist_sum_le_capA inst eyMask wr v j)
    exact le_trans (by exact_mod_cast hle) hcap_w
  · intro σ ⟨hred, hpres⟩
    refine ⟨fun v j δ => ?_, hpres⟩
    have hrow : v.val * numJ + j.val < numR * numJ := by
      have := Nat.mul_le_mul_right numJ v.isLt; rw [Nat.succ_mul] at this; have := j.isLt; omega
    have h1 := hred (v.val * numJ + j.val) hrow δ.val (ZMod.val_lt δ)
    rw [h1, hqdiv, srDemHist_fold_eq hwr inst eyMask v j δ, Nat.cast_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [Finset.mem_range] at hc
    have hpow : 2 ^ (w - wr) * 2 ^ wr = 2 ^ w := by rw [← pow_add, Nat.sub_add_cancel hwr]
    have hlt : c * 2 ^ wr + δ.val < 2 ^ w := by
      have h1' : (c + 1) * 2 ^ wr ≤ 2 ^ (w - wr) * 2 ^ wr := Nat.mul_le_mul_right _ hc
      rw [Nat.succ_mul, hpow] at h1'; have := ZMod.val_lt δ; omega
    have hval : ((c * 2 ^ wr + δ.val : ℕ) : ZMod (2 ^ w)).val = c * 2 ^ wr + δ.val := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    have hf := hFull v j ((c * 2 ^ wr + δ.val : ℕ) : ZMod (2 ^ w))
    rwa [hval] at hf

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Shared-Rows Real Conflict-Histogram Layout & Cost Table Materializer (`ModSrRealPhaseMat`)

1. `SrRealPhaseLayout`: memory layout and input specification for the real multi-test phase
   selector driver (`GRP_DESC`, `TESTS_DESC`, `H_RED`, `SRC`, `DST`, `HROW`, `SHIFT`,
   `RAW_COST`, `OFF`, `EDG`, `COST`, `CUR`, `PHASE_OUT`, `BUF`).
2. `srRealCostMatStmt` / `srRealCostMat_ends`: Stage 1 Light-RAM per-edge cost table
   materializer & group total computer (`O(m + Q * ∑_b E_b)` steps, division-free cyclic pointer).
-/

namespace APSPResearch.Modular.SharedRows

open Light
open scoped BigOperators

/-! ## 1. Layout & Memory Descriptor Bundle (`SrRealPhaseLayout`) -/

/-- Memory layout and input specification for the real multi-test phase selector driver
`srRealPhaseDriverBody`. -/
structure SrRealPhaseLayout (lim : Limits) (μ : ℕ → ℤ)
    (nPts numR numI numJ w m : ℕ) {Tag : Type*} [DecidableEq Tag]
    (inst : SrListInst numR numI numJ w)
    (eyMask : Fin numI → Fin numJ → Bool)
    (w_b : Fin m → ℕ)
    (E_b : Fin m → ℕ)
    (grpEdges : (b : Fin m) → Fin (E_b b) → SrConflictEdge nPts numR numI numJ w Tag)
    (GRP_DESC TESTS_DESC CUR PHASE_OUT BUF : ℕ) where
  hw_le : ∀ b : Fin m, w_b b ≤ w
  H_RED : Fin m → ℕ
  SRC : Fin m → ℕ
  DST : Fin m → ℕ
  HROW : Fin m → ℕ
  SHIFT : Fin m → ℕ
  RAW_COST : Fin m → ℕ
  OFF : Fin m → ℕ
  EDG : Fin m → ℕ
  COST : Fin m → ℕ
  hdesc : ∀ b : Fin m,
    μ (GRP_DESC + 11 * b.val) = (E_b b : ℤ) ∧
    μ (GRP_DESC + 11 * b.val + 1) = ((2 ^ (w_b b) : ℕ) : ℤ) ∧
    μ (GRP_DESC + 11 * b.val + 2) = (H_RED b : ℤ) ∧
    μ (GRP_DESC + 11 * b.val + 3) = (SRC b : ℤ) ∧
    μ (GRP_DESC + 11 * b.val + 4) = (DST b : ℤ) ∧
    μ (GRP_DESC + 11 * b.val + 5) = (HROW b : ℤ) ∧
    μ (GRP_DESC + 11 * b.val + 6) = (SHIFT b : ℤ) ∧
    μ (GRP_DESC + 11 * b.val + 7) = (RAW_COST b : ℤ) ∧
    μ (GRP_DESC + 11 * b.val + 8) = (OFF b : ℤ) ∧
    μ (GRP_DESC + 11 * b.val + 9) = (EDG b : ℤ) ∧
    μ (GRP_DESC + 11 * b.val + 10) = (COST b : ℤ)
  hHred : ∀ (b : Fin m) (v : Fin numR) (j : Fin numJ) (δ : ZMod (2 ^ (w_b b))),
    μ (H_RED b + (v.val * numJ + j.val) * 2 ^ (w_b b) + δ.val) =
      (srDemHist inst eyMask (w_b b) v j δ : ℤ)
  hSrc : ∀ (b : Fin m) (e : Fin (E_b b)), μ (SRC b + e.val) = ((grpEdges b e).src.val : ℤ)
  hDst : ∀ (b : Fin m) (e : Fin (E_b b)), μ (DST b + e.val) = ((grpEdges b e).dst.val : ℤ)
  hRow : ∀ (b : Fin m) (e : Fin (E_b b)),
    μ (HROW b + e.val) = (((grpEdges b e).row.val * numJ + (grpEdges b e).col.val : ℕ) : ℤ)
  hShift : ∀ (b : Fin m) (e : Fin (E_b b)),
    μ (SHIFT b + e.val) = (((-(grpEdges b e).l).val % 2 ^ (w_b b) : ℕ) : ℤ)
  hsp_gdesc : GRP_DESC + 11 * m ≤ lim.space
  hsp_tdesc : TESTS_DESC + 4 * m ≤ lim.space
  hsp_cur : CUR + nPts ≤ lim.space
  hsp_ph : PHASE_OUT + nPts ≤ lim.space
  hsp_buf : BUF + 2 ^ w ≤ lim.space
  hsp_hred : ∀ b : Fin m, H_RED b + (numR * numJ) * 2 ^ (w_b b) ≤ lim.space
  hsp_src : ∀ b : Fin m, SRC b + E_b b ≤ lim.space
  hsp_dst : ∀ b : Fin m, DST b + E_b b ≤ lim.space
  hsp_hrow : ∀ b : Fin m, HROW b + E_b b ≤ lim.space
  hsp_shift : ∀ b : Fin m, SHIFT b + E_b b ≤ lim.space
  hsp_rc : ∀ b : Fin m, RAW_COST b + E_b b * 2 ^ w ≤ lim.space
  hsp_off : ∀ b : Fin m, OFF b + nPts + 1 ≤ lim.space
  hsp_edg : ∀ b : Fin m, EDG b + 2 * E_b b ≤ lim.space
  hsp_cost : ∀ b : Fin m, COST b + E_b b * 2 ^ w ≤ lim.space
  hspw : (lim.space : ℤ) ≤ lim.word
  h2Q : ((2 * 2 ^ w : ℕ) : ℤ) ≤ lim.word
  hw11 : (11 : ℤ) ≤ lim.word
  hDmax_w : let tests := fun b e => srConflictEdgeToPhaseEdge inst eyMask (w_b b) (grpEdges b e)
    ((2 * 2 ^ multiTestMaxExp tests : ℕ) : ℤ) ≤ lim.word
  hcomb_w : let tests := fun b e => srConflictEdgeToPhaseEdge inst eyMask (w_b b) (grpEdges b e)
    (phaseTableSum (multiTestCombinedEdges tests) : ℤ) ≤ lim.word
  hdisj_ro : ∀ a,
    let ro := (GRP_DESC ≤ a ∧ a < GRP_DESC + 11 * m) ∨
      ∃ b : Fin m, (H_RED b ≤ a ∧ a < H_RED b + (numR * numJ) * 2 ^ (w_b b)) ∨
        (SRC b ≤ a ∧ a < SRC b + E_b b) ∨ (DST b ≤ a ∧ a < DST b + E_b b) ∨
        (HROW b ≤ a ∧ a < HROW b + E_b b) ∨ (SHIFT b ≤ a ∧ a < SHIFT b + E_b b)
    let rw := (TESTS_DESC ≤ a ∧ a < TESTS_DESC + 4 * m) ∨
      (CUR ≤ a ∧ a < CUR + nPts) ∨ (PHASE_OUT ≤ a ∧ a < PHASE_OUT + nPts) ∨
      (BUF ≤ a ∧ a < BUF + 2 ^ w) ∨
      ∃ b : Fin m, (RAW_COST b ≤ a ∧ a < RAW_COST b + E_b b * 2 ^ w) ∨
        (OFF b ≤ a ∧ a < OFF b + nPts + 1) ∨ (EDG b ≤ a ∧ a < EDG b + 2 * E_b b) ∨
        (COST b ≤ a ∧ a < COST b + E_b b * 2 ^ w)
    ¬ (ro ∧ rw)
  hdisj_tdesc : ∀ b : Fin m,
    (TESTS_DESC + 4 * m ≤ RAW_COST b ∨ RAW_COST b + E_b b * 2 ^ w ≤ TESTS_DESC) ∧
    (TESTS_DESC + 4 * m ≤ OFF b ∨ OFF b + nPts + 1 ≤ TESTS_DESC) ∧
    (TESTS_DESC + 4 * m ≤ EDG b ∨ EDG b + 2 * E_b b ≤ TESTS_DESC) ∧
    (TESTS_DESC + 4 * m ≤ COST b ∨ COST b + E_b b * 2 ^ w ≤ TESTS_DESC)
  hdisj_tdesc_sc :
    (TESTS_DESC + 4 * m ≤ CUR ∨ CUR + nPts ≤ TESTS_DESC) ∧
    (TESTS_DESC + 4 * m ≤ PHASE_OUT ∨ PHASE_OUT + nPts ≤ TESTS_DESC) ∧
    (TESTS_DESC + 4 * m ≤ BUF ∨ BUF + 2 ^ w ≤ TESTS_DESC)
  hdisj_ph_buf : PHASE_OUT + nPts ≤ BUF ∨ BUF + 2 ^ w ≤ PHASE_OUT
  hdisj_grp_rw : ∀ b₁ b₂ : Fin m,
    (b₁ ≠ b₂ → RAW_COST b₁ + E_b b₁ * 2 ^ w ≤ RAW_COST b₂ ∨ RAW_COST b₂ + E_b b₂ * 2 ^ w ≤ RAW_COST b₁) ∧
    (b₁ ≠ b₂ → OFF b₁ + nPts + 1 ≤ OFF b₂ ∨ OFF b₂ + nPts + 1 ≤ OFF b₁) ∧
    (b₁ ≠ b₂ → EDG b₁ + 2 * E_b b₁ ≤ EDG b₂ ∨ EDG b₂ + 2 * E_b b₂ ≤ EDG b₁) ∧
    (b₁ ≠ b₂ → COST b₁ + E_b b₁ * 2 ^ w ≤ COST b₂ ∨ COST b₂ + E_b b₂ * 2 ^ w ≤ COST b₁) ∧
    (RAW_COST b₁ + E_b b₁ * 2 ^ w ≤ OFF b₂ ∨ OFF b₂ + nPts + 1 ≤ RAW_COST b₁) ∧
    (RAW_COST b₁ + E_b b₁ * 2 ^ w ≤ EDG b₂ ∨ EDG b₂ + 2 * E_b b₂ ≤ RAW_COST b₁) ∧
    (RAW_COST b₁ + E_b b₁ * 2 ^ w ≤ COST b₂ ∨ COST b₂ + E_b b₂ * 2 ^ w ≤ RAW_COST b₁) ∧
    (OFF b₁ + nPts + 1 ≤ EDG b₂ ∨ EDG b₂ + 2 * E_b b₂ ≤ OFF b₁) ∧
    (OFF b₁ + nPts + 1 ≤ COST b₂ ∨ COST b₂ + E_b b₂ * 2 ^ w ≤ OFF b₁) ∧
    (EDG b₁ + 2 * E_b b₁ ≤ COST b₂ ∨ COST b₂ + E_b b₂ * 2 ^ w ≤ EDG b₁)
  hdisj_cur : ∀ b : Fin m,
    (CUR + nPts ≤ RAW_COST b ∨ RAW_COST b + E_b b * 2 ^ w ≤ CUR) ∧
    (CUR + nPts ≤ OFF b ∨ OFF b + nPts + 1 ≤ CUR) ∧
    (CUR + nPts ≤ EDG b ∨ EDG b + 2 * E_b b ≤ CUR) ∧
    (CUR + nPts ≤ COST b ∨ COST b + E_b b * 2 ^ w ≤ CUR)
  hdisj_ph : ∀ b : Fin m,
    (OFF b + nPts + 1 ≤ PHASE_OUT ∨ PHASE_OUT + nPts ≤ OFF b) ∧
    (EDG b + 2 * E_b b ≤ PHASE_OUT ∨ PHASE_OUT + nPts ≤ EDG b) ∧
    (COST b + E_b b * 2 ^ w ≤ PHASE_OUT ∨ PHASE_OUT + nPts ≤ COST b)
  hdisj_buf : ∀ b : Fin m,
    (OFF b + nPts + 1 ≤ BUF ∨ BUF + 2 ^ w ≤ OFF b) ∧
    (EDG b + 2 * E_b b ≤ BUF ∨ BUF + 2 ^ w ≤ EDG b) ∧
    (COST b + E_b b * 2 ^ w ≤ BUF ∨ BUF + 2 ^ w ≤ COST b)


/-! ## 2. Stage 1: Per-Edge Cost Table Materializer & Group Totals (`srRealCostMatStmt`) -/





end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-!
# R5 piece library: reduce-copy, one-cell dedup loop (`ModSr2HubPieceRedSlice`)

Part of the reduce-copy pass of the piece callee (`ModSr2HubPieceRed`). One `E` cell
`[lo, hi)` of the full-order child is copied to `ED_OUT + out` with its residues reduced through
`MOD_TAB` and deduplicated with the timestamped `SEEN` array (stamp `> SEEN[r]` for every `r`
on entry); every kept entry also gets its cell name `iv` in `E_I_OUT`. Same loop as
`srReduceLSliceLoop` (`ModSrRuntimeReduce`), plus the `E_I` store.

Locals: `4 MOD_TAB`, `9 E_I_OUT`, `10 ED_IN`, `12 ED_OUT`, `13 SEEN`, `24 iv`; `18 p`,
`19 hi`, `20 out`, `21 stamp`, `22 r`. Writes `18, 20, 22` only.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The one-cell dedup loop. -/
def sr2hprSliceStmt : Stmt :=
  .while (v 18 <' v 19)
    (.set 22 (M (v 4 +' M (v 10 +' v 18))) ;;
     .ite (M (v 13 +' v 22) =' v 21)
       .skip
       (.store (v 13 +' v 22) (v 21) ;;
        .store (v 12 +' v 20) (v 22) ;;
        .store (v 9 +' v 20) (v 24) ;;
        .set 20 (v 20 +' k 1)) ;;
     .set 18 (v 18 +' k 1))

lemma sr2hpr_seg_append {μ : ℕ → ℤ} {base off : ℕ} {L : List ℕ} {x : ℕ}
    (hseg : Seg μ (base + off) (L.map fun c : ℕ => (c : ℤ))) :
    Seg (Function.update μ (base + (off + L.length)) (x : ℤ)) (base + off)
      ((L ++ [x]).map fun c : ℕ => (c : ℤ)) := by
  rw [List.map_append, List.map_singleton]
  intro t ht
  by_cases hlt : t < L.length
  · rw [List.getElem_append_left (by simpa using hlt), Function.update_of_ne (by omega)]
    exact hseg t (by simpa using hlt)
  · have ht_eq : t = L.length := by simp at ht; omega
    subst ht_eq; rw [List.getElem_append_right (by simp)]
    have haddr : base + off + L.length = base + (off + L.length) := by omega
    rw [haddr, Function.update_self]; simp

set_option maxHeartbeats 2400000 in
theorem sr2hprSlice_ends {lim : Limits} {P : Program} {dp : ℕ}
    {MOD_TAB ED_IN ED_OUT E_I_OUT SEEN lo hi baseOut stamp qPrime iv : ℕ}
    {loc μ : ℕ → ℤ} {f : ℕ → ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw1 : (1 : ℤ) ≤ lim.word)
    (hlo_hi : lo ≤ hi) (hst_w : (stamp : ℤ) ≤ lim.word) (hiv_w : (iv : ℤ) ≤ lim.word)
    (hIn_sp : ED_IN + hi ≤ lim.space)
    (hOut_sp : ED_OUT + baseOut + (hi - lo) ≤ lim.space)
    (hEI_sp : E_I_OUT + baseOut + (hi - lo) ≤ lim.space)
    (hSeen_sp : SEEN + qPrime ≤ lim.space)
    (hf_lt : ∀ p, lo ≤ p → p < hi → f p < qPrime)
    (hmod_in : ∀ p, lo ≤ p → p < hi →
      0 ≤ μ (ED_IN + p) ∧ (μ (ED_IN + p)).toNat + MOD_TAB < lim.space ∧
      μ (MOD_TAB + (μ (ED_IN + p)).toNat) = (f p : ℤ))
    (hseen_init : ∀ r < qPrime, μ (SEEN + r) < (stamp : ℤ))
    (hdisj_seen_in : ∀ p, lo ≤ p → p < hi → ED_IN + p < SEEN ∨ SEEN + qPrime ≤ ED_IN + p)
    (hdisj_seen_mod : ∀ p, lo ≤ p → p < hi →
      MOD_TAB + (μ (ED_IN + p)).toNat < SEEN ∨ SEEN + qPrime ≤ MOD_TAB + (μ (ED_IN + p)).toNat)
    (hdisj_seen_out : ∀ k < hi - lo,
      ED_OUT + baseOut + k < SEEN ∨ SEEN + qPrime ≤ ED_OUT + baseOut + k)
    (hdisj_seen_ei : ∀ k < hi - lo,
      E_I_OUT + baseOut + k < SEEN ∨ SEEN + qPrime ≤ E_I_OUT + baseOut + k)
    (hdisj_out_ei : ED_OUT + baseOut + (hi - lo) ≤ E_I_OUT + baseOut ∨
      E_I_OUT + baseOut + (hi - lo) ≤ ED_OUT + baseOut)
    (hdisj_out_in : ∀ p, lo ≤ p → p < hi →
      ED_IN + p < ED_OUT + baseOut ∨ ED_OUT + baseOut + (hi - lo) ≤ ED_IN + p)
    (hdisj_ei_in : ∀ p, lo ≤ p → p < hi →
      ED_IN + p < E_I_OUT + baseOut ∨ E_I_OUT + baseOut + (hi - lo) ≤ ED_IN + p)
    (hdisj_out_mod : ∀ p, lo ≤ p → p < hi →
      MOD_TAB + (μ (ED_IN + p)).toNat < ED_OUT + baseOut ∨
      ED_OUT + baseOut + (hi - lo) ≤ MOD_TAB + (μ (ED_IN + p)).toNat)
    (hdisj_ei_mod : ∀ p, lo ≤ p → p < hi →
      MOD_TAB + (μ (ED_IN + p)).toNat < E_I_OUT + baseOut ∨
      E_I_OUT + baseOut + (hi - lo) ≤ MOD_TAB + (μ (ED_IN + p)).toNat)
    (hloc4 : loc 4 = (MOD_TAB : ℤ)) (hloc9 : loc 9 = (E_I_OUT : ℤ))
    (hloc10 : loc 10 = (ED_IN : ℤ))
    (hloc12 : loc 12 = (ED_OUT : ℤ)) (hloc13 : loc 13 = (SEEN : ℤ))
    (hloc18 : loc 18 = (lo : ℤ)) (hloc19 : loc 19 = (hi : ℤ))
    (hloc20 : loc 20 = (baseOut : ℤ)) (hloc21 : loc 21 = (stamp : ℤ))
    (hloc24 : loc 24 = (iv : ℤ)) :
    Ends lim P dp sr2hprSliceStmt ⟨loc, μ⟩ ((hi - lo) * 80 + 10) fun σ =>
      let res := srDedupSlice f lo (hi - lo)
      (∀ r, r ≠ 18 → r ≠ 20 → r ≠ 22 → σ.loc r = loc r) ∧
      σ.loc 20 = ((baseOut + res.length : ℕ) : ℤ) ∧
      Seg σ.mem (ED_OUT + baseOut) (res.map fun c : ℕ => (c : ℤ)) ∧
      (∀ t < res.length, σ.mem (E_I_OUT + baseOut + t) = (iv : ℤ)) ∧
      (∀ r < qPrime, σ.mem (SEEN + r) ≤ (stamp : ℤ)) ∧
      (∀ a, (a < SEEN ∨ SEEN + qPrime ≤ a) →
            (a < ED_OUT + baseOut ∨ ED_OUT + baseOut + res.length ≤ a) →
            (a < E_I_OUT + baseOut ∨ E_I_OUT + baseOut + res.length ≤ a) → σ.mem a = μ a) := by
  unfold sr2hprSliceStmt
  let len := hi - lo
  let I (k : ℕ) (σ : State) : Prop :=
    let cur := srDedupSlice f lo k
    k ≤ len ∧ (∀ r, r ≠ 18 → r ≠ 20 → r ≠ 22 → σ.loc r = loc r) ∧
    σ.loc 18 = ((lo + k : ℕ) : ℤ) ∧ σ.loc 20 = ((baseOut + cur.length : ℕ) : ℤ) ∧
    Seg σ.mem (ED_OUT + baseOut) (cur.map fun c : ℕ => (c : ℤ)) ∧
    (∀ t < cur.length, σ.mem (E_I_OUT + baseOut + t) = (iv : ℤ)) ∧
    (∀ r < qPrime, (r ∈ cur → σ.mem (SEEN + r) = (stamp : ℤ)) ∧
                   (r ∉ cur → σ.mem (SEEN + r) < (stamp : ℤ))) ∧
    (∀ a, (a < SEEN ∨ SEEN + qPrime ≤ a) →
          (a < ED_OUT + baseOut ∨ ED_OUT + baseOut + cur.length ≤ a) →
          (a < E_I_OUT + baseOut ∨ E_I_OUT + baseOut + cur.length ≤ a) → σ.mem a = μ a)
  refine (Ends.whileConst (Q := I len) I len 72 ?start ?round ?done
    (by simp [Cond.cost, Expr.cost]; omega)).mono le_rfl ?_
  case start =>
    refine ⟨Nat.zero_le _, fun _ _ _ _ => rfl, by simpa using hloc18, by simpa [srDedupSlice] using hloc20,
      by simp [srDedupSlice, Seg], fun t ht => by simp [srDedupSlice] at ht,
      fun r hr => ⟨fun h => by simp [srDedupSlice] at h, fun _ => hseen_init r hr⟩,
      fun _ _ _ _ => rfl⟩
  case round =>
    intro k ⟨lock, μk⟩ hk ⟨_, hloc_eq, h18k, h20k, hsegk, heik, hseenk, hpresk⟩
    dsimp only at hloc_eq h18k h20k hsegk heik hseenk hpresk
    set cur := srDedupSlice f lo k
    have hcur_le : cur.length ≤ k := srDedupSlice_length_le f lo k
    have h4k : lock 4 = (MOD_TAB : ℤ) := by rw [hloc_eq 4 (by omega) (by omega) (by omega), hloc4]
    have h9k : lock 9 = (E_I_OUT : ℤ) := by rw [hloc_eq 9 (by omega) (by omega) (by omega), hloc9]
    have h10k : lock 10 = (ED_IN : ℤ) := by rw [hloc_eq 10 (by omega) (by omega) (by omega), hloc10]
    have h12k : lock 12 = (ED_OUT : ℤ) := by rw [hloc_eq 12 (by omega) (by omega) (by omega), hloc12]
    have h13k : lock 13 = (SEEN : ℤ) := by rw [hloc_eq 13 (by omega) (by omega) (by omega), hloc13]
    have h19k : lock 19 = (hi : ℤ) := by rw [hloc_eq 19 (by omega) (by omega) (by omega), hloc19]
    have h21k : lock 21 = (stamp : ℤ) := by rw [hloc_eq 21 (by omega) (by omega) (by omega), hloc21]
    have h24k : lock 24 = (iv : ℤ) := by rw [hloc_eq 24 (by omega) (by omega) (by omega), hloc24]
    have hpk_lt : lo + k < hi := by omega
    have hfr_lt : f (lo + k) < qPrime := hf_lt (lo + k) (by omega) hpk_lt
    have hmi := hmod_in (lo + k) (by omega) hpk_lt
    have hin_eq : μk (ED_IN + (lo + k)) = μ (ED_IN + (lo + k)) :=
      hpresk _ (hdisj_seen_in (lo + k) (by omega) hpk_lt)
        (by rcases hdisj_out_in (lo + k) (by omega) hpk_lt with h | h <;> omega)
        (by rcases hdisj_ei_in (lo + k) (by omega) hpk_lt with h | h <;> omega)
    have hmod_eq : μk (MOD_TAB + (μ (ED_IN + (lo + k))).toNat) = (f (lo + k) : ℤ) := by
      rw [hpresk _ (hdisj_seen_mod (lo + k) (by omega) hpk_lt)
        (by rcases hdisj_out_mod (lo + k) (by omega) hpk_lt with h | h <;> omega)
        (by rcases hdisj_ei_mod (lo + k) (by omega) hpk_lt with h | h <;> omega)]
      exact hmi.2.2
    have hval_nn : 0 ≤ μ (ED_IN + (lo + k)) := hmi.1
    have hto_in : ((ED_IN : ℤ) + ((lo : ℤ) + (k : ℤ))).toNat = ED_IN + (lo + k) := by omega
    have hto_mod : ((MOD_TAB : ℤ) + μ (ED_IN + (lo + k))).toNat =
        MOD_TAB + (μ (ED_IN + (lo + k))).toNat := by omega
    refine ⟨by simp [Cond.Safe, Expr.Safe], by simp [Cond.Holds, Expr.val, h18k, h19k]; omega, ?_⟩
    refine sr_setToThen (f (lo + k) : ℤ) ?_
      ⟨by simp [Expr.Safe, Expr.val, Op.eval, Limits.Addr, h4k, h10k, h18k, hto_in, hin_eq,
            hto_mod, abs_le]; omega,
       by simp [Expr.val, Op.eval, h4k, h10k, h18k, hto_in, hin_eq, hto_mod, hmod_eq]⟩
      (by simp only [Expr.cost]; omega)
    set l1 := Function.update lock 22 (f (lo + k) : ℤ)
    have hto_seen : ((SEEN : ℤ) + (f (lo + k) : ℤ)).toNat = SEEN + f (lo + k) := by omega
    refine Ends.iteThen (fun hseen_eq => ?_) (fun hseen_ne => ?_)
      (by simp [l1, Cond.Safe, Expr.Safe, Expr.val, Op.eval, Limits.Addr, h13k, abs_le]; omega)
      (by simp only [Cond.cost, Expr.cost]; omega)
    · have hmem : f (lo + k) ∈ cur := by
        by_contra hnot
        have hlt := (hseenk (f (lo + k)) hfr_lt).2 hnot
        simp [l1, Cond.Holds, Expr.val, Op.eval, h13k, h21k, hto_seen] at hseen_eq
        omega
      have hsucc : srDedupSlice f lo (k + 1) = cur := by unfold srDedupSlice; simp [cur, hmem]
      refine Ends.skipThen ?_
      refine Ends.setLast ?_
        (by simp [l1, Expr.Safe, Expr.val, Op.eval, h18k, abs_le]; omega)
        (by simp only [Cond.cost, Expr.cost]; omega)
      refine ⟨by omega,
        fun r h18 h20 h22 => by
          dsimp only; rw [Function.update_of_ne h18]
          simp [l1, Function.update_of_ne h22, hloc_eq r h18 h20 h22],
        by simp [l1, Expr.val, Op.eval, h18k]; omega,
        by simp [l1, h20k, hsucc], by simpa [hsucc] using hsegk, by simpa [hsucc] using heik,
        by simpa [hsucc] using hseenk, by simpa [hsucc] using hpresk⟩
    · have hnotmem : f (lo + k) ∉ cur := fun hm =>
        hseen_ne (by simp [l1, Cond.Holds, Expr.val, Op.eval, h13k, h21k, hto_seen,
          (hseenk (f (lo + k)) hfr_lt).1 hm])
      have hsucc : srDedupSlice f lo (k + 1) = cur ++ [f (lo + k)] := by
        unfold srDedupSlice; simp [cur, hnotmem]
      refine Ends.seqAssoc ?_
      refine sr_storeToThen (SEEN + f (lo + k)) (stamp : ℤ) ?_
        (by simp [l1, Expr.Safe, Expr.val, Op.eval, h13k, h21k, abs_le]; omega)
        (by simp only [Cond.cost, Expr.cost]; omega)
      set μ1 := Function.update μk (SEEN + f (lo + k)) (stamp : ℤ)
      refine Ends.seqAssoc ?_
      refine sr_storeToThen (ED_OUT + (baseOut + cur.length)) (f (lo + k) : ℤ) ?_
        (by simp [l1, Expr.Safe, Expr.val, Op.eval, h12k, h20k, abs_le]; omega)
        (by simp only [Cond.cost, Expr.cost]; omega)
      set μ2 := Function.update μ1 (ED_OUT + (baseOut + cur.length)) (f (lo + k) : ℤ)
      refine Ends.seqAssoc ?_
      refine sr_storeToThen (E_I_OUT + (baseOut + cur.length)) (iv : ℤ) ?_
        (by simp [l1, Expr.Safe, Expr.val, Op.eval, h9k, h20k, h24k, abs_le]; omega)
        (by simp only [Cond.cost, Expr.cost]; omega)
      set μ3 := Function.update μ2 (E_I_OUT + (baseOut + cur.length)) (iv : ℤ)
      refine sr_setToThen ((baseOut + cur.length + 1 : ℕ) : ℤ) ?_
        (by simp [l1, Expr.Safe, Expr.val, Op.eval, h20k, abs_le]; omega)
        (by simp only [Cond.cost, Expr.cost]; omega)
      set l2 := Function.update l1 20 ((baseOut + cur.length + 1 : ℕ) : ℤ)
      refine Ends.setLast ?_
        (by simp [l2, l1, Expr.Safe, Expr.val, Op.eval, h18k, abs_le]; omega)
        (by simp only [Cond.cost, Expr.cost]; omega)
      have hdisj_cur := hdisj_seen_out cur.length (by omega)
      have hdisj_cur' := hdisj_seen_ei cur.length (by omega)
      refine ⟨by omega,
        fun r h18 h20 h22 => by
          dsimp only; rw [Function.update_of_ne h18]
          simp [l2, l1, Function.update_of_ne h20, Function.update_of_ne h22,
            hloc_eq r h18 h20 h22],
        by simp [l2, l1, Expr.val, Op.eval, h18k]; omega,
        by simp [l2, hsucc]; omega,
        ?_, ?_, ?_, ?_⟩
      · rw [hsucc]
        have hseg1 : Seg μ1 (ED_OUT + baseOut) (cur.map fun c : ℕ => (c : ℤ)) := by
          intro t ht
          have ht' : t < cur.length := by simpa using ht
          have hd := hdisj_seen_out t (by omega)
          dsimp only [μ1]
          rw [Function.update_of_ne (by omega)]
          exact hsegk t ht
        intro t ht
        dsimp only [μ3]
        rw [Function.update_of_ne (by simp at ht; omega)]
        exact sr2hpr_seg_append hseg1 t ht
      · intro t ht
        rw [hsucc, List.length_append, List.length_singleton] at ht
        dsimp only [μ3]
        by_cases hte : t = cur.length
        · subst hte; rw [show E_I_OUT + baseOut + cur.length = E_I_OUT + (baseOut + cur.length) by omega,
            Function.update_self]
        · have hd := hdisj_seen_ei t (by omega)
          rw [Function.update_of_ne (by omega)]
          dsimp only [μ2, μ1]
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact heik t (by omega)
      · intro r hr
        have hne_out : SEEN + r ≠ ED_OUT + (baseOut + cur.length) := by omega
        have hne_ei : SEEN + r ≠ E_I_OUT + (baseOut + cur.length) := by omega
        dsimp only [μ3, μ2, μ1]; rw [Function.update_of_ne hne_ei, Function.update_of_ne hne_out, hsucc]
        by_cases hrf : r = f (lo + k)
        · subst hrf; rw [Function.update_self]; exact ⟨fun _ => rfl, fun h => absurd (by simp) h⟩
        · rw [Function.update_of_ne (by omega)]
          have hmem_iff : r ∈ cur ++ [f (lo + k)] ↔ r ∈ cur := by simp [hrf]
          rw [hmem_iff]; exact hseenk r hr
      · intro a ha1 ha2 ha3
        rw [hsucc, List.length_append, List.length_singleton] at ha2 ha3
        dsimp only [μ3, μ2, μ1]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)]
        exact hpresk a ha1 (by omega) (by omega)
  case done =>
    intro ⟨locf, μf⟩ hI
    have ⟨_, hlocf, h18f, _, _, _, _, _⟩ := hI; dsimp only at hlocf h18f
    have h19f : locf 19 = (hi : ℤ) := by rw [hlocf 19 (by omega) (by omega) (by omega), hloc19]
    exact ⟨by simp [Cond.Safe, Expr.Safe], by simp [Cond.Holds, Expr.val, h18f, h19f]; omega, hI⟩
  rintro ⟨locf, μf⟩ ⟨_, hlocf, _, h20f, hsegf, heif, hseenf, hpresf⟩
  refine ⟨hlocf, h20f, hsegf, heif, fun r hr => ?_, hpresf⟩
  by_cases hm : r ∈ srDedupSlice f lo len
  · exact le_of_eq ((hseenf r hr).1 hm)
  · exact le_of_lt ((hseenf r hr).2 hm)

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
# R5 piece library: reduce-copy, the cell loop (`ModSr2HubPieceRedCells`)

Part of the reduce-copy pass (`ModSr2HubPieceRed`). The full-order child `E` is given by cells
`c = u·nI + i` (row `u`, name `i`), cell `c` at `[cOff c, cOff (c+1))` of `ED_IN`. The loop runs
`sr2hprSliceStmt` on every cell with stamp `c + 1`, so the reduced, deduplicated residues of cell
`c` land at `ED_OUT + outOff c` (with `outOff = srReduceLOff cOff f`), each with its name `i` in
`E_I_OUT`, and writes the row offsets `E_OFF_OUT[u] = outOff (u·nI)` for `u ≤ nR`.

Locals: `0 N = nR·nI`, `2 nI`, `4 MOD`, `7 CELL_OFF`, `8 E_OFF_OUT`, `9 E_I_OUT`, `10 ED_IN`,
`12 ED_OUT`, `13 SEEN`; scratch `18..25` (`23` row, `24` name, `25` cell).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## Pure helpers -/

lemma sr2hpr_mono_le {c : ℕ → ℕ} {N : ℕ} (hmono : ∀ idx < N, c idx ≤ c (idx + 1)) :
    ∀ {a b : ℕ}, a ≤ b → b ≤ N → c a ≤ c b := by
  intro a b hab hbN
  induction b with
  | zero => rw [Nat.le_zero.mp hab]
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact le_trans (ih (by omega) (by omega)) (hmono b (by omega))

lemma sr2hpr_out_mono (c : ℕ → ℕ) (f : ℕ → ℕ) {a b : ℕ} (hab : a ≤ b) :
    srReduceLOff c f a ≤ srReduceLOff c f b := by
  induction b with
  | zero => rw [Nat.le_zero.mp hab]
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact le_trans (ih (by omega)) (by simp only [srReduceLOff]; omega)

lemma sr2hpr_out_le {c : ℕ → ℕ} (f : ℕ → ℕ) {N : ℕ} (h0 : c 0 = 0)
    (hmono : ∀ idx < N, c idx ≤ c (idx + 1)) : ∀ k ≤ N, srReduceLOff c f k ≤ c k := by
  intro k hk
  induction k with
  | zero => simp [srReduceLOff, h0]
  | succ k ih =>
    have h1 := ih (by omega)
    have h2 := srDedupSlice_length_le f (c k) (c (k + 1) - c k)
    have h3 := hmono k (by omega)
    simp only [srReduceLOff]; omega

lemma sr2hpr_sum_diff {c : ℕ → ℕ} {N : ℕ} (hmono : ∀ idx < N, c idx ≤ c (idx + 1)) :
    ∀ n ≤ N, ∑ i ∈ Finset.range n, (c (i + 1) - c i) = c n - c 0 := by
  intro n hn
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih (by omega)]
    have h1 := hmono n (by omega)
    have h2 := sr2hpr_mono_le hmono (Nat.zero_le n) (by omega : n ≤ N)
    omega

lemma sr2hpr_divmod_uniq {nI u i u' i' : ℕ} (hi : i < nI) (hi' : i' < nI)
    (h : u * nI + i = u' * nI + i') : u = u' ∧ i = i' := by
  have hpos : 0 < nI := by omega
  have h1 : (u * nI + i) / nI = u := by
    rw [mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hi, add_zero]
  have h2 : (u' * nI + i') / nI = u' := by
    rw [mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hi', add_zero]
  have hu : u = u' := by rw [← h1, ← h2, h]
  subst hu; exact ⟨rfl, by omega⟩

lemma sr2hpr_cell_lt {nR nI u i : ℕ} (hu : u < nR) (hi : i < nI) : u * nI + i < nR * nI := by
  have := Nat.mul_le_mul_right nI (Nat.succ_le_of_lt hu); rw [Nat.succ_mul] at this; omega

/-- The cell facts: the reduced dedup list of cell `c` sits at `ED_OUT + outOff c`, each entry
with name `i` in `E_I_OUT`. -/
def Sr2hprCellOK (m : ℕ → ℤ) (cOff : ℕ → ℕ) (f : ℕ → ℕ) (E_I_OUT ED_OUT c i : ℕ) : Prop :=
  Seg m (ED_OUT + srReduceLOff cOff f c)
      ((srDedupSlice f (cOff c) (cOff (c + 1) - cOff c)).map fun x : ℕ => (x : ℤ)) ∧
  ∀ t < (srDedupSlice f (cOff c) (cOff (c + 1) - cOff c)).length,
    m (E_I_OUT + srReduceLOff cOff f c + t) = (i : ℤ)

/-! ## The loop -/

def sr2hprCellsStmt : Stmt :=
  .store (v 8) (k 0) ;;
  .set 20 (k 0) ;; .set 23 (k 0) ;; .set 24 (k 0) ;; .set 25 (k 0) ;;
  .while (v 25 <' v 0)
    (.set 18 (M (v 7 +' v 25)) ;;
     .set 19 (M (v 7 +' v 25 +' k 1)) ;;
     .set 21 (v 25 +' k 1) ;;
     sr2hprSliceStmt ;;
     .set 25 (v 25 +' k 1) ;;
     .set 24 (v 24 +' k 1) ;;
     .ite (v 24 =' v 2)
       (.set 24 (k 0) ;; .set 23 (v 23 +' k 1) ;; .store (v 8 +' v 23) (v 20))
       .skip)

set_option maxHeartbeats 4000000 in
theorem sr2hprCells_ends {lim : Limits} {P : Program} {dp : ℕ}
    {N nR nI Q qP MOD CELL_OFF E_OFF_OUT E_I_OUT ED_IN ED_OUT SEEN : ℕ}
    {cOff : ℕ → ℕ} {loc μ : ℕ → ℤ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw1 : (1 : ℤ) ≤ lim.word)
    (hN : N = nR * nI) (hnI : 0 < nI) (hqP : 0 < qP)
    (hc0 : cOff 0 = 0) (hcmono : ∀ idx < N, cOff idx ≤ cOff (idx + 1))
    (hcmem : ∀ idx ≤ N, μ (CELL_OFF + idx) = (cOff idx : ℤ))
    (hEv : ∀ p < cOff N, 0 ≤ μ (ED_IN + p) ∧ μ (ED_IN + p) < (Q : ℤ))
    (hmod : ∀ x < Q, μ (MOD + x) = ((x % qP : ℕ) : ℤ))
    (hseen0 : ∀ r < qP, μ (SEEN + r) ≤ 0)
    (hL1 : CELL_OFF + N + 1 ≤ E_OFF_OUT) (hL2 : ED_IN + cOff N ≤ E_OFF_OUT)
    (hL3 : MOD + Q ≤ E_OFF_OUT) (hL4 : E_OFF_OUT + nR + 1 ≤ E_I_OUT)
    (hL5 : E_I_OUT + cOff N ≤ ED_OUT) (hL6 : ED_OUT + cOff N ≤ SEEN)
    (hL7 : SEEN + qP ≤ lim.space)
    (h0 : loc 0 = (N : ℤ)) (h2 : loc 2 = (nI : ℤ)) (h4 : loc 4 = (MOD : ℤ))
    (h7 : loc 7 = (CELL_OFF : ℤ)) (h8 : loc 8 = (E_OFF_OUT : ℤ)) (h9 : loc 9 = (E_I_OUT : ℤ))
    (h10 : loc 10 = (ED_IN : ℤ)) (h12 : loc 12 = (ED_OUT : ℤ)) (h13 : loc 13 = (SEEN : ℤ)) :
    let f : ℕ → ℕ := fun p => (μ (ED_IN + p)).toNat % qP
    Ends lim P dp sr2hprCellsStmt ⟨loc, μ⟩ (110 * N + 80 * cOff N + 20) fun σ =>
      (∀ r, (r < 18 ∨ 25 < r) → σ.loc r = loc r) ∧
      σ.loc 20 = (srReduceLOff cOff f N : ℤ) ∧
      (∀ u < nR, ∀ i < nI, Sr2hprCellOK σ.mem cOff f E_I_OUT ED_OUT (u * nI + i) i) ∧
      (∀ u ≤ nR, σ.mem (E_OFF_OUT + u) = (srReduceLOff cOff f (u * nI) : ℤ)) ∧
      (∀ a, (a < E_OFF_OUT ∨ SEEN + qP ≤ a) → σ.mem a = μ a) := by
  intro f
  have hcN : ∀ {a}, a ≤ N → cOff a ≤ cOff N := fun ha => sr2hpr_mono_le hcmono ha le_rfl
  have houtc : ∀ k ≤ N, srReduceLOff cOff f k ≤ cOff k := sr2hpr_out_le f hc0 hcmono
  have hNsp : N + 1 ≤ lim.space := by omega
  unfold sr2hprCellsStmt
  refine sr_storeToThen E_OFF_OUT 0 ?_
    ⟨trivial, by simp [Expr.val, h8], by simp [Expr.Safe]; omega, rfl, by omega⟩
    (by simp only [Expr.cost]; omega)
  refine sr_setToThen 0 ?_ ⟨by simp [Expr.Safe]; omega, rfl⟩ (by simp only [Expr.cost]; omega)
  refine sr_setToThen 0 ?_ ⟨by simp [Expr.Safe]; omega, rfl⟩ (by simp only [Expr.cost]; omega)
  refine sr_setToThen 0 ?_ ⟨by simp [Expr.Safe]; omega, rfl⟩ (by simp only [Expr.cost]; omega)
  refine sr_setToThen 0 ?_ ⟨by simp [Expr.Safe]; omega, rfl⟩ (by simp only [Expr.cost]; omega)
  set μ0 := Function.update μ E_OFF_OUT 0 with hμ0
  set loc0 := Function.update (Function.update (Function.update (Function.update loc 20 0) 23 0)
    24 0) 25 0 with hloc0
  let I (idx : ℕ) (σ : State) : Prop :=
    idx ≤ N ∧ (∃ vr iv : ℕ, idx = vr * nI + iv ∧ iv < nI ∧ σ.loc 23 = (vr : ℤ) ∧
      σ.loc 24 = (iv : ℤ) ∧ ∀ u ≤ vr, σ.mem (E_OFF_OUT + u) = (srReduceLOff cOff f (u * nI) : ℤ)) ∧
    σ.loc 25 = (idx : ℤ) ∧ σ.loc 20 = (srReduceLOff cOff f idx : ℤ) ∧
    (∀ r, (r < 18 ∨ 25 < r) → σ.loc r = loc r) ∧
    (∀ u i, i < nI → u * nI + i < idx → Sr2hprCellOK σ.mem cOff f E_I_OUT ED_OUT (u * nI + i) i) ∧
    (∀ r < qP, σ.mem (SEEN + r) ≤ (idx : ℤ)) ∧
    (∀ a, (a < E_OFF_OUT ∨ SEEN + qP ≤ a) → σ.mem a = μ a)
  refine (Ends.while (Q := fun σ => I N σ) I N (fun i => (cOff (i + 1) - cOff i) * 80 + 100)
    ?start ?round ?done).mono ?cost ?post
  case start =>
    refine ⟨Nat.zero_le _, ⟨0, 0, by simp, hnI, by simp [loc0], by simp [loc0], fun u hu => ?_⟩,
      by simp [loc0], by simp [loc0, srReduceLOff], fun r hr => ?_,
      fun u i _ h => absurd h (by omega), fun r hr => ?_, fun a ha => ?_⟩
    · rw [Nat.le_zero.mp hu]; simp [μ0, srReduceLOff]
    · simp only [loc0]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    · simp only [μ0]; rw [Function.update_of_ne (by omega)]; exact_mod_cast hseen0 r hr
    · simp only [μ0]; rw [Function.update_of_ne (by omega)]
  case round =>
    intro idx ⟨lock, μk⟩ hidx ⟨_, ⟨vr, iv, hdec, hiv, h23k, h24k, hrows⟩, h25k, h20k, hlocf, hcells,
      hseen, hfr⟩
    dsimp only at h23k h24k hrows h25k h20k hlocf hcells hseen hfr
    have hl : ∀ r, (r < 18 ∨ 25 < r) → lock r = loc r := hlocf
    have h0k : lock 0 = (N : ℤ) := by rw [hl 0 (by omega), h0]
    have h2k : lock 2 = (nI : ℤ) := by rw [hl 2 (by omega), h2]
    have h4k : lock 4 = (MOD : ℤ) := by rw [hl 4 (by omega), h4]
    have h7k : lock 7 = (CELL_OFF : ℤ) := by rw [hl 7 (by omega), h7]
    have h8k : lock 8 = (E_OFF_OUT : ℤ) := by rw [hl 8 (by omega), h8]
    have h9k : lock 9 = (E_I_OUT : ℤ) := by rw [hl 9 (by omega), h9]
    have h10k : lock 10 = (ED_IN : ℤ) := by rw [hl 10 (by omega), h10]
    have h12k : lock 12 = (ED_OUT : ℤ) := by rw [hl 12 (by omega), h12]
    have h13k : lock 13 = (SEEN : ℤ) := by rw [hl 13 (by omega), h13]
    set lo := cOff idx with hlo
    set hi := cOff (idx + 1) with hhi
    have hlohi : lo ≤ hi := hcmono idx hidx
    have hhiN : hi ≤ cOff N := hcN (by omega)
    have hm_lo : μk (CELL_OFF + idx) = (lo : ℤ) := by rw [hfr _ (Or.inl (by omega))]; exact hcmem idx (by omega)
    have hm_hi : μk (CELL_OFF + idx + 1) = (hi : ℤ) := by
      rw [hfr _ (Or.inl (by omega)), show CELL_OFF + idx + 1 = CELL_OFF + (idx + 1) by omega]
      exact hcmem (idx + 1) (by omega)
    refine ⟨by simp [Cond.Safe, Expr.Safe], by simp [Cond.Holds, Expr.val, h25k, h0k]; omega, ?_⟩
    refine sr_setToThen (lo : ℤ) ?_
      ⟨by simp [Expr.Safe, Expr.val, Op.eval, Limits.Addr, h7k, h25k, abs_le]; omega,
       by simp [Expr.val, Op.eval, h7k, h25k]; exact_mod_cast hm_lo⟩
      (by simp only [Expr.cost]; omega)
    refine sr_setToThen (hi : ℤ) ?_
      ⟨by simp [Expr.Safe, Expr.val, Op.eval, Limits.Addr, h7k, h25k, abs_le]; omega,
       by
        simp only [Expr.val, Op.eval, Function.update_of_ne (show (25 : ℕ) ≠ 18 by omega),
          Function.update_of_ne (show (7 : ℕ) ≠ 18 by omega), h7k, h25k, Nat.cast_one]
        rw [show ((CELL_OFF : ℤ) + (idx : ℤ) + 1).toNat = CELL_OFF + idx + 1 by omega]
        exact hm_hi⟩
      (by simp only [Expr.cost]; omega)
    refine sr_setToThen ((idx + 1 : ℕ) : ℤ) ?_
      ⟨by simp [Expr.Safe, Expr.val, Op.eval, h25k, abs_le]; omega,
       by simp [Expr.val, Op.eval, h25k]⟩
      (by simp only [Expr.cost]; omega)
    set l3 := Function.update (Function.update (Function.update lock 18 (lo : ℤ)) 19 (hi : ℤ)) 21
      ((idx + 1 : ℕ) : ℤ) with hl3
    have hl3r : ∀ r, r ≠ 18 → r ≠ 19 → r ≠ 21 → l3 r = lock r := fun r a b c => by
      simp only [hl3]; rw [Function.update_of_ne c, Function.update_of_ne b, Function.update_of_ne a]
    have hout_le : srReduceLOff cOff f idx + (hi - lo) ≤ cOff N := by
      have := houtc idx (by omega); omega
    have hED : ∀ p, lo ≤ p → p < hi → μk (ED_IN + p) = μ (ED_IN + p) := fun p _ hp =>
      hfr _ (Or.inl (by omega))
    have hEv' : ∀ p, lo ≤ p → p < hi → 0 ≤ μ (ED_IN + p) ∧ μ (ED_IN + p) < (Q : ℤ) :=
      fun p _ hp => hEv p (by omega)
    refine sr_next (((hi - lo) * 80 + 10))
      (sr2hprSlice_ends (lim := lim) (P := P) (dp := dp) (MOD_TAB := MOD) (ED_IN := ED_IN)
        (ED_OUT := ED_OUT) (E_I_OUT := E_I_OUT) (SEEN := SEEN) (lo := lo) (hi := hi)
        (baseOut := srReduceLOff cOff f idx) (stamp := idx + 1) (qPrime := qP) (iv := iv) (loc := l3) (μ := μk)
        (f := f) hsw hw1 hlohi (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun p hp1 hp2 => Nat.mod_lt _ hqP)
        (fun p hp1 hp2 => by
          have hv := hEv' p hp1 hp2
          rw [hED p hp1 hp2]
          refine ⟨hv.1, by omega, ?_⟩
          rw [hfr _ (Or.inl (by omega))]
          exact hmod _ (by omega))
        (fun r hr => by have := hseen r hr; push_cast; omega)
        (fun p _ hp => Or.inl (by omega))
        (fun p hp1 hp2 => by have hv := hEv' p hp1 hp2; rw [hED p hp1 hp2]; left; omega)
        (fun k hk => Or.inl (by omega)) (fun k hk => Or.inl (by omega)) (Or.inr (by omega))
        (fun p _ hp => Or.inl (by omega)) (fun p _ hp => Or.inl (by omega))
        (fun p hp1 hp2 => by have hv := hEv' p hp1 hp2; rw [hED p hp1 hp2]; left; omega)
        (fun p hp1 hp2 => by have hv := hEv' p hp1 hp2; rw [hED p hp1 hp2]; left; omega)
        (by rw [hl3r 4 (by omega) (by omega) (by omega), h4k])
        (by rw [hl3r 9 (by omega) (by omega) (by omega), h9k])
        (by rw [hl3r 10 (by omega) (by omega) (by omega), h10k])
        (by rw [hl3r 12 (by omega) (by omega) (by omega), h12k])
        (by rw [hl3r 13 (by omega) (by omega) (by omega), h13k])
        (by simp [hl3]) (by simp [hl3])
        (by rw [hl3r 20 (by omega) (by omega) (by omega), h20k]) (by simp [hl3])
        (by rw [hl3r 24 (by omega) (by omega) (by omega), h24k]))
      (by simp only [Expr.cost]; omega) ?_
    rintro ⟨ls, μs⟩ ⟨hls, h20s, hsegs, heis, hseens, hfrs⟩
    dsimp only at hls h20s hsegs heis hseens hfrs
    have hreslen := srDedupSlice_length_le f lo (hi - lo)
    have hout1 : srReduceLOff cOff f (idx + 1) = srReduceLOff cOff f idx + (srDedupSlice f lo (hi - lo)).length := rfl
    have hls' : ∀ r, r ≠ 18 → r ≠ 19 → r ≠ 20 → r ≠ 21 → r ≠ 22 → ls r = lock r :=
      fun r a b c d e => by rw [hls r a c e, hl3r r a b d]
    have h25s : ls 25 = (idx : ℤ) := by rw [hls' 25 (by omega) (by omega) (by omega) (by omega) (by omega), h25k]
    have h24s : ls 24 = (iv : ℤ) := by rw [hls' 24 (by omega) (by omega) (by omega) (by omega) (by omega), h24k]
    have h23s : ls 23 = (vr : ℤ) := by rw [hls' 23 (by omega) (by omega) (by omega) (by omega) (by omega), h23k]
    have h2s : ls 2 = (nI : ℤ) := by rw [hls' 2 (by omega) (by omega) (by omega) (by omega) (by omega), h2k]
    have h8s : ls 8 = (E_OFF_OUT : ℤ) := by rw [hls' 8 (by omega) (by omega) (by omega) (by omega) (by omega), h8k]
    have h20s' : ls 20 = (srReduceLOff cOff f (idx + 1) : ℤ) := by rw [h20s, hout1]
    -- memory facts after the slice
    have hfr1 : ∀ a, (a < E_OFF_OUT ∨ SEEN + qP ≤ a) → μs a = μ a := fun a ha => by
      rw [hfrs a (by omega) (by omega) (by omega)]; exact hfr a ha
    have hrows1 : ∀ u ≤ vr, μs (E_OFF_OUT + u) = (srReduceLOff cOff f (u * nI) : ℤ) := fun u hu => by
      have : vr ≤ nR := by
        by_contra hc
        have := Nat.mul_le_mul_right nI (show nR + 1 ≤ vr by omega)
        rw [Nat.succ_mul] at this; omega
      rw [hfrs _ (by omega) (by omega) (by omega)]; exact hrows u hu
    have hcell_new : Sr2hprCellOK μs cOff f E_I_OUT ED_OUT idx iv := ⟨hsegs, heis⟩
    have hcells1 : ∀ u i, i < nI → u * nI + i < idx + 1 →
        Sr2hprCellOK μs cOff f E_I_OUT ED_OUT (u * nI + i) i := by
      intro u i hi' hlt
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt | heq
      · obtain ⟨hs, he⟩ := hcells u i hi' hlt
        have hmo := sr2hpr_out_mono cOff f (show u * nI + i + 1 ≤ idx by omega)
        have hlen : srReduceLOff cOff f (u * nI + i + 1) = srReduceLOff cOff f (u * nI + i) +
            (srDedupSlice f (cOff (u * nI + i)) (cOff (u * nI + i + 1) - cOff (u * nI + i))).length := rfl
        refine ⟨fun t ht => ?_, fun t ht => ?_⟩
        · have ht' : t < (srDedupSlice f (cOff (u * nI + i))
              (cOff (u * nI + i + 1) - cOff (u * nI + i))).length := by simpa using ht
          rw [hfrs _ (by omega) (by omega) (by omega)]; exact hs t ht
        · rw [hfrs _ (by omega) (by omega) (by omega)]; exact he t ht
      · rw [hdec] at heq
        obtain ⟨rfl, rfl⟩ := sr2hpr_divmod_uniq hi' hiv heq
        rw [← hdec]; exact hcell_new
    have hseen1 : ∀ r < qP, μs (SEEN + r) ≤ ((idx + 1 : ℕ) : ℤ) := hseens
    -- the counters
    refine sr_setToThen ((idx + 1 : ℕ) : ℤ) ?_
      ⟨by simp [Expr.Safe, Expr.val, Op.eval, h25s, abs_le]; omega, by simp [Expr.val, Op.eval, h25s]⟩
      (by simp only [Expr.cost]; omega)
    refine sr_setToThen ((iv + 1 : ℕ) : ℤ) ?_
      ⟨by simp [Expr.Safe, Expr.val, Op.eval, h24s, abs_le]; omega, by simp [Expr.val, Op.eval, h24s]⟩
      (by simp only [Expr.cost]; omega)
    set l5 := Function.update (Function.update ls 25 ((idx + 1 : ℕ) : ℤ)) 24 ((iv + 1 : ℕ) : ℤ) with hl5
    have hl5r : ∀ r, r ≠ 24 → r ≠ 25 → l5 r = ls r := fun r a b => by
      simp only [hl5]; rw [Function.update_of_ne a, Function.update_of_ne b]
    have hlocf5 : ∀ r, (r < 18 ∨ 25 < r) → l5 r = loc r := fun r hr => by
      rw [hl5r r (by omega) (by omega), hls' r (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact hl r hr
    refine Ends.iteLast (fun hwrap => ?_) (fun hnwrap => ?_) ⟨trivial, trivial⟩
      (by simp only [Cond.cost, Expr.cost]; omega)
    · have hivn : iv + 1 = nI := by
        simp only [Cond.Holds, Expr.val, hl5, Function.update_self,
          Function.update_of_ne (show (2 : ℕ) ≠ 24 by omega),
          Function.update_of_ne (show (2 : ℕ) ≠ 25 by omega), h2s] at hwrap
        omega
      have hvr1 : (vr + 1) * nI = idx + 1 := by rw [Nat.succ_mul]; omega
      have hvrR : vr + 1 ≤ nR := by
        by_contra hc
        have := Nat.mul_le_mul_right nI (show nR + 1 ≤ vr + 1 by omega)
        rw [Nat.succ_mul] at this; omega
      refine sr_setToThen 0 ?_ ⟨by simp [Expr.Safe]; omega, rfl⟩
        (by simp only [Expr.cost, Cond.cost]; omega)
      refine sr_setToThen ((vr + 1 : ℕ) : ℤ) ?_
        ⟨by simp [Expr.Safe, Expr.val, Op.eval, hl5, h23s, abs_le]; omega,
         by simp [Expr.val, Op.eval, hl5, h23s]⟩ (by simp only [Expr.cost, Cond.cost]; omega)
      have hsafe8 : Expr.Safe lim ⟨Function.update (Function.update l5 24 0) 23 ((vr + 1 : ℕ) : ℤ), μs⟩
          (v 8 +' v 23) := by
        simp [Expr.Safe, Expr.val, Op.eval, hl5r 8 (by omega) (by omega), h8s, abs_le]; omega
      refine Ends.storeLast ?_ ⟨hsafe8, trivial, ?_⟩ (by simp only [Expr.cost, Cond.cost]; omega)
      swap
      · simp only [Limits.Addr, Expr.val, Op.eval, Function.update_self,
          Function.update_of_ne (show (8 : ℕ) ≠ 23 by omega),
          Function.update_of_ne (show (8 : ℕ) ≠ 24 by omega), hl5r 8 (by omega) (by omega), h8s]
        omega
      · have haddr : (Expr.val ⟨Function.update (Function.update l5 24 0) 23 ((vr + 1 : ℕ) : ℤ), μs⟩
            (v 8 +' v 23)).toNat = E_OFF_OUT + (vr + 1) := by
          simp only [Expr.val, Op.eval, Function.update_self,
            Function.update_of_ne (show (8 : ℕ) ≠ 23 by omega),
            Function.update_of_ne (show (8 : ℕ) ≠ 24 by omega), hl5r 8 (by omega) (by omega), h8s]
          omega
        have hval : Expr.val ⟨Function.update (Function.update l5 24 0) 23 ((vr + 1 : ℕ) : ℤ), μs⟩
            (v 20) = (srReduceLOff cOff f (idx + 1) : ℤ) := by
          simp only [Expr.val, Function.update_of_ne (show (20 : ℕ) ≠ 23 by omega),
            Function.update_of_ne (show (20 : ℕ) ≠ 24 by omega), hl5r 20 (by omega) (by omega), h20s']
        rw [haddr, hval]
        refine ⟨by omega, ⟨vr + 1, 0, by omega, hnI, by simp, by simp, fun u hu => ?_⟩, ?_, ?_,
          fun r hr => ?_, fun u i hi' hlt => ?_, fun r hr => ?_, fun a ha => ?_⟩
        · dsimp only
          rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hu) with hu' | rfl
          · rw [Function.update_of_ne (by omega)]; exact hrows1 u (by omega)
          · rw [Function.update_self, hvr1]
        · simp only [Function.update_of_ne (show (25 : ℕ) ≠ 23 by omega),
            Function.update_of_ne (show (25 : ℕ) ≠ 24 by omega), hl5, Function.update_self,
            Function.update_of_ne (show (25 : ℕ) ≠ 24 by omega)]
        · simp only [Function.update_of_ne (show (20 : ℕ) ≠ 23 by omega),
            Function.update_of_ne (show (20 : ℕ) ≠ 24 by omega), hl5r 20 (by omega) (by omega), h20s']
        · simp only [Function.update_of_ne (show r ≠ 23 by omega),
            Function.update_of_ne (show r ≠ 24 by omega)]
          exact hlocf5 r hr
        · obtain ⟨hs, he⟩ := hcells1 u i hi' hlt
          have hmo := sr2hpr_out_mono cOff f (show u * nI + i + 1 ≤ idx + 1 by omega)
          have hlen : srReduceLOff cOff f (u * nI + i + 1) = srReduceLOff cOff f (u * nI + i) +
              (srDedupSlice f (cOff (u * nI + i)) (cOff (u * nI + i + 1) - cOff (u * nI + i))).length := rfl
          have hoN : srReduceLOff cOff f (idx + 1) ≤ cOff N := le_trans (houtc _ (by omega)) (hcN (by omega))
          refine ⟨fun t ht => ?_, fun t ht => ?_⟩
          · have ht' : t < (srDedupSlice f (cOff (u * nI + i))
                (cOff (u * nI + i + 1) - cOff (u * nI + i))).length := by simpa using ht
            dsimp only; rw [Function.update_of_ne (by omega)]; exact hs t ht
          · dsimp only; rw [Function.update_of_ne (by omega)]; exact he t ht
        · dsimp only; rw [Function.update_of_ne (by omega)]; exact hseen1 r hr
        · dsimp only; rw [Function.update_of_ne (by omega)]; exact hfr1 a ha
    · have hivn : iv + 1 ≠ nI := by
        intro hc; apply hnwrap
        simp only [Cond.Holds, Expr.val, hl5, Function.update_self,
          Function.update_of_ne (show (2 : ℕ) ≠ 24 by omega),
          Function.update_of_ne (show (2 : ℕ) ≠ 25 by omega), h2s]
        omega
      refine Ends.skip ?_
      · refine ⟨by omega, ⟨vr, iv + 1, by omega, by omega, ?_, by simp [hl5], hrows1⟩, by simp [hl5],
          by dsimp only; rw [hl5r 20 (by omega) (by omega), h20s'], hlocf5, hcells1, hseen1, hfr1⟩
        dsimp only; rw [hl5r 23 (by omega) (by omega), h23s]
  case done =>
    intro ⟨locf, μf⟩ hIN
    obtain ⟨_, _, h25f, _, hlf, _⟩ := id hIN
    dsimp only at h25f hlf
    have h0f : locf 0 = (N : ℤ) := by rw [hlf 0 (by omega), h0]
    exact ⟨by simp [Cond.Safe, Expr.Safe], by simp [Cond.Holds, Expr.val, h25f, h0f], hIN⟩
  case cost =>
    have hsum := sr2hpr_sum_diff hcmono N le_rfl
    simp only [Cond.cost, Expr.cost]
    have hrw : ∀ i, 1 + 1 + 1 + 1 + ((cOff (i + 1) - cOff i) * 80 + 100) =
        (cOff (i + 1) - cOff i) * 80 + 104 := fun i => by ring
    simp only [hrw]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_range, smul_eq_mul,
      hsum, hc0]
    omega
  case post =>
    rintro ⟨locf, μf⟩ ⟨_, ⟨vr, iv, hdec, hiv, _, _, hrows⟩, _, h20f, hlf, hcellsf, _, hfrf⟩
    dsimp only at hrows h20f hlf hcellsf hfrf
    have hvr : vr = nR ∧ iv = 0 := by
      rw [hN] at hdec
      have := sr2hpr_divmod_uniq (u := nR) (i := 0) (u' := vr) (i' := iv) hnI hiv (by omega)
      exact ⟨this.1.symm, this.2.symm⟩
    obtain ⟨rfl, rfl⟩ := hvr
    exact ⟨hlf, h20f, fun u hu i hi => hcellsf u i hi (by rw [hN]; exact sr2hpr_cell_lt hu hi),
      hrows, hfrf⟩

end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-!
# R5 piece library: reduce-copy, the reduced CSR (`ModSr2HubPieceRedCsr`)

Pure part of the reduce-copy pass (`ModSr2HubPieceRed`): from the memory the pass leaves (reduced
`T`, the per-cell deduplicated reduced `E` with names and row offsets, the reduced `L` values on the
input `L` offsets), build `SrListCsr (inst.reduce hw) μ'` (`sr2hpr_csr`).

Inputs are given abstractly: input `E` values `ev p` in cells `[cOff c, cOff (c+1))` of
`c = u·nI + i`, input `L` values `lv p` on the offsets `lOff` (every slice of length `≤ 1`, the
case of the transposed root child, whose `L` cells are root `E` cells).
-/

namespace APSPResearch.Modular.SharedRows

open Light

lemma sr2hpr_find {g : ℕ → ℕ} (h0 : g 0 = 0) :
    ∀ {N : ℕ}, (∀ c < N, g c ≤ g (c + 1)) → ∀ {p : ℕ}, p < g N →
      ∃ c < N, g c ≤ p ∧ p < g (c + 1)
  | 0, _, p, hp => by rw [h0] at hp; omega
  | N + 1, hmono, p, hp => by
    by_cases h : p < g N
    · obtain ⟨c, hc, h1, h2⟩ := sr2hpr_find h0 (fun c hc => hmono c (by omega)) h
      exact ⟨c, by omega, h1, h2⟩
    · exact ⟨N, by omega, by omega, hp⟩

/-- Memory facts after the reduce-copy pass. `f p = ev p % 2^w'`. -/
structure Sr2hprOut {nR nI nJ w : ℕ} (inst : SrListInst nR nI nJ w) (w' : ℕ) (μ' : ℕ → ℤ)
    (T_OUT E_OFF_OUT E_I_OUT ED_OUT L_OFF LV_OUT : ℕ) (cOff lOff ev lv f : ℕ → ℕ) : Prop where
  hnI : 0 < nI
  hf : ∀ p, f p = ev p % 2 ^ w'
  hT : ∀ (i : Fin nI) (j : Fin nJ), μ' (T_OUT + i.val * nJ + j.val) = (((inst.T i j).val % 2 ^ w' : ℕ) : ℤ)
  hc0 : cOff 0 = 0
  hcmono : ∀ idx < nR * nI, cOff idx ≤ cOff (idx + 1)
  hev : ∀ p < cOff (nR * nI), ev p < 2 ^ w
  hEmem : ∀ (v : Fin nR) (i : Fin nI) (d : ZMod (2 ^ w)), d ∈ inst.E v i ↔
    ∃ p, cOff (v.val * nI + i.val) ≤ p ∧ p < cOff (v.val * nI + i.val + 1) ∧ ev p = d.val
  hcells : ∀ u < nR, ∀ i < nI,
    Sr2hprCellOK μ' cOff f E_I_OUT ED_OUT (u * nI + i) i
  hrows : ∀ u ≤ nR, μ' (E_OFF_OUT + u) = (srReduceLOff cOff f (u * nI) : ℤ)
  hl0 : lOff 0 = 0
  hlmono : ∀ idx < nR * nJ, lOff idx ≤ lOff (idx + 1)
  hlmem : ∀ idx ≤ nR * nJ, μ' (L_OFF + idx) = (lOff idx : ℤ)
  hllen : ∀ idx < nR * nJ, lOff (idx + 1) ≤ lOff idx + 1
  hlv : ∀ p < lOff (nR * nJ), lv p < 2 ^ w
  hLmem : ∀ (v : Fin nR) (j : Fin nJ) (l : ZMod (2 ^ w)), l ∈ inst.L v j ↔
    ∃ p, lOff (v.val * nJ + j.val) ≤ p ∧ p < lOff (v.val * nJ + j.val + 1) ∧ lv p = l.val
  hLout : ∀ p < lOff (nR * nJ), μ' (LV_OUT + p) = ((lv p % 2 ^ w' : ℕ) : ℤ)

namespace Sr2hprOut

variable {nR nI nJ w w' : ℕ} {inst : SrListInst nR nI nJ w} {μ' : ℕ → ℤ}
  {T_OUT E_OFF_OUT E_I_OUT ED_OUT L_OFF LV_OUT : ℕ} {cOff lOff ev lv f : ℕ → ℕ}

/-- Every output position `p` of the reduced `E` lies in one cell `(u, i)`, at index `t` of its
dedup list. -/
lemma pos (H : Sr2hprOut inst w' μ' T_OUT E_OFF_OUT E_I_OUT ED_OUT L_OFF LV_OUT cOff lOff ev lv f)
    {p : ℕ} (hp : p < srReduceLOff cOff f (nR * nI)) :
    ∃ u < nR, ∃ i < nI, ∃ t,
      ∃ ht : t < (srDedupSlice f (cOff (u * nI + i))
        (cOff (u * nI + i + 1) - cOff (u * nI + i))).length,
      p = srReduceLOff cOff f (u * nI + i) + t ∧
      μ' (E_I_OUT + p) = (i : ℤ) ∧
      μ' (ED_OUT + p) = ((srDedupSlice f (cOff (u * nI + i))
        (cOff (u * nI + i + 1) - cOff (u * nI + i)))[t] : ℤ) := by
  obtain ⟨c, hc, h1, h2⟩ := sr2hpr_find (g := srReduceLOff cOff f) rfl
    (fun c _ => sr2hpr_out_mono cOff f (Nat.le_succ c)) hp
  have hdm : c / nI * nI + c % nI = c := by rw [mul_comm]; exact Nat.div_add_mod c nI
  have hu : c / nI < nR := (Nat.div_lt_iff_lt_mul H.hnI).2 hc
  have hi : c % nI < nI := Nat.mod_lt _ H.hnI
  rw [← hdm] at h1 h2
  have hlen : srReduceLOff cOff f (c / nI * nI + c % nI + 1) = srReduceLOff cOff f (c / nI * nI + c % nI) +
      (srDedupSlice f (cOff (c / nI * nI + c % nI))
        (cOff (c / nI * nI + c % nI + 1) - cOff (c / nI * nI + c % nI))).length := rfl
  obtain ⟨hs, he⟩ := H.hcells (c / nI) hu (c % nI) hi
  set t := p - srReduceLOff cOff f (c / nI * nI + c % nI)
  have ht : t < (srDedupSlice f (cOff (c / nI * nI + c % nI))
      (cOff (c / nI * nI + c % nI + 1) - cOff (c / nI * nI + c % nI))).length := by omega
  refine ⟨c / nI, hu, c % nI, hi, t, ht, by omega, ?_, ?_⟩
  · have := he t ht; rwa [show E_I_OUT + srReduceLOff cOff f (c / nI * nI + c % nI) + t = E_I_OUT + p by
      omega] at this
  · have := hs t (by simpa using ht)
    rw [show ED_OUT + srReduceLOff cOff f (c / nI * nI + c % nI) + t = ED_OUT + p by omega] at this
    rw [this]; simp only [List.getElem_map]

/-- Row of a cell from its output range. -/
lemma row_eq (H : Sr2hprOut inst w' μ' T_OUT E_OFF_OUT E_I_OUT ED_OUT L_OFF LV_OUT cOff lOff ev lv f)
    {u i v p : ℕ} (hi : i < nI)
    (h1 : srReduceLOff cOff f (u * nI + i) ≤ p)
    (h2 : p < srReduceLOff cOff f (u * nI + i + 1))
    (h3 : srReduceLOff cOff f (v * nI) ≤ p)
    (h4 : p < srReduceLOff cOff f ((v + 1) * nI)) : u = v := by
  rcases lt_trichotomy u v with huv | rfl | huv
  · have : u * nI + i + 1 ≤ v * nI := by
      have := Nat.mul_le_mul_right nI (show u + 1 ≤ v by omega); rw [Nat.succ_mul] at this; omega
    have := sr2hpr_out_mono cOff f this; omega
  · rfl
  · have : (v + 1) * nI ≤ u * nI + i := by
      have := Nat.mul_le_mul_right nI (show v + 1 ≤ u by omega); omega
    have := sr2hpr_out_mono cOff f this; omega

end Sr2hprOut

lemma sr2hpr_zmod_val_of_lt {w' r : ℕ} (h : r < 2 ^ w') : ((r : ZMod (2 ^ w')).val) = r := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt h]

set_option maxHeartbeats 1600000 in
/-- **The reduced CSR.** -/
theorem sr2hpr_csr {nR nI nJ w w' : ℕ} (hw : w' ≤ w) {inst : SrListInst nR nI nJ w} {μ' : ℕ → ℤ}
    {T_OUT E_OFF_OUT E_I_OUT ED_OUT L_OFF LV_OUT : ℕ} {cOff lOff ev lv f : ℕ → ℕ}
    (H : Sr2hprOut inst w' μ' T_OUT E_OFF_OUT E_I_OUT ED_OUT L_OFF LV_OUT cOff lOff ev lv f) :
    ∃ csr : SrListCsr (inst.reduce hw) μ',
      csr.T_TAB = T_OUT ∧ csr.E_OFF = E_OFF_OUT ∧ csr.E_I = E_I_OUT ∧ csr.E_D = ED_OUT ∧
      csr.L_OFF = L_OFF ∧ csr.L_VAL = LV_OUT ∧
      csr.eOff = (fun u => srReduceLOff cOff f (u * nI)) ∧ csr.lOff = lOff := by
  have hf_lt : ∀ p, f p < 2 ^ w' := fun p => H.hf p ▸ Nat.mod_lt _ (Nat.two_pow_pos w')
  let eI : ℕ → Fin nI := fun p =>
    if h : (μ' (E_I_OUT + p)).toNat < nI then ⟨_, h⟩ else ⟨0, H.hnI⟩
  let eD : ℕ → ZMod (2 ^ w') := fun p => ((μ' (ED_OUT + p)).toNat : ZMod (2 ^ w'))
  -- facts at an output position
  have hposI : ∀ {p i : ℕ}, i < nI → μ' (E_I_OUT + p) = (i : ℤ) → (eI p).val = i := by
    intro p i hi h
    simp only [eI, h, Int.toNat_natCast, hi, ↓reduceDIte]
  have hdmem : ∀ {c t} (ht : t < (srDedupSlice f (cOff c) (cOff (c + 1) - cOff c)).length),
      ∃ q, cOff c ≤ q ∧ q < cOff (c + 1) ∧ f q = (srDedupSlice f (cOff c) (cOff (c + 1) - cOff c))[t] := by
    intro c t ht
    obtain ⟨q, h1, h2, h3⟩ := (srDedupSlice_mem_iff f _ _ _).1 (List.getElem_mem ht)
    exact ⟨q, h1, by omega, h3⟩
  have hposD : ∀ {p c t} (ht : t < (srDedupSlice f (cOff c) (cOff (c + 1) - cOff c)).length),
      μ' (ED_OUT + p) = ((srDedupSlice f (cOff c) (cOff (c + 1) - cOff c))[t] : ℤ) →
      (eD p).val = (srDedupSlice f (cOff c) (cOff (c + 1) - cOff c))[t] := by
    intro p c t ht h
    obtain ⟨q, -, -, hq⟩ := hdmem ht
    simp only [eD, h, Int.toNat_natCast]
    exact sr2hpr_zmod_val_of_lt (hq ▸ hf_lt q)
  have hcN : ∀ c ≤ nR * nI, cOff c ≤ cOff (nR * nI) := fun c hc => sr2hpr_mono_le H.hcmono hc le_rfl
  have hrow_lt : ∀ u < nR, ∀ i < nI, u * nI + i + 1 ≤ nR * nI := fun u hu i hi => by
    have := sr2hpr_cell_lt hu hi; omega
  have hlN : ∀ idx ≤ nR * nJ, lOff idx ≤ lOff (nR * nJ) := fun c hc => sr2hpr_mono_le H.hlmono hc le_rfl
  refine ⟨{
    T_TAB := T_OUT, E_OFF := E_OFF_OUT, E_I := E_I_OUT, E_D := ED_OUT, L_OFF := L_OFF, L_VAL := LV_OUT,
    eOff := fun u => srReduceLOff cOff f (u * nI), eI := eI, eD := eD, lOff := lOff,
    hT := fun i j => by rw [H.hT i j]; simp only [SrListInst.reduce]; rw [reduceMod_val],
    heOff_zero := by simp [srReduceLOff],
    heOff_mono := fun v _ => sr2hpr_out_mono cOff f (Nat.mul_le_mul_right nI (Nat.le_succ v)),
    heOff_mem := fun v hv => H.hrows v hv,
    he_mem := fun p hp => by
      obtain ⟨u, hu, i, hi, t, ht, hpe, hI, hD⟩ := H.pos hp
      exact ⟨by rw [hI, hposI hi hI], by rw [hD, hposD ht hD]⟩,
    he_sound := fun v p hp1 hp2 => by
      have hp : p < srReduceLOff cOff f (nR * nI) := lt_of_lt_of_le hp2
        (sr2hpr_out_mono cOff f (Nat.mul_le_mul_right nI (show v.val + 1 ≤ nR from v.isLt)))
      obtain ⟨u, hu, i, hi, t, ht, hpe, hI, hD⟩ := H.pos hp
      have huv : u = v.val := H.row_eq hi (by omega) (by
        have : srReduceLOff cOff f (u * nI + i + 1) = srReduceLOff cOff f (u * nI + i) +
          (srDedupSlice f (cOff (u * nI + i)) (cOff (u * nI + i + 1) - cOff (u * nI + i))).length := rfl
        omega) hp1 hp2
      obtain ⟨q, hq1, hq2, hq⟩ := hdmem ht
      have heI : eI p = ⟨i, hi⟩ := Fin.ext (hposI hi hI)
      rw [heI]
      simp only [SrListInst.reduce, Finset.mem_image]
      have hqN : q < cOff (nR * nI) := lt_of_lt_of_le hq2 (hcN _ (hrow_lt u hu i hi))
      refine ⟨(ev q : ZMod (2 ^ w)), (H.hEmem v ⟨i, hi⟩ _).2 ⟨q, ?_, ?_, ?_⟩, ?_⟩
      · rw [← huv]; exact hq1
      · rw [← huv]; exact hq2
      · exact (sr2hpr_zmod_val_of_lt (H.hev q hqN)).symm
      · apply ZMod.val_injective
        rw [reduceMod_val, sr2hpr_zmod_val_of_lt (H.hev q hqN), hposD ht hD, ← hq, H.hf q],
    he_nodup := fun v p₁ p₂ h1 h2 h3 h4 hIeq hDeq => by
      have hvN := sr2hpr_out_mono cOff f (Nat.mul_le_mul_right nI (show v.val + 1 ≤ nR from v.isLt))
      obtain ⟨u₁, hu₁, i₁, hi₁, t₁, ht₁, hpe₁, hI₁, hD₁⟩ := H.pos (lt_of_lt_of_le h2 hvN)
      obtain ⟨u₂, hu₂, i₂, hi₂, t₂, ht₂, hpe₂, hI₂, hD₂⟩ := H.pos (lt_of_lt_of_le h4 hvN)
      have hlen : ∀ c, srReduceLOff cOff f (c + 1) = srReduceLOff cOff f c +
          (srDedupSlice f (cOff c) (cOff (c + 1) - cOff c)).length := fun c => rfl
      have hlen₁ := hlen (u₁ * nI + i₁); have hlen₂ := hlen (u₂ * nI + i₂)
      have hu₁v : u₁ = v.val := H.row_eq hi₁ (by omega) (by omega) h1 h2
      have hu₂v : u₂ = v.val := H.row_eq hi₂ (by omega) (by omega) h3 h4
      have hii : i₁ = i₂ := by
        have := congrArg Fin.val hIeq; rw [hposI hi₁ hI₁, hposI hi₂ hI₂] at this; exact this
      subst hu₁v hu₂v hii
      have hvals := congrArg ZMod.val hDeq
      rw [hposD ht₁ hD₁, hposD ht₂ hD₂] at hvals
      have := (List.Nodup.getElem_inj_iff (srDedupSlice_nodup f _ _)).1 hvals
      omega,
    he_complete := fun v i d hd => by
      simp only [SrListInst.reduce, Finset.mem_image] at hd
      obtain ⟨d0, hd0, rfl⟩ := hd
      obtain ⟨q, hq1, hq2, hq⟩ := (H.hEmem v i d0).1 hd0
      set c := v.val * nI + i.val
      have hmem : f q ∈ srDedupSlice f (cOff c) (cOff (c + 1) - cOff c) :=
        (srDedupSlice_mem_iff f _ _ _).2 ⟨q, hq1, by omega, rfl⟩
      obtain ⟨t, ht, hget⟩ := List.mem_iff_getElem.1 hmem
      obtain ⟨hs, he⟩ := H.hcells v.val v.isLt i.val i.isLt
      have hlenc : srReduceLOff cOff f (c + 1) = srReduceLOff cOff f c +
          (srDedupSlice f (cOff c) (cOff (c + 1) - cOff c)).length := rfl
      have hrow1 : srReduceLOff cOff f (v.val * nI) ≤ srReduceLOff cOff f c :=
        sr2hpr_out_mono cOff f (Nat.le_add_right _ _)
      have hrow2 : srReduceLOff cOff f (c + 1) ≤ srReduceLOff cOff f ((v.val + 1) * nI) :=
        sr2hpr_out_mono cOff f (by rw [Nat.succ_mul]; have := i.isLt; omega)
      have hD := hs t (by simpa using ht)
      have hI := he t ht
      refine ⟨srReduceLOff cOff f c + t, by omega, by omega, ?_, ?_⟩
      · apply Fin.ext; rw [hposI i.isLt (by rw [← add_assoc]; exact hI)]
      · apply ZMod.val_injective
        have hD' : μ' (ED_OUT + (srReduceLOff cOff f c + t)) =
            ((srDedupSlice f (cOff c) (cOff (c + 1) - cOff c))[t] : ℤ) := by
          rw [← add_assoc, hD]; simp only [List.getElem_map]; rfl
        rw [hposD ht hD', hget, reduceMod_val, H.hf q, hq],
    hlOff_zero := H.hl0,
    hlOff_mono := H.hlmono,
    hlOff_mem := H.hlmem,
    hl_len := fun v j => by
      have := H.hllen _ (sr2hpr_cell_lt v.isLt j.isLt)
      have := Nat.one_le_two_pow (n := w'); omega,
    hl_sorted := fun v j p₁ p₂ h1 h2 h3 => by
      have := H.hllen _ (sr2hpr_cell_lt v.isLt j.isLt); omega,
    hl_mem_iff := fun v j l' => by
      have hidx := sr2hpr_cell_lt v.isLt j.isLt
      have hle : lOff (v.val * nJ + j.val + 1) ≤ lOff (nR * nJ) := hlN _ (by omega)
      simp only [SrListInst.reduce, Finset.mem_image]
      constructor
      · rintro ⟨l, hl, rfl⟩
        obtain ⟨p, hp1, hp2, hpv⟩ := (H.hLmem v j l).1 hl
        refine ⟨p, hp1, hp2, ?_⟩
        rw [H.hLout p (by omega), hpv, reduceMod_val]
      · rintro ⟨p, hp1, hp2, hpv⟩
        have hpN : p < lOff (nR * nJ) := by omega
        refine ⟨(lv p : ZMod (2 ^ w)), (H.hLmem v j _).2 ⟨p, hp1, hp2,
          (sr2hpr_zmod_val_of_lt (H.hlv p hpN)).symm⟩, ?_⟩
        apply ZMod.val_injective
        rw [reduceMod_val, sr2hpr_zmod_val_of_lt (H.hlv p hpN)]
        rw [H.hLout p hpN] at hpv
        exact_mod_cast hpv }, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-!
# R5 piece library: the reduce-copy pass (`ModSr2HubPieceRed`)

Result: an `SrListCsr` of
`inst.reduce hw` (`sr2hpr_ends`, `sr2hpr_meets`), ready for `sr2maEncodeBody`.

* `T`: `T_OUT[c] = MOD[T_IN[c]]`.
* `E`: per cell `c = u·nI + i` (input offsets `CELL_OFF`, the extractor's `E_CELL_OFF`),
  reduced and deduplicated with the timestamped `SEEN` array (zeroed first), names in `E_I_OUT`,
  row offsets in `E_OFF_OUT` (`ModSr2HubPieceRedCells`).
* `L`: `LV_OUT[p] = MOD[LV_IN[p]]` on the input offsets `L_OFF` (every slice has length `≤ 1`,
  so no dedup and no sorting is needed; the reduced CSR reuses `L_OFF`).

Arguments (18): `0 N = nR·nI`, `1 nR`, `2 nI`, `3 qP = 2^w'`, `4 MOD`, `5 T_IN`, `6 T_OUT`,
`7 CELL_OFF`, `8 E_OFF_OUT`, `9 E_I_OUT`, `10 ED_IN`, `11 L_OFF`, `12 ED_OUT`, `13 SEEN`, `14 LV_IN`,
`15 LV_OUT`, `16 nT = nI·nJ`, `17 nSl = nR·nJ`. Returns the reduced `E` total.

Layout: every input below `T_OUT`; outputs consecutive
`T_OUT | E_OFF_OUT | E_I_OUT | ED_OUT | SEEN | LV_OUT` (gaps allowed). Cost
`20·nT + 20·qP + 110·N + 80·|E| + 20·|L| + 100`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## Two simple loops -/

/-- `OUT[c] := TAB[IN[c]]` for `c < n`. Locals: counter `rc`, `rn = n`, `ro = OUT`, `rt = TAB`,
`ri = IN`. -/
def sr2hprMapStmt (rc rn ro rt ri : ℕ) : Stmt :=
  .set rc (k 0) ;;
  .while (v rc <' v rn) (.store (v ro +' v rc) (M (v rt +' M (v ri +' v rc))) ;; .set rc (v rc +' k 1))

set_option maxHeartbeats 800000 in
lemma sr2hprMap_ends {lim : Limits} {P : Program} {d rc rn ro rt ri n OUT TAB IN Q qP : ℕ}
    {loc μ : ℕ → ℤ} (hcn : rn ≠ rc) (hco : ro ≠ rc) (hct : rt ≠ rc) (hci : ri ≠ rc)
    (hn : loc rn = (n : ℤ)) (ho : loc ro = (OUT : ℤ)) (ht : loc rt = (TAB : ℤ)) (hi : loc ri = (IN : ℤ))
    (hin : ∀ c < n, 0 ≤ μ (IN + c) ∧ μ (IN + c) < (Q : ℤ))
    (htab : ∀ x < Q, μ (TAB + x) = ((x % qP : ℕ) : ℤ))
    (hL1 : IN + n ≤ OUT) (hL2 : TAB + Q ≤ OUT) (hsp : OUT + n ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw1 : (1 : ℤ) ≤ lim.word) :
    Ends lim P d (sr2hprMapStmt rc rn ro rt ri) ⟨loc, μ⟩ (20 * n + 10) fun σ =>
      σ.loc = Function.update loc rc (n : ℤ) ∧
      (∀ c < n, σ.mem (OUT + c) = (((μ (IN + c)).toNat % qP : ℕ) : ℤ)) ∧
      (∀ a, (a < OUT ∨ OUT + n ≤ a) → σ.mem a = μ a) := by
  unfold sr2hprMapStmt
  refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega)) (by simp only [Expr.cost]; omega)
  let I (j : ℕ) (σ : State) : Prop :=
    j ≤ n ∧ σ.loc = Function.update loc rc (j : ℤ) ∧
      (∀ c < j, σ.mem (OUT + c) = (((μ (IN + c)).toNat % qP : ℕ) : ℤ)) ∧
      (∀ a, (a < OUT ∨ OUT + j ≤ a) → σ.mem a = μ a)
  refine Ends.whileConst I n 16 ⟨Nat.zero_le _, by simp, fun c hc => absurd hc (by omega),
    fun a _ => rfl⟩ ?_ ?_ (by simp only [Cond.cost, Expr.cost]; omega)
  · intro j ⟨locj, μj⟩ hj ⟨_, hlocj, hdone, hout⟩
    dsimp only at hlocj hdone hout
    subst hlocj
    have hc : Function.update loc rc (j : ℤ) rc = (j : ℤ) := by simp
    have hn' : Function.update loc rc (j : ℤ) rn = (n : ℤ) := by rw [Function.update_of_ne hcn]; exact hn
    have ho' : Function.update loc rc (j : ℤ) ro = (OUT : ℤ) := by rw [Function.update_of_ne hco]; exact ho
    have ht' : Function.update loc rc (j : ℤ) rt = (TAB : ℤ) := by rw [Function.update_of_ne hct]; exact ht
    have hi' : Function.update loc rc (j : ℤ) ri = (IN : ℤ) := by rw [Function.update_of_ne hci]; exact hi
    have hv := hin j hj
    have hmin : μj (IN + j) = μ (IN + j) := hout _ (Or.inl (by omega))
    set x := (μ (IN + j)).toNat with hx
    have hxQ : x < Q := by omega
    have hxv : μ (IN + j) = (x : ℤ) := by omega
    have hmt : μj (TAB + x) = ((x % qP : ℕ) : ℤ) := by rw [hout _ (Or.inl (by omega))]; exact htab x hxQ
    refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, hc, hn']; omega, ?_⟩
    have hgIN : SrGives lim ⟨Function.update loc rc (j : ℤ), μj⟩ (M (v ri +' v rc)) (x : ℤ) :=
      sr_gv_load (sr_gv_addN (sr_gv_var hi') (sr_gv_var hc) (by omega)) (by omega) (by show μj (IN + j) = _; rw [hmin, hxv])
    have hgTAB : SrGives lim ⟨Function.update loc rc (j : ℤ), μj⟩ (M (v rt +' M (v ri +' v rc)))
        ((x % qP : ℕ) : ℤ) :=
      sr_gv_load (sr_gv_addN (sr_gv_var ht') hgIN (by omega)) (by omega) hmt
    refine sr_storeThen (OUT + j) ((x % qP : ℕ) : ℤ) ?_
      ⟨sr_gv_addN (sr_gv_var ho') (sr_gv_var hc) (by omega), hgTAB, by omega⟩
      (by simp only [Expr.cost]; omega)
    refine sr_set ((j + 1 : ℕ) : ℤ) ?_
      (sr_gv_addN (sr_gv_var hc) (sr_gv_const (c := 1) hw1) (by omega)) (by simp only [Expr.cost]; omega)
    refine ⟨by omega, by simp, fun c hc' => ?_, fun a ha => ?_⟩
    · dsimp only
      by_cases hcj : c = j
      · subst hcj; simp [x]
      · rw [Function.update_of_ne (by omega)]; exact hdone c (by omega)
    · dsimp only; rw [Function.update_of_ne (by omega)]; exact hout a (by omega)
  · intro ⟨locf, μf⟩ ⟨hle, hlocf, hdone, hout⟩
    dsimp only at hlocf hdone hout
    subst hlocf
    have hc : Function.update loc rc (n : ℤ) rc = (n : ℤ) := by simp
    have hn' : Function.update loc rc (n : ℤ) rn = (n : ℤ) := by rw [Function.update_of_ne hcn]; exact hn
    exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, hc, hn']; omega, rfl, hdone, hout⟩

/-- `BUF[c] := 0` for `c < n`. Locals: counter `rc`, `rn = n`, `rb = BUF`. -/
def sr2hprZeroStmt (rc rn rb : ℕ) : Stmt :=
  .set rc (k 0) ;;
  .while (v rc <' v rn) (.store (v rb +' v rc) (k 0) ;; .set rc (v rc +' k 1))

lemma sr2hprZero_ends {lim : Limits} {P : Program} {d rc rn rb n BUF : ℕ} {loc μ : ℕ → ℤ}
    (hcn : rn ≠ rc) (hcb : rb ≠ rc) (hn : loc rn = (n : ℤ)) (hb : loc rb = (BUF : ℤ))
    (hsp : BUF + n ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hw1 : (1 : ℤ) ≤ lim.word) :
    Ends lim P d (sr2hprZeroStmt rc rn rb) ⟨loc, μ⟩ (20 * n + 10) fun σ =>
      σ.loc = Function.update loc rc (n : ℤ) ∧ (∀ c < n, σ.mem (BUF + c) = 0) ∧
      (∀ a, (a < BUF ∨ BUF + n ≤ a) → σ.mem a = μ a) := by
  unfold sr2hprZeroStmt
  refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega)) (by simp only [Expr.cost]; omega)
  let I (j : ℕ) (σ : State) : Prop :=
    j ≤ n ∧ σ.loc = Function.update loc rc (j : ℤ) ∧ (∀ c < j, σ.mem (BUF + c) = 0) ∧
      (∀ a, (a < BUF ∨ BUF + j ≤ a) → σ.mem a = μ a)
  refine Ends.whileConst I n 14 ⟨Nat.zero_le _, by simp, fun c hc => absurd hc (by omega),
    fun a _ => rfl⟩ ?_ ?_ (by simp only [Cond.cost, Expr.cost]; omega)
  · intro j ⟨locj, μj⟩ hj ⟨_, hlocj, hdone, hout⟩
    dsimp only at hlocj hdone hout
    subst hlocj
    have hc : Function.update loc rc (j : ℤ) rc = (j : ℤ) := by simp
    have hn' : Function.update loc rc (j : ℤ) rn = (n : ℤ) := by rw [Function.update_of_ne hcn]; exact hn
    have hb' : Function.update loc rc (j : ℤ) rb = (BUF : ℤ) := by rw [Function.update_of_ne hcb]; exact hb
    refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, hc, hn']; omega, ?_⟩
    refine sr_storeThen (BUF + j) ((0 : ℕ) : ℤ) ?_
      ⟨sr_gv_addN (sr_gv_var hb') (sr_gv_var hc) (by omega), sr_gv_const (by omega), by omega⟩
      (by simp only [Expr.cost]; omega)
    refine sr_set ((j + 1 : ℕ) : ℤ) ?_
      (sr_gv_addN (sr_gv_var hc) (sr_gv_const (c := 1) hw1) (by omega)) (by simp only [Expr.cost]; omega)
    refine ⟨by omega, by simp, fun c hc' => ?_, fun a ha => ?_⟩
    · dsimp only
      by_cases hcj : c = j
      · subst hcj; simp
      · rw [Function.update_of_ne (by omega)]; exact hdone c (by omega)
    · dsimp only; rw [Function.update_of_ne (by omega)]; exact hout a (by omega)
  · intro ⟨locf, μf⟩ ⟨hle, hlocf, hdone, hout⟩
    dsimp only at hlocf hdone hout
    subst hlocf
    have hc : Function.update loc rc (n : ℤ) rc = (n : ℤ) := by simp
    have hn' : Function.update loc rc (n : ℤ) rn = (n : ℤ) := by rw [Function.update_of_ne hcn]; exact hn
    exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, hc, hn']; omega, rfl, hdone, hout⟩

/-! ## The pass -/

def sr2hprBody : Stmt :=
  sr2hprMapStmt 26 16 6 4 5 ;;
  sr2hprZeroStmt 26 3 13 ;;
  sr2hprCellsStmt ;;
  .set 27 (M (v 11 +' v 17)) ;;
  sr2hprMapStmt 26 27 15 4 14 ;;
  .set 0 (v 20)

def sr2hprSteps (nT qP N eTot lTot : ℕ) : ℕ :=
  20 * nT + 20 * qP + 110 * N + 80 * eTot + 20 * lTot + 100

/-- Input facts of the pass: the full-order child in memory (`T`; `E` by cells; `L` slices of
length `≤ 1`) and the reduction table. -/
structure Sr2hprIn {nR nI nJ w : ℕ} (inst : SrListInst nR nI nJ w) (w' : ℕ) (μ : ℕ → ℤ)
    (MOD T_IN CELL_OFF ED_IN L_OFF LV_IN : ℕ) (cOff lOff : ℕ → ℕ) : Prop where
  hT : ∀ (i : Fin nI) (j : Fin nJ), μ (T_IN + i.val * nJ + j.val) = ((inst.T i j).val : ℤ)
  hc0 : cOff 0 = 0
  hcmono : ∀ idx < nR * nI, cOff idx ≤ cOff (idx + 1)
  hcmem : ∀ idx ≤ nR * nI, μ (CELL_OFF + idx) = (cOff idx : ℤ)
  hEv : ∀ p < cOff (nR * nI), 0 ≤ μ (ED_IN + p) ∧ μ (ED_IN + p) < ((2 ^ w : ℕ) : ℤ)
  hEmem : ∀ (v : Fin nR) (i : Fin nI) (d : ZMod (2 ^ w)), d ∈ inst.E v i ↔
    ∃ p, cOff (v.val * nI + i.val) ≤ p ∧ p < cOff (v.val * nI + i.val + 1) ∧
      μ (ED_IN + p) = (d.val : ℤ)
  hl0 : lOff 0 = 0
  hlmono : ∀ idx < nR * nJ, lOff idx ≤ lOff (idx + 1)
  hlmem : ∀ idx ≤ nR * nJ, μ (L_OFF + idx) = (lOff idx : ℤ)
  hllen : ∀ idx < nR * nJ, lOff (idx + 1) ≤ lOff idx + 1
  hLv : ∀ p < lOff (nR * nJ), 0 ≤ μ (LV_IN + p) ∧ μ (LV_IN + p) < ((2 ^ w : ℕ) : ℤ)
  hLmem : ∀ (v : Fin nR) (j : Fin nJ) (l : ZMod (2 ^ w)), l ∈ inst.L v j ↔
    ∃ p, lOff (v.val * nJ + j.val) ≤ p ∧ p < lOff (v.val * nJ + j.val + 1) ∧
      μ (LV_IN + p) = (l.val : ℤ)
  hmod : ∀ x < 2 ^ w, μ (MOD + x) = ((x % 2 ^ w' : ℕ) : ℤ)

/-- Placement: inputs below `T_OUT`, outputs consecutive up to `LV_OUT + |L|`. -/
structure Sr2hprLay (nR nI nJ w w' : ℕ) (cOff lOff : ℕ → ℕ)
    (MOD T_IN T_OUT CELL_OFF E_OFF_OUT E_I_OUT ED_IN L_OFF ED_OUT SEEN LV_IN LV_OUT space : ℕ) :
    Prop where
  i1 : T_IN + nI * nJ ≤ T_OUT
  i2 : CELL_OFF + nR * nI + 1 ≤ T_OUT
  i3 : ED_IN + cOff (nR * nI) ≤ T_OUT
  i4 : L_OFF + nR * nJ + 1 ≤ T_OUT
  i5 : LV_IN + lOff (nR * nJ) ≤ T_OUT
  i6 : MOD + 2 ^ w ≤ T_OUT
  o1 : T_OUT + nI * nJ ≤ E_OFF_OUT
  o2 : E_OFF_OUT + nR + 1 ≤ E_I_OUT
  o3 : E_I_OUT + cOff (nR * nI) ≤ ED_OUT
  o4 : ED_OUT + cOff (nR * nI) ≤ SEEN
  o5 : SEEN + 2 ^ w' ≤ LV_OUT
  o6 : LV_OUT + lOff (nR * nJ) ≤ space

lemma sr2hpr_T_range {nI nJ w : ℕ} {T : Fin nI → Fin nJ → ZMod (2 ^ w)} {μ : ℕ → ℤ} {T_IN : ℕ}
    (hT : ∀ (i : Fin nI) (j : Fin nJ), μ (T_IN + i.val * nJ + j.val) = ((T i j).val : ℤ)) :
    ∀ c < nI * nJ, 0 ≤ μ (T_IN + c) ∧ μ (T_IN + c) < ((2 ^ w : ℕ) : ℤ) := by
  intro c hc
  have hJ : 0 < nJ := Nat.pos_of_ne_zero fun h => by simp [h] at hc
  have hi : c / nJ < nI := (Nat.div_lt_iff_lt_mul hJ).2 hc
  have hdm : c / nJ * nJ + c % nJ = c := by rw [mul_comm]; exact Nat.div_add_mod c nJ
  have h := hT ⟨c / nJ, hi⟩ ⟨c % nJ, Nat.mod_lt _ hJ⟩
  simp only [add_assoc, hdm] at h
  rw [h]; exact ⟨by positivity, by exact_mod_cast ZMod.val_lt _⟩

set_option maxHeartbeats 4000000 in
/-- **The reduce-copy pass.** -/
theorem sr2hpr_ends {lim : Limits} {P : Program} {dp nR nI nJ w w' : ℕ} (hw : w' ≤ w)
    {inst : SrListInst nR nI nJ w} {μ : ℕ → ℤ}
    {MOD T_IN T_OUT CELL_OFF E_OFF_OUT E_I_OUT ED_IN L_OFF ED_OUT SEEN LV_IN LV_OUT : ℕ}
    {cOff lOff : ℕ → ℕ}
    (hin : Sr2hprIn inst w' μ MOD T_IN CELL_OFF ED_IN L_OFF LV_IN cOff lOff)
    (hlay : Sr2hprLay nR nI nJ w w' cOff lOff MOD T_IN T_OUT CELL_OFF E_OFF_OUT E_I_OUT ED_IN L_OFF
      ED_OUT SEEN LV_IN LV_OUT lim.space)
    (hnI : 0 < nI) (hsw : (lim.space : ℤ) ≤ lim.word) (hw1 : (1 : ℤ) ≤ lim.word) :
    Ends lim P dp sr2hprBody
      ⟨frame [((nR * nI : ℕ) : ℤ), (nR : ℤ), (nI : ℤ), ((2 ^ w' : ℕ) : ℤ), (MOD : ℤ), (T_IN : ℤ),
        (T_OUT : ℤ), (CELL_OFF : ℤ), (E_OFF_OUT : ℤ), (E_I_OUT : ℤ), (ED_IN : ℤ), (L_OFF : ℤ),
        (ED_OUT : ℤ), (SEEN : ℤ), (LV_IN : ℤ), (LV_OUT : ℤ), ((nI * nJ : ℕ) : ℤ),
        ((nR * nJ : ℕ) : ℤ)], μ⟩
      (sr2hprSteps (nI * nJ) (2 ^ w') (nR * nI) (cOff (nR * nI)) (lOff (nR * nJ))) fun σ =>
      ∃ csr : SrListCsr (inst.reduce hw) σ.mem,
        csr.T_TAB = T_OUT ∧ csr.E_OFF = E_OFF_OUT ∧ csr.E_I = E_I_OUT ∧ csr.E_D = ED_OUT ∧
        csr.L_OFF = L_OFF ∧ csr.L_VAL = LV_OUT ∧ csr.lOff = lOff ∧
        σ.loc 0 = (csr.eOff nR : ℤ) ∧ csr.eOff nR ≤ cOff (nR * nI) ∧
        (∀ p < lOff (nR * nJ), 0 ≤ σ.mem (LV_OUT + p) ∧ σ.mem (LV_OUT + p) < ((2 ^ w' : ℕ) : ℤ)) ∧
        (∀ a, (a < T_OUT ∨ LV_OUT + lOff (nR * nJ) ≤ a) → σ.mem a = μ a) := by
  obtain ⟨i1, i2, i3, i4, i5, i6, o1, o2, o3, o4, o5, o6⟩ := hlay
  have hqP0 : 0 < (2 ^ w') := Nat.two_pow_pos w'
  set loc0 := frame [(((nR * nI) : ℕ) : ℤ), (nR : ℤ), (nI : ℤ), (((2 ^ w') : ℕ) : ℤ), (MOD : ℤ), (T_IN : ℤ),
        (T_OUT : ℤ), (CELL_OFF : ℤ), (E_OFF_OUT : ℤ), (E_I_OUT : ℤ), (ED_IN : ℤ), (L_OFF : ℤ),
        (ED_OUT : ℤ), (SEEN : ℤ), (LV_IN : ℤ), (LV_OUT : ℤ), (((nI * nJ) : ℕ) : ℤ), (((nR * nJ) : ℕ) : ℤ)] with hloc0
  unfold sr2hprBody sr2hprSteps
  -- 1. T
  refine sr_next (20 * (nI * nJ) + 10)
    (sr2hprMap_ends (rc := 26) (rn := 16) (ro := 6) (rt := 4) (ri := 5) (Q := (2 ^ w)) (qP := (2 ^ w'))
      (by omega) (by omega) (by omega) (by omega) (by simp [loc0, frame]) (by simp [loc0, frame])
      (by simp [loc0, frame]) (by simp [loc0, frame]) (sr2hpr_T_range hin.hT) hin.hmod
      i1 i6 (by omega) hsw hw1) (by omega) ?_
  rintro ⟨loc1, μ1⟩ ⟨hloc1, hT1, hfr1⟩
  dsimp only at hloc1 hT1 hfr1
  subst hloc1
  -- 2. SEEN
  refine sr_next (20 * (2 ^ w') + 10)
    (sr2hprZero_ends (rc := 26) (rn := 3) (rb := 13) (n := (2 ^ w')) (BUF := SEEN) (by omega) (by omega)
      (by simp [loc0, frame]) (by simp [loc0, frame]) (by omega) hsw hw1) (by omega) ?_
  rintro ⟨loc2, μ2⟩ ⟨hloc2, hS2, hfr2⟩
  dsimp only at hloc2 hS2 hfr2
  subst hloc2
  have hm2 : ∀ a, a < T_OUT → μ2 a = μ a := fun a ha => by
    rw [hfr2 a (Or.inl (by omega)), hfr1 a (Or.inl ha)]
  -- 3. cells
  refine sr_next (110 * (nR * nI) + 80 * (cOff (nR * nI)) + 20)
    (sr2hprCells_ends (N := (nR * nI)) (nR := nR) (nI := nI) (Q := (2 ^ w)) (qP := (2 ^ w')) (MOD := MOD)
      (CELL_OFF := CELL_OFF) (E_OFF_OUT := E_OFF_OUT) (E_I_OUT := E_I_OUT) (ED_IN := ED_IN)
      (ED_OUT := ED_OUT) (SEEN := SEEN) (cOff := cOff) hsw hw1 rfl hnI hqP0 hin.hc0 hin.hcmono
      (fun idx hidx => by rw [hm2 _ (by omega)]; exact hin.hcmem idx hidx)
      (fun p hp => by rw [hm2 _ (by omega)]; exact hin.hEv p hp)
      (fun x hx => by rw [hm2 _ (by omega)]; exact hin.hmod x hx)
      (fun r hr => by rw [hS2 r hr])
      (by omega) (by omega) (by omega) o2 o3 o4 (by omega)
      (by simp [loc0, frame]) (by simp [loc0, frame]) (by simp [loc0, frame]) (by simp [loc0, frame])
      (by simp [loc0, frame]) (by simp [loc0, frame]) (by simp [loc0, frame]) (by simp [loc0, frame])
      (by simp [loc0, frame])) (by omega) ?_
  rintro ⟨loc3, μ3⟩ ⟨hloc3, h20_3, hcells3, hrows3, hfr3⟩
  dsimp only at hloc3 h20_3 hcells3 hrows3 hfr3
  have hl3 : ∀ r, r ≠ 26 → (r < 18 ∨ 25 < r) → loc3 r = loc0 r := fun r h26 hr => by
    rw [hloc3 r hr]; simp [Function.update_of_ne h26]
  have hm3 : ∀ a, a < T_OUT → μ3 a = μ a := fun a ha => by
    rw [hfr3 a (Or.inl (by omega)), hm2 a ha]
  -- 4. L total
  have hLT : μ3 (L_OFF + (nR * nJ)) = ((lOff (nR * nJ)) : ℤ) := by rw [hm3 _ (by omega)]; exact hin.hlmem (nR * nJ) le_rfl
  refine sr_setThen ((lOff (nR * nJ)) : ℤ) ?_
    (sr_gv_load (sr_gv_addN (sr_gv_var (by rw [hl3 11 (by omega) (by omega)]; simp [loc0, frame]))
      (sr_gv_var (by rw [hl3 17 (by omega) (by omega)]; simp [loc0, frame])) (by omega)) (by omega) hLT)
    (by simp only [Expr.cost]; omega)
  -- 5. L values
  refine sr_next (20 * (lOff (nR * nJ)) + 10)
    (sr2hprMap_ends (rc := 26) (rn := 27) (ro := 15) (rt := 4) (ri := 14) (n := (lOff (nR * nJ))) (OUT := LV_OUT)
      (TAB := MOD) (IN := LV_IN) (Q := (2 ^ w)) (qP := (2 ^ w'))
      (by omega) (by omega) (by omega) (by omega) (by simp)
      (by rw [Function.update_of_ne (by omega), hl3 15 (by omega) (by omega)]; simp [loc0, frame])
      (by rw [Function.update_of_ne (by omega), hl3 4 (by omega) (by omega)]; simp [loc0, frame])
      (by rw [Function.update_of_ne (by omega), hl3 14 (by omega) (by omega)]; simp [loc0, frame])
      (fun c hc => by rw [hm3 _ (by omega)]; exact hin.hLv c hc)
      (fun x hx => by rw [hm3 _ (by omega)]; exact hin.hmod x hx)
      (by omega) (by omega) (by omega) hsw hw1) (by simp only [Expr.cost]; omega) ?_
  rintro ⟨loc4, μ4⟩ ⟨hloc4, hL4, hfr4⟩
  dsimp only at hloc4 hL4 hfr4
  subst hloc4
  have h20_4 : (Function.update (Function.update loc3 27 ((lOff (nR * nJ)) : ℤ)) 26 ((lOff (nR * nJ)) : ℤ)) 20 =
      (srReduceLOff cOff (fun p => (μ2 (ED_IN + p)).toNat % (2 ^ w')) (nR * nI) : ℤ) := by
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), h20_3]
  refine Ends.setLast ?_ trivial (by simp only [Expr.cost]; omega)
  simp only [Function.update_self, Expr.val, h20_4]
  -- the output facts
  have hm4 : ∀ a, a < LV_OUT → μ4 a = μ3 a := fun a ha => hfr4 a (Or.inl ha)
  have H : Sr2hprOut inst w' μ4 T_OUT E_OFF_OUT E_I_OUT ED_OUT L_OFF LV_OUT cOff lOff
      (fun p => (μ2 (ED_IN + p)).toNat) (fun p => (μ (LV_IN + p)).toNat)
      (fun p => (μ2 (ED_IN + p)).toNat % (2 ^ w')) := {
    hnI := hnI
    hf := fun _ => rfl
    hT := fun i j => by
      have hc : i.val * nJ + j.val < (nI * nJ) := sr2hpr_cell_lt i.isLt j.isLt
      rw [hm4 _ (by omega), hfr3 _ (Or.inl (by omega)), hfr2 _ (Or.inl (by omega)), add_assoc,
        hT1 _ hc, ← add_assoc,
        hin.hT i j, Int.toNat_natCast]
    hc0 := hin.hc0
    hcmono := hin.hcmono
    hev := fun p hp => by
      have := hin.hEv p hp; rw [hm2 _ (by omega)]; omega
    hEmem := fun v i d => by
      rw [hin.hEmem v i d]
      have hcell : v.val * nI + i.val + 1 ≤ (nR * nI) := by have := sr2hpr_cell_lt v.isLt i.isLt; omega
      have hcN := sr2hpr_mono_le hin.hcmono hcell (le_refl (nR * nI))
      constructor <;> rintro ⟨p, hp1, hp2, hpv⟩ <;> refine ⟨p, hp1, hp2, ?_⟩
      · rw [hm2 _ (by omega), hpv, Int.toNat_natCast]
      · have := hin.hEv p (by omega)
        have h2 := hm2 (ED_IN + p) (by omega)
        (try rw [h2] at hpv); (try rw [h2]); omega
    hcells := fun u hu i hi => by
      obtain ⟨hs, he⟩ := hcells3 u hu i hi
      have hlen := srDedupSlice_length_le (fun p => (μ2 (ED_IN + p)).toNat % (2 ^ w'))
        (cOff (u * nI + i)) (cOff (u * nI + i + 1) - cOff (u * nI + i))
      have hcell : u * nI + i + 1 ≤ (nR * nI) := by have := sr2hpr_cell_lt hu hi; omega
      have hle := sr2hpr_out_le (fun p => (μ2 (ED_IN + p)).toNat % (2 ^ w')) hin.hc0 hin.hcmono
        (u * nI + i) (by omega)
      have hcN := sr2hpr_mono_le hin.hcmono hcell (le_refl (nR * nI))
      have hcN' := hin.hcmono (u * nI + i) (by omega)
      refine ⟨fun t ht => ?_, fun t ht => ?_⟩
      · have ht' := ht; simp only [List.length_map] at ht'
        rw [hm4 _ (by omega)]; exact hs t ht
      · rw [hm4 _ (by omega)]; exact he t ht
    hrows := fun u hu => by
      rw [hm4 _ (by omega)]; exact hrows3 u hu
    hl0 := hin.hl0
    hlmono := hin.hlmono
    hlmem := fun idx hidx => by rw [hm4 _ (by omega), hm3 _ (by omega)]; exact hin.hlmem idx hidx
    hllen := hin.hllen
    hlv := fun p hp => by have := hin.hLv p hp; omega
    hLmem := fun v j l => by
      rw [hin.hLmem v j l]
      constructor <;> rintro ⟨p, hp1, hp2, hpv⟩ <;> refine ⟨p, hp1, hp2, ?_⟩
      · rw [hpv, Int.toNat_natCast]
      · have hidx := sr2hpr_cell_lt v.isLt j.isLt
        have hle := sr2hpr_mono_le hin.hlmono (show v.val * nJ + j.val + 1 ≤ (nR * nJ) by omega) (le_refl (nR * nJ))
        have := hin.hLv p (by omega); omega
    hLout := fun p hp => by
      rw [hL4 p hp, hm3 _ (by omega)] }
  obtain ⟨csr, e1, e2, e3, e4, e5, e6, e7, e8⟩ := sr2hpr_csr hw H
  refine ⟨csr, e1, e2, e3, e4, e5, e6, e8, by rw [e7], ?_, fun p hp => ?_, fun a ha => ?_⟩
  · rw [e7]; exact sr2hpr_out_le _ hin.hc0 hin.hcmono (nR * nI) le_rfl
  · rw [hL4 p hp]; constructor
    · positivity
    · have := Nat.mod_lt ((μ3 (LV_IN + p)).toNat) hqP0; omega
  · rw [hfr4 a (by omega), hfr3 a (by omega), hfr2 a (by omega), hfr1 a (by omega)]

/-- `sr2hpr_ends` as a call. -/
theorem sr2hpr_meets {lim : Limits} {P : Program} {p dd nR nI nJ w w' : ℕ} (hw : w' ≤ w)
    {inst : SrListInst nR nI nJ w} {μ : ℕ → ℤ}
    {MOD T_IN T_OUT CELL_OFF E_OFF_OUT E_I_OUT ED_IN L_OFF ED_OUT SEEN LV_IN LV_OUT : ℕ}
    {cOff lOff : ℕ → ℕ} (hp : P[p]? = some sr2hprBody)
    (hin : Sr2hprIn inst w' μ MOD T_IN CELL_OFF ED_IN L_OFF LV_IN cOff lOff)
    (hlay : Sr2hprLay nR nI nJ w w' cOff lOff MOD T_IN T_OUT CELL_OFF E_OFF_OUT E_I_OUT ED_IN L_OFF
      ED_OUT SEEN LV_IN LV_OUT lim.space)
    (hnI : 0 < nI) (hsw : (lim.space : ℤ) ≤ lim.word) (hw1 : (1 : ℤ) ≤ lim.word) :
    Meets lim P p dd
      [((nR * nI : ℕ) : ℤ), (nR : ℤ), (nI : ℤ), ((2 ^ w' : ℕ) : ℤ), (MOD : ℤ), (T_IN : ℤ),
        (T_OUT : ℤ), (CELL_OFF : ℤ), (E_OFF_OUT : ℤ), (E_I_OUT : ℤ), (ED_IN : ℤ), (L_OFF : ℤ),
        (ED_OUT : ℤ), (SEEN : ℤ), (LV_IN : ℤ), (LV_OUT : ℤ), ((nI * nJ : ℕ) : ℤ),
        ((nR * nJ : ℕ) : ℤ)] μ
      (sr2hprSteps (nI * nJ) (2 ^ w') (nR * nI) (cOff (nR * nI)) (lOff (nR * nJ))) fun r μ' =>
      ∃ csr : SrListCsr (inst.reduce hw) μ',
        csr.T_TAB = T_OUT ∧ csr.E_OFF = E_OFF_OUT ∧ csr.E_I = E_I_OUT ∧ csr.E_D = ED_OUT ∧
        csr.L_OFF = L_OFF ∧ csr.L_VAL = LV_OUT ∧ csr.lOff = lOff ∧
        r = (csr.eOff nR : ℤ) ∧ csr.eOff nR ≤ cOff (nR * nI) ∧
        (∀ q < lOff (nR * nJ), 0 ≤ μ' (LV_OUT + q) ∧ μ' (LV_OUT + q) < ((2 ^ w' : ℕ) : ℤ)) ∧
        (∀ a, (a < T_OUT ∨ LV_OUT + lOff (nR * nJ) ≤ a) → μ' a = μ a) :=
  Meets.of_body hp (sr2hpr_ends hw hin hlay hnI hsw hw1)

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
# Shared-rows 2.8532298: phase greedy, class weights (`ModSr2LayCoreRamPhaseWt`)

`sr2lcpWtBody`: args `[KT, W, NK]`. With `m = max KT`, `L = clog₂ m`, returns `D = 2^L` and writes
`W[k] = 2^(L − clog₂ KT[k])`, so `W[k] · 2^{clog₂ KT[k]} = D`.
Registers: `3 m, 4 k, 5 D, 6 c, 7 pc, 8 wt, 9 t`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lcp_pow_lt_iff (c i : ℕ) : 2 ^ i < c ↔ i < Nat.clog 2 c := by
  rw [← not_le, ← not_le, Nat.clog_le_iff_le_pow (by norm_num)]

/-- `while x < y: x := 2x` from `x = 2^a`. -/
theorem sr2lcp_dbl1_ends {lim : Limits} {P : Program} {d : ℕ} {loc μ : ℕ → ℤ} {x y a c : ℕ}
    (hxy : x ≠ y) (hx : loc x = ((2 ^ a : ℕ) : ℤ)) (hy : loc y = (c : ℤ)) (ha : a ≤ Nat.clog 2 c)
    (hw : ((2 ^ Nat.clog 2 c : ℕ) : ℤ) ≤ lim.word) (h2 : (2 : ℤ) ≤ lim.word) :
    Ends lim P d (.while (v x <' v y) (.set x (v x *' k 2))) ⟨loc, μ⟩ ((Nat.clog 2 c - a) * 10 + 4)
      fun σ => σ.mem = μ ∧ σ.loc = Function.update loc x ((2 ^ Nat.clog 2 c : ℕ) : ℤ) := by
  set L := Nat.clog 2 c
  let I (i : ℕ) (σ : State) : Prop :=
    σ.mem = μ ∧ σ.loc = Function.update loc x ((2 ^ (a + i) : ℕ) : ℤ)
  refine (Ends.while I (L - a) (fun _ => 6) ⟨rfl, by rw [add_zero, ← hx]; simp⟩ ?_ ?_).mono
    (by simp only [Cond.cost, Expr.cost, Finset.sum_const, Finset.card_range, smul_eq_mul]; omega)
    (fun _ h => h)
  · rintro i ⟨li, μi⟩ hi ⟨hm, hl⟩
    dsimp only at hm hl
    subst hl
    have hlt : 2 ^ (a + i) < c := (sr2lcp_pow_lt_iff c (a + i)).mpr (by omega)
    have hle : 2 ^ (a + i + 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
    refine ⟨⟨trivial, trivial⟩, by
      simp [Cond.Holds, Expr.val, Function.update_of_ne hxy.symm, hy]; exact_mod_cast hlt, ?_⟩
    refine sr_set ((2 ^ (a + i) * 2 : ℕ) : ℤ) ?_ (sr_gv_mulN (sr_gv_var (by simp))
      (sr_gv_const (c := 2) (by exact_mod_cast h2))
      (by rw [← pow_succ]; exact le_trans (by exact_mod_cast hle) hw)) (by light_time)
    exact ⟨hm, by
      show Function.update (Function.update loc x _) x _ = _
      rw [Function.update_idem, show a + (i + 1) = a + i + 1 by omega, pow_succ]⟩
  · rintro ⟨lf, μf⟩ ⟨hm, hl⟩
    dsimp only at hm hl
    subst hl
    have hcL : c ≤ 2 ^ L := Nat.le_pow_clog (by norm_num) c
    refine ⟨⟨trivial, trivial⟩, ?_, hm, by rw [show a + (L - a) = L by omega]⟩
    simp [Cond.Holds, Expr.val, Function.update_of_ne hxy.symm, hy, show a + (L - a) = L by omega]
    exact_mod_cast hcL

/-- `while x < y: x := 2x; z := 2z` from `x = 2^a`, `z = 2^b`. -/
theorem sr2lcp_dbl2_ends {lim : Limits} {P : Program} {d : ℕ} {loc μ : ℕ → ℤ} {x y z a b c : ℕ}
    (hxy : x ≠ y) (hzy : z ≠ y) (hxz : x ≠ z)
    (hx : loc x = ((2 ^ a : ℕ) : ℤ)) (hy : loc y = (c : ℤ)) (hz : loc z = ((2 ^ b : ℕ) : ℤ))
    (ha : a ≤ Nat.clog 2 c)
    (hw : ((2 ^ Nat.clog 2 c : ℕ) : ℤ) ≤ lim.word)
    (hwz : ((2 ^ (b + (Nat.clog 2 c - a)) : ℕ) : ℤ) ≤ lim.word) (h2 : (2 : ℤ) ≤ lim.word) :
    Ends lim P d (.while (v x <' v y) (.set x (v x *' k 2) ;; .set z (v z *' k 2))) ⟨loc, μ⟩
      ((Nat.clog 2 c - a) * 15 + 4)
      fun σ => σ.mem = μ ∧ σ.loc = Function.update (Function.update loc x
        ((2 ^ Nat.clog 2 c : ℕ) : ℤ)) z ((2 ^ (b + (Nat.clog 2 c - a)) : ℕ) : ℤ) := by
  set L := Nat.clog 2 c
  let I (i : ℕ) (σ : State) : Prop :=
    σ.mem = μ ∧ σ.loc = Function.update (Function.update loc x ((2 ^ (a + i) : ℕ) : ℤ)) z
      ((2 ^ (b + i) : ℕ) : ℤ)
  refine (Ends.while I (L - a) (fun _ => 11) ⟨rfl, ?_⟩ ?_ ?_).mono
    (by simp only [Cond.cost, Expr.cost, Finset.sum_const, Finset.card_range, smul_eq_mul]; omega)
    (fun _ h => h)
  · funext r
    by_cases hr : r = z
    · subst hr; simp [hz]
    · by_cases hr' : r = x
      · subst hr'; simp [hx, Function.update_of_ne hxz]
      · simp [Function.update_of_ne hr, Function.update_of_ne hr']
  · rintro i ⟨li, μi⟩ hi ⟨hm, hl⟩
    dsimp only at hm hl
    subst hl
    have hlt : 2 ^ (a + i) < c := (sr2lcp_pow_lt_iff c (a + i)).mpr (by omega)
    have hle : 2 ^ (a + i + 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hle' : 2 ^ (b + i + 1) ≤ 2 ^ (b + (L - a)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    refine ⟨⟨trivial, trivial⟩, by
      simp [Cond.Holds, Expr.val, Function.update_of_ne hxy.symm, Function.update_of_ne hzy.symm, hy,
        Function.update_of_ne hxz]
      exact_mod_cast hlt, ?_⟩
    refine sr_setThen ((2 ^ (a + i) * 2 : ℕ) : ℤ) ?_ (sr_gv_mulN
      (sr_gv_var (by simp [Function.update_of_ne hxz]))
      (sr_gv_const (c := 2) (by exact_mod_cast h2))
      (by rw [← pow_succ]; exact le_trans (by exact_mod_cast hle) hw)) (by light_time)
    refine sr_set ((2 ^ (b + i) * 2 : ℕ) : ℤ) ?_ (sr_gv_mulN
      (sr_gv_var (by simp [Function.update_of_ne hxz.symm]))
      (sr_gv_const (c := 2) (by exact_mod_cast h2))
      (by rw [← pow_succ]; exact le_trans (by exact_mod_cast hle') hwz)) (by light_time)
    refine ⟨hm, ?_⟩
    funext r
    by_cases hr : r = z
    · subst hr; simp; ring
    · by_cases hr' : r = x
      · subst hr'; simp [Function.update_of_ne hxz]; ring
      · simp [Function.update_of_ne hr, Function.update_of_ne hr']
  · rintro ⟨lf, μf⟩ ⟨hm, hl⟩
    dsimp only at hm hl
    subst hl
    have hcL : c ≤ 2 ^ L := Nat.le_pow_clog (by norm_num) c
    refine ⟨⟨trivial, trivial⟩, ?_, hm, by rw [show a + (L - a) = L by omega]⟩
    simp [Cond.Holds, Expr.val, Function.update_of_ne hxy.symm, Function.update_of_ne hzy.symm, hy,
      show a + (L - a) = L by omega, Function.update_of_ne hxz]
    exact_mod_cast hcL

/-- The weight body. -/
def sr2lcpWtBody : Stmt :=
  .set 3 (k 0) ;;
  Stmt.for 4 (v 2) (.ite (v 3 <' M (v 0 +' v 4)) (.set 3 (M (v 0 +' v 4))) .skip) ;;
  .set 5 (k 1) ;;
  .while (v 5 <' v 3) (.set 5 (v 5 *' k 2)) ;;
  Stmt.for 4 (v 2)
    (.set 6 (M (v 0 +' v 4)) ;; .set 7 (k 1) ;;
     .while (v 7 <' v 6) (.set 7 (v 7 *' k 2)) ;;
     .set 8 (k 1) ;; .set 9 (v 7) ;;
     .while (v 9 <' v 5) (.set 9 (v 9 *' k 2) ;; .set 8 (v 8 *' k 2)) ;;
     .store (v 1 +' v 4) (v 8)) ;;
  .set 0 (v 5)

/-- Time of the weight body, `L = clog₂ max`. -/
def sr2lcpWtTime (NK L : ℕ) : ℕ := NK * (15 * L + 120) + 10 * L + 60

/-- The maximum of the first `n` table entries. -/
def sr2lcpMax (kt : ℕ → ℕ) (n : ℕ) : ℕ := (Finset.range n).sup kt

set_option maxHeartbeats 2000000 in
theorem sr2lcpWt_meets {lim : Limits} {P : Program} {d iW : ℕ} {μ : ℕ → ℤ} {KT W NK : ℕ}
    (kt : ℕ → ℕ) (hP : P[iW]? = some sr2lcpWtBody)
    (hkt : ∀ kk < NK, μ (KT + kk) = (kt kk : ℤ))
    (hdisj : KT + NK ≤ W ∨ W + NK ≤ KT)
    (hspK : KT + NK ≤ lim.space) (hspW : W + NK ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (h2 : (2 : ℤ) ≤ lim.word)
    (hw : ((2 ^ Nat.clog 2 (sr2lcpMax kt NK) : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P iW d [(KT : ℤ), (W : ℤ), (NK : ℤ)] μ
      (sr2lcpWtTime NK (Nat.clog 2 (sr2lcpMax kt NK))) fun r μ' =>
      r = ((2 ^ Nat.clog 2 (sr2lcpMax kt NK) : ℕ) : ℤ) ∧
      (∀ kk < NK, μ' (W + kk) =
        ((2 ^ (Nat.clog 2 (sr2lcpMax kt NK) - Nat.clog 2 (kt kk)) : ℕ) : ℤ)) ∧
      ∀ a, (a < W ∨ W + NK ≤ a) → μ' a = μ a := by
  refine Meets.of_body hP ?_
  unfold sr2lcpWtBody sr2lcpWtTime
  set m := sr2lcpMax kt NK with hm
  set L := Nat.clog 2 m with hL
  have hle : ∀ a : ℕ, a ≤ lim.space → ((a : ℕ) : ℤ) ≤ lim.word :=
    fun a ha => le_trans (by exact_mod_cast ha) hsw
  have hktm : ∀ kk < NK, kt kk ≤ m := fun kk hk =>
    Finset.le_sup (f := kt) (Finset.mem_range.mpr hk)
  have hmw : (m : ℤ) ≤ lim.word := le_trans (by exact_mod_cast Nat.le_pow_clog (by norm_num) m) hw
  have hktL : ∀ kk < NK, Nat.clog 2 (kt kk) ≤ L := fun kk hk => Nat.clog_mono_right 2 (hktm kk hk)
  set args : List ℤ := [(KT : ℤ), (W : ℤ), (NK : ℤ)] with hargs
  refine sr_setThen ((0 : ℕ) : ℤ) ?_ (sr_gv_const (by omega)) (by light_time)
  -- the maximum
  let I1 (j : ℕ) (σ : State) : Prop :=
    σ.mem = μ ∧ (∀ r < 3, σ.loc r = frame args r) ∧ σ.loc 3 = (sr2lcpMax kt j : ℤ)
  refine sr_next (Q1 := fun σ => σ.mem = μ ∧ (∀ r < 3, σ.loc r = frame args r) ∧
      σ.loc 3 = (m : ℤ)) (NK * 30 + 10)
    (Ends.for I1 NK 20 ⟨rfl, fun r hr => by simp [Function.update_of_ne (show r ≠ 3 by omega),
        Function.update_of_ne (show r ≠ 4 by omega)], by simp [sr2lcpMax]⟩ ?_
      (fun σ _ h => ⟨h.1, h.2.1, by rw [h.2.2]⟩) ?_ (hle _ (by omega)) (by
        simp only [Expr.cost]
        have := Nat.mul_le_mul_left NK (show 1 + 20 + 7 ≤ 30 by omega)
        linarith))
    (by light_time) ?_
  · rintro j ⟨lj, μj⟩ hj h4 ⟨hmj, hl, h3⟩
    dsimp only at hmj hl h3 h4
    subst μj
    have e0 : lj 0 = KT := by simpa [hargs] using hl 0 (by omega)
    have hsucc : sr2lcpMax kt (j + 1) = max (sr2lcpMax kt j) (kt j) := by
      simp only [sr2lcpMax]; rw [Finset.range_add_one, Finset.sup_insert, max_comm]
    have hmj' : sr2lcpMax kt j ≤ m := Finset.sup_mono (Finset.range_subset_range.mpr (by omega))
    have gA : SrGives lim ⟨lj, μ⟩ (v 0 +' v 4) ((KT + j : ℕ) : ℤ) :=
      sr_gv_addN (sr_gv_var e0) (sr_gv_var h4) (hle _ (by omega))
    have gM : SrGives lim ⟨lj, μ⟩ (M (v 0 +' v 4)) ((kt j : ℕ) : ℤ) :=
      sr_gv_load gA (by omega) (hkt j hj)
    have hkt' : μ ((KT : ℤ) + (j : ℤ)).toNat = kt j := by
      rw [show ((KT : ℤ) + j).toNat = KT + j by omega]; exact hkt j hj
    refine Ends.ite 10 ⟨trivial, gM.1⟩ (fun hc => ?_) (fun hc => ?_) (by light_time)
    · have hlt : sr2lcpMax kt j < kt j := by
        simp [Cond.Holds, Expr.val, Op.eval, h3, e0, h4, hkt j hj] at hc; exact_mod_cast hc
      refine sr_set ((kt j : ℕ) : ℤ) ?_ gM (by light_time)
      refine ⟨by simp [h4], rfl, fun r hr => ?_, by simp [hsucc, max_eq_right hlt.le]⟩
      simp [Function.update_of_ne (show r ≠ 3 by omega), Function.update_of_ne (show r ≠ 4 by omega),
        hl r hr]
    · have hlt : ¬ sr2lcpMax kt j < kt j := by
        intro h; apply hc; simp [Cond.Holds, Expr.val, Op.eval, h3, e0, h4, hkt j hj]; exact_mod_cast h
      refine Ends.skip ⟨by simp [h4], rfl, fun r hr => ?_, by
        simp [hsucc, max_eq_left (not_lt.mp hlt), h3]⟩
      simp [Function.update_of_ne (show r ≠ 4 by omega), hl r hr]
  · rintro j ⟨lj, μj⟩ _ _ ⟨_, hl, _⟩
    dsimp only at hl
    exact ⟨trivial, by simp [Expr.val, hl 2 (by omega), hargs]⟩
  rintro ⟨l1, μ1⟩ ⟨hm1, hl1, h31⟩
  dsimp only at hm1 hl1 h31
  subst μ1
  -- D
  refine sr_setThen ((2 ^ 0 : ℕ) : ℤ) ?_ (sr_gv_const (by simp; omega)) (by light_time)
  refine sr_next (L * 10 + 4) (sr2lcp_dbl1_ends (x := 5) (y := 3) (a := 0) (c := m) (by omega)
    (by simp) (by simp [h31]) (Nat.zero_le _) hw h2) (by light_time) ?_
  rintro ⟨l2, μ2⟩ ⟨hm2, hl2⟩
  dsimp only at hm2 hl2
  subst μ2 l2
  set l2 := Function.update (Function.update l1 5 ((2 ^ 0 : ℕ) : ℤ)) 5 ((2 ^ L : ℕ) : ℤ) with hl2
  have g5 : l2 5 = ((2 ^ L : ℕ) : ℤ) := by simp [hl2]
  have e0 : l2 0 = KT := by simpa [hl2, hargs] using hl1 0 (by omega)
  have e1 : l2 1 = W := by simpa [hl2, hargs] using hl1 1 (by omega)
  have e2 : l2 2 = NK := by
    simp only [hl2]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    simpa [hargs] using hl1 2 (by omega)
  -- weights
  let I2 (j : ℕ) (σ : State) : Prop :=
    (∀ r < 6, r ≠ 4 → σ.loc r = l2 r) ∧
    (∀ kk < j, σ.mem (W + kk) = ((2 ^ (L - Nat.clog 2 (kt kk)) : ℕ) : ℤ)) ∧
    ∀ a, (a < W ∨ W + j ≤ a) → σ.mem a = μ a
  refine sr_next (Q1 := fun σ => (∀ r < 6, r ≠ 4 → σ.loc r = l2 r) ∧
      (∀ kk < NK, σ.mem (W + kk) = ((2 ^ (L - Nat.clog 2 (kt kk)) : ℕ) : ℤ)) ∧
      ∀ a, (a < W ∨ W + NK ≤ a) → σ.mem a = μ a) (NK * (15 * L + 90) + 10)
    (Ends.for I2 NK (15 * L + 80) ⟨fun r hr hr4 => by simp [Function.update_of_ne hr4], fun kk hk => by omega,
        fun _ _ => rfl⟩ ?_ (fun σ _ h => h) ?_ (hle _ (by omega)) (by
        simp only [Expr.cost]
        have := Nat.mul_le_mul_left NK (show 1 + (15 * L + 80) + 7 ≤ 15 * L + 90 by omega)
        linarith))
    (by
      simp only [Expr.cost, Cond.cost]
      have : NK * (15 * L + 120) = NK * (15 * L + 90) + NK * 30 := by ring
      omega) ?_
  · rintro j ⟨lj, μj⟩ hj h4 ⟨hl, hdone, hout⟩
    dsimp only at hl hdone hout h4
    have f0 : lj 0 = KT := by rw [hl 0 (by omega) (by omega), e0]
    have f1 : lj 1 = W := by rw [hl 1 (by omega) (by omega), e1]
    have f5 : lj 5 = ((2 ^ L : ℕ) : ℤ) := by rw [hl 5 (by omega) (by omega), g5]
    have hKj : μj (KT + j) = (kt j : ℤ) := by
      rw [hout _ (by rcases hdisj with h | h <;> omega)]; exact hkt j hj
    have gA : SrGives lim ⟨lj, μj⟩ (v 0 +' v 4) ((KT + j : ℕ) : ℤ) :=
      sr_gv_addN (sr_gv_var f0) (sr_gv_var h4) (hle _ (by omega))
    refine sr_setThen ((kt j : ℕ) : ℤ) ?_ (sr_gv_load gA (by omega) hKj) (by light_time)
    refine sr_setThen ((2 ^ 0 : ℕ) : ℤ) ?_ (sr_gv_const (by simp; omega)) (by light_time)
    set c := kt j with hc
    set ℓ := Nat.clog 2 c with hℓ
    have hℓL : ℓ ≤ L := hktL j hj
    have hwℓ : ((2 ^ ℓ : ℕ) : ℤ) ≤ lim.word :=
      le_trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hℓL) hw
    refine sr_next (ℓ * 10 + 4) (sr2lcp_dbl1_ends (x := 7) (y := 6) (a := 0) (c := c) (by omega)
      (by simp) (by simp) (Nat.zero_le _) hwℓ h2) (by light_time) ?_
    rintro ⟨l3, μ3⟩ ⟨hm3, hl3⟩
    dsimp only at hm3 hl3
    subst μ3 l3
    refine sr_setThen ((2 ^ 0 : ℕ) : ℤ) ?_ (sr_gv_const (by simp; omega)) (by light_time)
    refine sr_setThen ((2 ^ ℓ : ℕ) : ℤ) ?_ (sr_gv_var (by simp [hℓ])) (by light_time)
    have hcl : Nat.clog 2 (2 ^ L) = L := Nat.clog_pow 2 L (by norm_num)
    refine sr_next ((L - ℓ) * 15 + 4) ((sr2lcp_dbl2_ends (x := 9) (y := 5) (z := 8) (a := ℓ)
      (b := 0) (c := 2 ^ L) (by omega) (by omega) (by omega) (by simp) (by simp [f5])
      (by simp) (by rw [hcl]; exact hℓL) (by rw [hcl]; exact hw)
      (by rw [hcl]; exact le_trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)) hw)
      h2).mono (by rw [hcl]) (fun _ h => h)) (by light_time) ?_
    rintro ⟨l4, μ4⟩ ⟨hm4, hl4⟩
    dsimp only at hm4 hl4
    subst μ4 l4
    rw [hcl]
    refine sr_store (W + j) ((2 ^ (0 + (L - ℓ)) : ℕ) : ℤ) ?_
      ⟨sr_gv_addN (sr_gv_var (by simp [f1])) (sr_gv_var (by simp [h4])) (hle _ (by omega)),
       sr_gv_var (by simp), by omega⟩ (by light_time)
    refine ⟨by simp [h4], fun r hr hr4 => ?_, fun kk hk => ?_, fun a ha => ?_⟩
    · simp [Function.update_of_ne (show r ≠ 4 by omega), Function.update_of_ne (show r ≠ 6 by omega),
        Function.update_of_ne (show r ≠ 7 by omega), Function.update_of_ne (show r ≠ 8 by omega),
        Function.update_of_ne (show r ≠ 9 by omega), hl r hr hr4]
    · dsimp only
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
      · rw [Function.update_of_ne (by omega)]; exact hdone kk hk
      · simp [hℓ, hc]
    · dsimp only; rw [Function.update_of_ne (by omega)]; exact hout a (by omega)
  · rintro j ⟨lj, μj⟩ _ _ ⟨hl, _, _⟩
    dsimp only at hl
    exact ⟨trivial, by simp [Expr.val, hl 2 (by omega) (by omega), e2]⟩
  rintro ⟨l5, μ5⟩ ⟨hl5, hdone, hout⟩
  dsimp only at hl5 hdone hout
  refine sr_set ((2 ^ L : ℕ) : ℤ) ?_ (sr_gv_var (by rw [hl5 5 (by omega) (by omega), g5])) (by
    simp only [Expr.cost]
    have : NK * (15 * L + 120) = NK * (15 * L + 90) + NK * 30 := by ring
    omega)
  exact ⟨by simp, hdone, hout⟩

end APSPResearch.Modular.SharedRows

end
end

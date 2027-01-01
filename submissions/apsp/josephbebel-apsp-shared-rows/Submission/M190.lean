module

public import Submission.M110
public import Submission.M113
public import Submission.M117
public import Submission.M126
public import Submission.M129
public import Submission.M13
public import Submission.M134
public import Submission.M142
public import Submission.M160
public import Submission.M164
public import Submission.M169
public import Submission.M17
public import Submission.M170
public import Submission.M172
public import Submission.M186
public import Submission.M187
public import Submission.M188
public import Submission.M189
public import Submission.M194
public import Submission.M196
public import Submission.M201
public import Submission.M346
public import Submission.M347
public import Submission.M350
public import Submission.M351
public import Submission.M72
public meta import Submission.M8
set_option autoImplicit true
set_option maxHeartbeats 800000


section

@[expose] public section


/-!
# Hub planner core, stage G: bounds for the bins' `Ok` (`ModSr2Hub2PlanQCoreGOkA`)

Prefix `sr2h2qcgo`. Pure helpers for `sr2h2qcg_ok` (ModSr2Hub2PlanQCoreGStubs):

* `sr2h2qcgo_ans_bd`: the raw answers of a cyclic-monomial product are in `[0, 2·B0]`,
  `B0 = AB^t·ABU^t·L·Bd²`, when the left entries are at most `Bd` (`1 ≤ Bd`, `Φ` 0/1).
* `sr2h2qcgoW M sI kI`: the polynomial need `W` (words, cells and depth all one polynomial `P`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. The product's words -/

/-- Coefficient bound for `incProdCoeff` when `|X|, |Y| ≤ Bd` (copy of `incProdList_abs_le`). -/
theorem sr2h2qcgo_list_abs_le {inst : IncProdInst}
    (hΦ : ∀ v ∈ inst.Φ, v = 0 ∨ v = 1)
    (hX : ∀ v ∈ inst.X, |v| ≤ inst.Bd) (hY : ∀ v ∈ inst.Y, |v| ≤ inst.Bd) :
    ∀ v ∈ incProdList inst, |v| ≤ ((inst.nAB * inst.nABU * inst.L * inst.Bd * inst.Bd : ℕ) : ℤ) := by
  intro v hv
  simp only [incProdList, List.mem_map, List.mem_range] at hv
  obtain ⟨k, _, rfl⟩ := hv
  unfold incProdCoeff
  have hphi_bd : ∀ acu abu cu, |incPhi inst acu abu cu| ≤ 1 := by
    intro acu abu cu
    unfold incPhi
    rw [Finset.abs_prod]
    refine Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ => ?_
    set idx := (incDigit inst.d.ACU acu i * inst.d.ABU + incDigit inst.d.ABU abu i) * inst.d.CU +
      incDigit inst.d.CU cu i
    by_cases hlt : idx < inst.Φ.length
    · rw [List.getD_eq_getElem _ _ hlt]
      rcases hΦ _ (List.getElem_mem hlt) with h0 | h1
      · simp [h0]
      · simp [h1]
    · rw [List.getD_eq_default _ _ (by omega)]; simp
  have hgetX : ∀ i, |inst.X.getD i 0| ≤ inst.Bd := fun i => by
    by_cases hlt : i < inst.X.length
    · rw [List.getD_eq_getElem _ _ hlt]; exact hX _ (List.getElem_mem hlt)
    · rw [List.getD_eq_default _ _ (by omega)]; simp
  have hgetY : ∀ i, |inst.Y.getD i 0| ≤ inst.Bd := fun i => by
    by_cases hlt : i < inst.Y.length
    · rw [List.getD_eq_getElem _ _ hlt]; exact hY _ (List.getElem_mem hlt)
    · rw [List.getD_eq_default _ _ (by omega)]; simp
  calc |∑ ab ∈ Finset.range inst.nAB, ∑ abu ∈ Finset.range inst.nABU, _|
      ≤ ∑ ab ∈ Finset.range inst.nAB, |∑ abu ∈ Finset.range inst.nABU, _| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ab ∈ Finset.range inst.nAB, ∑ _abu ∈ Finset.range inst.nABU,
        ((inst.L * inst.Bd * inst.Bd : ℕ) : ℤ) := by
        refine Finset.sum_le_sum fun ab _ => (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun abu _ => ?_)
        rw [abs_mul]
        calc |incPhi inst _ abu _| * |∑ e₁ ∈ Finset.range inst.L, _|
            ≤ 1 * (∑ _e₁ ∈ Finset.range inst.L, ((inst.Bd * inst.Bd : ℕ) : ℤ)) := by
              refine mul_le_mul (hphi_bd _ _ _) ?_ (abs_nonneg _) zero_le_one
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e₁ _ => ?_)
              split_ifs
              · rw [abs_mul, Nat.cast_mul]
                exact mul_le_mul (hgetX _) (hgetY _) (abs_nonneg _) (by positivity)
              · simp; positivity
          _ = ((inst.L * inst.Bd * inst.Bd : ℕ) : ℤ) := by simp [mul_assoc]
    _ = ((inst.nAB * inst.nABU * inst.L * inst.Bd * inst.Bd : ℕ) : ℤ) := by
        simp [Finset.sum_const, Finset.card_range]; ring

/-- The product's words are nonnegative when `X`, `Y` are and `Φ` is 0/1. -/
theorem sr2h2qcgo_list_nonneg {inst : IncProdInst}
    (hΦ : ∀ v ∈ inst.Φ, v = 0 ∨ v = 1)
    (hX : ∀ v ∈ inst.X, 0 ≤ v) (hY : ∀ v ∈ inst.Y, 0 ≤ v) :
    ∀ v ∈ incProdList inst, 0 ≤ v := by
  intro v hv
  simp only [incProdList, List.mem_map, List.mem_range] at hv
  obtain ⟨k, _, rfl⟩ := hv
  unfold incProdCoeff
  have hphi : ∀ acu abu cu, 0 ≤ incPhi inst acu abu cu := by
    intro acu abu cu
    unfold incPhi
    refine Finset.prod_nonneg fun i _ => ?_
    set idx := (incDigit inst.d.ACU acu i * inst.d.ABU + incDigit inst.d.ABU abu i) * inst.d.CU +
      incDigit inst.d.CU cu i
    by_cases hlt : idx < inst.Φ.length
    · rw [List.getD_eq_getElem _ _ hlt]
      rcases hΦ _ (List.getElem_mem hlt) with h0 | h1
      · simp [h0]
      · simp [h1]
    · rw [List.getD_eq_default _ _ (by omega)]
  have hgetX : ∀ i, 0 ≤ inst.X.getD i 0 := fun i => by
    by_cases hlt : i < inst.X.length
    · rw [List.getD_eq_getElem _ _ hlt]; exact hX _ (List.getElem_mem hlt)
    · rw [List.getD_eq_default _ _ (by omega)]
  have hgetY : ∀ i, 0 ≤ inst.Y.getD i 0 := fun i => by
    by_cases hlt : i < inst.Y.length
    · rw [List.getD_eq_getElem _ _ hlt]; exact hY _ (List.getElem_mem hlt)
    · rw [List.getD_eq_default _ _ (by omega)]
  refine Finset.sum_nonneg fun ab _ => Finset.sum_nonneg fun abu _ => ?_
  refine mul_nonneg (hphi _ _ _) (Finset.sum_nonneg fun e₁ _ => ?_)
  split_ifs
  · exact mul_nonneg (hgetX _) (hgetY _)
  · exact le_rfl

/-- Words of a list in `[0, B]` give `getD` in `[0, B]`. -/
theorem sr2h2qcgo_getD_bd {l : List ℤ} {B : ℤ} (hB : 0 ≤ B) (h : ∀ v ∈ l, 0 ≤ v ∧ v ≤ B)
    (i : ℕ) : 0 ≤ l.getD i 0 ∧ l.getD i 0 ≤ B := by
  by_cases hlt : i < l.length
  · rw [List.getD_eq_getElem _ _ hlt]; exact h _ (List.getElem_mem hlt)
  · rw [List.getD_eq_default _ _ (by omega)]; exact ⟨le_rfl, hB⟩

/-- The two lifts of a raw answer. -/
theorem sr2h2qcgo_lift {l : List ℤ} {B : ℤ} (hB : 0 ≤ B) (h : ∀ v ∈ l, 0 ≤ v ∧ v ≤ B)
    (i i' j j' : ℕ) (c : Prop) [Decidable c] :
    (0 ≤ ((l.getD i 0, l.getD i' 0) + (if c then (l.getD j 0, l.getD j' 0) else (0, 0))).1 ∧
      ((l.getD i 0, l.getD i' 0) + (if c then (l.getD j 0, l.getD j' 0) else (0, 0))).1 ≤ 2 * B) ∧
    (0 ≤ ((l.getD i 0, l.getD i' 0) + (if c then (l.getD j 0, l.getD j' 0) else (0, 0))).2 ∧
      ((l.getD i 0, l.getD i' 0) + (if c then (l.getD j 0, l.getD j' 0) else (0, 0))).2 ≤ 2 * B) := by
  obtain ⟨a1, a2⟩ := sr2h2qcgo_getD_bd hB h i
  obtain ⟨b1, b2⟩ := sr2h2qcgo_getD_bd hB h i'
  obtain ⟨c1, c2⟩ := sr2h2qcgo_getD_bd hB h j
  obtain ⟨d1, d2⟩ := sr2h2qcgo_getD_bd hB h j'
  split_ifs
  · simp only [Prod.fst_add, Prod.snd_add]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
  · simp only [Prod.fst_add, Prod.snd_add, add_zero]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

/-- The masked instance's `X`, `Y` words lie in `[0, Bd]`. -/
theorem sr2h2qcgo_XY {nB numI nJ w nP nBin nRow nMid : ℕ}
    (s : List IncFactor × ℕ) (t : ℕ) (Φ_block : List ℤ) (inst : SrListInst nB numI nJ w)
    (eyMask : Fin numI → Fin nJ → Bool) (pool : Fin nJ → Fin nP)
    (pointBin : Fin nB × Fin nP → Fin nBin) (pointFullRow : Fin nB × Fin nP → Fin nRow)
    (pointPhase : Fin nB × Fin nP → ZMod (2 ^ w)) (leftMiddle : Fin nB → Fin nJ → Fin nMid)
    (decodeMid : Fin nMid → Option (Fin nJ)) (Bd PHI X_OUT Y_OUT Z_OUT : ℕ) (hBd : 1 ≤ Bd)
    (hbdX : ∀ ac (bin : Fin nBin) (mid : Fin nMid) (e₁ : ℕ),
      (srCyclicLeftEntry inst pool pointBin pointFullRow pointPhase leftMiddle
        ((incMixDims s.1 s.2).CU ^ t) ac bin mid e₁).1 ≤ Bd ∧
      (srCyclicLeftEntry inst pool pointBin pointFullRow pointPhase leftMiddle
        ((incMixDims s.1 s.2).CU ^ t) ac bin mid e₁).2 ≤ Bd) :
    (∀ v ∈ (srCyclicMenuIncInstMasked s t Φ_block inst eyMask pool pointBin pointFullRow
        pointPhase leftMiddle decodeMid Bd PHI X_OUT Y_OUT Z_OUT).X, 0 ≤ v ∧ v ≤ Bd) ∧
    (∀ v ∈ (srCyclicMenuIncInstMasked s t Φ_block inst eyMask pool pointBin pointFullRow
        pointPhase leftMiddle decodeMid Bd PHI X_OUT Y_OUT Z_OUT).Y, 0 ≤ v ∧ v ≤ Bd) := by
  have hB1 : (1 : ℤ) ≤ Bd := by exact_mod_cast hBd
  constructor
  · intro v hv
    simp only [srCyclicMenuIncInstMasked, List.mem_map, List.mem_range] at hv
    rcases hv with ⟨k, _, rfl⟩
    split_ifs with h1 h2
    · exact ⟨(srCyclicLeftEntry_nonneg inst pool pointBin pointFullRow pointPhase leftMiddle
        _ _ _ _ _).1, (hbdX _ _ _ _).1⟩
    · exact ⟨(srCyclicLeftEntry_nonneg inst pool pointBin pointFullRow pointPhase leftMiddle
        _ _ _ _ _).2, (hbdX _ _ _ _).2⟩
    · exact ⟨le_rfl, by omega⟩
  · intro v hv
    simp only [srCyclicMenuIncInstMasked, List.mem_map, List.mem_range] at hv
    rcases hv with ⟨k, _, rfl⟩
    split_ifs with h1
    · split
      · split_ifs
        · exact ⟨zero_le_one, hB1⟩
        · exact ⟨le_rfl, by omega⟩
      · exact ⟨le_rfl, by omega⟩
    · exact ⟨le_rfl, by omega⟩

/-- **Raw answers** of a masked cyclic product lie in `[0, 2·B0]`. -/
theorem sr2h2qcgo_ans_bd {nB numI nJ w nP nBin nRow nMid nR : ℕ}
    (s : List IncFactor × ℕ) (t : ℕ) (Φ_block : List ℤ) (inst : SrListInst nB numI nJ w)
    (eyMask : Fin numI → Fin nJ → Bool) (pool : Fin nJ → Fin nP)
    (pointBin : Fin nB × Fin nP → Fin nBin) (pointFullRow : Fin nB × Fin nP → Fin nRow)
    (pointPhase : Fin nB × Fin nP → ZMod (2 ^ w)) (leftMiddle : Fin nB → Fin nJ → Fin nMid)
    (decodeMid : Fin nMid → Option (Fin nJ)) (Bd PHI X_OUT Y_OUT Z_OUT : ℕ) (hBd : 1 ≤ Bd)
    (hΦ : ∀ v ∈ Φ_block, v = 0 ∨ v = 1)
    (hbdX : ∀ ac (bin : Fin nBin) (mid : Fin nMid) (e₁ : ℕ),
      (srCyclicLeftEntry inst pool pointBin pointFullRow pointPhase leftMiddle
        ((incMixDims s.1 s.2).CU ^ t) ac bin mid e₁).1 ≤ Bd ∧
      (srCyclicLeftEntry inst pool pointBin pointFullRow pointPhase leftMiddle
        ((incMixDims s.1 s.2).CU ^ t) ac bin mid e₁).2 ≤ Bd)
    (readBlock : Fin nR → Fin nB) (readI : Fin nR → Fin numI) (readD : Fin nR → ZMod (2 ^ w))
    (r : Fin nR) (a : Fin nP) :
    let x := srCyclicMenuIncInstMasked s t Φ_block inst eyMask pool pointBin pointFullRow
      pointPhase leftMiddle decodeMid Bd PHI X_OUT Y_OUT Z_OUT
    let ans := srCyclicRawAnswer x pointBin pointFullRow pointPhase readBlock readI readD r a
    let B0 : ℤ := (((incMixDims s.1 s.2).AB ^ t * (incMixDims s.1 s.2).ABU ^ t * (2 * 2 ^ w) *
      Bd * Bd : ℕ) : ℤ)
    (0 ≤ ans.1 ∧ ans.1 ≤ 2 * B0) ∧ (0 ≤ ans.2 ∧ ans.2 ≤ 2 * B0) := by
  intro x ans B0
  obtain ⟨hX, hY⟩ := sr2h2qcgo_XY s t Φ_block inst eyMask pool pointBin pointFullRow pointPhase
    leftMiddle decodeMid Bd PHI X_OUT Y_OUT Z_OUT hBd hbdX
  have hB0 : 0 ≤ B0 := by positivity
  have hl : ∀ v ∈ incProdList x, 0 ≤ v ∧ v ≤ B0 := by
    intro v hv
    have h1 := sr2h2qcgo_list_nonneg (inst := x) hΦ (fun v hv => (hX v hv).1)
      (fun v hv => (hY v hv).1) v hv
    have h2 := sr2h2qcgo_list_abs_le (inst := x) hΦ
      (fun v hv => by rw [abs_of_nonneg (hX v hv).1]; exact (hX v hv).2)
      (fun v hv => by rw [abs_of_nonneg (hY v hv).1]; exact (hY v hv).2) v hv
    exact ⟨h1, le_trans (le_abs_self v) h2⟩
  exact sr2h2qcgo_lift hB0 hl _ _ _ _ _

/-! ## 2. The need `W` -/

/-- Per menu entry: the word bounds of `CU^t`, `ABU^t`, the answers, and the native's need at any
`t ≤ T = 3 (log₂ n + 1)`, `Bd ≤ 4 (n + 1)²` (`ps = [n, q, K]`). -/
def sr2h2qcgoA (sI kI : ℕ) (s : List IncFactor × ℕ) (ps : List ℕ) : ℕ :=
  ((incMixDims s.1 s.2).CU + 1) ^ sr2lbnT 3 (ps.getD 0 0) +
    ((incMixDims s.1 s.2).ABU + 1) ^ sr2lbnT 3 (ps.getD 0 0) +
    2 * (((incMixDims s.1 s.2).AB + 1) ^ sr2lbnT 3 (ps.getD 0 0) *
      ((incMixDims s.1 s.2).ABU + 1) ^ sr2lbnT 3 (ps.getD 0 0) * (2 * ps.getD 1 0) *
      (4 * ((ps.getD 0 0 + 1) * (ps.getD 0 0 + 1))) * (4 * ((ps.getD 0 0 + 1) * (ps.getD 0 0 + 1)))) +
    2 ^ sI * sr2lbnUB s (sr2lbnT 3 (ps.getD 0 0)) (ps.getD 1 0) (4 * ((ps.getD 0 0 + 1) * (ps.getD 0 0 + 1))) ^ kI

/-- The polynomial of `W`. -/
def sr2h2qcgoP (M sI kI : ℕ) (ps : List ℕ) : ℕ :=
  4 + 4 * ps.getD 1 0 + 4 * ((ps.getD 0 0 + 1) * (ps.getD 0 0 + 1)) +
    ((sr2hbRootMenu M).map fun s => sr2h2qcgoA sI kI s ps).sum

/-- **The need `W`** of the bins' `Ok`: words, cells and depth all `P`. -/
def sr2h2qcgoW (M sI kI : ℕ) (ps : List ℕ) : Need :=
  ⟨sr2h2qcgoP M sI kI ps, sr2h2qcgoP M sI kI ps, sr2h2qcgoP M sI kI ps⟩

/-- Polynomial combinators, applied structurally at reducible transparency (the plain
`sr2lbn_poly` unfolds `Nat.pow`/`Nat.log2` when a branch does not match). -/
macro "sr2h2qcgo_poly" : tactic =>
  `(tactic| repeat' (first
    | with_reducible exact sr2lbnP_epow 3 _
    | with_reducible exact sr2lbnP_T 3
    | with_reducible exact sr2lchP_getD _
    | with_reducible exact sr2lchP_const _
    | with_reducible apply sr2lchP_add
    | with_reducible apply sr2lchP_mul
    | with_reducible apply sr2lchP_pow))

theorem sr2h2qcgoA_poly (sI kI : ℕ) (s : List IncFactor × ℕ) :
    Sr2lchPoly (sr2h2qcgoA sI kI s) := by
  unfold sr2h2qcgoA sr2lbnUB sr2lbnSB
  simp only [List.map_append, List.prod_append, List.map_cons, List.prod_cons, List.map_nil,
    List.prod_nil]
  sr2h2qcgo_poly

theorem sr2h2qcgoP_poly (M sI kI : ℕ) : Sr2lchPoly (sr2h2qcgoP M sI kI) := by
  unfold sr2h2qcgoP
  exact sr2lchP_add (sr2lchP_add (sr2lchP_add (sr2lchP_const 4)
    (sr2lchP_mul (sr2lchP_const 4) (sr2lchP_getD 1)))
    (sr2lchP_mul (sr2lchP_const 4) (sr2lchP_mul (sr2lchP_add (sr2lchP_getD 0)
      (sr2lchP_const 1)) (sr2lchP_add (sr2lchP_getD 0) (sr2lchP_const 1)))))
    (sr2lchP_sum _ _ fun s _ => sr2h2qcgoA_poly sI kI s)

theorem sr2h2qcgoW_poly (M sI kI : ℕ) : PolyNeedN (sr2h2qcgoW M sI kI) :=
  sr2lchP_needN (sr2h2qcgoP_poly M sI kI) (sr2h2qcgoP_poly M sI kI) (sr2h2qcgoP_poly M sI kI)

theorem sr2h2qcgoA_le {M sI kI : ℕ} {s : List IncFactor × ℕ} (hs : s ∈ sr2hbRootMenu M)
    (ps : List ℕ) : sr2h2qcgoA sI kI s ps ≤ sr2h2qcgoP M sI kI ps := by
  unfold sr2h2qcgoP
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun s => sr2h2qcgoA sI kI s ps) hs)
  omega

/-! ## 3. Arithmetic facts -/

/-- The tensor power is at most `3 (log₂ n + 1)` (from `Sel.OK.ent`). -/
theorem sr2h2qcgo_t_le {M n t S : ℕ} (hM : 1 ≤ M) (h1 : Nat.log2 n + 1 ≤ M * (t * S))
    (h2 : 10 ^ 92 * (M * (t * S)) ≤ (10 ^ 92 + 1) * (Nat.log2 n + 1) + 10 ^ 92 * M) :
    t ≤ sr2lbnT 3 n := by
  unfold sr2lbnT
  generalize hL : Nat.log2 n + 1 = L at h1 h2
  generalize hu : t * S = u at h1 h2
  have hMu : M * u ≤ 2 * L + M := by omega
  have hu1 : u ≤ 2 * L + 1 := by
    by_contra hc
    have : M * (2 * L + 2) ≤ M * u := Nat.mul_le_mul_left M (by omega)
    have : L ≤ M * L := Nat.le_mul_of_pos_left L hM
    nlinarith
  have hS : 1 ≤ S := by
    rcases Nat.eq_zero_or_pos S with h | h
    · subst h; simp at hu; subst hu; simp at h1; omega
    · exact h
  have : t ≤ u := by rw [← hu]; exact Nat.le_mul_of_pos_right t hS
  omega

/-- The coefficient bound `Bd ≤ 2^{2(log₂ n + 1)}` gives `Bd ≤ 4 (n + 1)²`. -/
theorem sr2h2qcgo_Bd_le {n Bd : ℕ} (h : Bd ≤ 2 ^ (2 * (Nat.log2 n + 1))) :
    Bd ≤ 4 * ((n + 1) * (n + 1)) := by
  have h1 := sr2lbn_log n
  have : 2 ^ (2 * (Nat.log2 n + 1)) = (2 ^ (Nat.log2 n + 1)) ^ 2 := by rw [← pow_mul, mul_comm]
  have h2 : (2 ^ (Nat.log2 n + 1)) ^ 2 ≤ (2 * (n + 1)) ^ 2 := Nat.pow_le_pow_left h1 2
  have h3 : (2 * (n + 1)) ^ 2 = 4 * ((n + 1) * (n + 1)) := by ring
  omega

theorem sr2h2qcgo_UB_mono (s : List IncFactor × ℕ) (T Q : ℕ) {a b : ℕ} (h : a ≤ b) :
    sr2lbnUB s T Q a ≤ sr2lbnUB s T Q b := by
  unfold sr2lbnUB
  simp only [List.map_append, List.prod_append, List.map_cons, List.prod_cons]
  gcongr

/-- The native's parameters at a bin: their product is bounded uniformly. -/
theorem sr2h2qcgo_pars_le (s : List IncFactor × ℕ) {t T : ℕ} (ht : t ≤ T) (Q : ℕ) {Bd B : ℕ}
    (h1 : 1 ≤ Bd) (h2 : Bd ≤ B) :
    ((sr2lbnPars s t Q Bd).map (· + 1)).prod ≤ sr2lbnUB s T Q B := by
  have e : Bd = max 1 Bd := (max_eq_right h1).symm
  rw [e]
  exact (sr2lbn_pars_le s ht Q Bd).trans (sr2h2qcgo_UB_mono s T Q h2)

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
# Hub planner core, stage G: the bins' `Ok` (`ModSr2Hub2PlanQCoreGOk`)

Prefix `sr2h2qcgo`. Proves `sr2h2qcg_ok_done : type_of% @sr2h2qcg_ok`
(ModSr2Hub2PlanQCoreGStubs) with `N1 = 0` and `W = sr2h2qcgoW M sI kI` (ModSr2Hub2PlanQCoreGOkA),
`(sI, kI)` the exponents of `PolyNeedN need_IP`.

* `sr2h2qcgo_binOk`: the bins of the root geometry `sr2hpxGeo Fr sub orig _ _` of any sound
  frame (`Sr2lcFrameOK` at the root menu) with `t ≤ 3 (log₂ n + 1)` and
  `max 1 (n·n) ≤ Bd ≤ 4 (n + 1)²` are `Ok`.
* The selection's `OK` gives these facts: `sr2lakf_ok` (frame), `OK.ent` (menu entry and `t`),
  `OK.hBd`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The bin instance of outer bin `b` is the core's restriction `sr2lcRestr` to `b`. -/
theorem sr2h2qcgo_inst_eq {E : Sr2PlanEnv} {nSub nPools : ℕ} (Fr : Sr2hpxFr E nSub)
    (sub : Fin E.x.n → Fin nSub) (orig : Fin nSub → Fin nPools) (nP : ℕ)
    (pcs : Fin nP → Sr2hpPcG E nSub Fr.F.nOut) (b : Fin Fr.F.nOut) :
    (sr2hpxGeo Fr sub orig nP pcs).binInst b =
      sr2lcRestr (rootInstOfListInst E.x E.w) sub Fr.F b.val := by
  unfold Sr2hpGeo.binInst srBinRestrictInst sr2lcRestr
  congr 1
  funext v j
  show (if Fr.outer (v, sub j) = b then _ else _) = _
  simp only [Fin.ext_iff]
  rfl

/-- The parts of `P` at `[n, q, K]`. -/
theorem sr2h2qcgo_P_parts {M sI kI : ℕ} {s : List IncFactor × ℕ} (hs : s ∈ sr2hbRootMenu M)
    (n q K : ℕ) :
    4 + 4 * q + 4 * ((n + 1) * (n + 1)) ≤ sr2h2qcgoP M sI kI [n, q, K] ∧
    ((incMixDims s.1 s.2).CU + 1) ^ sr2lbnT 3 n ≤ sr2h2qcgoP M sI kI [n, q, K] ∧
    ((incMixDims s.1 s.2).ABU + 1) ^ sr2lbnT 3 n ≤ sr2h2qcgoP M sI kI [n, q, K] ∧
    2 * (((incMixDims s.1 s.2).AB + 1) ^ sr2lbnT 3 n *
      ((incMixDims s.1 s.2).ABU + 1) ^ sr2lbnT 3 n * (2 * q) *
      (4 * ((n + 1) * (n + 1))) * (4 * ((n + 1) * (n + 1)))) ≤ sr2h2qcgoP M sI kI [n, q, K] ∧
    2 ^ sI * sr2lbnUB s (sr2lbnT 3 n) q (4 * ((n + 1) * (n + 1))) ^ kI ≤
      sr2h2qcgoP M sI kI [n, q, K] := by
  have h := sr2h2qcgoA_le (sI := sI) (kI := kI) hs [n, q, K]
  have h0 : 4 + 4 * q + 4 * ((n + 1) * (n + 1)) ≤ sr2h2qcgoP M sI kI [n, q, K] := by
    unfold sr2h2qcgoP
    exact Nat.le_add_right _ _
  have e : sr2h2qcgoA sI kI s [n, q, K] =
      ((incMixDims s.1 s.2).CU + 1) ^ sr2lbnT 3 n +
      ((incMixDims s.1 s.2).ABU + 1) ^ sr2lbnT 3 n +
      2 * (((incMixDims s.1 s.2).AB + 1) ^ sr2lbnT 3 n *
        ((incMixDims s.1 s.2).ABU + 1) ^ sr2lbnT 3 n * (2 * q) *
        (4 * ((n + 1) * (n + 1))) * (4 * ((n + 1) * (n + 1)))) +
      2 ^ sI * sr2lbnUB s (sr2lbnT 3 n) q (4 * ((n + 1) * (n + 1))) ^ kI := rfl
  rw [e] at h
  refine ⟨h0, ?_, ?_, ?_, ?_⟩ <;> omega

/-- **The bins of a sound root frame are `Ok`.** -/
theorem sr2h2qcgo_binOk {M sI kI : ℕ} {need_IP : List ℕ → Need}
    (hI : ∀ ps, (need_IP ps).word ≤ polyBound sI kI ps ∧ (need_IP ps).cells ≤ polyBound sI kI ps ∧
      (need_IP ps).depth ≤ polyBound sI kI ps)
    {E : Sr2PlanEnv} {nSub nPools : ℕ} (Fr : Sr2hpxFr E nSub)
    (sub : Fin E.x.n → Fin nSub) (orig : Fin nSub → Fin nPools) (nP : ℕ)
    (pcs : Fin nP → Sr2hpPcG E nSub Fr.F.nOut)
    (hF : Sr2lcFrameOK (sr2hbRootMenu M) (rootInstOfListInst E.x E.w) sub Fr.F)
    (ht : Fr.F.t ≤ sr2lbnT 3 E.x.n) (hBd1 : max 1 (E.x.n * E.x.n) ≤ Fr.Bd)
    (hBd2 : Fr.Bd ≤ 4 * ((E.x.n + 1) * (E.x.n + 1))) (hq : E.x.q = 2 ^ E.w)
    (Ab : Sr2hpAddr E (sr2hpxGeo Fr sub orig nP pcs)) (X d : ℕ)
    (hW : (sr2h2qcgoW M sI kI [E.x.n, E.x.q, E.x.K]).Ok E.lim X (d + 3))
    (b : Fin Fr.F.nOut) (hX : (Ab.ar b).ipFr ≤ X) :
    ((sr2hpxGeo Fr sub orig nP pcs).binRec Ab b).Ok need_IP d := by
  obtain ⟨p0, pCU, pABU, pAns, pIP⟩ := sr2h2qcgo_P_parts (sI := sI) (kI := kI) hF.ent
    E.x.n E.x.q E.x.K
  generalize hPdef : sr2h2qcgoP M sI kI [E.x.n, E.x.q, E.x.K] = P at p0 pCU pABU pAns pIP
  have hWw : (P : ℤ) ≤ E.lim.word := by rw [← hPdef]; exact hW.word
  have hWc : X + P ≤ E.lim.space := by rw [← hPdef]; exact hW.cells
  have hWs : (E.lim.space : ℤ) ≤ E.lim.word := hW.space
  have hWd : d + 3 + P ≤ E.lim.depth := by rw [← hPdef]; exact hW.depth
  have hBd1' : 1 ≤ Fr.Bd := le_trans (le_max_left _ _) hBd1
  obtain ⟨hpBC, hpAB, hpAC, hpACU, hpABU, hpCU⟩ := hF.pos
  have hi : ((sr2hpxGeo Fr sub orig nP pcs).binRec Ab b).inst =
      sr2lcRestr (rootInstOfListInst E.x E.w) sub Fr.F b.val :=
    sr2h2qcgo_inst_eq Fr sub orig nP pcs b
  have hbdX : ∀ ac (bin : Fin Fr.nIn) (mid : Fin Fr.F.nMid) (e₁ : ℕ),
      (srCyclicLeftEntry ((sr2hpxGeo Fr sub orig nP pcs).binRec Ab b).inst sub Fr.inner Fr.F.row
        (fun P => Fr.ξ (Fr.F.cls P).val) Fr.F.mid (Fr.F.dims.CU ^ Fr.F.t) ac bin mid e₁).1 ≤
        Fr.Bd ∧
      (srCyclicLeftEntry ((sr2hpxGeo Fr sub orig nP pcs).binRec Ab b).inst sub Fr.inner Fr.F.row
        (fun P => Fr.ξ (Fr.F.cls P).val) Fr.F.mid (Fr.F.dims.CU ^ Fr.F.t) ac bin mid e₁).2 ≤
        Fr.Bd := by
    intro ac bin mid e₁
    rw [hi]
    obtain ⟨h1, h2⟩ := sr2lb_leftEntry_bd hF Fr.hA b.val (fun P => Fr.ξ (Fr.F.cls P).val)
      (Fr.F.dims.CU ^ Fr.F.t) ac bin mid e₁
    have hB : ((max 1 (E.x.n * E.x.n) : ℕ) : ℤ) ≤ (Fr.Bd : ℤ) := by exact_mod_cast hBd1
    exact ⟨le_trans h1 hB, le_trans h2 hB⟩
  have hans : ∀ q, (0 ≤ (((sr2hpxGeo Fr sub orig nP pcs).binRec Ab b).ans q).1 ∧
      (((sr2hpxGeo Fr sub orig nP pcs).binRec Ab b).ans q).1 ≤
        2 * (((Fr.F.dims.AB ^ Fr.F.t * Fr.F.dims.ABU ^ Fr.F.t * (2 * 2 ^ E.w) * Fr.Bd * Fr.Bd :
          ℕ)) : ℤ)) ∧
      (0 ≤ (((sr2hpxGeo Fr sub orig nP pcs).binRec Ab b).ans q).2 ∧
      (((sr2hpxGeo Fr sub orig nP pcs).binRec Ab b).ans q).2 ≤
        2 * (((Fr.F.dims.AB ^ Fr.F.t * Fr.F.dims.ABU ^ Fr.F.t * (2 * 2 ^ E.w) * Fr.Bd * Fr.Bd :
          ℕ)) : ℤ)) := fun q =>
    sr2h2qcgo_ans_bd Fr.F.ent Fr.F.t Fr.F.Φ ((sr2hpxGeo Fr sub orig nP pcs).binRec Ab b).inst
      (srRootEyMask E.x) sub Fr.inner Fr.F.row (fun P => Fr.ξ (Fr.F.cls P).val) Fr.F.mid
      ((sr2hpxGeo Fr sub orig nP pcs).binRec Ab b).decodeMid Fr.Bd
      (Ab.ar b).PHI_OUT (Ab.ar b).X_OUT (Ab.ar b).Y_OUT (Ab.ar b).Z_OUT hBd1' hF.binΦ hbdX
      E.readBlk E.readI E.readD (((sr2hpxGeo Fr sub orig nP pcs).binRec Ab b).qRead q)
      (((sr2hpxGeo Fr sub orig nP pcs).binRec Ab b).qPool q)
  have hB0 : 2 * (Fr.F.dims.AB ^ Fr.F.t * Fr.F.dims.ABU ^ Fr.F.t * (2 * 2 ^ E.w) * Fr.Bd *
      Fr.Bd) ≤ P := by
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (sr2lbn_pw (a := Fr.F.dims.AB) ht) (sr2lbn_pw (a := Fr.F.dims.ABU) ht))
      (le_of_eq (show 2 * 2 ^ E.w = 2 * E.x.q by rw [hq]))) hBd2) hBd2
    exact le_trans (Nat.mul_le_mul_left 2 h) pAns
  have hB0' : 2 * (((Fr.F.dims.AB ^ Fr.F.t * Fr.F.dims.ABU ^ Fr.F.t * (2 * 2 ^ E.w) * Fr.Bd *
      Fr.Bd : ℕ)) : ℤ) ≤ E.lim.word := le_trans (by exact_mod_cast hB0) hWw
  have hP0 : (0 : ℤ) ≤ E.lim.word := le_trans (Nat.cast_nonneg P) hWw
  have hprod := sr2h2qcgo_pars_le Fr.F.ent ht (2 ^ E.w) hBd1' hBd2
  have hpb : polyBound sI kI (incProdTask.pars
      ((sr2hpxGeo Fr sub orig nP pcs).binRec Ab b).inc) ≤ P := by
    have hpars : incProdTask.pars ((sr2hpxGeo Fr sub orig nP pcs).binRec Ab b).inc =
        sr2lbnPars Fr.F.ent Fr.F.t (2 ^ E.w) Fr.Bd := rfl
    rw [hpars]
    unfold polyBound
    rw [hq] at pIP
    exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hprod _)) pIP
  obtain ⟨hIw, hIc, hId⟩ := hI (incProdTask.pars ((sr2hpxGeo Fr sub orig nP pcs).binRec Ab b).inc)
  have hCU : Fr.F.dims.CU ^ Fr.F.t ≤ P := (sr2lbn_pw ht).trans pCU
  have hABU : Fr.F.dims.ABU ^ Fr.F.t ≤ P := (sr2lbn_pw ht).trans pABU
  have h4q : 4 * 2 ^ E.w ≤ P := by rw [← hq]; omega
  exact
    { hdp := by omega
      hw4 := le_trans (by exact_mod_cast (show 4 ≤ P by omega)) hWw
      hQ4_w := le_trans (by exact_mod_cast h4q) hWw
      hBd_ge1 := hBd1'
      hBd_w := le_trans (by exact_mod_cast (show Fr.Bd ≤ P by omega)) hWw
      hd_pos := ⟨pow_pos hpBC _, pow_pos hpAB _, pow_pos hpAC _, pow_pos hpACU _, pow_pos hpABU _,
        pow_pos hpCU _⟩
      hnI := hF.nI
      hnBin := le_rfl
      hnMid := hF.nMid
      hnRow := hF.nRow
      hsplit := hF.split
      hlenΦ := hF.lenΦ
      hbinΦ := hF.binΦ
      hnd := (sr2h2qcgm_binRec_donors _ Ab b).1
      hen := (sr2h2qcgm_binRec_donors _ Ab b).2
      hCU_w := le_trans (by exact_mod_cast hCU) hWw
      hABU_w := le_trans (by exact_mod_cast hABU) hWw
      hbdX := hbdX
      hwb_ans := fun q => by
        obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := hans q
        exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
      hneed := ⟨le_trans (by exact_mod_cast hIw.trans hpb) hWw,
        le_trans (Nat.add_le_add hX (hIc.trans hpb)) hWc, hWs,
        le_trans (Nat.add_le_add_left (hId.trans hpb) _) hWd⟩
      hans_nn := fun q => ⟨(hans q).1.1, (hans q).2.1⟩ }

/-- The selection's frame is sound at the root menu, with `t ≤ 3 (log₂ n + 1)`. -/
theorem sr2h2qcgo_sel_frame {E : Sr2PlanEnv} {M nPools : ℕ} (hM : 1 ≤ M)
    {S : Sr2hpySel E sr2hrdD.rg M} {orig : Fin S.nSub → Fin nPools} (hS : S.OK orig) :
    Sr2lcFrameOK (sr2hbRootMenu M) (rootInstOfListInst E.x E.w) S.sub S.Fr.F ∧
      S.Fr.F.t ≤ sr2lbnT 3 E.x.n := by
  obtain ⟨ks, hent, hlen, hks, he1, he2⟩ := hS.ent
  have hmem : S.dat.ent ∈ sr2hbRootMenu M := hent ▸ sr2hb_rootMenu_mem M ks hlen hks
  refine ⟨?_, ?_⟩
  · rw [hS.frame]
    exact sr2lakf_ok hmem hS.hI hS.hRP hS.hMP hS.hloc hS.hpts
  · rw [hS.frame]
    exact sr2h2qcgo_t_le hM he1 he2

/-- **Stage G, the bins' `Ok`.** -/
theorem sr2h2qcg_ok_done : stub_pi% @sr2h2qcg_ok.stmt := by
  intro M hM need_IP hIP
  obtain ⟨sI, kI, hI⟩ := hIP
  refine ⟨0, sr2h2qcgoW M sI kI, sr2h2qcgoW_poly M sI kI, ?_⟩
  intro N0 planNeed E _ hE nPools p S orig hS hBd1 hBd2 _ Ab X d hW hX b
  obtain ⟨hF, ht⟩ := sr2h2qcgo_sel_frame (by omega) hS
  exact sr2h2qcgo_binOk hI { S.Fr with ξ := S.Fr.ξ } S.sub orig 0 Fin.elim0 hF ht
    (max_le hBd1 hBd2) (sr2h2qcgo_Bd_le hS.hBd) hE.hq Ab X d hW b (hX b)

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub planner core, stage G RAM: shared tools of passes P and W (`ModSr2Hub2PlanQCoreGRPB`)

Prefix `sr2h2qcgrp`.
* `sr2h2qcgrpNeg`: the memory that agrees with `μ` on `[S, R)` and is `−1` elsewhere. A region
  fact `Sr2h2qcLoc P μ S R` at this memory places every natural-valued cell it names inside the
  region (`sr2h2qcgrp_neg_eq`).
* `sr2h2qcgrp_tc`: the tally-context words below `BASE` are those of `E.μ2`.
* `sr2h2qcgrpDM M`: a bound on every dimension of a root menu entry, and the powers
  `d^t ≤ DM^{3(log₂ n + 1)}` (`sr2h2qcgrp_pow_le`).
* `sr2h2qcgrpPow`: `x19 := x16 ^ x13` (counter `20`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. The `−1` memory -/

/-- `μ` on `[S, R)`, `−1` elsewhere. -/
def sr2h2qcgrpNeg (μ : ℕ → ℤ) (S R : ℕ) : ℕ → ℤ := fun a => if S ≤ a ∧ a < R then μ a else -1

theorem sr2h2qcgrp_neg_agree (μ : ℕ → ℤ) (S R : ℕ) :
    ∀ a, S ≤ a → a < R → sr2h2qcgrpNeg μ S R a = μ a := fun a h1 h2 => by
  simp [sr2h2qcgrpNeg, h1, h2]

theorem sr2h2qcgrp_neg_eq {μ : ℕ → ℤ} {S R a x : ℕ} (h : sr2h2qcgrpNeg μ S R a = (x : ℤ)) :
    S ≤ a ∧ a < R ∧ μ a = (x : ℤ) := by
  unfold sr2h2qcgrpNeg at h
  by_cases hc : S ≤ a ∧ a < R
  · rw [if_pos hc] at h; exact ⟨hc.1, hc.2, h⟩
  · rw [if_neg hc] at h
    have : (0 : ℤ) ≤ x := Int.natCast_nonneg x
    omega

theorem sr2h2qcgrp_loc_neg {P : (ℕ → ℤ) → Prop} {μ : ℕ → ℤ} {S R : ℕ}
    (h : Sr2h2qcLoc P μ S R) : P (sr2h2qcgrpNeg μ S R) :=
  h _ (sr2h2qcgrp_neg_agree μ S R)

/-! ## 2. The tally context -/

theorem sr2h2qcgrp_tc {N0 : ℕ} {planNeed : List ℕ → Need} {E : Sr2PlanEnv}
    (hOk : Sr2PlanEnv.Ok N0 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 planNeed E) {d nPools POOL_IN : ℕ} {p : ℕ → Fin nPools}
    {μ0 μ : ℕ → ℤ} (hpre : Sr2PlanCallPre E d nPools POOL_IN p μ0) {BASE : ℕ}
    (hB : E.PLAN_SCR ≤ BASE) (hbelow : ∀ a < BASE, μ a = μ0 a) :
    E.ctx.TALLY_CTX + 32 ≤ BASE ∧ ∀ c < 32, μ (E.ctx.TALLY_CTX + c) = E.μ2 (E.ctx.TALLY_CTX + c) := by
  have h1 := hOk.hl1; have h2 := hOk.hl2; have h3 := hOk.hl3; have h4 := hOk.hl4
  have h5 := hOk.hl5; have h6 := hOk.hl6; have h7 := hOk.hl7
  have hle : E.ctx.TALLY_CTX + 32 ≤ BASE := by omega
  refine ⟨hle, fun c hc => ?_⟩
  rw [hbelow _ (by omega)]
  exact hpre.2.2.2.1 _ ((hOk.hstat _).2 (by omega))

/-! ## 3. Dimensions of the root menu -/

/-- The sum of all dimensions of the root menu entries, plus one. -/
def sr2h2qcgrpDM (M : ℕ) : ℕ :=
  ((sr2hbRootMenu M).map fun s => (incMixDims s.1 s.2).BC + (incMixDims s.1 s.2).AB +
    (incMixDims s.1 s.2).AC + (incMixDims s.1 s.2).ACU + (incMixDims s.1 s.2).ABU +
    (incMixDims s.1 s.2).CU).sum + 1

theorem sr2h2qcgrp_dims_le {M : ℕ} {s : List IncFactor × ℕ} (hs : s ∈ sr2hbRootMenu M) :
    (incMixDims s.1 s.2).BC + (incMixDims s.1 s.2).AB + (incMixDims s.1 s.2).AC +
      (incMixDims s.1 s.2).ACU + (incMixDims s.1 s.2).ABU + (incMixDims s.1 s.2).CU <
      sr2h2qcgrpDM M := by
  unfold sr2h2qcgrpDM
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun s : List IncFactor × ℕ =>
    (incMixDims s.1 s.2).BC + (incMixDims s.1 s.2).AB + (incMixDims s.1 s.2).AC +
      (incMixDims s.1 s.2).ACU + (incMixDims s.1 s.2).ABU + (incMixDims s.1 s.2).CU) hs)
  omega

theorem sr2h2qcgrp_DM_pos (M : ℕ) : 1 ≤ sr2h2qcgrpDM M := by unfold sr2h2qcgrpDM; omega

theorem sr2h2qcgrp_pow_le {D a t T : ℕ} (hD : 1 ≤ D) (ha : a ≤ D) (ht : t ≤ T) :
    a ^ t ≤ D ^ T :=
  (Nat.pow_le_pow_left ha t).trans (Nat.pow_le_pow_right hD ht)

/-- The frame facts of a selection: sound at the root menu, `t ≤ 3 (log₂ n + 1)`, every
dimension positive and `< DM`. -/
theorem sr2h2qcgrp_frame {M : ℕ} (hM : 1 ≤ M) {E : Sr2PlanEnv} {nPools : ℕ}
    {S : Sr2hpySel E sr2hrdD.rg M} {orig : Fin S.nSub → Fin nPools} (hS : S.OK orig) :
    S.Fr.F.t ≤ sr2lbnT 3 E.x.n ∧
    (0 < S.Fr.F.dims.BC ∧ 0 < S.Fr.F.dims.AB ∧ 0 < S.Fr.F.dims.AC ∧ 0 < S.Fr.F.dims.ACU ∧
      0 < S.Fr.F.dims.ABU ∧ 0 < S.Fr.F.dims.CU) ∧
    S.Fr.F.dims.BC + S.Fr.F.dims.AB + S.Fr.F.dims.AC + S.Fr.F.dims.ACU + S.Fr.F.dims.ABU +
      S.Fr.F.dims.CU < sr2h2qcgrpDM M ∧
    S.Fr.F.nBin ≤ S.Fr.F.nOut * S.Fr.F.dims.ACU ^ S.Fr.F.t ∧
    S.Fr.F.nMid ≤ S.Fr.F.dims.AB ^ S.Fr.F.t * S.Fr.F.dims.ABU ^ S.Fr.F.t ∧
    S.Fr.F.nRow ≤ S.Fr.F.dims.AC ^ S.Fr.F.t * S.Fr.F.dims.CU ^ S.Fr.F.t := by
  obtain ⟨hF, ht⟩ := sr2h2qcgo_sel_frame hM hS
  exact ⟨ht, hF.pos, sr2h2qcgrp_dims_le hF.ent, hF.nBin, hF.nMid, hF.nRow⟩

/-! ## 4. The power loop -/

theorem sr2h2qcgrp_gvEq {lim : Limits} {σ : State} {e : Expr} {a b : ℤ}
    (h : SrGives lim σ e a) (hab : a = b) : SrGives lim σ e b := hab ▸ h

/-- `x19 := x16 ^ x13` (counter `20`). -/
def sr2h2qcgrpPow : Stmt := .set 19 (k 1) ;; Stmt.for 20 (v 13) (.set 19 (v 19 *' v 16))

theorem sr2h2qcgrp_pow_ends {lim : Limits} {P : Program} {d : ℕ} {loc μ : ℕ → ℤ} {a t : ℕ}
    (h13 : loc 13 = t) (h16 : loc 16 = a) (ha : 1 ≤ a) (hw : ((a ^ t : ℕ) : ℤ) ≤ lim.word)
    (hwt : (t : ℤ) ≤ lim.word) :
    Ends lim P d sr2h2qcgrpPow ⟨loc, μ⟩ (12 * t + 8) fun σ =>
      σ.loc = Function.update (Function.update loc 19 ((a ^ t : ℕ) : ℤ)) 20 (t : ℤ) ∧
        σ.mem = μ := by
  have hw1 : (1 : ℤ) ≤ lim.word := le_trans (by exact_mod_cast Nat.one_le_pow _ _ ha) hw
  unfold sr2h2qcgrpPow
  refine sr_setThen ((1 : ℕ) : ℤ) ?_ (sr_gv_const (c := 1) (by simpa using hw1))
    (by simp only [Expr.cost]; omega)
  refine Ends.for (fun j σ => σ.loc = Function.update (Function.update loc 19 ((a ^ j : ℕ) : ℤ))
    20 (j : ℤ) ∧ σ.mem = μ) t 4 ⟨by simp, rfl⟩ ?_ ?_ ?_ hwt (by simp only [Expr.cost]; omega)
  · rintro j ⟨l, m⟩ hj - ⟨hl, hm⟩
    dsimp only at hl hm ⊢
    subst hl hm
    have hbj : a ^ (j + 1) ≤ a ^ t := Nat.pow_le_pow_right ha hj
    refine sr_set ((a ^ (j + 1) : ℕ) : ℤ) ⟨?_, ?_⟩
      (sr2h2qcgrp_gvEq (sr_gv_mulN (a := a ^ j) (b := a)
        (sr_gv_var (by rw [Function.update_of_ne (by omega), Function.update_self]))
        (sr_gv_var (by
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), h16]))
        (by rw [← pow_succ]; exact le_trans (by exact_mod_cast hbj) hw))
        (by rw [pow_succ])) (by simp [Expr.cost])
    · simp
    · refine ⟨?_, rfl⟩
      dsimp only
      funext y
      simp only [Function.update_apply]
      split_ifs <;> rfl
  · rintro ⟨l, m⟩ - ⟨hl, hm⟩
    exact ⟨hl, hm⟩
  · rintro j ⟨l, m⟩ - - ⟨hl, -⟩
    dsimp only at hl ⊢
    refine ⟨trivial, ?_⟩
    simp only [Expr.val, hl, Function.update_apply]
    simp [h13]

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
# Hub planner core, stage G RAM, pass P: the body on abstract memory (`ModSr2Hub2PlanQCoreGRPC`)

Prefix `sr2h2qcgrp`. Args `[TC, nPools, POOL_IN, BASE, RA, RB, RC, RD, RE, RF]`:

```
x10 := n = M[TC+7];  x11 := nSub = M[BASE+5];  x12 := FRM = M[RB];  x13 := t = M[FRM+1]
x14 := BIN = M[FRM+5];  x15 := PCL = M[FRM+10];  x16 := ACU = M[RB+6];  x17 := PH = M[RD]
x18 := nOut = M[FRM+11];  x19 := ACU^t;  x21 := N = n·nSub;  x26 := RF+N;  x27 := RF+2N
rows (ModSr2Hub2PlanQCoreGRPA);  x0 := RF + 3N
```
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Pass P's body. -/
def sr2h2qcgrpBody : Stmt :=
  .set 10 (M (v 0 +' k 7)) ;; .set 11 (M (v 3 +' k 5)) ;; .set 12 (M (v 5)) ;;
  .set 13 (M (v 12 +' k 1)) ;; .set 14 (M (v 12 +' k 5)) ;; .set 15 (M (v 12 +' k 10)) ;;
  .set 16 (M (v 5 +' k 6)) ;; .set 17 (M (v 7)) ;; .set 18 (M (v 12 +' k 11)) ;;
  sr2h2qcgrpPow ;; .set 21 (v 10 *' v 11) ;; .set 26 (v 9 +' v 21) ;; .set 27 (v 26 +' v 21) ;;
  sr2h2qcgrpRows ;; .set 0 (v 27 +' v 21)

theorem sr2h2qcgrp_ld {lim : Limits} {σ : State} {i c a : ℕ} {w : ℤ} (hi : σ.loc i = a)
    (hsp : a + c < lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hm : σ.mem (a + c) = w) :
    SrGives lim σ (M (v i +' k c)) w :=
  sr_gv_load (sr_gv_addN (sr_gv_var hi) (sr_gv_const (le_trans (by exact_mod_cast (show c ≤ lim.space by omega)) hsw))
    (le_trans (by exact_mod_cast hsp.le) hsw)) hsp hm

theorem sr2h2qcgrp_ld0 {lim : Limits} {σ : State} {i a : ℕ} {w : ℤ} (hi : σ.loc i = a)
    (hsp : a < lim.space) (hm : σ.mem a = w) : SrGives lim σ (M (v i)) w :=
  sr_gv_load (sr_gv_var hi) hsp hm

/-- **Pass P on abstract memory.** -/
theorem sr2h2qcgrp_body_ends {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ}
    {TC nPools POOL_IN BASE RA RB RC RD RE RF n nSub FRM t BIN PCL ACU PH nOut : ℕ}
    {bin cls ph : ℕ → ℕ}
    (m0 : μ (TC + 7) = n) (m1 : μ (BASE + 5) = nSub) (m2 : μ RB = FRM) (m3 : μ (FRM + 1) = t)
    (m4 : μ (FRM + 5) = BIN) (m5 : μ (FRM + 10) = PCL) (m6 : μ (RB + 6) = ACU) (m7 : μ RD = PH)
    (m8 : μ (FRM + 11) = nOut)
    (hA : TC + 7 < RF ∧ BASE + 5 < RF ∧ RB + 6 < RF ∧ FRM + 11 < RF ∧ RD < RF)
    (hT : ∀ p < n * nSub, μ (BIN + p) = bin p ∧ μ (PCL + p) = cls p ∧ μ (PH + cls p) = ph p ∧
      BIN + p < RF ∧ PCL + p < RF ∧ PH + cls p < RF ∧ bin p < nOut * ACU ^ t)
    (hACU : 1 ≤ ACU) (hw : ((nOut * ACU ^ t : ℕ) : ℤ) ≤ lim.word)
    (hwA : ((ACU ^ t : ℕ) : ℤ) ≤ lim.word) (hwt : (t : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hsp : RF + 3 * (n * nSub) ≤ lim.space) :
    Ends lim P d sr2h2qcgrpBody
      ⟨frame [(TC : ℤ), (nPools : ℤ), (POOL_IN : ℤ), (BASE : ℤ), (RA : ℤ), (RB : ℤ), (RC : ℤ),
        (RD : ℤ), (RE : ℤ), (RF : ℤ)], μ⟩
      (100 + 12 * t + n * nSub * (20 * nOut + 50)) fun σ =>
      σ.loc 0 = ((RF + 3 * (n * nSub) : ℕ) : ℤ) ∧
        Sr2h2qcgrpMem μ RF (n * nSub) (ACU ^ t) bin ph (n * nSub) σ.mem := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := hA
  have hpw : 1 ≤ ACU ^ t := Nat.one_le_pow _ _ hACU
  have hsW : ∀ a : ℕ, a ≤ lim.space → ((a : ℕ) : ℤ) ≤ lim.word :=
    fun a ha => le_trans (by exact_mod_cast ha) hsw
  unfold sr2h2qcgrpBody
  refine sr_setThen _ ?_ (sr2h2qcgrp_ld (a := TC) (c := 7) (by simp [frame]) (by omega) hsw m0)
    (by simp only [Expr.cost]; omega)
  refine sr_setThen _ ?_ (sr2h2qcgrp_ld (a := BASE) (c := 5) (by simp [frame]) (by omega) hsw m1)
    (by simp only [Expr.cost]; omega)
  refine sr_setThen _ ?_ (sr2h2qcgrp_ld0 (a := RB) (by simp [frame]) (by omega) m2)
    (by simp only [Expr.cost]; omega)
  refine sr_setThen _ ?_ (sr2h2qcgrp_ld (a := FRM) (c := 1) (by simp) (by omega) hsw m3)
    (by simp only [Expr.cost]; omega)
  refine sr_setThen _ ?_ (sr2h2qcgrp_ld (a := FRM) (c := 5) (by simp) (by omega) hsw m4)
    (by simp only [Expr.cost]; omega)
  refine sr_setThen _ ?_ (sr2h2qcgrp_ld (a := FRM) (c := 10) (by simp) (by omega) hsw m5)
    (by simp only [Expr.cost]; omega)
  refine sr_setThen _ ?_ (sr2h2qcgrp_ld (a := RB) (c := 6) (by simp [frame]) (by omega) hsw m6)
    (by simp only [Expr.cost]; omega)
  refine sr_setThen _ ?_ (sr2h2qcgrp_ld0 (a := RD) (by simp [frame]) (by omega) m7)
    (by simp only [Expr.cost]; omega)
  refine sr_setThen _ ?_ (sr2h2qcgrp_ld (a := FRM) (c := 11) (by simp) (by omega) hsw m8)
    (by simp only [Expr.cost]; omega)
  refine sr_next (12 * t + 8) (sr2h2qcgrp_pow_ends (a := ACU) (t := t)
    (by simp) (by simp) hACU hwA hwt)
    (by simp only [Expr.cost]; omega) ?_
  rintro ⟨l, m⟩ ⟨hl, hm⟩
  dsimp only at hl hm
  subst hl hm
  refine sr_setThen _ ?_ (sr_gv_mulN (a := n) (b := nSub) (sr_gv_var (by simp))
    (sr_gv_var (by simp)) (hsW _ (by omega))) (by simp only [Expr.cost]; omega)
  refine sr_setThen _ ?_ (sr_gv_addN (a := RF) (b := n * nSub)
    (sr_gv_var (by simp [frame]))
    (sr_gv_var (by simp)) (hsW _ (by omega))) (by simp only [Expr.cost]; omega)
  refine sr_setThen _ ?_ (sr_gv_addN (a := RF + n * nSub) (b := n * nSub)
    (sr_gv_var (by simp))
    (sr_gv_var (by simp)) (hsW _ (by omega))) (by simp only [Expr.cost]; omega)
  refine sr_next (n * nSub * (20 * nOut + 50) + 6) (sr2h2qcgrp_rows_ends (RF := RF) (BIN := BIN)
    (PCL := PCL) (PH := PH) (nOut := nOut) (nIn := ACU ^ t) (N := n * nSub)
    (by simp [frame]) (by simp)
    (by simp) (by simp)
    (by simp) (by simp)
    (by simp) (by simp)
    (by simp [Function.update_apply]; ring) hpw hw hsw hsp
    (fun p hp => by
      obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := hT p hp
      exact ⟨t1, t2, t3, t4, t5, t6, t7⟩)) (by simp only [Expr.cost]; omega) ?_
  rintro ⟨l, m⟩ ⟨hmem, h21, h27⟩
  refine sr_set _ ⟨?_, hmem⟩ (sr_gv_addN (sr_gv_var h27) (sr_gv_var h21) (hsW _ (by omega)))
    (by simp only [Expr.cost]; omega)
  simp only [Function.update_self]
  push_cast; ring

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub planner core, stage G RAM: pass P, the points (`ModSr2Hub2PlanQCoreGRP`)

Prefix `sr2h2qcgrp`. **`sr2h2qcgr_P_done : type_of% @sr2h2qcgr_P`.** The code is the single
procedure `sr2h2qcgrpBody` (ModSr2Hub2PlanQCoreGRPC). Need: words `n·DM^T + T` (`T = 3 (log₂ n + 1)`,
`DM` the menu dimension bound), cells `192 n²`; extent `192 n²`; time
`20000 (log₂ n + 1) 2^{⌊2.7 log₂ n⌋}`, from `nSub ≤ 64·2^{⌊0.681 log₂ n⌋}` and
`nOut ≤ 2^{⌊0.35 log₂ n⌋}` (`sr2h2qc_nOut_done`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Need, extent, time -/

/-- Pass P's need. -/
def sr2h2qcgrpNeed (M : ℕ) (ps : List ℕ) : Need where
  word := ps.getD 0 0 * sr2h2qcgrpDM M ^ sr2lbnT 3 (ps.getD 0 0) + sr2lbnT 3 (ps.getD 0 0)
  cells := 192 * (ps.getD 0 0 * ps.getD 0 0)
  depth := 0

theorem sr2h2qcgrp_need_poly (M : ℕ) : PolyNeedN (sr2h2qcgrpNeed M) :=
  sr2lchP_needN (sr2lchP_add (sr2lchP_mul (sr2lchP_getD 0) (sr2lbnP_epow 3 _)) (sr2lbnP_T 3))
    (sr2lchP_mul (sr2lchP_const _) (sr2lchP_mul (sr2lchP_getD 0) (sr2lchP_getD 0)))
    (sr2lchP_const 0)

theorem sr2h2qcgrp_ext_poly :
    ∃ s k : ℕ, ∀ ps, 192 * (ps.getD 0 0 * ps.getD 0 0) ≤ polyBound s k ps :=
  sr2lchP_polyBound (sr2lchP_mul (sr2lchP_const _) (sr2lchP_mul (sr2lchP_getD 0) (sr2lchP_getD 0)))

theorem sr2h2qcgrp_time {n nSub nOut t : ℕ} (ht : t ≤ 3 * (Nat.log2 n + 1))
    (hs : nSub ≤ 64 * 2 ^ (Nat.log2 n * 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98))
    (ho : nOut ≤ 2 ^ (Nat.log2 n * 35 / 100)) :
    100 + 12 * t + n * nSub * (20 * nOut + 50) ≤ sr2plBudget 20000 1 (27 / 10) n := by
  unfold sr2plBudget srExpSizeExact
  rw [srDyadicExpExact_of_num_den (Nat.log2 n) (num := 27) (den := 10)
    (by norm_num [Rat.num_div_eq_of_coprime]) (by norm_num [Rat.den_div_eq_of_coprime])]
  generalize hL : Nat.log2 n = L at *
  have hn : n ≤ 2 * 2 ^ L := by
    have := Nat.lt_log2_self (n := n); rw [hL, pow_succ] at this; omega
  have h1 : n * nSub ≤ (2 * 2 ^ L) * (64 * 2 ^ (L * 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98)) := Nat.mul_le_mul hn hs
  have h2 : 20 * nOut + 50 ≤ 70 * 2 ^ (L * 35 / 100) := by
    have := Nat.one_le_two_pow (n := L * 35 / 100); omega
  have h3 := Nat.mul_le_mul h1 h2
  have e : (2 * 2 ^ L) * (64 * 2 ^ (L * 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98)) * (70 * 2 ^ (L * 35 / 100)) =
      8960 * 2 ^ (L + L * 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98 + L * 35 / 100) := by
    rw [pow_add, pow_add]; ring
  have h4 : 2 ^ (L + L * 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98 + L * 35 / 100) ≤ 2 ^ (L * 27 / 10) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have hA : n * nSub * (20 * nOut + 50) ≤ 8960 * 2 ^ (L * 27 / 10) := by
    rw [e] at h3; exact h3.trans (Nat.mul_le_mul_left _ h4)
  have e2 : 20000 * (L + 1) ^ 1 * 2 ^ (L * 27 / 10) = 20000 * ((L + 1) * 2 ^ (L * 27 / 10)) := by
    ring
  rw [e2]
  have h5 : 1 ≤ 2 ^ (L * 27 / 10) := Nat.one_le_two_pow
  have h6 : (L + 1) ≤ (L + 1) * 2 ^ (L * 27 / 10) := Nat.le_mul_of_pos_right _ h5
  have h7 : 2 ^ (L * 27 / 10) ≤ (L + 1) * 2 ^ (L * 27 / 10) := Nat.le_mul_of_pos_left _ (by omega)
  generalize (L + 1) * 2 ^ (L * 27 / 10) = Y at *
  generalize 2 ^ (L * 27 / 10) = X at *
  generalize n * nSub * (20 * nOut + 50) = Z at *
  omega

/-! ## 2. Points -/

theorem sr2h2qcgrp_pos {n nSub p : ℕ} (h : p < n * nSub) : 0 < nSub := by
  rcases Nat.eq_zero_or_pos nSub with h0 | h0
  · subst h0; simp at h
  · exact h0

/-- The point `(p / nSub, p % nSub)`. -/
def sr2h2qcgrpPt {n nSub p : ℕ} (h : p < n * nSub) : Fin n × Fin nSub :=
  (⟨p / nSub, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩,
    ⟨p % nSub, Nat.mod_lt _ (sr2h2qcgrp_pos h)⟩)

theorem sr2h2qcgrp_idx_lt {n nSub : ℕ} (v : Fin n) (a : Fin nSub) :
    v.val * nSub + a.val < n * nSub := by
  have := Nat.mul_le_mul_right nSub (show v.val + 1 ≤ n from v.isLt)
  rw [Nat.succ_mul] at this
  omega

theorem sr2h2qcgrp_pt_idx {n nSub : ℕ} (v : Fin n) (a : Fin nSub) :
    sr2h2qcgrpPt (sr2h2qcgrp_idx_lt v a) = (v, a) := by
  have hpos : 0 < nSub := Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt
  unfold sr2h2qcgrpPt
  refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
  · show (v.val * nSub + a.val) / nSub = v.val
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt a.isLt, zero_add]
  · show (v.val * nSub + a.val) % nSub = a.val
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.isLt]

theorem sr2h2qcgrp_pt_eq {n nSub p : ℕ} (h : p < n * nSub) :
    (sr2h2qcgrpPt h).1.val * nSub + (sr2h2qcgrpPt h).2.val = p := by
  unfold sr2h2qcgrpPt
  dsimp only
  rw [Nat.mul_comm]; exact Nat.div_add_mod p nSub

/-- A table of points as a function of the linear index. -/
def sr2h2qcgrpTab {n nSub : ℕ} (f : Fin n × Fin nSub → ℕ) (p : ℕ) : ℕ :=
  if h : p < n * nSub then f (sr2h2qcgrpPt h) else 0

theorem sr2h2qcgrp_tab_idx {n nSub : ℕ} (f : Fin n × Fin nSub → ℕ) (v : Fin n) (a : Fin nSub) :
    sr2h2qcgrpTab f (v.val * nSub + a.val) = f (v, a) := by
  unfold sr2h2qcgrpTab
  rw [dif_pos (sr2h2qcgrp_idx_lt v a), sr2h2qcgrp_pt_idx]

theorem sr2h2qcgrp_tab_pt {n nSub p : ℕ} (f : Fin n × Fin nSub → ℕ) (h : p < n * nSub) :
    sr2h2qcgrpTab f p = f (sr2h2qcgrpPt h) := by
  unfold sr2h2qcgrpTab; rw [dif_pos h]

/-! ## 3. Pass P -/

theorem sr2h2qcgrp_nSub_le {E : Sr2PlanEnv} {nPools : ℕ} {A : Sr2h2qcSub E nPools}
    {p : ℕ → Fin nPools} (h : A.OK p) : A.nSub ≤ 64 * E.x.n := by
  have h1 := h.hnSub
  have h2 : Nat.log2 E.x.n * 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98 ≤ Nat.log2 E.x.n :=
    Nat.div_le_of_le_mul (by omega)
  have h3 : 2 ^ Nat.log2 E.x.n ≤ E.x.n := Nat.log2_self_le (by have := A.hn; omega)
  have h4 := Nat.pow_le_pow_right (show 0 < 2 by norm_num) h2
  omega

theorem sr2h2qcgrp_nOut_le {n : ℕ} (hn : 0 < n) {nOut : ℕ}
    (h : nOut ≤ 2 ^ (Nat.log2 n * 35 / 100)) : nOut ≤ n := by
  have h2 : Nat.log2 n * 35 / 100 ≤ Nat.log2 n := Nat.div_le_of_le_mul (by omega)
  have h3 : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le (by omega)
  have h4 := Nat.pow_le_pow_right (show 0 < 2 by norm_num) h2
  omega

/-- **Pass P, the points.** -/
theorem sr2h2qcgr_P_done : stub_pi% @sr2h2qcgr_P.stmt := by
  intro M hM
  obtain ⟨N1, hN1⟩ := sr2h2qc_nOut_done M hM
  refine ⟨fun _ => [sr2h2qcgrpBody], 0, N1, 20000, 1, 27 / 10, sr2h2qcgrpNeed M,
    fun ps => 192 * (ps.getD 0 0 * ps.getD 0 0), sr2h2qcgrp_need_poly M, sr2h2qcgrp_ext_poly,
    by norm_num, le_rfl, ?_⟩
  intro Prog o hAt planNeed E hOk d nPools POOL_IN BASE p μ0 hpre hBASE μ TF RA RB RC RD RE RF A φ
    Fr ξ Tb hctx hnd
  have hbody : Prog[o + 0]? = some sr2h2qcgrpBody := by simpa using hAt 0 (by simp)
  refine Meets.of_body hbody ?_
  obtain ⟨hE, hEF, -⟩ := hctx
  obtain ⟨hD, hDE, -, hPhL⟩ := hE
  obtain ⟨hC, hCD, -⟩ := hD
  obtain ⟨hB, hBC, hSel, -, hFrL⟩ := hC
  obtain ⟨hA, hAB, -, -⟩ := hB
  obtain ⟨hbelow, hAOK, hB5, hSubL⟩ := hA
  have hS := hSel ξ
  obtain ⟨ht, hpos, -, -, -, -⟩ := sr2h2qcgrp_frame (by omega) hS
  have hDM := (sr2h2qcgrp_frame (by omega) hS).2.2.1
  have hO := hN1 N1 planNeed E le_rfl hOk nPools (A.sel M φ { Fr with ξ := ξ }) A.orig hS
  change Fr.F.t ≤ sr2lbnT 3 E.x.n at ht
  change 0 < Fr.F.dims.BC ∧ 0 < Fr.F.dims.AB ∧ 0 < Fr.F.dims.AC ∧ 0 < Fr.F.dims.ACU ∧
      0 < Fr.F.dims.ABU ∧ 0 < Fr.F.dims.CU at hpos
  change Fr.F.dims.BC + Fr.F.dims.AB + Fr.F.dims.AC + Fr.F.dims.ACU + Fr.F.dims.ABU +
      Fr.F.dims.CU < sr2h2qcgrpDM M at hDM
  change Fr.F.nOut ≤ 2 ^ (Nat.log2 E.x.n * 35 / 100) at hO
  have hnSub := sr2h2qcgrp_nSub_le hAOK
  have hn0 := A.hn
  have hOn := sr2h2qcgrp_nOut_le hn0 hO
  obtain ⟨hTC32, hTC⟩ := sr2h2qcgrp_tc hOk hpre hBASE hbelow
  have m0 : μ (E.ctx.TALLY_CTX + 7) = (E.x.n : ℤ) := by
    rw [hTC 7 (by norm_num)]; exact hOk.hctx.2.2.2.2.2.2.2.1
  obtain ⟨SUB, SRK, ORIG, m1, -⟩ := sr2h2qc_loc_now hSubL
  obtain ⟨FRM, DEC, c0, -, -, -, -, -, c6, -, -, ⟨ie, BIN, ROW, MID, PHI, PCL, -, -, f1, -, -, -,
    f5, -, -, -, -, f10, f11, tcl, tbin, -, -, -⟩, -⟩ := sr2h2qcgrp_loc_neg hFrL
  obtain ⟨PH, ph0, hph⟩ := sr2h2qcgrp_loc_neg hPhL
  obtain ⟨c0a, c0b, c0⟩ := sr2h2qcgrp_neg_eq c0
  obtain ⟨c6a, c6b, c6⟩ := sr2h2qcgrp_neg_eq c6
  obtain ⟨f1a, f1b, f1⟩ := sr2h2qcgrp_neg_eq f1
  obtain ⟨f5a, f5b, f5⟩ := sr2h2qcgrp_neg_eq f5
  obtain ⟨f10a, f10b, f10⟩ := sr2h2qcgrp_neg_eq f10
  obtain ⟨f11a, f11b, f11⟩ := sr2h2qcgrp_neg_eq f11
  obtain ⟨ph0a, ph0b, ph0⟩ := sr2h2qcgrp_neg_eq ph0
  obtain ⟨SUB', SRK', ORIG', m1n, -⟩ := sr2h2qcgrp_loc_neg hSubL
  obtain ⟨m1a, m1b, -⟩ := sr2h2qcgrp_neg_eq m1n
  have hw := hnd.word
  have hc := hnd.cells
  have hsw := hnd.space
  simp only [sr2h2qcgrpNeed, List.getD_cons_zero] at hw hc
  have hACU : 1 ≤ Fr.F.dims.ACU := hpos.2.2.2.1
  have hpw : Fr.F.dims.ACU ^ Fr.F.t ≤ sr2h2qcgrpDM M ^ sr2lbnT 3 E.x.n :=
    sr2h2qcgrp_pow_le (sr2h2qcgrp_DM_pos M) (by omega) ht
  have hpw2 : Fr.F.nOut * Fr.F.dims.ACU ^ Fr.F.t ≤ E.x.n * sr2h2qcgrpDM M ^ sr2lbnT 3 E.x.n :=
    Nat.mul_le_mul hOn hpw
  have hpw3 : sr2h2qcgrpDM M ^ sr2lbnT 3 E.x.n ≤ E.x.n * sr2h2qcgrpDM M ^ sr2lbnT 3 E.x.n :=
    Nat.le_mul_of_pos_left _ hn0
  have hN : E.x.n * A.nSub ≤ 64 * (E.x.n * E.x.n) := by
    have := Nat.mul_le_mul_left E.x.n hnSub; rw [Nat.mul_left_comm] at this; exact this
  have hargs : sr2h2qcArgs E nPools POOL_IN BASE [RA, RB, RC, RD, RE, RF] =
      [(E.ctx.TALLY_CTX : ℤ), (nPools : ℤ), (POOL_IN : ℤ), (BASE : ℤ), (RA : ℤ), (RB : ℤ),
        (RC : ℤ), (RD : ℤ), (RE : ℤ), (RF : ℤ)] := by simp [sr2h2qcArgs]
  rw [hargs]
  have hT : ∀ q < E.x.n * A.nSub,
      μ (BIN + q) = (sr2h2qcgrpTab (fun P => (Fr.F.bin P).val) q : ℤ) ∧
      μ (PCL + q) = (sr2h2qcgrpTab (fun P => (Fr.F.cls P).val) q : ℤ) ∧
      μ (PH + sr2h2qcgrpTab (fun P => (Fr.F.cls P).val) q) =
        (sr2h2qcgrpTab (fun P => (ξ (Fr.F.cls P).val).val) q : ℤ) ∧
      BIN + q < RF ∧ PCL + q < RF ∧ PH + sr2h2qcgrpTab (fun P => (Fr.F.cls P).val) q < RF ∧
      sr2h2qcgrpTab (fun P => (Fr.F.bin P).val) q < Fr.F.nOut * Fr.F.dims.ACU ^ Fr.F.t := by
    intro q hq
    have e := sr2h2qcgrp_pt_eq hq
    obtain ⟨b1, b2, b3⟩ := sr2h2qcgrp_neg_eq (tbin (sr2h2qcgrpPt hq).1 (sr2h2qcgrpPt hq).2)
    obtain ⟨l1, l2, l3⟩ := sr2h2qcgrp_neg_eq (tcl (sr2h2qcgrpPt hq).1 (sr2h2qcgrpPt hq).2)
    obtain ⟨q1, q2, q3⟩ := sr2h2qcgrp_neg_eq (hph _ (Fr.F.cls (sr2h2qcgrpPt hq)).isLt)
    rw [Nat.add_assoc, e] at b1 b2 b3 l1 l2 l3
    simp only [sr2h2qcgrp_tab_pt _ hq]
    exact ⟨b3, l3, q3, by omega, by omega, by omega,
      lt_of_lt_of_le (Fr.F.bin _).isLt Fr.hbin⟩
  refine (sr2h2qcgrp_body_ends (nPools := nPools) (POOL_IN := POOL_IN) (RA := RA) (RC := RC)
    (RE := RE) m0 m1 c0 f1 f5 f10 c6 ph0 f11
    ⟨by omega, by omega, by omega, by omega, by omega⟩ hT hACU
    (le_trans (by exact_mod_cast hpw2.trans (Nat.le_add_right _ _)) hw)
    (le_trans (by exact_mod_cast (hpw.trans hpw3).trans (Nat.le_add_right _ _)) hw)
    (le_trans (by exact_mod_cast ht.trans (Nat.le_add_left _ _)) hw) hsw (by omega)).mono
    ?_ ?_
  · exact sr2h2qcgrp_time (by unfold sr2lbnT at ht; exact ht) hAOK.hnSub hO
  rintro ⟨l, m⟩ ⟨h0, hmem, hout⟩
  dsimp only at h0 hmem hout ⊢
  refine ⟨RF + 3 * (E.x.n * A.nSub), ⟨h0, by omega, by simp only [List.getD_cons_zero]; omega,
    fun a ha => hout a (Or.inl ha)⟩, le_rfl, fun μ'' hag v a => ?_⟩
  have hi := sr2h2qcgrp_idx_lt v a
  obtain ⟨e1, e2, e3⟩ := hmem _ hi
  rw [sr2h2qcgrp_tab_idx] at e1 e2
  rw [sr2h2qcgrp_tab_idx (fun P => (ξ (Fr.F.cls P).val).val)] at e3
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.add_assoc, hag _ (by omega) (by omega), e1]; rfl
  · rw [Nat.add_assoc, Nat.add_assoc, hag _ (by omega) (by omega), ← Nat.add_assoc, e2]; rfl
  · rw [Nat.add_assoc, Nat.add_assoc, hag _ (by omega) (by omega), ← Nat.add_assoc, e3]

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub planner core, stage A: the sub-pools (`ModSr2Hub2PlanQCoreA`)

Prefix `sr2h2qca`. **`sr2h2qc_A_done : type_of% @sr2h2qc_A`.** The body (args
`[TC, nPools, POOL_IN, BASE]`, `S = BASE + 5`) is

```
x4 := M[TC + 7] (= n);  x5 := log2(x4);  x5 := (x5·799647887)/2500000000;  x5 := 2^x5 (= SL)
fill(nPools, S + 4 + 3n, 0)                  -- RK := 0
M[S] := 0;  main(n, POOL_IN, SL, S, nPools, SUB, SRK, ORIG, RK, CUR)   -- ModSr2Hub2PlanQCoreARam
M[S+1] := SUB;  M[S+2] := SRK;  M[S+3] := ORIG;  return S + 4 + 3n + 2·nPools
```

with `SUB = S + 4`, `SRK = SUB + n`, `ORIG = SRK + n`, `RK = ORIG + n`, `CUR = RK + nPools`. The
sub-pools are `sr2h2qcaRun (sr2hpySL n) (p ·)` (ModSr2Hub2PlanQCoreAMath).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Code -/

/-- The stage A body. -/
def sr2h2qcaBody (iL iD iP iF iM : ℕ) : Stmt :=
  .set 4 (M (v 0 +' k 7)) ;;
  .call iL [v 4] 5 ;;
  .call iD [v 5 *' k 799647887, k 2500000000] 5 ;;
  .call iP [v 5] 5 ;;
  .call iF [v 1, v 3 +' k 9 +' k 3 *' v 4, k 0] 6 ;;
  .store (v 3 +' k 5) (k 0) ;;
  .call iM [v 4, v 2, v 5, v 3 +' k 5, v 1, v 3 +' k 9, v 3 +' k 9 +' v 4,
    v 3 +' k 9 +' k 2 *' v 4, v 3 +' k 9 +' k 3 *' v 4, v 3 +' k 9 +' k 3 *' v 4 +' v 1] 6 ;;
  .store (v 3 +' k 6) (v 3 +' k 9) ;;
  .store (v 3 +' k 7) (v 3 +' k 9 +' v 4) ;;
  .store (v 3 +' k 8) (v 3 +' k 9 +' k 2 *' v 4) ;;
  .set 0 (v 3 +' k 9 +' k 3 *' v 4 +' k 2 *' v 1)

/-- The stage A code at `o`. -/
def sr2h2qcaCode (o : ℕ) : List Stmt :=
  [sr2h2qcaBody (o + 1) (o + 2) (o + 3) (o + 4) (o + 5), srLog2Body, srDivNatBody,
    srPow2ScalarBody, sr2lbFill, sr2h2qcaMainBody]

/-! ## 2. Need and extent -/

/-- The stage's need. -/
def sr2h2qcaNeed (ps : List ℕ) : Need where
  word := 2 ^ 32 * (ps.getD 0 0 + 1)
  cells := 4 + 3 * ps.getD 0 0 + 32 * ps.getD 2 0
  depth := 1

/-- The stage's extent. -/
def sr2h2qcaExt (ps : List ℕ) : ℕ := 4 + 3 * ps.getD 0 0 + 32 * ps.getD 2 0

theorem sr2h2qca_getD_le : ∀ (ps : List ℕ) (i : ℕ), ps.getD i 0 + 1 ≤ (ps.map (· + 1)).prod
  | [], _ => by simp
  | x :: t, 0 => by
    simp only [List.getD_cons_zero, List.map_cons, List.prod_cons]
    have : 1 ≤ (t.map (· + 1)).prod := by
      apply List.one_le_prod_of_one_le
      intro y hy; simp only [List.mem_map] at hy; obtain ⟨z, _, rfl⟩ := hy; omega
    nlinarith
  | x :: t, i + 1 => by
    simp only [List.getD_cons_succ, List.map_cons, List.prod_cons]
    have := sr2h2qca_getD_le t i
    nlinarith

theorem sr2h2qca_need_poly : PolyNeedN sr2h2qcaNeed := by
  refine ⟨38, 1, fun ps => ⟨?_, ?_, ?_⟩⟩
  all_goals
    have h0 := sr2h2qca_getD_le ps 0
    have h2 := sr2h2qca_getD_le ps 2
    have h1 := sr2h2qc_pb_one 0 1 ps
    unfold polyBound at h1 ⊢
    simp only [pow_one, sr2h2qcaNeed] at h1 ⊢
    omega

theorem sr2h2qca_ext_poly : ∃ s k : ℕ, ∀ ps, sr2h2qcaExt ps ≤ polyBound s k ps := by
  refine ⟨38, 1, fun ps => ?_⟩
  have h0 := sr2h2qca_getD_le ps 0
  have h2 := sr2h2qca_getD_le ps 2
  unfold polyBound
  simp only [pow_one, sr2h2qcaExt]
  omega

/-! ## 3. The sub-pools -/

/-- The sub-pools of the run. -/
def sr2h2qcaSub (E : Sr2PlanEnv) {nPools : ℕ} (p : ℕ → Fin nPools) (hn : 0 < E.x.n)
    (hsub : ∀ j : Fin E.x.n, (sr2h2qcaRun (sr2hpySL E.x.n) (fun i => (p i).val) E.x.n).sub j.val <
      (sr2h2qcaRun (sr2hpySL E.x.n) (fun i => (p i).val) E.x.n).ns)
    (horig : ∀ s : Fin (sr2h2qcaRun (sr2hpySL E.x.n) (fun i => (p i).val) E.x.n).ns,
      (sr2h2qcaRun (sr2hpySL E.x.n) (fun i => (p i).val) E.x.n).orig s.val < nPools) :
    Sr2h2qcSub E nPools where
  nSub := (sr2h2qcaRun (sr2hpySL E.x.n) (fun i => (p i).val) E.x.n).ns
  sub := fun j => ⟨_, hsub j⟩
  srk := fun j => (sr2h2qcaRun (sr2hpySL E.x.n) (fun i => (p i).val) E.x.n).srk j.val
  orig := fun s => ⟨_, horig s⟩
  hn := hn

/-- **The sub-pools are `OK`.** -/
theorem sr2h2qca_ok {N0 : ℕ} {planNeed : List ℕ → Need} {E : Sr2PlanEnv}
    (hOk : Sr2PlanEnv.Ok N0 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 planNeed E) {nPools : ℕ} (p : ℕ → Fin nPools)
    (hP : nPools ≤ 2 ^ E.B) (hn : 0 < E.x.n) :
    ∃ hsub horig, (sr2h2qcaSub E p hn hsub horig).OK p := by
  obtain ⟨hs, hr, ho, hol, hdec, -, hm⟩ := sr2h2qca_final (SL := sr2hpySL E.x.n) (nP := nPools)
    (n := E.x.n) (pu := fun i => (p i).val) (sr2hpySL_pos E.x.n) (fun i _ => (p i).isLt)
  have hsub' : ∀ j : Fin E.x.n, (sr2h2qcaRun (sr2hpySL E.x.n) (fun i => (p i).val) E.x.n).sub
      j.val < (sr2h2qcaRun (sr2hpySL E.x.n) (fun i => (p i).val) E.x.n).ns := fun j => hs j.val j.isLt
  have horig' : ∀ s : Fin (sr2h2qcaRun (sr2hpySL E.x.n) (fun i => (p i).val) E.x.n).ns,
      (sr2h2qcaRun (sr2hpySL E.x.n) (fun i => (p i).val) E.x.n).orig s.val < nPools :=
    fun s => hol s.val s.isLt
  refine ⟨hsub', horig', ?_⟩
  refine
    { hsubdec := fun j₁ j₂ h1 h2 => Fin.ext (hdec j₁.val j₁.isLt j₂.val j₂.isLt
        (congrArg Fin.val h1) h2)
      hrk := fun j => hr j.val j.isLt
      hpool := fun s => ?_
      hnSub := sr2h2qca_nSub hm (sr2h2qca_nPools hOk hP)
      horig := fun j => Fin.ext (ho j.val j.isLt).symm }
  refine le_trans ?_ (sr2h2qca_SL_pool E.x.n)
  have := Finset.card_le_card_of_injOn
    (s := Finset.univ.filter fun j : Fin E.x.n => (sr2h2qcaSub E p hn hsub' horig').sub j = s)
    (t := Finset.range (sr2hpySL E.x.n)) (fun j => (sr2h2qcaSub E p hn hsub' horig').srk j)
    (fun j _ => by
      simp only [Finset.coe_range, Set.mem_Iio]; exact hr j.val j.isLt)
    (fun j₁ hj₁ j₂ hj₂ h => by
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hj₁ hj₂
      exact Fin.ext (hdec j₁.val j₁.isLt j₂.val j₂.isLt
        (congrArg Fin.val (hj₁.trans hj₂.symm)) h))
  simpa using this

/-! ## 4. The stage -/

theorem sr2h2qca_budget (n : ℕ) : sr2plBudget 1000 0 1 n = 1000 * 2 ^ Nat.log2 n := by
  unfold sr2plBudget srExpSizeExact srDyadicExpExact
  simp

theorem sr2h2qca_code {Prog : Program} {o : ℕ} (h : sr2hbAt Prog o (sr2h2qcaCode o)) :
    Prog[o + 0]? = some (sr2h2qcaBody (o + 1) (o + 2) (o + 3) (o + 4) (o + 5)) ∧
    Prog[o + 1]? = some srLog2Body ∧ Prog[o + 2]? = some srDivNatBody ∧
    Prog[o + 3]? = some srPow2ScalarBody ∧ Prog[o + 4]? = some sr2lbFill ∧
    Prog[o + 5]? = some sr2h2qcaMainBody :=
  ⟨h 0 (by simp [sr2h2qcaCode]), h 1 (by simp [sr2h2qcaCode]), h 2 (by simp [sr2h2qcaCode]),
    h 3 (by simp [sr2h2qcaCode]), h 4 (by simp [sr2h2qcaCode]), h 5 (by simp [sr2h2qcaCode])⟩

set_option maxHeartbeats 4000000 in
/-- **Stage A, the sub-pools.** -/
theorem sr2h2qc_A_done : stub_pi% @sr2h2qc_A.stmt := by
  refine ⟨sr2h2qcaCode, 0, 1, 1000, 0, 1, sr2h2qcaNeed, sr2h2qcaExt, sr2h2qca_need_poly,
    sr2h2qca_ext_poly, by norm_num, by norm_num, ?_⟩
  intro Prog o hAt planNeed E hOk d nPools POOL_IN BASE p μ0 hpre hBASE μ hμ hN
  obtain ⟨hp0, hp1, hp2, hp3, hp4, hp5⟩ := sr2h2qca_code hAt
  rw [sr2h2qca_budget]
  have hNw := hN.word
  have hNc := hN.cells
  have hNd := hN.depth
  have hNs := hN.space
  simp only [sr2h2qcaNeed, sr2h2qcaExt, List.getD_cons_zero, List.getD_cons_succ] at hNw hNc hNd ⊢
  have hn1 : 1 ≤ E.x.n := hOk.hN0
  have hTC : E.ctx.TALLY_CTX + 32 ≤ BASE := by
    have := hOk.hl1; have := hOk.hl2; have := hOk.hl3; have := hOk.hl4; have := hOk.hl5
    have := hOk.hl6; have := hOk.hl7; omega
  have hn7 : μ ((E.ctx.TALLY_CTX : ℤ) + 7).toNat = (E.x.n : ℤ) := by
    rw [show ((E.ctx.TALLY_CTX : ℤ) + 7).toNat = E.ctx.TALLY_CTX + 7 by omega,
      hμ _ (by omega), hpre.2.2.2.1 _ ((hOk.hstat _).2 (by omega))]
    exact hOk.hctx.2.2.2.2.2.2.2.1
  have hPIN : POOL_IN + E.x.n ≤ BASE := by
    have h1 := hpre.2.2.2.2.2.2 (POOL_IN + E.x.n - 1) ⟨by omega, by omega⟩
    rw [hOk.hout] at h1
    have := hOk.hl1; have := hOk.hl2; have := hOk.hl3; have := hOk.hl4; have := hOk.hl5
    have := hOk.hl6; omega
  have hpin : ∀ i < E.x.n, μ (POOL_IN + i) = ((p i).val : ℤ) := fun i hi => by
    rw [hμ _ (by omega)]; exact hpre.2.2.2.2.1 i hi
  have hP := hpre.2.2.1
  have hP16 : nPools ≤ 16 * E.x.K := by
    have hB := hOk.hB
    have h8 : 2 ^ Nat.log2 (8 * E.x.K) ≤ 8 * E.x.K := Nat.log2_self_le (by have := hOk.hK1; omega)
    rw [hB, pow_succ] at hP; omega
  have hPf := sr2h2qca_nPools hOk hP
  -- logarithms
  have hLn : 2 ^ Nat.log2 E.x.n ≤ E.x.n := Nat.log2_self_le (by omega)
  have hnL : E.x.n < 2 ^ (Nat.log2 E.x.n + 1) := Nat.lt_log2_self
  rw [pow_succ] at hnL
  have hLL : Nat.log2 E.x.n < 2 ^ Nat.log2 E.x.n := Nat.lt_two_pow_self
  have hfL : 2 ^ (Nat.log2 E.x.n * 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98) ≤ 2 ^ Nat.log2 E.x.n :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have heL : 2 ^ (Nat.log2 E.x.n * 799647887 / 2500000000) ≤ 2 ^ Nat.log2 E.x.n :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have hSL1 := sr2hpySL_pos E.x.n
  unfold sr2hpySL at hSL1
  have hd4 : d + 3 < E.lim.depth := by omega
  have hw0 : (0 : ℤ) ≤ E.lim.space := Int.natCast_nonneg _
  have hcw1 : (2500000000 : ℤ) ≤ E.lim.word := by push_cast at hNw; omega
  have hcw2 : ((Nat.log2 E.x.n * 799647887 + 2500000000 + 1 : ℕ) : ℤ) ≤ E.lim.word := by
    push_cast at hNw ⊢; omega
  have hcw3 : ((2 * E.x.n + 2 : ℕ) : ℤ) ≤ E.lim.word := by push_cast at hNw ⊢; omega
  have hcw4 : ((2 ^ (Nat.log2 E.x.n * 799647887 / 2500000000) : ℕ) : ℤ) ≤ E.lim.word :=
    le_trans (Nat.cast_le.2 (le_trans (heL.trans hLn) (le_trans (Nat.le_succ _)
      (Nat.le_mul_of_pos_left _ (by positivity))))) hNw
  have hfr : sr2h2qcArgs E nPools POOL_IN BASE [] =
      [(E.ctx.TALLY_CTX : ℤ), (nPools : ℤ), (POOL_IN : ℤ), (BASE : ℤ)] := by
    simp [sr2h2qcArgs]
  rw [hfr]
  refine Meets.of_body hp0 ?_
  unfold sr2h2qcaBody
  -- n
  refine Ends.setToThen (E.x.n : ℤ) ?_ (by light_side [hn7]) (by light_time)
  -- SL
  refine Ends.callToThen (srLog2_meets hp1 hn1 hcw3) (fun r μ1 h1 => ?_) (by light_side)
    (by omega) (by light_time [srLog2Steps])
  rw [h1.1, h1.2]
  refine Ends.callToThen (srDivNat_meets hp2 (a := Nat.log2 E.x.n * 799647887)
    (b := 2500000000) (by norm_num) hcw2) (fun r μ1 h1 => ?_) (by light_side) (by omega)
    (by light_time [srLog2Steps, srDivNatSteps])
  rw [h1.1, h1.2]
  refine Ends.callToThen (srPow2Scalar_meets hp3 hcw4) (fun r μ1 h1 => ?_) (by light_side)
    (by omega) (by light_time [srLog2Steps, srDivNatSteps, srPow2ScalarSteps])
  rw [h1.1, h1.2]
  generalize hSLd : 2 ^ (Nat.log2 E.x.n * 799647887 / 2500000000) = SL at heL hSL1
  have hTb : srLog2Steps E.x.n + srDivNatSteps (Nat.log2 E.x.n * 799647887) 2500000000 +
      srPow2ScalarSteps (Nat.log2 E.x.n * 799647887 / 2500000000) + sr2lbFillTime nPools +
      sr2h2qcaMainT E.x.n + 200 ≤ 1000 * 2 ^ Nat.log2 E.x.n := by
    unfold srLog2Steps srDivNatSteps srPow2ScalarSteps sr2lbFillTime sr2h2qcaMainT
    omega
  generalize srLog2Steps E.x.n = T1 at hTb ⊢
  generalize srDivNatSteps (Nat.log2 E.x.n * 799647887) 2500000000 = T2 at hTb ⊢
  generalize srPow2ScalarSteps (Nat.log2 E.x.n * 799647887 / 2500000000) = T3 at hTb ⊢
  -- RK := 0
  have hsp : BASE + 5 + 4 + 3 * E.x.n + 2 * nPools ≤ E.lim.space := by omega
  refine Ends.callToThen (Meets.of_body (Q := fun _ μ' =>
      (∀ q < nPools, μ' (BASE + 5 + 4 + 3 * E.x.n + q) = 0) ∧
      ∀ a, (a < BASE + 5 + 4 + 3 * E.x.n ∨ BASE + 5 + 4 + 3 * E.x.n + nPools ≤ a) → μ' a = μ a)
      hp4 (sr2lbFill_ends 0 hNs (by omega))) (fun r μ1 h1 => ?_) (by light_side) (by omega)
    (by light_time)
  obtain ⟨hf1, hf2⟩ := h1
  -- M[S] := 0
  refine Ends.storeToThen (BASE + 5) 0 ?_ (by light_side) (by light_time)
  -- the chunking
  have hpin2 : ∀ i < E.x.n, Function.update μ1 (BASE + 5) 0 (POOL_IN + i) = ((p i).val : ℤ) :=
    fun i hi => by rw [Function.update_of_ne (by omega), hf2 _ (by omega)]; exact hpin i hi
  have hrk2 : ∀ u < nPools, Function.update μ1 (BASE + 5) 0 (BASE + 5 + 4 + 3 * E.x.n + u) = 0 :=
    fun u hu => by rw [Function.update_of_ne (by omega)]; exact hf1 u hu
  have hSLs : SL ≤ E.lim.space := by omega
  refine Ends.callToThen (sr2h2qcaMain_meets hp5 hNs hsp (by omega) hSL1 hSLs hpin2
      (fun i _ => (p i).isLt) hrk2 (Function.update_self _ _ _)) (fun r μ3 h3 => ?_)
    (by light_side [sr2h2qcaMainArgs]) (by omega) (by light_time)
  -- header
  refine Ends.storeToThen (BASE + 5 + 1) ((BASE + 5 + 4 : ℕ) : ℤ) ?_ (by light_side)
    (by light_time)
  refine Ends.storeToThen (BASE + 5 + 2) ((BASE + 5 + 4 + E.x.n : ℕ) : ℤ) ?_ (by light_side)
    (by light_time)
  refine Ends.storeToThen (BASE + 5 + 3) ((BASE + 5 + 4 + 2 * E.x.n : ℕ) : ℤ) ?_ (by light_side)
    (by light_time)
  refine Ends.setTo ((BASE + 5 + 4 + 3 * E.x.n + 2 * nPools : ℕ) : ℤ) ?_ (by light_side)
    (by light_time)
  subst hSLd
  obtain ⟨hsub, horig, hOKA⟩ := sr2h2qca_ok hOk p hP (by omega)
  refine ⟨BASE + 5 + 4 + 3 * E.x.n + 2 * nPools, ⟨by simp, by omega, by omega, fun a ha => ?_⟩,
    sr2h2qcaSub E p (by omega) hsub horig, hOKA, fun μ'' hag => ?_⟩
  · qca_upd
    rw [h3.keep a (Or.inl ha), Function.update_of_ne (by omega)]
    exact hf2 a (Or.inl (by omega))
  refine ⟨BASE + 5 + 4, BASE + 5 + 4 + E.x.n, BASE + 5 + 4 + 2 * E.x.n, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · rw [hag _ le_rfl (by omega)]; qca_upd; exact h3.ns
  · rw [hag _ (by omega) (by omega)]; qca_upd
  · rw [hag _ (by omega) (by omega)]; qca_upd
  · rw [hag _ (by omega) (by omega)]; qca_upd
  · intro j
    have := j.isLt
    rw [hag _ (by omega) (by omega)]; qca_upd; exact h3.sub j.val j.isLt
  · intro j
    have := j.isLt
    rw [hag _ (by omega) (by omega)]; qca_upd; exact h3.srk j.val j.isLt
  · intro s
    have : s.val < (sr2h2qcaRun (sr2hpySL E.x.n) (fun i => (p i).val) E.x.n).ns := s.isLt
    have := (sr2h2qca_final (SL := sr2hpySL E.x.n) (nP := nPools) (n := E.x.n)
      (pu := fun i => (p i).val) (sr2hpySL_pos E.x.n) (fun i _ => (p i).isLt)).2.2.2.2.2.1
    rw [hag _ (by omega) (by omega)]; qca_upd; exact h3.orig s.val s.isLt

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
# Hub planner core, stage G RAM, pass Q: the math of the query sort (`ModSr2Hub2PlanQCoreGRQM`)

Prefix `sr2h2qcgrq`. The pairs `(r, s)` are numbered `x = r·nSub + s` (read major). Their key is
`sr2h2qcgrqKf G x = outerOf (readBlk r, s)`. The queries of bin `b` are the pairs of key `b` in
increasing `x` (`sr2h2qcgrq_qList_map`), so after a stable counting sort by key, the `q`-th query
of bin `b` stands at `cntLt b + q = qs b + q` (`sr2h2qcgrq_qs`, `sr2h2qcgrq_get`).
-/

namespace APSPResearch.Modular.SharedRows

open ThreeSumApsp

/-! ## 1. Filters of `range` -/

theorem sr2h2qcgrq_len_filter (p : ℕ → Bool) : ∀ N : ℕ,
    ((List.range N).filter p).length = Nat.count (fun i => p i = true) N
  | 0 => by simp
  | N + 1 => by
    rw [List.range_succ, List.filter_append, List.length_append, Nat.count_succ,
      sr2h2qcgrq_len_filter p N]
    by_cases h : p N = true <;> simp [h]

theorem sr2h2qcgrq_get_filter (p : ℕ → Bool) : ∀ (N j : ℕ) (hj : j < N) (hp : p j = true)
    (h : Nat.count (fun i => p i = true) j < ((List.range N).filter p).length),
    ((List.range N).filter p)[Nat.count (fun i => p i = true) j] = j
  | 0, j, hj, _, _ => absurd hj (Nat.not_lt_zero _)
  | N + 1, j, hj, hp, h => by
    simp only [List.range_succ, List.filter_append]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hjN | rfl
    · have hc : Nat.count (fun i => p i = true) j < ((List.range N).filter p).length := by
        rw [sr2h2qcgrq_len_filter]
        exact Nat.count_strict_mono hp hjN
      rw [List.getElem_append_left hc]
      exact sr2h2qcgrq_get_filter p N j hjN hp hc
    · have hc : ((List.range j).filter p).length = Nat.count (fun i => p i = true) j :=
        sr2h2qcgrq_len_filter p j
      rw [List.getElem_append_right (by omega)]
      simp [hc, hp]

/-! ## 2. The key and the queries -/

section Key

variable {E : Sr2PlanEnv} {nPools : ℕ} (G : Sr2hpGeo E nPools)

/-- The key of the pair `x = r·nSub + s`. -/
def sr2h2qcgrqKf (x : ℕ) : ℕ :=
  if h : x / G.nSub < E.R ∧ x % G.nSub < G.nSub then
    (G.outerOf (E.readBlk ⟨x / G.nSub, h.1⟩, ⟨x % G.nSub, h.2⟩)).val
  else 0

theorem sr2h2qcgrq_kf_enc (r : Fin E.R) (s : Fin G.nSub) :
    sr2h2qcgrqKf G (r.val * G.nSub + s.val) = (G.outerOf (E.readBlk r, s)).val := by
  have hs := s.isLt
  have hd : (r.val * G.nSub + s.val) / G.nSub = r.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hs, zero_add]
  have hm : (r.val * G.nSub + s.val) % G.nSub = s.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]
  unfold sr2h2qcgrqKf
  rw [dif_pos ⟨by rw [hd]; exact r.isLt, by rw [hm]; exact hs⟩]
  congr 3 <;> apply Fin.ext <;> simp [hd, hm]

theorem sr2h2qcgrq_kf_lt (x : ℕ) (hx : x < E.R * G.nSub) : sr2h2qcgrqKf G x < G.nOuter := by
  unfold sr2h2qcgrqKf
  split_ifs with h
  · exact (G.outerOf _).isLt
  · exfalso
    have hS : 0 < G.nSub := by
      rcases Nat.eq_zero_or_pos G.nSub with h0 | h0
      · rw [h0, Nat.mul_zero] at hx; omega
      · exact h0
    exact h ⟨(Nat.div_lt_iff_lt_mul hS).2 hx, Nat.mod_lt _ hS⟩

/-- The enumeration of the rows `r < R'` of pairs. -/
theorem sr2h2qcgrq_range_mul (S : ℕ) : ∀ R' : ℕ,
    List.range (R' * S) = (List.range R').flatMap fun r => (List.range S).map (r * S + ·)
  | 0 => by simp
  | R' + 1 => by
    rw [Nat.succ_mul, List.range_add, sr2h2qcgrq_range_mul S R', List.range_succ,
      List.flatMap_append]
    simp

theorem sr2h2qcgrq_finRange (n : ℕ) : (List.finRange n).map Fin.val = List.range n :=
  List.ext_getElem (by simp) (fun i _ _ => by simp)

theorem sr2h2qcgrq_qList_map (b : Fin G.nOuter) :
    (G.qList b).map (fun rs => rs.1.val * G.nSub + rs.2.val) =
      (List.range (E.R * G.nSub)).filter fun x => decide (sr2h2qcgrqKf G x = b.val) := by
  unfold Sr2hpGeo.qList
  rw [sr2h2qcgrq_range_mul, List.filter_flatMap, List.map_flatMap, ← sr2h2qcgrq_finRange E.R,
    List.flatMap_map]
  congr 1
  funext r
  rw [← sr2h2qcgrq_finRange G.nSub, List.map_map, List.map_map, List.filter_map]
  congr 1
  refine List.filter_congr fun s _ => ?_
  simp only [Function.comp, sr2h2qcgrq_kf_enc]
  simp only [decide_eq_decide]; exact ⟨fun h => by rw [h], fun h => Fin.ext h⟩

end Key

/-! ## 3. Offsets and positions -/

section Pos

variable {E : Sr2PlanEnv} {nPools : ℕ} (G : Sr2hpGeo E nPools)

theorem sr2h2qcgrq_len (b : Fin G.nOuter) :
    (G.qList b).length = cntEq (sr2h2qcgrqKf G) b.val (E.R * G.nSub) := by
  have h := congrArg List.length (sr2h2qcgrq_qList_map G b)
  rw [List.length_map, sr2h2qcgrq_len_filter] at h
  rw [h]; unfold cntEq; simp

/-- `qs b` is the start of bucket `b`. -/
theorem sr2h2qcgrq_qs : ∀ b ≤ G.nOuter,
    sr2h2qcgrQs G b = cntLt (sr2h2qcgrqKf G) b (E.R * G.nSub)
  | 0, _ => by simp [sr2h2qcgrQs]
  | b + 1, hb => by
    rw [sr2h2qcgrQs, Finset.sum_range_succ, ← sr2h2qcgrQs, sr2h2qcgrq_qs b (by omega),
      dif_pos (by omega : b < G.nOuter), sr2h2qcgrq_len G ⟨b, by omega⟩, cntLt_succ_left]

/-- The `q`-th query of bin `b` has key `b` and `q` earlier pairs of key `b`. -/
theorem sr2h2qcgrq_get (b : Fin G.nOuter) (q : Fin (G.qList b).length) :
    let x := ((G.qList b).get q).1.val * G.nSub + ((G.qList b).get q).2.val
    x < E.R * G.nSub ∧ sr2h2qcgrqKf G x = b.val ∧ cntEq (sr2h2qcgrqKf G) b.val x = q.val ∧
      ((G.qList b).get q).1.val = x / G.nSub ∧ ((G.qList b).get q).2.val = x % G.nSub := by
  intro x
  have hmap := sr2h2qcgrq_qList_map G b
  have hlen : q.val < ((List.range (E.R * G.nSub)).filter
      fun x => decide (sr2h2qcgrqKf G x = b.val)).length := by
    rw [← hmap, List.length_map]; exact q.isLt
  have hxL : ((List.range (E.R * G.nSub)).filter
      fun x => decide (sr2h2qcgrqKf G x = b.val))[q.val] = x := by
    rw [List.getElem_of_eq hmap.symm hlen, List.getElem_map]; rfl
  have hmem := List.getElem_mem hlen
  rw [hxL, List.mem_filter, List.mem_range, decide_eq_true_eq] at hmem
  obtain ⟨hxN, hkx⟩ := hmem
  have hs := ((G.qList b).get q).2.isLt
  have hd : x / G.nSub = ((G.qList b).get q).1.val := by
    show (_ * G.nSub + _) / G.nSub = _
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hs, zero_add]
  have hm : x % G.nSub = ((G.qList b).get q).2.val := by
    show (_ * G.nSub + _) % G.nSub = _
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]
  refine ⟨hxN, hkx, ?_, hd.symm, hm.symm⟩
  have hc : Nat.count (fun i => decide (sr2h2qcgrqKf G i = b.val) = true) x <
      ((List.range (E.R * G.nSub)).filter fun x => decide (sr2h2qcgrqKf G x = b.val)).length := by
    rw [sr2h2qcgrq_len_filter]
    exact Nat.count_strict_mono (by simpa using hkx) hxN
  have hget := sr2h2qcgrq_get_filter (fun i => decide (sr2h2qcgrqKf G i = b.val)) _ x hxN
    (by simpa using hkx) hc
  have hnd := (List.nodup_range (n := E.R * G.nSub)).filter
    (fun x => decide (sr2h2qcgrqKf G x = b.val))
  have := (hnd.getElem_inj_iff (hi := hc) (hj := hlen)).1 (hget.trans hxL.symm)
  unfold cntEq
  simpa using this

end Pos

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub planner core, stage G RAM, pass Q: the library (`ModSr2Hub2PlanQCoreGRQ`)

Prefix `sr2h2qcgrq`. **`sr2h2qcgr_Q_done : type_of% @sr2h2qcgr_Q`.**

Code `[sr2h2qcgrqBody, srDivModTabBody, sr2lbKeyQ, countSortBody, sr2lbGather]` (body at `o`).
The run is `sr2h2qcgrq_body_ends` (ModSr2Hub2PlanQCoreGRQB) and the table form comes from the
count sort math of ModSr2Hub2PlanQCoreGRQM. Bounds: `nOut ≤ 2^{⌊0.35 L⌋} ≤ n`
(`sr2h2qc_nOut_done`), `N = R·nSub ≤ 64 n³`; extent `n + 1 + 448 n³`; time
`300 N + 60 nOut + 1000 ≤ 10⁵ · 2^{⌊2.7 L⌋}`.
-/

namespace APSPResearch.Modular.SharedRows

open Light ThreeSumApsp

/-! ## 1. Code, need, extent -/

def sr2h2qcgrqCode (o : ℕ) : List Stmt :=
  [sr2h2qcgrqBody (o + 1) (o + 2) (o + 3) (o + 4), srDivModTabBody, sr2lbKeyQ, countSortBody,
    sr2lbGather]

def sr2h2qcgrqExt (ps : List ℕ) : ℕ := ps.getD 0 0 + 1 + 448 * ps.getD 0 0 ^ 3

def sr2h2qcgrqNeed (ps : List ℕ) : Need :=
  ⟨sr2h2qcgrqExt ps + 100, sr2h2qcgrqExt ps + 1, 1⟩

theorem sr2h2qcgrq_getD_le (ps : List ℕ) : ps.getD 0 0 + 1 ≤ (ps.map (· + 1)).prod := by
  cases ps with
  | nil => simp
  | cons x t =>
    simp only [List.getD_cons_zero, List.map_cons, List.prod_cons]
    have : 1 ≤ (t.map (· + 1)).prod := by
      apply List.one_le_prod_of_one_le
      intro y hy; simp only [List.mem_map] at hy; obtain ⟨z, _, rfl⟩ := hy; omega
    nlinarith

theorem sr2h2qcgrq_ext_le (ps : List ℕ) : sr2h2qcgrqExt ps + 100 ≤ polyBound 10 3 ps := by
  unfold polyBound sr2h2qcgrqExt
  have h := sr2h2qcgrq_getD_le ps
  generalize (ps.map (· + 1)).prod = P at *
  generalize ps.getD 0 0 = n at *
  have h3 : (n + 1) ^ 3 ≤ P ^ 3 := Nat.pow_le_pow_left h 3
  have h4 : n ^ 3 ≤ (n + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h5 : n + 1 ≤ (n + 1) ^ 3 := by
    calc n + 1 = (n + 1) ^ 1 := by ring
      _ ≤ (n + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  norm_num
  omega

theorem sr2h2qcgrq_need_poly : PolyNeedN sr2h2qcgrqNeed := by
  refine ⟨10, 3, fun ps => ?_⟩
  have h := sr2h2qcgrq_ext_le ps
  have := sr2h2qc_pb_one 10 3 ps
  simp only [sr2h2qcgrqNeed]
  omega

theorem sr2h2qcgrq_ext_poly : ∃ s k : ℕ, ∀ ps, sr2h2qcgrqExt ps ≤ polyBound s k ps :=
  ⟨10, 3, fun ps => by have := sr2h2qcgrq_ext_le ps; omega⟩

/-! ## 2. Arithmetic -/

theorem sr2h2qcgrq_time_le {n R nSub nOut : ℕ} (hR : R ≤ n * n)
    (hS : nSub ≤ 64 * 2 ^ (Nat.log2 n * 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98))
    (hO : nOut ≤ 2 ^ (Nat.log2 n * 35 / 100)) :
    sr2h2qcgrqT (R * nSub) nOut ≤ sr2plBudget 100000 0 (27 / 10) n := by
  unfold sr2plBudget srExpSizeExact sr2h2qcgrqT
  rw [show srDyadicExpExact (Nat.log2 n) (27 / 10) = Nat.log2 n * 27 / 10 from
    srDyadicExpExact_of_num_den _ (by norm_num [Rat.num_div_eq_of_coprime])
      (by norm_num [Rat.den_div_eq_of_coprime])]
  simp only [pow_zero, mul_one]
  generalize hL : Nat.log2 n = L at *
  have hn2 : n < 2 ^ (L + 1) := hL ▸ Nat.lt_log2_self
  have hnn : n * n ≤ 4 * 2 ^ (2 * L) := by
    have := Nat.mul_le_mul hn2.le hn2.le
    have e : 2 ^ (L + 1) * 2 ^ (L + 1) = 4 * 2 ^ (2 * L) := by ring
    omega
  have ea : L * 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98 = L * 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by norm_num
  have e1 : 2 ^ (2 * L) * 2 ^ (L * 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98) ≤ 2 ^ (L * 27 / 10) := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have e2 : 2 ^ (L * 35 / 100) ≤ 2 ^ (L * 27 / 10) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have e3 : 1 ≤ 2 ^ (L * 27 / 10) := Nat.one_le_two_pow
  have hRS : R * nSub ≤ n * n * (64 * 2 ^ (L * 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98)) := Nat.mul_le_mul hR hS
  have h2 : n * n * (64 * 2 ^ (L * 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98)) ≤
      4 * 2 ^ (2 * L) * (64 * 2 ^ (L * 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98)) := Nat.mul_le_mul_right _ hnn
  have e4 : 4 * 2 ^ (2 * L) * (64 * 2 ^ (L * 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98)) =
      256 * (2 ^ (2 * L) * 2 ^ (L * 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98)) := by ring
  generalize 2 ^ (2 * L) * 2 ^ (L * 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98) = X at *
  generalize 2 ^ (L * 27 / 10) = P at *
  generalize n * n * (64 * 2 ^ (L * 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98)) = Y at *
  omega

theorem sr2h2qcgrq_nOut_le_n {n nOut : ℕ} (hn : 0 < n) (hO : nOut ≤ 2 ^ (Nat.log2 n * 35 / 100)) :
    nOut ≤ n := by
  have h1 : 2 ^ (Nat.log2 n * 35 / 100) ≤ 2 ^ Nat.log2 n :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 := Nat.log2_self_le (n := n) (by omega)
  omega

/-! ## 3. Reading the regions -/

/-- The frame's `nOut` cell lies below `RC`. -/
theorem sr2h2qcgrq_frm {E : Sr2PlanEnv} {nSub : ℕ} {Fr : Sr2hpxFr E nSub} {μ : ℕ → ℤ}
    {RB RC : ℕ} (h : Sr2h2qcLoc (Sr2h2qcFrmAt Fr RB) μ RB RC) :
    ∃ FRM : ℕ, μ RB = (FRM : ℤ) ∧ μ (FRM + 11) = (Fr.F.nOut : ℤ) ∧ FRM + 11 < RC := by
  obtain ⟨FRM, -, e0, -, -, -, -, -, -, -, -, ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    e11, -⟩, -⟩ := sr2h2qc_loc_now h
  refine ⟨FRM, e0, e11, ?_⟩
  by_contra hc
  let μ'' : ℕ → ℤ := fun a => if RB ≤ a ∧ a < RC then μ a else -1
  obtain ⟨FRM', -, f0, -, -, -, -, -, -, -, -, ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    f11, -⟩, -⟩ := h μ'' fun a h1 h2 => by simp [μ'', h1, h2]
  by_cases hR : RB < RC
  · have : μ'' RB = μ RB := by simp [μ'', hR]
    rw [this, e0] at f0
    have hF : FRM' = FRM := by exact_mod_cast f0.symm
    subst hF
    have : μ'' (FRM' + 11) = -1 := by simp only [μ'']; rw [if_neg (by omega)]
    rw [this] at f11; omega
  · have : μ'' RB = -1 := by simp only [μ'']; rw [if_neg (by omega)]
    rw [this] at f0; omega

theorem sr2h2qcgrq_cell_lt {v a n S : ℕ} (hv : v < n) (ha : a < S) : v * S + a < n * S := by
  have := Nat.mul_le_mul_right S hv
  rw [Nat.succ_mul] at this; omega

/-! ## 4. The pass -/

set_option maxHeartbeats 4000000 in
/-- **Pass Q, the query sort.** -/
theorem sr2h2qcgr_Q_done : stub_pi% @sr2h2qcgr_Q.stmt := by
  intro M hM
  obtain ⟨N1, hN1⟩ := sr2h2qc_nOut_done M hM
  refine ⟨sr2h2qcgrqCode, 0, N1, 100000, 0, 27 / 10, sr2h2qcgrqNeed, sr2h2qcgrqExt,
    sr2h2qcgrq_need_poly, sr2h2qcgrq_ext_poly, by norm_num, le_rfl, ?_⟩
  intro Prog o hAt planNeed E hOk d nPools POOL_IN BASE p μ0 hpre hBASE
  intro μ TF RA RB RC RD RE RF R1 R2 A φ Fr ξ Tb hctx h1 h12 hPloc hnd
  have p0 : Prog[o + 0]? = some (sr2h2qcgrqBody (o + 1) (o + 2) (o + 3) (o + 4)) := by
    simpa [sr2h2qcgrqCode] using hAt 0 (by simp [sr2h2qcgrqCode])
  have p1 : Prog[o + 1]? = some srDivModTabBody := by
    simpa [sr2h2qcgrqCode] using hAt 1 (by simp [sr2h2qcgrqCode])
  have p2 : Prog[o + 2]? = some sr2lbKeyQ := by
    simpa [sr2h2qcgrqCode] using hAt 2 (by simp [sr2h2qcgrqCode])
  have p3 : Prog[o + 3]? = some countSortBody := by
    simpa [sr2h2qcgrqCode] using hAt 3 (by simp [sr2h2qcgrqCode])
  have p4 : Prog[o + 4]? = some sr2lbGather := by
    simpa [sr2h2qcgrqCode] using hAt 4 (by simp [sr2h2qcgrqCode])
  set G := sr2h2qcgrG M A φ Fr ξ with hG
  have eGS : G.nSub = A.nSub := rfl
  have eGO : G.nOuter = Fr.F.nOut := rfl
  -- limits
  have hw := hnd.word
  have hc := hnd.cells
  have hsw := hnd.space
  have hdp := hnd.depth
  simp only [sr2h2qcgrqNeed, sr2h2qcgrqExt, List.getD_cons_zero] at hw hc hdp
  -- the context
  have hA := hctx.1.1.1.1.1
  have hAOK := hA.2.1
  have hBlo := hA.2.2.1
  have o1 := hctx.1.1.1.1.2.1
  have o2 := hctx.1.1.1.2.1
  have o3 := hctx.1.1.2.1
  have o4 := hctx.1.2.1
  have o5 := hctx.2.1
  have hn := A.hn
  have hlay := hOk.hcsrLay
  have hl7 := hOk.hl7
  have hl6 := hOk.hl6
  have hl5 := hOk.hl5
  have hl4 := hOk.hl4
  have hl3 := hOk.hl3
  have hl2 := hOk.hl2
  have hl1 := hOk.hl1
  have hRn := hOk.hRn
  have hR1 := hOk.hR1
  have hTB : E.ctx.TALLY_CTX + 32 ≤ BASE := by omega
  have hstat : ∀ a, a < E.ctx.TALLY_CTX + 32 → μ a = E.μ2 a := fun a ha => by
    rw [hA.1 a (by omega)]; exact hpre.2.2.2.1 a ((hOk.hstat a).2 ha)
  obtain ⟨c0, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, c20, -⟩ := hOk.hctx
  have eR : μ E.ctx.TALLY_CTX = (E.R : ℤ) := by
    rw [hstat _ (by omega)]; simpa using c0
  have eK : μ (E.ctx.TALLY_CTX + 20) = (E.READ_BLK : ℤ) := by rw [hstat _ (by omega)]; exact c20
  obtain ⟨SUB, SRK, ORIG, s0, -⟩ := sr2h2qc_loc_now hA.2.2.2
  obtain ⟨FRM, f0, f11, f11lt⟩ := sr2h2qcgrq_frm hctx.1.1.1.2.2.2.2
  have hPts := sr2h2qc_loc_now hPloc
  have hS : 0 < G.nSub := Nat.lt_of_le_of_lt (Nat.zero_le _) (A.sub ⟨0, A.hn⟩).isLt
  have hRS : E.R * G.nSub ≤ E.x.n * E.x.n * (64 * E.x.n) :=
    Nat.mul_le_mul hRn (sr2h2qcgr_nSub_le hAOK)
  have hSN : G.nSub ≤ E.R * G.nSub := Nat.le_mul_of_pos_left _ (by omega)
  have hO := hN1 N1 planNeed E le_rfl hOk nPools (A.sel M φ { Fr with ξ := ξ }) A.orig
    (hctx.1.1.1.2.2.1 ξ)
  have hOn : G.nOuter ≤ E.x.n := sr2h2qcgrq_nOut_le_n hn hO
  have hT := sr2h2qcgrq_time_le hRn hAOK.hnSub hO
  have e3 : E.x.n ^ 3 = E.x.n * E.x.n * E.x.n := by ring
  have hRS7 : 7 * (E.R * G.nSub) ≤ 448 * E.x.n ^ 3 := by
    rw [e3]; have : E.x.n * E.x.n * (64 * E.x.n) = 64 * (E.x.n * E.x.n * E.x.n) := by ring
    omega
  let rb : ℕ → ℕ := fun r => if h : r < E.R then (E.readBlk ⟨r, h⟩).val else 0
  have hdiv : ∀ x < E.R * G.nSub, x / G.nSub < E.R ∧ x % G.nSub < G.nSub := fun x hx =>
    ⟨(Nat.div_lt_iff_lt_mul hS).2 hx, Nat.mod_lt _ hS⟩
  have hrbv : ∀ x (hx : x < E.R * G.nSub),
      rb (x / G.nSub) = (E.readBlk ⟨x / G.nSub, (hdiv x hx).1⟩).val := fun x hx => by
    simp only [rb, dif_pos (hdiv x hx).1]
  have hrb : ∀ r < E.R, μ (E.READ_BLK + r) = (rb r : ℤ) := fun r hr => by
    rw [hstat _ (by omega)]; simp only [rb, dif_pos hr]; exact (hOk.hreads ⟨r, hr⟩).1
  have hkf : ∀ x < E.R * G.nSub, μ (RF + rb (x / G.nSub) * G.nSub + x % G.nSub) =
      (sr2h2qcgrqKf G x : ℤ) ∧ sr2h2qcgrqKf G x < G.nOuter := by
    intro x hx
    refine ⟨?_, sr2h2qcgrq_kf_lt G x hx⟩
    rw [hrbv x hx]
    have := (hPts (E.readBlk ⟨x / G.nSub, (hdiv x hx).1⟩) ⟨x % G.nSub, (hdiv x hx).2⟩).1
    unfold sr2h2qcgrqKf; rw [dif_pos (hdiv x hx)]; exact this
  have l6 : ∀ x < E.R * G.nSub, RF + rb (x / G.nSub) * G.nSub + x % G.nSub < R2 := by
    intro x hx
    rw [hrbv x hx]
    have := sr2h2qcgrq_cell_lt (E.readBlk ⟨x / G.nSub, (hdiv x hx).1⟩).isLt (hdiv x hx).2
    have : E.x.n * G.nSub ≤ 3 * (E.x.n * A.nSub) := by rw [eGS]; omega
    omega
  have hfr : sr2h2qcArgs E nPools POOL_IN BASE [RA, RB, RC, RD, RE, RF, R1, R2] =
      [(E.ctx.TALLY_CTX : ℤ), nPools, POOL_IN, BASE, RA, RB, RC, RD, RE, RF, R1, R2] := by
    simp [sr2h2qcArgs]
  refine Meets.of_body p0 ?_
  rw [hfr]
  refine (sr2h2qcgrq_body_ends (lim := E.lim) (d := d + 3) p1 p2 p3 p4 (by omega) hsw
    (by omega) (TC := E.ctx.TALLY_CTX) (BASE := BASE) (RB := RB) (RF := RF) (R2 := R2)
    (R := E.R) (nSub := G.nSub) (nOut := G.nOuter) (FRM := FRM) (RBK := E.READ_BLK)
    (N := E.R * G.nSub) rb (sr2h2qcgrqKf G) rfl eR s0 f0 f11 eK hrb hkf hS hSN (by omega)
    (by omega) (by omega) (by omega) (by omega) l6 (by omega) hT).mono le_rfl ?_
  have hext : R2 + G.nOuter + 1 + 7 * (E.R * G.nSub) ≤
      R2 + sr2h2qcgrqExt [E.x.n, E.x.q, E.x.K] := by
    show _ ≤ R2 + (E.x.n + 1 + 448 * E.x.n ^ 3)
    have a1 := hOn
    have a2 := hRS7
    generalize E.x.n ^ 3 = c at *
    omega
  rintro σ ⟨h0, hk, hst, hq⟩
  refine ⟨R2 + G.nOuter + 1 + 7 * (E.R * G.nSub), ⟨h0, by omega, hext, hk⟩,
    by show R2 + G.nOuter + 1 + 2 * (E.R * G.nSub) ≤ _; omega,
    fun μ'' hag => ⟨fun b hb => ?_, fun b q => ?_⟩⟩
  · rw [hag _ (by omega) (by omega), hst b hb, sr2h2qcgrq_qs G b hb]
  · obtain ⟨hx, hkx, hcq, e1, e2⟩ := sr2h2qcgrq_get G b q
    have hpos : sortPos (sr2h2qcgrqKf G) (E.R * G.nSub)
        (((G.qList b).get q).1.val * G.nSub + ((G.qList b).get q).2.val) =
        sr2h2qcgrQs G b.val + q.val := by
      unfold sortPos; rw [hkx, hcq, sr2h2qcgrq_qs G b b.isLt.le]
    have hlt := sortPos_lt (sr2h2qcgrqKf G) hx
    rw [hpos] at hlt
    constructor
    · rw [hag _ (by omega) (by omega), show R2 + G.nOuter + 1 + sr2h2qcgrQs G b.val + q.val =
        R2 + G.nOuter + 1 + sortPos (sr2h2qcgrqKf G) (E.R * G.nSub)
          (((G.qList b).get q).1.val * G.nSub + ((G.qList b).get q).2.val) by omega,
        (hq _ hx).1, ← e1]
    · rw [hag _ (by omega) (by omega), show R2 + G.nOuter + 1 + E.R * G.nSub +
        sr2h2qcgrQs G b.val + q.val = R2 + G.nOuter + 1 + E.R * G.nSub +
        sortPos (sr2h2qcgrqKf G) (E.R * G.nSub)
          (((G.qList b).get q).1.val * G.nSub + ((G.qList b).get q).2.val) by omega,
        (hq _ hx).2, ← e2]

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
# Hub planner core, stage G RAM, pass W: blocks of sets and stores (`ModSr2Hub2PlanQCoreGRWA`)

Prefix `sr2h2qcgrw`.
* `sr2h2qcgrwSets x es`: `x_{x+i} := es[i]`; each expression may read only locals outside the
  window `[A, B)` that the block writes (`sr2h2qcgrw_sets_ends`).
* `sr2h2qcgrwSts D j es`: `M[x_D + j + i] := es[i]`; each expression's value does not depend on
  the memory (`sr2h2qcgrw_sts_ends`).
* `sr2h2qcgrwPow y b t c`: `x_y := x_b ^ x_t` (counter `c`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Sets -/

/-- `x_{x+i} := es[i]` in order. -/
def sr2h2qcgrwSets : ℕ → List Expr → Stmt
  | _, [] => .skip
  | x, e :: es => .set x e ;; sr2h2qcgrwSets (x + 1) es

/-- The steps of a block. -/
def sr2h2qcgrwCost (es : List Expr) : ℕ := (es.map fun e => e.cost + 4).sum

theorem sr2h2qcgrw_sets_ends {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ} {A B : ℕ}
    {loc0 : ℕ → ℤ} :
    ∀ (es : List Expr) (ws : List ℤ) (x : ℕ) (loc : ℕ → ℤ) (T : ℕ), (hl : es.length = ws.length) →
    A ≤ x → x + es.length ≤ B → (∀ y, y < A ∨ B ≤ y → loc y = loc0 y) →
    (∀ i (hi : i < es.length) (loc' : ℕ → ℤ), (∀ y, y < A ∨ B ≤ y → loc' y = loc0 y) →
      SrGives lim ⟨loc', μ⟩ es[i] (ws[i]'(by omega))) →
    sr2h2qcgrwCost es ≤ T →
    Ends lim P d (sr2h2qcgrwSets x es) ⟨loc, μ⟩ T fun σ =>
      σ.mem = μ ∧ (∀ i (hi : i < ws.length), σ.loc (x + i) = ws[i]) ∧
        ∀ y, y < x ∨ x + es.length ≤ y → σ.loc y = loc y
  | [], ws, x, loc, T, hl, _, _, _, _, _ => by
    refine Ends.skip ⟨rfl, fun i hi => ?_, fun _ _ => rfl⟩
    exact absurd hi (by simp at hl ⊢; omega)
  | e :: es, [], x, loc, T, hl, _, _, _, _, _ => by simp at hl
  | e :: es, w :: ws, x, loc, T, hl, hA, hB, hag, hg, hT => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl hB
    unfold sr2h2qcgrwSets
    have hT' : sr2h2qcgrwCost (e :: es) = e.cost + 4 + sr2h2qcgrwCost es := by
      simp [sr2h2qcgrwCost]
    refine sr_setThen w ?_ (hg 0 (by simp) loc hag) (by omega)
    refine (sr2h2qcgrw_sets_ends es ws (x + 1) _ _ hl (by omega) (by omega) (fun y hy => ?_)
      (fun i hi loc' h' => hg (i + 1) (by simp; omega) loc' h') (by omega)).mono le_rfl ?_
    · rw [Function.update_of_ne (by omega)]; exact hag y hy
    · rintro σ ⟨hm, hv, hy⟩
      refine ⟨hm, fun i hi => ?_, fun y hy' => ?_⟩
      all_goals try simp only [List.length_cons] at *
      · rcases i with _ | i
        · rw [Nat.add_zero, hy x (by omega), Function.update_self]; rfl
        · rw [show x + (i + 1) = x + 1 + i by omega, hv i (by simp at hi; omega)]; rfl
      · rw [hy y (by omega), Function.update_of_ne (by omega)]

/-! ## 2. Stores -/

/-- `M[x_D + j + i] := es[i]` in order. -/
def sr2h2qcgrwSts (D : ℕ) : ℕ → List Expr → Stmt
  | _, [] => .skip
  | j, e :: es => .store (v D +' k j) e ;; sr2h2qcgrwSts D (j + 1) es

theorem sr2h2qcgrw_sts_ends {lim : Limits} {P : Program} {d : ℕ} {loc : ℕ → ℤ} {D Dv : ℕ}
    (hD : loc D = Dv) (hsw : (lim.space : ℤ) ≤ lim.word) :
    ∀ (es : List Expr) (ws : List ℤ) (j : ℕ) (μ : ℕ → ℤ) (T : ℕ), (hl : es.length = ws.length) →
    Dv + j + es.length ≤ lim.space →
    (∀ i (hi : i < es.length) (μ' : ℕ → ℤ), SrGives lim ⟨loc, μ'⟩ es[i] (ws[i]'(by omega))) →
    sr2h2qcgrwCost es ≤ T →
    Ends lim P d (sr2h2qcgrwSts D j es) ⟨loc, μ⟩ T fun σ =>
      σ.loc = loc ∧ (∀ i (hi : i < ws.length), σ.mem (Dv + j + i) = ws[i]) ∧
        ∀ a, a < Dv + j ∨ Dv + j + es.length ≤ a → σ.mem a = μ a
  | [], ws, j, μ, T, hl, _, _, _ => by
    refine Ends.skip ⟨rfl, fun i hi => ?_, fun _ _ => rfl⟩
    exact absurd hi (by simp at hl ⊢; omega)
  | e :: es, [], j, μ, T, hl, _, _, _ => by simp at hl
  | e :: es, w :: ws, j, μ, T, hl, hsp, hg, hT => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl hsp
    unfold sr2h2qcgrwSts
    have hT' : sr2h2qcgrwCost (e :: es) = e.cost + 4 + sr2h2qcgrwCost es := by
      simp [sr2h2qcgrwCost]
    have hj : ((j : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (show j ≤ lim.space by omega)) hsw
    refine sr_storeThen (Dv + j) w ?_ ⟨sr_gv_addN (sr_gv_var hD) (sr_gv_const hj)
      (le_trans (by exact_mod_cast (show Dv + j ≤ lim.space by omega)) hsw), hg 0 (by simp) μ,
      by omega⟩ (by simp only [Expr.cost]; omega)
    refine (sr2h2qcgrw_sts_ends hD hsw es ws (j + 1) _ _ hl (by omega)
      (fun i hi μ' => hg (i + 1) (by simp; omega) μ') (by simp only [Expr.cost]; omega)).mono
      le_rfl ?_
    rintro σ ⟨hl', hv, hy⟩
    refine ⟨hl', fun i hi => ?_, fun a ha => ?_⟩
    all_goals try simp only [List.length_cons] at *
    · rcases i with _ | i
      · rw [hy _ (by omega), Nat.add_zero, Function.update_self]; rfl
      · rw [show Dv + j + (i + 1) = Dv + (j + 1) + i by omega, hv i (by simp at hi; omega)]; rfl
    · rw [hy a (by omega), Function.update_of_ne (by omega)]

/-! ## 3. Powers -/

/-- `x_y := x_b ^ x_t` (counter `c`). -/
def sr2h2qcgrwPow (y b t c : ℕ) : Stmt := .set y (k 1) ;; Stmt.for c (v t) (.set y (v y *' v b))

theorem sr2h2qcgrw_pow_ends {lim : Limits} {P : Program} {d : ℕ} {loc μ : ℕ → ℤ}
    {y b t c a e : ℕ} (hyc : y ≠ c) (hyb : y ≠ b) (hyt : y ≠ t) (hcb : c ≠ b) (hct : c ≠ t)
    (ht : loc t = e) (hb : loc b = a) (ha : 1 ≤ a) (hw : ((a ^ e : ℕ) : ℤ) ≤ lim.word)
    (hwt : (e : ℤ) ≤ lim.word) :
    Ends lim P d (sr2h2qcgrwPow y b t c) ⟨loc, μ⟩ (12 * e + 8) fun σ =>
      σ.loc = Function.update (Function.update loc y ((a ^ e : ℕ) : ℤ)) c (e : ℤ) ∧
        σ.mem = μ := by
  have hw1 : (1 : ℤ) ≤ lim.word := le_trans (by exact_mod_cast Nat.one_le_pow _ _ ha) hw
  unfold sr2h2qcgrwPow
  refine sr_setThen ((1 : ℕ) : ℤ) ?_ (sr_gv_const (c := 1) (by simpa using hw1))
    (by simp only [Expr.cost]; omega)
  refine Ends.for (fun j σ => σ.loc = Function.update (Function.update loc y ((a ^ j : ℕ) : ℤ))
    c (j : ℤ) ∧ σ.mem = μ) e 4 ⟨by simp, rfl⟩ ?_ ?_ ?_ hwt (by simp only [Expr.cost]; omega)
  · rintro j ⟨l, m⟩ hj - ⟨hl, hm⟩
    dsimp only at hl hm ⊢
    subst hl hm
    have hbj : a ^ (j + 1) ≤ a ^ e := Nat.pow_le_pow_right ha hj
    refine sr_set ((a ^ (j + 1) : ℕ) : ℤ) ⟨?_, ?_⟩
      (sr2h2qcgrp_gvEq (sr_gv_mulN (a := a ^ j) (b := a)
        (sr_gv_var (by rw [Function.update_of_ne hyc, Function.update_self]))
        (sr_gv_var (by
          rw [Function.update_of_ne (Ne.symm hcb), Function.update_of_ne (Ne.symm hyb), hb]))
        (by rw [← pow_succ]; exact le_trans (by exact_mod_cast hbj) hw))
        (by rw [pow_succ])) (by simp [Expr.cost])
    · simp [Function.update_apply, Ne.symm hyc]
    · refine ⟨?_, rfl⟩
      dsimp only
      funext z
      simp only [Function.update_apply]
      split_ifs <;> first | rfl | omega
  · rintro ⟨l, m⟩ - ⟨hl, hm⟩
    exact ⟨hl, hm⟩
  · rintro j ⟨l, m⟩ - - ⟨hl, -⟩
    dsimp only at hl ⊢
    refine ⟨trivial, ?_⟩
    simp only [Expr.val, hl, Function.update_apply]
    simp [Ne.symm hct, Ne.symm hyt, ht]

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
# Hub planner core, stage G RAM, pass W: the bin loop (`ModSr2Hub2PlanQCoreGRWB`)

Prefix `sr2h2qcgrw`. For `b < nOut` (counter `100`):

```
x101 := R1 + 4b;  x102 := R2 + b;  x103 := BD + 56b
x50..x98 := the 49 words (sr2h2qcgrwEs);  M[x103 + j] := x(50+j) (j < 49), 0 (49 ≤ j < 56)
```
The words are abstract here (`ws b`); `sr2h2qcgrw_bins_ends` asks that each expression gives its
word in every state that agrees with the loop state outside the word locals `[50, 99)`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Code -/

/-- The 49 word expressions of one bin. -/
def sr2h2qcgrwEs : List Expr :=
  [v 29, v 30, v 42, v 43, v 42, v 28, M (v 101 +' k 3), v 21, v 22, v 23, v 24, v 25, v 26, v 33,
    M (v 3 +' k 6), v 49, M (v 13 +' k 6), v 49 +' v 41, M (v 101 +' k 1), M (v 101),
    M (v 13 +' k 7), M (v 101 +' k 2), v 47 +' v 100 *' v 30, M (v 0 +' k 19), M (v 13 +' k 8),
    v 31, v 31 +' v 29, v 31 +' v 29 +' v 29, v 31 +' v 29 +' v 29 +' v 30, v 32, v 34, v 36,
    v 15, v 16, v 17, v 18, v 19, v 20, v 14, M (v 5 +' k 2), v 37, v 39, v 39,
    M (v 102 +' k 1) -' M (v 102), v 44 +' M (v 102), v 45 +' M (v 102), M (v 0 +' k 20),
    M (v 0 +' k 21), M (v 0 +' k 22)]

theorem sr2h2qcgrw_es_len : sr2h2qcgrwEs.length = 49 := rfl

/-- The 56 stored expressions. -/
def sr2h2qcgrwSt : List Expr := (List.range 49).map (fun i => v (50 + i)) ++ List.replicate 7 (k 0)

theorem sr2h2qcgrw_st_len : sr2h2qcgrwSt.length = 56 := by simp [sr2h2qcgrwSt]

theorem sr2h2qcgrw_es_cost : sr2h2qcgrwCost sr2h2qcgrwEs ≤ 500 := by decide

theorem sr2h2qcgrw_st_cost : sr2h2qcgrwCost sr2h2qcgrwSt = 280 := by decide

/-- One bin. -/
def sr2h2qcgrwBin : Stmt :=
  .set 101 (v 10 +' k 4 *' v 100) ;; .set 102 (v 11 +' v 100) ;; .set 103 (v 48 +' k 56 *' v 100) ;;
  sr2h2qcgrwSets 50 sr2h2qcgrwEs ;; sr2h2qcgrwSts 103 0 sr2h2qcgrwSt

/-- All bins. -/
def sr2h2qcgrwBins : Stmt := Stmt.for 100 (v 40) sr2h2qcgrwBin

/-! ## 2. The padded words -/

theorem sr2h2qcgrw_pad_get (l : List ℤ) (hl : l.length = 49) (i : ℕ)
    (hi : i < (l ++ List.replicate 7 (0 : ℤ)).length) :
    (l ++ List.replicate 7 (0 : ℤ))[i] = l.getD i 0 := by
  by_cases h : i < 49
  · rw [List.getElem_append_left (by omega), List.getD_eq_getElem _ _ (by omega)]
  · rw [List.getElem_append_right (by omega), List.getElem_replicate,
      List.getD_eq_default _ _ (by omega)]

/-! ## 3. The loop -/

/-- The memory after the first `b` bins. -/
def Sr2h2qcgrwMem (μ0 : ℕ → ℤ) (BD : ℕ) (ws : ℕ → List ℤ) (b : ℕ) (μ : ℕ → ℤ) : Prop :=
  (∀ b' < b, ∀ j < 56, μ (BD + b' * 56 + j) = (ws b').getD j 0) ∧
  ∀ a, a < BD ∨ BD + 56 * b ≤ a → μ a = μ0 a

/-- The locals the loop keeps. -/
def sr2h2qcgrwKeep (y : ℕ) : Prop := (y < 50 ∨ 99 ≤ y) ∧ y ≠ 100 ∧ y ≠ 101 ∧ y ≠ 102 ∧ y ≠ 103

theorem sr2h2qcgrw_bins_ends {lim : Limits} {P : Program} {d : ℕ} {loc μ : ℕ → ℤ}
    {R1 R2 BD nOut : ℕ} {ws : ℕ → List ℤ}
    (h10 : loc 10 = R1) (h11 : loc 11 = R2) (h48 : loc 48 = BD) (h40 : loc 40 = nOut)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hsp : BD + 56 * nOut ≤ lim.space)
    (hsp1 : R1 + 4 * nOut ≤ lim.space) (hsp2 : R2 + nOut ≤ lim.space)
    (hlen : ∀ b, (ws b).length = 49)
    (hG : ∀ b < nOut, ∀ (loc' μ' : ℕ → ℤ), (∀ y, sr2h2qcgrwKeep y → loc' y = loc y) →
      loc' 100 = b → loc' 101 = ((R1 + 4 * b : ℕ) : ℤ) → loc' 102 = ((R2 + b : ℕ) : ℤ) →
      (∀ a, a < BD ∨ BD + 56 * nOut ≤ a → μ' a = μ a) →
      ∀ i (hi : i < 49), SrGives lim ⟨loc', μ'⟩ (sr2h2qcgrwEs[i]'(by rw [sr2h2qcgrw_es_len]; exact hi))
        ((ws b)[i]'(by rw [hlen]; exact hi))) :
    Ends lim P d sr2h2qcgrwBins ⟨loc, μ⟩ (nOut * 808 + 6) fun σ =>
      Sr2h2qcgrwMem μ BD ws nOut σ.mem ∧ ∀ y, sr2h2qcgrwKeep y → σ.loc y = loc y := by
  have hnw : (nOut : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (show nOut ≤ lim.space by omega)) hsw
  have hsW : ∀ a : ℕ, a ≤ lim.space → ((a : ℕ) : ℤ) ≤ lim.word :=
    fun a ha => le_trans (by exact_mod_cast ha) hsw
  unfold sr2h2qcgrwBins
  refine Ends.for (fun b σ => (∀ y, sr2h2qcgrwKeep y → σ.loc y = loc y) ∧
      Sr2h2qcgrwMem μ BD ws b σ.mem) nOut 800 ?_ ?_ ?_ ?_ hnw (by simp only [Expr.cost]; omega)
  · refine ⟨fun y hy => ?_, fun b' hb' => absurd hb' (by omega), fun a _ => rfl⟩
    dsimp only
    rw [Function.update_of_ne hy.2.1]
  · rintro b ⟨l, m⟩ hb hc ⟨hly, hmem, hout⟩
    dsimp only at hly hmem hout hc ⊢
    unfold sr2h2qcgrwBin
    refine sr_setThen _ ?_ (sr_gv_addN (a := R1) (b := 4 * b)
      (sr_gv_var (by rw [hly 10 (by unfold sr2h2qcgrwKeep; omega), h10]))
      (sr_gv_mulN (sr_gv_const (hsW 4 (by omega))) (sr_gv_var hc) (hsW _ (by omega)))
      (hsW _ (by omega))) (by simp only [Expr.cost]; omega)
    refine sr_setThen _ ?_ (sr_gv_addN (a := R2) (b := b)
      (sr_gv_var (by rw [Function.update_of_ne (by omega), hly 11 (by unfold sr2h2qcgrwKeep; omega), h11]))
      (sr_gv_var (by rw [Function.update_of_ne (by omega), hc]))
      (hsW _ (by omega))) (by simp only [Expr.cost]; omega)
    refine sr_setThen _ ?_ (sr_gv_addN (a := BD) (b := 56 * b)
      (sr_gv_var (by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        hly 48 (by unfold sr2h2qcgrwKeep; omega), h48]))
      (sr_gv_mulN (sr_gv_const (hsW 56 (by omega)))
        (sr_gv_var (by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hc]))
        (hsW _ (by omega)))
      (hsW _ (by omega))) (by simp only [Expr.cost]; omega)
    have hcost := sr2h2qcgrw_es_cost
    refine sr_next (sr2h2qcgrwCost sr2h2qcgrwEs)
      (sr2h2qcgrw_sets_ends (A := 50) (B := 99) (loc0 := Function.update (Function.update
        (Function.update l 101 ((R1 + 4 * b : ℕ) : ℤ)) 102 ((R2 + b : ℕ) : ℤ)) 103
        ((BD + 56 * b : ℕ) : ℤ)) sr2h2qcgrwEs (ws b) 50 _ _
        (by rw [sr2h2qcgrw_es_len, hlen]) le_rfl (by rw [sr2h2qcgrw_es_len]) (fun _ _ => rfl)
        (fun i hi loc' hag => hG b hb loc' m (fun y hy => ?_) ?_ ?_ ?_ ?_ i
          (by rw [sr2h2qcgrw_es_len] at hi; exact hi)) le_rfl)
      (by simp only [Expr.cost]; omega) ?_
    · rw [hag y (by unfold sr2h2qcgrwKeep at hy; omega), Function.update_of_ne hy.2.2.2.2,
        Function.update_of_ne hy.2.2.2.1, Function.update_of_ne hy.2.2.1, hly y hy]
    · rw [hag 100 (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), hc]
    · rw [hag 101 (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_self]
    · rw [hag 102 (by omega), Function.update_of_ne (by omega), Function.update_self]
    · intro a ha
      rw [hout a (by omega)]
    rintro ⟨l', m'⟩ ⟨hm', hv, hy⟩
    dsimp only at hm' hv hy ⊢
    subst m'
    have h103 : l' 103 = ((BD + 56 * b : ℕ) : ℤ) := by
      rw [hy 103 (by rw [sr2h2qcgrw_es_len]; omega), Function.update_self]
    refine (sr2h2qcgrw_sts_ends (Dv := BD + 56 * b) h103 hsw sr2h2qcgrwSt
      (ws b ++ List.replicate 7 0) 0 m _ (by simp [sr2h2qcgrw_st_len, hlen])
      (by rw [sr2h2qcgrw_st_len]; omega) (fun i hi μ' => ?_) (by rw [sr2h2qcgrw_st_cost])).mono
      (by simp only [Expr.cost]; omega) ?_
    · rw [sr2h2qcgrw_st_len] at hi
      by_cases h49 : i < 49
      · have e1 : sr2h2qcgrwSt[i]'(by rw [sr2h2qcgrw_st_len]; exact hi) = v (50 + i) := by
          unfold sr2h2qcgrwSt
          rw [List.getElem_append_left (by simp; omega)]
          simp
        rw [e1]
        refine sr_gv_var ?_
        rw [hv i (by rw [hlen]; exact h49)]
        rw [List.getElem_append_left (by rw [hlen]; exact h49)]
      · have e1 : sr2h2qcgrwSt[i]'(by rw [sr2h2qcgrw_st_len]; exact hi) = k 0 := by
          unfold sr2h2qcgrwSt
          rw [List.getElem_append_right (by simp; omega)]
          simp only [List.getElem_replicate]
        rw [e1, List.getElem_append_right (by rw [hlen]; omega), List.getElem_replicate]
        exact sr_gv_const (by simpa using le_trans (Int.natCast_nonneg _) hsw)
    rintro ⟨l'', m''⟩ ⟨hl'', hv', hy'⟩
    dsimp only at hl'' hv' hy' ⊢
    subst l''
    refine ⟨?_, fun y hy0 => ?_, fun b' hb' j hj => ?_, fun a ha => ?_⟩
    · rw [hy 100 (by rw [sr2h2qcgrw_es_len]; omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega), hc]
    · rw [Function.update_of_ne hy0.2.1, hy y (by unfold sr2h2qcgrwKeep at hy0; rw [sr2h2qcgrw_es_len]; omega),
        Function.update_of_ne hy0.2.2.2.2, Function.update_of_ne hy0.2.2.2.1,
        Function.update_of_ne hy0.2.2.1, hly y hy0]
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hb' with hb' | rfl
      · rw [hy' _ (by rw [sr2h2qcgrw_st_len]; omega), hmem b' hb' j hj]
      · have := hv' j (by simp [hlen]; omega)
        rw [sr2h2qcgrw_pad_get _ (hlen _)] at this
        rw [show BD + b' * 56 + j = BD + 56 * b' + 0 + j by ring, this]
    · rw [hy' _ (by rw [sr2h2qcgrw_st_len]; omega), hout a (by omega)]
  · rintro ⟨l, m⟩ - ⟨hly, hm⟩
    exact ⟨hm, hly⟩
  · rintro b ⟨l, m⟩ - - ⟨hly, -⟩
    have := hly 40 (by unfold sr2h2qcgrwKeep; omega)
    dsimp only at this
    exact ⟨trivial, by simp [Expr.val, this, h40]⟩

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
# Hub planner core, stage G RAM, pass W: the 49 words of a bin (`ModSr2Hub2PlanQCoreGRWC`)

Prefix `sr2h2qcgrw`. `sr2h2qcgrw_es_gives`: in a state whose locals hold the scalars of the
pre-loop (ModSr2Hub2PlanQCoreGRWD) and the bin's addresses, and whose memory holds the header
words, each expression of `sr2h2qcgrwEs` gives the matching word of `sr2h2qcgrWords`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2qcgrw_es_gives {lim : Limits} {loc μ : ℕ → ℤ} {E : Sr2PlanEnv} {nSub : ℕ}
    (Fr : Sr2hpxFr E nSub)
    {TC BASE RB RF R1 R2 R3 FRM DEC b SUB ROW MID PHI LO LV DN nD qs0 qs1 : ℕ}
    (hl0 : loc 0 = TC) (hl3 : loc 3 = BASE) (hl5 : loc 5 = RB) (hl13 : loc 13 = FRM)
    (hl14 : loc 14 = Fr.F.t)
    (hl15 : loc 15 = Fr.F.dims.BC) (hl16 : loc 16 = Fr.F.dims.AB) (hl17 : loc 17 = Fr.F.dims.AC)
    (hl18 : loc 18 = Fr.F.dims.ACU) (hl19 : loc 19 = Fr.F.dims.ABU) (hl20 : loc 20 = Fr.F.dims.CU)
    (hl21 : loc 21 = ((Fr.F.dims.BC ^ Fr.F.t : ℕ) : ℤ))
    (hl22 : loc 22 = ((Fr.F.dims.AB ^ Fr.F.t : ℕ) : ℤ))
    (hl23 : loc 23 = ((Fr.F.dims.AC ^ Fr.F.t : ℕ) : ℤ))
    (hl24 : loc 24 = ((Fr.F.dims.ACU ^ Fr.F.t : ℕ) : ℤ))
    (hl25 : loc 25 = ((Fr.F.dims.ABU ^ Fr.F.t : ℕ) : ℤ))
    (hl26 : loc 26 = ((Fr.F.dims.CU ^ Fr.F.t : ℕ) : ℤ))
    (hl28 : loc 28 = ((2 ^ E.w : ℕ) : ℤ)) (hl29 : loc 29 = Fr.F.nRow) (hl30 : loc 30 = Fr.F.nMid)
    (hl31 : loc 31 = ((R3 + 3 : ℕ) : ℤ)) (hl32 : loc 32 = (sr2h2qcgrPO Fr (R3 + 3) : ℤ))
    (hl33 : loc 33 = ((Fr.F.dims.ACU * Fr.F.dims.ABU * Fr.F.dims.CU : ℕ) : ℤ))
    (hl34 : loc 34 = (sr2h2qcgrXO Fr (R3 + 3) : ℤ)) (hl36 : loc 36 = (sr2h2qcgrYO Fr (R3 + 3) : ℤ))
    (hl37 : loc 37 = (sr2h2qcgrZO Fr (R3 + 3) : ℤ)) (hl39 : loc 39 = (sr2h2qcgrIp Fr (R3 + 3) : ℤ))
    (hl41 : loc 41 = ((E.x.n * nSub : ℕ) : ℤ)) (hl42 : loc 42 = E.x.n) (hl43 : loc 43 = nSub)
    (hl44 : loc 44 = ((R2 + Fr.F.nOut + 1 : ℕ) : ℤ))
    (hl45 : loc 45 = ((R2 + Fr.F.nOut + 1 + E.R * nSub : ℕ) : ℤ)) (hl47 : loc 47 = DEC)
    (hl49 : loc 49 = ((RF + E.x.n * nSub : ℕ) : ℤ)) (hl100 : loc 100 = b)
    (hl101 : loc 101 = ((R1 + 4 * b : ℕ) : ℤ)) (hl102 : loc 102 = ((R2 + b : ℕ) : ℤ))
    (hm6 : μ (R1 + 4 * b + 3) = nD) (hmSUB : μ (BASE + 6) = SUB) (hmROW : μ (FRM + 6) = ROW)
    (hmLV : μ (R1 + 4 * b + 1) = LV) (hmLO : μ (R1 + 4 * b) = LO) (hmMID : μ (FRM + 7) = MID)
    (hmDN : μ (R1 + 4 * b + 2) = DN) (hmTM : μ (TC + 19) = E.T_MASKED)
    (hmPHI : μ (FRM + 8) = PHI) (hmBd : μ (RB + 2) = Fr.Bd) (hmq1 : μ (R2 + b + 1) = qs1)
    (hmq0 : μ (R2 + b) = qs0) (hmR0 : μ (TC + 20) = E.READ_BLK) (hmR1 : μ (TC + 21) = E.READ_I)
    (hmR2 : μ (TC + 22) = E.READ_D)
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (hS : R1 + 4 * b + 3 < lim.space ∧ BASE + 6 < lim.space ∧ FRM + 8 < lim.space ∧
      TC + 22 < lim.space ∧ RB + 2 < lim.space ∧ R2 + b + 1 < lim.space)
    (hV : RF + E.x.n * nSub + E.x.n * nSub ≤ lim.space ∧ DEC + b * Fr.F.nMid ≤ lim.space ∧
      R3 + 3 + Fr.F.nRow + Fr.F.nRow + Fr.F.nMid ≤ lim.space ∧ qs0 ≤ qs1 ∧ qs1 ≤ lim.space ∧
      R2 + Fr.F.nOut + 1 + E.R * nSub + qs0 ≤ lim.space) :
    List.Forall₂ (SrGives lim ⟨loc, μ⟩) sr2h2qcgrwEs
      (sr2h2qcgrWords Fr SUB ROW MID PHI DEC RF LO LV DN nD R2 qs0 (qs1 - qs0) (R3 + 3) b) := by
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hS
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := hV
  have hsW : ∀ a : ℕ, a ≤ lim.space → ((a : ℕ) : ℤ) ≤ lim.word :=
    fun a ha => le_trans (by exact_mod_cast ha) hsw
  have hld : ∀ {i a c : ℕ} {w : ℤ}, loc i = a → a + c < lim.space → μ (a + c) = w →
      SrGives lim ⟨loc, μ⟩ (M (v i +' k c)) w := fun hi hsp hm => sr2h2qcgrp_ld hi hsp hsw hm
  have hv : ∀ {i : ℕ} {w w' : ℤ}, loc i = w → w = w' → SrGives lim ⟨loc, μ⟩ (v i) w' :=
    fun hi he => sr_gv_var (hi.trans he)
  have e101 : loc 101 = ((R1 + 4 * b : ℕ) : ℤ) := hl101
  unfold sr2h2qcgrwEs sr2h2qcgrWords
  refine .cons (hv hl29 rfl) (.cons (hv hl30 rfl) (.cons (hv hl42 rfl) (.cons (hv hl43 rfl)
    (.cons (hv hl42 rfl) (.cons (hv hl28 (by push_cast; rfl)) (.cons (hld e101 (by omega) hm6)
    (.cons (hv hl21 (by push_cast; rfl)) (.cons (hv hl22 (by push_cast; rfl))
    (.cons (hv hl23 (by push_cast; rfl)) (.cons (hv hl24 (by push_cast; rfl))
    (.cons (hv hl25 (by push_cast; rfl)) (.cons (hv hl26 (by push_cast; rfl))
    (.cons (hv hl33 (by push_cast; rfl)) (.cons (hld hl3 s2 hmSUB)
    (.cons (hv hl49 (by push_cast; rfl)) (.cons (hld hl13 (by omega) hmROW) ?_))))))))))))))))
  refine .cons (sr2h2qcgrp_gvEq (sr_gv_addN (sr_gv_var hl49) (sr_gv_var hl41) (hsW _ (by omega)))
    (by push_cast; ring)) ?_
  refine .cons (hld e101 (by omega) hmLV) (.cons (sr2h2qcgrp_ld0 e101 (by omega) hmLO)
    (.cons (hld hl13 (by omega) hmMID) (.cons (hld e101 (by omega) hmDN) ?_)))
  refine .cons (sr2h2qcgrp_gvEq (sr_gv_addN (sr_gv_var hl47) (sr_gv_mulN (a := b) (b := Fr.F.nMid)
    (sr_gv_var hl100) (sr_gv_var hl30) (hsW _ (by omega))) (hsW _ v2)) (by push_cast; ring)) ?_
  refine .cons (hld hl0 (by omega) hmTM) (.cons (hld hl13 (by omega) hmPHI)
    (.cons (hv hl31 (by push_cast; rfl)) ?_))
  refine .cons (sr2h2qcgrp_gvEq (sr_gv_addN (sr_gv_var hl31) (sr_gv_var hl29) (hsW _ (by omega)))
    (by push_cast; ring)) ?_
  refine .cons (sr2h2qcgrp_gvEq (sr_gv_addN (sr_gv_addN (sr_gv_var hl31) (sr_gv_var hl29)
    (hsW _ (by omega))) (sr_gv_var hl29) (hsW _ (by omega))) (by push_cast; ring)) ?_
  refine .cons (sr2h2qcgrp_gvEq (sr_gv_addN (sr_gv_addN (sr_gv_addN (sr_gv_var hl31)
    (sr_gv_var hl29) (hsW _ (by omega))) (sr_gv_var hl29) (hsW _ (by omega))) (sr_gv_var hl30)
    (hsW _ (by omega))) (by push_cast; ring)) ?_
  refine .cons (hv hl32 rfl) (.cons (hv hl34 rfl) (.cons (hv hl36 rfl) (.cons (hv hl15 rfl)
    (.cons (hv hl16 rfl) (.cons (hv hl17 rfl) (.cons (hv hl18 rfl) (.cons (hv hl19 rfl)
    (.cons (hv hl20 rfl) (.cons (hv hl14 rfl) (.cons (hld hl5 s5 hmBd) (.cons (hv hl37 rfl)
    (.cons (hv hl39 rfl) (.cons (hv hl39 rfl) ?_)))))))))))))
  refine .cons (sr2h2qcgrp_gvEq (sr_gv_subN (hld hl102 (by omega) hmq1)
    (sr2h2qcgrp_ld0 hl102 (by omega) hmq0) v4 (hsW _ (by omega))) rfl) ?_
  refine .cons (sr2h2qcgrp_gvEq (sr_gv_addN (sr_gv_var hl44) (sr2h2qcgrp_ld0 hl102 (by omega) hmq0)
    (hsW _ (by omega))) (by push_cast; ring)) ?_
  refine .cons (sr2h2qcgrp_gvEq (sr_gv_addN (sr_gv_var hl45) (sr2h2qcgrp_ld0 hl102 (by omega) hmq0)
    (hsW _ v6)) (by push_cast; ring)) ?_
  exact .cons (hld hl0 (by omega) hmR0) (.cons (hld hl0 (by omega) hmR1)
    (.cons (hld hl0 (by omega) hmR2) .nil))

end APSPResearch.Modular.SharedRows

end
end

section


@[expose] public section


/-!
# Hub planner core, stage G RAM, pass W: the scalars before the bin loop (`ModSr2Hub2PlanQCoreGRWD`)

Prefix `sr2h2qcgrw`. Args `[TC, nPools, POOL_IN, BASE, RA, RB, RC, RD, RE, RF, R1, R2, R3]`.

```
x13 := FRM = M[RB];  x14 := t = M[FRM+1];  x15..x20 := BC, AB, AC, ACU, ABU, CU = M[RB+3..RB+8]
x21..x26 := their t-th powers (counter 27)                                   -- sr2h2qcgrwPre1
x28 := 2^w = M[TC+8];  x29 := nRow = M[FRM+3];  x30 := nMid = M[FRM+4];  x31 := AX = R3 + 3
x32 := PO;  x33 := ACU·ABU·CU;  x34 := XO;  x35 := 2·2^w;  x36 := YO;  x37 := ZO
x38 := 4·2^w − 1;  x39 := ipFr                                                -- sr2h2qcgrwPre2
x40 := nOut = M[FRM+11];  x42 := n = M[TC+7];  x43 := nSub = M[BASE+5];  x41 := n·nSub
x46 := R = M[TC];  x44 := R2 + nOut + 1;  x45 := x44 + R·nSub;  x47 := DEC = M[RB+1]
x48 := BDESC_BASE = M[TC+1];  x49 := RF + n·nSub                              -- sr2h2qcgrwPre3
```
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Code -/

def sr2h2qcgrwPre1 : Stmt :=
  .set 13 (M (v 5)) ;; .set 14 (M (v 13 +' k 1)) ;;
  .set 15 (M (v 5 +' k 3)) ;; .set 16 (M (v 5 +' k 4)) ;; .set 17 (M (v 5 +' k 5)) ;;
  .set 18 (M (v 5 +' k 6)) ;; .set 19 (M (v 5 +' k 7)) ;; .set 20 (M (v 5 +' k 8)) ;;
  sr2h2qcgrwPow 21 15 14 27 ;; sr2h2qcgrwPow 22 16 14 27 ;; sr2h2qcgrwPow 23 17 14 27 ;;
  sr2h2qcgrwPow 24 18 14 27 ;; sr2h2qcgrwPow 25 19 14 27 ;; sr2h2qcgrwPow 26 20 14 27

def sr2h2qcgrwPre2 : Stmt :=
  .set 28 (M (v 0 +' k 8)) ;; .set 29 (M (v 13 +' k 3)) ;; .set 30 (M (v 13 +' k 4)) ;;
  .set 31 (v 12 +' k 3) ;; .set 32 (v 31 +' v 29 +' v 29 +' v 30 +' v 30) ;;
  .set 33 (v 18 *' v 19 *' v 20) ;; .set 34 (v 32 +' v 33) ;; .set 35 (v 28 +' v 28) ;;
  .set 36 (v 34 +' v 22 *' v 23 *' v 24 *' v 25 *' v 35) ;;
  .set 37 (v 36 +' v 21 *' v 22 *' v 25 *' v 35) ;;
  .set 38 (v 35 +' v 35 -' k 1) ;;
  .set 39 (v 37 +' v 21 *' v 23 *' v 24 *' v 26 *' v 38)

def sr2h2qcgrwPre3 : Stmt :=
  .set 40 (M (v 13 +' k 11)) ;; .set 42 (M (v 0 +' k 7)) ;; .set 43 (M (v 3 +' k 5)) ;;
  .set 41 (v 42 *' v 43) ;; .set 46 (M (v 0)) ;; .set 44 (v 11 +' v 40 +' k 1) ;;
  .set 45 (v 44 +' v 46 *' v 43) ;; .set 47 (M (v 5 +' k 1)) ;; .set 48 (M (v 0 +' k 1)) ;;
  .set 49 (v 9 +' v 41)

/-! ## 2. The locals after each block -/

section Locs

variable {E : Sr2PlanEnv} {nSub : ℕ} (Fr : Sr2hpxFr E nSub)

/-- After `Pre1`. -/
def Sr2h2qcgrwL1 (FRM : ℕ) (l : ℕ → ℤ) : Prop :=
  l 13 = FRM ∧ l 14 = Fr.F.t ∧
  l 15 = Fr.F.dims.BC ∧ l 16 = Fr.F.dims.AB ∧ l 17 = Fr.F.dims.AC ∧
  l 18 = Fr.F.dims.ACU ∧ l 19 = Fr.F.dims.ABU ∧ l 20 = Fr.F.dims.CU ∧
  l 21 = ((Fr.F.dims.BC ^ Fr.F.t : ℕ) : ℤ) ∧ l 22 = ((Fr.F.dims.AB ^ Fr.F.t : ℕ) : ℤ) ∧
  l 23 = ((Fr.F.dims.AC ^ Fr.F.t : ℕ) : ℤ) ∧ l 24 = ((Fr.F.dims.ACU ^ Fr.F.t : ℕ) : ℤ) ∧
  l 25 = ((Fr.F.dims.ABU ^ Fr.F.t : ℕ) : ℤ) ∧ l 26 = ((Fr.F.dims.CU ^ Fr.F.t : ℕ) : ℤ)

/-- After `Pre2`. -/
def Sr2h2qcgrwL2 (R3 : ℕ) (l : ℕ → ℤ) : Prop :=
  l 28 = ((2 ^ E.w : ℕ) : ℤ) ∧ l 29 = Fr.F.nRow ∧ l 30 = Fr.F.nMid ∧ l 31 = ((R3 + 3 : ℕ) : ℤ) ∧
  l 32 = (sr2h2qcgrPO Fr (R3 + 3) : ℤ) ∧
  l 33 = ((Fr.F.dims.ACU * Fr.F.dims.ABU * Fr.F.dims.CU : ℕ) : ℤ) ∧
  l 34 = (sr2h2qcgrXO Fr (R3 + 3) : ℤ) ∧ l 36 = (sr2h2qcgrYO Fr (R3 + 3) : ℤ) ∧
  l 37 = (sr2h2qcgrZO Fr (R3 + 3) : ℤ) ∧ l 39 = (sr2h2qcgrIp Fr (R3 + 3) : ℤ)

/-- After `Pre3`. -/
def Sr2h2qcgrwL3 (RF R2 DEC BD : ℕ) (l : ℕ → ℤ) : Prop :=
  l 40 = Fr.F.nOut ∧ l 41 = ((E.x.n * nSub : ℕ) : ℤ) ∧ l 42 = E.x.n ∧ l 43 = nSub ∧
  l 44 = ((R2 + Fr.F.nOut + 1 : ℕ) : ℤ) ∧ l 45 = ((R2 + Fr.F.nOut + 1 + E.R * nSub : ℕ) : ℤ) ∧
  l 47 = DEC ∧ l 48 = BD ∧ l 49 = ((RF + E.x.n * nSub : ℕ) : ℤ)

end Locs

/-! ## 3. Pre1 -/

theorem sr2h2qcgrw_pre1_ends {lim : Limits} {P : Program} {d : ℕ} {loc μ : ℕ → ℤ}
    {E : Sr2PlanEnv} {nSub : ℕ} (Fr : Sr2hpxFr E nSub) {RB FRM : ℕ}
    (h5 : loc 5 = RB) (m0 : μ RB = FRM) (m1 : μ (FRM + 1) = Fr.F.t)
    (m3 : μ (RB + 3) = Fr.F.dims.BC) (m4 : μ (RB + 4) = Fr.F.dims.AB)
    (m5 : μ (RB + 5) = Fr.F.dims.AC) (m6 : μ (RB + 6) = Fr.F.dims.ACU)
    (m7 : μ (RB + 7) = Fr.F.dims.ABU) (m8 : μ (RB + 8) = Fr.F.dims.CU)
    (hsp : RB + 8 < lim.space ∧ FRM + 1 < lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hpos : 0 < Fr.F.dims.BC ∧ 0 < Fr.F.dims.AB ∧ 0 < Fr.F.dims.AC ∧ 0 < Fr.F.dims.ACU ∧
      0 < Fr.F.dims.ABU ∧ 0 < Fr.F.dims.CU)
    (hw : ((Fr.F.dims.BC ^ Fr.F.t : ℕ) : ℤ) ≤ lim.word ∧ ((Fr.F.dims.AB ^ Fr.F.t : ℕ) : ℤ) ≤ lim.word ∧
      ((Fr.F.dims.AC ^ Fr.F.t : ℕ) : ℤ) ≤ lim.word ∧ ((Fr.F.dims.ACU ^ Fr.F.t : ℕ) : ℤ) ≤ lim.word ∧
      ((Fr.F.dims.ABU ^ Fr.F.t : ℕ) : ℤ) ≤ lim.word ∧ ((Fr.F.dims.CU ^ Fr.F.t : ℕ) : ℤ) ≤ lim.word)
    (hwt : (Fr.F.t : ℤ) ≤ lim.word) :
    Ends lim P d sr2h2qcgrwPre1 ⟨loc, μ⟩ (72 * Fr.F.t + 100) fun σ =>
      σ.mem = μ ∧ Sr2h2qcgrwL1 Fr FRM σ.loc ∧ ∀ y, y < 13 ∨ 28 ≤ y → σ.loc y = loc y := by
  obtain ⟨s1, s2⟩ := hsp
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hpos
  obtain ⟨w1, w2, w3, w4, w5, w6⟩ := hw
  unfold sr2h2qcgrwPre1
  refine sr_setThen _ ?_ (sr2h2qcgrp_ld0 (a := RB) h5 (by omega) m0) (by simp only [Expr.cost]; omega)
  refine sr_setThen _ ?_ (sr2h2qcgrp_ld (a := FRM) (c := 1) (by simp) s2 hsw m1)
    (by simp only [Expr.cost]; omega)
  refine sr_setThen _ ?_ (sr2h2qcgrp_ld (a := RB) (c := 3) (by simp [h5]) (by omega) hsw m3)
    (by simp only [Expr.cost]; omega)
  refine sr_setThen _ ?_ (sr2h2qcgrp_ld (a := RB) (c := 4) (by simp [h5]) (by omega) hsw m4)
    (by simp only [Expr.cost]; omega)
  refine sr_setThen _ ?_ (sr2h2qcgrp_ld (a := RB) (c := 5) (by simp [h5]) (by omega) hsw m5)
    (by simp only [Expr.cost]; omega)
  refine sr_setThen _ ?_ (sr2h2qcgrp_ld (a := RB) (c := 6) (by simp [h5]) (by omega) hsw m6)
    (by simp only [Expr.cost]; omega)
  refine sr_setThen _ ?_ (sr2h2qcgrp_ld (a := RB) (c := 7) (by simp [h5]) (by omega) hsw m7)
    (by simp only [Expr.cost]; omega)
  refine sr_setThen _ ?_ (sr2h2qcgrp_ld (a := RB) (c := 8) (by simp [h5]) (by omega) hsw m8)
    (by simp only [Expr.cost]; omega)
  refine sr_next (12 * Fr.F.t + 8) (sr2h2qcgrw_pow_ends (a := Fr.F.dims.BC) (e := Fr.F.t)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by simp) (by simp) p1 w1 hwt)
    (by simp only [Expr.cost]; omega) ?_
  rintro ⟨l, m⟩ ⟨hl, hm⟩; dsimp only at hl hm; subst hl hm
  refine sr_next (12 * Fr.F.t + 8) (sr2h2qcgrw_pow_ends (a := Fr.F.dims.AB) (e := Fr.F.t)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by simp) (by simp) p2 w2 hwt)
    (by simp only [Expr.cost]; omega) ?_
  rintro ⟨l, m⟩ ⟨hl, hm⟩; dsimp only at hl hm; subst hl hm
  refine sr_next (12 * Fr.F.t + 8) (sr2h2qcgrw_pow_ends (a := Fr.F.dims.AC) (e := Fr.F.t)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by simp) (by simp) p3 w3 hwt)
    (by simp only [Expr.cost]; omega) ?_
  rintro ⟨l, m⟩ ⟨hl, hm⟩; dsimp only at hl hm; subst hl hm
  refine sr_next (12 * Fr.F.t + 8) (sr2h2qcgrw_pow_ends (a := Fr.F.dims.ACU) (e := Fr.F.t)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by simp) (by simp) p4 w4 hwt)
    (by simp only [Expr.cost]; omega) ?_
  rintro ⟨l, m⟩ ⟨hl, hm⟩; dsimp only at hl hm; subst hl hm
  refine sr_next (12 * Fr.F.t + 8) (sr2h2qcgrw_pow_ends (a := Fr.F.dims.ABU) (e := Fr.F.t)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by simp) (by simp) p5 w5 hwt)
    (by simp only [Expr.cost]; omega) ?_
  rintro ⟨l, m⟩ ⟨hl, hm⟩; dsimp only at hl hm; subst hl hm
  refine (sr2h2qcgrw_pow_ends (a := Fr.F.dims.CU) (e := Fr.F.t)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by simp) (by simp) p6 w6 hwt).mono
    (by simp only [Expr.cost]; omega) ?_
  rintro ⟨l, m⟩ ⟨hl, hm⟩; dsimp only at hl hm; subst hl hm
  refine ⟨rfl, ?_, fun y hy => ?_⟩
  · unfold Sr2h2qcgrwL1
    simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, and_self]
  · simp (disch := omega) only [Function.update_of_ne]

/-! ## 4. Pre2 -/

/-- Reads a local through a chain of updates. -/
macro "sr2h2qcgrw_lk" : tactic =>
  `(tactic| first
    | assumption
    | rfl
    | (simp only [Function.update_apply, Nat.reduceEqDiff, reduceIte]
       first | assumption | rfl | (push_cast; ring)))

/-- The arithmetic of Pre2: every partial value is at most `ipFr`. -/
theorem sr2h2qcgrw_pre2_ar {AX r m a4 a5 a6 P1 P2 P3 P4 P5 P6 Q S : ℕ}
    (h4 : 1 ≤ a4) (h5 : 1 ≤ a5) (h6 : 1 ≤ a6) (p1 : 1 ≤ P1) (p2 : 1 ≤ P2) (p3 : 1 ≤ P3)
    (p4 : 1 ≤ P4) (p5 : 1 ≤ P5) (p6 : 1 ≤ P6) (hQ : 1 ≤ Q)
    (hI : AX + 2 * r + 2 * m + a4 * a5 * a6 + P2 * P3 * P4 * P5 * (2 * Q) + P1 * P2 * P5 * (2 * Q) +
      P1 * P3 * P4 * P6 * (4 * Q - 1) ≤ S) :
    AX + r + r + m + m ≤ S ∧ a4 * a5 ≤ S ∧ a4 * a5 * a6 ≤ S ∧
    AX + 2 * r + 2 * m + a4 * a5 * a6 ≤ S ∧ 2 * Q + 2 * Q ≤ S ∧
    P2 * P3 ≤ S ∧ P2 * P3 * P4 ≤ S ∧ P2 * P3 * P4 * P5 ≤ S ∧ P2 * P3 * P4 * P5 * (2 * Q) ≤ S ∧
    AX + 2 * r + 2 * m + a4 * a5 * a6 + P2 * P3 * P4 * P5 * (2 * Q) ≤ S ∧
    P1 * P2 ≤ S ∧ P1 * P2 * P5 ≤ S ∧ P1 * P2 * P5 * (2 * Q) ≤ S ∧
    AX + 2 * r + 2 * m + a4 * a5 * a6 + P2 * P3 * P4 * P5 * (2 * Q) + P1 * P2 * P5 * (2 * Q) ≤ S ∧
    P1 * P3 ≤ S ∧ P1 * P3 * P4 ≤ S ∧ P1 * P3 * P4 * P6 ≤ S ∧
    P1 * P3 * P4 * P6 * (4 * Q - 1) ≤ S ∧
    P1 ≤ S ∧ P2 ≤ S ∧ P3 ≤ S ∧ P4 ≤ S ∧ P5 ≤ S ∧ P6 ≤ S := by
  have mo : ∀ x y : ℕ, 1 ≤ y → x ≤ x * y := fun x y hy => Nat.le_mul_of_pos_right x hy
  have mo' : ∀ x y : ℕ, 1 ≤ x → y ≤ x * y := fun x y hx => Nat.le_mul_of_pos_left y hx
  have q1 := mo (P2 * P3 * P4 * P5) (2 * Q) (by omega)
  have q2 := mo (P2 * P3 * P4) P5 p5
  have q3 := mo (P2 * P3) P4 p4
  have q4 := mo P2 P3 p3
  have q5 := mo (P1 * P2 * P5) (2 * Q) (by omega)
  have q6 := mo (P1 * P2) P5 p5
  have q7 := mo P1 P2 p2
  have q8 := mo (P1 * P3 * P4 * P6) (4 * Q - 1) (by omega)
  have q9 := mo (P1 * P3 * P4) P6 p6
  have q10 := mo (P1 * P3) P4 p4
  have q11 := mo P1 P3 p3
  have q12 := mo (a4 * a5) a6 h6
  have q13 := mo a4 a5 h5
  have r1 := mo' (P2 * P3 * P4 * P5) (2 * Q) (le_trans p2 (q4.trans (q3.trans q2)))
  have r2 := mo' (P1 * P3 * P4 * P6) (4 * Q - 1) (le_trans p1 (q11.trans (q10.trans q9)))
  have r3 := mo' (P1 * P3 * P4) P6 (le_trans p1 (q11.trans q10))
  have r4 := mo' (P1 * P2) P5 (le_trans p1 q7)
  have r5 := mo' (P2 * P3) P4 (le_trans p2 q4)
  have r6 := mo' P2 P3 p2
  generalize P2 * P3 * P4 * P5 * (2 * Q) = X1 at *
  generalize P1 * P2 * P5 * (2 * Q) = X2 at *
  generalize P1 * P3 * P4 * P6 * (4 * Q - 1) = X3 at *
  generalize P2 * P3 * P4 * P5 = Y1 at *
  generalize P1 * P2 * P5 = Y2 at *
  generalize P1 * P3 * P4 * P6 = Y3 at *
  generalize P2 * P3 * P4 = Z1 at *
  generalize P1 * P3 * P4 = Z3 at *
  generalize P2 * P3 = W1 at *
  generalize P1 * P2 = W2 at *
  generalize P1 * P3 = W3 at *
  generalize a4 * a5 * a6 = V1 at *
  generalize a4 * a5 = V2 at *
  have s5 : AX + 2 * r + 2 * m + V1 + X1 + X2 ≤ S := le_trans (Nat.le_add_right _ _) hI
  have s4 : AX + 2 * r + 2 * m + V1 + X1 ≤ S := le_trans (Nat.le_add_right _ _) s5
  have s3 : AX + 2 * r + 2 * m + V1 ≤ S := le_trans (Nat.le_add_right _ _) s4
  have hV1 : V1 ≤ S := le_trans (Nat.le_add_left _ _) s3
  have hX1 : X1 ≤ S := le_trans (Nat.le_add_left _ _) s4
  have hX2 : X2 ≤ S := le_trans (Nat.le_add_left _ _) s5
  have hX3 : X3 ≤ S := le_trans (Nat.le_add_left _ _) hI
  have hY1 : Y1 ≤ S := q1.trans hX1
  have hZ1 : Z1 ≤ S := q2.trans hY1
  have hW1 : W1 ≤ S := q3.trans hZ1
  have hY2 : Y2 ≤ S := q5.trans hX2
  have hW2 : W2 ≤ S := q6.trans hY2
  have hY3 : Y3 ≤ S := q8.trans hX3
  have hZ3 : Z3 ≤ S := q9.trans hY3
  have hW3 : W3 ≤ S := q10.trans hZ3
  have e1 : AX + r + r + m + m ≤ S := le_trans (by omega) s3
  have e5 : 2 * Q + 2 * Q ≤ S := by omega
  exact ⟨e1, q12.trans hV1, hV1, s3, e5, hW1, hZ1, hY1, hX1, s4, hW2, hY2, hX2, s5, hW3, hZ3, hY3, hX3,
    q7.trans hW2, q4.trans hW1, r6.trans hW1, r5.trans hZ1, r4.trans hY2, r3.trans hY3⟩

theorem sr2h2qcgrw_pre2_ends {lim : Limits} {P : Program} {d : ℕ} {loc μ : ℕ → ℤ}
    {E : Sr2PlanEnv} {nSub : ℕ} (Fr : Sr2hpxFr E nSub) {TC R3 FRM : ℕ}
    (h0 : loc 0 = TC) (h12 : loc 12 = R3) (hL1 : Sr2h2qcgrwL1 Fr FRM loc)
    (m8 : μ (TC + 8) = ((2 ^ E.w : ℕ) : ℤ)) (m3 : μ (FRM + 3) = Fr.F.nRow)
    (m4 : μ (FRM + 4) = Fr.F.nMid)
    (hsp : TC + 8 < lim.space ∧ FRM + 4 < lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hpos : 0 < Fr.F.dims.BC ∧ 0 < Fr.F.dims.AB ∧ 0 < Fr.F.dims.AC ∧ 0 < Fr.F.dims.ACU ∧
      0 < Fr.F.dims.ABU ∧ 0 < Fr.F.dims.CU)
    (hIp : sr2h2qcgrIp Fr (R3 + 3) ≤ lim.space) :
    Ends lim P d sr2h2qcgrwPre2 ⟨loc, μ⟩ 200 fun σ =>
      σ.mem = μ ∧ Sr2h2qcgrwL2 Fr R3 σ.loc ∧ ∀ y, y < 28 ∨ 40 ≤ y → σ.loc y = loc y := by
  obtain ⟨hl13, hl14, hl15, hl16, hl17, hl18, hl19, hl20, hl21, hl22, hl23, hl24, hl25, hl26⟩ := hL1
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := hpos
  have hW : ∀ x : ℕ, x ≤ lim.space → ((x : ℕ) : ℤ) ≤ lim.word :=
    fun x hx => le_trans (by exact_mod_cast hx) hsw
  have pw : ∀ a : ℕ, 0 < a → 1 ≤ a ^ Fr.F.t := fun a ha => Nat.one_le_pow _ _ ha
  have hI := hIp
  unfold sr2h2qcgrIp sr2h2qcgrZO sr2h2qcgrYO sr2h2qcgrXO sr2h2qcgrPO at hI
  obtain ⟨c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c21, c22, c23, c24,
    -, -, -, -, -, -⟩ := sr2h2qcgrw_pre2_ar d4 d5 d6 (pw _ d1) (pw _ d2) (pw _ d3) (pw _ d4)
    (pw _ d5) (pw _ d6) (Nat.one_le_two_pow) hI
  have hq1 : 1 ≤ 2 ^ E.w := Nat.one_le_two_pow
  unfold sr2h2qcgrwPre2
  refine sr_setThen _ ?_ (sr2h2qcgrp_ld (a := TC) (c := 8) h0 hsp.1 hsw m8)
    (by simp only [Expr.cost]; omega)
  refine sr_setThen _ ?_ (sr2h2qcgrp_ld (a := FRM) (c := 3) (by sr2h2qcgrw_lk) (by omega) hsw m3)
    (by simp only [Expr.cost]; omega)
  refine sr_setThen _ ?_ (sr2h2qcgrp_ld (a := FRM) (c := 4) (by sr2h2qcgrw_lk) hsp.2 hsw m4)
    (by simp only [Expr.cost]; omega)
  refine sr_setThen _ ?_ (sr_gv_addN (a := R3) (b := 3) (sr_gv_var (by sr2h2qcgrw_lk))
    (sr_gv_const (hW 3 (by omega))) (hW _ (by omega))) (by simp only [Expr.cost]; omega)
  refine sr_setThen ((sr2h2qcgrPO Fr (R3 + 3) : ℕ) : ℤ) ?_ (sr2h2qcgrp_gvEq
    (sr_gv_addN (a := R3 + 3 + Fr.F.nRow + Fr.F.nRow + Fr.F.nMid) (b := Fr.F.nMid)
      (sr_gv_addN (a := R3 + 3 + Fr.F.nRow + Fr.F.nRow) (b := Fr.F.nMid)
        (sr_gv_addN (a := R3 + 3 + Fr.F.nRow) (b := Fr.F.nRow)
          (sr_gv_addN (a := R3 + 3) (b := Fr.F.nRow) (sr_gv_var (by sr2h2qcgrw_lk))
            (sr_gv_var (by sr2h2qcgrw_lk)) (hW _ (by omega)))
          (sr_gv_var (by sr2h2qcgrw_lk)) (hW _ (by omega)))
        (sr_gv_var (by sr2h2qcgrw_lk)) (hW _ (by omega)))
      (sr_gv_var (by sr2h2qcgrw_lk)) (hW _ (by omega)))
    (by unfold sr2h2qcgrPO; push_cast; ring)) (by simp only [Expr.cost]; omega)
  refine sr_setThen _ ?_ (sr_gv_mulN (a := Fr.F.dims.ACU * Fr.F.dims.ABU) (b := Fr.F.dims.CU)
    (sr_gv_mulN (a := Fr.F.dims.ACU) (b := Fr.F.dims.ABU) (sr_gv_var (by sr2h2qcgrw_lk))
      (sr_gv_var (by sr2h2qcgrw_lk)) (hW _ (by omega)))
    (sr_gv_var (by sr2h2qcgrw_lk)) (hW _ (by omega))) (by simp only [Expr.cost]; omega)
  refine sr_setThen ((sr2h2qcgrXO Fr (R3 + 3) : ℕ) : ℤ) ?_ (sr_gv_addN
    (sr_gv_var (by sr2h2qcgrw_lk)) (sr_gv_var (by sr2h2qcgrw_lk))
    (hW _ (by unfold sr2h2qcgrPO; omega))) (by simp only [Expr.cost]; omega)
  refine sr_setThen ((2 * 2 ^ E.w : ℕ) : ℤ) ?_ (sr2h2qcgrp_gvEq (sr_gv_addN (a := 2 ^ E.w)
    (b := 2 ^ E.w) (sr_gv_var (by sr2h2qcgrw_lk)) (sr_gv_var (by sr2h2qcgrw_lk)) (hW _ (by omega)))
    (by push_cast; ring)) (by simp only [Expr.cost]; omega)
  refine sr_setThen ((sr2h2qcgrYO Fr (R3 + 3) : ℕ) : ℤ) ?_ (sr_gv_addN
    (sr_gv_var (by sr2h2qcgrw_lk))
    (sr_gv_mulN (sr_gv_mulN (sr_gv_mulN (sr_gv_mulN (sr_gv_var (by sr2h2qcgrw_lk))
      (sr_gv_var (by sr2h2qcgrw_lk)) (hW _ c10)) (sr_gv_var (by sr2h2qcgrw_lk)) (hW _ c11))
      (sr_gv_var (by sr2h2qcgrw_lk)) (hW _ c12)) (sr_gv_var (by sr2h2qcgrw_lk)) (hW _ c13))
    (hW _ (by unfold sr2h2qcgrXO sr2h2qcgrPO; omega))) (by simp only [Expr.cost]; omega)
  refine sr_setThen ((sr2h2qcgrZO Fr (R3 + 3) : ℕ) : ℤ) ?_ (sr_gv_addN
    (sr_gv_var (by sr2h2qcgrw_lk))
    (sr_gv_mulN (sr_gv_mulN (sr_gv_mulN (sr_gv_var (by sr2h2qcgrw_lk))
      (sr_gv_var (by sr2h2qcgrw_lk)) (hW _ c15)) (sr_gv_var (by sr2h2qcgrw_lk)) (hW _ c16))
      (sr_gv_var (by sr2h2qcgrw_lk)) (hW _ c17))
    (hW _ (by unfold sr2h2qcgrYO sr2h2qcgrXO sr2h2qcgrPO; omega))) (by simp only [Expr.cost]; omega)
  refine sr_setThen ((4 * 2 ^ E.w - 1 : ℕ) : ℤ) ?_ (sr2h2qcgrp_gvEq (sr_gv_subN
    (a := 2 * 2 ^ E.w + 2 * 2 ^ E.w) (b := 1)
    (sr_gv_addN (sr_gv_var (by sr2h2qcgrw_lk)) (sr_gv_var (by sr2h2qcgrw_lk)) (hW _ c9))
    (sr_gv_const (hW 1 (by omega))) (by omega) (hW _ (by omega)))
    (by congr 1; omega)) (by simp only [Expr.cost]; omega)
  refine sr_set ((sr2h2qcgrIp Fr (R3 + 3) : ℕ) : ℤ) ?_ (sr_gv_addN
    (sr_gv_var (by sr2h2qcgrw_lk))
    (sr_gv_mulN (sr_gv_mulN (sr_gv_mulN (sr_gv_mulN (sr_gv_var (by sr2h2qcgrw_lk))
      (sr_gv_var (by sr2h2qcgrw_lk)) (hW _ c21)) (sr_gv_var (by sr2h2qcgrw_lk)) (hW _ c22))
      (sr_gv_var (by sr2h2qcgrw_lk)) (hW _ c23)) (sr_gv_var (by sr2h2qcgrw_lk)) (hW _ c24))
    (hW _ hIp)) (by simp only [Expr.cost]; omega)
  refine ⟨rfl, ?_, fun y hy => ?_⟩
  · unfold Sr2h2qcgrwL2
    simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, and_self]
  · simp (disch := omega) only [Function.update_of_ne]

/-! ## 5. Pre3 -/

theorem sr2h2qcgrw_pre3_ends {lim : Limits} {P : Program} {d : ℕ} {loc μ : ℕ → ℤ}
    {E : Sr2PlanEnv} {nSub : ℕ} (Fr : Sr2hpxFr E nSub) {TC BASE RB RF R2 FRM DEC BD : ℕ}
    (h0 : loc 0 = TC) (h3 : loc 3 = BASE) (h5 : loc 5 = RB) (h9 : loc 9 = RF) (h11 : loc 11 = R2)
    (h13 : loc 13 = FRM)
    (m11 : μ (FRM + 11) = Fr.F.nOut) (m7 : μ (TC + 7) = E.x.n) (m5 : μ (BASE + 5) = nSub)
    (m0 : μ TC = E.R) (m1 : μ (RB + 1) = DEC) (mb : μ (TC + 1) = BD)
    (hsp : FRM + 11 < lim.space ∧ TC + 7 < lim.space ∧ BASE + 5 < lim.space ∧
      RB + 1 < lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (hv : RF + E.x.n * nSub ≤ lim.space ∧ R2 + Fr.F.nOut + 1 + E.R * nSub ≤ lim.space) :
    Ends lim P d sr2h2qcgrwPre3 ⟨loc, μ⟩ 100 fun σ =>
      σ.mem = μ ∧ Sr2h2qcgrwL3 Fr RF R2 DEC BD σ.loc ∧ ∀ y, y < 40 ∨ 50 ≤ y → σ.loc y = loc y := by
  have hW : ∀ x : ℕ, x ≤ lim.space → ((x : ℕ) : ℤ) ≤ lim.word :=
    fun x hx => le_trans (by exact_mod_cast hx) hsw
  obtain ⟨s1, s2, s3, s4⟩ := hsp
  obtain ⟨v1, v2⟩ := hv
  unfold sr2h2qcgrwPre3
  refine sr_setThen _ ?_ (sr2h2qcgrp_ld (a := FRM) (c := 11) h13 s1 hsw m11)
    (by simp only [Expr.cost]; omega)
  refine sr_setThen _ ?_ (sr2h2qcgrp_ld (a := TC) (c := 7) (by sr2h2qcgrw_lk) s2 hsw m7)
    (by simp only [Expr.cost]; omega)
  refine sr_setThen _ ?_ (sr2h2qcgrp_ld (a := BASE) (c := 5) (by sr2h2qcgrw_lk) s3 hsw m5)
    (by simp only [Expr.cost]; omega)
  refine sr_setThen _ ?_ (sr_gv_mulN (a := E.x.n) (b := nSub) (sr_gv_var (by sr2h2qcgrw_lk))
    (sr_gv_var (by sr2h2qcgrw_lk)) (hW _ (by omega))) (by simp only [Expr.cost]; omega)
  refine sr_setThen _ ?_ (sr2h2qcgrp_ld0 (a := TC) (by sr2h2qcgrw_lk) (by omega) m0)
    (by simp only [Expr.cost]; omega)
  refine sr_setThen _ ?_ (sr_gv_addN (a := R2 + Fr.F.nOut) (b := 1)
    (sr_gv_addN (a := R2) (b := Fr.F.nOut) (sr_gv_var (by sr2h2qcgrw_lk))
      (sr_gv_var (by sr2h2qcgrw_lk)) (hW _ (by omega)))
    (sr_gv_const (hW 1 (by omega))) (hW _ (by omega))) (by simp only [Expr.cost]; omega)
  have hRn : E.R * nSub ≤ lim.space := by omega
  refine sr_setThen _ ?_ (sr_gv_addN (a := R2 + Fr.F.nOut + 1) (b := E.R * nSub)
    (sr_gv_var (by sr2h2qcgrw_lk))
    (sr_gv_mulN (sr_gv_var (by sr2h2qcgrw_lk)) (sr_gv_var (by sr2h2qcgrw_lk)) (hW _ hRn))
    (hW _ v2)) (by simp only [Expr.cost]; omega)
  refine sr_setThen _ ?_ (sr2h2qcgrp_ld (a := RB) (c := 1) (by sr2h2qcgrw_lk) s4 hsw m1)
    (by simp only [Expr.cost]; omega)
  refine sr_setThen _ ?_ (sr2h2qcgrp_ld (a := TC) (c := 1) (by sr2h2qcgrw_lk) (by omega) hsw mb)
    (by simp only [Expr.cost]; omega)
  refine sr_set _ ?_ (sr_gv_addN (a := RF) (b := E.x.n * nSub) (sr_gv_var (by sr2h2qcgrw_lk))
    (sr_gv_var (by sr2h2qcgrw_lk)) (hW _ v1)) (by simp only [Expr.cost]; omega)
  refine ⟨rfl, ?_, fun y hy => ?_⟩
  · unfold Sr2h2qcgrwL3
    simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, and_self]
  · simp (disch := omega) only [Function.update_of_ne]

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
# Hub planner core, stage G RAM, pass W: the whole body on abstract memory (`ModSr2Hub2PlanQCoreGRWE`)

Prefix `sr2h2qcgrw`. `sr2h2qcgrwBody = Pre1 ;; Pre2 ;; Pre3 ;; Bins ;; Post`, where `Post` writes
`AUX = [ORIG, nPools, RAW_OUT]` at `R3` and the result block `[nOut, nPc, PTS, FREE0, R3 + 3]`
at `BASE`, and returns `ipFr`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Code -/

def sr2h2qcgrwPost : Stmt :=
  .store (v 12) (M (v 3 +' k 8)) ;; .store (v 12 +' k 1) (v 1) ;;
  .store (v 12 +' k 2) (M (v 0 +' k 3)) ;; .store (v 3) (v 40) ;; .store (v 3 +' k 1) (M (v 8)) ;;
  .store (v 3 +' k 2) (M (v 8 +' k 1)) ;; .store (v 3 +' k 3) (M (v 8 +' k 2)) ;;
  .store (v 3 +' k 4) (v 31) ;; .set 0 (v 39)

/-- Pass W's procedure. -/
def sr2h2qcgrwBody : Stmt :=
  (sr2h2qcgrwPre1 ;; sr2h2qcgrwPre2 ;; sr2h2qcgrwPre3) ;; (sr2h2qcgrwBins ;; sr2h2qcgrwPost)

/-! ## 2. Transport of the local facts -/

section Tr

variable {E : Sr2PlanEnv} {nSub : ℕ} (Fr : Sr2hpxFr E nSub)

theorem sr2h2qcgrw_L1_tr {FRM : ℕ} {l l' : ℕ → ℤ} (h : Sr2h2qcgrwL1 Fr FRM l)
    (hy : ∀ y, 13 ≤ y → y < 28 → l' y = l y) : Sr2h2qcgrwL1 Fr FRM l' := by
  unfold Sr2h2qcgrwL1 at *
  rw [hy 13 (by norm_num) (by norm_num), hy 14 (by norm_num) (by norm_num),
    hy 15 (by norm_num) (by norm_num), hy 16 (by norm_num) (by norm_num),
    hy 17 (by norm_num) (by norm_num), hy 18 (by norm_num) (by norm_num),
    hy 19 (by norm_num) (by norm_num), hy 20 (by norm_num) (by norm_num),
    hy 21 (by norm_num) (by norm_num), hy 22 (by norm_num) (by norm_num),
    hy 23 (by norm_num) (by norm_num), hy 24 (by norm_num) (by norm_num),
    hy 25 (by norm_num) (by norm_num), hy 26 (by norm_num) (by norm_num)]
  exact h

theorem sr2h2qcgrw_L2_tr {R3 : ℕ} {l l' : ℕ → ℤ} (h : Sr2h2qcgrwL2 Fr R3 l)
    (hy : ∀ y, 28 ≤ y → y < 40 → l' y = l y) : Sr2h2qcgrwL2 Fr R3 l' := by
  unfold Sr2h2qcgrwL2 at *
  rw [hy 28 (by norm_num) (by norm_num), hy 29 (by norm_num) (by norm_num),
    hy 30 (by norm_num) (by norm_num), hy 31 (by norm_num) (by norm_num),
    hy 32 (by norm_num) (by norm_num), hy 33 (by norm_num) (by norm_num),
    hy 34 (by norm_num) (by norm_num), hy 36 (by norm_num) (by norm_num),
    hy 37 (by norm_num) (by norm_num), hy 39 (by norm_num) (by norm_num)]
  exact h


end Tr

/-! ## 3. The scalars -/

theorem sr2h2qcgrw_pre_ends {lim : Limits} {P : Program} {d : ℕ} {loc μ : ℕ → ℤ}
    {E : Sr2PlanEnv} {nSub : ℕ} (Fr : Sr2hpxFr E nSub)
    {TC BASE RB RF R2 R3 FRM DEC BD : ℕ}
    (h0 : loc 0 = TC) (h3 : loc 3 = BASE) (h5 : loc 5 = RB) (h9 : loc 9 = RF) (h11 : loc 11 = R2)
    (h12 : loc 12 = R3)
    (m0 : μ RB = FRM) (m1 : μ (FRM + 1) = Fr.F.t)
    (m3 : μ (RB + 3) = Fr.F.dims.BC) (m4 : μ (RB + 4) = Fr.F.dims.AB)
    (m5 : μ (RB + 5) = Fr.F.dims.AC) (m6 : μ (RB + 6) = Fr.F.dims.ACU)
    (m7 : μ (RB + 7) = Fr.F.dims.ABU) (m8 : μ (RB + 8) = Fr.F.dims.CU)
    (mq : μ (TC + 8) = ((2 ^ E.w : ℕ) : ℤ)) (mr : μ (FRM + 3) = Fr.F.nRow)
    (mm : μ (FRM + 4) = Fr.F.nMid)
    (mo : μ (FRM + 11) = Fr.F.nOut) (mn : μ (TC + 7) = E.x.n) (ms : μ (BASE + 5) = nSub)
    (mR : μ TC = E.R) (mD : μ (RB + 1) = DEC) (mB : μ (TC + 1) = BD)
    (hsp : RB + 8 < lim.space ∧ FRM + 11 < lim.space ∧ TC + 8 < lim.space ∧
      BASE + 5 < lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (hpos : 0 < Fr.F.dims.BC ∧ 0 < Fr.F.dims.AB ∧ 0 < Fr.F.dims.AC ∧ 0 < Fr.F.dims.ACU ∧
      0 < Fr.F.dims.ABU ∧ 0 < Fr.F.dims.CU)
    (hIp : sr2h2qcgrIp Fr (R3 + 3) ≤ lim.space) (hwt : (Fr.F.t : ℤ) ≤ lim.word)
    (hv : RF + E.x.n * nSub ≤ lim.space ∧ R2 + Fr.F.nOut + 1 + E.R * nSub ≤ lim.space) :
    Ends lim P d (sr2h2qcgrwPre1 ;; sr2h2qcgrwPre2 ;; sr2h2qcgrwPre3) ⟨loc, μ⟩ (72 * Fr.F.t + 400)
      fun σ => σ.mem = μ ∧ (∀ y, y < 13 ∨ 50 ≤ y → σ.loc y = loc y) ∧ Sr2h2qcgrwL1 Fr FRM σ.loc ∧
        Sr2h2qcgrwL2 Fr R3 σ.loc ∧ Sr2h2qcgrwL3 Fr RF R2 DEC BD σ.loc := by
  obtain ⟨s1, s2, s3, s4⟩ := hsp
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := hpos
  have hW : ∀ x : ℕ, x ≤ lim.space → ((x : ℕ) : ℤ) ≤ lim.word :=
    fun x hx => le_trans (by exact_mod_cast hx) hsw
  have pw : ∀ a : ℕ, 0 < a → 1 ≤ a ^ Fr.F.t := fun a ha => Nat.one_le_pow _ _ ha
  have hI := hIp
  unfold sr2h2qcgrIp sr2h2qcgrZO sr2h2qcgrYO sr2h2qcgrXO sr2h2qcgrPO at hI
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, e1, e2, e3, e4, e5, e6⟩ :=
    sr2h2qcgrw_pre2_ar d4 d5 d6 (pw _ d1) (pw _ d2) (pw _ d3) (pw _ d4) (pw _ d5) (pw _ d6)
      (Nat.one_le_two_pow) hI
  refine sr_next (72 * Fr.F.t + 100) (sr2h2qcgrw_pre1_ends Fr h5 m0 m1 m3 m4 m5 m6 m7 m8
    ⟨s1, by omega⟩ hsw ⟨d1, d2, d3, d4, d5, d6⟩
    ⟨hW _ e1, hW _ e2, hW _ e3, hW _ e4, hW _ e5, hW _ e6⟩ hwt) (by omega) ?_
  rintro ⟨l1, m1'⟩ ⟨hm1, hL1, hk1⟩
  dsimp only at hm1 hL1 hk1; subst hm1
  refine sr_next 200 (sr2h2qcgrw_pre2_ends Fr (by rw [hk1 0 (by omega), h0])
    (by rw [hk1 12 (by omega), h12]) hL1 mq mr mm ⟨s3, by omega⟩ hsw ⟨d1, d2, d3, d4, d5, d6⟩ hIp)
    (by omega) ?_
  rintro ⟨l2, m2⟩ ⟨hm2, hL2, hk2⟩
  dsimp only at hm2 hL2 hk2; subst hm2
  have hL1' := sr2h2qcgrw_L1_tr Fr hL1 (fun y _ hy => hk2 y (by omega))
  refine (sr2h2qcgrw_pre3_ends Fr (BD := BD) (by rw [hk2 0 (by omega), hk1 0 (by omega), h0])
    (by rw [hk2 3 (by omega), hk1 3 (by omega), h3]) (by rw [hk2 5 (by omega), hk1 5 (by omega), h5])
    (by rw [hk2 9 (by omega), hk1 9 (by omega), h9])
    (by rw [hk2 11 (by omega), hk1 11 (by omega), h11]) hL1'.1 mo mn ms mR mD mB
    ⟨s2, by omega, s4, by omega⟩ hsw hv).mono (by omega) ?_
  rintro ⟨l3, m3'⟩ ⟨hm3, hL3, hk3⟩
  dsimp only at hm3 hL3 hk3 ⊢
  refine ⟨hm3, fun y hy => ?_, sr2h2qcgrw_L1_tr Fr hL1' (fun y _ hy => hk3 y (by omega)),
    sr2h2qcgrw_L2_tr Fr hL2 (fun y _ hy => hk3 y (by omega)), hL3⟩
  rw [hk3 y (by omega), hk2 y (by omega), hk1 y (by omega)]

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub planner core, stage G RAM, pass W: bins and post on abstract memory (`ModSr2Hub2PlanQCoreGRWF`)

Prefix `sr2h2qcgrw`. `sr2h2qcgrw_main_ends`: from the locals after the scalars (`L1`, `L2`, `L3`),
`Bins ;; Post` writes the descriptors at `BD` and the AUX cells and result block.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The words of bin `b` for abstract per-bin inputs. -/
def sr2h2qcgrwWs {E : Sr2PlanEnv} {nSub : ℕ} (Fr : Sr2hpxFr E nSub)
    (SUB ROW MID PHI DEC RF R2 R3 : ℕ) (LO LV DN nD qs : ℕ → ℕ) (b : ℕ) : List ℤ :=
  sr2h2qcgrWords Fr SUB ROW MID PHI DEC RF (LO b) (LV b) (DN b) (nD b) R2 (qs b)
    (qs (b + 1) - qs b) (R3 + 3) b

theorem sr2h2qcgrw_ws_len {E : Sr2PlanEnv} {nSub : ℕ} (Fr : Sr2hpxFr E nSub)
    (SUB ROW MID PHI DEC RF R2 R3 : ℕ) (LO LV DN nD qs : ℕ → ℕ) (b : ℕ) :
    (sr2h2qcgrwWs Fr SUB ROW MID PHI DEC RF R2 R3 LO LV DN nD qs b).length = 49 := rfl

theorem sr2h2qcgrw_main_ends {lim : Limits} {P : Program} {d : ℕ} {l μ : ℕ → ℤ}
    {E : Sr2PlanEnv} {nSub : ℕ} (Fr : Sr2hpxFr E nSub)
    {TC nPools BASE RB RE RF R1 R2 R3 FRM DEC BD RDESC SUB ROW MID PHI ORIG RAW nPc PTS FREE0 : ℕ}
    {LO LV DN nD qs : ℕ → ℕ}
    (a0 : l 0 = TC) (a1 : l 1 = nPools) (a3 : l 3 = BASE) (a5 : l 5 = RB) (a8 : l 8 = RE)
    (a10 : l 10 = R1) (a11 : l 11 = R2) (a12 : l 12 = R3)
    (hL1 : Sr2h2qcgrwL1 Fr FRM l) (hL2 : Sr2h2qcgrwL2 Fr R3 l)
    (hL3 : Sr2h2qcgrwL3 Fr RF R2 DEC BD l)
    (mSUB : μ (BASE + 6) = SUB) (mROW : μ (FRM + 6) = ROW) (mMID : μ (FRM + 7) = MID)
    (mPHI : μ (FRM + 8) = PHI) (mBd : μ (RB + 2) = Fr.Bd) (mTM : μ (TC + 19) = E.T_MASKED)
    (mR0 : μ (TC + 20) = E.READ_BLK) (mR1 : μ (TC + 21) = E.READ_I)
    (mR2 : μ (TC + 22) = E.READ_D)
    (mL : ∀ b < Fr.F.nOut, μ (R1 + 4 * b) = LO b ∧ μ (R1 + 4 * b + 1) = LV b ∧
      μ (R1 + 4 * b + 2) = DN b ∧ μ (R1 + 4 * b + 3) = nD b)
    (mQ : ∀ b ≤ Fr.F.nOut, μ (R2 + b) = qs b) (hqs : ∀ b < Fr.F.nOut, qs b ≤ qs (b + 1))
    (hqR : ∀ b ≤ Fr.F.nOut, qs b ≤ E.R * nSub)
    (mORIG : μ (BASE + 8) = ORIG) (mRAW : μ (TC + 3) = RAW) (mPc : μ RE = nPc)
    (mPTS : μ (RE + 1) = PTS) (mF0 : μ (RE + 2) = FREE0)
    (hTB : TC + 32 ≤ BD) (hBD : BD + 56 * Fr.F.nOut ≤ RDESC) (hRD : RDESC ≤ BASE)
    (hBA : BASE + 9 ≤ RB) (hFRM : RB ≤ FRM) (hRE : BASE + 5 ≤ RE) (hRF : RE + 4 ≤ RF)
    (hR1 : RF + 3 * (E.x.n * nSub) ≤ R1) (hR12 : R1 + 4 * Fr.F.nOut ≤ R2)
    (hR3 : R2 + Fr.F.nOut + 1 + 2 * (E.R * nSub) ≤ R3)
    (hRB : RB + 8 < R3) (hFRM' : FRM + 11 < R3)
    (hDEC : ∀ b < Fr.F.nOut, DEC + b * Fr.F.nMid ≤ R3)
    (hIp : sr2h2qcgrIp Fr (R3 + 3) ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) :
    Ends lim P d (sr2h2qcgrwBins ;; sr2h2qcgrwPost) ⟨l, μ⟩ (808 * Fr.F.nOut + 300) fun σ =>
      σ.loc 0 = (sr2h2qcgrIp Fr (R3 + 3) : ℤ) ∧
      (∀ a < R3, ¬ (BD ≤ a ∧ a < RDESC) → ¬ (BASE ≤ a ∧ a < BASE + 5) → σ.mem a = μ a) ∧
      σ.mem R3 = ORIG ∧ σ.mem (R3 + 1) = nPools ∧ σ.mem (R3 + 2) = RAW ∧
      (∀ b < Fr.F.nOut, ∀ j < 56, σ.mem (BD + b * 56 + j) =
        (sr2h2qcgrwWs Fr SUB ROW MID PHI DEC RF R2 R3 LO LV DN nD qs b).getD j 0) ∧
      σ.mem BASE = Fr.F.nOut ∧ σ.mem (BASE + 1) = nPc ∧ σ.mem (BASE + 2) = PTS ∧
      σ.mem (BASE + 3) = FREE0 ∧ σ.mem (BASE + 4) = ((R3 + 3 : ℕ) : ℤ) := by
  have hW : ∀ x : ℕ, x ≤ lim.space → ((x : ℕ) : ℤ) ≤ lim.word :=
    fun x hx => le_trans (by exact_mod_cast hx) hsw
  have hI := hIp
  unfold sr2h2qcgrIp sr2h2qcgrZO sr2h2qcgrYO sr2h2qcgrXO sr2h2qcgrPO at hI
  have hsp : R3 + 3 ≤ lim.space := by omega
  obtain ⟨hl13, hl14, hl15, hl16, hl17, hl18, hl19, hl20, hl21, hl22, hl23, hl24, hl25, hl26⟩ := hL1
  obtain ⟨hl28, hl29, hl30, hl31, hl32, hl33, hl34, hl36, hl37, hl39⟩ := hL2
  obtain ⟨hl40, hl41, hl42, hl43, hl44, hl45, hl47, hl48, hl49⟩ := hL3
  have kp : ∀ y, y < 50 → sr2h2qcgrwKeep y := fun y hy => by unfold sr2h2qcgrwKeep; omega
  refine sr_next (Fr.F.nOut * 808 + 6) (sr2h2qcgrw_bins_ends
    (ws := sr2h2qcgrwWs Fr SUB ROW MID PHI DEC RF R2 R3 LO LV DN nD qs) a10 a11 hl48 hl40 hsw
    (by omega) (by omega) (by omega) (sr2h2qcgrw_ws_len Fr SUB ROW MID PHI DEC RF R2 R3 LO LV DN nD qs)
    (fun b hb l' μ' hk h100 h101 h102 hag i hi => ?_)) (by omega) ?_
  · have hk' : ∀ y, y < 50 → l' y = l y := fun y hy => hk y (kp y hy)
    have ag : ∀ a, a < BD ∨ BD + 56 * Fr.F.nOut ≤ a → μ' a = μ a := hag
    obtain ⟨q1, q2, q3, q4⟩ := mL b hb
    have hq0 := mQ b (by omega)
    have hq1 := mQ (b + 1) (by omega)
    have hqb := hqs b hb
    have hqR1 := hqR (b + 1) (by omega)
    have hD := hDEC b hb
    have F := sr2h2qcgrw_es_gives (lim := lim) (loc := l') (μ := μ') Fr (TC := TC) (BASE := BASE)
      (RB := RB) (RF := RF) (R1 := R1) (R2 := R2) (R3 := R3) (FRM := FRM) (DEC := DEC) (b := b)
      (SUB := SUB) (ROW := ROW) (MID := MID) (PHI := PHI) (LO := LO b) (LV := LV b) (DN := DN b)
      (nD := nD b) (qs0 := qs b) (qs1 := qs (b + 1))
      (by rw [hk' 0 (by omega), a0]) (by rw [hk' 3 (by omega), a3]) (by rw [hk' 5 (by omega), a5])
      (by rw [hk' 13 (by omega), hl13]) (by rw [hk' 14 (by omega), hl14])
      (by rw [hk' 15 (by omega), hl15]) (by rw [hk' 16 (by omega), hl16])
      (by rw [hk' 17 (by omega), hl17]) (by rw [hk' 18 (by omega), hl18])
      (by rw [hk' 19 (by omega), hl19]) (by rw [hk' 20 (by omega), hl20])
      (by rw [hk' 21 (by omega), hl21]) (by rw [hk' 22 (by omega), hl22])
      (by rw [hk' 23 (by omega), hl23]) (by rw [hk' 24 (by omega), hl24])
      (by rw [hk' 25 (by omega), hl25]) (by rw [hk' 26 (by omega), hl26])
      (by rw [hk' 28 (by omega), hl28]) (by rw [hk' 29 (by omega), hl29])
      (by rw [hk' 30 (by omega), hl30]) (by rw [hk' 31 (by omega), hl31])
      (by rw [hk' 32 (by omega), hl32]) (by rw [hk' 33 (by omega), hl33])
      (by rw [hk' 34 (by omega), hl34]) (by rw [hk' 36 (by omega), hl36])
      (by rw [hk' 37 (by omega), hl37]) (by rw [hk' 39 (by omega), hl39])
      (by rw [hk' 41 (by omega), hl41]) (by rw [hk' 42 (by omega), hl42])
      (by rw [hk' 43 (by omega), hl43]) (by rw [hk' 44 (by omega), hl44])
      (by rw [hk' 45 (by omega), hl45]) (by rw [hk' 47 (by omega), hl47])
      (by rw [hk' 49 (by omega), hl49]) h100 h101 h102
      (by rw [ag _ (by omega), q4]) (by rw [ag _ (by omega), mSUB]) (by rw [ag _ (by omega), mROW])
      (by rw [ag _ (by omega), q2]) (by rw [ag _ (by omega), q1]) (by rw [ag _ (by omega), mMID])
      (by rw [ag _ (by omega), q3]) (by rw [ag _ (by omega), mTM]) (by rw [ag _ (by omega), mPHI])
      (by rw [ag _ (by omega), mBd]) (by rw [ag _ (by omega), Nat.add_assoc, hq1])
      (by rw [ag _ (by omega), hq0]) (by rw [ag _ (by omega), mR0]) (by rw [ag _ (by omega), mR1])
      (by rw [ag _ (by omega), mR2]) hsw
      ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      ⟨by omega, by omega, by omega, hqb, by omega, by omega⟩
    have := F.get (by rw [sr2h2qcgrw_es_len]; exact hi)
      (lt_of_lt_of_eq hi rfl)
    simp only [List.get_eq_getElem] at this
    exact this
  rintro ⟨l', m⟩ ⟨⟨hmem, hout⟩, hk⟩
  dsimp only at hmem hout hk ⊢
  have hk' : ∀ y, y < 50 → l' y = l y := fun y hy => hk y (kp y hy)
  have gR3 : l' 12 = R3 := by rw [hk' 12 (by omega), a12]
  have gB : l' 3 = BASE := by rw [hk' 3 (by omega), a3]
  have gE : l' 8 = RE := by rw [hk' 8 (by omega), a8]
  unfold sr2h2qcgrwPost
  refine sr_storeThen R3 (ORIG : ℤ) ?_ ⟨sr_gv_var gR3, sr2h2qcgrp_ld gB (by omega) hsw
    (by dsimp only; rw [hout _ (by omega), mORIG]), by omega⟩ (by simp only [Expr.cost]; omega)
  refine sr_storeThen (R3 + 1) (nPools : ℤ) ?_ ⟨sr_gv_addN (sr_gv_var gR3)
    (sr_gv_const (hW 1 (by omega))) (hW _ (by omega)),
    sr_gv_var (by rw [hk' 1 (by omega), a1]), by omega⟩ (by simp only [Expr.cost]; omega)
  refine sr_storeThen (R3 + 2) (RAW : ℤ) ?_ ⟨sr_gv_addN (sr_gv_var gR3)
    (sr_gv_const (hW 2 (by omega))) (hW _ (by omega)),
    sr2h2qcgrp_ld (a := TC) (by dsimp only; rw [hk' 0 (by omega), a0]) (by omega) hsw
      (by dsimp only; simp (disch := omega) only [Function.update_of_ne]; rw [hout _ (by omega), mRAW]),
    by omega⟩ (by simp only [Expr.cost]; omega)
  refine sr_storeThen BASE (Fr.F.nOut : ℤ) ?_ ⟨sr_gv_var gB,
    sr_gv_var (by rw [hk' 40 (by omega), hl40]), by omega⟩ (by simp only [Expr.cost]; omega)
  refine sr_storeThen (BASE + 1) (nPc : ℤ) ?_ ⟨sr_gv_addN (sr_gv_var gB)
    (sr_gv_const (hW 1 (by omega))) (hW _ (by omega)),
    sr2h2qcgrp_ld0 (a := RE) gE (by omega)
      (by dsimp only; simp (disch := omega) only [Function.update_of_ne]; rw [hout _ (by omega), mPc]),
    by omega⟩ (by simp only [Expr.cost]; omega)
  refine sr_storeThen (BASE + 2) (PTS : ℤ) ?_ ⟨sr_gv_addN (sr_gv_var gB)
    (sr_gv_const (hW 2 (by omega))) (hW _ (by omega)),
    sr2h2qcgrp_ld (a := RE) gE (by omega) hsw
      (by dsimp only; simp (disch := omega) only [Function.update_of_ne]; rw [hout _ (by omega), mPTS]),
    by omega⟩ (by simp only [Expr.cost]; omega)
  refine sr_storeThen (BASE + 3) (FREE0 : ℤ) ?_ ⟨sr_gv_addN (sr_gv_var gB)
    (sr_gv_const (hW 3 (by omega))) (hW _ (by omega)),
    sr2h2qcgrp_ld (a := RE) gE (by omega) hsw
      (by dsimp only; simp (disch := omega) only [Function.update_of_ne]; rw [hout _ (by omega), mF0]),
    by omega⟩ (by simp only [Expr.cost]; omega)
  refine sr_storeThen (BASE + 4) ((R3 + 3 : ℕ) : ℤ) ?_ ⟨sr_gv_addN (sr_gv_var gB)
    (sr_gv_const (hW 4 (by omega))) (hW _ (by omega)),
    sr_gv_var (by rw [hk' 31 (by omega), hl31]), by omega⟩ (by simp only [Expr.cost]; omega)
  refine sr_set _ ?_ (sr_gv_var (by rw [hk' 39 (by omega), hl39])) (by simp only [Expr.cost]; omega)
  dsimp only
  refine ⟨by simp, fun a ha h1 h2 => ?_, ?_, ?_, ?_, fun b hb j hj => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp (disch := omega) only [Function.update_of_ne]
    exact hout a (by omega)
  · simp (disch := omega) only [Function.update_of_ne, Function.update_self]
  · simp (disch := omega) only [Function.update_of_ne, Function.update_self]
  · simp (disch := omega) only [Function.update_of_ne, Function.update_self]
  · simp (disch := omega) only [Function.update_of_ne]
    exact hmem b hb j hj
  · simp (disch := omega) only [Function.update_of_ne, Function.update_self]
  · simp (disch := omega) only [Function.update_of_ne, Function.update_self]
  · simp (disch := omega) only [Function.update_of_ne, Function.update_self]
  · simp (disch := omega) only [Function.update_of_ne, Function.update_self]
  · simp (disch := omega) only [Function.update_of_ne, Function.update_self]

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
# Hub planner core, stage G RAM: pass W, the descriptors (`ModSr2Hub2PlanQCoreGRW`)

Prefix `sr2h2qcgrw`. **`sr2h2qcgr_W_done : type_of% @sr2h2qcgr_W`.** The code is the single
procedure `sr2h2qcgrwBody` (ModSr2Hub2PlanQCoreGRWE: scalars GRWD, bin loop GRWB, words GRWC,
post GRWF). Need: words `T = 3 (log₂ n + 1)` (the exponent `t ≤ T`), cells
`ext = 3 + 4 PW² + DM³ + 8 q PW⁴` with `PW = DM^T` (`DM` the menu dimension bound): every value
is at most `ipFr ≤ R3 + ext`. Time `72 t + 808 nOut + 700 ≤ 20000 (log₂ n + 1) 2^{⌊2.7 log₂ n⌋}`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Need, extent, time -/

/-- `PW = DM^T`. -/
def sr2h2qcgrwPW (M : ℕ) (ps : List ℕ) : ℕ := sr2h2qcgrpDM M ^ sr2lbnT 3 (ps.getD 0 0)

/-- Pass W's extent. -/
def sr2h2qcgrwExt (M : ℕ) (ps : List ℕ) : ℕ :=
  3 + 4 * sr2h2qcgrwPW M ps ^ 2 + sr2h2qcgrpDM M ^ 3 + 8 * ps.getD 1 0 * sr2h2qcgrwPW M ps ^ 4

/-- Pass W's need. -/
def sr2h2qcgrwNeed (M : ℕ) (ps : List ℕ) : Need where
  word := sr2lbnT 3 (ps.getD 0 0)
  cells := sr2h2qcgrwExt M ps
  depth := 0

theorem sr2h2qcgrw_ext_P (M : ℕ) : Sr2lchPoly (sr2h2qcgrwExt M) := by
  unfold sr2h2qcgrwExt sr2h2qcgrwPW
  exact sr2lchP_add (sr2lchP_add (sr2lchP_add (sr2lchP_const 3)
    (sr2lchP_mul (sr2lchP_const 4) (sr2lchP_pow (sr2lbnP_epow 3 _) 2))) (sr2lchP_const _))
    (sr2lchP_mul (sr2lchP_mul (sr2lchP_const 8) (sr2lchP_getD 1)) (sr2lchP_pow (sr2lbnP_epow 3 _) 4))

theorem sr2h2qcgrw_need_poly (M : ℕ) : PolyNeedN (sr2h2qcgrwNeed M) :=
  sr2lchP_needN (sr2lbnP_T 3) (sr2h2qcgrw_ext_P M) (sr2lchP_const 0)

theorem sr2h2qcgrw_time {n nOut t : ℕ} (ht : t ≤ 3 * (Nat.log2 n + 1))
    (ho : nOut ≤ 2 ^ (Nat.log2 n * 35 / 100)) :
    72 * t + 400 + (808 * nOut + 300) ≤ sr2plBudget 20000 1 (27 / 10) n := by
  unfold sr2plBudget srExpSizeExact
  rw [srDyadicExpExact_of_num_den (Nat.log2 n) (num := 27) (den := 10)
    (by norm_num [Rat.num_div_eq_of_coprime]) (by norm_num [Rat.den_div_eq_of_coprime])]
  generalize Nat.log2 n = L at *
  have h4 : 2 ^ (L * 35 / 100) ≤ 2 ^ (L * 27 / 10) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have e2 : 20000 * (L + 1) ^ 1 * 2 ^ (L * 27 / 10) = 20000 * ((L + 1) * 2 ^ (L * 27 / 10)) := by
    ring
  rw [e2]
  have h5 : 1 ≤ 2 ^ (L * 27 / 10) := Nat.one_le_two_pow
  have h6 : (L + 1) ≤ (L + 1) * 2 ^ (L * 27 / 10) := Nat.le_mul_of_pos_right _ h5
  have h7 : 2 ^ (L * 27 / 10) ≤ (L + 1) * 2 ^ (L * 27 / 10) := Nat.le_mul_of_pos_left _ (by omega)
  generalize (L + 1) * 2 ^ (L * 27 / 10) = Y at *
  generalize 2 ^ (L * 27 / 10) = X at *
  generalize 2 ^ (L * 35 / 100) = Z at *
  omega

theorem sr2h2qcgrw_t1 {a b B : ℕ} (h : a + 400 + (b + 300) ≤ B) : a + 400 ≤ B :=
  le_trans (Nat.le_add_right _ _) h

theorem sr2h2qcgrw_t2 {a b B : ℕ} (h : a + 400 + (b + 300) ≤ B) : b + 300 ≤ B - (a + 400) :=
  Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact h)

/-- `ipFr ≤ R3 + ext`. -/
theorem sr2h2qcgrw_ext_le {E : Sr2PlanEnv} {nSub : ℕ} (Fr : Sr2hpxFr E nSub) (M R3 K : ℕ)
    (ht : Fr.F.t ≤ sr2lbnT 3 E.x.n)
    (hDM : Fr.F.dims.BC + Fr.F.dims.AB + Fr.F.dims.AC + Fr.F.dims.ACU + Fr.F.dims.ABU +
      Fr.F.dims.CU < sr2h2qcgrpDM M)
    (hmid : Fr.F.nMid ≤ Fr.F.dims.AB ^ Fr.F.t * Fr.F.dims.ABU ^ Fr.F.t)
    (hrow : Fr.F.nRow ≤ Fr.F.dims.AC ^ Fr.F.t * Fr.F.dims.CU ^ Fr.F.t) :
    sr2h2qcgrIp Fr (R3 + 3) ≤ R3 + sr2h2qcgrwExt M [E.x.n, 2 ^ E.w, K] := by
  unfold sr2h2qcgrwExt sr2h2qcgrwPW sr2h2qcgrIp sr2h2qcgrZO sr2h2qcgrYO sr2h2qcgrXO sr2h2qcgrPO
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  have hD := sr2h2qcgrp_DM_pos M
  generalize sr2h2qcgrpDM M = D at *
  generalize sr2lbnT 3 E.x.n = T at *
  generalize Fr.F.t = t at *
  generalize 2 ^ E.w = q at *
  generalize Fr.F.nRow = r at *
  generalize Fr.F.nMid = m at *
  generalize Fr.F.dims.BC = a1 at *
  generalize Fr.F.dims.AB = a2 at *
  generalize Fr.F.dims.AC = a3 at *
  generalize Fr.F.dims.ACU = a4 at *
  generalize Fr.F.dims.ABU = a5 at *
  generalize Fr.F.dims.CU = a6 at *
  have pl : ∀ a, a ≤ D → a ^ t ≤ D ^ T := fun a ha => sr2h2qcgrp_pow_le hD ha ht
  have e1 := pl a1 (by omega)
  have e2 := pl a2 (by omega)
  have e3 := pl a3 (by omega)
  have e4 := pl a4 (by omega)
  have e5 := pl a5 (by omega)
  have e6 := pl a6 (by omega)
  have hPW : 1 ≤ D ^ T := Nat.one_le_pow _ _ hD
  generalize D ^ T = W at *
  have k1 : a4 * a5 * a6 ≤ D ^ 3 := by
    rw [pow_succ, pow_two]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  have k2 : r ≤ W ^ 2 := hrow.trans (by rw [pow_two]; exact Nat.mul_le_mul e3 e6)
  have k3 : m ≤ W ^ 2 := hmid.trans (by rw [pow_two]; exact Nat.mul_le_mul e2 e5)
  have k4 : a2 ^ t * a3 ^ t * a4 ^ t * a5 ^ t * (2 * q) ≤ W ^ 4 * (2 * q) := by
    refine Nat.mul_le_mul_right _ ?_
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul e2 e3) e4) e5
    calc _ ≤ W * W * W * W := this
      _ = W ^ 4 := by ring
  have k5 : a1 ^ t * a2 ^ t * a5 ^ t * (2 * q) ≤ W ^ 4 * (2 * q) := by
    refine Nat.mul_le_mul_right _ ?_
    have := Nat.mul_le_mul (Nat.mul_le_mul e1 e2) e5
    calc _ ≤ W * W * W := this
      _ ≤ W * W * W * W := Nat.le_mul_of_pos_right _ hPW
      _ = W ^ 4 := by ring
  have k6 : a1 ^ t * a3 ^ t * a4 ^ t * a6 ^ t * (4 * q - 1) ≤ W ^ 4 * (4 * q) := by
    refine Nat.mul_le_mul ?_ (by omega)
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul e1 e3) e4) e6
    calc _ ≤ W * W * W * W := this
      _ = W ^ 4 := by ring
  have e : 8 * q * W ^ 4 = W ^ 4 * (2 * q) + W ^ 4 * (2 * q) + W ^ 4 * (4 * q) := by ring
  rw [e]
  generalize W ^ 4 * (2 * q) = Y1 at *
  generalize W ^ 4 * (4 * q) = Y2 at *
  generalize a2 ^ t * a3 ^ t * a4 ^ t * a5 ^ t * (2 * q) = X1 at *
  generalize a1 ^ t * a2 ^ t * a5 ^ t * (2 * q) = X2 at *
  generalize a1 ^ t * a3 ^ t * a4 ^ t * a6 ^ t * (4 * q - 1) = X3 at *
  generalize a4 * a5 * a6 = V at *
  generalize W ^ 2 = W2 at *
  generalize D ^ 3 = D3 at *
  omega

/-! ## 2. Pass W -/

/-- **Pass W, the descriptors.** -/
theorem sr2h2qcgr_W_done : stub_pi% @sr2h2qcgr_W.stmt := by
  intro M hM
  obtain ⟨N1, hN1⟩ := sr2h2qc_nOut_done M hM
  refine ⟨fun _ => [sr2h2qcgrwBody], 0, N1, 20000, 1, 27 / 10, sr2h2qcgrwNeed M,
    sr2h2qcgrwExt M, sr2h2qcgrw_need_poly M, sr2lchP_polyBound (sr2h2qcgrw_ext_P M),
    by norm_num, le_rfl, ?_⟩
  intro Prog o hAt planNeed E hOk d nPools POOL_IN BASE p μ0 hpre hBASE μ TF RA RB RC RD RE RF R1
    R2 R3 LO LV DN A φ Fr ξ Tb SUB ORIG FRM DEC ROW MID PHI hctx h1 h3 hP hL hQ eSUB eORIG eFRM
    eDEC eROW eMID ePHI hnd
  have hbody : Prog[o + 0]? = some sr2h2qcgrwBody := by simpa using hAt 0 (by simp)
  refine Meets.of_body hbody ?_
  obtain ⟨hE, hEF, hTabs⟩ := hctx
  obtain ⟨hD, hDE, -, hPhL⟩ := hE
  obtain ⟨hC, hCD, -⟩ := hD
  obtain ⟨hB, hBC, hSel, -, hFrL⟩ := hC
  obtain ⟨hA, hAB, -, -⟩ := hB
  obtain ⟨hbelow, hAOK, hB5, hSubL⟩ := hA
  have hS := hSel ξ
  obtain ⟨ht, hpos, hDM, -, hmid, hrow⟩ := sr2h2qcgrp_frame (by omega) hS
  have hO := hN1 N1 planNeed E le_rfl hOk nPools (A.sel M φ { Fr with ξ := ξ }) A.orig hS
  change Fr.F.t ≤ sr2lbnT 3 E.x.n at ht
  change 0 < Fr.F.dims.BC ∧ 0 < Fr.F.dims.AB ∧ 0 < Fr.F.dims.AC ∧ 0 < Fr.F.dims.ACU ∧
      0 < Fr.F.dims.ABU ∧ 0 < Fr.F.dims.CU at hpos
  change Fr.F.dims.BC + Fr.F.dims.AB + Fr.F.dims.AC + Fr.F.dims.ACU + Fr.F.dims.ABU +
      Fr.F.dims.CU < sr2h2qcgrpDM M at hDM
  change Fr.F.nMid ≤ Fr.F.dims.AB ^ Fr.F.t * Fr.F.dims.ABU ^ Fr.F.t at hmid
  change Fr.F.nRow ≤ Fr.F.dims.AC ^ Fr.F.t * Fr.F.dims.CU ^ Fr.F.t at hrow
  change Fr.F.nOut ≤ 2 ^ (Nat.log2 E.x.n * 35 / 100) at hO
  have hn0 := A.hn
  have hOn := sr2h2qcgrp_nOut_le hn0 hO
  have hOut0 : 0 < Fr.F.nOut :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) (Fr.outer (⟨0, hn0⟩, A.sub ⟨0, hn0⟩)).isLt
  have hMid0 : 0 < Fr.F.nMid :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) (Fr.F.mid ⟨0, hn0⟩ ⟨0, hn0⟩).isLt
  have hnn : E.x.n ≤ E.x.n * E.x.n := Nat.le_mul_of_pos_left _ hn0
  -- the tally context
  obtain ⟨hTC32, hTC⟩ := sr2h2qcgrp_tc hOk hpre hBASE hbelow
  obtain ⟨c0, c1, -, c3, -, -, -, c7, c8, -, -, -, -, -, -, -, -, -, -, c19, c20, c21, c22, -, -,
    -⟩ := hOk.hctx
  rw [hOk.hq] at c8
  have hl1 := hOk.hl1; have hl2 := hOk.hl2; have hl3 := hOk.hl3; have hl4 := hOk.hl4
  have hl5 := hOk.hl5; have hl6 := hOk.hl6; have hl7 := hOk.hl7
  have tc : ∀ c < 32, ∀ x : ℤ, E.μ2 (E.ctx.TALLY_CTX + c) = x → μ (E.ctx.TALLY_CTX + c) = x :=
    fun c hc x hx => (hTC c hc).trans hx
  have mR : μ E.ctx.TALLY_CTX = E.R := by
    have := tc 0 (by norm_num) _ c0; simpa using this
  -- region A
  obtain ⟨SUB', SRK', ORIG', a0, -, -, a3, -⟩ := sr2h2qcgrp_loc_neg hSubL
  obtain ⟨-, a0b, a0⟩ := sr2h2qcgrp_neg_eq a0
  obtain ⟨-, a3b, -⟩ := sr2h2qcgrp_neg_eq a3
  -- region C
  obtain ⟨FRM', DEC', b0, b1, b2, b3, b4, b5, b6, b7, b8, ⟨ie, BIN, ROW', MID', PHI', PCL, -, f0,
    f1, -, f3, f4, -, -, -, -, -, -, f11, -, -, -, -, -⟩, hdec⟩ := sr2h2qcgrp_loc_neg hFrL
  obtain ⟨-, b0b, b0⟩ := sr2h2qcgrp_neg_eq b0
  obtain ⟨-, b1b, b1⟩ := sr2h2qcgrp_neg_eq b1
  obtain ⟨-, -, b2⟩ := sr2h2qcgrp_neg_eq b2
  obtain ⟨-, -, b3⟩ := sr2h2qcgrp_neg_eq b3
  obtain ⟨-, -, b4⟩ := sr2h2qcgrp_neg_eq b4
  obtain ⟨-, -, b5⟩ := sr2h2qcgrp_neg_eq b5
  obtain ⟨-, -, b6⟩ := sr2h2qcgrp_neg_eq b6
  obtain ⟨-, -, b7⟩ := sr2h2qcgrp_neg_eq b7
  obtain ⟨-, b8b, b8⟩ := sr2h2qcgrp_neg_eq b8
  have eF : FRM' = FRM := by exact_mod_cast b0.symm.trans eFRM
  have eD : DEC' = DEC := by exact_mod_cast b1.symm.trans eDEC
  subst eF eD
  obtain ⟨f0a, -, -⟩ := sr2h2qcgrp_neg_eq f0
  obtain ⟨-, -, f1⟩ := sr2h2qcgrp_neg_eq f1
  obtain ⟨-, -, f3⟩ := sr2h2qcgrp_neg_eq f3
  obtain ⟨-, -, f4⟩ := sr2h2qcgrp_neg_eq f4
  obtain ⟨-, f11b, f11⟩ := sr2h2qcgrp_neg_eq f11
  have hDEC : ∀ b < Fr.F.nOut, DEC' + b * Fr.F.nMid < RC := fun b hb => by
    have := (sr2h2qcgrp_neg_eq (hdec b hb ⟨0, hMid0⟩)).2.1
    simpa using this
  -- region F
  obtain ⟨t0, t1, t2, -, tP, tF, -, -, -, tE, tR, -⟩ := hTabs
  -- passes P, L, Q
  have hLA := sr2h2qc_loc_now hL
  have hQA := (sr2h2qc_loc_now hQ).1
  have hR12 : R1 + 4 * Fr.F.nOut ≤ R2 := by
    obtain ⟨-, -, -, -, l4, l5, l6, l7, -⟩ := hLA 0 hOut0
    change R1 + 4 * Fr.F.nOut ≤ LO 0 at l4
    omega
  have hqtot : sr2h2qcgrQs (sr2h2qcgrG M A φ Fr ξ) Fr.F.nOut = E.R * A.nSub :=
    sr2h2qcgrm_qs_tot _
  -- the need
  have hw := hnd.word
  have hc := hnd.cells
  have hsw := hnd.space
  simp only [sr2h2qcgrwNeed, List.getD_cons_zero] at hw hc
  rw [hOk.hq] at hc
  have hIpE := sr2h2qcgrw_ext_le Fr M R3 E.x.K ht hDM hmid hrow
  have hIp : sr2h2qcgrIp Fr (R3 + 3) ≤ E.lim.space := by omega
  have hI := hIp
  unfold sr2h2qcgrIp sr2h2qcgrZO sr2h2qcgrYO sr2h2qcgrXO sr2h2qcgrPO at hI
  have hwt : (Fr.F.t : ℤ) ≤ E.lim.word := le_trans (by exact_mod_cast ht) hw
  have hN : E.x.n * A.nSub ≤ R1 := by omega
  have hext3 : 3 ≤ sr2h2qcgrwExt M [E.x.n, 2 ^ E.w, E.x.K] := by
    unfold sr2h2qcgrwExt; omega
  have hIpE' : sr2h2qcgrIp Fr (R3 + 3) ≤ R3 + sr2h2qcgrwExt M [E.x.n, E.x.q, E.x.K] := by
    rw [hOk.hq]; exact hIpE
  have hargs : sr2h2qcArgs E nPools POOL_IN BASE [RA, RB, RC, RD, RE, RF, R1, R2, R3] =
      [(E.ctx.TALLY_CTX : ℤ), (nPools : ℤ), (POOL_IN : ℤ), (BASE : ℤ), (RA : ℤ), (RB : ℤ),
        (RC : ℤ), (RD : ℤ), (RE : ℤ), (RF : ℤ), (R1 : ℤ), (R2 : ℤ), (R3 : ℤ)] := by
    simp [sr2h2qcArgs]
  rw [hargs]
  unfold sr2h2qcgrwBody
  have hTime := sr2h2qcgrw_time (by unfold sr2lbnT at ht; exact ht) hO
  generalize sr2plBudget 20000 1 (27 / 10) E.x.n = BUD at hTime ⊢
  refine (sr_next (72 * Fr.F.t + 400)
    (sr2h2qcgrw_pre_ends Fr (DEC := DEC') (FRM := FRM') (TC := E.ctx.TALLY_CTX) (RB := RB)
    (RF := RF) (R2 := R2) (R3 := R3) (μ := μ)
    (loc := frame [(E.ctx.TALLY_CTX : ℤ), (nPools : ℤ), (POOL_IN : ℤ), (BASE : ℤ), (RA : ℤ),
      (RB : ℤ), (RC : ℤ), (RD : ℤ), (RE : ℤ), (RF : ℤ), (R1 : ℤ), (R2 : ℤ), (R3 : ℤ)])
    (BD := E.ctx.BDESC_BASE) (by simp [frame]) (by simp [frame]) (by simp [frame])
    (by simp [frame]) (by simp [frame]) (by simp [frame]) eFRM f1 b3 b4 b5 b6 b7 b8
    (tc 8 (by norm_num) _ c8) f3 f4 f11 (tc 7 (by norm_num) _ c7) a0 mR b1
    (tc 1 (by norm_num) _ c1) ⟨by omega, by omega, by omega, by omega⟩ hsw hpos hIp hwt
    ⟨by clear * - h1 hR12 h3 hc hext3; omega, by clear * - h1 hR12 h3 hc hext3; omega⟩)
    (sr2h2qcgrw_t1 hTime) ?_)
  · rintro ⟨l, m⟩ ⟨hm, hk, hL1, hL2, hL3⟩
    dsimp only at hm hk hL1 hL2 hL3
    subst hm
    have hk' : ∀ y, y < 13 → l y = (frame [(E.ctx.TALLY_CTX : ℤ), (nPools : ℤ), (POOL_IN : ℤ),
        (BASE : ℤ), (RA : ℤ), (RB : ℤ), (RC : ℤ), (RD : ℤ), (RE : ℤ), (RF : ℤ), (R1 : ℤ),
        (R2 : ℤ), (R3 : ℤ)]) y := fun y hy => hk y (Or.inl hy)
    refine (sr2h2qcgrw_main_ends Fr (nPools := nPools) (RDESC := E.ctx.RDESC_BASE) (RAW := E.ctx.RAW_OUT)
      (LO := LO) (LV := LV) (DN := DN)
      (nD := fun b => (sr2h2qcgrDon { Fr with ξ := ξ } A.sub b).length)
      (qs := sr2h2qcgrQs (sr2h2qcgrG M A φ Fr ξ))
      (by rw [hk' 0 (by omega)]; simp [frame]) (by rw [hk' 1 (by omega)]; simp [frame])
      (by rw [hk' 3 (by omega)]; simp [frame]) (by rw [hk' 5 (by omega)]; simp [frame])
      (by rw [hk' 8 (by omega)]; simp [frame]) (by rw [hk' 10 (by omega)]; simp [frame])
      (by rw [hk' 11 (by omega)]; simp [frame]) (by rw [hk' 12 (by omega)]; simp [frame])
      hL1 hL2 hL3 eSUB eROW eMID ePHI b2 (tc 19 (by norm_num) _ c19) (tc 20 (by norm_num) _ c20)
      (tc 21 (by norm_num) _ c21) (tc 22 (by norm_num) _ c22)
      (fun b hb => by
        obtain ⟨l0, l1, l2, l3, -⟩ := hLA b hb
        exact ⟨l0, l1, l2, l3⟩)
      (fun b hb => hQA b hb) (fun b _ => sr2h2qcgrm_qs_mono _ (Nat.le_succ b))
      (fun b hb => (sr2h2qcgrm_qs_mono _ hb).trans_eq hqtot)
      eORIG (tc 3 (by norm_num) _ c3) t0 t1 t2
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h1 hR12 h3
      (by omega) (by omega) (fun b hb => by have := hDEC b hb; omega) hIp hsw).mono
      (sr2h2qcgrw_t2 hTime) ?_
    rintro ⟨l, m⟩ ⟨h0, hkeep, e0, e1, e2, hdesc, g0, g1, g2, g3, g4⟩
    refine ⟨h0, hIpE', hkeep, e0, e1, e2, fun b hb j hj => ?_, g0, g1, g2, g3, g4⟩
    exact hdesc b hb j hj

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
# Hub planner core, stage G RAM, pass L: bounds and reading (`ModSr2Hub2PlanQCoreGRLM`)

Prefix `sr2h2qcgrl`. The extent `4n + n·(n² + 1 + n²q + 2n²)` and the need of pass L, the time
bound `≤ 10⁶ · 2^{⌊2.7 L⌋}` (`nOut ≤ 2^{⌊0.35 L⌋}`, `q ≤ 16 · 2^{⌊0.3193 L⌋}`), the sub table
read from region A (`sr2h2qcgrl_sub`), the monotone root offsets (`sr2h2qcgrl_lo_le`), and the
donor list as a filter over all cells (`sr2h2qcgrl_don_eq`).
-/

namespace APSPResearch.Modular.SharedRows

open Light ThreeSumApsp

/-! ## 1. Extent, need -/

def sr2h2qcgrlExt (ps : List ℕ) : ℕ :=
  4 * ps.getD 0 0 + ps.getD 0 0 * (ps.getD 0 0 * ps.getD 0 0 + 1 +
    ps.getD 0 0 * ps.getD 0 0 * ps.getD 1 0 + 2 * (ps.getD 0 0 * ps.getD 0 0))

def sr2h2qcgrlNeed (ps : List ℕ) : Need :=
  ⟨sr2h2qcgrlExt ps + 100, sr2h2qcgrlExt ps + 1, 4⟩

theorem sr2h2qcgrl_getD1_le (ps : List ℕ) : ps.getD 1 0 + 1 ≤ (ps.map (· + 1)).prod := by
  match ps with
  | [] => simp
  | [x] => simp
  | x :: y :: t =>
    simp only [List.getD_cons_succ, List.getD_cons_zero, List.map_cons, List.prod_cons]
    have : 1 ≤ (t.map (· + 1)).prod := by
      apply List.one_le_prod_of_one_le
      intro z hz; simp only [List.mem_map] at hz; obtain ⟨u, _, rfl⟩ := hz; omega
    have h1 : y + 1 ≤ (y + 1) * (t.map (· + 1)).prod := Nat.le_mul_of_pos_right _ this
    have h2 : (y + 1) * (t.map (· + 1)).prod ≤ (x + 1) * ((y + 1) * (t.map (· + 1)).prod) :=
      Nat.le_mul_of_pos_left _ (by omega)
    exact h1.trans h2

theorem sr2h2qcgrl_ext_le (ps : List ℕ) : sr2h2qcgrlExt ps + 100 ≤ polyBound 10 4 ps := by
  unfold polyBound sr2h2qcgrlExt
  have h0 := sr2h2qcgrq_getD_le ps
  have h1 := sr2h2qcgrl_getD1_le ps
  generalize (ps.map (· + 1)).prod = P at *
  generalize ps.getD 0 0 = n at *
  generalize ps.getD 1 0 = q at *
  have hn : n ≤ P := by omega
  have hq : q ≤ P := by omega
  have hP : 1 ≤ P := by omega
  have a1 : n * n * n ≤ P * P * P * P := by
    have := Nat.mul_le_mul (Nat.mul_le_mul hn hn) hn
    have : P * P * P ≤ P * P * P * P := Nat.le_mul_of_pos_right _ hP
    omega
  have a2 : n * (n * n * q) ≤ P * P * P * P := by
    have := Nat.mul_le_mul hn (Nat.mul_le_mul (Nat.mul_le_mul hn hn) hq)
    nlinarith
  have a3 : n ≤ P * P * P * P := by
    have : P ≤ P * P := Nat.le_mul_of_pos_right _ hP
    have : P * P ≤ P * P * P := Nat.le_mul_of_pos_right _ hP
    have : P * P * P ≤ P * P * P * P := Nat.le_mul_of_pos_right _ hP
    omega
  have a4 : 1 ≤ P * P * P * P := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hP hP) hP) hP
    simpa using this
  have e : P ^ 4 = P * P * P * P := by ring
  rw [e]
  have : n * (n * n + 1 + n * n * q + 2 * (n * n)) =
      3 * (n * n * n) + n * (n * n * q) + n := by ring
  norm_num
  omega

theorem sr2h2qcgrl_need_poly : PolyNeedN sr2h2qcgrlNeed := by
  refine ⟨10, 4, fun ps => ?_⟩
  have h := sr2h2qcgrl_ext_le ps
  have : 2 ^ 10 ≤ polyBound 10 4 ps := by
    unfold polyBound
    have : 1 ≤ (ps.map (· + 1)).prod ^ 4 := Nat.one_le_pow _ _ (by
      have := sr2h2qcgrq_getD_le ps; omega)
    nlinarith
  simp only [sr2h2qcgrlNeed]
  omega

theorem sr2h2qcgrl_ext_poly : ∃ s k : ℕ, ∀ ps, sr2h2qcgrlExt ps ≤ polyBound s k ps :=
  ⟨10, 4, fun ps => by have := sr2h2qcgrl_ext_le ps; omega⟩

/-! ## 2. Time -/

theorem sr2h2qcgrl_time_le {n q nOut : ℕ} (hn : 1 ≤ n) (hq1 : 1 ≤ q)
    (hq : q ≤ 16 * 2 ^ (Nat.log2 n * 799647887 / 2500000000))
    (hO : nOut ≤ 2 ^ (Nat.log2 n * 35 / 100)) :
    nOut * (n * (n * (40 * q + 128) + 14) + 40 + (n * (n * 68 + 14) + 30) + 100 + 28) + 100 ≤
      sr2plBudget 1000000 0 (27 / 10) n := by
  unfold sr2plBudget srExpSizeExact
  rw [srDyadicExpExact_of_num_den (Nat.log2 n) (num := 27) (den := 10)
    (by norm_num [Rat.num_div_eq_of_coprime]) (by norm_num [Rat.den_div_eq_of_coprime])]
  simp only [pow_zero, mul_one]
  generalize hL : Nat.log2 n = L at *
  have hn2 : n < 2 ^ (L + 1) := hL ▸ Nat.lt_log2_self
  have hnn : n * n ≤ 4 * 2 ^ (2 * L) := by
    have := Nat.mul_le_mul hn2.le hn2.le
    have e : 2 ^ (L + 1) * 2 ^ (L + 1) = 4 * 2 ^ (2 * L) := by ring
    omega
  have hE : 2 ^ (L * 35 / 100) * 2 ^ (2 * L) * 2 ^ (L * 799647887 / 2500000000) ≤
      2 ^ (L * 27 / 10) := by
    rw [← pow_add, ← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have key : nOut * (n * n * q) ≤ 64 * 2 ^ (L * 27 / 10) := by
    calc nOut * (n * n * q) ≤ 2 ^ (L * 35 / 100) *
          (4 * 2 ^ (2 * L) * (16 * 2 ^ (L * 799647887 / 2500000000))) :=
          Nat.mul_le_mul hO (Nat.mul_le_mul hnn hq)
      _ = 64 * (2 ^ (L * 35 / 100) * 2 ^ (2 * L) * 2 ^ (L * 799647887 / 2500000000)) := by
          ring
      _ ≤ 64 * 2 ^ (L * 27 / 10) := Nat.mul_le_mul_left 64 hE
  have h1 : n * n ≤ n * n * q := Nat.le_mul_of_pos_right _ hq1
  have h2 : n ≤ n * n := Nat.le_mul_of_pos_right _ hn
  have h3 : 1 ≤ n * n := by simpa using Nat.mul_le_mul hn hn
  have hin : n * (n * (40 * q + 128) + 14) + 40 + (n * (n * 68 + 14) + 30) + 100 + 28 ≤
      500 * (n * n * q) := by
    have e : n * (n * (40 * q + 128) + 14) + 40 + (n * (n * 68 + 14) + 30) + 100 + 28 =
        40 * (n * n * q) + 196 * (n * n) + 28 * n + 198 := by ring
    rw [e]; omega
  have := Nat.mul_le_mul_left nOut hin
  have e3 : 1 ≤ 2 ^ (L * 27 / 10) := Nat.one_le_two_pow
  have e4 : nOut * (500 * (n * n * q)) = 500 * (nOut * (n * n * q)) := by ring
  clear * - this e4 key e3
  generalize 2 ^ (L * 27 / 10) = E at *
  generalize nOut * (n * n * q) = X at *
  generalize nOut * (n * (n * (40 * q + 128) + 14) + 40 + (n * (n * 68 + 14) + 30) + 100 + 28) = A
    at *
  generalize nOut * (500 * (n * n * q)) = B at *
  omega

/-! ## 3. Reading region A -/

/-- The sub table of region A lies inside the region. -/
theorem sr2h2qcgrl_sub {E : Sr2PlanEnv} {nPools : ℕ} {A : Sr2h2qcSub E nPools} {μ : ℕ → ℤ}
    {S R : ℕ} (h : Sr2h2qcLoc (Sr2h2qcSubAt A S) μ S R) :
    ∃ SUB : ℕ, μ (S + 1) = (SUB : ℤ) ∧
      (∀ j : Fin E.x.n, μ (SUB + j.val) = ((A.sub j).val : ℤ)) ∧ SUB + E.x.n ≤ R ∧ S + 1 < R := by
  obtain ⟨SUB, -, -, -, e1, -, -, hs, -, -⟩ := sr2h2qc_loc_now h
  let μ'' : ℕ → ℤ := fun a => if S ≤ a ∧ a < R then μ a else -1
  obtain ⟨SUB', -, -, -, f1, -, -, fs, -, -⟩ := h μ'' fun a h1 h2 => by simp [μ'', h1, h2]
  have hS1 : S + 1 < R := by
    by_contra hc
    have : μ'' (S + 1) = -1 := by simp only [μ'']; rw [if_neg (by omega)]
    rw [this] at f1; omega
  refine ⟨SUB, e1, hs, ?_, hS1⟩
  have : μ'' (S + 1) = μ (S + 1) := by simp only [μ'']; rw [if_pos (by omega)]
  rw [this, e1] at f1
  have hF : SUB' = SUB := by exact_mod_cast f1.symm
  subst hF
  by_contra hc
  have hn := A.hn
  have := fs ⟨E.x.n - 1, by omega⟩
  have h2 : μ'' (SUB' + (E.x.n - 1)) = -1 := by simp only [μ'']; rw [if_neg (by omega)]
  simp only at this
  rw [h2] at this; omega

/-! ## 4. The root offsets -/

theorem sr2h2qcgrl_lo_le {lo : ℕ → ℕ} {N : ℕ} (h : ∀ c < N, lo c ≤ lo (c + 1)) :
    ∀ c ≤ N, lo c ≤ lo N := by
  intro c hc
  revert h
  induction N, hc using Nat.le_induction with
  | base => intro _; exact le_rfl
  | succ m hcm ih =>
    intro h
    exact (ih (fun c hc => h c (by omega))).trans (h m (by omega))

/-! ## 5. Donors -/

/-- The donors of a bin are the cells at which the offsets grow. -/
theorem sr2h2qcgrl_don_eq {n : ℕ} (keep : ℕ → Bool) (sl : ℕ → List ℤ) (D : Sr2h2qcgrlD)
    (hn : D.n = n) (hk : ∀ c < n * n, D.kp c = keep c) (hs : ∀ c < n * n, D.wd c = sl c) :
    ((List.range n).flatMap fun v =>
      ((List.range n).filter fun j => keep (v * n + j) && !(sl (v * n + j)).isEmpty).map
        fun j => v * n + j) = sr2h2qcgrlDC D.of (n * n) := by
  rw [sr2h2qcgrl_flat (fun c => keep c && !(sl c).isEmpty) n n]
  unfold sr2h2qcgrlDC
  apply List.filter_congr
  intro c hc
  have hc' := List.mem_range.1 hc
  rw [D.of_succ c]
  unfold Sr2h2qcgrlD.ln
  rw [hk c hc', hs c hc']
  cases keep c <;> cases h : sl c <;> simp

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
# Hub planner core, stage G RAM, pass L: the library (`ModSr2Hub2PlanQCoreGRL`)

Prefix `sr2h2qcgrl`. **`sr2h2qcgr_L_done : type_of% @sr2h2qcgr_L`.**

Code `[sr2h2qcgrlTop, sr2h2qcgrlBin, sr2h2qcgrlCells, sr2h2qcgrlDon, sr2h2qcgrlScan]` (top at
`o`). The run is `sr2h2qcgrl_top_ends` (ModSr2Hub2PlanQCoreGRLT) on the data `sr2h2qcgrlD0`: the
root CSR (`E.csr`, read in the current memory through `μ = μ2` below `TALLY_CTX + 32`), the outer
bins of the points (`PtsAt` at `RF`) and the sub table of region A. Bounds: ModSr2Hub2PlanQCoreGRLM.
-/

namespace APSPResearch.Modular.SharedRows

open Light ThreeSumApsp

def sr2h2qcgrlCode (o : ℕ) : List Stmt :=
  [sr2h2qcgrlTop (o + 1), sr2h2qcgrlBin (o + 2) (o + 3), sr2h2qcgrlCells (o + 4), sr2h2qcgrlDon,
    sr2h2qcgrlScan]

/-- The data of pass L. -/
def sr2h2qcgrlD0 (E : Sr2PlanEnv) {nSub : ℕ} (Fr : Sr2hpxFr E nSub)
    (sub : Fin E.x.n → Fin nSub) : Sr2h2qcgrlD where
  n := E.x.n
  LVAL := E.csr.L_VAL
  Q := E.x.q
  b := 0
  lo := E.csr.lOff
  ou := fun v j => if h : v < E.x.n ∧ j < E.x.n then (Fr.outer (⟨v, h.1⟩, sub ⟨j, h.2⟩)).val else 0
  μ := E.μ2

section Facts

variable {E : Sr2PlanEnv} {nSub : ℕ} (Fr : Sr2hpxFr E nSub) (sub : Fin E.x.n → Fin nSub)

theorem sr2h2qcgrl_kp (hq : E.x.q = 2 ^ E.w) (b : ℕ) :
    ∀ c < E.x.n * E.x.n, (sr2h2qcgrlDb (sr2h2qcgrlD0 E Fr sub) b).kp c = sr2h2qcgrKeep Fr sub b c := by
  intro c hc
  unfold Sr2h2qcgrlD.kp sr2h2qcgrKeep
  rw [dif_pos hc]
  have h1 : c / E.x.n < E.x.n := Nat.div_lt_of_lt_mul hc
  have h2 : c % E.x.n < E.x.n := Nat.mod_lt _ (sr2h2qcgr_npos E hc)
  simp only [sr2h2qcgrlDb, sr2h2qcgrlD0, dif_pos (And.intro h1 h2)]
  rfl

theorem sr2h2qcgrl_wd (hq : E.x.q = 2 ^ E.w) (b : ℕ) :
    ∀ c < E.x.n * E.x.n, (sr2h2qcgrlDb (sr2h2qcgrlD0 E Fr sub) b).wd c = sr2h2qcgrSl E c := by
  intro c _
  unfold Sr2h2qcgrlD.wd sr2h2qcgrSl sr2h2qcgrlF
  simp only [sr2h2qcgrlDb, sr2h2qcgrlD0]
  congr 1
  · funext t; congr 1

theorem sr2h2qcgrl_of (hq : E.x.q = 2 ^ E.w) (b : ℕ) :
    ∀ idx ≤ E.x.n * E.x.n,
      (sr2h2qcgrlDb (sr2h2qcgrlD0 E Fr sub) b).of idx = sr2h2qcgrLOff Fr sub b idx := by
  intro idx hidx
  unfold Sr2h2qcgrlD.of sr2h2qcgrLOff
  apply Finset.sum_congr rfl
  intro c hc
  have hc' : c < E.x.n * E.x.n := by have := Finset.mem_range.1 hc; omega
  unfold Sr2h2qcgrlD.ln sr2h2qcgrLen
  rw [sr2h2qcgrl_kp Fr sub hq b c hc', sr2h2qcgrl_wd Fr sub hq b c hc']

end Facts

set_option maxHeartbeats 8000000 in
/-- **Pass L, the bin CSRs and donors.** -/
theorem sr2h2qcgr_L_done : stub_pi% @sr2h2qcgr_L.stmt := by
  intro M hM
  obtain ⟨N1, hN1⟩ := sr2h2qc_nOut_done M hM
  refine ⟨sr2h2qcgrlCode, 0, N1, 1000000, 0, 27 / 10, sr2h2qcgrlNeed, sr2h2qcgrlExt,
    sr2h2qcgrl_need_poly, sr2h2qcgrl_ext_poly, by norm_num, by norm_num, ?_⟩
  intro Prog o hAt planNeed E hOk d nPools POOL_IN BASE p μ0 hpre hBASE
  intro μ TF RA RB RC RD RE RF R1 A φ Fr ξ Tb hctx h1 hPloc hnd
  have p0 : Prog[o + 0]? = some (sr2h2qcgrlTop (o + 1)) := by
    simpa [sr2h2qcgrlCode] using hAt 0 (by simp [sr2h2qcgrlCode])
  have p1 : Prog[o + 1]? = some (sr2h2qcgrlBin (o + 2) (o + 3)) := by
    simpa [sr2h2qcgrlCode] using hAt 1 (by simp [sr2h2qcgrlCode])
  have p2 : Prog[o + 2]? = some (sr2h2qcgrlCells (o + 4)) := by
    simpa [sr2h2qcgrlCode] using hAt 2 (by simp [sr2h2qcgrlCode])
  have p3 : Prog[o + 3]? = some sr2h2qcgrlDon := by
    simpa [sr2h2qcgrlCode] using hAt 3 (by simp [sr2h2qcgrlCode])
  have p4 : Prog[o + 4]? = some sr2h2qcgrlScan := by
    simpa [sr2h2qcgrlCode] using hAt 4 (by simp [sr2h2qcgrlCode])
  set Fx : Sr2hpxFr E A.nSub := { Fr with ξ := ξ } with hFx
  have eFO : Fx.F.nOut = Fr.F.nOut := rfl
  set D0 := sr2h2qcgrlD0 E Fx A.sub with hD0
  -- limits
  have hw := hnd.word
  have hc := hnd.cells
  have hsw := hnd.space
  have hdp := hnd.depth
  simp only [sr2h2qcgrlNeed, sr2h2qcgrlExt, List.getD_cons_zero, List.getD_cons_succ] at hw hc hdp
  -- the context
  have hA := hctx.1.1.1.1.1
  have hAOK := hA.2.1
  have hBlo := hA.2.2.1
  have o1 := hctx.1.1.1.1.2.1
  have o2 := hctx.1.1.1.2.1
  have o3 := hctx.1.1.2.1
  have o4 := hctx.1.2.1
  have o5 := hctx.2.1
  have hn := A.hn
  have hlay := hOk.hcsrLay
  have hl7 := hOk.hl7
  have hl6 := hOk.hl6
  have hl5 := hOk.hl5
  have hl4 := hOk.hl4
  have hl3 := hOk.hl3
  have hl2 := hOk.hl2
  have hl1 := hOk.hl1
  have hq := hOk.hq
  have hTB : E.ctx.TALLY_CTX + 32 ≤ BASE := by omega
  have hstat : ∀ a, a < E.ctx.TALLY_CTX + 32 → μ a = E.μ2 a := fun a ha => by
    rw [hA.1 a (by omega)]; exact hpre.2.2.2.1 a ((hOk.hstat a).2 ha)
  obtain ⟨-, -, -, -, -, -, -, c7, c8, -, -, -, -, -, -, -, c16, c17, -⟩ := hOk.hctx
  have eN : μ (E.ctx.TALLY_CTX + 7) = (D0.n : ℤ) := by rw [hstat _ (by omega)]; exact c7
  have eQ : μ (E.ctx.TALLY_CTX + 8) = (D0.Q : ℤ) := by rw [hstat _ (by omega)]; exact c8
  have eL : μ (E.ctx.TALLY_CTX + 16) = (E.csr.L_OFF : ℤ) := by rw [hstat _ (by omega)]; exact c16
  have eV : μ (E.ctx.TALLY_CTX + 17) = (D0.LVAL : ℤ) := by rw [hstat _ (by omega)]; exact c17
  obtain ⟨SUB, eU, hsubv, hSUBlt, hS1⟩ := sr2h2qcgrl_sub hA.2.2.2
  obtain ⟨-, -, -, s0, -⟩ := sr2h2qc_loc_now hA.2.2.2
  obtain ⟨FRM, f0, f11, f11lt⟩ := sr2h2qcgrq_frm hctx.1.1.1.2.2.2.2
  have hPts := sr2h2qc_loc_now hPloc
  have hO := hN1 N1 planNeed E le_rfl hOk nPools (A.sel M φ { Fr with ξ := ξ }) A.orig
    (hctx.1.1.1.2.2.1 ξ)
  have hOn : Fr.F.nOut ≤ E.x.n := sr2h2qcgrq_nOut_le_n hn hO
  -- the root offsets
  have hqq : E.x.n * E.x.n * 2 ^ E.w = E.x.n * E.x.n * E.x.q := by rw [hq]
  have hmono0 : ∀ c < E.x.n * E.x.n, E.csr.lOff c ≤ E.csr.lOff (c + 1) := E.csr.hlOff_mono
  have hloN := sr2h2qcgrl_lo_le hmono0
  let sb : ℕ → ℕ := fun j => if h : j < E.x.n then (A.sub ⟨j, h⟩).val else 0
  have hsb : ∀ (j : ℕ) (h : j < E.x.n), sb j = (A.sub ⟨j, h⟩).val := fun j h => by
    simp only [sb, dif_pos h]
  have hcl : ∀ v < E.x.n, ∀ j < E.x.n, RF + v * A.nSub + sb j < R1 := fun v hv j hj => by
    rw [hsb j hj]
    have := sr2h2qcgrq_cell_lt hv (A.sub ⟨j, hj⟩).isLt
    have : E.x.n * A.nSub ≤ 3 * (E.x.n * A.nSub) := by omega
    omega
  have hSzM : Fr.F.nOut * sr2h2qcgrlSzM E.x.n E.x.q ≤ E.x.n * sr2h2qcgrlSzM E.x.n E.x.q :=
    Nat.mul_le_mul_right _ hOn
  have hqx : E.x.q ≤ E.x.n * (E.x.n * E.x.n + 1 + E.x.n * E.x.n * E.x.q +
      2 * (E.x.n * E.x.n)) := by
    have a : E.x.q ≤ E.x.n * E.x.n * E.x.q := Nat.le_mul_of_pos_left _ (by positivity)
    have b : E.x.n * E.x.n * E.x.q ≤ E.x.n * (E.x.n * E.x.n * E.x.q) :=
      Nat.le_mul_of_pos_left _ hn
    have c : E.x.n * (E.x.n * E.x.n * E.x.q) ≤ E.x.n * (E.x.n * E.x.n + 1 +
        E.x.n * E.x.n * E.x.q + 2 * (E.x.n * E.x.n)) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hq1 : 1 ≤ E.x.q := by
    have := hOk.hwinLo; unfold srQWinLo2 at this; have := @Nat.one_le_two_pow (srQWinExp2 E.x.n)
    omega
  have hT := sr2h2qcgrl_time_le hn hq1 (by
    have := hOk.hwinHi; unfold srQWinLo2 srQWinExp2 at this; exact this) hO
  have hfr : sr2h2qcArgs E nPools POOL_IN BASE [RA, RB, RC, RD, RE, RF, R1] =
      [(E.ctx.TALLY_CTX : ℤ), nPools, POOL_IN, BASE, RA, RB, RC, RD, RE, RF, R1] := by
    simp [sr2h2qcArgs]
  refine Meets.of_body p0 ?_
  rw [hfr]
  have hlo_le := sr2h2q_lOff_le E.csr (E.x.n * E.x.n) le_rfl
  have hLay := hlay
  have nn1 : 0 < E.x.n * E.x.n := Nat.mul_pos hn hn
  have k1 : ∀ j < E.x.n, μ (SUB + j) = (sb j : ℤ) := fun j hj => by
    rw [hsb j hj]; exact hsubv ⟨j, hj⟩
  have k2 : ∀ b, ∀ v < E.x.n, ∀ j < E.x.n,
      μ (RF + v * A.nSub + sb j) = ((sr2h2qcgrlDb D0 b).ou v j : ℤ) ∧
        RF + v * A.nSub + sb j < R1 := fun b v hv j hj => ⟨by
    rw [hsb j hj]
    have h0 := (hPts ⟨v, hv⟩ (A.sub ⟨j, hj⟩)).1
    show μ _ = ((if h : v < E.x.n ∧ j < E.x.n then
      (Fx.outer (⟨v, h.1⟩, A.sub ⟨j, h.2⟩)).val else 0 : ℕ) : ℤ)
    rw [dif_pos ⟨hv, hj⟩]; exact h0, hcl v hv j hj⟩
  have k3 : ∀ c ≤ E.x.n * E.x.n, μ (E.csr.L_OFF + c) = (E.csr.lOff c : ℤ) := fun c hc => by
    rw [hstat (E.csr.L_OFF + c) (by omega)]; exact E.csr.hlOff_mem c hc
  have k4 : ∀ c < E.x.n * E.x.n, E.csr.lOff c ≤ E.csr.lOff (c + 1) ∧
      E.csr.lOff (c + 1) ≤ E.csr.lOff (E.x.n * E.x.n) :=
    fun c hc => ⟨hmono0 c hc, hloN (c + 1) hc⟩
  have k5 : ∀ c < E.x.n * E.x.n, E.csr.lOff (c + 1) - E.csr.lOff c ≤ E.x.q := fun c hc => by
    have h1' : c / E.x.n < E.x.n := Nat.div_lt_of_lt_mul hc
    have h2' : c % E.x.n < E.x.n := Nat.mod_lt _ hn
    have := E.csr.hl_len ⟨c / E.x.n, h1'⟩ ⟨c % E.x.n, h2'⟩
    rw [Nat.div_add_mod' c E.x.n] at this
    rw [hq]; exact this
  have k6 : ∀ a < E.csr.L_VAL + E.csr.lOff (E.x.n * E.x.n), μ a = E.μ2 a := fun a ha =>
    hstat a (by omega)
  have kl5 : R1 + 4 * Fr.F.nOut + Fr.F.nOut * sr2h2qcgrlSzM E.x.n E.x.q ≤ E.lim.space := by
    unfold sr2h2qcgrlSzM at hSzM ⊢; omega
  have kQ : (E.x.q : ℤ) ≤ E.lim.word := by
    have : E.x.q ≤ E.lim.space := by omega
    have : (E.x.q : ℤ) ≤ E.lim.space := by exact_mod_cast this
    omega
  have kT : sr2h2qcgrlTopT E.x.n E.x.q Fr.F.nOut ≤
      sr2plBudget 1000000 0 (27 / 10) E.x.n := by
    unfold sr2h2qcgrlTopT sr2h2qcgrlBinT sr2h2qcgrlCellsT sr2h2qcgrlDonT
    exact hT.trans le_rfl
  have kd : d + 3 + 3 < E.lim.depth := by omega
  have kw : (100 : ℤ) ≤ E.lim.word := by omega
  have m1 : E.ctx.TALLY_CTX + 17 < E.lim.space := by omega
  have m2 : BASE + 6 < E.lim.space := by omega
  have m3 : RB < E.lim.space := by omega
  have m4 : FRM + 11 < E.lim.space := by omega
  have kl1 : SUB + E.x.n ≤ R1 := by omega
  have kl2 : E.csr.L_OFF + E.x.n * E.x.n < R1 := by omega
  have kl3 : E.csr.L_VAL + E.csr.lOff (E.x.n * E.x.n) ≤ R1 := by omega
  refine (sr2h2qcgrl_top_ends (lim := E.lim) (d := d + 3) p4 p2 p3 p1 kd hsw kw
    D0 (TC := E.ctx.TALLY_CTX) (BASE := BASE) (RB := RB) (RF := RF) (R1 := R1)
    (nSub := A.nSub) (SUB := SUB) (FRM := FRM) (nOut := Fr.F.nOut) (LOFF := E.csr.L_OFF) sb
    eN s0 (by rw [show BASE + 6 = BASE + 5 + 1 by omega]; exact eU) f0 f11 eL eV eQ
    m1 m2 m3 m4 k1 k2 k3 k4 k5 k6 kl1 kl2 kl3 kl5 kQ kT).mono le_rfl ?_
  rintro σ ⟨h0, hbin, hk⟩
  have hcN : sr2h2qcgrlCur D0 (R1 + 4 * Fr.F.nOut) Fr.F.nOut ≤
      R1 + 4 * Fr.F.nOut + Fr.F.nOut * sr2h2qcgrlSzM E.x.n E.x.q :=
    sr2h2qcgrl_cur_le D0 (R1 + 4 * Fr.F.nOut) k5 Fr.F.nOut
  set cur := sr2h2qcgrlCur D0 (R1 + 4 * Fr.F.nOut) with hcur
  have hcS : ∀ b, R1 + 4 * Fr.F.nOut ≤ cur b := fun b => sr2h2qcgrl_cur_mono D0 _ (Nat.zero_le b)
  have hcM : ∀ b ≤ Fr.F.nOut, cur b ≤ cur Fr.F.nOut := fun b hb => sr2h2qcgrl_cur_mono D0 _ hb
  have hcs : ∀ b, cur (b + 1) = cur b + sr2h2qcgrlSz (sr2h2qcgrlDb D0 b) := fun b => rfl
  have hDof : ∀ b, (sr2h2qcgrlDb D0 b).of (E.x.n * E.x.n) ≤ E.x.n * E.x.n * E.x.q := fun b => by
    have := (sr2h2qcgrlDb D0 b).of_le k5 (E.x.n * E.x.n) le_rfl
    exact this
  refine ⟨cur Fr.F.nOut, cur, fun b => cur b + E.x.n * E.x.n + 1,
    fun b => cur b + E.x.n * E.x.n + 1 + (sr2h2qcgrlDb D0 b).of (E.x.n * E.x.n),
    ⟨h0, by have := hcS Fr.F.nOut; omega, by
      unfold sr2h2qcgrlExt
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      unfold sr2h2qcgrlSzM at hcN hSzM; omega, hk⟩, fun μ'' hag => ?_⟩
  intro b hb
  have hb' : b < Fr.F.nOut := hb
  obtain ⟨e0, e1, e2, e3, e4, e5, e6⟩ := hbin b hb'
  have hsbM := hcM (b + 1) hb'
  have hcSb := hcS b
  have hcN' := hcS Fr.F.nOut
  have hDon := sr2h2qcgrl_don_eq (sr2h2qcgrKeep Fx A.sub b) (sr2h2qcgrSl E)
    (sr2h2qcgrlDb D0 b) rfl (sr2h2qcgrl_kp Fx A.sub hq b) (sr2h2qcgrl_wd Fx A.sub hq b)
  have hOf : ∀ idx ≤ E.x.n * E.x.n, (sr2h2qcgrlDb D0 b).of idx = sr2h2qcgrLOff Fx A.sub b idx :=
    sr2h2qcgrl_of Fx A.sub hq b
  have hDon' : sr2h2qcgrDon Fx A.sub b = sr2h2qcgrlDC (sr2h2qcgrlDb D0 b).of (E.x.n * E.x.n) := by
    unfold sr2h2qcgrDon; exact hDon
  have hof := hOf (E.x.n * E.x.n) le_rfl
  have hsz : cur (b + 1) = cur b + (E.x.n * E.x.n + 1 + (sr2h2qcgrlDb D0 b).of (E.x.n * E.x.n) +
      2 * (sr2h2qcgrDon Fx A.sub b).length) := by
    rw [hcs b, hDon']; rfl
  have hn2 : E.x.n * E.x.n < E.x.n * E.x.n + 1 := Nat.lt_succ_self _
  have hnn' : ∀ a, a < R1 + 4 * Fr.F.nOut → R1 ≤ a → a < cur Fr.F.nOut := fun a h1 h2 => by
    have := hcS Fr.F.nOut; omega
  have e1' : μ'' (R1 + 4 * b + 1) = ((cur b + E.x.n * E.x.n + 1 : ℕ) : ℤ) := by
    rw [hag (R1 + 4 * b + 1) (by omega) (by omega)]; exact e1
  have i7 : cur b + E.x.n * E.x.n + 1 + sr2h2qcgrLOff Fx A.sub b (E.x.n * E.x.n) ≤
      cur b + E.x.n * E.x.n + 1 + (sr2h2qcgrlDb D0 b).of (E.x.n * E.x.n) :=
    le_of_eq (by rw [hof])
  have i8 : cur b + E.x.n * E.x.n + 1 + (sr2h2qcgrlDb D0 b).of (E.x.n * E.x.n) +
      2 * (sr2h2qcgrDon Fx A.sub b).length ≤ cur Fr.F.nOut := by omega
  refine ⟨?_, e1', ?_, ?_, hcSb, le_rfl, i7, i8, fun idx hidx => ?_,
    fun c hc hkc k hk => ?_, fun k hk => ?_⟩
  · rw [hag (R1 + 4 * b) (by omega) (by omega)]; exact e0
  · rw [hag (R1 + 4 * b + 2) (by omega) (by omega)]; exact e2
  · rw [hag (R1 + 4 * b + 3) (by omega) (by omega), hDon']; exact e3
  · rw [hag (cur b + idx) (by omega) (by omega), e4 idx hidx, hOf idx hidx]
  · have hw' := sr2h2qcgrl_wd Fx A.sub hq b c hc
    have hkp' : (sr2h2qcgrlDb D0 b).kp c = true := by
      rw [sr2h2qcgrl_kp Fx A.sub hq b c hc]; exact hkc
    have hk' : k < ((sr2h2qcgrlDb D0 b).wd c).length := by rw [hw']; exact hk
    have ev : σ.mem (cur b + E.x.n * E.x.n + 1 + (sr2h2qcgrlDb D0 b).of c + k) =
        ((sr2h2qcgrlDb D0 b).wd c)[k] := e5 c hc hkp' k hk'
    have es := (sr2h2qcgrlDb D0 b).of_succ c
    have em := (sr2h2qcgrlDb D0 b).of_mono (show c + 1 ≤ E.x.n * E.x.n by omega)
    unfold Sr2h2qcgrlD.ln at es; rw [if_pos hkp'] at es
    have hlt : k < ((sr2h2qcgrlDb D0 b).wd c).length := hk'
    rw [← hOf c hc.le,
      hag (cur b + E.x.n * E.x.n + 1 + (sr2h2qcgrlDb D0 b).of c + k) (by omega) (by omega), ev]
    exact List.getElem_of_eq hw' _
  · have hk' : k < (sr2h2qcgrlDC (sr2h2qcgrlDb D0 b).of (E.x.n * E.x.n)).length := by
      rw [← hDon']; exact hk
    obtain ⟨ev1, ev2⟩ := e6 k hk'
    have hg : (sr2h2qcgrDon Fx A.sub b)[k] =
        (sr2h2qcgrlDC (sr2h2qcgrlDb D0 b).of (E.x.n * E.x.n))[k] := List.getElem_of_eq hDon' _
    rw [hg]
    exact ⟨by rw [hag (cur b + E.x.n * E.x.n + 1 + (sr2h2qcgrlDb D0 b).of (E.x.n * E.x.n) + 2 * k)
      (by omega) (by omega)]; exact ev1,
      by rw [hag (cur b + E.x.n * E.x.n + 1 + (sr2h2qcgrlDb D0 b).of (E.x.n * E.x.n) + 2 * k + 1)
      (by omega) (by omega)]; exact ev2⟩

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
# Shared-rows 2.8532298, S1c done: polynomial bounds on the values (`ModSr2CapRecDoneBnd`)

Pure `ℕ` bounds on the values `sr2ctpV …` of the capped solver in terms of one scale `T ≥ 1`
that dominates `N, numR, numJ, 2^w, R, Ltot, Cp` and with `2^eA, 2^eB ≤ T^3`, `2^log2 N ≤ T`
(`Sr2cpbVB`); and the `U`-level row bound `NR ≤ numR (17 numJ + 3) + 2 Ltot + 2`.
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2cpb_mul {a b c d i j T : ℕ} (ha : a ≤ c * T ^ i) (hb : b ≤ d * T ^ j) :
    a * b ≤ c * d * T ^ (i + j) := by
  calc a * b ≤ (c * T ^ i) * (d * T ^ j) := Nat.mul_le_mul ha hb
    _ = c * d * T ^ (i + j) := by rw [pow_add]; ring


theorem sr2cpb_two_pow_log2 {x : ℕ} (hx : x ≠ 0) : 2 ^ (Nat.log2 x + 1) ≤ 2 * x := by
  rw [pow_succ]; have := Nat.log2_self_le hx; omega

theorem sr2cpb_log2_le (x : ℕ) : Nat.log2 x ≤ x := by
  rcases Nat.eq_zero_or_pos x with h | h
  · subst h; simp
  · have h1 := Nat.log2_self_le (Nat.pos_iff_ne_zero.mp h)
    have h2 : Nat.log2 x < 2 ^ Nat.log2 x := Nat.lt_two_pow_self
    omega

/-- `2^Bb ≤ 17 numJ + 3`. -/
theorem sr2cpb_P2B (eB ew Kc numJ : ℕ) :
    2 ^ sr2cpBb (sr2cpM eB ew numJ) (sr2cpK Kc numJ) ≤ 17 * numJ + 3 := by
  have hm : 2 ^ sr2cpM eB ew numJ ≤ numJ + 1 := sr2cp_Mx_le
  have hK : sr2cpK Kc numJ ≤ numJ := min_le_right _ _
  have h8 := sr2cpb_two_pow_log2 (x := 8 * sr2cpK Kc numJ + 1) (by omega)
  unfold sr2cpBb
  rcases le_total (sr2cpM eB ew numJ) (Nat.log2 (8 * sr2cpK Kc numJ + 1) + 1) with h | h
  · rw [max_eq_right h]; omega
  · rw [max_eq_left h]; omega

/-- `L ≤ Bb + numJ + 2` and `2^L ≤ 2^Bb + 2 numJ + 6`. -/
theorem sr2cpb_L (Bb numJ : ℕ) :
    sr2cpL Bb numJ ≤ Bb + numJ + 2 ∧ 2 ^ sr2cpL Bb numJ ≤ 2 ^ Bb + 2 * numJ + 6 := by
  have h1 := sr2cpb_log2_le (numJ + 1)
  have h2 := sr2cpb_two_pow_log2 (x := numJ + 1) (by omega)
  unfold sr2cpL
  refine ⟨?_, ?_⟩
  · apply max_le (max_le (by omega) (by omega)) (by omega)
  · rcases le_total (max Bb (Nat.log2 (numJ + 1) + 1)) 2 with h | h
    · rw [max_eq_right h]; norm_num
    · rw [max_eq_left h]
      rcases le_total Bb (Nat.log2 (numJ + 1) + 1) with h' | h'
      · have := Nat.two_pow_pos Bb
        rw [max_eq_right h']; omega
      · rw [max_eq_left h']; omega

/-- `2^(eA + n/Q + 1) ≤ 2 · 2^eA · 2^n`. -/
theorem sr2cpb_Amax (eA n Q : ℕ) : sr2cpAmax eA n Q ≤ 2 * 2 ^ eA * 2 ^ n := by
  unfold sr2cpAmax
  have : 2 ^ (n / Q) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (Nat.div_le_self _ _)
  rw [pow_succ, pow_add]
  calc 2 ^ eA * 2 ^ (n / Q) * 2 ≤ 2 ^ eA * 2 ^ n * 2 := by gcongr
    _ = 2 * 2 ^ eA * 2 ^ n := by ring

/-- `NR ≤ numR (17 numJ + 3) + 2 Ltot + 2` (`C0 ≥ 1`). -/
theorem sr2cpb_NR (numR numJ Ltot W2 eB ew Kc : ℕ) :
    sr2cpNR numR (2 ^ (sr2cpBb (sr2cpM eB ew numJ) (sr2cpK Kc numJ) - sr2cpM eB ew numJ)) Ltot
      (sr2cpC0 W2 eB) ≤ numR * (17 * numJ + 3) + 2 * Ltot + 2 := by
  have hP := sr2cpb_P2B eB ew Kc numJ
  have hH : 2 ^ (sr2cpBb (sr2cpM eB ew numJ) (sr2cpK Kc numJ) - sr2cpM eB ew numJ) ≤
      17 * numJ + 3 := le_trans (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)) hP
  have hd : Ltot / sr2cpC0 W2 eB ≤ Ltot := Nat.div_le_self _ _
  unfold sr2cpNR
  have := Nat.mul_le_mul_left numR hH
  omega

/-- The bounds of the values at scale `T`. -/
structure Sr2cpbVB (V : Sr2ctpV) (T SCRATCH : ℕ) : Prop where
  K : V.K ≤ T
  M : 2 ^ V.m ≤ 2 * T
  P : 2 ^ V.Bb ≤ 20 * T
  Bb : V.Bb ≤ 20 * T
  L : V.L ≤ 23 * T
  PL : 2 ^ V.L ≤ 28 * T
  H : V.H ≤ 20 * T
  C0 : V.C0 ≤ 2 * T ^ 3
  C0w : 1 ≤ V.C0
  NR : V.NR ≤ 24 * T ^ 3
  Am : V.Am ≤ 2 * T ^ 4
  X2 : V.X2 ≤ 2 ^ 19 * T ^ 5
  Mexp : V.Mexp ≤ 2 ^ 19 * T ^ 5
  Lx : ∀ c, c ≤ T → c * V.L * V.L * V.L * (Nat.log2 V.L + 2) ≤ 2 ^ 19 * T ^ 5
  X4 : V.X4 ≤ 2 ^ 38 * T ^ 10
  RK : V.RK ≤ T ^ 2
  RP : V.RP ≤ 20 * T ^ 2
  nR : V.nR ≤ T ^ 2 + 1
  CTX : V.CTX = SCRATCH + 39
  WRK : V.WRK ≤ SCRATCH + 2 ^ 40 * T ^ 10

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- **The value bounds.** -/
theorem sr2cpb_vb {N numR numJ W2 R Ltot Kc eA eB ew Q Cp SCRATCH ne T : ℕ} (hT : 1 ≤ T)
    (hN : 2 ^ Nat.log2 N ≤ T) (hR' : numR ≤ T) (hJ : numJ ≤ T) (hW : W2 ≤ T) (hCp : Cp ≤ T)
    (hCp1 : 1 ≤ Cp) (hne : ne ≤ T) (hR : R ≤ T) (hLt : Ltot ≤ T) (heA : 2 ^ eA ≤ T ^ 3)
    (heB : 2 ^ eB ≤ T ^ 3) :
    Sr2cpbVB (sr2ctpV N numR numJ W2 R Ltot Kc eA eB ew Q Cp SCRATCH ne) T SCRATCH := by
  set V := sr2ctpV N numR numJ W2 R Ltot Kc eA eB ew Q Cp SCRATCH ne with hV
  have eK : V.K = sr2cpK Kc numJ := by rw [hV]; rfl
  have em : V.m = sr2cpM eB ew numJ := by rw [hV]; rfl
  have eBb : V.Bb = sr2cpBb V.m V.K := by rw [hV]; rfl
  have eL : V.L = sr2cpL V.Bb numJ := by rw [hV]; rfl
  have eH : V.H = 2 ^ (V.Bb - V.m) := by rw [hV]; rfl
  have eC0 : V.C0 = sr2cpC0 W2 eB := by rw [hV]; rfl
  have eNR : V.NR = sr2cpNR numR V.H Ltot V.C0 := by rw [hV]; rfl
  have eAm : V.Am = sr2cpAmax eA (Nat.log2 N) Q := by rw [hV]; rfl
  have eM : V.Mexp = sr2cpMexp Cp V.L := by rw [hV]; rfl
  have enR : V.nR = sr2cpRounds R V.K := by rw [hV]; rfl
  have eRK : V.RK = R * V.K := by rw [hV]; rfl
  have eRP : V.RP = R * 2 ^ V.Bb := by rw [hV]; rfl
  have eX2 : V.X2 = 2 ^ V.Mexp := by rw [hV]; rfl
  have eX4 : V.X4 = 2 ^ (V.Mexp + V.Mexp) := by rw [hV]; rfl
  have eCTX : V.CTX = SCRATCH + 39 := by rw [hV]; rfl
  have eWRK : V.WRK = SCRATCH + 60 + ne + 2 * (V.RK + V.RP) + 3 * V.X4 + 2 * V.X2 + 4 * numJ +
      2 * V.Bb + 2 * V.L + V.Mexp + 3 * V.RP + R := by rw [hV]; simp only [sr2ctpV]; ring
  have hK : V.K ≤ numJ := by rw [eK]; exact min_le_right _ _
  have hM : 2 ^ V.m ≤ numJ + 1 := by rw [em]; exact sr2cp_Mx_le
  have hP : 2 ^ V.Bb ≤ 17 * numJ + 3 := by rw [eBb, eK, em]; exact sr2cpb_P2B eB ew Kc numJ
  have hBb : V.Bb ≤ 2 ^ V.Bb := Nat.lt_two_pow_self.le
  obtain ⟨hL1, hL2⟩ := sr2cpb_L V.Bb numJ
  rw [← eL] at hL1 hL2
  have hH : V.H ≤ 2 ^ V.Bb := by
    rw [eH]; exact Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
  have hC0 : V.C0 ≤ W2 + 2 ^ eB := by
    rw [eC0]; unfold sr2cpC0; exact max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have hC0w : 1 ≤ V.C0 := by rw [eC0]; exact sr2cp_C0_pos
  have hNR : V.NR ≤ numR * (17 * numJ + 3) + 2 * Ltot + 2 := by
    rw [eNR, eH, eC0, eBb, eK, em]; exact sr2cpb_NR numR numJ Ltot W2 eB ew Kc
  have hAm : V.Am ≤ 2 * 2 ^ eA * 2 ^ Nat.log2 N := by rw [eAm]; exact sr2cpb_Amax _ _ _
  have hL2' : 2 ≤ V.L := by rw [eL]; exact sr2cp_two_le_L _ _
  have hLx : ∀ Cp', Cp' ≤ T → Cp' * V.L * V.L * V.L * (Nat.log2 V.L + 2) ≤ 2 ^ 19 * T ^ 5 := by
    intro Cp' hc
    have hlL := sr2cpb_log2_le V.L
    have a1 : V.L ≤ 23 * T ^ 1 := by rw [pow_one]; omega
    have a2 : Nat.log2 V.L + 2 ≤ 25 * T ^ 1 := by rw [pow_one]; omega
    have a0 : Cp' ≤ 1 * T ^ 1 := by rw [pow_one]; omega
    have := sr2cpb_mul (sr2cpb_mul (sr2cpb_mul (sr2cpb_mul a0 a1) a1) a1) a2
    exact this.trans (Nat.mul_le_mul_right _ (by norm_num))
  have hXp : Cp * V.L * V.L * V.L * (Nat.log2 V.L + 2) ≠ 0 := by
    have : 0 < Cp * V.L * V.L * V.L * (Nat.log2 V.L + 2) := by positivity
    omega
  have hX2 : V.X2 ≤ 2 ^ 19 * T ^ 5 := by
    rw [eX2, eM]; unfold sr2cpMexp
    exact (Nat.log2_self_le hXp).trans (hLx Cp hCp)
  have hMexp : V.Mexp ≤ V.X2 := by rw [eX2]; exact Nat.lt_two_pow_self.le
  have hX4 : V.X4 ≤ 2 ^ 38 * T ^ 10 := by
    rw [eX4, pow_add, ← eX2]
    have := sr2cpb_mul hX2 hX2
    exact this.trans (le_of_eq (by norm_num))
  have hRK : V.RK ≤ T ^ 2 := by
    rw [eRK, sq]; exact Nat.mul_le_mul hR (hK.trans hJ)
  have hRP : V.RP ≤ 20 * T ^ 2 := by
    rw [eRP]
    calc R * 2 ^ V.Bb ≤ T * (20 * T) := Nat.mul_le_mul hR (by omega)
      _ = 20 * T ^ 2 := by ring
  have hnR : V.nR ≤ T ^ 2 + 1 := by
    rw [enR]; unfold sr2cpRounds
    have : Nat.log 4 (R * V.K + 1) < R * V.K + 1 := Nat.log_lt_self 4 (by omega)
    have h2 : R * V.K ≤ T ^ 2 := eRK ▸ hRK
    omega
  have hT1 : T ≤ T ^ 2 := by nlinarith
  have hT2 : T ^ 2 ≤ T ^ 3 := Nat.pow_le_pow_right hT (by norm_num)
  have hT3 : T ^ 3 ≤ T ^ 4 := Nat.pow_le_pow_right hT (by norm_num)
  have hT5 : T ^ 4 ≤ T ^ 10 := Nat.pow_le_pow_right hT (by norm_num)
  have hT6 : T ^ 5 ≤ T ^ 10 := Nat.pow_le_pow_right hT (by norm_num)
  have hAm' : V.Am ≤ 2 * T ^ 4 := by
    refine hAm.trans ?_
    calc 2 * 2 ^ eA * 2 ^ Nat.log2 N ≤ 2 * T ^ 3 * T := by gcongr
      _ = 2 * T ^ 4 := by ring
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, hC0w,
    ?_, hAm', hX2, by omega, hLx, hX4, hRK, hRP, hnR, eCTX, ?_⟩
  · have : numR * (17 * numJ + 3) ≤ 20 * T ^ 2 := by
      calc numR * (17 * numJ + 3) ≤ T * (20 * T) := Nat.mul_le_mul hR' (by omega)
        _ = 20 * T ^ 2 := by ring
    omega
  · rw [eWRK]
    generalize T ^ 10 = t10 at *
    generalize T ^ 5 = t5 at *
    generalize T ^ 2 = t2 at *
    generalize T ^ 3 = t3 at *
    generalize T ^ 4 = t4 at *
    omega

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
# Shared-rows 2.8532298, S1c done: words and scratch from one bound (`ModSr2CapRecDoneWords`)

With the value bounds `Sr2cpbVB V T SCRATCH` and `2^41 T^16 ≤ lim.word`: the word premises of
`sr2ctpFull_meets` (`Sr2ctpWords`, `hCw … hMw`, the planner's `hHw`) and the tally scratch
`sr2ctScr … ≤ SCRATCH + 2^41 T^16`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The other word facts of `sr2ctpFull_meets` and the planner. -/
structure Sr2cpbFW (lim : Limits) (V : Sr2ctpV) (N numR numI numJ W2 R Ltot : ℕ) : Prop where
  Cw : (2 * V.C0 : ℤ) ≤ lim.word
  Lw : (Ltot : ℤ) ≤ lim.word
  Nw : (N : ℤ) ≤ lim.word
  Rw : (numR : ℤ) ≤ lim.word
  Iw : (numI : ℤ) ≤ lim.word
  Sw : (sr2cpSlots numJ V.m : ℤ) ≤ lim.word
  w3 : ((3 * (R * 2 ^ V.Bb) + 3 * 2 ^ V.Bb : ℕ) : ℤ) ≤ lim.word
  Jw : ((numJ * numJ + numJ : ℕ) : ℤ) ≤ lim.word
  Mw : ((3 * 2 ^ V.m : ℕ) : ℤ) ≤ lim.word
  Hw : ((numR * V.H : ℕ) : ℤ) ≤ lim.word
  Hw' : (V.H : ℤ) ≤ lim.word

theorem sr2cpb_scr_eq (WRK P2B Mx numJ NR EM Ltot W2 R : ℕ) :
    sr2ctScr WRK P2B Mx numJ NR EM Ltot W2 R = WRK + 2 * P2B + 2 * Mx + 6 * numJ + 5 * NR + 2 +
      3 * EM + NR * numJ + Ltot + 2 * W2 + 5 * (EM * Mx) + 2 * (R * P2B) := by
  unfold sr2ctScr; ring

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- **Words and scratch.** -/
theorem sr2cpb_words {lim : Limits} {N numR numI numJ W2 R Ltot Kc eA eB ew Q Cp SCRATCH ne T
    T_TAB E_OFF E_I E_D L_OFF L_VAL : ℕ}
    (vb : Sr2cpbVB (sr2ctpV N numR numJ W2 R Ltot Kc eA eB ew Q Cp SCRATCH ne) T SCRATCH)
    (hT : 1 ≤ T) (hN : N ≤ T) (hn : 2 ^ Nat.log2 N ≤ T) (hR' : numR ≤ T) (hI : numI ≤ T)
    (hJ : numJ ≤ T) (hW : W2 ≤ T) (hCp : Cp ≤ T) (hQ : Q ≤ T) (hR : R ≤ T) (hLt : Ltot ≤ T)
    (hKc : Kc ≤ T ^ 4) (heA : 2 ^ eA ≤ T ^ 3) (heB : 2 ^ eB ≤ T ^ 3) (hew : ew ≤ eB)
    (hword : ((2 ^ 41 * T ^ 16 : ℕ) : ℤ) ≤ lim.word) (hsp : SCRATCH ≤ lim.space)
    (hLO : L_OFF ≤ SCRATCH)
    (hctx : 0 < R → 0 < numJ → T_TAB ≤ SCRATCH ∧ E_OFF ≤ SCRATCH ∧ E_I ≤ SCRATCH ∧
      E_D ≤ SCRATCH ∧ L_OFF ≤ SCRATCH ∧ L_VAL ≤ lim.space) :
    Sr2ctpWords lim (sr2ctpV N numR numJ W2 R Ltot Kc eA eB ew Q Cp SCRATCH ne) N numR numI numJ
        W2 R Ltot Kc eA eB ew Q Cp SCRATCH T_TAB E_OFF E_I E_D L_OFF L_VAL ∧
      Sr2cpbFW lim (sr2ctpV N numR numJ W2 R Ltot Kc eA eB ew Q Cp SCRATCH ne) N numR numI numJ
        W2 R Ltot ∧
      sr2ctScr (sr2ctpV N numR numJ W2 R Ltot Kc eA eB ew Q Cp SCRATCH ne).WRK
          (2 ^ (sr2ctpV N numR numJ W2 R Ltot Kc eA eB ew Q Cp SCRATCH ne).Bb)
          (2 ^ (sr2ctpV N numR numJ W2 R Ltot Kc eA eB ew Q Cp SCRATCH ne).m) numJ
          (sr2ctpV N numR numJ W2 R Ltot Kc eA eB ew Q Cp SCRATCH ne).NR
          ((sr2ctpV N numR numJ W2 R Ltot Kc eA eB ew Q Cp SCRATCH ne).NR *
            (sr2ctpV N numR numJ W2 R Ltot Kc eA eB ew Q Cp SCRATCH ne).Am) Ltot W2 R ≤
        SCRATCH + 2 ^ 41 * T ^ 16 := by
  set V := sr2ctpV N numR numJ W2 R Ltot Kc eA eB ew Q Cp SCRATCH ne with hV
  have eK : V.K = sr2cpK Kc numJ := by rw [hV]; rfl
  have em : V.m = sr2cpM eB ew numJ := by rw [hV]; rfl
  have eRK : V.RK = R * V.K := by rw [hV]; rfl
  have eX4 : V.X4 = 2 ^ (V.Mexp + V.Mexp) := by rw [hV]; rfl
  have eC0 : V.C0 = sr2cpC0 W2 eB := by rw [hV]; rfl
  have eH : V.H = 2 ^ (V.Bb - V.m) := by rw [hV]; rfl
  have hK : V.K ≤ numJ := by rw [eK]; exact min_le_right _ _
  have hM := vb.M
  have hP := vb.P
  have hnn : Nat.log2 N ≤ T := le_trans Nat.lt_two_pow_self.le hn
  have heB' : eB ≤ T ^ 3 := le_trans Nat.lt_two_pow_self.le heB
  have heA' : eA ≤ T ^ 3 := le_trans Nat.lt_two_pow_self.le heA
  -- products
  have pRJ : numR * numJ ≤ T ^ 2 := by rw [sq]; exact Nat.mul_le_mul hR' hJ
  have pKJ : V.K * numJ ≤ T ^ 2 := by rw [sq]; exact Nat.mul_le_mul (vb.K) hJ
  have pJJ : numJ * numJ ≤ T ^ 2 := by rw [sq]; exact Nat.mul_le_mul hJ hJ
  have pRH : numR * V.H ≤ 20 * T ^ 2 := by
    calc numR * V.H ≤ T * (20 * T) := Nat.mul_le_mul hR' vb.H
      _ = 20 * T ^ 2 := by ring
  have pRP : R * 2 ^ V.Bb ≤ 20 * T ^ 2 := by
    calc R * 2 ^ V.Bb ≤ T * (20 * T) := Nat.mul_le_mul hR hP
      _ = 20 * T ^ 2 := by ring
  have pRK2 : V.RK * V.RK ≤ T ^ 4 := by
    have := Nat.mul_le_mul vb.RK vb.RK; rw [← pow_add] at this; exact this
  have pEM : V.NR * V.Am ≤ 48 * T ^ 7 := by
    have := sr2cpb_mul vb.NR vb.Am; norm_num at this; exact this
  have pEMx : V.NR * V.Am * 2 ^ V.m ≤ 96 * T ^ 8 := by
    have := sr2cpb_mul pEM (show 2 ^ V.m ≤ 2 * T ^ 1 by rw [pow_one]; exact hM)
    norm_num at this; exact this
  have pNJ : V.NR * numJ ≤ 24 * T ^ 4 := by
    have := sr2cpb_mul vb.NR (show numJ ≤ 1 * T ^ 1 by rw [pow_one, one_mul]; exact hJ)
    norm_num at this; exact this
  have pLx := vb.Lx Cp hCp
  have hsl : sr2cpSlots numJ V.m ≤ numJ + 1 := by
    unfold sr2cpSlots; have := Nat.div_le_self numJ (2 ^ V.m); omega
  have hC0 := vb.C0
  -- powers of T
  have t2 : T ≤ T ^ 2 := by nlinarith
  have t3 : T ^ 2 ≤ T ^ 3 := Nat.pow_le_pow_right hT (by norm_num)
  have t4 : T ^ 3 ≤ T ^ 4 := Nat.pow_le_pow_right hT (by norm_num)
  have t5 : T ^ 4 ≤ T ^ 5 := Nat.pow_le_pow_right hT (by norm_num)
  have t7 : T ^ 5 ≤ T ^ 7 := Nat.pow_le_pow_right hT (by norm_num)
  have t8 : T ^ 7 ≤ T ^ 8 := Nat.pow_le_pow_right hT (by norm_num)
  have t10 : T ^ 8 ≤ T ^ 10 := Nat.pow_le_pow_right hT (by norm_num)
  have t16 : T ^ 10 ≤ T ^ 16 := Nat.pow_le_pow_right hT (by norm_num)
  have hX4 := vb.X4
  have hWRK := vb.WRK
  have hNR := vb.NR
  have hAm := vb.Am
  have hnR := vb.nR
  have hRK := vb.RK
  have hPL := vb.PL
  have hH := vb.H
  have hKT := vb.K
  have hc : ∀ x : ℕ, x ≤ 2 ^ 41 * T ^ 16 → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hword
  clear_value V
  clear vb eK em eRK eX4 eH hV
  generalize T ^ 16 = s16 at *
  generalize T ^ 10 = s10 at *
  generalize T ^ 8 = s8 at *
  generalize T ^ 7 = s7 at *
  generalize T ^ 5 = s5 at *
  generalize T ^ 4 = s4 at *
  generalize T ^ 3 = s3 at *
  generalize T ^ 2 = s2 at *
  refine ⟨⟨hc _ (by omega), hc _ (by omega), hc _ (by omega), hc _ (by omega), hc _ (by omega),
    hc _ (by omega), hc _ (by omega), hc _ (by omega), hc _ (by omega), hc _ (by omega),
    ⟨hc _ (by omega), by omega, by omega⟩, hc _ (by omega),
    ⟨hc _ (by omega), fun h1 h2 => ?_⟩, hc _ (by omega), hc _ (by omega), hc _ (by omega),
    hc _ (by omega), hc _ (by omega), hc 5 (by omega), hc _ (by omega)⟩,
    ⟨?_, hc _ (by omega), hc _ (by omega), hc _ (by omega), hc _ (by omega), hc _ (by omega),
      hc _ (by omega), hc _ (by omega), hc _ (by omega), hc _ (by omega), hc _ (by omega)⟩, ?_⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hctx h1 h2
    exact ⟨by omega, by omega, by omega, by omega, by omega, a6⟩
  · have := hc (2 * V.C0) (by omega); push_cast at this; exact this
  · rw [sr2cpb_scr_eq]; omega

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
# Shared-rows 2.8532298, S1c done: the need (`ModSr2CapRecDoneNeed`)

`sr2cpdNeed c0 sT kT sS kS [N, numR, numI, numJ, W]`: with `U = Π (x + 1)`, the tally's bound
`PT = polyBound sT kT [N, 24U², numI, numJ, W]` (the virtual row count is `≤ 24U²`) and the spec's
`PS = polyBound sS kS [N]`: words and cells `c0·U^16 + PT + PS`, depth `PT + PS + 20`.
`sr2cpd_need_poly`: it is polynomial.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The product `U = Π (x + 1)` of five sizes. -/
def sr2cpdU (a b c d e : ℕ) : ℕ := (a + 1) * ((b + 1) * ((c + 1) * ((d + 1) * (e + 1))))

/-- The tally's need bound. -/
def sr2cpdPT (sT kT a b c d e : ℕ) : ℕ := polyBound sT kT [a, 24 * sr2cpdU a b c d e ^ 2, c, d, e]

/-- The need of the capped solver. -/
def sr2cpdNeed (c0 sT kT sS kS : ℕ) : List ℕ → Need
  | [a, b, c, d, e] =>
      { word := c0 * sr2cpdU a b c d e ^ 16 + sr2cpdPT sT kT a b c d e + polyBound sS kS [a],
        cells := c0 * sr2cpdU a b c d e ^ 16 + sr2cpdPT sT kT a b c d e + polyBound sS kS [a],
        depth := sr2cpdPT sT kT a b c d e + polyBound sS kS [a] + 20 }
  | _ => ⟨0, 0, 0⟩

theorem sr2cpd_polyBound5 (s k a b c d e : ℕ) :
    polyBound s k [a, b, c, d, e] = 2 ^ s * sr2cpdU a b c d e ^ k := by
  simp [polyBound, sr2cpdU]

theorem sr2cpd_U_pos (a b c d e : ℕ) : 1 ≤ sr2cpdU a b c d e := by
  unfold sr2cpdU; exact Nat.one_le_iff_ne_zero.mpr (by positivity)

theorem sr2cpd_PT_le (sT kT a b c d e : ℕ) :
    sr2cpdPT sT kT a b c d e ≤ 2 ^ (sT + 5 * kT) * sr2cpdU a b c d e ^ (3 * kT) := by
  have hU := sr2cpd_U_pos a b c d e
  unfold sr2cpdPT
  rw [sr2cpd_polyBound5]
  set U := sr2cpdU a b c d e with hUd
  have h1 : sr2cpdU a (24 * U ^ 2) c d e ≤ 32 * U ^ 3 := by
    have hacde : (a + 1) * ((c + 1) * ((d + 1) * (e + 1))) ≤ U := by
      rw [hUd]; unfold sr2cpdU
      calc (a + 1) * ((c + 1) * ((d + 1) * (e + 1)))
          = (a + 1) * (1 * ((c + 1) * ((d + 1) * (e + 1)))) := by ring
        _ ≤ (a + 1) * ((b + 1) * ((c + 1) * ((d + 1) * (e + 1)))) := by gcongr; omega
    have h24 : 24 * U ^ 2 + 1 ≤ 32 * U ^ 2 := by
      have : 1 ≤ U ^ 2 := Nat.one_le_pow _ _ hU
      omega
    calc sr2cpdU a (24 * U ^ 2) c d e
        = (24 * U ^ 2 + 1) * ((a + 1) * ((c + 1) * ((d + 1) * (e + 1)))) := by
          unfold sr2cpdU; ring
      _ ≤ 32 * U ^ 2 * U := Nat.mul_le_mul h24 hacde
      _ = 32 * U ^ 3 := by ring
  calc 2 ^ sT * sr2cpdU a (24 * U ^ 2) c d e ^ kT
      ≤ 2 ^ sT * (32 * U ^ 3) ^ kT := by gcongr
    _ = 2 ^ (sT + 5 * kT) * U ^ (3 * kT) := by
        rw [mul_pow, ← pow_mul, show (32 : ℕ) ^ kT = 2 ^ (5 * kT) by rw [pow_mul]; norm_num,
          pow_add]; ring

theorem sr2cpd_PS_le (sS kS a b c d e : ℕ) :
    polyBound sS kS [a] ≤ 2 ^ sS * sr2cpdU a b c d e ^ kS := by
  simp only [polyBound, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  gcongr
  unfold sr2cpdU
  calc a + 1 = (a + 1) * 1 := by ring
    _ ≤ (a + 1) * ((b + 1) * ((c + 1) * ((d + 1) * (e + 1)))) := by
        gcongr; exact Nat.one_le_iff_ne_zero.mpr (by positivity)

/-- **The need is polynomial.** -/
theorem sr2cpd_need_poly (c0 sT kT sS kS : ℕ) : PolyNeedN (sr2cpdNeed c0 sT kT sS kS) := by
  refine ⟨c0 + sT + 5 * kT + sS + 7, 16 + 3 * kT + kS, fun ps => ?_⟩
  rcases ps with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, rest⟩⟩⟩⟩⟩⟩ <;>
    try simp [sr2cpdNeed]
  rw [sr2cpd_polyBound5]
  have hU := sr2cpd_U_pos a b c d e
  have hPT := sr2cpd_PT_le sT kT a b c d e
  have hPS := sr2cpd_PS_le sS kS a b c d e
  set U := sr2cpdU a b c d e
  set k := 16 + 3 * kT + kS
  have p1 : U ^ 16 ≤ U ^ k := Nat.pow_le_pow_right hU (by omega)
  have p2 : U ^ (3 * kT) ≤ U ^ k := Nat.pow_le_pow_right hU (by omega)
  have p3 : U ^ kS ≤ U ^ k := Nat.pow_le_pow_right hU (by omega)
  have p0 : 1 ≤ U ^ k := Nat.one_le_pow _ _ hU
  have q1 : c0 ≤ 2 ^ (c0 + sT + 5 * kT + sS + 5) :=
    le_trans (Nat.lt_two_pow_self).le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have q2 : 2 ^ (sT + 5 * kT) ≤ 2 ^ (c0 + sT + 5 * kT + sS + 5) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have q3 : 2 ^ sS ≤ 2 ^ (c0 + sT + 5 * kT + sS + 5) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have q4 : 20 ≤ 2 ^ (c0 + sT + 5 * kT + sS + 5) := by
    calc 20 ≤ 2 ^ 5 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  have e5 : 2 ^ (c0 + sT + 5 * kT + sS + 7) = 4 * 2 ^ (c0 + sT + 5 * kT + sS + 5) := by
    rw [show c0 + sT + 5 * kT + sS + 7 = (c0 + sT + 5 * kT + sS + 5) + 2 by omega, pow_add]
    ring
  set M := 2 ^ (c0 + sT + 5 * kT + sS + 5)
  have m1 : c0 * U ^ 16 ≤ M * U ^ k := Nat.mul_le_mul q1 p1
  have m2 : 2 ^ (sT + 5 * kT) * U ^ (3 * kT) ≤ M * U ^ k := Nat.mul_le_mul q2 p2
  have m3 : 2 ^ sS * U ^ kS ≤ M * U ^ k := Nat.mul_le_mul q3 p3
  have m4 : 20 ≤ M * U ^ k := le_trans q4 (Nat.le_mul_of_pos_right _ p0)
  rw [e5]
  have e6 : 4 * M * U ^ k = 4 * (M * U ^ k) := by ring
  rw [e6]
  have hB : sr2cpdPT sT kT a b c d e ≤ M * U ^ k := hPT.trans m2
  have hC : polyBound sS kS [a] ≤ M * U ^ k := hPS.trans m3
  have hA : c0 * U ^ 16 ≤ M * U ^ k := m1
  have h20 : 20 ≤ M * U ^ k := m4
  clear_value M U k
  clear m1 m2 m3 m4 hPT hPS
  exact ⟨by omega, by omega⟩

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
# Shared-rows 2.8532298, S1c done: the Full premises from the need (`ModSr2CapRecDoneNeedF`)

`sr2cpd_needF`: from `(sr2cpdNeed (sr2cpdC0 Cp ne Q Bdn) sT kT sS kS [N, numR, numI, numJ, 2^w]).Ok
lim SCRATCH dp`, all word, space and depth premises of `sr2ctpFull_meets` (`Ds := PT + 4`), the
tally need at the tally scratch for every virtual row count `nR' ≤ NR`, and the spec need.
The scale is `T = Z · U` with `Z = Cp + ne + Q + Bdn + 1`, `U = Π (x + 1)`; `c0 = 2^41 Z^16`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

def sr2cpdZ (Cp ne Q Bdn : ℕ) : ℕ := Cp + ne + Q + Bdn + 1

def sr2cpdC0 (Cp ne Q Bdn : ℕ) : ℕ := 2 ^ 41 * sr2cpdZ Cp ne Q Bdn ^ 16

/-- Sizes against `U`. -/
theorem sr2cpd_U_ge (a b c d e : ℕ) :
    a ≤ sr2cpdU a b c d e ∧ b ≤ sr2cpdU a b c d e ∧ c ≤ sr2cpdU a b c d e ∧
      d ≤ sr2cpdU a b c d e ∧ e ≤ sr2cpdU a b c d e ∧ b * c * e ≤ sr2cpdU a b c d e ∧
      b * d * e ≤ sr2cpdU a b c d e ∧ b * d ≤ sr2cpdU a b c d e := by
  have hU : sr2cpdU a b c d e = (b + 1) * (c + 1) * (e + 1) * ((a + 1) * (d + 1)) := by
    unfold sr2cpdU; ring
  have hU' : sr2cpdU a b c d e = (b + 1) * (d + 1) * (e + 1) * ((a + 1) * (c + 1)) := by
    unfold sr2cpdU; ring
  have k1 : 1 ≤ (a + 1) * (d + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have k2 : 1 ≤ (a + 1) * (c + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h1 : b * c * e ≤ sr2cpdU a b c d e := by
    rw [hU]
    calc b * c * e ≤ (b + 1) * (c + 1) * (e + 1) := by gcongr <;> omega
      _ = (b + 1) * (c + 1) * (e + 1) * 1 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ k1
  have h2' : (b + 1) * (d + 1) * (e + 1) ≤ sr2cpdU a b c d e := by
    rw [hU']
    calc (b + 1) * (d + 1) * (e + 1) = (b + 1) * (d + 1) * (e + 1) * 1 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ k2
  have h2 : b * d * e ≤ sr2cpdU a b c d e :=
    le_trans (by gcongr <;> omega) h2'
  have h3 : b * d ≤ sr2cpdU a b c d e :=
    le_trans (by nlinarith [Nat.zero_le (b * d)] : b * d ≤ (b + 1) * (d + 1) * (e + 1)) h2'
  have hb : b ≤ sr2cpdU a b c d e :=
    le_trans (by nlinarith [Nat.zero_le (b * d)] : b ≤ (b + 1) * (d + 1) * (e + 1)) h2'
  have hd : d ≤ sr2cpdU a b c d e :=
    le_trans (by nlinarith [Nat.zero_le (b * d)] : d ≤ (b + 1) * (d + 1) * (e + 1)) h2'
  have he : e ≤ sr2cpdU a b c d e :=
    le_trans (by nlinarith [Nat.zero_le (b * d)] : e ≤ (b + 1) * (d + 1) * (e + 1)) h2'
  have hBDE : 1 ≤ (b + 1) * (d + 1) * (e + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have ha : a ≤ sr2cpdU a b c d e := by
    rw [hU']
    calc a ≤ (a + 1) * (c + 1) := by nlinarith
      _ = 1 * ((a + 1) * (c + 1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hBDE
  have hc : c ≤ sr2cpdU a b c d e := by
    rw [hU']
    calc c ≤ (a + 1) * (c + 1) := by nlinarith
      _ = 1 * ((a + 1) * (c + 1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hBDE
  exact ⟨ha, hb, hc, hd, he, h1, h2, h3⟩

/-- `polyBound` is monotone in the row count. -/
theorem sr2cpd_poly_mono (s k a b b' c d e : ℕ) (h : b ≤ b') :
    polyBound s k [a, b, c, d, e] ≤ polyBound s k [a, b', c, d, e] := by
  rw [sr2cpd_polyBound5, sr2cpd_polyBound5]
  unfold sr2cpdU
  gcongr

/-- The Full premises given by the need. -/
structure Sr2cpdNF (lim : Limits) (V : Sr2ctpV) (N numR numI numJ w R Ltot Kc eA eB ew Q Cp
    SCRATCH dp Bdn sT kT : ℕ) (needT needS : List ℕ → Need) (T_TAB E_OFF E_I E_D L_OFF L_VAL : ℕ) :
    Prop where
  words : Sr2ctpWords lim V N numR numI numJ (2 ^ w) R Ltot Kc eA eB ew Q Cp SCRATCH T_TAB E_OFF
    E_I E_D L_OFF L_VAL
  fw : Sr2cpbFW lim V N numR numI numJ (2 ^ w) R Ltot
  scr : sr2ctScr V.WRK (2 ^ V.Bb) (2 ^ V.m) numJ V.NR (V.NR * V.Am) Ltot (2 ^ w) R ≤ lim.space
  sw : (lim.space : ℤ) ≤ lim.word
  dep : dp + 15 + (sr2cpdPT sT kT N numR numI numJ (2 ^ w) + 4) ≤ lim.depth
  tneed : ∀ nR' ≤ V.NR, ∀ dp', dp' + (sr2cpdPT sT kT N numR numI numJ (2 ^ w) + 4) ≤ lim.depth →
    (needT [N, nR', numI, numJ, 2 ^ w]).Ok lim
      (sr2ctScr V.WRK (2 ^ V.Bb) (2 ^ V.m) numJ V.NR (V.NR * V.Am) Ltot (2 ^ w) R) dp'
  sneed : (needS [N]).Ok lim SCRATCH (dp + 1)
  wes : ∀ e, e ≤ Bdn * (Nat.log2 N + 1) → (e : ℤ) ≤ lim.word

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- **The Full premises from the need.** -/
theorem sr2cpd_needF {lim : Limits} {N numR numI numJ w R Ltot Kc eA eB ew Q Cp SCRATCH dp ne Bdn
    sT kT sS kS T_TAB E_OFF E_I E_D L_OFF L_VAL : ℕ} {V : Sr2ctpV} {needT needS : List ℕ → Need}
    (hV : V = sr2ctpV N numR numJ (2 ^ w) R Ltot Kc eA eB ew Q Cp SCRATCH ne)
    (hok : (sr2cpdNeed (sr2cpdC0 Cp ne Q Bdn) sT kT sS kS [N, numR, numI, numJ, 2 ^ w]).Ok lim
      SCRATCH dp)
    (hTb : ∀ ps, (needT ps).word ≤ polyBound sT kT ps ∧ (needT ps).cells ≤ polyBound sT kT ps ∧
      (needT ps).depth ≤ polyBound sT kT ps)
    (hSb : ∀ ps, (needS ps).word ≤ polyBound sS kS ps ∧ (needS ps).cells ≤ polyBound sS kS ps ∧
      (needS ps).depth ≤ polyBound sS kS ps)
    (hN1 : 1 ≤ N) (hCp : 1 ≤ Cp) (hR : R ≤ numR * numI * 2 ^ w) (hLt : Ltot ≤ numR * numJ * 2 ^ w)
    (hKc : Kc ≤ N ^ 4) (heA : 2 ^ eA ≤ N ^ 3) (heB : 2 ^ eB ≤ N ^ 3) (hew : ew ≤ eB)
    (hLO : L_OFF ≤ SCRATCH)
    (hctx : 0 < R → 0 < numJ → T_TAB ≤ SCRATCH ∧ E_OFF ≤ SCRATCH ∧ E_I ≤ SCRATCH ∧
      E_D ≤ SCRATCH ∧ L_OFF ≤ SCRATCH ∧ L_VAL ≤ lim.space) :
    Sr2cpdNF lim V N numR numI numJ w R Ltot Kc eA eB ew Q Cp SCRATCH dp Bdn sT kT needT needS
      T_TAB E_OFF E_I E_D L_OFF L_VAL := by
  -- the need
  obtain ⟨hw, hc, hsw, hd⟩ := hok
  simp only [sr2cpdNeed] at hw hc hd
  set U := sr2cpdU N numR numI numJ (2 ^ w) with hU
  set Z := sr2cpdZ Cp ne Q Bdn with hZ
  set PT := sr2cpdPT sT kT N numR numI numJ (2 ^ w) with hPT
  set PS := polyBound sS kS [N] with hPS
  have hc0 : sr2cpdC0 Cp ne Q Bdn * U ^ 16 = 2 ^ 41 * (Z * U) ^ 16 := by
    unfold sr2cpdC0; rw [← hZ, mul_pow]; ring
  rw [hc0] at hw hc
  obtain ⟨uN, uR, uI, uJ, uW, uRIW, uRJW, uRJ⟩ := sr2cpd_U_ge N numR numI numJ (2 ^ w)
  rw [← hU] at uN uR uI uJ uW uRIW uRJW uRJ
  have hU1 : 1 ≤ U := sr2cpd_U_pos _ _ _ _ _
  have hZ1 : 1 ≤ Z := by rw [hZ]; unfold sr2cpdZ; omega
  have hZs : Cp ≤ Z ∧ ne ≤ Z ∧ Q ≤ Z ∧ Bdn ≤ Z := by rw [hZ]; unfold sr2cpdZ; omega
  have hPTe : polyBound sT kT [N, 24 * U ^ 2, numI, numJ, 2 ^ w] = PT := rfl
  clear_value PS PT U Z
  set T := Z * U with hT
  have hUT : U ≤ T := Nat.le_mul_of_pos_left _ (by omega)
  have hZT : Z ≤ T := Nat.le_mul_of_pos_right _ (by omega)
  have hT1 : 1 ≤ T := by omega
  have hNT : N ≤ T := by omega
  have hn : 2 ^ Nat.log2 N ≤ T := le_trans (Nat.log2_self_le (by omega)) hNT
  have hN3 : N ^ 3 ≤ T ^ 3 := Nat.pow_le_pow_left hNT 3
  have hN4 : N ^ 4 ≤ T ^ 4 := Nat.pow_le_pow_left hNT 4
  have vb := sr2cpb_vb (N := N) (numR := numR) (numJ := numJ) (W2 := 2 ^ w) (R := R)
    (Ltot := Ltot) (Kc := Kc) (eA := eA) (eB := eB) (ew := ew) (Q := Q) (Cp := Cp)
    (SCRATCH := SCRATCH) (ne := ne) hT1 hn (by omega) (by omega) (by omega) (by omega) hCp
    (by omega) (by omega) (by omega) (heA.trans hN3) (heB.trans hN3)
  have hword : ((2 ^ 41 * T ^ 16 : ℕ) : ℤ) ≤ lim.word := by
    have : (0 : ℤ) ≤ (PT : ℤ) + PS := by exact_mod_cast Nat.zero_le (PT + PS)
    push_cast at hw ⊢; linarith
  have hsp : SCRATCH ≤ lim.space := by omega
  obtain ⟨hW, hFW, hscr⟩ := sr2cpb_words (numI := numI) (T_TAB := T_TAB) (E_OFF := E_OFF)
    (E_I := E_I) (E_D := E_D) (L_OFF := L_OFF) (L_VAL := L_VAL) vb hT1 hNT hn (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (hKc.trans hN4)
    (heA.trans hN3) (heB.trans hN3) hew hword hsp hLO hctx
  subst hV
  -- the virtual row count
  have hNR : (sr2ctpV N numR numJ (2 ^ w) R Ltot Kc eA eB ew Q Cp SCRATCH ne).NR ≤ 24 * U ^ 2 := by
    have h1 := sr2cpb_NR numR numJ Ltot (2 ^ w) eB ew Kc
    have h2 : numR * (17 * numJ + 3) ≤ 20 * U := by
      have : numR * (17 * numJ + 3) = 17 * (numR * numJ) + 3 * numR := by ring
      omega
    have h3 : U ≤ U ^ 2 := by nlinarith
    exact le_trans h1 (by omega)
  have hT16 : 1 ≤ T ^ 16 := Nat.one_le_pow _ _ hT1
  have hTT : T ≤ T ^ 16 := by
    calc T = T ^ 1 := (pow_one T).symm
      _ ≤ T ^ 16 := Nat.pow_le_pow_right hT1 (by norm_num)
  refine ⟨hW, hFW, by omega, hsw, by omega, ?_, ?_, ?_⟩
  · intro nR' hnR' dp' hdp'
    obtain ⟨t1, t2, t3⟩ := hTb [N, nR', numI, numJ, 2 ^ w]
    have hm := sr2cpd_poly_mono sT kT N nR' (24 * U ^ 2) numI numJ (2 ^ w) (by omega)
    rw [hPTe] at hm
    refine ⟨?_, ?_, hsw, ?_⟩
    · have : (needT [N, nR', numI, numJ, 2 ^ w]).word ≤ PT := t1.trans hm
      have h0 : (0 : ℤ) ≤ 2 ^ 41 * (T : ℤ) ^ 16 + PS := by positivity
      have : ((needT [N, nR', numI, numJ, 2 ^ w]).word : ℤ) ≤ PT := by exact_mod_cast this
      push_cast at hw; linarith
    · have := t2.trans hm; omega
    · have := t3.trans hm; omega
  · obtain ⟨t1, t2, t3⟩ := hSb [N]
    rw [← hPS] at t1 t2 t3
    refine ⟨?_, by omega, hsw, by omega⟩
    have : ((needS [N]).word : ℤ) ≤ PS := by exact_mod_cast t1
    have h0 : (0 : ℤ) ≤ 2 ^ 41 * (T : ℤ) ^ 16 + PT := by positivity
    push_cast at hw; linarith
  · intro e he
    have h1 : Bdn * (Nat.log2 N + 1) ≤ T := by
      have h2 : Nat.log2 N + 1 ≤ U := by
        have := Nat.lt_two_pow_self (n := Nat.log2 N)
        have := Nat.log2_self_le (n := N) (by omega)
        omega
      calc Bdn * (Nat.log2 N + 1) ≤ Z * U := Nat.mul_le_mul hZs.2.2.2 h2
        _ = T := rfl
    have : (e : ℤ) ≤ ((2 ^ 41 * T ^ 16 : ℕ) : ℤ) := by
      have : e ≤ 2 ^ 41 * T ^ 16 := by omega
      exact_mod_cast this
    exact this.trans hword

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
# Shared-rows 2.8532298, S1c done: the cost of the capped solver (`ModSr2CapRecDoneCost`)

`sr2cpd_cost`: there are constants `c k` (depending on `Q Cp ne`) such that the main procedure's
steps are at most `c · (E + 6)^k · (Tt + 2^E)`, whenever the size products of the procedure are at
most `2^E` (`Sr2cpdCostH`), `log2 N ≤ E` and `eA, eB ≤ 3E`. Pure `ℕ` arithmetic.
-/

namespace APSPResearch.Modular.SharedRows



/-- The size hypotheses of the cost bound (`Z = 2^E`). -/
structure Sr2cpdCostH (V : Sr2ctpV) (N numR numJ R Ltot Kc eA eB E : ℕ) : Prop where
  E1 : 1 ≤ E
  J : numJ ≤ 2 ^ E
  Rw : numR ≤ 2 ^ E
  Rd : R ≤ 2 ^ E
  RK : R * Kc ≤ 2 ^ E
  RM : R * 2 ^ V.m ≤ 2 ^ E
  NR : V.NR ≤ 2 ^ E
  NRJ : V.NR * numJ ≤ 2 ^ E
  EM : V.NR * V.Am * 2 ^ V.m ≤ 2 ^ E
  Lt : Ltot ≤ 2 ^ E
  n : Nat.log2 N ≤ E
  eA : eA ≤ 3 * E
  eB : eB ≤ 3 * E

/-- The values of `V` that the steps use. -/
structure Sr2cpdVals (V : Sr2ctpV) (N numR numJ W2 R Ltot Kc eA eB ew Q Cp : ℕ) : Prop where
  K : V.K = sr2cpK Kc numJ
  m : V.m = sr2cpM eB ew numJ
  Bb : V.Bb = sr2cpBb V.m V.K
  L : V.L = sr2cpL V.Bb numJ
  H : V.H = 2 ^ (V.Bb - V.m)
  C0 : V.C0 = sr2cpC0 W2 eB
  NR : V.NR = sr2cpNR numR V.H Ltot V.C0
  Am : V.Am = sr2cpAmax eA (Nat.log2 N) Q
  Mexp : V.Mexp = sr2cpMexp Cp V.L
  nR : V.nR = sr2cpRounds R V.K
  C : V.C = (Nat.primesLE (2 ^ V.Mexp - 1)).card * 2 ^ V.Mexp

theorem sr2cpd_vals (N numR numJ W2 R Ltot Kc eA eB ew Q Cp SC ne : ℕ) :
    Sr2cpdVals (sr2ctpV N numR numJ W2 R Ltot Kc eA eB ew Q Cp SC ne) N numR numJ W2 R Ltot Kc
      eA eB ew Q Cp :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 1. Polylog factors -/

/-- The polylog factors are at most `Λ = E + 6` (and `C ≤ (Cp Λ^4)^2`). -/
theorem sr2cpd_logs {V : Sr2ctpV} {N numR numJ W2 R Ltot Kc eA eB ew Q Cp E : ℕ}
    (hv : Sr2cpdVals V N numR numJ W2 R Ltot Kc eA eB ew Q Cp)
    (h : Sr2cpdCostH V N numR numJ R Ltot Kc eA eB E) (hCp : 1 ≤ Cp) :
    Nat.log2 (numJ + 1) ≤ E ∧ V.m ≤ E ∧ V.Bb ≤ E + 4 ∧ 1 ≤ V.Bb ∧ V.L ≤ E + 4 ∧
      2 ^ V.Mexp ≤ Cp * (E + 6) ^ 4 ∧ V.Mexp ≤ Cp * (E + 6) ^ 4 ∧
      V.C ≤ (Cp * (E + 6) ^ 4) * (Cp * (E + 6) ^ 4) ∧ V.nR ≤ E + 1 ∧ V.K ≤ Kc ∧ V.K ≤ numJ ∧
      2 ^ V.m ≤ numJ + 1 ∧ 2 ^ V.Bb ≤ 2 ^ V.m + 2 * (8 * V.K + 1) ∧ Nat.log2 V.L ≤ E + 4 ∧
      Nat.log2 (8 * V.K + 1) ≤ E + 3 := by
  have hE := h.E1
  have h2E : 2 ≤ 2 ^ E := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ E := Nat.pow_le_pow_right (by norm_num) hE
  have hJ1 : Nat.log2 (numJ + 1) ≤ E := by
    have := (Nat.log2_lt (n := numJ + 1) (k := E + 1) (by omega)).mpr (by
      rw [pow_succ]; have := h.J; omega)
    omega
  have hKK : V.K ≤ Kc := by rw [hv.K]; exact min_le_left _ _
  have hKJ : V.K ≤ numJ := by rw [hv.K]; exact min_le_right _ _
  have hm : V.m ≤ E := by rw [hv.m]; exact le_trans (min_le_right _ _) hJ1
  have h8K : Nat.log2 (8 * V.K + 1) ≤ E + 3 := sr2cp_log2_8K (le_trans hKJ h.J)
  have hBb : V.Bb ≤ E + 4 := by rw [hv.Bb]; unfold sr2cpBb; omega
  have hBb1 : 1 ≤ V.Bb := by rw [hv.Bb]; unfold sr2cpBb; omega
  have hL : V.L ≤ E + 4 := by rw [hv.L]; unfold sr2cpL; omega
  have hL2 : 2 ≤ V.L := by rw [hv.L]; exact sr2cp_two_le_L _ _
  have hlogL : Nat.log2 V.L ≤ E + 4 := le_trans (Nat.log2_le_self _) hL
  have hM : 2 ^ V.Mexp ≤ Cp * (E + 6) ^ 4 := by
    rw [hv.Mexp]; unfold sr2cpMexp
    have hpos : Cp * V.L * V.L * V.L * (Nat.log2 V.L + 2) ≠ 0 ∨
        Cp * V.L * V.L * V.L * (Nat.log2 V.L + 2) = 0 := by tauto
    rcases hpos with hp | hp
    · refine le_trans (Nat.log2_self_le hp) ?_
      have hl : Nat.log2 V.L + 2 ≤ E + 6 := by omega
      have hl' : V.L ≤ E + 6 := by omega
      calc Cp * V.L * V.L * V.L * (Nat.log2 V.L + 2)
          ≤ Cp * (E + 6) * (E + 6) * (E + 6) * (E + 6) := by gcongr
        _ = Cp * (E + 6) ^ 4 := by ring
    · rw [hp]
      exact Nat.mul_le_mul hCp (Nat.one_le_pow _ _ (by omega))
  have hMle : V.Mexp ≤ Cp * (E + 6) ^ 4 :=
    le_trans (Nat.lt_two_pow_self).le hM
  have hC : V.C ≤ (Cp * (E + 6) ^ 4) * (Cp * (E + 6) ^ 4) := by
    rw [hv.C]
    exact Nat.mul_le_mul (le_trans (sr2ctp_primes_le _) hM) hM
  have hnR : V.nR ≤ E + 1 := by
    rw [hv.nR]; unfold sr2cpRounds
    have hRK : R * V.K ≤ 2 ^ E := le_trans (Nat.mul_le_mul_left _ hKK) h.RK
    have : Nat.log 4 (R * V.K + 1) < E := by
      apply Nat.log_lt_of_lt_pow (by omega)
      have : (4 : ℕ) ^ E = 2 ^ E * 2 ^ E := by rw [← mul_pow]; norm_num
      rw [this]
      nlinarith
    omega
  have hMx : 2 ^ V.m ≤ numJ + 1 := by rw [hv.m]; exact sr2cp_Mx_le
  have hP2B : 2 ^ V.Bb ≤ 2 ^ V.m + 2 * (8 * V.K + 1) := by
    rw [hv.Bb]; unfold sr2cpBb
    rcases le_total V.m (Nat.log2 (8 * V.K + 1) + 1) with hh | hh
    · rw [max_eq_right hh, pow_succ]
      have h1 := Nat.log2_self_le (n := 8 * V.K + 1) (by omega)
      have h2 : 2 ^ Nat.log2 (8 * V.K + 1) * 2 ≤ (8 * V.K + 1) * 2 := Nat.mul_le_mul_right 2 h1
      generalize 2 ^ V.m = t
      generalize 2 ^ Nat.log2 (8 * V.K + 1) = u at h2 ⊢
      omega
    · rw [max_eq_left hh]; exact Nat.le_add_right _ _
  exact ⟨hJ1, hm, hBb, hBb1, hL, hM, hMle, hC, hnR, hKK, hKJ, hMx, hP2B, hlogL, h8K⟩

/-! ## 2. The recovery loop -/

set_option maxRecDepth 20000 in
/-- **The recovery loop is polylog times the work.** -/
theorem sr2cpd_rec_le {a Tt n L b c M K R Lm Dd Tw : ℕ} (ha : a ≤ Lm) (hb : b ≤ Lm) (hc : c ≤ Dd)
    (hW : Tt + n * (M + L + 2) + R * K + R * 2 ^ b + L + n + 2 ≤ Tw) (hLm : 1 ≤ Lm) (hD : 1 ≤ Dd)
    (hT : 1 ≤ Tw) :
    srOracleFreeRecoverySteps a Tt n L b c M K R ≤ 2000 * Lm * Lm * Dd * Tw := by
  unfold srOracleFreeRecoverySteps srOracleFreeBitSelectSteps srOracleFreeCandStep
  generalize n * (M + L + 2) = X at hW ⊢
  generalize R * K = RK at hW ⊢
  generalize R * 2 ^ b = RP at hW ⊢
  have h1 : Tt + 130 * (X + RK + RP + 2) + 120 ≤ 130 * Tw + 150 := by omega
  have h2 : 220 * (X + 1) + 200 ≤ 220 * Tw + 420 := by clear * - hW; omega
  have h3 : 30 * (L + n + 2) ≤ 30 * Tw := by omega
  have h4 : Tt + 75 * (RK + 1) + 80 * (RP + 1) + 120 ≤ 80 * Tw + 275 := by omega
  calc a * (b * (c * (Tt + 130 * (X + RK + RP + 2) + 120) + 30 * c +
          220 * (X + 1) + 200) + 30 * (L + n + 2) + Tt + 75 * (RK + 1) + 80 * (RP + 1) + 120) +
          25 * b + 40
      ≤ Lm * (Lm * (Dd * (130 * Tw + 150) + 30 * Dd + (220 * Tw + 420)) + 30 * Tw + (80 * Tw + 275)) +
          25 * Lm + 40 := by
        have e1 : c * (Tt + 130 * (X + RK + RP + 2) + 120) ≤ Dd * (130 * Tw + 150) :=
          Nat.mul_le_mul hc h1
        have e1' : 30 * c ≤ 30 * Dd := Nat.mul_le_mul_left 30 hc
        generalize c * (Tt + 130 * (X + RK + RP + 2) + 120) = p1 at e1 ⊢
        generalize Dd * (130 * Tw + 150) = q1 at e1 ⊢
        generalize 30 * c = p1' at e1' ⊢
        generalize 30 * Dd = q1' at e1' ⊢
        have e2 : b * (p1 + p1' + 220 * (X + 1) + 200) ≤ Lm * (q1 + q1' + (220 * Tw + 420)) :=
          Nat.mul_le_mul hb (by clear * - e1 e1' h2; omega)
        generalize b * (p1 + p1' + 220 * (X + 1) + 200) = p2 at e2 ⊢
        generalize Lm * (q1 + q1' + (220 * Tw + 420)) = q2 at e2 ⊢
        have e3 : a * (p2 + 30 * (L + n + 2) + Tt + 75 * (RK + 1) + 80 * (RP + 1) + 120) ≤
            Lm * (q2 + 30 * Tw + (80 * Tw + 275)) :=
          Nat.mul_le_mul ha (by clear * - e2 h3 h4; omega)
        have e4 : 25 * b ≤ 25 * Lm := Nat.mul_le_mul_left 25 hb
        generalize a * (p2 + 30 * (L + n + 2) + Tt + 75 * (RK + 1) + 80 * (RP + 1) + 120) = p3
          at e3 ⊢
        generalize Lm * (q2 + 30 * Tw + (80 * Tw + 275)) = q3 at e3 ⊢
        generalize 25 * b = p4 at e4 ⊢
        generalize 25 * Lm = q4 at e4 ⊢
        clear * - e3 e4
        omega
    _ ≤ 2000 * Lm * Lm * Dd * Tw := by
        have q1 : 1 ≤ Lm * Lm := Nat.mul_le_mul hLm hLm
        have q2 : Lm * Lm ≤ Lm * Lm * Dd := Nat.le_mul_of_pos_right _ hD
        have q3 : Lm * Lm * Dd ≤ Lm * Lm * Dd * Tw := Nat.le_mul_of_pos_right _ hT
        have q4 : Lm * Lm * Tw ≤ Lm * Lm * Dd * Tw := by
          rw [show Lm * Lm * Dd * Tw = Lm * Lm * Tw * Dd by ring]; exact Nat.le_mul_of_pos_right _ hD
        have q5 : Lm * Tw ≤ Lm * Lm * Tw := by
          rw [show Lm * Lm * Tw = Lm * Tw * Lm by ring]; exact Nat.le_mul_of_pos_right _ hLm
        have q6 : Lm ≤ Lm * Lm := Nat.le_mul_of_pos_right _ hLm
        have e : Lm * (Lm * (Dd * (130 * Tw + 150) + 30 * Dd + (220 * Tw + 420)) + 30 * Tw +
            (80 * Tw + 275)) + 25 * Lm + 40 = 130 * (Lm * Lm * Dd * Tw) + 180 * (Lm * Lm * Dd) +
            220 * (Lm * Lm * Tw) + 420 * (Lm * Lm) + 110 * (Lm * Tw) + 300 * Lm + 40 := by ring
        rw [e, show 2000 * Lm * Lm * Dd * Tw = 2000 * (Lm * Lm * Dd * Tw) by ring]
        omega

/-! ## 3. One tally call -/

set_option maxRecDepth 20000 in
/-- **One tally call is the tally plus linear work.** -/
theorem sr2cpd_tal_le {V : Sr2ctpV} {N numR numJ W2 R Ltot Kc eA eB ew Q Cp E Tt ne : ℕ}
    (hv : Sr2cpdVals V N numR numJ W2 R Ltot Kc eA eB ew Q Cp)
    (h : Sr2cpdCostH V N numR numJ R Ltot Kc eA eB E) (hCp : 1 ≤ Cp) :
    sr2ctSteps (2 ^ V.Bb) (2 ^ V.m) numJ (sr2crPlanSteps numR numJ V.H) V.NR (V.NR * V.Am) Ltot
      Tt ne R ≤ Tt + 4 * ne + 6000 * 2 ^ E + 6000 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hKK, hKJ, hMx, hP2B, -, -⟩ := sr2cpd_logs hv h hCp
  have hNRH : numR * V.H ≤ V.NR := by rw [hv.NR]; unfold sr2cpNR; omega
  have hTP : sr2crPlanSteps numR numJ V.H ≤ 120 * (V.NR * numJ) + 140 * V.NR + 40 := by
    unfold sr2crPlanSteps
    have := Nat.mul_le_mul_right (120 * numJ + 140) hNRH
    have e : V.NR * (120 * numJ + 140) = 120 * (V.NR * numJ) + 140 * V.NR := by ring
    omega
  have hE1 : V.NR * V.Am ≤ V.NR * V.Am * 2 ^ V.m := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have hRP : R * 2 ^ V.Bb ≤ 19 * 2 ^ E := by
    have h1 := Nat.mul_le_mul_left R hP2B
    have h2 : R * V.K ≤ R * Kc := Nat.mul_le_mul_left R hKK
    have e : R * (2 ^ V.m + 2 * (8 * V.K + 1)) = R * 2 ^ V.m + 16 * (R * V.K) + 2 * R := by ring
    have := h.RM; have := h.RK; have := h.Rd
    omega
  have hJ := h.J; have hNR := h.NR; have hNRJ := h.NRJ; have hEM := h.EM; have hLt := h.Lt
  unfold sr2ctSteps sr2ctWSteps srDivModTabSteps sr2ctPiSteps sr2crSplitESteps sr2crSplitLSteps
    sr2ctTgSteps sr2ctInitSteps sr2ctScatSteps
  generalize sr2crPlanSteps numR numJ V.H = TP at hTP ⊢
  generalize R * 2 ^ V.Bb = RP at hRP ⊢
  generalize V.NR * V.Am * 2 ^ V.m = EM at hEM hE1 ⊢
  generalize V.NR * V.Am = EA at hE1 ⊢
  generalize V.NR * numJ = NJ at hNRJ hTP ⊢
  generalize 2 ^ V.Bb = PB at hP2B ⊢
  generalize 2 ^ V.m = Mx at hMx hP2B ⊢
  generalize 2 ^ E = Z at *
  clear * - hTP hRP hEM hE1 hNRJ hP2B hMx hKJ hJ hNR hLt
  omega

/-! ## 4. The main procedure -/

/-- The setup and the other linear parts. -/
theorem sr2cpd_rest_le {V : Sr2ctpV} {N numR numJ W2 R Ltot Kc eA eB ew Q Cp E : ℕ}
    (hv : Sr2cpdVals V N numR numJ W2 R Ltot Kc eA eB ew Q Cp)
    (h : Sr2cpdCostH V N numR numJ R Ltot Kc eA eB E) (hCp : 1 ≤ Cp) :
    sr2ctpSetupSteps N numR numJ W2 R Ltot Kc eA eB ew Q Cp + sr2ctpLaySteps V.Mexp +
        srBuildPrimeCandsSteps V.Mexp + sr2crReadBlkSteps numR R +
        srKnownToSubSolsSteps (R * V.K) ≤
      700 * E + 300 * 2 ^ E + 300 * (Cp * (E + 6) ^ 4) +
        140 * ((Cp * (E + 6) ^ 4) * (Cp * (E + 6) ^ 4)) + 6000 := by
  obtain ⟨hJ1, hm, hBb, -, hL, hM, hMle, -, hnR, hKK, hKJ, -, -, hlogL, h8K⟩ :=
    sr2cpd_logs hv h hCp
  have hn := h.n; have heA := h.eA; have heB := h.eB; have hJ := h.J; have hLt := h.Lt
  have hRd := h.Rd; have hRw := h.Rw
  have hRK : R * V.K ≤ 2 ^ E := le_trans (Nat.mul_le_mul_left R hKK) h.RK
  have hlog4 : Nat.log 4 (R * V.K + 1) ≤ E := by
    have := hnR; rw [hv.nR] at this; unfold sr2cpRounds at this; omega
  unfold sr2ctpSetupSteps sr2cmParASteps sr2cmParBSteps
  rw [← hv.K, ← hv.m, ← hv.Bb, ← hv.L, ← hv.C0]
  have hMx : sr2cpMexp Cp V.L = V.Mexp := hv.Mexp.symm
  unfold sr2cpMexp at hMx
  rw [hMx]
  have d1 : numJ / 2 ^ V.m ≤ 2 ^ E := le_trans (Nat.div_le_self _ _) hJ
  have d2 : Ltot / V.C0 ≤ 2 ^ E := le_trans (Nat.div_le_self _ _) hLt
  have d3 : Nat.log2 N / Q ≤ E := le_trans (Nat.div_le_self _ _) hn
  have d4 : Nat.log2 V.L ≤ E + 4 := hlogL
  have hsv : Light.sieveTime (2 ^ V.Mexp - 1) ≤
      15 * ((Cp * (E + 6) ^ 4) * (Cp * (E + 6) ^ 4)) + 75 * (Cp * (E + 6) ^ 4) + 35 := by
    unfold Light.sieveTime
    have a1 : 2 ^ V.Mexp - 1 ≤ Cp * (E + 6) ^ 4 := by omega
    have a2 : Nat.log 2 (2 ^ V.Mexp - 1) + 5 ≤ Cp * (E + 6) ^ 4 + 5 :=
      by have := Nat.log_le_self 2 (2 ^ V.Mexp - 1); omega
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 15 a1) a2
    have e : 15 * (Cp * (E + 6) ^ 4) * (Cp * (E + 6) ^ 4 + 5) =
        15 * ((Cp * (E + 6) ^ 4) * (Cp * (E + 6) ^ 4)) + 75 * (Cp * (E + 6) ^ 4) := by ring
    omega
  have hMM : 2 ^ V.Mexp * 2 ^ V.Mexp ≤ (Cp * (E + 6) ^ 4) * (Cp * (E + 6) ^ 4) :=
    Nat.mul_le_mul hM hM
  unfold sr2ctpLaySteps srBuildPrimeCandsSteps srPow2ScalarSteps sr2crReadBlkSteps
    srKnownToSubSolsSteps srLog2Steps
  generalize Light.sieveTime (2 ^ V.Mexp - 1) = sv at hsv ⊢
  generalize 2 ^ V.Mexp * 2 ^ V.Mexp = MM at hMM ⊢
  generalize (Cp * (E + 6) ^ 4) * (Cp * (E + 6) ^ 4) = PP at hsv hMM ⊢
  generalize Cp * (E + 6) ^ 4 = P at *
  generalize R * V.K = RK at *
  generalize 2 ^ V.Mexp = PM at *
  generalize 2 ^ E = Z at *
  clear hv h
  omega

set_option maxRecDepth 20000 in
/-- **The cost of the main procedure.** -/
theorem sr2cpd_main_le {V : Sr2ctpV} {N numR numJ W2 R Ltot Kc eA eB ew Q Cp E Tt ne : ℕ}
    (hv : Sr2cpdVals V N numR numJ W2 R Ltot Kc eA eB ew Q Cp)
    (h : Sr2cpdCostH V N numR numJ R Ltot Kc eA eB E) (hCp : 1 ≤ Cp) :
    sr2ctpMainSteps V N numR numJ W2 R Ltot Kc eA eB ew Q Cp
        (sr2ctSteps (2 ^ V.Bb) (2 ^ V.m) numJ (sr2crPlanSteps numR numJ V.H) V.NR (V.NR * V.Am)
          Ltot Tt ne R) ≤
      (2000 * (Cp * Cp) * (4 * ne + 2 * Cp + 12100) + 500 * (Cp * Cp) + 8000) * (E + 6) ^ 14 *
        (Tt + 2 ^ E) := by
  obtain ⟨-, -, hBb, -, hL, hM, hMle, hC, hnR, hKK, -, -, -, -, -⟩ := sr2cpd_logs hv h hCp
  have hrest := sr2cpd_rest_le hv h hCp
  have htal := sr2cpd_tal_le (Tt := Tt) (ne := ne) hv h hCp
  set Lm := E + 6 with hLm
  set Y := Tt + 2 ^ E with hY
  set A := Lm ^ 14 * Y with hA
  have hZ1 : 1 ≤ 2 ^ E := Nat.one_le_two_pow
  have hY1 : 1 ≤ Y := by omega
  have hLm1 : 1 ≤ Lm := by omega
  have hL4 : 1 ≤ Lm ^ 4 := Nat.one_le_pow _ _ hLm1
  have hLm4 : Lm ≤ Lm ^ 4 := by
    calc Lm = Lm ^ 1 := (pow_one _).symm
      _ ≤ Lm ^ 4 := Nat.pow_le_pow_right hLm1 (by norm_num)
  set U := Lm ^ 4 * Y with hU
  have hYU : Y ≤ U := Nat.le_mul_of_pos_left _ hL4
  have hLU : Lm ≤ U := le_trans hLm4 (Nat.le_mul_of_pos_right _ hY1)
  set cW := 4 * ne + 2 * Cp + 12100 with hcW
  set P := Cp * Lm ^ 4 with hP
  have hP1 : 1 ≤ P := Nat.mul_le_mul hCp hL4
  -- the work of one recovery candidate
  have hW : sr2ctSteps (2 ^ V.Bb) (2 ^ V.m) numJ (sr2crPlanSteps numR numJ V.H) V.NR
      (V.NR * V.Am) Ltot Tt ne R + numJ * (V.Mexp + V.L + 2) + R * V.K + R * 2 ^ V.Bb + V.L +
      numJ + 2 ≤ cW * U := by
    have hRP : R * 2 ^ V.Bb ≤ 19 * 2 ^ E := by
      obtain ⟨-, -, -, -, -, -, -, -, -, hKK', -, -, hP2B, -, -⟩ := sr2cpd_logs hv h hCp
      have h1 := Nat.mul_le_mul_left R hP2B
      have h2 : R * V.K ≤ R * Kc := Nat.mul_le_mul_left R hKK'
      have e : R * (2 ^ V.m + 2 * (8 * V.K + 1)) = R * 2 ^ V.m + 16 * (R * V.K) + 2 * R := by
        ring
      have := h.RM; have := h.RK; have := h.Rd
      omega
    have hRK : R * V.K ≤ 2 ^ E := le_trans (Nat.mul_le_mul_left R hKK) h.RK
    have hX : numJ * (V.Mexp + V.L + 2) ≤ (Cp + 1) * U := by
      have h1 : V.Mexp + V.L + 2 ≤ P + Lm ^ 4 := by omega
      have h2 := Nat.mul_le_mul (le_trans h.J (show 2 ^ E ≤ Y by omega)) h1
      have e : Y * (P + Lm ^ 4) = (Cp + 1) * U := by rw [hP, hU]; ring
      omega
    have hJ := h.J
    have hcU : cW * U = 4 * ne * U + 2 * Cp * U + 12100 * U := by rw [hcW]; ring
    have hne : ne ≤ ne * U := Nat.le_mul_of_pos_right _ (by omega)
    have hCU : Cp * U ≤ 2 * Cp * U := by nlinarith
    rw [hcU]
    generalize sr2ctSteps (2 ^ V.Bb) (2 ^ V.m) numJ (sr2crPlanSteps numR numJ V.H) V.NR
      (V.NR * V.Am) Ltot Tt ne R = T1 at htal ⊢
    generalize numJ * (V.Mexp + V.L + 2) = X at hX ⊢
    have e1 : (Cp + 1) * U = Cp * U + U := by ring
    have e2 : 4 * ne * U = 4 * (ne * U) := by ring
    rw [e1] at hX; rw [e2]
    generalize R * V.K = RK at hRK ⊢
    generalize R * 2 ^ V.Bb = RP at hRP ⊢
    generalize 2 * Cp * U = CU2 at hCU ⊢
    generalize Cp * U = CU at hCU hX
    generalize ne * U = NU at hne ⊢
    generalize 2 ^ E = Z at *
    clear * - htal hX hRK hRP hCU hne hYU hLU hY hL hJ hLm
    omega
  have hrec := sr2cpd_rec_le (a := V.nR) (b := V.Bb) (c := V.C) (Lm := Lm) (Dd := P * P)
    (by omega) (by omega) (by rw [hP]; exact hC) hW hLm1 (Nat.mul_le_mul hP1 hP1)
    (le_trans hY1 (le_trans hYU (Nat.le_mul_of_pos_left _ (by omega))))
  -- the rest
  have hA1 : Y ≤ A := Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ hLm1)
  have hEA : E ≤ A := by
    have : Lm ≤ Lm ^ 14 := by
      calc Lm = Lm ^ 1 := (pow_one _).symm
        _ ≤ Lm ^ 14 := Nat.pow_le_pow_right hLm1 (by norm_num)
    have := Nat.le_mul_of_pos_right (Lm ^ 14) hY1
    omega
  have hPP : P * P ≤ Cp * Cp * A := by
    have : Lm ^ 8 ≤ Lm ^ 14 := Nat.pow_le_pow_right hLm1 (by norm_num)
    have h2 := Nat.mul_le_mul_left (Cp * Cp) (le_trans this (Nat.le_mul_of_pos_right _ hY1))
    calc P * P = Cp * Cp * Lm ^ 8 := by rw [hP]; ring
      _ ≤ Cp * Cp * A := by rw [hA]; exact h2
  have hPP1 : P ≤ P * P := Nat.le_mul_of_pos_right _ hP1
  have hrecA : 2000 * Lm * Lm * (P * P) * (cW * U) = 2000 * (Cp * Cp) * cW * A := by
    rw [hP, hU, hA]; ring
  rw [hrecA] at hrec
  unfold sr2ctpMainSteps
  rw [show (2000 * (Cp * Cp) * cW + 500 * (Cp * Cp) + 8000) * Lm ^ 14 * Y =
    2000 * (Cp * Cp) * cW * A + 500 * (Cp * Cp * A) + 8000 * A by rw [hA]; ring]
  have hZA : 2 ^ E ≤ A := le_trans (show 2 ^ E ≤ Y by omega) hA1
  have hA0 : 1 ≤ A := le_trans hY1 hA1
  generalize srOracleFreeRecoverySteps V.nR (sr2ctSteps (2 ^ V.Bb) (2 ^ V.m) numJ
    (sr2crPlanSteps numR numJ V.H) V.NR (V.NR * V.Am) Ltot Tt ne R) numJ V.L V.Bb V.C V.Mexp
    V.K R = RC at hrec ⊢
  generalize 2000 * (Cp * Cp) * cW * A = B1 at hrec ⊢
  generalize Cp * Cp * A = B2 at hPP ⊢
  generalize sr2ctpSetupSteps N numR numJ W2 R Ltot Kc eA eB ew Q Cp = s1 at hrest ⊢
  generalize sr2ctpLaySteps V.Mexp = s2 at hrest ⊢
  generalize srBuildPrimeCandsSteps V.Mexp = s3 at hrest ⊢
  generalize sr2crReadBlkSteps numR R = s4 at hrest ⊢
  generalize srKnownToSubSolsSteps (R * V.K) = s5 at hrest ⊢
  try rw [← hP] at hrest
  generalize P * P = PP at hrest hPP hPP1
  generalize 2 ^ E = Z at *
  clear * - hrec hrest hPP hPP1 hEA hZA hA0
  omega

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
# Shared-rows 2.8532298, S1c done: the tally sizes (`ModSr2CapRecDoneSize`)

Size facts of `sr2ctpFull_meets` from the capped contract's sizes at the shifted state
`(R − xb, A, B + xb, X, G + xb)` (`xb = eb / log N ∈ [0, w − G]`), the cap `η` and the tally
`ηt ≥ 4η`. The state is given by rationals `Rr A B X G w`; `n = log2 N`; `eA eB ew` are the
dyadic exponents of `A, B, w`.
-/

namespace APSPResearch.Modular.SharedRows

/-- **The row count of the virtual instance** (`hszR`). -/
theorem sr2cpd_szR {N numR Ltot capB Kc numJ W2 eB ew : ℕ} {Rr B w xb η ηt : ℚ}
    (hxb0 : 0 ≤ xb) (hw0 : 0 ≤ w) (hBw : w ≤ B) (hRx : 0 ≤ Rr - xb)
    (hη : 0 ≤ η) (hηt : 4 * η ≤ ηt) (hn : 20 ≤ (Nat.log2 N : ℝ) * ηt)
    (heB : eB = srDyadicExpExact (Nat.log2 N) B) (hew : ew = srDyadicExpExact (Nat.log2 N) w)
    (sR : numR ≤ srExpSizeExact N (Rr - xb + η)) (sB : capB ≤ srExpSizeExact N (B + xb + η))
    (hLt : Ltot ≤ numR * capB) (sK : Kc ≤ srExpSizeExact N (B + xb - w + η)) :
    sr2cpNR numR (2 ^ (sr2cpBb (sr2cpM eB ew numJ) (sr2cpK Kc numJ) - sr2cpM eB ew numJ)) Ltot
      (sr2cpC0 W2 eB) ≤ srExpSizeExact N (Rr + ηt) := by
  set n : ℝ := (Nat.log2 N : ℝ) with hn'
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hr1 : (0 : ℚ) ≤ Rr - xb + η := by linarith
  have hr2 : (0 : ℚ) ≤ B + xb + η := by linarith
  have hr3 : (0 : ℚ) ≤ B + xb - w + η := by linarith
  set jR := srDyadicExpExact (Nat.log2 N) (Rr - xb + η)
  set jB := srDyadicExpExact (Nat.log2 N) (B + xb + η)
  set jK := srDyadicExpExact (Nat.log2 N) (B + xb - w + η)
  have e1 := sr2cp_dexp_le N hr1
  have e2 := sr2cp_dexp_le N hr2
  have e3 := sr2cp_dexp_le N hr3
  have e4 := sr2cp_dexp_gt N (le_trans hw0 hBw); rw [← heB] at e4
  have e5 := sr2cp_dexp_le N hw0; rw [← hew] at e5
  have hY := sr2cp_H_exp (numJ := numJ) (eB := eB) (ew := ew) (jK := jK)
    (Y := n * ((xb + η : ℚ) : ℝ) + 2) sK
    (by push_cast at e1 e2 e3 e4 e5 ⊢; nlinarith)
    (by have : (0 : ℝ) ≤ ((xb + η : ℚ) : ℝ) := by exact_mod_cast (by linarith : (0 : ℚ) ≤ xb + η)
        positivity)
  refine sr2cp_NR_size (jR := jR) (jL := jR + jB) (Z := n * ((Rr + 2 * η : ℚ) : ℝ) + 7) sR
    (le_trans hLt (by rw [pow_add]; exact Nat.mul_le_mul sR sB)) ?_ ?_ (by linarith) ?_
  · push_cast at e1 hY ⊢; nlinarith
  · push_cast at e1 e2 e4 ⊢; nlinarith
  · have : (4 : ℝ) * η ≤ ηt := by exact_mod_cast hηt
    push_cast; nlinarith

/-- `numJ` at the shifted state. -/
theorem sr2cpd_shiftJ {N numJ : ℕ} {B G xb η : ℚ}
    (h : numJ ≤ srExpSizeExact N (B + xb - (G + xb) + η)) :
    numJ ≤ srExpSizeExact N (B - G + η) := by
  rwa [show B + xb - (G + xb) + η = B - G + η by ring] at h

/-- `C0 = max 2^w 2^eB ≤ size(B + ηt)` (`hszB`). -/
theorem sr2cpd_szB {N w eB ew : ℕ} {B wr ηt : ℚ} (hw0 : 0 ≤ wr) (hB : 0 ≤ B)
    (hηt : 0 ≤ ηt) (hBw : 5 / 12 ≤ B - wr) (hn : 12 ≤ Nat.log2 N)
    (heB : eB = srDyadicExpExact (Nat.log2 N) B) (hew : ew = srDyadicExpExact (Nat.log2 N) wr)
    (hord : Sr2TightOrd N wr w) :
    sr2cpC0 (2 ^ w) eB ≤ srExpSizeExact N (B + ηt) := by
  refine sr2cp_C0_size hw0 (by linarith) hB hηt heB hew ?_ ?_
  · have := hord.2; unfold srExpSizeExact at this; rw [← hew] at this; exact this
  · have h1 : (12 : ℝ) ≤ Nat.log2 N := by exact_mod_cast hn
    have h2 : (5 / 12 : ℝ) ≤ (B : ℝ) - wr := by
      have := (Rat.cast_le (K := ℝ)).mpr hBw; push_cast at this; linarith
    have h3 : (0 : ℝ) ≤ ηt := by exact_mod_cast hηt
    nlinarith

/-- `capA ≤ Amax` (`hEMAX`, with `η = 1/Q`). -/
theorem sr2cpd_capA {N Q capA eA : ℕ} {A : ℚ} (hQ : 1 ≤ Q) (hA : 0 ≤ A)
    (heA : eA = srDyadicExpExact (Nat.log2 N) A)
    (sA : capA ≤ srExpSizeExact N (A + 1 / (Q : ℚ))) : capA ≤ sr2cpAmax eA (Nat.log2 N) Q := by
  have := sr2cp_Amax (N := N) hQ hA
  rw [← heA] at this
  exact le_trans sA this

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
# Shared-rows 2.8532298, S1c done: the cost sizes (`ModSr2CapRecDoneCostH`)

`sr2cpd_costH`: `Sr2cpdCostH` at `E = ⌊log₂N · (F − d + 8η)⌋` (`η = 1/Q`) from the capped
contract's sizes at the shifted state `(Rr − xb, A, B + xb, X, G + xb)`. Exponents: `R·Kc` at
`F − w + 3η`, `R·2^m` at `F − xb − w + 3η`, `NR·numJ` at `R + B − G + 5η`, `NR·Am·2^m` at
`F − w + 7η` (`Am ≤ size(A + 2η)` absorbs the factor 2 since `n ≥ Q`).
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2cpc_mul {N x y : ℕ} {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : x ≤ srExpSizeExact N a) (hy : y ≤ srExpSizeExact N b) :
    x * y ≤ srExpSizeExact N (a + b) :=
  (Nat.mul_le_mul hx hy).trans (srExpSizeExact_mul_le N ha hb)

theorem sr2cpc_le {N x : ℕ} {a b : ℚ} (ha : 0 ≤ a) (hab : a ≤ b) (hx : x ≤ srExpSizeExact N a) :
    x ≤ srExpSizeExact N b :=
  hx.trans (srExpSizeExact_mono N ha hab)

/-- `Amax ≤ size(A + 2/Q)` when `Q ≤ log₂N`. -/
theorem sr2cpc_Am {N Q eA : ℕ} {A : ℚ} (hQ : 1 ≤ Q) (hnQ : Q ≤ Nat.log2 N) (hA : 0 ≤ A)
    (heA : eA = srDyadicExpExact (Nat.log2 N) A) :
    sr2cpAmax eA (Nat.log2 N) Q ≤ srExpSizeExact N (A + 1 / (Q : ℚ) + 1 / (Q : ℚ)) := by
  have hq : (0 : ℚ) ≤ 1 / (Q : ℚ) := by positivity
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have h1 : Nat.log2 N / Q ≤ srDyadicExpExact (Nat.log2 N) (1 / (Q : ℚ)) := by
    rw [srDyadicExpExact_ge_iff _ _ hq]
    have : Nat.log2 N / Q * Q ≤ Nat.log2 N := Nat.div_mul_le_self _ _
    have h' : ((Nat.log2 N / Q : ℕ) : ℝ) * Q ≤ Nat.log2 N := by exact_mod_cast this
    push_cast
    rw [mul_one_div, le_div_iff₀ hQr]; exact h'
  have h2 : 1 ≤ Nat.log2 N / Q := (Nat.one_le_div_iff (by omega)).mpr hnQ
  have h3 := srDyadicExpExact_add_le (Nat.log2 N) hA hq
  have h4 := srDyadicExpExact_add_le (Nat.log2 N) (add_nonneg hA hq) hq
  unfold sr2cpAmax srExpSizeExact
  apply Nat.pow_le_pow_right (by norm_num)
  rw [heA]; omega

/-- **The cost sizes.** -/
theorem sr2cpd_costH {N numR numJ W2 R Ltot Kc eA eB ew Q Cp SC ne capA capB : ℕ}
    {Rr A B G w d xb η : ℚ} (hQ : 1 ≤ Q) (hη : η = 1 / (Q : ℚ)) (hnQ : 5 * Q ≤ Nat.log2 N)
    (hxb0 : 0 ≤ xb) (hRx : xb ≤ Rr) (hG0 : 0 ≤ G) (hGw : G ≤ w) (hd0 : 0 ≤ d) (hdw : d ≤ w)
    (hwB : w ≤ B) (hdA : d ≤ A) (hF1 : 1 ≤ Rr + A + B - d)
    (heA : eA = srDyadicExpExact (Nat.log2 N) A) (heB : eB = srDyadicExpExact (Nat.log2 N) B)
    (hew : ew = srDyadicExpExact (Nat.log2 N) w)
    (sR : numR ≤ srExpSizeExact N (Rr - xb + η)) (sJ : numJ ≤ srExpSizeExact N (B - G + η))
    (sA : capA ≤ srExpSizeExact N (A + η)) (sB : capB ≤ srExpSizeExact N (B + xb + η))
    (sK : Kc ≤ srExpSizeExact N (B + xb - w + η))
    (hR : R ≤ numR * capA) (hLt : Ltot ≤ numR * capB) :
    Sr2cpdCostH (sr2ctpV N numR numJ W2 R Ltot Kc eA eB ew Q Cp SC ne) N numR numJ R Ltot Kc eA
      eB (srDyadicExpExact (Nat.log2 N) (Rr + A + B - d + 8 * η)) := by
  have hη0 : 0 < η := by rw [hη]; have : (0 : ℚ) < Q := by exact_mod_cast hQ
                         positivity
  have hw0 : 0 ≤ w := le_trans hG0 hGw
  have hA0 : 0 ≤ A := le_trans hd0 hdA
  set Φ := Rr + A + B - d + 8 * η with hΦ
  have hΦ0 : 0 ≤ Φ := by linarith
  -- the pieces
  have pRA : R ≤ srExpSizeExact N (Rr - xb + η + (A + η)) :=
    hR.trans (sr2cpc_mul (by linarith) (by linarith) sR sA)
  have pM : 2 ^ sr2cpM eB ew numJ ≤ srExpSizeExact N (B - w + η) :=
    sr2cp_Mx_size hw0 hwB hη0.le heB hew
  have hn : (20 : ℝ) ≤ (Nat.log2 N : ℝ) * ((4 * η : ℚ) : ℝ) := by
    have h1 : ((5 * Q : ℕ) : ℝ) ≤ Nat.log2 N := by exact_mod_cast hnQ
    have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
    rw [hη]; push_cast at h1 ⊢
    rw [show (Nat.log2 N : ℝ) * (4 * (1 / (Q : ℝ))) = 4 * Nat.log2 N / Q by ring,
      le_div_iff₀ hQr]
    linarith
  have pNR : sr2cpNR numR (2 ^ (sr2cpBb (sr2cpM eB ew numJ) (sr2cpK Kc numJ) -
      sr2cpM eB ew numJ)) Ltot (sr2cpC0 W2 eB) ≤ srExpSizeExact N (Rr + 4 * η) :=
    sr2cpd_szR (W2 := W2) hxb0 hw0 hwB (by linarith) hη0.le le_rfl hn heB hew sR sB hLt sK
  have pAm : sr2cpAmax eA (Nat.log2 N) Q ≤ srExpSizeExact N (A + η + η) := by
    rw [hη]; exact sr2cpc_Am hQ (by omega) hA0 heA
  have hn1 : Nat.log2 N ≤ srDyadicExpExact (Nat.log2 N) Φ := by
    have := srDyadicExpExact_mono (Nat.log2 N) zero_le_one hF1
    rw [srDyadicExpExact_one] at this
    exact this.trans (srDyadicExpExact_mono _ (by linarith) (by linarith))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hn1, ?_, ?_⟩
  · have : 1 ≤ Nat.log2 N := by omega
    omega
  · exact sr2cpc_le (by linarith) (by linarith) sJ
  · exact sr2cpc_le (by linarith) (by linarith) sR
  · exact sr2cpc_le (by linarith) (by linarith) pRA
  · exact sr2cpc_le (by linarith) (by linarith) (sr2cpc_mul (by linarith) (by linarith) pRA sK)
  · exact sr2cpc_le (by linarith) (by linarith) (sr2cpc_mul (by linarith) (by linarith) pRA pM)
  · exact sr2cpc_le (by linarith) (by linarith) pNR
  · exact sr2cpc_le (by linarith) (by linarith) (sr2cpc_mul (by linarith) (by linarith) pNR sJ)
  · exact sr2cpc_le (by linarith) (by linarith)
      (sr2cpc_mul (by linarith) (by linarith) (sr2cpc_mul (by linarith) (by linarith) pNR pAm) pM)
  · exact sr2cpc_le (by linarith) (by linarith)
      (hLt.trans (sr2cpc_mul (by linarith) (by linarith) sR sB))
  · rw [heA]
    have := srDyadicExpExact_mono (Nat.log2 N) hA0 (show A ≤ Φ by linarith)
    omega
  · rw [heB]
    have := srDyadicExpExact_mono (Nat.log2 N) (le_trans hw0 hwB) (show B ≤ Φ by linarith)
    omega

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
# Shared-rows 2.8532298, S1c done: the steps function and its rate (`ModSr2CapRecDoneRate`)

`sr2cpdSteps`: the capped solver's steps at `(N, es)`: the spec call, the main procedure at
`E = ⌊log₂N (F − d + 8η)⌋` (`sr2cpd_main_le`) with the tally steps `stepsT N es`, and the entry
overhead. `sr2cpd_rate`: it is at most `Cf (log N + 1)^(KS + 14 + KT) N^(F − d + ε)` when
`8η ≤ ε/2`, `F − d ≤ 3` and the tally meets its budget at `ε/2`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The constant of `sr2cpd_main_le`. -/
def sr2cpdCM (ne Cp : ℕ) : ℕ :=
  2000 * (Cp * Cp) * (4 * ne + 2 * Cp + 12100) + 500 * (Cp * Cp) + 8000

/-- The cost exponent `E = ⌊log₂N (F − d + 8η)⌋`. -/
def sr2cpdE (S : Sr2NodeSpec) (η : ℚ) (N : ℕ) (es : List ℕ) : ℕ :=
  srDyadicExpExact (Nat.log2 N) (sr2fsF (S.st (es.map (srExchRate N))) -
    S.d (es.map (srExchRate N)) + 8 * η)

/-- The steps of the capped solver. -/
def sr2cpdSteps (S : Sr2NodeSpec) (η : ℚ) (m Cp CS KS : ℕ) (stepsT : ℕ → List ℕ → ℕ) (N : ℕ)
    (es : List ℕ) : ℕ :=
  sr2ctpTopSteps (CS * (Nat.log2 N + es.sum + 2) ^ KS)
    (sr2cpdCM m Cp * (sr2cpdE S η N es + 6) ^ 14 * (stepsT N es + 2 ^ sr2cpdE S η N es)) m

/-- The rate constant. -/
noncomputable def sr2cpdCf (m Cp CS KS Bdn : ℕ) (CT : ℝ) : ℝ :=
  (CS : ℝ) * (2 * ((m : ℝ) * Bdn + 2)) ^ KS + (sr2cpdCM m Cp : ℝ) * 8 ^ 14 * (CT + 1) +
    20 * m + 120

set_option maxHeartbeats 1000000 in
/-- **The rate of the steps.** -/
theorem sr2cpd_rate {S : Sr2NodeSpec} {η : ℚ} {m Cp CS KS Bdn : ℕ} {stepsT : ℕ → List ℕ → ℕ}
    {CT : ℝ} {KT : ℕ} {ε : ℝ} {N : ℕ} {es : List ℕ} (hN : 1 ≤ N) (hη0 : 0 ≤ η)
    (hη1 : 8 * η ≤ 1) (hηε : 8 * ((η : ℚ) : ℝ) ≤ ε / 2) (hε : 0 < ε) (hCT : 0 ≤ CT)
    (hFd0 : 0 ≤ sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)))
    (hF3 : sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) ≤ 3)
    (hsum : es.sum ≤ m * (Bdn * (Nat.log2 N + 1)))
    (hT : (stepsT N es : ℝ) ≤ sr2stBudget S CT KT (ε / 2) N (es.map (srExchRate N))) :
    (sr2cpdSteps S η m Cp CS KS stepsT N es : ℝ) ≤
      sr2stBudget S (sr2cpdCf m Cp CS KS Bdn CT) (KS + 14 + KT) ε N (es.map (srExchRate N)) := by
  -- unfold everything first
  have eS : (sr2cpdSteps S η m Cp CS KS stepsT N es : ℝ) =
      (CS : ℝ) * ((Nat.log2 N + es.sum + 2 : ℕ) : ℝ) ^ KS +
        (sr2cpdCM m Cp : ℝ) * ((sr2cpdE S η N es + 6 : ℕ) : ℝ) ^ 14 *
          ((stepsT N es : ℝ) + ((2 ^ sr2cpdE S η N es : ℕ) : ℝ)) + 20 * m + 120 := by
    unfold sr2cpdSteps sr2ctpTopSteps; push_cast; ring
  have eB : sr2stBudget S (sr2cpdCf m Cp CS KS Bdn CT) (KS + 14 + KT) ε N
      (es.map (srExchRate N)) = sr2cpdCf m Cp CS KS Bdn CT * (Real.log (N : ℝ) + 1) ^
        (KS + 14 + KT) * (N : ℝ) ^ ((((sr2fsF (S.st (es.map (srExchRate N))) -
          S.d (es.map (srExchRate N))) : ℚ) : ℝ) + ε) := rfl
  have eT : sr2stBudget S CT KT (ε / 2) N (es.map (srExchRate N)) = CT * (Real.log (N : ℝ) + 1) ^
        KT * (N : ℝ) ^ ((((sr2fsF (S.st (es.map (srExchRate N))) -
          S.d (es.map (srExchRate N))) : ℚ) : ℝ) + ε / 2) := rfl
  rw [eS, eB]
  rw [eT] at hT
  have hE0 : 0 ≤ sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) + 8 * η := by
    linarith
  have hEle : (sr2cpdE S η N es : ℝ) ≤ (Nat.log2 N : ℝ) * (((sr2fsF (S.st (es.map (srExchRate N)))
      - S.d (es.map (srExchRate N)) + 8 * η : ℚ)) : ℝ) := srDyadicExpExact_le_mul _ hE0
  have h2E : ((2 ^ sr2cpdE S η N es : ℕ) : ℝ) ≤ (N : ℝ) ^ (((sr2fsF (S.st (es.map (srExchRate N)))
      - S.d (es.map (srExchRate N)) + 8 * η : ℚ)) : ℝ) := srExpSizeExact_le_rpow hN hE0
  have hΦη : (((sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) + 8 * η : ℚ))
      : ℝ) = (((sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) : ℚ)) : ℝ) +
        8 * ((η : ℚ) : ℝ) := by push_cast; ring
  have hΦ0 : (0 : ℝ) ≤ (((sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N))
      : ℚ)) : ℝ) := by exact_mod_cast hFd0
  have hΦ3 : (((sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) : ℚ)) : ℝ)
      ≤ 3 := by exact_mod_cast hF3
  have hη0' : (0 : ℝ) ≤ ((η : ℚ) : ℝ) := by exact_mod_cast hη0
  have hη1' : 8 * ((η : ℚ) : ℝ) ≤ 1 := by exact_mod_cast hη1
  rw [hΦη] at hEle h2E
  generalize (((sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) : ℚ)) : ℝ) =
    Φ at *
  generalize ((η : ℚ) : ℝ) = ηr at *
  generalize sr2cpdE S η N es = E at *
  generalize hn : Nat.log2 N = n at *
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hNr
  have hlog2 : (n : ℝ) ≤ 2 * Real.log N := hn ▸ sr2nrL_log2_le hN
  have hP1 : 1 ≤ (N : ℝ) ^ (Φ + ε / 2) := sr2nrL_one_le hN (by linarith)
  have hPhP : (N : ℝ) ^ (Φ + ε / 2) ≤ (N : ℝ) ^ (Φ + ε) := sr2nrL_mono hN (by linarith)
  have h2E' : ((2 ^ E : ℕ) : ℝ) ≤ (N : ℝ) ^ (Φ + ε / 2) := h2E.trans (sr2nrL_mono hN (by linarith))
  generalize (N : ℝ) ^ (Φ + ε / 2) = Ph at *
  generalize (N : ℝ) ^ (Φ + ε) = P at *
  generalize hΛ : Real.log (N : ℝ) + 1 = Λ at *
  have hΛ1 : 1 ≤ Λ := by linarith
  -- the spec term
  have hbase : n + es.sum + 2 ≤ (m * Bdn + 2) * (n + 1) := by
    have e : (m * Bdn + 2) * (n + 1) = m * (Bdn * (n + 1)) + 2 * n + 2 := by ring
    omega
  have tS : ((n + es.sum + 2 : ℕ) : ℝ) ^ KS ≤ (2 * ((m : ℝ) * Bdn + 2)) ^ KS * Λ ^ KS := by
    have h1 : ((n + es.sum + 2 : ℕ) : ℝ) ≤ ((m : ℝ) * Bdn + 2) * ((n : ℝ) + 1) := by
      exact_mod_cast hbase
    have h2 : ((m : ℝ) * Bdn + 2) * ((n : ℝ) + 1) ≤ (2 * ((m : ℝ) * Bdn + 2)) * Λ := by
      have : (n : ℝ) + 1 ≤ 2 * Λ := by linarith
      have h0 : (0 : ℝ) ≤ (m : ℝ) * Bdn + 2 := by positivity
      nlinarith
    rw [← mul_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (h1.trans h2) KS
  -- the main term
  have hE6 : ((E + 6 : ℕ) : ℝ) ≤ 8 * Λ := by
    have : (n : ℝ) * (Φ + 8 * ηr) ≤ n * 4 :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    push_cast; linarith
  have hΛKT : 1 ≤ Λ ^ KT := one_le_pow₀ hΛ1
  have tM1 : ((E + 6 : ℕ) : ℝ) ^ 14 ≤ (8 * Λ) ^ 14 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hE6 14
  have tM2 : (stepsT N es : ℝ) + ((2 ^ E : ℕ) : ℝ) ≤ (CT + 1) * Λ ^ KT * Ph := by nlinarith
  set cM := (sr2cpdCM m Cp : ℝ) with hcM
  have hcM0 : 0 ≤ cM := Nat.cast_nonneg _
  have tM : cM * ((E + 6 : ℕ) : ℝ) ^ 14 * ((stepsT N es : ℝ) + ((2 ^ E : ℕ) : ℝ)) ≤
      cM * 8 ^ 14 * (CT + 1) * Λ ^ (14 + KT) * Ph := by
    have h0 : (0 : ℝ) ≤ (stepsT N es : ℝ) + ((2 ^ E : ℕ) : ℝ) := by positivity
    calc cM * ((E + 6 : ℕ) : ℝ) ^ 14 * ((stepsT N es : ℝ) + ((2 ^ E : ℕ) : ℝ))
        ≤ cM * (8 * Λ) ^ 14 * ((CT + 1) * Λ ^ KT * Ph) :=
          mul_le_mul (mul_le_mul_of_nonneg_left tM1 hcM0) tM2 h0
            (mul_nonneg hcM0 (pow_nonneg (by linarith) 14))
      _ = cM * 8 ^ 14 * (CT + 1) * Λ ^ (14 + KT) * Ph := by rw [mul_pow, pow_add]; ring
  -- combine
  have hK1 : Λ ^ KS ≤ Λ ^ (KS + 14 + KT) := pow_le_pow_right₀ hΛ1 (by omega)
  have hK2 : Λ ^ (14 + KT) ≤ Λ ^ (KS + 14 + KT) := pow_le_pow_right₀ hΛ1 (by omega)
  have hK0 : 1 ≤ Λ ^ (KS + 14 + KT) := one_le_pow₀ hΛ1
  have hP1' : 1 ≤ P := hP1.trans hPhP
  have hPh0 : 0 ≤ Ph := by linarith
  have hLP : Λ ^ (KS + 14 + KT) ≤ Λ ^ (KS + 14 + KT) * P := le_mul_of_one_le_right (by linarith) hP1'
  have hA2 : 0 ≤ cM * 8 ^ 14 * (CT + 1) := by positivity
  have t1 : (CS : ℝ) * ((n + es.sum + 2 : ℕ) : ℝ) ^ KS ≤
      (CS : ℝ) * (2 * ((m : ℝ) * Bdn + 2)) ^ KS * Λ ^ (KS + 14 + KT) * P := by
    have hB0 : 0 ≤ (2 * ((m : ℝ) * Bdn + 2)) ^ KS := by positivity
    calc (CS : ℝ) * ((n + es.sum + 2 : ℕ) : ℝ) ^ KS
        ≤ (CS : ℝ) * ((2 * ((m : ℝ) * Bdn + 2)) ^ KS * Λ ^ KS) :=
          mul_le_mul_of_nonneg_left tS (Nat.cast_nonneg _)
      _ ≤ (CS : ℝ) * ((2 * ((m : ℝ) * Bdn + 2)) ^ KS * (Λ ^ (KS + 14 + KT) * P)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hK1.trans hLP) hB0)
            (Nat.cast_nonneg _)
      _ = _ := by ring
  have t2 : cM * ((E + 6 : ℕ) : ℝ) ^ 14 * ((stepsT N es : ℝ) + ((2 ^ E : ℕ) : ℝ)) ≤
      cM * 8 ^ 14 * (CT + 1) * Λ ^ (14 + KT) * P := by
    refine tM.trans ?_
    exact mul_le_mul_of_nonneg_left hPhP (mul_nonneg hA2 (by positivity))
  have t2' : cM * 8 ^ 14 * (CT + 1) * Λ ^ (14 + KT) * P ≤
      cM * 8 ^ 14 * (CT + 1) * Λ ^ (KS + 14 + KT) * P :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK2 hA2) (by linarith)
  have t3 : (20 * (m : ℝ) + 120) ≤ (20 * (m : ℝ) + 120) * (Λ ^ (KS + 14 + KT) * P) := by
    have h0 : (0 : ℝ) ≤ 20 * (m : ℝ) + 120 := by positivity
    exact le_mul_of_one_le_right h0 (one_le_mul_of_one_le_of_one_le hK0 hP1')
  unfold sr2cpdCf
  rw [← hcM]
  linarith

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
# Shared-rows 2.8532298, S1c done: one call of the capped solver (`ModSr2CapRecDoneCall`)

`sr2cpd_call`: the first conjunct of `Sr2CapRate` for the program `sr2ctpQ2 m Q Cp iS0 iT0 PS PT`
at index `0`, with steps `sr2cpdSteps` and need `sr2cpdNeed (sr2cpdC0 Cp m Q Bdn) sT kT sS kS`,
given the spec and tally programs (with their polynomial need bounds), `η = 1/Q`, `4η ≤ ηt`
and `20Q + 12 ≤ log₂N`. It applies `sr2ctpFull_meets` and bounds the time by `sr2cpd_main_le`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- `size(r) ≤ N^k` for `0 ≤ r ≤ k`. -/
theorem sr2cpd_size_le_pow {N k : ℕ} {r : ℚ} (hN : 1 ≤ N) (hr0 : 0 ≤ r) (hr : r ≤ k) :
    srExpSizeExact N r ≤ N ^ k := by
  have h1 := srDyadicExpExact_le_mul (Nat.log2 N) hr0
  have h2 : (Nat.log2 N : ℝ) * (r : ℝ) ≤ (Nat.log2 N : ℝ) * k :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hr) (Nat.cast_nonneg _)
  have h3 : srDyadicExpExact (Nat.log2 N) r ≤ Nat.log2 N * k := by
    have : ((srDyadicExpExact (Nat.log2 N) r : ℕ) : ℝ) ≤ ((Nat.log2 N * k : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  unfold srExpSizeExact
  calc 2 ^ srDyadicExpExact (Nat.log2 N) r ≤ 2 ^ (Nat.log2 N * k) :=
        Nat.pow_le_pow_right (by norm_num) h3
    _ = (2 ^ Nat.log2 N) ^ k := by rw [pow_mul]
    _ ≤ N ^ k := Nat.pow_le_pow_left (Nat.log2_self_le (by omega)) k

set_option maxHeartbeats 8000000 in
/-- **One call.** -/
theorem sr2cpd_call {S : Sr2NodeSpec} {L : Sr2LaySpec} {m Q Cp iS0 iT0 Bdn CS KS sT kT sS kS N0t : ℕ}
    {PS PT : Program} {η ηt : ℚ} {stepsT : ℕ → List ℕ → ℕ} {needT needS : List ℕ → Need}
    (har : Sr2Arity S m) (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S)
    (hBd : ∀ xs, S.dom xs → ∀ x ∈ xs, x ≤ (Bdn : ℚ))
    (hQ : 1 ≤ Q) (hη : η = 1 / (Q : ℚ)) (hηt : 4 * η ≤ ηt) (hCp1 : 1 ≤ Cp)
    (hCpS : ∀ L : ℕ, 2 ≤ L → ∃ M : ℕ, 2 ≤ M ∧ 2 ^ M ≤ Cp * L ^ 3 * (Nat.log 2 L + 2) ∧
      L ^ 3 ≤ (Nat.primesLE (2 ^ M - 1)).card)
    (hTb : ∀ ps, (needT ps).word ≤ polyBound sT kT ps ∧ (needT ps).cells ≤ polyBound sT kT ps ∧
      (needT ps).depth ≤ polyBound sT kT ps)
    (hSb : ∀ ps, (needS ps).word ≤ polyBound sS kS ps ∧ (needS ps).cells ≤ polyBound sS kS ps ∧
      (needS ps).depth ≤ polyBound sS kS ps)
    (hmS : ∀ (R : Program) (lim : Limits) (dp N : ℕ) (es : List ℕ) (OUT : ℕ) (μ : ℕ → ℤ),
      es.length = m → S.dom (es.map (srExchRate N)) →
      (needS [N]).Ok lim OUT dp →
      Meets lim (PS ++ R) iS0 dp ([(N : ℤ), (OUT : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ))) μ
        (CS * (Nat.log2 N + es.sum + 2) ^ KS)
        (fun _ μ' => Seg μ' OUT (sr2stSpecExps S N es) ∧ ∀ a < OUT, μ' a = μ a))
    (hmT : ∀ (R : Program) (lim : Limits) (dp N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
        (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
        (π : Fin numJ → Fin nP) (POOL SLOTS BUCKETS SCRATCH : ℕ),
        N0t ≤ N → Sr2TallyPre S ηt N es inst μ csr lim π POOL SLOTS BUCKETS SCRATCH →
        (needT [N, numR, numI, numJ, 2 ^ w]).Ok lim SCRATCH dp →
        Meets lim (PT ++ R) iT0 dp
          ([(N : ℤ), (numR : ℤ), (numI : ℤ), (numJ : ℤ), ((2 ^ w : ℕ) : ℤ)] ++ sr2stCsrArgs csr ++
            [(nP : ℤ), (POOL : ℤ), (SLOTS : ℤ), (BUCKETS : ℤ), (SCRATCH : ℤ)] ++
            es.map (fun e : ℕ => (e : ℤ))) μ
          (stepsT N es)
          (fun _ μ' =>
            (∀ (v : Fin numR) (p : ℕ), csr.eOff v.val ≤ p → p < csr.eOff (v.val + 1) →
              ∀ a : Fin nP, Sr2Buckets μ' BUCKETS nP p a.val
                (sr2stCnt inst π v (csr.eI p) (csr.eD p) a)
                (sr2stSum inst π v (csr.eI p) (csr.eD p) a)) ∧
            ∀ a < SCRATCH, (a < BUCKETS ∨ BUCKETS + 3 * (csr.eOff numR * nP) ≤ a) → μ' a = μ a))
    (Rp : Program) (lim : Limits) (dp N : ℕ) (es : List ℕ) (numR numI numJ w : ℕ)
    (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
    (eb Kc SOLS_OUT SCRATCH : ℕ)
    (hN0 : N0t ≤ N) (hnQ : 20 * Q + 12 ≤ Nat.log2 N) (hdom : S.dom (es.map (srExchRate N)))
    (heb : srExchRate N eb ≤ S.w (es.map (srExchRate N)) - (S.st (es.map (srExchRate N))).G)
    (hsize : Sr2SizeEta N (sr2stShift (S.st (es.map (srExchRate N))) (srExchRate N eb)) η inst)
    (hord : Sr2TightOrd N (S.w (es.map (srExchRate N))) w)
    (hdeg : ∀ v i e, e ∈ inst.E v i → sr2stDeg inst v i e ≤ Kc)
    (hKc : Kc ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).B + srExchRate N eb -
      S.w (es.map (srExchRate N)) + η))
    (hneed : (sr2cpdNeed (sr2cpdC0 Cp m Q Bdn) sT kT sS kS [N, numR, numI, numJ, 2 ^ w]).Ok lim
      SCRATCH dp)
    (hroom : Sr2Room csr lim SCRATCH)
    (hS_sp : SOLS_OUT + 5 * (srListSolsMasked inst sr2stAll).card ≤ SCRATCH)
    (hout : ∀ a, sr2stIn csr a →
      a < SOLS_OUT ∨ SOLS_OUT + 5 * (srListSolsMasked inst sr2stAll).card ≤ a) :
    Meets lim (sr2ctpQ2 m Q Cp iS0 iT0 PS PT ++ Rp) 0 dp
      ([(N : ℤ), (numR : ℤ), (numI : ℤ), (numJ : ℤ), ((2 ^ w : ℕ) : ℤ)] ++ sr2stCsrArgs csr ++
        [(eb : ℤ), (Kc : ℤ), (SOLS_OUT : ℤ), (SCRATCH : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ))) μ
      (sr2cpdSteps S η m Cp CS KS stepsT N es) (sr2fsPost inst sr2stAll SOLS_OUT SCRATCH μ) := by
  have hlen : es.length = m := by
    have := har _ hdom; rwa [List.length_map] at this
  subst hlen
  -- the state
  set xs := es.map (srExchRate N) with hxs
  set st := S.st xs with hst
  set wo := S.w xs with hwo
  set dd := S.d xs with hdd
  set xb := srExchRate N eb with hxb
  set n := Nat.log2 N with hn
  obtain ⟨par, t, ht, hinv⟩ := hset xs hdom
  have hσ : (0 : ℚ) < sr2LSlack := by sr2_slack
  obtain ⟨-, -, -, -, -, -, hwGR, -⟩ := hinv.setup_costs hσ ht
  obtain ⟨hd0, hk0, hdkw, hw3, hA34, hB34⟩ := hinv.strict hσ
  have hX0 := hinv.X_nonneg
  have hXw := hinv.X_le
  have hG0 := hinv.G_nonneg
  have hGw := hinv.G_lt
  have hF3 := hF xs hdom
  simp only [sr2fsF] at hF3
  have hxb0 : 0 ≤ xb := by rw [hxb]; unfold srExchRate; positivity
  have hw0 : 0 ≤ wo := le_trans hX0 hXw
  have hR0 : 0 ≤ st.R := by linarith
  have hQq : (0 : ℚ) < Q := by exact_mod_cast hQ
  have hη0 : 0 < η := by rw [hη]; positivity
  have hη1 : η ≤ 1 := by
    rw [hη, div_le_one hQq]; exact_mod_cast hQ
  have hηηt : η ≤ ηt := by linarith
  have hN1 : 1 ≤ N := by
    have : 2 ^ n ≤ N ∨ N = 0 := by
      rcases Nat.eq_zero_or_pos N with h | h
      · exact Or.inr h
      · exact Or.inl (Nat.log2_self_le (by omega))
    rcases this with h | h
    · exact le_trans Nat.one_le_two_pow h
    · subst h; simp [hn] at hnQ
  -- real size margins
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hnr : (20 : ℝ) * Q + 12 ≤ (n : ℝ) := by exact_mod_cast hnQ
  have hηtQ : (4 : ℝ) ≤ (ηt : ℝ) * Q := by
    have h1 : ((4 * η : ℚ) : ℝ) ≤ (ηt : ℝ) := by exact_mod_cast hηt
    rw [hη] at h1; push_cast at h1
    rw [show (4 : ℝ) * (1 / (Q : ℝ)) = 4 / Q by ring, div_le_iff₀ hQr] at h1
    linarith
  have hgap20 : (20 : ℝ) ≤ (n : ℝ) * (ηt : ℝ) := by
    have h0 : (0 : ℝ) ≤ (ηt : ℝ) := by nlinarith
    nlinarith
  have hgap3 : (3 : ℝ) ≤ (n : ℝ) * ((ηt : ℝ) - ((η : ℚ) : ℝ)) := by
    have hηQ : ((η : ℚ) : ℝ) * Q = 1 := by
      rw [hη]; push_cast; field_simp
    have h0 : (0 : ℝ) ≤ (ηt : ℝ) := by nlinarith
    nlinarith
  -- the sizes
  obtain ⟨sR, sI, sJ, sA, sB⟩ := hsize
  have sR' : numR ≤ srExpSizeExact N (st.R - xb + η) := sR
  have sI' : numI ≤ srExpSizeExact N (st.A - st.X + η) := sI
  have sJ' : numJ ≤ srExpSizeExact N (st.B - st.G + η) := sr2cpd_shiftJ sJ
  have sA' : inst.capA ≤ srExpSizeExact N (st.A + η) := sA
  have sB' : inst.capB ≤ srExpSizeExact N (st.B + xb + η) := sB
  set eA := srDyadicExpExact n st.A with heA
  set eB := srDyadicExpExact n st.B with heB
  set ew := srDyadicExpExact n wo with hew
  set Rr := csr.eOff numR with hRr
  set Ltot := csr.lOff (numR * numJ) with hLtot
  have hlr : ∀ p < csr.lOff (numR * numJ), 0 ≤ μ (csr.L_VAL + p) ∧ μ (csr.L_VAL + p) < 2 ^ w :=
    hroom.lrange
  have hLcap : Ltot ≤ numR * inst.capB := sr2cpd_lOff_le_capB csr hlr
  have hRcap : Rr ≤ numR * inst.capA := sr2nr_eOff_le csr numR le_rfl
  -- the program
  obtain ⟨pr, hp0, tal⟩ := sr2ctp_slots es.length Q Cp iS0 iT0 PS PT Rp
  set V := sr2ctpV N numR numJ (2 ^ w) Rr Ltot Kc eA eB ew Q Cp SCRATCH es.length with hV
  -- the need facts
  have hRw : Rr ≤ numR * numI * 2 ^ w := by
    have := sr2stT_eOff_le csr numR le_rfl; rw [← mul_assoc] at this; exact this
  have hLw : Ltot ≤ numR * numJ * 2 ^ w := sr2crm_lOff_le csr _ le_rfl
  have hB3 : st.B ≤ 3 := by linarith
  have hA3 : st.A ≤ 3 := by linarith
  have hKc4 : Kc ≤ N ^ 4 := hKc.trans (sr2cpd_size_le_pow hN1 (by linarith) (by push_cast; linarith))
  have heA3 : 2 ^ eA ≤ N ^ 3 := sr2cpd_size_le_pow hN1 (by linarith) (by push_cast; linarith)
  have heB3 : 2 ^ eB ≤ N ^ 3 := sr2cpd_size_le_pow hN1 (by linarith) (by push_cast; linarith)
  have hewB : ew ≤ eB := srDyadicExpExact_mono n hw0 (by linarith)
  have hbelow := hroom.below
  have hLO : csr.L_OFF ≤ SCRATCH :=
    (hbelow _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨le_rfl, by omega⟩)))))).le
  have hI0 : 0 < numI := (csr.eI 0).pos
  have hctx : 0 < Rr → 0 < numJ → csr.T_TAB ≤ SCRATCH ∧ csr.E_OFF ≤ SCRATCH ∧
      csr.E_I ≤ SCRATCH ∧ csr.E_D ≤ SCRATCH ∧ csr.L_OFF ≤ SCRATCH ∧ csr.L_VAL ≤ lim.space := by
    intro h1 h2
    have hIJ : 0 < numI * numJ := Nat.mul_pos hI0 h2
    have hs := hroom.sentinel
    have h1' : 0 < csr.eOff numR := h1
    have hs' : csr.L_VAL ≤ lim.space := by have := Nat.two_pow_pos w; omega
    refine ⟨(hbelow _ (Or.inl ⟨le_rfl, by omega⟩)).le,
      (hbelow _ (Or.inr (Or.inl ⟨le_rfl, by omega⟩))).le,
      (hbelow _ (Or.inr (Or.inr (Or.inl ⟨le_rfl, by omega⟩)))).le,
      (hbelow _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨le_rfl, by omega⟩))))).le, hLO, hs'⟩
  have NF := sr2cpd_needF (ne := es.length) (Bdn := Bdn) (needT := needT) (needS := needS)
    (Kc := Kc) (eA := eA) (eB := eB) (ew := ew) (Q := Q) (Cp := Cp) hV hneed hTb hSb hN1 hCp1 hRw
    hLw hKc4 heA3 heB3 hewB hLO hctx
  obtain ⟨hW, hFW, hSCR, hsw, hdep, htneed, hsneed, hwes⟩ := NF
  -- the spec call
  have hspecM : Meets lim (sr2ctpQ2 es.length Q Cp iS0 iT0 PS PT ++ Rp) (sr2ctpIdxOf iS0).iSpec
      (dp + 1) ([(N : ℤ), (SCRATCH : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ))) μ
      (CS * (Nat.log2 N + es.sum + 2) ^ KS)
      (fun _ μ' => μ' (SCRATCH + 1) = (eA : ℤ) ∧ μ' (SCRATCH + 2) = (eB : ℤ) ∧
        μ' (SCRATCH + 5) = (ew : ℤ) ∧ ∀ a < SCRATCH, μ' a = μ a) := by
    have h1 := hmS [] lim (dp + 1) N es SCRATCH μ rfl hdom hsneed
    have h2 := sr2ctp_meetsS (ne := es.length) (Q := Q) (Cp := Cp) (iT0 := iT0) (PT := PT) h1 Rp
    refine Meets.mono h2 le_rfl ?_
    rintro r μ' ⟨hseg, hkeep⟩
    have g1 := hseg 1 (by simp [sr2stSpecExps])
    have g2 := hseg 2 (by simp [sr2stSpecExps])
    have g5 := hseg 5 (by simp [sr2stSpecExps])
    simp only [sr2stSpecExps, List.map_cons, List.map_nil, List.getElem_cons_succ,
      List.getElem_cons_zero] at g1 g2 g5
    exact ⟨g1, g2, g5, hkeep⟩
  -- the tally
  have hTal : Sr2ctTalHyp S ηt N es lim (sr2ctpQ2 es.length Q Cp iS0 iT0 PS PT ++ Rp)
      (iT0 + 40 + PS.length) (stepsT N es) needT numI numJ w V.m := by
    intro dp' numR' inst' μ' csr' π POOL SLOTS BUCKETS SCR hpre hok
    exact sr2ctp_meetsT (ne := es.length) (Q := Q) (Cp := Cp) (iS0 := iS0) (PS := PS)
      (hmT [] lim dp' N es numR' numI numJ w (2 ^ V.m) inst' μ' csr' π POOL SLOTS BUCKETS SCR hN0
        hpre hok) Rp
  -- the planner
  have hPlan := sr2crPlan_hypC inst (NRmax := V.NR) (Hmax := V.H) tal.plan tal.row hsw hFW.Hw
    hFW.Hw'
  -- the sizes
  have hBw : wo ≤ st.B := by linarith
  have hRx : xb ≤ st.R := by linarith
  have hn12 : 12 ≤ n := by omega
  have hszR := sr2cpd_szR (W2 := 2 ^ w) (Kc := Kc) (numJ := numJ) hxb0 hw0 hBw (by linarith)
    hη0.le hηt hgap20 heB hew sR' sB' hLcap hKc
  have hszI : numI ≤ srExpSizeExact N (st.A - st.X + ηt) := sr2cpc_le (by linarith) (by linarith) sI'
  have hszJ : numJ ≤ srExpSizeExact N (st.B - st.G + ηt) := sr2cpc_le (by linarith) (by linarith) sJ'
  have hszA : inst.capA ≤ srExpSizeExact N (st.A + ηt) := sr2cpc_le (by linarith) (by linarith) sA'
  have hszB := sr2cpd_szB (ηt := ηt) hw0 (by linarith) (by linarith) (by linarith) hn12 heB hew hord
  have hsl3 := sr2cp_Mx_size (numJ := numJ) (η := ηt) hw0 hBw (by linarith) heB hew
  have hsl5 := sr2cp_slots_size hG0 hGw.le hBw hη0.le hηηt hgap3 heB hew sJ'
  have hEMAX : V.NR * inst.capA ≤ V.NR * V.Am :=
    Nat.mul_le_mul_left _ (sr2cpd_capA hQ (by linarith) heA (hη ▸ sA'))
  have hwes' : ∀ e ∈ es, (e : ℤ) ≤ lim.word := by
    intro e he
    apply hwes
    have h := hBd xs hdom (srExchRate N e) (List.mem_map_of_mem he)
    unfold srExchRate at h
    have hL0 : (0 : ℚ) ≤ (Nat.log2 N : ℚ) := Nat.cast_nonneg _
    have hpos : (0 : ℚ) < max 1 (Nat.log2 N : ℚ) := lt_max_of_lt_left one_pos
    rw [div_le_iff₀ hpos] at h
    have : (e : ℚ) ≤ Bdn * ((Nat.log2 N : ℚ) + 1) :=
      h.trans (mul_le_mul_of_nonneg_left (max_le (by linarith) (by linarith)) (Nat.cast_nonneg _))
    exact_mod_cast this
  have hFull := sr2ctpFull_meets (Ds := sr2cpdPT sT kT N numR numI numJ (2 ^ w) + 4) (by omega) pr
    hp0 tal.work tal.div tal.dm tal.pi tal.se tal.sl tal.copy tal.tg tal.fill tal.init tal.scat csr
    (eb := eb) (SOLS_OUT := SOLS_OUT) rfl rfl rfl hspecM hN1 hQ hCp1 hdep hsw hroom hS_sp hout hdeg
    hCpS hwes' hW hPlan hTal hSCR Nat.one_le_two_pow
    (le_of_eq (sr2cp_P2B_eq (sr2cp_m_le_Bb _ _))) hEMAX (sr2cp_W2_le_C0 _ _)
    (sr2cp_NR sr2cp_C0_pos) hFW.Cw hFW.Lw hFW.Nw hFW.Rw hFW.Iw hFW.Sw hFW.w3 hFW.Jw hFW.Mw hdom
    hszR hszI hszJ hszA hszB hord (sr2cp_slots _ _) sr2cp_Mx_le hsl3 (sr2cp_slots_pos _ _) hsl5
    htneed
  refine hFull.mono_time ?_
  -- the time
  have hF1 : 1 ≤ st.R + st.A + st.B - dd := by linarith
  have hcost := sr2cpd_costH (W2 := 2 ^ w) (Cp := Cp) (SC := SCRATCH) (ne := es.length) hQ hη
    (by omega) hxb0 hRx hG0 hGw.le hd0.le (by linarith) hBw (by linarith) hF1 heA heB hew sR' sJ'
    sA' sB' hKc hRcap hLcap
  have hmain := sr2cpd_main_le (Tt := stepsT N es) (ne := es.length)
    (sr2cpd_vals N numR numJ (2 ^ w) Rr Ltot Kc eA eB ew Q Cp SCRATCH es.length) hcost hCp1
  unfold sr2cpdSteps sr2ctpTopSteps
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left hmain _) _) _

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
# Shared-rows 2.8532298, S1c: final assembly (`ModSr2CapRecDone`)
-/

namespace APSPResearch.Modular.SharedRows

open Light

set_option maxHeartbeats 4000000 in
/-- **S1c. Recovery of capped reads from bucket marks.** -/
theorem sr2st_cap_of_tally_done : stub_pi% @sr2st_cap_of_tally.stmt := by
  intro S L m har hspec hset hF hbd h ε hε
  obtain ⟨ηt, N0t, PT, iT0, stepsT, needT, CT, KT, hηt0, hN0t, hCT, hpolyT, hmT, hrT⟩ :=
    h (ε / 2) (by linarith)
  obtain ⟨PS, iS0, CS, KS, needS, hpolyS, hmS⟩ := hspec
  obtain ⟨Cp, hCp0, hCpS⟩ := sr_exists_prime_exp
  obtain ⟨sT, kT, hTb⟩ := hpolyT
  obtain ⟨sS, kS, hSb⟩ := hpolyS
  obtain ⟨Bq, hBq⟩ := hbd
  obtain ⟨Bdn, hBdn⟩ : ∃ B : ℕ, B = ⌈Bq⌉₊ := ⟨_, rfl⟩
  have hBd : ∀ xs, S.dom xs → ∀ x ∈ xs, x ≤ (Bdn : ℚ) := fun xs hxs x hx =>
    le_trans (hBq xs hxs x hx) (hBdn ▸ Nat.le_ceil Bq)
  obtain ⟨Q, hQd⟩ : ∃ Q : ℕ, Q = ⌈max (4 / (ηt : ℝ)) (16 / ε)⌉₊ + 8 := ⟨_, rfl⟩
  have hQ8 : 8 ≤ Q := by omega
  have hQ1 : 1 ≤ Q := by omega
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ1
  have hQc : max (4 / (ηt : ℝ)) (16 / ε) ≤ Q := by
    rw [hQd]; push_cast
    linarith [Nat.le_ceil (max (4 / (ηt : ℝ)) (16 / ε))]
  have hηt0r : (0 : ℝ) < (ηt : ℝ) := by exact_mod_cast hηt0
  have hQ4 : (4 : ℝ) ≤ Q * (ηt : ℝ) := by
    have := (div_le_iff₀ hηt0r).mp ((le_max_left _ _).trans hQc); linarith
  have hQ16 : (16 : ℝ) ≤ Q * ε := by
    have := (div_le_iff₀ hε).mp ((le_max_right _ _).trans hQc); linarith
  set η : ℚ := 1 / (Q : ℚ) with hη
  have hηr : ((η : ℚ) : ℝ) = 1 / (Q : ℝ) := by rw [hη]; push_cast; ring
  have hηt4 : 4 * η ≤ ηt := by
    have : ((4 * η : ℚ) : ℝ) ≤ (ηt : ℝ) := by
      push_cast; rw [hηr, show (4 : ℝ) * (1 / (Q : ℝ)) = 4 / Q by ring, div_le_iff₀ hQr]
      linarith
    exact_mod_cast this
  have hη0 : 0 < η := by rw [hη]; have : (0 : ℚ) < Q := by exact_mod_cast hQ1
                         positivity
  have hη8 : 8 * η ≤ 1 := by
    rw [hη]; have : (8 : ℚ) ≤ Q := by exact_mod_cast hQ8
    rw [show (8 : ℚ) * (1 / (Q : ℚ)) = 8 / Q by ring, div_le_one (by positivity)]; exact this
  have hηε : 8 * ((η : ℚ) : ℝ) ≤ ε / 2 := by
    rw [hηr, show (8 : ℝ) * (1 / (Q : ℝ)) = 8 / Q by ring, div_le_iff₀ hQr]; linarith
  refine ⟨η, max N0t (2 ^ (20 * Q + 12)), sr2ctpQ2 m Q Cp iS0 iT0 PS PT, 0,
    sr2cpdSteps S η m Cp CS KS stepsT, sr2cpdNeed (sr2cpdC0 Cp m Q Bdn) sT kT sS kS,
    sr2cpdCf m Cp CS KS Bdn CT, KS + 14 + KT, hη0, ?_, ?_, sr2cpd_need_poly _ _ _ _ _, ?_, ?_⟩
  · exact le_trans Nat.one_le_two_pow (le_max_right _ _)
  · unfold sr2cpdCf; positivity
  · intro Rp lim dp N es numR numI numJ w inst μ csr eb Kc SOLS_OUT SCRATCH hN hdom heb hsize hord
      hdeg hKc hneed hroom hS_sp hout
    have hN2 : 2 ^ (20 * Q + 12) ≤ N := le_trans (le_max_right _ _) hN
    have hnQ : 20 * Q + 12 ≤ Nat.log2 N :=
      (Nat.le_log2 (by have := Nat.one_le_two_pow (n := 20 * Q + 12); omega)).mpr hN2
    exact sr2cpd_call har hset hF hBd hQ1 rfl hηt4 hCp0 hCpS hTb hSb hmS hmT Rp lim dp N es numR
      numI numJ w inst μ csr eb Kc SOLS_OUT SCRATCH (le_trans (le_max_left _ _) hN) hnQ hdom heb
      hsize hord hdeg hKc hneed hroom hS_sp hout
  · intro N es hN hdom
    have hN1 : 1 ≤ N := le_trans Nat.one_le_two_pow (le_trans (le_max_right _ _) hN)
    have hlen : es.length = m := by
      have := har _ hdom; rwa [List.length_map] at this
    obtain ⟨par, t, ht, hinv⟩ := hset _ hdom
    have hσ : (0 : ℚ) < sr2LSlack := by sr2_slack
    obtain ⟨hd0, hk0, hdkw, hw3, hA34, hB34⟩ := hinv.strict hσ
    have hRG := hinv.RG
    have hG0 := hinv.G_nonneg
    have hGw := hinv.G_lt
    have hF3 := hF _ hdom
    simp only [sr2fsF] at hF3
    have hσ0 : (0 : ℚ) ≤ sr2LSlack := hσ.le
    have hes : ∀ e ∈ es, e ≤ Bdn * (Nat.log2 N + 1) := by
      intro e he
      have h := hBd _ hdom (srExchRate N e) (List.mem_map_of_mem he)
      unfold srExchRate at h
      have hL0 : (0 : ℚ) ≤ (Nat.log2 N : ℚ) := Nat.cast_nonneg _
      have hpos : (0 : ℚ) < max 1 (Nat.log2 N : ℚ) := lt_max_of_lt_left one_pos
      rw [div_le_iff₀ hpos] at h
      have : (e : ℚ) ≤ Bdn * ((Nat.log2 N : ℚ) + 1) :=
        h.trans (mul_le_mul_of_nonneg_left (max_le (by linarith) (by linarith)) (Nat.cast_nonneg _))
      exact_mod_cast this
    have hsum : es.sum ≤ m * (Bdn * (Nat.log2 N + 1)) := by
      have := List.sum_le_card_nsmul es _ hes
      rwa [hlen, smul_eq_mul] at this
    exact sr2cpd_rate hN1 hη0.le hη8 hηε hε hCT (by simp only [sr2fsF]; linarith)
      (by simp only [sr2fsF]; linarith) hsum (hrT N es (le_trans (le_max_left _ _) hN) hdom)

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
# W16(a) affine kind RAM, E0 pe: the dyadic exponents are `O(nB)` (`ModSr2LayAffineKindRamE0PTime`)

Prefix `sr2lake0pt`.
For `0 ≤ η ≤ sr2lakEmax L`:

* **`sr2lake0pt_lr`**: `ℓ + 1 ≤ bw · nB` (`ℓ = log₂ N`), from the block cover
  `λ_j Lr ≤ ns_j bw`, `Σ_j λ_j = 1` and `Lr = (ℓ + 1)(1 + η/δ) ≥ ℓ + 1`;
* **`sr2lake0pt_Z`**: `z⁺_p + z⁻_p ≤ 2 Xc_p · bw · nB`, with the `η`-free constant
  `Xc_p = ⌈Xp_p(Emax)⌉₊` (`|x_p| ≤ Xp_p(η) ≤ Xp_p(Emax)`, `sr2laktru_absX`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- The `η`-free exponent constant `⌈Xp_p(Emax)⌉₊`. -/
noncomputable def sr2lake0ptXc (L : Sr2LaySpec) (n p : ℕ) : ℕ :=
  ⌈sr2laktruXp L n (sr2lakEmax L) p⌉₊

section T

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  {n : ℕ} {η : ℚ} {N : ℕ} {es : List ℕ}

theorem sr2lake0pt_nw_pos (hbw : 1 ≤ sr2lakBw L n) : 0 < sr2lakNw L n := by
  rcases Nat.eq_zero_or_pos (sr2lakNw L n) with h | h
  · exfalso
    have e : sr2lakBw L n = sr2lakBp L (sr2lakNw L n) := rfl
    rw [e, h] at hbw
    unfold sr2lakBp at hbw
    omega
  · exact h

include hk hL in
/-- **`ℓ + 1 ≤ bw · nB`.** -/
theorem sr2lake0pt_lr (hbw : 1 ≤ sr2lakBw L n) (hη : 0 ≤ η)
    (hdom : S.dom (es.map (srExchRate N))) :
    Nat.log2 N + 1 ≤ sr2lakBw L n * (sr2lakLay L n η N es).nB := by
  have hnw := sr2lake0pt_nw_pos hbw
  have hδ := sr2laksg_del_pos hk hL
  have hcov : ∀ j : Fin L.nb, ((L.lam (sr2lnksXs N es) j : ℚ) : ℝ) * sr2lnksLr L η N ≤
      ((sr2lakNs L n η N es j * sr2lakBw L n : ℕ) : ℝ) := fun j =>
    sr2laksg_cover (L := L) (η := η) (N := N) (es := es) hnw j
  have hsum : ∑ j, ((L.lam (sr2lnksXs N es) j : ℚ) : ℝ) = 1 := by
    have h := hL.lam_sum (sr2lnksXs N es) hdom
    rw [← Rat.cast_sum, h, Rat.cast_one]
  have hLr : ((Nat.log2 N : ℝ) + 1) ≤ sr2lnksLr L η N := by
    show _ ≤ ((((Nat.log2 N : ℚ) + 1) * (1 + η / sr2lnksDel L) : ℚ) : ℝ)
    have h1 : (0 : ℚ) ≤ η / sr2lnksDel L := div_nonneg hη hδ.le
    have h2 : ((Nat.log2 N : ℚ) + 1) ≤ ((Nat.log2 N : ℚ) + 1) * (1 + η / sr2lnksDel L) := by
      have : (0 : ℚ) ≤ (Nat.log2 N : ℚ) + 1 := by positivity
      nlinarith
    exact_mod_cast h2
  have hall : sr2lnksLr L η N ≤ ((sr2lakBw L n * (sr2lakLay L n η N es).nB : ℕ) : ℝ) := by
    rw [sr2lakzw_nB_eq, Finset.mul_sum]
    push_cast
    calc sr2lnksLr L η N = ∑ j, ((L.lam (sr2lnksXs N es) j : ℚ) : ℝ) * sr2lnksLr L η N := by
          rw [← Finset.sum_mul, hsum, one_mul]
      _ ≤ ∑ j, ((sr2lakNs L n η N es j * sr2lakBw L n : ℕ) : ℝ) :=
          Finset.sum_le_sum fun j _ => hcov j
      _ = _ := by push_cast; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have : ((Nat.log2 N + 1 : ℕ) : ℝ) ≤ ((sr2lakBw L n * (sr2lakLay L n η N es).nB : ℕ) : ℝ) := by
    push_cast at hall ⊢; linarith
  exact_mod_cast this

include hk hL in
/-- `|x_p| ≤ Xc_p` for `0 ≤ η ≤ Emax`. -/
theorem sr2lake0pt_absX (hη : 0 ≤ η) (hηm : η ≤ sr2lakEmax L)
    (hdom : S.dom (es.map (srExchRate N))) (p : ℕ) :
    |sr2laktrX L n η N es p| ≤ (sr2lake0ptXc L n p : ℚ) := by
  have h1 := sr2laktru_absX hk hL n hη hdom p
  have hδ := sr2laksg_del_pos hk hL
  have h2 : sr2laktruXp L n η p ≤ sr2laktruXp L n (sr2lakEmax L) p := by
    unfold sr2laktruXp sr2lbqEe
    have : η / sr2lnksDel L ≤ sr2lakEmax L / sr2lnksDel L := div_le_div_of_nonneg_right hηm hδ.le
    have : 0 ≤ ∑ j, |sr2laktrG L p j| := sum_nonneg fun j _ => abs_nonneg _
    nlinarith
  exact h1.trans (h2.trans (Nat.le_ceil _))

include hk hL in
/-- **The dyadic exponents**: `z⁺_p + z⁻_p ≤ 2 Xc_p · (ℓ + 1)`. -/
theorem sr2lake0pt_Zl (hη : 0 ≤ η) (hηm : η ≤ sr2lakEmax L)
    (hdom : S.dom (es.map (srExchRate N))) (p : ℕ) :
    sr2lake0Zp L n η N es p + sr2lake0Zm L n η N es p ≤
      2 * sr2lake0ptXc L n p * (Nat.log2 N + 1) := by
  have hX := sr2lake0pt_absX (n := n) hk hL hη hηm hdom p
  have hxl := (abs_le.1 hX)
  set x := sr2laktrX L n η N es p
  set c := sr2lake0ptXc L n p
  have hl : (0 : ℚ) ≤ (Nat.log2 N : ℚ) := by positivity
  have hp : sr2lake0Zp L n η N es p ≤ c * (Nat.log2 N + 1) := by
    unfold sr2lake0Zp
    rw [Nat.ceil_le]
    push_cast
    have : x * ((Nat.log2 N : ℚ) + 1) ≤ (c : ℚ) * ((Nat.log2 N : ℚ) + 1) :=
      mul_le_mul_of_nonneg_right hxl.2 (by positivity)
    exact this
  have hm : sr2lake0Zm L n η N es p ≤ c * (Nat.log2 N + 1) := by
    unfold sr2lake0Zm
    apply Nat.floor_le_of_le
    push_cast
    have : -x * (Nat.log2 N : ℚ) ≤ (c : ℚ) * (Nat.log2 N : ℚ) :=
      mul_le_mul_of_nonneg_right (by linarith) hl
    nlinarith
  have : 2 * c * (Nat.log2 N + 1) = c * (Nat.log2 N + 1) + c * (Nat.log2 N + 1) := by ring
  omega

include hk hL in
/-- **The dyadic exponents are `O(nB)`**: `z⁺_p + z⁻_p ≤ 2 Xc_p · bw · nB`. -/
theorem sr2lake0pt_Z (hbw : 1 ≤ sr2lakBw L n) (hη : 0 ≤ η) (hηm : η ≤ sr2lakEmax L)
    (hdom : S.dom (es.map (srExchRate N))) (p : ℕ) :
    sr2lake0Zp L n η N es p + sr2lake0Zm L n η N es p ≤
      2 * sr2lake0ptXc L n p * (sr2lakBw L n * (sr2lakLay L n η N es).nB) :=
  (sr2lake0pt_Zl hk hL hη hηm hdom p).trans
    (Nat.mul_le_mul_left _ (sr2lake0pt_lr hk hL hbw hη hdom))

end T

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
# W16(a) affine kind RAM, E0 pe: the own time is `O(Sz²)` (`ModSr2LayAffineKindRamE0PTm`)

Prefix `sr2lake0pt2`. The two expression times `sr2lake0pgT` (`sr2lake0pt2G`, `η`-free bound
`cG · Sz`) and the division `a1sKQT E` (`≤ 30 (cE + 1)² Sz²`), for `0 ≤ η ≤ Emax`, `bw ≥ 1`.
Sorry-free and compiled:
* `E0PBnd`: **`sr2lake0pb_pe_lt`**: `pe pre < 2^E`, `E = sr2lake0pbE` (so `size pe ≤ E`);
* `E0PTl` (tail with eP/eQ/a1sKQ), `E0PPre` (prefix with QL/QM, `sr2lake0pa_test`), `E0PCf`
  (installed-code facts `sr2lake0pf_facts`, frame locals);
* `E0PMain`: **`sr2lake0pa_meets`**: the full `Meets` of the pe contract (value `fam.pe pre`,
  memory below BASE kept), under explicit hypotheses: sub-needs Ok at `MT`/`SC` (depth `dp+1`),
  `SC + D ≤ space` (`D ≥ 9 + dep eQ, eP`), `dp + 2 < depth`, `bw ≥ 1`, `es.length = m`, and the
  word facts `Sr2lake0paW` (`2Q+1`, `2 Q 2^E + 2`, `wz`, `wc`, `wld` at `sr2lake0pxIn`);
* this file: `sr2lake0pt2G` (`= sr2lake0pgT` at any input, `rfl`), **`sr2lake0pt2_G`**
  (`G ≤ cG · Sz`), **`sr2lake0pt2_E`** (`a1sKQT E ≤ 30 (cE+1)² Sz²`).

**Remaining** (planned `E0PNd`, `E0PDone`):
1. `T η N es := QL.T + QM.T + 60 + (ΣQ_i.T + 35 + (100 + (1000 + G) + (100 + (200 + G)) +
   a1sKQT E + 40))` (exactly the time of `sr2lake0pa_meets`, with `sr2lake0pt2_G_eq`);
   `hT`: each sub `T ≤ C_i (NTb + Isz + 1) Sz^{K_i}`, `G ≤ cG Sz`, `a1sKQT E ≤ … Sz²`; take
   `K = max K_i + 2`, `Sz ≥ 2`. `bw ≥ 1` from `hbw` as in `sr2lakec_T_log`.
2. `need η ps := ⟨ΣW_sub + Wown, 28 + 18(2+nb) + 36 N + max(cells_L, cells_M, STmax + 1 +
   max(cells_i, Dc)), 2 + max depths⟩`, with `N = ps.getD 0 0`, sub-needs `QL.need η [N]`,
   `QM.need η ps`, `Q_i.need η ps`, `Dc = 9 + max (dep eQ) (dep eP)` (a constant).
   Word: `Q·2^E ≤ M²·2^{K Sz + K0}` factor by factor (`D_p ≤ M 2^{(Ls + 8Rc + 20 + X) Sz + ck_p}`,
   `DX, DK ≤ 2^{22 Sz}`, `DI ≤ 2^{5 Sz}`, `rad ≤ Rc = 272 Wc!` (`sr2lakzw_rad_le`),
   `JT ≤ dX + SP`, `Lin_p ≤ l_p.sum · nB` (`sr2lake0pt2_lin`), `z ≤ 2 Xc bw Sz`
   (`sr2lake0pt2_z`)); `M = max 1 μtot ≤ 1 + numR numJ 2^w` (`card (inst.L v j) ≤ 2^w`);
   `Sz ≤ 12 Wc nB + 2` (`sr2lakec_sz_le`), `Wc nB + 1 ≤ (Wc (nb+2) + 1)(log₂ N + 1)`
   (`sr2lakec_T_log`, needs `hbw` and `η ≤ Emax`); `2^{a (log₂N+1)}` is polynomial
   (`sr2lakrv_pb_exp`). `STmax(N) = 2^{5 (12 tN + 2)}` bounds `labS·labT`.
   PolyNeedN: as `sr2lakqen_need_poly` plus the `numR, numJ, 2^w` factor (polyBound of `ps`).
3.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- The expression time at the recipe layout (it does not read the test values). -/
noncomputable def sr2lake0pt2G (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) : ℕ :=
  sr2lake0pgT L.nb (sr2lake0pvL L n 0) (sr2lake0pvL L n 1) (sr2lake0pvIn L n η N es 0 0 0 0 0 0 0 0 0)


/-- `Σ_{j<nb} l[j] ns_j ≤ Σ l · nB`. -/
theorem sr2lake0pt2_lin (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) (l : List ℕ) :
    sr2lake0prLin l (sr2lakrflNs L n η N es) L.nb ≤ l.sum * (sr2lakLay L n η N es).nB := by
  unfold sr2lake0prLin
  have hs : ∑ j ∈ range L.nb, sr2lakrflNs L n η N es j = (sr2lakLay L n η N es).nB := by
    rw [sr2lakzw_nB_eq, ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun j _ => ?_
    simp [sr2lakrflNs, j.isLt]
  rw [← hs, mul_sum]
  exact sum_le_sum fun j _ => Nat.mul_le_mul_right _ (sr2lake0pg_getD_le_sum l j)

/-- The `G` constant. -/
noncomputable def sr2lake0pt2cG (L : Sr2LaySpec) (n : ℕ) : ℕ :=
  7000 + 30 * (17 + (sr2lake0pvL L n 0).sum + (sr2lake0pvL L n 1).sum +
    2 * (sr2lake0ptXc L n 0 + sr2lake0ptXc L n 1) * sr2lakBw L n) + 2 * (L.nb * (15 * L.nb + 300))

/-- The `E` constant. -/
noncomputable def sr2lake0pt2cE (L : Sr2LaySpec) (n : ℕ) : ℕ :=
  20 + 2 * (sr2lake0ptXc L n 0 + sr2lake0ptXc L n 1) * sr2lakBw L n

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  {n : ℕ} {η : ℚ} {N : ℕ} {es : List ℕ}

include hk hL in
/-- `z⁺_p, z⁻_p ≤ 2 Xc_p bw Sz`. -/
theorem sr2lake0pt2_z (hbw : 1 ≤ sr2lakBw L n) (hη : 0 ≤ η) (hηm : η ≤ sr2lakEmax L)
    (hdom : S.dom (es.map (srExchRate N))) (p : ℕ) :
    sr2lake0Zp L n η N es p + sr2lake0Zm L n η N es p ≤
      2 * sr2lake0ptXc L n p * sr2lakBw L n * sr2lakqSz (sr2lakLay L n η N es) := by
  have h := sr2lake0pt_Z hk hL hbw hη hηm hdom p
  have : (sr2lakLay L n η N es).nB ≤ sr2lakqSz (sr2lakLay L n η N es) := by
    unfold sr2lakqSz; omega
  calc _ ≤ 2 * sr2lake0ptXc L n p * (sr2lakBw L n * (sr2lakLay L n η N es).nB) := h
    _ ≤ 2 * sr2lake0ptXc L n p * (sr2lakBw L n * sr2lakqSz (sr2lakLay L n η N es)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this)
    _ = _ := by ring

include hk hL in
/-- **`G ≤ cG · Sz`.** -/
theorem sr2lake0pt2_G (hbw : 1 ≤ sr2lakBw L n) (hη : 0 ≤ η) (hηm : η ≤ sr2lakEmax L)
    (hdom : S.dom (es.map (srExchRate N))) :
    sr2lake0pt2G L n η N es ≤ sr2lake0pt2cG L n * sr2lakqSz (sr2lakLay L n η N es) := by
  set lay := sr2lakLay L n η N es with hlay
  set Z := sr2lakqSz lay with hZ
  have hZ1 : 2 ≤ Z := by rw [hZ]; unfold sr2lakqSz; omega
  have hJ : lay.JT ≤ lay.dX + lay.SP := sr2lakrj_JT_le L n η N es
  have h0 := sr2lake0pt2_z hk hL hbw hη hηm hdom 0
  have h1 := sr2lake0pt2_z hk hL hbw hη hηm hdom 1
  have hl0 := sr2lake0pt2_lin L n η N es (sr2lake0pvL L n 0)
  have hl1 := sr2lake0pt2_lin L n η N es (sr2lake0pvL L n 1)
  rw [← hlay] at h0 h1 hl0 hl1
  have hnB : lay.nB ≤ Z := by rw [hZ]; unfold sr2lakqSz; omega
  have hl0' : (sr2lake0pvL L n 0).sum * lay.nB ≤ (sr2lake0pvL L n 0).sum * Z :=
    Nat.mul_le_mul_left _ hnB
  have hl1' : (sr2lake0pvL L n 1).sum * lay.nB ≤ (sr2lake0pvL L n 1).sum * Z :=
    Nat.mul_le_mul_left _ hnB
  have hsz : lay.RHO + lay.mF + lay.mO + lay.nB + lay.dX + lay.SP ≤ Z := by
    rw [hZ]; unfold sr2lakqSz; omega
  unfold sr2lake0pt2G sr2lake0pgT sr2lake0prE1 sr2lake0prE2 sr2lake0pt2cG
  simp only [sr2lake0pvIn]
  rw [← hlay]
  set X := 2 * (sr2lake0ptXc L n 0 + sr2lake0ptXc L n 1) * sr2lakBw L n
  have hX : 2 * sr2lake0ptXc L n 0 * sr2lakBw L n * Z + 2 * sr2lake0ptXc L n 1 * sr2lakBw L n * Z
      = X * Z := by ring
  have hc : 2 * (L.nb * (15 * L.nb + 300)) ≤ 2 * (L.nb * (15 * L.nb + 300)) * Z :=
    Nat.le_mul_of_pos_right _ (by omega)
  have e : (7000 + 30 * (17 + (sr2lake0pvL L n 0).sum + (sr2lake0pvL L n 1).sum + X) +
      2 * (L.nb * (15 * L.nb + 300))) * Z = 7000 * Z + 30 * (17 * Z) +
      30 * ((sr2lake0pvL L n 0).sum * Z) + 30 * ((sr2lake0pvL L n 1).sum * Z) + 30 * (X * Z) +
      2 * (L.nb * (15 * L.nb + 300)) * Z := by ring
  rw [e]
  nlinarith

include hk hL in
/-- **`a1sKQT E ≤ 30 (cE + 1)² Sz²`.** -/
theorem sr2lake0pt2_E (hbw : 1 ≤ sr2lakBw L n) (hη : 0 ≤ η) (hηm : η ≤ sr2lakEmax L)
    (hdom : S.dom (es.map (srExchRate N))) :
    a1sKQT (sr2lake0pbE L n η N es) ≤
      30 * (sr2lake0pt2cE L n + 1) ^ 2 * sr2lakqSz (sr2lakLay L n η N es) ^ 2 := by
  set lay := sr2lakLay L n η N es with hlay
  set Z := sr2lakqSz lay with hZ
  have hZ1 : 2 ≤ Z := by rw [hZ]; unfold sr2lakqSz; omega
  have h0 := sr2lake0pt2_z hk hL hbw hη hηm hdom 0
  have h1 := sr2lake0pt2_z hk hL hbw hη hηm hdom 1
  rw [← hlay, ← hZ] at h0 h1
  have hsz : lay.AP + lay.SP + lay.RL + lay.TP + lay.RT + lay.dX + lay.dZ ≤ Z := by
    rw [hZ]; unfold sr2lakqSz; omega
  have hE : sr2lake0pbE L n η N es + 1 ≤ (sr2lake0pt2cE L n + 1) * Z := by
    unfold sr2lake0pbE sr2lake0pt2cE
    rw [← hlay]
    have e : (20 + 2 * (sr2lake0ptXc L n 0 + sr2lake0ptXc L n 1) * sr2lakBw L n + 1) * Z =
      21 * Z + (2 * sr2lake0ptXc L n 0 * sr2lakBw L n * Z + 2 * sr2lake0ptXc L n 1 *
        sr2lakBw L n * Z) := by ring
    rw [e]
    omega
  unfold a1sKQT
  calc 30 * (sr2lake0pbE L n η N es + 1) ^ 2 ≤ 30 * ((sr2lake0pt2cE L n + 1) * Z) ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hE 2)
    _ = _ := by ring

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
# W16(a) affine kind RAM, E0 pe: the word facts in `Sz` (`ModSr2LayAffineKindRamE0PW`)

Prefix `sr2lake0pw`. At the recipe input, for `0 ≤ η ≤ Emax`, `bw ≥ 1`, every word fact of
`Sr2lake0paW` is at most **`sr2lake0pwB = 8 ck₀ ck₁ M² 2^{cW Sz} + Cc`**, where `cW` and `Cc` do not
depend on `η`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Generic arithmetic -/

theorem sr2lake0pw_prod17 (k : ℕ) : ∏ _j ∈ range k, 17 = 17 ^ k := by simp

theorem sr2lake0pw_prodc (k c : ℕ) : ∏ _j ∈ range k, c = c ^ k := by simp

/-- `x ≤ 2^a`, `a ≤ b` ⇒ `x ≤ 2^b`. -/
theorem sr2lake0pw_le_pow {x a b : ℕ} (h : x ≤ 2 ^ a) (hab : a ≤ b) : x ≤ 2 ^ b :=
  h.trans (Nat.pow_le_pow_right (by norm_num) hab)

/-- The `D_p` bound. -/
theorem sr2lake0pw_D {M Lin rad E1 E2 lab ck zp lsum Rc X Z : ℕ} (hLin : Lin ≤ lsum * Z)
    (hrad : rad ≤ Rc) (hE1 : E1 ≤ 4 * Z) (hE2 : E2 ≤ Z) (hlab : lab ≤ 2 ^ (5 * Z))
    (hz : zp ≤ X * Z) :
    M * 2 ^ Lin * ((∏ _j ∈ range E1, rad) * ∏ _j ∈ range E2, 17) * lab * ck * 2 ^ zp ≤
      M * ck * 2 ^ ((lsum + 4 * Rc + 10 + X) * Z) := by
  rw [sr2lake0pw_prodc, sr2lake0pw_prod17]
  have h1 : 2 ^ Lin ≤ 2 ^ (lsum * Z) := Nat.pow_le_pow_right (by norm_num) hLin
  have h2 : rad ^ E1 ≤ 2 ^ (Rc * (4 * Z)) := by
    have : rad ≤ 2 ^ Rc := hrad.trans Nat.lt_two_pow_self.le
    calc rad ^ E1 ≤ (2 ^ Rc) ^ E1 := Nat.pow_le_pow_left this _
      _ = 2 ^ (Rc * E1) := by rw [← pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hE1)
  have h3 : 17 ^ E2 ≤ 2 ^ (5 * Z) :=
    (sr2lake0pb_17 E2).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h4 : 2 ^ zp ≤ 2 ^ (X * Z) := Nat.pow_le_pow_right (by norm_num) hz
  calc M * 2 ^ Lin * (rad ^ E1 * 17 ^ E2) * lab * ck * 2 ^ zp ≤
      M * 2 ^ (lsum * Z) * (2 ^ (Rc * (4 * Z)) * 2 ^ (5 * Z)) * 2 ^ (5 * Z) * ck * 2 ^ (X * Z) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul h2 h3)) hlab)) h4
    _ = M * ck * 2 ^ ((lsum + 4 * Rc + 10 + X) * Z) := by
        ring

/-- The `Q` bound from the factor bounds. -/
theorem sr2lake0pw_Q {d0 d1 d2 d3 d4 M c0 c1 a0 a1 a2 a3 a4 : ℕ} (h0 : d0 ≤ M * c0 * 2 ^ a0)
    (h1 : d1 ≤ M * c1 * 2 ^ a1) (h2 : d2 ≤ 2 ^ a2) (h3 : d3 ≤ 2 ^ a3) (h4 : d4 ≤ 2 ^ a4) :
    sr2lake0pmQ d0 d1 d2 d3 d4 ≤ M * M * (c0 * c1) * 2 ^ (a0 + a1 + a2 + a3 + a4) := by
  unfold sr2lake0pmQ
  calc d0 * d1 * d2 * d3 * d4 ≤ M * c0 * 2 ^ a0 * (M * c1 * 2 ^ a1) * 2 ^ a2 * 2 ^ a3 * 2 ^ a4 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h0 h1) h2) h3) h4
    _ = _ := by rw [pow_add, pow_add, pow_add, pow_add]; ring

/-! ## 2. The constants -/

/-- `Rc = 272 Wc!` (the radix bound). -/
noncomputable def sr2lake0pwRc (L : Sr2LaySpec) (n : ℕ) : ℕ := 272 * Nat.factorial (sr2lakzwWc L n)

/-- `X = 2 (Xc₀ + Xc₁) bw` (the exponent slope). -/
noncomputable def sr2lake0pwX (L : Sr2LaySpec) (n : ℕ) : ℕ :=
  2 * (sr2lake0ptXc L n 0 + sr2lake0ptXc L n 1) * sr2lakBw L n

/-- The `2^{· Sz}` slope of `Q 2^E`. -/
noncomputable def sr2lake0pwcW (L : Sr2LaySpec) (n : ℕ) : ℕ :=
  (sr2lake0pvL L n 0).sum + (sr2lake0pvL L n 1).sum + 8 * sr2lake0pwRc L n +
    2 * sr2lake0pwX L n + sr2lake0pt2cE L n + 100

/-- The constant word part. -/
noncomputable def sr2lake0pwCc (L : Sr2LaySpec) (n : ℕ) : ℕ :=
  17 * 2 ^ 17 + sr2lake0pmCk L n 0 + sr2lake0pmCk L n 1 + L.nb + 8 + (sr2lake0pvL L n 0).sum +
    (sr2lake0pvL L n 1).sum + sr2lake0pwRc L n

/-- **The word bound** at size `Z` and mass bound `M`. -/
noncomputable def sr2lake0pwB (L : Sr2LaySpec) (n Z M : ℕ) : ℕ :=
  8 * (sr2lake0pmCk L n 0 * sr2lake0pmCk L n 1) * (M * M) * 2 ^ (sr2lake0pwcW L n * Z) +
    sr2lake0pwCc L n

theorem sr2lake0pw_B_mono (L : Sr2LaySpec) (n : ℕ) {Z Z' M M' : ℕ} (hZ : Z ≤ Z') (hM : M ≤ M') :
    sr2lake0pwB L n Z M ≤ sr2lake0pwB L n Z' M' := by
  unfold sr2lake0pwB
  have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (Nat.mul_le_mul_left (sr2lake0pwcW L n) hZ)
  have := Nat.mul_le_mul hM hM
  gcongr

/-! ## 3. The layout facts -/

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  {n : ℕ} {η : ℚ} {N : ℕ} {es : List ℕ}

/-- The field bounds of the layout in `Sz`. -/
structure Sr2lake0pwF (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) (Z : ℕ) : Prop where
  E1 : (sr2lakLay L n η N es).mF + (sr2lakLay L n η N es).mO + ((sr2lakLay L n η N es).nB +
    (sr2lakLay L n η N es).nB) + ((sr2lakLay L n η N es).mF + (sr2lakLay L n η N es).mO +
    ((sr2lakLay L n η N es).nB + (sr2lakLay L n η N es).nB)) ≤ 4 * Z
  E2 : (sr2lakLay L n η N es).mF + (sr2lakLay L n η N es).JT + (sr2lakLay L n η N es).RHO ≤ Z
  lab : (sr2lakLay L n η N es).labS * (sr2lakLay L n η N es).labT ≤ 2 ^ (5 * Z)
  labS : (sr2lakLay L n η N es).labS ≤ 2 ^ (5 * Z)
  labT : (sr2lakLay L n η N es).labT ≤ 2 ^ (5 * Z)
  rad : sr2lagRad (sr2lakLay L n η N es) ≤ sr2lake0pwRc L n
  mF : (sr2lakLay L n η N es).mF ≤ Z
  mO : (sr2lakLay L n η N es).mO ≤ Z
  RHO : (sr2lakLay L n η N es).RHO ≤ Z
  nB : (sr2lakLay L n η N es).nB ≤ Z
  JT : (sr2lakLay L n η N es).JT ≤ Z
  Z2 : 2 ≤ Z

theorem sr2lake0pw_F (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) :
    Sr2lake0pwF L n η N es (sr2lakqSz (sr2lakLay L n η N es)) := by
  have hJ : (sr2lakLay L n η N es).JT ≤ (sr2lakLay L n η N es).dX + (sr2lakLay L n η N es).SP := sr2lakrj_JT_le L n η N es
  have hZ : sr2lakqSz (sr2lakLay L n η N es) = (sr2lakLay L n η N es).nB + (sr2lakLay L n η N es).dX + (sr2lakLay L n η N es).dZ + (sr2lakLay L n η N es).mF + (sr2lakLay L n η N es).mO + (sr2lakLay L n η N es).RHO + (sr2lakLay L n η N es).AP +
      (sr2lakLay L n η N es).SP + (sr2lakLay L n η N es).RL + (sr2lakLay L n η N es).TP + (sr2lakLay L n η N es).RT + 2 := rfl
  have hS : (sr2lakLay L n η N es).labS ≤ 2 ^ ((sr2lakLay L n η N es).AP + 5 * (sr2lakLay L n η N es).SP + (sr2lakLay L n η N es).RL) := by
    unfold Sr2lakLay.labS
    rw [pow_add, pow_add]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (sr2lake0pb_17 _))
  have hT : (sr2lakLay L n η N es).labT = 2 ^ ((sr2lakLay L n η N es).TP + (sr2lakLay L n η N es).RT) := by unfold Sr2lakLay.labT; rw [pow_add]
  have hST : (sr2lakLay L n η N es).labS * (sr2lakLay L n η N es).labT ≤ 2 ^ (5 * sr2lakqSz (sr2lakLay L n η N es)) := by
    rw [hT]
    refine (Nat.mul_le_mul_right _ hS).trans ?_
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  exact ⟨by omega, by omega, hST, sr2lake0pw_le_pow hS (by omega),
    by rw [hT]; exact Nat.pow_le_pow_right (by norm_num) (by omega),
    sr2lakzw_rad_le L n η N es, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-! ## 4. The bound -/

include hk hL in
/-- **`Q 2^E ≤ B / 8`** (and the other word facts) at the recipe input. -/
theorem sr2lake0pw_QE (hbw : 1 ≤ sr2lakBw L n) (hη : 0 ≤ η) (hηm : η ≤ sr2lakEmax L)
    (hdom : S.dom (es.map (srExchRate N))) {numR numI numJ w nP : ℕ}
    (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP) (pre : List ℕ)
    (LAY MT PARB : ℕ) :
    sr2lake0pxQ L n (sr2lake0pxIn L n η N es inst π pre LAY MT PARB) *
        2 ^ sr2lake0pbE L n η N es ≤
      sr2lake0pmCk L n 0 * sr2lake0pmCk L n 1 * (max 1 (sr2lattMuTot inst) *
        max 1 (sr2lattMuTot inst)) *
        2 ^ (sr2lake0pwcW L n * sr2lakqSz (sr2lakLay L n η N es)) := by
  set Z := sr2lakqSz (sr2lakLay L n η N es) with hZ
  have F := sr2lake0pw_F L n η N es
  rw [← hZ] at F
  have z0 := sr2lake0pt2_z hk hL hbw hη hηm hdom 0
  have z1 := sr2lake0pt2_z hk hL hbw hη hηm hdom 1
  rw [← hZ] at z0 z1
  have hX0 : sr2lake0Zp L n η N es 0 ≤ sr2lake0pwX L n * Z := by
    have : 2 * sr2lake0ptXc L n 0 * sr2lakBw L n * Z ≤ sr2lake0pwX L n * Z := by
      unfold sr2lake0pwX; gcongr; omega
    omega
  have hX1 : sr2lake0Zp L n η N es 1 ≤ sr2lake0pwX L n * Z := by
    have : 2 * sr2lake0ptXc L n 1 * sr2lakBw L n * Z ≤ sr2lake0pwX L n * Z := by
      unfold sr2lake0pwX; gcongr; omega
    omega
  have hl0 := sr2lake0pt2_lin L n η N es (sr2lake0pvL L n 0)
  have hl1 := sr2lake0pt2_lin L n η N es (sr2lake0pvL L n 1)
  have hl0' := hl0.trans (Nat.mul_le_mul_left _ F.nB)
  have hl1' := hl1.trans (Nat.mul_le_mul_left _ F.nB)
  have hD0 := sr2lake0pw_D (M := max 1 (sr2lattMuTot inst)) (ck := sr2lake0pmCk L n 0) hl0' F.rad
    F.E1 F.E2 F.lab hX0
  have hD1 := sr2lake0pw_D (M := max 1 (sr2lattMuTot inst)) (ck := sr2lake0pmCk L n 1) hl1' F.rad
    F.E1 F.E2 F.lab hX1
  have hDX : sr2lake0prDX (sr2lake0pxIn L n η N es inst π pre LAY MT PARB) ≤ 2 ^ (22 * Z) := by
    unfold sr2lake0prDX
    rw [sr2lake0pw_prodc, show 2 ^ (22 * Z) = (2 ^ 22) ^ Z by rw [pow_mul]]
    exact (Nat.pow_le_pow_left (by norm_num) _).trans (Nat.pow_le_pow_right (by norm_num) F.mF)
  have hDI : sr2lake0prDI (sr2lake0pxIn L n η N es inst π pre LAY MT PARB) ≤ 2 ^ (5 * Z) := by
    unfold sr2lake0prDI
    rw [sr2lake0pw_prod17]
    exact (sr2lake0pb_17 _).trans (Nat.pow_le_pow_right (by norm_num) (by have := F.RHO; show 5 * (sr2lakLay L n η N es).RHO ≤ 5 * Z; omega))
  have hDK : sr2lake0prDK (sr2lake0pxIn L n η N es inst π pre LAY MT PARB) ≤ 2 ^ (22 * Z) := by
    unfold sr2lake0prDK
    have h1 : 2 ^ (17 * (sr2lakLay L n η N es).mO) ≤ 2 ^ (17 * Z) :=
      Nat.pow_le_pow_right (by norm_num) (by have := F.mO; omega)
    refine (Nat.mul_le_mul h1 hDI).trans ?_
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hQ := sr2lake0pw_Q hD0 hD1 hDX hDK hDI
  have hE : sr2lake0pbE L n η N es + 1 ≤ (sr2lake0pt2cE L n + 1) * Z := by
    have hsz : (sr2lakLay L n η N es).AP + (sr2lakLay L n η N es).SP +
        (sr2lakLay L n η N es).RL + (sr2lakLay L n η N es).TP + (sr2lakLay L n η N es).RT +
        (sr2lakLay L n η N es).dX + (sr2lakLay L n η N es).dZ ≤ Z := by
      rw [hZ]; unfold sr2lakqSz; omega
    unfold sr2lake0pbE sr2lake0pt2cE
    have e : (20 + 2 * (sr2lake0ptXc L n 0 + sr2lake0ptXc L n 1) * sr2lakBw L n + 1) * Z =
      21 * Z + (2 * sr2lake0ptXc L n 0 * sr2lakBw L n * Z + 2 * sr2lake0ptXc L n 1 *
        sr2lakBw L n * Z) := by ring
    rw [e]
    have := F.Z2
    omega
  have hE2 : 2 ^ sr2lake0pbE L n η N es ≤ 2 ^ ((sr2lake0pt2cE L n + 1) * Z) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  unfold sr2lake0pxQ sr2lake0prQ sr2lake0prD0 sr2lake0prD1 sr2lake0prBD sr2lake0prE1 sr2lake0prE2
  refine (Nat.mul_le_mul hQ hE2).trans ?_
  rw [mul_assoc, ← pow_add]
  have : ((sr2lake0pvL L n 0).sum + 4 * sr2lake0pwRc L n + 10 + sr2lake0pwX L n) * Z +
      ((sr2lake0pvL L n 1).sum + 4 * sr2lake0pwRc L n + 10 + sr2lake0pwX L n) * Z + 22 * Z +
      22 * Z + 5 * Z + (sr2lake0pt2cE L n + 1) * Z ≤ sr2lake0pwcW L n * Z := by
    calc _ = ((sr2lake0pvL L n 0).sum + (sr2lake0pvL L n 1).sum + 8 * sr2lake0pwRc L n +
          2 * sr2lake0pwX L n + sr2lake0pt2cE L n + 70) * Z := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by unfold sr2lake0pwcW; omega)
  calc max 1 (sr2lattMuTot inst) * max 1 (sr2lattMuTot inst) *
        (sr2lake0pmCk L n 0 * sr2lake0pmCk L n 1) * 2 ^ (((sr2lake0pvL L n 0).sum +
          4 * sr2lake0pwRc L n + 10 + sr2lake0pwX L n) * Z + ((sr2lake0pvL L n 1).sum +
          4 * sr2lake0pwRc L n + 10 + sr2lake0pwX L n) * Z + 22 * Z + 22 * Z + 5 * Z +
          (sr2lake0pt2cE L n + 1) * Z) ≤
      max 1 (sr2lattMuTot inst) * max 1 (sr2lattMuTot inst) *
        (sr2lake0pmCk L n 0 * sr2lake0pmCk L n 1) * 2 ^ (sr2lake0pwcW L n * Z) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) this)
    _ = _ := by ring

/-- The `ns` sum is `nB`. -/
theorem sr2lake0pw_ns (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) :
    ∑ j ∈ range L.nb, sr2lakrflNs L n η N es j = (sr2lakLay L n η N es).nB := by
  rw [sr2lakzw_nB_eq, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun j _ => ?_
  simp [sr2lakrflNs, j.isLt]

include hk hL in
/-- **The word facts** `Sr2lake0paW` at any word `W ≥ B(Sz, max 1 μ_tot)`. -/
theorem sr2lake0pw_W (hbw : 1 ≤ sr2lakBw L n) (hη : 0 ≤ η) (hηm : η ≤ sr2lakEmax L)
    (hdom : S.dom (es.map (srExchRate N))) {numR numI numJ w nP : ℕ}
    (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP) (pre : List ℕ)
    (LAY MT PARB : ℕ) {W : ℤ}
    (hW : ((sr2lake0pwB L n (sr2lakqSz (sr2lakLay L n η N es)) (max 1 (sr2lattMuTot inst)) : ℕ) :
      ℤ) ≤ W) :
    Sr2lake0paW W L n (sr2lake0pxIn L n η N es inst π pre LAY MT PARB) (sr2lake0pbE L n η N es) := by
  set Z := sr2lakqSz (sr2lakLay L n η N es) with hZ
  set M := max 1 (sr2lattMuTot inst) with hM
  set K := sr2lake0pmCk L n 0 * sr2lake0pmCk L n 1 with hK
  set T := K * (M * M) * 2 ^ (sr2lake0pwcW L n * Z) with hT
  have hQE := sr2lake0pw_QE hk hL hbw hη hηm hdom inst π pre LAY MT PARB
  rw [← hZ, ← hM, ← hK, ← hT] at hQE
  have F := sr2lake0pw_F L n η N es
  rw [← hZ] at F
  have z0 := sr2lake0pt2_z hk hL hbw hη hηm hdom 0
  have z1 := sr2lake0pt2_z hk hL hbw hη hηm hdom 1
  rw [← hZ] at z0 z1
  have hXZ : 2 * sr2lake0ptXc L n 0 * sr2lakBw L n * Z + 2 * sr2lake0ptXc L n 1 * sr2lakBw L n * Z
      = sr2lake0pwX L n * Z := by unfold sr2lake0pwX; ring
  have hM1 : 1 ≤ M := le_max_left _ _
  have hK1 : 1 ≤ K := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero
    (by have := sr2lake0pa_ck_pos L n 0; omega) (by have := sr2lake0pa_ck_pos L n 1; omega))
  have hP1 : 1 ≤ 2 ^ (sr2lake0pwcW L n * Z) := Nat.one_le_two_pow
  have hMM : M ≤ M * M := Nat.le_mul_of_pos_left _ (by omega)
  have hTge : ∀ a ≤ sr2lake0pwcW L n * Z, M * 2 ^ a ≤ T := fun a ha => by
    calc M * 2 ^ a ≤ (M * M) * 2 ^ (sr2lake0pwcW L n * Z) :=
          Nat.mul_le_mul hMM (Nat.pow_le_pow_right (by norm_num) ha)
      _ ≤ K * (M * M) * 2 ^ (sr2lake0pwcW L n * Z) := by
          rw [mul_assoc K]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hcW : sr2lake0pwX L n * Z + 6 * Z ≤ sr2lake0pwcW L n * Z := by
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by unfold sr2lake0pwcW; omega)
  have hB : sr2lake0pwB L n Z M = 8 * T + sr2lake0pwCc L n := by
    unfold sr2lake0pwB; rw [hT, hK]; ring
  rw [hB] at hW
  have hQ1 : sr2lake0pxQ L n (sr2lake0pxIn L n η N es inst π pre LAY MT PARB) ≤ T :=
    le_trans (Nat.le_mul_of_pos_right _ (by positivity)) hQE
  have hCc : 2 ≤ sr2lake0pwCc L n := by unfold sr2lake0pwCc; omega
  -- the `z⁻` part
  have hz2 : ∀ z ≤ sr2lake0pwX L n * Z, 2 ^ z + z ≤ 2 * T := fun z hz => by
    have h1 := hTge z (by omega)
    have h2 : z < 2 ^ z := Nat.lt_two_pow_self
    have : 2 ^ z ≤ M * 2 ^ z := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hzm0 := hz2 (sr2lake0Zm L n η N es 0) (by omega)
  have hzm1 := hz2 (sr2lake0Zm L n η N es 1) (by omega)
  -- the load part
  have hlin : (sr2lake0pwX L n + 6) * Z < 2 ^ ((sr2lake0pwX L n + 6) * Z) := Nat.lt_two_pow_self
  have hl1 := hTge ((sr2lake0pwX L n + 6) * Z) (by rw [Nat.add_mul]; exact hcW)
  have hl2 := hTge (5 * Z) (by omega)
  have hl3 := hTge 0 (Nat.zero_le _)
  have hns := sr2lake0pw_ns L n η N es
  have hpos : ∀ a, 2 ^ a ≤ M * 2 ^ a := fun a => Nat.le_mul_of_pos_left _ (by omega)
  have := hpos ((sr2lake0pwX L n + 6) * Z)
  have := hpos (5 * Z)
  have hS := F.labS
  have hTT := F.labT
  have hr := F.rad
  have hmF := F.mF
  have hmO := F.mO
  have hRHO := F.RHO
  have hnB := F.nB
  have hJT := F.JT
  have e : (sr2lake0pwX L n + 6) * Z = sr2lake0pwX L n * Z + 6 * Z := by ring
  simp only [pow_zero, mul_one] at hl3
  have key : ∀ v : ℕ, v ≤ 8 * T + sr2lake0pwCc L n → (v : ℤ) ≤ W := fun v hv =>
    le_trans (by exact_mod_cast hv) hW
  refine ⟨key _ (by omega), key _ (by omega), key _ ?_, key _ ?_, key _ ?_⟩
  · show 2 ^ sr2lake0Zm L n η N es 0 + sr2lake0Zm L n η N es 0 + 2 ^ sr2lake0Zm L n η N es 1 +
      sr2lake0Zm L n η N es 1 + 1 ≤ _
    omega
  · unfold sr2lake0pwCc; omega
  · show (sr2lakLay L n η N es).nB + (sr2lakLay L n η N es).mF + (sr2lakLay L n η N es).mO +
      (sr2lakLay L n η N es).RHO + sr2lagRad (sr2lakLay L n η N es) +
      (sr2lakLay L n η N es).labS + (sr2lakLay L n η N es).labT + (sr2lakLay L n η N es).JT + M +
      sr2lake0Zp L n η N es 0 + sr2lake0Zm L n η N es 0 + sr2lake0Zp L n η N es 1 +
      sr2lake0Zm L n η N es 1 + ∑ j ∈ range L.nb, sr2lakrflNs L n η N es j ≤ _
    rw [hns]
    unfold sr2lake0pwCc
    omega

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
# W16(a) affine kind RAM, E0 pe: the need (`ModSr2LayAffineKindRamE0PNd`)

Prefix `sr2lake0pn`. The need of the pe procedure: own word `B(Zmax N, Mh ps)` plus the sub-words,
cells `C0 N + 2^{5 Zmax N} + 1 + D` plus the sub-cells, depth `3` plus the sub-depths.
`Zmax N = 12 t(N) + 2 ≥ Sz` (`t = sr2lakqenTN`), `Mh = 1 + numR numJ 2^w ≥ max 1 μ_tot`.
**`sr2lake0pn_poly`**: polynomial. **`sr2lake0pn_ok`**: the `Ok` of the need gives every limit
hypothesis of `sr2lake0pa_meets`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-! ## 1. Polynomial bounds in `P = Π (p + 1)` -/

/-- `f ps ≤ A · Π(p+1)^e`. -/
def Sr2lake0pnPB (f : List ℕ → ℕ) : Prop := ∃ A e : ℕ, ∀ ps, f ps ≤ A * (ps.map (· + 1)).prod ^ e

theorem sr2lake0pn_P1 (ps : List ℕ) : 1 ≤ (ps.map (· + 1)).prod :=
  List.one_le_prod_of_one_le (by simp)

theorem sr2lake0pn_pb_const (c : ℕ) : Sr2lake0pnPB fun _ => c := ⟨c, 0, fun _ => by simp⟩


theorem sr2lake0pn_pb_add {f g : List ℕ → ℕ} (hf : Sr2lake0pnPB f) (hg : Sr2lake0pnPB g) :
    Sr2lake0pnPB fun ps => f ps + g ps := by
  obtain ⟨A, e, hf⟩ := hf
  obtain ⟨B, d, hg⟩ := hg
  refine ⟨A + B, e + d, fun ps => ?_⟩
  have h1 := sr2lake0pn_P1 ps
  have he : (ps.map (· + 1)).prod ^ e ≤ (ps.map (· + 1)).prod ^ (e + d) :=
    Nat.pow_le_pow_right h1 (by omega)
  have hd : (ps.map (· + 1)).prod ^ d ≤ (ps.map (· + 1)).prod ^ (e + d) :=
    Nat.pow_le_pow_right h1 (by omega)
  calc f ps + g ps ≤ A * (ps.map (· + 1)).prod ^ (e + d) + B * (ps.map (· + 1)).prod ^ (e + d) :=
        Nat.add_le_add ((hf ps).trans (Nat.mul_le_mul_left _ he))
          ((hg ps).trans (Nat.mul_le_mul_left _ hd))
    _ = _ := by ring

theorem sr2lake0pn_pb_mul {f g : List ℕ → ℕ} (hf : Sr2lake0pnPB f) (hg : Sr2lake0pnPB g) :
    Sr2lake0pnPB fun ps => f ps * g ps := by
  obtain ⟨A, e, hf⟩ := hf
  obtain ⟨B, d, hg⟩ := hg
  refine ⟨A * B, e + d, fun ps => ?_⟩
  calc f ps * g ps ≤ A * (ps.map (· + 1)).prod ^ e * (B * (ps.map (· + 1)).prod ^ d) :=
        Nat.mul_le_mul (hf ps) (hg ps)
    _ = _ := by rw [pow_add]; ring

/-- An `N`-bound gives a `P`-bound. -/
theorem sr2lake0pn_pb_N {f : ℕ → ℕ} (h : Sr2lakrvPB f) : Sr2lake0pnPB fun ps => f (ps.getD 0 0) := by
  obtain ⟨A, e, h⟩ := h
  exact ⟨A, e, fun ps => (h _).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (sr2lvkdn_getD_le_prod ps 0) e))⟩

theorem sr2lake0pn_pb_poly {f : List ℕ → Need} (h : PolyNeedN f) :
    Sr2lake0pnPB (fun ps => (f ps).word) ∧ Sr2lake0pnPB (fun ps => (f ps).cells) ∧
      Sr2lake0pnPB (fun ps => (f ps).depth) := by
  obtain ⟨s, k, h⟩ := h
  have e : ∀ ps, polyBound s k ps = 2 ^ s * (ps.map (· + 1)).prod ^ k := fun ps => rfl
  exact ⟨⟨2 ^ s, k, fun ps => (e ps) ▸ (h ps).1⟩, ⟨2 ^ s, k, fun ps => (e ps) ▸ (h ps).2.1⟩,
    ⟨2 ^ s, k, fun ps => (e ps) ▸ (h ps).2.2⟩⟩

theorem sr2lake0pn_pb_polyN {f : List ℕ → Need} (h : PolyNeedN f) :
    Sr2lake0pnPB (fun ps => (f [ps.getD 0 0]).word) ∧
      Sr2lake0pnPB (fun ps => (f [ps.getD 0 0]).cells) ∧
      Sr2lake0pnPB (fun ps => (f [ps.getD 0 0]).depth) := by
  obtain ⟨h1, h2, h3⟩ := sr2lakrv_pb_of_poly h
  exact ⟨sr2lake0pn_pb_N h1, sr2lake0pn_pb_N h2, sr2lake0pn_pb_N h3⟩

theorem sr2lake0pn_polyNeedN {need : List ℕ → Need} (hw : Sr2lake0pnPB fun ps => (need ps).word)
    (hc : Sr2lake0pnPB fun ps => (need ps).cells) (hd : Sr2lake0pnPB fun ps => (need ps).depth) :
    PolyNeedN need := by
  obtain ⟨A, e, h⟩ := sr2lake0pn_pb_add (sr2lake0pn_pb_add hw hc) hd
  exact sr2lvkdn_polyNeedN A e fun ps => by
    have := h ps; simp only at this; exact ⟨by omega, by omega, by omega⟩

/-! ## 2. The need -/

/-- `Zmax N = 12 t(N) + 2`. -/
noncomputable def sr2lake0pnZ (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) : ℕ :=
  12 * sr2lakqenTN L n η N + 2

/-- `Mh = 1 + numR numJ 2^w`. -/
def sr2lake0pnM (ps : List ℕ) : ℕ := 1 + ps.getD 1 0 * ps.getD 3 0 * ps.getD 4 0

/-- The expression block `D`. -/
noncomputable def sr2lake0pnD (L : Sr2LaySpec) (n : ℕ) : ℕ :=
  9 + sr2lnkrexDep (sr2lake0paEQ L n) + sr2lnkrexDep (sr2lake0paEP L n)

/-- The scratch before `MT`: the record and the gap. -/
def sr2lake0pnC0 (L : Sr2LaySpec) (N : ℕ) : ℕ := 28 + 18 * (2 + L.nb) + 36 * N

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {n : ℕ}

/-- The two `c` test needs. -/
noncomputable def sr2lake0pnR0 (QC : ∀ p < 2, Sr2lakqProc S L n (sr2lakqValC L n p)) (η : ℚ)
    (ps : List ℕ) : Need := (QC 0 (by norm_num)).need η ps

noncomputable def sr2lake0pnR1 (QC : ∀ p < 2, Sr2lakqProc S L n (sr2lakqValC L n p)) (η : ℚ)
    (ps : List ℕ) : Need := (QC 1 (by norm_num)).need η ps

/-- **The need.** -/
noncomputable def sr2lake0pnNeed (QC : ∀ p < 2, Sr2lakqProc S L n (sr2lakqValC L n p))
    (QX : Sr2lakqProc S L n (sr2lakqValX L n)) (QK : Sr2lakqProc S L n (sr2lakqValK L n))
    (QI : Sr2lakqProc S L n (sr2lakqValI L n)) (QL : Sr2lake0LayW S L n)
    (QM : Sr2lake0Mass S L n) (η : ℚ) (ps : List ℕ) : Need :=
  ⟨sr2lake0pwB L n (sr2lake0pnZ L n η (ps.getD 0 0)) (sr2lake0pnM ps) +
      (QL.need η [ps.getD 0 0]).word + (QM.need η ps).word +
      (sr2lake0pnR0 QC η ps).word + (sr2lake0pnR1 QC η ps).word +
      (QX.need η ps).word + (QK.need η ps).word + (QI.need η ps).word,
    sr2lake0pnC0 L (ps.getD 0 0) + 2 ^ (5 * sr2lake0pnZ L n η (ps.getD 0 0)) + 1 +
      sr2lake0pnD L n + (QL.need η [ps.getD 0 0]).cells + (QM.need η ps).cells +
      (sr2lake0pnR0 QC η ps).cells + (sr2lake0pnR1 QC η ps).cells +
      (QX.need η ps).cells + (QK.need η ps).cells + (QI.need η ps).cells,
    3 + (QL.need η [ps.getD 0 0]).depth + (QM.need η ps).depth +
      (sr2lake0pnR0 QC η ps).depth + (sr2lake0pnR1 QC η ps).depth +
      (QX.need η ps).depth + (QK.need η ps).depth + (QI.need η ps).depth⟩

/-- `Zmax` is polynomial: `2^{a Zmax}` is. -/
theorem sr2lake0pn_pb_expZ (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (a : ℕ) :
    Sr2lakrvPB fun N => 2 ^ (a * sr2lake0pnZ L n η N) := by
  have e : ∀ N, 2 ^ (a * sr2lake0pnZ L n η N) =
      2 ^ (2 * a) * 2 ^ ((12 * a * (sr2lakzwWc L n * L.nb * sr2lakrvBc L n η)) *
        (Nat.log2 N + 1)) := fun N => by
    unfold sr2lake0pnZ sr2lakqenTN sr2lakrvB
    rw [← pow_add]; congr 1; ring
  simp only [e]
  exact sr2lakrv_pb_mul (sr2lakrv_pb_const _) (sr2lakrv_pb_exp _)


theorem sr2lake0pn_pb_own (L : Sr2LaySpec) (n : ℕ) (η : ℚ) :
    Sr2lake0pnPB fun ps => sr2lake0pwB L n (sr2lake0pnZ L n η (ps.getD 0 0)) (sr2lake0pnM ps) := by
  unfold sr2lake0pwB
  have hM : Sr2lake0pnPB sr2lake0pnM := ⟨1, 3, fun ps => by
    have h1 := sr2lvkdn_getD_le_prod ps 1
    have h3 := sr2lvkdn_getD_le_prod ps 3
    have h4 := sr2lvkdn_getD_le_prod ps 4
    unfold sr2lake0pnM
    calc 1 + ps.getD 1 0 * ps.getD 3 0 * ps.getD 4 0 ≤
        (ps.getD 1 0 + 1) * (ps.getD 3 0 + 1) * (ps.getD 4 0 + 1) := by nlinarith
      _ ≤ (ps.map (· + 1)).prod * (ps.map (· + 1)).prod * (ps.map (· + 1)).prod :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 h3) h4
      _ = _ := by ring⟩
  exact sr2lake0pn_pb_add (sr2lake0pn_pb_mul (sr2lake0pn_pb_mul (sr2lake0pn_pb_const _)
    (sr2lake0pn_pb_mul hM hM)) (sr2lake0pn_pb_N
    (f := fun N => 2 ^ (sr2lake0pwcW L n * sr2lake0pnZ L n η N)) (sr2lake0pn_pb_expZ L n η _)))
    (sr2lake0pn_pb_const _)

/-- **The need is polynomial.** -/
theorem sr2lake0pn_poly (QC : ∀ p < 2, Sr2lakqProc S L n (sr2lakqValC L n p))
    (QX : Sr2lakqProc S L n (sr2lakqValX L n)) (QK : Sr2lakqProc S L n (sr2lakqValK L n))
    (QI : Sr2lakqProc S L n (sr2lakqValI L n)) (QL : Sr2lake0LayW S L n)
    (QM : Sr2lake0Mass S L n) (η : ℚ) (hη : 0 < η) :
    PolyNeedN (sr2lake0pnNeed QC QX QK QI QL QM η) := by
  obtain ⟨L1, L2, L3⟩ := sr2lake0pn_pb_polyN (QL.hneed η hη)
  obtain ⟨M1, M2, M3⟩ := sr2lake0pn_pb_poly (QM.hneed η hη)
  obtain ⟨A1, A2, A3⟩ := sr2lake0pn_pb_poly (f := sr2lake0pnR0 QC η) ((QC 0 (by norm_num)).hneed η hη)
  obtain ⟨B1, B2, B3⟩ := sr2lake0pn_pb_poly (f := sr2lake0pnR1 QC η) ((QC 1 (by norm_num)).hneed η hη)
  obtain ⟨X1, X2, X3⟩ := sr2lake0pn_pb_poly (QX.hneed η hη)
  obtain ⟨K1, K2, K3⟩ := sr2lake0pn_pb_poly (QK.hneed η hη)
  obtain ⟨I1, I2, I3⟩ := sr2lake0pn_pb_poly (QI.hneed η hη)
  have hC0 : Sr2lake0pnPB fun ps => sr2lake0pnC0 L (ps.getD 0 0) := by
    unfold sr2lake0pnC0
    exact sr2lake0pn_pb_N (f := fun N => 28 + 18 * (2 + L.nb) + 36 * N) (sr2lakrv_pb_add (sr2lakrv_pb_const _)
      (sr2lakrv_pb_mono (sr2lakrv_pb_mul (sr2lakrv_pb_const 36) sr2lakrv_pb_id) fun N => by omega))
  refine sr2lake0pn_polyNeedN ?_ ?_ ?_
  · exact sr2lake0pn_pb_add (sr2lake0pn_pb_add (sr2lake0pn_pb_add (sr2lake0pn_pb_add
      (sr2lake0pn_pb_add (sr2lake0pn_pb_add (sr2lake0pn_pb_add (sr2lake0pn_pb_own L n η) L1) M1)
      A1) B1) X1) K1) I1
  · exact sr2lake0pn_pb_add (sr2lake0pn_pb_add (sr2lake0pn_pb_add (sr2lake0pn_pb_add
      (sr2lake0pn_pb_add (sr2lake0pn_pb_add (sr2lake0pn_pb_add (sr2lake0pn_pb_add
      (sr2lake0pn_pb_add (sr2lake0pn_pb_add hC0
        (sr2lake0pn_pb_N (f := fun N => 2 ^ (5 * sr2lake0pnZ L n η N))
          (sr2lake0pn_pb_expZ L n η 5))) (sr2lake0pn_pb_const 1))
        (sr2lake0pn_pb_const _)) L2) M2) A2) B2) X2) K2) I2
  · exact sr2lake0pn_pb_add (sr2lake0pn_pb_add (sr2lake0pn_pb_add (sr2lake0pn_pb_add
      (sr2lake0pn_pb_add (sr2lake0pn_pb_add (sr2lake0pn_pb_add (sr2lake0pn_pb_const 3) L3) M3)
      A3) B3) X3) K3) I3

/-! ## 3. The `Ok` of the need -/

theorem sr2lake0pn_mu {numR numI numJ w : ℕ} (inst : SrListInst numR numI numJ w) :
    max 1 (sr2lattMuTot inst) ≤ 1 + numR * numJ * 2 ^ w := by
  have h : sr2lattMuTot inst ≤ numR * numJ * 2 ^ w := by
    unfold sr2lattMuTot
    calc ∑ v : Fin numR, ∑ j : Fin numJ, (inst.L v j).card ≤
        ∑ _v : Fin numR, ∑ _j : Fin numJ, 2 ^ w :=
          sum_le_sum fun v _ => sum_le_sum fun j _ =>
            (card_le_univ _).trans (by rw [ZMod.card])
      _ = _ := by simp [mul_assoc]
  omega

variable (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)

include hk hL in
theorem sr2lake0pn_sz {η : ℚ} (hη : 0 < η) {N : ℕ} {es : List ℕ}
    (hdom : S.dom (es.map (srExchRate N))) :
    sr2lakqSz (sr2lakLay L n η N es) ≤ sr2lake0pnZ L n η N := by
  have h1 := sr2lakec_sz_le L n η N es
  have hnB : (sr2lakLay L n η N es).nB ≤ L.nb * sr2lakrvB (sr2lakrvBc L n η) N := by
    rw [sr2lakzw_nB_eq]
    calc ∑ j : Fin L.nb, sr2lakNs L n η N es j ≤ ∑ _j : Fin L.nb, sr2lakrvB (sr2lakrvBc L n η) N :=
          Finset.sum_le_sum fun j _ => sr2lakrv_ns_le hk hL n hη.le hdom j
      _ = _ := by simp
  have : sr2lakzwWc L n * (sr2lakLay L n η N es).nB ≤ sr2lakqenTN L n η N :=
    Nat.mul_le_mul_left _ hnB
  unfold sr2lake0pnZ; omega

include hk hL in
/-- **The limit hypotheses of `sr2lake0pa_meets`** from the `Ok` of the need. -/
theorem sr2lake0pn_ok (QC : ∀ p < 2, Sr2lakqProc S L n (sr2lakqValC L n p))
    (QX : Sr2lakqProc S L n (sr2lakqValX L n)) (QK : Sr2lakqProc S L n (sr2lakqValK L n))
    (QI : Sr2lakqProc S L n (sr2lakqValI L n)) (QL : Sr2lake0LayW S L n)
    (QM : Sr2lake0Mass S L n) {η : ℚ} (hη : 0 < η) {N : ℕ} {es : List ℕ}
    (hdom : S.dom (es.map (srExchRate N))) {numR numI numJ w : ℕ}
    (inst : SrListInst numR numI numJ w) {lim : Limits} {dp PARB LAY MT SC : ℕ}
    (hLAY : LAY = PARB + sr2lake0Np L) (hMT : MT = LAY + (28 + 18 * (2 + L.nb)) + 36 * N)
    (hSC : SC = MT + (sr2lakLay L n η N es).labS * (sr2lakLay L n η N es).labT + 1)
    (h : (sr2lake0pnNeed QC QX QK QI QL QM η (sr2lkrwPs N numR numI numJ w)).Ok lim
      (PARB + sr2lake0Np L) dp) :
    (QL.need η [N]).Ok lim MT (dp + 1) ∧
    (QM.need η [N, numR, numI, numJ, 2 ^ w]).Ok lim MT (dp + 1) ∧
    (sr2lake0pnR0 QC η [N, numR, numI, numJ, 2 ^ w]).Ok lim SC (dp + 1) ∧
    (sr2lake0pnR1 QC η [N, numR, numI, numJ, 2 ^ w]).Ok lim SC (dp + 1) ∧
    (QX.need η [N, numR, numI, numJ, 2 ^ w]).Ok lim SC (dp + 1) ∧
    (QK.need η [N, numR, numI, numJ, 2 ^ w]).Ok lim SC (dp + 1) ∧
    (QI.need η [N, numR, numI, numJ, 2 ^ w]).Ok lim SC (dp + 1) ∧
    SC + sr2lake0pnD L n ≤ lim.space ∧ (lim.space : ℤ) ≤ lim.word ∧ dp + 2 < lim.depth ∧
    ((sr2lake0pwB L n (sr2lakqSz (sr2lakLay L n η N es)) (max 1 (sr2lattMuTot inst)) : ℕ) : ℤ) ≤
      lim.word := by
  obtain ⟨hw, hc, hs, hd⟩ := h
  have eM : sr2lake0pnM [N, numR, numI, numJ, 2 ^ w] = 1 + numR * numJ * 2 ^ w := rfl
  simp only [sr2lake0pnNeed, sr2lkrwPs, List.getD_cons_zero, eM, sr2lake0pnC0] at hw hc hd
  have hZ := sr2lake0pn_sz hk hL hη hdom (n := n) (es := es)
  have hlab : (sr2lakLay L n η N es).labS * (sr2lakLay L n η N es).labT ≤
      2 ^ (5 * sr2lake0pnZ L n η N) :=
    (sr2lake0pw_F L n η N es).lab.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hB := sr2lake0pw_B_mono L n hZ (sr2lake0pn_mu inst)
  have hC0 : sr2lake0pnC0 L N = 28 + 18 * (2 + L.nb) + 36 * N := rfl
  have key : ∀ v : ℕ, v ≤ sr2lake0pwB L n (sr2lake0pnZ L n η N) (1 + numR * numJ * 2 ^ w) +
      (QL.need η [N]).word + (QM.need η [N, numR, numI, numJ, 2 ^ w]).word +
      (sr2lake0pnR0 QC η [N, numR, numI, numJ, 2 ^ w]).word +
      (sr2lake0pnR1 QC η [N, numR, numI, numJ, 2 ^ w]).word +
      (QX.need η [N, numR, numI, numJ, 2 ^ w]).word +
      (QK.need η [N, numR, numI, numJ, 2 ^ w]).word +
      (QI.need η [N, numR, numI, numJ, 2 ^ w]).word → (v : ℤ) ≤ lim.word := fun v hv =>
    le_trans (by exact_mod_cast hv) hw
  refine ⟨⟨key _ (by omega), by omega, hs, by omega⟩, ⟨key _ (by omega), by omega, hs, by omega⟩,
    ⟨key _ (by omega), by omega, hs, by omega⟩, ⟨key _ (by omega), by omega, hs, by omega⟩,
    ⟨key _ (by omega), by omega, hs, by omega⟩, ⟨key _ (by omega), by omega, hs, by omega⟩,
    ⟨key _ (by omega), by omega, hs, by omega⟩, by omega, hs, by omega, key _ (by omega)⟩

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
# W16(a) affine kind RAM, E0 pe: the contract (`ModSr2LayAffineKindRamE0PDone`)

Prefix `sr2lake0pd`. **`sr2lake0_pe_done : type_of% @sr2lake0_pe`**: the pe procedure from the five
tests, the layout writer and the mass writer. Code `sr2lake0paCode`, time `sr2lake0pdT` (the time
of `sr2lake0pa_meets`), need `sr2lake0pnNeed`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {n : ℕ}

/-- **The time.** -/
noncomputable def sr2lake0pdT (QC : ∀ p < 2, Sr2lakqProc S L n (sr2lakqValC L n p))
    (QX : Sr2lakqProc S L n (sr2lakqValX L n)) (QK : Sr2lakqProc S L n (sr2lakqValK L n))
    (QI : Sr2lakqProc S L n (sr2lakqValI L n)) (QL : Sr2lake0LayW S L n)
    (QM : Sr2lake0Mass S L n) (η : ℚ) (N : ℕ) (es : List ℕ) : ℕ :=
  QL.T η N es + QM.T η N es + 60 + ((QC 0 (by norm_num)).T η N es +
    (QC 1 (by norm_num)).T η N es + QX.T η N es + QK.T η N es + QI.T η N es + 35 +
    (100 + (1000 + sr2lake0pt2G L n η N es) + (100 + (200 + sr2lake0pt2G L n η N es)) +
      a1sKQT (sr2lake0pbE L n η N es) + 40))

/-- The time constant. -/
noncomputable def sr2lake0pdC (QC : ∀ p < 2, Sr2lakqProc S L n (sr2lakqValC L n p))
    (QX : Sr2lakqProc S L n (sr2lakqValX L n)) (QK : Sr2lakqProc S L n (sr2lakqValK L n))
    (QI : Sr2lakqProc S L n (sr2lakqValI L n)) (QL : Sr2lake0LayW S L n)
    (QM : Sr2lake0Mass S L n) : ℕ :=
  QL.C + QM.C + (QC 0 (by norm_num)).C + (QC 1 (by norm_num)).C + QX.C + QK.C + QI.C +
    2 * sr2lake0pt2cG L n + 30 * (sr2lake0pt2cE L n + 1) ^ 2 + 1535

/-- The time exponent. -/
noncomputable def sr2lake0pdK (QC : ∀ p < 2, Sr2lakqProc S L n (sr2lakqValC L n p))
    (QX : Sr2lakqProc S L n (sr2lakqValX L n)) (QK : Sr2lakqProc S L n (sr2lakqValK L n))
    (QI : Sr2lakqProc S L n (sr2lakqValI L n)) (QL : Sr2lake0LayW S L n)
    (QM : Sr2lake0Mass S L n) : ℕ :=
  QL.K + QM.K + (QC 0 (by norm_num)).K + (QC 1 (by norm_num)).K + QX.K + QK.K + QI.K + 2

/-- `c · a · Z^k ≤ c · Y · Z^K`. -/
theorem sr2lake0pd_le {c a Y Z k K : ℕ} (ha : a ≤ Y) (hk : k ≤ K) (hZ : 1 ≤ Z) :
    c * a * Z ^ k ≤ c * (Y * Z ^ K) := by
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul ha (Nat.pow_le_pow_right hZ hk))

theorem sr2lake0pd_bw (hbw : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack) : 1 ≤ sr2lakBw L n := by
  have hσ1 : sr2LSlack ≤ 1 := by sr2_slack
  have hσ := sr2LSlack_pos
  by_contra h
  have h0 : sr2lakBw L n = 0 := by omega
  rw [h0] at hbw; simp at hbw; linarith

variable (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)

set_option maxHeartbeats 1000000 in
include hk hL in
/-- **The time bound.** -/
theorem sr2lake0pd_T (hbw : 1 ≤ sr2lakBw L n) (QC : ∀ p < 2, Sr2lakqProc S L n (sr2lakqValC L n p))
    (QX : Sr2lakqProc S L n (sr2lakqValX L n)) (QK : Sr2lakqProc S L n (sr2lakqValK L n))
    (QI : Sr2lakqProc S L n (sr2lakqValI L n)) (QL : Sr2lake0LayW S L n)
    (QM : Sr2lake0Mass S L n) {η : ℚ} {N : ℕ} {es : List ℕ} (hη : 0 < η)
    (hηm : η ≤ sr2lakEmax L) (hdom : S.dom (es.map (srExchRate N))) :
    sr2lake0pdT QC QX QK QI QL QM η N es ≤ sr2lake0pdC QC QX QK QI QL QM *
      (sr2lagNTb (sr2lakLay L n η N es) + sr2lake0Isz S η N es + 1) *
      sr2lakqSz (sr2lakLay L n η N es) ^ sr2lake0pdK QC QX QK QI QL QM := by
  set Y := sr2lagNTb (sr2lakLay L n η N es) + sr2lake0Isz S η N es + 1 with hY
  set Z := sr2lakqSz (sr2lakLay L n η N es) with hZ
  set K := sr2lake0pdK QC QX QK QI QL QM with hK
  set u := Y * Z ^ K with hu
  have hZ2 : 2 ≤ Z := by rw [hZ]; unfold sr2lakqSz; omega
  have hZ1 : 1 ≤ Z := by omega
  have hY1 : sr2lagNTb (sr2lakLay L n η N es) + 1 ≤ Y := by omega
  have hYp : 1 ≤ Y := by omega
  have hKd : K = QL.K + QM.K + (QC 0 (by norm_num)).K + (QC 1 (by norm_num)).K + QX.K + QK.K +
      QI.K + 2 := rfl
  have tL : QL.T η N es ≤ QL.C * u :=
    (QL.hT η N es hη hdom).trans
      (sr2lake0pd_le (c := QL.C) (k := QL.K) (K := K) hY1 (by omega) hZ1)
  have tM : QM.T η N es ≤ QM.C * u :=
    (QM.hT η N es hη hdom).trans
      (sr2lake0pd_le (c := QM.C) (k := QM.K) (K := K) le_rfl (by omega) hZ1)
  have t0 : (QC 0 (by norm_num)).T η N es ≤ (QC 0 (by norm_num)).C * u :=
    ((QC 0 (by norm_num)).hT η N es hη hdom).trans
    (sr2lake0pd_le (c :=
    (QC 0 (by norm_num)).C) (k :=
    (QC 0 (by norm_num)).K) (K := K) hY1 (by omega) hZ1)
  have t1 : (QC 1 (by norm_num)).T η N es ≤ (QC 1 (by norm_num)).C * u :=
    ((QC 1 (by norm_num)).hT η N es hη hdom).trans
    (sr2lake0pd_le (c :=
    (QC 1 (by norm_num)).C) (k :=
    (QC 1 (by norm_num)).K) (K := K) hY1 (by omega) hZ1)
  have tX : QX.T η N es ≤ QX.C * u :=
    (QX.hT η N es hη hdom).trans
      (sr2lake0pd_le (c := QX.C) (k := QX.K) (K := K) hY1 (by omega) hZ1)
  have tK : QK.T η N es ≤ QK.C * u :=
    (QK.hT η N es hη hdom).trans
      (sr2lake0pd_le (c := QK.C) (k := QK.K) (K := K) hY1 (by omega) hZ1)
  have tI : QI.T η N es ≤ QI.C * u :=
    (QI.hT η N es hη hdom).trans
      (sr2lake0pd_le (c := QI.C) (k := QI.K) (K := K) hY1 (by omega) hZ1)
  have tG := (sr2lake0pt2_G hk hL hbw hη.le hηm hdom).trans
    (show _ ≤ sr2lake0pt2cG L n * u by
    have := sr2lake0pd_le (c := sr2lake0pt2cG L n) (a := 1) (k := 1) (K := K) hYp (by omega) hZ1
    simpa using this)
  have tE := (sr2lake0pt2_E hk hL hbw hη.le hηm hdom).trans
    (show _ ≤ 30 * (sr2lake0pt2cE L n + 1) ^ 2 * u by
    have := sr2lake0pd_le (c := 30 * (sr2lake0pt2cE L n + 1) ^ 2) (a := 1) (k := 2) (K := K) hYp
      (by omega) hZ1
    simpa using this)
  have tc : 1535 ≤ 1535 * u := Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by positivity))
  have e : sr2lake0pdC QC QX QK QI QL QM * Y * Z ^ K = QL.C * u + QM.C * u +
      (QC 0 (by norm_num)).C * u + (QC 1 (by norm_num)).C * u + QX.C * u + QK.C * u + QI.C * u +
      2 * (sr2lake0pt2cG L n * u) + 30 * (sr2lake0pt2cE L n + 1) ^ 2 * u + 1535 * u := by
    unfold sr2lake0pdC; rw [hu]; ring
  rw [e]
  unfold sr2lake0pdT
  omega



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
# Hub redesign planner: the piece's memory facts give `InMem` (`ModSr2Hub2PlanRMem`)

Prefix `sr2h2r`. `Sr2h2rPcMem G pc μ pa m z pl lOff` collects what the piece materializer leaves
in memory at the piece addresses `pa`:
* the **E side** from the sorted records `(z, pl)` (`Sr2h2rSrt`): `E_D[g] = ED g`,
  `E_I[g] = grpEI g`, `E_OFF[v] = grpEOff v`, `E_COFF[c] = cOff c`, `PRE_OFF[g] = preO g`,
  `PRE[t] = pl t`;
* the **L side**: offsets `lOff` over the `R·I` receiver cells (at most one key per cell, as
  root `E` cells are singletons), with the keys at `L_VAL`;
* `T_TAB`, the maps, `I_INV`, `MASK_C`, `MOD_TAB`, and the placement below `SCR`.

`sr2h2r_inMem`: then `(G.pcRec p Ad pc).InMem μ` whenever `Ad.pc pc = pa`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

namespace Sr2hp2Geo

variable {E : Sr2PlanEnv} {nPools : ℕ} (G : Sr2hp2Geo E nPools) (pc : Fin G.nPc)

/-- **Memory facts of a materialized piece.** -/
structure Sr2h2rPcMem (μ : ℕ → ℤ) (pa : Sr2hp2PcAddr) (m : ℕ) (z : ℕ → ℤ) (pl : ℕ → ℕ)
    (lOff : ℕ → ℕ) : Prop where
  hS : G.Sr2h2rSrt pc m z pl
  hJ : 0 < (G.pcs pc).cols.length
  hED : ∀ g < (sr2lkrtD z m).card, μ (pa.E_D + g) = ((sr2h2rED E.w m z g).val : ℤ)
  hEI : ∀ (hJ : 0 < (G.pcs pc).cols.length), ∀ g < (sr2lkrtD z m).card,
    μ (pa.E_I + g) = ((G.grpEI pc m z hJ g).val : ℤ)
  hEOff : ∀ v ≤ (G.pcs pc).rows.length, μ (pa.E_OFF + v) = (G.grpEOff pc m z v : ℤ)
  hECOff : ∀ c ≤ (G.pcs pc).rows.length * (G.pcs pc).cols.length,
    μ (pa.E_COFF + c) = (sr2h2rCOff E.w m z c : ℤ)
  hPreOff : ∀ g ≤ (sr2lkrtD z m).card, μ (pa.PRE_OFF + g) = (sr2h2rPreO m z g : ℤ)
  hPre : ∀ t < m, μ (pa.PRE + t) = (pl t : ℤ)
  hT : ∀ (j' : Fin (G.pcs pc).cols.length) (i' : Fin (G.pcs pc).slab.length),
    μ (pa.T_TAB + j'.val * (G.pcs pc).slab.length + i'.val) =
      (((rootInstOfListInst E.x E.w).T (G.pcI pc i') (G.pcJ pc j')).val : ℤ)
  hl0 : lOff 0 = 0
  hlMono : ∀ c < (G.pcs pc).rows.length * (G.pcs pc).slab.length, lOff c ≤ lOff (c + 1)
  hlMem : ∀ c ≤ (G.pcs pc).rows.length * (G.pcs pc).slab.length, μ (pa.L_OFF + c) = (lOff c : ℤ)
  hlCell : ∀ (r' : Fin (G.pcs pc).rows.length) (i' : Fin (G.pcs pc).slab.length),
    lOff (r'.val * (G.pcs pc).slab.length + i'.val + 1) -
        lOff (r'.val * (G.pcs pc).slab.length + i'.val) ≤ 1 ∧
      (((List.range (lOff (r'.val * (G.pcs pc).slab.length + i'.val + 1) -
          lOff (r'.val * (G.pcs pc).slab.length + i'.val))).map fun u =>
          μ (pa.L_VAL + lOff (r'.val * (G.pcs pc).slab.length + i'.val) + u) : List ℤ) :
          Multiset ℤ) =
        ((rootInstOfListInst E.x E.w).E (G.pcV pc r') (G.pcI pc i')).val.map
          fun d => (d.val : ℤ)
  hlOut : lOff ((G.pcs pc).rows.length * (G.pcs pc).slab.length) ≤ G.pcLOut pc
  hVR : ∀ r' : Fin (G.pcs pc).rows.length, μ (pa.VR_MAP + r'.val) = ((G.pcV pc r').val : ℤ)
  hIM : ∀ i' : Fin (G.pcs pc).slab.length, μ (pa.I_MAP + i'.val) = ((G.pcI pc i').val : ℤ)
  hII : ∀ i : Fin E.x.n, μ (pa.I_INV + i.val) =
    match G.pcIInv pc i with | some i' => (i'.val : ℤ) | none => -1
  hJM : ∀ j' : Fin (G.pcs pc).cols.length, μ (pa.J_MAP + j'.val) = ((G.pcJ pc j').val : ℤ)
  hMask : ∀ (j' : Fin (G.pcs pc).cols.length) (i' : Fin (G.pcs pc).slab.length),
    μ (pa.MASK_C + j'.val * (G.pcs pc).slab.length + i'.val) =
      if srRootEyMask E.x (G.pcI pc i') (G.pcJ pc j') then 1 else 0
  hMod : ∀ x < 2 ^ E.w, μ (pa.MOD_TAB + x) = ((x % 2 ^ (G.pcs pc).wRed : ℕ) : ℤ)
  hplT : pa.T_TAB + (G.pcs pc).cols.length * (G.pcs pc).slab.length ≤ pa.SCR
  hplEO : pa.E_OFF + (G.pcs pc).rows.length + 1 ≤ pa.SCR
  hplEI : pa.E_I + (sr2lkrtD z m).card ≤ pa.SCR
  hplED : pa.E_D + (sr2lkrtD z m).card ≤ pa.SCR
  hplLO : pa.L_OFF + (G.pcs pc).rows.length * (G.pcs pc).slab.length + 1 ≤ pa.SCR
  hplLV : pa.L_VAL + lOff ((G.pcs pc).rows.length * (G.pcs pc).slab.length) ≤ pa.SCR
  hplPO : pa.PRE_OFF + (sr2lkrtD z m).card + 1 ≤ pa.SCR
  hplP : pa.PRE + m ≤ pa.SCR
  hplC : pa.E_COFF + (G.pcs pc).rows.length * (G.pcs pc).cols.length + 1 ≤ pa.SCR

variable {G pc}

theorem sr2h2r_preO_le_m {m : ℕ} {z : ℕ → ℤ} (g : ℕ) : sr2h2rPreO m z g ≤ m := by
  unfold sr2h2rPreO
  split_ifs
  · unfold sr2lkrtLtCnt
    exact (card_filter_le _ _).trans (card_range m).le
  · exact le_rfl

/-- The child CSR of the memory facts. -/
abbrev Sr2h2rPcMem.csr {μ : ℕ → ℤ} {pa : Sr2hp2PcAddr} {m : ℕ} {z : ℕ → ℤ} {pl : ℕ → ℕ}
    {lOff : ℕ → ℕ} (h : G.Sr2h2rPcMem pc μ pa m z pl lOff) : SrListCsr (G.pcChild pc) μ where
  T_TAB := pa.T_TAB
  E_OFF := pa.E_OFF
  E_I := pa.E_I
  E_D := pa.E_D
  L_OFF := pa.L_OFF
  L_VAL := pa.L_VAL
  eOff := G.grpEOff pc m z
  eI := G.grpEI pc m z h.hJ
  eD := sr2h2rED E.w m z
  lOff := lOff
  hT := fun j' i' => h.hT j' i'
  heOff_zero := by unfold grpEOff; rw [Nat.zero_mul]; exact sr2h2r_cOff_zero h.hS
  heOff_mono := fun v _ => sr2h2r_cOff_mono h.hS (Nat.mul_le_mul_right _ (Nat.le_succ v))
  heOff_mem := h.hEOff
  he_mem := fun q hq => by
    have hq' : q < (sr2lkrtD z m).card := by
      have := sr2h2r_cOff_top h.hS; unfold grpEOff at hq; omega
    exact ⟨h.hEI h.hJ q hq', h.hED q hq'⟩
  he_sound := fun v q h1 h2 => sr2h2r_e_sound h.hS h.hJ v h1 h2
  he_nodup := fun v q₁ q₂ a1 a2 b1 b2 hI hD => sr2h2r_e_nodup h.hS h.hJ v a1 a2 b1 b2 hI hD
  he_complete := fun v i d hd => sr2h2r_e_complete h.hS h.hJ v i d hd
  hlOff_zero := h.hl0
  hlOff_mono := h.hlMono
  hlOff_mem := h.hlMem
  hl_len := fun v j => by
    have := (h.hlCell v j).1
    have : 1 ≤ 2 ^ E.w := Nat.one_le_two_pow
    omega
  hl_sorted := fun v j p₁ p₂ a b c => by
    have := (h.hlCell v j).1
    omega
  hl_mem_iff := fun v j l => by
    have hc := (h.hlCell v j).2
    have hmono : lOff (v.val * (G.pcs pc).slab.length + j.val) ≤
        lOff (v.val * (G.pcs pc).slab.length + j.val + 1) := by
      apply h.hlMono
      calc v.val * (G.pcs pc).slab.length + j.val
          < v.val * (G.pcs pc).slab.length + (G.pcs pc).slab.length := by omega
        _ = (v.val + 1) * (G.pcs pc).slab.length := by ring
        _ ≤ (G.pcs pc).rows.length * (G.pcs pc).slab.length :=
          Nat.mul_le_mul_right _ v.isLt
    change l ∈ (rootInstOfListInst E.x E.w).E (G.pcV pc v) (G.pcI pc j) ↔ _
    generalize lOff (v.val * (G.pcs pc).slab.length + j.val) = a at hc hmono ⊢
    generalize lOff (v.val * (G.pcs pc).slab.length + j.val + 1) = b at hc hmono ⊢
    simp only [Nat.add_assoc] at hc
    rw [sr2h2r_range_Ico _ _ hmono (fun q => μ (pa.L_VAL + q))] at hc
    change l ∈ (rootInstOfListInst E.x E.w).E (G.pcV pc v) (G.pcI pc j) ↔ _
    constructor
    · intro hl
      have hm : (l.val : ℤ) ∈ ((rootInstOfListInst E.x E.w).E (G.pcV pc v) (G.pcI pc j)).val.map
          fun d => (d.val : ℤ) := Multiset.mem_map.2 ⟨l, hl, rfl⟩
      rw [← hc] at hm
      obtain ⟨q, hq, e⟩ := Multiset.mem_map.1 hm
      rw [Finset.mem_val, Finset.mem_Ico] at hq
      exact ⟨q, hq.1, hq.2, e⟩
    · rintro ⟨q, h1, h2, e⟩
      have hm : μ (pa.L_VAL + q) ∈ (Finset.Ico _ _).val.map fun q => μ (pa.L_VAL + q) :=
        Multiset.mem_map.2 ⟨q, Finset.mem_Ico.2 ⟨h1, h2⟩, rfl⟩
      rw [hc, e] at hm
      obtain ⟨d, hd, e'⟩ := Multiset.mem_map.1 hm
      have : d = l := by
        have := congrArg Int.toNat e'
        simp only [Int.toNat_natCast] at this
        exact ZMod.val_injective _ this
      rw [← this]; exact hd

/-- **The memory facts give `InMem`.** -/
theorem sr2h2r_inMem {μ : ℕ → ℤ} {pa : Sr2hp2PcAddr} {m : ℕ} {z : ℕ → ℤ} {pl : ℕ → ℕ}
    {lOff : ℕ → ℕ} (h : G.Sr2h2rPcMem pc μ pa m z pl lOff) (p : ℕ → Fin nPools)
    (Ad : Sr2hp2Addr E G) (hAd : Ad.pc pc = pa)
    (hLV : ∀ q < lOff ((G.pcs pc).rows.length * (G.pcs pc).slab.length),
      0 ≤ μ (pa.L_VAL + q) ∧ μ (pa.L_VAL + q) < ((2 ^ E.w : ℕ) : ℤ)) :
    (G.pcRec p Ad pc).InMem μ := by
  have htop := sr2h2r_cOff_top h.hS
  have hm := sr2h2r_srt_card h.hS
  have hDe := sr2h2r_D_le_eOut h.hS
  subst hAd
  unfold Sr2HubPiece2.InMem
  simp only [Sr2hp2Geo.pcRec]
  refine ⟨h.hVR, h.hIM, fun i => by
    have e := h.hII i; rcases hh : G.pcIInv pc i with _ | i' <;> simp only [hh] at e ⊢ <;> exact e, h.hJM, fun j' i' => ?_, ⟨h.csr, rfl, rfl, rfl, rfl, rfl, rfl,
    hLV, ?_, h.hlOut, h.hplT, h.hplEO, ?_, ?_, h.hplLO, h.hplLV, ?_, ?_⟩, h.hMod⟩
  · rw [h.hMask j' i']; split_ifs <;> simp_all
  · change G.grpEOff pc m z _ ≤ _; unfold grpEOff; rw [htop]; exact hDe
  · change (Ad.pc pc).E_I + G.grpEOff pc m z _ ≤ _; unfold grpEOff; rw [htop]; exact h.hplEI
  · change (Ad.pc pc).E_D + G.grpEOff pc m z _ ≤ _; unfold grpEOff; rw [htop]; exact h.hplED
  · -- PreMem
    refine ⟨sr2h2rPreO m z, sr2h2r_preO_zero, fun q hq => ?_, fun q hq => ?_, ?_, ?_,
      by rw [← hm]; exact h.hplP, fun v q h1 h2 => ?_⟩
    · change q < G.grpEOff pc m z _ at hq; unfold grpEOff at hq; rw [htop] at hq
      exact sr2h2r_preO_mono hq
    · change q ≤ G.grpEOff pc m z _ at hq; unfold grpEOff at hq; rw [htop] at hq
      exact h.hPreOff q hq
    · change sr2h2rPreO m z (G.grpEOff pc m z _) ≤ _; unfold grpEOff; rw [htop,
        sr2h2r_preO_card, hm]
    · change (Ad.pc pc).PRE_OFF + G.grpEOff pc m z _ + 1 ≤ _; unfold grpEOff; rw [htop]; exact h.hplPO
    · have hg : q < (sr2lkrtD z m).card := lt_of_lt_of_le h2 (sr2h2r_cOff_le_card h.hS _)
      have hle : sr2h2rPreO m z (q + 1) ≤ m := sr2h2r_preO_le_m _
      rw [← sr2h2r_pre_multiset h.hS h.hJ hg v h1 h2]
      congr 1
      refine List.map_congr_left fun u hu => ?_
      rw [List.mem_range] at hu
      exact (Nat.add_assoc _ _ _).symm ▸ h.hPre (sr2h2rPreO m z q + u) (by omega)
  · -- CellMem
    refine ⟨sr2h2rCOff E.w m z, fun v _ => rfl, fun c _ => sr2h2r_cOff_mono h.hS (Nat.le_succ c),
      h.hECOff, fun v j q h1 h2 => sr2h2r_cell_col h.hS h.hJ v j h1 h2, h.hplC⟩

section Size

variable {E : Sr2PlanEnv} {nPools : ℕ} {G : Sr2hp2Geo E nPools} {pc : Fin G.nPc}
  {m : ℕ} {z : ℕ → ℤ} {pl : ℕ → ℕ}

/-- **Size**: the number of groups is `pcEOut` (descriptor word `eOut`). -/
theorem sr2h2r_D_eq_eOut (hS : G.Sr2h2rSrt pc m z pl) : (sr2lkrtD z m).card = G.pcEOut pc := by
  classical
  refine le_antisymm (sr2h2r_D_le_eOut hS) ?_
  let S := (Finset.univ : Finset (Fin (G.pcs pc).rows.length × Fin (G.pcs pc).cols.length)).sigma
    fun c => G.pcE pc c.1 c.2
  let f : (Σ _c : Fin (G.pcs pc).rows.length × Fin (G.pcs pc).cols.length,
      ZMod (2 ^ E.w)) → ℤ := fun x =>
    (((x.1.1.val * (G.pcs pc).cols.length + x.1.2.val) * 2 ^ E.w + x.2.val : ℕ) : ℤ)
  have hcS : S.card = G.pcEOut pc := by
    simp only [S, card_sigma]
    unfold pcEOut pcRowMass
    rw [Fintype.sum_prod_type]
  have hinj : Set.InjOn f S := by
    rintro ⟨⟨r₁, j₁⟩, d₁⟩ - ⟨⟨r₂, j₂⟩, d₂⟩ - e
    simp only [f, Nat.cast_inj] at e
    have hW : 0 < 2 ^ E.w := by positivity
    have k1 := ZMod.val_lt d₁
    have k2 := ZMod.val_lt d₂
    have q1 : ((r₁.val * (G.pcs pc).cols.length + j₁.val) * 2 ^ E.w + d₁.val) / 2 ^ E.w =
        r₁.val * (G.pcs pc).cols.length + j₁.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt k1, Nat.zero_add]
    have q2 : ((r₂.val * (G.pcs pc).cols.length + j₂.val) * 2 ^ E.w + d₂.val) / 2 ^ E.w =
        r₂.val * (G.pcs pc).cols.length + j₂.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt k2, Nat.zero_add]
    have m1 : ((r₁.val * (G.pcs pc).cols.length + j₁.val) * 2 ^ E.w + d₁.val) % 2 ^ E.w =
        d₁.val := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k1]
    have m2 : ((r₂.val * (G.pcs pc).cols.length + j₂.val) * 2 ^ E.w + d₂.val) % 2 ^ E.w =
        d₂.val := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k2]
    have es := q1.symm.trans ((congrArg (· / 2 ^ E.w) e).trans q2)
    have ed := m1.symm.trans ((congrArg (· % 2 ^ E.w) e).trans m2)
    obtain ⟨er, ej⟩ := sr2h2r_slot_inj j₁.isLt j₂.isLt es
    have : r₁ = r₂ := Fin.ext er
    subst this
    have : j₁ = j₂ := Fin.ext ej
    subst this
    have : d₁ = d₂ := ZMod.val_injective _ ed
    subst this
    rfl
  have hsub : S.image f ⊆ sr2lkrtD z m := by
    intro u hu
    obtain ⟨⟨⟨r', j'⟩, d⟩, hx, rfl⟩ := mem_image.1 hu
    have hd : d ∈ G.pcE pc r' j' := (mem_sigma.1 hx).2
    obtain ⟨t, hc, hk⟩ := (G.sr2h2r_cell_mem pc r' j' d).2 hd
    have ht : t ∈ G.pcRecs pc := by
      rw [← G.sr2h2r_cell_filter pc r' j'] at hc
      exact Multiset.mem_of_mem_filter hc
    obtain ⟨hs0, -, -⟩ := G.sr2h2r_cell_rec pc hc
    refine (sr2h2r_mem_D hS).2 ⟨t, ht, ?_⟩
    simp only [f, sr2h2rRecZ, hs0, hk]
  calc G.pcEOut pc = S.card := hcS.symm
    _ = (S.image f).card := (card_image_of_injOn hinj).symm
    _ ≤ _ := card_le_card hsub

end Size

end Sr2hp2Geo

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
# Hub redesign planner: transporting the piece memory facts (`ModSr2Hub2PlanRMemT`)

Prefix `sr2h2r`. `sr2h2r_pcMem_transport`: the memory facts `Sr2h2rPcMem` at addresses `pa`
(with placement bounded by `hi`) survive any change of memory outside `[lo, hi)`, when every
array of `pa` starts at or above `lo`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- A monotone offset table stays below its last value. -/
theorem sr2h2r_mono_le_top {f : ℕ → ℕ} {N : ℕ} (h : ∀ c < N, f c ≤ f (c + 1)) :
    ∀ c ≤ N, f c ≤ f N := by
  intro c hc
  induction' hk : N - c with k ih generalizing c
  · have : c = N := by omega
    rw [this]
  · exact (h c (by omega)).trans (ih (c + 1) (by omega) (by omega))

namespace Sr2hp2Geo

variable {E : Sr2PlanEnv} {nPools : ℕ} {G : Sr2hp2Geo E nPools} {pc : Fin G.nPc}

/-- **Transport** of the memory facts across a change outside `[lo, hi)`. -/
theorem sr2h2r_pcMem_transport {μ μ'' : ℕ → ℤ} {pa : Sr2hp2PcAddr} {m : ℕ} {z : ℕ → ℤ}
    {pl : ℕ → ℕ} {lOff : ℕ → ℕ} {lo hi : ℕ}
    (h : G.Sr2h2rPcMem pc μ { pa with SCR := hi } m z pl lOff) (hSCR : hi ≤ pa.SCR)
    (hlo : lo ≤ pa.T_TAB ∧ lo ≤ pa.E_OFF ∧ lo ≤ pa.E_COFF ∧ lo ≤ pa.E_I ∧ lo ≤ pa.E_D ∧
      lo ≤ pa.L_OFF ∧ lo ≤ pa.L_VAL ∧ lo ≤ pa.PRE_OFF ∧ lo ≤ pa.PRE ∧ lo ≤ pa.I_MAP ∧
      lo ≤ pa.I_INV ∧ lo ≤ pa.J_MAP ∧ lo ≤ pa.VR_MAP ∧ lo ≤ pa.MASK_C ∧ lo ≤ pa.MOD_TAB)
    (htab : pa.VR_MAP + (G.pcs pc).rows.length ≤ hi ∧ pa.I_MAP + (G.pcs pc).slab.length ≤ hi ∧
      pa.I_INV + E.x.n ≤ hi ∧ pa.J_MAP + (G.pcs pc).cols.length ≤ hi ∧
      pa.MASK_C + (G.pcs pc).cols.length * (G.pcs pc).slab.length ≤ hi ∧
      pa.MOD_TAB + 2 ^ E.w ≤ hi)
    (hag : ∀ x, lo ≤ x → x < hi → μ'' x = μ x) :
    G.Sr2h2rPcMem pc μ'' pa m z pl lOff := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15⟩ := hlo
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := htab
  have hP := h.hplP; have hPO := h.hplPO; have hC := h.hplC; have hEI := h.hplEI
  have hED := h.hplED; have hEO := h.hplEO; have hLO := h.hplLO; have hLV := h.hplLV
  have hT := h.hplT
  simp only at hP hPO hC hEI hED hEO hLO hLV hT
  have hJI : ∀ (j' : Fin (G.pcs pc).cols.length) (i' : Fin (G.pcs pc).slab.length),
      j'.val * (G.pcs pc).slab.length + i'.val <
        (G.pcs pc).cols.length * (G.pcs pc).slab.length := by
    intro j' i'
    have hj := j'.isLt; have hi' := i'.isLt
    calc j'.val * (G.pcs pc).slab.length + i'.val
        < j'.val * (G.pcs pc).slab.length + (G.pcs pc).slab.length := by omega
      _ = (j'.val + 1) * (G.pcs pc).slab.length := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hj
  have hTp : ∀ (j' : Fin (G.pcs pc).cols.length) (i' : Fin (G.pcs pc).slab.length),
      μ'' (pa.T_TAB + j'.val * (G.pcs pc).slab.length + i'.val) =
        (((rootInstOfListInst E.x E.w).T (G.pcI pc i') (G.pcJ pc j')).val : ℤ) :=
    fun j' i' => by
      have := hJI j' i'; exact (hag _ (by omega) (by omega)).trans (h.hT j' i')
  have hMp : ∀ (j' : Fin (G.pcs pc).cols.length) (i' : Fin (G.pcs pc).slab.length),
      μ'' (pa.MASK_C + j'.val * (G.pcs pc).slab.length + i'.val) =
        if srRootEyMask E.x (G.pcI pc i') (G.pcJ pc j') then 1 else 0 :=
    fun j' i' => by
      have := hJI j' i'; exact (hag _ (by omega) (by omega)).trans (h.hMask j' i')
  have hLp : ∀ (r' : Fin (G.pcs pc).rows.length) (i' : Fin (G.pcs pc).slab.length),
      lOff (r'.val * (G.pcs pc).slab.length + i'.val + 1) -
          lOff (r'.val * (G.pcs pc).slab.length + i'.val) ≤ 1 ∧
        (((List.range (lOff (r'.val * (G.pcs pc).slab.length + i'.val + 1) -
            lOff (r'.val * (G.pcs pc).slab.length + i'.val))).map fun u =>
            μ'' (pa.L_VAL + lOff (r'.val * (G.pcs pc).slab.length + i'.val) + u) : List ℤ) :
            Multiset ℤ) =
          ((rootInstOfListInst E.x E.w).E (G.pcV pc r') (G.pcI pc i')).val.map
            fun d => (d.val : ℤ) := by
    intro r' i'
    obtain ⟨hc1, hc2⟩ := h.hlCell r' i'
    refine ⟨hc1, ?_⟩
    rw [← hc2]
    have hcell : r'.val * (G.pcs pc).slab.length + i'.val + 1 ≤
        (G.pcs pc).rows.length * (G.pcs pc).slab.length := by
      have := r'.isLt; have := i'.isLt
      calc r'.val * (G.pcs pc).slab.length + i'.val + 1
          ≤ r'.val * (G.pcs pc).slab.length + (G.pcs pc).slab.length := by omega
        _ = (r'.val + 1) * (G.pcs pc).slab.length := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    have htop := sr2h2r_mono_le_top h.hlMono _ hcell
    congr 1
    refine List.map_congr_left fun u hu => ?_
    rw [List.mem_range] at hu
    exact hag _ (by omega) (by omega)
  refine
    { hS := h.hS, hJ := h.hJ, hl0 := h.hl0, hlMono := h.hlMono, hlOut := h.hlOut,
      hED := fun g hg => (hag _ (by omega) (by omega)).trans (h.hED g hg)
      hEI := fun hJ g hg => (hag _ (by omega) (by omega)).trans (h.hEI hJ g hg)
      hEOff := fun v hv => (hag _ (by omega) (by omega)).trans (h.hEOff v hv)
      hECOff := fun c hc => (hag _ (by omega) (by omega)).trans (h.hECOff c hc)
      hPreOff := fun g hg => (hag _ (by omega) (by omega)).trans (h.hPreOff g hg)
      hPre := fun t ht => (hag _ (by omega) (by omega)).trans (h.hPre t ht)
      hT := hTp
      hlMem := fun c hc => (hag _ (by omega) (by omega)).trans (h.hlMem c hc)
      hlCell := hLp
      hVR := fun r' => (hag _ (by omega) (by have := r'.isLt; omega)).trans (h.hVR r')
      hIM := fun i' => (hag _ (by omega) (by have := i'.isLt; omega)).trans (h.hIM i')
      hII := fun i => (hag _ (by omega) (by have := i.isLt; omega)).trans (h.hII i)
      hJM := fun j' => (hag _ (by omega) (by have := j'.isLt; omega)).trans (h.hJM j')
      hMask := hMp
      hMod := fun x hx => (hag _ (by omega) (by omega)).trans (h.hMod x hx)
      hplT := hT.trans hSCR, hplEO := hEO.trans hSCR, hplEI := hEI.trans hSCR,
      hplED := hED.trans hSCR, hplLO := hLO.trans hSCR, hplLV := hLV.trans hSCR,
      hplPO := hPO.trans hSCR, hplP := hP.trans hSCR, hplC := hC.trans hSCR }

end Sr2hp2Geo

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Stage C math, `hRP` part A: the per-block row-prefix bound (`ModSr2Hub2PlanQCoreCMathRPA`)

Prefix `sr2h2qccmrp`. Per root block (width `bw = M − ⌊M/10^93⌋`, `M ≥ 10^98`):
`2^{uT} · 17^{ρ − dZ} ≤ 2^{⌊M(l − r)⌋}` (margin `(M − bw)(l − r) ≥ 165` bits against `≤ 95`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

theorem sr2h2qccmrp_sites_ge (bw : ℕ) (sites : List (ℕ × ℚ)) (c : ℕ → ℕ)
    (h : ∀ s ∈ sites, 0 ≤ s.2) :
    (bw : ℚ) * (sites.map fun s => s.2 * (c s.1 : ℚ)).sum - (sites.map fun s => (c s.1 : ℚ)).sum ≤
      (((sites.map fun s => sr2lakrW bw s.2 * c s.1).sum : ℕ) : ℚ) := by
  induction sites with
  | nil => simp
  | cons s l ih =>
    simp only [List.map_cons, List.sum_cons]
    push_cast
    have h1 : (bw : ℚ) * s.2 < sr2lakrW bw s.2 + 1 := Nat.lt_floor_add_one _
    have h2 := ih fun s' hs' => h s' (List.mem_cons_of_mem _ hs')
    push_cast at h2
    have h3 : ((bw : ℚ) * s.2 - 1) * (c s.1 : ℚ) ≤ (sr2lakrW bw s.2 : ℚ) * (c s.1 : ℚ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    nlinarith

private theorem sr2h2qccmrp_pops : Sr2lakTy.pop 2973 = 8 ∧ Sr2lakTy.pop 12271 = 12 ∧
    Sr2lakTy.pop 14079 = 12 ∧ Sr2lakTy.pop 24063 = 13 ∧ Sr2lakTy.pop 24543 = 13 ∧
    Sr2lakTy.pop 28671 = 14 ∧ Sr2lakTy.pop 339 = 5 ∧ Sr2lakTy.pop 295 = 5 ∧
    Sr2lakTy.pop 355 = 5 ∧ Sr2lakTy.pop 1175 = 6 ∧ Sr2lakTy.pop 1239 = 7 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- Lower bound for the target bits of the fixed and omitted sections. -/
theorem sr2h2qccmrp_fo_ge (M : ℕ) :
    (sr2hrtBw M : ℚ) * (124625627249 / 125000000000) - 87 ≤
      (((sr2hrtTy M).fT + (sr2hrtTy M).oT : ℕ) : ℚ) := by
  obtain ⟨p1, p2, p3, p4, p5, p6, q1, q2, q3, q4, q5⟩ := sr2h2qccmrp_pops
  have hF := sr2h2qccmrp_sites_ge (sr2hrtBw M) srCert2Primary.aff.F.sites
    (fun m => 17 - Sr2lakTy.pop m)
    (by intro s hs; simp only [srCert2Primary, List.mem_cons, List.not_mem_nil] at hs
        rcases hs with h | h | h | h | h | h | h <;> (try subst h) <;> norm_num at *)
  have hO := sr2h2qccmrp_sites_ge (sr2hrtBw M) srCert2Primary.aff.O.sites
    (fun m => 17 - Sr2lakTy.pop m)
    (by intro s hs; simp only [srCert2Primary, List.mem_cons, List.not_mem_nil] at hs
        rcases hs with h | h | h | h | h | h <;> (try subst h) <;> norm_num at *)
  rw [sr2h2mw_ty_fT, sr2h2mw_ty_oT]
  have e1 : (srCert2Primary.aff.F.sites.map fun s => s.2 * ((17 - Sr2lakTy.pop s.1 : ℕ) : ℚ)).sum =
      473774319767223 / 5000000000000000 := by
    simp only [srCert2Primary, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, p1, p2, p3,
      p4, p5, p6]
    norm_num
  have e2 : (srCert2Primary.aff.O.sites.map fun s => s.2 * ((17 - Sr2lakTy.pop s.1 : ℕ) : ℚ)).sum =
      4511250770192777 / 5000000000000000 := by
    simp only [srCert2Primary, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, q1, q2, q3,
      q4, q5]
    norm_num
  have c1 : (srCert2Primary.aff.F.sites.map fun s => ((17 - Sr2lakTy.pop s.1 : ℕ) : ℚ)).sum = 30 := by
    simp only [srCert2Primary, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, p1, p2, p3,
      p4, p5, p6]
    norm_num
  have c2 : (srCert2Primary.aff.O.sites.map fun s => ((17 - Sr2lakTy.pop s.1 : ℕ) : ℚ)).sum = 57 := by
    simp only [srCert2Primary, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, q1, q2, q3,
      q4, q5]
    norm_num
  rw [e1, c1] at hF; rw [e2, c2] at hO
  push_cast at hF hO ⊢
  linarith


theorem sr2h2qccmrp_clog17 {x : ℕ} (hx : 1 ≤ x) : 17 ^ Nat.clog 17 x ≤ 17 * x := by
  rcases Nat.lt_or_ge 1 x with h | h
  · have h1 := Nat.pow_pred_clog_lt_self (b := 17) (by norm_num) h
    have h2 : 0 < Nat.clog 17 x := Nat.clog_pos (by norm_num) h
    obtain ⟨k, hk⟩ : ∃ k, Nat.clog 17 x = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h2).symm⟩
    rw [hk] at h1 ⊢
    simp only [Nat.pred_succ] at h1
    rw [pow_succ]; omega
  · have : x = 1 := by omega
    subst this; simp

/-- **The generic power inequality** behind the per-block `hRP` bound. -/
theorem sr2h2qccmrp_pow {u a b c rho dZ : ℕ} (h17a : 2 ^ a ≤ 17 ^ rho)
    (h17a' : 17 ^ rho ≤ 17 * 2 ^ a) (hz1 : 17 ^ dZ ≤ 2 ^ b) (hz2 : 2 ^ b < 17 ^ (dZ + 1))
    (hab : b ≤ a) (hcap : u + a + 9 ≤ c + b) : 2 ^ u * 17 ^ (rho - dZ) ≤ 2 ^ c := by
  have hd : dZ ≤ rho := by
    have : 17 ^ dZ ≤ 17 ^ rho := hz1.trans ((Nat.pow_le_pow_right two_pos hab).trans h17a)
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 this
  have hq : 17 ^ (rho - dZ) * 17 ^ dZ = 17 ^ rho := by rw [← pow_add, Nat.sub_add_cancel hd]
  have hz2' : 2 ^ b ≤ 17 * 17 ^ dZ := by rw [pow_succ] at hz2; omega
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.two_pow_pos b)
  calc 2 ^ u * 17 ^ (rho - dZ) * 2 ^ b ≤ 2 ^ u * 17 ^ (rho - dZ) * (17 * 17 ^ dZ) :=
        Nat.mul_le_mul_left _ hz2'
    _ = 2 ^ u * 17 * (17 ^ (rho - dZ) * 17 ^ dZ) := by ring
    _ = 2 ^ u * 17 * 17 ^ rho := by rw [hq]
    _ ≤ 2 ^ u * 17 * (17 * 2 ^ a) := Nat.mul_le_mul_left _ h17a'
    _ = 2 ^ u * 2 ^ a * 289 := by ring
    _ ≤ 2 ^ u * 2 ^ a * 2 ^ 9 := Nat.mul_le_mul_left _ (by norm_num)
    _ = 2 ^ (u + a + 9) := by rw [pow_add, pow_add]
    _ ≤ 2 ^ (c + b) := Nat.pow_le_pow_right two_pos hcap
    _ = 2 ^ c * 2 ^ b := pow_add _ _ _

/-- **Per root block**: `2^{uT} · 17^{ρ − dZ} ≤ 2^{⌊M(l − r)⌋}` for `M ≥ 10^98`. -/
theorem sr2h2qccmrp_block {M : ℕ} (hM : 10 ^ 98 ≤ M) :
    2 ^ (sr2hrtTy M).uT * 17 ^ ((sr2hrtTy M).rho - sr2hrtDZb M) ≤
      2 ^ ⌊(M : ℚ) * (sr2hplA.l - sr2hplA.r)⌋₊ := by
  obtain ⟨hl, -, hr, -, -⟩ := sr2hrnn_A_fields
  rw [hl, hr]
  set bw := sr2hrtBw M with hbwdef
  have hgap : 10 ^ 5 ≤ M - bw := by
    have e : M - bw = M / 10 ^ 93 := sr2hpl_bw_gap M
    rw [e, Nat.le_div_iff_mul_le (by norm_num)]; omega
  have hbwM : bw ≤ M := sr2hrt_bw_le M
  have hu : (sr2hrtTy M).uT = sr2lakrW bw 1 - sr2lakrW bw srCert2Primary.aff.t -
      (sr2hrtTy M).fT - (sr2hrtTy M).oT := rfl
  have hw1 : sr2lakrW bw 1 = bw := by unfold sr2lakrW; simp
  have htr : sr2lakrW bw srCert2Primary.aff.t + (sr2hrtTy M).fT + (sr2hrtTy M).oT ≤ bw := by
    exact_mod_cast sr2h2mw_tgt_rate M
  have hfo := sr2h2qccmrp_fo_ge M
  have hWt : (bw : ℚ) * srCert2Primary.aff.t < sr2lakrW bw srCert2Primary.aff.t + 1 :=
    Nat.lt_floor_add_one _
  have hA : (sr2lakrW bw srCert2Primary.aff.rho : ℚ) ≤ bw * srCert2Primary.aff.rho :=
    sr2hrnn_W_le bw (by norm_num [srCert2Primary])
  have hB : (bw : ℚ) * srCert2Primary.aff.z < sr2lakrW bw srCert2Primary.aff.z + 1 :=
    Nat.lt_floor_add_one _
  have hab : sr2lakrW bw srCert2Primary.aff.z ≤ sr2lakrW bw srCert2Primary.aff.rho :=
    sr2hrnn_W_mono bw (by norm_num [srCert2Primary])
  have hC : (M : ℚ) * (46961166110242990861 / 40000000000000000000 - 2931033554384841 / 2500000000000000) <
      ⌊(M : ℚ) * (46961166110242990861 / 40000000000000000000 - 2931033554384841 / 2500000000000000)⌋₊ + 1 :=
    Nat.lt_floor_add_one _
  have hgq : (10 ^ 5 : ℚ) ≤ (M : ℚ) - bw := by
    have : ((10 ^ 5 : ℕ) : ℚ) ≤ ((M - bw : ℕ) : ℚ) := by exact_mod_cast hgap
    rw [Nat.cast_sub hbwM] at this; exact_mod_cast this
  have hbq : (0 : ℚ) ≤ bw := Nat.cast_nonneg _
  have hcap : (sr2hrtTy M).uT + sr2lakrW bw srCert2Primary.aff.rho + 9 ≤
      ⌊(M : ℚ) * (46961166110242990861 / 40000000000000000000 - 2931033554384841 / 2500000000000000)⌋₊ +
        sr2lakrW bw srCert2Primary.aff.z := by
    have hu' : (sr2hrtTy M).uT + (sr2lakrW bw srCert2Primary.aff.t + (sr2hrtTy M).fT +
        (sr2hrtTy M).oT) = bw := by rw [hu, hw1]; omega
    have hu'q : (((sr2hrtTy M).uT : ℕ) : ℚ) + (sr2lakrW bw srCert2Primary.aff.t +
        ((sr2hrtTy M).fT + (sr2hrtTy M).oT : ℕ)) = bw := by
      have := congrArg (fun x : ℕ => (x : ℚ)) hu'
      push_cast at this ⊢; linarith
    push_cast at hfo
    have key : (((sr2hrtTy M).uT + sr2lakrW bw srCert2Primary.aff.rho + 9 : ℕ) : ℚ) <
        ((⌊(M : ℚ) * (46961166110242990861 / 40000000000000000000 - 2931033554384841 / 2500000000000000)⌋₊ +
          sr2lakrW bw srCert2Primary.aff.z : ℕ) : ℚ) + 1 := by
      push_cast
      norm_num [srCert2Primary] at hWt hA hB hu'q ⊢
      nlinarith
    have : ((sr2hrtTy M).uT + sr2lakrW bw srCert2Primary.aff.rho + 9 : ℕ) <
        ⌊(M : ℚ) * (46961166110242990861 / 40000000000000000000 - 2931033554384841 / 2500000000000000)⌋₊ +
          sr2lakrW bw srCert2Primary.aff.z + 1 := by exact_mod_cast key
    omega
  have e1 : (sr2hrtTy M).rho = Nat.clog 17 (2 ^ sr2lakrW bw srCert2Primary.aff.rho) := rfl
  have e2 : sr2hrtDZb M = Nat.log 17 (2 ^ sr2lakrW bw srCert2Primary.aff.z) := rfl
  rw [e1, e2]
  refine sr2h2qccmrp_pow (Nat.le_pow_clog (by norm_num) _)
    (sr2h2qccmrp_clog17 (Nat.one_le_two_pow)) (Nat.pow_log_le_self 17 (by positivity))
    (Nat.lt_pow_succ_log_self (by norm_num) _) hab hcap

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Stage C math, `hRP` (`ModSr2Hub2PlanQCoreCMathRP`)

Prefix `sr2h2qccmrp`. `hRP : nRP ≤ AC^t` at the root with the F1 definitions (`M ≥ 10^98`):
`nRP = max 1 (2^{UT}·(n/tgtW + 1)·17^{RHO − dZ})` (root blocks are sparse), `n < tgtW` since
`log₂ n + 1 ≤ bw·nB ≤ tgt bits`, and the per-block bound of `ModSr2Hub2PlanQCoreCMathRPA`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

variable {M : ℕ} {E : Sr2PlanEnv} {nPools : ℕ}

/-- `tgtW ≥ 2^{nB·bw}` (so `n < tgtW`). -/
theorem sr2h2qccmrp_tgtW_ge (M n : ℕ) :
    2 ^ (sr2hplNB M n * sr2hrtBw M) ≤ (sr2hrdLay M n).tgtW := by
  have hu : (sr2hrtTy M).uT = sr2lakrW (sr2hrtBw M) 1 - sr2lakrW (sr2hrtBw M) srCert2Primary.aff.t -
      (sr2hrtTy M).fT - (sr2hrtTy M).oT := rfl
  have hw1 : sr2lakrW (sr2hrtBw M) 1 = sr2hrtBw M := by unfold sr2lakrW; simp
  have hrt : (sr2hrtTy M).rt = sr2lakrW (sr2hrtBw M) srCert2Primary.aff.t - (sr2hrtTy M).tp := rfl
  have htp : (sr2hrtTy M).tp ≤ sr2lakrW (sr2hrtBw M) srCert2Primary.aff.t :=
    sr2hrnn_W_mono _ (by norm_num [srCert2Primary])
  unfold Sr2lakLay.tgtW Sr2lakLay.UT Sr2lakLay.OT Sr2lakLay.FT Sr2lakLay.labT Sr2lakLay.TP
    Sr2lakLay.RT
  rw [sr2hrnq_tot, sr2hrnq_tot, sr2hrnq_tot, sr2hrnq_tot, sr2hrnq_tot]
  rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, ← mul_add, ← mul_add, ← mul_add, ← mul_add]
  apply Nat.pow_le_pow_right (by norm_num)
  apply Nat.mul_le_mul_left
  omega

/-- `nRP` of the root datum. -/
theorem sr2h2qccmrp_nRP_eq (A : Sr2h2qcSub E nPools) (φ : Sr2h2qcDig M A)
    (hlt : E.x.n < (sr2hrdLay M E.x.n).tgtW) :
    (sr2h2qccDat M A φ).pts.nRP =
      max 1 ((2 ^ (sr2hplNB M E.x.n * (sr2hrtTy M).uT)) *
        17 ^ (sr2hplNB M E.x.n * (sr2hrtTy M).rho - sr2hplNB M E.x.n * sr2hrtDZb M)) := by
  have e : (sr2h2qccDat M A φ).pts.nRP = max 1 (sr2lagNInvT (lay := sr2hrdLay M E.x.n) E.x.n *
      sr2lagRKr (sr2hrdLay M E.x.n)) := rfl
  have hK : sr2lagRKr (sr2hrdLay M E.x.n) =
      17 ^ (sr2hplNB M E.x.n * (sr2hrtTy M).rho - sr2hplNB M E.x.n * sr2hrtDZb M) := by
    unfold sr2lagRKr
    rw [Finset.prod_eq_one (fun β _ => by
      show (if (sr2hrtTy M).dense then _ else 1) = 1
      rw [sr2hrt_dense]; rfl), mul_one]
    unfold Sr2lakLay.RHO
    rw [sr2hrnq_tot]; rfl
  have hU : sr2lagNInvT (lay := sr2hrdLay M E.x.n) E.x.n =
      2 ^ (sr2hplNB M E.x.n * (sr2hrtTy M).uT) := by
    unfold sr2lagNInvT Sr2lakLay.UT
    rw [sr2hrnq_tot, Nat.div_eq_of_lt hlt]; simp
  rw [e, hK, hU]

/-- **`hRP`**: `nRP ≤ AC^t` (F1 definitions, `M ≥ 10^98`). -/
theorem sr2h2qccm_hRP (hM : 10 ^ 98 ≤ M) (A : Sr2h2qcSub E nPools) (φ : Sr2h2qcDig M A) :
    (sr2h2qccDat M A φ).pts.nRP ≤
      (incMixDims (sr2h2qccDat M A φ).ent.1 (sr2h2qccDat M A φ).ent.2).AC ^
        (sr2h2qccDat M A φ).t := by
  obtain ⟨ks, he, hlog, -, hnB⟩ := sr2h2qccm_ent (by omega) A φ
  have hwin : Nat.log2 E.x.n + 1 ≤ sr2hrtBw M * sr2hplNB M E.x.n :=
    (sr2hpl_nB (by omega : 0 < M) E.x.n).1
  have hlt : E.x.n < (sr2hrdLay M E.x.n).tgtW := by
    refine lt_of_lt_of_le (Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right two_pos hwin))
      ?_
    rw [Nat.mul_comm]; exact sr2h2qccmrp_tgtW_ge M E.x.n
  rw [sr2h2qccmrp_nRP_eq A φ hlt, he, (sr2h2qccm_dims ks _).2.2]
  set B := sr2hplNB M E.x.n
  set cap := ⌊(M : ℚ) * (sr2hplA.l - sr2hplA.r)⌋₊
  have hb := sr2h2qccmrp_block hM
  have hT : B ≤ ks.sum * (sr2h2qccDat M A φ).t := by rw [Nat.mul_comm]; exact hnB
  refine max_le (Nat.one_le_pow _ _ (by positivity)) ?_
  calc 2 ^ (B * (sr2hrtTy M).uT) * 17 ^ (B * (sr2hrtTy M).rho - B * sr2hrtDZb M)
      = (2 ^ (sr2hrtTy M).uT * 17 ^ ((sr2hrtTy M).rho - sr2hrtDZb M)) ^ B := by
        rw [← Nat.mul_sub, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm B, Nat.mul_comm B]
    _ ≤ (2 ^ cap) ^ B := Nat.pow_le_pow_left hb B
    _ ≤ (2 ^ cap) ^ (ks.sum * (sr2h2qccDat M A φ).t) :=
        Nat.pow_le_pow_right (by positivity) hT

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Stage C math, assembly (`ModSr2Hub2PlanQCoreCMathRPDone`)

`sr2h2qcc_math_done : type_of% @sr2h2qcc_math` from `sr2h2qccm_hI`, `sr2h2qccm_hRP`,
`sr2h2qccm_hMP` (all `M ≥ 10^98`).
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2h2qcc_math_done : stub_pi% @sr2h2qcc_math.stmt :=
  fun M hM _ _ E _ _ _ A φ _ _ =>
    ⟨sr2h2qccm_hI (by omega) A φ, sr2h2qccm_hRP hM A φ, sr2h2qccm_hMP (by omega) A φ⟩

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
# Hub planner core, stage B: value bounds of the potential (`ModSr2Hub2PlanQCoreBPeBnd`)

Prefix `sr2h2qcBpb`. Pointwise upper bounds of the inputs of the potential procedure
(`sr2h2qcB_pe`):

* `sr2h2qcBpb_valC_le`: `ValC_p pre ≤ NTb·(1 + labS·labT)·CDen_p` (class tests `≤ NTb (1+labS labT)`,
  `u_p ≥ 0`);
* `sr2h2qcBpb_cden_le`: `CDen_p ≤ max 1 (numR·numJ·2^w)·2^Emax_p·ΠBDen`;
* `sr2h2qcBpb_V_le`: a code sum `sr2lakqeV ≤ 17^d·(w₁+w₂+w₃+1)^R`, hence the PI and X numerators;
* the root layout has one block type: every total is `nB·(field of the type)`
  (`sr2h2qcBpb_tot`), and `nB ≤ log₂ n + 1` (`sr2h2qcBpb_nB_le`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Class numerators -/

theorem sr2h2qcBpb_u_nonneg (p g : ℕ) : 0 ≤ sr2h2qcBu p g := by
  unfold sr2h2qcBu; split_ifs <;> norm_num [srCert2Primary]

theorem sr2h2qcBpb_valC_le (M n : ℕ) {numR numI numJ w nP : ℕ}
    (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP) (p : ℕ) (pre : List ℕ) :
    sr2h2qcBValC M n inst π p pre ≤
      sr2lagNTb (sr2hrdLay M n) * (1 + (sr2hrdLay M n).labS * (sr2hrdLay M n).labT) *
        sr2h2qcBCDen M n inst p := by
  unfold sr2h2qcBValC sr2lakqA
  have hc := sr2lake0pm_mean_le (sr2h2qcBCls M n inst π p)
    ((sr2lagNTb (sr2hrdLay M n) : ℚ) * (1 + (((sr2hrdLay M n).labS * (sr2hrdLay M n).labT : ℕ) : ℚ)))
    (by positivity)
    (fun φ => sr2laktrp_cls_le inst π (sr2h2qcBu p) (sr2h2qcBpb_u_nonneg p) p φ) pre
  have h2 : sr2lakrMeanQ (sr2h2qcBCls M n inst π p) pre * (sr2h2qcBCDen M n inst p : ℚ) ≤
      ((sr2lagNTb (sr2hrdLay M n) * (1 + (sr2hrdLay M n).labS * (sr2hrdLay M n).labT) *
        sr2h2qcBCDen M n inst p : ℕ) : ℚ) := by
    push_cast
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (Nat.cast_nonneg _)
  exact (Nat.floor_le_floor h2).trans (by rw [Nat.floor_natCast])

/-- The installed mass is at most `numR·numJ·2^w`. -/
theorem sr2h2qcBpb_mu_le {numR numI numJ w : ℕ} (inst : SrListInst numR numI numJ w) :
    sr2lattMuTot inst ≤ numR * numJ * 2 ^ w := by
  unfold sr2lattMuTot
  calc ∑ v : Fin numR, ∑ j : Fin numJ, (inst.L v j).card
      ≤ ∑ _v : Fin numR, ∑ _j : Fin numJ, 2 ^ w := by
        refine sum_le_sum fun v _ => sum_le_sum fun j _ => ?_
        have := Finset.card_le_univ (inst.L v j)
        simpa [ZMod.card] using this
    _ = numR * numJ * 2 ^ w := by simp [sum_const, card_univ, Fintype.card_fin]; ring

theorem sr2h2qcBpb_cden_le (M n : ℕ) {numR numI numJ w : ℕ} (inst : SrListInst numR numI numJ w)
    (p : ℕ) :
    sr2h2qcBCDen M n inst p ≤ max 1 (numR * numJ * 2 ^ w) *
      2 ^ sr2lakqEmax (sr2hrdLay M n) (sr2h2qcBu p) *
      ∏ β ∈ range (sr2hrdLay M n).nB, sr2lakqBDen (sr2hrdLay M n) β := by
  unfold sr2h2qcBCDen sr2lakqCDen
  have := sr2h2qcBpb_mu_le inst
  gcongr

/-! ## 2. Code sums -/

theorem sr2h2qcBpb_V_le (pre : List ℕ) (d B St R w1 w2 w3 : ℕ) :
    sr2lakqeV pre d B St R w1 w2 w3 ≤ 17 ^ d * (w1 + w2 + w3 + 1) ^ R := by
  unfold sr2lakqeV
  calc ∑ j ∈ range (17 ^ d - 1), ∏ r ∈ range R, sr2lakqeW pre d B St w1 w2 w3 r (j + 1)
      ≤ ∑ _j ∈ range (17 ^ d - 1), (w1 + w2 + w3 + 1) ^ R :=
        sum_le_sum fun j _ => sr2lakqe_prod_le _ _
    _ ≤ 17 ^ d * (w1 + w2 + w3 + 1) ^ R := by
        rw [sum_const, card_range, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)

theorem sr2h2qcBpb_pi_le (lay : Sr2lakLay) (pre : List ℕ) :
    sr2lakqiF lay pre ≤ 17 ^ lay.dZ * 19 ^ lay.RHO := by
  rw [sr2lakqep_pi_val]; exact sr2h2qcBpb_V_le _ _ _ _ _ _ _ _

theorem sr2h2qcBpb_x_le (lay : Sr2lakLay) (pre : List ℕ) :
    sr2lakqxF lay pre ≤ 17 ^ lay.dX * (2 ^ 17 + 32 + 17 * 2 ^ 17 + 34 + 1) ^ lay.mF := by
  rw [sr2lakqep_x_val]; exact sr2h2qcBpb_V_le _ _ _ _ _ _ _ _

/-! ## 3. The root layout has one block type -/

theorem sr2h2qcBpb_tot (M n : ℕ) (f : Sr2lakTy → ℕ) :
    (sr2hrdLay M n).tot f = sr2hplNB M n * f (sr2hrtTy M) := by
  simp [Sr2lakLay.tot, Sr2lakLay.off, Sr2lakLay.ty, sr2hplLay, sum_const, card_range]


theorem sr2h2qcBpb_nB_le {M : ℕ} (hM : 0 < M) (n : ℕ) : sr2hplNB M n ≤ Nat.log2 n + 1 := by
  exact sr2hpl_nB_le_log hM n

/-- `c^(nB·a) ≤ 2^((c·a)(log₂ n + 1))`. -/
theorem sr2h2qcBpb_pow_le {M : ℕ} (hM : 0 < M) (n c a : ℕ) :
    c ^ (sr2hplNB M n * a) ≤ 2 ^ ((c * a) * (Nat.log2 n + 1)) := by
  have h1 : c ^ (sr2hplNB M n * a) ≤ (2 ^ c) ^ (sr2hplNB M n * a) :=
    Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  rw [← pow_mul] at h1
  refine h1.trans (Nat.pow_le_pow_right (by norm_num) ?_)
  have := sr2h2qcBpb_nB_le hM n
  calc c * (sr2hplNB M n * a) = (c * a) * sr2hplNB M n := by ring
    _ ≤ (c * a) * (Nat.log2 n + 1) := Nat.mul_le_mul_left _ this

/-- A total `nB·a ≤ a (log₂ n + 1)`. -/
theorem sr2h2qcBpb_lin_le {M : ℕ} (hM : 0 < M) (n a : ℕ) :
    sr2hplNB M n * a ≤ a * (Nat.log2 n + 1) := by
  have := sr2h2qcBpb_nB_le hM n
  rw [mul_comm]; exact Nat.mul_le_mul_left _ this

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
# Hub planner core, stage B: polynomial bounds of the root layout (`ModSr2Hub2PlanQCoreBPePb`)

Prefix `sr2h2qcBpp`. For a fixed block size `M > 0` every quantity of the root layout
`sr2hrdLay M n` that the potential procedure reads or spends is polynomial in `n`
(`Sr2lakrvPB`): exponentials `c^(nB·a)` (`nB ≤ log₂ n + 1`), the totals `nB·a`, the class
denominators' `2^Emax` and `Π BDen`, `NTb`, and the radix (a constant).

Then the many-parameter form `Sr2h2qcBppU f` (`f ps ≤ A·(Π (p+1))^e`) with its closure lemmas,
and `sr2h2qcBpp_need`: a need whose three fields are `Sr2h2qcBppU` is `PolyNeedN`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

section Lay

variable {M : ℕ} (hM : 0 < M)
include hM

theorem sr2h2qcBpp_exp (c a : ℕ) : Sr2lakrvPB fun n => c ^ (sr2hplNB M n * a) :=
  sr2lakrv_pb_mono (sr2lakrv_pb_exp (c * a)) fun n => sr2h2qcBpb_pow_le hM n c a

theorem sr2h2qcBpp_lin (a : ℕ) : Sr2lakrvPB fun n => sr2hplNB M n * a :=
  sr2lakrv_pb_mono (sr2lakrv_pb_mul (sr2lakrv_pb_const a) sr2lakrv_pb_log)
    fun n => sr2h2qcBpb_lin_le hM n a

/-- A power `c^t` of a total `t = nB·a` is polynomial. -/
theorem sr2h2qcBpp_powT (c a : ℕ) {t : ℕ → ℕ} (ht : ∀ n, t n = sr2hplNB M n * a) :
    Sr2lakrvPB fun n => c ^ t n :=
  sr2lakrv_pb_mono (sr2h2qcBpp_exp hM c a) fun n => by rw [ht]

theorem sr2h2qcBpp_linT (a : ℕ) {t : ℕ → ℕ} (ht : ∀ n, t n = sr2hplNB M n * a) :
    Sr2lakrvPB t :=
  sr2lakrv_pb_mono (sr2h2qcBpp_lin hM a) fun n => by rw [ht]

end Lay

/-! ### The totals -/

theorem sr2h2qcBpp_dX (M n : ℕ) : (sr2hrdLay M n).dX = sr2hplNB M n * sr2hrtDXb M := rfl
theorem sr2h2qcBpp_dZ (M n : ℕ) : (sr2hrdLay M n).dZ = sr2hplNB M n * sr2hrtDZb M := rfl
theorem sr2h2qcBpp_RHO (M n : ℕ) :
    (sr2hrdLay M n).RHO = sr2hplNB M n * (sr2hrtTy M).rho := sr2h2qcBpb_tot M n _
theorem sr2h2qcBpp_mF (M n : ℕ) :
    (sr2hrdLay M n).mF = sr2hplNB M n * (sr2hrtTy M).nF := sr2h2qcBpb_tot M n _
theorem sr2h2qcBpp_US (M n : ℕ) :
    (sr2hrdLay M n).US = sr2hplNB M n * (sr2hrtTy M).uS := sr2h2qcBpb_tot M n _
theorem sr2h2qcBpp_AP (M n : ℕ) :
    (sr2hrdLay M n).AP = sr2hplNB M n * (sr2hrtTy M).ap := sr2h2qcBpb_tot M n _
theorem sr2h2qcBpp_SP (M n : ℕ) :
    (sr2hrdLay M n).SP = sr2hplNB M n * (sr2hrtTy M).sp := sr2h2qcBpb_tot M n _
theorem sr2h2qcBpp_RL (M n : ℕ) :
    (sr2hrdLay M n).RL = sr2hplNB M n * (sr2hrtTy M).rl := sr2h2qcBpb_tot M n _
theorem sr2h2qcBpp_TP (M n : ℕ) :
    (sr2hrdLay M n).TP = sr2hplNB M n * (sr2hrtTy M).tp := sr2h2qcBpb_tot M n _
theorem sr2h2qcBpp_RT (M n : ℕ) :
    (sr2hrdLay M n).RT = sr2hplNB M n * (sr2hrtTy M).rt := sr2h2qcBpb_tot M n _

theorem sr2h2qcBpp_emax (M n : ℕ) (u : ℕ → ℚ) :
    sr2lakqEmax (sr2hrdLay M n) u =
      sr2hplNB M n * (⌈|u 0|⌉₊ * (17 * ((sr2hrtTy M).nF + (sr2hrtTy M).nO))) := by
  simp [sr2lakqEmax, Sr2lakLay.ty, sr2hplLay, sum_const, card_range]

theorem sr2h2qcBpp_foldr_le {l : List ℕ} {c : ℕ} (h : ∀ x ∈ l, x ≤ c) : l.foldr max 0 ≤ c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons]
    exact max_le (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

/-- The radix constant `272·(nF + nO)!`. -/
noncomputable def sr2h2qcBppR0 (M : ℕ) : ℕ := 272 * Nat.factorial ((sr2hrtTy M).nF + (sr2hrtTy M).nO)

theorem sr2h2qcBpp_rad_le (M n : ℕ) : sr2lagRad (sr2hrdLay M n) ≤ sr2h2qcBppR0 M := by
  unfold sr2lagRad sr2h2qcBppR0
  refine Nat.mul_le_mul_left _ (Nat.factorial_le ?_)
  unfold Sr2lakLay.nmax
  refine sr2h2qcBpp_foldr_le fun x hx => ?_
  simp only [List.mem_map, List.mem_range] at hx
  obtain ⟨β, -, rfl⟩ := hx
  simp only [Sr2lakLay.ty, sr2hplLay]
  omega

/-- The per-block class denominator bound. -/
noncomputable def sr2h2qcBppB0 (M : ℕ) : ℕ :=
  sr2h2qcBppR0 M ^ (2 * ((sr2hrtTy M).nF + (sr2hrtTy M).nO + 2)) *
    17 ^ ((sr2hrtTy M).nF + (sr2hrtTy M).nJ + (sr2hrtTy M).rho)

theorem sr2h2qcBpp_bden_le (M n : ℕ) :
    ∏ β ∈ range (sr2hrdLay M n).nB, sr2lakqBDen (sr2hrdLay M n) β ≤
      sr2h2qcBppB0 M ^ (sr2hplNB M n * 1) := by
  rw [mul_one]
  have h : ∀ β ∈ range (sr2hrdLay M n).nB, sr2lakqBDen (sr2hrdLay M n) β ≤ sr2h2qcBppB0 M := by
    intro β _
    unfold sr2lakqBDen sr2h2qcBppB0
    simp only [Sr2lakLay.ty, sr2hplLay]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (sr2h2qcBpp_rad_le M n) _)
  have := Finset.prod_le_pow_card _ _ _ h
  rw [card_range] at this
  exact this

/-! ### The polynomial quantities -/

section Q

variable {M : ℕ} (hM : 0 < M)
include hM

theorem sr2h2qcBpp_labS : Sr2lakrvPB fun n => (sr2hrdLay M n).labS := by
  unfold Sr2lakLay.labS
  exact sr2lakrv_pb_mul (sr2lakrv_pb_mul (sr2h2qcBpp_powT hM 2 _ (sr2h2qcBpp_AP M))
    (sr2h2qcBpp_powT hM 17 _ (sr2h2qcBpp_SP M))) (sr2h2qcBpp_powT hM 2 _ (sr2h2qcBpp_RL M))

theorem sr2h2qcBpp_labT : Sr2lakrvPB fun n => (sr2hrdLay M n).labT := by
  unfold Sr2lakLay.labT
  exact sr2lakrv_pb_mul (sr2h2qcBpp_powT hM 2 _ (sr2h2qcBpp_TP M))
    (sr2h2qcBpp_powT hM 2 _ (sr2h2qcBpp_RT M))

theorem sr2h2qcBpp_NTb : Sr2lakrvPB fun n => sr2lagNTb (sr2hrdLay M n) := by
  unfold sr2lagNTb
  exact sr2lakrv_pb_mul (sr2lakrv_pb_mul (sr2lakrv_pb_mul (sr2lakrv_pb_mul (sr2lakrv_pb_mul
    (sr2h2qcBpp_labS hM) (sr2h2qcBpp_labT hM)) (sr2h2qcBpp_labS hM)) (sr2h2qcBpp_labT hM))
    (sr2h2qcBpp_powT hM 17 _ (sr2h2qcBpp_dX M))) (sr2h2qcBpp_powT hM 17 _ (sr2h2qcBpp_dZ M))

theorem sr2h2qcBpp_emaxP (u : ℕ → ℚ) :
    Sr2lakrvPB fun n => 2 ^ sr2lakqEmax (sr2hrdLay M n) u :=
  sr2h2qcBpp_powT hM 2 _ fun n => sr2h2qcBpp_emax M n u

theorem sr2h2qcBpp_bden :
    Sr2lakrvPB fun n => ∏ β ∈ range (sr2hrdLay M n).nB, sr2lakqBDen (sr2hrdLay M n) β :=
  sr2lakrv_pb_mono (sr2h2qcBpp_exp hM (sr2h2qcBppB0 M) 1) fun n => sr2h2qcBpp_bden_le M n

theorem sr2h2qcBpp_dIn : Sr2lakrvPB fun n => (sr2hrdLay M n).dIn := by
  unfold Sr2lakLay.dIn
  exact sr2lakrv_pb_add (sr2lakrv_pb_add (sr2lakrv_pb_add
    (sr2h2qcBpp_linT hM _ (sr2h2qcBpp_dX M)) (sr2h2qcBpp_linT hM _ (sr2h2qcBpp_dZ M)))
    (sr2lakrv_pb_add (sr2lakrv_pb_add (sr2h2qcBpp_linT hM _ (sr2h2qcBpp_AP M))
      (sr2h2qcBpp_linT hM _ (sr2h2qcBpp_SP M))) (sr2h2qcBpp_linT hM _ (sr2h2qcBpp_RL M))))
    (sr2lakrv_pb_add (sr2h2qcBpp_linT hM _ (sr2h2qcBpp_TP M))
      (sr2h2qcBpp_linT hM _ (sr2h2qcBpp_RT M)))

end Q

/-! ## 2. Many-parameter polynomial bounds -/

/-- The parameter product `Π (p + 1)`. -/
def sr2h2qcBppP (ps : List ℕ) : ℕ := (ps.map (· + 1)).prod

theorem sr2h2qcBpp_P_pos (ps : List ℕ) : 1 ≤ sr2h2qcBppP ps :=
  le_trans (by simp) (sr2lakrv_getD_le_prod ps 0)

/-- `f ps ≤ A·(Π (p+1))^e`. -/
def Sr2h2qcBppU (f : List ℕ → ℕ) : Prop := ∃ A e : ℕ, ∀ ps, f ps ≤ A * sr2h2qcBppP ps ^ e

theorem sr2h2qcBpp_U_mono {f g : List ℕ → ℕ} (h : Sr2h2qcBppU g) (hfg : ∀ ps, f ps ≤ g ps) :
    Sr2h2qcBppU f := by
  obtain ⟨A, e, h⟩ := h
  exact ⟨A, e, fun ps => (hfg ps).trans (h ps)⟩

theorem sr2h2qcBpp_U_const (c : ℕ) : Sr2h2qcBppU fun _ => c := ⟨c, 0, fun ps => by simp⟩

theorem sr2h2qcBpp_U_get (i : ℕ) : Sr2h2qcBppU fun ps => ps.getD i 0 + 1 :=
  ⟨1, 1, fun ps => by simpa [sr2h2qcBppP] using sr2lakrv_getD_le_prod ps i⟩

theorem sr2h2qcBpp_U_of {g : ℕ → ℕ} (hg : Sr2lakrvPB g) (i : ℕ) :
    Sr2h2qcBppU fun ps => g (ps.getD i 0) := by
  obtain ⟨A, e, h⟩ := hg
  refine ⟨A, e, fun ps => (h _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))⟩
  simpa [sr2h2qcBppP] using sr2lakrv_getD_le_prod ps i

theorem sr2h2qcBpp_U_add {f g : List ℕ → ℕ} (hf : Sr2h2qcBppU f) (hg : Sr2h2qcBppU g) :
    Sr2h2qcBppU fun ps => f ps + g ps := by
  obtain ⟨A, e, hf⟩ := hf
  obtain ⟨B, d, hg⟩ := hg
  refine ⟨A + B, e + d, fun ps => ?_⟩
  have hP := sr2h2qcBpp_P_pos ps
  have h1 : sr2h2qcBppP ps ^ e ≤ sr2h2qcBppP ps ^ (e + d) := Nat.pow_le_pow_right hP (by omega)
  have h2 : sr2h2qcBppP ps ^ d ≤ sr2h2qcBppP ps ^ (e + d) := Nat.pow_le_pow_right hP (by omega)
  have := hf ps; have := hg ps
  nlinarith

theorem sr2h2qcBpp_U_mul {f g : List ℕ → ℕ} (hf : Sr2h2qcBppU f) (hg : Sr2h2qcBppU g) :
    Sr2h2qcBppU fun ps => f ps * g ps := by
  obtain ⟨A, e, hf⟩ := hf
  obtain ⟨B, d, hg⟩ := hg
  refine ⟨A * B, e + d, fun ps => ?_⟩
  calc f ps * g ps ≤ (A * sr2h2qcBppP ps ^ e) * (B * sr2h2qcBppP ps ^ d) :=
        Nat.mul_le_mul (hf ps) (hg ps)
    _ = A * B * sr2h2qcBppP ps ^ (e + d) := by ring

theorem sr2h2qcBpp_U_pow {f : List ℕ → ℕ} (hf : Sr2h2qcBppU f) (k : ℕ) :
    Sr2h2qcBppU fun ps => f ps ^ k := by
  induction k with
  | zero => simpa using sr2h2qcBpp_U_const 1
  | succ k ih => simpa [pow_succ] using sr2h2qcBpp_U_mul ih hf

theorem sr2h2qcBpp_U_of_poly {need : List ℕ → Need} (h : PolyNeedN need) :
    (Sr2h2qcBppU fun ps => (need ps).word) ∧ (Sr2h2qcBppU fun ps => (need ps).cells) ∧
      (Sr2h2qcBppU fun ps => (need ps).depth) := by
  obtain ⟨s, k, h⟩ := h
  exact ⟨⟨2 ^ s, k, fun ps => (h ps).1⟩, ⟨2 ^ s, k, fun ps => (h ps).2.1⟩,
    ⟨2 ^ s, k, fun ps => (h ps).2.2⟩⟩

/-- **A need with `Sr2h2qcBppU` fields is polynomial.** -/
theorem sr2h2qcBpp_need {need : List ℕ → Need} (hw : Sr2h2qcBppU fun ps => (need ps).word)
    (hc : Sr2h2qcBppU fun ps => (need ps).cells) (hd : Sr2h2qcBppU fun ps => (need ps).depth) :
    PolyNeedN need := by
  obtain ⟨A, e, h⟩ := sr2h2qcBpp_U_add (sr2h2qcBpp_U_add hw hc) hd
  refine ⟨A, e, fun ps => ?_⟩
  have hA : A ≤ 2 ^ A := Nat.lt_two_pow_self.le
  have h1 := h ps
  simp only at h1
  have h3 := Nat.mul_le_mul_right (sr2h2qcBppP ps ^ e) hA
  have e1 : polyBound A e ps = 2 ^ A * sr2h2qcBppP ps ^ e := rfl
  rw [e1]
  refine ⟨by omega, by omega, by omega⟩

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
# Hub planner core, stage B: the need and time of the potential procedure (`ModSr2Hub2PlanQCoreBPeNd`)

Prefix `sr2h2qcBpn`. Parameters `ps = [n, nP, numR, numI, numJ, 2^w]`.

* `sr2h2qcBpnG M ps`: a bound of every input of the potential expression (`ValC_p`, `AI`, `AX`,
  the five scalars);
* `sr2h2qcBpnWPI`, `sr2h2qcBpnWX`: the word bounds `wb` of the PI and X procedures;
* **`sr2h2qcBpnNeed`** and `sr2h2qcBpn_poly` (it is polynomial, given the class needs);
* `sr2h2qcBpn_qeT`: the PI/X procedure time is `≤ K·(NTb + 1)·(log₂ n + 1)²`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

/-- The bound of the expression inputs. -/
noncomputable def sr2h2qcBpnG (M : ℕ) (ps : List ℕ) : ℕ :=
  sr2lagNTb (sr2hrdLay M (ps.getD 0 0)) *
      (1 + (sr2hrdLay M (ps.getD 0 0)).labS * (sr2hrdLay M (ps.getD 0 0)).labT) *
      ((ps.getD 2 0 + 1) * (ps.getD 4 0 + 1) * (ps.getD 5 0 + 1) *
        (2 ^ sr2lakqEmax (sr2hrdLay M (ps.getD 0 0)) (sr2h2qcBu 0) *
          2 ^ sr2lakqEmax (sr2hrdLay M (ps.getD 0 0)) (sr2h2qcBu 1)) *
        ∏ β ∈ range (sr2hrdLay M (ps.getD 0 0)).nB, sr2lakqBDen (sr2hrdLay M (ps.getD 0 0)) β) +
    17 ^ (sr2hrdLay M (ps.getD 0 0)).dZ * 19 ^ (sr2hrdLay M (ps.getD 0 0)).RHO +
    17 ^ (sr2hrdLay M (ps.getD 0 0)).dX *
      (2 ^ 17 + 32 + 17 * 2 ^ 17 + 34 + 1) ^ (sr2hrdLay M (ps.getD 0 0)).mF +
    2 ^ (sr2hrdLay M (ps.getD 0 0)).US * (ps.getD 1 0 + 1) +
    2 ^ (17 * (sr2hrdLay M (ps.getD 0 0)).mF) + 17 ^ (sr2hrdLay M (ps.getD 0 0)).dX +
    17 ^ (sr2hrdLay M (ps.getD 0 0)).RHO + (17 * 2 ^ 17) ^ (sr2hrdLay M (ps.getD 0 0)).mF

/-- The `wb` bound of the PI procedure. -/
def sr2h2qcBpnWPI (lay : Sr2lakLay) : ℕ :=
  17 ^ lay.dZ * (1 + 17 + 0 + 1) ^ lay.RHO + sr2lagRad lay + 300 * lay.dZ +
    (sr2lagOffP lay + lay.dX) + lay.RHO * lay.dIn + lay.RHO + 300

/-- The `wb` bound of the X procedure. -/
def sr2h2qcBpnWX (lay : Sr2lakLay) : ℕ :=
  17 ^ lay.dX * (2 ^ 17 + 32 + 17 * 2 ^ 17 + 34 + 1) ^ lay.mF + sr2lagRad lay + 300 * lay.dX +
    0 + lay.mF * lay.dX + lay.mF + 300

/-- **The need** of the potential procedure (class needs `n₀`, `n₁`). -/
noncomputable def sr2h2qcBpnNeed (M : ℕ) (n0 n1 : List ℕ → Need) (ps : List ℕ) : Need where
  word := (n0 ps).word + (n1 ps).word + sr2h2qcBpnWPI (sr2hrdLay M (ps.getD 0 0)) +
    sr2h2qcBpnWX (sr2hrdLay M (ps.getD 0 0)) + 2 ^ 22 +
    10 * (9 * (sr2h2qcBpnG M ps + 1) ^ 3 + 1) ^ 5
  cells := (n0 ps).cells + (n1 ps).cells + 48 + (sr2hrdLay M (ps.getD 0 0)).dZ +
    (sr2hrdLay M (ps.getD 0 0)).dX + sr2lnkrexDep sr2h2qcBpxE
  depth := (n0 ps).depth + (n1 ps).depth + 2

/-! ## 1. Polynomiality -/

section Poly

variable {M : ℕ} (hM : 0 < M)
include hM

theorem sr2h2qcBpn_G_poly : Sr2h2qcBppU (sr2h2qcBpnG M) := by
  have hn := fun {g : ℕ → ℕ} (h : Sr2lakrvPB g) => sr2h2qcBpp_U_of h 0
  unfold sr2h2qcBpnG
  refine sr2h2qcBpp_U_add (sr2h2qcBpp_U_add (sr2h2qcBpp_U_add (sr2h2qcBpp_U_add
    (sr2h2qcBpp_U_add (sr2h2qcBpp_U_add (sr2h2qcBpp_U_add ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · refine sr2h2qcBpp_U_mul (sr2h2qcBpp_U_mul (hn (sr2h2qcBpp_NTb hM))
      (sr2h2qcBpp_U_add (sr2h2qcBpp_U_const 1)
        (hn (sr2lakrv_pb_mul (sr2h2qcBpp_labS hM) (sr2h2qcBpp_labT hM)))))
      (sr2h2qcBpp_U_mul (sr2h2qcBpp_U_mul (sr2h2qcBpp_U_mul (sr2h2qcBpp_U_mul
        (sr2h2qcBpp_U_get 2) (sr2h2qcBpp_U_get 4)) (sr2h2qcBpp_U_get 5))
        (sr2h2qcBpp_U_mul (hn (sr2h2qcBpp_emaxP hM _)) (hn (sr2h2qcBpp_emaxP hM _))))
        (hn (sr2h2qcBpp_bden hM)))
  · exact sr2h2qcBpp_U_mul (hn (sr2h2qcBpp_powT hM 17 _ (sr2h2qcBpp_dZ M)))
      (hn (sr2h2qcBpp_powT hM 19 _ (sr2h2qcBpp_RHO M)))
  · exact sr2h2qcBpp_U_mul (hn (sr2h2qcBpp_powT hM 17 _ (sr2h2qcBpp_dX M)))
      (hn (sr2h2qcBpp_powT hM _ _ (sr2h2qcBpp_mF M)))
  · exact sr2h2qcBpp_U_mul (hn (sr2h2qcBpp_powT hM 2 _ (sr2h2qcBpp_US M))) (sr2h2qcBpp_U_get 1)
  · exact hn (sr2h2qcBpp_powT hM 2 (17 * (sr2hrtTy M).nF)
      (t := fun n => 17 * (sr2hrdLay M n).mF) fun n => by
      rw [sr2h2qcBpp_mF]; ring)
  · exact hn (sr2h2qcBpp_powT hM 17 _ (sr2h2qcBpp_dX M))
  · exact hn (sr2h2qcBpp_powT hM 17 _ (sr2h2qcBpp_RHO M))
  · exact hn (sr2h2qcBpp_powT hM _ _ (sr2h2qcBpp_mF M))

theorem sr2h2qcBpn_rad : Sr2lakrvPB fun n => sr2lagRad (sr2hrdLay M n) :=
  sr2lakrv_pb_mono (sr2lakrv_pb_const (sr2h2qcBppR0 M)) fun n => sr2h2qcBpp_rad_le M n

theorem sr2h2qcBpn_wPI : Sr2lakrvPB fun n => sr2h2qcBpnWPI (sr2hrdLay M n) := by
  unfold sr2h2qcBpnWPI sr2lagOffP
  have hdZ := sr2h2qcBpp_linT hM _ (sr2h2qcBpp_dZ M)
  have hdX := sr2h2qcBpp_linT hM _ (sr2h2qcBpp_dX M)
  have hR := sr2h2qcBpp_linT hM _ (sr2h2qcBpp_RHO M)
  have hmF := sr2h2qcBpp_linT hM _ (sr2h2qcBpp_mF M)
  exact sr2lakrv_pb_add (sr2lakrv_pb_add (sr2lakrv_pb_add (sr2lakrv_pb_add (sr2lakrv_pb_add
    (sr2lakrv_pb_add (sr2lakrv_pb_mul (sr2h2qcBpp_powT hM 17 _ (sr2h2qcBpp_dZ M))
      (sr2h2qcBpp_powT hM _ _ (sr2h2qcBpp_RHO M))) (sr2h2qcBpn_rad hM))
    (sr2lakrv_pb_mul (sr2lakrv_pb_const 300) hdZ))
    (sr2lakrv_pb_add (sr2lakrv_pb_mul hmF hdX) hdX))
    (sr2lakrv_pb_mul hR (sr2h2qcBpp_dIn hM))) hR) (sr2lakrv_pb_const 300)

theorem sr2h2qcBpn_wX : Sr2lakrvPB fun n => sr2h2qcBpnWX (sr2hrdLay M n) := by
  unfold sr2h2qcBpnWX
  have hdX := sr2h2qcBpp_linT hM _ (sr2h2qcBpp_dX M)
  have hmF := sr2h2qcBpp_linT hM _ (sr2h2qcBpp_mF M)
  exact sr2lakrv_pb_add (sr2lakrv_pb_add (sr2lakrv_pb_add (sr2lakrv_pb_add (sr2lakrv_pb_add
    (sr2lakrv_pb_add (sr2lakrv_pb_mul (sr2h2qcBpp_powT hM 17 _ (sr2h2qcBpp_dX M))
      (sr2h2qcBpp_powT hM _ _ (sr2h2qcBpp_mF M))) (sr2h2qcBpn_rad hM))
    (sr2lakrv_pb_mul (sr2lakrv_pb_const 300) hdX)) (sr2lakrv_pb_const 0))
    (sr2lakrv_pb_mul hmF hdX)) hmF) (sr2lakrv_pb_const 300)

/-- **The need is polynomial.** -/
theorem sr2h2qcBpn_poly {n0 n1 : List ℕ → Need} (h0 : PolyNeedN n0) (h1 : PolyNeedN n1) :
    PolyNeedN (sr2h2qcBpnNeed M n0 n1) := by
  obtain ⟨w0, c0, d0⟩ := sr2h2qcBpp_U_of_poly h0
  obtain ⟨w1, c1, d1⟩ := sr2h2qcBpp_U_of_poly h1
  have hn := fun {g : ℕ → ℕ} (h : Sr2lakrvPB g) => sr2h2qcBpp_U_of h 0
  refine sr2h2qcBpp_need ?_ ?_ ?_
  · simp only [sr2h2qcBpnNeed]
    exact sr2h2qcBpp_U_add (sr2h2qcBpp_U_add (sr2h2qcBpp_U_add (sr2h2qcBpp_U_add
      (sr2h2qcBpp_U_add w0 w1) (hn (sr2h2qcBpn_wPI hM))) (hn (sr2h2qcBpn_wX hM)))
      (sr2h2qcBpp_U_const _))
      (sr2h2qcBpp_U_mul (sr2h2qcBpp_U_const 10) (sr2h2qcBpp_U_pow (sr2h2qcBpp_U_add
        (sr2h2qcBpp_U_mul (sr2h2qcBpp_U_const 9) (sr2h2qcBpp_U_pow (sr2h2qcBpp_U_add
          (sr2h2qcBpn_G_poly hM) (sr2h2qcBpp_U_const 1)) 3)) (sr2h2qcBpp_U_const 1)) 5))
  · simp only [sr2h2qcBpnNeed]
    exact sr2h2qcBpp_U_add (sr2h2qcBpp_U_add (sr2h2qcBpp_U_add (sr2h2qcBpp_U_add
      (sr2h2qcBpp_U_add c0 c1) (sr2h2qcBpp_U_const 48))
      (hn (sr2h2qcBpp_linT hM _ (sr2h2qcBpp_dZ M))))
      (hn (sr2h2qcBpp_linT hM _ (sr2h2qcBpp_dX M)))) (sr2h2qcBpp_U_const _)
  · simp only [sr2h2qcBpnNeed]
    exact sr2h2qcBpp_U_add (sr2h2qcBpp_U_add d0 d1) (sr2h2qcBpp_U_const 2)

end Poly

/-! ## 2. The bounds of the inputs -/

theorem sr2h2qcBpn_valC_le (M n : ℕ) {numR numI numJ w nP : ℕ}
    (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP) (p : ℕ) (hp : p < 2)
    (pre : List ℕ) :
    sr2h2qcBValC M n inst π p pre ≤ sr2h2qcBpnG M [n, nP, numR, numI, numJ, 2 ^ w] := by
  have hc : sr2h2qcBCDen M n inst p ≤
      ((numR + 1) * (numJ + 1) * (2 ^ w + 1) *
        (2 ^ sr2lakqEmax (sr2hrdLay M n) (sr2h2qcBu 0) *
          2 ^ sr2lakqEmax (sr2hrdLay M n) (sr2h2qcBu 1))) *
        ∏ β ∈ range (sr2hrdLay M n).nB, sr2lakqBDen (sr2hrdLay M n) β := by
    refine le_trans (sr2h2qcBpb_cden_le M n inst p) (Nat.mul_le_mul_right _ (Nat.mul_le_mul ?_ ?_))
    · have : numR * numJ * 2 ^ w ≤ (numR + 1) * (numJ + 1) * (2 ^ w + 1) := by gcongr <;> omega
      have h1 : 1 ≤ (numR + 1) * (numJ + 1) * (2 ^ w + 1) :=
        Nat.one_le_iff_ne_zero.2 (by positivity)
      exact max_le h1 this
    · interval_cases p
      · exact Nat.le_mul_of_pos_right _ (by positivity)
      · exact Nat.le_mul_of_pos_left _ (by positivity)
  have h1 := (sr2h2qcBpb_valC_le M n inst π p pre).trans (Nat.mul_le_mul_left _ hc)
  simp only [sr2h2qcBpnG, List.getD_cons_succ, List.getD_cons_zero]
  refine h1.trans ?_
  iterate 7 refine le_trans ?_ (Nat.le_add_right _ _)
  exact le_rfl

/-! ## 3. The time of the PI and X procedures -/

/-- The constant of `sr2h2qcBpn_qeT`. -/
def sr2h2qcBpnK (a R0 : ℕ) : ℕ := 570 + 570 * a + a * a * (800 + 30 * R0)

theorem sr2h2qcBpn_qeT {tp d R rad a R0 L N : ℕ} (hL : 1 ≤ L) (hd : d ≤ a * L) (hR : R ≤ a * L)
    (hrad : rad ≤ R0) (h17 : 17 ^ d ≤ N + 1) (htp : tp ≤ 210) :
    sr2lakqepT tp d R rad ≤ sr2h2qcBpnK a R0 * (N + 1) * L ^ 2 := by
  unfold sr2lakqepT sr2lakqeT
  set X := a * L with hX
  have hTB : sr2lakqeTB d R rad + 30 ≤ 130 + 130 * X + X * (300 + X * (800 + 30 * R0) + 30) := by
    unfold sr2lakqeTB sr2lakqeTR
    have h1 : R * (300 + d * (800 + 30 * rad) + 30) ≤ X * (300 + X * (800 + 30 * R0) + 30) := by
      gcongr
    omega
  have hLL : L ≤ L * L := Nat.le_mul_of_pos_left _ hL
  have hK : 130 + 130 * X + X * (300 + X * (800 + 30 * R0) + 30) ≤ sr2h2qcBpnK a R0 * L ^ 2 := by
    unfold sr2h2qcBpnK
    rw [hX, sq]
    have e : 130 + 130 * (a * L) + a * L * (300 + a * L * (800 + 30 * R0) + 30) =
        130 + 460 * a * L + a * a * (800 + 30 * R0) * (L * L) := by ring
    rw [e]
    have h1 : 130 ≤ 130 * (L * L) := by nlinarith
    have h2 : 460 * a * L ≤ 460 * a * (L * L) := Nat.mul_le_mul_left _ hLL
    nlinarith
  have hm : (17 ^ d - 1) * (sr2lakqeTB d R rad + 30) ≤ N * (sr2h2qcBpnK a R0 * L ^ 2) :=
    Nat.mul_le_mul (by omega) (hTB.trans hK)
  have hlin : 50 + 210 + (140 + 110 * d) + 30 + 10 ≤ sr2h2qcBpnK a R0 * L ^ 2 := by
    have hL2 : 1 ≤ L * L := hL.trans hLL
    calc
      _ ≤ 570 + 570 * X := by omega
      _ ≤ 570 * (L * L) + 570 * (a * (L * L)) :=
        Nat.add_le_add (Nat.le_mul_of_pos_right _ hL2)
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hLL))
      _ = (570 + 570 * a) * L ^ 2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  calc 50 + (tp + (140 + 110 * d + (30 + (17 ^ d - 1) * (sr2lakqeTB d R rad + 30)))) + 10
      ≤ sr2h2qcBpnK a R0 * L ^ 2 + N * (sr2h2qcBpnK a R0 * L ^ 2) := by omega
    _ = sr2h2qcBpnK a R0 * (N + 1) * L ^ 2 := by ring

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
# Hub planner core, stage B: the potential procedure (`ModSr2Hub2PlanQCoreBPe`)

Prefix `sr2h2qcBp`. **`sr2h2qcB_pe_of`**: from the class-test libraries (the type of
`sr2h2qcB_cls`), the potential library `type_of% @sr2h2qcB_pe`.

Code at `o` (`sr2h2qcBpCode`):
`o` body `sr2h2qcBpmMain`, `o+1` the expression `sr2h2qcBpxE`, `o+2` srDivNat, `o+3` paPow2,
`o+4` srLog2, `o+5` PI, `o+6` X, then the two class codes at `o+7` and after it.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- The fixed head of the code. -/
def sr2h2qcBpHead (o iC0 iC1 : ℕ) : List Stmt :=
  [sr2h2qcBpmMain iC0 iC1 (o + 5) (o + 6) (o + 1),
   sr2lnkrexBody 8 7 (o + 2) (o + 3) (o + 4) sr2h2qcBpxE, srDivNatBody, paPow2Body, srLog2Body,
   sr2lnkrtEdBw 5 4 5 (o + 2) (o + 3) (o + 4) 17 (.seq sr2lakqepProPI sr2lakqeCore),
   sr2lnkrtEdBw 5 4 5 (o + 2) (o + 3) (o + 4) 17 (.seq sr2lakqepProX sr2lakqeCore)]

/-- **The code.** -/
def sr2h2qcBpCode (c0 c1 : ℕ → List Stmt) (e0 e1 o : ℕ) : List Stmt :=
  sr2h2qcBpHead o (o + 7 + e0) (o + 7 + (c0 (o + 7)).length + e1) ++ c0 (o + 7) ++
    c1 (o + 7 + (c0 (o + 7)).length)

/-! ## 1. Small facts -/

theorem sr2h2qcBp_seg_move {μ μ' : ℕ → ℤ} {a SC : ℕ} {l : List ℤ} (h : Seg μ a l)
    (hl : a + l.length ≤ SC) (hag : ∀ x < SC, μ' x = μ x) : Seg μ' a l :=
  sr2lakqep_seg_of h hl hag

theorem sr2h2qcBp_dig_move {μ μ' : ℕ → ℤ} {FR SC : ℕ} {l : List ℕ} (h : Sr2lcDigitsAt μ FR l)
    (hl : FR + l.length ≤ SC) (hag : ∀ x < SC, μ' x = μ x) : Sr2lcDigitsAt μ' FR l :=
  fun s hs => by rw [hag _ (by omega)]; exact h s hs

theorem sr2h2qcBp_lay_len (lay : Sr2lakLay) : (sr2lakqLay lay).length = 28 + 18 * lay.nB :=
  sr2lakrfl_lay_len lay

theorem sr2h2qcBp_rec_len (M n nP : ℕ) :
    (sr2h2qcBRec M n nP).length = 28 + 18 * (sr2hrdLay M n).nB + 5 := by
  simp [sr2h2qcBRec, sr2h2qcBp_lay_len, sr2h2qcBSc]

/-- The record facts read by the expression. -/
theorem sr2h2qcBp_mem {μ : ℕ → ℤ} {M n nP LAY : ℕ} (h : Seg μ LAY (sr2h2qcBRec M n nP)) :
    Sr2h2qcBpxMem μ LAY (sr2hrdLay M n).nB (sr2lagNInvS (sr2hrdLay M n) nP)
      (2 ^ (17 * (sr2hrdLay M n).mF)) (17 ^ (sr2hrdLay M n).dX) (sr2lakqIDen (sr2hrdLay M n))
      (sr2lakqXDen (sr2hrdLay M n)) := by
  have h1 := (seg_append.1 h).1
  have h2 := (seg_append.1 h).2
  rw [sr2h2qcBp_lay_len] at h2
  have hh := sr2lakqep_hdr h1 (i := 0) (by norm_num)
  rw [add_zero] at hh
  simp only [sr2lakqHdr, List.getD_cons_zero] at hh
  have g : ∀ i (hi : i < 5), μ (LAY + (28 + 18 * (sr2hrdLay M n).nB) + i) =
      ((sr2h2qcBSc M n nP).map fun x : ℕ => (x : ℤ))[i]'(by simp [sr2h2qcBSc]; omega) :=
    fun i hi => h2 i (by simp [sr2h2qcBSc]; omega)
  refine ⟨hh, ?_, ?_, ?_, ?_, ?_⟩
  · have := g 0 (by norm_num); simp [sr2h2qcBSc] at this; rw [← this]; ring_nf
  · have := g 1 (by norm_num); simpa [sr2h2qcBSc, add_assoc] using this
  · have := g 2 (by norm_num); simpa [sr2h2qcBSc, add_assoc] using this
  · have := g 3 (by norm_num); simp [sr2h2qcBSc] at this; rw [← this]; ring_nf
  · have := g 4 (by norm_num); simp [sr2h2qcBSc] at this; rw [← this]; ring_nf

theorem sr2h2qcBp_F_eq (M n : ℕ) {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (pre : List ℕ) :
    sr2h2qcBF M n inst π pre =
      sr2h2qcBpxF (sr2h2qcBValC M n inst π 0 pre) (sr2h2qcBValC M n inst π 0 [])
        (sr2h2qcBValC M n inst π 1 pre) (sr2h2qcBValC M n inst π 1 [])
        (sr2lakqiF (sr2hrdLay M n) pre) (sr2lakqxF (sr2hrdLay M n) pre)
        (sr2lagNInvS (sr2hrdLay M n) nP) (2 ^ (17 * (sr2hrdLay M n).mF))
        (17 ^ (sr2hrdLay M n).dX) (sr2lakqIDen (sr2hrdLay M n)) (sr2lakqXDen (sr2hrdLay M n)) := by
  funext i
  rcases i with _ | _ | _ | i <;> rfl

/-! ## 2. Code placement -/

theorem sr2h2qcBp_at {Prog : Program} {c0 c1 : ℕ → List Stmt} {e0 e1 o : ℕ}
    (h : sr2hbAt Prog o (sr2h2qcBpCode c0 c1 e0 e1 o)) :
    (∀ j (hj : j < 7), Prog[o + j]? =
      some ((sr2h2qcBpHead o (o + 7 + e0) (o + 7 + (c0 (o + 7)).length + e1))[j]'(by
        simpa [sr2h2qcBpHead] using hj))) ∧
    sr2hbAt Prog (o + 7) (c0 (o + 7)) ∧
    sr2hbAt Prog (o + 7 + (c0 (o + 7)).length) (c1 (o + 7 + (c0 (o + 7)).length)) := by
  have h1 := sr2h2qc_at_left h
  have h2 := sr2h2qc_at_right h
  have hH := sr2h2qc_at_left h1
  have h3 := sr2h2qc_at_right h1
  have e7 : (sr2h2qcBpHead o (o + 7 + e0) (o + 7 + (c0 (o + 7)).length + e1)).length = 7 := rfl
  rw [e7] at h3
  rw [List.length_append, e7, ← Nat.add_assoc] at h2
  exact ⟨fun j hj => hH j _, h3, h2⟩

/-! ## 3. The potential library -/

/-- The class-test libraries (the statement of `sr2h2qcB_cls`). -/
def Sr2h2qcBpCls : Prop := stub_pi% @sr2h2qcB_cls.stmt

/-- The `log`-coefficient of the PI and X times. -/
noncomputable def sr2h2qcBpA (M : ℕ) : ℕ :=
  sr2hrtDZb M + sr2hrtDXb M + (sr2hrtTy M).rho + (sr2hrtTy M).nF

theorem sr2h2qcBp_17le (M n : ℕ) :
    17 ^ (sr2hrdLay M n).dZ ≤ sr2lagNTb (sr2hrdLay M n) + 1 ∧
      17 ^ (sr2hrdLay M n).dX ≤ sr2lagNTb (sr2hrdLay M n) + 1 := by
  unfold sr2lagNTb
  have hS : 1 ≤ (sr2hrdLay M n).labS :=
    Nat.one_le_iff_ne_zero.2 (by unfold Sr2lakLay.labS; positivity)
  have hT : 1 ≤ (sr2hrdLay M n).labT :=
    Nat.one_le_iff_ne_zero.2 (by unfold Sr2lakLay.labT; positivity)
  have hX : 1 ≤ 17 ^ (sr2hrdLay M n).dX := Nat.one_le_pow _ _ (by norm_num)
  have hZ : 1 ≤ 17 ^ (sr2hrdLay M n).dZ := Nat.one_le_pow _ _ (by norm_num)
  have h4 : 1 ≤ (sr2hrdLay M n).labS * (sr2hrdLay M n).labT * (sr2hrdLay M n).labS *
      (sr2hrdLay M n).labT := Nat.one_le_iff_ne_zero.2 (by positivity)
  constructor
  · have := Nat.mul_le_mul h4 hX
    have := Nat.mul_le_mul this (le_refl (17 ^ (sr2hrdLay M n).dZ))
    nlinarith
  · have := Nat.mul_le_mul (Nat.mul_le_mul h4 (le_refl (17 ^ (sr2hrdLay M n).dX))) hZ
    nlinarith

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
# Hub planner core, stage B top: memory facts (`ModSr2Hub2PlanQCoreBTopLoc`)

Prefix `sr2h2qcbd`. Meets-free facts for the stage body:
* `sr2h2qcbd_csr_move`: a list CSR is transported to a memory that agrees below a bound `b`
  covering all its cells;
* `sr2h2qcbd_dig_loc`: the digit region `[RA, RB)` is stable (`Sr2h2qcLoc (Sr2h2qcDigAt φ RA)`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- **CSR transport** to a memory agreeing below `b`. -/
noncomputable def sr2h2qcbd_csr_move {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w}
    {μ : ℕ → ℤ} (csr : SrListCsr inst μ) (μ' : ℕ → ℤ) (b : ℕ)
    (h1 : csr.T_TAB + numI * numJ ≤ b) (h2 : csr.E_OFF + numR + 1 ≤ b)
    (h3 : csr.E_I + csr.eOff numR ≤ b) (h4 : csr.E_D + csr.eOff numR ≤ b)
    (h5 : csr.L_OFF + numR * numJ + 1 ≤ b) (h6 : csr.L_VAL + csr.lOff (numR * numJ) ≤ b)
    (hag : ∀ a < b, μ' a = μ a) : SrListCsr inst μ' :=
  { csr with
    hT := fun i j => by
      rw [hag _ (by have := Nat.mul_le_mul_right numJ (Nat.succ_le_of_lt i.isLt)
                    have := j.isLt; nlinarith)]
      exact csr.hT i j
    heOff_mem := fun v hv => by rw [hag _ (by omega)]; exact csr.heOff_mem v hv
    he_mem := fun p hp => by
      rw [hag _ (by omega), hag _ (by omega)]; exact csr.he_mem p hp
    hlOff_mem := fun idx hidx => by rw [hag _ (by omega)]; exact csr.hlOff_mem idx hidx
    hl_sorted := fun v j p₁ p₂ h1' h2' h3' => by
      have hv := v.isLt
      have hj := j.isLt
      have hb : (v.val * numJ + j.val + 1) ≤ numR * numJ := by nlinarith
      have hm := csr.lOff_mono_le (show v.val * numJ + j.val + 1 ≤ numR * numJ from hb) le_rfl
      rw [hag _ (by omega), hag _ (by omega)]
      exact csr.hl_sorted v j p₁ p₂ h1' h2' h3'
    hl_mem_iff := fun v j l => by
      have hv := v.isLt
      have hj := j.isLt
      have hb : (v.val * numJ + j.val + 1) ≤ numR * numJ := by nlinarith
      have hm := csr.lOff_mono_le (show v.val * numJ + j.val + 1 ≤ numR * numJ from hb) le_rfl
      rw [csr.hl_mem_iff v j l]
      constructor <;> rintro ⟨p, hp1, hp2, hp3⟩ <;> refine ⟨p, hp1, hp2, ?_⟩ <;>
        [rw [hag _ (by omega)]; rw [← hp3, hag _ (by omega)]] <;> first | exact hp3 | rfl }

/-- **The digit region is stable**: header `FR` at `RA`, digits at `FR`, all below `RB`. -/
theorem sr2h2qcbd_dig_loc {M : ℕ} {E : Sr2PlanEnv} {nPools : ℕ} {A : Sr2h2qcSub E nPools}
    (φ : Sr2h2qcDig M A) {μ : ℕ → ℤ} {RA FR RB : ℕ} (h0 : μ RA = (FR : ℤ))
    (hd : Sr2lcDigitsAt μ FR (sr2lcDigits φ)) (hRA : RA < RB)
    (hFR : FR + (sr2lcDigits φ).length ≤ RB) (hlo : RA < FR) :
    Sr2h2qcLoc (Sr2h2qcDigAt φ RA) μ RA RB := fun μ'' hag =>
  ⟨FR, by rw [hag RA le_rfl hRA]; exact h0, fun s hs => by
    rw [hag (FR + s) (by omega) (by omega)]; exact hd s hs⟩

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
# Hub planner core, stage B top: static memory (`ModSr2Hub2PlanQCoreBTopMem`)

Prefix `sr2h2qcbd`. From `Sr2PlanEnv.Ok`, `Sr2PlanCallPre` and the stage context:
* `sr2h2qcbd_static`: `TC + 32 ≤ BASE` and `μ = E.μ2` below `TC + 32`;
* `sr2h2qcbd_tc`: the context cells `TC+7 = n`, `TC+16 = L_OFF`;
* `sr2h2qcbd_csr`: the root CSR and `hLR` at any memory that agrees with `μ` below `LAY`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

variable {N0 K : ℕ} {planNeed : List ℕ → Need} {E : Sr2PlanEnv}

theorem sr2h2qcbd_tc_le (hOk : Sr2PlanEnv.Ok N0 K planNeed E) (hB : E.PLAN_SCR ≤ BASE) :
    E.ctx.TALLY_CTX + 32 ≤ BASE := by
  have h1 := hOk.hl1; have h2 := hOk.hl2; have h3 := hOk.hl3; have h4 := hOk.hl4
  have h5 := hOk.hl5; have h6 := hOk.hl6; have h7 := hOk.hl7
  omega

theorem sr2h2qcbd_static {nPools d POOL_IN BASE : ℕ} {p : ℕ → Fin nPools} {μ0 μ : ℕ → ℤ}
    (hOk : Sr2PlanEnv.Ok N0 K planNeed E) (hC : Sr2PlanCallPre E d nPools POOL_IN p μ0)
    (hB : E.PLAN_SCR ≤ BASE) (hbel : ∀ a < BASE, μ a = μ0 a) :
    ∀ a < E.ctx.TALLY_CTX + 32, μ a = E.μ2 a := fun a ha => by
  have := sr2h2qcbd_tc_le hOk hB
  rw [hbel a (by omega)]
  exact hC.2.2.2.1 a ((hOk.hstat a).2 ha)

theorem sr2h2qcbd_tc {μ : ℕ → ℤ} (hOk : Sr2PlanEnv.Ok N0 K planNeed E)
    (hs : ∀ a < E.ctx.TALLY_CTX + 32, μ a = E.μ2 a) :
    μ (E.ctx.TALLY_CTX + 7) = E.x.n ∧ μ (E.ctx.TALLY_CTX + 16) = E.csr.L_OFF := by
  have := hOk.hctx
  obtain ⟨-, -, -, -, -, -, -, h7, -, -, -, -, -, -, -, -, h16, -⟩ := this
  rw [hs _ (by omega), hs _ (by omega)]
  exact ⟨h7, h16⟩

theorem sr2h2qcbd_csr (hOk : Sr2PlanEnv.Ok N0 K planNeed E) (hn : 0 < E.x.n) (μ1 : ℕ → ℤ)
    (hag : ∀ a < E.ctx.TALLY_CTX, μ1 a = E.μ2 a) :
    ∃ csr : SrListCsr (rootInstOfListInst E.x E.w) μ1, csr.L_OFF = E.csr.L_OFF ∧
      csr.lOff (E.x.n * E.x.n) = E.csr.lOff (E.x.n * E.x.n) ∧
      ∀ p < csr.lOff (E.x.n * E.x.n),
        0 ≤ μ1 (csr.L_VAL + p) ∧ μ1 (csr.L_VAL + p) < ((2 ^ E.w : ℕ) : ℤ) := by
  have hL := hOk.hcsrLay
  have hq := hOk.hq
  have hcap : E.csr.eOff E.x.n ≤ E.x.n * E.x.n := by
    have := E.csr.eOff_le E.x.n le_rfl
    simpa [rootInstOfListInst, SrListInst.ofRoot] using this
  have hlo : E.csr.lOff (E.x.n * E.x.n) ≤ E.x.n * E.x.n * 2 ^ E.w := by
    have := sr_lOff_le_mul_pow E.csr hn (E.x.n * E.x.n) le_rfl
    simpa using this
  rw [hq] at hL
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := hL
  have hb : E.ctx.TALLY_CTX ≤ E.ctx.TALLY_CTX := le_rfl
  refine ⟨sr2h2qcbd_csr_move E.csr μ1 E.ctx.TALLY_CTX (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) hag, rfl, rfl, fun p hp => ?_⟩
  have hp' : p < E.csr.lOff (E.x.n * E.x.n) := hp
  show 0 ≤ μ1 (E.csr.L_VAL + p) ∧ μ1 (E.csr.L_VAL + p) < ((2 ^ E.w : ℕ) : ℤ)
  have := hOk.hLR p hp'
  rw [hag _ (by omega)]
  exact this

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
**`sr2lake4_rel_done : type_of% @sr2lake4_rel`**: the RAM half `sr2lake5l_goal`
(ModSr2LayAffineKindRamRelLC) at the entry judgement `sr2lake5_ent`.
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2lake4_rel_done : stub_pi% @sr2lake4_rel.stmt := by
  intro S L hk hL _ _ _ _ _
  exact ⟨0, fun n _ _ => sr2lake5l_goal hk hL n (sr2lake5_ent (sr2lake5lK L n))⟩

end APSPResearch.Modular.SharedRows

end
end

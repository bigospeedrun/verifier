module

public import Submission.M10
public import Submission.M119
public import Submission.M127
public import Submission.M129
public import Submission.M131
public import Submission.M133
public import Submission.M134
public import Submission.M136
public import Submission.M137
public import Submission.M139
public import Submission.M140
public import Submission.M142
public import Submission.M143
public import Submission.M144
public import Submission.M147
public import Submission.M160
public import Submission.M165
public import Submission.M166
public import Submission.M167
public import Submission.M168
public import Submission.M171
public meta import Submission.M3
public import Submission.M72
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
# Shared-rows 2.8532298: projected visible kind RAM, the machine run of the param block
(`ModSr2LayVisKindProjRamPbRun`)

Prefix `sr2lvkprv`. The values and the safety of the run of `sr2lvkprqRest` (ModSr2LayVisKindProjRamPb)
from the block `sr2lvkprvG A` (linear-form cells `A x`, all others `0`), for abstract machine
constants `Sr2lvkprvC` (`nb, K, B, cap, tab, cx`), phase by phase.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-! ## 1. Steps at `PB = 0` -/

section
variable (g : ℕ → ℤ) (o a b c : ℕ)
theorem sr2lvkprv_s_cst : sr2lkriStep 0 (.cst o c) g o = c := by
  simp [sr2lkriStep, Sr2lkriIns.o, Sr2lkriIns.val, sr2lkriG]
theorem sr2lvkprv_s_add : sr2lkriStep 0 (.add o a b) g o = g a + g b := by
  simp [sr2lkriStep, Sr2lkriIns.o, Sr2lkriIns.val, sr2lkriG]
theorem sr2lvkprv_s_addc : sr2lkriStep 0 (.addc o a c) g o = g a + c := by
  simp [sr2lkriStep, Sr2lkriIns.o, Sr2lkriIns.val, sr2lkriG]
theorem sr2lvkprv_s_mul : sr2lkriStep 0 (.mul o a b) g o = g a * g b := by
  simp [sr2lkriStep, Sr2lkriIns.o, Sr2lkriIns.val, sr2lkriG]
theorem sr2lvkprv_s_mulc : sr2lkriStep 0 (.mulc o a c) g o = g a * c := by
  simp [sr2lkriStep, Sr2lkriIns.o, Sr2lkriIns.val, sr2lkriG]
theorem sr2lvkprv_s_minc : sr2lkriStep 0 (.minc o a c) g o = min (g a) c := by
  simp [sr2lkriStep, Sr2lkriIns.o, Sr2lkriIns.val, sr2lkriG]
theorem sr2lvkprv_s_div : sr2lkriStep 0 (.div o a b) g o = (((g a).toNat / (g b).toNat : ℕ) : ℤ) := by
  simp [sr2lkriStep, Sr2lkriIns.o, Sr2lkriIns.val, sr2lkriG]
theorem sr2lvkprv_s_cdiv : sr2lkriStep 0 (.cdiv o a b) g o =
    ((((g a).toNat + (g b).toNat - 1) / (g b).toNat : ℕ) : ℤ) := by
  simp [sr2lkriStep, Sr2lkriIns.o, Sr2lkriIns.val, sr2lkriG]
theorem sr2lvkprv_s_pow2 : sr2lkriStep 0 (.pow2 o a) g o = ((2 ^ (g a).toNat : ℕ) : ℤ) := by
  simp [sr2lkriStep, Sr2lkriIns.o, Sr2lkriIns.val, sr2lkriG]
theorem sr2lvkprv_s_log2 : sr2lkriStep 0 (.log2 o a) g o = ((Nat.log2 (g a).toNat : ℕ) : ℤ) := by
  simp [sr2lkriStep, Sr2lkriIns.o, Sr2lkriIns.val, sr2lkriG]
theorem sr2lvkprv_s_tab (l : List ℕ) :
    sr2lkriStep 0 (.tab o a l) g o = ((l.getD (g a).toNat 0 : ℕ) : ℤ) := by
  simp [sr2lkriStep, Sr2lkriIns.o, Sr2lkriIns.val, sr2lkriG]
end

theorem sr2lvkprv_step_ne {i : Sr2lkriIns} {x : ℕ} (h : x ≠ i.o) (g : ℕ → ℤ) :
    sr2lkriStep 0 i g x = g x := by
  simp [sr2lkriStep, Function.update_of_ne h]

/-- Lazy evaluation of a straight-line run (and its safety) at a cell. -/
macro "sr2lvkprv_ev" : tactic => `(tactic|
  simp (disch := (simp only [Sr2lkriIns.o, sr2lvkprqO, sr2lvkprpOffG]; try omega)) only [sr2lkriRun,
    sr2lkriOkL, Sr2lkriIns.Ok, sr2lkriG_zero, sr2lkriG, Nat.zero_add, sr2lvkprv_step_ne, sr2lvkprv_s_cst, sr2lvkprv_s_add,
    sr2lvkprv_s_addc, sr2lvkprv_s_mul, sr2lvkprv_s_mulc, sr2lvkprv_s_minc, sr2lvkprv_s_div,
    sr2lvkprv_s_cdiv, sr2lvkprv_s_pow2, sr2lvkprv_s_log2, sr2lvkprv_s_tab])

theorem sr2lvkprv_flat_succ {α : Type} (f : ℕ → List α) (j : ℕ) :
    (List.range (j + 1)).flatMap f = (List.range j).flatMap f ++ f j := by
  simp [List.range_succ, List.flatMap_append]

/-! ## 2. The abstract machine -/

/-- The machine constants. -/
structure Sr2lvkprvC where
  nb : ℕ
  K : ℕ
  B : ℕ
  cap : ℕ
  tab : List ℕ
  cx : ℕ → ℕ → ℕ

/-- The block after the zero phase: linear-form cells `A x`, all others `0`. -/
def sr2lvkprvG (A : ℕ → ℕ) (x : ℕ) : ℤ := if sr2lvkprqLF x = true then (A x : ℤ) else 0

namespace Sr2lvkprvC


/-- The program after the zero phase. -/
def rest (c : Sr2lvkprvC) : List Sr2lkriIns :=
  (List.range c.nb).flatMap sr2lvkprqP1 ++ sr2lvkprqP2 c.K ++
    (List.range c.nb).flatMap (sr2lvkprqP3 c.B c.cx) ++ sr2lvkprqP4 c.cap c.tab

def sF (c : Sr2lvkprvC) (A : ℕ → ℕ) (j : ℕ) : ℕ := ∑ i ∈ range j, (A (sr2lvkprpOffG i 0) + A (sr2lvkprpOffG i 1))
def sFF (c : Sr2lvkprvC) (A : ℕ → ℕ) (j : ℕ) : ℕ := ∑ i ∈ range j, A (sr2lvkprpOffG i 1)
def sO (c : Sr2lvkprvC) (A : ℕ → ℕ) (j : ℕ) : ℕ := ∑ i ∈ range j, (A (sr2lvkprpOffG i 2) + A (sr2lvkprpOffG i 3))
def sOO (c : Sr2lvkprvC) (A : ℕ → ℕ) (j : ℕ) : ℕ := ∑ i ∈ range j, A (sr2lvkprpOffG i 3)
def sN (c : Sr2lvkprvC) (A : ℕ → ℕ) (j : ℕ) : ℕ := ∑ i ∈ range j, A (sr2lvkprpOffG i 6)
def t (c : Sr2lvkprvC) (A : ℕ → ℕ) : ℕ := c.sN A c.nb / c.K
def kk (c : Sr2lvkprvC) (A : ℕ → ℕ) (i : ℕ) : ℕ := (A (sr2lvkprpOffG i 6) + c.t A - 1) / c.t A
def pre (c : Sr2lvkprvC) (A : ℕ → ℕ) (x j : ℕ) : ℕ := ∑ i ∈ range j, c.kk A i * c.cx x i
def key (c : Sr2lvkprvC) (A : ℕ → ℕ) (j : ℕ) : ℕ := ∑ i ∈ range j, c.kk A i * (c.B + 1) ^ i
def bt (c : Sr2lvkprvC) (A : ℕ → ℕ) : ℕ := c.sF A c.nb + c.sO A c.nb + c.t A * c.pre A 3 c.nb

end Sr2lvkprvC

/-! ## 3. Phase P1 -/

/-- The state after the P1 groups `< j`. -/
structure Sr2lvkprvP1 (c : Sr2lvkprvC) (A : ℕ → ℕ) (g : ℕ → ℤ) (j : ℕ) : Prop where
  c5 : g 5 = c.sF A j
  c6 : g 6 = c.sFF A j
  c7 : g 7 = c.sO A j
  c8 : g 8 = c.sOO A j
  c22 : g 22 = c.sN A j
  offF : ∀ i < j, g (sr2lvkprpOffG i 4) = c.sF A i
  offO : ∀ i < j, g (sr2lvkprpOffG i 5) = c.sO A i
  keep : ∀ x, x ≠ 5 → x ≠ 6 → x ≠ 7 → x ≠ 8 → x ≠ 22 →
    (∀ i < j, x ≠ sr2lvkprpOffG i 4 ∧ x ≠ sr2lvkprpOffG i 5) → g x = sr2lvkprvG A x

theorem sr2lvkprv_G_grp (A : ℕ → ℕ) {i r : ℕ} (hr : r < 4 ∨ r = 6) :
    sr2lvkprvG A (sr2lvkprpOffG i r) = A (sr2lvkprpOffG i r) := by
  unfold sr2lvkprvG
  rw [if_pos]
  unfold sr2lvkprqLF
  rw [decide_eq_true_iff]
  unfold sr2lvkprpOffG
  omega

theorem sr2lvkprv_G_zero (A : ℕ → ℕ) {x : ℕ} (h : sr2lvkprqLF x = false) : sr2lvkprvG A x = 0 := by
  simp [sr2lvkprvG, h]

theorem sr2lvkprv_sum_le {f : ℕ → ℕ} {i j : ℕ} (h : i ≤ j) :
    ∑ x ∈ range i, f x ≤ ∑ x ∈ range j, f x :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

set_option maxHeartbeats 2000000 in
/-- One P1 group, with its safety. -/
theorem sr2lvkprv_P1_step (c : Sr2lvkprvC) (A : ℕ → ℕ) {Wd : ℤ} {j : ℕ} (hj : j < c.nb)
    {g : ℕ → ℤ} (h : Sr2lvkprvP1 c A g j)
    (hW : ((c.sF A c.nb + c.sO A c.nb + c.sN A c.nb : ℕ) : ℤ) ≤ Wd) :
    Sr2lvkprvP1 c A (sr2lkriRun 0 (sr2lvkprqP1 j) g) (j + 1) ∧
      sr2lkriOkL Wd 0 (sr2lvkprqP1 j) g := by
  have hb : ∀ r, r < 4 ∨ r = 6 → g (sr2lvkprpOffG j r) = A (sr2lvkprpOffG j r) := fun r hr => by
    rw [h.keep _ (by unfold sr2lvkprpOffG; omega) (by unfold sr2lvkprpOffG; omega)
      (by unfold sr2lvkprpOffG; omega) (by unfold sr2lvkprpOffG; omega)
      (by unfold sr2lvkprpOffG; omega)
      (fun i hi => ⟨by unfold sr2lvkprpOffG; omega, by unfold sr2lvkprpOffG; omega⟩)]
    exact sr2lvkprv_G_grp A hr
  have b0 := hb 0 (by omega); have b1 := hb 1 (by omega); have b2 := hb 2 (by omega)
  have b3 := hb 3 (by omega); have b6 := hb 6 (by omega)
  have eF : c.sF A (j + 1) = c.sF A j + (A (sr2lvkprpOffG j 0) + A (sr2lvkprpOffG j 1)) :=
    sum_range_succ _ _
  have eFF : c.sFF A (j + 1) = c.sFF A j + A (sr2lvkprpOffG j 1) := sum_range_succ _ _
  have eO : c.sO A (j + 1) = c.sO A j + (A (sr2lvkprpOffG j 2) + A (sr2lvkprpOffG j 3)) :=
    sum_range_succ _ _
  have eOO : c.sOO A (j + 1) = c.sOO A j + A (sr2lvkprpOffG j 3) := sum_range_succ _ _
  have eN : c.sN A (j + 1) = c.sN A j + A (sr2lvkprpOffG j 6) := sum_range_succ _ _
  have lF : c.sF A (j + 1) ≤ c.sF A c.nb := sr2lvkprv_sum_le (by omega)
  have lO : c.sO A (j + 1) ≤ c.sO A c.nb := sr2lvkprv_sum_le (by omega)
  have lN : c.sN A (j + 1) ≤ c.sN A c.nb := sr2lvkprv_sum_le (by omega)
  have lFF : c.sFF A (j + 1) ≤ c.sF A (j + 1) := by
    unfold Sr2lvkprvC.sFF Sr2lvkprvC.sF
    exact Finset.sum_le_sum fun i _ => by omega
  have lOO : c.sOO A (j + 1) ≤ c.sO A (j + 1) := by
    unfold Sr2lvkprvC.sOO Sr2lvkprvC.sO
    exact Finset.sum_le_sum fun i _ => by omega
  have hW0 : (0 : ℤ) ≤ Wd := le_trans (by positivity) hW
  push_cast at hW
  simp only [sr2lvkprqP1]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · sr2lvkprv_ev; rw [h.c5, b0, b1, eF]; push_cast; ring
  · sr2lvkprv_ev; rw [h.c6, b1, eFF]; push_cast; ring
  · sr2lvkprv_ev; rw [h.c7, b2, b3, eO]; push_cast; ring
  · sr2lvkprv_ev; rw [h.c8, b3, eOO]; push_cast; ring
  · sr2lvkprv_ev; rw [h.c22, b6, eN]; push_cast; ring
  · intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · sr2lvkprv_ev; exact h.offF i hi
    · sr2lvkprv_ev; rw [h.c5]; ring
  · intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · sr2lvkprv_ev; exact h.offO i hi
    · sr2lvkprv_ev; rw [h.c7]; ring
  · intro x h1 h2 h3 h4 h5 hx
    obtain ⟨hx4, hx5⟩ := hx j (by omega)
    simp only [sr2lvkprpOffG] at hx4 hx5
    sr2lvkprv_ev
    exact h.keep x h1 h2 h3 h4 h5 fun i hi => hx i (by omega)
  · sr2lvkprv_ev
    simp only [Sr2lkriIns.Ok, h.c5, h.c6, h.c7, h.c8, h.c22, b0, b1, b2, b3, b6]
    refine ⟨⟨by simpa using hW0, ?_⟩, ?_, ?_, ?_, ⟨by simpa using hW0, ?_⟩, ?_, ?_, ?_, ?_, trivial⟩ <;>
      rw [abs_le] <;> constructor <;> push_cast <;> omega

/-- **The P1 phase.** -/
theorem sr2lvkprv_P1 (c : Sr2lvkprvC) (A : ℕ → ℕ) {Wd : ℤ}
    (hW : ((c.sF A c.nb + c.sO A c.nb + c.sN A c.nb : ℕ) : ℤ) ≤ Wd) :
    ∀ j ≤ c.nb, Sr2lvkprvP1 c A (sr2lkriRun 0 ((List.range j).flatMap sr2lvkprqP1) (sr2lvkprvG A)) j ∧
      sr2lkriOkL Wd 0 ((List.range j).flatMap sr2lvkprqP1) (sr2lvkprvG A)
  | 0, _ => by
    have z : ∀ x, sr2lvkprqLF x = false → sr2lvkprvG A x = 0 := fun x hx => sr2lvkprv_G_zero A hx
    simp only [List.range_zero, List.flatMap_nil]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, fun i hi => absurd hi (by omega),
      fun i hi => absurd hi (by omega), fun _ _ _ _ _ _ _ => rfl⟩, trivial⟩ <;>
      simp [sr2lkriRun, Sr2lvkprvC.sF, Sr2lvkprvC.sFF, Sr2lvkprvC.sO, Sr2lvkprvC.sOO,
        Sr2lvkprvC.sN, sr2lvkprvG, sr2lvkprqLF]
  | j + 1, hj => by
    obtain ⟨h1, h2⟩ := sr2lvkprv_P1 c A hW j (by omega)
    have := sr2lvkprv_P1_step c A (by omega) h1 hW
    rw [sr2lvkprv_flat_succ, sr2lkriRun_append, sr2lkriOkL_append]
    exact ⟨this.1, h2, this.2⟩

/-! ## 4. Phase P2 -/

set_option maxHeartbeats 400000 in
/-- **The P2 phase**: `K` at `26`, `t` at `12`. -/
theorem sr2lvkprv_P2 (c : Sr2lvkprvC) (A : ℕ → ℕ) {Wd : ℤ} (hK : 1 ≤ c.K) {g : ℕ → ℤ}
    (h : Sr2lvkprvP1 c A g c.nb) (hW : ((c.sN A c.nb + c.K + 1 : ℕ) : ℤ) ≤ Wd) :
    (sr2lkriRun 0 (sr2lvkprqP2 c.K) g 26 = c.K ∧ sr2lkriRun 0 (sr2lvkprqP2 c.K) g 12 = c.t A ∧
      ∀ y, y ≠ 26 → y ≠ 12 → sr2lkriRun 0 (sr2lvkprqP2 c.K) g y = g y) ∧
      sr2lkriOkL Wd 0 (sr2lvkprqP2 c.K) g := by
  simp only [sr2lvkprqP2]
  push_cast at hW
  refine ⟨⟨?_, ?_, fun y h1 h2 => ?_⟩, ?_⟩
  · sr2lvkprv_ev
  · sr2lvkprv_ev; rw [h.c22]; simp [Sr2lvkprvC.t]
  · sr2lvkprv_ev
  · sr2lvkprv_ev
    simp only [h.c22]
    repeat' apply And.intro
    all_goals first | trivial | positivity | omega | (push_cast; omega)

/-! ## 5. Phase P3 -/

/-- The state after the P3 groups `< j` (from the state `g2` after P2). -/
structure Sr2lvkprvP3 (c : Sr2lvkprvC) (A : ℕ → ℕ) (g2 g : ℕ → ℤ) (j : ℕ) : Prop where
  c12 : g 12 = c.t A
  pre : ∀ x < 4, g (18 + x) = c.pre A x j
  key : g 27 = c.key A j
  kk : ∀ i < j, g (sr2lvkprpOffG i 7) = c.kk A i
  preG : ∀ i < j, ∀ x < 4, g (sr2lvkprpOffG i (8 + x)) = c.pre A x i
  keep : ∀ y, y ≠ 18 → y ≠ 19 → y ≠ 20 → y ≠ 21 → y ≠ 27 → y ≠ 29 →
    (∀ i < j, ∀ r, 7 ≤ r → r < 12 → y ≠ sr2lvkprpOffG i r) → g y = g2 y

/-- The bound of the P3 phase. -/
def Sr2lvkprvC.w3 (c : Sr2lvkprvC) (A : ℕ → ℕ) : ℕ :=
  3 * c.sN A c.nb + 1 + c.pre A 0 c.nb + c.pre A 1 c.nb + c.pre A 2 c.nb + c.pre A 3 c.nb +
    c.key A c.nb + (c.B + 1) ^ c.nb

theorem sr2lvkprv_t_le (c : Sr2lvkprvC) (A : ℕ → ℕ) : c.t A ≤ c.sN A c.nb := Nat.div_le_self _ _

theorem sr2lvkprv_term_le {f : ℕ → ℕ} {j n : ℕ} (hj : j < n) : f j ≤ ∑ i ∈ range n, f i :=
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hj)

set_option maxHeartbeats 4000000 in
/-- One P3 group, with its safety. -/
theorem sr2lvkprv_P3_step (c : Sr2lvkprvC) (A : ℕ → ℕ) {Wd : ℤ} {j : ℕ} (hj : j < c.nb)
    {g2 g : ℕ → ℤ} (h : Sr2lvkprvP3 c A g2 g j)
    (h6 : g2 (sr2lvkprpOffG j 6) = A (sr2lvkprpOffG j 6))
    (hW : ((c.w3 A : ℕ) : ℤ) ≤ Wd) (hcx : ∀ x < 4, (c.cx x j : ℤ) ≤ Wd) :
    Sr2lvkprvP3 c A g2 (sr2lkriRun 0 (sr2lvkprqP3 c.B c.cx j) g) (j + 1) ∧
      sr2lkriOkL Wd 0 (sr2lvkprqP3 c.B c.cx j) g := by
  have b6 : g (sr2lvkprpOffG j 6) = A (sr2lvkprpOffG j 6) := by
    rw [h.keep _ (by unfold sr2lvkprpOffG; omega) (by unfold sr2lvkprpOffG; omega)
      (by unfold sr2lvkprpOffG; omega) (by unfold sr2lvkprpOffG; omega)
      (by unfold sr2lvkprpOffG; omega) (by unfold sr2lvkprpOffG; omega)
      (fun i hi r _ _ => by unfold sr2lvkprpOffG; omega), h6]
  have p0 := h.pre 0 (by omega); have p1 := h.pre 1 (by omega)
  have p2 := h.pre 2 (by omega); have p3 := h.pre 3 (by omega)
  simp only [Nat.add_zero] at p0
  simp only [Nat.reduceAdd] at p1 p2 p3
  have ePre : ∀ x, c.pre A x (j + 1) = c.pre A x j + c.kk A j * c.cx x j := fun x =>
    sum_range_succ _ _
  have eKey : c.key A (j + 1) = c.key A j + c.kk A j * (c.B + 1) ^ j := sum_range_succ _ _
  have lPre : ∀ x, c.pre A x (j + 1) ≤ c.pre A x c.nb := fun x => sr2lvkprv_sum_le (by omega)
  have lKey : c.key A (j + 1) ≤ c.key A c.nb := sr2lvkprv_sum_le (by omega)
  have lB : (c.B + 1) ^ j ≤ (c.B + 1) ^ c.nb := Nat.pow_le_pow_right (by omega) hj.le
  have lA : A (sr2lvkprpOffG j 6) ≤ c.sN A c.nb := sr2lvkprv_term_le (f := fun i => A (sr2lvkprpOffG i 6)) hj
  have lt := sr2lvkprv_t_le c A
  have ekk : ((A (sr2lvkprpOffG j 6) + c.t A - 1) / c.t A : ℕ) = c.kk A j := rfl
  have hW0 : (0 : ℤ) ≤ Wd := le_trans (by positivity) hW
  have l0 := lPre 0; have l1 := lPre 1; have l2 := lPre 2; have l3 := lPre 3
  rw [ePre] at l0 l1 l2 l3
  rw [eKey] at lKey
  have hc0 := hcx 0 (by omega); have hc1 := hcx 1 (by omega)
  have hc2 := hcx 2 (by omega); have hc3 := hcx 3 (by omega)
  simp only [sr2lvkprqP3]
  refine ⟨⟨?_, fun x hx => ?_, ?_, fun i hi => ?_, fun i hi x hx => ?_, fun y h1 h2 h3 h4 h5 h6 hy => ?_⟩, ?_⟩
  · sr2lvkprv_ev; exact h.c12
  · interval_cases x <;> sr2lvkprv_ev <;> simp only [Nat.add_zero, Nat.reduceAdd, p0, p1, p2, p3,
      h.c12, b6, Int.toNat_natCast, ekk, ePre] <;> push_cast <;> ring
  · sr2lvkprv_ev
    simp only [h.key, h.c12, b6, Int.toNat_natCast, ekk, eKey]; push_cast; ring
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · sr2lvkprv_ev; exact h.kk i hi
    · sr2lvkprv_ev; simp only [h.c12, b6, Int.toNat_natCast, ekk]
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · have : sr2lvkprpOffG i (8 + x) = 32 + 16 * i + (8 + x) := rfl
      sr2lvkprv_ev; exact h.preG i hi x hx
    · interval_cases x <;> sr2lvkprv_ev <;> simp [p0, p1, p2, p3]
  · have hy' := hy j (by omega)
    have h7 := hy' 7 (by omega) (by omega); have h8 := hy' 8 (by omega) (by omega)
    have h9 := hy' 9 (by omega) (by omega); have h10 := hy' 10 (by omega) (by omega)
    have h11 := hy' 11 (by omega) (by omega)
    simp only [sr2lvkprpOffG] at h7 h8 h9 h10 h11
    sr2lvkprv_ev
    exact h.keep y h1 h2 h3 h4 h5 h6 fun i hi r hr1 hr2 => hy i (by omega) r hr1 hr2
  · sr2lvkprv_ev
    simp only [h.key, h.c12, b6, p0, p1, p2, p3, Int.toNat_natCast, ekk]
    have cw : ∀ q : ℕ, q ≤ c.w3 A → (q : ℤ) ≤ Wd := fun q hq => le_trans (by exact_mod_cast hq) hW
    have F0 := cw (c.pre A 0 j + c.kk A j * c.cx 0 j) (by unfold Sr2lvkprvC.w3; omega)
    have F1 := cw (c.pre A 1 j + c.kk A j * c.cx 1 j) (by unfold Sr2lvkprvC.w3; omega)
    have F2 := cw (c.pre A 2 j + c.kk A j * c.cx 2 j) (by unfold Sr2lvkprvC.w3; omega)
    have F3 := cw (c.pre A 3 j + c.kk A j * c.cx 3 j) (by unfold Sr2lvkprvC.w3; omega)
    have FK := cw (c.key A j + c.kk A j * (c.B + 1) ^ j) (by unfold Sr2lvkprvC.w3; omega)
    have FB := cw ((c.B + 1) ^ j) (by unfold Sr2lvkprvC.w3; omega)
    have FA := cw (A (sr2lvkprpOffG j 6) + 2 * c.t A + 1) (by unfold Sr2lvkprvC.w3; omega)
    push_cast at F0 F1 F2 F3 FK FB FA
    have n0 := Int.natCast_nonneg (c.kk A j * c.cx 0 j)
    have n1 := Int.natCast_nonneg (c.kk A j * c.cx 1 j)
    have n2 := Int.natCast_nonneg (c.kk A j * c.cx 2 j)
    have n3 := Int.natCast_nonneg (c.kk A j * c.cx 3 j)
    have nK := Int.natCast_nonneg (c.kk A j * (c.B + 1) ^ j)
    push_cast at n0 n1 n2 n3 nK
    have m0 := Int.natCast_nonneg (c.pre A 0 j); have m1 := Int.natCast_nonneg (c.pre A 1 j)
    have m2 := Int.natCast_nonneg (c.pre A 2 j); have m3 := Int.natCast_nonneg (c.pre A 3 j)
    have mK := Int.natCast_nonneg (c.key A j)
    repeat' apply And.intro
    all_goals first | trivial | positivity | (rw [abs_le]; constructor <;> push_cast <;> linarith) | (push_cast; linarith)

/-- **The P3 phase.** -/
theorem sr2lvkprv_P3 (c : Sr2lvkprvC) (A : ℕ → ℕ) {Wd : ℤ} {g2 : ℕ → ℤ}
    (h12 : g2 12 = c.t A) (h18 : ∀ x < 4, g2 (18 + x) = 0) (h27 : g2 27 = 0)
    (h6 : ∀ j < c.nb, g2 (sr2lvkprpOffG j 6) = A (sr2lvkprpOffG j 6))
    (hW : ((c.w3 A : ℕ) : ℤ) ≤ Wd) (hcx : ∀ x < 4, ∀ j < c.nb, (c.cx x j : ℤ) ≤ Wd) :
    ∀ j ≤ c.nb, Sr2lvkprvP3 c A g2
        (sr2lkriRun 0 ((List.range j).flatMap (sr2lvkprqP3 c.B c.cx)) g2) j ∧
      sr2lkriOkL Wd 0 ((List.range j).flatMap (sr2lvkprqP3 c.B c.cx)) g2
  | 0, _ => by
    simp only [List.range_zero, List.flatMap_nil]
    refine ⟨⟨h12, fun x hx => ?_, ?_, fun i hi => absurd hi (by omega),
      fun i hi => absurd hi (by omega), fun _ _ _ _ _ _ _ _ => rfl⟩, trivial⟩
    · rw [sr2lkriRun, h18 x hx]; simp [Sr2lvkprvC.pre]
    · rw [sr2lkriRun, h27]; simp [Sr2lvkprvC.key]
  | j + 1, hj => by
    obtain ⟨h1, h2⟩ := sr2lvkprv_P3 c A h12 h18 h27 h6 hW hcx j (by omega)
    have := sr2lvkprv_P3_step c A (by omega) h1 (h6 j (by omega)) hW
      (fun x hx => hcx x hx j (by omega))
    rw [sr2lvkprv_flat_succ, sr2lkriRun_append, sr2lkriOkL_append]
    exact ⟨this.1, h2, this.2⟩

/-! ## 6. The state before P4 -/

/-- The facts the phase P4 and the final block need about the state after P3. -/
structure Sr2lvkprvS3 (c : Sr2lvkprvC) (A : ℕ → ℕ) (g : ℕ → ℤ) : Prop where
  lf : ∀ x, x = 3 ∨ x = 14 ∨ x = 16 ∨ x = 17 ∨ x = 23 ∨ x = 24 ∨ x = 25 → g x = A x
  c5 : g 5 = c.sF A c.nb
  c6 : g 6 = c.sFF A c.nb
  c7 : g 7 = c.sO A c.nb
  c8 : g 8 = c.sOO A c.nb
  c12 : g 12 = c.t A
  pre : ∀ x < 4, g (18 + x) = c.pre A x c.nb
  c22 : g 22 = c.sN A c.nb
  c27 : g 27 = c.key A c.nb
  c30 : g 30 = 0
  c31 : g 31 = 0
  grp : ∀ i < c.nb, ∀ r < 16, g (sr2lvkprpOffG i r) =
    (([(A (sr2lvkprpOffG i 0) : ℤ), (A (sr2lvkprpOffG i 1) : ℤ), (A (sr2lvkprpOffG i 2) : ℤ),
      (A (sr2lvkprpOffG i 3) : ℤ), (c.sF A i : ℤ), (c.sO A i : ℤ), (A (sr2lvkprpOffG i 6) : ℤ),
      (c.kk A i : ℤ), (c.pre A 0 i : ℤ), (c.pre A 1 i : ℤ), (c.pre A 2 i : ℤ),
      (c.pre A 3 i : ℤ)] : List ℤ).getD r 0)

/-- The bound of the phases P1 – P3. -/
def Sr2lvkprvC.w13 (c : Sr2lvkprvC) (A : ℕ → ℕ) : ℕ :=
  c.sF A c.nb + c.sO A c.nb + c.w3 A + c.K

theorem sr2lvkprv_LF_iff (x : ℕ) : sr2lvkprqLF x = true ↔ (x = 3 ∨ x = 14 ∨ x = 16 ∨ x = 17 ∨
    x = 23 ∨ x = 24 ∨ x = 25 ∨ (32 ≤ x ∧ ((x - 32) % 16 < 4 ∨ (x - 32) % 16 = 6))) := by
  unfold sr2lvkprqLF; exact decide_eq_true_iff

set_option maxHeartbeats 4000000 in
/-- **Phases P1 – P3**: their safety and the state before P4. -/
theorem sr2lvkprv_S3 (c : Sr2lvkprvC) (A : ℕ → ℕ) {Wd : ℤ} (hK : 1 ≤ c.K)
    (hW : ((c.w13 A : ℕ) : ℤ) ≤ Wd) (hcx : ∀ x < 4, ∀ j < c.nb, (c.cx x j : ℤ) ≤ Wd) :
    sr2lkriOkL Wd 0 ((List.range c.nb).flatMap sr2lvkprqP1 ++ sr2lvkprqP2 c.K ++
        (List.range c.nb).flatMap (sr2lvkprqP3 c.B c.cx)) (sr2lvkprvG A) ∧
      Sr2lvkprvS3 c A (sr2lkriRun 0 ((List.range c.nb).flatMap sr2lvkprqP1 ++ sr2lvkprqP2 c.K ++
        (List.range c.nb).flatMap (sr2lvkprqP3 c.B c.cx)) (sr2lvkprvG A)) := by
  have cw : ∀ q : ℕ, q ≤ c.w13 A → (q : ℤ) ≤ Wd := fun q hq => le_trans (by exact_mod_cast hq) hW
  have z : ∀ x, sr2lvkprqLF x = false → sr2lvkprvG A x = 0 := fun x hx => sr2lvkprv_G_zero A hx
  have zf : ∀ x, ¬ (x = 3 ∨ x = 14 ∨ x = 16 ∨ x = 17 ∨ x = 23 ∨ x = 24 ∨ x = 25 ∨
      (32 ≤ x ∧ ((x - 32) % 16 < 4 ∨ (x - 32) % 16 = 6))) → sr2lvkprvG A x = 0 := fun x hx =>
    z x (by cases h : sr2lvkprqLF x; rfl; exact absurd ((sr2lvkprv_LF_iff x).mp h) hx)
  have lfv : ∀ x, x = 3 ∨ x = 14 ∨ x = 16 ∨ x = 17 ∨ x = 23 ∨ x = 24 ∨ x = 25 →
      sr2lvkprvG A x = A x := fun x hx => by
    unfold sr2lvkprvG; rw [if_pos ((sr2lvkprv_LF_iff x).mpr (by omega))]
  obtain ⟨h1, o1⟩ := sr2lvkprv_P1 c A (Wd := Wd) (cw _ (by unfold Sr2lvkprvC.w13 Sr2lvkprvC.w3; omega)) c.nb le_rfl
  set g1 := sr2lkriRun 0 ((List.range c.nb).flatMap sr2lvkprqP1) (sr2lvkprvG A) with hg1
  obtain ⟨⟨e26, e12, ekeep⟩, o2⟩ := sr2lvkprv_P2 c A hK h1
    (cw _ (by unfold Sr2lvkprvC.w13 Sr2lvkprvC.w3; omega))
  set g2 := sr2lkriRun 0 (sr2lvkprqP2 c.K) g1 with hg2
  -- `g2` on cells untouched by P1, P2
  have k2 : ∀ y, y ≠ 5 → y ≠ 6 → y ≠ 7 → y ≠ 8 → y ≠ 22 → y ≠ 26 → y ≠ 12 → y < 32 →
      g2 y = sr2lvkprvG A y := fun y a1 a2 a3 a4 a5 a6 a7 a8 => by
    rw [ekeep y a6 a7, h1.keep y a1 a2 a3 a4 a5 fun i _ => ⟨by unfold sr2lvkprpOffG; omega,
      by unfold sr2lvkprpOffG; omega⟩]
  have k2g : ∀ i < c.nb, ∀ r, r ≠ 4 → r ≠ 5 → r < 16 →
      g2 (sr2lvkprpOffG i r) = sr2lvkprvG A (sr2lvkprpOffG i r) := fun i hi r a1 a2 a3 => by
    rw [ekeep _ (by unfold sr2lvkprpOffG; omega) (by unfold sr2lvkprpOffG; omega),
      h1.keep _ (by unfold sr2lvkprpOffG; omega) (by unfold sr2lvkprpOffG; omega)
        (by unfold sr2lvkprpOffG; omega) (by unfold sr2lvkprpOffG; omega)
        (by unfold sr2lvkprpOffG; omega) fun i' _ => ⟨by unfold sr2lvkprpOffG; omega,
          by unfold sr2lvkprpOffG; omega⟩]
  have hW3 : ((c.w3 A : ℕ) : ℤ) ≤ Wd := cw _ (by unfold Sr2lvkprvC.w13; omega)
  obtain ⟨h3, o3⟩ := sr2lvkprv_P3 c A (g2 := g2) e12
    (fun x hx => by rw [k2 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega), zf _ (by omega)])
    (by rw [k2 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega), zf _ (by omega)])
    (fun j hj => by rw [k2g j hj 6 (by omega) (by omega) (by omega)]; exact sr2lvkprv_G_grp A (by omega))
    hW3 hcx c.nb le_rfl
  refine ⟨?_, ?_⟩
  · rw [sr2lkriOkL_append, sr2lkriOkL_append]
    exact ⟨⟨o1, o2⟩, by rw [sr2lkriRun_append]; exact o3⟩
  · rw [sr2lkriRun_append, sr2lkriRun_append]
    set g3 := sr2lkriRun 0 ((List.range c.nb).flatMap (sr2lvkprqP3 c.B c.cx)) g2 with hg3
    -- `g3` on cells untouched by P3
    have k3 : ∀ y, y ≠ 18 → y ≠ 19 → y ≠ 20 → y ≠ 21 → y ≠ 27 → y ≠ 29 → y < 32 → g3 y = g2 y :=
      fun y a1 a2 a3 a4 a5 a6 a7 => h3.keep y a1 a2 a3 a4 a5 a6 fun i _ r _ _ => by
        unfold sr2lvkprpOffG; omega
    refine ⟨fun x hx => ?_, ?_, ?_, ?_, ?_, h3.c12, h3.pre, ?_, h3.key, ?_, ?_, ?_⟩
    · rw [k3 x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        k2 x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega), lfv x hx]
    · rw [k3 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        ekeep 5 (by omega) (by omega), h1.c5]
    · rw [k3 6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        ekeep 6 (by omega) (by omega), h1.c6]
    · rw [k3 7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        ekeep 7 (by omega) (by omega), h1.c7]
    · rw [k3 8 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        ekeep 8 (by omega) (by omega), h1.c8]
    · rw [k3 22 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        ekeep 22 (by omega) (by omega), h1.c22]
    · rw [k3 30 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        k2 30 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega), zf 30 (by omega)]
    · rw [k3 31 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        k2 31 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega), zf 31 (by omega)]
    · intro i hi r hr
      have ofs : sr2lvkprpOffG i r = 32 + 16 * i + r := rfl
      by_cases hr7 : 7 ≤ r ∧ r < 12
      · obtain ⟨hr7, hr12⟩ := hr7
        by_cases h7 : r = 7
        · subst h7; rw [h3.kk i hi]; rfl
        · obtain ⟨x, rfl⟩ : ∃ x, r = 8 + x := ⟨r - 8, by omega⟩
          have hx4 : x < 4 := by omega
          rw [h3.preG i hi x hx4]
          interval_cases x <;> rfl
      · have e3 : g3 (sr2lvkprpOffG i r) = g2 (sr2lvkprpOffG i r) :=
          h3.keep _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            fun i' _ r' _ _ => by unfold sr2lvkprpOffG; omega
        rw [e3]
        by_cases h45 : r = 4 ∨ r = 5
        · rw [ekeep _ (by omega) (by omega)]
          rcases h45 with rfl | rfl
          · rw [h1.offF i hi]; rfl
          · rw [h1.offO i hi]; rfl
        · rw [k2g i hi r (by omega) (by omega) hr]
          by_cases hl : r < 4 ∨ r = 6
          · rw [sr2lvkprv_G_grp A hl]
            rcases hl with hl | rfl
            · interval_cases r <;> rfl
            · rfl
          · rw [zf _ (by omega)]
            interval_cases r <;> first | rfl | omega

/-! ## 7. Phase P4 and the final block -/

/-- The tile index from the raw indices. -/
def sr2lvkprvSi (cap a b d : ℕ) : ℕ := (min a cap * (cap + 1) + min b cap) * (cap + 1) + min d cap

namespace Sr2lvkprvC

/-- The header of the final block. -/
def hdr (c : Sr2lvkprvC) (A : ℕ → ℕ) : List ℤ :=
  [((2 ^ A 3 * c.bt A : ℕ) : ℤ), 2, (sr2lvkprvSi c.cap (A 23) (A 24) (A 25) : ℤ), (A 3 : ℤ),
    (c.bt A : ℤ), (c.sF A c.nb : ℤ), (c.sFF A c.nb : ℤ), (c.sO A c.nb : ℤ), (c.sOO A c.nb : ℤ),
    ((c.sO A c.nb + c.t A * c.pre A 0 c.nb : ℕ) : ℤ),
    ((c.sOO A c.nb + c.t A * c.pre A 1 c.nb : ℕ) : ℤ),
    ((A 3 - c.t A * c.pre A 2 c.nb : ℕ) : ℤ), (c.t A : ℤ), (c.tab.getD (c.key A c.nb) 0 : ℤ),
    (A 14 : ℤ), ((A 14 / (Nat.log2 (A 14) + 1) : ℕ) : ℤ), ((2 ^ A 16 : ℕ) : ℤ),
    ((2 ^ A 17 : ℕ) : ℤ), (c.pre A 0 c.nb : ℤ), (c.pre A 1 c.nb : ℤ), (c.pre A 2 c.nb : ℤ),
    (c.pre A 3 c.nb : ℤ), (c.sN A c.nb : ℤ)]

/-- The entries of group `i` of the final block. -/
def grp (c : Sr2lvkprvC) (A : ℕ → ℕ) (i : ℕ) : List ℤ :=
  if i < c.nb then
    [(A (sr2lvkprpOffG i 0) : ℤ), (A (sr2lvkprpOffG i 1) : ℤ), (A (sr2lvkprpOffG i 2) : ℤ),
      (A (sr2lvkprpOffG i 3) : ℤ), (c.sF A i : ℤ), (c.sO A i : ℤ), (A (sr2lvkprpOffG i 6) : ℤ),
      (c.kk A i : ℤ), (c.pre A 0 i : ℤ), (c.pre A 1 i : ℤ), (c.pre A 2 i : ℤ), (c.pre A 3 i : ℤ)]
  else []

/-- **The final block.** -/
def fin (c : Sr2lvkprvC) (A : ℕ → ℕ) (x : ℕ) : ℤ :=
  if x < 32 then (c.hdr A).getD x 0 else (c.grp A ((x - 32) / 16)).getD ((x - 32) % 16) 0

/-- The bound of the phase P4. -/
def w4 (c : Sr2lvkprvC) (A : ℕ → ℕ) : ℕ :=
  c.tab.sum + c.tab.length + c.t A * c.pre A 0 c.nb + c.t A * c.pre A 1 c.nb +
    c.t A * c.pre A 2 c.nb + c.t A * c.pre A 3 c.nb + c.sF A c.nb + c.sO A c.nb + c.sOO A c.nb +
    2 ^ A 3 + A 3 + 2 ^ A 3 * c.bt A + 2 * A 14 + 4 + 2 ^ A 16 + A 16 + 2 ^ A 17 + A 17 +
    (c.cap + 1) ^ 3

end Sr2lvkprvC

theorem sr2lvkprv_w4_le (c : Sr2lvkprvC) (A : ℕ → ℕ) :
    c.t A * c.pre A 0 c.nb + c.sO A c.nb ≤ c.w4 A ∧
    c.t A * c.pre A 1 c.nb + c.sOO A c.nb ≤ c.w4 A ∧ c.t A * c.pre A 2 c.nb ≤ c.w4 A ∧
    c.t A * c.pre A 3 c.nb + c.sF A c.nb + c.sO A c.nb ≤ c.w4 A ∧ 2 ^ A 3 + A 3 + 1 ≤ c.w4 A ∧
    2 ^ A 3 * c.bt A ≤ c.w4 A ∧ 2 * A 14 + 4 ≤ c.w4 A ∧ 2 ^ A 16 + A 16 + 1 ≤ c.w4 A ∧
    2 ^ A 17 + A 17 + 1 ≤ c.w4 A ∧ (c.cap + 1) ^ 3 ≤ c.w4 A ∧
    c.tab.sum + c.tab.length ≤ c.w4 A ∧ A 3 ≤ c.w4 A := by
  unfold Sr2lvkprvC.w4
  generalize 2 ^ A 3 = a1; generalize 2 ^ A 16 = a2; generalize 2 ^ A 17 = a3
  generalize (c.cap + 1) ^ 3 = a4
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega⟩

set_option maxHeartbeats 8000000 in
/-- **Safety of P4** at a state with the facts `Sr2lvkprvS3`. -/
theorem sr2lvkprv_P4_ok (c : Sr2lvkprvC) (A : ℕ → ℕ) {Wd : ℤ} {g3 : ℕ → ℤ}
    (h : Sr2lvkprvS3 c A g3) (hW4 : ((c.w4 A : ℕ) : ℤ) ≤ Wd) :
    sr2lkriOkL Wd 0 (sr2lvkprqP4 c.cap c.tab) g3 := by
  have a3 := h.lf 3 (by omega); have a14 := h.lf 14 (by omega); have a16 := h.lf 16 (by omega)
  have a17 := h.lf 17 (by omega); have a23 := h.lf 23 (by omega); have a24 := h.lf 24 (by omega)
  have a25 := h.lf 25 (by omega)
  have p0 := h.pre 0 (by omega); have p1 := h.pre 1 (by omega)
  have p2 := h.pre 2 (by omega); have p3 := h.pre 3 (by omega)
  simp only [Nat.add_zero, Nat.reduceAdd] at p0 p1 p2 p3
  have cw : ∀ q : ℕ, q ≤ c.w4 A → (q : ℤ) ≤ Wd := fun q hq => le_trans (by exact_mod_cast hq) hW4
  simp only [sr2lvkprqP4]
  sr2lvkprv_ev
  simp only [a3, a14, a16, a17, a23, a24, a25, p0, p1, p2, p3, h.c5, h.c7, h.c8, h.c12, h.c27,
    Int.toNat_natCast]
  have hq0 : (0 : ℤ) ≤ (c.cap : ℤ) := by positivity
  have m23 : min (A 23 : ℤ) c.cap ≤ c.cap := min_le_right _ _
  have m24 : min (A 24 : ℤ) c.cap ≤ c.cap := min_le_right _ _
  have m25 : min (A 25 : ℤ) c.cap ≤ c.cap := min_le_right _ _
  have n23 : 0 ≤ min (A 23 : ℤ) c.cap := le_min (by positivity) hq0
  have n24 : 0 ≤ min (A 24 : ℤ) c.cap := le_min (by positivity) hq0
  have n25 : 0 ≤ min (A 25 : ℤ) c.cap := le_min (by positivity) hq0
  have B1 : min (A 23 : ℤ) c.cap * ((c.cap : ℤ) + 1) ≤ c.cap * ((c.cap : ℤ) + 1) :=
    mul_le_mul_of_nonneg_right m23 (by positivity)
  have N1 : 0 ≤ min (A 23 : ℤ) c.cap * ((c.cap : ℤ) + 1) := mul_nonneg n23 (by positivity)
  have B2 : (min (A 23 : ℤ) c.cap * ((c.cap : ℤ) + 1) + min (A 24 : ℤ) c.cap) * ((c.cap : ℤ) + 1) ≤
      (c.cap * ((c.cap : ℤ) + 1) + c.cap) * ((c.cap : ℤ) + 1) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have N2 : 0 ≤ (min (A 23 : ℤ) c.cap * ((c.cap : ℤ) + 1) + min (A 24 : ℤ) c.cap) *
      ((c.cap : ℤ) + 1) := mul_nonneg (by linarith) (by positivity)
  have hid : (c.cap * ((c.cap : ℤ) + 1) + c.cap) * ((c.cap : ℤ) + 1) + c.cap + 1 =
      ((c.cap : ℤ) + 1) ^ 3 := by ring
  have hc1 : (c.cap : ℤ) + 1 ≤ ((c.cap : ℤ) + 1) ^ 3 := by nlinarith
  obtain ⟨w0, w1, w2, w3, w4', w5, w6, w7, w8, w9, wT, -⟩ := sr2lvkprv_w4_le c A
  have F0 := cw _ w0; have F1 := cw _ w1; have F2 := cw _ w2; have F3 := cw _ w3
  have F4 := cw _ w4'; have F5 := cw _ w5; have F6 := cw _ w6; have F7 := cw _ w7
  have F8 := cw _ w8; have F9 := cw _ w9
  have hlog : Nat.log2 (A 14) ≤ A 14 := Nat.log2_le_self _
  have hlog' : ((Nat.log2 (A 14) : ℕ) : ℤ) ≤ A 14 := by exact_mod_cast hlog
  have hsum : ∀ x ∈ c.tab, (x : ℤ) ≤ Wd := fun x hx =>
    cw _ (le_trans ((List.le_sum_of_mem hx).trans (Nat.le_add_right _ _)) wT)
  unfold Sr2lvkprvC.bt at F5
  push_cast at F0 F1 F2 F3 F4 F5 F6 F7 F8 F9
  have e0 := Int.natCast_nonneg (c.t A * c.pre A 0 c.nb)
  have e1 := Int.natCast_nonneg (c.t A * c.pre A 1 c.nb)
  have e2 := Int.natCast_nonneg (c.t A * c.pre A 2 c.nb)
  have e3 := Int.natCast_nonneg (c.t A * c.pre A 3 c.nb)
  have e4 := Int.natCast_nonneg (2 ^ A 3 * (c.sF A c.nb + c.sO A c.nb + c.t A * c.pre A 3 c.nb))
  have e5 := Int.natCast_nonneg (c.sF A c.nb); have e6 := Int.natCast_nonneg (c.sO A c.nb)
  have e7 := Int.natCast_nonneg (c.sOO A c.nb); have e8 := Int.natCast_nonneg c.tab.length
  push_cast at e0 e1 e2 e3 e4
  have FL : (c.tab.length : ℤ) ≤ Wd := cw _ (le_trans (Nat.le_add_left _ _) wT)
  repeat' apply And.intro
  all_goals first | exact True.intro | exact hsum | exact FL | positivity | (push_cast; linarith) |
    (rw [abs_le]; constructor <;> push_cast <;> linarith) |
    (rw [abs_le]; constructor <;> push_cast <;> nlinarith)

set_option maxHeartbeats 8000000 in
/-- **The machine after the zero phase**: safety, the fix-up conditions, and the final block. -/
theorem sr2lvkprv_final (c : Sr2lvkprvC) (A : ℕ → ℕ) {Wd : ℤ} (hK : 1 ≤ c.K)
    (hW13 : ((c.w13 A : ℕ) : ℤ) ≤ Wd) (hW4 : ((c.w4 A : ℕ) : ℤ) ≤ Wd)
    (hcx : ∀ x < 4, ∀ j < c.nb, (c.cx x j : ℤ) ≤ Wd) :
    sr2lkriOkL Wd 0 c.rest (sr2lvkprvG A) ∧ 0 ≤ sr2lkriRun 0 c.rest (sr2lvkprvG A) 11 ∧
      sr2lkriRun 0 c.rest (sr2lvkprvG A) 3 ≤ Wd ∧
      ∀ x < sr2lvkprpNp c.nb, sr2lvkprqFix (sr2lkriRun 0 c.rest (sr2lvkprvG A)) x = c.fin A x := by
  obtain ⟨o13, h⟩ := sr2lvkprv_S3 c A hK hW13 hcx
  unfold Sr2lvkprvC.rest
  rw [sr2lkriOkL_append Wd 0 ((List.range c.nb).flatMap sr2lvkprqP1 ++ sr2lvkprqP2 c.K ++
      (List.range c.nb).flatMap (sr2lvkprqP3 c.B c.cx)),
    sr2lkriRun_append 0 ((List.range c.nb).flatMap sr2lvkprqP1 ++ sr2lvkprqP2 c.K ++
      (List.range c.nb).flatMap (sr2lvkprqP3 c.B c.cx))]
  generalize sr2lkriRun 0 ((List.range c.nb).flatMap sr2lvkprqP1 ++ sr2lvkprqP2 c.K ++
    (List.range c.nb).flatMap (sr2lvkprqP3 c.B c.cx)) (sr2lvkprvG A) = g3 at h ⊢
  have a3 := h.lf 3 (by omega); have a14 := h.lf 14 (by omega); have a16 := h.lf 16 (by omega)
  have a17 := h.lf 17 (by omega); have a23 := h.lf 23 (by omega); have a24 := h.lf 24 (by omega)
  have a25 := h.lf 25 (by omega)
  have p0 := h.pre 0 (by omega); have p1 := h.pre 1 (by omega)
  have p2 := h.pre 2 (by omega); have p3 := h.pre 3 (by omega)
  simp only [Nat.add_zero, Nat.reduceAdd] at p0 p1 p2 p3
  refine ⟨⟨o13, sr2lvkprv_P4_ok c A h hW4⟩, ?_, ?_, fun x hx => ?_⟩
  · simp only [sr2lvkprqP4]
    sr2lvkprv_ev
    rw [h.c12, p2]; positivity
  · simp only [sr2lvkprqP4]
    sr2lvkprv_ev
    rw [a3]
    exact le_trans (by exact_mod_cast (sr2lvkprv_w4_le c A).2.2.2.2.2.2.2.2.2.2.2) hW4
  · unfold Sr2lvkprvC.fin
    by_cases hx32 : x < 32
    · rw [if_pos hx32]
      have e11 : sr2lvkprqFix (sr2lkriRun 0 (sr2lvkprqP4 c.cap c.tab) g3) 11 =
          (((A 3 - c.t A * c.pre A 2 c.nb : ℕ)) : ℤ) := by
        simp only [sr2lvkprqFix, Function.update_self, sr2lvkprqP4]
        sr2lvkprv_ev
        rw [a3, h.c12, p2, ← Nat.cast_mul, Int.toNat_natCast, Int.toNat_natCast]
      interval_cases x
      all_goals first
        | (rw [e11]; rfl)
        | (simp only [sr2lvkprqFix, Function.update_apply, ↓reduceIte, sr2lvkprqP4]
           sr2lvkprv_ev
           simp [a3, a14, a16, a17, a23, a24, a25, p0, p1, p2, p3, h.c5, h.c6, h.c7, h.c8,
             h.c12, h.c22, h.c27, h.c30, h.c31, Sr2lvkprvC.hdr, Sr2lvkprvC.bt, sr2lvkprvSi]
           try (push_cast; ring))
    · rw [if_neg hx32]
      obtain ⟨i, r, hr, rfl⟩ : ∃ i r, r < 16 ∧ x = sr2lvkprpOffG i r :=
        ⟨(x - 32) / 16, (x - 32) % 16, Nat.mod_lt _ (by omega), by unfold sr2lvkprpOffG; omega⟩
      have hi : i < c.nb := by unfold sr2lvkprpNp sr2lvkprpOffG at *; omega
      have e1 : (sr2lvkprpOffG i r - 32) / 16 = i := by unfold sr2lvkprpOffG; omega
      have e2 : (sr2lvkprpOffG i r - 32) % 16 = r := by unfold sr2lvkprpOffG; omega
      rw [e1, e2]
      have hne : sr2lvkprpOffG i r ≠ 11 := by unfold sr2lvkprpOffG; omega
      simp only [sr2lvkprqFix, Function.update_of_ne hne, sr2lvkprqP4]
      have ofs : sr2lvkprpOffG i r = 32 + 16 * i + r := rfl
      sr2lvkprv_ev
      rw [h.grp i hi r hr]
      simp only [Sr2lvkprvC.grp, if_pos hi]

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
# Shared-rows 2.8532298: projected visible kind RAM, the values of the param block
(`ModSr2LayVisKindProjRamPbVal`)

Prefix `sr2lvkprw`. The machine constants `sr2lvkprwC` and linear-form values `sr2lvkprwA` of the
projected param procedure (ModSr2LayVisKindProjRamPb), and:
* `sr2lvkprw_G0`: after the zero phase the block is `sr2lvkprvG A`;
* `sr2lvkprw_run`: safety (`sr2lvkprqOk`) and the computed block `= fin` (ModSr2LayVisKindProjRamPbRun);
* the values of the linear forms (`sr2lvkprw_A_grp`, `sr2lvkprw_A_hdr`) and of the machine
  quantities (sums, `t`, copies, prefixes, menu key).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- The machine constants of the projected param block. -/
noncomputable def sr2lvkprwC (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) : Sr2lvkprvC :=
  ⟨L.nb, sr2lvkdK L W, sr2lvkdB L W, sr2lvkdCap η, sr2lvkprqTab L W, sr2lvkprqC L W⟩

/-- The linear-form values. -/
noncomputable def sr2lvkprwA (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) : ℕ → ℕ :=
  fun x => (sr2lvkprqSp L W η x).val (sr2lvkdqLf0 L N es) (Nat.log2 N)

theorem sr2lvkprw_G0 (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) : sr2lkriRun 0 (sr2lvkprqZ L.nb) (sr2lvkprqG0 L W η N es) =
      sr2lvkprvG (sr2lvkprwA L W η N es) := by
  funext y
  unfold sr2lvkprqZ
  rw [sr2lvkdq_runZ_aux]
  simp only [sr2lvkprqG0, sr2lvkprvG, sr2lvkprwA]
  by_cases h1 : y ∈ sr2lvkprqZs L.nb
  · rw [if_pos h1, if_neg (by rw [sr2lvkprq_mem_Zs] at h1; simp [h1.2])]
  · rw [if_neg h1]

theorem sr2lvkprw_K (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) : 1 ≤ sr2lvkdK L W := by
  unfold sr2lvkdK; omega

/-- **The run of the param machine**: safety and the final block, given the word bounds. -/
theorem sr2lvkprw_run (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) {Wd : ℤ}
    (hW13 : (((sr2lvkprwC L W η).w13 (sr2lvkprwA L W η N es) : ℕ) : ℤ) ≤ Wd)
    (hW4 : (((sr2lvkprwC L W η).w4 (sr2lvkprwA L W η N es) : ℕ) : ℤ) ≤ Wd)
    (hcx : ∀ x < 4, ∀ j < L.nb, (sr2lvkprqC L W x j : ℤ) ≤ Wd) :
    sr2lvkprqOk L W η Wd (sr2lvkprqG0 L W η N es) ∧
      ∀ x < sr2lvkprpNp L.nb, sr2lvkprqRun L W η N es x =
        (sr2lvkprwC L W η).fin (sr2lvkprwA L W η N es) x := by
  have hW0 : (0 : ℤ) ≤ Wd := le_trans (by positivity) hW4
  obtain ⟨o, h11, h3, hfin⟩ := sr2lvkprv_final (sr2lvkprwC L W η) (sr2lvkprwA L W η N es)
    (sr2lvkprw_K L W) hW13 hW4 hcx
  have e : sr2lvkprqRest L W η = (sr2lvkprwC L W η).rest := rfl
  unfold sr2lvkprqOk sr2lvkprqRun sr2lvkprqL
  rw [sr2lkriOkL_append, sr2lkriRun_append, sr2lvkprw_G0, e]
  exact ⟨⟨⟨sr2lvkprq_okZ _ hW0 _ _, o⟩, h11, h3⟩, hfin⟩

/-! ## The linear-form values -/

theorem sr2lvkprw_val_o (s : Sr2lvkdrLS) (o : ℕ) (lf : ℕ → ℤ × ℤ) (n : ℕ) :
    ({ s with o := o } : Sr2lvkdrLS).val lf n = s.val lf n := rfl

theorem sr2lvkprw_sp_grp (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (j : Fin L.nb)
    (r : ℕ) (hr : r < 4 ∨ r = 6) (lf : ℕ → ℤ × ℤ) (n : ℕ) :
    (sr2lvkprqSp L W η (sr2lvkprpOffG j r)).val lf n =
      (if r = 6 then sr2lvkprpNsS L W η j else sr2lvkprpGeoS L W j r).val lf n := by
  have e1 : (sr2lvkprpOffG j r - 32) / 16 = j.val := by unfold sr2lvkprpOffG; omega
  have e2 : (sr2lvkprpOffG j r - 32) % 16 = r := by unfold sr2lvkprpOffG; omega
  unfold sr2lvkprqSp
  rw [sr2lvkprw_val_o]
  unfold sr2lvkprqSp0
  have hj : (sr2lvkprpOffG j r - 32) / 16 < L.nb := by rw [e1]; exact j.isLt
  have hf : (⟨(sr2lvkprpOffG j r - 32) / 16, hj⟩ : Fin L.nb) = j := Fin.ext e1
  rw [if_neg (by unfold sr2lvkprpOffG; omega), if_neg (by unfold sr2lvkprpOffG; omega),
    if_neg (by unfold sr2lvkprpOffG; omega), if_neg (by unfold sr2lvkprpOffG; omega),
    if_neg (by unfold sr2lvkprpOffG; omega), if_neg (by unfold sr2lvkprpOffG; omega),
    if_neg (by unfold sr2lvkprpOffG; omega), dif_pos hj, hf]
  simp only [e2]

/-- **The group cells** after the head. -/
theorem sr2lvkprw_A_grp (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) {η : ℚ} (hη : 0 ≤ η)
    (N : ℕ) (es : List ℕ) (j : Fin L.nb) :
    sr2lvkprwA L W η N es (sr2lvkprpOffG j 0) = (sr2lvkpGd L W N es).mF j ∧
    sr2lvkprwA L W η N es (sr2lvkprpOffG j 1) = (sr2lvkpGd L W N es).fF j ∧
    sr2lvkprwA L W η N es (sr2lvkprpOffG j 2) = (sr2lvkpGd L W N es).mO j ∧
    sr2lvkprwA L W η N es (sr2lvkprpOffG j 3) = (sr2lvkpGd L W N es).fO j ∧
    sr2lvkprwA L W η N es (sr2lvkprpOffG j 6) = sr2lvkpNs L W η N es j := by
  have hlf := sr2lvkdq_lf0 L N es
  have g := sr2lvkprp_geo_val L W N es _ hlf j
  unfold sr2lvkprwA
  rw [sr2lvkprw_sp_grp L W η j 0 (by omega), sr2lvkprw_sp_grp L W η j 1 (by omega),
    sr2lvkprw_sp_grp L W η j 2 (by omega), sr2lvkprw_sp_grp L W η j 3 (by omega),
    sr2lvkprw_sp_grp L W η j 6 (by omega)]
  simp only [show (0 : ℕ) ≠ 6 by omega, show (1 : ℕ) ≠ 6 by omega, show (2 : ℕ) ≠ 6 by omega,
    show (3 : ℕ) ≠ 6 by omega, if_false, if_true]
  exact ⟨g.1, g.2.1, g.2.2.1, g.2.2.2, sr2lvkprp_Ns_val L W hη N es _ hlf j⟩

/-- `Σ λ = 1` on the domain. -/
theorem sr2lvkprw_lf0 (S : Sr2NodeSpec) (L : Sr2LaySpec) (hL : Sr2LaySpecOK S L) {N : ℕ}
    {es : List ℕ} (hdom : S.dom (es.map (srExchRate N))) :
    ∑ j, L.lam (sr2lvkdXs N es) j = 1 := hL.lam_sum _ hdom

/-- **The header linear forms** after the head (on the domain). -/
theorem sr2lvkprw_A_hdr (S : Sr2NodeSpec) (L : Sr2LaySpec) (hL : Sr2LaySpecOK S L)
    (W : Fin L.nb → Sr2VisWord) (η : ℚ) {N : ℕ} {es : List ℕ}
    (hdom : S.dom (es.map (srExchRate N))) :
    sr2lvkprwA L W η N es 3 = (sr2lvkpGd L W N es).nK ∧
    sr2lvkprwA L W η N es 14 = Nat.log2 N ∧
    sr2lvkprwA L W η N es 16 = ⌈((S.st (sr2lvkdXs N es)).R + (S.st (sr2lvkdXs N es)).B -
      L.k (sr2lvkdXs N es)) * ((Nat.log2 N : ℚ) + 1)⌉₊ ∧
    sr2lvkprwA L W η N es 17 = ⌈((S.st (sr2lvkdXs N es)).B -
      L.k (sr2lvkdXs N es)) * ((Nat.log2 N : ℚ) + 1)⌉₊ ∧
    sr2lvkprwA L W η N es 23 = ⌈((S.st (sr2lvkdXs N es)).R + η) / sr2lvkdStep η⌉₊ ∧
    sr2lvkprwA L W η N es 24 =
      ⌈((S.st (sr2lvkdXs N es)).A - (S.st (sr2lvkdXs N es)).X + η) / sr2lvkdStep η⌉₊ ∧
    sr2lvkprwA L W η N es 25 =
      ⌈((S.st (sr2lvkdXs N es)).B - (S.st (sr2lvkdXs N es)).G + η) / sr2lvkdStep η⌉₊ := by
  have hlf := sr2lvkdq_lf0 L N es
  have hsum := sr2lvkprw_lf0 S L hL hdom
  have hS : S.st (sr2lvkdXs N es) = L.st (sr2lvkdXs N es) := hL.st _ hdom
  have pw := sr2lvkdpb_Pw_val S L N es hS _ hlf
  have s : ∀ x, sr2lvkprwA L W η N es x =
      (sr2lvkprqSp0 L W η x).val (sr2lvkdqLf0 L N es) (Nat.log2 N) := fun _ => rfl
  have e3 : sr2lvkprqSp0 L W η 3 = sr2lvkdpbKS L := by rw [sr2lvkprqSp0, if_pos rfl]
  have e14 : sr2lvkprqSp0 L W η 14 = sr2lvkdqNS L := by
    rw [sr2lvkprqSp0, if_neg (show (14 : ℕ) ≠ 3 by decide), if_pos rfl]
  have e16 : sr2lvkprqSp0 L W η 16 = sr2lvkdpbPwS L true := by
    rw [sr2lvkprqSp0, if_neg (show (16 : ℕ) ≠ 3 by decide),
      if_neg (show (16 : ℕ) ≠ 14 by decide), if_pos rfl]
  have e17 : sr2lvkprqSp0 L W η 17 = sr2lvkdpbPwS L false := by
    rw [sr2lvkprqSp0, if_neg (show (17 : ℕ) ≠ 3 by decide),
      if_neg (show (17 : ℕ) ≠ 14 by decide), if_neg (show (17 : ℕ) ≠ 16 by decide), if_pos rfl]
  have e23 : sr2lvkprqSp0 L W η 23 =
      sr2lvkdpbSiS (fun j => (L.blk j).s.R) η (sr2lvkdStep η) 0 := by
    rw [sr2lvkprqSp0, if_neg (show (23 : ℕ) ≠ 3 by decide),
      if_neg (show (23 : ℕ) ≠ 14 by decide), if_neg (show (23 : ℕ) ≠ 16 by decide),
      if_neg (show (23 : ℕ) ≠ 17 by decide), if_pos rfl]
  have e24 : sr2lvkprqSp0 L W η 24 =
      sr2lvkdpbSiS (fun j => (L.blk j).s.A - (L.blk j).s.X) η (sr2lvkdStep η) 0 := by
    rw [sr2lvkprqSp0, if_neg (show (24 : ℕ) ≠ 3 by decide),
      if_neg (show (24 : ℕ) ≠ 14 by decide), if_neg (show (24 : ℕ) ≠ 16 by decide),
      if_neg (show (24 : ℕ) ≠ 17 by decide), if_neg (show (24 : ℕ) ≠ 23 by decide), if_pos rfl]
  have e25 : sr2lvkprqSp0 L W η 25 =
      sr2lvkdpbSiS (fun j => (L.blk j).s.B - (L.blk j).s.G) η (sr2lvkdStep η) 0 := by
    rw [sr2lvkprqSp0, if_neg (show (25 : ℕ) ≠ 3 by decide),
      if_neg (show (25 : ℕ) ≠ 14 by decide), if_neg (show (25 : ℕ) ≠ 16 by decide),
      if_neg (show (25 : ℕ) ≠ 17 by decide), if_neg (show (25 : ℕ) ≠ 23 by decide),
      if_neg (show (25 : ℕ) ≠ 24 by decide), if_pos rfl]
  rw [s, s, s, s, s, s, s, e3, e14, e16, e17, e23, e24, e25]
  refine ⟨sr2lvkdpb_nK_val L W N es _ hlf, ?_, pw.1, pw.2, ?_, ?_, ?_⟩
  · rw [sr2lvkdpb_val_form _ (fun _ => (1 : ℚ)) rfl (by simp [sr2lvkdqNS])
      (by simp [sr2lvkdqNS]) _ (L.lam (sr2lvkdXs N es)) hlf]
    simp only [sr2lvkdqNS, Bool.false_eq_true, ite_false, one_mul, add_zero]
    rw [hsum, one_mul, Nat.floor_natCast]
  all_goals
    rw [sr2lvkdpb_Si_val _ _ _ _ _ (L.lam (sr2lvkdXs N es)) hlf hsum, hS]
    congr 2
  all_goals simp only [Sr2LaySpec.st, Sr2LaySpec.mix, mul_sub, Finset.sum_sub_distrib]

/-! ## The machine quantities -/

section
variable (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) {η : ℚ} (hη : 0 ≤ η) (N : ℕ) (es : List ℕ)
include hη

theorem sr2lvkprw_A0 {k : ℕ} (hk : k < L.nb) :
    sr2lvkprwA L W η N es (sr2lvkprpOffG k 0) = sr2lvkprtN (sr2lvkpGd L W N es).mF k ∧
    sr2lvkprwA L W η N es (sr2lvkprpOffG k 1) = sr2lvkprtN (sr2lvkpGd L W N es).fF k ∧
    sr2lvkprwA L W η N es (sr2lvkprpOffG k 2) = sr2lvkprtN (sr2lvkpGd L W N es).mO k ∧
    sr2lvkprwA L W η N es (sr2lvkprpOffG k 3) = sr2lvkprtN (sr2lvkpGd L W N es).fO k ∧
    sr2lvkprwA L W η N es (sr2lvkprpOffG k 6) = sr2lvkprtN (sr2lvkpNs L W η N es) k := by
  have := sr2lvkprw_A_grp L W hη N es ⟨k, hk⟩
  simp only [sr2lvkprtN, dif_pos hk]
  exact this

theorem sr2lvkprw_sums {i : ℕ} (hi : i ≤ L.nb) :
    (sr2lvkprwC L W η).sF (sr2lvkprwA L W η N es) i =
      ∑ k ∈ range i, sr2lvkprtN (sr2lvkpGd L W N es).wF k ∧
    (sr2lvkprwC L W η).sFF (sr2lvkprwA L W η N es) i =
      ∑ k ∈ range i, sr2lvkprtN (sr2lvkpGd L W N es).fF k ∧
    (sr2lvkprwC L W η).sO (sr2lvkprwA L W η N es) i =
      ∑ k ∈ range i, sr2lvkprtN (sr2lvkpGd L W N es).wO k ∧
    (sr2lvkprwC L W η).sOO (sr2lvkprwA L W η N es) i =
      ∑ k ∈ range i, sr2lvkprtN (sr2lvkpGd L W N es).fO k ∧
    (sr2lvkprwC L W η).sN (sr2lvkprwA L W η N es) i =
      ∑ k ∈ range i, sr2lvkprtN (sr2lvkpNs L W η N es) k := by
  unfold Sr2lvkprvC.sF Sr2lvkprvC.sFF Sr2lvkprvC.sO Sr2lvkprvC.sOO Sr2lvkprvC.sN
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> refine Finset.sum_congr rfl fun k hk => ?_ <;>
    (have hk' : k < L.nb := by simp only [mem_range] at hk; omega) <;>
    obtain ⟨a0, a1, a2, a3, a6⟩ := sr2lvkprw_A0 L W hη N es hk' <;>
    simp only [a0, a1, a2, a3, a6, sr2lvkprtN, dif_pos hk', Sr2lvkdGeo.wF, Sr2lvkdGeo.wO]

theorem sr2lvkprw_t : (sr2lvkprwC L W η).t (sr2lvkprwA L W η N es) = sr2lvkpT L W η N es := by
  unfold Sr2lvkprvC.t
  show (sr2lvkprwC L W η).sN (sr2lvkprwA L W η N es) L.nb / sr2lvkdK L W = _
  rw [(sr2lvkprw_sums L W hη N es le_rfl).2.2.2.2, ← sr2lvkprt_sum_all, sr2lvkprt_t]

theorem sr2lvkprw_kk {i : ℕ} (hi : i < L.nb) :
    (sr2lvkprwC L W η).kk (sr2lvkprwA L W η N es) i = sr2lvkpKk L W η N es i := by
  unfold Sr2lvkprvC.kk
  rw [sr2lvkprw_t L W hη N es, (sr2lvkprw_A0 L W hη N es hi).2.2.2.2, sr2lvkprt_kk L W η N es i hi]
  simp only [sr2lvkprtN, dif_pos hi]

theorem sr2lvkprw_pre (x : ℕ) {i : ℕ} (hi : i ≤ L.nb) :
    (sr2lvkprwC L W η).pre (sr2lvkprwA L W η N es) x i =
      sr2lvkprpPre L W η N es (sr2lvkprpX L W x) i := by
  unfold Sr2lvkprvC.pre sr2lvkprpPre
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k < L.nb := by simp only [mem_range] at hk; omega
  rw [sr2lvkprw_kk L W hη N es hk']
  show _ * sr2lvkprqC L W x k = _
  unfold sr2lvkprqC
  split_ifs <;> simp

theorem sr2lvkprw_key :
    (sr2lvkprwC L W η).key (sr2lvkprwA L W η N es) L.nb =
      sr2itEncD (sr2lvkdB L W + 1) (sr2lvkpKk L W η N es) L.nb := by
  unfold Sr2lvkprvC.key
  have : ∀ i ≤ L.nb, ∑ k ∈ range i, (sr2lvkprwC L W η).kk (sr2lvkprwA L W η N es) k *
      ((sr2lvkprwC L W η).B + 1) ^ k = sr2itEncD (sr2lvkdB L W + 1) (sr2lvkpKk L W η N es) i := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [sum_range_succ, ih (by omega), sr2lvkprw_kk L W hη N es (by omega)]
      rfl
  exact this _ le_rfl

end

/-- **The copies are within the menu bound**: `kk_g ≤ 2K ≤ B`. -/
theorem sr2lvkprw_kk_le (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) (g : ℕ) : sr2lvkpKk L W η N es g ≤ sr2lvkdB L W := by
  unfold sr2lvkpKk
  split_ifs with hg
  · unfold sr2lvkpKs sr2itCopies
    set t := sr2lvkpT L W η N es with ht
    set K := sr2lvkdK L W with hK
    have hK1 : 1 ≤ K := sr2lvkprw_K L W
    have hB : 2 * K ≤ sr2lvkdB L W := by unfold sr2lvkdB; omega
    rcases Nat.eq_zero_or_pos t with h0 | hpos
    · rw [h0]; simp
    · have hlt : (∑ j, sr2lvkpNs L W η N es j) < K * t + K := by
        rw [ht]; exact sr2itRep_lt K _ (by omega)
      have hle : sr2lvkpNs L W η N es ⟨g, hg⟩ ≤ ∑ j, sr2lvkpNs L W η N es j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
      have hKt : K ≤ K * t := Nat.le_mul_of_pos_right K hpos
      have : (sr2lvkpNs L W η N es ⟨g, hg⟩ + t - 1) / t < 2 * K + 1 := by
        rw [Nat.div_lt_iff_lt_mul hpos]
        have : (2 * K + 1) * t = 2 * (K * t) + t := by ring
        omega
      omega
  · exact Nat.zero_le _

/-- **The menu index** from the key. -/
theorem sr2lvkprw_ie (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) :
    (sr2lvkprqTab L W).getD (sr2itEncD (sr2lvkdB L W + 1) (sr2lvkpKk L W η N es) L.nb) 0 =
      sr2lvkprpIe L W η N es := by
  have hd : ∀ s < L.nb, sr2lvkpKk L W η N es s < sr2lvkdB L W + 1 := fun s _ =>
    Nat.lt_succ_of_le (sr2lvkprw_kk_le L W η N es s)
  have hlt := sr2itEncD_lt hd
  unfold sr2lvkprqTab sr2lvkprpIe
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt]
  simp only [Option.map_some, Option.getD_some]
  unfold sr2lvkpEnt
  congr 3
  funext j
  have := sr2itEncD_digit (D := sr2lvkdB L W + 1) (by omega) hd j.val j.isLt
  unfold sr2lvkdqDig
  unfold incDigit at this
  rw [this]
  simp [sr2lvkpKk, j.isLt]

/-! ## The final block is `sr2lvkprpF` -/

theorem sr2lvkprw_grp (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) {η : ℚ} (hη : 0 ≤ η)
    (N : ℕ) (es : List ℕ) (i : ℕ) :
    (sr2lvkprwC L W η).grp (sr2lvkprwA L W η N es) i = sr2lvkprpGrp L W η N es i := by
  unfold Sr2lvkprvC.grp sr2lvkprpGrp
  by_cases hi : i < L.nb
  · have hc : (sr2lvkprwC L W η).nb = L.nb := rfl
    rw [hc, if_pos hi, dif_pos hi]
    obtain ⟨a0, a1, a2, a3, a6⟩ := sr2lvkprw_A_grp L W hη N es ⟨i, hi⟩
    obtain ⟨sF, -, sO, -, -⟩ := sr2lvkprw_sums L W hη N es hi.le
    simp only at a0 a1 a2 a3 a6
    rw [a0, a1, a2, a3, a6, sF, sO, sr2lvkprw_kk L W hη N es hi,
      sr2lvkprw_pre L W hη N es 0 hi.le, sr2lvkprw_pre L W hη N es 1 hi.le,
      sr2lvkprw_pre L W hη N es 2 hi.le, sr2lvkprw_pre L W hη N es 3 hi.le]
    simp only [sr2lvkprt_offF, sr2lvkprt_offO]
  · have hc : (sr2lvkprwC L W η).nb = L.nb := rfl
    rw [hc, if_neg hi, dif_neg hi]

theorem sr2lvkprw_si (S : Sr2NodeSpec) (η : ℚ) (N : ℕ) (es : List ℕ) :
    sr2lvkprvSi (sr2lvkdCap η) ⌈((S.st (sr2lvkdXs N es)).R + η) / sr2lvkdStep η⌉₊
      ⌈((S.st (sr2lvkdXs N es)).A - (S.st (sr2lvkdXs N es)).X + η) / sr2lvkdStep η⌉₊
      ⌈((S.st (sr2lvkdXs N es)).B - (S.st (sr2lvkdXs N es)).G + η) / sr2lvkdStep η⌉₊ =
    sr2lvkdSi η (sr2lvkdHist S η N es).1 (sr2lvkdHist S η N es).2.1 (sr2lvkdHist S η N es).2.2 :=
  rfl

theorem sr2lvkprw_hdr (S : Sr2NodeSpec) (L : Sr2LaySpec) (hL : Sr2LaySpecOK S L)
    (W : Fin L.nb → Sr2VisWord) {η : ℚ} (hη : 0 ≤ η) {N : ℕ} {es : List ℕ}
    (hdom : S.dom (es.map (srExchRate N))) :
    (sr2lvkprwC L W η).hdr (sr2lvkprwA L W η N es) = sr2lvkprpHdr S L W η N es := by
  obtain ⟨a3, a14, a16, a17, a23, a24, a25⟩ := sr2lvkprw_A_hdr S L hL W η hdom
  obtain ⟨sF, sFF, sO, sOO, sN⟩ := sr2lvkprw_sums L W hη N es le_rfl
  have hc : (sr2lvkprwC L W η).nb = L.nb := rfl
  rw [← sr2lvkprt_NF] at sF; rw [← sr2lvkprt_FF] at sFF
  rw [← sr2lvkprt_NO] at sO; rw [← sr2lvkprt_FO] at sOO
  rw [← sr2lvkprt_sum_all] at sN
  have ht := sr2lvkprw_t L W hη N es
  have p0 := sr2lvkprw_pre L W hη N es 0 (le_refl L.nb)
  have p1 := sr2lvkprw_pre L W hη N es 1 (le_refl L.nb)
  have p2 := sr2lvkprw_pre L W hη N es 2 (le_refl L.nb)
  have p3 := sr2lvkprw_pre L W hη N es 3 (le_refl L.nb)
  rw [sr2lvkprt_pre_nb] at p0 p1 p2 p3
  have hkey := sr2lvkprw_key L W hη N es
  have hie := sr2lvkprw_ie L W η N es
  unfold Sr2lvkprvC.hdr Sr2lvkprvC.bt
  rw [hc, a3, a14, a16, a17, a23, a24, a25, sF, sFF, sO, sOO, sN, ht, p0, p1, p2, p3, hkey]
  have htab : (sr2lvkprwC L W η).tab = sr2lvkprqTab L W := rfl
  have hcap : (sr2lvkprwC L W η).cap = sr2lvkdCap η := rfl
  rw [htab, hie, hcap, sr2lvkprw_si]
  unfold sr2lvkprpHdr
  simp only [sr2lvkpBt, sr2lvkpNKr, sr2lvkpChunkBits, sr2lvkpPar, Sr2lvkdGeo.Bt, sr2lvkdPw]
  rfl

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
# Shared-rows 2.8532298: projected visible kind RAM, safety of the param machine
(`ModSr2LayVisKindProjRamPbOk`)

Prefix `sr2lvkpro`. If every linear-form cell is at most `V` then the word bounds of
`sr2lvkprv_final` hold below `sr2lvkproVm c V` (`sr2lvkpro_w13`, `sr2lvkpro_w4`, `sr2lvkpro_cx`).
With `V = sr2lvkproV … N = At · (log₂ N + 1)` (`sr2lvkpro_bd`) this gives
* `sr2lvkpro_ok`: the `hok` hypothesis of `sr2lvkprq_par_meets` with `Veng = sr2lvkproVeng`;
* `sr2lvkpro_par`: the computed block equals `sr2lvkpRamPar` (on the domain).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- The sum of the `cx` constants. -/
def sr2lvkproCx (c : Sr2lvkprvC) : ℕ := ∑ x ∈ range 4, ∑ i ∈ range c.nb, c.cx x i

/-- The polynomial part of the machine bound. -/
def sr2lvkproQ (c : Sr2lvkprvC) (V : ℕ) : ℕ :=
  16 * (c.nb * V) + 4 * ((c.nb * V) * (sr2lvkproCx c + 1)) +
    (c.nb * V) * (c.B + 1) ^ c.nb + (c.B + 1) ^ c.nb +
    4 * ((c.nb * V) * ((c.nb * V) * (sr2lvkproCx c + 1))) + c.K + c.tab.sum + c.tab.length +
    (c.cap + 1) ^ 3 + 8 * V + 8 + sr2lvkproCx c

/-- **The machine word bound.** -/
def sr2lvkproVm (c : Sr2lvkprvC) (V : ℕ) : ℕ :=
  2 ^ V * (4 * (c.nb * V) + (c.nb * V) * ((c.nb * V) * (sr2lvkproCx c + 1))) + 3 * 2 ^ V +
    sr2lvkproQ c V

/-- The linear-form cells are at most `V`. -/
def Sr2lvkproBd (c : Sr2lvkprvC) (A : ℕ → ℕ) (V : ℕ) : Prop :=
  A 3 ≤ V ∧ A 14 ≤ V ∧ A 16 ≤ V ∧ A 17 ≤ V ∧ ∀ i < c.nb, ∀ r, (r < 4 ∨ r = 6) →
    A (sr2lvkprpOffG i r) ≤ V

section
variable {c : Sr2lvkprvC} {A : ℕ → ℕ} {V : ℕ} (h : Sr2lvkproBd c A V)
include h

theorem sr2lvkpro_sum_le (f : ℕ → ℕ) (hf : ∀ i < c.nb, f i ≤ V) {j : ℕ} (hj : j ≤ c.nb) :
    ∑ i ∈ range j, f i ≤ c.nb * V := by
  calc ∑ i ∈ range j, f i ≤ ∑ _i ∈ range j, V :=
        Finset.sum_le_sum fun i hi => hf i (by simp at hi; omega)
    _ = j * V := by simp
    _ ≤ c.nb * V := Nat.mul_le_mul_right _ hj

theorem sr2lvkpro_sums {j : ℕ} (hj : j ≤ c.nb) :
    c.sF A j ≤ 2 * (c.nb * V) ∧ c.sO A j ≤ 2 * (c.nb * V) ∧ c.sFF A j ≤ c.nb * V ∧
      c.sOO A j ≤ c.nb * V ∧ c.sN A j ≤ c.nb * V := by
  have g := fun r (hr : r < 4 ∨ r = 6) =>
    sr2lvkpro_sum_le h (fun i => A (sr2lvkprpOffG i r)) (fun i hi => h.2.2.2.2 i hi r hr) hj
  unfold Sr2lvkprvC.sF Sr2lvkprvC.sO Sr2lvkprvC.sFF Sr2lvkprvC.sOO Sr2lvkprvC.sN
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have := g 0 (by omega); have := g 1 (by omega); have := g 2 (by omega); have := g 3 (by omega)
  have := g 6 (by omega)
  omega

theorem sr2lvkpro_t : c.t A ≤ c.nb * V :=
  (sr2lvkprv_t_le c A).trans (sr2lvkpro_sums h le_rfl).2.2.2.2

theorem sr2lvkpro_kk {i : ℕ} (hi : i < c.nb) : c.kk A i ≤ V := by
  unfold Sr2lvkprvC.kk
  have ha := h.2.2.2.2 i hi 6 (by omega)
  rcases Nat.eq_zero_or_pos (c.t A) with h0 | hp
  · rw [h0]; simp
  · refine le_trans ?_ ha
    rw [Nat.div_le_iff_le_mul_add_pred hp]
    have : A (sr2lvkprpOffG i 6) ≤ c.t A * A (sr2lvkprpOffG i 6) :=
      Nat.le_mul_of_pos_left _ hp
    omega

theorem sr2lvkpro_pre (x : ℕ) (hx : x < 4) {j : ℕ} (hj : j ≤ c.nb) :
    c.pre A x j ≤ (c.nb * V) * (sr2lvkproCx c + 1) := by
  unfold Sr2lvkprvC.pre
  have hc : ∀ i < c.nb, c.cx x i ≤ sr2lvkproCx c := by
    intro i hi
    unfold sr2lvkproCx
    exact (Finset.single_le_sum (f := fun i => c.cx x i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr hi)).trans
      (Finset.single_le_sum (f := fun x => ∑ i ∈ range c.nb, c.cx x i) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr hx))
  calc ∑ i ∈ range j, c.kk A i * c.cx x i ≤ ∑ i ∈ range j, V * (sr2lvkproCx c + 1) :=
        Finset.sum_le_sum fun i hi => by
          simp at hi
          exact Nat.mul_le_mul (sr2lvkpro_kk h (by omega)) (by have := hc i (by omega); omega)
    _ = j * (V * (sr2lvkproCx c + 1)) := by simp
    _ ≤ (c.nb * V) * (sr2lvkproCx c + 1) := by
      rw [mul_assoc]; exact Nat.mul_le_mul_right _ hj

theorem sr2lvkpro_key : c.key A c.nb ≤ (c.nb * V) * (c.B + 1) ^ c.nb := by
  unfold Sr2lvkprvC.key
  calc ∑ i ∈ range c.nb, c.kk A i * (c.B + 1) ^ i ≤ ∑ _i ∈ range c.nb, V * (c.B + 1) ^ c.nb :=
        Finset.sum_le_sum fun i hi => by
          simp at hi
          exact Nat.mul_le_mul (sr2lvkpro_kk h hi)
            (Nat.pow_le_pow_right (by omega) hi.le)
    _ = (c.nb * V) * (c.B + 1) ^ c.nb := by simp [mul_assoc]

theorem sr2lvkpro_w13 : c.w13 A ≤ sr2lvkproVm c V := by
  have s := sr2lvkpro_sums h le_rfl
  have p0 := sr2lvkpro_pre h 0 (by omega) le_rfl
  have p1 := sr2lvkpro_pre h 1 (by omega) le_rfl
  have p2 := sr2lvkpro_pre h 2 (by omega) le_rfl
  have p3 := sr2lvkpro_pre h 3 (by omega) le_rfl
  have k := sr2lvkpro_key h
  unfold Sr2lvkprvC.w13 Sr2lvkprvC.w3 sr2lvkproVm sr2lvkproQ
  generalize 2 ^ V * (4 * (c.nb * V) + c.nb * V * (c.nb * V * (sr2lvkproCx c + 1))) = z1
  generalize (c.nb * V) * (sr2lvkproCx c + 1) = z2 at *
  generalize (c.nb * V) * (c.B + 1) ^ c.nb = z3 at *
  generalize (c.nb * V) * z2 = z4
  omega

theorem sr2lvkpro_w4 : c.w4 A ≤ sr2lvkproVm c V := by
  have s := sr2lvkpro_sums h le_rfl
  have ht := sr2lvkpro_t h
  have p0 := Nat.mul_le_mul ht (sr2lvkpro_pre h 0 (by omega) le_rfl)
  have p1 := Nat.mul_le_mul ht (sr2lvkpro_pre h 1 (by omega) le_rfl)
  have p2 := Nat.mul_le_mul ht (sr2lvkpro_pre h 2 (by omega) le_rfl)
  have p3 := Nat.mul_le_mul ht (sr2lvkpro_pre h 3 (by omega) le_rfl)
  have hbt : c.bt A ≤ 4 * (c.nb * V) + (c.nb * V) * ((c.nb * V) * (sr2lvkproCx c + 1)) := by
    unfold Sr2lvkprvC.bt; omega
  have e3 := Nat.mul_le_mul (Nat.pow_le_pow_right (show 0 < 2 by omega) h.1) hbt
  have q3 : 2 ^ A 3 ≤ 2 ^ V := Nat.pow_le_pow_right (by omega) h.1
  have q16 : 2 ^ A 16 ≤ 2 ^ V := Nat.pow_le_pow_right (by omega) h.2.2.1
  have q17 : 2 ^ A 17 ≤ 2 ^ V := Nat.pow_le_pow_right (by omega) h.2.2.2.1
  have := h.2.1; have := h.1; have := h.2.2.1; have := h.2.2.2.1
  unfold Sr2lvkprvC.w4 sr2lvkproVm sr2lvkproQ
  generalize 2 ^ V * (4 * (c.nb * V) + c.nb * V * (c.nb * V * (sr2lvkproCx c + 1))) = z1 at *
  generalize 2 ^ A 3 * c.bt A = z0 at *
  generalize c.nb * V * (c.nb * V * (sr2lvkproCx c + 1)) = z4 at *
  generalize 2 ^ V = z5 at *
  generalize 2 ^ A 3 = z6 at *
  generalize 2 ^ A 16 = z7 at *
  generalize 2 ^ A 17 = z8 at *
  omega

end

theorem sr2lvkpro_cx_le (c : Sr2lvkprvC) (V : ℕ) {x j : ℕ} (hx : x < 4) (hj : j < c.nb) :
    c.cx x j ≤ sr2lvkproVm c V := by
  have : c.cx x j ≤ sr2lvkproCx c := by
    unfold sr2lvkproCx
    exact (Finset.single_le_sum (f := fun i => c.cx x i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr hj)).trans
      (Finset.single_le_sum (f := fun x => ∑ i ∈ range c.nb, c.cx x i) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr hx))
  unfold sr2lvkproVm sr2lvkproQ
  omega

/-! ## The instance -/

/-- The total linear-form constant. -/
noncomputable def sr2lvkproAt (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) : ℕ :=
  ((sr2lvkprqSs L W η).map sr2lvkdyA).sum

/-- The bound of the linear-form cells. -/
noncomputable def sr2lvkproV (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ) : ℕ :=
  sr2lvkproAt L W η * (Nat.log2 N + 1)

/-- **The machine word** of the projected param procedure. -/
noncomputable def sr2lvkproVeng (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ) :
    ℕ :=
  sr2lvkproVm (sr2lvkprwC L W η) (sr2lvkproV L W η N)

theorem sr2lvkpro_cell (S : Sr2NodeSpec) (L : Sr2LaySpec) (hL : Sr2LaySpecOK S L)
    (W : Fin L.nb → Sr2VisWord) {η : ℚ} (hη : 0 ≤ η) (N : ℕ) (es : List ℕ)
    (hdom : S.dom (es.map (srExchRate N))) {x : ℕ} (hx : x < sr2lvkprpNp L.nb)
    (hlf : sr2lvkprqLF x = true) : sr2lvkprwA L W η N es x ≤ sr2lvkproV L W η N := by
  have hl := sr2lvkdy_lam S L hL N es hdom
  obtain ⟨hc, hp, hq, -⟩ := sr2lvkprq_sp_shape L W hη x
  unfold sr2lvkprwA
  refine (sr2lvkdy_val_le _ hp hq _ (fun r hr => (hl r (by omega)).1)
    (fun r hr => (hl r (by omega)).2) _).trans ?_
  unfold sr2lvkproV
  apply Nat.mul_le_mul_right
  unfold sr2lvkproAt
  apply List.le_sum_of_mem
  simp only [sr2lvkprqSs, List.map_map, List.mem_map, Function.comp]
  exact ⟨x, sr2lvkprq_mem_LFs.mpr ⟨hx, hlf⟩, rfl⟩

theorem sr2lvkpro_bdI (S : Sr2NodeSpec) (L : Sr2LaySpec) (hL : Sr2LaySpecOK S L)
    (W : Fin L.nb → Sr2VisWord) {η : ℚ} (hη : 0 ≤ η) (N : ℕ) (es : List ℕ)
    (hdom : S.dom (es.map (srExchRate N))) :
    Sr2lvkproBd (sr2lvkprwC L W η) (sr2lvkprwA L W η N es) (sr2lvkproV L W η N) := by
  have hnp : 32 ≤ sr2lvkprpNp L.nb := by unfold sr2lvkprpNp; omega
  have cl := fun x hx hlf => sr2lvkpro_cell S L hL W hη N es hdom (x := x) hx hlf
  refine ⟨cl 3 (by omega) (by decide), cl 14 (by omega) (by decide),
    cl 16 (by omega) (by decide), cl 17 (by omega) (by decide), fun i hi r hr => ?_⟩
  have hi' : i < L.nb := hi
  refine cl _ (by unfold sr2lvkprpOffG sr2lvkprpNp; omega) ?_
  rw [sr2lvkprv_LF_iff]
  right; right; right; right; right; right; right
  unfold sr2lvkprpOffG; omega

theorem sr2lvkpro_words (S : Sr2NodeSpec) (L : Sr2LaySpec) (hL : Sr2LaySpecOK S L)
    (W : Fin L.nb → Sr2VisWord) {η : ℚ} (hη : 0 ≤ η) (N : ℕ) (es : List ℕ) (Wd : ℤ)
    (hdom : S.dom (es.map (srExchRate N))) (hW : (sr2lvkproVeng L W η N : ℤ) ≤ Wd) :
    (((sr2lvkprwC L W η).w13 (sr2lvkprwA L W η N es) : ℕ) : ℤ) ≤ Wd ∧
    (((sr2lvkprwC L W η).w4 (sr2lvkprwA L W η N es) : ℕ) : ℤ) ≤ Wd ∧
    ∀ x < 4, ∀ j < L.nb, (sr2lvkprqC L W x j : ℤ) ≤ Wd := by
  have hb := sr2lvkpro_bdI S L hL W hη N es hdom
  unfold sr2lvkproVeng at hW
  refine ⟨le_trans (by exact_mod_cast sr2lvkpro_w13 hb) hW,
    le_trans (by exact_mod_cast sr2lvkpro_w4 hb) hW, fun x hx j hj => ?_⟩
  exact le_trans (by exact_mod_cast sr2lvkpro_cx_le (sr2lvkprwC L W η) _ hx hj) hW

/-- **`hok`** of `sr2lvkprq_par_meets`. -/
theorem sr2lvkpro_ok (S : Sr2NodeSpec) (L : Sr2LaySpec) (hL : Sr2LaySpecOK S L)
    (W : Fin L.nb → Sr2VisWord) {η : ℚ} (hη : 0 ≤ η) (N : ℕ) (es : List ℕ) (Wd : ℤ)
    (hdom : S.dom (es.map (srExchRate N))) (hW : (sr2lvkproVeng L W η N : ℤ) ≤ Wd) :
    sr2lvkprqOk L W η Wd (sr2lvkprqG0 L W η N es) := by
  obtain ⟨a, b, d⟩ := sr2lvkpro_words S L hL W hη N es Wd hdom hW
  exact (sr2lvkprw_run L W η N es a b d).1

/-- **The computed param block** is `sr2lvkpRamPar` (on the domain). -/
theorem sr2lvkpro_par (S : Sr2NodeSpec) (L : Sr2LaySpec) (hL : Sr2LaySpecOK S L)
    (W : Fin L.nb → Sr2VisWord) {η : ℚ} (hη : 0 ≤ η) (N : ℕ) (es : List ℕ)
    (hdom : S.dom (es.map (srExchRate N))) :
    sr2lvkprqPar L W η N es = sr2lvkpRamPar S L W η N es := by
  obtain ⟨a, b, d⟩ := sr2lvkpro_words S L hL W hη N es _ hdom le_rfl
  have hr := (sr2lvkprw_run L W η N es a b d).2
  unfold sr2lvkprqPar sr2lvkpRamPar
  congr 1
  funext i
  rw [hr i i.isLt]
  unfold Sr2lvkprvC.fin sr2lvkprpF
  rw [sr2lvkprw_hdr S L hL W hη hdom, sr2lvkprw_grp L W hη N es]

/-- **The `par` contract of the projected kind**: the param procedure writes `sr2lvkpRamPar`. -/
theorem sr2lvkpro_par_meets (S : Sr2NodeSpec) (L : Sr2LaySpec) (hL : Sr2LaySpecOK S L)
    (W : Fin L.nb → Sr2VisWord) {η : ℚ} (hη : 0 ≤ η) {m : ℕ} (har : Sr2Arity S m)
    {P : Program} {p iLam iLog iDiv iPow CL KL : ℕ} {needL : List ℕ → Need}
    (hp : P[p]? = some (sr2lvkprqBody L W η m iLam iLog iDiv iPow))
    (hlog : P[iLog]? = some srLog2Body) (hdiv : P[iDiv]? = some srDivNatBody)
    (hpow : P[iPow]? = some paPow2Body)
    (hlam : ∀ (lim : Limits) (dp N : ℕ) (es : List ℕ) (OUT : ℕ) (μ : ℕ → ℤ),
      es.length = m → S.dom (es.map (srExchRate N)) → (needL [N]).Ok lim OUT dp →
      Meets lim P iLam dp ([(N : ℤ), (OUT : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ))) μ
        (CL * (Nat.log2 N + es.sum + 2) ^ KL)
        (fun _ μ' => sr2lvkdqLamPost L N KL OUT es μ' ∧ ∀ a < OUT, μ' a = μ a))
    (lim : Limits) (dp N : ℕ) (es : List ℕ) (μ : ℕ → ℤ) (PB : ℕ)
    (hdom : S.dom (es.map (srExchRate N)))
    (hneed : (sr2lvkprqNeed L W η KL needL (sr2lvkproVeng L W η) [N]).Ok lim PB dp) :
    Meets lim P p dp ([(N : ℤ), (PB : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ))) μ
      (sr2lvkprqT L W η m CL KL N es)
      (fun _ μ' => Seg μ' PB (sr2lvkpRamPar S L W η N es) ∧ ∀ a < PB, μ' a = μ a) := by
  rw [← sr2lvkpro_par S L hL W hη N es hdom]
  exact sr2lvkprq_par_meets S L W hη har hp hlog hdiv hpow hlam
    (fun N es Wd hdom hW => sr2lvkpro_ok S L hL W hη N es Wd hdom hW) lim dp N es μ PB hdom hneed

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
# Projected visible kind RAM: linear bounds of the geometry (`ModSr2LayVisKindProjRamEdFitB`)

Prefix `sr2lvkpef`. On the domain (`S.dom`, `0 ≤ η`), with `Λ = log₂ N + 1` and the constant
`M = sr2lvkpefM L W η`: `nK, Bt(Gd), nc, t ≤ M Λ` (`sr2lvkpef_lin`), and every repetition width
`RepW x` (`x = sr2lvkprpX L W 0 … 3`) and the class count `Km` are at most the constant
`sr2lvkpefCc L W` (the copies are at most `B`, `sr2lvkprw_kk_le`).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- The constant of the repetition widths. -/
noncomputable def sr2lvkpefCc (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) : ℕ :=
  sr2lvkdB L W * (∑ x ∈ range 4, ∑ g ∈ range L.nb, sr2lvkprpX L W x g + L.nb)

/-- The slope of the linear bounds. -/
noncomputable def sr2lvkpefM (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) : ℕ :=
  sr2lvkdszK L + sr2lvkdszB L W + L.nb * sr2lvkproAt L W η + 1

theorem sr2lvkpef_repW (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) {x : ℕ} (hx : x < 4) :
    sr2lvkpRepW L W η N es (sr2lvkprpX L W x) ≤ sr2lvkpefCc L W := by
  unfold sr2lvkpRepW sr2lvkpefCc
  have h1 : ∑ g ∈ range L.nb, (if sr2lvkpIsP L W g then sr2lvkpKk L W η N es g *
      sr2lvkprpX L W x g else 0) ≤ ∑ g ∈ range L.nb, sr2lvkdB L W * sr2lvkprpX L W x g :=
    sum_le_sum fun g _ => by
      split_ifs
      · exact Nat.mul_le_mul_right _ (sr2lvkprw_kk_le L W η N es g)
      · exact Nat.zero_le _
  rw [← mul_sum] at h1
  have h2 : ∑ g ∈ range L.nb, sr2lvkprpX L W x g ≤ ∑ x ∈ range 4, ∑ g ∈ range L.nb,
      sr2lvkprpX L W x g :=
    single_le_sum (f := fun x => ∑ g ∈ range L.nb, sr2lvkprpX L W x g)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr hx)
  exact h1.trans (Nat.mul_le_mul_left _ (by omega))

theorem sr2lvkpef_Km (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) : sr2lvkpgiKm L W η N es ≤ sr2lvkpefCc L W := by
  unfold sr2lvkpgiKm sr2lvkpefCc
  have h1 : ∑ g ∈ range L.nb, (sr2lvkpgiD L W η N es).ncl g ≤
      ∑ _g ∈ range L.nb, sr2lvkdB L W := sum_le_sum fun g _ => by
    simp only [Sr2lvkprbD.ncl, sr2lvkprjD]
    split_ifs
    · simpa using sr2lvkprw_kk_le L W η N es g
    · simp
  simp only [sum_const, card_range, smul_eq_mul] at h1
  have := Nat.mul_le_mul_left (sr2lvkdB L W) (Nat.le_add_left L.nb
    (∑ x ∈ range 4, ∑ g ∈ range L.nb, sr2lvkprpX L W x g))
  rw [mul_comm] at h1
  omega

theorem sr2lvkpef_Bt (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (N : ℕ) (es : List ℕ) :
    (sr2lvkpGd L W N es).Bt ≤ (sr2lvkdGeoOf L W N es).Bt := by
  unfold Sr2lvkdGeo.Bt Sr2lvkdGeo.NF Sr2lvkdGeo.NO
  refine Nat.add_le_add le_rfl (sum_le_sum fun j _ => ?_)
  unfold Sr2lvkdGeo.wO
  simp only [sr2lvkpGd]
  split_ifs <;> omega

/-- **The linear bounds.** -/
theorem sr2lvkpef_lin {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (W : Fin L.nb → Sr2VisWord) {η : ℚ} (hη : 0 ≤ η) {N : ℕ} {es : List ℕ}
    (hdom : S.dom (sr2lvkdXs N es)) :
    (sr2lvkpGd L W N es).nK ≤ sr2lvkpefM L W η * (Nat.log2 N + 1) ∧
    (sr2lvkpGd L W N es).Bt ≤ sr2lvkpefM L W η * (Nat.log2 N + 1) ∧
    (sr2lvkpGd L W N es).nc ≤ sr2lvkpefM L W η * (Nat.log2 N + 1) ∧
    sr2lvkpT L W η N es ≤ sr2lvkpefM L W η * (Nat.log2 N + 1) := by
  have hK := sr2lvkdsz_nK hL W hdom
  have hB := (sr2lvkpef_Bt L W N es).trans (sr2lvkdsz_Bt hL W hdom)
  have hb := sr2lvkpro_bdI S L hL W hη N es hdom
  have ht : sr2lvkpT L W η N es ≤ L.nb * sr2lvkproV L W η N := by
    rw [← sr2lvkprw_t L W hη N es]
    exact (sr2lvkprv_t_le _ _).trans (sr2lvkpro_sums hb le_rfl).2.2.2.2
  have hnc : (sr2lvkpGd L W N es).nc ≤ Nat.log2 N := Nat.div_le_self _ _
  have eK : (sr2lvkpGd L W N es).nK = (sr2lvkdGeoOf L W N es).nK := rfl
  unfold sr2lvkproV at ht
  unfold sr2lvkpefM
  rw [eK]
  generalize Nat.log2 N = n at *
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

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
# Shared-rows 2.8532298: the projected base is large (`ModSr2LayVisKindProjBig`)

Prefix `sr2lvkpb`. `sr2lvkpb_big`: under the visible core guards, some doubling `p` makes
`sr2lvkpBig` hold at `sr2lvkpM0 · 2^p`, so the least one (`sr2lvkpP`) does, and
`sr2lvkpBig L W (sr2lvkpMB L W)` holds. The per-copy ordinal bits `δ = log₂ kE + 2` grow like
`p` while the margin `M σ / c` grows like `2^p`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- `8 q + D ≤ 4^q β` for some `q`. -/
theorem sr2lvkpb_exists_q {β : ℚ} (hβ : 0 < β) (D : ℚ) :
    ∃ q : ℕ, 8 * (q : ℚ) + D ≤ (2 : ℚ) ^ q * 2 ^ q * β := by
  set m : ℚ := max 8 D
  refine ⟨⌈m / β⌉₊, ?_⟩
  set q := ⌈m / β⌉₊
  have h1 : ((q : ℚ) + 1) ≤ (2 : ℚ) ^ q := by
    have := Nat.lt_two_pow_self (n := q)
    exact_mod_cast this
  have h2 : m / β ≤ q := Nat.le_ceil _
  have hm8 : (8 : ℚ) ≤ m := le_max_left _ _
  have hmD : D ≤ m := le_max_right _ _
  have h3 : m ≤ (2 : ℚ) ^ q * β := by
    have : m / β * β = m := div_mul_cancel₀ m hβ.ne'
    nlinarith
  have hq0 : (0 : ℚ) ≤ q := Nat.cast_nonneg _
  have h2p : (0 : ℚ) < 2 ^ q := by positivity
  nlinarith

section Big

variable (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord)

theorem sr2lvkpb_M0_pos : 0 < sr2lvkpM0 L W := by
  unfold sr2lvkpM0 sr2lvkdM sr2lvkpDp
  exact Nat.mul_pos (prod_pos fun j _ => Nat.mul_pos (Nat.mul_pos (Rat.den_pos _)
    (Rat.den_pos _)) (Rat.den_pos _)) (prod_pos fun j _ => Nat.mul_pos (Rat.den_pos _)
    (Rat.den_pos _))

theorem sr2lvkpb_cq_pos (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    {g : ℕ} (h : g < L.nb) : 0 < sr2lvkpCq L g := by
  rw [sr2lvkpl_cq L h]
  have h1 := (hW ⟨g, h⟩).product.u_pos
  have h2 := (hW ⟨g, h⟩).product.u_lt_c
  have hc : ((W ⟨g, h⟩).prod (L.blk ⟨g, h⟩).s (L.blk ⟨g, h⟩).w (L.blk ⟨g, h⟩).d).c =
      (L.blk ⟨g, h⟩).s.A - (L.blk ⟨g, h⟩).s.X := rfl
  have hσ : (0 : ℚ) < sr2LSlack := by sr2_slack
  linarith

/-- `⌊M x⌋ ≤ M ⌈|x|⌉`. -/
theorem sr2lvkpb_floor_le (M : ℕ) (x : ℚ) : ⌊(M : ℚ) * x⌋₊ ≤ M * ⌈|x|⌉₊ := by
  apply Nat.floor_le_of_le
  push_cast
  exact mul_le_mul_of_nonneg_left ((le_abs_self x).trans (Nat.le_ceil _)) (Nat.cast_nonneg _)

/-- The per-block size constant. -/
noncomputable def sr2lvkpbK (g : Fin L.nb) : ℕ :=
  ⌈|((L.blk g).s.R - (W g).m + (sr2lvkpProjYA L W g.val).2) / sr2lvkpCq L g.val|⌉₊ +
    ⌈|((W g).o - (sr2lvkpProjYA L W g.val).2) / sr2lvkpCq L g.val|⌉₊ +
    ⌈|((W g).o + (sr2lvkpProjYA L W g.val).1) / sr2lvkpCq L g.val|⌉₊

theorem sr2lvkpb_kE_le (M : ℕ) {g : ℕ} (h : g < L.nb) (hP : sr2lvkpIsP L W g = true) :
    sr2lvkpKEAt L W M g ≤ M * ∑ j, sr2lvkpbK L W j + 16 := by
  obtain ⟨b, hb, hd⟩ := sr2lvkpl_isP L W h hP
  have hya := sr2lvkpl_ya L W h hb
  have hK : sr2lvkpbK L W ⟨g, h⟩ ≤ ∑ j, sr2lvkpbK L W j :=
    single_le_sum (f := sr2lvkpbK L W) (fun _ _ => Nat.zero_le _) (mem_univ _)
  have h1 := sr2lvkpb_floor_le M (((L.blk ⟨g, h⟩).s.R - (W ⟨g, h⟩).m + b.extra) / sr2lvkpCq L g)
  have h2 := sr2lvkpb_floor_le M (((W ⟨g, h⟩).o - b.extra) / sr2lvkpCq L g)
  have h3 := sr2lvkpb_floor_le M (((W ⟨g, h⟩).o + b.y) / sr2lvkpCq L g)
  have hK' : sr2lvkpbK L W ⟨g, h⟩ =
      ⌈|((L.blk ⟨g, h⟩).s.R - (W ⟨g, h⟩).m + b.extra) / sr2lvkpCq L g|⌉₊ +
        ⌈|((W ⟨g, h⟩).o - b.extra) / sr2lvkpCq L g|⌉₊ +
        ⌈|((W ⟨g, h⟩).o + b.y) / sr2lvkpCq L g|⌉₊ := by
    simp only [sr2lvkpbK, hya]
  have hM := Nat.mul_le_mul_left M hK
  unfold sr2lvkpKEAt
  rw [sr2lvkpl_lab L W h hb hd M]
  simp only
  rw [hK'] at hM
  have : M * (⌈|((L.blk ⟨g, h⟩).s.R - (W ⟨g, h⟩).m + b.extra) / sr2lvkpCq L g|⌉₊ +
        ⌈|((W ⟨g, h⟩).o - b.extra) / sr2lvkpCq L g|⌉₊ +
        ⌈|((W ⟨g, h⟩).o + b.y) / sr2lvkpCq L g|⌉₊) =
      M * ⌈|((L.blk ⟨g, h⟩).s.R - (W ⟨g, h⟩).m + b.extra) / sr2lvkpCq L g|⌉₊ +
        M * ⌈|((W ⟨g, h⟩).o - b.extra) / sr2lvkpCq L g|⌉₊ +
        M * ⌈|((W ⟨g, h⟩).o + b.y) / sr2lvkpCq L g|⌉₊ := by ring
  omega

/-- `log₂ kE < p + Q` at `M = M0 · 2^p`. -/
theorem sr2lvkpb_log_lt (p : ℕ) {g : ℕ} (h : g < L.nb) (hP : sr2lvkpIsP L W g = true) :
    Nat.log 2 (sr2lvkpKEAt L W (sr2lvkpM0 L W * 2 ^ p) g) <
      p + (sr2lvkpM0 L W * ∑ j, sr2lvkpbK L W j + 16) := by
  set Q := sr2lvkpM0 L W * ∑ j, sr2lvkpbK L W j + 16
  have hk := sr2lvkpb_kE_le L W (sr2lvkpM0 L W * 2 ^ p) h hP
  have hle : sr2lvkpKEAt L W (sr2lvkpM0 L W * 2 ^ p) g ≤ 2 ^ p * Q := by
    have h1 : 1 ≤ 2 ^ p := Nat.one_le_two_pow
    have : sr2lvkpM0 L W * 2 ^ p * ∑ j, sr2lvkpbK L W j + 16 ≤ 2 ^ p * Q := by
      have e : 2 ^ p * Q = 2 ^ p * (sr2lvkpM0 L W * ∑ j, sr2lvkpbK L W j) + 2 ^ p * 16 := by
        simp only [Q]; ring
      rw [e]
      have : sr2lvkpM0 L W * 2 ^ p * ∑ j, sr2lvkpbK L W j =
          2 ^ p * (sr2lvkpM0 L W * ∑ j, sr2lvkpbK L W j) := by ring
      rw [this]
      have : 16 ≤ 2 ^ p * 16 := Nat.le_mul_of_pos_left _ h1
      omega
    omega
  have hQ : Q < 2 ^ Q := Nat.lt_two_pow_self
  have hlt : 2 ^ p * Q < 2 ^ (p + Q) := by
    rw [pow_add]; exact Nat.mul_lt_mul_of_pos_left hQ (by positivity)
  have hk0 : sr2lvkpKEAt L W (sr2lvkpM0 L W * 2 ^ p) g ≠ 0 := by unfold sr2lvkpKEAt; omega
  exact Nat.log_lt_of_lt_pow hk0 (lt_of_le_of_lt hle hlt)

/-- **Some doubling of the dense base is large.** -/
theorem sr2lvkpb_exists (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j)) :
    ∃ p, sr2lvkpBig L W (sr2lvkpM0 L W * 2 ^ p) := by
  set Q := sr2lvkpM0 L W * ∑ j, sr2lvkpbK L W j + 16
  set S : ℚ := ∑ j : Fin L.nb, |sr2lvkpCq L j.val| + 1
  have hσ : (0 : ℚ) < sr2LSlack := by sr2_slack
  have hS : 0 < S := by positivity
  set Cn : ℚ := 2 * Nat.log 2 (L.na 0 + 1) + 384
  obtain ⟨q, hq0⟩ := sr2lvkpb_exists_q (div_pos hσ (by positivity : (0 : ℚ) < 16 * S))
    (4 * Q + 8 + Cn)
  have hq : 16 * (8 * (q : ℚ) + (4 * Q + 8 + Cn)) ≤ (2 : ℚ) ^ q * 2 ^ q * (sr2LSlack / S) := by
    have e : sr2LSlack / (16 * S) = sr2LSlack / S / 16 := by field_simp
    rw [e] at hq0; linarith
  refine ⟨2 * q, fun g h hP => ?_⟩
  have hc := sr2lvkpb_cq_pos L W hW h
  have hcS : sr2lvkpCq L g ≤ S := by
    have := single_le_sum (f := fun j : Fin L.nb => |sr2lvkpCq L j.val|)
      (fun _ _ => abs_nonneg _) (mem_univ ⟨g, h⟩)
    simp only at this
    linarith [le_abs_self (sr2lvkpCq L g)]
  have hlog := sr2lvkpb_log_lt L W (2 * q) h hP
  have hδ : (sr2lvkpDeltaAt L W (sr2lvkpM0 L W * 2 ^ (2 * q)) g : ℚ) ≤ 2 * q + Q + 1 := by
    unfold sr2lvkpDeltaAt
    have : Nat.log 2 (sr2lvkpKEAt L W (sr2lvkpM0 L W * 2 ^ (2 * q)) g) + 2 ≤ 2 * q + Q + 1 := by
      omega
    exact_mod_cast this
  have hM0 : (1 : ℚ) ≤ sr2lvkpM0 L W := by exact_mod_cast sr2lvkpb_M0_pos L W
  have hσc : sr2LSlack / S ≤ sr2LSlack / sr2lvkpCq L g :=
    div_le_div_of_nonneg_left hσ.le hc hcS
  have hpow : ((sr2lvkpM0 L W * 2 ^ (2 * q) : ℕ) : ℚ) = sr2lvkpM0 L W * (2 ^ q * 2 ^ q) := by
    push_cast; ring
  have hbig : (64 * sr2lvkpDeltaAt L W (sr2lvkpM0 L W * 2 ^ (2 * q)) g +
      2 * Nat.log 2 (L.na 0 + 1) + 384 : ℚ) ≤
        ((sr2lvkpM0 L W * 2 ^ (2 * q) : ℕ) : ℚ) * (sr2LSlack / sr2lvkpCq L g) := by
    rw [hpow]
    have h4 : (0 : ℚ) ≤ 2 ^ q * 2 ^ q := by positivity
    have h5 : (2 : ℚ) ^ q * 2 ^ q * (sr2LSlack / S) ≤
        sr2lvkpM0 L W * (2 ^ q * 2 ^ q) * (sr2LSlack / sr2lvkpCq L g) := by
      have h6 : 0 ≤ sr2LSlack / S := (div_pos hσ hS).le
      calc (2 : ℚ) ^ q * 2 ^ q * (sr2LSlack / S)
          ≤ sr2lvkpM0 L W * (2 ^ q * 2 ^ q) * (sr2LSlack / S) := by
            have := mul_le_mul_of_nonneg_right hM0 (mul_nonneg h4 h6)
            linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left hσc (by positivity)
    have : (64 * sr2lvkpDeltaAt L W (sr2lvkpM0 L W * 2 ^ (2 * q)) g +
        2 * Nat.log 2 (L.na 0 + 1) + 384 : ℚ) ≤ 16 * (8 * q + (4 * Q + 8 + Cn)) := by
      simp only [Cn]; linarith
    linarith
  refine ⟨?_, hbig⟩
  obtain ⟨b, hb, -⟩ := sr2lvkpl_isP L W h hP
  obtain ⟨-, -, he, -, -, -⟩ := (hW ⟨g, h⟩).menu b hb
  rw [sr2lvkpl_bits L h, sr2lvkpl_ya L W h hb]
  apply Nat.le_floor
  simp only
  have hδ0 : (0 : ℚ) ≤ sr2lvkpDeltaAt L W (sr2lvkpM0 L W * 2 ^ (2 * q)) g := Nat.cast_nonneg _
  have hl0 : (0 : ℚ) ≤ Nat.log 2 (L.na 0 + 1) := Nat.cast_nonneg _
  have hmono : ((sr2lvkpM0 L W * 2 ^ (2 * q) : ℕ) : ℚ) * (sr2LSlack / sr2lvkpCq L g) ≤
      ((sr2lvkpM0 L W * 2 ^ (2 * q) : ℕ) : ℚ) * (b.extra / sr2lvkpCq L g) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right he hc.le) (Nat.cast_nonneg _)
  linarith

/-- **The projected base is large.** -/
theorem sr2lvkpb_big (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j)) :
    sr2lvkpBig L W (sr2lvkpMB L W) := by
  classical
  have hex := sr2lvkpb_exists L W hW
  unfold sr2lvkpMB sr2lvkpP
  rw [dif_pos hex]
  exact Nat.find_spec hex

end Big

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
# Shared-rows 2.8532298: kind RAM library, the wEdges adapter (`ModSr2LayKindRamLibEdgesAd`)

Prefix `sr2lkrea`. Generic over a bit geometry `g : Sr2lvgPar` stored at `PG`
(`Sr2lkrlParLoc` with explicit table addresses), for the dense and the projected visible kinds.
`sr2lkreaBody iPG`, args `[PG, LOFF, PA, numR, numJ, nP, Wb, EDG, OUTC, SCR]` (as
`sr2lkrePGBody`): if `numR · numJ = 0` it writes the empty edge and class tables
(`EDG = 0`, `CLS = EDG + 1`, `CLS[0] = 0`), else it runs the edge writer `sr2lkrePG_meets`.
The post (`sr2lkrea_meets`) has the family forms of the wEdges contract:
`etup = sr2lkreaEt g sigOf π` (the `dite` of the visible families) and
`cls = sr2lkreaCl g sigOf numR numJ`.
* `sr2lkrea_cls`: `(sr2lvtTups … (sr2lvlLab g sigOf π v₀ j₀)).map (pop, sig) = sr2lkreCls g sigOf`.
* `sr2lkrea_in`: the CSR emptiness test `hIn` of `sr2lkrePG_meets` from `SrListCsr` and
  `Sr2Room` (for any memory that agrees below `BASE`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The edge-tuple map of the visible families. -/
def sr2lkreaEt (g : Sr2lvgPar) (sigOf : ℕ → ℕ → List ℕ) {numR numJ nP : ℕ}
    (π : Fin numJ → Fin nP) (x : Sr2lcEdge numR numJ nP) : ℕ :=
  if h : 0 < numR ∧ 0 < numJ then (sr2lvlLab g sigOf π ⟨0, h.1⟩ ⟨0, h.2⟩).etup x else 0

/-- The class list of the visible families. -/
def sr2lkreaCl (g : Sr2lvgPar) (sigOf : ℕ → ℕ → List ℕ) (numR numJ : ℕ) : List (ℕ × List ℕ) :=
  if 0 < numR ∧ 0 < numJ then sr2lkreCls g sigOf else []

/-- **The classes of the tuple system** are `sr2lkreCls`. -/
theorem sr2lkrea_cls {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (F : Sr2lcFrame numR numJ nP) (rd : Sr2lcRd numI w)
    (ξ : ℕ → ZMod (2 ^ w)) (g : Sr2lvgPar) (sigOf : ℕ → ℕ → List ℕ) (v₀ : Fin numR)
    (j₀ : Fin numJ) :
    (sr2lvtTups inst π F rd ξ (sr2lvlLab g sigOf π v₀ j₀)).map (fun c => (c.pop, c.sig)) =
      sr2lkreCls g sigOf := by
  simp [sr2lvtTups, sr2lkreCls, sr2lvtTup, sr2lvlLab]

/-- **The CSR emptiness test** for any memory that agrees with `μ` below `BASE`. -/
theorem sr2lkrea_in {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w}
    {μ : ℕ → ℤ} (csr : SrListCsr inst μ) {lim : Limits} {BASE POOL : ℕ}
    (hroom : Sr2Room csr lim BASE) {π : Fin numJ → Fin nP}
    (hpool : ∀ j : Fin numJ, μ (POOL + j.val) = ((π j).val : ℤ)) (hPB : POOL + numJ ≤ BASE)
    {μ'' : ℕ → ℤ} (h'' : ∀ a, a < BASE → μ'' a = μ a) :
    (∀ v' : Fin numR, ∀ j : Fin numJ, (inst.L v' j).Nonempty ↔
      μ'' (csr.L_OFF + v'.val * numJ + j.val) < μ'' (csr.L_OFF + v'.val * numJ + j.val + 1)) ∧
    ∀ j : Fin numJ, μ'' (POOL + j.val) = ((π j).val : ℤ) := by
  refine ⟨fun v' j => ?_, fun j => by rw [h'' _ (by have := j.isLt; omega)]; exact hpool j⟩
  have hidx : v'.val * numJ + j.val + 1 ≤ numR * numJ := by
    have := Nat.mul_le_mul_right numJ (show v'.val + 1 ≤ numR from v'.isLt)
    rw [Nat.add_mul, one_mul] at this; have := j.isLt; omega
  have hin : ∀ idx ≤ numR * numJ, sr2stIn csr (csr.L_OFF + idx) := fun idx hi => by
    unfold sr2stIn; omega
  rw [show csr.L_OFF + v'.val * numJ + j.val = csr.L_OFF + (v'.val * numJ + j.val) by ring,
    show csr.L_OFF + (v'.val * numJ + j.val) + 1 = csr.L_OFF + (v'.val * numJ + j.val + 1) by ring,
    h'' _ (hroom.below _ (hin _ (by omega))), h'' _ (hroom.below _ (hin _ hidx)),
    csr.hlOff_mem _ (by omega), csr.hlOff_mem _ hidx, Nat.cast_lt]
  constructor
  · rintro ⟨l, hl⟩
    obtain ⟨p, h1, h2, -⟩ := (csr.hl_mem_iff v' j l).1 hl
    omega
  · intro hlt
    have hp := csr.hl_mem_iff v' j
    have hmono : ∀ a b, a ≤ b → b ≤ numR * numJ → csr.lOff a ≤ csr.lOff b := by
      intro a b hab hb
      induction b with
      | zero => obtain rfl : a = 0 := by omega
                exact le_rfl
      | succ b ih =>
        rcases Nat.eq_or_lt_of_le hab with h | h
        · rw [h]
        · exact le_trans (ih (by omega) (by omega)) (csr.hlOff_mono b (by omega))
    obtain ⟨h0, h1⟩ := hroom.lrange (csr.lOff (v'.val * numJ + j.val))
      (lt_of_lt_of_le hlt (hmono _ _ hidx le_rfl))
    obtain ⟨x, hx⟩ : ∃ x : ZMod (2 ^ w),
        (x.val : ℤ) = μ (csr.L_VAL + csr.lOff (v'.val * numJ + j.val)) := by
      refine ⟨((μ (csr.L_VAL + csr.lOff (v'.val * numJ + j.val))).toNat : ZMod (2 ^ w)), ?_⟩
      have hz : ((μ (csr.L_VAL + csr.lOff (v'.val * numJ + j.val))).toNat : ℤ) <
          ((2 ^ w : ℕ) : ℤ) := by
        rw [Int.toNat_of_nonneg h0]; push_cast; exact h1
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by exact_mod_cast hz), Int.toNat_of_nonneg h0]
    exact ⟨x, (hp x).2 ⟨_, le_rfl, hlt, hx.symm⟩⟩

/-- The adapter. Locals: none beyond the args. -/
def sr2lkreaBody (iPG : ℕ) : Stmt :=
  .ite (v 3 *' v 4 =' k 0)
    (.store (v 7) (k 0) ;; (.store (v 7 +' k 1) (k 0) ;; (.store (v 8) (v 7 +' k 1) ;;
      .set 0 (v 7 +' k 2))))
    (.call iPG [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] 0)

/-- Time of the adapter. -/
def sr2lkreaT (g : Sr2lvgPar) (nb Wb numR numJ : ℕ) : ℕ := sr2lkrePGT g nb Wb numR numJ + 50

theorem sr2lkrea_edges_empty {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (F : Sr2lcFrame numR numJ nP) (h : ¬ (0 < numR ∧ 0 < numJ)) :
    sr2lcEdges inst π F = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun x _ => h ⟨?_, ?_⟩
  · exact Nat.lt_of_le_of_lt (Nat.zero_le _) x.1.isLt
  · exact Nat.lt_of_le_of_lt (Nat.zero_le _) x.2.1.isLt

set_option maxHeartbeats 8000000 in
/-- **The wEdges adapter** on a stored geometry. -/
theorem sr2lkrea_meets {lim : Limits} {P : Program}
    {p d iPG iPow iTop iPairs iRow iStep iCnt iPair iEnt iCopy iAll iDRow iDon iBits iLow iDL iRecv
      iPass : ℕ}
    (hp : P[p]? = some (sr2lkreaBody iPG))
    (hpg : P[iPG]? = some (sr2lkrePGBody iPow iTop)) (hpow : P[iPow]? = some sr2lkrePowBody)
    (htop : P[iTop]? = some (sr2lkreTopBody iPairs iAll iCopy))
    (hpairs : P[iPairs]? = some (sr2lkrePairsBody iRow))
    (hrow : P[iRow]? = some (sr2lkreRowBody iStep))
    (hs : P[iStep]? = some (sr2lkreStepBody iCnt iPair))
    (hcnt : P[iCnt]? = some sr2lkreCntBody) (hpair : P[iPair]? = some (sr2lkrePairBody iEnt))
    (he : P[iEnt]? = some (sr2lkreEntBody iCopy)) (hc : P[iCopy]? = some sr2lkreCopyBody)
    (hall : P[iAll]? = some (sr2lkreDAllBody iDRow))
    (hdrow : P[iDRow]? = some (sr2lkreDRowBody iDon))
    (hdon : P[iDon]? = some (sr2lkreDonBody iBits iLow iDL))
    (hb : P[iBits]? = some sr2lkreBitsBody)
    (hl : P[iLow]? = some sr2lkreLowBody) (hdl : P[iDL]? = some (sr2lkreDLoopBody iRecv))
    (hr : P[iRecv]? = some (sr2lkreRecvBody iPass)) (hps : P[iPass]? = some sr2lkrePassBody)
    {g : Sr2lvgPar} {sigOf : ℕ → ℕ → List ℕ} {nb Wb : ℕ}
    {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (F : Sr2lcFrame numR numJ nP)
    (hF : 0 < numR ∧ 0 < numJ → (sr2lkrlEdgeList inst π g).toFinset = sr2lcEdges inst π F)
    {PG PGE SFT SOT RFT ROT SIGT LOFF PA EDG OUTC SCR : ℕ} {μ : ℕ → ℤ}
    (hPL : Sr2lkrlParLoc μ PG PGE g sigOf nb)
    (h5 : μ (PG + 5) = SFT) (h6 : μ (PG + 6) = SOT) (h7 : μ (PG + 7) = RFT)
    (h8 : μ (PG + 8) = ROT) (h9 : μ (PG + 9) = SIGT) (h11 : PG + 11 ≤ PGE)
    (hTB : SFT + 2 ^ g.nK * g.NF ≤ PGE ∧ SOT + 2 ^ g.nK * g.NO ≤ PGE ∧
      RFT + 2 ^ g.nK * g.NF ≤ PGE ∧ ROT + 2 ^ g.nK * g.NO ≤ PGE ∧
      SIGT + 2 ^ g.nK * 2 ^ g.nK * nb ≤ PGE)
    (hok : g.OK) (hwb : g.nK + g.NF + g.NO ≤ Wb)
    (hword : (((2 * Wb + 3) * 2 ^ (2 * Wb + 2) : ℕ) : ℤ) + (lim.space : ℤ) ≤ lim.word)
    (hIn : ∀ μ'' : ℕ → ℤ, (∀ a, (a < EDG ∨ (sr2lkreEB inst π g nb EDG ≤ a ∧ a < SCR) ∨
        SCR + sr2lkreCellsW g nb Wb ≤ a) → μ'' a = μ a) →
      (∀ v' : Fin numR, ∀ j : Fin numJ, (inst.L v' j).Nonempty ↔
        μ'' (LOFF + v'.val * numJ + j.val) < μ'' (LOFF + v'.val * numJ + j.val + 1)) ∧
      ∀ j : Fin numJ, μ'' (PA + j.val) = ((π j).val : ℤ))
    (hOUT : OUTC < EDG) (hEP : sr2lkreEB inst π g nb EDG ≤ PG) (hPS : PGE ≤ SCR)
    (hsp : SCR + sr2lkreCellsW g nb Wb ≤ lim.space)
    (hLs : LOFF + numR * numJ < lim.space) (hPs : PA + numJ ≤ lim.space)
    (hnR : numR ≤ 2 ^ Wb) (hnP : nP ≤ 2 ^ Wb) (hd : d + 9 < lim.depth) :
    Meets lim P p d [(PG : ℤ), (LOFF : ℤ), (PA : ℤ), (numR : ℤ), (numJ : ℤ), (nP : ℤ), (Wb : ℤ),
        (EDG : ℤ), (OUTC : ℤ), (SCR : ℤ)] μ
      (sr2lkreaT g nb Wb numR numJ) fun res μ' => ∃ CLS END : ℕ, res = (END : ℤ) ∧
        μ' OUTC = (CLS : ℤ) ∧ EDG ≤ CLS ∧ CLS ≤ END ∧ END ≤ sr2lkreEB inst π g nb EDG ∧
        Sr2lcEdgesLoc μ' EDG CLS nb END inst π F (sr2lkreaEt g sigOf π)
          (sr2lkreaCl g sigOf numR numJ) ∧
        (∀ a, (a < EDG ∨ (sr2lkreEB inst π g nb EDG ≤ a ∧ a < SCR) ∨
          SCR + sr2lkreCellsW g nb Wb ≤ a) → a ≠ OUTC → μ' a = μ a) := by
  refine Meets.of_body hp ?_
  unfold sr2lkreaBody sr2lkreaT
  have hEB : EDG + 2 ≤ sr2lkreEB inst π g nb EDG := by unfold sr2lkreEB; omega
  have hspz : (0 : ℤ) ≤ lim.space := Nat.cast_nonneg _
  have hsw : (lim.space : ℤ) + 1 ≤ lim.word := by
    have : (1 : ℤ) ≤ (((2 * Wb + 3) * 2 ^ (2 * Wb + 2) : ℕ) : ℤ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
    linarith
  have hE2 : ((EDG + 2 : ℕ) : ℤ) ≤ lim.space := by
    exact_mod_cast (show EDG + 2 ≤ lim.space by unfold sr2lkreCellsW at hsp; omega)
  push_cast at hE2
  have hOz : (OUTC : ℤ) ≤ lim.space := by linarith
  light_if h1 h2 : (numR : ℤ) * numJ = 0
  · light_store EDG (0 : ℤ)
    light_store (EDG + 1) (0 : ℤ)
    light_store OUTC ((EDG : ℤ) + 1)
    light_set ((EDG : ℤ) + 2)
    have hne : ¬ (0 < numR ∧ 0 < numJ) := fun ⟨a, b⟩ => by
      have : (numR : ℤ) * numJ ≠ 0 := by positivity
      exact this h1
    refine ⟨EDG + 1, EDG + 2, by simp [frame, setLocal], by simp [Function.update_apply],
      by omega, by omega, hEB, fun μ'' hk => ?_, fun a ha hne' => ?_⟩
    · have e0 : μ'' EDG = 0 := by
        rw [hk _ le_rfl (by omega)]; simp [Function.update_apply]; omega
      have e1 : μ'' (EDG + 1) = 0 := by
        rw [hk _ (by omega) (by omega)]; simp [Function.update_apply]; omega
      refine ⟨[], List.nodup_nil, by rw [sr2lkrea_edges_empty inst π F hne]; rfl,
        by rw [e0]; rfl, fun q hq => absurd hq (Nat.not_lt_zero _), ?_, ?_⟩
      · rw [e1]; simp [sr2lkreaCl, hne]
      · intro τ hτ; simp [sr2lkreaCl, hne] at hτ
    · simp only [Function.update_apply]
      split_ifs <;> first | omega | rfl
  · have hpos : 0 < numR ∧ 0 < numJ := by
      constructor <;> (by_contra hc; apply h2; push_neg at hc
                       first | (rw [show numR = 0 by omega]; simp) | (rw [show numJ = 0 by omega]; simp))
    have hPG := sr2lkrePG_meets (lim := lim) (d := d + 1) (μ := μ) hpg hpow htop hpairs hrow hs
      hcnt hpair he hc hall hdrow hdon hb hl hdl hr hps inst π F ⟨0, hpos.1⟩ ⟨0, hpos.2⟩
      (hF hpos) hPL h5 h6 h7 h8 h9 h11 hTB hok hwb hword hIn hOUT hEP hPS hsp hLs hPs hnR hnP
      (by omega)
    light_call hPG with r μ1 hpost
    obtain ⟨CLS, END, hres, hO, hc1, hc2, hc3, hloc, hfr⟩ := hpost
    have het : (sr2lvlLab g sigOf π (⟨0, hpos.1⟩ : Fin numR) (⟨0, hpos.2⟩ : Fin numJ)).etup =
        sr2lkreaEt g sigOf π := by
      funext x; simp only [sr2lkreaEt, dif_pos hpos]
    have hcl : sr2lkreCls g sigOf = sr2lkreaCl g sigOf numR numJ := by
      simp only [sr2lkreaCl, if_pos hpos]
    rw [het, hcl] at hloc
    exact ⟨CLS, END, by simp [frame, setLocal]; exact hres, hO, hc1, hc2, hc3.le, hloc, hfr⟩

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Projected visible kind RAM: the wEdges bridges (`ModSr2LayVisKindProjRamEdB`)

Prefix `sr2lvkpeb`. For the generic adapter `sr2lkrea_meets` on the full geometry
`g = sr2lvkpPar … (sr2lvkpWord φ)` with `sigOf = sr2lvkpSig …`:
* `sr2lvkpeb_hF`: the RAM edge list is the edge set of the projected (affine) frame
  `sr2lvkpFrameOf` (dense edge set `sr2lkrl_edgeList_ok`, transferred by `sr2lvkpi_same`);
* `sr2lvkpeb_etup`, `sr2lvkpeb_cls`: the family's `etup` and `tups.map (pop, sig)` are the
  adapter's `sr2lkreaEt`, `sr2lkreaCl`.
-/

namespace APSPResearch.Modular.SharedRows

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord} {η : ℚ} {N : ℕ}
  {es : List ℕ}

theorem sr2lvkpeb_hF (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (φ : Fin (2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es) → Fin 2) :
    (sr2lkrlEdgeList inst π (sr2lvkpPar L W η N es (sr2lvkpWord L W η N es φ))).toFinset =
      sr2lcEdges inst π (sr2lvkpFrameOf L W η N es π φ) := by
  rw [(sr2lkrl_edgeList_ok inst π _ (sr2lvkpi_par_ok L W η N es _) (sr2lvkpEnt L W η N es)
    (sr2lvkpT L W η N es)).2]
  exact sr2lvkpx_edges inst π (sr2lvkpi_same L W η N es hW (sr2lvkpb_big L W hW) π φ)

theorem sr2lvkpeb_etup {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI w)
    (φ : Fin (2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es) → Fin 2) :
    (sr2lvkpFamAt S L W η N es inst π rd).etup φ =
      sr2lkreaEt (sr2lvkpPar L W η N es (sr2lvkpWord L W η N es φ))
        (fun l₁ l₂ => sr2lvkpSig L W η N es l₁ (sr2lvkpWord L W η N es φ l₁) l₂
          (sr2lvkpWord L W η N es φ l₂)) π := by
  funext x
  simp only [sr2lvkpFamAt, sr2lkreaEt, sr2lvkpLabOf]

theorem sr2lvkpeb_cls {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI w)
    (φ : Fin (2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es) → Fin 2) :
    ((sr2lvkpFamAt S L W η N es inst π rd).tups φ sr2lcξ0).map (fun c => (c.pop, c.sig)) =
      sr2lkreaCl (sr2lvkpPar L W η N es (sr2lvkpWord L W η N es φ))
        (fun l₁ l₂ => sr2lvkpSig L W η N es l₁ (sr2lvkpWord L W η N es φ l₁) l₂
          (sr2lvkpWord L W η N es φ l₂)) numR numJ := by
  simp only [sr2lvkpFamAt, sr2lkreaCl]
  split_ifs with h
  · unfold sr2lvkpLabOf; exact sr2lkrea_cls inst π _ rd _ _ _ _ _
  · rfl

/-- **Labelling soundness** of the dense labelling on the projected frame (for the tuple writer). -/
theorem sr2lvkpeb_lab (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (hdec : ∀ j j' : Fin numJ, π j = π j' → j.val / nP = j'.val / nP → j = j')
    (φ : Fin (2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es) → Fin 2)
    (v₀ : Fin numR) (j₀ : Fin numJ) :
    Sr2lvtLabOK inst π (sr2lvkpFrameOf L W η N es π φ)
        (sr2lvlLab (sr2lvkpPar L W η N es (sr2lvkpWord L W η N es φ))
          (fun l₁ l₂ => sr2lvkpSig L W η N es l₁ (sr2lvkpWord L W η N es φ l₁) l₂
            (sr2lvkpWord L W η N es φ l₂)) π v₀ j₀) ∧
      Sr2lvtRpOK inst π (sr2lvkpFrameOf L W η N es π φ)
        (sr2lvlLab (sr2lvkpPar L W η N es (sr2lvkpWord L W η N es φ))
          (fun l₁ l₂ => sr2lvkpSig L W η N es l₁ (sr2lvkpWord L W η N es φ l₁) l₂
            (sr2lvkpWord L W η N es φ l₂)) π v₀ j₀) := by
  obtain ⟨h1, h2⟩ := sr2lvl_lab_ok inst π _ (sr2lvkpi_par_ok L W η N es _) (sr2lvkpEnt L W η N es)
    (sr2lvkpT L W η N es) (fun l₁ l₂ => sr2lvkpSig L W η N es l₁ (sr2lvkpWord L W η N es φ l₁) l₂
      (sr2lvkpWord L W η N es φ l₂)) v₀ j₀ hdec
  exact sr2lvkpm_lab_xfer inst π (sr2lvkpi_same L W η N es hW (sr2lvkpb_big L W hW) π φ) _ h1 h2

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
# Projected visible kind RAM: the wEdges consumer core (`ModSr2LayVisKindProjRamEdC`)

Prefix `sr2lvkpae`. The code block `sr2lvkpaeCode L W m b` (46 procedures, entry `b`):
the top body, the G library (`sr2lvkpglLib`, at `b + 1`), the edge library
(`sr2lvkpaeELib`, at `b + 26`: the adapter `sr2lkreaBody` and its 18 helpers) and `srLog2Body`
(at `b + 45`).

The body (args `sr2lcArgs ++ [FR, OUTC, EDG] ++ es ++ [PB]`): `PG := PB + np`; the G procedure
writes the full projected geometry at `PG` and returns `SCR = PG + len`;
`Wb := nK + NF + NO + log₂(numR + nP + 1) + 1`; the adapter `sr2lkrea_meets` writes the edge
and class tables at `EDG` (scratch from `SCR`).

**`sr2lvkpae_core`**: the post in the adapter's forms (`sr2lvkpFrameOf`, `sr2lkreaEt`,
`sr2lkreaCl`), with all space and word bounds as hypotheses (the package derives them from the
need, under a restricted space).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The top body. Args `0 N, 1 numR, 2 numI, 3 numJ, 4 2^w, 5–10 csr (9 L_OFF), 11 nP, 12 POOL,
13 SLOTS, 14 FR, 15 OUTC, 16 EDG, 17… es, 17+m PB`: forwards to the inner body. -/
def sr2lvkpaeTop (m iIn : ℕ) : Stmt :=
  .call iIn [v (17 + m), v 14, v 9, v 12, v 1, v 3, v 11, v 16, v 15] 0

/-- The inner body. Args `0 PB, 1 FR, 2 L_OFF, 3 POOL, 4 numR, 5 numJ, 6 nP, 7 EDG, 8 OUTC`;
locals `9 PG, 10 SCR, 11 Wb`. -/
def sr2lvkpaeBody (np iG iLg iE : ℕ) : Stmt :=
  .set 9 (v 0 +' k np) ;;
  .call iG [v 0, v 1, v 9] 10 ;;
  .call iLg [v 4 +' v 6 +' k 1] 11 ;;
  .set 11 (M (v 9) +' M (v 9 +' k 1) +' M (v 9 +' k 3) +' v 11 +' k 1) ;;
  .call iE [v 9, v 2, v 3, v 4, v 5, v 6, v 11, v 7, v 8, v 10] 0

/-- The edge library (entry `b`, 19 procedures). -/
def sr2lvkpaeELib (b : ℕ) : List Stmt :=
  [sr2lkreaBody (b + 1),
   sr2lkrePGBody (b + 2) (b + 3),
   sr2lkrePowBody,
   sr2lkreTopBody (b + 4) (b + 11) (b + 10),
   sr2lkrePairsBody (b + 5),
   sr2lkreRowBody (b + 6),
   sr2lkreStepBody (b + 7) (b + 8),
   sr2lkreCntBody,
   sr2lkrePairBody (b + 9),
   sr2lkreEntBody (b + 10),
   sr2lkreCopyBody,
   sr2lkreDAllBody (b + 12),
   sr2lkreDRowBody (b + 13),
   sr2lkreDonBody (b + 14) (b + 15) (b + 16),
   sr2lkreBitsBody,
   sr2lkreLowBody,
   sr2lkreDLoopBody (b + 17),
   sr2lkreRecvBody (b + 18),
   sr2lkrePassBody]

/-- **The wEdges code block** (entry `b`, 47 procedures). -/
noncomputable def sr2lvkpaeCode (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (m b : ℕ) :
    List Stmt :=
  [sr2lvkpaeTop m (b + 1), sr2lvkpaeBody (sr2lvkprpNp L.nb) (b + 2) (b + 46) (b + 27)] ++
    sr2lvkpglLib L W (b + 2) ++ sr2lvkpaeELib (b + 27) ++ [srLog2Body]

theorem sr2lvkpae_code_len (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (m b : ℕ) :
    (sr2lvkpaeCode L W m b).length = 47 := by
  simp [sr2lvkpaeCode, sr2lvkpglLib, sr2lvkpaeELib]

section Inst

variable (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ) (es : List ℕ)

/-- The edge-writer width. -/
noncomputable def sr2lvkpaeWb (numR nP : ℕ) : ℕ :=
  (sr2lvkpGd L W N es).nK + (sr2lvkpGd L W N es).NF + sr2lvkpgiNO L W η N es +
    Nat.log2 (numR + nP + 1) + 1

/-- The full geometry of the digits. -/
noncomputable abbrev sr2lvkpaeG
    (φ : Fin (2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es) → Fin 2) : Sr2lvgPar :=
  sr2lvkpPar L W η N es (sr2lvkpWord L W η N es φ)

/-- The pair values of the digits. -/
noncomputable abbrev sr2lvkpaeS
    (φ : Fin (2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es) → Fin 2) :
    ℕ → ℕ → List ℕ :=
  fun l₁ l₂ => sr2lvkpSig L W η N es l₁ (sr2lvkpWord L W η N es φ l₁) l₂
    (sr2lvkpWord L W η N es φ l₂)

/-- The time of the core. -/
noncomputable def sr2lvkpaeT (numR numJ nP : ℕ)
    (φ : Fin (2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es) → Fin 2) : ℕ :=
  sr2lvkpgiT L W η N es + srLog2Steps (numR + nP + 1) +
    sr2lkreaT (sr2lvkpaeG L W η N es φ) L.nb (sr2lvkpaeWb L W η N es numR nP) numR numJ + 100

theorem sr2lvkpae_gNO
    (φ : Fin (2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es) → Fin 2) :
    (sr2lvkpaeG L W η N es φ).NO = sr2lvkpgiNO L W η N es ∧
      (sr2lvkpaeG L W η N es φ).nK = (sr2lvkpGd L W N es).nK ∧
      (sr2lvkpaeG L W η N es φ).NF = (sr2lvkpGd L W N es).NF := by
  have h := sr2lvkpgi_par L W η N es (sr2lvkpWord L W η N es φ)
  unfold sr2lvkpaeG
  refine ⟨?_, ?_, ?_⟩
  · rw [← h]; rfl
  · rw [← h]; rfl
  · rw [← h]; rfl

end Inst

theorem sr2lvkpae_ld {μ : ℕ → ℤ} {a : ℤ} {b : ℕ} (h : a = (b : ℤ)) {z : ℤ} (hz : μ b = z) :
    μ a.toNat = z := by
  subst h; simpa using hz

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 20000 in
/-- The wEdges inner body. -/
theorem sr2lvkpae_inner {S : Sr2NodeSpec} {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord}
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j)) {η : ℚ} {N : ℕ}
    {lim : Limits} {Q : Program} {b dp m : ℕ}
    (hQ : ∀ i < 47, Q[b + i]? = (sr2lvkpaeCode L W m b)[i]?) (hd : dp + 11 < lim.depth)
    {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) {π : Fin numJ → Fin nP} {POOL SLOTS FR OUTC EDG PB : ℕ}
    (es : List ℕ)
    (φ : Fin (2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es) → Fin 2)
    {lim0 : Limits} (hroom : Sr2Room csr lim0 OUTC)
    (hpool : ∀ j : Fin numJ, μ (POOL + j.val) = ((π j).val : ℤ)) (hPB : POOL + numJ ≤ OUTC)
    (hdig : Sr2lcDigitsAt μ FR (sr2lcDigits φ))
    (hFR : FR + 2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es ≤ OUTC) (hOE : OUTC < EDG)
    (hseg : Seg μ PB (sr2lvkpRamPar S L W η N es))
    (hEB : sr2lkreEB inst π (sr2lvkpaeG L W η N es φ) L.nb EDG ≤ PB)
    (hlimG : Sr2lvkpgiLim lim L W η N es PB FR (PB + sr2lvkprpNp L.nb))
    (hsp : PB + sr2lvkprpNp L.nb + sr2lvkpgiLen L W η N es +
      sr2lkreCellsW (sr2lvkpaeG L W η N es φ) L.nb (sr2lvkpaeWb L W η N es numR nP) ≤ lim.space)
    (hword : (((2 * sr2lvkpaeWb L W η N es numR nP + 3) *
      2 ^ (2 * sr2lvkpaeWb L W η N es numR nP + 2) : ℕ) : ℤ) + lim.space ≤ lim.word) :
    Meets lim Q (b + 1) dp
      [(PB : ℤ), (FR : ℤ), (csr.L_OFF : ℤ), (POOL : ℤ), (numR : ℤ), (numJ : ℤ), (nP : ℤ),
        (EDG : ℤ), (OUTC : ℤ)] μ
      (sr2lvkpaeT L W η N es numR numJ nP φ)
      (fun res μ' => ∃ CLS END : ℕ, res = (END : ℤ) ∧ μ' OUTC = (CLS : ℤ) ∧ EDG ≤ CLS ∧
        CLS ≤ END ∧ END ≤ PB ∧
        Sr2lcEdgesLoc μ' EDG CLS L.nb END inst π (sr2lvkpFrameOf L W η N es π φ)
          (sr2lkreaEt (sr2lvkpaeG L W η N es φ) (sr2lvkpaeS L W η N es φ) π)
          (sr2lkreaCl (sr2lvkpaeG L W η N es φ) (sr2lvkpaeS L W η N es φ) numR numJ) ∧
        (∀ a < EDG, a ≠ OUTC → μ' a = μ a)) := by
  have gQ : ∀ i (hi : i < 47), Q[b + i]? = some ((sr2lvkpaeCode L W m b)[i]'(by
      rw [sr2lvkpae_code_len]; exact hi)) :=
    fun i hi => by rw [hQ i hi, List.getElem?_eq_getElem]
  have q0 : Q[b + 1]? = some (sr2lvkpaeBody (sr2lvkprpNp L.nb) (b + 2) (b + 46) (b + 27)) :=
    gQ 1 (by norm_num)
  have qG : ∀ i < 25, Q[b + 2 + i]? = (sr2lvkpglLib L W (b + 2))[i]? := fun i hi => by
    rw [show b + 2 + i = b + (2 + i) by omega, hQ _ (by omega)]
    unfold sr2lvkpaeCode
    rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by simp <;> omega),
      List.getElem?_append_left (by simp [sr2lvkpglLib]; omega)]
    simp
  have qE : ∀ i < 19, Q[b + 27 + i]? = (sr2lvkpaeELib (b + 27))[i]? := fun i hi => by
    rw [show b + 27 + i = b + (27 + i) by omega, hQ _ (by omega)]
    unfold sr2lvkpaeCode
    rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by simp <;> omega),
      List.getElem?_append_right (by simp [sr2lvkpglLib] <;> omega),
      List.getElem?_append_left (by simp [sr2lvkpglLib, sr2lvkpaeELib]; omega)]
    · simp only [sr2lvkpglLib, List.length_cons, List.length_nil]
      congr 1; omega
    all_goals simp [sr2lvkpglLib] <;> omega
  have gE : ∀ i (hi : i < 19), Q[b + 27 + i]? = some ((sr2lvkpaeELib (b + 27))[i]'(by
      simp [sr2lvkpaeELib]; omega)) := fun i hi => by
    rw [qE i hi, List.getElem?_eq_getElem]
  have qLg : Q[b + 46]? = some srLog2Body := by
    rw [hQ 46 (by norm_num)]; simp [sr2lvkpaeCode, sr2lvkpglLib, sr2lvkpaeELib]
  have e0 : Q[b + 27]? = some (sr2lkreaBody (b + 27 + 1)) := gE 0 (by norm_num)
  have e1 := gE 1 (by norm_num); have e2 := gE 2 (by norm_num); have e3 := gE 3 (by norm_num)
  have e4 := gE 4 (by norm_num); have e5 := gE 5 (by norm_num); have e6 := gE 6 (by norm_num)
  have e7 := gE 7 (by norm_num); have e8 := gE 8 (by norm_num); have e9 := gE 9 (by norm_num)
  have e10 := gE 10 (by norm_num); have e11 := gE 11 (by norm_num)
  have e12 := gE 12 (by norm_num); have e13 := gE 13 (by norm_num)
  have e14 := gE 14 (by norm_num); have e15 := gE 15 (by norm_num)
  have e16 := gE 16 (by norm_num); have e17 := gE 17 (by norm_num)
  have e18 := gE 18 (by norm_num)
  simp only [sr2lvkpaeELib, List.getElem_cons_succ, List.getElem_cons_zero] at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18
  -- names
  set g := sr2lvkpaeG L W η N es φ with hg
  set sg := sr2lvkpaeS L W η N es φ with hsg
  obtain ⟨hgNO, hgK, hgF⟩ := sr2lvkpae_gNO L W η N es φ
  rw [← hg] at hgNO hgK hgF
  obtain ⟨PG, hPG⟩ : ∃ x, x = PB + sr2lvkprpNp L.nb := ⟨_, rfl⟩
  rw [← hPG] at hlimG hsp
  obtain ⟨Wb, hWb⟩ : ∃ x, x = sr2lvkpaeWb L W η N es numR nP := ⟨_, rfl⟩
  rw [← hWb] at hsp hword
  obtain ⟨len, hlen⟩ : ∃ x, x = sr2lvkpgiLen L W η N es := ⟨_, rfl⟩
  rw [← hlen] at hsp
  have hEBge : EDG ≤ sr2lkreEB inst π g L.nb EDG := by unfold sr2lkreEB; omega
  have hEPG : sr2lkreEB inst π g L.nb EDG ≤ PG := by omega
  have hspE : PG + len + sr2lkreCellsW g L.nb Wb ≤ lim.space := hsp
  have hOP : OUTC < PG := by omega
  have hspz : (0 : ℤ) ≤ lim.space := Nat.cast_nonneg _
  have hsw : (lim.space : ℤ) ≤ lim.word := by
    have : (0 : ℤ) ≤ (((2 * Wb + 3) * 2 ^ (2 * Wb + 2) : ℕ) : ℤ) := Nat.cast_nonneg _
    linarith
  refine Meets.of_body q0 ?_
  unfold sr2lvkpaeBody sr2lvkpaeT
  rw [← hg, ← hWb]
  -- PG
  have hnp32 : 32 ≤ sr2lvkprpNp L.nb := by unfold sr2lvkprpNp; omega
  have hPGz : (PG : ℤ) = PB + ((sr2lvkprpNp L.nb : ℕ) : ℤ) := by rw [hPG]; push_cast; ring
  have hPGs : (PG : ℤ) ≤ lim.space := by exact_mod_cast (show PG ≤ lim.space by omega)
  have hPBw : (PB : ℤ) + ((sr2lvkprpNp L.nb : ℕ) : ℤ) ≤ lim.word := by
    have : (PB : ℤ) + ((sr2lvkprpNp L.nb : ℕ) : ℤ) ≤ lim.space := by
      exact_mod_cast (show PB + sr2lvkprpNp L.nb ≤ lim.space by omega)
    linarith
  light_set (PG : ℤ) using hPGz, hPBw
  -- the geometry
  have hGl := sr2lvkpgl_meets (P := Q) (b := b + 2) (d := dp + 1) qG (by omega) φ hseg hdig hlimG
  rw [← hlen] at hGl
  light_call hGl with r1 μ1 ⟨rfl, hPL, hk1, hTabs⟩
  obtain ⟨t5, t6, t7, t8, t9⟩ := hTabs
  have hk1' : ∀ a < PG, μ1 a = μ a := fun a ha => hk1 a (Or.inl ha)
  -- log2
  obtain ⟨n0, hn0⟩ : ∃ x, x = numR + nP + 1 := ⟨_, rfl⟩
  have eWb : Wb = g.nK + g.NF + g.NO + Nat.log2 n0 + 1 := by
    rw [hWb, hn0, hgNO, hgK, hgF]; rfl
  have hn0lt : n0 < 2 ^ (Nat.log2 n0 + 1) := Nat.lt_log2_self
  have h2W : 2 ^ (Nat.log2 n0 + 1) ≤ 2 ^ Wb := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hBig : 2 ^ (Wb + 1) ≤ (2 * Wb + 3) * 2 ^ (2 * Wb + 2) :=
    (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (Nat.le_mul_of_pos_left _ (by omega))
  have hn0z : ((2 * n0 + 2 : ℕ) : ℤ) ≤ lim.word := by
    have e1 : 2 * n0 + 2 ≤ 2 ^ (Wb + 1) := by rw [pow_succ]; omega
    have : ((2 * n0 + 2 : ℕ) : ℤ) ≤ (((2 * Wb + 3) * 2 ^ (2 * Wb + 2) : ℕ) : ℤ) := by
      exact_mod_cast e1.trans hBig
    linarith
  have hLg := srLog2_meets (lim := lim) (P := Q) (d := dp + 1) (n := n0) (μ := μ1) qLg
    (by rw [hn0]; omega) hn0z
  have hn0e : ((numR : ℤ) + nP + 1) = (n0 : ℤ) := by rw [hn0]; push_cast; ring
  have hT0 : (srLog2Steps n0 : ℤ) = (srLog2Steps (1 + numR + nP) : ℤ) := by
    rw [hn0]; congr 2; omega
  light_call hLg using hn0e, hT0 with r2 μ2 ⟨rfl, rfl⟩
  -- Wb
  obtain ⟨SFT, SOT, RFT, ROT, SIGT, a0, a1, -, a3, -⟩ := hPL.at
  replace a0 : μ2 PG = (g.nK : ℤ) := a0
  replace a1 : μ2 (PG + 1) = (g.NF : ℤ) := a1
  replace a3 : μ2 (PG + 3) = (g.NO : ℤ) := a3
  have l0 := sr2lvkpae_ld (μ := μ2) (a := (PG : ℤ)) (b := PG) rfl a0
  have l1 := sr2lvkpae_ld (μ := μ2) (a := (PG : ℤ) + 1) (b := PG + 1) (by push_cast; ring) a1
  have l3 := sr2lvkpae_ld (μ := μ2) (a := (PG : ℤ) + 3) (b := PG + 3) (by push_cast; ring) a3
  have hWbz : (Wb : ℤ) = (g.nK : ℤ) + g.NF + g.NO + (Nat.log2 n0 : ℤ) + 1 := by
    rw [eWb]; push_cast; ring
  have hWbw : (Wb : ℤ) ≤ lim.word := by
    have : ((Wb : ℕ) : ℤ) ≤ (((2 * Wb + 3) * 2 ^ (2 * Wb + 2) : ℕ) : ℤ) := by
      exact_mod_cast (show Wb ≤ (2 * Wb + 3) * 2 ^ (2 * Wb + 2) by
        have : Wb < 2 ^ (2 * Wb + 2) := lt_of_lt_of_le Nat.lt_two_pow_self
          (Nat.pow_le_pow_right (by norm_num) (by omega))
        nlinarith)
    linarith
  have hLen : len = 11 + sr2lvkdtlTT (2 ^ (sr2lvkpGd L W N es).nK) (sr2lvkpGd L W N es).NF
      (sr2lvkpgiNO L W η N es) + sr2lvkpgiW L W η N es +
      2 ^ (sr2lvkpGd L W N es).nK * 2 ^ (sr2lvkpGd L W N es).nK * L.nb +
      (sr2lvkpruList L W).length + sr2lvkpraLen L.nb +
      ((sr2lvkpGd L W N es).Bt + 1) * ((sr2lvkpGd L W N es).Bt + 1) +
      sr2lvkpgiW L W η N es := by rw [hlen]; rfl
  have h11 : 11 ≤ len := by rw [hLen]; omega
  have hPG1 : (PG : ℤ) + 1 < lim.space := by exact_mod_cast (show PG + 1 < lim.space by omega)
  have hPG3 : (PG : ℤ) + 3 < lim.space := by exact_mod_cast (show PG + 3 < lim.space by omega)
  have hPG0 : (PG : ℤ) < lim.space := by exact_mod_cast (show PG < lim.space by omega)
  light_set (Wb : ℤ) using l0, l1, l3, a0, a1, a3, hWbz, hPG0, hPG1, hPG3, hWbw
  -- the edges
  have hTT : sr2lvkdtlTT (2 ^ (sr2lvkpGd L W N es).nK) (sr2lvkpGd L W N es).NF
      (sr2lvkpgiNO L W η N es) = 2 * (2 ^ (sr2lvkpGd L W N es).nK * (sr2lvkpGd L W N es).NF) +
        2 * (2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpgiNO L W η N es) := rfl
  have hnR : numR ≤ 2 ^ Wb := by omega
  have hnPW : nP ≤ 2 ^ Wb := by omega
  have hLs : csr.L_OFF + numR * numJ < OUTC :=
    hroom.below _ (by unfold sr2stIn; omega)
  have hE := sr2lkrea_meets (lim := lim) (P := Q) (d := dp + 1) e0 e1 e2 e3 e4 e5 e6 e7 e8 e9
    e10 e11 e12 e13 e14 e15 e16 e17 e18 (g := g) (sigOf := sg) (nb := L.nb) (Wb := Wb) inst π
    (sr2lvkpFrameOf L W η N es π φ) (fun _ => sr2lvkpeb_hF hW inst π φ)
    (PG := PG) (PGE := PG + len) (SFT := PG + 11)
    (SOT := PG + 11 + 2 ^ (sr2lvkpGd L W N es).nK * (sr2lvkpGd L W N es).NF)
    (RFT := PG + 11 + 2 ^ (sr2lvkpGd L W N es).nK * (sr2lvkpGd L W N es).NF +
      2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpgiNO L W η N es)
    (ROT := PG + 11 + 2 ^ (sr2lvkpGd L W N es).nK * (sr2lvkpGd L W N es).NF +
      2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpgiNO L W η N es +
      2 ^ (sr2lvkpGd L W N es).nK * (sr2lvkpGd L W N es).NF)
    (SIGT := PG + 11 + sr2lvkdtlTT (2 ^ (sr2lvkpGd L W N es).nK) (sr2lvkpGd L W N es).NF
      (sr2lvkpgiNO L W η N es) + sr2lvkpgiW L W η N es)
    (LOFF := csr.L_OFF) (PA := POOL) (EDG := EDG) (OUTC := OUTC) (SCR := PG + len) (μ := μ2)
    hPL t5 t6 t7 t8 t9 (by rw [hLen]; omega)
    (by rw [hgK, hgF, hgNO, hLen, hTT]; omega)
    (sr2lvkpi_par_ok L W η N es _) (by rw [eWb]; omega) hword
    (fun μ'' h'' => sr2lkrea_in csr hroom hpool hPB fun a ha => by
      rw [h'' a (Or.inl (by omega)), hk1' a (by omega)])
    hOE hEPG le_rfl hspE (by omega) (by omega) hnR hnPW (by omega)
  light_call hE with r3 μ3
    ⟨CLS, END, hr3, hC, hEC, hCE, hEE, hloc, hk3⟩
  exact ⟨CLS, END, hr3, hC, hEC, hCE, by omega, hloc, fun a ha hne =>
    (hk3 a (Or.inl ha) hne).trans (hk1' a (by omega))⟩

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 20000 in
/-- **The wEdges core.** -/
theorem sr2lvkpae_core {S : Sr2NodeSpec} {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord}
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j)) {η : ℚ} {N : ℕ}
    {lim : Limits} {Q : Program} {b dp m : ℕ}
    (hQ : ∀ i < 47, Q[b + i]? = (sr2lvkpaeCode L W m b)[i]?) (hd : dp + 12 < lim.depth)
    {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) {π : Fin numJ → Fin nP} {POOL SLOTS FR OUTC EDG PB : ℕ}
    (es : List ℕ) (hm : es.length = m)
    (φ : Fin (2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es) → Fin 2)
    {lim0 : Limits} (hroom : Sr2Room csr lim0 OUTC)
    (hpool : ∀ j : Fin numJ, μ (POOL + j.val) = ((π j).val : ℤ)) (hPB : POOL + numJ ≤ OUTC)
    (hdig : Sr2lcDigitsAt μ FR (sr2lcDigits φ))
    (hFR : FR + 2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es ≤ OUTC) (hOE : OUTC < EDG)
    (hseg : Seg μ PB (sr2lvkpRamPar S L W η N es))
    (hEB : sr2lkreEB inst π (sr2lvkpaeG L W η N es φ) L.nb EDG ≤ PB)
    (hlimG : Sr2lvkpgiLim lim L W η N es PB FR (PB + sr2lvkprpNp L.nb))
    (hsp : PB + sr2lvkprpNp L.nb + sr2lvkpgiLen L W η N es +
      sr2lkreCellsW (sr2lvkpaeG L W η N es φ) L.nb (sr2lvkpaeWb L W η N es numR nP) ≤ lim.space)
    (hword : (((2 * sr2lvkpaeWb L W η N es numR nP + 3) *
      2 ^ (2 * sr2lvkpaeWb L W η N es numR nP + 2) : ℕ) : ℤ) + lim.space ≤ lim.word) :
    Meets lim Q b dp
      (sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (OUTC : ℤ), (EDG : ℤ)] ++
        es.map (fun e : ℕ => (e : ℤ)) ++ [((PB : ℕ) : ℤ)]) μ
      (sr2lvkpaeT L W η N es numR numJ nP φ + 50)
      (fun res μ' => ∃ CLS END : ℕ, res = (END : ℤ) ∧ μ' OUTC = (CLS : ℤ) ∧ EDG ≤ CLS ∧
        CLS ≤ END ∧ END ≤ PB ∧
        Sr2lcEdgesLoc μ' EDG CLS L.nb END inst π (sr2lvkpFrameOf L W η N es π φ)
          (sr2lkreaEt (sr2lvkpaeG L W η N es φ) (sr2lvkpaeS L W η N es φ) π)
          (sr2lkreaCl (sr2lvkpaeG L W η N es φ) (sr2lvkpaeS L W η N es φ) numR numJ) ∧
        (∀ a < EDG, a ≠ OUTC → μ' a = μ a)) := by
  have hin := sr2lvkpae_inner (S := S) hW (lim := lim) (Q := Q) (b := b) (dp := dp + 1) (m := m)
    (SLOTS := 0)
    hQ (by omega) csr es φ hroom hpool hPB hdig hFR hOE hseg hEB hlimG hsp hword
  have q0 : Q[b]? = some (sr2lvkpaeTop m (b + 1)) := by
    have h0 := hQ 0 (by norm_num)
    simpa [sr2lvkpaeCode] using h0
  refine Meets.of_body q0 ?_
  unfold sr2lvkpaeTop
  set vals := sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (OUTC : ℤ), (EDG : ℤ)] ++
    es.map (fun e : ℕ => (e : ℤ)) ++ [((PB : ℕ) : ℤ)] with hvals
  have h14 := sr2lkrw_args_len csr N nP POOL SLOTS
  have fA : ∀ i < 14, frame vals i = (sr2lcArgs csr N nP POOL SLOTS).getD i 0 := fun i hi => by
    simp only [hvals, frame, List.getD_eq_getElem?_getD]
    rw [List.append_assoc, List.append_assoc, List.getElem?_append_left (by omega)]
  have hFR' : frame vals 14 = (FR : ℤ) := by
    simp only [hvals, frame, List.getD_eq_getElem?_getD]
    rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by omega), h14]
    simp
  have hOC : frame vals 15 = (OUTC : ℤ) := by
    simp only [hvals, frame, List.getD_eq_getElem?_getD]
    rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by omega), h14]
    simp
  have hED : frame vals 16 = (EDG : ℤ) := by
    simp only [hvals, frame, List.getD_eq_getElem?_getD]
    rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by omega), h14]
    simp
  have hPBv : frame vals (17 + m) = (PB : ℤ) := by
    simp only [frame, List.getD_eq_getElem?_getD]
    rw [hvals, List.getElem?_append_right (by simp [h14, hm]; omega)]
    simp [h14, hm]
    rw [show 17 + m - (14 + (m + 1 + 1 + 1)) = 0 by omega]; rfl
  have hR : frame vals 1 = (numR : ℤ) := by rw [fA 1 (by norm_num)]; simp [sr2lcArgs]
  have hJ : frame vals 3 = (numJ : ℤ) := by rw [fA 3 (by norm_num)]; simp [sr2lcArgs]
  have hLO : frame vals 9 = (csr.L_OFF : ℤ) := by
    rw [fA 9 (by norm_num)]; simp [sr2lcArgs, sr2stCsrArgs]
  have hnP : frame vals 11 = (nP : ℤ) := by
    rw [fA 11 (by norm_num)]; simp [sr2lcArgs, sr2stCsrArgs]
  have hPl : frame vals 12 = (POOL : ℤ) := by
    rw [fA 12 (by norm_num)]; simp [sr2lcArgs, sr2stCsrArgs]
  -- word bounds of the forwarded values
  have hEBge : EDG ≤ sr2lkreEB inst π (sr2lvkpaeG L W η N es φ) L.nb EDG := by
    unfold sr2lkreEB; omega
  have hLs : csr.L_OFF + numR * numJ < OUTC := hroom.below _ (by unfold sr2stIn; omega)
  obtain ⟨Wb, hWb⟩ : ∃ x, x = sr2lvkpaeWb L W η N es numR nP := ⟨_, rfl⟩
  rw [← hWb] at hword
  have hn0 : numR + nP + 1 < 2 ^ Wb := by
    have h1 : numR + nP + 1 < 2 ^ (Nat.log2 (numR + nP + 1) + 1) := Nat.lt_log2_self
    have h2 : 2 ^ (Nat.log2 (numR + nP + 1) + 1) ≤ 2 ^ Wb :=
      Nat.pow_le_pow_right (by norm_num) (by rw [hWb]; unfold sr2lvkpaeWb; omega)
    omega
  have hBig : 2 ^ Wb ≤ (2 * Wb + 3) * 2 ^ (2 * Wb + 2) :=
    (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (Nat.le_mul_of_pos_left _ (by omega))
  have hW1 : ((numR + nP + 1 : ℕ) : ℤ) ≤ lim.word := by
    have : ((numR + nP + 1 : ℕ) : ℤ) ≤ (((2 * Wb + 3) * 2 ^ (2 * Wb + 2) : ℕ) : ℤ) := by
      exact_mod_cast (show numR + nP + 1 ≤ (2 * Wb + 3) * 2 ^ (2 * Wb + 2) by omega)
    have : (0 : ℤ) ≤ lim.space := Nat.cast_nonneg _
    linarith
  have hW2 : ((PB + sr2lvkprpNp L.nb : ℕ) : ℤ) ≤ lim.word := by
    have : ((PB + sr2lvkprpNp L.nb : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (by omega)
    have : (0 : ℤ) ≤ (((2 * Wb + 3) * 2 ^ (2 * Wb + 2) : ℕ) : ℤ) := Nat.cast_nonneg _
    linarith
  push_cast at hW1 hW2
  have hJw : (numJ : ℤ) ≤ lim.word := by
    have : numJ ≤ PB + sr2lvkprpNp L.nb := by omega
    have : (numJ : ℤ) ≤ ((PB + sr2lvkprpNp L.nb : ℕ) : ℤ) := by exact_mod_cast this
    push_cast at this; linarith
  have hle : ∀ x, x ≤ PB + sr2lvkprpNp L.nb → (x : ℤ) ≤ lim.word := fun x hx => by
    have : (x : ℤ) ≤ ((PB + sr2lvkprpNp L.nb : ℕ) : ℤ) := by exact_mod_cast hx
    push_cast at this; linarith
  have wE := hle EDG (by omega)
  have wO := hle OUTC (by omega)
  have wF := hle FR (by omega)
  have wL := hle csr.L_OFF (by omega)
  have wP := hle POOL (by omega)
  have wB := hle PB (by omega)
  have wR : (numR : ℤ) ≤ lim.word := by linarith
  have wN : (nP : ℤ) ≤ lim.word := by linarith
  have hPBv2 : vals[17 + m]?.getD 0 = (PB : ℤ) := by simpa [frame] using hPBv
  have ghFR := by simpa [frame] using hFR'
  have ghLO := by simpa [frame] using hLO
  have ghPl := by simpa [frame] using hPl
  have ghR := by simpa [frame] using hR
  have ghJ := by simpa [frame] using hJ
  have ghnP := by simpa [frame] using hnP
  have ghED := by simpa [frame] using hED
  have ghOC := by simpa [frame] using hOC
  light_head
  refine Ends.callToThen hin ?_ ?_ ?_ ?_
  · rintro r μ' hpost; light_skip; exact hpost
  · light_side [hPBv, hPBv2, hFR', hLO, hPl, hR, hJ, hnP, hED, hOC, ghFR, ghLO, ghPl, ghR, ghJ, ghnP, ghED, ghOC]
  · omega
  · light_time [hPBv, hPBv2, hFR', hLO, hPl, hR, hJ, hnP, hED, hOC, ghFR, ghLO, ghPl, ghR, ghJ, ghnP, ghED, ghOC]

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
# Projected visible kind RAM: the cells of the wEdges fit (`ModSr2LayVisKindProjRamEdFitC`)

Prefix `sr2lvkpef`. The φ-free extents of the wEdges core, as a shape over atoms:
* `sr2lvkpefXS` (`= sr2lvkpefPS atoms`): what must fit in the restricted space above the param
  block (G block, its tables, the `Sr2lvkpgiLim` space fields, the adapter scratch);
* `sr2lvkpefXW` (`= sr2lvkpefPW atoms`): the word excesses (`2^{2Wb+2}`, `2^{Bt+1}`, `2^W`, …).
`sr2lvkpef_P_le`: if every atom is at most `Z ≥ 1`, then `PS + PW ≤ 200 Z⁴`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- The space shape. Atoms: `nT = 2^nK`, `NF`, `NO` (= `giNO`), `W` (= `giW`), `CDL`, `pra`, `Bt`,
`p0, FO0, Km, t, nc, p2, p3`, `PY·PA`, `Wb`, `PFO = 2^{FF+FO}`, `nb`. -/
def sr2lvkpefPS (nT NF NO W CDL pra Bt p0 FO0 Km t nc p2 p3 PY PA Wb PFO nb : ℕ) : ℕ :=
  (11 + (2 * (nT * NF) + 2 * (nT * NO)) + W + nT * nT * nb + CDL + pra + (Bt + 1) * (Bt + 1) +
      W) + p0 + nT * nT + FO0 + Km + t + nc + p0 + p2 + p3 + PY * PA +
    (2 * Wb + 3 + (2 * Wb + 8 + nT * nT + (1 + nb) * (nT * (nT * PFO))))

/-- The word shape. Atoms: `Wb`, `P2W = 2^{2Wb+2}`, `PB = 2^{Bt+1}`, `nc`, `Bt`, `PY = 2^Ym`,
`PA = 2^Am`, `PW = 2^W`, `nT`, `nK`, `ru`. -/
def sr2lvkpefPW (Wb P2W PB nc Bt PY PA PW nT nK ru : ℕ) : ℕ :=
  (2 * Wb + 3) * P2W + (2 * PB + (nc + 1) * Bt + (nc + 1) + 1) + 2 * PY + 2 * PA + PW +
    (nT + nK + 1) + ru

theorem sr2lvkpef_P_le {nT NF NO W CDL pra Bt p0 FO0 Km t nc p2 p3 PY PA Wb PFO nb P2W PB PW nK
    ru Z : ℕ} (h1 : nT ≤ Z) (h2 : NF ≤ Z) (h3 : NO ≤ Z) (h4 : W ≤ Z) (h5 : CDL ≤ Z)
    (h6 : pra ≤ Z) (h7 : Bt ≤ Z) (h8 : p0 ≤ Z) (h9 : FO0 ≤ Z) (h10 : Km ≤ Z) (h11 : t ≤ Z)
    (h12 : nc ≤ Z) (h13 : p2 ≤ Z) (h14 : p3 ≤ Z) (h15 : PY ≤ Z) (h16 : PA ≤ Z) (h17 : Wb ≤ Z)
    (h18 : PFO ≤ Z) (h19 : nb ≤ Z) (h20 : P2W ≤ Z) (h21 : PB ≤ Z) (h22 : PW ≤ Z) (h23 : nK ≤ Z)
    (h24 : ru ≤ Z) (hZ : 1 ≤ Z) :
    sr2lvkpefPS nT NF NO W CDL pra Bt p0 FO0 Km t nc p2 p3 PY PA Wb PFO nb +
      sr2lvkpefPW Wb P2W PB nc Bt PY PA PW nT nK ru ≤ 200 * Z ^ 4 := by
  have q2 : Z ≤ Z * Z := Nat.le_mul_of_pos_left Z hZ
  have q3 : Z * Z ≤ Z * (Z * Z) := Nat.le_mul_of_pos_left _ hZ
  have q4 : Z * (Z * Z) ≤ Z * (Z * (Z * Z)) := Nat.le_mul_of_pos_left _ hZ
  have e4 : Z ^ 4 = Z * (Z * (Z * Z)) := by ring
  have m1 : nT * NF ≤ Z * Z := Nat.mul_le_mul h1 h2
  have m2 : nT * NO ≤ Z * Z := Nat.mul_le_mul h1 h3
  have m3 : nT * nT * nb ≤ Z * (Z * Z) := by
    have := Nat.mul_le_mul (Nat.mul_le_mul h1 h1) h19
    rw [show Z * Z * Z = Z * (Z * Z) by ring] at this; exact this
  have m4 : (Bt + 1) * (Bt + 1) ≤ 4 * (Z * Z) := by
    have := Nat.mul_le_mul (show Bt + 1 ≤ 2 * Z by omega) (show Bt + 1 ≤ 2 * Z by omega)
    rw [show 2 * Z * (2 * Z) = 4 * (Z * Z) by ring] at this; exact this
  have m5 : nT * nT ≤ Z * Z := Nat.mul_le_mul h1 h1
  have m6 : PY * PA ≤ Z * Z := Nat.mul_le_mul h15 h16
  have m7 : (1 + nb) * (nT * (nT * PFO)) ≤ 2 * (Z * (Z * (Z * Z))) := by
    have := Nat.mul_le_mul (show 1 + nb ≤ 2 * Z by omega)
      (Nat.mul_le_mul h1 (Nat.mul_le_mul h1 h18))
    rw [show 2 * Z * (Z * (Z * Z)) = 2 * (Z * (Z * (Z * Z))) by ring] at this; exact this
  have m8 : (2 * Wb + 3) * P2W ≤ 5 * (Z * Z) := by
    have := Nat.mul_le_mul (show 2 * Wb + 3 ≤ 5 * Z by omega) h20
    rw [show 5 * Z * Z = 5 * (Z * Z) by ring] at this; exact this
  have m9 : (nc + 1) * Bt ≤ 2 * (Z * Z) := by
    have := Nat.mul_le_mul (show nc + 1 ≤ 2 * Z by omega) h7
    rw [show 2 * Z * Z = 2 * (Z * Z) by ring] at this; exact this
  rw [e4]
  unfold sr2lvkpefPS sr2lvkpefPW
  omega

section Defs

variable (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ) (es : List ℕ)

/-- The geometry at the zero word (its counts are those of every word). -/
noncomputable abbrev sr2lvkpefG0 : Sr2lvgPar := sr2lvkpPar L W η N es fun _ => 0

/-- The space part. -/
noncomputable def sr2lvkpefXS (numR nP : ℕ) : ℕ :=
  sr2lvkpefPS (2 ^ (sr2lvkpGd L W N es).nK) (sr2lvkpGd L W N es).NF (sr2lvkpgiNO L W η N es)
    (sr2lvkpgiW L W η N es) (sr2lvkpruList L W).length (sr2lvkpraLen L.nb)
    (sr2lvkpGd L W N es).Bt ((sr2lvkpgiD L W η N es).p0 L.nb) (sr2lvkpefG0 L W η N es).FO
    (sr2lvkpgiKm L W η N es) (sr2lvkpT L W η N es) (sr2lvkpGd L W N es).nc
    ((sr2lvkpgiD L W η N es).p2 L.nb) ((sr2lvkpgiD L W η N es).p3 L.nb)
    (2 ^ sr2lvkpgiYm L W) (2 ^ sr2lvkpgiAm L W) (sr2lvkpaeWb L W η N es numR nP)
    (2 ^ ((sr2lvkpefG0 L W η N es).FF + (sr2lvkpefG0 L W η N es).FO)) L.nb

/-- The word part. -/
noncomputable def sr2lvkpefXW (numR nP : ℕ) : ℕ :=
  sr2lvkpefPW (sr2lvkpaeWb L W η N es numR nP) (2 ^ (2 * sr2lvkpaeWb L W η N es numR nP + 2))
    (2 ^ ((sr2lvkpGd L W N es).Bt + 1)) (sr2lvkpGd L W N es).nc (sr2lvkpGd L W N es).Bt
    (2 ^ sr2lvkpgiYm L W) (2 ^ sr2lvkpgiAm L W) (2 ^ sr2lvkpgiW L W η N es)
    (2 ^ (sr2lvkpGd L W N es).nK) (sr2lvkpGd L W N es).nK (sr2lvkpruMax L W)

end Defs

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
# Projected visible kind RAM: the wEdges cell bound (`ModSr2LayVisKindProjRamEdFitD`)

Prefix `sr2lvkpef`. On the domain, every count of the projected geometry is at most
`a·(log₂ N + 1)` (`a = sr2lvkpefA`, `sr2lvkpef_lin2`), so every atom of `XS + XW` is at most
`Z = 2^{Cd + 6a + 4} · U^{6a+4}` (`U = Π (p + 1)` over `ps`), and
`XS + XW ≤ polyBound (sr2lvkpefS) (sr2lvkpefK) ps` (`sr2lvkpef_cells`).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

section Defs
variable (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ)

/-- The constants. -/
noncomputable def sr2lvkpefCd : ℕ :=
  sr2lvkpefCc L W + (sr2lvkpruList L W).length + sr2lvkpraLen L.nb + sr2lvkpruMax L W +
    2 ^ sr2lvkpgiYm L W + 2 ^ sr2lvkpgiAm L W + L.nb

/-- The slope of every count. -/
noncomputable def sr2lvkpefA : ℕ := sr2lvkpefM L W η * (sr2lvkpefCc L W + 2)

/-- The cell-bound constants. -/
noncomputable def sr2lvkpefS : ℕ := 4 * (sr2lvkpefCd L W + 6 * sr2lvkpefA L W η + 4) + 8
noncomputable def sr2lvkpefK : ℕ := 4 * (6 * sr2lvkpefA L W η + 4)

end Defs

/-- **The counts are linear** in `log₂ N + 1`. -/
theorem sr2lvkpef_lin2 {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (W : Fin L.nb → Sr2VisWord) {η : ℚ} (hη : 0 ≤ η) {N : ℕ} {es : List ℕ}
    (hdom : S.dom (sr2lvkdXs N es)) :
    let a := sr2lvkpefA L W η * (Nat.log2 N + 1)
    (sr2lvkpGd L W N es).nK ≤ a ∧ (sr2lvkpGd L W N es).NF ≤ a ∧ sr2lvkpgiNO L W η N es ≤ a ∧
    sr2lvkpgiW L W η N es ≤ a ∧ (sr2lvkpGd L W N es).Bt ≤ a ∧ (sr2lvkpGd L W N es).nc ≤ a ∧
    sr2lvkpT L W η N es ≤ a ∧ (sr2lvkpefG0 L W η N es).FO ≤ a ∧
    (sr2lvkpefG0 L W η N es).FF + (sr2lvkpefG0 L W η N es).FO ≤ 2 * a ∧
    (sr2lvkpgiD L W η N es).p0 L.nb ≤ sr2lvkpefCc L W ∧
    (sr2lvkpgiD L W η N es).p2 L.nb ≤ sr2lvkpefCc L W ∧
    (sr2lvkpgiD L W η N es).p3 L.nb ≤ sr2lvkpefCc L W ∧
    sr2lvkpgiKm L W η N es ≤ sr2lvkpefCc L W := by
  intro a
  obtain ⟨hK, hB, hc, ht⟩ := sr2lvkpef_lin hL W hη hdom
  set Gd := sr2lvkpGd L W N es
  set M := sr2lvkpefM L W η
  set Cc := sr2lvkpefCc L W
  set n := Nat.log2 N + 1
  have ea : a = M * (Cc + 2) * n := rfl
  have hp0 : (sr2lvkpgiD L W η N es).p0 L.nb ≤ Cc := by
    rw [sr2lvkpgi_p0]; exact sr2lvkpef_repW L W η N es (by norm_num)
  have hp2 : (sr2lvkpgiD L W η N es).p2 L.nb ≤ Cc := by
    rw [sr2lvkprj_p2, sr2lvkprj_pre_nb]; exact sr2lvkpef_repW L W η N es (by norm_num)
  have hp3 : (sr2lvkpgiD L W η N es).p3 L.nb ≤ Cc := by
    rw [sr2lvkprj_p3, sr2lvkprj_pre_nb]; exact sr2lvkpef_repW L W η N es (by norm_num)
  have hFc : sr2lvkpRepW L W η N es (sr2lvkpFc L W) ≤ Cc :=
    sr2lvkpef_repW L W η N es (x := 1) (by norm_num)
  have hNF : Gd.NF ≤ Gd.Bt := by unfold Sr2lvkdGeo.Bt; omega
  have hNO : Gd.NO ≤ Gd.Bt := by unfold Sr2lvkdGeo.Bt; omega
  have hFO : Gd.FO ≤ Gd.NO := by
    unfold Sr2lvkdGeo.FO Sr2lvkdGeo.NO Sr2lvkdGeo.wO
    exact sum_le_sum fun j _ => by omega
  have hFF : Gd.FF ≤ Gd.NF := by
    unfold Sr2lvkdGeo.FF Sr2lvkdGeo.NF Sr2lvkdGeo.wF
    exact sum_le_sum fun j _ => by omega
  have tC : sr2lvkpT L W η N es * Cc ≤ M * n * Cc := Nat.mul_le_mul_right _ ht
  have eNO : sr2lvkpgiNO L W η N es = Gd.NO + sr2lvkpT L W η N es * (sr2lvkpgiD L W η N es).p0 L.nb :=
    rfl
  have eW : sr2lvkpgiW L W η N es = sr2lvkpNKr L W η N es +
      sr2lvkpT L W η N es * (sr2lvkpgiD L W η N es).p2 L.nb := rfl
  have hNKr : sr2lvkpNKr L W η N es ≤ Gd.nK := Nat.sub_le _ _
  have eFO : (sr2lvkpefG0 L W η N es).FO =
      Gd.FO + sr2lvkpT L W η N es * sr2lvkpRepW L W η N es (sr2lvkpFc L W) := rfl
  have eFF : (sr2lvkpefG0 L W η N es).FF = Gd.FF := rfl
  have eNF : Gd.NF = Gd.NF := rfl
  have t0 : sr2lvkpT L W η N es * (sr2lvkpgiD L W η N es).p0 L.nb ≤ M * n * Cc :=
    (Nat.mul_le_mul_left _ hp0).trans tC
  have t2 : sr2lvkpT L W η N es * (sr2lvkpgiD L W η N es).p2 L.nb ≤ M * n * Cc :=
    (Nat.mul_le_mul_left _ hp2).trans tC
  have t1 : sr2lvkpT L W η N es * sr2lvkpRepW L W η N es (sr2lvkpFc L W) ≤ M * n * Cc :=
    (Nat.mul_le_mul_left _ hFc).trans tC
  have e2 : a = M * n + M * n * Cc + M * n := by rw [ea]; ring
  rw [eNO, eW, eFO, eFF]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    hp0, hp2, hp3, sr2lvkpef_Km L W η N es⟩

/-- `2^y ≤ 2^c U^c` for `y ≤ c (log₂ N + 1)` and `N + 1 ≤ U`. -/
theorem sr2lvkpef_pow_le {N U y c : ℕ} (hU : N + 1 ≤ U) (hy : y ≤ c * (Nat.log2 N + 1)) :
    2 ^ y ≤ 2 ^ c * U ^ c := by
  have h1 : 2 ^ y ≤ 2 ^ (c * Nat.log2 N) * 2 ^ c := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by rw [mul_add, mul_one] at hy; omega)
  have h2 : 2 ^ (c * Nat.log2 N) ≤ U ^ c := (sr2lvkdwb_pow_log N c).trans (Nat.pow_le_pow_left hU c)
  calc 2 ^ y ≤ 2 ^ (c * Nat.log2 N) * 2 ^ c := h1
    _ ≤ U ^ c * 2 ^ c := Nat.mul_le_mul_right _ h2
    _ = 2 ^ c * U ^ c := mul_comm _ _

theorem sr2lvkpef_Z_mono {U c c' e : ℕ} (hU : 1 ≤ U) (h1 : c ≤ c') (h2 : c ≤ e) :
    2 ^ c * U ^ c ≤ 2 ^ c' * U ^ e :=
  Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) h1) (Nat.pow_le_pow_right hU h2)

theorem sr2lvkpef_U {N numR numI numJ w : ℕ} :
    ([N, numR, numI, numJ, 2 ^ w].map (· + 1)).prod =
      (N + 1) * ((numR + 1) * ((numI + 1) * ((numJ + 1) * (2 ^ w + 1)))) := by simp

theorem sr2lvkpef_U_ge (N numR numI numJ w : ℕ) :
    N + 1 ≤ (N + 1) * ((numR + 1) * ((numI + 1) * ((numJ + 1) * (2 ^ w + 1)))) ∧
    numR + numJ + 2 ≤ (N + 1) * ((numR + 1) * ((numI + 1) * ((numJ + 1) * (2 ^ w + 1)))) := by
  have h2 : 2 ≤ 2 ^ w + 1 := by have := Nat.one_le_two_pow (n := w); omega
  have a1 : 2 * (numJ + 1) ≤ (numJ + 1) * (2 ^ w + 1) := by
    rw [mul_comm 2]; exact Nat.mul_le_mul_left _ h2
  have a2 : (numJ + 1) * (2 ^ w + 1) ≤ (numI + 1) * ((numJ + 1) * (2 ^ w + 1)) :=
    Nat.le_mul_of_pos_left _ (by omega)
  set X := (numI + 1) * ((numJ + 1) * (2 ^ w + 1))
  have a3 : numR + numJ + 2 ≤ (numR + 1) * X := by nlinarith
  have a4 : 1 ≤ (numR + 1) * X := by omega
  refine ⟨Nat.le_mul_of_pos_right _ a4, a3.trans (Nat.le_mul_of_pos_left _ (by omega))⟩

theorem sr2lvkpef_Cd (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) :
    sr2lvkpefCc L W ≤ sr2lvkpefCd L W ∧ (sr2lvkpruList L W).length ≤ sr2lvkpefCd L W ∧
    sr2lvkpraLen L.nb ≤ sr2lvkpefCd L W ∧ sr2lvkpruMax L W ≤ sr2lvkpefCd L W ∧
    2 ^ sr2lvkpgiYm L W ≤ sr2lvkpefCd L W ∧ 2 ^ sr2lvkpgiAm L W ≤ sr2lvkpefCd L W ∧
    L.nb ≤ sr2lvkpefCd L W := by
  unfold sr2lvkpefCd
  generalize 2 ^ sr2lvkpgiYm L W = y
  generalize 2 ^ sr2lvkpgiAm L W = z
  omega

/-- The edge-writer width, split. -/
theorem sr2lvkpef_Wb_eq (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) (numR nP : ℕ) :
    sr2lvkpaeWb L W η N es numR nP = ((sr2lvkpGd L W N es).nK + (sr2lvkpGd L W N es).NF +
      sr2lvkpgiNO L W η N es + 1) + Nat.log2 (numR + nP + 1) := by
  unfold sr2lvkpaeWb; omega

/-- `2^{2 Wb + 2} ≤ Z` from `2^Wb ≤ 2^{3a+1} U^{3a+2}`. -/
theorem sr2lvkpef_W2 {Wb a U Cd : ℕ} (h : 2 ^ Wb ≤ 2 ^ (3 * a + 1) * U ^ (3 * a + 1) * U) :
    2 ^ (2 * Wb + 2) ≤ 2 ^ (Cd + 6 * a + 4) * U ^ (6 * a + 4) := by
  have e : 2 ^ (2 * Wb + 2) = 4 * (2 ^ Wb * 2 ^ Wb) := by ring
  rw [e]
  have h1 := Nat.mul_le_mul h h
  have e2 : 2 ^ (3 * a + 1) * U ^ (3 * a + 1) * U * (2 ^ (3 * a + 1) * U ^ (3 * a + 1) * U) =
      2 ^ (6 * a + 2) * U ^ (6 * a + 4) := by ring
  rw [e2] at h1
  have e3 : 2 ^ (Cd + 6 * a + 4) * U ^ (6 * a + 4) =
      2 ^ Cd * (4 * (2 ^ (6 * a + 2) * U ^ (6 * a + 4))) := by ring
  rw [e3]
  have : 1 ≤ 2 ^ Cd := Nat.one_le_two_pow
  exact (Nat.mul_le_mul_left 4 h1).trans (Nat.le_mul_of_pos_left _ this)

theorem sr2lvkpef_Z4 {Cd a U : ℕ} :
    200 * (2 ^ (Cd + 6 * a + 4) * U ^ (6 * a + 4)) ^ 4 ≤
      2 ^ (4 * (Cd + 6 * a + 4) + 8) * U ^ (4 * (6 * a + 4)) := by
  rw [mul_pow, ← pow_mul, ← pow_mul, pow_add, mul_comm (Cd + 6 * a + 4) 4,
    mul_comm (6 * a + 4) 4]
  have : 0 ≤ 2 ^ (4 * (Cd + 6 * a + 4)) * U ^ (4 * (6 * a + 4)) := Nat.zero_le _
  nlinarith

set_option maxHeartbeats 4000000 in
/-- **The cell bound** of the wEdges fit. -/
theorem sr2lvkpef_cells {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (W : Fin L.nb → Sr2VisWord) {η : ℚ} (hη : 0 ≤ η) {N : ℕ} {es : List ℕ}
    (hdom : S.dom (sr2lvkdXs N es)) {numR numI numJ w nP : ℕ} (hP1 : nP ≤ numJ + 1) :
    sr2lvkpefXS L W η N es numR nP + sr2lvkpefXW L W η N es numR nP ≤
      polyBound (sr2lvkpefS L W η) (sr2lvkpefK L W η) [N, numR, numI, numJ, 2 ^ w] := by
  obtain ⟨hK, hNF, hNO, hW, hB, hc, ht, hFO, hFFO, hp0, hp2, hp3, hKm⟩ :=
    sr2lvkpef_lin2 hL W hη hdom
  obtain ⟨hCc, cR, cP, cM, cY, cA, cN⟩ := sr2lvkpef_Cd L W
  have eWb := sr2lvkpef_Wb_eq L W η N es numR nP
  unfold sr2lvkpefXS sr2lvkpefXW polyBound sr2lvkpefS sr2lvkpefK
  rw [sr2lvkpef_U]
  obtain ⟨a, ha⟩ : ∃ x, x = sr2lvkpefA L W η := ⟨_, rfl⟩
  obtain ⟨Cd, hCdd⟩ : ∃ x, x = sr2lvkpefCd L W := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ x, x = Nat.log2 N + 1 := ⟨_, rfl⟩
  rw [← ha, ← hCdd]
  rw [← ha, ← hn] at hK hNF hNO hW hB hc ht hFO hFFO
  rw [← hCdd] at hCc cR cP cM cY cA cN
  obtain ⟨hUN, hUx⟩ := sr2lvkpef_U_ge N numR numI numJ w
  obtain ⟨U, hUd⟩ : ∃ x, x = (N + 1) * ((numR + 1) * ((numI + 1) * ((numJ + 1) * (2 ^ w + 1)))) :=
    ⟨_, rfl⟩
  rw [← hUd]; rw [← hUd] at hUN hUx
  have hU1 : 1 ≤ U := by omega
  have hpl : ∀ {y c : ℕ}, y ≤ c * n → 2 ^ y ≤ 2 ^ c * U ^ c := fun hy =>
    sr2lvkpef_pow_le hUN (by rw [← hn]; exact hy)
  have zl : ∀ {y c : ℕ}, y ≤ c * n → c ≤ 6 * a + 4 →
      2 ^ y ≤ 2 ^ (Cd + 6 * a + 4) * U ^ (6 * a + 4) := fun hy hc =>
    (hpl hy).trans (sr2lvkpef_Z_mono hU1 (by omega) hc)
  have zy : ∀ {y c : ℕ}, y ≤ c * n → c ≤ 6 * a + 4 →
      y ≤ 2 ^ (Cd + 6 * a + 4) * U ^ (6 * a + 4) := fun hy hc =>
    (Nat.lt_two_pow_self).le.trans (zl hy hc)
  obtain ⟨Z, hZd⟩ : ∃ x, x = 2 ^ (Cd + 6 * a + 4) * U ^ (6 * a + 4) := ⟨_, rfl⟩
  rw [← hZd] at zl zy
  have hZ1 : 1 ≤ Z := by rw [hZd]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hCd : Cd ≤ Z := by
    have : Cd ≤ 2 ^ (Cd + 6 * a + 4) :=
      (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [hZd]; exact this.trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hU1))
  -- the edge-writer width
  have h2W : 2 ^ sr2lvkpaeWb L W η N es numR nP ≤ 2 ^ (3 * a + 1) * U ^ (3 * a + 1) * U := by
    rw [eWb, pow_add]
    refine Nat.mul_le_mul (hpl (by nlinarith)) ?_
    exact (Nat.log2_self_le (by omega)).trans (by omega)
  have h2W2 : 2 ^ (2 * sr2lvkpaeWb L W η N es numR nP + 2) ≤ Z := by
    rw [hZd]; exact sr2lvkpef_W2 h2W
  have hWbZ : sr2lvkpaeWb L W η N es numR nP ≤ Z := (Nat.lt_two_pow_self).le.trans
    ((Nat.pow_le_pow_right (by norm_num) (by omega)).trans h2W2)
  have hb : (sr2lvkpGd L W N es).Bt + 1 ≤ (a + 1) * n := by nlinarith
  have hnT := zl hK (by omega : a ≤ 6 * a + 4)
  have hB2 := zl hb (by omega : a + 1 ≤ 6 * a + 4)
  have hPW := zl hW (by omega : a ≤ 6 * a + 4)
  have hPF := zl (y := (sr2lvkpefG0 L W η N es).FF + (sr2lvkpefG0 L W η N es).FO) (c := 2 * a)
    (by rw [mul_assoc]; exact hFFO) (by omega)
  have lK := zy hK (by omega : a ≤ 6 * a + 4)
  have lNF := zy hNF (by omega : a ≤ 6 * a + 4)
  have lNO := zy hNO (by omega : a ≤ 6 * a + 4)
  have lW := zy hW (by omega : a ≤ 6 * a + 4)
  have lB := zy hB (by omega : a ≤ 6 * a + 4)
  have lc := zy hc (by omega : a ≤ 6 * a + 4)
  have lt := zy ht (by omega : a ≤ 6 * a + 4)
  have lFO := zy hFO (by omega : a ≤ 6 * a + 4)
  refine (sr2lvkpef_P_le hnT lNF lNO lW (cR.trans hCd) (cP.trans hCd) lB
    ((hp0.trans hCc).trans hCd) lFO ((hKm.trans hCc).trans hCd) lt lc ((hp2.trans hCc).trans hCd)
    ((hp3.trans hCc).trans hCd) (cY.trans hCd) (cA.trans hCd) hWbZ hPF (cN.trans hCd) h2W2 hB2
    hPW lK (cM.trans hCd) hZ1).trans ?_
  rw [hZd]
  exact sr2lvkpef_Z4

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# W16(a) affine kind RAM, wEdges: the class table, expression (`ModSr2LayAffineKindRamEdCl`)

Prefix `sr2lake6`. Env `[H, PB, i]`; header `sr2lake6CH` at levels `3 … 13`:
`[TOFF, NTb, T, 1 + nTy, REL, WT, GT, labS, labT, 17^dX, 17^dZ]` (`GT = REL + NTb·WT`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

section Math

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay)

/-- The class fill header (11 words). -/
def sr2lake6CH (TOFF REL : ℕ) : List ℕ :=
  [TOFF, sr2lagNTb lay, sr2lake4Toff φ (sr2lagNTb lay), 1 + lay.nTy, REL, sr2lake4WT lay,
    REL + sr2lagNTb lay * sr2lake4WT lay, lay.labS, lay.labT, 17 ^ lay.dX, 17 ^ lay.dZ]

/-- The value of class fill entry `i`. -/
def sr2lake6ClV (i : ℕ) : ℕ :=
  if i = 0 then sr2lake4Toff φ (sr2lagNTb lay) else
    if (i - 1) % (1 + lay.nTy) = 0 then
      sr2lake4Pop lay (sr2lake3CodeOf φ ((i - 1) / (1 + lay.nTy)))
    else sr2lagSigG φ (sr2lagTbOf lay (sr2lake3CodeOf φ ((i - 1) / (1 + lay.nTy))))
      ((i - 1) % (1 + lay.nTy) - 1)

/-- The number of entries. -/
def sr2lake6ClN : ℕ := 1 + sr2lake4Toff φ (sr2lagNTb lay) * (1 + lay.nTy)

/-- The value bound of the class fill. -/
def sr2lake6ClX : ℕ :=
  sr2lake6ClN φ + sr2lagNTb lay + sr2lake4WT lay + lay.nTy + lay.labS + lay.labT + 17 ^ lay.dX +
    17 ^ lay.dZ + 2

end Math

/-- The population (env length 18, code at 17). -/
def sr2lake6PopE : Sr2lnkrexE :=
  lett (sr2lnkrexmLdiv 18 (v 17) (v 13))
    (lett (sr2lnkrexmLdiv 19 (v 18) (v 12))
      (lett (sr2lnkrexmLdiv 20 (v 19) (v 11))
        (Sr2lnkrexE.eq (sr2lnkrexmLmd 21 (v 18) (v 12)) (c 0)
          (Sr2lnkrexE.eq (sr2lnkrexmLdiv 21 (sr2lnkrexmLdiv 21 (v 20) (v 10)) (v 11))
            (sr2lnkrexmLmd 21 (v 20) (v 10)) (c 1) (c 0))
          (c 0))))

/-- The crossing count of base type `r − 1` (env length 18, code at 17, `r` at 16). -/
def sr2lake6SigE : Sr2lnkrexE :=
  lett (sub (v 16) (c 1))
    (red .sum (v 8) (c 0)
      (Sr2lnkrexE.eq (ld (add (v 9) (v 19))) (v 18) (sr2lake6XE (sr2lake6RA 7 17 8 19) 8) (c 0)))

/-- The body (env length 14). -/
def sr2lake6ClB : Sr2lnkrexE :=
  Sr2lnkrexE.eq (v 2) (c 0) (v 5)
    (lett (sub (v 2) (c 1))
      (lett (sr2lnkrexmLdiv 15 (v 14) (v 6))
        (lett (sub (v 14) (mul (v 15) (v 6)))
          (lett (sr2lake3BsE 17 3 4 15)
            (Sr2lnkrexE.eq (v 16) (c 0) sr2lake6PopE sr2lake6SigE)))))

/-- **The class fill expression.** -/
def sr2lake6ClE : Sr2lnkrexE := sr2lake3Pre 0 0 11 sr2lake6ClB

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
# W16(a) affine kind RAM, wEdges: the class table, rules (`ModSr2LayAffineKindRamEdClR`)

Prefix `sr2lake6`. Rules for `sr2lake6PopE` (**`sr2lake6_popE`**) and `sr2lake6SigE`
(**`sr2lake6_sigE`**) at the environment `[H, PB, i] ++ sr2lake6CH φ TOFF REL ++ [i', τ, r, c]`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-- The environment of the class branches. -/
theorem sr2lake6_idxP' {p m i d : ℕ} (hp : p < m) (hi : i < d) : p * d + i < m * d := by
  have : (p + 1) * d ≤ m * d := Nat.mul_le_mul_right _ hp
  rw [Nat.add_mul, Nat.one_mul] at this; omega

abbrev sr2lake6CE {lay : Sr2lakLay} (φ : Sr2lakDig lay) (H PB i TOFF REL x14 x15 x16 cc : ℕ) :
    List ℕ :=
  [H, PB, i] ++ sr2lake6CH φ TOFF REL ++ [x14, x15, x16, cc]

/-- The time of the population. -/
def sr2lake6PopT (X : ℕ) : ℕ := 8 * sr2lnkrexmLdT X X + 1500

set_option maxHeartbeats 8000000 in
theorem Sr2lnkrexG.sr2lake6_popE {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {lay : Sr2lakLay}
    (φ : Sr2lakDig lay) {H i TOFF REL x14 x15 x16 cc X : ℕ}
    (hc : cc ≤ X) (hX : lay.labS + lay.labT + 17 ^ lay.dX + 17 ^ lay.dZ ≤ X)
    (hW : ((16 * (2 * X + 4) : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν sr2lake6PopE (sr2lake6CE φ H PB i TOFF REL x14 x15 x16 cc)
      (sr2lake4Pop lay cc) (sr2lake6PopT X) := by
  have hWn : ∀ n : ℕ, n ≤ 16 * (2 * X + 4) → (n : ℤ) ≤ W := fun n hn =>
    le_trans (by exact_mod_cast hn) hW
  have hlS := sr2lalb_labS_pos lay
  have hlT := sr2lalb_labT_pos lay
  have hpX : 1 ≤ 17 ^ lay.dX := Nat.one_le_pow _ _ (by norm_num)
  have hpZ : 1 ≤ 17 ^ lay.dZ := Nat.one_le_pow _ _ (by norm_num)
  set Z := 17 ^ lay.dZ with hZ
  set Xp := 17 ^ lay.dX with hXp
  set E := sr2lake6CE φ H PB i TOFF REL x14 x15 x16 cc with hE
  have hT : ∀ x y : ℕ, x ≤ X → y ≤ X → sr2lnkrexmLdT x y ≤ sr2lnkrexmLdT X X :=
    fun x y hx hy => sr2lnkrexm_ldT_mono hx hy
  -- c / Z
  have y1 : cc / Z ≤ cc := Nat.div_le_self _ _
  have d1 := Sr2lnkrexG.ldiv (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E) (ℓ := 18) rfl
    (Sr2lnkrexG.vat (k := 17) (y := cc) (by simp [hE, sr2lake6CH]) rfl (hWn _ (by omega)))
    (Sr2lnkrexG.vat (env := E ++ [cc]) (k := 13) (y := Z) (by simp [hE, sr2lake6CH]) rfl (hWn _ (by omega)))
    hpZ (hWn _ (by omega))
  set E1 := E ++ [cc / Z] with hE1
  have y2 : cc / Z / Xp ≤ cc / Z := Nat.div_le_self _ _
  have d2 := Sr2lnkrexG.ldiv (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E1) (ℓ := 19) rfl
    (Sr2lnkrexG.vat (k := 18) (y := cc / Z) (by simp [hE1, hE, sr2lake6CH]) rfl (hWn _ (by omega)))
    (Sr2lnkrexG.vat (env := E1 ++ [cc / Z]) (k := 12) (y := Xp) (by simp [hE1, hE, sr2lake6CH]) rfl
      (hWn _ (by omega))) hpX (hWn _ (by omega))
  set E2 := E1 ++ [cc / Z / Xp] with hE2
  have y3 : cc / Z / Xp / lay.labT ≤ cc / Z / Xp := Nat.div_le_self _ _
  have d3 := Sr2lnkrexG.ldiv (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E2) (ℓ := 20) rfl
    (Sr2lnkrexG.vat (k := 19) (y := cc / Z / Xp) (by simp [hE2, hE1, hE, sr2lake6CH]) rfl (hWn _ (by omega)))
    (Sr2lnkrexG.vat (env := E2 ++ [cc / Z / Xp]) (k := 11) (y := lay.labT)
      (by simp [hE2, hE1, hE, sr2lake6CH]) rfl (hWn _ (by omega))) hlT (hWn _ (by omega))
  set y20 := cc / Z / Xp / lay.labT with hy20
  set E3 := E2 ++ [y20] with hE3
  have m1 := Sr2lnkrexG.lmd (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E3) (ℓ := 21) rfl
    (Sr2lnkrexG.vat (k := 18) (y := cc / Z) (by simp [hE3, hE2, hE1, hE, sr2lake6CH]) rfl (hWn _ (by omega)))
    (Sr2lnkrexG.vat (env := E3 ++ [cc / Z]) (k := 12) (y := Xp) (by simp [hE3, hE2, hE1, hE, sr2lake6CH])
      rfl (hWn _ (by omega))) hpX (hWn _ (by omega))
  have z0 := Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E3) (n := 0)
    (hWn 0 (by omega))
  have z1 := Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E3) (n := 1)
    (hWn 1 (by omega))
  have y4 : y20 / lay.labS ≤ y20 := Nat.div_le_self _ _
  have y5 : y20 / lay.labS / lay.labT ≤ y20 / lay.labS := Nat.div_le_self _ _
  have a1 := Sr2lnkrexG.ldiv (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E3) (ℓ := 21) rfl
    (Sr2lnkrexG.ldiv (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E3) (ℓ := 21) rfl
      (Sr2lnkrexG.vat (k := 20) (y := y20) (by simp [hE3, hE2, hE1, hE, sr2lake6CH]) rfl (hWn _ (by omega)))
      (Sr2lnkrexG.vat (env := E3 ++ [y20]) (k := 10) (y := lay.labS)
        (by simp [hE3, hE2, hE1, hE, sr2lake6CH]) rfl (hWn _ (by omega))) hlS (hWn _ (by omega)))
    (Sr2lnkrexG.vat (env := E3 ++ [y20 / lay.labS]) (k := 11) (y := lay.labT)
      (by simp [hE3, hE2, hE1, hE, sr2lake6CH]) rfl (hWn _ (by omega))) hlT (hWn _ (by omega))
  have b1 := Sr2lnkrexG.lmd (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E3) (ℓ := 21) rfl
    (Sr2lnkrexG.vat (k := 20) (y := y20) (by simp [hE3, hE2, hE1, hE, sr2lake6CH]) rfl (hWn _ (by omega)))
    (Sr2lnkrexG.vat (env := E3 ++ [y20]) (k := 10) (y := lay.labS)
      (by simp [hE3, hE2, hE1, hE, sr2lake6CH]) rfl (hWn _ (by omega))) hlS (hWn _ (by omega))
  have inner := Sr2lnkrexG.eq a1 b1 (fun _ => z1) (fun _ => z0)
  have top := Sr2lnkrexG.eq m1 z0 (fun _ => inner) (fun _ => z0)
  have hval : (if cc / Z % Xp = 0 then (if y20 / lay.labS / lay.labT = y20 % lay.labS then 1
      else 0) else 0) = sr2lake4Pop lay cc := by
    rw [sr2lake6_pop_eq, ← hZ, ← hXp, ← hy20]
    by_cases h1 : cc / Z % Xp = 0 <;> by_cases h2 : y20 / lay.labS / lay.labT = y20 % lay.labS
    · rw [if_pos h1, if_pos h2, if_pos ⟨h2, h1⟩]
    · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 h.1)]
    · rw [if_neg h1, if_neg (fun h => h1 h.2)]
    · rw [if_neg h1, if_neg (fun h => h1 h.2)]
  rw [hval] at top
  refine (Sr2lnkrexG.lett d1 (Sr2lnkrexG.lett d2 (Sr2lnkrexG.lett d3 top))).mono ?_
  have := hT cc Z (by omega) (by omega)
  have := hT (cc / Z) Xp (by omega) (by omega)
  have := hT (cc / Z / Xp) lay.labT (by omega) (by omega)
  have := hT y20 lay.labS (by omega) (by omega)
  have := hT (y20 / lay.labS) lay.labT (by omega) (by omega)
  unfold sr2lake6PopT
  rw [Nat.max_def, Nat.max_def]
  split_ifs <;> omega

/-- The time of the crossing count. -/
def sr2lake6SigT (WT : ℕ) : ℕ := WT * 350 + 200

set_option maxHeartbeats 8000000 in
theorem Sr2lnkrexG.sr2lake6_sigE {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {lay : Sr2lakLay}
    (φ : Sr2lakDig lay) {H i TOFF REL x14 x15 r cc : ℕ} (hcc : cc < sr2lagNTb lay)
    (hrel : Sr2lake4RelAt ν REL φ) (hrelW : ∀ k < sr2lake4WT lay, (sr2lake4Rel φ cc k : ℤ) ≤ W)
    (hGW : ∀ k < sr2lake4WT lay, (sr2lake4GT lay k : ℤ) ≤ W)
    (eREL : sr2lake4RelEnd lay REL ≤ PB) (hPS : PB ≤ S)
    (hSW : ((S + 2 ^ sr2lake4WT lay + sr2lake4WT lay + 40 : ℕ) : ℤ) ≤ W) (hr : (r : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν sr2lake6SigE (sr2lake6CE φ H PB i TOFF REL x14 x15 r cc)
      (sr2lagSigG φ (sr2lagTbOf lay cc) (r - 1)) (sr2lake6SigT (sr2lake4WT lay)) := by
  set WT := sr2lake4WT lay with hWT
  have hWn : ∀ n : ℕ, n ≤ S + 2 ^ WT + WT + 40 → (n : ℤ) ≤ W := fun n hn =>
    le_trans (by exact_mod_cast hn) hSW
  have h2W : WT < 2 ^ WT := Nat.lt_two_pow_self
  unfold sr2lake4RelEnd at eREL
  rw [← hWT] at eREL
  set E := sr2lake6CE φ H PB i TOFF REL x14 x15 r cc with hE
  have hEl : E.length = 18 := by simp [hE, sr2lake6CH]
  have s1 := Sr2lnkrexG.sub (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := E) (k := 16) (y := r) (by omega) rfl hr)
    (Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E) (n := 1)
      (hWn 1 (by omega)))
  set E1 := E ++ [r - 1] with hE1
  have hE1l : E1.length = 19 := by simp [hE1, hEl]
  have Hc : Sr2lake6RelCx W S PB ν E1 7 17 8 REL cc WT (sr2lake3X φ cc) :=
    { hrel := by omega
      hcode := by omega
      hwt := by omega
      erel := rfl
      ecode := rfl
      ewt := rfl
      rd := fun k hk => ⟨sr2lake4Rel φ cc k, hrel.1 cc hcc k hk, hrelW k hk, rfl, by
        have := sr2lake6_idxP' hcc hk; omega⟩
      hPS := hPS
      hSW := hSW }
  have nW := Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E1) (k := 8)
    (y := WT) (by omega) rfl (hWn WT (by omega))
  have hsum := Sr2lnkrexG.sum (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E1)
    (b := Sr2lnkrexE.eq (Sr2lnkrexE.ld (Sr2lnkrexE.add (Sr2lnkrexE.v 9) (Sr2lnkrexE.v 19)))
      (Sr2lnkrexE.v 18) (sr2lake6XE (sr2lake6RA 7 17 8 19) 8) (Sr2lnkrexE.c 0))
    (tb := 292) (fun k => (sr2lake3X φ cc k && decide (sr2lake4GT lay k = r - 1)).toNat) nW
    (hWn (WT + 1) (by omega) |> fun h => by push_cast at h; exact h) (fun k hk => ?_) ?_
  · have hs := Sr2lnkrexG.lett s1 hsum
    have e : ∑ j ∈ range WT, (sr2lake3X φ cc j && decide (sr2lake4GT lay j = r - 1)).toNat =
        sr2lagSigG φ (sr2lagTbOf lay cc) (r - 1) := by
      rw [sr2lake6_sum_toNat, sr2lake6_sigG]; rfl
    rw [e] at hs
    exact hs.mono (by unfold sr2lake6SigT; nlinarith)
  · have g1 := Sr2lnkrexG.sr2lake6_rd (D := D)
      (Sr2lnkrexG.add (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
        (env := E1 ++ [k]) (k := 9) (y := REL + sr2lagNTb lay * WT) (by simp [hE1l]) rfl
        (hWn _ (by omega)))
      (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E1 ++ [k]) (k := 19)
        (y := k) (by simp [hE1l]) (by rw [← hE1l, ← Nat.add_zero E1.length, sr2lnkrexm_getD_app]; rfl)
        (hWn k (by omega))) (hWn _ (by omega))) (by omega) hPS (hrel.2 k hk) (hGW k hk)
    have g2 := Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E1 ++ [k])
      (k := 18) (y := r - 1) (by simp [hE1l]) rfl (by have := hr; omega)
    have xk := Sr2lnkrexG.sr2lake6_xk (D := D) Hc hk
    rw [hE1l] at xk
    have := Sr2lnkrexG.eq (p := sr2lake6XE (sr2lake6RA 7 17 8 19) 8) (q := Sr2lnkrexE.c 0)
      (tp := 200) (tq := 10) g1 g2 (fun _ => xk)
      (fun _ => Sr2lnkrexG.c (n := 0) (hWn 0 (by omega)))
    have hv : (if sr2lake4GT lay k = r - 1 then (sr2lake3X φ cc k).toNat else 0) =
        (sr2lake3X φ cc k && decide (sr2lake4GT lay k = r - 1)).toNat := by
      by_cases h : sr2lake4GT lay k = r - 1 <;> simp [h]
    rw [hv] at this
    exact this.mono (by omega)
  · refine hWn _ ?_
    have : ∑ j ∈ range WT, (sr2lake3X φ cc j && decide (sr2lake4GT lay j = r - 1)).toNat ≤
        ∑ j ∈ range WT, 1 := Finset.sum_le_sum fun j _ => Bool.toNat_le _
    simp at this
    omega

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
# W16(a) affine kind RAM, wEdges: the class table, body rule (`ModSr2LayAffineKindRamEdClB`)

Prefix `sr2lake6`. **`Sr2lnkrexG.sr2lake6_clE`**: at `[H, PB, i]` (header `sr2lake6CH φ TOFF REL`
at `H`, TOFF and REL below `PB`) the class expression has value `sr2lake6ClV φ i`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-- The tables read by the class fill. -/
structure Sr2lake6ClIn (W : ℤ) (S PB : ℕ) (ν : ℕ → ℤ) {lay : Sr2lakLay} (φ : Sr2lakDig lay)
    (TOFF REL : ℕ) : Prop where
  toff : ∀ c ≤ sr2lagNTb lay, ν (TOFF + c) = (sr2lake4Toff φ c : ℤ)
  rel : Sr2lake4RelAt ν REL φ
  relW : ∀ c < sr2lagNTb lay, ∀ k < sr2lake4WT lay, (sr2lake4Rel φ c k : ℤ) ≤ W
  gtW : ∀ k < sr2lake4WT lay, (sr2lake4GT lay k : ℤ) ≤ W
  eTOFF : TOFF + sr2lagNTb lay + 1 ≤ PB
  eREL : sr2lake4RelEnd lay REL ≤ PB
  hPS : PB ≤ S
  hSW : ((S + 2 ^ sr2lake4WT lay + sr2lake4WT lay + 40 : ℕ) : ℤ) ≤ W
  hXW : ((16 * (2 * sr2lake6ClX φ + 4) : ℕ) : ℤ) ≤ W

/-- The time of the class body. -/
def sr2lake6ClT {lay : Sr2lakLay} (φ : Sr2lakDig lay) : ℕ :=
  sr2lake3BsT (sr2lagNTb lay) + 2 * sr2lnkrexmLdT (sr2lake6ClX φ) (sr2lake6ClX φ) +
    sr2lake6PopT (sr2lake6ClX φ) + sr2lake6SigT (sr2lake4WT lay) + 1000


set_option maxHeartbeats 8000000 in
/-- **The class body.** -/
theorem Sr2lnkrexG.sr2lake6_clB {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {lay : Sr2lakLay}
    {φ : Sr2lakDig lay} {TOFF REL H i : ℕ} (I : Sr2lake6ClIn W S PB ν φ TOFF REL)
    (hi : i < sr2lake6ClN φ) :
    Sr2lnkrexG W S PB D ν sr2lake6ClB ([H, PB, i] ++ sr2lake6CH φ TOFF REL)
      (sr2lake6ClV φ i) (sr2lake6ClT φ) := by
  obtain ⟨htoff, hrel, relW, gtW, eTOFF, eREL, hPS, hSW, hXW⟩ := I
  have hN : sr2lake6ClN φ = 1 + sr2lake4Toff φ (sr2lagNTb lay) * (1 + lay.nTy) := rfl
  have hWn : ∀ n : ℕ, n ≤ 16 * (2 * sr2lake6ClX φ + 4) → (n : ℤ) ≤ W := fun n hn =>
    le_trans (by exact_mod_cast hn) hXW
  have hNX : sr2lake6ClN φ + sr2lagNTb lay + sr2lake4WT lay + lay.nTy + lay.labS + lay.labT +
      2 ≤ sr2lake6ClX φ := by
    unfold sr2lake6ClX
    generalize 17 ^ lay.dX = t1
    generalize 17 ^ lay.dZ = t2
    omega
  have hiX : i ≤ sr2lake6ClX φ := by omega
  have hTle : sr2lake4Toff φ (sr2lagNTb lay) ≤ sr2lake4Toff φ (sr2lagNTb lay) * (1 + lay.nTy) :=
    Nat.le_mul_of_pos_right _ (by omega)
  set E := [H, PB, i] ++ sr2lake6CH φ TOFF REL with hE
  have hEl : E.length = 14 := rfl
  have vi := Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E) (k := 2)
    (y := i) (by omega) rfl (hWn i (by omega))
  have v5 := Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E) (k := 5)
    (y := sr2lake4Toff φ (sr2lagNTb lay)) (by omega) rfl (hWn _ (by omega))
  have z := Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E) (n := 0)
    (hWn 0 (by omega))
  have key : (if i = 0 then sr2lake4Toff φ (sr2lagNTb lay) else sr2lake6ClV φ i) = sr2lake6ClV φ i := by
    unfold sr2lake6ClV; split_ifs <;> rfl
  rw [← key]
  refine (Sr2lnkrexG.eq (tp := 15) (tq := sr2lake6ClT φ - 100) vi z (fun _ => v5)
    (fun h0 => ?_)).mono (by unfold sr2lake6ClT; omega)
  -- i' = i - 1, τ, r, c
  have hi' : i - 1 < sr2lake4Toff φ (sr2lagNTb lay) * (1 + lay.nTy) := by omega
  have s1 := Sr2lnkrexG.sub vi (Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := E) (n := 1) (hWn 1 (by omega)))
  set E1 := E ++ [i - 1] with hE1
  have d1 := Sr2lnkrexG.ldiv (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E1) (ℓ := 15)
    rfl (Sr2lnkrexG.vat (k := 14) (y := i - 1) (by simp [hE1, hEl]) rfl (hWn _ (by omega)))
    (Sr2lnkrexG.vat (env := E1 ++ [i - 1]) (k := 6) (y := 1 + lay.nTy) (by simp [hE1, hEl]) rfl
      (hWn _ (by omega))) (by omega) (hWn _ (by omega))
  set τ := (i - 1) / (1 + lay.nTy) with hτ
  have hτT : τ < sr2lake4Toff φ (sr2lagNTb lay) := by rw [hτ]; exact (Nat.div_lt_iff_lt_mul (by omega)).2 hi'
  set E2 := E1 ++ [τ] with hE2
  have hdm := Nat.div_add_mod' (i - 1) (1 + lay.nTy)
  have hτi : τ * (1 + lay.nTy) ≤ i - 1 := by rw [hτ]; omega
  have s2 := Sr2lnkrexG.sub
    (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E2) (k := 14)
      (y := i - 1) (by simp [hE2, hE1, hEl]) rfl (hWn _ (by omega)))
    (Sr2lnkrexG.mul
      (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E2) (k := 15)
        (y := τ) (by simp [hE2, hE1, hEl]) rfl (hWn _ (by omega)))
      (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E2) (k := 6)
        (y := 1 + lay.nTy) (by simp [hE2, hE1, hEl]) rfl (hWn _ (by omega))) (hWn _ (by omega)))
  rw [show i - 1 - τ * (1 + lay.nTy) = (i - 1) % (1 + lay.nTy) by rw [hτ]; omega] at s2
  set r := (i - 1) % (1 + lay.nTy) with hr
  have hrl : r < (1 + lay.nTy) := Nat.mod_lt _ (by omega)
  set E3 := E2 ++ [r] with hE3
  have hcl := sr2lake3_codeOf_lt φ hτT
  have hbs := Sr2lnkrexG.bs (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E3)
    (ℓ := 17) (kA := 3) (km := 4) (kg := 15) (A := TOFF) (m := sr2lagNTb lay) (g := τ)
    (sr2lake4Toff φ) (by simp [hE3, hE2, hE1, hEl]) (by omega) (by omega) (by omega) rfl rfl rfl
    (fun c hc => ⟨htoff c hc, by omega, Or.inl (by omega),
      hWn _ (by have := sr2lake3_toff_mono φ hc; omega)⟩)
    (le_trans (by exact_mod_cast (show S ≤ S + 2 ^ sr2lake4WT lay + sr2lake4WT lay + 40 by
      rw [Nat.add_assoc, Nat.add_assoc]; exact Nat.le_add_right _ _))
      hSW) (hWn _ (by omega))
  rw [sr2lake3_bs_eq _ (sr2lake3_toff_mono φ) (by simp [sr2lake4Toff]) Nat.lt_log2_self] at hbs
  have hcc : Nat.findGreatest (fun c => sr2lake4Toff φ c ≤ τ) (sr2lagNTb lay) =
      sr2lake3CodeOf φ τ := rfl
  rw [hcc] at hbs
  have hX4 : lay.labS + lay.labT + 17 ^ lay.dX + 17 ^ lay.dZ ≤ sr2lake6ClX φ := by
    unfold sr2lake6ClX; omega
  have pop := Sr2lnkrexG.sr2lake6_popE (W := W) (S := S) (PB := PB) (D := D) (ν := ν) φ
    (H := H) (i := i) (TOFF := TOFF) (REL := REL) (x14 := i - 1) (x15 := τ) (x16 := r)
    (cc := sr2lake3CodeOf φ τ) (X := sr2lake6ClX φ) (by omega) hX4 hXW
  have sig := Sr2lnkrexG.sr2lake6_sigE (W := W) (S := S) (PB := PB) (D := D) (ν := ν) φ
    (H := H) (i := i) (TOFF := TOFF) (REL := REL) (x14 := i - 1) (x15 := τ) (r := r)
    hcl hrel (relW _ hcl) gtW eREL hPS hSW (hWn r (by omega))
  set E4 := E3 ++ [sr2lake3CodeOf φ τ] with hE4
  have vr := Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E4) (k := 16)
    (y := r) (by simp [hE4, hE3, hE2, hE1, hEl]) rfl (hWn r (by omega))
  have top := Sr2lnkrexG.eq (tp := sr2lake6PopT (sr2lake6ClX φ))
    (tq := sr2lake6SigT (sr2lake4WT lay)) vr
    (Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E4) (n := 0)
      (hWn 0 (by omega))) (fun _ => pop) (fun _ => sig)
  have hv : (if r = 0 then sr2lake4Pop lay (sr2lake3CodeOf φ τ) else
      sr2lagSigG φ (sr2lagTbOf lay (sr2lake3CodeOf φ τ)) (r - 1)) = sr2lake6ClV φ i := by
    unfold sr2lake6ClV; rw [if_neg h0]
  rw [hv] at top
  have hT1 := sr2lnkrexm_ldT_mono (x := i - 1) (y := 1 + lay.nTy) (X := sr2lake6ClX φ)
    (Y := sr2lake6ClX φ) (by omega) (by omega)
  refine (Sr2lnkrexG.lett s1 (Sr2lnkrexG.lett d1 (Sr2lnkrexG.lett s2
    (Sr2lnkrexG.lett hbs top)))).mono ?_
  unfold sr2lake6ClT
  rw [Nat.max_def]; split_ifs <;> omega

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
# W16(a) affine kind RAM, wEdges: the class table, RAM (`ModSr2LayAffineKindRamEdClM`)

Prefix `sr2lake6`. **`sr2lake6_cl_meets`**: the call-fill `sr2lake3FillBody q` with
`sr2lake3XBody iDiv iPow iLog sr2lake6ClE` at `q`, args `[CLS, sr2lake6ClN φ, H, PB]` (header
`sr2lake6CH φ TOFF REL` at `H`, TOFF/REL below `CLS`) writes the class table
`Sr2lake4ClsAt μ' CLS lay.nTy (sr2lake4Cls φ)`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE Light

section Math

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay)

theorem sr2lake6_cls_len : (sr2lake4Cls φ).length = sr2lake4Toff φ (sr2lagNTb lay) := by
  unfold sr2lake4Cls; rw [List.length_map, sr2lake3_tups_len]

theorem sr2lake6_cls_get {τ : ℕ} (hτ : τ < (sr2lake4Cls φ).length) :
    (sr2lake4Cls φ)[τ] = (sr2lake4Pop lay (sr2lake3CodeOf φ τ),
      sr2lake4Sigs φ (sr2lake3CodeOf φ τ)) := by
  have hτ' : τ < sr2lake4Toff φ (sr2lagNTb lay) := by rwa [sr2lake6_cls_len] at hτ
  have hl : τ < (sr2lagTups φ).length := by rw [sr2lake3_tups_len]; exact hτ'
  have h := sr2lake3_tups_getD φ hτ'
  rw [List.getD_eq_getElem _ _ hl] at h
  show ((sr2lagTups φ).map fun p => (sr2lake4Pop lay p.1, sr2lake4Sigs φ p.1))[τ]'(by
    rw [List.length_map]; exact hl) = _
  rw [List.getElem_map, h]

theorem sr2lake6_clV_hd : sr2lake6ClV φ 0 = sr2lake4Toff φ (sr2lagNTb lay) := rfl

theorem sr2lake6_clV_pop (τ : ℕ) :
    sr2lake6ClV φ (1 + (1 + lay.nTy) * τ) = sr2lake4Pop lay (sr2lake3CodeOf φ τ) := by
  unfold sr2lake6ClV
  rw [if_neg (by omega), Nat.add_sub_cancel_left, Nat.mul_mod_right, if_pos rfl,
    Nat.mul_div_cancel_left _ (by omega)]

theorem sr2lake6_clV_sig (τ r : ℕ) (hr : r < lay.nTy) :
    sr2lake6ClV φ (1 + (1 + lay.nTy) * τ + 1 + r) =
      sr2lagSigG φ (sr2lagTbOf lay (sr2lake3CodeOf φ τ)) r := by
  unfold sr2lake6ClV
  have e : 1 + (1 + lay.nTy) * τ + 1 + r - 1 = (1 + r) + (1 + lay.nTy) * τ := by ring_nf; omega
  rw [if_neg (by omega), e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega),
    if_neg (by omega), Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega),
    Nat.zero_add]
  congr 1; omega

end Math

theorem Sr2lake6ClIn.congrB {W : ℤ} {S PB B : ℕ} {μ ν : ℕ → ℤ} {lay : Sr2lakLay}
    {φ : Sr2lakDig lay} {TOFF REL : ℕ} (I : Sr2lake6ClIn W S PB μ φ TOFF REL)
    (hB1 : TOFF + sr2lagNTb lay + 1 ≤ B) (hB2 : sr2lake4RelEnd lay REL ≤ B)
    (h : ∀ a < B, ν a = μ a) : Sr2lake6ClIn W S PB ν φ TOFF REL := by
  obtain ⟨htoff, ⟨hrel, hgt⟩, relW, gtW, eTOFF, eREL, hPS, hSW, hXW⟩ := I
  have eR := hB2
  unfold sr2lake4RelEnd at eR
  refine ⟨fun c hc => ?_, ⟨fun c hc k hk => ?_, fun k hk => ?_⟩, relW, gtW, eTOFF, eREL, hPS,
    hSW, hXW⟩
  · rw [h _ (by omega)]; exact htoff c hc
  · rw [h _ (by have := sr2lake6_idxP' hc hk; omega)]; exact hrel c hc k hk
  · rw [h _ (by omega)]; exact hgt k hk

/-- The block size of the class expression. -/
def sr2lake6ClD : ℕ := 3 + sr2lnkrexDep sr2lake6ClE

/-- The time of the class fill. -/
def sr2lake6ClRT {lay : Sr2lakLay} (φ : Sr2lakDig lay) : ℕ :=
  sr2lake3FillT (sr2lake6ClN φ) (sr2lake6ClT φ + 80 * 11 + 40)

set_option maxHeartbeats 4000000 in
/-- **The class expression** (header prefix included). -/
theorem Sr2lnkrexG.sr2lake6_clE {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {lay : Sr2lakLay}
    {φ : Sr2lakDig lay} {TOFF REL H i : ℕ} (I : Sr2lake6ClIn W S PB ν φ TOFF REL)
    (hHd : ∀ s < 11, ν (H + s) = ((sr2lake6CH φ TOFF REL).getD s 0 : ℤ)) (hH : H + 11 ≤ PB)
    (hi : i < sr2lake6ClN φ) :
    Sr2lnkrexG W S PB D ν sr2lake6ClE [H, PB, i] (sr2lake6ClV φ i)
      (sr2lake6ClT φ + 80 * 11) := by
  have hb := Sr2lnkrexG.sr2lake6_clB (D := D) (H := H) I hi
  obtain ⟨-, -, -, -, eTOFF, eREL, hPS, hSW, hXW⟩ := I
  unfold sr2lake4RelEnd at eREL
  have hWn : ∀ n : ℕ, n ≤ 16 * (2 * sr2lake6ClX φ + 4) → (n : ℤ) ≤ W := fun n hn =>
    le_trans (by exact_mod_cast hn) hXW
  have hSn : ∀ n : ℕ, n ≤ S → (n : ℤ) ≤ W := fun n hn =>
    le_trans (by exact_mod_cast (show n ≤ S + 2 ^ sr2lake4WT lay + sr2lake4WT lay + 40 by
      rw [Nat.add_assoc, Nat.add_assoc]; exact le_trans hn (Nat.le_add_right _ _))) hSW
  have hNX : sr2lake6ClN φ + sr2lagNTb lay + sr2lake4WT lay + lay.nTy + lay.labS + lay.labT +
      2 ≤ sr2lake6ClX φ := by
    unfold sr2lake6ClX
    generalize 17 ^ lay.dX = t1
    generalize 17 ^ lay.dZ = t2
    omega
  have hPX : 17 ^ lay.dX + 17 ^ lay.dZ ≤ sr2lake6ClX φ := by
    unfold sr2lake6ClX; omega
  have hTN : sr2lake4Toff φ (sr2lagNTb lay) ≤ sr2lake6ClN φ := by
    unfold sr2lake6ClN
    have := Nat.le_mul_of_pos_right (sr2lake4Toff φ (sr2lagNTb lay))
      (show 0 < 1 + lay.nTy by omega)
    omega
  have := Sr2lnkrexG.pre (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (kH := 0) (H := H)
    (fun s => (sr2lake6CH φ TOFF REL).getD s 0) (b := sr2lake6ClB) (hSn S le_rfl) 11 0
    [H, PB, i] (by simp) rfl (by omega) (fun s hs => ⟨by simpa using hHd s hs, Or.inl (by omega),
      ?_⟩) hb
  · exact this
  · rw [Nat.zero_add]
    interval_cases s <;> simp only [sr2lake6CH, List.getD_cons_succ, List.getD_cons_zero]
    · exact hSn _ (by omega)
    · exact hWn _ (by omega)
    · exact hWn _ (by omega)
    · exact hWn _ (by omega)
    · exact hSn _ (by omega)
    · exact hWn _ (by omega)
    · exact hSn _ (by omega)
    · exact hWn _ (by omega)
    · exact hWn _ (by omega)
    · exact hWn _ (le_trans (le_trans (Nat.le_add_right _ _) hPX) (by omega))
    · exact hWn _ (le_trans (le_trans (Nat.le_add_left _ _) hPX) (by omega))

set_option maxHeartbeats 4000000 in
/-- **The class fill.** -/
theorem sr2lake6_cl_meets {lim : Limits} {P : Program} {p d q iDiv iPow iLog : ℕ}
    (hp : P[p]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lake3XBody iDiv iPow iLog sr2lake6ClE))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {lay : Sr2lakLay} {φ : Sr2lakDig lay} {μ : ℕ → ℤ}
    {TOFF REL H CLS PB : ℕ} (I : Sr2lake6ClIn lim.word lim.space PB μ φ TOFF REL)
    (hHd : ∀ s < 11, μ (H + s) = ((sr2lake6CH φ TOFF REL).getD s 0 : ℤ)) (hHA : H + 11 ≤ CLS)
    (hTA : TOFF + sr2lagNTb lay + 1 ≤ CLS) (hRA : sr2lake4RelEnd lay REL ≤ CLS)
    (hAP : CLS + sr2lake6ClN φ ≤ PB) (hsp : PB + sr2lake6ClD ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 1 < lim.depth) :
    Meets lim P p d [(CLS : ℤ), (sr2lake6ClN φ : ℤ), (H : ℤ), (PB : ℤ)] μ (sr2lake6ClRT φ)
      (fun r μ' => r = 0 ∧ Sr2lake4ClsAt μ' CLS lay.nTy (sr2lake4Cls φ) ∧
        ∀ x < PB, (x < CLS ∨ CLS + sr2lake6ClN φ ≤ x) → μ' x = μ x) := by
  have hm := sr2lake3FillX_meets (lim := lim) (d := d) (A := CLS) (n := sr2lake6ClN φ) (H := H)
    (PB := PB) (D := sr2lake6ClD) (t := sr2lake6ClT φ + 80 * 11) (μ := μ) hp hq hdiv hpow hlog
    (sr2lake6ClV φ) hAP (by unfold sr2lake6ClD; omega) hsp hsw hd
    (fun i hi μc _ hkeep => by
      have hin : ∀ a < CLS, sr2lnkrtEdIn PB [(H : ℤ), (PB : ℤ), (i : ℤ)] μc a = μ a := by
        intro a ha
        rw [sr2lnkrtEd_in_out (Or.inl (by omega)), hkeep _ (by omega) (Or.inl ha)]
      exact Sr2lnkrexG.sr2lake6_clE (I.congrB hTA hRA hin)
        (fun s hs => by rw [hin _ (by omega)]; exact hHd s hs) (by omega) hi)
  have hTN : sr2lake4Toff φ (sr2lagNTb lay) * (1 + lay.nTy) + 1 = sr2lake6ClN φ := by
    unfold sr2lake6ClN; ring
  refine hm.mono (by unfold sr2lake6ClRT; omega) fun r μ' ⟨h1, h2, h3⟩ => ⟨h1, ?_, h3⟩
  have hidx : ∀ τ < sr2lake4Toff φ (sr2lagNTb lay), ∀ r ≤ lay.nTy,
      1 + (1 + lay.nTy) * τ + r < sr2lake6ClN φ := by
    intro τ hτ r hr
    have : (1 + lay.nTy) * (τ + 1) ≤ (1 + lay.nTy) * sr2lake4Toff φ (sr2lagNTb lay) :=
      Nat.mul_le_mul_left _ hτ
    rw [Nat.mul_add, Nat.mul_one] at this
    have e : sr2lake6ClN φ = 1 + (1 + lay.nTy) * sr2lake4Toff φ (sr2lagNTb lay) := by
      unfold sr2lake6ClN; ring
    rw [e]; omega
  refine ⟨?_, fun τ hτ => ?_⟩
  · have := h2 0 (by omega)
    rw [Nat.add_zero, sr2lake6_clV_hd] at this
    rw [this, sr2lake6_cls_len]
  · have hτ' : τ < sr2lake4Toff φ (sr2lagNTb lay) := by rwa [sr2lake6_cls_len] at hτ
    rw [sr2lake6_cls_get φ hτ]
    refine ⟨?_, by simp [sr2lake4Sigs], fun r hr => ?_⟩
    · have := h2 _ (hidx τ hτ' 0 (by omega))
      rw [Nat.add_zero, sr2lake6_clV_pop] at this
      rw [← Nat.add_assoc] at this
      exact this
    · have hr' : r < lay.nTy := by simpa [sr2lake4Sigs] using hr
      have := h2 _ (hidx τ hτ' (1 + r) (by omega))
      rw [show 1 + (1 + lay.nTy) * τ + (1 + r) = 1 + (1 + lay.nTy) * τ + 1 + r by omega,
        sr2lake6_clV_sig φ τ r hr'] at this
      simp only [sr2lake4Sigs, List.getElem_map, List.getElem_range]
      rw [show CLS + 1 + (1 + lay.nTy) * τ + 1 + r = CLS + (1 + (1 + lay.nTy) * τ + 1 + r) by
        omega]
      exact this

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
# W16(a) affine kind RAM, wEdges: the bridges to the labelling (`ModSr2LayAffineKindRamEdBr`)

Prefix `sr2lake6`. The class list of the affine tuples is `sr2lake4Cls φ`
(**`sr2lake6_cls_bridge`**) and the etup of the affine labelling is the callback value
`sr2lake6EtV` (**`sr2lake6_etup_bridge`**, by definition).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay) {numR numI numJ w nP : ℕ}
  (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP) (F : Sr2lcFrame numR numJ nP)
  (rd : Sr2lcRd numI w) (ξ : ℕ → ZMod (2 ^ w)) (v₀ : Fin numR) (j₀ : Fin numJ)


theorem sr2lake6_cls_bridge :
    (sr2lvtTups inst π F rd ξ (sr2lagLab φ π v₀ j₀)).map (fun c => (c.pop, c.sig)) =
      sr2lake4Cls φ := by
  unfold sr2lvtTups
  rw [List.map_map]
  apply List.ext_getElem
  · rw [List.length_map, List.length_range, sr2lake6_cls_len, ← sr2lake3_tups_len]; rfl
  · intro τ h1 h2
    have hτ : τ < sr2lake4Toff φ (sr2lagNTb lay) := by rwa [sr2lake6_cls_len] at h2
    rw [sr2lake6_cls_get φ h2, List.getElem_map, List.getElem_range]
    simp only [Function.comp, sr2lvtTup, sr2lagLab, sr2lake4Pop, sr2lake4Sigs,
      sr2lake3_tbAt φ hτ]

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# W16(a) affine kind RAM, wEdges: the lay-generic core, contract (`ModSr2LayAffineKindRamEdCoreIf`)

Prefix `sr2lake6`. **`Sr2lake6CoreSpecE`** is the contract of the lay-generic wEdges core.
The frame tables are given as in `Sr2lkrgSpecE`. `EB` is a runtime bound on the
number of edges, and the edge table gets `1 + 5·EB` cells; the LAY record, the CX/CK digit tables and REL/GT are given in
memory. The core writes the edge table at `O` and the class table at `CLS`, both inside
`[O, END)`: `Sr2lcEdgesLoc μ' O CLS lay.nTy END inst π F (sr2lagLab φ π v₀ j₀).etup
(sr2lake4Cls φ)`. This implies `Sr2lcEdgesAt` (take `μ'' = μ'`).

Plan of the body (`ModSr2LayAffineKindRamEdCoreC`): W (`Sr2lkrgSpecE`) at `O` with scratch from
`O + 1 + 5·EB`; read the layout constants from LAY; write the headers (`sr2lake6PH`,
`sr2lake3ToffH`, `sr2lake6CH`, `sr2lake6Hd`) above the writer scratch; then P
(`sr2lake6_pt_meets`), TOFF (`sr2lake3_toff_meets`), B (`sr2lake6_cl_meets`, the class table at
`CLS`), and E (`sr2lkrgEt_goal` with the callback `sr2lake6_cb`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

/-- The args of the core. -/
def sr2lake6CoreArgs (numR numJ nP BIN ROW LOFF POOL LAY NTY CXP CKP REL OUTC O EB : ℕ) :
    List ℤ :=
  [(numR : ℤ), (numJ : ℤ), (nP : ℤ), (BIN : ℤ), (ROW : ℤ), (LOFF : ℤ), (POOL : ℤ), (LAY : ℤ),
    (NTY : ℤ), (CXP : ℤ), (CKP : ℤ), (REL : ℤ), (OUTC : ℤ), (O : ℤ), (EB : ℤ)]

/-- **The contract of the lay-generic wEdges core**: relocatable code `code`, need
`need lay numR numJ nP EB` (at `O`), time `T lay numR numJ nP EB`, output inside
`[O, O + bnd lay numR numJ nP EB)`. -/
def Sr2lake6CoreSpecE (code : ℕ → List Stmt) (need : Sr2lakLay → ℕ → ℕ → ℕ → ℕ → Need)
    (T bnd : Sr2lakLay → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (P : Program) (b : ℕ), Sr2lkrgCode code P b →
  ∀ (lim : Limits) (dp : ℕ) {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (F : Sr2lcFrame numR numJ nP) (lay : Sr2lakLay)
    (φ : Sr2lakDig lay) (v₀ : Fin numR) (j₀ : Fin numJ) (μ : ℕ → ℤ)
    (BIN ROW LOFF POOL LAY CXP CKP REL OUTC O EB : ℕ),
    -- the frame tables (as in `Sr2lkrgSpec`)
    (∀ (v : Fin numR) (a : Fin nP), μ (BIN + (v.val * nP + a.val)) = ((F.bin (v, a)).val : ℤ)) →
    (∀ (v : Fin numR) (a : Fin nP), μ (ROW + (v.val * nP + a.val)) = ((F.row (v, a)).val : ℤ)) →
    (∀ (v' : Fin numR) (j : Fin numJ), (inst.L v' j).Nonempty ↔
      μ (LOFF + (v'.val * numJ + j.val)) < μ (LOFF + (v'.val * numJ + j.val + 1))) →
    (∀ j : Fin numJ, μ (POOL + j.val) = ((π j).val : ℤ)) →
    (sr2lkrgEL inst π (fun P => (F.bin P).val) (fun P => (F.row P).val)).length ≤ EB →
    -- the layout record, the point digits, REL and GT
    Seg μ LAY (sr2lakqLay lay) →
    (∀ (v : Fin numR) (a : Fin nP) (i : Fin lay.dX),
      μ (CXP + (v.val * nP + a.val) * lay.dX + i.val) =
        ((sr2lagCX φ (sr2lagU φ v.val a.val) i).val : ℤ)) →
    (∀ (v : Fin numR) (a : Fin nP) (i : Fin lay.dZ),
      μ (CKP + (v.val * nP + a.val) * lay.dZ + i.val) =
        ((sr2lagCK φ (sr2lagU φ v.val a.val) (sr2lagV φ v.val a.val) i).val : ℤ)) →
    Sr2lake4RelAt μ REL φ →
    -- everything below `O`
    BIN + numR * nP ≤ O → ROW + numR * nP ≤ O → LOFF + numR * numJ + 1 ≤ O →
    POOL + numJ ≤ O → LAY + (sr2lakqLay lay).length ≤ O → CXP + numR * nP * lay.dX ≤ O →
    CKP + numR * nP * lay.dZ ≤ O → sr2lake4RelEnd lay REL ≤ O → OUTC < O →
    (need lay numR numJ nP EB).Ok lim O dp →
    Meets lim P b dp (sr2lake6CoreArgs numR numJ nP BIN ROW LOFF POOL LAY lay.nTy CXP CKP REL OUTC O EB)
      μ (T lay numR numJ nP EB)
      (fun res μ' => ∃ CLS END : ℕ, res = (END : ℤ) ∧ μ' OUTC = (CLS : ℤ) ∧ O < CLS ∧
        O + 1 + 5 * (sr2lcEdges inst π F).card ≤ CLS ∧ CLS ≤ END ∧
        END ≤ O + bnd lay numR numJ nP EB ∧
        Sr2lcEdgesLoc μ' O CLS lay.nTy END inst π F (sr2lagLab φ π v₀ j₀).etup
          (sr2lake4Cls φ) ∧
        ∀ a < O, a ≠ OUTC → μ' a = μ a)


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
# Stage C1, the root frame: the `MID` recomposition (`ModSr2Hub2PlanQCoreCFrMid`)

Prefix `sr2h2qccf`. Part P2 of the design note in `ModSr2Hub2PlanQCoreCFr`.

The expression `sr2h2qccfME` (environment `[H, PB, i]`, header `H`) is the value
`MID'[(i / n)·numJ' + SRK[i % n]·nSub + SUB[i % n]]` of the composed table
`MID[v·n + j] = MID'[v·numJ' + e j]`, `e j = SRK j·nSub + SUB j`. Header words:
`H+0 n, H+1 nSub, H+2 SUB, H+3 SRK, H+4 MID', H+5 numJ'`.
Rule `sr2h2qccf_mE`. The fill itself is `sr2lakrfx_meets` (ModSr2LayAffineKindRamFrX) with
`OUT = MID`, `n := n·n`, `CTX = H`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

section Defs

open Sr2lnkrexE

/-- A header word `ld (H + k)`, `H` the fourth word `CTX` of the fill environment. -/
def sr2h2qccfHd (k : ℕ) : Sr2lnkrexE := ld (add (v 3) (c k))

/-- **The recomposition expression** at the fill environment `[N, OUT, PB, CTX = H, i]`. -/
def sr2h2qccfME : Sr2lnkrexE :=
  lett (ld (v 3))
  (lett (sr2lnkrexmLdiv 6 (v 4) (v 5))
  (lett (sub (v 4) (mul (v 6) (v 5)))
    (ld (add (sr2h2qccfHd 4)
      (add (mul (v 6) (sr2h2qccfHd 5))
        (add (mul (ld (add (sr2h2qccfHd 3) (v 7))) (sr2h2qccfHd 1))
          (ld (add (sr2h2qccfHd 2) (v 7)))))))))

end Defs

section Rules

open Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

/-- Time of the recomposition address. -/
def sr2h2qccfMET (N n : ℕ) : ℕ := sr2lnkrexmLdT N n + 2000

/-- A header read at the fill environment. -/
theorem sr2h2qccf_hd {env : List ℕ} {H k y : ℕ} (h0 : 3 < env.length) (hH : env.getD 3 0 = H)
    (hy : ν (H + k) = y) (hP : H + k < PB) (hPS : PB ≤ S) (hSW : (S : ℤ) ≤ W) (hyW : (y : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2h2qccfHd k) env y 60 := by
  have hv := Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (y := H) h0 hH
    (by omega)
  have hc := Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env) (n := k)
    (by omega)
  have ha := Sr2lnkrexG.add hv hc (by push_cast; omega)
  exact (Sr2lnkrexG.ldv ha (by omega) (Or.inl hP) hy hyW).mono (by omega)

/-- **The recomposition rule** at the fill environment `[NT, OUT, PB, H, i]`. -/
theorem sr2h2qccf_mE {H i n nS SB RK MP nJ s r m NT OUT V : ℕ}
    (h0 : ν H = n) (h1 : ν (H + 1) = nS) (h2 : ν (H + 2) = SB) (h3 : ν (H + 3) = RK)
    (h4 : ν (H + 4) = MP) (h5 : ν (H + 5) = nJ)
    (hs : ν (SB + i % n) = s) (hr : ν (RK + i % n) = r)
    (hm : ν (MP + (i / n * nJ + (r * nS + s))) = m)
    (aH : H + 5 < PB) (aS : SB + i % n < PB) (aR : RK + i % n < PB)
    (aM : MP + (i / n * nJ + (r * nS + s)) < PB) (hPS : PB ≤ S) (hSW : (S : ℤ) ≤ W)
    (hn : 1 ≤ n) (hiN : i < NT)
    (hVW : (V : ℤ) ≤ W) (hW1 : ((16 * (NT + n + 2) : ℕ) : ℤ) ≤ W)
    (hv : n ≤ V ∧ nS ≤ V ∧ SB ≤ V ∧ RK ≤ V ∧ MP ≤ V ∧ nJ ≤ V ∧ s ≤ V ∧ r ≤ V ∧ m ≤ V ∧
      i / n * nJ ≤ V ∧ r * nS ≤ V ∧ r * nS + s ≤ V ∧ i / n * nJ + (r * nS + s) ≤ V) :
    Sr2lnkrexG W S PB D ν sr2h2qccfME [NT, OUT, PB, H, i] m (sr2h2qccfMET NT n) := by
  obtain ⟨vn, vnS, vSB, vRK, vMP, vnJ, vs, vr, vm, vq, vrn, vrs, vsum⟩ := hv
  have hVn : ∀ x : ℕ, x ≤ V → (x : ℤ) ≤ W := fun x hx => le_trans (by exact_mod_cast hx) hVW
  have hn4 : Sr2lnkrexG W S PB D ν (.ld (.v 3)) [NT, OUT, PB, H, i] n 30 :=
    (Sr2lnkrexG.ldv (Sr2lnkrexG.vat (y := H) (by simp) rfl (by omega)) (by omega)
      (Or.inl (by omega)) h0 (hVn n vn)).mono (by omega)
  have hi4 : Sr2lnkrexG W S PB D ν (.v 4) [NT, OUT, PB, H, i, n] i 15 :=
    Sr2lnkrexG.vat (y := i) (by simp) rfl (by push_cast at hW1; omega)
  have hn5 : Sr2lnkrexG W S PB D ν (.v 5) [NT, OUT, PB, H, i, n, i] n 15 :=
    Sr2lnkrexG.vat (y := n) (by simp) rfl (hVn n vn)
  have hq5 := Sr2lnkrexG.ldiv (ℓ := 6) (by simp) hi4 hn5 hn (by push_cast at hW1 ⊢; omega)
  have hi5 : Sr2lnkrexG W S PB D ν (.v 4) [NT, OUT, PB, H, i, n, i / n] i 15 :=
    Sr2lnkrexG.vat (y := i) (by simp) rfl (by push_cast at hW1; omega)
  have hq5' : Sr2lnkrexG W S PB D ν (.v 6) [NT, OUT, PB, H, i, n, i / n] (i / n) 15 :=
    Sr2lnkrexG.vat (y := i / n) (by simp) rfl
      (by have := Nat.div_le_self i n; push_cast at hW1; omega)
  have hn5' : Sr2lnkrexG W S PB D ν (.v 5) [NT, OUT, PB, H, i, n, i / n] n 15 :=
    Sr2lnkrexG.vat (y := n) (by simp) rfl (hVn n vn)
  have hmul5 := Sr2lnkrexG.mul hq5' hn5'
    (le_trans (Nat.cast_le.2 ((Nat.div_mul_le_self i n).trans hiN.le))
      (by push_cast at hW1 ⊢; omega))
  have hj6 := Sr2lnkrexG.sub hi5 hmul5
  have hjmod : i - i / n * n = i % n := by
    have := Nat.div_add_mod i n; rw [Nat.mul_comm] at this; omega
  rw [hjmod] at hj6
  set e6 : List ℕ := [NT, OUT, PB, H, i, n, i / n, i % n] with he6
  have hd6 : ∀ k, k ≤ 5 → ∀ y : ℕ, ν (H + k) = (y : ℤ) → y ≤ V →
      Sr2lnkrexG W S PB D ν (sr2h2qccfHd k) e6 y 60 := fun k hk y hy hyV =>
    sr2h2qccf_hd (H := H) (by simp [he6]) rfl hy (by omega) hPS hSW (hVn y hyV)
  have hv4 : Sr2lnkrexG W S PB D ν (.v 6) e6 (i / n) 15 :=
    Sr2lnkrexG.vat (y := i / n) (by simp [he6]) rfl
      (by have := Nat.div_le_self i n; push_cast at hW1; omega)
  have hv5 : Sr2lnkrexG W S PB D ν (.v 7) e6 (i % n) 15 :=
    Sr2lnkrexG.vat (y := i % n) (by simp [he6]) rfl
      (by have := Nat.mod_le i n; push_cast at hW1; omega)
  have hSUB := sr2h2qccd_tb (hd6 2 (by omega) SB h2 vSB) hv5 hs aS hPS hSW (hVn s vs)
  have hRK := sr2h2qccd_tb (hd6 3 (by omega) RK h3 vRK) hv5 hr aR hPS hSW (hVn r vr)
  have hm1 := Sr2lnkrexG.mul hRK (hd6 1 (by omega) nS h1 vnS) (hVn _ vrn)
  have hm2 := Sr2lnkrexG.add hm1 hSUB (hVn _ vrs)
  have hm3 := Sr2lnkrexG.mul hv4 (hd6 5 (by omega) nJ h5 vnJ) (hVn _ vq)
  have hm4 := Sr2lnkrexG.add hm3 hm2 (hVn _ vsum)
  have hres := sr2h2qccd_tb (hd6 4 (by omega) MP h4 vMP) hm4 hm aM hPS hSW (hVn m vm)
  have hL6 := Sr2lnkrexG.lett hj6 hres
  have hL5 := Sr2lnkrexG.lett hq5 hL6
  have hL4 := Sr2lnkrexG.lett hn4 hL5
  have t1 : sr2lnkrexmLdT i n ≤ sr2lnkrexmLdT NT n := sr2lnkrexm_ldT_mono hiN.le le_rfl
  refine hL4.mono ?_
  unfold sr2h2qccfMET
  omega

/-- **The fill meets**: `MID[i] = MID'[i / n · numJ' + (rk (i % n)·nSub + sb (i % n))]`.
Header `H` (`n, nSub, SUB, SRK, MID', numJ'`), tables `SUB = sb`, `SRK = rk`, `MID' = mp`. -/
theorem sr2h2qccf_mid_meets {lim : Limits} {P : Program} {p iE iDiv iPow iLog d D : ℕ}
    (hp : P[p]? = some (sr2lakrfxBody iE))
    (hE : P[iE]? = some (sr2lnkrexBody 5 2 iDiv iPow iLog sr2h2qccfME))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    {μ : ℕ → ℤ} {n nS SB RK MP nJ H OUT PB V : ℕ} {sb rk mp : ℕ → ℕ}
    (h0 : μ H = n) (h1 : μ (H + 1) = nS) (h2 : μ (H + 2) = SB) (h3 : μ (H + 3) = RK)
    (h4 : μ (H + 4) = MP) (h5 : μ (H + 5) = nJ)
    (hSB : ∀ j < n, μ (SB + j) = sb j) (hRK : ∀ j < n, μ (RK + j) = rk j)
    (hMP : ∀ a < n * nJ, μ (MP + a) = mp a)
    (hbd : ∀ j < n, rk j * nS + sb j < nJ) (hn : 1 ≤ n)
    (hPH : H + 6 ≤ PB) (hPS : SB + n ≤ PB) (hPR : RK + n ≤ PB) (hPM : MP + n * nJ ≤ PB)
    (hOP : OUT + n * n ≤ PB)
    (hdis : ∀ a, (H ≤ a ∧ a < H + 6) ∨ (SB ≤ a ∧ a < SB + n) ∨ (RK ≤ a ∧ a < RK + n) ∨
      (MP ≤ a ∧ a < MP + n * nJ) → a < OUT ∨ OUT + n * n ≤ a)
    (hD : 5 + sr2lnkrexDep sr2h2qccfME ≤ D) (hsp : PB + D ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hHW : (H : ℤ) ≤ lim.word) (hd : d + 1 < lim.depth)
    (hVW : (V : ℤ) ≤ lim.word) (hW1 : ((16 * (n * n + n + 2) : ℕ) : ℤ) ≤ lim.word)
    (hv : n ≤ V ∧ nS ≤ V ∧ SB ≤ V ∧ RK ≤ V ∧ MP ≤ V ∧ nJ ≤ V ∧ n * nJ ≤ V ∧
      (∀ j < n, rk j ≤ V ∧ sb j ≤ V ∧ rk j * nS ≤ V ∧ rk j * nS + sb j ≤ V) ∧
      (∀ a < n * nJ, mp a ≤ V)) :
    Meets lim P p d [((n * n : ℕ) : ℤ), (OUT : ℤ), (PB : ℤ), (H : ℤ)] μ
      (sr2lakrfxT (n * n) (sr2h2qccfMET (n * n) n))
      (fun _ μ' => (∀ i < n * n, μ' (OUT + i) =
          (mp (i / n * nJ + (rk (i % n) * nS + sb (i % n))) : ℕ)) ∧
        ∀ a < PB, (a < OUT ∨ OUT + n * n ≤ a) → μ' a = μ a) := by
  obtain ⟨vn, vnS, vSB, vRK, vMP, vnJ, vnnJ, vjs, vmp⟩ := hv
  refine sr2lakrfx_meets (e := sr2h2qccfME) (f := fun i =>
    mp (i / n * nJ + (rk (i % n) * nS + sb (i % n)))) hp hE hdiv hpow hlog hOP hD hsp hsw hHW hd ?_
  intro i hi ν hag
  have hin : i % n < n := Nat.mod_lt _ (by omega)
  have hbj := hbd _ hin
  have hq : i / n < n := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]; exact hi
  have hidx : i / n * nJ + (rk (i % n) * nS + sb (i % n)) < n * nJ := by
    have : (i / n + 1) * nJ ≤ n * nJ := Nat.mul_le_mul_right _ hq
    nlinarith
  have hag' : ∀ a, (H ≤ a ∧ a < H + 6) ∨ (SB ≤ a ∧ a < SB + n) ∨ (RK ≤ a ∧ a < RK + n) ∨
      (MP ≤ a ∧ a < MP + n * nJ) → a < PB → ν a = μ a := fun a ha hP =>
    hag a hP (hdis a ha)
  obtain ⟨vr, vs, vrn, vrs⟩ := vjs _ hin
  refine sr2h2qccf_mE (H := H) (n := n) (nS := nS) (SB := SB) (RK := RK) (MP := MP) (nJ := nJ)
    (s := sb (i % n)) (r := rk (i % n)) (m := mp (i / n * nJ + (rk (i % n) * nS + sb (i % n))))
    (NT := n * n) (OUT := OUT) (V := V) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by omega) (by omega) (by omega)
    (by omega) (by omega) ?_ hn hi hVW hW1 ?_
  · rw [hag' H (Or.inl ⟨le_rfl, by omega⟩) (by omega)]; exact h0
  · rw [hag' (H + 1) (Or.inl ⟨by omega, by omega⟩) (by omega)]; exact h1
  · rw [hag' (H + 2) (Or.inl ⟨by omega, by omega⟩) (by omega)]; exact h2
  · rw [hag' (H + 3) (Or.inl ⟨by omega, by omega⟩) (by omega)]; exact h3
  · rw [hag' (H + 4) (Or.inl ⟨by omega, by omega⟩) (by omega)]; exact h4
  · rw [hag' (H + 5) (Or.inl ⟨by omega, by omega⟩) (by omega)]; exact h5
  · rw [hag' (SB + i % n) (Or.inr (Or.inl ⟨by omega, by omega⟩)) (by omega)]; exact hSB _ hin
  · rw [hag' (RK + i % n) (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))) (by omega)]
    exact hRK _ hin
  · rw [hag' _ (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))) (by omega)]
    exact hMP _ hidx
  · exact hsw
  · refine ⟨vn, vnS, vSB, vRK, vMP, vnJ, vs, vr, vmp _ hidx, ?_, vrn, vrs, ?_⟩ <;> omega

end Rules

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
# Stage C1, the root frame: the `POOL` fill (`ModSr2Hub2PlanQCoreCFrPl`)

Prefix `sr2h2qccf`. `POOL[j'] = j' % nSub` for `j' < J'`, by the FrX fill (`sr2lakrfx_meets`) with the
expression `sr2h2qccfPE` (environment `[N, OUT, PB, CTX, i]`, `CTX` the cell holding `nSub`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

section Defs

open Sr2lnkrexE

/-- **The pool expression**: `i % M[CTX]`. -/
def sr2h2qccfPE : Sr2lnkrexE :=
  lett (ld (v 3)) (lett (sr2lnkrexmLdiv 6 (v 4) (v 5)) (sub (v 4) (mul (v 6) (v 5))))

end Defs

section Rules

open Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

theorem sr2h2qccf_pE {H i n NT OUT : ℕ} (h0 : ν H = n) (aH : H < PB) (hPS : PB ≤ S)
    (hSW : (S : ℤ) ≤ W) (hn : 1 ≤ n) (hiN : i < NT) (hVW : (n : ℤ) ≤ W)
    (hW1 : ((16 * (NT + n + 2) : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν sr2h2qccfPE [NT, OUT, PB, H, i] (i % n) (sr2h2qccfMET NT n) := by
  have hVn : ∀ x : ℕ, x ≤ n → (x : ℤ) ≤ W := fun x hx => le_trans (by exact_mod_cast hx) hVW
  have hn4 : Sr2lnkrexG W S PB D ν (.ld (.v 3)) [NT, OUT, PB, H, i] n 30 :=
    (Sr2lnkrexG.ldv (Sr2lnkrexG.vat (y := H) (by simp) rfl (by omega)) (by omega)
      (Or.inl (by omega)) h0 hVW).mono (by omega)
  have hi4 : Sr2lnkrexG W S PB D ν (.v 4) [NT, OUT, PB, H, i, n] i 15 :=
    Sr2lnkrexG.vat (y := i) (by simp) rfl (by push_cast at hW1; omega)
  have hn5 : Sr2lnkrexG W S PB D ν (.v 5) [NT, OUT, PB, H, i, n, i] n 15 :=
    Sr2lnkrexG.vat (y := n) (by simp) rfl hVW
  have hq5 := Sr2lnkrexG.ldiv (ℓ := 6) (by simp) hi4 hn5 hn (by push_cast at hW1 ⊢; omega)
  have hi5 : Sr2lnkrexG W S PB D ν (.v 4) [NT, OUT, PB, H, i, n, i / n] i 15 :=
    Sr2lnkrexG.vat (y := i) (by simp) rfl (by push_cast at hW1; omega)
  have hq5' : Sr2lnkrexG W S PB D ν (.v 6) [NT, OUT, PB, H, i, n, i / n] (i / n) 15 :=
    Sr2lnkrexG.vat (y := i / n) (by simp) rfl
      (by have := Nat.div_le_self i n; push_cast at hW1; omega)
  have hn5' : Sr2lnkrexG W S PB D ν (.v 5) [NT, OUT, PB, H, i, n, i / n] n 15 :=
    Sr2lnkrexG.vat (y := n) (by simp) rfl hVW
  have hmul5 := Sr2lnkrexG.mul hq5' hn5'
    (le_trans (Nat.cast_le.2 ((Nat.div_mul_le_self i n).trans hiN.le))
      (by push_cast at hW1 ⊢; omega))
  have hj6 := Sr2lnkrexG.sub hi5 hmul5
  have hjmod : i - i / n * n = i % n := by
    have := Nat.div_add_mod i n; rw [Nat.mul_comm] at this; omega
  rw [hjmod] at hj6
  have hL5 := Sr2lnkrexG.lett hq5 hj6
  have hL4 := Sr2lnkrexG.lett hn4 hL5
  have t1 : sr2lnkrexmLdT i n ≤ sr2lnkrexmLdT NT n := sr2lnkrexm_ldT_mono hiN.le le_rfl
  refine hL4.mono ?_
  unfold sr2h2qccfMET
  omega

/-- **The pool fill meets**: `POOL[i] = i % nSub` for `i < J`. `CTX` holds `nSub`. -/
theorem sr2h2qccf_pool_meets {lim : Limits} {P : Program} {p iE iDiv iPow iLog d D : ℕ}
    (hp : P[p]? = some (sr2lakrfxBody iE))
    (hE : P[iE]? = some (sr2lnkrexBody 5 2 iDiv iPow iLog sr2h2qccfPE))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    {μ : ℕ → ℤ} {nS J POOL PB CTX : ℕ} (h0 : μ CTX = nS) (hn : 1 ≤ nS)
    (hCP : CTX < PB) (hOP : POOL + J ≤ PB)
    (hdis : CTX < POOL ∨ POOL + J ≤ CTX)
    (hD : 5 + sr2lnkrexDep sr2h2qccfPE ≤ D) (hsp : PB + D ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hHW : (CTX : ℤ) ≤ lim.word) (hd : d + 1 < lim.depth)
    (hVW : (nS : ℤ) ≤ lim.word) (hW1 : ((16 * (J + nS + 2) : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [(J : ℤ), (POOL : ℤ), (PB : ℤ), (CTX : ℤ)] μ
      (sr2lakrfxT J (sr2h2qccfMET J nS))
      (fun _ μ' => (∀ i < J, μ' (POOL + i) = ((i % nS : ℕ) : ℤ)) ∧
        ∀ a < PB, (a < POOL ∨ POOL + J ≤ a) → μ' a = μ a) := by
  refine sr2lakrfx_meets (e := sr2h2qccfPE) (f := fun i => i % nS) hp hE hdiv hpow hlog hOP hD hsp
    hsw hHW hd ?_
  intro i hi ν hag
  have hc : ν CTX = nS := by
    rw [hag CTX hCP (by omega)]; exact h0
  exact sr2h2qccf_pE (H := CTX) (OUT := POOL) hc hCP (by omega) hsw hn hi hVW hW1

end Rules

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
# W16(a) affine kind RAM, wFrame: the group tables as counting expressions (`ModSr2LayAffineKindRamFrGc`)

Prefix `sr2lakrfg`. Expressions for the fill procedure (`sr2lakrfx_meets`, entry at level 4,
context record `CTX` at level 3) that compute the group structure from the block codes
`RC[β] = sr2lakrfgRC φ SM β` (ModSr2LayAffineKindRamFrGe) by counting:

* `sr2lakrfgEPos`: `POS[β] = #{β' < β : RC β' = RC β}` (`= sr2lakrfgPos`);
* `sr2lakrfgERk`: `RK[β] = #{β' < nB : POS β' = 0 ∧ RC β' < RC β}` (`= sr2lakrfgRk`);
* `sr2lakrfgEG`: `G = #{β : POS β = 0}` (`= |sr2lagGrp φ|`);
* `sr2lakrfgENg`: `NG[g] = #{β : RK β = g}` (`= |sr2lagGBlks φ g|`);
* `sr2lakrfgEKk`: `KK[g] = (NG[g] + t − 1) / t` (`= sr2lagKK φ g`);
* `sr2lakrfgESl`: `SL[(s·G + g)·nB + c] = Σ_β [RK β = g ∧ POS β = c·t + s] (β + 1)`
  (`= β + 1` when `sr2lagSlotBlk φ s g c = some β`, else `0`).

The context record: `sr2lakrfgCtx` (the offsets `CTX[k]` used by all wFrame expressions).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-! ## 1. The context record -/

def sr2lakrfgcT : ℕ := 6
def sr2lakrfgcNB : ℕ := 7
def sr2lakrfgcRC : ℕ := 8
def sr2lakrfgcPOS : ℕ := 9
def sr2lakrfgcRK : ℕ := 10
def sr2lakrfgcNG : ℕ := 12

/-- Read `CTX[k]`. -/
def sr2lakrfgP (k : ℕ) : Sr2lnkrexE := ld (add (v 3) (c k))

/-- `[a = b]`. -/
def sr2lakrfgIEq (a b : Sr2lnkrexE) : Sr2lnkrexE := eq a b (c 1) (c 0)

/-- `[a < b]`. -/
def sr2lakrfgILt (a b : Sr2lnkrexE) : Sr2lnkrexE := lt a b (c 1) (c 0)

/-- The read `TAB[x]` with `TAB` at level `kt` and `x` at level `kx`. -/
def sr2lakrfgRd (kt kx : ℕ) : Sr2lnkrexE := ld (add (v kt) (v kx))

/-! ## 2. The expressions -/

/-- `POS[β]` (levels: `RC 5`, loop `6`). -/
def sr2lakrfgEPos : Sr2lnkrexE :=
  lett (sr2lakrfgP sr2lakrfgcRC) <|
  red .sum (v 4) (c 0) (sr2lakrfgIEq (sr2lakrfgRd 5 6) (sr2lakrfgRd 5 4))

/-- `RK[β]` (levels: `RC 5`, `POS 6`, `nB 7`, loop `8`). -/
def sr2lakrfgERk : Sr2lnkrexE :=
  lett (sr2lakrfgP sr2lakrfgcRC) <| lett (sr2lakrfgP sr2lakrfgcPOS) <|
  lett (sr2lakrfgP sr2lakrfgcNB) <|
  red .sum (v 7) (c 0)
    (mul (sr2lakrfgIEq (sr2lakrfgRd 6 8) (c 0)) (sr2lakrfgILt (sr2lakrfgRd 5 8) (sr2lakrfgRd 5 4)))

/-- `G` (levels: `POS 5`, `nB 6`, loop `7`). -/
def sr2lakrfgEG : Sr2lnkrexE :=
  lett (sr2lakrfgP sr2lakrfgcPOS) <| lett (sr2lakrfgP sr2lakrfgcNB) <|
  red .sum (v 6) (c 0) (sr2lakrfgIEq (sr2lakrfgRd 5 7) (c 0))

/-- `NG[g]` (levels: `RK 5`, `nB 6`, loop `7`). -/
def sr2lakrfgENg : Sr2lnkrexE :=
  lett (sr2lakrfgP sr2lakrfgcRK) <| lett (sr2lakrfgP sr2lakrfgcNB) <|
  red .sum (v 6) (c 0) (sr2lakrfgIEq (sr2lakrfgRd 5 7) (v 4))

/-- `KK[g]` (levels: `NG 5`, `t 6`). -/
def sr2lakrfgEKk : Sr2lnkrexE :=
  lett (sr2lakrfgP sr2lakrfgcNG) <| lett (sr2lakrfgP sr2lakrfgcT) <|
  Sr2lnkrexE.div (sub (add (sr2lakrfgRd 5 4) (v 6)) (c 1)) (v 6)

/-- `SL[(s·nB + g)·nB + c]` (levels: `RK 5`, `POS 6`, `nB 7`, `nB 8`, `t 9`, `c 10`, `k/nB 11`,
`g 12`, `s 13`, loop `14`). The index is decoded with `nB` (an upper bound of the group count),
so the table has `t · nB · nB` entries and its size is known before the groups are counted. -/
def sr2lakrfgESl : Sr2lnkrexE :=
  lett (sr2lakrfgP sr2lakrfgcRK) <| lett (sr2lakrfgP sr2lakrfgcPOS) <|
  lett (sr2lakrfgP sr2lakrfgcNB) <| lett (sr2lakrfgP sr2lakrfgcNB) <| lett (sr2lakrfgP sr2lakrfgcT) <|
  lett (sr2lnkrexmMd 10 (v 4) (v 7)) <| lett (Sr2lnkrexE.div (v 4) (v 7)) <|
  lett (sr2lnkrexmMd 12 (v 11) (v 8)) <| lett (Sr2lnkrexE.div (v 11) (v 8)) <|
  red .sum (v 7) (c 0)
    (mul (mul (sr2lakrfgIEq (sr2lakrfgRd 5 14) (v 12))
      (sr2lakrfgIEq (sr2lakrfgRd 6 14) (add (mul (v 10) (v 9)) (v 13)))) (add (v 14) (c 1)))

/-! ## 3. Values -/

section Vals

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

/-- A variable whose value is known and bounded. -/
theorem sr2lakrfg_gv (env : List ℕ) (k x : ℕ) {B : ℕ} (hk : k < env.length)
    (hx : env.getD k 0 = x) (hB : x ≤ B) (hW : (B : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (v k) env x 15 :=
  Sr2lnkrexG.vat hk hx (le_trans (by exact_mod_cast hB) hW)

/-- A read `TAB[x]` of a known value. -/
theorem sr2lakrfg_grd (env : List ℕ) (kt kx T x y : ℕ) {B : ℕ} (hkt : kt < env.length)
    (hkx : kx < env.length) (ht : env.getD kt 0 = T) (hx : env.getD kx 0 = x)
    (hS : T + x < PB) (hPS : PB ≤ S) (hy : ν (T + x) = (y : ℤ)) (hB : T + x ≤ B ∧ y ≤ B)
    (hW : (B : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lakrfgRd kt kx) env y (15 + 15 + 20 + 15) :=
  Sr2lnkrexG.ldv (Sr2lnkrexG.add (sr2lakrfg_gv env kt T hkt ht (by omega) hW)
    (sr2lakrfg_gv env kx x hkx hx (by omega) hW)
    (le_trans (by exact_mod_cast (show T + x ≤ B by omega)) hW))
    (by omega) (Or.inl hS) hy (le_trans (by exact_mod_cast (show y ≤ B by omega)) hW)

/-- A read `CTX[k]` of a known value. -/
theorem sr2lakrfg_gp (env : List ℕ) (k y : ℕ) {CTX B : ℕ} (h3 : 3 < env.length)
    (hc : env.getD 3 0 = CTX) (hS : CTX + k < PB) (hPS : PB ≤ S) (hy : ν (CTX + k) = (y : ℤ))
    (hB : CTX + k ≤ B ∧ y ≤ B) (hW : (B : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lakrfgP k) env y (15 + 10 + 20 + 15) :=
  Sr2lnkrexG.ldv (Sr2lnkrexG.add (sr2lakrfg_gv env 3 CTX h3 hc (by omega) hW)
    (Sr2lnkrexG.c (le_trans (by exact_mod_cast (show k ≤ B by omega)) hW))
    (le_trans (by exact_mod_cast (show CTX + k ≤ B by omega)) hW))
    (by omega) (Or.inl hS) hy (le_trans (by exact_mod_cast (show y ≤ B by omega)) hW)

theorem sr2lakrfg_gieq {env : List ℕ} {a b : Sr2lnkrexE} {x y ta tb : ℕ}
    (ha : Sr2lnkrexG W S PB D ν a env x ta) (hb : Sr2lnkrexG W S PB D ν b env y tb)
    (h1 : (1 : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lakrfgIEq a b) env (if x = y then 1 else 0) (ta + tb + 22) :=
  Sr2lnkrexG.eq ha hb (fun _ => Sr2lnkrexG.c (by exact_mod_cast h1))
    (fun _ => Sr2lnkrexG.c (by push_cast; omega))

theorem sr2lakrfg_gilt {env : List ℕ} {a b : Sr2lnkrexE} {x y ta tb : ℕ}
    (ha : Sr2lnkrexG W S PB D ν a env x ta) (hb : Sr2lnkrexG W S PB D ν b env y tb)
    (h1 : (1 : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lakrfgILt a b) env (if x < y then 1 else 0) (ta + tb + 22) :=
  Sr2lnkrexG.lt ha hb (fun _ => Sr2lnkrexG.c (by exact_mod_cast h1))
    (fun _ => Sr2lnkrexG.c (by push_cast; omega))

/-- An indicator sum over `range m` is at most `m · M` when every term is at most `M`. -/
theorem sr2lakrfg_sum_le {m M : ℕ} {f : ℕ → ℕ} (h : ∀ j < m, f j ≤ M) :
    ∑ j ∈ range m, f j ≤ m * M := by
  calc ∑ j ∈ range m, f j ≤ ∑ _j ∈ range m, M := sum_le_sum fun j hj => h j (mem_range.1 hj)
    _ = m * M := by simp

/-! ## 4. The count tables -/

/-- Common bounds of the count expressions: addresses below `PB ≤ S`, values below `B ≤ W`. -/
structure Sr2lakrfgBd (W : ℤ) (S PB B : ℕ) : Prop where
  PS : PB ≤ S
  SB : S + 2 ≤ B
  BW : (B : ℤ) ≤ W
  one : (1 : ℤ) ≤ W

theorem sr2lakrfg_ePos {n OUT CTX RCp β nB R : ℕ} {rc : ℕ → ℕ} {B : ℕ}
    (hb : Sr2lakrfgBd W S PB B) (hR : S + R + 2 ≤ B)
    (hC : ν (CTX + sr2lakrfgcRC) = (RCp : ℤ)) (hCP : CTX + 15 ≤ PB)
    (hRC : ∀ β' < nB, ν (RCp + β') = (rc β' : ℤ)) (hRP : RCp + nB ≤ PB)
    (hrc : ∀ β' < nB, rc β' ≤ R) (hβ : β < nB) (hn : n ≤ S) (hOUT : OUT ≤ S) :
    Sr2lnkrexG W S PB D ν sr2lakrfgEPos [n, OUT, PB, CTX, β]
      (((range β).filter fun β' => rc β' = rc β).card) (202 * nB + 200) := by
  have hPS := hb.PS
  have hBW := hb.BW
  have GP := sr2lakrfg_gp (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    [n, OUT, PB, CTX, β] sr2lakrfgcRC RCp (CTX := CTX) (B := B) (by simp) (by simp)
    (by unfold sr2lakrfgcRC; omega) hPS hC (by unfold sr2lakrfgcRC; constructor <;> omega) hBW
  set e1 := [n, OUT, PB, CTX, β] ++ [RCp] with he1
  have Gs := Sr2lnkrexG.sum (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (fun β' => if rc β' = rc β then 1 else 0)
    (sr2lakrfg_gv e1 4 β (by simp [he1]) (by simp [he1]) (by omega) hBW)
    (by push_cast; omega)
    (fun β' hβ' => sr2lakrfg_gieq
      (sr2lakrfg_grd (e1 ++ [β']) 5 6 RCp β' (rc β') (by simp [he1]) (by simp [he1])
        (by simp [he1]) (by simp [he1]) (by omega) hPS (hRC β' (by omega))
        (by have := hrc β' (by omega); omega) hBW)
      (sr2lakrfg_grd (e1 ++ [β']) 5 4 RCp β (rc β) (by simp [he1]) (by simp [he1])
        (by simp [he1]) (by simp [he1]) (by omega) hPS (hRC β hβ)
        (by have := hrc β hβ; omega) hBW) hb.one)
    (by
      have := sr2lakrfg_sum_le (m := β) (M := 1) (f := fun β' => if rc β' = rc β then 1 else 0)
        (fun _ _ => by split_ifs <;> omega)
      exact le_trans (by exact_mod_cast (show _ ≤ B by omega)) hBW)
  rw [← card_filter] at Gs
  refine (Sr2lnkrexG.lett GP Gs).mono ?_
  have : β * (65 + 65 + 22 + 50) ≤ 202 * nB := by nlinarith
  omega

theorem sr2lakrfg_eRk {n OUT CTX RCp POSp β nB R : ℕ} {rc pos : ℕ → ℕ} {B : ℕ}
    (hb : Sr2lakrfgBd W S PB B) (hR : S + R + 2 ≤ B)
    (hC : ν (CTX + sr2lakrfgcRC) = (RCp : ℤ)) (hC2 : ν (CTX + sr2lakrfgcPOS) = (POSp : ℤ))
    (hC3 : ν (CTX + sr2lakrfgcNB) = (nB : ℤ)) (hCP : CTX + 15 ≤ PB)
    (hRC : ∀ β' < nB, ν (RCp + β') = (rc β' : ℤ)) (hRP : RCp + nB ≤ PB)
    (hPO : ∀ β' < nB, ν (POSp + β') = (pos β' : ℤ)) (hPP : POSp + nB ≤ PB)
    (hrc : ∀ β' < nB, rc β' ≤ R) (hpos : ∀ β' < nB, pos β' ≤ R) (hβ : β < nB) (hn : n ≤ S)
    (hOUT : OUT ≤ S) :
    Sr2lnkrexG W S PB D ν sr2lakrfgERk [n, OUT, PB, CTX, β]
      (((range nB).filter fun β' => pos β' = 0 ∧ rc β' < rc β).card) (320 * nB + 300) := by
  have hPS := hb.PS
  have hBW := hb.BW
  have h1 := hb.one
  have G1 := sr2lakrfg_gp (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    [n, OUT, PB, CTX, β] sr2lakrfgcRC RCp (CTX := CTX) (B := B) (by simp) (by simp)
    (by unfold sr2lakrfgcRC; omega) hPS hC (by unfold sr2lakrfgcRC; constructor <;> omega) hBW
  have G2 := sr2lakrfg_gp (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    ([n, OUT, PB, CTX, β] ++ [RCp]) sr2lakrfgcPOS POSp (CTX := CTX) (B := B) (by simp)
    (by simp) (by unfold sr2lakrfgcPOS; omega) hPS hC2 (by unfold sr2lakrfgcPOS; constructor <;> omega) hBW
  have G3 := sr2lakrfg_gp (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    ([n, OUT, PB, CTX, β] ++ [RCp] ++ [POSp]) sr2lakrfgcNB nB (CTX := CTX) (B := B)
    (by simp) (by simp) (by unfold sr2lakrfgcNB; omega) hPS hC3 (by unfold sr2lakrfgcNB; omega)
    hBW
  set e3 := [n, OUT, PB, CTX, β] ++ [RCp] ++ [POSp] ++ [nB] with he3
  have Gs := Sr2lnkrexG.sum (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (fun β' => (if pos β' = 0 then 1 else 0) * (if rc β' < rc β then 1 else 0))
    (sr2lakrfg_gv e3 7 nB (by simp [he3]) (by simp [he3]) (by omega) hBW)
    (by push_cast; omega)
    (fun β' hβ' => Sr2lnkrexG.mul
      (sr2lakrfg_gieq
        (sr2lakrfg_grd (e3 ++ [β']) 6 8 POSp β' (pos β') (by simp [he3]) (by simp [he3])
          (by simp [he3]) (by simp [he3]) (by omega) hPS (hPO β' hβ')
          (by have := hpos β' hβ'; omega) hBW)
        (Sr2lnkrexG.c (by omega)) h1)
      (sr2lakrfg_gilt
        (sr2lakrfg_grd (e3 ++ [β']) 5 8 RCp β' (rc β') (by simp [he3]) (by simp [he3])
          (by simp [he3]) (by simp [he3]) (by omega) hPS (hRC β' hβ')
          (by have := hrc β' hβ'; omega) hBW)
        (sr2lakrfg_grd (e3 ++ [β']) 5 4 RCp β (rc β) (by simp [he3]) (by simp [he3])
          (by simp [he3]) (by simp [he3]) (by omega) hPS (hRC β hβ)
          (by have := hrc β hβ; omega) hBW) h1)
      (by split_ifs <;> simp <;> omega))
    (by
      have := sr2lakrfg_sum_le (m := nB) (M := 1)
        (f := fun β' => (if pos β' = 0 then 1 else 0) * (if rc β' < rc β then 1 else 0))
        (fun _ _ => by split_ifs <;> omega)
      exact le_trans (by exact_mod_cast (show _ ≤ B by omega)) hBW)
  have hsum : ∑ β' ∈ range nB, (if pos β' = 0 then 1 else 0) * (if rc β' < rc β then 1 else 0) =
      ((range nB).filter fun β' => pos β' = 0 ∧ rc β' < rc β).card := by
    rw [card_filter]
    refine sum_congr rfl fun β' _ => ?_
    by_cases h1 : pos β' = 0 <;> by_cases h2 : rc β' < rc β <;> simp [h1, h2]
  rw [hsum] at Gs
  refine (Sr2lnkrexG.lett G1 (Sr2lnkrexG.lett G2 (Sr2lnkrexG.lett G3 Gs))).mono ?_
  have : nB * (65 + 10 + 22 + (65 + 65 + 22) + 20 + 50) ≤ 320 * nB := by nlinarith
  omega

theorem sr2lakrfg_eG {n OUT CTX POSp β nB R : ℕ} {pos : ℕ → ℕ} {B : ℕ}
    (hb : Sr2lakrfgBd W S PB B) (hR : S + R + 2 ≤ B)
    (hC2 : ν (CTX + sr2lakrfgcPOS) = (POSp : ℤ)) (hC3 : ν (CTX + sr2lakrfgcNB) = (nB : ℤ))
    (hCP : CTX + 15 ≤ PB) (hPO : ∀ β' < nB, ν (POSp + β') = (pos β' : ℤ)) (hPP : POSp + nB ≤ PB)
    (hpos : ∀ β' < nB, pos β' ≤ R) (hβ : β ≤ S) (hn : n ≤ S) (hOUT : OUT ≤ S) :
    Sr2lnkrexG W S PB D ν sr2lakrfgEG [n, OUT, PB, CTX, β]
      (((range nB).filter fun β' => pos β' = 0).card) (150 * nB + 300) := by
  have hPS := hb.PS
  have hBW := hb.BW
  have h1 := hb.one
  have G2 := sr2lakrfg_gp (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    [n, OUT, PB, CTX, β] sr2lakrfgcPOS POSp (CTX := CTX) (B := B) (by simp)
    (by simp) (by unfold sr2lakrfgcPOS; omega) hPS hC2 (by unfold sr2lakrfgcPOS; constructor <;> omega) hBW
  have G3 := sr2lakrfg_gp (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    ([n, OUT, PB, CTX, β] ++ [POSp]) sr2lakrfgcNB nB (CTX := CTX) (B := B)
    (by simp) (by simp) (by unfold sr2lakrfgcNB; omega) hPS hC3 (by unfold sr2lakrfgcNB; omega)
    hBW
  set e2 := [n, OUT, PB, CTX, β] ++ [POSp] ++ [nB] with he2
  have Gs := Sr2lnkrexG.sum (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (fun β' => if pos β' = 0 then 1 else 0)
    (sr2lakrfg_gv e2 6 nB (by simp [he2]) (by simp [he2]) (by omega) hBW)
    (by push_cast; omega)
    (fun β' hβ' => sr2lakrfg_gieq
        (sr2lakrfg_grd (e2 ++ [β']) 5 7 POSp β' (pos β') (by simp [he2]) (by simp [he2])
          (by simp [he2]) (by simp [he2]) (by omega) hPS (hPO β' hβ')
          (by have := hpos β' hβ'; omega) hBW)
        (Sr2lnkrexG.c (by omega)) h1)
    (by
      have := sr2lakrfg_sum_le (m := nB) (M := 1) (f := fun β' => if pos β' = 0 then 1 else 0)
        (fun _ _ => by split_ifs <;> omega)
      exact le_trans (by exact_mod_cast (show _ ≤ B by omega)) hBW)
  rw [← card_filter] at Gs
  refine (Sr2lnkrexG.lett G2 (Sr2lnkrexG.lett G3 Gs)).mono ?_
  have : nB * (65 + 10 + 22 + 50) ≤ 150 * nB := by nlinarith
  omega

theorem sr2lakrfg_eNg {n OUT CTX RKp g nB R : ℕ} {rk : ℕ → ℕ} {B : ℕ}
    (hb : Sr2lakrfgBd W S PB B) (hR : S + R + 2 ≤ B)
    (hC2 : ν (CTX + sr2lakrfgcRK) = (RKp : ℤ)) (hC3 : ν (CTX + sr2lakrfgcNB) = (nB : ℤ))
    (hCP : CTX + 15 ≤ PB) (hRK : ∀ β' < nB, ν (RKp + β') = (rk β' : ℤ)) (hKP : RKp + nB ≤ PB)
    (hrk : ∀ β' < nB, rk β' ≤ R) (hg : g ≤ S) (hn : n ≤ S) (hOUT : OUT ≤ S) :
    Sr2lnkrexG W S PB D ν sr2lakrfgENg [n, OUT, PB, CTX, g]
      (((range nB).filter fun β' => rk β' = g).card) (160 * nB + 300) := by
  have hPS := hb.PS
  have hBW := hb.BW
  have h1 := hb.one
  have G2 := sr2lakrfg_gp (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    [n, OUT, PB, CTX, g] sr2lakrfgcRK RKp (CTX := CTX) (B := B) (by simp)
    (by simp) (by unfold sr2lakrfgcRK; omega) hPS hC2 (by unfold sr2lakrfgcRK; constructor <;> omega) hBW
  have G3 := sr2lakrfg_gp (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    ([n, OUT, PB, CTX, g] ++ [RKp]) sr2lakrfgcNB nB (CTX := CTX) (B := B)
    (by simp) (by simp) (by unfold sr2lakrfgcNB; omega) hPS hC3 (by unfold sr2lakrfgcNB; omega)
    hBW
  set e2 := [n, OUT, PB, CTX, g] ++ [RKp] ++ [nB] with he2
  have Gs := Sr2lnkrexG.sum (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (fun β' => if rk β' = g then 1 else 0)
    (sr2lakrfg_gv e2 6 nB (by simp [he2]) (by simp [he2]) (by omega) hBW)
    (by push_cast; omega)
    (fun β' hβ' => sr2lakrfg_gieq
        (sr2lakrfg_grd (e2 ++ [β']) 5 7 RKp β' (rk β') (by simp [he2]) (by simp [he2])
          (by simp [he2]) (by simp [he2]) (by omega) hPS (hRK β' hβ')
          (by have := hrk β' hβ'; omega) hBW)
        (sr2lakrfg_gv (e2 ++ [β']) 4 g (by simp [he2]) (by simp [he2]) (by omega) hBW) h1)
    (by
      have := sr2lakrfg_sum_le (m := nB) (M := 1) (f := fun β' => if rk β' = g then 1 else 0)
        (fun _ _ => by split_ifs <;> omega)
      exact le_trans (by exact_mod_cast (show _ ≤ B by omega)) hBW)
  rw [← card_filter] at Gs
  refine (Sr2lnkrexG.lett G2 (Sr2lnkrexG.lett G3 Gs)).mono ?_
  have : nB * (65 + 15 + 22 + 50) ≤ 160 * nB := by nlinarith
  omega

theorem sr2lakrfg_eKk {n OUT CTX NGp g t ng : ℕ} {B : ℕ}
    (hb : Sr2lakrfgBd W S PB B) (ht : 1 ≤ t) (hnt : ng + 2 * t + 2 ≤ B)
    (hC2 : ν (CTX + sr2lakrfgcNG) = (NGp : ℤ)) (hC3 : ν (CTX + sr2lakrfgcT) = (t : ℤ))
    (hCP : CTX + 15 ≤ PB) (hNG : ν (NGp + g) = (ng : ℤ)) (hGP : NGp + g < PB)
    (hn : n ≤ S) (hOUT : OUT ≤ S) (hg : g ≤ S) (htS : t ≤ S) :
    Sr2lnkrexG W S PB D ν sr2lakrfgEKk [n, OUT, PB, CTX, g] (sr2itCopies t ng)
      (400 + srDivNatSteps (ng + t - 1) t) := by
  have hPS := hb.PS
  have hBW := hb.BW
  have h1 := hb.one
  have hSB := hb.SB
  have G2 := sr2lakrfg_gp (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    [n, OUT, PB, CTX, g] sr2lakrfgcNG NGp (CTX := CTX) (B := B) (by simp)
    (by simp) (by unfold sr2lakrfgcNG; omega) hPS hC2 (by unfold sr2lakrfgcNG; constructor <;> omega) hBW
  have G3 := sr2lakrfg_gp (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    ([n, OUT, PB, CTX, g] ++ [NGp]) sr2lakrfgcT t (CTX := CTX) (B := B)
    (by simp) (by simp) (by unfold sr2lakrfgcT; omega) hPS hC3 (by unfold sr2lakrfgcT; constructor <;> omega)
    hBW
  set e := [n, OUT, PB, CTX, g] ++ [NGp] ++ [t] with he
  have Gr := sr2lakrfg_grd (W := W) (S := S) (PB := PB) (D := D) (ν := ν) e 5 4 NGp g ng (B := B)
    (by simp [he]) (by simp [he]) (by simp [he]) (by simp [he]) hGP hPS hNG (by omega) hBW
  have Gt := sr2lakrfg_gv (W := W) (S := S) (PB := PB) (D := D) (ν := ν) e 6 t (B := B)
    (by simp [he]) (by simp [he]) (by omega) hBW
  have Ga := Sr2lnkrexG.add Gr Gt (le_trans (by exact_mod_cast (show ng + t ≤ B by omega)) hBW)
  have Gsub := Sr2lnkrexG.sub Ga (Sr2lnkrexG.c (env := e) (n := 1) (by exact_mod_cast h1))
  have Gd := Sr2lnkrexG.div Gsub Gt ht
    (le_trans (by exact_mod_cast (show ng + t - 1 + t + 1 ≤ B by omega)) hBW)
  refine (Sr2lnkrexG.lett G2 (Sr2lnkrexG.lett G3 Gd)).mono ?_
  omega

set_option maxHeartbeats 4000000 in
theorem sr2lakrfg_eSl {n OUT CTX RKp POSp k nB G t R : ℕ} {rk pos : ℕ → ℕ} {B : ℕ}
    (hb : Sr2lakrfgBd W S PB B) (hR : S + R + 2 ≤ B) (hnB : 1 ≤ nB) (hG : 1 ≤ G)
    (hC1 : ν (CTX + sr2lakrfgcRK) = (RKp : ℤ)) (hC2 : ν (CTX + sr2lakrfgcPOS) = (POSp : ℤ))
    (hC3 : ν (CTX + sr2lakrfgcNB) = (nB : ℤ)) (hC4 : ν (CTX + sr2lakrfgcNB) = (G : ℤ))
    (hC5 : ν (CTX + sr2lakrfgcT) = (t : ℤ)) (hCP : CTX + 15 ≤ PB)
    (hRK : ∀ β' < nB, ν (RKp + β') = (rk β' : ℤ)) (hKP : RKp + nB ≤ PB)
    (hPO : ∀ β' < nB, ν (POSp + β') = (pos β' : ℤ)) (hPP : POSp + nB ≤ PB)
    (hrk : ∀ β' < nB, rk β' ≤ R) (hpos : ∀ β' < nB, pos β' ≤ R) (hk : k ≤ S) (hn : n ≤ S)
    (hOUT : OUT ≤ S) (htS : t ≤ S) (hGS : G ≤ S) (hkt : (k % nB) * t + k / nB / G ≤ S)
    (hnn : nB * (nB + 1) ≤ S) (hnR : nB ≤ R) (hGR : G ≤ R) :
    Sr2lnkrexG W S PB D ν sr2lakrfgESl [n, OUT, PB, CTX, k]
      (∑ β ∈ range nB, (if rk β = k / nB % G then 1 else 0) *
        (if pos β = k % nB * t + k / nB / G then 1 else 0) * (β + 1))
      (2000 + 4 * srDivNatSteps k 1 + 450 * nB) := by
  have hPS := hb.PS
  have hBW := hb.BW
  have h1 := hb.one
  have hSB := hb.SB
  have hnBS : nB ≤ S := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hnn
  have gp : ∀ (env : List ℕ) (kk y : ℕ), 3 < env.length → env.getD 3 0 = CTX →
      kk < 15 → ν (CTX + kk) = (y : ℤ) → y ≤ S →
      Sr2lnkrexG W S PB D ν (sr2lakrfgP kk) env y (15 + 10 + 20 + 15) :=
    fun env kk y h3 hc hkk hy hyS => sr2lakrfg_gp env kk y h3 hc (by omega) hPS hy (by constructor <;> omega) hBW
  have G1 := gp [n, OUT, PB, CTX, k] _ RKp (by simp) (by simp) (by unfold sr2lakrfgcRK; omega) hC1
    (by omega)
  have G2 := gp ([n, OUT, PB, CTX, k] ++ [RKp]) _ POSp (by simp) (by simp)
    (by unfold sr2lakrfgcPOS; omega) hC2 (by omega)
  have G3 := gp ([n, OUT, PB, CTX, k] ++ [RKp] ++ [POSp]) _ nB (by simp) (by simp)
    (by unfold sr2lakrfgcNB; omega) hC3 (by omega)
  have G4 := gp ([n, OUT, PB, CTX, k] ++ [RKp] ++ [POSp] ++ [nB]) _ G (by simp) (by simp)
    (by unfold sr2lakrfgcNB; omega) hC4 hGS
  have G5 := gp ([n, OUT, PB, CTX, k] ++ [RKp] ++ [POSp] ++ [nB] ++ [G]) _ t (by simp)
    (by simp) (by unfold sr2lakrfgcT; omega) hC5 htS
  set e5 := [n, OUT, PB, CTX, k] ++ [RKp] ++ [POSp] ++ [nB] ++ [G] ++ [t] with he5
  have hdk : k / nB ≤ k := Nat.div_le_self _ _
  have hmk : k % nB ≤ k := Nat.mod_le _ _
  have Gc := Sr2lnkrexG.md (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (hℓ := show e5.length = 10 by simp [he5])
    (sr2lakrfg_gv e5 4 k (by simp [he5]) (by simp [he5]) (by omega) hBW)
    (sr2lakrfg_gv (e5 ++ [k]) 7 nB (by simp [he5]) (by simp [he5]) (by omega) hBW) hnB
    (le_trans (by exact_mod_cast (show k + nB + 1 ≤ B by omega)) hBW)
  set e6 := e5 ++ [k % nB] with he6
  have Gq := Sr2lnkrexG.div (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (sr2lakrfg_gv e6 4 k (by simp [he6, he5]) (by simp [he6, he5]) (by omega) hBW)
    (sr2lakrfg_gv e6 7 nB (by simp [he6, he5]) (by simp [he6, he5]) (by omega) hBW)
    hnB (le_trans (by exact_mod_cast (show k + nB + 1 ≤ B by omega)) hBW)
  set e7 := e6 ++ [k / nB] with he7
  have Gg := Sr2lnkrexG.md (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (hℓ := show e7.length = 12 by simp [he7, he6, he5])
    (sr2lakrfg_gv e7 11 (k / nB) (by simp [he7, he6, he5]) (by simp [he7, he6, he5]) (by omega) hBW)
    (sr2lakrfg_gv (e7 ++ [k / nB]) 8 G (by simp [he7, he6, he5]) (by simp [he7, he6, he5])
      (by omega) hBW)
    hG (le_trans (by exact_mod_cast (show k / nB + G + 1 ≤ B by omega)) hBW)
  set e8 := e7 ++ [k / nB % G] with he8
  have Gs := Sr2lnkrexG.div (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (sr2lakrfg_gv e8 11 (k / nB) (by simp [he8, he7, he6, he5]) (by simp [he8, he7, he6, he5])
      (by omega) hBW)
    (sr2lakrfg_gv e8 8 G (by simp [he8, he7, he6, he5]) (by simp [he8, he7, he6, he5])
      (by omega) hBW)
    hG (le_trans (by exact_mod_cast (show k / nB + G + 1 ≤ B by omega)) hBW)
  set e9 := e8 ++ [k / nB / G] with he9
  have hgk : k / nB % G ≤ k := le_trans (Nat.mod_le _ _) hdk
  have hsk : k / nB / G ≤ k := le_trans (Nat.div_le_self _ _) hdk
  have hl9 : e9.length = 14 := by simp [he9, he8, he7, he6, he5]
  have Gsum := Sr2lnkrexG.sum (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (fun β => (if rk β = k / nB % G then 1 else 0) *
      (if pos β = k % nB * t + k / nB / G then 1 else 0) * (β + 1))
    (sr2lakrfg_gv e9 7 nB (by omega) (by simp [he9, he8, he7, he6, he5]) (by omega) hBW)
    (by push_cast; omega)
    (fun β hβ => by
      have l5 : (e9 ++ [β]).getD 5 0 = RKp := by simp [he9, he8, he7, he6, he5]
      have l6 : (e9 ++ [β]).getD 6 0 = POSp := by simp [he9, he8, he7, he6, he5]
      have l14 : (e9 ++ [β]).getD 14 0 = β := by simp [he9, he8, he7, he6, he5]
      have hlen : (e9 ++ [β]).length = 15 := by simp [hl9]
      have A1 := sr2lakrfg_gieq (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (sr2lakrfg_grd (e9 ++ [β]) 5 14 RKp β (rk β) (by omega) (by omega)
          l5 l14 (by omega) hPS (hRK β hβ) (by have := hrk β hβ; omega) hBW)
        (sr2lakrfg_gv (e9 ++ [β]) 12 (k / nB % G) (by omega) (by simp [he9, he8, he7, he6, he5])
          (by omega) hBW) h1
      have A2 := sr2lakrfg_gieq (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (sr2lakrfg_grd (e9 ++ [β]) 6 14 POSp β (pos β) (by omega)
          (by omega) l6 l14 (by omega) hPS (hPO β hβ) (by have := hpos β hβ; omega) hBW)
        (Sr2lnkrexG.add (Sr2lnkrexG.mul
          (sr2lakrfg_gv (e9 ++ [β]) 10 (k % nB) (by omega) (by simp [he9, he8, he7, he6, he5])
            (by omega) hBW)
          (sr2lakrfg_gv (e9 ++ [β]) 9 t (by omega) (by simp [he9, he8, he7, he6, he5]) (by omega)
            hBW)
          (le_trans (by exact_mod_cast (show k % nB * t ≤ B from
            le_trans (Nat.le_add_right _ _) (hkt.trans (by omega)))) hBW))
          (sr2lakrfg_gv (e9 ++ [β]) 13 (k / nB / G) (by omega) (by simp [he9, he8, he7, he6, he5])
            (by omega) hBW)
          (le_trans (by exact_mod_cast (show k % nB * t + k / nB / G ≤ B from
            hkt.trans (by omega))) hBW)) h1
      have A3 := Sr2lnkrexG.add (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (sr2lakrfg_gv (e9 ++ [β]) 14 β (by omega) l14 (by omega) hBW)
        (Sr2lnkrexG.c (env := e9 ++ [β]) (n := 1) (by exact_mod_cast h1))
        (le_trans (by exact_mod_cast (show β + 1 ≤ B by omega)) hBW)
      have M1 := Sr2lnkrexG.mul A1 A2 (by split_ifs <;> simp <;> omega)
      refine (Sr2lnkrexG.mul M1 A3 ?_).mono (t' := 400) (by omega)
      exact le_trans (by exact_mod_cast (show _ ≤ B by split_ifs <;> simp <;> omega)) hBW)
    (by
      have := sr2lakrfg_sum_le (m := nB) (M := nB + 1)
        (f := fun β => (if rk β = k / nB % G then 1 else 0) *
          (if pos β = k % nB * t + k / nB / G then 1 else 0) * (β + 1))
        (fun β hβ => by split_ifs <;> simp <;> omega)
      exact le_trans (by exact_mod_cast (show _ ≤ B by omega)) hBW)
  refine (Sr2lnkrexG.lett G1 (Sr2lnkrexG.lett G2 (Sr2lnkrexG.lett G3 (Sr2lnkrexG.lett G4
    (Sr2lnkrexG.lett G5 (Sr2lnkrexG.lett Gc (Sr2lnkrexG.lett Gq (Sr2lnkrexG.lett Gg
    (Sr2lnkrexG.lett Gs Gsum))))))))).mono ?_
  have d1 : srDivNatSteps k nB ≤ srDivNatSteps k 1 := by
    unfold srDivNatSteps; have := Nat.div_le_self k nB; simp; omega
  have d2 : srDivNatSteps (k / nB) G ≤ srDivNatSteps k 1 := by
    unfold srDivNatSteps
    have := Nat.div_le_self (k / nB) G
    have := Nat.div_le_self k nB
    simp; omega
  have : nB * (400 + 50) ≤ 450 * nB := by nlinarith
  omega

end Vals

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
# W16(a) affine kind RAM, wFrame: the counting phase (`ModSr2LayAffineKindRamFrGr`)

Prefix `sr2lakrfgr`. The procedure `sr2lakrfgrBody x`, args
`[CTX, PB, nB, t, POSp, RKp, NGp, KKp, SLp]`, runs the six fills (`sr2lakrfx_meets`) of the
counting expressions of ModSr2LayAffineKindRamFrGc, in order:

    POS[β]  (nB),  RK[β]  (nB),  CTX[11] := G,  NG[g]  (nB),  KK[g]  (nB),  SL[k]  (t·nB·nB).

The context record `CTX` holds `t` (6), `nB` (7) and the pointers `RC` (8), `POS` (9), `RK` (10),
`NG` (12) (the expressions read only these; `KK` (13) and `SL` (14) are for later readers); the block codes `RC[β] = rc β` are given. The tables lie in the
order `CTX + 15 ≤ RC < POS < RK < NG < KK < SL`, all below the scratch block `PB`.

**`sr2lakrfgr_meets`**: the tables hold `sr2lakrfgrPos rc`, `sr2lakrfgrRk rc nB`,
`sr2lakrfgrG rc nB`, `sr2lakrfgrNg rc nB`, `sr2itCopies t ∘ sr2lakrfgrNg rc nB`, `sr2lakrfgrSl`,
and every other cell below `PB` is kept. Time `sr2lakrfgrT nB t`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset Sr2lnkrexE

/-! ## 1. The values -/

section Vals

variable (rc : ℕ → ℕ) (nB t : ℕ)

def sr2lakrfgrPos (β : ℕ) : ℕ := ((range β).filter fun β' => rc β' = rc β).card

def sr2lakrfgrRk (β : ℕ) : ℕ :=
  ((range nB).filter fun β' => sr2lakrfgrPos rc β' = 0 ∧ rc β' < rc β).card

def sr2lakrfgrG : ℕ := ((range nB).filter fun β => sr2lakrfgrPos rc β = 0).card

def sr2lakrfgrNg (g : ℕ) : ℕ := ((range nB).filter fun β => sr2lakrfgrRk rc nB β = g).card

def sr2lakrfgrSl (k : ℕ) : ℕ :=
  ∑ β ∈ range nB, (if sr2lakrfgrRk rc nB β = k / nB % nB then 1 else 0) *
    (if sr2lakrfgrPos rc β = k % nB * t + k / nB / nB then 1 else 0) * (β + 1)

theorem sr2lakrfgr_pos_le (β : ℕ) : sr2lakrfgrPos rc β ≤ β :=
  (card_filter_le _ _).trans (by simp)

theorem sr2lakrfgr_rk_le (β : ℕ) : sr2lakrfgrRk rc nB β ≤ nB :=
  (card_filter_le _ _).trans (by simp)

theorem sr2lakrfgr_G_le : sr2lakrfgrG rc nB ≤ nB := (card_filter_le _ _).trans (by simp)

theorem sr2lakrfgr_ng_le (g : ℕ) : sr2lakrfgrNg rc nB g ≤ nB :=
  (card_filter_le _ _).trans (by simp)

end Vals

/-! ## 2. The procedure -/

/-- Procedure indices: fill procedures `f*` (each `sr2lakrfxBody e*`) and expression procedures
`e*`, plus the helpers of the expression compiler. -/
structure Sr2lakrfgrIx where
  fPos : ℕ
  ePos : ℕ
  fRk : ℕ
  eRk : ℕ
  fG : ℕ
  eG : ℕ
  fNg : ℕ
  eNg : ℕ
  fKk : ℕ
  eKk : ℕ
  fSl : ℕ
  eSl : ℕ
  iDiv : ℕ
  iPow : ℕ
  iLog : ℕ

/-- The program holds the procedures of `x`. -/
structure Sr2lakrfgrProg (P : Program) (x : Sr2lakrfgrIx) : Prop where
  fPos : P[x.fPos]? = some (sr2lakrfxBody x.ePos)
  ePos : P[x.ePos]? = some (sr2lnkrexBody 5 2 x.iDiv x.iPow x.iLog sr2lakrfgEPos)
  fRk : P[x.fRk]? = some (sr2lakrfxBody x.eRk)
  eRk : P[x.eRk]? = some (sr2lnkrexBody 5 2 x.iDiv x.iPow x.iLog sr2lakrfgERk)
  fG : P[x.fG]? = some (sr2lakrfxBody x.eG)
  eG : P[x.eG]? = some (sr2lnkrexBody 5 2 x.iDiv x.iPow x.iLog sr2lakrfgEG)
  fNg : P[x.fNg]? = some (sr2lakrfxBody x.eNg)
  eNg : P[x.eNg]? = some (sr2lnkrexBody 5 2 x.iDiv x.iPow x.iLog sr2lakrfgENg)
  fKk : P[x.fKk]? = some (sr2lakrfxBody x.eKk)
  eKk : P[x.eKk]? = some (sr2lnkrexBody 5 2 x.iDiv x.iPow x.iLog sr2lakrfgEKk)
  fSl : P[x.fSl]? = some (sr2lakrfxBody x.eSl)
  eSl : P[x.eSl]? = some (sr2lnkrexBody 5 2 x.iDiv x.iPow x.iLog sr2lakrfgESl)
  div : P[x.iDiv]? = some srDivNatBody
  pow : P[x.iPow]? = some paPow2Body
  log : P[x.iLog]? = some srLog2Body

/-- Args `0 CTX, 1 PB, 2 nB, 3 t, 4 POSp, 5 RKp, 6 NGp, 7 KKp, 8 SLp`; locals `9` junk,
`10 = t·nB·nB`. -/
def sr2lakrfgrBody (x : Sr2lakrfgrIx) : Stmt :=
  .call x.fPos [v 2, v 4, v 1, v 0] 9 ;;
  .call x.fRk [v 2, v 5, v 1, v 0] 9 ;;
  .call x.fG [k 1, v 0 +' k 11, v 1, v 0] 9 ;;
  .call x.fNg [v 2, v 6, v 1, v 0] 9 ;;
  .call x.fKk [v 2, v 7, v 1, v 0] 9 ;;
  .set 10 (v 3 *' v 2 *' v 2) ;;
  .call x.fSl [v 10, v 8, v 1, v 0] 9

def sr2lakrfgrT (nB t : ℕ) : ℕ :=
  sr2lakrfxT nB (202 * nB + 200) + sr2lakrfxT nB (320 * nB + 300) +
    sr2lakrfxT 1 (150 * nB + 300) + sr2lakrfxT nB (160 * nB + 300) +
    sr2lakrfxT nB (30 * (nB + t) + 500) +
    sr2lakrfxT (t * nB * nB) (2200 + 120 * (t * nB * nB) + 450 * nB) + 200

theorem sr2lakrfgr_deps (D : ℕ) (hD : 40 ≤ D) :
    5 + sr2lnkrexDep sr2lakrfgEPos ≤ D ∧ 5 + sr2lnkrexDep sr2lakrfgERk ≤ D ∧
    5 + sr2lnkrexDep sr2lakrfgEG ≤ D ∧ 5 + sr2lnkrexDep sr2lakrfgENg ≤ D ∧
    5 + sr2lnkrexDep sr2lakrfgEKk ≤ D ∧ 5 + sr2lnkrexDep sr2lakrfgESl ≤ D := by
  simp only [sr2lakrfgEPos, sr2lakrfgERk, sr2lakrfgEG, sr2lakrfgENg, sr2lakrfgEKk, sr2lakrfgESl,
    sr2lakrfgP, sr2lakrfgIEq, sr2lakrfgILt, sr2lakrfgRd, sr2lnkrexmMd, sr2lnkrexDep]
  omega

/-! ## 3. The run -/

theorem sr2lakrfgr_kt {k nB t : ℕ} (hnB : 1 ≤ nB) (hk : k < t * nB * nB) :
    k % nB * t + k / nB / nB < t * nB * nB := by
  have a1 : k / nB / nB < t := by
    rw [Nat.div_div_eq_div_mul]
    exact Nat.div_lt_of_lt_mul (by rw [show nB * nB * t = t * nB * nB by ring]; exact hk)
  have a2 : k % nB < nB := Nat.mod_lt _ (by omega)
  have a3 : (k % nB + 1) * t ≤ nB * t := Nat.mul_le_mul_right _ a2
  have a4 : nB * t ≤ t * nB * nB := by
    rw [mul_comm nB t]; exact Nat.le_mul_of_pos_right _ (by omega)
  nlinarith

set_option maxHeartbeats 4000000 in
theorem sr2lakrfgr_meets {lim : Limits} {P : Program} {p d : ℕ} {x : Sr2lakrfgrIx}
    (hp : P[p]? = some (sr2lakrfgrBody x)) (hP : Sr2lakrfgrProg P x)
    {μ : ℕ → ℤ} {CTX PB nB t RCp POSp RKp NGp KKp SLp D R B : ℕ} {rc : ℕ → ℕ}
    (hnB : 1 ≤ nB) (ht : 1 ≤ t)
    (h6 : μ (CTX + 6) = (t : ℤ)) (h7 : μ (CTX + 7) = (nB : ℤ)) (h8 : μ (CTX + 8) = (RCp : ℤ))
    (h9 : μ (CTX + 9) = (POSp : ℤ)) (h10 : μ (CTX + 10) = (RKp : ℤ))
    (h12 : μ (CTX + 12) = (NGp : ℤ))
    (hRC : ∀ β < nB, μ (RCp + β) = (rc β : ℤ)) (hrc : ∀ β < nB, rc β ≤ R) (hnR : nB ≤ R) (htR : t ≤ R)
    (o1 : CTX + 15 ≤ RCp) (o2 : RCp + nB ≤ POSp) (o3 : POSp + nB ≤ RKp) (o4 : RKp + nB ≤ NGp)
    (o5 : NGp + nB ≤ KKp) (o6 : KKp + nB ≤ SLp) (o7 : SLp + t * nB * nB ≤ PB)
    (hD : 40 ≤ D) (hsp : PB + D ≤ lim.space) (hnn : nB * (nB + 1) ≤ lim.space)
    (hB : lim.space + 3 * R + 2 ≤ B) (hBW : (B : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth) :
    Meets lim P p d [(CTX : ℤ), (PB : ℤ), (nB : ℤ), (t : ℤ), (POSp : ℤ), (RKp : ℤ), (NGp : ℤ),
        (KKp : ℤ), (SLp : ℤ)] μ (sr2lakrfgrT nB t)
      (fun _ μ' => (∀ β < nB, μ' (POSp + β) = (sr2lakrfgrPos rc β : ℤ)) ∧
        (∀ β < nB, μ' (RKp + β) = (sr2lakrfgrRk rc nB β : ℤ)) ∧
        μ' (CTX + 11) = (sr2lakrfgrG rc nB : ℤ) ∧
        (∀ g < nB, μ' (NGp + g) = (sr2lakrfgrNg rc nB g : ℤ)) ∧
        (∀ g < nB, μ' (KKp + g) = (sr2itCopies t (sr2lakrfgrNg rc nB g) : ℤ)) ∧
        (∀ k < t * nB * nB, μ' (SLp + k) = (sr2lakrfgrSl rc nB t k : ℤ)) ∧
        ∀ a < PB, (a < POSp ∧ a ≠ CTX + 11 ∨ SLp + t * nB * nB ≤ a) → μ' a = μ a) := by
  refine Meets.of_body hp ?_
  unfold sr2lakrfgrBody sr2lakrfgrT
  obtain ⟨M, hM⟩ : ∃ m, t * nB * nB = m := ⟨_, rfl⟩
  rw [hM] at o7 ⊢
  have hMt : M = t * nB * nB := hM.symm
  have hW1 : (1 : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (show 1 ≤ B by omega)) hBW
  have hsw : (lim.space : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (show lim.space ≤ B by omega)) hBW
  have hCTX : (CTX : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (show CTX ≤ lim.space by omega)) hsw
  have hb : Sr2lakrfgBd lim.word lim.space PB B := ⟨by omega, by omega, hBW, hW1⟩
  have hR : lim.space + R + 2 ≤ B := by omega
  have hnBS : nB ≤ lim.space := by omega
  have htM : t ≤ M := by rw [hMt, mul_assoc]; exact Nat.le_mul_of_pos_right _ (by positivity)
  obtain ⟨dPos, dRk, dG, dNg, dKk, dSl⟩ := sr2lakrfgr_deps D hD
  have hposR : ∀ β < nB, sr2lakrfgrPos rc β ≤ R := fun β hβ =>
    (sr2lakrfgr_pos_le rc β).trans (by omega)
  -- 1. POS
  have hf1 := sr2lakrfx_meets (lim := lim) (P := P) (d := d + 1) (μ := μ) (n := nB) (OUT := POSp)
    (PB := PB) (CTX := CTX) (tE := 202 * nB + 200) (f := sr2lakrfgrPos rc) hP.fPos hP.ePos hP.div
    hP.pow hP.log (by omega) dPos (by omega) hsw hCTX (by omega) (fun i hi ν hag =>
      sr2lakrfg_ePos (D := D) (n := nB) (OUT := POSp) hb hR
        (by rw [show CTX + sr2lakrfgcRC = CTX + 8 from rfl, hag _ (by omega) (Or.inl (by omega)), h8])
        (by omega)
        (fun β' hβ' => by rw [hag _ (by omega) (Or.inl (by omega)), hRC β' hβ'])
        (by omega) hrc hi (by omega) (by omega))
  light_call hf1 with r1 μ1 ⟨c1, k1⟩
  -- 2. RK
  have hf2 := sr2lakrfx_meets (lim := lim) (P := P) (d := d + 1) (μ := μ1) (n := nB) (OUT := RKp)
    (PB := PB) (CTX := CTX) (tE := 320 * nB + 300) (f := sr2lakrfgrRk rc nB) hP.fRk hP.eRk hP.div
    hP.pow hP.log (by omega) dRk (by omega) hsw hCTX (by omega) (fun i hi ν hag =>
      sr2lakrfg_eRk (D := D) (n := nB) (OUT := RKp) (pos := sr2lakrfgrPos rc) hb hR
        (by rw [show CTX + sr2lakrfgcRC = CTX + 8 from rfl, hag _ (by omega) (Or.inl (by omega)),
          k1 _ (by omega) (Or.inl (by omega)), h8])
        (by rw [show CTX + sr2lakrfgcPOS = CTX + 9 from rfl, hag _ (by omega) (Or.inl (by omega)),
          k1 _ (by omega) (Or.inl (by omega)), h9])
        (by rw [show CTX + sr2lakrfgcNB = CTX + 7 from rfl, hag _ (by omega) (Or.inl (by omega)),
          k1 _ (by omega) (Or.inl (by omega)), h7])
        (by omega)
        (fun β' hβ' => by
          rw [hag _ (by omega) (Or.inl (by omega)), k1 _ (by omega) (Or.inl (by omega)), hRC β' hβ'])
        (by omega)
        (fun β' hβ' => by rw [hag _ (by omega) (Or.inl (by omega)), c1 β' hβ'])
        (by omega) hrc hposR hi (by omega) (by omega))
  light_call hf2 with r2 μ2 ⟨c2, k2⟩
  -- 3. G
  have hf3 := sr2lakrfx_meets (lim := lim) (P := P) (d := d + 1) (μ := μ2) (n := 1)
    (OUT := CTX + 11) (PB := PB) (CTX := CTX) (tE := 150 * nB + 300)
    (f := fun _ => sr2lakrfgrG rc nB) hP.fG hP.eG hP.div hP.pow hP.log (by omega) dG (by omega)
    hsw hCTX (by omega) (fun i hi ν hag =>
      sr2lakrfg_eG (D := D) (n := 1) (OUT := CTX + 11) (pos := sr2lakrfgrPos rc) hb hR
        (by rw [show CTX + sr2lakrfgcPOS = CTX + 9 from rfl, hag _ (by omega) (Or.inl (by omega)),
          k2 _ (by omega) (Or.inl (by omega)), k1 _ (by omega) (Or.inl (by omega)), h9])
        (by rw [show CTX + sr2lakrfgcNB = CTX + 7 from rfl, hag _ (by omega) (Or.inl (by omega)),
          k2 _ (by omega) (Or.inl (by omega)), k1 _ (by omega) (Or.inl (by omega)), h7])
        (by omega)
        (fun β' hβ' => by
          rw [hag _ (by omega) (Or.inr (by omega)), k2 _ (by omega) (Or.inl (by omega)), c1 β' hβ'])
        (by omega) hposR (by omega) (by omega) (by omega))
  light_call hf3 with r3 μ3 ⟨c3, k3⟩
  -- 4. NG
  have hf4 := sr2lakrfx_meets (lim := lim) (P := P) (d := d + 1) (μ := μ3) (n := nB) (OUT := NGp)
    (PB := PB) (CTX := CTX) (tE := 160 * nB + 300) (f := sr2lakrfgrNg rc nB) hP.fNg hP.eNg hP.div
    hP.pow hP.log (by omega) dNg (by omega) hsw hCTX (by omega) (fun i hi ν hag =>
      sr2lakrfg_eNg (D := D) (n := nB) (OUT := NGp) (rk := sr2lakrfgrRk rc nB) hb hR
        (by rw [show CTX + sr2lakrfgcRK = CTX + 10 from rfl, hag _ (by omega) (Or.inl (by omega)),
          k3 _ (by omega) (Or.inl (by omega)), k2 _ (by omega) (Or.inl (by omega)),
          k1 _ (by omega) (Or.inl (by omega)), h10])
        (by rw [show CTX + sr2lakrfgcNB = CTX + 7 from rfl, hag _ (by omega) (Or.inl (by omega)),
          k3 _ (by omega) (Or.inl (by omega)), k2 _ (by omega) (Or.inl (by omega)),
          k1 _ (by omega) (Or.inl (by omega)), h7])
        (by omega)
        (fun β' hβ' => by
          rw [hag _ (by omega) (Or.inl (by omega)), k3 _ (by omega) (Or.inr (by omega)), c2 β' hβ'])
        (by omega) (fun β' _ => (sr2lakrfgr_rk_le rc nB β').trans hnR) (by omega) (by omega)
        (by omega))
  light_call hf4 with r4 μ4 ⟨c4, k4⟩
  -- 5. KK
  have hf5 := sr2lakrfx_meets (lim := lim) (P := P) (d := d + 1) (μ := μ4) (n := nB) (OUT := KKp)
    (PB := PB) (CTX := CTX) (tE := 30 * (nB + t) + 500)
    (f := fun g => sr2itCopies t (sr2lakrfgrNg rc nB g)) hP.fKk hP.eKk hP.div
    hP.pow hP.log (by omega) dKk (by omega) hsw hCTX (by omega) (fun i hi ν hag => by
      have hng := sr2lakrfgr_ng_le rc nB i
      refine (sr2lakrfg_eKk (D := D) (n := nB) (OUT := KKp) (g := i) hb ht (by omega)
        (by rw [show CTX + sr2lakrfgcNG = CTX + 12 from rfl, hag _ (by omega) (Or.inl (by omega)),
          k4 _ (by omega) (Or.inl (by omega)), k3 _ (by omega) (Or.inr (by omega)),
          k2 _ (by omega) (Or.inl (by omega)), k1 _ (by omega) (Or.inl (by omega)), h12])
        (by rw [show CTX + sr2lakrfgcT = CTX + 6 from rfl, hag _ (by omega) (Or.inl (by omega)),
          k4 _ (by omega) (Or.inl (by omega)), k3 _ (by omega) (Or.inl (by omega)),
          k2 _ (by omega) (Or.inl (by omega)), k1 _ (by omega) (Or.inl (by omega)), h6])
        (by omega)
        (by rw [hag _ (by omega) (Or.inl (by omega)), c4 i hi])
        (by omega) (by omega) (by omega) (by omega) (by omega)).mono ?_
      unfold srDivNatSteps
      have := Nat.div_le_self (sr2lakrfgrNg rc nB i + t - 1) t
      omega)
  light_call hf5 with r5 μ5 ⟨c5, k5⟩
  -- 6. SL
  have s0 : t * nB ≤ M := by rw [hMt]; exact Nat.le_mul_of_pos_right _ (by omega)
  have s1 : (t : ℤ) * (nB : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (show t * nB ≤ lim.space by omega)) hsw
  have s2 : ((t * nB : ℕ) : ℤ) * (nB : ℤ) ≤ lim.word :=
    le_trans (by rw [← Nat.cast_mul, ← hMt]; exact_mod_cast (show M ≤ lim.space by omega)) hsw
  have s3 : (t : ℤ) * (nB : ℤ) * (nB : ℤ) ≤ lim.word := by push_cast at s2; exact s2
  have s4 : 0 ≤ (t : ℤ) * (nB : ℤ) := by positivity
  have s5 : 0 ≤ ((t * nB : ℕ) : ℤ) * (nB : ℤ) := by positivity
  have s6 : 0 ≤ (t : ℤ) * (nB : ℤ) * (nB : ℤ) := by positivity
  light_set ((M : ℕ) : ℤ) using hMt
  have hf6 := sr2lakrfx_meets (lim := lim) (P := P) (d := d + 1) (μ := μ5) (n := M) (OUT := SLp)
    (PB := PB) (CTX := CTX) (tE := 2200 + 120 * M + 450 * nB)
    (f := sr2lakrfgrSl rc nB t) hP.fSl hP.eSl hP.div
    hP.pow hP.log (by omega) dSl (by omega) hsw hCTX (by omega) (fun i hi ν hag => by
      have hkt := sr2lakrfgr_kt hnB (hMt ▸ hi)
      have e7 : ν (CTX + sr2lakrfgcNB) = (nB : ℤ) := by
        rw [show CTX + sr2lakrfgcNB = CTX + 7 from rfl, hag _ (by omega) (Or.inl (by omega)),
          k5 _ (by omega) (Or.inl (by omega)), k4 _ (by omega) (Or.inl (by omega)),
          k3 _ (by omega) (Or.inl (by omega)), k2 _ (by omega) (Or.inl (by omega)),
          k1 _ (by omega) (Or.inl (by omega)), h7]
      refine (sr2lakrfg_eSl (D := D) (n := M) (OUT := SLp) (k := i) (G := nB) (t := t)
        (rk := sr2lakrfgrRk rc nB) (pos := sr2lakrfgrPos rc) hb hR hnB hnB
        (by rw [show CTX + sr2lakrfgcRK = CTX + 10 from rfl, hag _ (by omega) (Or.inl (by omega)),
          k5 _ (by omega) (Or.inl (by omega)), k4 _ (by omega) (Or.inl (by omega)),
          k3 _ (by omega) (Or.inl (by omega)), k2 _ (by omega) (Or.inl (by omega)),
          k1 _ (by omega) (Or.inl (by omega)), h10])
        (by rw [show CTX + sr2lakrfgcPOS = CTX + 9 from rfl, hag _ (by omega) (Or.inl (by omega)),
          k5 _ (by omega) (Or.inl (by omega)), k4 _ (by omega) (Or.inl (by omega)),
          k3 _ (by omega) (Or.inl (by omega)), k2 _ (by omega) (Or.inl (by omega)),
          k1 _ (by omega) (Or.inl (by omega)), h9])
        e7 e7
        (by rw [show CTX + sr2lakrfgcT = CTX + 6 from rfl, hag _ (by omega) (Or.inl (by omega)),
          k5 _ (by omega) (Or.inl (by omega)), k4 _ (by omega) (Or.inl (by omega)),
          k3 _ (by omega) (Or.inl (by omega)), k2 _ (by omega) (Or.inl (by omega)),
          k1 _ (by omega) (Or.inl (by omega)), h6])
        (by omega)
        (fun β' hβ' => by
          rw [hag _ (by omega) (Or.inl (by omega)), k5 _ (by omega) (Or.inl (by omega)),
            k4 _ (by omega) (Or.inl (by omega)), k3 _ (by omega) (Or.inr (by omega)), c2 β' hβ'])
        (by omega)
        (fun β' hβ' => by
          rw [hag _ (by omega) (Or.inl (by omega)), k5 _ (by omega) (Or.inl (by omega)),
            k4 _ (by omega) (Or.inl (by omega)), k3 _ (by omega) (Or.inr (by omega)),
            k2 _ (by omega) (Or.inl (by omega)), c1 β' hβ'])
        (by omega) (fun β' _ => (sr2lakrfgr_rk_le rc nB β').trans hnR) hposR (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) hnn hnR hnR).mono ?_
      unfold srDivNatSteps
      simp only [Nat.div_one]
      omega)
  light_call hf6 with r6 μ6 ⟨c6, k6⟩
  dsimp only
  refine ⟨fun β hβ => ?_, fun β hβ => ?_, ?_, fun g hg => ?_, fun g hg => ?_, fun j hj => ?_,
    fun a ha hout => ?_⟩
  · rw [k6 _ (by omega) (Or.inl (by omega)), k5 _ (by omega) (Or.inl (by omega)),
      k4 _ (by omega) (Or.inl (by omega)), k3 _ (by omega) (Or.inr (by omega)),
      k2 _ (by omega) (Or.inl (by omega)), c1 β hβ]
  · rw [k6 _ (by omega) (Or.inl (by omega)), k5 _ (by omega) (Or.inl (by omega)),
      k4 _ (by omega) (Or.inl (by omega)), k3 _ (by omega) (Or.inr (by omega)), c2 β hβ]
  · rw [k6 _ (by omega) (Or.inl (by omega)), k5 _ (by omega) (Or.inl (by omega)),
      k4 _ (by omega) (Or.inl (by omega))]
    simpa using c3 0 (by omega)
  · rw [k6 _ (by omega) (Or.inl (by omega)), k5 _ (by omega) (Or.inl (by omega)), c4 g hg]
  · rw [k6 _ (by omega) (Or.inl (by omega)), c5 g hg]
  · exact c6 j hj
  · rcases hout with ⟨h1, h2⟩ | h1
    · rw [k6 _ ha (Or.inl (by omega)), k5 _ ha (Or.inl (by omega)), k4 _ ha (Or.inl (by omega)),
        k3 _ ha (by omega), k2 _ ha (Or.inl (by omega)), k1 _ ha (Or.inl (by omega))]
    · rw [k6 _ ha (Or.inr (by omega)), k5 _ ha (Or.inr (by omega)), k4 _ ha (Or.inr (by omega)),
        k3 _ ha (Or.inr (by omega)), k2 _ ha (Or.inr (by omega)), k1 _ ha (Or.inr (by omega))]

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
# W16(a) affine kind RAM, wFrame: the counting tables are the groups (`ModSr2LayAffineKindRamFrGl`)

Prefix `sr2lakrfg`. Pure math linking the count values of the RAM expressions
(ModSr2LayAffineKindRamFrGc) to the geometry (ModSr2LayAffineKindRamFrGm), all with
`POS[β] = sr2lakrfgPos φ SM β` stored:
* `sr2lakrfg_first_iff`: first block ↔ `POS = 0`;
* `sr2lakrfg_rk_cnt`: `RK[β] = #{β' : POS β' = 0 ∧ RC β' < RC β}`;
* `sr2lakrfg_G_cnt`: `|sr2lagGrp φ| = #{β : POS β = 0}`;
* `sr2lakrfg_ng_cnt`: `|sr2lagGBlks φ g| = #{β : RK β = g}` (`g < G`), so `sr2lagKK`;
* `sr2lakrfg_sl_sum`: the slot sum is `β + 1` at `sr2lagSlotBlk φ s g c = some β`, else `0`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Link

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay) (SM : ℕ)

theorem sr2lakrfg_first_iff (β : ℕ) :
    sr2lakrfgFirst φ SM β = true ↔ sr2lakrfgPos φ SM β = 0 := by
  unfold sr2lakrfgFirst sr2lakrfgPos
  rw [decide_eq_true_iff, card_eq_zero, filter_eq_empty_iff]
  simp only [mem_range]

theorem sr2lakrfg_rk_cnt (β : ℕ) :
    sr2lakrfgRk φ SM β = ((range lay.nB).filter fun β' =>
      sr2lakrfgPos φ SM β' = 0 ∧ sr2lakrfgRC φ SM β' < sr2lakrfgRC φ SM β).card := by
  unfold sr2lakrfgRk
  congr 1
  exact filter_congr fun β' _ => by rw [sr2lakrfg_first_iff]

theorem sr2lakrfg_list_card (n : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ((List.range n).filter fun β => decide (p β)).length = ((range n).filter p).card := by
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  congr 1
  ext β
  simp

variable {SM} (hSM : ∀ β < lay.nB, sr2lagSeedCode φ β < SM)

include hSM

theorem sr2lakrfg_G_cnt :
    (sr2lagGrp φ).length = ((range lay.nB).filter fun β => sr2lakrfgPos φ SM β = 0).card := by
  rw [sr2lakrfg_len φ hSM]
  congr 1
  exact filter_congr fun β _ => sr2lakrfg_first_iff φ SM β

theorem sr2lakrfg_ng_cnt {g : ℕ} (hg : g < (sr2lagGrp φ).length) :
    (sr2lagGBlks φ g).length = ((range lay.nB).filter fun β => sr2lakrfgRk φ SM β = g).card := by
  rw [sr2lakrfg_gblks φ hSM hg, sr2lakrfg_list_card]


/-- The slot sum. -/
theorem sr2lakrfg_sl_sum {s g c : ℕ} (hg : g < (sr2lagGrp φ).length) :
    ∑ β ∈ range lay.nB, (if sr2lakrfgRk φ SM β = g then 1 else 0) *
        (if sr2lakrfgPos φ SM β = c * lay.t + s then 1 else 0) * (β + 1) =
      match sr2lagSlotBlk φ s g c with
      | some β => β + 1
      | none => 0 := by
  have hsl := fun β => sr2lakrfg_slot (s := s) (c := c) (β := β) φ hSM hg
  rcases h : sr2lagSlotBlk φ s g c with _ | β0
  · refine sum_eq_zero fun β hβ => ?_
    by_cases h1 : sr2lakrfgRk φ SM β = g
    · by_cases h2 : sr2lakrfgPos φ SM β = c * lay.t + s
      · have := (hsl β).2 ⟨mem_range.1 hβ, h1, h2⟩
        rw [h] at this; exact absurd this (by simp)
      · simp [h2]
    · simp [h1]
  · obtain ⟨hb0, hr0, hp0⟩ := (hsl β0).1 h
    rw [sum_eq_single β0]
    · simp [hr0, hp0]
    · intro β hβ hne
      by_cases h1 : sr2lakrfgRk φ SM β = g
      · by_cases h2 : sr2lakrfgPos φ SM β = c * lay.t + s
        · have := (hsl β).2 ⟨mem_range.1 hβ, h1, h2⟩
          rw [h] at this; exact absurd (Option.some.inj this).symm hne
        · simp [h2]
      · simp [h1]
    · intro hn; exact absurd (mem_range.2 hb0) hn

end Link

/-! ## The counting phase computes the groups -/

section Run

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay) {SM : ℕ}

theorem sr2lakrfg_run_pos (β : ℕ) :
    sr2lakrfgrPos (sr2lakrfgRC φ SM) β = sr2lakrfgPos φ SM β := rfl

theorem sr2lakrfg_run_rk (β : ℕ) :
    sr2lakrfgrRk (sr2lakrfgRC φ SM) lay.nB β = sr2lakrfgRk φ SM β := by
  rw [sr2lakrfg_rk_cnt]; rfl

variable (hSM : ∀ β < lay.nB, sr2lagSeedCode φ β < SM)

include hSM

theorem sr2lakrfg_run_G : sr2lakrfgrG (sr2lakrfgRC φ SM) lay.nB = (sr2lagGrp φ).length := by
  rw [sr2lakrfg_G_cnt φ hSM]; rfl

theorem sr2lakrfg_run_ng {g : ℕ} (hg : g < (sr2lagGrp φ).length) :
    sr2lakrfgrNg (sr2lakrfgRC φ SM) lay.nB g = (sr2lagGBlks φ g).length := by
  rw [sr2lakrfg_ng_cnt φ hSM hg]
  unfold sr2lakrfgrNg
  congr 1
  exact filter_congr fun β _ => by rw [sr2lakrfg_run_rk]

theorem sr2lakrfg_run_kk {g : ℕ} (hg : g < (sr2lagGrp φ).length) :
    sr2itCopies lay.t (sr2lakrfgrNg (sr2lakrfgRC φ SM) lay.nB g) = sr2lagKK φ g := by
  rw [sr2lakrfg_run_ng φ hSM hg]; rfl

/-- The slot table at `k = (s · nB + g) · nB + c`. -/
theorem sr2lakrfg_run_sl {s g c : ℕ} (hg : g < (sr2lagGrp φ).length) (hgn : g < lay.nB)
    (hc : c < lay.nB) :
    sr2lakrfgrSl (sr2lakrfgRC φ SM) lay.nB lay.t ((s * lay.nB + g) * lay.nB + c) =
      match sr2lagSlotBlk φ s g c with
      | some β => β + 1
      | none => 0 := by
  have hnB : 0 < lay.nB := by omega
  have e1 : ((s * lay.nB + g) * lay.nB + c) % lay.nB = c := by
    rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hc]
  have e2 : ((s * lay.nB + g) * lay.nB + c) / lay.nB = s * lay.nB + g := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hnB, Nat.div_eq_of_lt hc, zero_add]
  have e3 : (s * lay.nB + g) % lay.nB = g := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hgn]
  have e4 : (s * lay.nB + g) / lay.nB = s := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hnB, Nat.div_eq_of_lt hgn, zero_add]
  rw [← sr2lakrfg_sl_sum φ hSM hg]
  unfold sr2lakrfgrSl
  rw [e1, e2, e3, e4]
  refine sum_congr rfl fun β _ => ?_
  rw [sr2lakrfg_run_rk, sr2lakrfg_run_pos]

end Run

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
# W16(a) affine kind RAM, wFrame item (c): the digit values are the frame's digits (`ModSr2LayAffineKindRamFrYb`)

Prefix `sr2lakrfy`. Pure math. At the affine constant tables (`sr2lakrfyRsA lay SM`, `Y0A`,
`K0A`, `AbA`: the records of all refined types `rc = ty·SM + seed`, `ty < nTy`, `seed < SM`),
the group code `sr2lakrfyGrc φ SM g = GTy.1·SM + GTy.2`, the slot table `sr2lakrfgrSl` and the
YB/KB tables of the point data (`sr2lakrfyYbf`, `sr2lakrfyKbf`), the digit values of
ModSr2LayAffineKindRamFrYe are the frame's digits `sr2lakfAcu/Cu/Abu` at the geometry datum
(`sr2lakrfy_acu_eq`, `sr2lakrfy_cu_eq`, `sr2lakrfy_abu_eq`), under `Sr2lagLayOK`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Tabs

variable (lay : Sr2lakLay) (SM : ℕ)

/-- The records of all refined types, by code `ty·SM + seed`. -/
def sr2lakrfyRecA (rc : ℕ) : Sr2lakRec := (lay.tys (rc / SM)).recs (rc % SM)

def sr2lakrfyRsA : List Sr2IncRec := (List.range (lay.nTy * SM)).map fun rc => (sr2lakrfyRecA lay SM rc).R
def sr2lakrfyY0A : List ℕ := (List.range (lay.nTy * SM)).map fun rc => (sr2lakrfyRecA lay SM rc).y0
def sr2lakrfyK0A : List ℕ := (List.range (lay.nTy * SM)).map fun rc => (sr2lakrfyRecA lay SM rc).key0
def sr2lakrfyAbA : List ℕ := (List.range (lay.nTy * SM)).map fun rc => (sr2lakrfyRecA lay SM rc).abu

end Tabs

/-- The code of group `g`. -/
def sr2lakrfyGrc {lay : Sr2lakLay} (φ : Sr2lakDig lay) (SM g : ℕ) : ℕ :=
  sr2lakrfgEnc SM (sr2lagGTy φ g)

/-- The YB / KB tables as functions of the absolute index `(v·nP + a)·nB + β`. -/
def sr2lakrfyYbf (lay : Sr2lakLay) (φ : Sr2lakDig lay) (nP idx : ℕ) : ℕ :=
  sr2lakptY lay φ (idx / lay.nB / nP) (idx / lay.nB % nP) (idx % lay.nB)

def sr2lakrfyKbf (lay : Sr2lakLay) (φ : Sr2lakDig lay) (nP idx : ℕ) : ℕ :=
  sr2lakptK lay φ (idx / lay.nB / nP) (idx / lay.nB % nP) (idx % lay.nB)

theorem sr2lakrfy_decode {nB nP v a β : ℕ} (ha : a < nP) (hβ : β < nB) :
    ((v * nP + a) * nB + β) / nB / nP = v ∧ ((v * nP + a) * nB + β) / nB % nP = a ∧
      ((v * nP + a) * nB + β) % nB = β := by
  have hnB : 0 < nB := by omega
  have hnP : 0 < nP := by omega
  have e1 : ((v * nP + a) * nB + β) / nB = v * nP + a := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hnB, Nat.div_eq_of_lt hβ, zero_add]
  refine ⟨?_, ?_, ?_⟩
  · rw [e1, Nat.add_comm, Nat.add_mul_div_right _ _ hnP, Nat.div_eq_of_lt ha, zero_add]
  · rw [e1, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hβ]

theorem sr2lakrfy_encD_congr {D : ℕ} {f g : ℕ → ℕ} : ∀ {K : ℕ}, (∀ c < K, f c = g c) →
    sr2itEncD D f K = sr2itEncD D g K
  | 0, _ => rfl
  | K + 1, h => by
    rw [sr2itEncD, sr2itEncD, sr2lakrfy_encD_congr (fun c hc => h c (by omega)), h K (by omega)]

section Bridge

variable {lay : Sr2lakLay} {M : ℕ} (hok : Sr2lagLayOK lay M) (φ : Sr2lakDig lay) {SM : ℕ}
  (hSM : ∀ β < lay.nB, sr2lagSeedCode φ β < SM)

include hok hSM

/-- The group's refined type is a type of the layout with a seed below `SM`. -/
theorem sr2lakrfy_gty {g : ℕ} (hg : g < (sr2lagGrp φ).length) :
    (sr2lagGTy φ g).1 < lay.nTy ∧ (sr2lagGTy φ g).2 < SM := by
  obtain ⟨β, hβ, hr⟩ := sr2lag_gty_ref φ hg
  rw [← hr]
  exact ⟨hok.blkTy_lt β hβ, hSM β hβ⟩

theorem sr2lakrfy_grc_lt {g : ℕ} (hg : g < (sr2lagGrp φ).length) :
    sr2lakrfyGrc φ SM g < lay.nTy * SM := by
  obtain ⟨h1, h2⟩ := sr2lakrfy_gty hok φ hSM hg
  unfold sr2lakrfyGrc sr2lakrfgEnc
  have := Nat.mul_le_mul_right SM (show (sr2lagGTy φ g).1 + 1 ≤ lay.nTy by omega)
  rw [Nat.add_mul, one_mul] at this; omega

theorem sr2lakrfy_recA_grc {g : ℕ} (hg : g < (sr2lagGrp φ).length) :
    sr2lakrfyRecA lay SM (sr2lakrfyGrc φ SM g) = sr2lagGRec φ g := by
  obtain ⟨-, h2⟩ := sr2lakrfy_gty hok φ hSM hg
  have hSM0 : 0 < SM := by omega
  unfold sr2lakrfyRecA sr2lakrfyGrc sr2lakrfgEnc sr2lagGRec
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hSM0, Nat.div_eq_of_lt h2, zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h2]

theorem sr2lakrfy_tabA {g : ℕ} (hg : g < (sr2lagGrp φ).length) :
    sr2lakrfyRec (sr2lakrfyRsA lay SM) (sr2lakrfyGrc φ SM g) = (sr2lagLoc' lay φ).R g ∧
    (sr2lakrfyY0A lay SM).getD (sr2lakrfyGrc φ SM g) 0 = (sr2lagGRec φ g).y0 ∧
    (sr2lakrfyK0A lay SM).getD (sr2lakrfyGrc φ SM g) 0 = (sr2lagGRec φ g).key0 ∧
    (sr2lakrfyAbA lay SM).getD (sr2lakrfyGrc φ SM g) 0 = (sr2lagLoc' lay φ).abu g := by
  have hlt := sr2lakrfy_grc_lt hok φ hSM hg
  have hre := sr2lakrfy_recA_grc hok φ hSM hg
  have hl : sr2lakrfyGrc φ SM g < (List.range (lay.nTy * SM)).length := by simpa using hlt
  unfold sr2lakrfyRec sr2lakrfyRsA sr2lakrfyY0A sr2lakrfyK0A sr2lakrfyAbA
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt,
    Option.map_some, Option.getD_some, hre]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> trivial

/-- The slot value of copy `c` of slot `(s, g)`. -/
theorem sr2lakrfy_slv {s g c : ℕ} (hg : g < (sr2lagGrp φ).length) (hc : c < sr2lagKK φ g) :
    sr2lakrfySlv (sr2lakrfgrSl (sr2lakrfgRC φ SM) lay.nB lay.t) ((s * lay.nB + g) * lay.nB) c =
      match sr2lagSlotBlk φ s g c with
      | some β => β + 1
      | none => 0 := by
  have hgn : g < lay.nB := by
    have := (List.dedup_sublist ((List.range lay.nB).map (sr2lagRef φ))).length_le
    have h2 := (List.mergeSort_perm (((List.range lay.nB).map (sr2lagRef φ)).dedup)
      fun r r' => decide (r.1 < r'.1 ∨ (r.1 = r'.1 ∧ r.2 ≤ r'.2))).length_eq
    unfold sr2lagGrp at hg
    simp only [List.length_map, List.length_range] at this
    omega
  have hcn : c < lay.nB := by
    have ht := hok.t_pos
    have hk : sr2lagKK φ g ≤ (sr2lagGBlks φ g).length := by
      unfold sr2lagKK sr2itCopies
      rcases Nat.eq_zero_or_pos (sr2lagGBlks φ g).length with h0 | h0
      · rw [h0, zero_add, Nat.div_eq_of_lt (by omega)]
      · have h1 : (1 : ℤ) ≤ lay.t := by exact_mod_cast ht
        have h2 : (1 : ℤ) ≤ (sr2lagGBlks φ g).length := by exact_mod_cast h0
        have key : (sr2lagGBlks φ g).length + lay.t ≤ lay.t * (sr2lagGBlks φ g).length + 1 := by
          have : (((sr2lagGBlks φ g).length : ℕ) : ℤ) + lay.t ≤ lay.t * (sr2lagGBlks φ g).length + 1 := by
            nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]
          exact_mod_cast this
        exact Nat.div_le_of_le_mul (by omega)
    have hb : (sr2lagGBlks φ g).length ≤ lay.nB := by
      unfold sr2lagGBlks
      exact (List.length_filter_le _ _).trans (by simp)
    omega
  unfold sr2lakrfySlv
  exact sr2lakrfg_run_sl φ hSM hg hgn hcn

/-- The local name of copy `c`. -/
theorem sr2lakrfy_yc {numR numJ nP : ℕ} (π : Fin numJ → Fin nP) (P : Fin numR × Fin nP)
    {s g c : ℕ} (hg : g < (sr2lagGrp φ).length) (hc : c < sr2lagKK φ g) :
    sr2lakrfyYc (sr2lakrfyY0A lay SM) (sr2lakrfgrSl (sr2lakrfgRC φ SM) lay.nB lay.t)
        (sr2lakrfyYbf lay φ nP) (sr2lakrfyGrc φ SM g) ((s * lay.nB + g) * lay.nB)
        ((P.1.val * nP + P.2.val) * lay.nB) c =
      (sr2lagPts lay φ π : Sr2lakPts numR numJ nP).y P s g c := by
  unfold sr2lakrfyYc sr2lakrfyYv
  rw [sr2lakrfy_slv hok φ hSM hg hc, sr2lakpt_y]
  rcases h : sr2lagSlotBlk φ s g c with _ | β
  · simp only []; exact (sr2lakrfy_tabA hok φ hSM hg).2.1
  · have hβ := sr2lakpt_slot_lt φ h
    simp only [Nat.add_sub_cancel, Nat.add_one_ne_zero, if_false]
    obtain ⟨d1, d2, d3⟩ := sr2lakrfy_decode (v := P.1.val) P.2.isLt hβ
    unfold sr2lakrfyYbf; rw [d1, d2, d3]

/-- The local key of copy `c` (donor `(v, j)`, point `(v, π j)`). -/
theorem sr2lakrfy_kc {numR numJ nP : ℕ} (π : Fin numJ → Fin nP) (v : Fin numR) (j : Fin numJ)
    {s g c : ℕ} (hg : g < (sr2lagGrp φ).length) (hc : c < sr2lagKK φ g) :
    sr2lakrfyYv (sr2lakrfyK0A lay SM) (sr2lakrfyGrc φ SM g)
        (sr2lakrfySlv (sr2lakrfgrSl (sr2lakrfgRC φ SM) lay.nB lay.t) ((s * lay.nB + g) * lay.nB) c)
        (sr2lakrfyKbf lay φ nP ((v.val * nP + (π j).val) * lay.nB +
          (sr2lakrfySlv (sr2lakrfgrSl (sr2lakrfgRC φ SM) lay.nB lay.t) ((s * lay.nB + g) * lay.nB) c - 1))) =
      (sr2lagPts lay φ π : Sr2lakPts numR numJ nP).key v j s g c := by
  unfold sr2lakrfyYv
  rw [sr2lakrfy_slv hok φ hSM hg hc, sr2lakpt_key]
  rcases h : sr2lagSlotBlk φ s g c with _ | β
  · simp only []; exact (sr2lakrfy_tabA hok φ hSM hg).2.2.1
  · have hβ := sr2lakpt_slot_lt φ h
    simp only [Nat.add_sub_cancel, Nat.add_one_ne_zero, if_false]
    obtain ⟨d1, d2, d3⟩ := sr2lakrfy_decode (v := v.val) (π j).isLt hβ
    unfold sr2lakrfyKbf; rw [d1, d2, d3]

/-- **The `acu` digits.** -/
theorem sr2lakrfy_acu_eq {numR numJ nP : ℕ} (π : Fin numJ → Fin nP) (P : Fin numR × Fin nP)
    {s g : ℕ} (hg : g < (sr2lagGrp φ).length) :
    sr2itEncD (sr2lakrfyDv (sr2lakrfyRsA lay SM) (sr2lakrfyAbA lay SM) 0 (sr2lakrfyGrc φ SM g))
      (sr2lakrfyDig (sr2lakrfyRsA lay SM) (sr2lakrfyY0A lay SM) (sr2lakrfyK0A lay SM)
        (sr2lakrfyAbA lay SM) 0 (sr2lakrfgrSl (sr2lakrfgRC φ SM) lay.nB lay.t)
        (sr2lakrfyYbf lay φ nP) (sr2lakrfyKbf lay φ nP) (sr2lakrfyGrc φ SM g)
        ((s * lay.nB + g) * lay.nB) ((P.1.val * nP + P.2.val) * lay.nB)) (sr2lagKK φ g) =
      sr2lakfAcu (sr2lagLoc' lay φ) (sr2lagPts lay φ π) (sr2lagEnt lay M φ) P s g := by
  obtain ⟨-, hA, -, -, -, -, hAg, -, -⟩ :=
    sr2lag_locOK hok φ g (by rw [sr2lag_us_len]; exact hg)
  have hT := (sr2lakrfy_tabA hok φ hSM hg).1
  have hdig : ∀ c < sr2lagKK φ g,
      sr2lakrfyDig (sr2lakrfyRsA lay SM) (sr2lakrfyY0A lay SM) (sr2lakrfyK0A lay SM)
        (sr2lakrfyAbA lay SM) 0 (sr2lakrfgrSl (sr2lakrfgRC φ SM) lay.nB lay.t)
        (sr2lakrfyYbf lay φ nP) (sr2lakrfyKbf lay φ nP) (sr2lakrfyGrc φ SM g)
        ((s * lay.nB + g) * lay.nB) ((P.1.val * nP + P.2.val) * lay.nB) c =
      sr2lakfAcuC (sr2lagLoc' lay φ) (sr2lagPts lay φ π) P s g c := by
    intro c hc
    simp only [sr2lakrfyDig, sr2lakrfyAc, hT, sr2lakrfy_yc hok φ hSM π P hg hc]
    rfl
  have hDv : sr2lakrfyDv (sr2lakrfyRsA lay SM) (sr2lakrfyAbA lay SM) 0 (sr2lakrfyGrc φ SM g) =
      ((sr2lagLoc' lay φ).R g).A := by simp only [sr2lakrfyDv, hT]
  rw [hDv, sr2lakrfy_encD_congr hdig]
  unfold sr2lakfAcu
  rw [hAg]
  exact (Nat.mod_eq_of_lt (sr2itEncD_lt fun c _ => by unfold sr2lakfAcuC; exact Nat.mod_lt _ hA)).symm

/-- **The `cu` digits.** -/
theorem sr2lakrfy_cu_eq {numR numJ nP : ℕ} (π : Fin numJ → Fin nP) (P : Fin numR × Fin nP)
    {s g : ℕ} (hg : g < (sr2lagGrp φ).length) :
    sr2itEncD (sr2lakrfyDv (sr2lakrfyRsA lay SM) (sr2lakrfyAbA lay SM) 1 (sr2lakrfyGrc φ SM g))
      (sr2lakrfyDig (sr2lakrfyRsA lay SM) (sr2lakrfyY0A lay SM) (sr2lakrfyK0A lay SM)
        (sr2lakrfyAbA lay SM) 1 (sr2lakrfgrSl (sr2lakrfgRC φ SM) lay.nB lay.t)
        (sr2lakrfyYbf lay φ nP) (sr2lakrfyKbf lay φ nP) (sr2lakrfyGrc φ SM g)
        ((s * lay.nB + g) * lay.nB) ((P.1.val * nP + P.2.val) * lay.nB)) (sr2lagKK φ g) =
      sr2lakfCu (sr2lagLoc' lay φ) (sr2lagPts lay φ π) (sr2lagEnt lay M φ) P s g := by
  obtain ⟨-, -, hB, -, -, -, -, -, hCg⟩ :=
    sr2lag_locOK hok φ g (by rw [sr2lag_us_len]; exact hg)
  have hT := (sr2lakrfy_tabA hok φ hSM hg).1
  have hdig : ∀ c < sr2lagKK φ g,
      sr2lakrfyDig (sr2lakrfyRsA lay SM) (sr2lakrfyY0A lay SM) (sr2lakrfyK0A lay SM)
        (sr2lakrfyAbA lay SM) 1 (sr2lakrfgrSl (sr2lakrfgRC φ SM) lay.nB lay.t)
        (sr2lakrfyYbf lay φ nP) (sr2lakrfyKbf lay φ nP) (sr2lakrfyGrc φ SM g)
        ((s * lay.nB + g) * lay.nB) ((P.1.val * nP + P.2.val) * lay.nB) c =
      sr2lakfCuC (sr2lagLoc' lay φ) (sr2lagPts lay φ π) P s g c := by
    intro c hc
    simp only [sr2lakrfyDig, sr2lakrfyCu, hT, sr2lakrfy_yc hok φ hSM π P hg hc]
    rfl
  have hDv : sr2lakrfyDv (sr2lakrfyRsA lay SM) (sr2lakrfyAbA lay SM) 1 (sr2lakrfyGrc φ SM g) =
      ((sr2lagLoc' lay φ).R g).B := by simp only [sr2lakrfyDv, hT]
  rw [hDv, sr2lakrfy_encD_congr hdig]
  unfold sr2lakfCu
  rw [hCg]
  exact (Nat.mod_eq_of_lt (sr2itEncD_lt fun c _ => by unfold sr2lakfCuC; exact Nat.mod_lt _ hB)).symm

/-- **The `abu` digits** (donor `(v, j)`, point `(v, π j)`). -/
theorem sr2lakrfy_abu_eq {numR numJ nP : ℕ} (π : Fin numJ → Fin nP) (v : Fin numR) (j : Fin numJ)
    {s g : ℕ} (hg : g < (sr2lagGrp φ).length) :
    sr2itEncD (sr2lakrfyDv (sr2lakrfyRsA lay SM) (sr2lakrfyAbA lay SM) 2 (sr2lakrfyGrc φ SM g))
      (sr2lakrfyDig (sr2lakrfyRsA lay SM) (sr2lakrfyY0A lay SM) (sr2lakrfyK0A lay SM)
        (sr2lakrfyAbA lay SM) 2 (sr2lakrfgrSl (sr2lakrfgRC φ SM) lay.nB lay.t)
        (sr2lakrfyYbf lay φ nP) (sr2lakrfyKbf lay φ nP) (sr2lakrfyGrc φ SM g)
        ((s * lay.nB + g) * lay.nB) ((v.val * nP + (π j).val) * lay.nB)) (sr2lagKK φ g) =
      sr2lakfAbu (sr2lagLoc' lay φ) (sr2lagPts lay φ π) π (sr2lagEnt lay M φ) v j s g := by
  obtain ⟨-, -, -, hab, -, -, -, hBg, -⟩ :=
    sr2lag_locOK hok φ g (by rw [sr2lag_us_len]; exact hg)
  obtain ⟨hT, -, -, hTa⟩ := sr2lakrfy_tabA hok φ hSM hg
  have hdig : ∀ c < sr2lagKK φ g,
      sr2lakrfyDig (sr2lakrfyRsA lay SM) (sr2lakrfyY0A lay SM) (sr2lakrfyK0A lay SM)
        (sr2lakrfyAbA lay SM) 2 (sr2lakrfgrSl (sr2lakrfgRC φ SM) lay.nB lay.t)
        (sr2lakrfyYbf lay φ nP) (sr2lakrfyKbf lay φ nP) (sr2lakrfyGrc φ SM g)
        ((s * lay.nB + g) * lay.nB) ((v.val * nP + (π j).val) * lay.nB) c =
      sr2lakfAbuC (sr2lagLoc' lay φ) (sr2lagPts lay φ π) π v j s g c := by
    intro c hc
    have hy := sr2lakrfy_yc hok φ hSM π (v, π j) hg hc (s := s)
    have hk := sr2lakrfy_kc hok φ hSM π v j hg hc (s := s)
    simp only [sr2lakrfyDig, sr2lakrfyAb, sr2lakrfyOc, sr2lakrfyAc, sr2lakrfyCu, hT, hTa] at hy ⊢
    rw [hy, hk]
    rfl
  have hDv : sr2lakrfyDv (sr2lakrfyRsA lay SM) (sr2lakrfyAbA lay SM) 2 (sr2lakrfyGrc φ SM g) =
      (sr2lagLoc' lay φ).abu g := by simp only [sr2lakrfyDv, hTa]
  rw [hDv, sr2lakrfy_encD_congr hdig]
  unfold sr2lakfAbu
  rw [hBg]
  exact (Nat.mod_eq_of_lt (sr2itEncD_lt fun c _ => by unfold sr2lakfAbuC; exact Nat.mod_lt _ hab)).symm

end Bridge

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
# W16(a) affine kind RAM, wFrame item (g), stage Y: the digit tables (`ModSr2LayAffineKindRamFrTopY`)

Prefix `sr2lakrft`. One procedure `sr2lakrftYBody x`, args
`[DCX, G, nP, nB, GRC, KK, SL, YB, KB, POOL, numR, numJ, t, TA, PB]`: writes the FrYf digit
context at `DCX` (`+2 G, +3 nP, +4 nB, +5 GRC, +6 KK, +7 SL, +8 YB, +9 KB, +10 POOL`), then the
three FrYf fills: `ACU` at `TA`, `CU` at `TC = TA + numR·nP·(tG)`, `ABU` at
`TB = TC + numR·nP·(tG)` (`numR·numJ·(tG)` cells). Values are the raw `sr2lakrfyFv`; the bridge
to the frame digits is `sr2lakrfy_acu/cu/abu_eq` (FrYb).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The digit context writer, args `[DCX, G, nP, nB, GRC, KK, SL, YB, KB, POOL]`. -/
def sr2lakrftDcxBody : Stmt :=
  .store (v 0 +' k 2) (v 1) ;; .store (v 0 +' k 3) (v 2) ;; .store (v 0 +' k 4) (v 3) ;;
  .store (v 0 +' k 5) (v 4) ;; .store (v 0 +' k 6) (v 5) ;; .store (v 0 +' k 7) (v 6) ;;
  .store (v 0 +' k 8) (v 7) ;; .store (v 0 +' k 9) (v 8) ;; .store (v 0 +' k 10) (v 9) ;;
  .set 0 (k 0)

set_option maxHeartbeats 4000000 in
theorem sr2lakrftDcx_meets {lim : Limits} {P : Program} {p d : ℕ}
    (hp : P[p]? = some sr2lakrftDcxBody) {μ : ℕ → ℤ}
    {DCX G nP nB GRC KK SL YB KB POOL : ℕ}
    (hsp : DCX + 11 ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) :
    Meets lim P p d [(DCX : ℤ), (G : ℤ), (nP : ℤ), (nB : ℤ), (GRC : ℤ), (KK : ℤ), (SL : ℤ),
        (YB : ℤ), (KB : ℤ), (POOL : ℤ)] μ 100
      (fun _ μ' => μ' (DCX + 2) = (G : ℤ) ∧ μ' (DCX + 3) = (nP : ℤ) ∧ μ' (DCX + 4) = (nB : ℤ) ∧
        μ' (DCX + 5) = (GRC : ℤ) ∧ μ' (DCX + 6) = (KK : ℤ) ∧ μ' (DCX + 7) = (SL : ℤ) ∧
        μ' (DCX + 8) = (YB : ℤ) ∧ μ' (DCX + 9) = (KB : ℤ) ∧ μ' (DCX + 10) = (POOL : ℤ) ∧
        ∀ a, (a < DCX + 2 ∨ DCX + 11 ≤ a) → μ' a = μ a) := by
  refine Meets.of_body hp ?_
  unfold sr2lakrftDcxBody
  ram_light_begin
  ram_light_store (DCX + 2) (G : ℤ)
  ram_light_store (DCX + 3) (nP : ℤ)
  ram_light_store (DCX + 4) (nB : ℤ)
  ram_light_store (DCX + 5) (GRC : ℤ)
  ram_light_store (DCX + 6) (KK : ℤ)
  ram_light_store (DCX + 7) (SL : ℤ)
  ram_light_store (DCX + 8) (YB : ℤ)
  ram_light_store (DCX + 9) (KB : ℤ)
  ram_light_store (DCX + 10) (POOL : ℤ)
  ram_light_set 0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a ha => ?_⟩
  all_goals first
    | (simp (disch := ram_ne) only [Function.update_of_ne, Function.update_self]; done)
    | skip
  ram_time? []

/-- Procedure indices of stage Y. -/
structure Sr2lakrftYIx where
  iDcx : ℕ
  f0 : ℕ
  x0 : ℕ
  e0 : ℕ
  f1 : ℕ
  x1 : ℕ
  e1 : ℕ
  f2 : ℕ
  x2 : ℕ
  e2 : ℕ
  iDiv : ℕ
  iPow : ℕ
  iLog : ℕ

/-- The program holds stage Y's procedures. -/
structure Sr2lakrftYProg (P : Program) (x : Sr2lakrftYIx) (Rs : List Sr2IncRec) (Y0 K0 Ab : List ℕ) :
    Prop where
  dcx : P[x.iDcx]? = some sr2lakrftDcxBody
  f0 : P[x.f0]? = some (sr2lkrf2Body x.x0)
  x0 : P[x.x0]? = some (sr2lakrfxBody x.e0)
  e0 : P[x.e0]? = some (sr2lnkrexBody 5 2 x.iDiv x.iPow x.iLog (sr2lakrfyE Rs Y0 K0 Ab 0))
  f1 : P[x.f1]? = some (sr2lkrf2Body x.x1)
  x1 : P[x.x1]? = some (sr2lakrfxBody x.e1)
  e1 : P[x.e1]? = some (sr2lnkrexBody 5 2 x.iDiv x.iPow x.iLog (sr2lakrfyE Rs Y0 K0 Ab 1))
  f2 : P[x.f2]? = some (sr2lkrf2Body x.x2)
  x2 : P[x.x2]? = some (sr2lakrfxBody x.e2)
  e2 : P[x.e2]? = some (sr2lnkrexBody 5 2 x.iDiv x.iPow x.iLog (sr2lakrfyE Rs Y0 K0 Ab 2))
  div : P[x.iDiv]? = some srDivNatBody
  pow : P[x.iPow]? = some paPow2Body
  log : P[x.iLog]? = some srLog2Body

/-- Stage Y. Locals: `0..14` args, `15 nc = t·G, 16 TC, 17 TB, 18`. -/
def sr2lakrftYBody (x : Sr2lakrftYIx) : Stmt :=
  .call x.iDcx [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] 18 ;;
  .set 15 (v 12 *' v 1) ;; .set 16 (v 13 +' v 10 *' v 2 *' v 15) ;;
  .set 17 (v 16 +' v 10 *' v 2 *' v 15) ;;
  .call x.f0 [v 10, v 2, v 15, v 13, v 14, v 0] 18 ;;
  .call x.f1 [v 10, v 2, v 15, v 16, v 14, v 0] 18 ;;
  .call x.f2 [v 10, v 11, v 15, v 17, v 14, v 0] 18 ;;
  .set 0 (k 0)

theorem sr2lakrft_idx2 {l₁ l₂ c n₁ n₂ m : ℕ} (h1 : l₁ < n₁) (h2 : l₂ < n₂) (h3 : c < m) :
    (l₁ * n₂ + l₂) * m + c < n₁ * n₂ * m := by
  have a : l₁ * n₂ + l₂ + 1 ≤ n₁ * n₂ := by nlinarith
  have b := Nat.mul_le_mul_right m a
  have e : (l₁ * n₂ + l₂ + 1) * m = (l₁ * n₂ + l₂) * m + m := by ring
  omega

/-- Time of stage Y. -/
def sr2lakrftYT (Rs : List Sr2IncRec) (numR nP numJ t G X : ℕ) : ℕ :=
  2 * sr2lkrf2T numR nP (t * G) (sr2lakrfyTe Rs X t) +
    sr2lkrf2T numR numJ (t * G) (sr2lakrfyTe Rs X t) + 300

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- **Stage Y meets** its contract. -/
theorem sr2lakrftY_meets {lim : Limits} {P : Program} {p d D : ℕ} {x : Sr2lakrftYIx}
    {Rs : List Sr2IncRec} {Y0 K0 Ab : List ℕ}
    (hp : P[p]? = some (sr2lakrftYBody x)) (hP : Sr2lakrftYProg P x Rs Y0 K0 Ab)
    (hD0 : 5 + sr2lnkrexDep (sr2lakrfyE Rs Y0 K0 Ab 0) ≤ D)
    (hD1 : 5 + sr2lnkrexDep (sr2lakrfyE Rs Y0 K0 Ab 1) ≤ D)
    (hD2 : 5 + sr2lnkrexDep (sr2lakrfyE Rs Y0 K0 Ab 2) ≤ D)
    {μ : ℕ → ℤ} {numR nP numJ t G nB DCX GRCp KKp SLp YBp KBp POOLp TA PB V X : ℕ}
    {grc kk slf ybf kbf pool : ℕ → ℕ}
    (hDG : DCX + 11 ≤ GRCp) (hGK : GRCp + G ≤ KKp) (hKS : KKp + G ≤ SLp)
    (hSY : SLp + t * nB * nB ≤ YBp) (hYK : YBp + numR * nP * nB ≤ KBp)
    (hKO : KBp + numR * nP * nB ≤ POOLp) (hOT : POOLp + numJ ≤ TA)
    (hTP : TA + 2 * (numR * nP * (t * G)) + numR * numJ * (t * G) ≤ PB)
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 3 < lim.depth)
    (hGRC : ∀ g < G, μ (GRCp + g) = (grc g : ℤ)) (hKK : ∀ g < G, μ (KKp + g) = (kk g : ℤ))
    (hSL : ∀ x < t * nB * nB, μ (SLp + x) = (slf x : ℤ))
    (hYB : ∀ x < numR * nP * nB, μ (YBp + x) = (ybf x : ℤ))
    (hKB : ∀ x < numR * nP * nB, μ (KBp + x) = (kbf x : ℤ))
    (hPO : ∀ j < numJ, μ (POOLp + j) = (pool j : ℤ)) (hpool : ∀ j < numJ, pool j < nP)
    (hG1 : 1 ≤ G) (hGB : G ≤ nB)
    (hgrc : ∀ g < G, ∃ h : grc g < Rs.length, 0 < Rs[grc g].A ∧ 0 < Rs[grc g].B)
    (hkk : ∀ g < G, kk g ≤ nB) (hslf : ∀ x < t * nB * nB, slf x ≤ nB)
    (hnn : numR * nP ≤ lim.space) (hnJ : numR * numJ ≤ lim.space) (htG : t * G ≤ lim.space)
    (hV : (numR * nP ≤ V ∧ numR * numJ ≤ V ∧ t * G ≤ V ∧ t * nB * nB ≤ V) ∧ (∀ g < G, grc g ≤ V) ∧ (∀ x < numR * nP * nB, ybf x ≤ V) ∧
      (∀ x < numR * nP * nB, kbf x ≤ V) ∧
      (∀ x ∈ Ab, x ≤ V) ∧ Ab.length ≤ V ∧ (∀ x ∈ Y0, x ≤ V) ∧ Y0.length ≤ V ∧
      (∀ x ∈ K0, x ≤ V) ∧ K0.length ≤ V)
    (hab : ∀ g < G, 1 ≤ Ab.getD (grc g) 0)
    (hW : ((sr2lakrfyBw Rs lim.space V : ℕ) : ℤ) ≤ lim.word)
    (hXb : (∀ g < G, kk g ≤ X) ∧ Ab.length ≤ X ∧ Y0.length ≤ X ∧ K0.length ≤ X ∧
      (∀ x ∈ K0, x ≤ X) ∧ (∀ x ∈ Ab, x ≤ X) ∧ (∀ x < numR * nP * nB, kbf x ≤ X))
    (hDK : ∀ k < 3, ∀ g < G, ((sr2lakrfyDv Rs Ab k (grc g) ^ kk g : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [(DCX : ℤ), (G : ℤ), (nP : ℤ), (nB : ℤ), (GRCp : ℤ), (KKp : ℤ), (SLp : ℤ),
        (YBp : ℤ), (KBp : ℤ), (POOLp : ℤ), (numR : ℤ), (numJ : ℤ), (t : ℤ), (TA : ℤ), (PB : ℤ)] μ
      (sr2lakrftYT Rs numR nP numJ t G X)
      (fun res μ' => res = 0 ∧
        (∀ l₁ < numR, ∀ l₂ < nP, ∀ c < t * G,
          μ' (TA + (l₁ * nP + l₂) * (t * G) + c) =
            (sr2lakrfyFv Rs Y0 K0 Ab 0 slf ybf ybf grc kk G nB nP l₁ l₂ c : ℤ)) ∧
        (∀ l₁ < numR, ∀ l₂ < nP, ∀ c < t * G,
          μ' (TA + numR * nP * (t * G) + (l₁ * nP + l₂) * (t * G) + c) =
            (sr2lakrfyFv Rs Y0 K0 Ab 1 slf ybf ybf grc kk G nB nP l₁ l₂ c : ℤ)) ∧
        (∀ l₁ < numR, ∀ l₂ < numJ, ∀ c < t * G,
          μ' (TA + 2 * (numR * nP * (t * G)) + (l₁ * numJ + l₂) * (t * G) + c) =
            (sr2lakrfyFv Rs Y0 K0 Ab 2 slf ybf kbf grc kk G nB nP l₁ (pool l₂) c : ℤ)) ∧
        ∀ a < PB, (a < DCX ∨ (DCX + 11 ≤ a ∧ a < TA)) → μ' a = μ a) := by
  refine Meets.of_body hp ?_
  unfold sr2lakrftYBody sr2lakrftYT
  obtain ⟨n1, hn1⟩ : ∃ m, numR * nP * (t * G) = m := ⟨_, rfl⟩
  obtain ⟨n2, hn2⟩ : ∃ m, numR * numJ * (t * G) = m := ⟨_, rfl⟩
  rw [hn1, hn2] at hTP
  rw [hn1]
  ram_light_begin
  ram_light_call (sr2lakrftDcx_meets (lim := lim) (d := d + 1) (μ := μ) (DCX := DCX) (G := G)
    (nP := nP) (nB := nB) (GRC := GRCp) (KK := KKp) (SL := SLp) (YB := YBp) (KB := KBp)
    (POOL := POOLp) hP.dcx (by omega) hsw) with r0 μ1 ⟨m2, m3, m4, m5, m6, m7, m8, m9, m10, k1⟩
  ram_light_set ((t * G : ℕ) : ℤ)
  have hn1z : (numR : ℤ) * (nP : ℤ) * ((t : ℤ) * (G : ℤ)) = (n1 : ℤ) := by
    rw [← hn1]; push_cast; ring
  ram_light_set ((TA + n1 : ℕ) : ℤ) using hn1z
  ram_light_set ((TA + 2 * n1 : ℕ) : ℤ) using hn1z
  obtain ⟨⟨hSV1, hSV2, hSV3, hSV4⟩, hgV, hyV, hkV, hAb, hAbl, hY0, hY0l, hK0, hK0l⟩ := hV
  have hTA1 : TA + numR * nP * (t * G) ≤ PB := by rw [hn1]; omega
  have hTA2 : TA + n1 + numR * nP * (t * G) ≤ PB := by rw [hn1]; omega
  have hTA3 : TA + 2 * n1 + numR * numJ * (t * G) ≤ PB := by rw [hn2]; omega
  -- ACU
  have f0 := sr2lakrfy_fill01 (lim := lim) (d := d + 1) (D := D) Rs Y0 K0 Ab 0 (Or.inl rfl)
    hP.f0 hP.x0 hP.e0 hP.div hP.pow hP.log hD0 (μ := μ1) (numR := numR) (nP := nP) (t := t)
    (G := G) (nB := nB) (DCX := DCX) (GRCp := GRCp) (KKp := KKp) (SLp := SLp) (YBp := YBp)
    (TAB := TA) (PB := PB) (V := V) (X := X) (grc := grc) (kk := kk) (slf := slf) (ybf := ybf)
    hDG hGK hKS hSY (by omega) hTA1 hsp hsw (by omega) m2 m3 m4 m5 m6 m7 m8
    (fun g hg => by rw [k1 _ (Or.inr (by omega)), hGRC g hg])
    (fun g hg => by rw [k1 _ (Or.inr (by omega)), hKK g hg])
    (fun j hj => by rw [k1 _ (Or.inr (by omega)), hSL j hj])
    (fun j hj => by rw [k1 _ (Or.inr (by omega)), hYB j hj])
    hG1 hGB hgrc hkk hslf hnn htG ⟨⟨hSV1, hSV3, hSV4⟩, hgV, hyV, hAb, hAbl, hY0, hY0l⟩ hW
    ⟨hXb.1, hXb.2.1, hXb.2.2.1⟩ (hDK 0 (by norm_num))
  ram_light_call f0 with r1 μ2 ⟨-, c0, k2⟩
  have q2 : ∀ a, DCX + 2 ≤ a → a < TA → μ2 a = μ1 a := fun a h1 h2 =>
    k2 a ⟨by omega, Or.inr (Or.inl ⟨h1, h2⟩)⟩
  -- CU
  have f1 := sr2lakrfy_fill01 (lim := lim) (d := d + 1) (D := D) Rs Y0 K0 Ab 1 (Or.inr rfl)
    hP.f1 hP.x1 hP.e1 hP.div hP.pow hP.log hD1 (μ := μ2) (numR := numR) (nP := nP) (t := t)
    (G := G) (nB := nB) (DCX := DCX) (GRCp := GRCp) (KKp := KKp) (SLp := SLp) (YBp := YBp)
    (TAB := TA + n1) (PB := PB) (V := V) (X := X) (grc := grc) (kk := kk) (slf := slf)
    (ybf := ybf)
    hDG hGK hKS hSY (by omega) hTA2 hsp hsw (by omega)
    (by rw [q2 _ (by omega) (by omega), m2]) (by rw [q2 _ (by omega) (by omega), m3])
    (by rw [q2 _ (by omega) (by omega), m4]) (by rw [q2 _ (by omega) (by omega), m5])
    (by rw [q2 _ (by omega) (by omega), m6]) (by rw [q2 _ (by omega) (by omega), m7])
    (by rw [q2 _ (by omega) (by omega), m8])
    (fun g hg => by rw [q2 _ (by omega) (by omega), k1 _ (Or.inr (by omega)), hGRC g hg])
    (fun g hg => by rw [q2 _ (by omega) (by omega), k1 _ (Or.inr (by omega)), hKK g hg])
    (fun j hj => by rw [q2 _ (by omega) (by omega), k1 _ (Or.inr (by omega)), hSL j hj])
    (fun j hj => by rw [q2 _ (by omega) (by omega), k1 _ (Or.inr (by omega)), hYB j hj])
    hG1 hGB hgrc hkk hslf hnn htG ⟨⟨hSV1, hSV3, hSV4⟩, hgV, hyV, hAb, hAbl, hY0, hY0l⟩ hW
    ⟨hXb.1, hXb.2.1, hXb.2.2.1⟩ (hDK 1 (by norm_num))
  ram_light_call f1 with r2 μ3 ⟨-, c1, k3⟩
  have q3 : ∀ a, DCX + 2 ≤ a → a < TA + n1 → μ3 a = μ2 a := fun a h1 h2 =>
    k3 a ⟨by omega, Or.inr (Or.inl ⟨h1, h2⟩)⟩
  have q32 : ∀ a, DCX + 2 ≤ a → a < TA → μ3 a = μ1 a := fun a h1 h2 => by
    rw [q3 a h1 (by omega), q2 a h1 h2]
  -- ABU
  have f2 := sr2lakrfy_fill2 (lim := lim) (d := d + 1) (D := D) Rs Y0 K0 Ab
    hP.f2 hP.x2 hP.e2 hP.div hP.pow hP.log hD2 (μ := μ3) (numR := numR) (nP := nP)
    (numJ := numJ) (t := t) (G := G) (nB := nB) (DCX := DCX) (GRCp := GRCp) (KKp := KKp)
    (SLp := SLp) (YBp := YBp) (KBp := KBp) (POOLp := POOLp) (TAB := TA + 2 * n1) (PB := PB)
    (V := V) (X := X) (grc := grc) (kk := kk) (slf := slf) (ybf := ybf) (kbf := kbf)
    (pool := pool)
    hDG hGK hKS hSY hYK hKO (by omega) hTA3 hsp hsw (by omega)
    (by rw [q3 _ (by omega) (by omega), q2 _ (by omega) (by omega), m2])
    (by rw [q3 _ (by omega) (by omega), q2 _ (by omega) (by omega), m3])
    (by rw [q3 _ (by omega) (by omega), q2 _ (by omega) (by omega), m4])
    (by rw [q3 _ (by omega) (by omega), q2 _ (by omega) (by omega), m5])
    (by rw [q3 _ (by omega) (by omega), q2 _ (by omega) (by omega), m6])
    (by rw [q3 _ (by omega) (by omega), q2 _ (by omega) (by omega), m7])
    (by rw [q3 _ (by omega) (by omega), q2 _ (by omega) (by omega), m8])
    (by rw [q3 _ (by omega) (by omega), q2 _ (by omega) (by omega), m9])
    (by rw [q3 _ (by omega) (by omega), q2 _ (by omega) (by omega), m10])
    (fun g hg => by rw [q32 _ (by omega) (by omega), k1 _ (Or.inr (by omega)), hGRC g hg])
    (fun g hg => by rw [q32 _ (by omega) (by omega), k1 _ (Or.inr (by omega)), hKK g hg])
    (fun j hj => by rw [q32 _ (by omega) (by omega), k1 _ (Or.inr (by omega)), hSL j hj])
    (fun j hj => by rw [q32 _ (by omega) (by omega), k1 _ (Or.inr (by omega)), hYB j hj])
    (fun j hj => by rw [q32 _ (by omega) (by omega), k1 _ (Or.inr (by omega)), hKB j hj])
    (fun j hj => by rw [q32 _ (by omega) (by omega), k1 _ (Or.inr (by omega)), hPO j hj])
    hpool hG1 hGB hgrc hkk hslf hnJ hnn htG
    ⟨⟨hSV1, hSV2, hSV3, hSV4⟩, hgV, hyV, hkV, hAb, hAbl, hY0, hY0l, hK0, hK0l⟩ hab hW hXb (hDK 2 (by norm_num))
  ram_light_call f2 with r3 μ4 ⟨-, c2, k4⟩
  have q4 : ∀ a, DCX + 2 ≤ a → a < TA + 2 * n1 → μ4 a = μ3 a := fun a h1 h2 =>
    k4 a ⟨by omega, Or.inr (Or.inl ⟨h1, h2⟩)⟩
  ram_light_set 0
  show _ ∧ (∀ l₁ < numR, ∀ l₂ < nP, ∀ c < t * G,
          μ4 (TA + (l₁ * nP + l₂) * (t * G) + c) =
            (sr2lakrfyFv Rs Y0 K0 Ab 0 slf ybf ybf grc kk G nB nP l₁ l₂ c : ℤ)) ∧
        (∀ l₁ < numR, ∀ l₂ < nP, ∀ c < t * G,
          μ4 (TA + n1 + (l₁ * nP + l₂) * (t * G) + c) =
            (sr2lakrfyFv Rs Y0 K0 Ab 1 slf ybf ybf grc kk G nB nP l₁ l₂ c : ℤ)) ∧
        (∀ l₁ < numR, ∀ l₂ < numJ, ∀ c < t * G,
          μ4 (TA + 2 * n1 + (l₁ * numJ + l₂) * (t * G) + c) =
            (sr2lakrfyFv Rs Y0 K0 Ab 2 slf ybf kbf grc kk G nB nP l₁ (pool l₂) c : ℤ)) ∧
        ∀ a < PB, (a < DCX ∨ (DCX + 11 ≤ a ∧ a < TA)) → μ4 a = μ a
  refine ⟨rfl, fun l₁ h1 l₂ h2 c h3 => ?_, fun l₁ h1 l₂ h2 c h3 => ?_,
    fun l₁ h1 l₂ h2 c h3 => c2 l₁ h1 l₂ h2 c h3, fun a ha hout => ?_⟩
  · have := sr2lakrft_idx2 h1 h2 h3
    rw [q4 _ (by omega) (by omega), q3 _ (by omega) (by omega), c0 l₁ h1 l₂ h2 c h3]
  · have := sr2lakrft_idx2 h1 h2 h3
    rw [q4 _ (by omega) (by omega), c1 l₁ h1 l₂ h2 c h3]
  · rcases hout with h | ⟨h1, h2⟩
    · rw [k4 a ⟨ha, Or.inl h⟩, k3 a ⟨ha, Or.inl h⟩, k2 a ⟨ha, Or.inl h⟩, k1 a (Or.inl (by omega))]
    · rw [q4 a (by omega) (by omega), q32 a (by omega) h2, k1 a (Or.inr h1)]
  ram_time? []

/-- A per-point block table as a flat table. -/
theorem sr2lakrft_flat {μ : ℕ → ℤ} {B numR nP nB : ℕ} {f : ℕ → ℕ → ℕ → ℕ}
    (h : ∀ (v : Fin numR) (a : Fin nP), ∀ β < nB, μ (B + (v.val * nP + a.val) * nB + β) =
      (f v.val a.val β : ℤ)) :
    ∀ x < numR * nP * nB, μ (B + x) = (f (x / nB / nP) (x / nB % nP) (x % nB) : ℤ) := by
  intro x hx
  have hnB : 0 < nB := Nat.pos_of_ne_zero (by rintro rfl; simp at hx)
  have hnP : 0 < nP := Nat.pos_of_ne_zero (by rintro rfl; simp at hx)
  have e1 := Nat.div_add_mod x nB
  have e2 := Nat.div_add_mod (x / nB) nP
  have hv : x / nB / nP < numR := by
    rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by positivity)]
    calc x < numR * nP * nB := hx
      _ = numR * (nB * nP) := by ring
  have := h ⟨x / nB / nP, hv⟩ ⟨x / nB % nP, Nat.mod_lt _ hnP⟩ (x % nB) (Nat.mod_lt _ hnB)
  have hx' : (x / nB / nP * nP + x / nB % nP) * nB + x % nB = x := by
    calc (x / nB / nP * nP + x / nB % nP) * nB + x % nB
        = (nP * (x / nB / nP) + x / nB % nP) * nB + x % nB := by ring
      _ = (x / nB) * nB + x % nB := by rw [e2]
      _ = x := by rw [Nat.mul_comm]; exact e1
  rw [Nat.add_assoc, hx'] at this
  exact this

/-! ## The bridge to the frame digits -/

section Bridge

variable {lay : Sr2lakLay} {M : ℕ} (hok : Sr2lagLayOK lay M) (φ : Sr2lakDig lay) {SM : ℕ}
  (hSM : ∀ β < lay.nB, sr2lagSeedCode φ β < SM) {numR numJ nP : ℕ} (π : Fin numJ → Fin nP)

include hok hSM

theorem sr2lakrft_acu (v : Fin numR) (a : Fin nP) {c : ℕ} (hG : 0 < (sr2lagGrp φ).length) :
    sr2lakrfyFv (sr2lakrfyRsA lay SM) (sr2lakrfyY0A lay SM) (sr2lakrfyK0A lay SM)
      (sr2lakrfyAbA lay SM) 0 (sr2lakrfgrSl (sr2lakrfgRC φ SM) lay.nB lay.t)
      (sr2lakrfyYbf lay φ nP) (sr2lakrfyYbf lay φ nP) (sr2lakrfyGrc φ SM) (sr2lagKK φ)
      (sr2lagGrp φ).length lay.nB nP v.val a.val c =
    sr2lakfAcu (sr2lagLoc' lay φ) (sr2lagPts lay φ π) (sr2lagEnt lay M φ) (v, a)
      (c / (sr2lagGrp φ).length) (c % (sr2lagGrp φ).length) := by
  unfold sr2lakrfyFv
  exact sr2lakrfy_acu_eq hok φ hSM π (v, a) (Nat.mod_lt _ hG)

theorem sr2lakrft_cu (v : Fin numR) (a : Fin nP) {c : ℕ} (hG : 0 < (sr2lagGrp φ).length) :
    sr2lakrfyFv (sr2lakrfyRsA lay SM) (sr2lakrfyY0A lay SM) (sr2lakrfyK0A lay SM)
      (sr2lakrfyAbA lay SM) 1 (sr2lakrfgrSl (sr2lakrfgRC φ SM) lay.nB lay.t)
      (sr2lakrfyYbf lay φ nP) (sr2lakrfyYbf lay φ nP) (sr2lakrfyGrc φ SM) (sr2lagKK φ)
      (sr2lagGrp φ).length lay.nB nP v.val a.val c =
    sr2lakfCu (sr2lagLoc' lay φ) (sr2lagPts lay φ π) (sr2lagEnt lay M φ) (v, a)
      (c / (sr2lagGrp φ).length) (c % (sr2lagGrp φ).length) := by
  unfold sr2lakrfyFv
  exact sr2lakrfy_cu_eq hok φ hSM π (v, a) (Nat.mod_lt _ hG)

theorem sr2lakrft_abu (v : Fin numR) (j : Fin numJ) {c : ℕ} (hG : 0 < (sr2lagGrp φ).length) :
    sr2lakrfyFv (sr2lakrfyRsA lay SM) (sr2lakrfyY0A lay SM) (sr2lakrfyK0A lay SM)
      (sr2lakrfyAbA lay SM) 2 (sr2lakrfgrSl (sr2lakrfgRC φ SM) lay.nB lay.t)
      (sr2lakrfyYbf lay φ nP) (sr2lakrfyKbf lay φ nP) (sr2lakrfyGrc φ SM) (sr2lagKK φ)
      (sr2lagGrp φ).length lay.nB nP v.val (π j).val c =
    sr2lakfAbu (sr2lagLoc' lay φ) (sr2lagPts lay φ π) π (sr2lagEnt lay M φ) v j
      (c / (sr2lagGrp φ).length) (c % (sr2lagGrp φ).length) := by
  unfold sr2lakrfyFv
  exact sr2lakrfy_abu_eq hok φ hSM π v j (Nat.mod_lt _ hG)

end Bridge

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
# W16(a) affine kind RAM, wFrame item (c'): the group codes `GRC` (`ModSr2LayAffineKindRamFrYg`)

Prefix `sr2lakrfy`. The FrX expression `sr2lakrfyEGrc` (env `[n, OUT, PB, CTX, g]`, the context
record of FrGc) computes `GRC[g] = Σ_β [RK β = g] [POS β = 0] RC β` (`sr2lakrfy_eGrc`), and at
the counting tables this is the code of group `g` (`sr2lakrfy_grc_sum`): exactly one block of
group `g` has position `0`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-- `GRC[g]` (levels: `RC 5`, `POS 6`, `RK 7`, `nB 8`, loop `9`). -/
def sr2lakrfyEGrc : Sr2lnkrexE :=
  lett (sr2lakrfgP sr2lakrfgcRC) <| lett (sr2lakrfgP sr2lakrfgcPOS) <|
  lett (sr2lakrfgP sr2lakrfgcRK) <| lett (sr2lakrfgP sr2lakrfgcNB) <|
  red .sum (v 8) (c 0)
    (eq (sr2lakrfgRd 7 9) (v 4) (eq (sr2lakrfgRd 6 9) (c 0) (sr2lakrfgRd 5 9) (c 0)) (c 0))

/-- The value of `GRC[g]` from the three tables. -/
def sr2lakrfyGrcV (rc pos rk : ℕ → ℕ) (nB g : ℕ) : ℕ :=
  ∑ β ∈ range nB, if rk β = g then (if pos β = 0 then rc β else 0) else 0

section G

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxHeartbeats 4000000 in
theorem sr2lakrfy_eGrc {n OUT CTX RCp POSp RKp g nB R : ℕ} {rc pos rk : ℕ → ℕ} {B : ℕ}
    (hb : Sr2lakrfgBd W S PB B) (hR : S + nB * R + R + 2 ≤ B)
    (hC1 : ν (CTX + sr2lakrfgcRC) = (RCp : ℤ)) (hC2 : ν (CTX + sr2lakrfgcPOS) = (POSp : ℤ))
    (hC3 : ν (CTX + sr2lakrfgcRK) = (RKp : ℤ)) (hC4 : ν (CTX + sr2lakrfgcNB) = (nB : ℤ))
    (hCP : CTX + 15 ≤ PB)
    (hRC : ∀ β < nB, ν (RCp + β) = (rc β : ℤ)) (hRP : RCp + nB ≤ PB)
    (hPO : ∀ β < nB, ν (POSp + β) = (pos β : ℤ)) (hPP : POSp + nB ≤ PB)
    (hRK : ∀ β < nB, ν (RKp + β) = (rk β : ℤ)) (hKP : RKp + nB ≤ PB)
    (hrc : ∀ β < nB, rc β ≤ R) (hpos : ∀ β < nB, pos β ≤ S) (hrk : ∀ β < nB, rk β ≤ S)
    (hg : g ≤ S) :
    Sr2lnkrexG W S PB D ν sr2lakrfyEGrc [n, OUT, PB, CTX, g] (sr2lakrfyGrcV rc pos rk nB g)
      (300 * nB + 400) := by
  have hPS := hb.PS
  have hBW := hb.BW
  have hSB := hb.SB
  have hnS : nB ≤ S := by omega
  have G1 := sr2lakrfg_gp (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    [n, OUT, PB, CTX, g] sr2lakrfgcRC RCp (CTX := CTX) (B := B) (by simp) (by simp)
    (by unfold sr2lakrfgcRC; omega) hPS hC1 (by unfold sr2lakrfgcRC; omega) hBW
  have G2 := sr2lakrfg_gp (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    [n, OUT, PB, CTX, g, RCp] sr2lakrfgcPOS POSp (CTX := CTX) (B := B) (by simp) (by simp)
    (by unfold sr2lakrfgcPOS; omega) hPS hC2 (by unfold sr2lakrfgcPOS; omega) hBW
  have G3 := sr2lakrfg_gp (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    [n, OUT, PB, CTX, g, RCp, POSp] sr2lakrfgcRK RKp (CTX := CTX) (B := B) (by simp) (by simp)
    (by unfold sr2lakrfgcRK; omega) hPS hC3 (by unfold sr2lakrfgcRK; omega) hBW
  have G4 := sr2lakrfg_gp (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    [n, OUT, PB, CTX, g, RCp, POSp, RKp] sr2lakrfgcNB nB (CTX := CTX) (B := B) (by simp) (by simp)
    (by unfold sr2lakrfgcNB; omega) hPS hC4 (by unfold sr2lakrfgcNB; omega) hBW
  set e := [n, OUT, PB, CTX, g, RCp, POSp, RKp, nB] with he
  have hsum : sr2lakrfyGrcV rc pos rk nB g ≤ nB * R := by
    unfold sr2lakrfyGrcV
    have := sr2lakrfg_sum_le (m := nB) (M := R)
      (f := fun β => if rk β = g then (if pos β = 0 then rc β else 0) else 0)
      (fun β hβ => by have := hrc β hβ; split_ifs <;> omega)
    exact this
  have Gs := Sr2lnkrexG.sum (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (fun β => if rk β = g then (if pos β = 0 then rc β else 0) else 0)
    (sr2lakrfg_gv e 8 nB (by simp [he]) (by simp [he]) (by omega) hBW)
    (by push_cast; omega)
    (fun β hβ => by
      have h := Sr2lnkrexG.eq (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
        (vp := if pos β = 0 then rc β else 0) (vq := 0)
        (sr2lakrfg_grd (e ++ [β]) 7 9 RKp β (rk β) (by simp [he]) (by simp [he])
          (by simp [he]) (by simp [he]) (by omega) hPS (hRK β hβ)
          (by have := hrk β hβ; omega) hBW)
        (sr2lakrfg_gv (e ++ [β]) 4 g (by simp [he]) (by simp [he]) (by omega) hBW)
        (fun _ => Sr2lnkrexG.eq (vp := rc β) (vq := 0)
          (sr2lakrfg_grd (e ++ [β]) 6 9 POSp β (pos β) (by simp [he]) (by simp [he])
            (by simp [he]) (by simp [he]) (by omega) hPS (hPO β hβ)
            (by have := hpos β hβ; omega) hBW)
          (Sr2lnkrexG.c (by push_cast; omega))
          (fun _ => sr2lakrfg_grd (e ++ [β]) 5 9 RCp β (rc β) (by simp [he]) (by simp [he])
            (by simp [he]) (by simp [he]) (by omega) hPS (hRC β hβ)
            (by have := hrc β hβ; omega) hBW)
          (fun _ => Sr2lnkrexG.c (by push_cast; omega)))
        (fun _ => Sr2lnkrexG.c (by push_cast; omega))
      exact h)
    (le_trans (by exact_mod_cast (show sr2lakrfyGrcV rc pos rk nB g ≤ B by omega)) hBW)
  have H := Sr2lnkrexG.lett G1 (Sr2lnkrexG.lett G2 (Sr2lnkrexG.lett G3 (Sr2lnkrexG.lett G4 Gs)))
  refine H.mono ?_
  norm_num [Nat.max_def]
  omega

end G

/-! ## The value at the counting tables -/

section Val

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay) {SM : ℕ}
  (hSM : ∀ β < lay.nB, sr2lagSeedCode φ β < SM)

include hSM

/-- **`GRC[g]` is the code of group `g`.** -/
theorem sr2lakrfy_grc_sum {g : ℕ} (hg : g < (sr2lagGrp φ).length) :
    sr2lakrfyGrcV (sr2lakrfgRC φ SM) (sr2lakrfgrPos (sr2lakrfgRC φ SM))
      (sr2lakrfgrRk (sr2lakrfgRC φ SM) lay.nB) lay.nB g = sr2lakrfyGrc φ SM g := by
  classical
  obtain ⟨β1, hβ1, hr1⟩ := sr2lag_gty_ref φ hg
  have hex : ∃ β, β < lay.nB ∧ sr2lakrfgRk φ SM β = g :=
    ⟨β1, hβ1, (sr2lakrfg_ref_iff φ hSM hβ1 hg).1 hr1⟩
  set β0 := Nat.find hex with hβ0
  obtain ⟨h0n, h0g⟩ := Nat.find_spec hex
  have hmin : ∀ β < β0, ¬ (β < lay.nB ∧ sr2lakrfgRk φ SM β = g) := fun β h => Nat.find_min hex h
  have hpos0 : sr2lakrfgPos φ SM β0 = 0 := by
    unfold sr2lakrfgPos
    rw [card_eq_zero, filter_eq_empty_iff]
    intro β hβ he
    have hβ' := mem_range.1 hβ
    exact hmin β hβ' ⟨by omega, by rw [← h0g]; exact (sr2lakrfg_rc_iff φ hSM h0n (by omega)).1 he⟩
  unfold sr2lakrfyGrcV
  have e : ∀ β, (if sr2lakrfgrRk (sr2lakrfgRC φ SM) lay.nB β = g then
      (if sr2lakrfgrPos (sr2lakrfgRC φ SM) β = 0 then sr2lakrfgRC φ SM β else 0) else 0) =
      (if sr2lakrfgRk φ SM β = g then
        (if sr2lakrfgPos φ SM β = 0 then sr2lakrfgRC φ SM β else 0) else 0) := fun β => by
    by_cases h1 : sr2lakrfgRk φ SM β = g <;> by_cases h2 : sr2lakrfgPos φ SM β = 0 <;>
      simp [sr2lakrfg_run_rk, sr2lakrfg_run_pos, h1, h2]
  rw [sum_congr rfl (fun β _ => e β)]
  rw [sum_eq_single β0]
  · rw [if_pos h0g, if_pos hpos0]
    unfold sr2lakrfgRC sr2lakrfyGrc
    rw [← h0g, sr2lakrfg_gty_rk φ hSM h0n]
  · intro β hβ hne
    have hβ' := mem_range.1 hβ
    by_cases h1 : sr2lakrfgRk φ SM β = g
    · rw [if_pos h1]
      have hle : β0 ≤ β := Nat.find_min' hex ⟨hβ', h1⟩
      have hlt : β0 < β := lt_of_le_of_ne hle (Ne.symm hne)
      have hp : sr2lakrfgPos φ SM β ≠ 0 := by
        unfold sr2lakrfgPos
        refine (card_pos.2 ⟨β0, ?_⟩).ne'
        rw [mem_filter, mem_range]
        exact ⟨hlt, (sr2lakrfg_rc_iff φ hSM hβ' h0n).2 (by rw [h0g, h1])⟩
      rw [if_neg hp]
    · rw [if_neg h1]
  · intro h; exact absurd (mem_range.2 h0n) h

end Val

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
# W16(a) affine kind RAM, wFrame item (g), stage G: groups (`ModSr2LayAffineKindRamFrTopG`)

Prefix `sr2lakrft`. One procedure `sr2lakrftGBody x`, args `[LAY, FR, nB, t, CTX, PB]`, for any
layout `lay` (code through a type skeleton `T` with `T.nTy = lay.nTy`, `T.tys = lay.tys`):
1. writes the FrGc context record at `CTX` (`0 LAY, 1 FR, 6 t, 7 nB, 8 RC, 9 POS, 10 RK, 12 NG`);
2. fills `RC` (FrGe), then POS/RK/G/NG/KK/SL (FrGr), then `GRC` (FrX with `sr2lakrfyEGrc`).
Layout (`nB = lay.nB`, `t = lay.t`): `RC = CTX + 15`, `POS = RC + nB`, `RK`, `NG`, `GRC`, `KK`, `SL`
each `nB` further on (`sr2lakrftGRC/KK/SL`), `SL` has `t·nB·nB` cells, end `sr2lakrftGEnd`.
Returns `G = |sr2lagGrp φ|`. Values (`sr2lakrftG_meets`): `GRC[g] = sr2lakrfyGrc φ SM g`,
`KK[g] = sr2lagKK φ g` (`g < G`), `SL[k] = sr2lakrfgrSl (sr2lakrfgRC φ SM) nB t k`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Procedure indices of stage G. -/
structure Sr2lakrftGIx where
  iCtx : ℕ
  iRC : ℕ
  eRC : ℕ
  iGr : ℕ
  gr : Sr2lakrfgrIx
  iGrc : ℕ
  eGrc : ℕ

/-- The context record writer, args `[CTX, LAY, FR, t, nB]`. -/
def sr2lakrftCtxBody : Stmt :=
  .store (v 0) (v 1) ;; .store (v 0 +' k 1) (v 2) ;; .store (v 0 +' k 6) (v 3) ;;
  .store (v 0 +' k 7) (v 4) ;; .store (v 0 +' k 8) (v 0 +' k 15) ;;
  .store (v 0 +' k 9) (v 0 +' k 15 +' v 4) ;; .store (v 0 +' k 10) (v 0 +' k 15 +' v 4 +' v 4) ;;
  .store (v 0 +' k 12) (v 0 +' k 15 +' v 4 +' v 4 +' v 4) ;; .set 0 (k 0)

/-- The program holds stage G's procedures (the RC expression at the type skeleton `T`). -/
structure Sr2lakrftGProg (P : Program) (x : Sr2lakrftGIx) (SM : ℕ) (T : Sr2lakLay) : Prop where
  ctx : P[x.iCtx]? = some sr2lakrftCtxBody
  rc : P[x.iRC]? = some (sr2lakrfxBody x.eRC)
  erc : P[x.eRC]? = some (sr2lnkrexBody 5 2 x.gr.iDiv x.gr.iPow x.gr.iLog (sr2lakrfgERC SM T))
  gr : P[x.iGr]? = some (sr2lakrfgrBody x.gr)
  grP : Sr2lakrfgrProg P x.gr
  grc : P[x.iGrc]? = some (sr2lakrfxBody x.eGrc)
  egrc : P[x.eGrc]? = some (sr2lnkrexBody 5 2 x.gr.iDiv x.gr.iPow x.gr.iLog sr2lakrfyEGrc)

set_option maxHeartbeats 4000000 in
theorem sr2lakrftCtx_meets {lim : Limits} {P : Program} {p d : ℕ}
    (hp : P[p]? = some sr2lakrftCtxBody) {μ : ℕ → ℤ} {CTX LAY FR t nB : ℕ}
    (hsp : CTX + 15 + 3 * nB ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) :
    Meets lim P p d [(CTX : ℤ), (LAY : ℤ), (FR : ℤ), (t : ℤ), (nB : ℤ)] μ 100
      (fun _ μ' => μ' (CTX + 0) = (LAY : ℤ) ∧ μ' (CTX + 1) = (FR : ℤ) ∧ μ' (CTX + 6) = (t : ℤ) ∧
        μ' (CTX + 7) = (nB : ℤ) ∧ μ' (CTX + 8) = ((CTX + 15 : ℕ) : ℤ) ∧
        μ' (CTX + 9) = ((CTX + 15 + nB : ℕ) : ℤ) ∧ μ' (CTX + 10) = ((CTX + 15 + 2 * nB : ℕ) : ℤ) ∧
        μ' (CTX + 12) = ((CTX + 15 + 3 * nB : ℕ) : ℤ) ∧
        ∀ a, (a < CTX ∨ CTX + 13 ≤ a) → μ' a = μ a) := by
  refine Meets.of_body hp ?_
  unfold sr2lakrftCtxBody
  ram_light_begin
  ram_light_store CTX (LAY : ℤ)
  ram_light_store (CTX + 1) (FR : ℤ)
  ram_light_store (CTX + 6) (t : ℤ)
  ram_light_store (CTX + 7) (nB : ℤ)
  ram_light_store (CTX + 8) ((CTX + 15 : ℕ) : ℤ)
  ram_light_store (CTX + 9) ((CTX + 15 + nB : ℕ) : ℤ)
  ram_light_store (CTX + 10) ((CTX + 15 + 2 * nB : ℕ) : ℤ)
  ram_light_store (CTX + 12) ((CTX + 15 + 3 * nB : ℕ) : ℤ)
  ram_light_set 0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a ha => ?_⟩
  all_goals first
    | (simp (disch := ram_ne) only [Nat.add_zero, Function.update_of_ne, Function.update_self]; done)
    | skip
  ram_time? []

/-- Stage G. Locals: `0..5` args, `6 RC, 7 POS, 8 RK, 9 NG, 10 GRC, 11 KK, 12 SL, 13 G, 14`. -/
def sr2lakrftGBody (x : Sr2lakrftGIx) : Stmt :=
  .set 6 (v 4 +' k 15) ;; .set 7 (v 6 +' v 2) ;; .set 8 (v 7 +' v 2) ;; .set 9 (v 8 +' v 2) ;;
  .set 10 (v 9 +' v 2) ;; .set 11 (v 10 +' v 2) ;; .set 12 (v 11 +' v 2) ;;
  .call x.iCtx [v 4, v 0, v 1, v 3, v 2] 14 ;;
  .call x.iRC [v 2, v 6, v 5, v 4] 14 ;;
  .call x.iGr [v 4, v 5, v 2, v 3, v 7, v 8, v 9, v 11, v 12] 14 ;;
  .set 13 (.load (v 4 +' k 11)) ;;
  .call x.iGrc [v 13, v 10, v 5, v 4] 14 ;;
  .set 0 (v 13)

/-- Addresses of stage G's tables. -/
def sr2lakrftGRC (CTX nB : ℕ) : ℕ := CTX + 15 + 4 * nB
def sr2lakrftGKK (CTX nB : ℕ) : ℕ := CTX + 15 + 5 * nB
def sr2lakrftGSL (CTX nB : ℕ) : ℕ := CTX + 15 + 6 * nB
def sr2lakrftGEnd (CTX nB t : ℕ) : ℕ := CTX + 15 + 6 * nB + t * nB * nB

/-- The word bound of stage G (`R'` bounds the codes and `nB`). -/
def sr2lakrftGB (S R' : ℕ) : ℕ := S + R' * R' + 3 * R' + 2

/-- Time of stage G. -/
def sr2lakrftGT (Kn Kk R : ℕ) (lay : Sr2lakLay) : ℕ :=
  sr2lakrfxT lay.nB (sr2lakrfgTRC Kn Kk R lay) + sr2lakrfgrT lay.nB lay.t +
    sr2lakrfxT lay.nB (300 * lay.nB + 400) + 300

/-- The RC expression depends on the layout only through its types. -/
theorem sr2lakrftG_erc {T lay : Sr2lakLay} (SM : ℕ) (h1 : T.nTy = lay.nTy) (h2 : T.tys = lay.tys) :
    sr2lakrfgERC SM T = sr2lakrfgERC SM lay := by
  unfold sr2lakrfgERC sr2lakrfgTN sr2lakrfgTF sr2lakrfgTK sr2lakrfgTS
  rw [h1, h2]

/-- The block codes are below `nTy · SM`. -/
theorem sr2lakrftG_rc_lt {lay : Sr2lakLay} {M : ℕ} (hok : Sr2lagLayOK lay M) (φ : Sr2lakDig lay)
    {SM : ℕ} (hSM : ∀ j < lay.nTy, sr2lagNSeed (lay.tys j) + 2 ^ ((lay.tys j).ap + (lay.tys j).tp) ≤ SM)
    {β : ℕ} (hβ : β < lay.nB) : sr2lakrfgRC φ SM β < lay.nTy * SM := by
  have hty := hok.blkTy_lt β hβ
  have hs := sr2lag_seed_lt φ β
  have hS := hSM _ hty
  have hs' : sr2lagSeedCode φ β < SM := by
    have : lay.ty β = lay.tys (lay.blkTy β) := rfl
    rw [this] at hs
    have := Nat.zero_le (2 ^ ((lay.tys (lay.blkTy β)).ap + (lay.tys (lay.blkTy β)).tp)); omega
  show lay.blkTy β * SM + sr2lagSeedCode φ β < lay.nTy * SM
  have : (lay.blkTy β + 1) * SM ≤ lay.nTy * SM := Nat.mul_le_mul_right _ hty
  nlinarith

theorem sr2lakrftG_seed {lay : Sr2lakLay} {M : ℕ} (hok : Sr2lagLayOK lay M) (φ : Sr2lakDig lay)
    {SM : ℕ} (hSM : ∀ j < lay.nTy, sr2lagNSeed (lay.tys j) + 2 ^ ((lay.tys j).ap + (lay.tys j).tp) ≤ SM) :
    ∀ β < lay.nB, sr2lagSeedCode φ β < SM := fun β hβ => by
  have hs := sr2lag_seed_lt φ β
  have hS := hSM _ (hok.blkTy_lt β hβ)
  have : lay.ty β = lay.tys (lay.blkTy β) := rfl
  rw [this] at hs
  have := Nat.zero_le (2 ^ ((lay.tys (lay.blkTy β)).ap + (lay.tys (lay.blkTy β)).tp)); omega

/-- **The output of stage G** at `CTX`. -/
structure Sr2lakrftGOut (μ : ℕ → ℤ) (CTX : ℕ) {lay : Sr2lakLay} (φ : Sr2lakDig lay) (SM : ℕ) :
    Prop where
  grc : ∀ g < (sr2lagGrp φ).length,
    μ (sr2lakrftGRC CTX lay.nB + g) = (sr2lakrfyGrc φ SM g : ℤ)
  kk : ∀ g < (sr2lagGrp φ).length, μ (sr2lakrftGKK CTX lay.nB + g) = (sr2lagKK φ g : ℤ)
  sl : ∀ k < lay.t * lay.nB * lay.nB,
    μ (sr2lakrftGSL CTX lay.nB + k) = (sr2lakrfgrSl (sr2lakrfgRC φ SM) lay.nB lay.t k : ℤ)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- **Stage G meets** its contract. -/
theorem sr2lakrftG_meets {lim : Limits} {P : Program} {p d : ℕ} {x : Sr2lakrftGIx} {SM : ℕ}
    {T : Sr2lakLay} (hp : P[p]? = some (sr2lakrftGBody x)) (hP : Sr2lakrftGProg P x SM T)
    {lay : Sr2lakLay} {M : ℕ} (hok : Sr2lagLayOK lay M) (φ : Sr2lakDig lay)
    (hT1 : T.nTy = lay.nTy) (hT2 : T.tys = lay.tys)
    (hSM : ∀ j < lay.nTy, sr2lagNSeed (lay.tys j) + 2 ^ ((lay.tys j).ap + (lay.tys j).tp) ≤ SM)
    {μ : ℕ → ℤ} {LAY FR CTX PB D Kn Kk R : ℕ}
    (hlay : Seg μ LAY (sr2lakqLay lay)) (hLC : LAY + (28 + 18 * lay.nB) ≤ CTX)
    (hFR : ∀ i < sr2lagND lay, μ (FR + i) = (sr2lagD φ i : ℤ)) (hFC : FR + sr2lagND lay ≤ CTX)
    (hnB : 1 ≤ lay.nB) (hEP : sr2lakrftGEnd CTX lay.nB lay.t ≤ PB)
    (hKn : ∀ j < lay.nTy, (lay.tys j).nO ≤ Kn)
    (hKk : ∀ j < lay.nTy, 2 ^ ((lay.tys j).ap + (lay.tys j).tp) ≤ Kk)
    (hrad : sr2lagRad lay ≤ R)
    (hD : 40 ≤ D) (hD1 : 5 + sr2lnkrexDep (sr2lakrfgERC SM lay) ≤ D)
    (hD3 : 5 + sr2lnkrexDep sr2lakrfyEGrc ≤ D) (hsp : PB + D ≤ lim.space)
    (hnn : lay.nB * (lay.nB + 1) ≤ lim.space)
    (hW1 : ((lim.space + (lay.nTy + 1) * SM + 2 * R : ℕ) : ℤ) ≤ lim.word)
    (hW2 : ((sr2lakrftGB lim.space (lay.nTy * SM + lay.nB + lay.t) : ℕ) : ℤ) ≤ lim.word)
    (hd : d + 3 < lim.depth) :
    Meets lim P p d [(LAY : ℤ), (FR : ℤ), (lay.nB : ℤ), (lay.t : ℤ), (CTX : ℤ), (PB : ℤ)] μ
      (sr2lakrftGT Kn Kk R lay)
      (fun res μ' => res = ((sr2lagGrp φ).length : ℤ) ∧ Sr2lakrftGOut μ' CTX φ SM ∧
        ∀ a < PB, (a < CTX ∨ sr2lakrftGEnd CTX lay.nB lay.t ≤ a) → μ' a = μ a) := by
  refine Meets.of_body hp ?_
  unfold sr2lakrftGBody sr2lakrftGT
  unfold sr2lakrftGEnd at hEP
  have ht : 1 ≤ lay.t := hok.t_pos
  have hseed := sr2lakrftG_seed hok φ hSM
  have hrcR : ∀ β < lay.nB, sr2lakrfgRC φ SM β ≤ lay.nTy * SM + lay.nB + lay.t := fun β hβ => by
    have := sr2lakrftG_rc_lt hok φ hSM hβ; omega
  have hSB : lim.space ≤ sr2lakrftGB lim.space (lay.nTy * SM + lay.nB + lay.t) := by
    unfold sr2lakrftGB; omega
  have hsw : (lim.space : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hSB) hW2
  have hCw : (CTX : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (show CTX ≤ lim.space by omega)) hsw
  have hGB : sr2lakrfgrG (sr2lakrfgRC φ SM) lay.nB = (sr2lagGrp φ).length := sr2lakrfg_run_G φ hseed
  have hGn : (sr2lagGrp φ).length ≤ lay.nB := hGB ▸ sr2lakrfgr_G_le _ _
  ram_light_begin
  ram_light_set ((CTX + 15 : ℕ) : ℤ)
  ram_light_set ((CTX + 15 + lay.nB : ℕ) : ℤ)
  ram_light_set ((CTX + 15 + 2 * lay.nB : ℕ) : ℤ)
  ram_light_set ((CTX + 15 + 3 * lay.nB : ℕ) : ℤ)
  ram_light_set ((CTX + 15 + 4 * lay.nB : ℕ) : ℤ)
  ram_light_set ((CTX + 15 + 5 * lay.nB : ℕ) : ℤ)
  ram_light_set ((CTX + 15 + 6 * lay.nB : ℕ) : ℤ)
  ram_light_call (sr2lakrftCtx_meets (lim := lim) (d := d + 1) (μ := μ) (CTX := CTX) (LAY := LAY)
    (FR := FR) (t := lay.t) (nB := lay.nB) hP.ctx (by omega) hsw) with r0 μ0
    ⟨e0, e1, e6, e7, e8, e9, e10, e12, k0⟩

  have hlen := sr2lakqk_lay_len lay
  have hlay0 : Seg μ0 LAY (sr2lakqLay lay) := fun i hi => by
    rw [k0 _ (Or.inl (by omega))]; exact hlay i hi
  have hFR0 : ∀ i < sr2lagND lay, μ0 (FR + i) = (sr2lagD φ i : ℤ) := fun i hi => by
    rw [k0 _ (Or.inl (by omega))]; exact hFR i hi
  have hE1 : P[x.eRC]? = some (sr2lnkrexBody 5 2 x.gr.iDiv x.gr.iPow x.gr.iLog
      (sr2lakrfgERC SM lay)) := by
    rw [← sr2lakrftG_erc SM hT1 hT2]; exact hP.erc
  -- 1. RC
  ram_light_call (sr2lakrfg_rc_meets φ (lim := lim) (d := d + 1) (μ := μ0) (RCp := CTX + 15) (PB := PB)
    (CTX := CTX) (LAY := LAY) (FR := FR) (Kn := Kn) (Kk := Kk) (R := R) (D := D) (SM := SM)
    hP.rc hE1 hP.grP.div hP.grP.pow hP.grP.log e0 e1 (by omega) hlay0 (by omega) hFR0
    (by omega) (by omega) hok.blkTy_lt hSM hKn hKk hrad hW1 hD1 hsp (by omega))
    with r1 μ1 ⟨c1, k1⟩
  -- 2. groups
  have hB : lim.space + 3 * (lay.nTy * SM + lay.nB + lay.t) + 2 ≤
      sr2lakrftGB lim.space (lay.nTy * SM + lay.nB + lay.t) := by
    unfold sr2lakrftGB; omega
  ram_light_call (sr2lakrfgr_meets (lim := lim) (d := d + 1) (μ := μ1) (CTX := CTX) (PB := PB)
    (nB := lay.nB) (t := lay.t) (RCp := CTX + 15) (POSp := CTX + 15 + lay.nB)
    (RKp := CTX + 15 + 2 * lay.nB) (NGp := CTX + 15 + 3 * lay.nB) (KKp := CTX + 15 + 5 * lay.nB)
    (SLp := CTX + 15 + 6 * lay.nB) (D := D) (R := lay.nTy * SM + lay.nB + lay.t)
    (B := sr2lakrftGB lim.space (lay.nTy * SM + lay.nB + lay.t)) (rc := sr2lakrfgRC φ SM)
    hP.gr hP.grP hnB ht
    (by rw [k1 _ (by omega) (Or.inl (by omega)), e6])
    (by rw [k1 _ (by omega) (Or.inl (by omega)), e7])
    (by rw [k1 _ (by omega) (Or.inl (by omega)), e8])
    (by rw [k1 _ (by omega) (Or.inl (by omega)), e9])
    (by rw [k1 _ (by omega) (Or.inl (by omega)), e10])
    (by rw [k1 _ (by omega) (Or.inl (by omega)), e12])
    c1 hrcR (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) hD hsp hnn hB hW2 (by omega))
    with r2 μ2 ⟨c2p, c2r, c2G, c2n, c2k, c2s, k2⟩
  -- 3. G
  have l13 : μ2 (((CTX : ℤ) + 11).toNat) = ((sr2lagGrp φ).length : ℤ) := by
    rw [show ((CTX : ℤ) + 11).toNat = CTX + 11 by omega, c2G, hGB]
  ram_light_set (((sr2lagGrp φ).length : ℕ) : ℤ) using l13
  -- 4. GRC
  have hbd : Sr2lakrfgBd lim.word lim.space PB (sr2lakrftGB lim.space (lay.nTy * SM + lay.nB + lay.t)) :=
    ⟨by omega, by unfold sr2lakrftGB; omega, hW2,
      le_trans (by exact_mod_cast (show 1 ≤ sr2lakrftGB lim.space (lay.nTy * SM + lay.nB + lay.t) by
        unfold sr2lakrftGB; omega)) hW2⟩
  have hnRR : lay.nB * (lay.nTy * SM + lay.nB + lay.t) ≤
      (lay.nTy * SM + lay.nB + lay.t) * (lay.nTy * SM + lay.nB + lay.t) :=
    Nat.mul_le_mul_right _ (by omega)
  have hf4 := (sr2lakrfx_meets (lim := lim) (d := d + 1) (μ := μ2) (n := (sr2lagGrp φ).length)
    (OUT := CTX + 15 + 4 * lay.nB) (PB := PB) (CTX := CTX) (tE := 300 * lay.nB + 400)
    (f := sr2lakrfyGrcV (sr2lakrfgRC φ SM) (sr2lakrfgrPos (sr2lakrfgRC φ SM))
      (sr2lakrfgrRk (sr2lakrfgRC φ SM) lay.nB) lay.nB)
    hP.grc hP.egrc hP.grP.div hP.grP.pow hP.grP.log (by omega) hD3 hsp hsw hCw (by omega)
    (fun i hi ν hag => by
      have rd : ∀ a, a < CTX + 15 + 4 * lay.nB → ν a = μ2 a := fun a ha =>
        hag a (by omega) (Or.inl ha)
      exact sr2lakrfy_eGrc (W := lim.word) (S := lim.space) (PB := PB) (D := D) (ν := ν)
        (R := lay.nTy * SM + lay.nB + lay.t) hbd (by unfold sr2lakrftGB; omega)
        (by rw [show CTX + sr2lakrfgcRC = CTX + 8 from rfl, rd _ (by omega),
          k2 _ (by omega) (Or.inl ⟨by omega, by omega⟩), k1 _ (by omega) (Or.inl (by omega)), e8])
        (by rw [show CTX + sr2lakrfgcPOS = CTX + 9 from rfl, rd _ (by omega),
          k2 _ (by omega) (Or.inl ⟨by omega, by omega⟩), k1 _ (by omega) (Or.inl (by omega)), e9])
        (by rw [show CTX + sr2lakrfgcRK = CTX + 10 from rfl, rd _ (by omega),
          k2 _ (by omega) (Or.inl ⟨by omega, by omega⟩), k1 _ (by omega) (Or.inl (by omega)), e10])
        (by rw [show CTX + sr2lakrfgcNB = CTX + 7 from rfl, rd _ (by omega),
          k2 _ (by omega) (Or.inl ⟨by omega, by omega⟩), k1 _ (by omega) (Or.inl (by omega)), e7])
        (by omega)
        (fun β hβ => by
          rw [rd _ (by omega), k2 _ (by omega) (Or.inl ⟨by omega, by omega⟩), c1 β hβ])
        (by omega)
        (fun β hβ => by rw [rd _ (by omega), c2p β hβ]) (by omega)
        (fun β hβ => by rw [rd _ (by omega), c2r β hβ]) (by omega)
        hrcR (fun β hβ => by have := sr2lakrfgr_pos_le (sr2lakrfgRC φ SM) β; omega)
        (fun β hβ => by have := sr2lakrfgr_rk_le (sr2lakrfgRC φ SM) lay.nB β; omega)
        (by omega))).mono_time (T' := sr2lakrfxT lay.nB (300 * lay.nB + 400))
    (by unfold sr2lakrfxT; have := Nat.mul_le_mul_right (300 * lay.nB + 400 + 120) hGn; omega)
  ram_light_call hf4 with r4 μ4 ⟨c4, k4⟩
  ram_light_set (((sr2lagGrp φ).length : ℕ) : ℤ)
  show _ ∧ Sr2lakrftGOut μ4 CTX φ SM ∧
    ∀ a < PB, (a < CTX ∨ sr2lakrftGEnd CTX lay.nB lay.t ≤ a) → μ4 a = μ a
  refine ⟨rfl, ⟨fun g hg => ?_, fun g hg => ?_, fun j hj => ?_⟩, fun a ha hout => ?_⟩
  · unfold sr2lakrftGRC; rw [c4 g hg, sr2lakrfy_grc_sum φ hseed hg]
  · unfold sr2lakrftGKK
    rw [k4 _ (by omega) (Or.inr (by omega)), c2k g (by omega), sr2lakrfg_run_kk φ hseed hg]
  · unfold sr2lakrftGSL
    rw [k4 _ (by omega) (Or.inr (by omega)), c2s j hj]
  · rcases hout with h1 | h1
    · rw [k4 _ ha (Or.inl (by omega)), k2 _ ha (Or.inl ⟨by omega, by omega⟩),
        k1 _ ha (Or.inl (by omega)), k0 _ (Or.inl h1)]
    · unfold sr2lakrftGEnd at h1
      rw [k4 _ ha (Or.inr (by omega)), k2 _ ha (Or.inr (by omega)),
        k1 _ ha (Or.inr (by omega)), k0 _ (Or.inr (by omega))]
  ram_time? []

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
# W16(a) affine kind RAM, wFrame item (g), stage Y at the affine constants (`ModSr2LayAffineKindRamFrTopYa`)

Prefix `sr2lakrft`. `sr2lakrftYa_meets`: stage Y (`sr2lakrftYBody`) with the constant tables
`sr2lakrfyRsA/Y0A/K0A/AbA lay SM`, reading stage G's tables (`Sr2lakrftGOut`) and the point data
(`Sr2lakptAt` at `O`, a POOL copy at `POOLp`); its post is in frame terms
(`sr2lakfAcu/Cu/Abu (sr2lagLoc' lay φ) (sr2lagPts lay φ π) (sr2lagEnt lay M φ)`), in the digit
layout of `sr2lakrfh_bin/row/mid_meets`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

section Math

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay) {SM : ℕ}
  (hSM : ∀ β < lay.nB, sr2lagSeedCode φ β < SM)

include hSM

/-- There is a group when there is a block. -/
theorem sr2lakrft_G_pos (hnB : 1 ≤ lay.nB) : 1 ≤ (sr2lagGrp φ).length := by
  obtain ⟨h, -⟩ := sr2lakrfg_rk_spec φ hSM (β := 0) (by omega)
  omega

/-- Every slot-table entry is at most `nB`. -/
theorem sr2lakrft_sl_le {k : ℕ} (hk : k < lay.t * lay.nB * lay.nB) :
    sr2lakrfgrSl (sr2lakrfgRC φ SM) lay.nB lay.t k ≤ lay.nB := by
  have hnB : 0 < lay.nB := Nat.pos_of_ne_zero (by rintro h; rw [h] at hk; simp at hk)
  have e : sr2lakrfgrSl (sr2lakrfgRC φ SM) lay.nB lay.t k = ∑ β ∈ range lay.nB,
      (if sr2lakrfgRk φ SM β = k / lay.nB % lay.nB then 1 else 0) *
        (if sr2lakrfgPos φ SM β = k % lay.nB * lay.t + k / lay.nB / lay.nB then 1 else 0) *
          (β + 1) := by
    unfold sr2lakrfgrSl
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [sr2lakrfg_run_rk]; rfl
  rw [e]
  by_cases hg : k / lay.nB % lay.nB < (sr2lagGrp φ).length
  · rw [sr2lakrfg_sl_sum φ hSM hg]
    rcases h : sr2lagSlotBlk φ (k / lay.nB / lay.nB) (k / lay.nB % lay.nB) (k % lay.nB) with _ | β
    · exact Nat.zero_le _
    · have := sr2lakpt_slot_lt φ h; simp only; omega
  · rw [sum_eq_zero]
    · exact Nat.zero_le _
    · intro β hβ
      obtain ⟨h1, -⟩ := sr2lakrfg_rk_spec φ hSM (mem_range.1 hβ)
      rw [if_neg (by omega)]; simp

end Math

theorem sr2lakrft_cop_le {t : ℕ} (ht : 1 ≤ t) (n : ℕ) : sr2itCopies t n ≤ n := by
  unfold sr2itCopies
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.div_eq_of_lt (by omega)]
  · refine Nat.div_le_of_le_mul ?_
    have : t * n = n + (t - 1) * n := by
      rcases t with _ | t
      · omega
      · simp [Nat.succ_mul, Nat.add_comm]
    have : t - 1 ≤ (t - 1) * n := Nat.le_mul_of_pos_right _ hn
    omega

/-- The POOL of `π` as a function. -/
def sr2lakrftPool {numJ nP : ℕ} (π : Fin numJ → Fin nP) (j : ℕ) : ℕ :=
  if h : j < numJ then (π ⟨j, h⟩).val else 0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- **Stage Y at the affine constants.** -/
theorem sr2lakrftYa_meets {lim : Limits} {P : Program} {p d D : ℕ} {x : Sr2lakrftYIx}
    {lay : Sr2lakLay} {M SM : ℕ} (hok : Sr2lagLayOK lay M) (φ : Sr2lakDig lay)
    (hSM : ∀ β < lay.nB, sr2lagSeedCode φ β < SM)
    (hp : P[p]? = some (sr2lakrftYBody x))
    (hP : Sr2lakrftYProg P x (sr2lakrfyRsA lay SM) (sr2lakrfyY0A lay SM) (sr2lakrfyK0A lay SM)
      (sr2lakrfyAbA lay SM))
    (hD0 : 5 + sr2lnkrexDep (sr2lakrfyE (sr2lakrfyRsA lay SM) (sr2lakrfyY0A lay SM)
      (sr2lakrfyK0A lay SM) (sr2lakrfyAbA lay SM) 0) ≤ D)
    (hD1 : 5 + sr2lnkrexDep (sr2lakrfyE (sr2lakrfyRsA lay SM) (sr2lakrfyY0A lay SM)
      (sr2lakrfyK0A lay SM) (sr2lakrfyAbA lay SM) 1) ≤ D)
    (hD2 : 5 + sr2lnkrexDep (sr2lakrfyE (sr2lakrfyRsA lay SM) (sr2lakrfyY0A lay SM)
      (sr2lakrfyK0A lay SM) (sr2lakrfyAbA lay SM) 2) ≤ D)
    {μ : ℕ → ℤ} {numR numJ nP : ℕ} (π : Fin numJ → Fin nP)
    {DCX CTX O POOLp TA PB V X : ℕ}
    (hG : Sr2lakrftGOut μ CTX φ SM) (hpt : Sr2lakptAt μ O lay φ numR π)
    (hPO : ∀ j : Fin numJ, μ (POOLp + j.val) = ((π j).val : ℤ))
    (hDG : DCX + 11 ≤ CTX) (hCO : sr2lakrftGEnd CTX lay.nB lay.t ≤ O)
    (hOP : sr2lakptEnd O numR nP numJ lay.nB ≤ POOLp) (hOT : POOLp + numJ ≤ TA)
    (hTP : TA + 2 * (numR * nP * (lay.t * (sr2lagGrp φ).length)) +
      numR * numJ * (lay.t * (sr2lagGrp φ).length) ≤ PB)
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 3 < lim.depth)
    (hnB : 1 ≤ lay.nB)
    (hnn : numR * nP ≤ lim.space) (hnJ : numR * numJ ≤ lim.space)
    (htG : lay.t * (sr2lagGrp φ).length ≤ lim.space)
    (hV : (numR * nP ≤ V ∧ numR * numJ ≤ V ∧ lay.t * (sr2lagGrp φ).length ≤ V ∧
      lay.t * lay.nB * lay.nB ≤ V) ∧ (∀ g < (sr2lagGrp φ).length, sr2lakrfyGrc φ SM g ≤ V) ∧
      (∀ x < numR * nP * lay.nB, sr2lakrfyYbf lay φ nP x ≤ V) ∧
      (∀ x < numR * nP * lay.nB, sr2lakrfyKbf lay φ nP x ≤ V) ∧
      (∀ x ∈ sr2lakrfyAbA lay SM, x ≤ V) ∧ (sr2lakrfyAbA lay SM).length ≤ V ∧
      (∀ x ∈ sr2lakrfyY0A lay SM, x ≤ V) ∧ (sr2lakrfyY0A lay SM).length ≤ V ∧
      (∀ x ∈ sr2lakrfyK0A lay SM, x ≤ V) ∧ (sr2lakrfyK0A lay SM).length ≤ V)
    (hW : ((sr2lakrfyBw (sr2lakrfyRsA lay SM) lim.space V : ℕ) : ℤ) ≤ lim.word)
    (hXb : (∀ g < (sr2lagGrp φ).length, sr2lagKK φ g ≤ X) ∧ (sr2lakrfyAbA lay SM).length ≤ X ∧
      (sr2lakrfyY0A lay SM).length ≤ X ∧ (sr2lakrfyK0A lay SM).length ≤ X ∧
      (∀ x ∈ sr2lakrfyK0A lay SM, x ≤ X) ∧ (∀ x ∈ sr2lakrfyAbA lay SM, x ≤ X) ∧
      (∀ x < numR * nP * lay.nB, sr2lakrfyKbf lay φ nP x ≤ X))
    (hDK : ∀ k < 3, ∀ g < (sr2lagGrp φ).length,
      ((sr2lakrfyDv (sr2lakrfyRsA lay SM) (sr2lakrfyAbA lay SM) k (sr2lakrfyGrc φ SM g) ^
        sr2lagKK φ g : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [(DCX : ℤ), ((sr2lagGrp φ).length : ℤ), (nP : ℤ), (lay.nB : ℤ),
        (sr2lakrftGRC CTX lay.nB : ℤ), (sr2lakrftGKK CTX lay.nB : ℤ),
        (sr2lakrftGSL CTX lay.nB : ℤ), (sr2lakptYB O numR nP numJ : ℤ),
        (sr2lakptKB O numR nP numJ lay.nB : ℤ), (POOLp : ℤ), (numR : ℤ), (numJ : ℤ),
        (lay.t : ℤ), (TA : ℤ), (PB : ℤ)] μ
      (sr2lakrftYT (sr2lakrfyRsA lay SM) numR nP numJ lay.t (sr2lagGrp φ).length X)
      (fun res μ' => res = 0 ∧
        (∀ (v : Fin numR) (a : Fin nP), ∀ c < lay.t * (sr2lagGrp φ).length,
          μ' (TA + (v.val * nP + a.val) * (lay.t * (sr2lagGrp φ).length) + c) =
            (sr2lakfAcu (sr2lagLoc' lay φ) (sr2lagPts lay φ π) (sr2lagEnt lay M φ) (v, a)
              (c / (sr2lagGrp φ).length) (c % (sr2lagGrp φ).length) : ℤ)) ∧
        (∀ (v : Fin numR) (a : Fin nP), ∀ c < lay.t * (sr2lagGrp φ).length,
          μ' (TA + numR * nP * (lay.t * (sr2lagGrp φ).length) +
              (v.val * nP + a.val) * (lay.t * (sr2lagGrp φ).length) + c) =
            (sr2lakfCu (sr2lagLoc' lay φ) (sr2lagPts lay φ π) (sr2lagEnt lay M φ) (v, a)
              (c / (sr2lagGrp φ).length) (c % (sr2lagGrp φ).length) : ℤ)) ∧
        (∀ (v : Fin numR) (j : Fin numJ), ∀ c < lay.t * (sr2lagGrp φ).length,
          μ' (TA + 2 * (numR * nP * (lay.t * (sr2lagGrp φ).length)) +
              (v.val * numJ + j.val) * (lay.t * (sr2lagGrp φ).length) + c) =
            (sr2lakfAbu (sr2lagLoc' lay φ) (sr2lagPts lay φ π) π (sr2lagEnt lay M φ) v j
              (c / (sr2lagGrp φ).length) (c % (sr2lagGrp φ).length) : ℤ)) ∧
        ∀ a < PB, (a < DCX ∨ (DCX + 11 ≤ a ∧ a < TA)) → μ' a = μ a) := by
  have hG1 := sr2lakrft_G_pos φ hSM hnB
  have hG0 : 0 < (sr2lagGrp φ).length := hG1
  have hGn : (sr2lagGrp φ).length ≤ lay.nB := by
    rw [← sr2lakrfg_run_G φ hSM]; exact sr2lakrfgr_G_le _ _
  have hlo : ∀ g < (sr2lagGrp φ).length, _ := fun g hg =>
    sr2lag_locOK (M := M) hok φ g (by rw [sr2lag_us_len]; exact hg)
  have hYB := sr2lakrft_flat (B := sr2lakptYB O numR nP numJ) (f := sr2lakptY lay φ) hpt.yb
  have hKB := sr2lakrft_flat (B := sr2lakptKB O numR nP numJ lay.nB) (f := sr2lakptK lay φ)
    hpt.kb
  have hlay : sr2lakptYB O numR nP numJ + numR * nP * lay.nB ≤
      sr2lakptKB O numR nP numJ lay.nB := by unfold sr2lakptYB sr2lakptKB; omega
  have hlay2 : sr2lakptKB O numR nP numJ lay.nB + numR * nP * lay.nB ≤ POOLp := by
    unfold sr2lakptKB; unfold sr2lakptEnd at hOP; omega
  have hlay3 : sr2lakrftGSL CTX lay.nB + lay.t * lay.nB * lay.nB ≤ sr2lakptYB O numR nP numJ := by
    unfold sr2lakrftGSL sr2lakptYB; unfold sr2lakrftGEnd at hCO; omega
  have H := sr2lakrftY_meets (lim := lim) (d := d) (D := D) (x := x) hp hP hD0 hD1 hD2
    (μ := μ) (numR := numR) (nP := nP) (numJ := numJ) (t := lay.t) (G := (sr2lagGrp φ).length)
    (nB := lay.nB) (DCX := DCX) (GRCp := sr2lakrftGRC CTX lay.nB)
    (KKp := sr2lakrftGKK CTX lay.nB) (SLp := sr2lakrftGSL CTX lay.nB)
    (YBp := sr2lakptYB O numR nP numJ) (KBp := sr2lakptKB O numR nP numJ lay.nB)
    (POOLp := POOLp) (TA := TA) (PB := PB) (V := V) (X := X)
    (grc := sr2lakrfyGrc φ SM) (kk := sr2lagKK φ)
    (slf := sr2lakrfgrSl (sr2lakrfgRC φ SM) lay.nB lay.t) (ybf := sr2lakrfyYbf lay φ nP)
    (kbf := sr2lakrfyKbf lay φ nP) (pool := sr2lakrftPool π)
    (by unfold sr2lakrftGRC; omega) (by unfold sr2lakrftGRC sr2lakrftGKK; omega)
    (by unfold sr2lakrftGKK sr2lakrftGSL; omega) hlay3 hlay hlay2 hOT hTP hsp hsw hd
    hG.grc hG.kk hG.sl (fun x hx => hYB x hx) (fun x hx => hKB x hx)
    (fun j hj => by
      have := hPO ⟨j, hj⟩; simp only [sr2lakrftPool, dif_pos hj]; exact this)
    (fun j hj => by simp only [sr2lakrftPool, dif_pos hj]; exact (π _).isLt)
    hG1 hGn
    (fun g hg => by
      obtain ⟨h1, -, -, -⟩ := sr2lakrfy_tabA hok φ hSM hg
      have hlt := sr2lakrfy_grc_lt hok φ hSM hg
      have hl : sr2lakrfyGrc φ SM g < (sr2lakrfyRsA lay SM).length := by
        simpa [sr2lakrfyRsA] using hlt
      refine ⟨hl, ?_⟩
      rw [← sr2lakrfy_rec_eq hl, h1]
      obtain ⟨-, hA, hB, -⟩ := hlo g hg
      exact ⟨hA, hB⟩)
    (fun g hg => by
      rw [← sr2lakrfg_run_kk φ hSM hg]
      exact (sr2lakrft_cop_le hok.t_pos _).trans (sr2lakrfgr_ng_le _ _ _))
    (fun x hx => sr2lakrft_sl_le φ hSM hx) hnn hnJ htG hV
    (fun g hg => by
      obtain ⟨-, -, -, h4⟩ := sr2lakrfy_tabA hok φ hSM hg
      rw [h4]; obtain ⟨-, -, -, h, -⟩ := hlo g hg; exact h)
    hW hXb hDK
  refine H.mono le_rfl fun res μ' h => ⟨h.1, fun v a c hc => ?_, fun v a c hc => ?_,
    fun v j c hc => ?_, h.2.2.2.2⟩
  · rw [h.2.1 v.val v.isLt a.val a.isLt c hc, sr2lakrft_acu hok φ hSM π v a hG0]
  · rw [h.2.2.1 v.val v.isLt a.val a.isLt c hc, sr2lakrft_cu hok φ hSM π v a hG0]
  · have e : sr2lakrftPool π j.val = (π j).val := by
      simp only [sr2lakrftPool, dif_pos j.isLt]
    rw [h.2.2.2.1 v.val v.isLt j.val j.isLt c hc, e, sr2lakrft_abu hok φ hSM π v j hG0]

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
# W16(a) affine kind RAM, wFrame item (g), top part A (`ModSr2LayAffineKindRamFrTopA`)

Prefix `sr2lakrft`. The procedure `sr2lakrftABody x`, args `[numR, nP, numJ, POOL, FR, LAY, t, SC]`:
stage G (groups), the point-data core, the POOL copy and stage Y (digit tables). Scratch layout
above `SC`: record `SC .. SC+5 = [G, O, TA, GD, GRC, KK]`, `DCX = SC + 6` (11 cells),
`PCX = SC + 17` (8 cells), `CTX = SC + 25` (stage G), `O = sr2lakrftGEnd CTX nB t`, the point
data at `O`, `POOLp = END2` (the copy of POOL), `TA = END2 + numJ`, `GD = TA + 2 n1 + n2`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Procedure indices of part A. -/
structure Sr2lakrftAIx where
  iG : ℕ
  gx : Sr2lakrftGIx
  b : ℕ
  iCp : ℕ
  iY : ℕ
  yx : Sr2lakrftYIx

/-- Part A. Locals: `0..7` args, `8 nB, 9 CTX, 10 O, 11 G, 12 END2, 13 TA, 14 nPt, 15 nDn,
16 tG, 17 n1, 18 n2, 19 GD, 20 YB, 21 KB, 22 DCX, 23 GRC, 24 KK, 25 SL, 26`. -/
def sr2lakrftABody (x : Sr2lakrftAIx) : Stmt :=
  .set 8 (.load (v 5)) ;; .set 9 (v 7 +' k 25) ;;
  .set 10 (v 9 +' k 15 +' k 6 *' v 8 +' v 6 *' v 8 *' v 8) ;;
  .call x.iG [v 5, v 4, v 8, v 6, v 9, v 10] 11 ;;
  .call x.b [v 0, v 1, v 2, v 3, v 4, v 5, v 10] 12 ;;
  .call x.iCp [v 2, v 3, v 12] 26 ;;
  .set 13 (v 12 +' v 2) ;;
  .set 14 (v 0 *' v 1) ;; .set 15 (v 0 *' v 2) ;; .set 16 (v 6 *' v 11) ;;
  .set 17 (v 14 *' v 16) ;; .set 18 (v 15 *' v 16) ;;
  .set 19 (v 13 +' k 2 *' v 17 +' v 18) ;;
  .set 20 (v 10 +' k 3 +' k 2 *' v 14 +' v 15) ;;
  .set 21 (v 20 +' v 14 *' v 8) ;;
  .set 22 (v 7 +' k 6) ;;
  .set 23 (v 9 +' k 15 +' k 4 *' v 8) ;; .set 24 (v 9 +' k 15 +' k 5 *' v 8) ;;
  .set 25 (v 9 +' k 15 +' k 6 *' v 8) ;;
  .call x.iY [v 22, v 11, v 1, v 8, v 23, v 24, v 25, v 20, v 21, v 12, v 0, v 2, v 6, v 13, v 19] 26 ;;
  .store (v 7) (v 11) ;; .store (v 7 +' k 1) (v 10) ;; .store (v 7 +' k 2) (v 13) ;;
  .store (v 7 +' k 3) (v 19) ;; .store (v 7 +' k 4) (v 23) ;; .store (v 7 +' k 5) (v 24) ;;
  .set 0 (k 0)

/-- The first cell of the layout record is `nB`. -/
theorem sr2lakrft_lay0 {μ : ℕ → ℤ} {LAY : ℕ} {lay : Sr2lakLay} (h : Seg μ LAY (sr2lakqLay lay)) :
    μ LAY = (lay.nB : ℤ) := by
  have := h 0 (by simp [sr2lakqLay, sr2lakqHdr])
  simpa [sr2lakqLay, sr2lakqHdr] using this


/-- The point data survive a memory change that keeps `[O, END2)`. -/
theorem sr2lakrft_at_keep {μ μ' : ℕ → ℤ} {O : ℕ} {lay : Sr2lakLay} {φ : Sr2lakDig lay}
    {numR numJ nP : ℕ} {π : Fin numJ → Fin nP} (h : Sr2lakptAt μ O lay φ numR π)
    (hk : ∀ a, O ≤ a → a < sr2lakptEnd2 O numR nP numJ lay.nB lay.dX lay.dZ → μ' a = μ a) :
    Sr2lakptAt μ' O lay φ numR π := by
  have iP : ∀ (v : Fin numR) (a : Fin nP), v.val * nP + a.val < numR * nP :=
    fun v a => sr2lkrfw_idx v a
  have iJ : ∀ (v : Fin numR) (j : Fin numJ), v.val * numJ + j.val < numR * numJ :=
    fun v j => sr2lkrfw_idx v j
  have iB : ∀ (v : Fin numR) (a : Fin nP) (β m : ℕ), β < m →
      (v.val * nP + a.val) * m + β < numR * nP * m := fun v a β m hβ =>
    sr2lakrft_idx2 v.isLt a.isLt hβ
  have hE : sr2lakptEnd O numR nP numJ lay.nB + numR * nP * lay.dX + numR * nP * lay.dZ =
      sr2lakptEnd2 O numR nP numJ lay.nB lay.dX lay.dZ := rfl
  unfold sr2lakptEnd at hE
  refine ⟨?_, ?_, ?_, fun v a => ?_, fun v a => ?_, fun v j => ?_, fun v a β hβ => ?_,
    fun v a β hβ => ?_, fun v a i => ?_, fun v a i => ?_⟩
  · rw [hk O le_rfl (by unfold sr2lakptEnd2 sr2lakptEnd; omega)]; exact h.nOut
  · rw [hk _ (by omega) (by unfold sr2lakptEnd2 sr2lakptEnd; omega)]; exact h.nRP
  · rw [hk _ (by omega) (by unfold sr2lakptEnd2 sr2lakptEnd; omega)]; exact h.nMP
  · have := iP v a
    rw [hk _ (by unfold sr2lakptOUTER; omega)
      (by unfold sr2lakptOUTER sr2lakptEnd2 sr2lakptEnd; omega)]; exact h.outer v a
  · have := iP v a
    rw [hk _ (by unfold sr2lakptRPRE; omega)
      (by unfold sr2lakptRPRE sr2lakptEnd2 sr2lakptEnd; omega)]; exact h.rpre v a
  · have := iJ v j
    rw [hk _ (by unfold sr2lakptMPRE; omega)
      (by unfold sr2lakptMPRE sr2lakptEnd2 sr2lakptEnd; omega)]; exact h.mpre v j
  · have := iB v a β lay.nB hβ
    rw [hk _ (by unfold sr2lakptYB; omega)
      (by unfold sr2lakptYB sr2lakptEnd2 sr2lakptEnd; omega)]; exact h.yb v a β hβ
  · have := iB v a β lay.nB hβ
    rw [hk _ (by unfold sr2lakptKB; omega)
      (by unfold sr2lakptKB sr2lakptEnd2 sr2lakptEnd; omega)]; exact h.kb v a β hβ
  · have := iB v a i.val lay.dX i.isLt
    rw [hk _ (by unfold sr2lakptCXP sr2lakptEnd; omega)
      (by unfold sr2lakptCXP sr2lakptEnd2 sr2lakptEnd; omega)]; exact h.cx v a i
  · have := iB v a i.val lay.dZ i.isLt
    rw [hk _ (by unfold sr2lakptCKP sr2lakptEnd; omega)
      (by unfold sr2lakptCKP sr2lakptEnd2 sr2lakptEnd; omega)]; exact h.ck v a i


/-- The layout record has `28 + 18 nB` cells. -/
theorem sr2lakrft_laylen (lay : Sr2lakLay) : (sr2lakqLay lay).length = 28 + 18 * lay.nB := by
  have h1 : (sr2lakqHdr lay).length = 28 := rfl
  have h2 : ∀ β, (sr2lakqBlk lay β).length = 18 := fun β => rfl
  simp only [sr2lakqLay, List.length_map, List.length_append, h1, List.length_flatMap, h2,
    List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]
  ring

/-! ## Addresses -/

/-- The point-data base `O`. -/
def sr2lakrftO (SC : ℕ) (lay : Sr2lakLay) : ℕ := sr2lakrftGEnd (SC + 25) lay.nB lay.t

/-- `END2`, also the base of the POOL copy. -/
def sr2lakrftE2 (SC numR nP numJ : ℕ) (lay : Sr2lakLay) : ℕ :=
  sr2lakptEnd2 (sr2lakrftO SC lay) numR nP numJ lay.nB lay.dX lay.dZ

/-- The base `TA` of the digit tables. -/
def sr2lakrftTA (SC numR nP numJ : ℕ) (lay : Sr2lakLay) : ℕ :=
  sr2lakrftE2 SC numR nP numJ lay + numJ

/-- The base `GD` of stage P (the end of the digit tables). -/
def sr2lakrftGD (SC numR nP numJ G : ℕ) (lay : Sr2lakLay) : ℕ :=
  sr2lakrftTA SC numR nP numJ lay + 2 * (numR * nP * (lay.t * G)) + numR * numJ * (lay.t * G)

/-- **The state between part A and part B.** -/
structure Sr2lakrftMid (μ : ℕ → ℤ) {lay : Sr2lakLay} (M SM : ℕ) (φ : Sr2lakDig lay)
    (numR : ℕ) {numJ nP : ℕ} (π : Fin numJ → Fin nP) (SC : ℕ) : Prop where
  rG : μ SC = ((sr2lagGrp φ).length : ℤ)
  rO : μ (SC + 1) = (sr2lakrftO SC lay : ℤ)
  rTA : μ (SC + 2) = (sr2lakrftTA SC numR nP numJ lay : ℤ)
  rGD : μ (SC + 3) = (sr2lakrftGD SC numR nP numJ (sr2lagGrp φ).length lay : ℤ)
  rGRC : μ (SC + 4) = (sr2lakrftGRC (SC + 25) lay.nB : ℤ)
  rKK : μ (SC + 5) = (sr2lakrftGKK (SC + 25) lay.nB : ℤ)
  g : Sr2lakrftGOut μ (SC + 25) φ SM
  pt : Sr2lakptAt μ (sr2lakrftO SC lay) lay φ numR π
  acu : ∀ (v : Fin numR) (a : Fin nP), ∀ c < lay.t * (sr2lagGrp φ).length,
    μ (sr2lakrftTA SC numR nP numJ lay + (v.val * nP + a.val) * (lay.t * (sr2lagGrp φ).length) + c) =
      (sr2lakfAcu (sr2lagLoc' lay φ) (sr2lagPts lay φ π) (sr2lagEnt lay M φ) (v, a)
        (c / (sr2lagGrp φ).length) (c % (sr2lagGrp φ).length) : ℤ)
  cu : ∀ (v : Fin numR) (a : Fin nP), ∀ c < lay.t * (sr2lagGrp φ).length,
    μ (sr2lakrftTA SC numR nP numJ lay + numR * nP * (lay.t * (sr2lagGrp φ).length) +
        (v.val * nP + a.val) * (lay.t * (sr2lagGrp φ).length) + c) =
      (sr2lakfCu (sr2lagLoc' lay φ) (sr2lagPts lay φ π) (sr2lagEnt lay M φ) (v, a)
        (c / (sr2lagGrp φ).length) (c % (sr2lagGrp φ).length) : ℤ)
  abu : ∀ (v : Fin numR) (j : Fin numJ), ∀ c < lay.t * (sr2lagGrp φ).length,
    μ (sr2lakrftTA SC numR nP numJ lay + 2 * (numR * nP * (lay.t * (sr2lagGrp φ).length)) +
        (v.val * numJ + j.val) * (lay.t * (sr2lagGrp φ).length) + c) =
      (sr2lakfAbu (sr2lagLoc' lay φ) (sr2lagPts lay φ π) π (sr2lagEnt lay M φ) v j
        (c / (sr2lagGrp φ).length) (c % (sr2lagGrp φ).length) : ℤ)

theorem sr2lakrft_dig {μ : ℕ → ℤ} {FR : ℕ} {lay : Sr2lakLay} {φ : Sr2lakDig lay}
    (h : Sr2lcDigitsAt μ FR (sr2lcDigits φ)) : ∀ i < sr2lagND lay, μ (FR + i) = (sr2lagD φ i : ℤ) :=
  fun i hi => by
    have := h i (by simp only [sr2lcDigits, List.length_ofFn]; exact hi)
    rw [this]
    simp [sr2lcDigits, sr2lagD, hi]

/-- Stage G's tables survive a memory change that keeps `[CTX, GEnd)`. -/
theorem sr2lakrft_gout_keep {μ μ' : ℕ → ℤ} {CTX : ℕ} {lay : Sr2lakLay} {φ : Sr2lakDig lay}
    {SM : ℕ} (hG : Sr2lakrftGOut μ CTX φ SM) (hGn : (sr2lagGrp φ).length ≤ lay.nB)
    (hk : ∀ a, CTX ≤ a → a < sr2lakrftGEnd CTX lay.nB lay.t → μ' a = μ a) :
    Sr2lakrftGOut μ' CTX φ SM := by
  refine ⟨fun g hg => ?_, fun g hg => ?_, fun k hk' => ?_⟩
  · rw [hk _ (by unfold sr2lakrftGRC; omega) (by unfold sr2lakrftGRC sr2lakrftGEnd; omega)]
    exact hG.grc g hg
  · rw [hk _ (by unfold sr2lakrftGKK; omega) (by unfold sr2lakrftGKK sr2lakrftGEnd; omega)]
    exact hG.kk g hg
  · rw [hk _ (by unfold sr2lakrftGSL; omega) (by unfold sr2lakrftGSL sr2lakrftGEnd; omega)]
    exact hG.sl k hk'

/-- The memory after the six record stores. -/
def sr2lakrftSt (μ : ℕ → ℤ) (SC : ℕ) (v0 v1 v2 v3 v4 v5 : ℤ) : ℕ → ℤ :=
  Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update μ SC v0) (SC + 1) v1) (SC + 2) v2) (SC + 3) v3) (SC + 4) v4) (SC + 5) v5

theorem sr2lakrftSt_hi {μ : ℕ → ℤ} {SC a : ℕ} {v0 v1 v2 v3 v4 v5 : ℤ} (h : SC + 6 ≤ a) :
    sr2lakrftSt μ SC v0 v1 v2 v3 v4 v5 a = μ a := by
  unfold sr2lakrftSt
  simp (disch := ram_ne) only [Function.update_of_ne]

theorem sr2lakrftSt_lo {μ : ℕ → ℤ} {SC a : ℕ} {v0 v1 v2 v3 v4 v5 : ℤ} (h : a < SC) :
    sr2lakrftSt μ SC v0 v1 v2 v3 v4 v5 a = μ a := by
  unfold sr2lakrftSt
  simp (disch := ram_ne) only [Function.update_of_ne]

theorem sr2lakrftSt_cells (μ : ℕ → ℤ) (SC : ℕ) (v0 v1 v2 v3 v4 v5 : ℤ) :
    sr2lakrftSt μ SC v0 v1 v2 v3 v4 v5 SC = v0 ∧ sr2lakrftSt μ SC v0 v1 v2 v3 v4 v5 (SC + 1) = v1 ∧
    sr2lakrftSt μ SC v0 v1 v2 v3 v4 v5 (SC + 2) = v2 ∧
    sr2lakrftSt μ SC v0 v1 v2 v3 v4 v5 (SC + 3) = v3 ∧
    sr2lakrftSt μ SC v0 v1 v2 v3 v4 v5 (SC + 4) = v4 ∧
    sr2lakrftSt μ SC v0 v1 v2 v3 v4 v5 (SC + 5) = v5 := by
  unfold sr2lakrftSt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (disch := ram_ne) only [Function.update_of_ne, Function.update_self]

/-- Time of part A. -/
def sr2lakrftAT (X : Sr2lakptExt) (Kn Kk R : ℕ) (lay : Sr2lakLay) (Rs : List Sr2IncRec)
    (numR nP numJ G Xb : ℕ) : ℕ :=
  sr2lakrftGT Kn Kk R lay + sr2lakptCTime X numR nP numJ lay + sr2lkrfcT numJ +
    sr2lakrftYT Rs numR nP numJ lay.t G Xb + 600

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- **Part A meets** its contract. -/
theorem sr2lakrftA_meets {lim : Limits} {P0 R : Program} {p d : ℕ} {x : Sr2lakrftAIx}
    {X : Sr2lakptExt} {T lay : Sr2lakLay} {M SM : ℕ} (hok : Sr2lagLayOK lay M)
    (φ : Sr2lakDig lay) (hT : Sr2lakptSameTy T lay)
    (hSM : ∀ j < lay.nTy, sr2lagNSeed (lay.tys j) + 2 ^ ((lay.tys j).ap + (lay.tys j).tp) ≤ SM)
    (hp : (P0 ++ R)[p]? = some (sr2lakrftABody x))
    (hGb : (P0 ++ R)[x.iG]? = some (sr2lakrftGBody x.gx))
    (hGP : Sr2lakrftGProg (P0 ++ R) x.gx SM T)
    (hcode : Sr2lakptCode (sr2lakptCCode X T) P0 x.b) (hPts : Sr2lakptCoreSpec X)
    (hcp : (P0 ++ R)[x.iCp]? = some sr2lkrfcBody)
    (hYb : (P0 ++ R)[x.iY]? = some (sr2lakrftYBody x.yx))
    (hYP : Sr2lakrftYProg (P0 ++ R) x.yx (sr2lakrfyRsA lay SM) (sr2lakrfyY0A lay SM)
      (sr2lakrfyK0A lay SM) (sr2lakrfyAbA lay SM))
    {numR numJ nP : ℕ} (π : Fin numJ → Fin nP) {μ : ℕ → ℤ} {POOL FR LAY SC DG DY Kn Kk Rr Xb V : ℕ}
    (hstd : Std lim) (hd : d + 14 < lim.depth)
    (hdig : Sr2lcDigitsAt μ FR (sr2lcDigits φ))
    (hlay : Seg μ LAY (sr2lakqLay lay))
    (hPOOL : ∀ j : Fin numJ, μ (POOL + j.val) = ((π j).val : ℤ))
    (hLS : LAY + (28 + 18 * lay.nB) ≤ SC) (hFS : FR + sr2lagND lay ≤ SC)
    (hPS : POOL + numJ ≤ SC) (hnB : 1 ≤ lay.nB)
    (hty : ∀ β < lay.nB, lay.blkTy β < lay.nTy) (hJT : lay.JT ≤ lay.dX + lay.SP)
    (hKn : ∀ j < lay.nTy, (lay.tys j).nO ≤ Kn)
    (hKk : ∀ j < lay.nTy, 2 ^ ((lay.tys j).ap + (lay.tys j).tp) ≤ Kk)
    (hrad : sr2lagRad lay ≤ Rr)
    (hDG : 40 ≤ DG) (hDG1 : 5 + sr2lnkrexDep (sr2lakrfgERC SM lay) ≤ DG)
    (hDG3 : 5 + sr2lnkrexDep sr2lakrfyEGrc ≤ DG)
    (hspG : sr2lakrftO SC lay + DG ≤ lim.space)
    (hnnB : lay.nB * (lay.nB + 1) ≤ lim.space)
    (hW1 : ((lim.space + (lay.nTy + 1) * SM + 2 * Rr : ℕ) : ℤ) ≤ lim.word)
    (hW2 : ((sr2lakrftGB lim.space (lay.nTy * SM + lay.nB + lay.t) : ℕ) : ℤ) ≤ lim.word)
    (hD0 : 5 + sr2lnkrexDep (sr2lakrfyE (sr2lakrfyRsA lay SM) (sr2lakrfyY0A lay SM)
      (sr2lakrfyK0A lay SM) (sr2lakrfyAbA lay SM) 0) ≤ DY)
    (hD1 : 5 + sr2lnkrexDep (sr2lakrfyE (sr2lakrfyRsA lay SM) (sr2lakrfyY0A lay SM)
      (sr2lakrfyK0A lay SM) (sr2lakrfyAbA lay SM) 1) ≤ DY)
    (hD2 : 5 + sr2lnkrexDep (sr2lakrfyE (sr2lakrfyRsA lay SM) (sr2lakrfyY0A lay SM)
      (sr2lakrfyK0A lay SM) (sr2lakrfyAbA lay SM) 2) ≤ DY)
    (hnP : numR * nP ≤ lim.space) (hnJ : numR * numJ ≤ lim.space)
    (htG : lay.t * (sr2lagGrp φ).length ≤ lim.space)
    (hV : (numR * nP ≤ V ∧ numR * numJ ≤ V ∧ lay.t * (sr2lagGrp φ).length ≤ V ∧
      lay.t * lay.nB * lay.nB ≤ V) ∧ (∀ g < (sr2lagGrp φ).length, sr2lakrfyGrc φ SM g ≤ V) ∧
      (∀ x < numR * nP * lay.nB, sr2lakrfyYbf lay φ nP x ≤ V) ∧
      (∀ x < numR * nP * lay.nB, sr2lakrfyKbf lay φ nP x ≤ V) ∧
      (∀ x ∈ sr2lakrfyAbA lay SM, x ≤ V) ∧ (sr2lakrfyAbA lay SM).length ≤ V ∧
      (∀ x ∈ sr2lakrfyY0A lay SM, x ≤ V) ∧ (sr2lakrfyY0A lay SM).length ≤ V ∧
      (∀ x ∈ sr2lakrfyK0A lay SM, x ≤ V) ∧ (sr2lakrfyK0A lay SM).length ≤ V)
    (hW : ((sr2lakrfyBw (sr2lakrfyRsA lay SM) lim.space V : ℕ) : ℤ) ≤ lim.word)
    (hXb : (∀ g < (sr2lagGrp φ).length, sr2lagKK φ g ≤ Xb) ∧ (sr2lakrfyAbA lay SM).length ≤ Xb ∧
      (sr2lakrfyY0A lay SM).length ≤ Xb ∧ (sr2lakrfyK0A lay SM).length ≤ Xb ∧
      (∀ x ∈ sr2lakrfyK0A lay SM, x ≤ Xb) ∧ (∀ x ∈ sr2lakrfyAbA lay SM, x ≤ Xb) ∧
      (∀ x < numR * nP * lay.nB, sr2lakrfyKbf lay φ nP x ≤ Xb))
    (hDK : ∀ k < 3, ∀ g < (sr2lagGrp φ).length,
      ((sr2lakrfyDv (sr2lakrfyRsA lay SM) (sr2lakrfyAbA lay SM) k (sr2lakrfyGrc φ SM g) ^
        sr2lagKK φ g : ℕ) : ℤ) ≤ lim.word)
    (hspY : sr2lakrftGD SC numR nP numJ (sr2lagGrp φ).length lay + DY ≤ lim.space)
    (hcells : sr2lakrftO SC lay + sr2lakptCCells X numR nP numJ lay ≤ lim.space)
    (hword : ((lim.space + sr2lakptCWord X numR nP numJ lay : ℕ) : ℤ) ≤ lim.word) :
    Meets lim (P0 ++ R) p d [(numR : ℤ), (nP : ℤ), (numJ : ℤ), (POOL : ℤ), (FR : ℤ), (LAY : ℤ),
        (lay.t : ℤ), (SC : ℤ)] μ (sr2lakrftAT X Kn Kk Rr lay (sr2lakrfyRsA lay SM) numR nP numJ
          (sr2lagGrp φ).length Xb)
      (fun res μ' => res = 0 ∧ Sr2lakrftMid μ' M SM φ numR π SC ∧ ∀ a < SC, μ' a = μ a) := by
  refine Meets.of_body hp ?_
  unfold sr2lakrftABody sr2lakrftAT
  have hsw := hstd.space_le
  have hseed := sr2lakrftG_seed hok φ hSM
  have hl0 := sr2lakrft_lay0 hlay
  have hlen := sr2lakrft_laylen lay
  have hFR := sr2lakrft_dig hdig
  have hO : SC + 25 + 15 + 6 * lay.nB + lay.t * lay.nB * lay.nB = sr2lakrftO SC lay := by
    unfold sr2lakrftO sr2lakrftGEnd; ring
  have hO' : SC + 25 ≤ sr2lakrftO SC lay := by omega
  have l8 : μ ((LAY : ℤ).toNat) = (lay.nB : ℤ) := by rw [Int.toNat_natCast]; exact hl0
  ram_light_begin
  ram_light_set (lay.nB : ℤ) using l8
  ram_light_set ((SC + 25 : ℕ) : ℤ)
  have hOz : ((SC + 25 : ℕ) : ℤ) + 15 + 6 * (lay.nB : ℤ) + (lay.t : ℤ) * (lay.nB : ℤ) * (lay.nB : ℤ) =
      ((sr2lakrftO SC lay : ℕ) : ℤ) := by
    unfold sr2lakrftO sr2lakrftGEnd; push_cast; ring
  have hOn : lay.t * lay.nB * lay.nB ≤ sr2lakrftO SC lay := by
    unfold sr2lakrftO sr2lakrftGEnd; omega
  have hOn1 : lay.t * lay.nB ≤ lay.t * lay.nB * lay.nB := Nat.le_mul_of_pos_right _ hnB
  have hz1 : (0 : ℤ) ≤ (lay.t : ℤ) * lay.nB ∧ (lay.t : ℤ) * lay.nB ≤ (sr2lakrftO SC lay : ℤ) :=
    ⟨by positivity, by exact_mod_cast hOn1.trans hOn⟩
  have hz2 : (0 : ℤ) ≤ (lay.t : ℤ) * lay.nB * lay.nB ∧
      (lay.t : ℤ) * lay.nB * lay.nB ≤ (sr2lakrftO SC lay : ℤ) :=
    ⟨by positivity, by exact_mod_cast hOn⟩
  ram_light_set ((sr2lakrftO SC lay : ℕ) : ℤ) using hOz
  have HG := (sr2lakrftG_meets (lim := lim) (d := d + 1) (μ := μ) (LAY := LAY) (FR := FR)
    (CTX := SC + 25) (PB := sr2lakrftO SC lay) (D := DG) (Kn := Kn) (Kk := Kk) (R := Rr)
    hGb hGP hok φ hT.1 hT.2 hSM hlay (by omega) hFR (by omega) hnB
    (by unfold sr2lakrftO; exact le_rfl) hKn hKk hrad hDG hDG1 hDG3 hspG hnnB hW1 hW2 (by omega))
  ram_light_call HG with r1 μ1 ⟨rfl, g1, k1⟩
  -- the point-data core
  have hdl : (sr2lcDigits φ).length = sr2lagND lay := by simp [sr2lcDigits]
  have hLO : LAY + (sr2lakqLay lay).length ≤ sr2lakrftO SC lay := by omega
  have hdig1 : Sr2lcDigitsAt μ1 FR (sr2lcDigits φ) := fun s hs => by
    rw [k1 (FR + s) (by omega) (Or.inl (by omega))]; exact hdig s hs
  have hlay1 : Seg μ1 LAY (sr2lakqLay lay) := fun i hi => by
    rw [k1 (LAY + i) (by omega) (Or.inl (by omega))]; exact hlay i hi
  have hpool1 : ∀ j : Fin numJ, μ1 (POOL + j.val) = ((π j).val : ℤ) := fun j => by
    rw [k1 (POOL + j.val) (by omega) (Or.inl (by omega))]; exact hPOOL j
  have HC := hPts T lay hT P0 x.b hcode R lim (d + 1) φ π numR μ1 POOL FR LAY
    (sr2lakrftO SC lay) hstd (by omega) hdig1 (by omega) hlay1 hLO hpool1 (by omega) hty hJT
    hcells hword
  ram_light_call HC using sr2lakptArgs with r2 μ2 ⟨rfl, pt2, k2⟩
  -- the POOL copy
  have hE2 : sr2lakptEnd2 (sr2lakrftO SC lay) numR nP numJ lay.nB lay.dX lay.dZ =
      sr2lakrftE2 SC numR nP numJ lay := rfl
  have hGDe : sr2lakrftTA SC numR nP numJ lay + 2 * (numR * nP * (lay.t * (sr2lagGrp φ).length)) +
      numR * numJ * (lay.t * (sr2lagGrp φ).length) = sr2lakrftGD SC numR nP numJ (sr2lagGrp φ).length lay :=
    rfl
  have hTAe : sr2lakrftE2 SC numR nP numJ lay + numJ = sr2lakrftTA SC numR nP numJ lay := rfl
  have hE2O : sr2lakrftO SC lay ≤ sr2lakrftE2 SC numR nP numJ lay := by
    unfold sr2lakrftE2 sr2lakptEnd2 sr2lakptEnd; omega
  have hCp := sr2lkrfc_meets (lim := lim) (P := P0 ++ R) (p := x.iCp) (d := d + 1) (μ := μ2)
    (n := numJ) (SRC := POOL) (DST := sr2lakrftE2 SC numR nP numJ lay) hcp (by omega) (by omega)
    hsw (by omega)
  ram_light_call hCp using hE2 with r3 μ3 ⟨c3, k3⟩
  -- the locals for stage Y
  have hGl := sr2lakrfg_run_G φ hseed
  have hGn : (sr2lagGrp φ).length ≤ lay.nB := by rw [← hGl]; exact sr2lakrfgr_G_le _ _
  have hTAz : ((sr2lakptEnd2 (sr2lakrftO SC lay) numR nP numJ lay.nB lay.dX lay.dZ : ℕ) : ℤ) +
      (numJ : ℤ) = ((sr2lakrftTA SC numR nP numJ lay : ℕ) : ℤ) := by
    unfold sr2lakrftTA sr2lakrftE2; push_cast; ring
  have e19 : ((sr2lakrftTA SC numR nP numJ lay : ℕ) : ℤ) +
      2 * ((numR : ℤ) * (nP : ℤ) * ((lay.t : ℤ) * (((sr2lagGrp φ).length : ℕ) : ℤ))) +
      (numR : ℤ) * (numJ : ℤ) * ((lay.t : ℤ) * (((sr2lagGrp φ).length : ℕ) : ℤ)) =
      ((sr2lakrftGD SC numR nP numJ (sr2lagGrp φ).length lay : ℕ) : ℤ) := by
    unfold sr2lakrftGD; push_cast; ring
  have e20 : ((sr2lakrftO SC lay : ℕ) : ℤ) + 3 + 2 * ((numR * nP : ℕ) : ℤ) +
      ((numR * numJ : ℕ) : ℤ) = ((sr2lakptYB (sr2lakrftO SC lay) numR nP numJ : ℕ) : ℤ) := by
    unfold sr2lakptYB; push_cast; ring
  have e21 : ((sr2lakptYB (sr2lakrftO SC lay) numR nP numJ : ℕ) : ℤ) +
      (numR : ℤ) * (nP : ℤ) * (lay.nB : ℤ) =
      ((sr2lakptKB (sr2lakrftO SC lay) numR nP numJ lay.nB : ℕ) : ℤ) := by
    unfold sr2lakptKB sr2lakptYB; push_cast; ring
  have hb1 : numR * nP * (lay.t * (sr2lagGrp φ).length) ≤
      sr2lakrftGD SC numR nP numJ (sr2lagGrp φ).length lay := by unfold sr2lakrftGD; omega
  have hb2 : numR * numJ * (lay.t * (sr2lagGrp φ).length) ≤
      sr2lakrftGD SC numR nP numJ (sr2lagGrp φ).length lay := by unfold sr2lakrftGD; omega
  have hb3 : numR * nP * lay.nB ≤ sr2lakrftE2 SC numR nP numJ lay := by
    unfold sr2lakrftE2 sr2lakptEnd2 sr2lakptEnd; omega
  have hb4 : sr2lakrftTA SC numR nP numJ lay ≤ sr2lakrftGD SC numR nP numJ (sr2lagGrp φ).length lay := by
    unfold sr2lakrftGD; omega
  have hb5 : sr2lakrftE2 SC numR nP numJ lay ≤ sr2lakrftTA SC numR nP numJ lay := by
    unfold sr2lakrftTA; omega
  have hb6 : sr2lakrftO SC lay + 3 + 2 * (numR * nP) + numR * numJ ≤ sr2lakrftE2 SC numR nP numJ lay := by
    unfold sr2lakrftE2 sr2lakptEnd2 sr2lakptEnd; omega
  have z1 : (0 : ℤ) ≤ (numR : ℤ) * (nP : ℤ) * ((lay.t : ℤ) * (((sr2lagGrp φ).length : ℕ) : ℤ)) ∧
      (numR : ℤ) * (nP : ℤ) * ((lay.t : ℤ) * (((sr2lagGrp φ).length : ℕ) : ℤ)) ≤
        ((sr2lakrftGD SC numR nP numJ (sr2lagGrp φ).length lay : ℕ) : ℤ) :=
    ⟨by positivity, by exact_mod_cast hb1⟩
  have z2 : (0 : ℤ) ≤ (numR : ℤ) * (numJ : ℤ) * ((lay.t : ℤ) * (((sr2lagGrp φ).length : ℕ) : ℤ)) ∧
      (numR : ℤ) * (numJ : ℤ) * ((lay.t : ℤ) * (((sr2lagGrp φ).length : ℕ) : ℤ)) ≤
        ((sr2lakrftGD SC numR nP numJ (sr2lagGrp φ).length lay : ℕ) : ℤ) :=
    ⟨by positivity, by exact_mod_cast hb2⟩
  have hb7 : sr2lakptKB (sr2lakrftO SC lay) numR nP numJ lay.nB ≤
      sr2lakrftGD SC numR nP numJ (sr2lagGrp φ).length lay := by
    unfold sr2lakptKB sr2lakrftGD sr2lakrftTA sr2lakrftE2 sr2lakptEnd2 sr2lakptEnd; omega
  have hb8 : sr2lakptYB (sr2lakrftO SC lay) numR nP numJ ≤
      sr2lakrftGD SC numR nP numJ (sr2lagGrp φ).length lay := by
    unfold sr2lakptYB sr2lakrftGD sr2lakrftTA sr2lakrftE2 sr2lakptEnd2 sr2lakptEnd; omega
  have z3 : (0 : ℤ) ≤ (numR : ℤ) * (nP : ℤ) * (lay.nB : ℤ) ∧
      (numR : ℤ) * (nP : ℤ) * (lay.nB : ℤ) ≤
        ((sr2lakrftGD SC numR nP numJ (sr2lagGrp φ).length lay : ℕ) : ℤ) :=
    ⟨by positivity, by exact_mod_cast hb3.trans (hb5.trans hb4)⟩
  ram_light_set ((sr2lakrftTA SC numR nP numJ lay : ℕ) : ℤ) using sr2lakrftTA, sr2lakrftE2
  ram_light_set ((numR : ℤ) * (nP : ℤ))
  ram_light_set ((numR : ℤ) * (numJ : ℤ))
  ram_light_set ((lay.t : ℤ) * (((sr2lagGrp φ).length : ℕ) : ℤ))
  ram_light_set ((numR : ℤ) * (nP : ℤ) * ((lay.t : ℤ) * (((sr2lagGrp φ).length : ℕ) : ℤ)))
  ram_light_set ((numR : ℤ) * (numJ : ℤ) * ((lay.t : ℤ) * (((sr2lagGrp φ).length : ℕ) : ℤ)))
  ram_light_set ((sr2lakrftGD SC numR nP numJ (sr2lagGrp φ).length lay : ℕ) : ℤ) using e19
  ram_light_set ((sr2lakptYB (sr2lakrftO SC lay) numR nP numJ : ℕ) : ℤ) using e20
  ram_light_set ((sr2lakptKB (sr2lakrftO SC lay) numR nP numJ lay.nB : ℕ) : ℤ) using e21
  ram_light_set ((SC + 6 : ℕ) : ℤ)
  ram_light_set ((sr2lakrftGRC (SC + 25) lay.nB : ℕ) : ℤ) using sr2lakrftGRC
  ram_light_set ((sr2lakrftGKK (SC + 25) lay.nB : ℕ) : ℤ) using sr2lakrftGKK
  ram_light_set ((sr2lakrftGSL (SC + 25) lay.nB : ℕ) : ℤ) using sr2lakrftGSL
  -- stage Y
  have hOE : sr2lakrftGEnd (SC + 25) lay.nB lay.t = sr2lakrftO SC lay := rfl
  have g2 : Sr2lakrftGOut μ2 (SC + 25) φ SM :=
    sr2lakrft_gout_keep g1 hGn (fun a _ h2 => k2 a (by omega))
  have g3 : Sr2lakrftGOut μ3 (SC + 25) φ SM :=
    sr2lakrft_gout_keep g2 hGn (fun a _ h2 => k3 a (Or.inl (by omega)))
  have pt3 : Sr2lakptAt μ3 (sr2lakrftO SC lay) lay φ numR π :=
    sr2lakrft_at_keep pt2 (fun a _ h2 => k3 a (Or.inl h2))
  have hPO3 : ∀ j : Fin numJ, μ3 (sr2lakrftE2 SC numR nP numJ lay + j.val) = ((π j).val : ℤ) :=
    fun j => by
      rw [c3 j.val j.isLt, k2 (POOL + j.val) (by omega), k1 (POOL + j.val) (by omega)
        (Or.inl (by omega))]
      exact hPOOL j
  have HY := sr2lakrftYa_meets (lim := lim) (P := P0 ++ R) (p := x.iY) (d := d + 1) (D := DY)
    (x := x.yx) hok φ hseed hYb hYP hD0 hD1 hD2 (μ := μ3) π (DCX := SC + 6) (CTX := SC + 25)
    (O := sr2lakrftO SC lay) (POOLp := sr2lakrftE2 SC numR nP numJ lay)
    (TA := sr2lakrftTA SC numR nP numJ lay)
    (PB := sr2lakrftGD SC numR nP numJ (sr2lagGrp φ).length lay) (V := V) (X := Xb)
    g3 pt3 hPO3 (by omega) (by omega)
    (by unfold sr2lakrftE2 sr2lakptEnd2; omega)
    (by unfold sr2lakrftTA; omega) (by unfold sr2lakrftGD; omega) hspY hsw (by omega) hnB hnP hnJ
    htG hV hW hXb hDK
  ram_light_call HY using hE2 with r4 μ4 ⟨rfl, ya, yc, yu, k4⟩
  have hTAge : SC + 25 ≤ sr2lakrftTA SC numR nP numJ lay := by
    unfold sr2lakrftTA; omega
  ram_light_store SC (((sr2lagGrp φ).length : ℕ) : ℤ)
  ram_light_store (SC + 1) ((sr2lakrftO SC lay : ℕ) : ℤ)
  ram_light_store (SC + 2) ((sr2lakrftTA SC numR nP numJ lay : ℕ) : ℤ)
  ram_light_store (SC + 3) ((sr2lakrftGD SC numR nP numJ (sr2lagGrp φ).length lay : ℕ) : ℤ)
  ram_light_store (SC + 4) ((sr2lakrftGRC (SC + 25) lay.nB : ℕ) : ℤ)
  ram_light_store (SC + 5) ((sr2lakrftGKK (SC + 25) lay.nB : ℕ) : ℤ)
  ram_light_set 0
  obtain ⟨c0, c1, c2, c3', c4, c5⟩ := sr2lakrftSt_cells μ4 SC (((sr2lagGrp φ).length : ℕ) : ℤ)
    ((sr2lakrftO SC lay : ℕ) : ℤ) ((sr2lakrftTA SC numR nP numJ lay : ℕ) : ℤ)
    ((sr2lakrftGD SC numR nP numJ (sr2lagGrp φ).length lay : ℕ) : ℤ)
    ((sr2lakrftGRC (SC + 25) lay.nB : ℕ) : ℤ) ((sr2lakrftGKK (SC + 25) lay.nB : ℕ) : ℤ)
  have g4 : Sr2lakrftGOut μ4 (SC + 25) φ SM :=
    sr2lakrft_gout_keep g3 hGn (fun a _ h2 => k4 a (by omega) (Or.inr ⟨by omega, by omega⟩))
  have pt4 : Sr2lakptAt μ4 (sr2lakrftO SC lay) lay φ numR π :=
    sr2lakrft_at_keep pt3 (fun a h1 h2 => k4 a (by omega) (Or.inr ⟨by omega, by omega⟩))
  show _ ∧ Sr2lakrftMid (sr2lakrftSt μ4 SC (((sr2lagGrp φ).length : ℕ) : ℤ)
    ((sr2lakrftO SC lay : ℕ) : ℤ) ((sr2lakrftTA SC numR nP numJ lay : ℕ) : ℤ)
    ((sr2lakrftGD SC numR nP numJ (sr2lagGrp φ).length lay : ℕ) : ℤ)
    ((sr2lakrftGRC (SC + 25) lay.nB : ℕ) : ℤ) ((sr2lakrftGKK (SC + 25) lay.nB : ℕ) : ℤ))
    M SM φ numR π SC ∧ _
  refine ⟨rfl, ⟨c0, c1, c2, c3', c4, c5, ?_, ?_, fun v a c hc => ?_, fun v a c hc => ?_,
    fun v j c hc => ?_⟩, fun a ha => ?_⟩
  · exact sr2lakrft_gout_keep g4 hGn (fun a h1 _ => sr2lakrftSt_hi (by omega))
  · exact sr2lakrft_at_keep pt4 (fun a h1 _ => sr2lakrftSt_hi (by omega))
  · rw [sr2lakrftSt_hi (by omega)]; exact ya v a c hc
  · rw [sr2lakrftSt_hi (by omega)]; exact yc v a c hc
  · rw [sr2lakrftSt_hi (by omega)]; exact yu v j c hc
  · have hlow : μ4 a = μ a := by
      rw [k4 a (by omega) (Or.inl (by omega)), k3 a (Or.inl (by omega)),
        k2 a (by omega), k1 a (by omega) (Or.inl (by omega))]
    exact (sr2lakrftSt_lo ha).trans hlow
  ram_time? []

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
# W16(a) affine kind RAM, wFrame item (d): the group dimension table `GD` (`ModSr2LayAffineKindRamFrPhG`)

Prefix `sr2lakrfh`. Generic in the entry `ent`. The six per-group dimension lists
`sr2lakrfhDimL ent X` (`X = 0..5`: `BC, AB, AC, ACU, ABU, CU` of every factor's copies), with
`incMixDims` their products (`sr2lakrfh_mix`) and rows `3, 4, 5` the group radices
`sr2lnkfA/B/C ent` (`sr2lakrfh_dimL_A/B/C`).

The FrX fill `sr2lakrfhEGd TD NC` (env `[n, OUT, PB, PCX, i]`, `n = 6G`) writes
`GD[X·G + g] = TD[X·NC + GRC[g]] ^ KK[g]` (`sr2lakrfh_gd_meets`), which is
`(sr2lakrfhDimL ent X).getD g 1` under `hTD`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset Sr2lnkrexE

/-! ## 1. The six dimension lists -/

/-- Component `X` of share dimensions (`0 BC, 1 AB, 2 AC, 3 ACU, 4 ABU, 5 CU`). -/
def sr2lakrfhX : ℕ → ShareDims → ℕ
  | 0, d => d.BC
  | 1, d => d.AB
  | 2, d => d.AC
  | 3, d => d.ACU
  | 4, d => d.ABU
  | _, d => d.CU

/-- Component `X` of every factor (all its copies) of the entry. -/
def sr2lakrfhDimL (ent : List IncFactor × ℕ) (X : ℕ) : List ℕ :=
  ent.1.map fun f => sr2lakrfhX X (incDimsPow (f.dims1 ent.2) f.mult)

theorem sr2lakrfh_X_mul (X : ℕ) (d e : ShareDims) :
    sr2lakrfhX X (incDimsMul d e) = sr2lakrfhX X d * sr2lakrfhX X e := by
  rcases X with _ | _ | _ | _ | _ | _ | X <;> rfl

theorem sr2lakrfh_X_one (X : ℕ) : sr2lakrfhX X ⟨1, 1, 1, 1, 1, 1⟩ = 1 := by
  rcases X with _ | _ | _ | _ | _ | _ | X <;> rfl

theorem sr2lakrfh_mix_aux (M X : ℕ) : ∀ fs : List IncFactor,
    sr2lakrfhX X (incMixDims fs M) =
      (fs.map fun f => sr2lakrfhX X (incDimsPow (f.dims1 M) f.mult)).prod
  | [] => sr2lakrfh_X_one X
  | f :: fs => by
      rw [List.map_cons, List.prod_cons, ← sr2lakrfh_mix_aux M X fs]
      exact sr2lakrfh_X_mul X _ _

/-- **The dimensions of the entry are the products of the lists.** -/
theorem sr2lakrfh_mix (ent : List IncFactor × ℕ) (X : ℕ) :
    sr2lakrfhX X (incMixDims ent.1 ent.2) = (sr2lakrfhDimL ent X).prod :=
  sr2lakrfh_mix_aux ent.2 X ent.1

theorem sr2lakrfh_dimL_len (ent : List IncFactor × ℕ) (X : ℕ) :
    (sr2lakrfhDimL ent X).length = (sr2lnkfUs ent).length := by
  simp [sr2lakrfhDimL, sr2lnkfUs, incMixUs]

theorem sr2lakrfh_dimL_A (ent : List IncFactor × ℕ) : sr2lakrfhDimL ent 3 = sr2lnkfA ent := by
  simp [sr2lakrfhDimL, sr2lnkfA, sr2lnkfUs, incMixUs, sr2lakrfhX]

theorem sr2lakrfh_dimL_B (ent : List IncFactor × ℕ) : sr2lakrfhDimL ent 4 = sr2lnkfB ent := by
  simp [sr2lakrfhDimL, sr2lnkfB, sr2lnkfUs, incMixUs, sr2lakrfhX]

theorem sr2lakrfh_dimL_C (ent : List IncFactor × ℕ) : sr2lakrfhDimL ent 5 = sr2lnkfC ent := by
  simp [sr2lakrfhDimL, sr2lnkfC, sr2lnkfUs, incMixUs, sr2lakrfhX]

/-- A list product as a range product of `getD`. -/
theorem sr2lakrfh_prod_getD : ∀ l : List ℕ, l.prod = ∏ g ∈ range l.length, l.getD g 1
  | [] => by simp
  | x :: l => by
      rw [List.prod_cons, List.length_cons, prod_range_succ', sr2lakrfh_prod_getD l]
      simp [mul_comm]

/-! ## 2. The context record -/


/-- The record facts at `PCX` (memory `ν`). -/
structure Sr2lakrfhCtx (ν : ℕ → ℤ) (PCX G GRCp KKp GDp t nO nR nM : ℕ) : Prop where
  g : ν (PCX + 0) = (G : ℤ)
  grc : ν (PCX + 1) = (GRCp : ℤ)
  kk : ν (PCX + 2) = (KKp : ℤ)
  gd : ν (PCX + 3) = (GDp : ℤ)
  t : ν (PCX + 4) = (t : ℤ)
  nO : ν (PCX + 5) = (nO : ℤ)
  nR : ν (PCX + 6) = (nR : ℤ)
  nM : ν (PCX + 7) = (nM : ℤ)

/-! ## 3. The `GD` expression -/

/-- `GD[i]`, `i = X·G + g` (levels: `G 5, GRC 6, KK 7, X 8, g 9, rc 10, kk 11, base 12`, loop
`13`). -/
def sr2lakrfhEGd (TD : List ℕ) (NC : ℕ) : Sr2lnkrexE :=
  lett (sr2lakrfgP 0) <| lett (sr2lakrfgP 1) <| lett (sr2lakrfgP 2) <|
  lett (div (v 4) (v 5)) <| lett (sub (v 4) (mul (v 8) (v 5))) <|
  lett (sr2lakrfgRd 6 9) <| lett (sr2lakrfgRd 7 9) <|
  lett (tab TD (add (mul (v 8) (c NC)) (v 10))) <|
  red .prod (v 11) (c 1) (v 12)

/-- Time of one `GD` entry. -/
def sr2lakrfhGdT (lTD K : ℕ) : ℕ := 1500 + 15 * lTD + 65 * K

theorem sr2lakrfh_pow_le {b j k : ℕ} (hj : j ≤ k) : b ^ j ≤ max 1 (b ^ k) := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp
    · rw [zero_pow hj0.ne']; exact Nat.zero_le _
  · exact (Nat.pow_le_pow_right hb hj).trans (le_max_right _ _)

section G

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxHeartbeats 4000000 in
/-- **The value of a `GD` entry.** -/
theorem sr2lakrfh_eGd (TD : List ℕ) (NC : ℕ) {n OUT PCX GRCp KKp G X g Y B K : ℕ}
    {grc kk : ℕ → ℕ}
    (hPS : PB ≤ S) (hBW : (B : ℤ) ≤ W) (hB : S + 7 * Y + 2 ≤ B)
    (hC0 : ν (PCX + 0) = (G : ℤ)) (hC1 : ν (PCX + 1) = (GRCp : ℤ))
    (hC2 : ν (PCX + 2) = (KKp : ℤ)) (hCP : PCX + 8 ≤ PB)
    (hGR : ν (GRCp + g) = (grc g : ℤ)) (hKK : ν (KKp + g) = (kk g : ℤ))
    (hGP : GRCp + G ≤ PB) (hKP : KKp + G ≤ PB)
    (hX : X < 6) (hg : g < G) (hXG : X * G + g ≤ S) (hGY : G ≤ Y)
    (hrc : grc g ≤ Y) (hkk : kk g ≤ K) (hKY : K ≤ Y) (hNC : NC ≤ Y)
    (hTD : ∀ x ∈ TD, x ≤ Y) (hTDl : TD.length ≤ Y)
    (hval : TD.getD (X * NC + grc g) 0 ^ kk g ≤ Y) :
    Sr2lnkrexG W S PB D ν (sr2lakrfhEGd TD NC) [n, OUT, PB, PCX, X * G + g]
      (TD.getD (X * NC + grc g) 0 ^ kk g) (sr2lakrfhGdT TD.length K) := by
  have hWn : ∀ x : ℕ, x ≤ B → (x : ℤ) ≤ W := fun x hx => le_trans (by exact_mod_cast hx) hBW
  have hGS : G ≤ S := by nlinarith
  have hgS : g ≤ S := by omega
  have G1 := sr2lakrfg_gp (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    [n, OUT, PB, PCX, X * G + g] 0 G (CTX := PCX) (B := B) (by simp) (by simp)
    (by omega) hPS hC0 (by omega) hBW
  have G2 := sr2lakrfg_gp (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    [n, OUT, PB, PCX, X * G + g, G] 1 GRCp (CTX := PCX) (B := B) (by simp) (by simp)
    (by omega) hPS hC1 (by omega) hBW
  have G3 := sr2lakrfg_gp (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    [n, OUT, PB, PCX, X * G + g, G, GRCp] 2 KKp (CTX := PCX) (B := B) (by simp) (by simp)
    (by omega) hPS hC2 (by omega) hBW
  set e3 := [n, OUT, PB, PCX, X * G + g, G, GRCp, KKp] with he3
  have hXd : (X * G + g) / G = X := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hg, zero_add]
  have G4 : Sr2lnkrexG W S PB D ν (div (v 4) (v 5)) e3 X (15 + 15 + 25 + 185) := by
    have h := Sr2lnkrexG.div (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
      (sr2lakrfg_gv e3 4 (X * G + g) (by simp [he3]) (by simp [he3]) (by omega) hBW)
      (sr2lakrfg_gv e3 5 G (by simp [he3]) (by simp [he3]) (by omega) hBW) (by omega)
      (hWn _ (by omega))
    rw [hXd] at h
    refine h.mono ?_
    unfold srDivNatSteps; rw [hXd]; omega
  set e4 := e3 ++ [X] with he4
  have G5 : Sr2lnkrexG W S PB D ν (sub (v 4) (mul (v 8) (v 5))) e4 g (15 + 50 + 27) := by
    have hm := Sr2lnkrexG.mul (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
      (sr2lakrfg_gv e4 8 X (by simp [he4, he3]) (by simp [he4, he3]) (by omega) hBW)
      (sr2lakrfg_gv e4 5 G (by simp [he4, he3]) (by simp [he4, he3]) (by omega) hBW)
      (hWn _ (by omega))
    have h := Sr2lnkrexG.sub
      (sr2lakrfg_gv e4 4 (X * G + g) (by simp [he4, he3]) (by simp [he4, he3]) (by omega) hBW) hm
    rw [show X * G + g - X * G = g by omega] at h
    exact h
  set e5 := e4 ++ [g] with he5
  have G6 := sr2lakrfg_grd (W := W) (S := S) (PB := PB) (D := D) (ν := ν) e5 6 9 GRCp g (grc g)
    (B := B) (by simp [he5, he4, he3]) (by simp [he5, he4, he3]) (by simp [he5, he4, he3])
    (by simp [he5, he4, he3]) (by omega) hPS hGR (by omega) hBW
  set e6 := e5 ++ [grc g] with he6
  have G7 := sr2lakrfg_grd (W := W) (S := S) (PB := PB) (D := D) (ν := ν) e6 7 9 KKp g (kk g)
    (B := B) (by simp [he6, he5, he4, he3]) (by simp [he6, he5, he4, he3])
    (by simp [he6, he5, he4, he3]) (by simp [he6, he5, he4, he3]) (by omega) hPS hKK
    (by omega) hBW
  set e7 := e6 ++ [kk g] with he7
  have hXNC : X * NC ≤ 5 * Y := by
    have := Nat.mul_le_mul (show X ≤ 5 by omega) hNC; omega
  have G8 : Sr2lnkrexG W S PB D ν (tab TD (add (mul (v 8) (c NC)) (v 10))) e7
      (TD.getD (X * NC + grc g) 0) (15 + 10 + 20 + 15 + 20 + 15 * (TD.length + 1)) := by
    have hm := Sr2lnkrexG.mul (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
      (sr2lakrfg_gv e7 8 X (by simp [he7, he6, he5, he4, he3])
        (by simp [he7, he6, he5, he4, he3]) (by omega) hBW)
      (Sr2lnkrexG.c (hWn NC (by omega))) (hWn _ (by omega))
    have ha := Sr2lnkrexG.add hm
      (sr2lakrfg_gv e7 10 (grc g) (by simp [he7, he6, he5, he4, he3])
        (by simp [he7, he6, he5, he4, he3]) (by omega) hBW) (hWn _ (by omega))
    exact Sr2lnkrexG.tab ha (fun x hx => hWn x (by have := hTD x hx; omega))
      (hWn _ (by omega))
  set e8 := e7 ++ [TD.getD (X * NC + grc g) 0] with he8
  set b := TD.getD (X * NC + grc g) 0 with hb
  have hbY : b ≤ Y := by
    by_cases h : X * NC + grc g < TD.length
    · rw [hb, List.getD_eq_getElem _ _ h]; exact hTD _ (List.getElem_mem _)
    · rw [hb, List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _
  have G9 := Sr2lnkrexG.prod (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (fun _ => b)
    (sr2lakrfg_gv e8 11 (kk g) (by simp [he8, he7, he6, he5, he4, he3])
      (by simp [he8, he7, he6, he5, he4, he3]) (by omega) hBW)
    (by have := hWn (kk g + 1) (by omega); push_cast at this; exact this)
    (fun j _ => sr2lakrfg_gv (e8 ++ [j]) 12 b (by simp [he8, he7, he6, he5, he4, he3])
      (by simp [he8, he7, he6, he5, he4, he3]) (by omega) hBW)
    (fun j hj => by
      rw [prod_const, card_range]
      have h1 := sr2lakrfh_pow_le (b := b) hj
      have h2 : max 1 (b ^ kk g) ≤ Y + 1 := max_le (by omega) (by omega)
      exact hWn _ (by omega))
  rw [prod_const, card_range] at G9
  have H := Sr2lnkrexG.lett G1 (Sr2lnkrexG.lett G2 (Sr2lnkrexG.lett G3 (Sr2lnkrexG.lett G4
    (Sr2lnkrexG.lett G5 (Sr2lnkrexG.lett G6 (Sr2lnkrexG.lett G7 (Sr2lnkrexG.lett G8 G9)))))))
  refine H.mono ?_
  unfold sr2lakrfhGdT
  have : kk g * (15 + 50) ≤ 65 * K := by nlinarith
  omega

end G

theorem sr2lakrfh_divmod {G X g : ℕ} (hg : g < G) : (X * G + g) / G = X ∧ (X * G + g) % G = g := by
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hg, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hg]

set_option maxHeartbeats 4000000 in
/-- **The `GD` fill**: `GD[X·G + g] = (sr2lakrfhDimL ent X).getD g 1` for `X < 6`, `g < G`
(rows `3, 4, 5` are `sr2lnkfA/B/C ent`, see `sr2lakrfh_dimL_A/B/C`). The inputs (`PCX`, `GRC`,
`KK`) lie below `GD`. -/
theorem sr2lakrfh_gd_meets {lim : Limits} {P : Program} {p iE iDiv iPow iLog d D : ℕ}
    (TD : List ℕ) (NC : ℕ) (hp : P[p]? = some (sr2lakrfxBody iE))
    (hE : P[iE]? = some (sr2lnkrexBody 5 2 iDiv iPow iLog (sr2lakrfhEGd TD NC)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) (hD : 5 + sr2lnkrexDep (sr2lakrfhEGd TD NC) ≤ D)
    {μ : ℕ → ℤ} {ent : List IncFactor × ℕ} {G GDp PB PCX GRCp KKp Y K : ℕ} {grc kk : ℕ → ℕ}
    (hG : (sr2lnkfUs ent).length = G)
    (hC0 : μ (PCX + 0) = (G : ℤ)) (hC1 : μ (PCX + 1) = (GRCp : ℤ))
    (hC2 : μ (PCX + 2) = (KKp : ℤ))
    (hGR : ∀ g < G, μ (GRCp + g) = (grc g : ℤ)) (hKK : ∀ g < G, μ (KKp + g) = (kk g : ℤ))
    (hl1 : PCX + 8 ≤ GDp) (hl2 : GRCp + G ≤ GDp) (hl3 : KKp + G ≤ GDp)
    (hl4 : GDp + 6 * G ≤ PB) (hsp : PB + D ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 1 < lim.depth)
    (hW : ((lim.space + 7 * Y + 2 : ℕ) : ℤ) ≤ lim.word)
    (hGY : G ≤ Y) (hrc : ∀ g < G, grc g ≤ Y) (hkk : ∀ g < G, kk g ≤ K) (hKY : K ≤ Y) (hNC : NC ≤ Y)
    (hTDb : ∀ x ∈ TD, x ≤ Y) (hTDl : TD.length ≤ Y)
    (hTD : ∀ g < G, ∀ X < 6, TD.getD (X * NC + grc g) 0 ^ kk g = (sr2lakrfhDimL ent X).getD g 1)
    (hDY : ∀ g < G, ∀ X < 6, (sr2lakrfhDimL ent X).getD g 1 ≤ Y) :
    Meets lim P p d [((6 * G : ℕ) : ℤ), (GDp : ℤ), (PB : ℤ), (PCX : ℤ)] μ
      (sr2lakrfxT (6 * G) (sr2lakrfhGdT TD.length K))
      (fun _ μ' => (∀ X < 6, ∀ g < G,
          μ' (GDp + X * G + g) = ((sr2lakrfhDimL ent X).getD g 1 : ℤ)) ∧
        ∀ a < PB, (a < GDp ∨ GDp + 6 * G ≤ a) → μ' a = μ a) := by
  have hGp : ∀ i < 6 * G, i / G < 6 ∧ i % G < G ∧ (i / G) * G + i % G = i := by
    intro i hi
    have hG0 : 0 < G := by omega
    refine ⟨by rw [Nat.div_lt_iff_lt_mul hG0]; omega, Nat.mod_lt _ hG0, ?_⟩
    rw [Nat.mul_comm]; exact Nat.div_add_mod i G
  have H := sr2lakrfx_meets (f := fun i => (sr2lakrfhDimL ent (i / G)).getD (i % G) 1)
    (CTX := PCX) hp hE hdiv hpow hlog (by omega) hD hsp hsw (by omega) hd
    (fun i hi ν hag => by
      obtain ⟨h1, h2, h3⟩ := hGp i hi
      have hR : ∀ a, a < GDp → ν a = μ a := fun a ha => hag a (by omega) (Or.inl ha)
      have e := sr2lakrfh_eGd (W := lim.word) (S := lim.space) (PB := PB) (D := D) (ν := ν)
        TD NC (n := 6 * G) (OUT := GDp) (PCX := PCX) (GRCp := GRCp) (KKp := KKp) (G := G)
        (X := i / G) (g := i % G) (Y := Y) (B := lim.space + 7 * Y + 2) (K := K)
        (grc := grc) (kk := kk) (by omega) hW (le_refl _)
        (by rw [hR _ (by omega)]; exact hC0) (by rw [hR _ (by omega)]; exact hC1)
        (by rw [hR _ (by omega)]; exact hC2) (by omega)
        (by rw [hR _ (by omega)]; exact hGR _ h2) (by rw [hR _ (by omega)]; exact hKK _ h2)
        (by omega) (by omega) h1 h2 (by omega) hGY (hrc _ h2) (hkk _ h2) hKY hNC hTDb hTDl
        (by rw [hTD _ h2 _ h1]; exact hDY _ h2 _ h1)
      rw [hTD _ h2 _ h1, h3] at e
      exact e)
  refine H.mono le_rfl fun _ μ' h => ⟨fun X hX g hg => ?_, h.2⟩
  obtain ⟨e1, e2⟩ := sr2lakrfh_divmod (X := X) hg
  have := h.1 (X * G + g) (by nlinarith)
  rw [e1, e2, ← Nat.add_assoc] at this
  exact this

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
# W16(a) affine kind RAM, wFrame item (d): loop helpers for the `Φ` expression (`ModSr2LayAffineKindRamFrPhE`)

Prefix `sr2lakrfh`. Calculus lemmas used by the `Φ` expression (FrPhC, FrPhT):
* `sr2lakrfh_powv`: `red prod (v lm) (c 1) (v lb)` is `b ^ m`;
* `sr2lakrfh_rowp`: the product of a memory row `GD[X·G + g']` over `g' < G` is the list product;
* `sr2lakrfh_rows`: the suffix product over `g' ∈ (g, G)` is `(l.drop (g+1)).prod`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-! ## 1. Products -/

theorem sr2lakrfh_prod_mono (f : ℕ → ℕ) {m : ℕ} (hf : ∀ i < m, 1 ≤ f i) :
    ∀ {j : ℕ}, j ≤ m → ∏ i ∈ range j, f i ≤ ∏ i ∈ range m, f i := by
  induction m with
  | zero => intro j hj; rw [Nat.le_zero.1 hj]
  | succ m ih =>
    intro j hj
    rcases Nat.lt_or_ge j (m + 1) with h | h
    · refine (ih (fun i hi => hf i (by omega)) (by omega)).trans ?_
      rw [prod_range_succ]; exact Nat.le_mul_of_pos_right _ (hf m (by omega))
    · rw [show j = m + 1 by omega]


theorem sr2lakrfh_drop_prod (l : List ℕ) (k : ℕ) :
    (l.drop k).prod = ∏ i ∈ range (l.length - k), l.getD (k + i) 1 := by
  rw [sr2lakrfh_prod_getD, List.length_drop]
  refine prod_congr rfl fun i _ => ?_
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem sr2lakrfh_list_pos : ∀ l : List ℕ, (∀ x ∈ l, 1 ≤ x) → 1 ≤ l.prod
  | [], _ => by simp
  | y :: ys, h => by
      rw [List.prod_cons]
      have h1 := h y (by simp)
      have h2 := sr2lakrfh_list_pos ys (fun x hx => h x (by simp [hx]))
      nlinarith

theorem sr2lakrfh_drop_le (l : List ℕ) (k : ℕ) (hl : ∀ x ∈ l, 1 ≤ x) :
    (l.drop k).prod ≤ l.prod := by
  conv_rhs => rw [← List.take_append_drop k l]
  rw [List.prod_append]
  have : 1 ≤ (l.take k).prod :=
    sr2lakrfh_list_pos _ fun x hx => hl x (List.mem_of_mem_take hx)
  exact Nat.le_mul_of_pos_left _ this

theorem sr2lakrfh_getD_pos {l : List ℕ} (hl : ∀ x ∈ l, 1 ≤ x) (i : ℕ) : 1 ≤ l.getD i 1 := by
  by_cases h : i < l.length
  · rw [List.getD_eq_getElem _ _ h]; exact hl _ (List.getElem_mem _)
  · rw [List.getD_eq_default _ _ (by omega)]

/-! ## 2. Calculus helpers -/

section G

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

/-- **A power by a product loop.** -/
theorem sr2lakrfh_powv {env : List ℕ} {lm lb m b Bd : ℕ} (hlm : lm < env.length)
    (hm : env.getD lm 0 = m) (hlb : lb < env.length) (hb : env.getD lb 0 = b) (hb1 : 1 ≤ b)
    (hBd : b ^ m ≤ Bd) (hmB : m + 1 ≤ Bd) (hW : (Bd : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (red .prod (v lm) (c 1) (v lb)) env (b ^ m) (55 + m * 65) := by
  have hWn : ∀ x : ℕ, x ≤ Bd → (x : ℤ) ≤ W := fun x hx => le_trans (by exact_mod_cast hx) hW
  have h := Sr2lnkrexG.prod (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (fun _ => b)
    (Sr2lnkrexG.vat hlm hm (hWn m (by omega)))
    (by have := hWn (m + 1) hmB; push_cast at this; exact this)
    (fun j _ => Sr2lnkrexG.vat (k := lb) (by simp; omega) (by rw [List.getD_append _ _ _ _ hlb]; exact hb)
      (hWn b (by
        rcases Nat.eq_zero_or_pos m with h0 | h0
        · omega
        · exact le_trans (Nat.le_self_pow h0.ne' b) hBd)))
    (fun j hj => by
      rw [prod_const, card_range]
      exact hWn _ ((Nat.pow_le_pow_right hb1 hj).trans hBd))
  rw [prod_const, card_range] at h
  refine h.mono ?_
  omega

end G

/-- `∏_{g' < G} GD[X·G + g']` (levels `G lG`, `GD lGD`, loop `ℓ`). -/
def sr2lakrfhERowP (X lG lGD ℓ : ℕ) : Sr2lnkrexE :=
  red .prod (v lG) (c 1) (ld (add (v lGD) (add (mul (c X) (v lG)) (v ℓ))))

/-- `∏_{g < g' < G} GD[X·G + g']` (levels `G lG`, `g lg`, `GD lGD`, loop `ℓ`). -/
def sr2lakrfhERowS (X lG lg lGD ℓ : ℕ) : Sr2lnkrexE :=
  red .prod (sub (sub (v lG) (v lg)) (c 1)) (c 1)
    (ld (add (v lGD) (add (mul (c X) (v lG)) (add (add (v lg) (c 1)) (v ℓ)))))

section G2

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxHeartbeats 2000000 in
/-- **A full row product.** -/
theorem sr2lakrfh_rowp {env : List ℕ} {X lG lGD G GDp Bd ℓ : ℕ} {l : List ℕ}
    (hlen : env.length = ℓ) (hℓ : lG < env.length ∧ lGD < env.length) (hG : env.getD lG 0 = G)
    (hGD : env.getD lGD 0 = GDp) (hl : l.length = G) (hl1 : ∀ x ∈ l, 1 ≤ x)
    (hrow : ∀ g < G, ν (GDp + X * G + g) = (l.getD g 1 : ℤ)) (hP : GDp + X * G + G ≤ PB)
    (hPS : PB ≤ S) (hBd : PB + l.prod ≤ Bd) (hW : (Bd : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lakrfhERowP X lG lGD ℓ) env l.prod (55 + 180 * G) := by
  subst hlen
  have hWn : ∀ x : ℕ, x ≤ Bd → (x : ℤ) ≤ W := fun x hx => le_trans (by exact_mod_cast hx) hW
  have hp1 := sr2lakrfh_list_pos l hl1
  have hrw : l.prod = ∏ g ∈ range G, l.getD g 1 := by rw [sr2lakrfh_prod_getD, hl]
  have hf1 : ∀ g < G, 1 ≤ l.getD g 1 := fun g _ => sr2lakrfh_getD_pos hl1 g
  have hfle : ∀ g < G, l.getD g 1 ≤ l.prod := fun g hg => by
    rw [hrw]
    calc l.getD g 1 = ∏ i ∈ {g}, l.getD i 1 := by simp
      _ ≤ ∏ i ∈ range G, l.getD i 1 := Finset.prod_le_prod_of_subset_of_one_le'
          (by simpa using hg) (fun i hi _ => hf1 i (mem_range.1 hi))
  have h := Sr2lnkrexG.prod (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (fun g => l.getD g 1) (Sr2lnkrexG.vat (k := lG) hℓ.1 hG (hWn G (by omega)))
    (by have := hWn (G + 1) (by omega); push_cast at this; exact this)
    (fun j hj => by
      have e1 : (env ++ [j]).getD lGD 0 = GDp := by rw [List.getD_append _ _ _ _ hℓ.2]; exact hGD
      have e2 : (env ++ [j]).getD lG 0 = G := by rw [List.getD_append _ _ _ _ hℓ.1]; exact hG
      have e3 : (env ++ [j]).getD env.length 0 = j := by
        rw [← Nat.add_zero env.length, sr2lnkrexm_getD_app]; rfl
      have G1 := Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (k := lGD)
        (by simp; omega) e1 (hWn GDp (by omega))
      have G2 := Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (k := lG)
        (by simp; omega) e2 (hWn G (by omega))
      have G3 := Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
        (k := env.length) (by simp) e3 (hWn j (by omega))
      have hXG : X * G ≤ GDp + X * G := Nat.le_add_left _ _
      have Gm := Sr2lnkrexG.mul (Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
        (env := env ++ [j]) (hWn X (by
          rcases Nat.eq_zero_or_pos G with h0 | h0
          · omega
          · have := Nat.le_mul_of_pos_right X h0; omega))) G2 (hWn _ (by omega))
      have Ga := Sr2lnkrexG.add G1 (Sr2lnkrexG.add Gm G3 (hWn _ (by omega))) (hWn _ (by omega))
      have Gl := Sr2lnkrexG.ldv Ga (by rw [← Nat.add_assoc]; omega)
        (Or.inl (by rw [← Nat.add_assoc]; omega)) (by rw [← Nat.add_assoc]; exact hrow j hj)
        (hWn _ (by have := hfle j hj; omega))
      exact Gl)
    (fun j hj => hWn _ (by
      have := sr2lakrfh_prod_mono (fun g => l.getD g 1) hf1 hj
      rw [← hrw] at this; omega))
  rw [← hrw] at h
  refine h.mono ?_
  omega

set_option maxHeartbeats 2000000 in
/-- **A suffix row product.** -/
theorem sr2lakrfh_rows {env : List ℕ} {X lG lg lGD G g GDp Bd ℓ : ℕ} {l : List ℕ}
    (hlen : env.length = ℓ) (hℓ : lG < env.length ∧ lg < env.length ∧ lGD < env.length) (hG : env.getD lG 0 = G)
    (hgv : env.getD lg 0 = g) (hGD : env.getD lGD 0 = GDp) (hgG : g < G)
    (hl : l.length = G) (hl1 : ∀ x ∈ l, 1 ≤ x)
    (hrow : ∀ g < G, ν (GDp + X * G + g) = (l.getD g 1 : ℤ)) (hP : GDp + X * G + G ≤ PB)
    (hPS : PB ≤ S) (hBd : PB + l.prod ≤ Bd) (hW : (Bd : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lakrfhERowS X lG lg lGD ℓ) env (l.drop (g + 1)).prod
      (134 + 245 * G) := by
  subst hlen
  have hWn : ∀ x : ℕ, x ≤ Bd → (x : ℤ) ≤ W := fun x hx => le_trans (by exact_mod_cast hx) hW
  have hrw : (l.drop (g + 1)).prod = ∏ i ∈ range (G - g - 1), l.getD (g + 1 + i) 1 := by
    rw [sr2lakrfh_drop_prod, hl]; rfl
  have hf1 : ∀ i < G - g - 1, 1 ≤ l.getD (g + 1 + i) 1 := fun i _ => sr2lakrfh_getD_pos hl1 _
  have hdl := sr2lakrfh_drop_le l (g + 1) hl1
  have hfle : ∀ i < G - g - 1, l.getD (g + 1 + i) 1 ≤ l.prod := fun i hi => by
    refine le_trans ?_ (hrw ▸ hdl)
    calc l.getD (g + 1 + i) 1 = ∏ i' ∈ {i}, l.getD (g + 1 + i') 1 := by simp
      _ ≤ ∏ i' ∈ range (G - g - 1), l.getD (g + 1 + i') 1 :=
          Finset.prod_le_prod_of_subset_of_one_le' (by simpa using hi)
            (fun i' hi' _ => hf1 i' (mem_range.1 hi'))
  have Gn : Sr2lnkrexG W S PB D ν (sub (sub (v lG) (v lg)) (c 1)) env (G - g - 1) 94 :=
    Sr2lnkrexG.sub (Sr2lnkrexG.sub (Sr2lnkrexG.vat hℓ.1 hG (hWn G (by omega)))
      (Sr2lnkrexG.vat hℓ.2.1 hgv (hWn g (by omega)))) (Sr2lnkrexG.c (hWn 1 (by omega)))
  have h := Sr2lnkrexG.prod (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (fun i => l.getD (g + 1 + i) 1) Gn
    (by have := hWn (G - g - 1 + 1) (by omega); push_cast at this; exact this)
    (fun j hj => by
      have e1 : (env ++ [j]).getD lGD 0 = GDp := by
        rw [List.getD_append _ _ _ _ hℓ.2.2]; exact hGD
      have e2 : (env ++ [j]).getD lG 0 = G := by rw [List.getD_append _ _ _ _ hℓ.1]; exact hG
      have e4 : (env ++ [j]).getD lg 0 = g := by rw [List.getD_append _ _ _ _ hℓ.2.1]; exact hgv
      have e3 : (env ++ [j]).getD env.length 0 = j := by
        rw [← Nat.add_zero env.length, sr2lnkrexm_getD_app]; rfl
      have G1 := Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (k := lGD)
        (by simp; omega) e1 (hWn GDp (by omega))
      have G2 := Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (k := lG)
        (by simp; omega) e2 (hWn G (by omega))
      have G4 := Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (k := lg)
        (by simp; omega) e4 (hWn g (by omega))
      have G3 := Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
        (k := env.length) (by simp) e3 (hWn j (by omega))
      have hXG : X * G ≤ GDp + X * G := Nat.le_add_left _ _
      have Gm := Sr2lnkrexG.mul (Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
        (env := env ++ [j]) (hWn X (by
          have := Nat.le_mul_of_pos_right X (show 0 < G by omega); omega))) G2 (hWn _ (by omega))
      have Gg := Sr2lnkrexG.add (Sr2lnkrexG.add G4
        (Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ [j])
          (hWn 1 (by omega))) (hWn _ (by omega))) G3 (hWn _ (by omega))
      have Ga := Sr2lnkrexG.add G1 (Sr2lnkrexG.add Gm Gg (hWn _ (by omega))) (hWn _ (by omega))
      have hidx : GDp + (X * G + (g + 1 + j)) = GDp + X * G + (g + 1 + j) := by omega
      have Gl := Sr2lnkrexG.ldv Ga (by omega) (Or.inl (by omega))
        (by rw [hidx]; exact hrow _ (by omega)) (hWn _ (by have := hfle j hj; omega))
      exact Gl)
    (fun j hj => hWn _ (by
      have := sr2lakrfh_prod_mono (fun i => l.getD (g + 1 + i) 1) hf1 hj
      rw [← hrw] at this; omega))
  rw [← hrw] at h
  refine h.mono ?_
  have : (G - g - 1) * (245 + 50) ≤ 245 * G + 50 * G := by
    have := Nat.mul_le_mul_right (245 + 50) (show G - g - 1 ≤ G by omega); omega
  omega

end G2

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
# W16(a) affine kind RAM, wFrame item (d): the copy factor of `Φ` (`ModSr2LayAffineKindRamFrPhC`)

Prefix `sr2lakrfh`. The expression `sr2lakrfhECt Rs Ab` computes, for copy `cc` of a group with
record `r` and group digits `dA, dB, dC`, the factor
`(Rs[r].phi (incDigit A dA cc) (incDigit ab dB cc) (incDigit B dC cc)).toNat` (`sr2lakrfh_ct`),
with `A = Rs[r].A`, `ab = Ab[r]`, `B = Rs[r].B`.

Group-term levels (env of length 34): `16 r, 17 kk, 18 RA, 19 RB, 20 RC, 21 sA, 22 sB, 23 sC,
24 qa, 25 dA, 26 qb, 27 dB, 28 qc, 29 dC, 30 A, 31 ab, 32 B, 33 cc`. Copy levels:
`34 A^cc, 35 ab^cc, 36 B^cc, 37 x, 38 a, 39 y, 40 b, 41 z, 42 c`.
-/

set_option linter.unnecessarySeqFocus false

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-- The copy factor. -/
def sr2lakrfhECt (Rs : List Sr2IncRec) (Ab : List ℕ) : Sr2lnkrexE :=
  lett (red .prod (v 33) (c 1) (v 30)) <|
  lett (red .prod (v 33) (c 1) (v 31)) <|
  lett (red .prod (v 33) (c 1) (v 32)) <|
  lett (sr2lnkrexmLdiv 37 (v 25) (v 34)) <| lett (sr2lnkrexmLmd 38 (v 37) (v 30)) <|
  lett (sr2lnkrexmLdiv 39 (v 27) (v 35)) <| lett (sr2lnkrexmLmd 40 (v 39) (v 31)) <|
  lett (sr2lnkrexmLdiv 41 (v 29) (v 36)) <| lett (sr2lnkrexmLmd 42 (v 41) (v 32)) <|
  sr2lkrfphE Rs Ab 16 (add (mul (add (mul (v 38) (v 31)) (v 40)) (v 32)) (v 42))

/-- The word bound of the `Φ` expressions. -/
def sr2lakrfhBw (Rs : List Sr2IncRec) (Ab : List ℕ) (Y : ℕ) : ℕ :=
  64 * Y + 64 + sr2lkrfphM Rs Ab + sr2lkrfrM Rs + Ab.sum + Ab.length

/-- Time of the copy factor (`cc ≤ K`). -/
def sr2lakrfhTc (Rs : List Sr2IncRec) (Ab : List ℕ) (Y K : ℕ) : ℕ :=
  1500 + 195 * K + 6 * sr2lnkrexmLdT Y Y + sr2lkrfphT Rs Ab

theorem sr2lakrfh_gpre {pre : List ℕ} {ℓ : ℕ} (hpre : pre.length = ℓ) (l : List ℕ) {k : ℕ}
    (hk : ℓ ≤ k) : (pre ++ l).getD k 0 = l.getD (k - ℓ) 0 := by
  subst hpre
  rw [List.getD_append_right _ _ _ _ hk]

section G

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxHeartbeats 8000000 in
/-- **The copy factor.** -/
theorem sr2lakrfh_ct (Rs : List Sr2IncRec) (Ab : List ℕ) {pre : List ℕ} (hpre : pre.length = 16)
    {r kk RA RB RC sA sB sC qa dA qb dB qc dC cc Y K : ℕ}
    (hrl : r < Rs.length) (hA1 : 1 ≤ Rs[r].A) (hab : 1 ≤ Ab.getD r 0) (hB1 : 1 ≤ Rs[r].B)
    (hY : dA ≤ Y ∧ dB ≤ Y ∧ dC ≤ Y ∧ Rs[r].A ^ cc ≤ Y ∧ Ab.getD r 0 ^ cc ≤ Y ∧
      Rs[r].B ^ cc ≤ Y ∧ cc + 1 ≤ Y ∧ r ≤ Y ∧ Rs[r].A * Ab.getD r 0 * Rs[r].B ≤ Y)
    (hcK : cc ≤ K) (hW : ((sr2lakrfhBw Rs Ab Y : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lakrfhECt Rs Ab)
      (pre ++ [r, kk, RA, RB, RC, sA, sB, sC, qa, dA, qb, dB, qc, dC, Rs[r].A, Ab.getD r 0,
        Rs[r].B, cc])
      (Rs[r].phi (dA / Rs[r].A ^ cc % Rs[r].A) (dB / Ab.getD r 0 ^ cc % Ab.getD r 0)
        (dC / Rs[r].B ^ cc % Rs[r].B)).toNat (sr2lakrfhTc Rs Ab Y K) := by
  obtain ⟨hdA, hdB, hdC, hpA, hpB, hpC, hcc, hrY, hAB⟩ := hY
  set A1 := Rs[r].A with hA1d
  set ab1 := Ab.getD r 0 with hab1d
  set B1 := Rs[r].B with hB1d
  have hBw : 64 * Y + 64 + sr2lkrfphM Rs Ab ≤ sr2lakrfhBw Rs Ab Y := by
    unfold sr2lakrfhBw; omega
  have hWn : ∀ x : ℕ, x ≤ sr2lakrfhBw Rs Ab Y → (x : ℤ) ≤ W := fun x hx =>
    le_trans (by exact_mod_cast hx) hW
  have hA1Y : A1 ≤ Y := le_trans (by
    have := Nat.mul_le_mul (Nat.mul_le_mul (le_refl A1) hab) hB1; simpa using this) hAB
  have hab1Y : ab1 ≤ Y := le_trans (by
    have := Nat.mul_le_mul (Nat.mul_le_mul hA1 (le_refl ab1)) hB1; simpa using this) hAB
  have hB1Y : B1 ≤ Y := le_trans (by
    have := Nat.mul_le_mul (Nat.mul_le_mul hA1 hab) (le_refl B1); simpa using this) hAB
  have hpA1 : 1 ≤ A1 ^ cc := Nat.one_le_pow _ _ hA1
  have hpB1 : 1 ≤ ab1 ^ cc := Nat.one_le_pow _ _ hab
  have hpC1 : 1 ≤ B1 ^ cc := Nat.one_le_pow _ _ hB1
  set L := [r, kk, RA, RB, RC, sA, sB, sC, qa, dA, qb, dB, qc, dC, A1, ab1, B1, cc] with hL
  have gp := fun (l : List ℕ) (k : ℕ) (hk : 16 ≤ k) => sr2lakrfh_gpre hpre l hk
  -- powers
  have P1 := sr2lakrfh_powv (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := pre ++ L)
    (lm := 33) (lb := 30) (m := cc) (b := A1) (Bd := sr2lakrfhBw Rs Ab Y)
    (by simp [hpre, hL]) (by rw [gp _ _ (by omega)] <;> simp [hL]) (by simp [hpre, hL])
    (by rw [gp _ _ (by omega)] <;> simp [hL]) hA1 (by omega) (by omega) hW
  have P2 := sr2lakrfh_powv (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := pre ++ L ++ [A1 ^ cc]) (lm := 33) (lb := 31) (m := cc) (b := ab1)
    (Bd := sr2lakrfhBw Rs Ab Y)
    (by simp [hpre, hL]) (by rw [List.append_assoc, gp _ _ (by omega)] <;> simp [hL])
    (by simp [hpre, hL]) (by rw [List.append_assoc, gp _ _ (by omega)] <;> simp [hL]) hab
    (by omega) (by omega) hW
  have P3 := sr2lakrfh_powv (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := pre ++ L ++ [A1 ^ cc] ++ [ab1 ^ cc]) (lm := 33) (lb := 32) (m := cc) (b := B1)
    (Bd := sr2lakrfhBw Rs Ab Y)
    (by simp [hpre, hL]) (by rw [List.append_assoc, List.append_assoc, gp _ _ (by omega)] <;> simp [hL])
    (by simp [hpre, hL]) (by rw [List.append_assoc, List.append_assoc, gp _ _ (by omega)] <;> simp [hL])
    hB1 (by omega) (by omega) hW
  set E3 := pre ++ L ++ [A1 ^ cc] ++ [ab1 ^ cc] ++ [B1 ^ cc] with hE3
  have gE : ∀ (l : List ℕ) (k : ℕ), 16 ≤ k → (E3 ++ l).getD k 0 =
      (L ++ [A1 ^ cc, ab1 ^ cc, B1 ^ cc] ++ l).getD (k - 16) 0 := fun l k hk => by
    rw [hE3]; simp only [List.append_assoc]; rw [gp _ _ hk]; simp
  have gE0 : ∀ k : ℕ, 16 ≤ k → E3.getD k 0 =
      (L ++ [A1 ^ cc, ab1 ^ cc, B1 ^ cc]).getD (k - 16) 0 := fun k hk => by
    have := gE [] k hk; simpa using this
  have hE3l : E3.length = 37 := by simp [hE3, hpre, hL]
  -- x = dA / A1^cc
  have hq1 := Nat.div_le_self dA (A1 ^ cc)
  have hq2 := Nat.div_le_self dB (ab1 ^ cc)
  have hq3 := Nat.div_le_self dC (B1 ^ cc)
  have X1 := Sr2lnkrexG.ldiv (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E3)
    (a := v 25) (b := v 34) (ℓ := 37) hE3l
    (Sr2lnkrexG.vat (k := 25) (y := dA) (by omega) (by rw [gE0 _ (by omega)] <;> simp [hL])
      (hWn dA (by omega)))
    (Sr2lnkrexG.vat (k := 34) (y := A1 ^ cc) (by simp; omega)
      (by rw [gE _ _ (by omega)] <;> simp [hL]) (hWn _ (by omega))) hpA1 (hWn _ (by omega))
  have X2 := Sr2lnkrexG.lmd (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := E3 ++ [dA / A1 ^ cc]) (a := v 37) (b := v 30) (ℓ := 38) (by simp [hE3l])
    (Sr2lnkrexG.vat (k := 37) (y := dA / A1 ^ cc) (by simp; omega)
      (by rw [gE _ _ (by omega)] <;> simp [hL]) (hWn _ (by omega)))
    (Sr2lnkrexG.vat (k := 30) (y := A1) (by simp; omega)
      (by rw [List.append_assoc, gE _ _ (by omega)] <;> simp [hL])
      (hWn _ (by omega))) hA1 (hWn _ (by omega))
  set xa := dA / A1 ^ cc % A1 with hxa
  have hxa1 : xa < A1 := Nat.mod_lt _ (by omega)
  -- y = dB / ab1^cc
  have Y1 := Sr2lnkrexG.ldiv (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := E3 ++ [dA / A1 ^ cc] ++ [xa]) (a := v 27) (b := v 35) (ℓ := 39) (by simp [hE3l])
    (Sr2lnkrexG.vat (k := 27) (y := dB) (by simp; omega)
      (by rw [List.append_assoc, gE _ _ (by omega)] <;> simp [hL]) (hWn dB (by omega)))
    (Sr2lnkrexG.vat (k := 35) (y := ab1 ^ cc) (by simp; omega)
      (by rw [List.append_assoc, List.append_assoc, gE _ _ (by omega)] <;> simp [hL])
      (hWn _ (by omega))) hpB1 (hWn _ (by omega))
  have Y2 := Sr2lnkrexG.lmd (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := E3 ++ [dA / A1 ^ cc] ++ [xa] ++ [dB / ab1 ^ cc]) (a := v 39) (b := v 31) (ℓ := 40)
    (by simp [hE3l])
    (Sr2lnkrexG.vat (k := 39) (y := dB / ab1 ^ cc) (by simp; omega)
      (by rw [List.append_assoc, List.append_assoc, gE _ _ (by omega)] <;> simp [hL])
      (hWn _ (by omega)))
    (Sr2lnkrexG.vat (k := 31) (y := ab1) (by simp; omega)
      (by rw [List.append_assoc, List.append_assoc, List.append_assoc, gE _ _ (by omega)] <;>
        simp [hL])
      (hWn _ (by omega))) hab (hWn _ (by omega))
  set xb := dB / ab1 ^ cc % ab1 with hxb
  have hxb1 : xb < ab1 := Nat.mod_lt _ (by omega)
  -- z = dC / B1^cc
  have Z1 := Sr2lnkrexG.ldiv (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := E3 ++ [dA / A1 ^ cc] ++ [xa] ++ [dB / ab1 ^ cc] ++ [xb]) (a := v 29) (b := v 36)
    (ℓ := 41) (by simp [hE3l])
    (Sr2lnkrexG.vat (k := 29) (y := dC) (by simp; omega)
      (by rw [List.append_assoc, List.append_assoc, List.append_assoc, gE _ _ (by omega)] <;>
        simp [hL])
      (hWn dC (by omega)))
    (Sr2lnkrexG.vat (k := 36) (y := B1 ^ cc) (by simp; omega)
      (by rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc,
        gE _ _ (by omega)] <;> simp [hL])
      (hWn _ (by omega))) hpC1 (hWn _ (by omega))
  have Z2 := Sr2lnkrexG.lmd (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := E3 ++ [dA / A1 ^ cc] ++ [xa] ++ [dB / ab1 ^ cc] ++ [xb] ++ [dC / B1 ^ cc])
    (a := v 41) (b := v 32) (ℓ := 42) (by simp [hE3l])
    (Sr2lnkrexG.vat (k := 41) (y := dC / B1 ^ cc) (by simp; omega)
      (by rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc,
        gE _ _ (by omega)] <;> simp [hL])
      (hWn _ (by omega)))
    (Sr2lnkrexG.vat (k := 32) (y := B1) (by simp; omega)
      (by rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc,
        List.append_assoc, gE _ _ (by omega)] <;> simp [hL])
      (hWn _ (by omega))) hB1 (hWn _ (by omega))
  set xc := dC / B1 ^ cc % B1 with hxc
  have hxc1 : xc < B1 := Nat.mod_lt _ (by omega)
  set E9 := E3 ++ [dA / A1 ^ cc] ++ [xa] ++ [dB / ab1 ^ cc] ++ [xb] ++ [dC / B1 ^ cc] ++ [xc]
    with hE9
  have g9 : ∀ k : ℕ, 16 ≤ k → E9.getD k 0 = (L ++ [A1 ^ cc, ab1 ^ cc, B1 ^ cc] ++
      [dA / A1 ^ cc, xa, dB / ab1 ^ cc, xb, dC / B1 ^ cc, xc]).getD (k - 16) 0 := fun k hk => by
    rw [hE9]; simp only [List.append_assoc]
    have := gE [dA / A1 ^ cc, xa, dB / ab1 ^ cc, xb, dC / B1 ^ cc, xc] k hk
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using this
  have hE9l : E9.length = 43 := by simp [hE9, hE3l]
  -- the index
  have hidx : (xa * ab1 + xb) * B1 + xc < A1 * ab1 * B1 := by
    have h1 : xa * ab1 + xb < A1 * ab1 := by
      have := Nat.mul_le_mul_right ab1 (show xa + 1 ≤ A1 by omega)
      rw [Nat.add_mul, one_mul] at this; omega
    have := Nat.mul_le_mul_right B1 (show xa * ab1 + xb + 1 ≤ A1 * ab1 by omega)
    rw [Nat.add_mul, one_mul] at this; omega
  have hxab : xa * ab1 ≤ (xa * ab1 + xb) * B1 :=
    (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ (by omega))
  have V38 := Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E9) (k := 38)
    (y := xa) (by omega) (by rw [g9 _ (by omega)] <;> simp [hL]) (hWn xa (by omega))
  have V31 := Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E9) (k := 31)
    (y := ab1) (by omega) (by rw [g9 _ (by omega)] <;> simp [hL]) (hWn ab1 (by omega))
  have V40 := Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E9) (k := 40)
    (y := xb) (by omega) (by rw [g9 _ (by omega)] <;> simp [hL]) (hWn xb (by omega))
  have V32 := Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E9) (k := 32)
    (y := B1) (by omega) (by rw [g9 _ (by omega)] <;> simp [hL]) (hWn B1 (by omega))
  have V42 := Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E9) (k := 42)
    (y := xc) (by omega) (by rw [g9 _ (by omega)] <;> simp [hL]) (hWn xc (by omega))
  have I1 := Sr2lnkrexG.add (Sr2lnkrexG.mul (Sr2lnkrexG.add (Sr2lnkrexG.mul V38 V31
    (hWn _ (by omega))) V40 (hWn _ (by omega))) V32 (hWn _ (by omega))) V42 (hWn _ (by omega))
  have F := sr2lkrfph_e (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E9) Rs Ab
    (lr := 16) (r := r) (a := xa) (b := xb) (c := xc) (by omega)
    (by rw [g9 _ (by omega)] <;> simp [hL]) hrl hxa1 hxb1 hxc1 I1
    (hWn (sr2lkrfphM Rs Ab + r + (xa * ab1 + xb) * B1 + xc) (by omega))
  have H := Sr2lnkrexG.lett P1 (Sr2lnkrexG.lett P2 (Sr2lnkrexG.lett P3 (Sr2lnkrexG.lett X1
    (Sr2lnkrexG.lett X2 (Sr2lnkrexG.lett Y1 (Sr2lnkrexG.lett Y2 (Sr2lnkrexG.lett Z1
      (Sr2lnkrexG.lett Z2 F))))))))
  refine H.mono ?_
  have l1 := sr2lnkrexm_ldT_mono (show dA ≤ Y by omega) (show A1 ^ cc ≤ Y by omega)
  have l2 := sr2lnkrexm_ldT_mono (show dB ≤ Y by omega) (show ab1 ^ cc ≤ Y by omega)
  have l3 := sr2lnkrexm_ldT_mono (show dC ≤ Y by omega) (show B1 ^ cc ≤ Y by omega)
  have l4 := sr2lnkrexm_ldT_mono (show dA / A1 ^ cc ≤ Y by
    have := Nat.div_le_self dA (A1 ^ cc); omega) (show A1 ≤ Y by omega)
  have l5 := sr2lnkrexm_ldT_mono (show dB / ab1 ^ cc ≤ Y by
    have := Nat.div_le_self dB (ab1 ^ cc); omega) (show ab1 ≤ Y by omega)
  have l6 := sr2lnkrexm_ldT_mono (show dC / B1 ^ cc ≤ Y by
    have := Nat.div_le_self dC (B1 ^ cc); omega) (show B1 ≤ Y by omega)
  have hk : cc * 65 ≤ 65 * K := by nlinarith
  unfold sr2lakrfhTc
  omega

end G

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
# W16(a) affine kind RAM, wFrame item (d): the group term of `Φ` (`ModSr2LayAffineKindRamFrPhT`)

Prefix `sr2lakrfh`. The expression `sr2lakrfhEGt Rs Ab` computes, for group `g` (level `15`) of
a `Φ` entry with digits `acu, abu, cu` (levels `12, 13, 14`), the group table value
`∏_{cc < kk} (Rs[r].phi (incDigit A (incSplitDigit la acu g) cc) …).toNat` with `r = GRC[g]`,
`kk = KK[g]` and `la, lb, lc` the rows `3, 4, 5` of `GD` (`sr2lakrfh_gt`).

Levels: `5 G, 6 GRC, 7 KK, 8 GD, 12 acu, 13 abu, 14 cu, 15 g`; then
`16 r, 17 kk, 18 RA, 19 RB, 20 RC, 21 sA, 22 sB, 23 sC, 24 qa, 25 dA, 26 qb, 27 dB, 28 qc,
29 dC, 30 A, 31 ab, 32 B`, loop `33`.
-/

set_option linter.unnecessarySeqFocus false

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-- `GD[X·G + g]` (levels `G lG`, `g lg`, `GD lGD`). -/
def sr2lakrfhERowE (X lG lg lGD : ℕ) : Sr2lnkrexE :=
  ld (add (v lGD) (add (mul (c X) (v lG)) (v lg)))

/-- The group term. -/
def sr2lakrfhEGt (Rs : List Sr2IncRec) (Ab : List ℕ) : Sr2lnkrexE :=
  lett (sr2lakrfgRd 6 15) <| lett (sr2lakrfgRd 7 15) <|
  lett (sr2lakrfhERowE 3 5 15 8) <| lett (sr2lakrfhERowE 4 5 15 8) <|
  lett (sr2lakrfhERowE 5 5 15 8) <|
  lett (sr2lakrfhERowS 3 5 15 8 21) <| lett (sr2lakrfhERowS 4 5 15 8 22) <|
  lett (sr2lakrfhERowS 5 5 15 8 23) <|
  lett (sr2lnkrexmLdiv 24 (v 12) (v 21)) <| lett (sr2lnkrexmLmd 25 (v 24) (v 18)) <|
  lett (sr2lnkrexmLdiv 26 (v 13) (v 22)) <| lett (sr2lnkrexmLmd 27 (v 26) (v 19)) <|
  lett (sr2lnkrexmLdiv 28 (v 14) (v 23)) <| lett (sr2lnkrexmLmd 29 (v 28) (v 20)) <|
  lett (tab (Rs.map (·.A)) (v 16)) <| lett (tab Ab (v 16)) <| lett (tab (Rs.map (·.B)) (v 16)) <|
  red .prod (v 17) (c 1) (sr2lakrfhECt Rs Ab)

/-- Time of the group term. -/
def sr2lakrfhTg (Rs : List Sr2IncRec) (Ab : List ℕ) (Y K G : ℕ) : ℕ :=
  3000 + 1000 * G + 6 * sr2lnkrexmLdT Y Y + 3 * sr2lkrfrTT Rs + 15 * Ab.length +
    K * (sr2lakrfhTc Rs Ab Y K + 50)

/-- The value of the group term. -/
def sr2lakrfhGv (Rs : List Sr2IncRec) (Ab la lb lc : List ℕ) (r kk acu abu cu g : ℕ) : ℕ :=
  ∏ cc ∈ range kk, ((sr2lakrfyRec Rs r).phi
    (incDigit (sr2lakrfyRec Rs r).A (incSplitDigit la acu g) cc)
    (incDigit (Ab.getD r 0) (incSplitDigit lb abu g) cc)
    (incDigit (sr2lakrfyRec Rs r).B (incSplitDigit lc cu g) cc)).toNat

theorem sr2lakrfh_getD_le_prod {l : List ℕ} (hl : ∀ x ∈ l, 1 ≤ x) (g : ℕ) : l.getD g 1 ≤ l.prod := by
  by_cases hg : g < l.length
  · rw [sr2lakrfh_prod_getD]
    calc l.getD g 1 = ∏ i ∈ {g}, l.getD i 1 := by simp
      _ ≤ ∏ i ∈ range l.length, l.getD i 1 := Finset.prod_le_prod_of_subset_of_one_le'
          (by simpa using hg) (fun i _ _ => sr2lakrfh_getD_pos hl i)
  · rw [List.getD_eq_default _ _ (by omega)]; exact sr2lakrfh_list_pos l hl

set_option hygiene false in
/-- `getD` in an env `pre ++ …` with `pre.length = 5`. -/
macro "sr2lakrfh_gd5" : tactic =>
  `(tactic| ((try simp only [List.append_assoc, List.cons_append, List.nil_append]); rw [sr2lakrfh_gpre hpre _ (by norm_num)] <;> simp))

section G

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxHeartbeats 12000000 in
/-- **The group term.** -/
theorem sr2lakrfh_gt (Rs : List Sr2IncRec) (Ab : List ℕ) {pre : List ℕ} (hpre : pre.length = 5)
    {G GRCp KKp GDp ABU CU q acu abu cu g r kk Y K : ℕ} {la lb lc : List ℕ}
    (hla : la.length = G) (hlb : lb.length = G) (hlc : lc.length = G)
    (hla1 : ∀ x ∈ la, 1 ≤ x) (hlb1 : ∀ x ∈ lb, 1 ≤ x) (hlc1 : ∀ x ∈ lc, 1 ≤ x)
    (hr3 : ∀ g < G, ν (GDp + 3 * G + g) = (la.getD g 1 : ℤ))
    (hr4 : ∀ g < G, ν (GDp + 4 * G + g) = (lb.getD g 1 : ℤ))
    (hr5 : ∀ g < G, ν (GDp + 5 * G + g) = (lc.getD g 1 : ℤ))
    (hGDP : GDp + 6 * G ≤ PB) (hPS : PB ≤ S)
    (hgr : ν (GRCp + g) = (r : ℤ)) (hgk : ν (KKp + g) = (kk : ℤ))
    (hGRP : GRCp + G ≤ PB) (hKKP : KKp + G ≤ PB) (hg : g < G)
    (hrl : r < Rs.length) (hA1 : 1 ≤ Rs[r].A) (hab : 1 ≤ Ab.getD r 0) (hB1 : 1 ≤ Rs[r].B)
    (hRA : la.getD g 1 = Rs[r].A ^ kk) (hRB : lb.getD g 1 = Ab.getD r 0 ^ kk)
    (hRC : lc.getD g 1 = Rs[r].B ^ kk) (hkK : kk ≤ K)
    (hY : acu ≤ Y ∧ abu ≤ Y ∧ cu ≤ Y ∧ la.prod * lb.prod * lc.prod ≤ Y ∧ r ≤ Y ∧ K + 1 ≤ Y)
    (hW : ((sr2lakrfhBw Rs Ab Y : ℕ) : ℤ) ≤ W) (hW2 : ((S + 2 * Y + 2 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lakrfhEGt Rs Ab)
      (pre ++ [G, GRCp, KKp, GDp, ABU, CU, q, acu, abu, cu, g])
      (sr2lakrfhGv Rs Ab la lb lc r kk acu abu cu g) (sr2lakrfhTg Rs Ab Y K G) := by
  obtain ⟨hacu, habu, hcu, hprod, hrY, hKY⟩ := hY
  have hWn : ∀ x : ℕ, x ≤ sr2lakrfhBw Rs Ab Y → (x : ℤ) ≤ W := fun x hx =>
    le_trans (by exact_mod_cast hx) hW
  have hWm : ∀ x : ℕ, x ≤ S + 2 * Y + 2 → (x : ℤ) ≤ W := fun x hx =>
    le_trans (by exact_mod_cast hx) hW2
  have hBw : 64 * Y + 64 + sr2lkrfphM Rs Ab + sr2lkrfrM Rs + Ab.sum + Ab.length ≤
      sr2lakrfhBw Rs Ab Y := le_refl _
  have pa1 := sr2lakrfh_list_pos la hla1
  have pb1 := sr2lakrfh_list_pos lb hlb1
  have pc1 := sr2lakrfh_list_pos lc hlc1
  have hpaY : la.prod ≤ Y := le_trans (by
    have := Nat.mul_le_mul (Nat.mul_le_mul (le_refl la.prod) pb1) pc1; simpa using this) hprod
  have hpbY : lb.prod ≤ Y := le_trans (by
    have := Nat.mul_le_mul (Nat.mul_le_mul pa1 (le_refl lb.prod)) pc1; simpa using this) hprod
  have hpcY : lc.prod ≤ Y := le_trans (by
    have := Nat.mul_le_mul (Nat.mul_le_mul pa1 pb1) (le_refl lc.prod); simpa using this) hprod
  have gaP := sr2lakrfh_getD_le_prod hla1 g
  have gbP := sr2lakrfh_getD_le_prod hlb1 g
  have gcP := sr2lakrfh_getD_le_prod hlc1 g
  have ga1 := sr2lakrfh_getD_pos hla1 g
  have gb1 := sr2lakrfh_getD_pos hlb1 g
  have gc1 := sr2lakrfh_getD_pos hlc1 g
  have hda := sr2lakrfh_drop_le la (g + 1) hla1
  have hdb := sr2lakrfh_drop_le lb (g + 1) hlb1
  have hdc := sr2lakrfh_drop_le lc (g + 1) hlc1
  have da1 := sr2lakrfh_list_pos (la.drop (g + 1)) (fun x hx => hla1 x (List.mem_of_mem_drop hx))
  have db1 := sr2lakrfh_list_pos (lb.drop (g + 1)) (fun x hx => hlb1 x (List.mem_of_mem_drop hx))
  have dc1 := sr2lakrfh_list_pos (lc.drop (g + 1)) (fun x hx => hlc1 x (List.mem_of_mem_drop hx))
  have hGS : G ≤ S := by omega
  have hgS : g ≤ S := by omega
  -- r, kk
  have R1 := sr2lakrfg_grd (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (pre ++ [G, GRCp, KKp, GDp, ABU, CU, q, acu, abu, cu, g]) 6 15 GRCp g r
    (B := S + 2 * Y + 2) (by simp [hpre]) (by simp [hpre])
    (by sr2lakrfh_gd5) (by sr2lakrfh_gd5) (by omega) hPS hgr (by omega) hW2
  have R2 := sr2lakrfg_grd (W := W) (S := S) (PB := PB) (D := D) (ν := ν) ((pre ++ [G, GRCp, KKp, GDp, ABU, CU, q, acu, abu, cu, g]) ++ [r]) 7 15 KKp g
    kk (B := S + 2 * Y + 2) (by simp [hpre]) (by simp [hpre])
    (by sr2lakrfh_gd5) (by sr2lakrfh_gd5) (by omega) hPS hgk (by omega) hW2
  -- the radices
  have rowE : ∀ (env : List ℕ) (X x : ℕ), X < 6 → 15 < env.length → env.getD 5 0 = G →
      env.getD 8 0 = GDp → env.getD 15 0 = g → ν (GDp + X * G + g) = (x : ℤ) → x ≤ Y →
      Sr2lnkrexG W S PB D ν (sr2lakrfhERowE X 5 15 8) env x 145 := by
    intro env X x hX hl h5 h8 h15 hv hx
    have hXG : X * G + g < 6 * G := by nlinarith
    have Gm := Sr2lnkrexG.mul (Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
      (env := env) (hWm X (by omega)))
      (Sr2lnkrexG.vat (k := 5) (y := G) (by omega) h5 (hWm G (by omega))) (hWm _ (by omega))
    have Ga := Sr2lnkrexG.add (Sr2lnkrexG.vat (k := 8) (y := GDp) (by omega) h8 (hWm _ (by omega)))
      (Sr2lnkrexG.add Gm (Sr2lnkrexG.vat (k := 15) (y := g) (by omega) h15 (hWm g (by omega)))
        (hWm _ (by omega))) (hWm _ (by omega))
    have := Sr2lnkrexG.ldv Ga (by omega) (Or.inl (by omega))
      (by rw [show GDp + (X * G + g) = GDp + X * G + g by omega]; exact hv) (hWm x (by omega))
    exact this.mono (by norm_num)
  have RA := rowE ((pre ++ [G, GRCp, KKp, GDp, ABU, CU, q, acu, abu, cu, g]) ++ [r] ++ [kk]) 3 (la.getD g 1) (by omega) (by simp [hpre])
    (by sr2lakrfh_gd5) (by sr2lakrfh_gd5) (by sr2lakrfh_gd5) (hr3 g hg) (by omega)
  have RB := rowE ((pre ++ [G, GRCp, KKp, GDp, ABU, CU, q, acu, abu, cu, g]) ++ [r] ++ [kk] ++ [la.getD g 1]) 4 (lb.getD g 1) (by omega)
    (by simp [hpre]) (by sr2lakrfh_gd5) (by sr2lakrfh_gd5) (by sr2lakrfh_gd5) (hr4 g hg)
    (by omega)
  have RC := rowE ((pre ++ [G, GRCp, KKp, GDp, ABU, CU, q, acu, abu, cu, g]) ++ [r] ++ [kk] ++ [la.getD g 1] ++ [lb.getD g 1]) 5 (lc.getD g 1)
    (by omega) (by simp [hpre]) (by sr2lakrfh_gd5) (by sr2lakrfh_gd5) (by sr2lakrfh_gd5)
    (hr5 g hg) (by omega)
  have hE5l : ((pre ++ [G, GRCp, KKp, GDp, ABU, CU, q, acu, abu, cu, g]) ++ [r] ++ [kk] ++ [la.getD g 1] ++ [lb.getD g 1] ++ [lc.getD g 1]).length = 21 := by simp [hpre]
  -- suffix products
  have SA := sr2lakrfh_rows (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := ((pre ++ [G, GRCp, KKp, GDp, ABU, CU, q, acu, abu, cu, g]) ++ [r] ++ [kk] ++ [la.getD g 1] ++ [lb.getD g 1] ++ [lc.getD g 1])) (X := 3)
    (lG := 5) (lg := 15) (lGD := 8) (G := G) (g := g) (GDp := GDp) (Bd := S + 2 * Y + 2)
    (ℓ := 21) (l := la) hE5l (by omega) (by sr2lakrfh_gd5) (by sr2lakrfh_gd5) (by sr2lakrfh_gd5)
    hg hla hla1 hr3 (by omega) hPS (by omega) hW2
  have SB := sr2lakrfh_rows (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := ((pre ++ [G, GRCp, KKp, GDp, ABU, CU, q, acu, abu, cu, g]) ++ [r] ++ [kk] ++ [la.getD g 1] ++ [lb.getD g 1] ++ [lc.getD g 1]) ++ [(la.drop (g + 1)).prod]) (X := 4) (lG := 5) (lg := 15) (lGD := 8) (G := G)
    (g := g) (GDp := GDp) (Bd := S + 2 * Y + 2) (ℓ := 22) (l := lb) (by simp [hpre])
    (by simp [hpre]) (by sr2lakrfh_gd5) (by sr2lakrfh_gd5) (by sr2lakrfh_gd5)
    hg hlb hlb1 hr4 (by omega) hPS (by omega) hW2
  have SC := sr2lakrfh_rows (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := ((pre ++ [G, GRCp, KKp, GDp, ABU, CU, q, acu, abu, cu, g]) ++ [r] ++ [kk] ++ [la.getD g 1] ++ [lb.getD g 1] ++ [lc.getD g 1]) ++ [(la.drop (g + 1)).prod] ++ [(lb.drop (g + 1)).prod]) (X := 5) (lG := 5)
    (lg := 15) (lGD := 8) (G := G) (g := g) (GDp := GDp) (Bd := S + 2 * Y + 2) (ℓ := 23)
    (l := lc) (by simp [hpre]) (by simp [hpre]) (by sr2lakrfh_gd5) (by sr2lakrfh_gd5)
    (by sr2lakrfh_gd5) hg hlc hlc1 hr5 (by omega) hPS (by omega) hW2
  set sa := (la.drop (g + 1)).prod with hsa
  set sb := (lb.drop (g + 1)).prod with hsb
  set sc := (lc.drop (g + 1)).prod with hsc
  have hE8l : (((pre ++ [G, GRCp, KKp, GDp, ABU, CU, q, acu, abu, cu, g]) ++ [r] ++ [kk] ++ [la.getD g 1] ++ [lb.getD g 1] ++ [lc.getD g 1]) ++ [sa] ++ [sb] ++ [sc]).length = 24 := by simp [hpre]
  -- digits
  have hq1 := Nat.div_le_self acu sa
  have hq2 := Nat.div_le_self abu sb
  have hq3 := Nat.div_le_self cu sc
  have Q1 := Sr2lnkrexG.ldiv (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := (((pre ++ [G, GRCp, KKp, GDp, ABU, CU, q, acu, abu, cu, g]) ++ [r] ++ [kk] ++ [la.getD g 1] ++ [lb.getD g 1] ++ [lc.getD g 1]) ++ [sa] ++ [sb] ++ [sc]))
    (a := v 12) (b := v 21) (ℓ := 24) hE8l
    (Sr2lnkrexG.vat (k := 12) (y := acu) (by omega) (by sr2lakrfh_gd5) (hWn _ (by omega)))
    (Sr2lnkrexG.vat (k := 21) (y := sa) (by simp [hpre]) (by sr2lakrfh_gd5) (hWn _ (by omega)))
    da1 (hWn _ (by omega))
  have Q2 := Sr2lnkrexG.lmd (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := (((pre ++ [G, GRCp, KKp, GDp, ABU, CU, q, acu, abu, cu, g]) ++ [r] ++ [kk] ++ [la.getD g 1] ++ [lb.getD g 1] ++ [lc.getD g 1]) ++ [sa] ++ [sb] ++ [sc]) ++ [acu / sa]) (a := v 24) (b := v 18) (ℓ := 25) (by simp [hpre])
    (Sr2lnkrexG.vat (k := 24) (y := acu / sa) (by simp [hpre]) (by sr2lakrfh_gd5)
      (hWn _ (by omega)))
    (Sr2lnkrexG.vat (k := 18) (y := la.getD g 1) (by simp [hpre]) (by sr2lakrfh_gd5)
      (hWn _ (by omega))) ga1 (hWn _ (by omega))
  set dA := acu / sa % la.getD g 1 with hdA
  have hdAl : dA < la.getD g 1 := Nat.mod_lt _ (by omega)
  have Q3 := Sr2lnkrexG.ldiv (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := (((pre ++ [G, GRCp, KKp, GDp, ABU, CU, q, acu, abu, cu, g]) ++ [r] ++ [kk] ++ [la.getD g 1] ++ [lb.getD g 1] ++ [lc.getD g 1]) ++ [sa] ++ [sb] ++ [sc]) ++ [acu / sa] ++ [dA]) (a := v 13) (b := v 22) (ℓ := 26) (by simp [hpre])
    (Sr2lnkrexG.vat (k := 13) (y := abu) (by simp [hpre]) (by sr2lakrfh_gd5) (hWn _ (by omega)))
    (Sr2lnkrexG.vat (k := 22) (y := sb) (by simp [hpre]) (by sr2lakrfh_gd5) (hWn _ (by omega)))
    db1 (hWn _ (by omega))
  have Q4 := Sr2lnkrexG.lmd (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := (((pre ++ [G, GRCp, KKp, GDp, ABU, CU, q, acu, abu, cu, g]) ++ [r] ++ [kk] ++ [la.getD g 1] ++ [lb.getD g 1] ++ [lc.getD g 1]) ++ [sa] ++ [sb] ++ [sc]) ++ [acu / sa] ++ [dA] ++ [abu / sb]) (a := v 26) (b := v 19) (ℓ := 27)
    (by simp [hpre])
    (Sr2lnkrexG.vat (k := 26) (y := abu / sb) (by simp [hpre]) (by sr2lakrfh_gd5)
      (hWn _ (by omega)))
    (Sr2lnkrexG.vat (k := 19) (y := lb.getD g 1) (by simp [hpre]) (by sr2lakrfh_gd5)
      (hWn _ (by omega))) gb1 (hWn _ (by omega))
  set dB := abu / sb % lb.getD g 1 with hdB
  have hdBl : dB < lb.getD g 1 := Nat.mod_lt _ (by omega)
  have Q5 := Sr2lnkrexG.ldiv (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := (((pre ++ [G, GRCp, KKp, GDp, ABU, CU, q, acu, abu, cu, g]) ++ [r] ++ [kk] ++ [la.getD g 1] ++ [lb.getD g 1] ++ [lc.getD g 1]) ++ [sa] ++ [sb] ++ [sc]) ++ [acu / sa] ++ [dA] ++ [abu / sb] ++ [dB]) (a := v 14) (b := v 23) (ℓ := 28)
    (by simp [hpre])
    (Sr2lnkrexG.vat (k := 14) (y := cu) (by simp [hpre]) (by sr2lakrfh_gd5) (hWn _ (by omega)))
    (Sr2lnkrexG.vat (k := 23) (y := sc) (by simp [hpre]) (by sr2lakrfh_gd5) (hWn _ (by omega)))
    dc1 (hWn _ (by omega))
  have Q6 := Sr2lnkrexG.lmd (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := (((pre ++ [G, GRCp, KKp, GDp, ABU, CU, q, acu, abu, cu, g]) ++ [r] ++ [kk] ++ [la.getD g 1] ++ [lb.getD g 1] ++ [lc.getD g 1]) ++ [sa] ++ [sb] ++ [sc]) ++ [acu / sa] ++ [dA] ++ [abu / sb] ++ [dB] ++ [cu / sc]) (a := v 28) (b := v 20)
    (ℓ := 29) (by simp [hpre])
    (Sr2lnkrexG.vat (k := 28) (y := cu / sc) (by simp [hpre]) (by sr2lakrfh_gd5)
      (hWn _ (by omega)))
    (Sr2lnkrexG.vat (k := 20) (y := lc.getD g 1) (by simp [hpre]) (by sr2lakrfh_gd5)
      (hWn _ (by omega))) gc1 (hWn _ (by omega))
  set dC := cu / sc % lc.getD g 1 with hdC
  have hdCl : dC < lc.getD g 1 := Nat.mod_lt _ (by omega)
  have hE14l : ((((pre ++ [G, GRCp, KKp, GDp, ABU, CU, q, acu, abu, cu, g]) ++ [r] ++ [kk] ++ [la.getD g 1] ++ [lb.getD g 1] ++ [lc.getD g 1]) ++ [sa] ++ [sb] ++ [sc]) ++ [acu / sa] ++ [dA] ++ [abu / sb] ++ [dB] ++ [cu / sc] ++ [dC]).length = 30 := by simp [hpre]
  -- record fields
  obtain ⟨hTA, hTB, -, -, -, -, -, -, -, -⟩ := sr2lkrfr_mem_all Rs
  have hMB : sr2lkrfrM Rs ≤ sr2lakrfhBw Rs Ab Y := by omega
  have F1 := sr2lkrfr_fld (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := ((((pre ++ [G, GRCp, KKp, GDp, ABU, CU, q, acu, abu, cu, g]) ++ [r] ++ [kk] ++ [la.getD g 1] ++ [lb.getD g 1] ++ [lc.getD g 1]) ++ [sa] ++ [sb] ++ [sc]) ++ [acu / sa] ++ [dA] ++ [abu / sb] ++ [dB] ++ [cu / sc] ++ [dC])) Rs
    (f := (·.A)) hTA (lr := 16) (r := r) (by omega) (by sr2lakrfh_gd5) hrl (hWn r (by omega))
    (hWn _ hMB)
  have hAbW : ∀ x ∈ Ab, (x : ℤ) ≤ W := fun x hx => hWn x (by
    have := List.le_sum_of_mem hx; omega)
  have F2 := Sr2lnkrexG.tab (l := Ab) (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D)
    (ν := ν) (env := ((((pre ++ [G, GRCp, KKp, GDp, ABU, CU, q, acu, abu, cu, g]) ++ [r] ++ [kk] ++ [la.getD g 1] ++ [lb.getD g 1] ++ [lc.getD g 1]) ++ [sa] ++ [sb] ++ [sc]) ++ [acu / sa] ++ [dA] ++ [abu / sb] ++ [dB] ++ [cu / sc] ++ [dC]) ++ [Rs[r].A]) (k := 16) (y := r) (by simp [hpre]) (by sr2lakrfh_gd5)
    (hWn r (by omega))) hAbW (hWn _ (by omega))
  have F3 := sr2lkrfr_fld (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := ((((pre ++ [G, GRCp, KKp, GDp, ABU, CU, q, acu, abu, cu, g]) ++ [r] ++ [kk] ++ [la.getD g 1] ++ [lb.getD g 1] ++ [lc.getD g 1]) ++ [sa] ++ [sb] ++ [sc]) ++ [acu / sa] ++ [dA] ++ [abu / sb] ++ [dB] ++ [cu / sc] ++ [dC]) ++ [Rs[r].A] ++ [Ab.getD r 0]) Rs (f := (·.B)) hTB (lr := 16) (r := r)
    (by simp [hpre]) (by sr2lakrfh_gd5) hrl (hWn r (by omega)) (hWn _ hMB)
  -- the copy loop
  have hpre16 : (pre ++ [G, GRCp, KKp, GDp, ABU, CU, q, acu, abu, cu, g]).length = 16 := by
    simp [hpre]
  have hA1k : Rs[r].A ^ kk ≤ Y := by rw [← hRA]; omega
  have hB1k : Ab.getD r 0 ^ kk ≤ Y := by rw [← hRB]; omega
  have hC1k : Rs[r].B ^ kk ≤ Y := by rw [← hRC]; omega
  have hloop := Sr2lnkrexG.prod (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := (((((pre ++ [G, GRCp, KKp, GDp, ABU, CU, q, acu, abu, cu, g]) ++ [r] ++ [kk] ++ [la.getD g 1] ++ [lb.getD g 1] ++ [lc.getD g 1]) ++ [sa] ++ [sb] ++ [sc]) ++ [acu / sa] ++ [dA] ++ [abu / sb] ++ [dB] ++ [cu / sc] ++ [dC]) ++ [Rs[r].A] ++ [Ab.getD r 0] ++ [Rs[r].B]))
    (fun cc => (Rs[r].phi (dA / Rs[r].A ^ cc % Rs[r].A) (dB / Ab.getD r 0 ^ cc % Ab.getD r 0)
      (dC / Rs[r].B ^ cc % Rs[r].B)).toNat)
    (Sr2lnkrexG.vat (k := 17) (y := kk) (by simp [hpre]) (by sr2lakrfh_gd5)
      (hWn kk (by omega)))
    (by have := hWn (kk + 1) (by omega); push_cast at this; exact this)
    (fun cc hcc => by
      have e : (((((pre ++ [G, GRCp, KKp, GDp, ABU, CU, q, acu, abu, cu, g]) ++ [r] ++ [kk] ++ [la.getD g 1] ++ [lb.getD g 1] ++ [lc.getD g 1]) ++ [sa] ++ [sb] ++ [sc]) ++ [acu / sa] ++ [dA] ++ [abu / sb] ++ [dB] ++ [cu / sc] ++ [dC]) ++ [Rs[r].A] ++ [Ab.getD r 0] ++ [Rs[r].B]) ++ [cc] = (pre ++ [G, GRCp, KKp, GDp, ABU, CU, q, acu, abu, cu, g]) ++
          [r, kk, la.getD g 1, lb.getD g 1, lc.getD g 1, sa, sb, sc, acu / sa, dA, abu / sb, dB,
            cu / sc, dC, Rs[r].A, Ab.getD r 0, Rs[r].B, cc] := by
        simp
      rw [e]
      have k1 : 1 ≤ kk := by omega
      have hpw : ∀ b : ℕ, 1 ≤ b → b ^ cc ≤ b ^ kk ∧ b ≤ b ^ kk := fun b hb =>
        ⟨Nat.pow_le_pow_right hb (by omega), Nat.le_self_pow (by omega) b⟩
      obtain ⟨a1, a2⟩ := hpw _ hA1
      obtain ⟨b1, b2⟩ := hpw _ hab
      obtain ⟨c1, c2⟩ := hpw _ hB1
      have hABC : Rs[r].A * Ab.getD r 0 * Rs[r].B ≤ Y := by
        have gaP' := gaP; have gbP' := gbP; have gcP' := gcP
        rw [hRA] at gaP'; rw [hRB] at gbP'; rw [hRC] at gcP'
        have := Nat.mul_le_mul (Nat.mul_le_mul (a2.trans gaP') (b2.trans gbP')) (c2.trans gcP')
        omega
      exact sr2lakrfh_ct (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (Y := Y) (K := K) Rs Ab hpre16 hrl hA1 hab
        hB1 ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, hrY, hABC⟩
        (by omega) hW)
    (fun j _ => by
      have : ∏ i ∈ range j, (Rs[r].phi (dA / Rs[r].A ^ i % Rs[r].A)
          (dB / Ab.getD r 0 ^ i % Ab.getD r 0) (dC / Rs[r].B ^ i % Rs[r].B)).toNat ≤ 1 := by
        refine Finset.prod_le_one (fun _ _ => Nat.zero_le _) fun i _ => ?_
        rcases sr2lkrfph_phi01 Rs[r] (dA / Rs[r].A ^ i % Rs[r].A)
          (dB / Ab.getD r 0 ^ i % Ab.getD r 0) (dC / Rs[r].B ^ i % Rs[r].B) with h | h <;>
          rw [h] <;> simp
      exact hWn _ (by omega))
  have H := Sr2lnkrexG.lett R1 (Sr2lnkrexG.lett R2 (Sr2lnkrexG.lett RA (Sr2lnkrexG.lett RB
    (Sr2lnkrexG.lett RC (Sr2lnkrexG.lett SA (Sr2lnkrexG.lett SB (Sr2lnkrexG.lett SC
      (Sr2lnkrexG.lett Q1 (Sr2lnkrexG.lett Q2 (Sr2lnkrexG.lett Q3 (Sr2lnkrexG.lett Q4
        (Sr2lnkrexG.lett Q5 (Sr2lnkrexG.lett Q6 (Sr2lnkrexG.lett F1 (Sr2lnkrexG.lett F2
          (Sr2lnkrexG.lett F3 hloop))))))))))))))))
  have hval : sr2lakrfhGv Rs Ab la lb lc r kk acu abu cu g =
      ∏ cc ∈ range kk, (Rs[r].phi (dA / Rs[r].A ^ cc % Rs[r].A)
        (dB / Ab.getD r 0 ^ cc % Ab.getD r 0) (dC / Rs[r].B ^ cc % Rs[r].B)).toNat := by
    unfold sr2lakrfhGv
    rw [sr2lakrfy_rec_eq hrl]
    rfl
  rw [hval]
  refine H.mono ?_
  have l1 := sr2lnkrexm_ldT_mono (show acu ≤ Y by omega) (show sa ≤ Y by omega)
  have l2 := sr2lnkrexm_ldT_mono (show abu ≤ Y by omega) (show sb ≤ Y by omega)
  have l3 := sr2lnkrexm_ldT_mono (show cu ≤ Y by omega) (show sc ≤ Y by omega)
  have l4 := sr2lnkrexm_ldT_mono (show acu / sa ≤ Y by omega) (show la.getD g 1 ≤ Y by omega)
  have l5 := sr2lnkrexm_ldT_mono (show abu / sb ≤ Y by omega) (show lb.getD g 1 ≤ Y by omega)
  have l6 := sr2lnkrexm_ldT_mono (show cu / sc ≤ Y by omega) (show lc.getD g 1 ≤ Y by omega)
  have hk : kk * (sr2lakrfhTc Rs Ab Y K + 50) ≤ K * (sr2lakrfhTc Rs Ab Y K + 50) :=
    Nat.mul_le_mul_right _ hkK
  unfold sr2lakrfhTg
  omega

end G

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
# W16(a) affine kind RAM, wFrame item (d): the `Φ` entry expression (`ModSr2LayAffineKindRamFrPhP`)

Prefix `sr2lakrfh`. The FrX expression `sr2lakrfhEPhi Rs Ab` (env `[n, OUT, PB, PCX, i]`, the
context record `PCX` of FrPhG) computes the `Φ` entry `i`:
`∏_{g < G} sr2lakrfhGv Rs Ab la lb lc (GRC g) (KK g) (i / C / B) (i / C % B) (i % C) g` with
`B = lb.prod`, `C = lc.prod` and `la, lb, lc` the rows `3, 4, 5` of `GD` (`sr2lakrfh_ephi`).

Levels: `5 G, 6 GRC, 7 KK, 8 GD, 9 ABU, 10 CU, 11 q, 12 acu, 13 abu, 14 cu`, loop `15`.
-/

set_option linter.unnecessarySeqFocus false

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-- The `Φ` entry. -/
def sr2lakrfhEPhi (Rs : List Sr2IncRec) (Ab : List ℕ) : Sr2lnkrexE :=
  lett (sr2lakrfgP 0) <| lett (sr2lakrfgP 1) <| lett (sr2lakrfgP 2) <| lett (sr2lakrfgP 3) <|
  lett (sr2lakrfhERowP 4 5 8 9) <| lett (sr2lakrfhERowP 5 5 8 10) <|
  lett (sr2lnkrexmLdiv 11 (v 4) (v 10)) <| lett (sr2lnkrexmLdiv 12 (v 11) (v 9)) <|
  lett (sr2lnkrexmLmd 13 (v 11) (v 9)) <| lett (sr2lnkrexmLmd 14 (v 4) (v 10)) <|
  red .prod (v 5) (c 1) (sr2lakrfhEGt Rs Ab)

/-- Time of one `Φ` entry. -/
def sr2lakrfhTp (Rs : List Sr2IncRec) (Ab : List ℕ) (Y K G : ℕ) : ℕ :=
  2000 + 400 * G + 4 * sr2lnkrexmLdT Y Y + G * (sr2lakrfhTg Rs Ab Y K G + 50)

/-- The value of the `Φ` entry `i`. -/
def sr2lakrfhPv (Rs : List Sr2IncRec) (Ab la lb lc : List ℕ) (grc kk : ℕ → ℕ) (G i : ℕ) : ℕ :=
  ∏ g ∈ range G, sr2lakrfhGv Rs Ab la lb lc (grc g) (kk g) (i / lc.prod / lb.prod)
    (i / lc.prod % lb.prod) (i % lc.prod) g

theorem sr2lakrfh_gv_le1 (Rs : List Sr2IncRec) (Ab la lb lc : List ℕ) (r kk acu abu cu g : ℕ) :
    sr2lakrfhGv Rs Ab la lb lc r kk acu abu cu g ≤ 1 := by
  unfold sr2lakrfhGv
  refine Finset.prod_le_one (fun _ _ => Nat.zero_le _) fun i _ => ?_
  rcases sr2lkrfph_phi01 (sr2lakrfyRec Rs r) (incDigit (sr2lakrfyRec Rs r).A
    (incSplitDigit la acu g) i) (incDigit (Ab.getD r 0) (incSplitDigit lb abu g) i)
    (incDigit (sr2lakrfyRec Rs r).B (incSplitDigit lc cu g) i) with h | h <;> rw [h] <;> simp

section G

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxHeartbeats 12000000 in
/-- **The `Φ` entry.** -/
theorem sr2lakrfh_ephi (Rs : List Sr2IncRec) (Ab : List ℕ)
    {n OUT PCX G GRCp KKp GDp i Y K : ℕ} {la lb lc : List ℕ} {grc kk : ℕ → ℕ}
    (hC0 : ν (PCX + 0) = (G : ℤ)) (hC1 : ν (PCX + 1) = (GRCp : ℤ))
    (hC2 : ν (PCX + 2) = (KKp : ℤ)) (hC3 : ν (PCX + 3) = (GDp : ℤ)) (hCP : PCX + 8 ≤ PB)
    (hla : la.length = G) (hlb : lb.length = G) (hlc : lc.length = G)
    (hla1 : ∀ x ∈ la, 1 ≤ x) (hlb1 : ∀ x ∈ lb, 1 ≤ x) (hlc1 : ∀ x ∈ lc, 1 ≤ x)
    (hr3 : ∀ g < G, ν (GDp + 3 * G + g) = (la.getD g 1 : ℤ))
    (hr4 : ∀ g < G, ν (GDp + 4 * G + g) = (lb.getD g 1 : ℤ))
    (hr5 : ∀ g < G, ν (GDp + 5 * G + g) = (lc.getD g 1 : ℤ))
    (hGDP : GDp + 6 * G ≤ PB) (hPS : PB ≤ S)
    (hgr : ∀ g < G, ν (GRCp + g) = (grc g : ℤ)) (hgk : ∀ g < G, ν (KKp + g) = (kk g : ℤ))
    (hGRP : GRCp + G ≤ PB) (hKKP : KKp + G ≤ PB)
    (hrec : ∀ g < G, ∃ h : grc g < Rs.length, 1 ≤ Rs[grc g].A ∧ 1 ≤ Ab.getD (grc g) 0 ∧
      1 ≤ Rs[grc g].B ∧ la.getD g 1 = Rs[grc g].A ^ kk g ∧
      lb.getD g 1 = Ab.getD (grc g) 0 ^ kk g ∧ lc.getD g 1 = Rs[grc g].B ^ kk g)
    (hkK : ∀ g < G, kk g ≤ K) (hgY : ∀ g < G, grc g ≤ Y)
    (hi : i < la.prod * lb.prod * lc.prod) (hY : la.prod * lb.prod * lc.prod ≤ Y)
    (hKY : K + 1 ≤ Y)
    (hW : ((sr2lakrfhBw Rs Ab Y : ℕ) : ℤ) ≤ W) (hW2 : ((S + 2 * Y + 2 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lakrfhEPhi Rs Ab) [n, OUT, PB, PCX, i]
      (sr2lakrfhPv Rs Ab la lb lc grc kk G i) (sr2lakrfhTp Rs Ab Y K G) := by
  have hWn : ∀ x : ℕ, x ≤ sr2lakrfhBw Rs Ab Y → (x : ℤ) ≤ W := fun x hx =>
    le_trans (by exact_mod_cast hx) hW
  have hWm : ∀ x : ℕ, x ≤ S + 2 * Y + 2 → (x : ℤ) ≤ W := fun x hx =>
    le_trans (by exact_mod_cast hx) hW2
  have hGS : G ≤ S := by omega
  have hBw : 64 * Y + 64 ≤ sr2lakrfhBw Rs Ab Y := by unfold sr2lakrfhBw; omega
  have pa1 := sr2lakrfh_list_pos la hla1
  have pb1 := sr2lakrfh_list_pos lb hlb1
  have pc1 := sr2lakrfh_list_pos lc hlc1
  have hpaY : la.prod ≤ Y := le_trans (by
    have := Nat.mul_le_mul (Nat.mul_le_mul (le_refl la.prod) pb1) pc1; simpa using this) hY
  have hpbY : lb.prod ≤ Y := le_trans (by
    have := Nat.mul_le_mul (Nat.mul_le_mul pa1 (le_refl lb.prod)) pc1; simpa using this) hY
  have hpcY : lc.prod ≤ Y := le_trans (by
    have := Nat.mul_le_mul (Nat.mul_le_mul pa1 pb1) (le_refl lc.prod); simpa using this) hY
  have hGS : G ≤ S := by omega
  have hPCS : PCX ≤ S := by omega
  have hiY : i ≤ Y := by omega
  have G1 := sr2lakrfg_gp (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    [n, OUT, PB, PCX, i] 0 G (CTX := PCX) (B := S + 2 * Y + 2) (by simp) (by simp)
    (by omega) hPS hC0 (by omega) hW2
  have G2 := sr2lakrfg_gp (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    [n, OUT, PB, PCX, i, G] 1 GRCp (CTX := PCX) (B := S + 2 * Y + 2) (by simp) (by simp)
    (by omega) hPS hC1 (by omega) hW2
  have G3 := sr2lakrfg_gp (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    [n, OUT, PB, PCX, i, G, GRCp] 2 KKp (CTX := PCX) (B := S + 2 * Y + 2) (by simp) (by simp)
    (by omega) hPS hC2 (by omega) hW2
  have G4 := sr2lakrfg_gp (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    [n, OUT, PB, PCX, i, G, GRCp, KKp] 3 GDp (CTX := PCX) (B := S + 2 * Y + 2) (by simp)
    (by simp) (by omega) hPS hC3 (by omega) hW2
  have P1 := sr2lakrfh_rowp (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := [n, OUT, PB, PCX, i, G, GRCp, KKp, GDp]) (X := 4) (lG := 5) (lGD := 8) (G := G)
    (GDp := GDp) (Bd := S + 2 * Y + 2) (ℓ := 9) (l := lb) (by simp) (by simp) (by simp)
    (by simp) hlb hlb1 hr4 (by omega) hPS (by omega) hW2
  have P2 := sr2lakrfh_rowp (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := [n, OUT, PB, PCX, i, G, GRCp, KKp, GDp, lb.prod]) (X := 5) (lG := 5) (lGD := 8)
    (G := G) (GDp := GDp) (Bd := S + 2 * Y + 2) (ℓ := 10) (l := lc) (by simp) (by simp)
    (by simp) (by simp) hlc hlc1 hr5 (by omega) hPS (by omega) hW2
  set E10 := [n, OUT, PB, PCX, i, G, GRCp, KKp, GDp, lb.prod, lc.prod] with hE10
  have hq := Nat.div_le_self i lc.prod
  have hq2 := Nat.div_le_self (i / lc.prod) lb.prod
  have Q1 := Sr2lnkrexG.ldiv (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E10)
    (a := v 4) (b := v 10) (ℓ := 11) (by simp [hE10])
    (Sr2lnkrexG.vat (k := 4) (y := i) (by simp [hE10]) (by simp [hE10]) (hWn _ (by omega)))
    (Sr2lnkrexG.vat (k := 10) (y := lc.prod) (by simp [hE10]) (by simp [hE10])
      (hWn _ (by omega))) pc1 (hWn _ (by omega))
  have Q2 := Sr2lnkrexG.ldiv (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := E10 ++ [i / lc.prod]) (a := v 11) (b := v 9) (ℓ := 12) (by simp [hE10])
    (Sr2lnkrexG.vat (k := 11) (y := i / lc.prod) (by simp [hE10]) (by simp [hE10])
      (hWn _ (by omega)))
    (Sr2lnkrexG.vat (k := 9) (y := lb.prod) (by simp [hE10]) (by simp [hE10])
      (hWn _ (by omega))) pb1 (hWn _ (by omega))
  have Q3 := Sr2lnkrexG.lmd (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := E10 ++ [i / lc.prod] ++ [i / lc.prod / lb.prod]) (a := v 11) (b := v 9) (ℓ := 13)
    (by simp [hE10])
    (Sr2lnkrexG.vat (k := 11) (y := i / lc.prod) (by simp [hE10]) (by simp [hE10])
      (hWn _ (by omega)))
    (Sr2lnkrexG.vat (k := 9) (y := lb.prod) (by simp [hE10]) (by simp [hE10])
      (hWn _ (by omega))) pb1 (hWn _ (by omega))
  have Q4 := Sr2lnkrexG.lmd (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := E10 ++ [i / lc.prod] ++ [i / lc.prod / lb.prod] ++ [i / lc.prod % lb.prod])
    (a := v 4) (b := v 10) (ℓ := 14) (by simp [hE10])
    (Sr2lnkrexG.vat (k := 4) (y := i) (by simp [hE10]) (by simp [hE10]) (hWn _ (by omega)))
    (Sr2lnkrexG.vat (k := 10) (y := lc.prod) (by simp [hE10]) (by simp [hE10])
      (hWn _ (by omega))) pc1 (hWn _ (by omega))
  set acu := i / lc.prod / lb.prod with hacu
  set abu := i / lc.prod % lb.prod with habu
  set cu := i % lc.prod with hcu
  have hacuY : acu ≤ Y := by have := Nat.div_le_self (i / lc.prod) lb.prod; omega
  have habuY : abu ≤ Y := by have := Nat.mod_lt (i / lc.prod) (show 0 < lb.prod by omega); omega
  have hcuY : cu ≤ Y := by have := Nat.mod_lt i (show 0 < lc.prod by omega); omega
  set E14 := E10 ++ [i / lc.prod] ++ [acu] ++ [abu] ++ [cu] with hE14
  have hloop := Sr2lnkrexG.prod (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E14)
    (fun g => sr2lakrfhGv Rs Ab la lb lc (grc g) (kk g) acu abu cu g)
    (Sr2lnkrexG.vat (k := 5) (y := G) (by simp [hE14, hE10]) (by simp [hE14, hE10])
      (hWm G (by omega)))
    (by have := hWm (G + 1) (by omega); push_cast at this; exact this)
    (fun g hg => by
      have e : E14 ++ [g] = [n, OUT, PB, PCX, i] ++
          [G, GRCp, KKp, GDp, lb.prod, lc.prod, i / lc.prod, acu, abu, cu, g] := by
        simp [hE14, hE10]
      rw [e]
      obtain ⟨hrl, hA1, hab, hB1, hRA, hRB, hRC⟩ := hrec g hg
      exact sr2lakrfh_gt (W := W) (S := S) (PB := PB) (D := D) (ν := ν) Rs Ab (pre := [n, OUT, PB, PCX, i])
        (by simp) (q := i / lc.prod) (K := K) (Y := Y) hla hlb hlc hla1 hlb1 hlc1 hr3 hr4 hr5 hGDP hPS
        (hgr g hg) (hgk g hg) hGRP hKKP hg hrl hA1 hab hB1 hRA hRB hRC (hkK g hg)
        ⟨hacuY, habuY, hcuY, hY, hgY g hg, hKY⟩ hW hW2)
    (fun j _ => by
      have : ∏ g ∈ range j, sr2lakrfhGv Rs Ab la lb lc (grc g) (kk g) acu abu cu g ≤ 1 :=
        Finset.prod_le_one (fun _ _ => Nat.zero_le _) fun g _ => sr2lakrfh_gv_le1 _ _ _ _ _ _ _ _ _ _ _
      exact hWn _ (by omega))
  have H := Sr2lnkrexG.lett G1 (Sr2lnkrexG.lett G2 (Sr2lnkrexG.lett G3 (Sr2lnkrexG.lett G4
    (Sr2lnkrexG.lett P1 (Sr2lnkrexG.lett P2 (Sr2lnkrexG.lett Q1 (Sr2lnkrexG.lett Q2
      (Sr2lnkrexG.lett Q3 (Sr2lnkrexG.lett Q4 hloop)))))))))
  refine H.mono ?_
  have l1 := sr2lnkrexm_ldT_mono (show i ≤ Y by omega) (show lc.prod ≤ Y by omega)
  have l2 := sr2lnkrexm_ldT_mono (show i / lc.prod ≤ Y by omega) (show lb.prod ≤ Y by omega)
  unfold sr2lakrfhTp
  omega

end G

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
# W16(a) affine kind RAM, wFrame item (d): the `Φ` fill (`ModSr2LayAffineKindRamFrPh`)

Prefix `sr2lakrfh`. `sr2lakrfh_phi_meets`: the FrX fill with the expression
`sr2lakrfhEPhi Rs Ab` writes `Seg μ' PHI F.Φ` for `F := sr2lakfFrame ent t loc D π`, from

* the context record `PCX` (`+0 G`, `+1 GRCp`, `+2 KKp`, `+3 GDp`),
* `GRC[g] = grc g` with `loc.R g = Rs[grc g]`, `loc.abu g = Ab.getD (grc g) 0`,
* `KK[g] = loc.kk g`,
* the `GD` table of `sr2lakrfh_gd_meets` (rows `3, 4, 5` are read).

Time `sr2lakrfxT F.Φ.length (sr2lakrfhTp Rs Ab Y K G)`: no space, word or address in it.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset Sr2lnkrexE

/-- `Φ` entry `i` of the frame is the expression value. -/
theorem sr2lakrfh_phi_val (ent : List IncFactor × ℕ) (loc : Sr2lakLoc) (Rs : List Sr2IncRec)
    (Ab : List ℕ) (grc : ℕ → ℕ)
    (hloc : ∀ g < (sr2lnkfUs ent).length, ∃ h : grc g < Rs.length, loc.R g = Rs[grc g] ∧
      loc.abu g = Ab.getD (grc g) 0) (i : ℕ)
    (hi : i < (sr2itPhi (sr2lnkfUs ent) loc.tabs).length) :
    ((sr2lakrfhPv Rs Ab (sr2lnkfA ent) (sr2lnkfB ent) (sr2lnkfC ent) grc loc.kk
        (sr2lnkfUs ent).length i : ℕ) : ℤ) = (sr2itPhi (sr2lnkfUs ent) loc.tabs)[i] := by
  simp only [sr2itPhi, List.getElem_map, List.getElem_range, sr2lakrfhPv, Nat.cast_prod]
  refine Finset.prod_congr rfl fun g hg => ?_
  obtain ⟨hr, hR, hab⟩ := hloc g (Finset.mem_range.mp hg)
  simp only [sr2lakrfhGv, Nat.cast_prod, Sr2lakLoc.tabs, sr2itPowTab, Sr2lakLoc.ub,
    sr2lakrfy_rec_eq hr, hR, hab]
  refine Finset.prod_congr rfl fun cc _ => ?_
  rcases sr2lkrfph_phi01 Rs[grc g] (incDigit Rs[grc g].A
      (incSplitDigit (sr2lnkfA ent) (i / (sr2lnkfC ent).prod / (sr2lnkfB ent).prod) g) cc)
      (incDigit (Ab.getD (grc g) 0)
        (incSplitDigit (sr2lnkfB ent) (i / (sr2lnkfC ent).prod % (sr2lnkfB ent).prod) g) cc)
      (incDigit Rs[grc g].B (incSplitDigit (sr2lnkfC ent) (i % (sr2lnkfC ent).prod) g) cc)
    with h | h <;> simp only [sr2lnkfA, sr2lnkfB, sr2lnkfC] at h ⊢ <;> rw [h] <;> rfl

set_option maxHeartbeats 8000000 in
/-- **The `Φ` fill.** -/
theorem sr2lakrfh_phi_meets {lim : Limits} {P : Program} {p iE iDiv iPow iLog d Dp : ℕ}
    (Rs : List Sr2IncRec) (Ab : List ℕ)
    (hp : P[p]? = some (sr2lakrfxBody iE))
    (hE : P[iE]? = some (sr2lnkrexBody 5 2 iDiv iPow iLog (sr2lakrfhEPhi Rs Ab)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) (hD : 5 + sr2lnkrexDep (sr2lakrfhEPhi Rs Ab) ≤ Dp)
    {μ : ℕ → ℤ} {ent : List IncFactor × ℕ} {t : ℕ} {loc : Sr2lakLoc} {numR numJ nP : ℕ}
    {D : Sr2lakPts numR numJ nP} {π : Fin numJ → Fin nP}
    {PCX G GRCp KKp GDp PHI PB Y K : ℕ} {grc : ℕ → ℕ}
    (hG : (sr2lnkfUs ent).length = G) (hok : Sr2lakLocOK ent loc)
    (hloc : ∀ g < G, ∃ h : grc g < Rs.length, loc.R g = Rs[grc g] ∧
      loc.abu g = Ab.getD (grc g) 0)
    (hC0 : μ (PCX + 0) = (G : ℤ)) (hC1 : μ (PCX + 1) = (GRCp : ℤ))
    (hC2 : μ (PCX + 2) = (KKp : ℤ)) (hC3 : μ (PCX + 3) = (GDp : ℤ))
    (hGR : ∀ g < G, μ (GRCp + g) = (grc g : ℤ)) (hKK : ∀ g < G, μ (KKp + g) = (loc.kk g : ℤ))
    (hgd : ∀ X < 6, ∀ g < G, μ (GDp + X * G + g) = ((sr2lakrfhDimL ent X).getD g 1 : ℤ))
    (hl1 : PCX + 8 ≤ PHI ∨ PHI + (sr2lakfFrame ent t loc D π).Φ.length ≤ PCX)
    (hl2 : GRCp + G ≤ PHI ∨ PHI + (sr2lakfFrame ent t loc D π).Φ.length ≤ GRCp)
    (hl3 : KKp + G ≤ PHI ∨ PHI + (sr2lakfFrame ent t loc D π).Φ.length ≤ KKp)
    (hl4 : GDp + 6 * G ≤ PHI ∨ PHI + (sr2lakfFrame ent t loc D π).Φ.length ≤ GDp)
    (hCP : PCX + 8 ≤ PB) (hGRP : GRCp + G ≤ PB) (hKKP : KKp + G ≤ PB) (hGDP : GDp + 6 * G ≤ PB)
    (hOP : PHI + (sr2lakfFrame ent t loc D π).Φ.length ≤ PB) (hsp : PB + Dp ≤ lim.space)
    (hkK : ∀ g < G, loc.kk g ≤ K) (hgY : ∀ g < G, grc g ≤ Y)
    (hY : (sr2lakfFrame ent t loc D π).Φ.length ≤ Y) (hKY : K + 1 ≤ Y)
    (hW : ((sr2lakrfhBw Rs Ab Y : ℕ) : ℤ) ≤ lim.word)
    (hW2 : ((lim.space + 2 * Y + 2 : ℕ) : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hCTX : (PCX : ℤ) ≤ lim.word) (hd : d + 1 < lim.depth) :
    Meets lim P p d [((sr2lakfFrame ent t loc D π).Φ.length : ℤ), (PHI : ℤ), (PB : ℤ),
        (PCX : ℤ)] μ
      (sr2lakrfxT (sr2lakfFrame ent t loc D π).Φ.length (sr2lakrfhTp Rs Ab Y K G))
      (fun _ μ' => Seg μ' PHI (sr2lakfFrame ent t loc D π).Φ ∧
        ∀ a < PB, (a < PHI ∨ PHI + (sr2lakfFrame ent t loc D π).Φ.length ≤ a) → μ' a = μ a) := by
  have hΦ : (sr2lakfFrame ent t loc D π).Φ = sr2itPhi (sr2lnkfUs ent) loc.tabs := rfl
  have hn : (sr2lakfFrame ent t loc D π).Φ.length =
      (sr2lnkfA ent).prod * (sr2lnkfB ent).prod * (sr2lnkfC ent).prod := by
    rw [hΦ, sr2itPhi_length]; rfl
  have hla : (sr2lnkfA ent).length = G := by rw [sr2lnkf_lenA, hG]
  have hlb : (sr2lnkfB ent).length = G := by rw [sr2lnkf_lenB, hG]
  have hlc : (sr2lnkfC ent).length = G := by rw [sr2lnkf_lenC, hG]
  have pos : ∀ (l : List ℕ), (∀ g, 0 < l.getD g 1) → ∀ x ∈ l, 1 ≤ x := fun l h x hx => by
    obtain ⟨g, hg, rfl⟩ := List.getElem_of_mem hx
    have := h g; rw [List.getD_eq_getElem _ _ hg] at this; exact this
  have H := sr2lakrfx_meets (lim := lim) (P := P) (p := p) (d := d) (μ := μ)
    (f := sr2lakrfhPv Rs Ab (sr2lnkfA ent) (sr2lnkfB ent) (sr2lnkfC ent) grc loc.kk G)
    (n := (sr2lakfFrame ent t loc D π).Φ.length) (OUT := PHI) (PB := PB) (CTX := PCX) (D := Dp)
    (tE := sr2lakrfhTp Rs Ab Y K G) hp hE hdiv hpow hlog hOP hD hsp hsw hCTX hd
    (fun i hi ν hν => by
      have ag : ∀ a, a < PB → (a < PHI ∨ PHI + (sr2lakfFrame ent t loc D π).Φ.length ≤ a) →
          ν a = μ a := hν
      have hgd' : ∀ X, 3 ≤ X → X < 6 → ∀ g < G,
          ν (GDp + X * G + g) = ((sr2lakrfhDimL ent X).getD g 1 : ℤ) := fun X h3 h6 g hg => by
        rw [ag _ (by nlinarith) (by
          rcases hl4 with h | h
          · left; nlinarith
          · right; omega)]
        exact hgd X h6 g hg
      refine sr2lakrfh_ephi (W := lim.word) (S := lim.space) (PB := PB) (D := Dp) (ν := ν) Rs Ab
        (n := (sr2lakfFrame ent t loc D π).Φ.length) (OUT := PHI) (G := G) (Y := Y) (K := K)
        (la := sr2lnkfA ent) (lb := sr2lnkfB ent) (lc := sr2lnkfC ent)
        (by rw [ag _ (by omega) (by omega)]; exact hC0)
        (by rw [ag _ (by omega) (by omega)]; exact hC1)
        (by rw [ag _ (by omega) (by omega)]; exact hC2)
        (by rw [ag _ (by omega) (by omega)]; exact hC3) hCP hla hlb hlc
        (pos _ (sr2lakf_A_pos ent)) (pos _ (sr2lakf_B_pos ent)) (pos _ (sr2lakf_C_pos ent))
        (fun g hg => by rw [hgd' 3 (by omega) (by omega) g hg, sr2lakrfh_dimL_A])
        (fun g hg => by rw [hgd' 4 (by omega) (by omega) g hg, sr2lakrfh_dimL_B])
        (fun g hg => by rw [hgd' 5 (by omega) (by omega) g hg, sr2lakrfh_dimL_C])
        hGDP (by omega)
        (fun g hg => by rw [ag _ (by omega) (by omega)]; exact hGR g hg)
        (fun g hg => by rw [ag _ (by omega) (by omega)]; exact hKK g hg)
        hGRP hKKP
        (fun g hg => by
          obtain ⟨hr, hR, hab⟩ := hloc g hg
          obtain ⟨-, hA, hB, habu, -, -, eA, eB, eC⟩ := hok g (by omega)
          rw [hR] at hA hB eA eC; rw [hab] at habu eB
          exact ⟨hr, hA, habu, hB, eA, eB, eC⟩)
        hkK hgY (by rw [← hn]; exact hi) (by rw [← hn]; exact hY) hKY hW hW2)
  refine H.mono le_rfl fun _ μ' h => ⟨fun i hi => ?_, h.2⟩
  rw [h.1 i hi, ← hG]
  exact sr2lakrfh_phi_val ent loc Rs Ab grc (fun g hg => hloc g (by omega)) i hi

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
# W16(a) affine kind RAM, wFrame item (d): the `GD` type table of the affine entry (`ModSr2LayAffineKindRamFrPhGa`)

Prefix `sr2lakrfh`. The constant table `sr2lakrfhTD lay M SM` (stride `NC = nTy·SM`, entry
`X·NC + rc` = component `X` of the base dims of type `rc / SM`) satisfies the hypothesis `hTD`
of `sr2lakrfh_gd_meets` at the affine entry `sr2lagEnt lay M φ`, the group codes
`sr2lakrfyGrc φ SM` and the copy counts `sr2lagKK φ` (`sr2lakrfh_td_ok`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- The base dims of type `ty` at `M`. -/
def sr2lakrfhTyD (lay : Sr2lakLay) (M ty : ℕ) : ShareDims :=
  incDimsPow ((lay.tys ty).fac.dims1 M) (lay.tys ty).fac.mult

/-- **The type table**: `TD[X·NC + rc] = X(base dims of type rc / SM)`, `NC = nTy·SM`. -/
def sr2lakrfhTD (lay : Sr2lakLay) (M SM : ℕ) : List ℕ :=
  (List.range (6 * (lay.nTy * SM))).map fun i =>
    sr2lakrfhX (i / (lay.nTy * SM)) (sr2lakrfhTyD lay M (i % (lay.nTy * SM) / SM))

theorem sr2lakrfh_X_pow (X : ℕ) (d : ShareDims) (k : ℕ) :
    sr2lakrfhX X (incDimsPow d k) = sr2lakrfhX X d ^ k := by
  rcases X with _ | _ | _ | _ | _ | _ | X <;> rfl

theorem sr2lakrfh_td_get (lay : Sr2lakLay) (M SM : ℕ) {X rc : ℕ} (hX : X < 6)
    (hrc : rc < lay.nTy * SM) :
    (sr2lakrfhTD lay M SM).getD (X * (lay.nTy * SM) + rc) 0 =
      sr2lakrfhX X (sr2lakrfhTyD lay M (rc / SM)) := by
  obtain ⟨e1, e2⟩ := sr2lakrfh_divmod (X := X) hrc
  have hlt : X * (lay.nTy * SM) + rc < 6 * (lay.nTy * SM) := by nlinarith
  unfold sr2lakrfhTD
  rw [List.getD_eq_getElem _ _ (by simpa using hlt)]
  simp only [List.getElem_map, List.getElem_range]
  rw [e1, e2]

/-- **`hTD` at the affine entry.** -/
theorem sr2lakrfh_td_ok {lay : Sr2lakLay} {M : ℕ} (hok : Sr2lagLayOK lay M) (φ : Sr2lakDig lay)
    {SM : ℕ} (hSM : ∀ β < lay.nB, sr2lagSeedCode φ β < SM) :
    ∀ g < (sr2lnkfUs (sr2lagEnt lay M φ)).length, ∀ X < 6,
      (sr2lakrfhTD lay M SM).getD (X * (lay.nTy * SM) + sr2lakrfyGrc φ SM g) 0 ^ sr2lagKK φ g =
        (sr2lakrfhDimL (sr2lagEnt lay M φ) X).getD g 1 := by
  intro g hg X hX
  rw [sr2lag_us_len] at hg
  have hlt := sr2lakrfy_grc_lt hok φ hSM hg
  obtain ⟨-, h2⟩ := sr2lakrfy_gty hok φ hSM hg
  rw [sr2lakrfh_td_get lay M SM hX hlt]
  have hd : sr2lakrfyGrc φ SM g / SM = (sr2lagGTy φ g).1 := by
    unfold sr2lakrfyGrc sr2lakrfgEnc
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt h2, zero_add]
  rw [hd]
  have hl : g < (sr2lagEnt lay M φ).1.length := by simp [sr2lagEnt, hg]
  unfold sr2lakrfhDimL
  rw [List.getD_eq_getElem _ _ (by simpa using hl)]
  simp only [List.getElem_map, sr2lagEnt, List.getElem_range]
  rw [sr2lag_dims1_scale, sr2lag_mult_scale, sr2lakrfh_X_pow, sr2lakrfhTyD, sr2lakrfh_X_pow,
    Nat.mul_comm, pow_mul]

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Planner hub: the mask guard of the root affine record (`ModSr2HubRootMask`)

Prefix `sr2hrk`. The root uses `srCert2Primary.aff` directly (not through the ledger), so the
ledger's mask guard `sr2LMaskOK` (distinct masks per section, shared F/O masks with equal
weights) is proved here at both root powers, and unpacked by `sr2lbq_maskOK` for the hBq
section lemmas (`ModSr2LayAffineKindTestsBq*`).
-/

namespace APSPResearch.Modular.SharedRows

/-- The mask guard at the main power `u = powers.1`. -/
theorem sr2hrk_maskOK_main : sr2LMaskOK srCert2Primary.aff srCert2Primary.powers.1 = true := by
  decide +kernel

/-- The mask guard at the pure power `u = powers.2`. -/
theorem sr2hrk_maskOK_pure : sr2LMaskOK srCert2Primary.aff srCert2Primary.powers.2 = true := by
  decide +kernel

/-- The mask guard at either root power. -/
theorem sr2hrk_maskOK (p : ℕ) :
    sr2LMaskOK srCert2Primary.aff
      (if p = 0 then srCert2Primary.powers.1 else srCert2Primary.powers.2) = true := by
  split_ifs
  · exact sr2hrk_maskOK_main
  · exact sr2hrk_maskOK_pure

/-- Unpacked: distinct masks per section and F/O weight consistency at either root power. -/
theorem sr2hrk_mask_facts (p : ℕ) :
    (srCert2Primary.aff.F.sites.map Prod.fst).Nodup ∧
      (srCert2Primary.aff.O.sites.map Prod.fst).Nodup ∧
      Sr2lbqCons srCert2Primary.aff.F.sites
        (sr2lklZ srCert2Primary.aff.F.weights
          (if p = 0 then srCert2Primary.powers.1 else srCert2Primary.powers.2))
        srCert2Primary.aff.O.sites
        (sr2lklZ srCert2Primary.aff.O.weights
          (if p = 0 then srCert2Primary.powers.1 else srCert2Primary.powers.2)) :=
  sr2lbq_maskOK (sr2hrk_maskOK p)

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


namespace APSPResearch.Modular.SharedRows

/-- Word bound of the E9 cells from the `vb`-style bounds. -/
theorem sr2lkrtaTj_e9le (ed : ℕ → ℕ → ℕ) (sb cj er en pool : ℕ → ℕ) (np q f B9 space : ℕ) (word : ℤ)
    (hf : f < 9) (h0 : ed q 0 ≤ B9) (h1 : ed q 1 ≤ B9) (h2 : ed q 2 ≤ B9) (h3 : ed q 3 ≤ B9)
    (h4 : sb (ed q 4) + er q * cj (ed q 4) + en q ≤ space)
    (h7 : ed q 0 * np + pool (ed q 1) ≤ B9) (h8 : ed q 2 * np + ed q 3 ≤ B9)
    (hw : ((space + B9 : ℕ) : ℤ) ≤ word) :
    ((sr2lake3E9V ed sb cj er en pool np q f : ℕ) : ℤ) ≤ word := by
  unfold sr2lake3E9V
  split_ifs <;> push_cast at hw ⊢ <;> first | omega | (interval_cases f <;> omega)

end APSPResearch.Modular.SharedRows

end
end

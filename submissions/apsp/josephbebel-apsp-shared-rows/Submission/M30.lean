module

public import Submission.M14
public import Submission.M15
public import Submission.M16
public import Submission.M18
public import Submission.M19
public import Submission.M23
public import Submission.M24
public import Submission.M28
public import Submission.M31
public import Submission.M33
public import Submission.M34
public import Submission.M35
set_option autoImplicit true
set_option maxHeartbeats 800000


/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
Parameter and numerical refinements (c) 2026 Joshua Wharton, QFEX.
Author of modifications: Joshua Wharton <joshua@qfex.com>
-/

section

/-!
# Section 4.4, the offline form: the main procedure for the layout of the statements

The input is N, D, |W|, X, Y, the rows of the wanted positions, their columns (the problem
`thinProduct []`); the output follows the input, and the free pointer follows the output. The text
`offlineMain32Body` serves all rational parameters c and θ: it reads the sizes, computes the
addresses of Y, of the two lists of indices and of the output and the free pointer, and calls
offline32 (`offlineMain32_meets`). The input in the statements of the corollaries
(`ThinInstance.input`) is laid out as the procedure expects (`offlineLayout32_input`). offline32
enters through its specification `OfflineSpec32`.
-/

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec ThreeSumApsp.WordRam

/-! ## The text -/

namespace OfflineMain32

/-- The locals of offlineMain32: the answer (the two arguments are not used), then N, D, |W|, the
product N D, the addresses of Y, of the rows, of the columns and of the output, the free pointer,
and the result of the call. -/
abbrev Ans : ℕ := 0
@[inherit_doc Ans] abbrev Size : ℕ := 2
@[inherit_doc Ans] abbrev Dim : ℕ := 3
@[inherit_doc Ans] abbrev Count : ℕ := 4
@[inherit_doc Ans] abbrev Area : ℕ := 5
@[inherit_doc Ans] abbrev MatY : ℕ := 6
@[inherit_doc Ans] abbrev Rows : ℕ := 7
@[inherit_doc Ans] abbrev Cols : ℕ := 8
@[inherit_doc Ans] abbrev Out : ℕ := 9
@[inherit_doc Ans] abbrev Free : ℕ := 10
@[inherit_doc Ans] abbrev Res : ℕ := 11

end OfflineMain32

open OfflineMain32 in
/-- offlineMain32: read the sizes, compute the addresses, call offline32, answer 1. -/
def offlineMain32Body : Stmt :=
  .set Size (M (k 0)) ;; .set Dim (M (k 1)) ;; .set Count (M (k 2)) ;;
  .set Area (v Size *' v Dim) ;; .set MatY (k 3 +' v Area) ;; .set Rows (v MatY +' v Area) ;;
  .set Cols (v Rows +' v Count) ;; .set Out (v Cols +' v Count) ;; .set Free (v Out +' v Count) ;;
  .call Proc.offline32 [v Size, v Dim, v Count, k 0, k 3, v MatY, v Rows, v Cols, v Out, v Free]
    Res ;;
  .set Ans (k 1)

/-- The free pointer: behind the input and the output. -/
def offlineFree (N D₀ w : ℕ) : ℕ := 3 + 2 * (N * D₀) + 3 * w

/-- The answers of offline32 are the wanted entries. -/
theorem map_entryN {N D₀ : ℕ} (X : Matrix (Fin N) (Fin D₀) ℤ) (Y : Matrix (Fin D₀) (Fin N) ℤ)
    (W : List (Fin N × Fin N)) :
    (((W.map fun q => (q.1 : ℕ)).zip (W.map fun q => (q.2 : ℕ))).map fun q => entryN X Y q.1 q.2)
      = W.map fun q => (X * Y) q.1 q.2 := by
  rw [List.zip_map', List.map_map]
  refine List.map_congr_left fun q _ => ?_
  simp only [Function.comp, entryN]
  rw [dif_pos ⟨q.1.isLt, q.2.isLt⟩]

/-! ## What it does -/

/-- The memory holds the input of the offline problem, without further parameters, from cell 0 on.
-/
structure OfflineLayout32 (x : ThinInstance) (μ : ℕ → ℤ) : Prop where
  cellN : μ 0 = x.N
  cellD : μ 1 = x.D
  cellW : μ 2 = x.W.length
  matX : MatAt μ 3 x.X
  matY : MatAt μ (3 + x.N * x.D) x.Y
  rows : Seg μ (3 + x.N * x.D + x.N * x.D) (x.W.map fun q => ((q.1 : ℕ) : ℤ))
  cols : Seg μ (3 + x.N * x.D + x.N * x.D + x.W.length) (x.W.map fun q => ((q.2 : ℕ) : ℤ))

/-- The input in the statements is laid out in this way. -/
theorem offlineLayout32_input (x : ThinInstance) : OfflineLayout32 x (memOf (x.input [])) :=
  ⟨rfl, rfl, rfl, thinInstance_matAt_X x [], thinInstance_matAt_Y x [], thinInstance_seg_rows x [],
    thinInstance_seg_cols x []⟩

/-- In this layout the input of offline32 stands as its specification asks, with the output behind
the input and the free pointer behind the output. -/
theorem OfflineLayout32.taskInput {x : ThinInstance} {μ : ℕ → ℤ} (h : OfflineLayout32 x μ) :
    OfflineInput32 x.X x.Y 3 (3 + x.N * x.D) (3 + x.N * x.D + x.N * x.D)
      (3 + x.N * x.D + x.N * x.D + x.W.length)
      (3 + x.N * x.D + x.N * x.D + x.W.length + x.W.length) (offlineFree x.N x.D x.W.length)
      (x.W.map fun q => (q.1 : ℕ)) (x.W.map fun q => (q.2 : ℕ)) μ := by
  have hlenI : (x.W.map fun q => (q.1 : ℕ)).length = x.W.length := List.length_map _
  have hDN : x.D * x.N = x.N * x.D := Nat.mul_comm _ _
  have hfr : offlineFree x.N x.D x.W.length = 3 + 2 * (x.N * x.D) + 3 * x.W.length := rfl
  exact
    { matX := h.matX, matY := h.matY
      rows := by simpa [SegN, List.map_map, Function.comp_def] using h.rows
      cols := by simpa [SegN, List.map_map, Function.comp_def] using h.cols
      length_eq := by simp
      rows_lt := fun I hI => by obtain ⟨q, -, rfl⟩ := List.mem_map.mp hI; exact q.1.isLt
      cols_lt := fun J hJ => by obtain ⟨q, -, rfl⟩ := List.mem_map.mp hJ; exact q.2.isLt
      rows_le := by omega, cols_le := by omega, out_le := by omega
      out_matX := Or.inr (by omega), out_matY := Or.inr (by omega)
      out_rows := Or.inr (by omega), out_cols := Or.inr (by omega) }

/-- **The main procedure** leaves the wanted entries behind the input and returns 1. -/
theorem offlineMain32_meets {lim : Limits} {P : Program} {c : ℕ} {G : RatParams}
    (hP : P[Proc.offlineMain32]? = some offlineMain32Body) (htask : OfflineSpec32 lim P c G)
    (x : ThinInstance) (hD : 1 ≤ x.D) (hN : 1 ≤ x.N) {U : ℤ} (hX : ∀ i j, |x.X i j| ≤ U)
    (hY : ∀ i j, |x.Y i j| ≤ U) (hlim : Lim31 lim G x.N x.D (offlineFree x.N x.D x.W.length) U)
    (hd : G.L (logFour x.D) + 10 ≤ lim.depth) {μ : ℕ → ℤ} (hμ : OfflineLayout32 x μ) :
    Meets lim P Proc.offlineMain32 1 [0, 0] μ (tOffline32 c G x.N x.D x.W.length + 52) fun r μ' =>
      r = 1 ∧ Seg μ' (3 + x.N * x.D + x.N * x.D + x.W.length + x.W.length)
        (x.W.map fun q => (x.X * x.Y) q.1 q.2) := by
  refine Meets.of_body hP ?_
  have hw := hlim.std.space_le
  have hconst := hlim.std.const_le
  have hspace := hlim.space
  have hfr3 := add_three_le_structEnd G x.N x.D (offlineFree x.N x.D x.W.length)
  have htaskInput := hμ.taskInput
  -- a name for the product N D
  obtain ⟨area, harea⟩ : ∃ area, area = x.N * x.D := ⟨_, rfl⟩
  rw [← harea] at htaskInput ⊢
  have hmul : (x.N : ℤ) * (x.D : ℤ) = area := by rw [harea]; push_cast; rfl
  have hfr : offlineFree x.N x.D x.W.length
      = 3 + area + area + x.W.length + x.W.length + x.W.length := by
    rw [harea]
    unfold offlineFree
    omega
  -- Size := mem[0] ; Dim := mem[1] ; Count := mem[2] ; Area := Size * Dim
  light_set x.N using hμ.cellN
  light_set x.D using hμ.cellD
  light_set x.W.length using hμ.cellW
  light_set area using hmul
  -- MatY := 3 + Area ; Rows := MatY + Area ; Cols := Rows + Count ; Out := Cols + Count
  light_set (3 + area : ℕ)
  light_set (3 + area + area : ℕ)
  light_set (3 + area + area + x.W.length : ℕ)
  light_set (3 + area + area + x.W.length + x.W.length : ℕ)
  -- Free := Out + Count
  light_set (offlineFree x.N x.D x.W.length : ℕ) using hfr
  -- Res := offline32(Size, Dim, Count, 0, 3, MatY, Rows, Cols, Out, Free)
  have hDN : x.D * x.N = area := by rw [harea, Nat.mul_comm]
  have hspec := htask x.N x.D 3 (3 + area) (3 + area + area) (3 + area + area + x.W.length)
    (3 + area + area + x.W.length + x.W.length) (offlineFree x.N x.D x.W.length) x.X x.Y U 0 μ
    (x.W.map fun q => (q.1 : ℕ)) (x.W.map fun q => (q.2 : ℕ))
    { one_le_D := hD, one_le_N := hN, lim := hlim, absX := hX, absY := hY
      belowX := by omega, belowY := by omega } htaskInput
  simp only [List.length_map, map_entryN] at hspec
  light_call (hspec _ (by omega)) with r μ' ⟨hanswers, -⟩
  -- Ans := 1
  light_set 1
  exact ⟨by simp, hanswers⟩

end Light.Sec4

end
end

section

/-!
# Theorem 30, the offline form (9), on the word RAM

From the specifications of preCore and queryAt to Items.Theorem_30_wanted, for any program that
holds wantedCore and wantedMain at their numbers (`theorem_30_wanted_of`). The light program solves
the problem (`wanted_topSolves`) for four reasons, one lemma each: the trusted input is laid out as
wantedMain expects (`wantedLayout_input`), the time is `O((9))` (`exists_tWantedCore_le`), the block
starts at an address that is polynomial in N (`wantedB0_le`), and the numbers of the input fit in a
word (`abs_wanted_input_le`).
-/

public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec ThreeSumApsp.WordRam

/-- A list of positions without repetitions has at most N² members. -/
theorem length_le_sq {N : ℕ} {W : List (Fin N × Fin N)} (h : W.Nodup) : W.length ≤ N * N := by
  simpa using h.length_le_card

/-- **The time** of the main procedure is `O((9))`: the preprocessing is within (8), and each of the
w rounds is within the cost of a query. -/
theorem exists_tWantedCore_le (c0 : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : Sec2.Par) (t w : ℕ), Hyp30 p t →
    ((tWantedCore c0 p t w + 70 : ℕ) : ℝ) ≤ C * cost9 p.L p.m t p.N w := by
  obtain ⟨A, hA, hpre⟩ := exists_tPreCore_le c0
  obtain ⟨B, hB, hquery⟩ := exists_tQueryAt_le
  refine ⟨A + B + 86, by positivity, fun p t w h => ?_⟩
  have hpre := hpre p t h
  have hquery := hquery p t h
  have hone8 := one_le_cost8 p.L p.m t p.N h.L_ge h.N_ge
  have honeQ := one_le_costQuery (t := t) h.m_pos h.L_ge
  have hrounds : (w : ℝ) * ((tQueryAt p.L p.m t : ℝ) + 24)
      ≤ (w : ℝ) * ((B + 24) * costQuery p.L p.m t) :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg w)
  have hwQ : 0 ≤ (w : ℝ) * costQuery p.L p.m t := mul_nonneg (Nat.cast_nonneg w) (by linarith)
  have hAwQ := mul_nonneg hA hwQ
  have hB8 : 0 ≤ B * cost8 p.L p.m t p.N := mul_nonneg hB (by linarith)
  -- tPreCore + w (tQueryAt + 24) + 86 ≤ (A + 86) (8) + (B + 24) w (query cost)
  rw [Theorem30.cost9_eq]
  unfold tWantedCore
  push_cast
  linarith [hpre, hrounds, hone8, hwQ, hAwQ, hB8]

/-- The trusted input of the offline form, with D = 4^m, is laid out as wantedMain expects. -/
theorem wantedLayout_input {N U : ℕ} (m L t : ℕ) (X : Matrix (Fin N) (Fin (D m)) ℤ)
    (Y : Matrix (Fin (D m)) (Fin N) ℤ) (bX : ∀ i j, |X i j| ≤ (U : ℤ))
    (bY : ∀ i j, |Y i j| ≤ (U : ℤ)) (W : List (Fin N × Fin N)) (nd : W.Nodup) :
    WantedLayout m L t X Y W (memOf
      ((⟨⟨N, D m, U, X, Y, bX, bY⟩, W, nd⟩ : ThinInstance).input [(m : ℤ), (L : ℤ), (t : ℤ)])) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, thinInstance_matAt_X _ _, thinInstance_matAt_Y _ _,
    thinInstance_seg_rows _ _, thinInstance_seg_cols _ _⟩

/-- **The block** starts at an address that is polynomial in N. -/
theorem wantedB0_le {N m w : ℕ} (hD : D m ≤ N) (hw : w ≤ N * N) :
    wantedB0 N m w ≤ 10 * (N + 1) ^ 3 := by
  have harea : N * D m ≤ N * N := Nat.mul_le_mul_left _ hD
  have hcube : 6 + 5 * (N * N) ≤ 10 * (N + 1) ^ 3 := by
    have : (N + 1) ^ 3 = N * N * N + 3 * (N * N) + 3 * N + 1 := by ring
    omega
  simp only [wantedB0, wantedOut]
  omega

/-- **The numbers of the input fit in a word** of the limits of Theorem 30, if the block starts
behind them. -/
theorem abs_wanted_input_le (x : ThinInstance) {m L t c b0 : ℕ} (hmL : m ≤ L) (ht : t ≤ m)
    (hU : x.U = x.N ^ c) (hN : x.N ≤ b0) (hD : x.D ≤ b0) (hW : x.W.length ≤ b0) :
    ∀ v ∈ x.input [(m : ℤ), (L : ℤ), (t : ℤ)], |v| ≤ (lim30 ⟨L, m, x.N⟩ t b0 c).word := by
  exact abs_thinInstance_input_le (cast_le_word30 _ t b0 c (Or.inl hN))
    (cast_le_word30 _ t b0 c (Or.inl hD)) (cast_le_word30 _ t b0 c (Or.inl hW))
    (hU ▸ pow_le_word30 ⟨L, m, x.N⟩ t b0 c) (abs_params_le_word30 x.N b0 c hmL ht)

/-- **The offline form of Theorem 30 as a light program.** -/
theorem wanted_topSolves {P : Program} {c0 : ℕ} (h56 : P[Proc.wantedCore]? = some wantedCoreBody)
    (h57 : P[Proc.wantedMain]? = some wantedMainBody) (hpre : ∀ lim, PreCoreSpec lim P c0)
    (hq : ∀ lim, QueryAtSpec lim P) : ∃ C : ℝ, 0 ≤ C ∧ ∀ c m L t : ℕ,
    ProgramSolves (thinProduct [(m : ℤ), (L : ℤ), (t : ℤ)]) P Proc.wantedMain false 9 (20 + 2 * c)
      (fun x => Items.theorem30Dom c m L t x.toThinPair)
      (fun x => C * cost9 L m t x.N x.W.length) := by
  obtain ⟨C, hC, htime⟩ := exists_tWantedCore_le c0
  refine ⟨C, hC, fun c m L t => ?_⟩
  rintro ⟨⟨N, D', U, X, Y, bX, bY⟩, W, nd⟩ ⟨hm, hD, hL, ht, hN, hU⟩
  simp only at hD hN hU bX bY
  subst hD hU
  have hyp : Hyp30 ⟨L, m, N⟩ t := ⟨hm, hL, ht, hN⟩
  have hDN : D m ≤ N := hyp.D_le_N
  have hb0 := wantedB0_le hDN (length_le_sq nd)
  obtain ⟨b0, hblock⟩ : ∃ b0, b0 = wantedB0 N m W.length := ⟨_, rfl⟩
  rw [← hblock] at hb0
  have bX' : ∀ i j, |X i j| ≤ (N : ℤ) ^ c := fun i j => by exact_mod_cast bX i j
  have bY' : ∀ i j, |Y i j| ≤ (N : ℤ) ^ c := fun i j => by exact_mod_cast bY i j
  obtain ⟨σ', n, hexec, hn, -, hanswers⟩ := (wantedMain_meets (lim := lim30 ⟨L, m, N⟩ t b0 c) h57
    (wantedCore_spec h56 (hpre _) (hq _)) (by omega : m ≤ L) ht bX' bY'
    (hblock ▸ lim30_ok ⟨L, m, N⟩ t b0 c) (by change L + 9 ≤ L + 10; omega)
    (wantedLayout_input m L t X Y bX bY W nd)).main (by change 0 < L + 10; omega)
      (le_trans (Nat.cast_le.2 (by omega)) (htime ⟨L, m, N⟩ t W.length hyp))
  refine ⟨_, σ', n, hexec, hn, ?_, small_lim30 hyp b0 c hb0, rfl, fun i hi => ?_⟩
  · have hNb : N ≤ N * D m := Nat.le_mul_of_pos_right _ (by unfold D; positivity)
    simp only [wantedB0, wantedOut] at hblock
    exact abs_wanted_input_le _ (by omega) ht rfl (by change N ≤ b0; omega)
      (by change D m ≤ b0; omega)
      (by change W.length ≤ b0; omega)
  · -- the answer stands behind the input
    have hcell := hanswers i (by simpa using hi)
    rw [List.getElem_map] at hcell
    exact (congrArg (fun a => σ'.mem (a + i))
      ((length_thinInstance_input _ _).trans rfl)).trans hcell

/-- **Theorem 30, the offline form, on the word RAM**, for any program that holds the routines. -/
theorem theorem_30_wanted_of {P : Program} {c0 : ℕ}
    (h56 : P[Proc.wantedCore]? = some wantedCoreBody)
    (h57 : P[Proc.wantedMain]? = some wantedMainBody) (hpre : ∀ lim, PreCoreSpec lim P c0)
    (hq : ∀ lim, QueryAtSpec lim P) : Items.Theorem_30_wanted := by
  obtain ⟨C, -, hsolves⟩ := wanted_topSolves h56 h57 hpre hq
  intro c
  refine ⟨compileProgram P Proc.wantedMain false, slopeOf P false 9 (20 + 2 * c) 2,
    (timeConst P false : ℝ) * (C + 1), fun m L t => ?_⟩
  refine solves_of_programSolves_scaled (hsolves c m L t) (fun x => by simp [thinProduct]) ?_
  rintro x ⟨hm, -, hL, -, hN, -⟩
  -- (9) is at least (8), which is at least 1
  rw [Theorem30.cost9_eq]
  have hone8 := one_le_cost8 L m t x.N hL hN
  have honeQ := one_le_costQuery (t := t) hm hL
  have hwQ : (0 : ℝ) ≤ (x.W.length : ℝ) * costQuery L m t :=
    mul_nonneg (Nat.cast_nonneg _) (by linarith)
  linarith

end Light.Sec4

end
end

section

/-!
# Section 4.4, the offline form as a light program

Sections 4.1 and 4.4. The routine offline32 preprocesses the two matrices and then asks one query
for each wanted position. Its parameters c = a/b, θ = p/q and the threshold m₀ are part of the
program text (`RatParams`). This file passes from the specification of the routine to a statement
about the light program on the input of the problem (`programSolves_of_costsWithin`), with the
regime and the two bounds as parameters: for a set `dom` of instances and functions `Tp`, `Tq` such
that on `dom` the two cost expressions of Theorem 30 are at most `C Tp` and `C Tq`, the wanted
entries are computed in time `O(Tp + |W| Tq)`. The offline statements of Section 4 (Corollaries 26
and 32, Theorem 25) are instances; the compiler takes the statement to the word RAM in
`solves_of_costsWithin`.
-/

public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec ThreeSumApsp.WordRam

/-- **The offline form as a light program**: on the regime the wanted entries are computed in time
O(Tp + |W| Tq). -/
theorem programSolves_of_costsWithin {P : Program} {c0 : ℕ} (G : RatParams) {C : ℝ} (hC : 0 ≤ C)
    (e : ℕ) (dom : ThinInstance → Prop) (Tp Tq : ThinInstance → ℝ)
    (hdom : ∀ x, dom x → x.U = x.N ^ e ∧ CostsWithin G C x.N x.D (Tp x) (Tq x))
    (hmain : P[Proc.offlineMain32]? = some offlineMain32Body)
    (htask : ∀ lim, OfflineSpec32 lim P c0 G) :
    ∃ (A : ℝ) (s k : ℕ), ProgramSolves (thinProduct []) P Proc.offlineMain32 false s k dom
      (fun x => A * (Tp x + (x.W.length : ℝ) * Tq x)) := by
  obtain ⟨A, hA⟩ := exists_tOffline32_le G hC c0 70
  refine ⟨A, slopeExp31 G, 20 + 2 * e, fun x hx => ?_⟩
  obtain ⟨hU, hc⟩ := hdom x hx
  have hN1 := hc.one_le_N
  have hD := hc.one_le_D
  -- the limits
  obtain ⟨fr, hfr⟩ : ∃ fr, fr = offlineFree x.N x.D x.W.length := ⟨_, rfl⟩
  have hfre : fr = 3 + 2 * (x.N * x.D) + 3 * x.W.length := hfr
  have hlim := lim31_ok G x.N x.D fr e
  obtain ⟨hdepth, hNe⟩ := lim31_facts G x.N x.D fr e
  have hfr3 := add_three_le_structEnd G x.N x.D fr
  have hword : ∀ z : ℕ, z ≤ fr → (z : ℤ) ≤ (lim31 G x.N x.D fr e).word :=
    fun _ hz => lim31_natCast_le G x.N x.D fr e hz
  have hNfr : x.N ≤ fr := by have := Nat.le_mul_of_pos_right x.N hD; omega
  have hDfr : x.D ≤ fr := by have := Nat.le_mul_of_pos_left x.D hN1; omega
  have hUe : (x.U : ℤ) = (x.N : ℤ) ^ e := by rw [hU]; push_cast; rfl
  -- the run of the program
  obtain ⟨σ', n, hexec, hn, -, hanswers⟩ := (offlineMain32_meets hmain (htask _) x hD hN1
    (fun i j => hUe ▸ x.boundX i j) (fun i j => hUe ▸ x.boundY i j) (hfr ▸ hlim) hdepth
    (offlineLayout32_input x)).main (by omega)
      (le_trans (by push_cast; linarith) (hA x.W.length hc))
  refine ⟨_, σ', n, hexec, hn,
    abs_thinInstance_input_le (hword _ hNfr) (hword _ hDfr) (hword _ (by omega)) (hUe ▸ hNe)
      (by simp),
    small_lim31 e hD hc.D_le_N (hfr ▸ blockAt_le hD hc.D_le_N (length_le_sq x.nodup)) hc.hyp,
    rfl, fun i hi => ?_⟩
  have hcell := hanswers i (by simpa using hi)
  rw [List.getElem_map] at hcell
  exact (congrArg (fun a => σ'.mem (a + i))
    ((length_thinInstance_input x []).trans rfl)).trans hcell

end Light.Sec4

end
end

section

/-!
# Section 4.4, the data structure as a light program

Section 4.4. The programs hold rational parameters c = a/b, θ = p/q and a threshold m₀. They are a
data structure for the entries of a thin matrix product (`programIsDataStructure_of_costsWithin`),
on every domain of inputs and for all bounds Tp (preprocessing time and space) and Tq (query time)
that dominate the two cost expressions (8) and L ∑ α_d of Theorem 30 at these parameters. The regime
and the bounds are parameters, so that the statements of Section 4 about data structures
(Corollaries 26 and 31, Theorem 24) are instances; the compiler takes the statement to the word RAM
in `isDataStructure_of_costsWithin`.
-/

public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec ThreeSumApsp.WordRam

/-- A quantity that is at most a t + 40 is at most A t, if a + 40 ≤ A and t ≥ 1. -/
private theorem le_mul_of_le_mul_add {A a z t : ℝ} (ht : 1 ≤ t) (ha : a + 40 ≤ A)
    (hz : z ≤ a * t + 40) : z ≤ A * t := by
  have h1 : (a + 40) * t ≤ A * t := mul_le_mul_of_nonneg_right ha (by linarith)
  linarith

/-- **Word size**: with the free pointer behind the input, the limits are polynomial in N, and N and
all numbers of the input fit in a word. -/
theorem lim31_thinPair (G : RatParams) {C tp tq : ℝ} {e : ℕ} {x : ThinPair} (hU : x.U = x.N ^ e)
    (hc : CostsWithin G C x.N x.D tp tq) :
    Small (slopeExp31 G) (20 + 2 * e) [x.N, x.D] (lim31 G x.N x.D (inputEnd x.N x.D) e) ∧
      (x.N : ℤ) ≤ (lim31 G x.N x.D (inputEnd x.N x.D) e).word ∧
      ∀ v ∈ x.input [], |v| ≤ (lim31 G x.N x.D (inputEnd x.N x.D) e).word := by
  have hN1 := hc.one_le_N
  have hD := hc.one_le_D
  have hDN := hc.D_le_N
  have hfr : inputEnd x.N x.D = 2 + x.N * x.D + x.N * x.D := rfl
  have hb0 : blockAt x.N x.D (inputEnd x.N x.D) ≤ 10 * (x.N + 1) ^ 3 := by
    refine le_trans ?_ (blockAt_le (w := 0) hD hDN (Nat.zero_le _))
    unfold blockAt
    omega
  have hNfr : x.N ≤ inputEnd x.N x.D := by have := Nat.le_mul_of_pos_right x.N hD; omega
  have hDfr : x.D ≤ inputEnd x.N x.D := by have := Nat.le_mul_of_pos_left x.D hN1; omega
  have hUe : (x.U : ℤ) = (x.N : ℤ) ^ e := by rw [hU]; push_cast; rfl
  exact ⟨small_lim31 e hD hDN hb0 hc.hyp, lim31_natCast_le G _ _ _ _ hNfr,
    abs_thinPair_input_le (lim31_natCast_le G _ _ _ _ hNfr) (lim31_natCast_le G _ _ _ _ hDfr)
      (hUe ▸ (lim31_facts G x.N x.D _ e).2) (by simp)⟩

/-- **The programs with rational parameters are a data structure**, on every domain and for all
bounds that dominate the costs of Theorem 30. -/
theorem programIsDataStructure_of_costsWithin {P : Program} {c0 : ℕ} (G : RatParams) {C : ℝ}
    (hC : 0 ≤ C) (e : ℕ) (dom : ThinPair → Prop) (Tp Tq : ThinPair → ℝ)
    (hdom : ∀ x, dom x → x.U = x.N ^ e ∧ CostsWithin G C x.N x.D (Tp x) (Tq x))
    (hpreMain : P[Proc.preMain31]? = some preMain31Body)
    (hqueryMain : P[Proc.queryMain31]? = some queryMain31Body)
    (hpre : ∀ lim, PreSpec31 lim P c0 G) (hq : ∀ lim, QuerySpec31 lim P G) :
    ∃ (A : ℝ) (s k : ℕ), ProgramIsDataStructure P Proc.preMain31 Proc.queryMain31 s k [] dom
      (fun x => A * Tp x) (fun x => A * Tp x) (fun x => A * Tq x) := by
  obtain ⟨Ap, hAp0, hAp⟩ := exists_tPre31_le G hC c0
  obtain ⟨Aq, hAq0, hAq⟩ := exists_tQuery31_le G hC
  obtain ⟨As, hAs0, hAs⟩ := exists_structEnd_sub_le G hC
  obtain ⟨Ad, hAd0, hAd⟩ := exists_lim31_depth_le G hC
  refine ⟨Ap + Aq + As + Ad + 40, slopeExp31 G, 20 + 2 * e, fun x hx => ?_⟩
  obtain ⟨hU, hc⟩ := hdom x hx
  have hN1 := hc.one_le_N
  have hD := hc.one_le_D
  have hTp := hc.one_le_pre
  have hTq := hc.one_le_query
  obtain ⟨hsmall, hNword, hinput⟩ := lim31_thinPair G hU hc
  beta_reduce
  have hlim := lim31_ok G x.N x.D (inputEnd x.N x.D) e
  have hdepth := (lim31_facts G x.N x.D (inputEnd x.N x.D) e).1
  have hUe : (x.U : ℤ) = (x.N : ℤ) ^ e := by rw [hU]; push_cast; rfl
  have bX : ∀ i j, |x.X i j| ≤ (x.N : ℤ) ^ e := fun i j => hUe ▸ x.boundX i j
  have bY : ∀ i j, |x.Y i j| ≤ (x.N : ℤ) ^ e := fun i j => hUe ▸ x.boundY i j
  refine ⟨lim31 G x.N x.D (inputEnd x.N x.D) e, InputReady31 G x.X x.Y, hsmall, hNword, hinput,
    mul_nonneg (by positivity) (by linarith), ?_, ?_, ?_, ?_⟩
  · -- space: the cells of the structure behind the input
    have hcells := hAs (inputEnd x.N x.D) hc
    have hfr3 := add_three_le_structEnd G x.N x.D (inputEnd x.N x.D)
    have hlen : (x.input []).length = inputEnd x.N x.D := length_thinPair_input x []
    rw [hlen, lim31_space, show structEnd G x.N x.D (inputEnd x.N x.D)
      = inputEnd x.N x.D + (structEnd G x.N x.D (inputEnd x.N x.D) - inputEnd x.N x.D) by omega]
    push_cast
    linarith [le_mul_of_le_mul_add (A := Ap + Aq + As + Ad + 40) (a := As) hTp (by linarith)
      (hcells.trans (by linarith))]
  · -- depth
    exact le_mul_of_le_mul_add (a := Ad) hTp (by linarith)
      ((hAd (inputEnd x.N x.D) e hc).trans (by linarith))
  · -- the preprocessing
    exact (preMain31_meets hpreMain (hpre _) hD hN1 x.X x.Y ((x.N : ℤ) ^ e) bX bY hlim (by omega) _
      (thinPair_cellN x []) (thinPair_cellD x []) (thinPair_matAt_X x [])
      (thinPair_matAt_Y x [])).main (by omega)
        (le_mul_of_le_mul_add (a := Ap) hTp (by linarith) (by push_cast; linarith [hAp hc]))
  · -- a query
    exact AnswersQueries.of_meets (by omega)
      (le_mul_of_le_mul_add (a := Aq) hTq (by linarith) (by push_cast; linarith [hAq hc]))
      fun μ' hM I J => queryMain31_meets hqueryMain (hq _) hD x.X x.Y ((x.N : ℤ) ^ e) bX bY hlim
        (by omega) μ' hM I J

end Light.Sec4

end
end

section

/-!
# Theorem 30 on the word RAM: the two main procedures for the trusted layout

The trusted layout of the input, the one in the statement of the theorem (`ThinPair.input`), is N,
D, m, L, t, X, Y (`Layout`, `layout_input`). The main procedure of the preprocessing reads the sizes
and calls preCore with the block of the data structure right behind the input (`preMain_meets`); the
main procedure of a query reads N and D, computes the address of the block and calls queryAt
(`queryMain_meets`); between them the memory satisfies `DS`. `Meets.main` and
`AnswersQueries.of_meets` pass from the procedures to the outermost statement.

Time, space and the nesting of calls are within a constant times the expressions of the theorem
(`exists_bounds30`, from `exists_tPreCore_le`, `exists_tQueryAt_le`, `exists_top_sub_le`), the
limits `lim30` suffice and are polynomial in N (`lim30_ok`, `small_lim30`), and the numbers of the
input fit in a word (`abs_input_le`). This makes the light program a data structure (`top30`). The
compiler (`isDataStructure_of_program_scaled`) then gives Items.Theorem_30 for every program that
holds the two main procedures at their numbers and meets the specifications of preCore and queryAt
(`theorem_30_of`).
-/

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec ThreeSumApsp.WordRam

abbrev Proc.preMain : ℕ := 81
abbrev Proc.queryMain : ℕ := 80

namespace Thm30

/-- The locals of the two main procedures: the answer, which in a query is at first the row I, and
the column J; then N, D, the product N D, and in preMain the address of Y.  The last local is the
address of the block. -/
abbrev Ans : ℕ := 0
@[inherit_doc Ans] abbrev Col : ℕ := 1
@[inherit_doc Ans] abbrev Size : ℕ := 2
@[inherit_doc Ans] abbrev Dim : ℕ := 3
@[inherit_doc Ans] abbrev Area : ℕ := 4
@[inherit_doc Ans] abbrev MatY : ℕ := 5
@[inherit_doc Ans] abbrev Block : ℕ := 6
@[inherit_doc Ans] abbrev QBlock : ℕ := 5

end Thm30

open Thm30 in
/-- preMain (its two arguments are not used): read the sizes, compute the two addresses, call
preCore. -/
def preMainBody : Stmt :=
  .set Size (M (k 0)) ;; .set Dim (M (k 1)) ;; .set Area (v Size *' v Dim) ;;
  .set MatY (k 5 +' v Area) ;; .set Block (v MatY +' v Area) ;;
  .call Proc.preCore [M (k 3), M (k 2), M (k 4), v Size, v Dim, k 5, v MatY, v Block] Ans

open Thm30 in
/-- queryMain(I, J): read the sizes, compute the address of the block, call queryAt. -/
def queryMainBody : Stmt :=
  .set Size (M (k 0)) ;; .set Dim (M (k 1)) ;; .set Area (v Size *' v Dim) ;;
  .set QBlock (k 5 +' v Area +' v Area) ;;
  .call Proc.queryAt [v Ans, v Col, v QBlock] Ans

namespace Thm30

/-- The base address of the block of the data structure: the length of the input. -/
def blockBase (N m : ℕ) : ℕ := 5 + N * D m + N * D m

/-- The memory holds the input of the preprocessing, with D = 4^m, from cell 0 on. -/
structure Layout {N : ℕ} (m L t : ℕ) (X : Matrix (Fin N) (Fin (D m)) ℤ)
    (Y : Matrix (Fin (D m)) (Fin N) ℤ) (μ : ℕ → ℤ) : Prop where
  cellN : μ 0 = N
  cellD : μ 1 = D m
  cellm : μ 2 = m
  cellL : μ 3 = L
  cellt : μ 4 = t
  matX : MatAt μ 5 X
  matY : MatAt μ (5 + N * D m) Y

/-- **The memory holds the data structure for X and Y**: the two sizes that a query reads, and the
block behind the input. -/
structure DS {N : ℕ} (m L t : ℕ) (hmL : m ≤ L) (X : Matrix (Fin N) (Fin (D m)) ℤ)
    (Y : Matrix (Fin (D m)) (Fin N) ℤ) (μ : ℕ → ℤ) : Prop where
  cellN : μ 0 = N
  cellD : μ 1 = D m
  ready : DSReady ⟨L, m, N⟩ t hmL 5 (5 + N * D m) (blockBase N m) X Y μ

end Thm30

open Thm30

section
variable {lim : Limits} {P : Program} {N m L t : ℕ} {hmL : m ≤ L}
  {X : Matrix (Fin N) (Fin (D m)) ℤ} {Y : Matrix (Fin (D m)) (Fin N) ℤ} {U : ℤ} {μ : ℕ → ℤ}

/-- **The main procedure of the preprocessing** builds the data structure behind the input. -/
theorem preMain_meets {c : ℕ} (hP : P[Proc.preMain]? = some preMainBody)
    (hcore : PreCoreSpec lim P c) (ht : t ≤ m) (hX : ∀ i j, |X i j| ≤ U) (hY : ∀ i j, |Y i j| ≤ U)
    (hlim : Lim30 lim ⟨L, m, N⟩ t (blockBase N m) U) (hd : L + 8 ≤ lim.depth)
    (hμ : Layout m L t X Y μ) :
    Meets lim P Proc.preMain 1 [0, 0] μ (tPreCore c ⟨L, m, N⟩ t + 46) fun _ μ' =>
      DS m L t hmL X Y μ' := by
  refine Meets.of_body hP ?_
  light_facts hlim hlim.std
  have htop := base_add_lt_top ⟨L, m, N⟩ t (blockBase N m)
  -- a name for the product N D
  obtain ⟨area, harea⟩ : ∃ area, area = N * D m := ⟨_, rfl⟩
  have hmul : (N : ℤ) * (D m : ℤ) = area := by rw [harea]; push_cast; rfl
  have hb0 : blockBase N m = 5 + area + area := by rw [harea]; rfl
  -- Size := mem[0] ; Dim := mem[1] ; Area := Size * Dim
  light_set N using hμ.cellN
  light_set (D m) using hμ.cellD
  light_set area using hmul
  -- MatY := 5 + Area ; Block := MatY + Area
  light_set (5 + area : ℕ)
  light_set (blockBase N m : ℕ) using hb0
  -- Ans := preCore(mem[3], mem[2], mem[4], Size, Dim, 5, MatY, Block)
  refine Ends.callTo (hcore ⟨L, m, N⟩ t hmL 5 (5 + area) (blockBase N m) X Y U μ ht hlim hX hY
    hμ.matX (harea ▸ hμ.matY) (by change 5 + N * D m ≤ _; omega)
    (by change 5 + area + D m * N ≤ _; rw [Nat.mul_comm (D m) N]; omega) _
      (by change 2 + (L + 6) ≤ lim.depth; omega)) ?_
    (ha := by light_side [hμ.cellm, hμ.cellL, hμ.cellt, Sec2.Par.D])
  rintro r μ' ⟨hready, hsame⟩
  subst harea
  exact ⟨(hsame 0 (Or.inl (by omega))).trans hμ.cellN, (hsame 1 (Or.inl (by omega))).trans hμ.cellD,
    hready⟩

/-- **The main procedure of a query** returns the entry and keeps the data structure. -/
theorem queryMain_meets (hP : P[Proc.queryMain]? = some queryMainBody) (hq : QueryAtSpec lim P)
    (ht : t ≤ m) (hX : ∀ i j, |X i j| ≤ U) (hY : ∀ i j, |Y i j| ≤ U)
    (hlim : Lim30 lim ⟨L, m, N⟩ t (blockBase N m) U) (hd : 4 ≤ lim.depth) (hμ : DS m L t hmL X Y μ)
    (I J : Fin N) :
    Meets lim P Proc.queryMain 1 [((I : ℕ) : ℤ), ((J : ℕ) : ℤ)] μ (tQueryAt L m t + 26) fun r μ' =>
      r = (X * Y) I J ∧ DS m L t hmL X Y μ' := by
  refine Meets.of_body hP ?_
  light_facts hlim hlim.std
  have htop := base_add_lt_top ⟨L, m, N⟩ t (blockBase N m)
  have hscratch := wd_ge ⟨L, m, N⟩ (blockBase N m)
  obtain ⟨area, harea⟩ : ∃ area, area = N * D m := ⟨_, rfl⟩
  have hmul : (N : ℤ) * (D m : ℤ) = area := by rw [harea]; push_cast; rfl
  have hb0 : blockBase N m = 5 + area + area := by rw [harea]; rfl
  -- Size := mem[0] ; Dim := mem[1] ; Area := Size * Dim
  light_set N using hμ.cellN
  light_set (D m) using hμ.cellD
  light_set area using hmul
  -- QBlock := 5 + Area + Area
  light_set (blockBase N m : ℕ) using hb0
  -- Ans := queryAt(I, J, QBlock)
  light_call (hq ⟨L, m, N⟩ t hmL 5 (5 + N * D m) (blockBase N m) X Y U μ I J ht hlim hX hY
    hμ.ready _ (by omega)) with r μ' ⟨hr, hready, hsame⟩
  exact ⟨by simpa using hr, (hsame 0 (Or.inl (by omega))).trans hμ.cellN,
    (hsame 1 (Or.inl (by omega))).trans hμ.cellD, hready⟩

end

/-- The trusted input of the preprocessing, with D = 4^m, is laid out as preMain expects. -/
theorem layout_input {N U : ℕ} (m L t : ℕ) (X : Matrix (Fin N) (Fin (D m)) ℤ)
    (Y : Matrix (Fin (D m)) (Fin N) ℤ) (bX : ∀ i j, |X i j| ≤ (U : ℤ))
    (bY : ∀ i j, |Y i j| ≤ (U : ℤ)) :
    Layout m L t X Y
      (memOf ((⟨N, D m, U, X, Y, bX, bY⟩ : ThinPair).input [(m : ℤ), (L : ℤ), (t : ℤ)])) :=
  ⟨rfl, rfl, rfl, rfl, rfl, thinPair_matAt_X _ _, thinPair_matAt_Y _ _⟩

/-- **The numbers of the input fit in a word** of the limits of Theorem 30, if the block starts
behind them. -/
theorem abs_input_le (x : ThinPair) {m L t c b : ℕ} (hmL : m ≤ L) (ht : t ≤ m) (hU : x.U = x.N ^ c)
    (hN : x.N ≤ b) (hD : x.D ≤ b) :
    (x.N : ℤ) ≤ (lim30 ⟨L, m, x.N⟩ t b c).word ∧
      ∀ v ∈ x.input [(m : ℤ), (L : ℤ), (t : ℤ)], |v| ≤ (lim30 ⟨L, m, x.N⟩ t b c).word := by
  exact ⟨cast_le_word30 _ t b c (Or.inl hN), abs_thinPair_input_le
    (cast_le_word30 _ t b c (Or.inl hN))
    (cast_le_word30 _ t b c (Or.inl hD)) (hU ▸ pow_le_word30 ⟨L, m, x.N⟩ t b c)
    (abs_params_le_word30 x.N b c hmL ht)⟩

/-- **The block** starts at an address that is polynomial in N. -/
theorem b0_le {N m : ℕ} (hD : D m ≤ N) : blockBase N m ≤ 10 * (N + 1) ^ 3 := by
  have harea : N * D m ≤ N * N := Nat.mul_le_mul_left _ hD
  have hcube : (N + 1) ^ 3 = N * N * N + 3 * (N * N) + 3 * N + 1 := by ring
  simp only [blockBase]
  omega

/-- The time of the two main procedures, the length of the block and the nesting of calls are at
most C times the expressions of Theorem 30. -/
structure Bounds30 (c0 : ℕ) (C : ℝ) (p : Sec2.Par) (t : ℕ) : Prop where
  pre : ((tPreCore c0 p t + 50 : ℕ) : ℝ) ≤ C * cost8 p.L p.m t p.N
  query : ((tQueryAt p.L p.m t + 30 : ℕ) : ℝ) ≤ C * costQuery p.L p.m t
  block : ∀ b, ((top p t b - b : ℕ) : ℝ) ≤ C * cost8 p.L p.m t p.N
  depth : ((p.L + 10 : ℕ) : ℝ) ≤ C * cost8 p.L p.m t p.N

/-- **Time and space** are within a constant times the expressions of Theorem 30. -/
theorem exists_bounds30 (c0 : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : Sec2.Par) (t : ℕ), Hyp30 p t → Bounds30 c0 C p t := by
  obtain ⟨A, hA, hpre⟩ := exists_tPreCore_le c0
  obtain ⟨B, hB, hquery⟩ := exists_tQueryAt_le
  obtain ⟨S, hS, hblock⟩ := exists_top_sub_le
  refine ⟨A + B + S + 50, by positivity, fun p t h => ?_⟩
  have hpre := hpre p t h
  have hquery := hquery p t h
  have hone8 := one_le_cost8 p.L p.m t p.N h.L_ge h.N_ge
  have honeQ := one_le_costQuery (t := t) h.m_pos h.L_ge
  have hA8 := mul_nonneg hA (zero_le_one.trans hone8)
  have hB8 := mul_nonneg hB (zero_le_one.trans hone8)
  have hS8 := mul_nonneg hS (zero_le_one.trans hone8)
  have hAQ := mul_nonneg hA (zero_le_one.trans honeQ)
  have hSQ := mul_nonneg hS (zero_le_one.trans honeQ)
  -- L + 10 ≤ 11 · 10^L, and 10^L is within (8)
  have hpow : p.L + 10 ≤ 11 * 10 ^ p.L := by
    have : (p.L + 1) ^ 2 = p.L * p.L + 2 * p.L + 1 := by ring
    have := succ_sq_le_ten_pow p.L
    omega
  have hpow' : ((p.L + 10 : ℕ) : ℝ) ≤ 11 * (10 : ℝ) ^ p.L := by exact_mod_cast hpow
  have hten := ten_pow_le_cost8 h
  refine ⟨?_, ?_, fun b => ?_, ?_⟩
  · push_cast
    linarith
  · push_cast
    linarith
  · linarith [hblock p t b h]
  · linarith

/-- **Theorem 30 as a light program.** c0 is the constant of the shared stage, c the exponent of the
bound N^c on the entries. -/
theorem top30 {P : Program} {c0 : ℕ} (h81 : P[Proc.preMain]? = some preMainBody)
    (h80 : P[Proc.queryMain]? = some queryMainBody) (hpre : ∀ lim, PreCoreSpec lim P c0)
    (hq : ∀ lim, QueryAtSpec lim P) : ∃ C : ℝ, 0 ≤ C ∧ ∀ c m L t : ℕ,
    ProgramIsDataStructure P Proc.preMain Proc.queryMain 9 (20 + 2 * c) [(m : ℤ), (L : ℤ), (t : ℤ)]
      (Items.theorem30Dom c m L t) (fun x => C * cost8 L m t x.N) (fun x => C * cost8 L m t x.N)
      (fun _ => C * costQuery L m t) := by
  obtain ⟨C, hC, hbounds⟩ := exists_bounds30 c0
  refine ⟨C, hC, fun c m L t => ?_⟩
  rintro ⟨N, D', U, X, Y, bX, bY⟩ ⟨hm, hD, hL, ht, hN, hU⟩
  simp only at hD hN hU bX bY
  subst hD hU
  have hmL : m ≤ L := by omega
  have hyp : Hyp30 ⟨L, m, N⟩ t := ⟨hm, hL, ht, hN⟩
  have hbound := hbounds _ t hyp
  have hDN : D m ≤ N := hyp.D_le_N
  have hNb : N ≤ N * D m := Nat.le_mul_of_pos_right _ (by unfold D; positivity)
  have hb0 := b0_le hDN
  have hlim := lim30_ok ⟨L, m, N⟩ t (blockBase N m) c
  have bX' : ∀ i j, |X i j| ≤ (N : ℤ) ^ c := fun i j => by exact_mod_cast bX i j
  have bY' : ∀ i j, |Y i j| ≤ (N : ℤ) ^ c := fun i j => by exact_mod_cast bY i j
  obtain ⟨hNw, hinput⟩ := abs_input_le ⟨N, D m, N ^ c, X, Y, bX, bY⟩ (b := blockBase N m) hmL ht rfl
    (by change N ≤ blockBase N m; simp only [blockBase]; omega)
    (by change D m ≤ blockBase N m; simp only [blockBase]; omega)
  refine ⟨lim30 ⟨L, m, N⟩ t (blockBase N m) c, DS m L t hmL X Y, small_lim30 hyp _ c hb0, hNw,
    hinput, mul_nonneg hC (zero_le_one.trans (one_le_costQuery hm hL)), ?space, hbound.depth, ?pre,
    ?query⟩
  case space =>
    -- the space is the input, of length blockBase N m, and the block
    change ((top ⟨L, m, N⟩ t (blockBase N m) : ℕ) : ℝ) ≤ _
    rw [length_thinPair_input, ← Nat.add_sub_cancel' (base_le_top ⟨L, m, N⟩ t (blockBase N m)),
      Nat.cast_add]
    exact add_le_add (le_of_eq rfl) (hbound.block _)
  case pre =>
    exact (preMain_meets (hmL := hmL) h81 (hpre _) ht bX' bY' hlim (by change L + 8 ≤ L + 10; omega)
      (layout_input m L t X Y bX bY)).main (by change 0 < L + 10; omega) hbound.pre
  case query =>
    exact AnswersQueries.of_meets (by change 0 < L + 10; omega) hbound.query fun μ hμ I J =>
      queryMain_meets h80 (hq _) ht bX' bY' hlim (by change 4 ≤ L + 10; omega) hμ I J

/-- **Theorem 30 on the word RAM**, for any program that holds the routines. -/
theorem theorem_30_of {P : Program} {c0 : ℕ} (h81 : P[Proc.preMain]? = some preMainBody)
    (h80 : P[Proc.queryMain]? = some queryMainBody) (hpre : ∀ lim, PreCoreSpec lim P c0)
    (hq : ∀ lim, QueryAtSpec lim P) : Items.Theorem_30 := by
  obtain ⟨C, -, htop⟩ := top30 h81 h80 hpre hq
  intro c
  refine ⟨compileProgram P Proc.preMain false, compileProgram P Proc.queryMain false, -1, -2, -3,
    slopeOf P false 9 (20 + 2 * c) 2, (timeConst P false : ℝ) * (C + 1), fun m L t => ?_⟩
  refine isDataStructure_of_program_scaled (htop c m L t) ?_
  rintro x ⟨hm, -, hL, -, hN, -⟩
  exact ⟨one_le_cost8 L m t x.N hL hN, one_le_cost8 L m t x.N hL hN, one_le_costQuery hm hL⟩

end Light.Sec4

end
end

section

/-!
# Theorem 30 on the word RAM: the program

`program30` is the list of procedures: those of Section 2 (numbers 0 to 28, of which the
preprocessing uses the shared stage), the routines of Section 4 (40 to 53), preCore, queryAt and the
two procedures of the offline form (54 to 57), and the two main procedures of Theorem 30 (80 and
81); the unused numbers hold the empty statement.

The first 58 procedures (`base58`) are also the beginning of the programs for Corollaries 26, 31
and 32.  So the assumptions of the earlier files are discharged for every program `base58 ++ R` that
begins with them: it meets the specifications of the preprocessing and of a query at a given place
of the memory (`preCore_base58`, `queryAt_base58`).  With `theorem_30_of` and `theorem_30_wanted_of`
this gives Theorem 30 and its offline form without hypotheses (`wordRam_theorem_30`,
`wordRam_theorem_30_wanted`).
-/

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.WordRam

/-- The procedures of the shared stage with pruned encodings, numbers 29 to 31. -/
def prunedProcs : Program :=
  [Sec2.encodePBody Sec2.pEncStep Sec2.pEncodeP, Sec2.encodeBandsPBody, Sec2.sharedPBody]

/-- The procedures number 0 to 57: Section 2's program for the thin matrix product (0 to 28), the
shared stage with pruned encodings (29 to 31), eight unused numbers, the routines of Section 4, the two routines that know the memory map, and the two
routines of the offline form. -/
def base58 : Program :=
  Sec2.programThin ++ prunedProcs ++ List.replicate 8 .skip ++ procs40 ++
    [preCoreBody, queryAtBody, wantedCoreBody, wantedMainBody]

theorem length_base58 : base58.length = 58 := rfl

/-- A procedure of base58 is a procedure, with the same number, of every program that begins with
base58. -/
theorem at_base58 {p : ℕ} {body : Stmt} (h : base58[p]? = some body) (R : Program) :
    (base58 ++ R)[p]? = some body :=
  getElem?_append_of_eq_some h R

/-- The constant of the shared stage. -/
def cShared30 : ℕ := 12 * Sec2.cShared5 + 600

theorem has40_base58 (R : Program) : Has40 (base58 ++ R) := by
  have h := has40_of_append (A := Sec2.programThin ++ prunedProcs ++ List.replicate 8 .skip)
    (B := [preCoreBody, queryAtBody, wantedCoreBody, wantedMainBody] ++ R) rfl
  rwa [← List.append_assoc] at h

/-- The shared stage with pruned encodings, in every program that begins with base58. -/
theorem shared_base58 (R : Program) (lim : Limits) (std : Std lim) :
    Sec2.SharedSpecP lim (base58 ++ R) cShared30 := by
  have e : base58 ++ R = Sec2.program5 ++
      ([Sec2.regimeBody, Sec2.thinBruteBody, Sec2.thinBody] ++ prunedProcs ++ List.replicate 8 .skip
      ++ procs40 ++ [preCoreBody, queryAtBody, wantedCoreBody, wantedMainBody] ++ R) := by
    simp only [base58, Sec2.programThin, List.append_assoc]
  have hP : ∀ {i : ℕ} {body : Stmt}, base58[i]? = some body → (base58 ++ R)[i]? = some body :=
    fun h => at_base58 h R
  have C : Sec2.SharedCalleesP lim (base58 ++ R) Sec2.cShared5 := by
    have C₀ := Sec2.sharedCallees_of_prefix ([Sec2.regimeBody, Sec2.thinBruteBody, Sec2.thinBody]
      ++ prunedProcs ++ List.replicate 8 .skip ++ procs40
      ++ [preCoreBody, queryAtBody, wantedCoreBody, wantedMainBody] ++ R) lim std
    rw [← e] at C₀
    exact
      { pow := C₀.pow, binom := C₀.binom, sqrt := C₀.sqrt, coef := C₀.coef, subsets := C₀.subsets
        counters := C₀.counters, digits := C₀.digits
        bandsL := Sec2.encodeBandsPL_entry std (hP rfl) (Sec2.bandArrayL_entry std (hP rfl))
          (Sec2.encodePL_entry std (hP rfl) (hP rfl)) (by decide)
        bandsR := Sec2.encodeBandsPR_entry std (hP rfl) (Sec2.bandArrayR_entry std (hP rfl))
          (Sec2.encodePR_entry std (hP rfl) (hP rfl)) (by decide) }
  exact Sec2.sharedP_entry std (hP rfl) C le_rfl

/-- **The preprocessing at a given place of the memory**, in every program that begins with base58.
-/
theorem preCore_base58 (R : Program) : ∀ lim, PreCoreSpec lim (base58 ++ R) cShared30 :=
  preCoreSpec_all (has40_base58 R) (at_base58 rfl R) (shared_base58 R)

/-- **A query at a given place of the memory**, in every program that begins with base58. -/
theorem queryAt_base58 (R : Program) : ∀ lim, QueryAtSpec lim (base58 ++ R) :=
  queryAtSpec_all (has40_base58 R) (at_base58 rfl R)

/-- The program of Theorem 30. -/
def program30 : Program := base58 ++ (List.replicate 22 .skip ++ [queryMainBody, preMainBody])

end Light.Sec4

end
end

section

/-!
# Corollaries 26, 31 and 32: the concrete program for given parameters

program31 G = base58 (Theorem 5's and Theorem 30's procedures, numbers 0 to 57) followed by the
procedures 58 to 73 of Section 4.4 (`procs31`): copying, filling, m = ⌈log₄ D⌉, padding and the
inner product; the preprocessing pre31Body G at 64 and the query; their main procedures; the offline
routine and its main procedure; the solver of Corollary 26 for all instances with its test; and the
two procedures for L = ⌈am/b⌉ and t = ⌈pm/q⌉ at 72 and 73. The specifications of the preprocessing,
the query and the offline routine hold for it, for all limits, without hypotheses. At the parameters
of Corollary 26 it is `program26`.

With the two end theorems for light programs and the compiler this gives the two statements about
the word RAM from which Corollaries 26, 31 and 32 follow: on every domain of inputs, and for all
bounds that dominate the two costs of Theorem 30 at the parameters G (`CostsWithin`), the compiled
program is a data structure (`isDataStructure_of_costsWithin`) and solves the offline problem
(`solves_of_costsWithin`).
-/

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.WordRam

/-! ## Two procedures for Corollary 26

The program carries them for all parameters G. What they do at the parameters of Corollary 26 is
proved in `regimeTest26_meets` and `allInstances26_solves`. -/

/-- regimeTest26(N, D) returns 1 if D^18 ≤ N and 0 if not. It changes no cell. -/
def regimeTest26Body : Stmt := Sec2.regimePow ;; .set 0 (v 9)

/-- allInstances26(N, D, w, U, x, y, wi, wj, out, fr). Locals 0 to 9 are the arguments, which are
passed on as they are; local 10 is the result of the test. -/
def allInstances26Body : Stmt :=
  .call Proc.regimeTest26 [v 0, v 1] 10 ;;
  .ite (k 0 <' v 10)
    (.call Proc.offline32 [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] 0)
    (.call Sec2.pThinBrute [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] 0)

/-! ## The program -/

/-- The bodies of the procedures number 58, 59, …, 73 (61 is not used). -/
def procs31 (G : RatParams) : List Stmt :=
  [copyBody, fillBody, log4Body, .skip, padXBody, ipAtBody, pre31Body G, query31Body,
    preMain31Body, queryMain31Body, offline32Body, offlineMain32Body, allInstances26Body,
    regimeTest26Body, ceilMulBody G.a G.b, ceilMulBody G.p G.q]

/-- The program for the parameters G. -/
def program31 (G : RatParams) : Program := base58 ++ procs31 G

/-- The routines stand at their numbers. -/
theorem program31_at (G : RatParams) (n : ℕ) {body : Stmt} (hn : 58 ≤ n := by norm_num)
    (h : (procs31 G)[n - 58]? = some body := by rfl) : (program31 G)[n]? = some body := by
  rw [program31, List.getElem?_append_right (by rw [length_base58]; exact hn), length_base58]
  exact h

/-- **The preprocessing**, for all limits. -/
theorem pre31_program31 (G : RatParams) : ∀ lim, PreSpec31 lim (program31 G) cShared30 G := by
  intro lim N D₀ aX aY fr X Y U μ hin
  have std := hin.lim.std
  have hcopy : CopySpec lim (program31 G) := copy_ok (program31_at G Proc.copy) std
  have hfill : FillSpec lim (program31 G) := fill_ok (program31_at G Proc.fill) std
  have hlog : Log4Spec lim (program31 G) := log4_meets (program31_at G Proc.log4) std
  have hlev : CeilMulSpec lim (program31 G) Proc.levels31 G.a G.b :=
    ceilMul_meets G.hb (program31_at G Proc.levels31)
  have hswi : CeilMulSpec lim (program31 G) Proc.switch31 G.p G.q :=
    ceilMul_meets G.hq (program31_at G Proc.switch31)
  have hpad : PadXSpec lim (program31 G) := padX_meets (program31_at G Proc.padX) hcopy hfill std
  exact pre31_meets G (program31_at G Proc.pre31)
    ⟨hlog, hlev, hswi, hpad, hcopy, hfill, preCore_base58 _ lim⟩ N D₀ aX aY fr X Y U μ hin

/-- **A query**, for all limits. -/
theorem query31_program31 (G : RatParams) : ∀ lim, QuerySpec31 lim (program31 G) G := by
  intro lim N D₀ aX aY fr X Y U μ I J hin
  have hip : IpAtSpec lim (program31 G) := ipAt_meets (program31_at G Proc.ipAt) hin.lim.std
  exact query31_meets G (program31_at G Proc.query31) (queryAt_base58 _ lim) hip
    N D₀ aX aY fr X Y U μ I J hin

/-- **The offline routine**, for all limits. -/
theorem offline32_program31 (G : RatParams) : ∀ lim, OfflineSpec32 lim (program31 G) cShared30 G :=
  fun lim => offline32_meets (program31_at G Proc.offline32) (pre31_program31 G lim)
    (query31_program31 G lim)

theorem preMain31_program31 (G : RatParams) :
    (program31 G)[Proc.preMain31]? = some preMain31Body :=
  program31_at G Proc.preMain31

theorem queryMain31_program31 (G : RatParams) :
    (program31 G)[Proc.queryMain31]? = some queryMain31Body :=
  program31_at G Proc.queryMain31

theorem offlineMain32_program31 (G : RatParams) :
    (program31 G)[Proc.offlineMain32]? = some offlineMain32Body :=
  program31_at G Proc.offlineMain32

/-! ## The program on the word RAM -/

/-- **The program with the parameters G, compiled, is a data structure** on every domain of inputs
with entries bounded by N^e, for all bounds Tp (preprocessing time and space) and Tq (query time)
that dominate the two costs of Theorem 30. The preprocessing program is compiled with the main
procedure preMain31, the query program with queryMain31; queries are put and answered through the
cells -1, -2 and -3. -/
theorem isDataStructure_of_costsWithin (G : RatParams) {C : ℝ} (hC : 0 ≤ C) (e : ℕ)
    {dom : ThinPair → Prop} {Tp Tq : ThinPair → ℝ}
    (hdom : ∀ x, dom x → x.U = x.N ^ e ∧ CostsWithin G C x.N x.D (Tp x) (Tq x)) :
    ∃ (b : ℕ) (A : ℝ), IsDataStructure (compileProgram (program31 G) Proc.preMain31 false)
        (compileProgram (program31 G) Proc.queryMain31 false) (-1) (-2) (-3) b [] dom
        (fun x => A * Tp x) (fun x => A * Tp x) (fun x => A * Tq x) := by
  obtain ⟨A, s, k, htop⟩ := programIsDataStructure_of_costsWithin (P := program31 G)
    (c0 := cShared30) G hC e dom Tp Tq hdom (preMain31_program31 G) (queryMain31_program31 G)
    (pre31_program31 G) (query31_program31 G)
  exact ⟨_, _, isDataStructure_of_program_scaled htop fun x hx =>
    have hcosts := (hdom x hx).2
    ⟨hcosts.one_le_pre, hcosts.one_le_pre, hcosts.one_le_query⟩⟩

/-- **The program with the parameters G, compiled** with the main procedure offlineMain32,
**computes the wanted entries** in time O(|W| Tq + Tp), on every domain of inputs with entries
bounded by N^e and for all bounds Tp and Tq that dominate the two costs of Theorem 30. -/
theorem solves_of_costsWithin (G : RatParams) {C : ℝ} (hC : 0 ≤ C) (e : ℕ)
    {dom : ThinInstance → Prop} {Tp Tq : ThinInstance → ℝ}
    (hdom : ∀ x, dom x → x.U = x.N ^ e ∧ CostsWithin G C x.N x.D (Tp x) (Tq x)) :
    ∃ (b : ℕ) (A : ℝ),
      WordRam.Solves (thinProduct []) (compileProgram (program31 G) Proc.offlineMain32 false) b dom
        fun x => A * ((x.W.length : ℝ) * Tq x + Tp x) := by
  obtain ⟨A, s, k, htop⟩ := programSolves_of_costsWithin (P := program31 G) (c0 := cShared30) G hC e
    dom Tp Tq hdom (offlineMain32_program31 G) (offline32_program31 G)
  have hsolves := solves_of_programSolves_scaled (r := 2) htop (fun x => le_rfl) fun x hx => by
    have hcosts := (hdom x hx).2
    have hpre := hcosts.one_le_pre
    have hquery := hcosts.one_le_query
    have : (0 : ℝ) ≤ (x.W.length : ℝ) * Tq x := by positivity
    linarith
  exact ⟨_, (timeConst (program31 G) false : ℝ) * (A + 1),
    hsolves.mono le_rfl (fun _ hx => hx) fun x _ => le_of_eq (by ring)⟩

end Light.Sec4

end
end

section

/-!
# Corollary 26, the offline form, on all instances

Corollary 26 is about matrices with N ≥ D^18. A solver that other procedures call has to be right on
every instance. allInstances26(N, D, w, U, x, y, wi, wj, out, fr) tests whether D^18 ≤ N, calls the
offline routine offline32 if so and the brute force if not. The texts are `allInstances26Body` and
`regimeTest26Body`.

* *The routine.* It solves the task `thinTask` on every instance, within the time
  `allInstancesTime26` and the need `allInstancesNeed26` (`allInstances26_solves`). It tests whether
  D^18 ≤ N (`regimeTest26_meets`). In that regime it calls the offline routine of Corollary 26,
  whose demands on the limits are covered by the need (`lim31_of_need`, `offline32_meets_thinTask`);
  outside it calls the brute force.
* *The time in the regime.* For N ≥ D^18 the time is O(w D^{0.437} + N²/D^{0.063}), the bound of
  Corollary 26: the time of the offline routine is at most a constant times tp + w tq for all bounds
  that dominate the two costs of Theorem 30 (`exists_tOffline32_le`), and in the regime the two
  bounds of Corollary 26 do (`regime26`).
* *The need is polynomial in the parameters.* Every summand of the need is a numeral times a product
  of at most 20 factors N + 1, D and U. With Q = (N + 1) (D + 1) (w + 1) (U + 1) each factor is at
  most Q, so each product is at most Q^20 (`le_pow_twenty`). So the largest number, the cells and
  the levels of calls are at most 2^11 Q^20 (`word_le`, `cells_le`, `depth_le`).
-/

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec

/-! ## Time and need -/

/-- The time of allInstances26, for the parameters N, D, w, U; c is the constant of the shared
stage. -/
def allInstancesTime26 (c : ℕ) : List ℕ → ℕ
  | [N, D, w, _] =>
    400 + (if D ^ 18 ≤ N then tOffline32 c ratParams26 N D w else 40 * ((w + 1) * (D + 1)))
  | _ => 0

/-- What allInstances26 needs, for the parameters N, D, w, U: the largest number formed, the cells
from the free pointer on, the levels of calls. With B = (N + 1)^5, which bounds 10^L in the regime
(`below`). -/
def allInstancesNeed26 : List ℕ → Need
  | [N, D, _, U] =>
    ⟨1000 + 100 * D + N * D + D * (U * U) + ((N + 1) ^ 5) ^ 3 * (U * U) + 7 * ((N + 1) ^ 5 * U)
        + 10 * (N + 1) ^ 5,
      4 + N + 8 * (N * D) + 222 * ((N + 1) ^ 5) ^ 4, 84 * D + 12⟩
  | _ => ⟨0, 0, 0⟩

/-! ## The test -/

/-- regimeTest26(N, D) returns 1 if D^18 ≤ N and 0 if not, and changes no cell. -/
theorem regimeTest26_ends {lim : Limits} {P : Program} {d : ℕ} (N D : ℕ) (hD : 1 ≤ D)
    (hword : ((4 * D + N * D + 100 : ℕ) : ℤ) ≤ lim.word) (μ : ℕ → ℤ) :
    Ends lim P d regimeTest26Body ⟨frame [(N : ℤ), (D : ℤ)], μ⟩ 336 fun σ' =>
      σ'.mem = μ ∧ ((σ'.loc 0 = 1 ∧ D ^ 18 ≤ N) ∨ (σ'.loc 0 = 0 ∧ N < D ^ 18)) := by
  unfold regimeTest26Body
  refine Ends.seq 334 2 ((Sec2.regimePow_spec N D hD hword μ _ (by simp) (by simp)).mono le_rfl ?_)
      (by omega)
  rintro ⟨loc', μ'⟩ ⟨em, -, h⟩
  simp only at em h
  exact Ends.set trivial (by simp) ⟨em, by simpa using h⟩

/-- The procedure regimeTest26 returns 1 if D^18 ≤ N and 0 if not, and changes no cell. -/
theorem regimeTest26_meets {lim : Limits} {P : Program} {d : ℕ}
    (hP : P[Proc.regimeTest26]? = some regimeTest26Body)
    (N D : ℕ) (hD : 1 ≤ D) (hword : ((4 * D + N * D + 100 : ℕ) : ℤ) ≤ lim.word) (μ : ℕ → ℤ) :
    Meets lim P Proc.regimeTest26 d [N, D] μ 336 fun r μ' =>
      μ' = μ ∧ ((r = 1 ∧ D ^ 18 ≤ N) ∨ (r = 0 ∧ N < D ^ 18)) :=
  .of_body hP (regimeTest26_ends N D hD hword μ)

/-! ## The limits -/

section need

variable {lim : Limits} {N D₀ w U fr d : ℕ}

/-- A number that is at most the first part of the need fits in a word. -/
private theorem fits_of_need (ok : (allInstancesNeed26 [N, D₀, w, U]).Ok lim fr d) {n : ℕ}
    (hn : n ≤ 1000 + 100 * D₀ + N * D₀ + D₀ * (U * U) + ((N + 1) ^ 5) ^ 3 * (U * U) +
      7 * ((N + 1) ^ 5 * U) + 10 * (N + 1) ^ 5) : (n : ℤ) ≤ lim.word :=
  le_trans (by exact_mod_cast hn) ok.word

/-- The block of Theorem 30, behind the two padded matrices, ends within the cells of the need. -/
private theorem top_le_of_need (hD : 1 ≤ D₀) (H : Hyp30 (par26 N D₀) (switch26 D₀))
    (ok : (allInstancesNeed26 [N, D₀, w, U]).Ok lim fr d) :
    top (par26 N D₀) (switch26 D₀) (blockAt N D₀ fr) ≤ lim.space := by
  have hcells : fr + (4 + N + 8 * (N * D₀) + 222 * ((N + 1) ^ 5) ^ 4) ≤ lim.space := ok.cells
  have hblock : top (par26 N D₀) (switch26 D₀) (blockAt N D₀ fr) - blockAt N D₀ fr
      ≤ 222 * ((N + 1) ^ 5) ^ 4 := top_sub_le_pow H (below H) _
  -- each padded matrix has N 4^m ≤ 4 N D₀ cells
  have hpad : N * D (logFour D₀) ≤ 4 * (N * D₀) :=
    (Nat.mul_le_mul_left N (Nat.pow_clog_le_mul (b := 4) (by norm_num) hD)).trans_eq (by ring)
  have hbase : blockAt N D₀ fr = fr + 3 + N * D (logFour D₀) + N * D (logFour D₀) := rfl
  omega

/-- If B bounds 10^L, 7^L and 10^m, the three numbers in the limits of Theorem 30 are at most B³ U²,
7 B U and 10 B. -/
private theorem lim30_of_below {p : Sec2.Par} {t b0 B : ℕ} (hB : Below p t B) (std : Std lim)
    (hspace : top p t b0 ≤ lim.space)
    (fits : ∀ n : ℕ, n ≤ B ^ 3 * (U * U) + 7 * (B * U) + 10 * B → (n : ℤ) ≤ lim.word) :
    Lim30 lim p t b0 (U : ℤ) := by
  have hten := hB.T
  have hseven := hB.S7
  have htenm := hB.tenm
  have hvalue : 10 ^ p.m * ((7 ^ p.L * U) * (7 ^ p.L * U)) ≤ B ^ 3 * (U * U) :=
    calc 10 ^ p.m * ((7 ^ p.L * U) * (7 ^ p.L * U)) ≤ B * ((B * U) * (B * U)) := by gcongr
      _ = B ^ 3 * (U * U) := by ring
  have henc : 7 ^ (p.L + 1) * U ≤ 7 * (B * U) :=
    calc 7 ^ (p.L + 1) * U = 7 * (7 ^ p.L * U) := by ring
      _ ≤ 7 * (B * U) := by gcongr
  have hpow : 10 ^ (p.L + 1) ≤ 10 * B :=
    calc 10 ^ (p.L + 1) = 10 * 10 ^ p.L := by ring
      _ ≤ 10 * B := by gcongr
  exact {
    std := std
    space := hspace
    value := by exact_mod_cast fits _ (hvalue.trans (by omega))
    enc := by exact_mod_cast fits _ (henc.trans (by omega))
    pow := fits _ (hpow.trans (by omega)) }

/-- In the regime, the need of allInstances26 covers what offline32 asks of the limits. -/
theorem lim31_of_need (hD : 1 ≤ D₀) (hN : D₀ ^ 18 ≤ N)
    (ok : (allInstancesNeed26 [N, D₀, w, U]).Ok lim fr d) :
    Lim31 lim ratParams26 N D₀ fr (U : ℤ) := by
  have hcells : fr + (4 + N + 8 * (N * D₀) + 222 * ((N + 1) ^ 5) ^ 4) ≤ lim.space := ok.cells
  have fits {n : ℕ} := fits_of_need ok (n := n)
  -- 4^m ≤ 4 D₀ and m ≤ 4 D₀
  have h4 : 4 ^ logFour D₀ ≤ 4 * D₀ := Nat.pow_clog_le_mul (b := 4) (by norm_num) hD
  have hm4 : logFour D₀ ≤ 4 * D₀ := logFour_le_four_mul hD
  have std : Std lim := ⟨ok.space, by exact_mod_cast fits (n := 100) (by omega)⟩
  have large (hm : 60 ≤ logFour D₀) : Lim30 lim (par26 N D₀) (switch26 D₀) (blockAt N D₀ fr)
      (U : ℤ) :=
    have H := hyp30_26 hN hm
    lim30_of_below (B := (N + 1) ^ 5) (below H) std (top_le_of_need hD H ok)
      fun n hn => fits (hn.trans (by omega))
  exact {
    std := std
    space := by
      unfold structEnd
      rw [parOf_ratParams26, switchOf31_ratParams26]
      split_ifs with h
      · omega
      · exact (large (not_lt.mp h)).space
    pow := fits (by omega)
    mword := fits (by change 21 * logFour D₀ + 1 + 1 * logFour D₀ + 9 ≤ _; omega)
    m0word := fits (n := 60) (by omega)
    ip := by exact_mod_cast fits (n := D₀ * (U * U)) (by omega)
    large := fun hm => by rw [parOf_ratParams26, switchOf31_ratParams26]; exact large hm }

end need

/-! ## The matrices of an instance -/

/-- The first matrix of an instance. -/
def thinMX (x : ThinInst) : Matrix (Fin x.N) (Fin x.D) ℤ := fun i j => x.X.getD (i * x.D + j) 0

/-- The second matrix of an instance. -/
def thinMY (x : ThinInst) : Matrix (Fin x.D) (Fin x.N) ℤ := fun i j => x.Y.getD (i * x.N + j) 0

theorem matAt_thinMX {x : ThinInst} {μ : ℕ → ℤ} {fr : ℕ} (h : x.Pre μ fr) : MatAt μ x.x
    (thinMX x) := by
  intro i j
  have hlt : (i : ℕ) * x.D + j < x.X.length := by
    rw [h.lenX]
    have := Nat.mul_add_le_mul i.isLt (le_refl x.D)
    have := j.isLt
    omega
  rw [Nat.add_assoc, h.segX.getD hlt 0]
  rfl

theorem matAt_thinMY {x : ThinInst} {μ : ℕ → ℤ} {fr : ℕ} (h : x.Pre μ fr) : MatAt μ x.y
    (thinMY x) := by
  intro i j
  have hlt : (i : ℕ) * x.N + j < x.Y.length := by
    rw [h.lenY]
    have := Nat.mul_add_le_mul i.isLt (le_refl x.N)
    have := j.isLt
    omega
  rw [Nat.add_assoc, h.segY.getD hlt 0]
  rfl

/-- The entry of the product of the two matrices is the entry that the task asks for. -/
theorem entryN_thin (x : ThinInst) {I J : ℕ} (hI : I < x.N) (hJ : J < x.N) :
    entryN (thinMX x) (thinMY x) I J = thinEntry x.N x.D x.X x.Y I J := by
  rw [entryN, dif_pos ⟨hI, hJ⟩, Matrix.mul_apply, thinEntry, List.sum_map_range, Finset.sum_range]
  rfl

/-! ## The routine -/

/-- The answers of the offline routine are those that the task asks for. -/
theorem map_entryN_thin {x : ThinInst} {μ : ℕ → ℤ} {fr : ℕ} (h : x.Pre μ fr) :
    (x.WI.zip x.WJ).map (fun q => entryN (thinMX x) (thinMY x) q.1 q.2)
      = thinOut x.N x.D x.X x.Y x.WI x.WJ :=
  List.map_congr_left fun _ hq =>
    entryN_thin x (h.ltWI _ (List.of_mem_zip hq).1) (h.ltWJ _ (List.of_mem_zip hq).2)

/-- **In the regime** the offline routine solves the task. -/
theorem offline32_meets_thinTask {lim : Limits} {P : Program} {c d : ℕ}
    (task : OfflineSpec32 lim P c ratParams26) {x : ThinInst} {μ : ℕ → ℤ} {fr : ℕ}
    (hpre : x.Pre μ fr) (hreg : x.D ^ 18 ≤ x.N)
    (ok : (allInstancesNeed26 [x.N, x.D, x.w, x.U]).Ok lim fr d) :
    Meets lim P Proc.offline32 (d + 1) [x.N, x.D, x.w, x.U, x.x, x.y, x.wi, x.wj, x.out, fr] μ
      (tOffline32 c ratParams26 x.N x.D x.w) fun r μ' => thinTask.Post x μ fr r μ' := by
  have hU0 : (0 : ℤ) ≤ (x.U : ℤ) := by positivity
  have hdepth : d + (84 * x.D + 12) ≤ lim.depth := ok.depth
  have hm4 := logFour_le_four_mul hpre.D_pos
  have spec := task x.N x.D x.x x.y x.wi x.wj x.out fr (thinMX x) (thinMY x) (x.U : ℤ) (x.U : ℤ) μ
    x.WI x.WJ
    { one_le_D := hpre.D_pos, one_le_N := hpre.N_pos
      lim := lim31_of_need hpre.D_pos hreg ok
      absX := fun i j => hpre.leX.abs_getD_le hU0 _
      absY := fun i j => hpre.leY.abs_getD_le hU0 _
      belowX := hpre.belowX, belowY := hpre.belowY }
    { matX := matAt_thinMX hpre, matY := matAt_thinMY hpre
      rows := hpre.segWI, cols := hpre.segWJ
      length_eq := by rw [hpre.lenWI, hpre.lenWJ]
      rows_lt := hpre.ltWI, cols_lt := hpre.ltWJ
      rows_le := by rw [hpre.lenWI]; exact hpre.belowWI
      cols_le := by rw [hpre.lenWI]; exact hpre.belowWJ
      out_le := by rw [hpre.lenWI]; exact hpre.belowOut
      out_matX := by rw [hpre.lenWI]; exact hpre.apartX
      out_matY := by rw [hpre.lenWI]; exact hpre.apartY
      out_rows := by rw [hpre.lenWI]; exact hpre.apartWI
      out_cols := by rw [hpre.lenWI]; exact hpre.apartWJ }
  rw [hpre.lenWI, ratParams26_L, map_entryN_thin hpre] at spec
  exact (spec _ (by omega)).mono le_rfl fun r μ' h => ⟨h.1, fun a ha => h.2 a ha.1 ha.2⟩

/-- **allInstances26 solves the task on all instances**, in every program that holds allInstances26,
regimeTest26 and the brute force at their numbers and in which offline32 satisfies `OfflineSpec32`
at the parameters of Corollary 26, also after more procedures are appended. -/
theorem allInstances26_solves {P : Program} {c : ℕ}
    (hall : P[Proc.allInstances26]? = some allInstances26Body)
    (htest : P[Proc.regimeTest26]? = some regimeTest26Body)
    (hbrute : P[Sec2.pThinBrute]? = some Sec2.thinBruteBody)
    (task : ∀ (R : Program) (lim : Limits), OfflineSpec32 lim (P ++ R) c ratParams26) :
    SolvesN thinTask P Proc.allInstances26 (allInstancesTime26 c) allInstancesNeed26 := by
  refine ⟨allInstances26Body, hall, fun R lim d x μ fr hpre hok => ?_⟩
  have ok : (allInstancesNeed26 [x.N, x.D, x.w, x.U]).Ok lim fr d := hok
  have hword := ok.word
  have hcells := ok.cells
  have hdepth := ok.depth
  simp only [allInstancesNeed26] at hword hcells hdepth
  have hfits : ∀ n : ℕ, n ≤ 1000 + 100 * x.D + x.N * x.D + x.D * (x.U * x.U) → (n : ℤ) ≤ lim.word :=
    fun n hn => le_trans (by exact_mod_cast (by omega)) hword
  have h100 := hfits 100 (by omega)
  have hroom : fr + x.N + 1 ≤ lim.space := by omega
  clear hword hcells
  change Ends lim (P ++ R) d allInstances26Body
    ⟨frame [x.N, x.D, x.w, x.U, x.x, x.y, x.wi, x.wj, x.out, fr], μ⟩
    (400 + if x.D ^ 18 ≤ x.N then tOffline32 c ratParams26 x.N x.D x.w
      else 40 * ((x.w + 1) * (x.D + 1))) _
  unfold allInstances26Body
  -- regime := regimeTest26(N, D)
  refine Ends.callToThen (regimeTest26_meets (getElem?_append_of_eq_some htest R) x.N x.D hpre.D_pos
    (hfits _ (by omega)) μ) ?_ (hT := by simp; omega)
  rintro r μ ⟨rfl, hr⟩
  -- if 0 < regime
  refine Ends.iteLast (fun hpos => ?_) (fun hneg => ?_)
  · -- return offline32(N, D, w, U, x, y, wi, wj, out, fr)
    have hreg : x.D ^ 18 ≤ x.N := by
      rcases hr with ⟨-, h⟩ | ⟨rfl, -⟩
      · exact h
      · simp at hpos
    rw [if_pos hreg]
    exact Ends.callTo (offline32_meets_thinTask (task R lim) hpre hreg ok) fun _ _ h => h
  · -- return thinBrute(N, D, w, U, x, y, wi, wj, out, fr)
    have hreg : ¬ x.D ^ 18 ≤ x.N := by
      rcases hr with ⟨rfl, -⟩ | ⟨-, h⟩
      · simp at hneg
      · omega
    rw [if_neg hreg]
    have hbrute : Meets lim (P ++ R) Sec2.pThinBrute (d + 1)
        [x.N, x.D, x.w, x.U, x.x, x.y, x.wi, x.wj, x.out, fr] μ (40 * ((x.w + 1) * (x.D + 1)))
        fun r μ' => thinTask.Post x μ fr r μ' :=
      .of_body (getElem?_append_of_eq_some hbrute R) (Sec2.thinBrute_spec
        ⟨ok.space, by exact_mod_cast h100⟩ x μ fr (x.U : ℤ) hpre hroom (hfits _ (by omega)))
    exact Ends.callTo hbrute fun _ _ h => h

/-! ## The time in the regime -/

/-- **The time of allInstances26 in the regime is within the bound of Corollary 26.** -/
theorem allInstancesTime26_le (c : ℕ) : ∃ C : ℝ, ∀ N D₀ w U : ℕ, 1 ≤ D₀ → D₀ ^ 18 ≤ N →
    (allInstancesTime26 c [N, D₀, w, U] : ℝ)
      ≤ C * ((w : ℝ) * (D₀ : ℝ) ^ (0.437 : ℝ) + (N : ℝ) ^ 2 / (D₀ : ℝ) ^ (0.063 : ℝ)) := by
  obtain ⟨C, hC, hreg⟩ := regime26
  obtain ⟨A, hA⟩ := exists_tOffline32_le ratParams26 hC c 400
  refine ⟨A, fun N D₀ w U hD hN => ?_⟩
  have htime : (allInstancesTime26 c [N, D₀, w, U] : ℝ)
      = (tOffline32 c ratParams26 N D₀ w : ℝ) + (400 : ℕ) := by
    simp only [allInstancesTime26, if_pos hN]
    push_cast
    ring
  rw [htime]
  refine (hA w (hreg N D₀ hD hN)).trans (le_of_eq ?_)
  simp only [preBound26]
  ring

/-! ## The need is polynomial in the parameters -/

private theorem le_pow_twenty {Q x : ℕ} (hQ : 1 ≤ Q) (i : ℕ) (hi : i ≤ 20) (h : x ≤ Q ^ i) :
    x ≤ Q ^ 20 :=
  h.trans (Nat.pow_le_pow_right hQ hi)

section summands

variable {N D U Q : ℕ}

/-- The largest number that allInstances26 forms. -/
private theorem word_le (hN : N + 1 ≤ Q) (hD : D ≤ Q) (hU : U ≤ Q) :
    1000 + 100 * D + N * D + D * (U * U) + ((N + 1) ^ 5) ^ 3 * (U * U) +
      7 * ((N + 1) ^ 5 * U) + 10 * (N + 1) ^ 5 ≤ 2 ^ 11 * Q ^ 20 := by
  have hQ : 1 ≤ Q := by omega
  have hN' : N ≤ Q := by omega
  have h1 : 1 ≤ Q ^ 20 := Nat.one_le_pow _ _ hQ
  have hD1 : D ≤ Q ^ 20 := le_pow_twenty hQ 1 (by norm_num) (by simpa using hD)
  have hND : N * D ≤ Q ^ 20 := le_pow_twenty hQ 2 (by norm_num) <|
    calc N * D ≤ Q * Q := by gcongr
      _ = Q ^ 2 := by ring
  have hDUU : D * (U * U) ≤ Q ^ 20 := le_pow_twenty hQ 3 (by norm_num) <|
    calc D * (U * U) ≤ Q * (Q * Q) := by gcongr
      _ = Q ^ 3 := by ring
  have hvalue : ((N + 1) ^ 5) ^ 3 * (U * U) ≤ Q ^ 20 := le_pow_twenty hQ 17 (by norm_num) <|
    calc ((N + 1) ^ 5) ^ 3 * (U * U) ≤ (Q ^ 5) ^ 3 * (Q * Q) := by gcongr
      _ = Q ^ 17 := by ring
  have henc : (N + 1) ^ 5 * U ≤ Q ^ 20 := le_pow_twenty hQ 6 (by norm_num) <|
    calc (N + 1) ^ 5 * U ≤ Q ^ 5 * Q := by gcongr
      _ = Q ^ 6 := by ring
  have hpow : (N + 1) ^ 5 ≤ Q ^ 20 := le_pow_twenty hQ 5 (by norm_num) (by gcongr)
  -- 1000 + 100 + 1 + 1 + 1 + 7 + 10 = 1120 ≤ 2^11
  omega

/-- The cells that allInstances26 uses. -/
private theorem cells_le (hN : N + 1 ≤ Q) (hD : D ≤ Q) :
    4 + N + 8 * (N * D) + 222 * ((N + 1) ^ 5) ^ 4 ≤ 2 ^ 11 * Q ^ 20 := by
  have hQ : 1 ≤ Q := by omega
  have hN' : N ≤ Q := by omega
  have h1 : 1 ≤ Q ^ 20 := Nat.one_le_pow _ _ hQ
  have hN1 : N ≤ Q ^ 20 := le_pow_twenty hQ 1 (by norm_num) (by simpa using hN')
  have hND : N * D ≤ Q ^ 20 := le_pow_twenty hQ 2 (by norm_num) <|
    calc N * D ≤ Q * Q := by gcongr
      _ = Q ^ 2 := by ring
  have hblock : ((N + 1) ^ 5) ^ 4 ≤ Q ^ 20 :=
    calc ((N + 1) ^ 5) ^ 4 ≤ (Q ^ 5) ^ 4 := by gcongr
      _ = Q ^ 20 := by ring
  omega

/-- The levels of calls that allInstances26 needs. -/
private theorem depth_le (hQ : 1 ≤ Q) (hD : D ≤ Q) : 84 * D + 12 ≤ 2 ^ 11 * Q ^ 20 := by
  have h1 : 1 ≤ Q ^ 20 := Nat.one_le_pow _ _ hQ
  have hD1 : D ≤ Q ^ 20 := le_pow_twenty hQ 1 (by norm_num) (by simpa using hD)
  omega

end summands

/-- Three of four positive factors are at most the product. -/
private theorem le_prod_four {a b c e : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (he : 0 < e) :
    a ≤ a * (b * (c * e)) ∧ b ≤ a * (b * (c * e)) ∧ e ≤ a * (b * (c * e)) :=
  ⟨Nat.le_mul_of_pos_right a (by positivity),
    (Nat.le_mul_of_pos_right b (by positivity)).trans (Nat.le_mul_of_pos_left _ ha),
    ((Nat.le_mul_of_pos_left e hc).trans (Nat.le_mul_of_pos_left _ hb)).trans
      (Nat.le_mul_of_pos_left _ ha)⟩

/-- The need is polynomial in the parameters. -/
theorem allInstancesNeed26_poly : PolyNeedN allInstancesNeed26 := by
  refine ⟨11, 20, fun ps => ?_⟩
  match ps with
  | [N, D, w, U] =>
    obtain ⟨hN, hD, hU⟩ := le_prod_four N.succ_pos D.succ_pos w.succ_pos U.succ_pos
    rw [show polyBound 11 20 [N, D, w, U] =
      2 ^ 11 * ((N + 1) * ((D + 1) * ((w + 1) * (U + 1)))) ^ 20 by simp [polyBound]]
    generalize (N + 1) * ((D + 1) * ((w + 1) * (U + 1))) = Q at *
    exact ⟨word_le hN (by omega) (by omega), cells_le hN (by omega), depth_le (by omega) (by omega)⟩
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
    exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

end Light.Sec4

end
end

section

/-!
# Corollary 26: the program

Proof of Corollary 26: "Let L := 21m and t := ⌈m/9⌉. We will apply Theorem 30 with these
parameters". `program26` is the program with rational parameters in its text (`program31`) at 21,
1/9 and the threshold 60 (`ratParams26`). Its preprocessing finds m = ⌈log₄ D⌉ and compares it with
60 (`program26_pre31`).

Only the definition `program26` is used elsewhere. The lemmas of this file show a reader of the
paper what the general program does at the parameters of Corollary 26; nothing rests on them.

* "For m ≥ 60, Theorem 30 thus applies": the preprocessing calls the procedures for L and t, which
  find ⌈21 m / 1⌉ and ⌈1 m / 9⌉ by counting (`program26_levels31`, `program26_switch31`), writes the
  padded matrices, calls the preprocessing of Theorem 30, and stores the base address and the flag
  1; this leaves the data structure of Theorem 30 with L = 21 m and t = ⌈m/9⌉
  (`pre31_program26_above`). A query reads the flag and calls the query of Theorem 30
  (`program26_query31`, `query31_program26_above`).
* "(For m < 60, D is bounded by a constant, and the corollary holds trivially.)": the preprocessing
  stores the flag 0 (`pre31_program26_below`), and a query reads the flag and computes an inner
  product (`program26_query31`, `query31_program26_below`).
-/

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp

/-- **The program of Corollary 26**: the parameters in its text are 21, 1/9 and 60. -/
def program26 : Program := program31 ratParams26

/-! ## The parameters in the text -/

/-- pre31(N, D, aX, aY, fr) in the program of Corollary 26 finds m and 4^m; for m < 60 it stores the
flag 0, for m ≥ 60 it runs preLarge31. -/
theorem program26_pre31 : program26[Proc.pre31]? = some (.call Proc.log4 [v 1, v 4 +' k 2] 5 ;;
      .ite (v 5 <' k 60) (.store (v 4) (k 0)) preLarge31) :=
  program31_at ratParams26 Proc.pre31

/-- "L := 21m": the procedure that preLarge31 calls for L counts up to 21 m in steps of 1. -/
theorem program26_levels31 : program26[Proc.levels31]? = some (ceilMulBody 21 1) :=
  program31_at ratParams26 Proc.levels31

/-- "t := ⌈m/9⌉": the procedure that preLarge31 calls for t counts up to m in steps of 9. -/
theorem program26_switch31 : program26[Proc.switch31]? = some (ceilMulBody 1 9) :=
  program31_at ratParams26 Proc.switch31

/-- query31(I, J, N, D, aX, aY, fr) in the program of Corollary 26 reads the flag: if it is 1, it
calls the query of Theorem 30, and otherwise the inner product. -/
theorem program26_query31 : program26[Proc.query31]? = some
    (.ite (M (v 6) =' k 1) (.call Proc.queryAt [v 0, v 1, M (v 6 +' k 1)] 0)
      (.call Proc.ipAt [v 0, v 1, v 2, v 3, v 4, v 5] 0)) :=
  program31_at ratParams26 Proc.query31

section stages

variable {lim : Limits} {N D₀ aX aY fr : ℕ} {X : Matrix (Fin N) (Fin D₀) ℤ}
  {Y : Matrix (Fin D₀) (Fin N) ℤ} {U : ℤ} {μ : ℕ → ℤ}

/-! ## From the threshold on -/

/-- The data structure of Theorem 30 with L and t written in another way. -/
private theorem DSReady.of_eq {m L L' t t' b0 : ℕ} {X' : Matrix (Fin N) (Fin (D m)) ℤ}
    {Y' : Matrix (Fin (D m)) (Fin N) ℤ} {hmL : m ≤ L} (hL : L = L') (ht : t = t')
    (h : DSReady ⟨L, m, N⟩ t hmL aX aY b0 X' Y' μ) :
    DSReady ⟨L', m, N⟩ t' (hL ▸ hmL) aX aY b0 X' Y' μ := by
  subst hL ht
  exact h

/-- The cells from fr on hold the flag 1, the base address, and the data structure of Theorem 30
with L = 21 m and t = ⌈m/9⌉ for the padded matrices. -/
structure Built26 (X : Matrix (Fin N) (Fin D₀) ℤ) (Y : Matrix (Fin D₀) (Fin N) ℤ) (fr : ℕ)
    (μ : ℕ → ℤ) : Prop where
  flag : μ fr = 1
  base : μ (fr + 1) = blockAt N D₀ fr
  structure30 : DSReady (par26 N D₀) (switch26 D₀) (Nat.le_mul_of_pos_left _ (by norm_num))
    (paddedXAt fr) (paddedYAt N D₀ fr) (blockAt N D₀ fr) (padInnerCols (D (logFour D₀)) X)
    (padInnerRows (D (logFour D₀)) Y) μ

/-- "For m ≥ 60, Theorem 30 thus applies": the preprocessing leaves the flag 1, the base address,
and the data structure of Theorem 30 with L = 21 m and t = ⌈m/9⌉, which makes the cells ready for
queries, and changes no cell outside the structure. -/
theorem pre31_program26_above (hm : 60 ≤ logFour D₀) (hin : Input31 lim ratParams26 X Y aX aY fr U)
    (hX : MatAt μ aX X) (hY : MatAt μ aY Y) :
    ∀ d, d + (21 * logFour D₀ + 7) ≤ lim.depth →
    Meets lim program26 Proc.pre31 d [N, D₀, aX, aY, fr] μ
      (tPre31 cShared30 ratParams26 N D₀) fun _ μ' =>
        Built26 X Y fr μ' ∧ Ready31 ratParams26 X Y aX aY fr μ' ∧
          SameOutside μ μ' fr (top (par26 N D₀) (switch26 D₀) (blockAt N D₀ fr) - fr) := by
  have hpre := pre31_program31 ratParams26 lim N D₀ aX aY fr X Y U μ hin hX hY
  rw [ratParams26_L] at hpre
  refine fun d hd => (hpre d hd).mono le_rfl ?_
  rintro - μ' ⟨hready, hsame⟩
  obtain ⟨hflag, hbase, hDS⟩ := hready.large hm
  rw [structEnd, ratParams26_m₀, if_neg (not_lt.mpr hm), parOf_ratParams26,
    switchOf31_ratParams26] at hsame
  exact ⟨⟨hflag, hbase, hDS.of_eq (ratParams26_L _) (switchOf31_ratParams26 _)⟩, hready, hsame⟩

/-- For m ≥ 60 a query returns the entry in the time of a query of Theorem 30 with L = 21 m and t =
⌈m/9⌉, keeps the cells ready, and changes only cells of the structure behind its first three. -/
theorem query31_program26_above (hm : 60 ≤ logFour D₀)
    (hin : Input31 lim ratParams26 X Y aX aY fr U) (hready : Ready31 ratParams26 X Y aX aY fr μ)
    (I J : Fin N) :
    ∀ d, d + 3 ≤ lim.depth →
    Meets lim program26 Proc.query31 d [(I : ℕ), (J : ℕ), N, D₀, aX, aY, fr] μ
      (tQueryAt (21 * logFour D₀) (logFour D₀) (switch26 D₀) + 20) fun r μ' =>
        r = (X * Y) I J ∧ Ready31 ratParams26 X Y aX aY fr μ' ∧ SameOutside μ μ' (fr + 3)
          (top (par26 N D₀) (switch26 D₀) (blockAt N D₀ fr) - (fr + 3)) := by
  have hquery := query31_program31 ratParams26 lim N D₀ aX aY fr X Y U μ I J hin hready
  rwa [tQuery31, structEnd, ratParams26_m₀, if_neg (not_lt.mpr hm), if_neg (not_lt.mpr hm),
    ratParams26_L, parOf_ratParams26, switchOf31_ratParams26] at hquery

/-! ## Below the threshold -/

/-- "(For m < 60, D is bounded by a constant, and the corollary holds trivially.)" The preprocessing
takes the time of finding m and 4^m, stores the flag 0, which makes the cells ready for queries, and
changes no cell but the three from fr on. -/
theorem pre31_program26_below (hm : logFour D₀ < 60) (hin : Input31 lim ratParams26 X Y aX aY fr U)
    (hX : MatAt μ aX X) (hY : MatAt μ aY Y) :
    ∀ d, d + (21 * logFour D₀ + 7) ≤ lim.depth →
    Meets lim program26 Proc.pre31 d [N, D₀, aX, aY, fr] μ (tLog4 (logFour D₀) + 30) fun _ μ' =>
        μ' fr = 0 ∧ Ready31 ratParams26 X Y aX aY fr μ' ∧ SameOutside μ μ' fr 3 := by
  have hpre := pre31_program31 ratParams26 lim N D₀ aX aY fr X Y U μ hin hX hY
  rw [ratParams26_L] at hpre
  refine fun d hd => (hpre d hd).mono (by simp [tPre31, ratParams26_m₀, hm]) ?_
  rintro - μ' ⟨hready, hsame⟩
  exact ⟨hready.small hm, hready, by simpa [structEnd, ratParams26_m₀, hm] using hsame⟩

/-- "(For m < 60, D is bounded by a constant, and the corollary holds trivially.)" A query returns
the entry in the time of an inner product of length D, and changes no cell. -/
theorem query31_program26_below (hm : logFour D₀ < 60)
    (hin : Input31 lim ratParams26 X Y aX aY fr U) (hready : Ready31 ratParams26 X Y aX aY fr μ)
    (I J : Fin N) :
    ∀ d, d + 3 ≤ lim.depth →
    Meets lim program26 Proc.query31 d [(I : ℕ), (J : ℕ), N, D₀, aX, aY, fr] μ
      (tIpAt D₀ + 20) fun r μ' => r = (X * Y) I J ∧ μ' = μ := by
  refine fun d hd => (query31_program31 ratParams26 lim N D₀ aX aY fr X Y U μ I J hin hready d
    hd).mono (by simp [tQuery31, ratParams26_m₀, hm]) ?_
  rintro r μ' ⟨hr, -, hsame⟩
  exact ⟨hr, funext fun a => hsame a (by simp [structEnd, ratParams26_m₀, hm]; omega)⟩

end stages

end Light.Sec4

end
end

section

/-!
# Corollary 26, the offline form, for programs of the light language

Corollary 26: "Hence, for every set W of positions of an N × N matrix, the entries (XY)[I, J], (I,
J) ∈ W, can be computed deterministically in O(|W| D^{0.437} + N²/D^{0.063}) time". This is
`Claim.Corollary_26_wanted`, here with "is solved in time T" read as a statement about programs of
the light language (`claim_corollary_26_wanted`).

The program is `program26`: for m = ⌈log₄ D⌉ ≥ 60 it builds and asks the data structure of Theorem
30 with L = 21 m and t = ⌈m/9⌉, and for m < 60 it computes inner products. The procedure
allInstances26 of that program solves the task on all instances (`allInstances26_program26`), with a
polynomially bounded need (`allInstancesNeed26_poly`), and for N ≥ D^18 its time is within the bound
(`allInstancesTime26_le`).

This is the form of Corollary 26 on which Corollary 16, and through it the second bounds of Theorems
19 and 22, rest: a procedure that other procedures call. The statement about one program that reads
the input of the problem is `wordRam_corollary_26_wanted`.
-/

public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec

/-- The time of allInstances26 is monotone in the number of wanted positions and does not depend on
the bound on the entries. -/
private theorem allInstancesTime26_mono (c N D₀ : ℕ) {w w' : ℕ} (U U' : ℕ) (hw : w ≤ w') :
    allInstancesTime26 c [N, D₀, w, U] ≤ allInstancesTime26 c [N, D₀, w', U'] := by
  change 400 + (if D₀ ^ 18 ≤ N then tOffline32 c ratParams26 N D₀ w else 40 * ((w + 1) * (D₀ + 1)))
    ≤ 400 + (if D₀ ^ 18 ≤ N then tOffline32 c ratParams26 N D₀ w' else 40 * ((w' + 1) * (D₀ + 1)))
  split_ifs
  · unfold tOffline32
    have := Nat.mul_le_mul_right (tQuery31 ratParams26 D₀ + 30) hw
    omega
  · have := Nat.mul_le_mul_right (D₀ + 1) (show w + 1 ≤ w' + 1 by omega)
    omega

/-- **The procedure allInstances26 of `program26` solves the task on all instances**: the program
holds allInstances26, regimeTest26 and the brute force at their numbers. -/
theorem allInstances26_program26 : SolvesN thinTask program26 Proc.allInstances26
    (allInstancesTime26 cShared30) allInstancesNeed26 :=
  allInstances26_solves (program31_at _ Proc.allInstances26) (program31_at _ Proc.regimeTest26)
    (at_base58 rfl _) fun R lim => (offline32_program31 _ lim).append R

/-- **Corollary 26, last sentence, for programs of the light language.** -/
theorem claim_corollary_26_wanted : Claim.Corollary_26_wanted lightModel := by
  intro _
  obtain ⟨C, hC⟩ := allInstancesTime26_le cShared30
  refine ⟨C, fun N D₀ w _ => (allInstancesTime26 cShared30 [N, D₀, w, 0] : ℝ),
    ⟨_, _, _, _, allInstancesNeed26_poly, allInstances26_program26,
      fun N D₀ w w' U u _ _ _ hw _ => ?_⟩,
    fun N D₀ w u hD hN _ => hC N D₀ w 0 hD hN⟩
  change (allInstancesTime26 cShared30 [N, D₀, w, U] : ℝ) ≤
      (allInstancesTime26 cShared30 [N, D₀, w', 0] : ℝ)
  exact_mod_cast allInstancesTime26_mono cShared30 N D₀ U 0 hw

end Light.Sec4

end
end

section

/-!
# Corollaries 15 and 16 on the word RAM

The route, as in the paper.  The number of triangles through a query pair is an entry of the product
of the two biadjacency matrices, and detection follows from counting.  So Theorem 5 gives the first
case of Corollary 15; splitting the query pairs into pieces gives the general case; and the offline
form of Corollary 26 gives Corollary 16.  These are claims about programs of the light language
(`claim_corollary_15_first`, `claim_corollary_15`, `claim_corollary_16`).  The outermost procedures
for the input layout and the compiler (`Light.Sec3.realized_lopCount`,
`Light.Sec3.realized_lopDetect`, together `lopRealized`) carry them to the word RAM.
-/

public section

open ThreeSumApsp ThreeSumApsp.WordRam

namespace Light.Sec3

/-- Corollary 15, the case of at most `n²/√D` query pairs, for programs of the light language. -/
theorem claim_corollary_15_first : Claim.Corollary_15_first lightModel :=
  Corollary15.first_of_theorem_5 _ Sec2.claim_theorem_5
    claim_lopCountFromThinProduct claim_lopDetectFromCount

/-- Corollary 15, the general case, for programs of the light language. -/
theorem claim_corollary_15 : Claim.Corollary_15_general lightModel :=
  Corollary15.general_of_theorem_5 _ Sec2.claim_theorem_5
    claim_lopCountFromThinProduct claim_lopSplit claim_lopDetectFromCount

/-- Corollary 16 for programs of the light language. -/
theorem claim_corollary_16 : Claim.Corollary_16 lightModel :=
  Corollary16.of_corollary_26 _ Sec4.claim_corollary_26_wanted
    claim_lopCountFromThinProduct claim_lopDetectFromCount

/-- The outermost procedures and the compiler carry the running times of both problems to the word
RAM. -/
theorem lopRealized : FromClaims.LopRealized lightModel :=
  ⟨realized_lopCount, realized_lopDetect⟩

end Light.Sec3

namespace ThreeSumApsp

/-- **Corollary 15**, on the word RAM. -/
theorem wordRam_corollary_15 : Items.Corollary_15 :=
  FromClaims.Corollary15.of_claim _ Light.Sec3.lopRealized Light.Sec3.claim_corollary_15

/-- **Corollary 16**, on the word RAM. -/
theorem wordRam_corollary_16 : Items.Corollary_16 :=
  FromClaims.Corollary16.of_claim _ Light.Sec3.lopRealized Light.Sec3.claim_corollary_16

end ThreeSumApsp

end
end

section

/-!
# All-edges Exact Triangle in time `n^{3−0.00175}`, for all sizes

Theorem 19 with Corollary 16 for the all-edges host, and brute force below a threshold:
`claim_aeUniform : Claim.ExactTriangleUniform aeModel 0.00175 1`.
-/

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

variable {lim : Limits} {d : ℕ}

/-- chooseAE(n, U, ab, bc, ac, out, fr): calls p₁ if n < n₀, and p₂ if not. -/
def aeBySizeBody (n₀ p₁ p₂ : ℕ) : Stmt :=
  .ite (v 0 <' k n₀) (.call p₁ [v 0, v 1, v 2, v 3, v 4, v 5, v 6] 0)
    (.call p₂ [v 0, v 1, v 2, v 3, v 4, v 5, v 6] 0)

theorem aeBySize_spec {P₀ R : Program} {n₀ p₁ p₂ : ℕ} {T₁ T₂ : ℕ → ℕ → ℕ} {r₁ r₂ : ℕ → ℕ → Need}
    (h₁ : Solves aeTask P₀ p₁ T₁ r₁) (h₂ : Solves aeTask P₀ p₂ T₂ r₂) {x : AEInst} {μ : ℕ → ℤ}
    {fr : ℕ} (hpre : x.Pre μ fr) (hok : (bySizeNeed n₀ r₁ r₂ x.n x.U).Ok lim fr d) :
    Ends lim (P₀ ++ R) d (aeBySizeBody n₀ p₁ p₂) ⟨frame (aeTask.args x ++ [(fr : ℤ)]), μ⟩
      (bySizeTime n₀ T₁ T₂ x.n x.U + 2) fun σ' => aeTask.Post x μ fr (σ'.loc 0) σ'.mem := by
  have hword : ((n₀ + (r₁ x.n x.U).word + (r₂ x.n x.U).word : ℕ) : ℤ) ≤ lim.word := hok.word
  have hdep : d + (1 + (r₁ x.n x.U).depth + (r₂ x.n x.U).depth) ≤ lim.depth := hok.depth
  have hok₁ : (r₁ x.n x.U).Ok lim fr (d + 1) := hok.mono (by simp only [bySizeNeed]; omega)
    (by simp only [bySizeNeed]; omega) (by simp only [bySizeNeed]; omega)
  have hok₂ : (r₂ x.n x.U).Ok lim fr (d + 1) := hok.mono (by simp only [bySizeNeed]; omega)
    (by simp only [bySizeNeed]; omega) (by simp only [bySizeNeed]; omega)
  have hm₁ : Meets lim (P₀ ++ R) p₁ (d + 1) [x.n, x.U, x.ab, x.bc, x.ac, x.out, fr] μ (T₁ x.n x.U)
      (aeTask.Post x μ fr) := h₁.meets R x fr hpre hok₁
  have hm₂ : Meets lim (P₀ ++ R) p₂ (d + 1) [x.n, x.U, x.ab, x.bc, x.ac, x.out, fr] μ
      (T₂ x.n x.U) (aeTask.Post x μ fr) := h₂.meets R x fr hpre hok₂
  change Ends lim (P₀ ++ R) d (aeBySizeBody n₀ p₁ p₂)
    ⟨frame [x.n, x.U, x.ab, x.bc, x.ac, x.out, fr], μ⟩ _ _
  unfold bySizeTime
  refine Ends.iteLast (fun hc => ?_) (fun hc => ?_)
  · rw [if_pos (show x.n < n₀ by simp at hc; omega)]
    exact Ends.callTo hm₁ fun _ _ h => h
  · rw [if_neg (show ¬ x.n < n₀ by simp at hc; omega)]
    exact Ends.callTo hm₂ fun _ _ h => h

/-- **Two algorithms for all-edges Exact Triangle, chosen by the size of the instance.** -/
theorem closure_aeChooseBySize : Closure.ChooseBySize aeModel := by
  refine fun n₀ => ⟨14, fun T₁ T₂ hT₁ hT₂ => ?_⟩
  obtain ⟨Q₁, p₁, Tn₁, r₁, hr₁, hs₁, ht₁⟩ := hT₁
  obtain ⟨Q₂, p₂, Tn₂, r₂, hr₂, hs₂, ht₂⟩ := hT₂
  have g₁ : Solves aeTask (Program.behind Q₁ Q₂) p₁ Tn₁ r₁ := hs₁.append _
  have g₂ : Solves aeTask (Program.behind Q₁ Q₂) (p₂ + Q₁.length) Tn₂ r₂ :=
    ChooseHost.solves_behind hs₂ Q₁
  refine ⟨Program.behind Q₁ Q₂ ++ [aeBySizeBody n₀ p₁ (p₂ + Q₁.length)],
    (Program.behind Q₁ Q₂).length, fun n U => bySizeTime n₀ Tn₁ Tn₂ n U + 2,
    bySizeNeed n₀ r₁ r₂, ChooseHost.polyNeed_bySize n₀ hr₁ hr₂, ?_, fun n U u hn hU hu => ?_⟩
  · refine ⟨aeBySizeBody n₀ p₁ (p₂ + Q₁.length), by simp, fun R lim d x μ fr hpre hok => ?_⟩
    rw [List.append_assoc]
    exact aeBySize_spec g₁ g₂ hpre hok
  · simp only [bySizeTime]
    push_cast
    split_ifs
    · linarith [ht₁ n U u hn hU hu]
    · linarith [ht₂ n U u hn hU hu]

/-- A larger time. -/
theorem closure_aeMono : Closure.MonoExactTriangle aeModel :=
  fun _ _ hle hT => SolvedIn.mono hT hle

/-- Theorem 19 by Corollary 26, for the all-edges host. -/
theorem claim_ae_theorem_19 : Claim.Theorem_19_explicit aeModel 0.00175 1 :=
  Theorem19.explicit_of_theorem_17_corollary_16 _ claim_ae_theorem_17₂₆ claim_corollary_16

/-- **All-edges Exact Triangle in time `K s^{3−0.00175} (log s + 1) (1 + log u)²`.** -/
theorem claim_aeUniform : Claim.ExactTriangleUniform aeModel 0.00175 1 :=
  exactTriangleUniform_of_explicit _ 1 (by norm_num) (by norm_num) claim_ae_theorem_19
    claim_aeBruteForce closure_aeChooseBySize closure_aeMono

end Light.Sec3

end
end

section

/-!
# Theorem 19 on the word RAM

The route, as in the paper.  Theorem 17 reduces Exact Triangle to instances of the lopsided triangle
problem.  With the parameters `D` and `g` of Section 3.3 and Corollary 15 for the instances the
total is `O(n^{3−1/648} log² n)` (`claim_theorem_19_usingTheorem5`); with Corollary 16 it is
`O(n^{3−ε'} log n)`, `ε' = 0.00175` (`claim_theorem_19_usingCorollary26`).  Both are claims about
programs of the light language that keep the dependence on `κ`.  The outermost procedure for the
input layout and the compiler (`Light.Sec3.realized_exactTriangle`) carry them to the word RAM.
The third bound of the theorem, `O(n^{3−ε_T})`, follows from the second, so it rests on Corollary 16
and not on Corollary 15.

Section 3.4 needs the two bounds for all numbers of vertices and all bounds on the weights:
`claim_exactTriangleUniform_usingTheorem5`, `claim_exactTriangleUniform_usingCorollary26`.  They
combine the program with brute force below a threshold, as in the proof ("smaller instances are
solved by brute force").
-/

public section

open ThreeSumApsp ThreeSumApsp.WordRam

namespace Light.Sec3

/-- Theorem 19, the bound using Theorem 5, for programs of the light language. -/
theorem claim_theorem_19_usingTheorem5 : Claim.Theorem_19_explicit lightModel (1 / 648) 2 :=
  Theorem19.explicit_of_theorem_17_corollary_15 _ claim_theorem_17₅ claim_corollary_15_first

/-- Theorem 19, the bound using Corollary 26, for programs of the light language. -/
theorem claim_theorem_19_usingCorollary26 : Claim.Theorem_19_explicit lightModel 0.00175 1 :=
  Theorem19.explicit_of_theorem_17_corollary_16 _ claim_theorem_17₂₆ claim_corollary_16

/-- A program that solves Exact Triangle in time `T` solves it in every larger time. -/
private theorem closure_monoExactTriangle : Closure.MonoExactTriangle lightModel :=
  fun _ _ hle hT => SolvedIn.mono hT hle

/-- The bound using Theorem 5, for all numbers of vertices and all bounds on the weights. -/
theorem claim_exactTriangleUniform_usingTheorem5 :
    Claim.ExactTriangleUniform lightModel (1 / 648) 2 :=
  exactTriangleUniform_of_explicit _ 2 (by norm_num) (by norm_num) claim_theorem_19_usingTheorem5
    claim_bruteForce closure_chooseBySize closure_monoExactTriangle

/-- The bound using Corollary 26, for all numbers of vertices and all bounds on the weights. -/
theorem claim_exactTriangleUniform_usingCorollary26 :
    Claim.ExactTriangleUniform lightModel 0.00175 1 :=
  exactTriangleUniform_of_explicit _ 1 (by norm_num) (by norm_num) claim_theorem_19_usingCorollary26
    claim_bruteForce closure_chooseBySize closure_monoExactTriangle

end Light.Sec3

namespace ThreeSumApsp

/-- **Theorem 19**, on the word RAM. -/
theorem wordRam_theorem_19 : Items.Theorem_19 :=
  FromClaims.Theorem19.of_claim Light.lightModel Light.Sec3.realized_exactTriangle
    (Theorem19.first_of_explicit _ Light.Sec3.claim_theorem_19_usingTheorem5)
    (Theorem19.second_of_explicit _ Light.Sec3.claim_theorem_19_usingCorollary26)

/-- The third bound of the theorem, `O(n^{3−ε_T})`. -/
theorem WordRam.Items.Theorem_19.rounded (h : Items.Theorem_19) :
    SolvedInTime EndStatement.ExactTriangle (3 - 0.0017) 0 :=
  h.2.2

end ThreeSumApsp

end
end

section

/-!
# 3SUM with polylogarithmic factors only

Theorem 22 states the time `n^{2−δ/2+o(1)}` for 3SUM, where `n^{3−δ}` is the time for Exact
Triangle. The two reductions as programmed here (`ChanHe.claim_CH20_Theorem_5_1`, `isHost_c3`) lose
polylogarithmic factors only: 3SUM on `n` numbers makes `(log n)^{O(1)}` instances of
Convolution-3SUM of length `N = n (log n)^{O(1)}`, and each of them `2t` instances of Exact Triangle
on `t = ⌊√N⌋ + 1` vertices per part. So the time is `O(n^{2−δ/2} (log n)^{O(1)})`.

The route: Convolution-3SUM from Exact Triangle (`c3_solvedIn_explicit`); its time at the lengths
`N = Õ(n)` is `Õ(n^{2−δ/2})` (`Polylog.c3_class`, by the closure lemmas of `IsPowPolylog`); the sum
over the instances of `ChanHe.claim_CH20_Theorem_5_1` (`threeSum_polylog_claim`); the transfer to
the word RAM (`threeSum_solvedInPolylogTime`, the result).
-/

public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.WordRam Filter Asymptotics

/-- The time of Convolution-3SUM at the lengths `N n = Õ(n)` and the bounds `mag n` that the
reduction from 3SUM asks for is `Õ(n^{2−δ/2})`. -/
theorem Polylog.c3_class {N : ℕ → ℕ} {mag : ℕ → ℝ} {c' κ' C K δ : ℝ} (e : ℕ) (hδ1 : δ ≤ 1)
    (hN : IsPowPolylog (fun n => (N n : ℝ)) 1)
    (hb : ∀ n : ℕ, 1 ≤ n → 1 ≤ N n ∧ 1 ≤ mag n ∧ mag n ≤ c' * (n : ℝ) ^ κ') :
    IsPowPolylog (fun n => C * (N n : ℝ) ^ (3 / 2 : ℝ) * (1 + logU (mag n)) +
      2 * ((Nat.sqrt (N n) + 1 : ℕ) : ℝ) * uniformTime K δ e (Nat.sqrt (N n) + 1) (3 * mag n))
      (2 - δ / 2) := by
  have hmag : ∀ n : ℕ, 1 ≤ n → 1 ≤ mag n ∧ mag n ≤ c' * (n : ℝ) ^ κ' := fun n hn => (hb n hn).2
  -- the length to the power 3/2, and the two logarithms of the bound
  have hlen := hN.rpow (r := 3 / 2) (by norm_num)
  have hlog1 := (isPowPolylog_const 1).add (isPowPolylog_logU_of_le hmag)
  have hlog3 := ((isPowPolylog_const 1).add (isPowPolylog_logU_of_le (mag := fun n => 3 * mag n)
    (c := 3 * c') fun n hn => ⟨by linarith [(hmag n hn).1], by
      rw [mul_assoc]
      linarith [(hmag n hn).2]⟩)).pow 2
  -- the number of vertices, its power 3 - δ and its logarithm
  have hsize : IsPowPolylog (fun n => ((Nat.sqrt (N n) + 1 : ℕ) : ℝ)) (1 * (1 / 2)) := by
    refine ((hN.rpow (r := 1 / 2) (by norm_num)).const_mul 2).mono_left_of_nonneg
      (Eventually.of_forall fun n => by positivity) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact natSqrt_succ_le (hb n hn).1
  have hsizePow := hsize.rpow (r := 3 - δ) (by linarith)
  have hsizeLog := ((hsize.isBigOPow
    (by norm_num : (1 * (1 / 2) : ℝ) < 1)).isPowPolylog_log_natCast.add
    (isPowPolylog_const 1)).pow e
  -- the sum
  refine (((hlen.mul hlog1).const_mul C).mono (by linarith)).add
    (((hsize.const_mul 2).mul (((hsizePow.mul hsizeLog).mul hlog3).const_mul K)).mono
      (by linarith)) |>.congr (Eventually.of_forall fun n => ?_)
  simp only [uniformTime]
  ring

/-- **3SUM in time `O(n^{2−δ/2} (log n)^{O(1)})`** by programs of the light language, if Exact
Triangle is solved in the uniform time with exponent `3 − δ`. -/
theorem threeSum_polylog_claim {δ : ℝ} {e : ℕ} (hδ1 : δ ≤ 1)
    (hu : Claim.ExactTriangleUniform lightModel δ e) (κ : ℝ) (hκ : 0 ≤ κ) :
    ∃ T : ℕ → ℝ → ℝ, SolvedIn s3Task T ∧
      UpperPowPolylog (fun n => T n ((n : ℝ) ^ κ)) (2 - δ / 2) := by
  obtain ⟨K, hK, hT⟩ := hu
  obtain ⟨E, Num, mag, N, c', κ', hE, hNum, hN, hb, hF⟩ :=
    ChanHe.claim_CH20_Theorem_5_1 κ hκ
  obtain ⟨C, hC, hown⟩ := exists_c3Own_le
  obtain ⟨T', hs, hle⟩ := hF _ (c3_solvedIn_explicit hC hown (T := uniformTime K δ e) hT)
  have hclass := (hE.abs.mono (by linarith : (3 / 2 : ℝ) ≤ 2 - δ / 2)).add
    ((hNum.abs.mul (Polylog.c3_class (C := C) (K := K) e hδ1 hN hb)).mono
      (by linarith : (0 : ℝ) + (2 - δ / 2) ≤ 2 - δ / 2))
  refine ⟨T', hs, hclass.upperPowPolylog.mono_left ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hlog1 := (logU_pos (mag n)).le
  have hlog3 := (logU_pos (3 * mag n)).le
  have hlogS : 0 ≤ Real.log ((Nat.sqrt (N n) + 1 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.le_add_left 1 _)
  have hK0 : 0 ≤ K := by linarith
  refine (hle n hn).trans (add_le_add (le_abs_self _)
    (mul_le_mul_of_nonneg_right (le_abs_self _) ?_))
  rw [uniformTime]
  positivity

/-- 3SUM in time `O(n^{2−δ/2} (log n)^{O(1)})` on the word RAM, if Exact Triangle is solved in the
uniform time with exponent `3 − δ`. -/
theorem threeSum_solvedInPolylogTime {δ : ℝ} {e : ℕ} (hδ1 : δ ≤ 1)
    (hu : Claim.ExactTriangleUniform lightModel δ e) :
    SolvedInPolylogTime EndStatement.ThreeSum (2 - δ / 2) := by
  intro κ
  obtain ⟨T, hs, C, e', hb⟩ := threeSum_polylog_claim hδ1 hu κ (Nat.cast_nonneg κ)
  exact ⟨e', FromClaims.solvedAt_of_realized T κ (realized_threeSum T hs) hb⟩

end Light.Sec3

end
end

section

/-!
# Theorem 22 on the word RAM

"Plug Theorem 19 into Theorem 21."  Each bound has three ingredients.

1. The paper's deduction between running times, proved for every reading `M` of the sentence "is
   solved by a deterministic algorithm in time T" (lemmas such as `threeSum_of_uniform_theorem_21a`;
   nothing is assumed about `M`).
2. The reading `lightModel`, in which the sentence means that a program of the light language solves
   the task within T steps.  For this reading the reductions that Theorem 21 cites are theorems,
   because they are written as programs that call an arbitrary solver (`Sec3.claim_…`); so
   Theorem 21 holds for it: `claim_theorem_21a` for 3SUM, `claim_theorem_21b_minPlus` and
   `claim_theorem_21b_apsp` for the (min,+)-product and APSP.
3. The way to the machine: a solver of a task, with one more procedure for the input layout,
   compiled, is a program of the word RAM that takes a constant times as many steps
   (`Sec3.realized_threeSum`, `realized_minPlusProduct`, `realized_apsp`).

From a bound `O(s^{3−δ} (log s)^e)` for Exact Triangle this gives

* 3SUM in `O(n^a)` time for every `a > 2 − δ/2` (`threeSum_of_uniform`);
* the (min,+)-product and APSP in `O(n^{3−δ/3} (log n)^{O(1)})` time (`minPlus_polylog_of_uniform`,
  `apsp_polylog_of_uniform`), and so in `O(n^a)` time for every `a > 3 − δ/3`
  (`SolvedInPolylogTime.solvedInTime`).

The theorem is the case `δ = 1/648` (using Theorem 5) and the case `δ = ε' = 0.00175` (using
Corollary 26).  For 3SUM the programs lose polylogarithmic factors only
(`Theorem22.threeSum_polylog`); the printed form with `n^{o(1)}` follows
(`SolvedInPolylogTime.solvedInLittleOTime`).
-/

public section

open ThreeSumApsp ThreeSumApsp.WordRam

namespace Light.Sec3

/-! ## Theorem 21 for programs of the light language -/

/-- Theorem 21(a): 3SUM from Exact Triangle, through Convolution-3SUM. -/
theorem claim_theorem_21a : Claim.Theorem_21a lightModel :=
  Theorem21a.of_CH20_VW13 _ ChanHe.claim_CH20_Theorem_5_1
    claim_VW13_Theorem_4_3

/-- Theorem 21(b): the (min,+)-product from Exact Triangle, through Negative Triangle. -/
theorem claim_theorem_21b_minPlus : Claim.Theorem_21b_minPlus lightModel :=
  Theorem21b.minPlus_of_VW13_VW18 _ claim_VW13_Theorem_3_3
    claim_VW18_Theorem_4_2

/-- Theorem 21(b): APSP from Exact Triangle, through the (min,+)-product. -/
theorem claim_theorem_21b_apsp : Claim.Theorem_21b_apsp lightModel :=
  Theorem21b.apsp_of_minPlus _ claim_theorem_21b_minPlus claim_apspFromMinPlus

/-! ## A bound for Exact Triangle, plugged into Theorem 21 -/

/-- 3SUM in `O(n^a)` time for every `a > 2 − δ/2`. -/
theorem threeSum_of_uniform {δ : ℝ} {e : ℕ} (hδ : δ ≤ 1)
    (hu : Claim.ExactTriangleUniform lightModel δ e) {a : ℝ} (ha : 2 - δ / 2 < a) :
    SolvedInTime EndStatement.ThreeSum a 0 :=
  FromClaims.solvedInTime_of_claim realized_threeSum
    ((threeSum_of_uniform_theorem_21a _ e hδ hu claim_theorem_21a).mono
      fun _ hf => hf.upperBigOPow ha)

/-- The (min,+)-product in `O(n^{3−δ/3} (log n)^{O(1)})` time. -/
theorem minPlus_polylog_of_uniform {δ : ℝ} {e : ℕ} (hδ : δ ≤ 1)
    (hu : Claim.ExactTriangleUniform lightModel δ e) :
    SolvedInPolylogTime EndStatement.MinPlusProduct (3 - δ / 3) :=
  FromClaims.solvedInPolylogTime_of_claim realized_minPlusProduct
    (minPlus_of_uniform_theorem_21b _ e hδ hu claim_theorem_21b_minPlus)

/-- APSP in `O(n^{3−δ/3} (log n)^{O(1)})` time. -/
theorem apsp_polylog_of_uniform {δ : ℝ} {e : ℕ} (hδ : δ ≤ 1)
    (hu : Claim.ExactTriangleUniform lightModel δ e) :
    SolvedInPolylogTime EndStatement.APSP (3 - δ / 3) :=
  FromClaims.solvedInPolylogTime_of_claim realized_apsp
    (apsp_of_uniform_theorem_21b _ e hδ hu claim_theorem_21b_apsp)

end Light.Sec3

namespace ThreeSumApsp

/-- **Theorem 22**, on the word RAM: the bounds using Theorem 5. -/
theorem wordRam_theorem_22_first : Items.Theorem_22_first := by
  have hu := Light.Sec3.claim_exactTriangleUniform_usingTheorem5
  have hminPlus := Light.Sec3.minPlus_polylog_of_uniform (by norm_num) hu
  have hapsp := Light.Sec3.apsp_polylog_of_uniform (by norm_num) hu
  rw [show (3 : ℝ) - 1 / 648 / 3 = 3 - 1 / 1944 by norm_num] at hminPlus hapsp
  exact ⟨Light.Sec3.threeSum_of_uniform (by norm_num) hu (by norm_num), hminPlus, hapsp,
    hminPlus.solvedInTime (by norm_num), hapsp.solvedInTime (by norm_num)⟩

/-- **Theorem 22**, on the word RAM: the bounds using Corollary 26. -/
theorem wordRam_theorem_22_second : Items.Theorem_22_second :=
  have hu := Light.Sec3.claim_exactTriangleUniform_usingCorollary26
  have hminPlus := Light.Sec3.minPlus_polylog_of_uniform (by norm_num) hu
  have hapsp := Light.Sec3.apsp_polylog_of_uniform (by norm_num) hu
  ⟨Light.Sec3.threeSum_of_uniform (by norm_num) hu (by norm_num), hminPlus, hapsp,
    hminPlus.solvedInTime (by norm_num), hapsp.solvedInTime (by norm_num)⟩

/-- The bound for 3SUM using Corollary 26. -/
theorem WordRam.Items.Theorem_22_second.threeSum (h : Items.Theorem_22_second) :
    SolvedInTime EndStatement.ThreeSum 1.9992 0 :=
  h.1

/-- The bound for the (min,+)-product using Corollary 26. -/
theorem WordRam.Items.Theorem_22_second.minPlus (h : Items.Theorem_22_second) :
    SolvedInTime EndStatement.MinPlusProduct 2.99942 0 :=
  h.2.2.2.1

/-- The bound for APSP using Corollary 26. -/
theorem WordRam.Items.Theorem_22_second.apsp (h : Items.Theorem_22_second) :
    SolvedInTime EndStatement.APSP 2.99942 0 :=
  h.2.2.2.2

/-- Theorem 22, on the word RAM, with `(log n)^{O(1)}` in place of `n^{o(1)}`: 3SUM in
`O(n^{2−1/1296} (log n)^{O(1)})` and in `O(n^{2−ε'/2} (log n)^{O(1)})` time.

NOTE.  Theorem 22 has `n^{o(1)}` here.  The programs give `(log n)^{O(1)}`, and the printed form
follows (`wordRam_theorem_22_threeSum`). -/
theorem Theorem22.threeSum_polylog :
    SolvedInPolylogTime EndStatement.ThreeSum (2 - 1 / 1296) ∧
      SolvedInPolylogTime EndStatement.ThreeSum (2 - 0.00175 / 2) := by
  have hfirst := Light.Sec3.threeSum_solvedInPolylogTime (by norm_num)
    Light.Sec3.claim_exactTriangleUniform_usingTheorem5
  rw [show (2 : ℝ) - 1 / 648 / 2 = 2 - 1 / 1296 by norm_num] at hfirst
  exact ⟨hfirst, Light.Sec3.threeSum_solvedInPolylogTime (by norm_num)
    Light.Sec3.claim_exactTriangleUniform_usingCorollary26⟩

/-- **Theorem 22**, on the word RAM: 3SUM in `n^{2−1/1296+o(1)}` and in `n^{2−ε'/2+o(1)}`
time. -/
theorem wordRam_theorem_22_threeSum : Items.Theorem_22_threeSum :=
  ⟨Theorem22.threeSum_polylog.1.solvedInLittleOTime,
    Theorem22.threeSum_polylog.2.solvedInLittleOTime⟩

end ThreeSumApsp

end
end

section

/-!
# APSP from all-edges Exact Triangle

All pairs from all-edges Exact Triangle (`isHost_pa`), the (min,+)-product from all pairs
(`isHost_mp`), APSP by repeated squaring (`claim_apspFromMinPlus`).  From a time
`K s^{3−δ} (log s + 1)^e (1 + log u)²` for all-edges Exact Triangle this gives APSP in
`O(n^{3−δ} (log n)^{O(1)})` time on the word RAM (`apsp_polylog_of_aeUniform`): the whole saving
`δ` is kept.
-/

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.WordRam

/-- **All pairs from all-edges Exact Triangle**, in time `O(T(n, 6u) log u)`. -/
theorem pairs_solvedIn {T : ℕ → ℝ → ℝ} (hT : SolvedIn aeTask T)
    (hsq : ∀ (n : ℕ) (u : ℝ), 1 ≤ n → (n : ℝ) ^ 2 ≤ T n u) :
    SolvedIn pairsTask fun n u => 6000 * (T n (6 * u) * logU u) := by
  refine isHost_pa.solvedIn hT fun Tn hTn n U u hn hU hu => ?_
  have h6 : (Tn n (6 * U) : ℝ) ≤ T n (6 * u) :=
    hTn n (6 * U) (6 * u) hn (by omega) (by push_cast; linarith)
  have hL := ntLevels_le hU hu
  have hX := hsq n (6 * u) hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog := log_two_le_logU u
  have hl2 : (0.69 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hL0 : (0 : ℝ) ≤ ntLevels U := Nat.cast_nonneg _
  set X := T n (6 * u)
  set lg := logU u
  have hnn : (n : ℝ) * n ≤ X := by nlinarith
  have hX1 : 1 ≤ X := by nlinarith
  simp only [paTime]
  push_cast
  -- `250 n² + 400 ≤ 650 X ≤ 943 X lg` and `L (250 n² + 200 + 2 Tn) ≤ 10 lg · 452 X`
  have h1 : (250 * ((n : ℝ) * n) + 400) ≤ 943 * (X * lg) := by nlinarith
  have h2 : (ntLevels U : ℝ) * (250 * ((n : ℝ) * n) + 200 + 2 * (Tn n (6 * U) : ℝ)) ≤
      (10 * lg) * (452 * X) :=
    mul_le_mul hL (by nlinarith) (by positivity) (by linarith)
  nlinarith

/-- **The (min,+)-product from all-edges Exact Triangle**, in time `O(T(n, 36u) log² u)`. -/
theorem mp_solvedIn {T : ℕ → ℝ → ℝ} (hT : SolvedIn aeTask T)
    (hsq : ∀ (n : ℕ) (u : ℝ), 1 ≤ n → (n : ℝ) ^ 2 ≤ T n u) :
    ∃ C : ℝ, 0 ≤ C ∧ SolvedIn mpTask fun n u =>
      C * (6000 * (T n (6 * (6 * u)) * logU (6 * u)) * logU u) := by
  obtain ⟨C₃, hC₃, hmp⟩ := MinPlusFromNeg.mpTime_dominated
  refine ⟨C₃, hC₃, isHost_mp.solvedIn (pairs_solvedIn hT hsq) fun Tn hTn n U u hn hU hu =>
    hmp ⟨_, Tn, n, U, u⟩ ⟨⟨hTn, hn, hU, hu⟩, fun u' => ?_⟩⟩
  have hX := hsq n (6 * u') hn
  have hlog := log_two_le_logU u'
  have hl2 : (0.69 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  nlinarith [sq_nonneg (n : ℝ)]

/-- `(⌈log₂ n⌉ + 1) = O(log n)`, as an eventual bound. -/
private theorem isPowPolylog_clog : IsPowPolylog (fun n : ℕ => (Nat.clog 2 n : ℝ) + 1) 0 := by
  obtain ⟨C, hC, h⟩ := dominated_clog_add_one_log 2
  refine (isPowPolylog_log.const_mul C).mono_left_of_nonneg
    (.of_forall fun n => by positivity) ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have := h n hn
  have hlog : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  exact this

/-- **APSP from all-edges Exact Triangle**: with exponent `3 − δ` for all-edges Exact Triangle,
APSP takes `O(n^{3−δ} (log n)^{O(1)})` time on the word RAM. -/
theorem apsp_polylog_of_aeUniform {δ : ℝ} {e : ℕ} (hδ : δ ≤ 1)
    (hu : Claim.ExactTriangleUniform aeModel δ e) :
    SolvedInPolylogTime EndStatement.APSP (3 - δ) := by
  obtain ⟨K, hK, hex⟩ := hu
  have hgood := goodTime_uniformTime e hK hδ
  have hsq : ∀ (n : ℕ) (u : ℝ), 1 ≤ n → (n : ℝ) ^ 2 ≤ uniformTime K δ e n u := fun n u hn =>
    (le_mul_of_one_le_right (by positivity) (one_le_one_add_logU u)).trans (hgood.1 n u hn)
  obtain ⟨C, hC, hmp⟩ := mp_solvedIn hex hsq
  obtain ⟨ca, C₀, hca, hap⟩ := claim_apspFromMinPlus
  refine FromClaims.solvedInPolylogTime_of_claim realized_apsp fun κ hκ => ⟨_, hap _ hmp, ?_⟩
  -- every factor is of a known class along `u = n^κ`
  have hκ1 : (0 : ℝ) ≤ κ + 1 := by linarith
  have hmag : ∀ c : ℝ, 1 ≤ c → IsPowPolylog (fun n : ℕ => logU (c * (n : ℝ) ^ (κ + 1))) 0 :=
    fun c hc => isPowPolylog_logU_mul_rpow hc hκ1
  have huT : ∀ c : ℝ, 1 ≤ c →
      IsPowPolylog (fun n : ℕ => uniformTime K δ e n (c * (n : ℝ) ^ (κ + 1))) (3 - δ) :=
    fun c hc => (((isPowPolylog_rpow_mul_log_add_one_pow (3 - δ) e).mul
      (((isPowPolylog_const 1).add (hmag c hc)).pow 2)).const_mul K).mono
        (le_of_eq (by push_cast; ring))
  have h36 : (1 : ℝ) ≤ 6 * (6 * ca) := by linarith
  have h6 : (1 : ℝ) ≤ 6 * ca := by linarith
  have hprod : IsPowPolylog (fun n : ℕ => C * (6000 * (uniformTime K δ e n
      (6 * (6 * ca) * (n : ℝ) ^ (κ + 1)) * logU (6 * ca * (n : ℝ) ^ (κ + 1))) *
        logU (ca * (n : ℝ) ^ (κ + 1)))) (3 - δ) :=
    ((((huT _ h36).mul (hmag _ h6)).const_mul 6000).mul (hmag _ hca)).const_mul C |>.mono
      (le_of_eq (by ring))
  have hwrite : IsPowPolylog (fun n : ℕ => C₀ * ((n : ℝ) ^ 2 *
      (1 + logU (ca * (n : ℝ) ^ (κ + 1))))) (3 - δ) :=
    (((isBigOPow_natCast_pow 2).isPowPolylog.mul ((isPowPolylog_const 1).add (hmag _ hca))).const_mul
      C₀).mono (by push_cast; linarith)
  have htotal := (isPowPolylog_clog.mul (hprod.add hwrite)).mono (b := 3 - δ) (by linarith)
  refine htotal.upperPowPolylog.mono_left (Filter.eventually_atTop.2 ⟨1, fun n hn => le_of_eq ?_⟩)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hpow : (n : ℝ) * (n : ℝ) ^ κ = (n : ℝ) ^ (κ + 1) := by
    rw [Real.rpow_add_one hn0.ne', mul_comm]
  simp only [← mul_assoc, hpow]

end Light.Sec3

end
end

section

/-!
# APSP from all-edges Exact Triangle, for an arbitrary time bound

`apsp_of_ae` generalizes `Light.Sec3.apsp_polylog_of_aeUniform`: from a solver of all-edges Exact
Triangle in time `T`, whose growth along `u = c n^{κ+1}` is `O(n^a (log n)^{O(1)})`, APSP takes
`O(n^a (log n)^{O(1)})` time on the word RAM.  `apsp_solvedInTime_299556071322466` is the final step to
the end statement with exponent `2.9955607132246595`.
-/

@[expose] public section

namespace Light.Filter2

open ThreeSumApsp ThreeSumApsp.WordRam Light.Sec3

/-- `(⌈log₂ n⌉ + 1) = O(log n)`, as an eventual bound. -/
private theorem isPowPolylog_clog' : IsPowPolylog (fun n : ℕ => (Nat.clog 2 n : ℝ) + 1) 0 := by
  obtain ⟨C, hC, h⟩ := dominated_clog_add_one_log 2
  refine (isPowPolylog_log.const_mul C).mono_left_of_nonneg
    (.of_forall fun n => by positivity) ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  exact h n hn

/-- An eventual bound `0 ≤ f n ≤ C n^a` gives `f = Õ(n^a)`. -/
theorem isPowPolylog_of_eventually_le {f : ℕ → ℝ} {a C : ℝ}
    (h : ∀ᶠ n : ℕ in Filter.atTop, 0 ≤ f n ∧ f n ≤ C * (n : ℝ) ^ a) : IsPowPolylog f a :=
  ((isPowPolylog_rpow a).const_mul C).mono_left_of_nonneg (h.mono fun _ h => h.1)
    (h.mono fun _ h => h.2)

/-- **APSP from all-edges Exact Triangle in time `T`**: if `T n u ≥ n²` and `T` grows like
`n^a (log n)^{O(1)}` along `u = c n^{κ+1}` (for all `c ≥ 1`, `κ ≥ 0`), with `a ≥ 2`, then APSP takes
`O(n^a (log n)^{O(1)})` time on the word RAM. -/
theorem apsp_of_ae {T : ℕ → ℝ → ℝ} {a : ℝ} (ha : 2 ≤ a) (hT : SolvedIn aeTask T)
    (hsq : ∀ (n : ℕ) (u : ℝ), 1 ≤ n → (n : ℝ) ^ 2 ≤ T n u)
    (hgrow : ∀ c κ : ℝ, 1 ≤ c → 0 ≤ κ →
      IsPowPolylog (fun n : ℕ => T n (c * (n : ℝ) ^ (κ + 1))) a) :
    SolvedInPolylogTime EndStatement.APSP a := by
  obtain ⟨C, hC, hmp⟩ := mp_solvedIn hT hsq
  obtain ⟨ca, C₀, hca, hap⟩ := claim_apspFromMinPlus
  refine FromClaims.solvedInPolylogTime_of_claim realized_apsp fun κ hκ => ⟨_, hap _ hmp, ?_⟩
  have hκ1 : (0 : ℝ) ≤ κ + 1 := by linarith
  have hmag : ∀ c : ℝ, 1 ≤ c → IsPowPolylog (fun n : ℕ => logU (c * (n : ℝ) ^ (κ + 1))) 0 :=
    fun c hc => isPowPolylog_logU_mul_rpow hc hκ1
  have h36 : (1 : ℝ) ≤ 6 * (6 * ca) := by linarith
  have h6 : (1 : ℝ) ≤ 6 * ca := by linarith
  have hprod : IsPowPolylog (fun n : ℕ => C * (6000 * (T n
      (6 * (6 * ca) * (n : ℝ) ^ (κ + 1)) * logU (6 * ca * (n : ℝ) ^ (κ + 1))) *
        logU (ca * (n : ℝ) ^ (κ + 1)))) a :=
    ((((hgrow _ κ h36 hκ).mul (hmag _ h6)).const_mul 6000).mul (hmag _ hca)).const_mul C |>.mono
      (le_of_eq (by ring))
  have hwrite : IsPowPolylog (fun n : ℕ => C₀ * ((n : ℝ) ^ 2 *
      (1 + logU (ca * (n : ℝ) ^ (κ + 1))))) a :=
    (((isBigOPow_natCast_pow 2).isPowPolylog.mul ((isPowPolylog_const 1).add (hmag _ hca))).const_mul
      C₀).mono (by push_cast; linarith)
  have htotal := (isPowPolylog_clog'.mul (hprod.add hwrite)).mono (b := a) (by linarith)
  refine htotal.upperPowPolylog.mono_left (Filter.eventually_atTop.2 ⟨1, fun n hn => le_of_eq ?_⟩)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hpow : (n : ℝ) * (n : ℝ) ^ κ = (n : ℝ) ^ (κ + 1) := by
    rw [Real.rpow_add_one hn0.ne', mul_comm]
  simp only [← mul_assoc, hpow]

/-- **The final step**: APSP in `O(n^a (log n)^{O(1)})` with `a < 2.9955607132246595` is APSP in
`O(n^{2.9955607132246595})`. -/
theorem apsp_solvedInTime_299556071322466 {a : ℝ} (h : SolvedInPolylogTime EndStatement.APSP a)
    (ha : a < 2.9955607132246595) : EndStatement.APSP.SolvedInTime (2.9955607132246595 : ℚ) :=
  (h.solvedInTime (a' := ((2.9955607132246595 : ℚ) : ℝ)) (by push_cast; linarith)).endStatement rfl
    (by norm_num)

/-- The two steps together. -/
theorem apsp_299556071322466_of_ae {T : ℕ → ℝ → ℝ} {a : ℝ} (ha : 2 ≤ a) (ha' : a < 2.9955607132246595)
    (hT : SolvedIn aeTask T) (hsq : ∀ (n : ℕ) (u : ℝ), 1 ≤ n → (n : ℝ) ^ 2 ≤ T n u)
    (hgrow : ∀ c κ : ℝ, 1 ≤ c → 0 ≤ κ →
      IsPowPolylog (fun n : ℕ => T n (c * (n : ℝ) ^ (κ + 1))) a) :
    EndStatement.APSP.SolvedInTime (2.9955607132246595 : ℚ) :=
  apsp_solvedInTime_299556071322466 (apsp_of_ae ha hT hsq hgrow) ha'

end Light.Filter2

end
end

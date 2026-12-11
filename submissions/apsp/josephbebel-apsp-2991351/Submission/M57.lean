module

public import Submission.M33
public import Submission.M35
public import Submission.M50
public import Submission.M51
public import Submission.M52
public import Submission.M54
public import Submission.M55
public import Submission.M56
public import Submission.M58

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/

/-! ### merged from `Submission.ThreeSumApsp.Programs.Sec4.ChoosingParameters.Offline` -/

section

/-!
# Section 4.4, the offline form: preprocess, then one query for each wanted position

Corollary 26: "Hence, for every set W of positions of an N × N matrix, the entries (XY)[I, J], (I,
J) ∈ W, can be computed deterministically in O(|W| D^{0.437} + N²/D^{0.063}) time". Its proof: "The
bound for a set W follows by asking |W| queries." Proof of Theorem 25: "ask one query for each
position of W"; for Corollary 32 the paper uses "the same argument", "With Corollary 31 in place of
Theorem 24".

offline32(N, D, w, U, x, y, wi, wj, out, fr) preprocesses the matrices at x and y (pre31, which uses
the cells from the free pointer fr on) and then asks one query for each of the w positions, whose
rows are at wi and whose columns are at wj; the answers go to out. The arguments are those of the
task `thinTask`. The text `offline32Body`, with the round `offlineAsk32` of its loop, serves all
rational parameters c and θ: they are in the body of the procedure pre31 (`pre31Body`).

A round adds one answer (`offlineAsk32_ends`), with the invariant `Answered` that the offline form
of Theorem 30 uses too, and the routine meets its specification `OfflineSpec32` for all parameters G
(`offline32_meets`).
-/

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec

variable {lim : Limits} {P : Program} {G : RatParams} {N D₀ : ℕ} {X : Matrix (Fin N) (Fin D₀) ℤ}
  {Y : Matrix (Fin D₀) (Fin N) ℤ} {aX aY fr : ℕ} {U : ℤ} {μ μ' : ℕ → ℤ}

/-! ## The text -/

/-- The entry (XY)[I, J] for natural numbers I, J (0 outside the matrix). -/
def entryN {N D₀ : ℕ} (X : Matrix (Fin N) (Fin D₀) ℤ) (Y : Matrix (Fin D₀) (Fin N) ℤ) (I J : ℕ) :
    ℤ :=
  if h : I < N ∧ J < N then (X * Y) ⟨I, h.1⟩ ⟨J, h.2⟩ else 0

namespace Offline32

/-- The locals of offline32. The first ten are its arguments: N, D, the number of positions, a bound
that is not used, the addresses of X, of Y, of the rows and of the columns of the wanted positions
and of the output, and the free pointer. Then come the number of the current position and the result
of a call. -/
abbrev Size : ℕ := 0
@[inherit_doc Size] abbrev Dim : ℕ := 1
@[inherit_doc Size] abbrev Count : ℕ := 2
@[inherit_doc Size] abbrev MatX : ℕ := 4
@[inherit_doc Size] abbrev MatY : ℕ := 5
@[inherit_doc Size] abbrev Rows : ℕ := 6
@[inherit_doc Size] abbrev Cols : ℕ := 7
@[inherit_doc Size] abbrev Out : ℕ := 8
@[inherit_doc Size] abbrev Free : ℕ := 9
@[inherit_doc Size] abbrev Pos : ℕ := 10
@[inherit_doc Size] abbrev Res : ℕ := 11

end Offline32

open Offline32 in
/-- One round of offline32: ask the query for the current position and store its answer. -/
def offlineAsk32 : Stmt :=
  .call Proc.query31 [M (v Rows +' v Pos), M (v Cols +' v Pos), v Size, v Dim, v MatX, v MatY,
    v Free] Res ;;
  .store (v Out +' v Pos) (v Res)

open Offline32 in
/-- offline32(N, D, w, U, x, y, wi, wj, out, fr): preprocess, then ask one query for each wanted
position and store its answer. -/
def offline32Body : Stmt :=
  .call Proc.pre31 [v Size, v Dim, v MatX, v MatY, v Free] Res ;;
  .for Pos (v Count) offlineAsk32

/-! ## What it does -/

/-- What a query needs depends only on the cells of X, of Y, and on the cells from fr on. -/
theorem ready31_congr (h : Ready31 G X Y aX aY fr μ)
    (hX : ∀ a, aX ≤ a → a < aX + N * D₀ → μ' a = μ a)
    (hY : ∀ a, aY ≤ a → a < aY + D₀ * N → μ' a = μ a) (hfr : ∀ a, fr ≤ a → μ' a = μ a) :
    Ready31 G X Y aX aY fr μ' := by
  refine ⟨fun i j => ?_, fun i j => ?_, fun hs => ?_, fun hl => ?_⟩
  · rw [hX _ (by omega) ?_]
    · exact h.matX i j
    · have := Nat.mul_add_le_mul i.isLt (le_refl D₀)
      have := j.isLt
      omega
  · rw [hY _ (by omega) ?_]
    · exact h.matY i j
    · have := Nat.mul_add_le_mul i.isLt (le_refl N)
      have := j.isLt
      omega
  · rw [hfr _ le_rfl]
    exact h.small hs
  · obtain ⟨h1, h2, h3⟩ := h.large hl
    refine ⟨by rw [hfr _ le_rfl]; exact h1, by rw [hfr _ (by omega)]; exact h2,
      dsReady_congr h3 fun a ha => hfr a ?_⟩
    unfold blockAt at ha
    omega

/-- The time of offline32: the preprocessing, and for each wanted position a query, the reading of
the position and the storing of the answer. -/
def tOffline32 (c : ℕ) (G : RatParams) (N D₀ w : ℕ) : ℕ :=
  tPre31 c G N D₀ + w * (tQuery31 G D₀ + 30) + 20

/-- **Where the input of offline32 stands**, beyond what `Input31` says: the matrices at aX and aY;
the two lists of indices, which are below N, and the output, all below the free pointer; and the
output meets neither the matrices nor the lists. -/
structure OfflineInput32 {N D₀ : ℕ} (X : Matrix (Fin N) (Fin D₀) ℤ) (Y : Matrix (Fin D₀) (Fin N) ℤ)
    (aX aY aI aJ out fr : ℕ) (WI WJ : List ℕ) (μ : ℕ → ℤ) : Prop where
  matX : MatAt μ aX X
  matY : MatAt μ aY Y
  rows : SegN μ aI WI
  cols : SegN μ aJ WJ
  length_eq : WJ.length = WI.length
  rows_lt : ∀ I ∈ WI, I < N
  cols_lt : ∀ J ∈ WJ, J < N
  rows_le : aI + WI.length ≤ fr
  cols_le : aJ + WI.length ≤ fr
  out_le : out + WI.length ≤ fr
  out_matX : Apart out WI.length aX (N * D₀)
  out_matY : Apart out WI.length aY (D₀ * N)
  out_rows : Apart out WI.length aI WI.length
  out_cols : Apart out WI.length aJ WI.length

/-- offline32 writes the wanted entries of XY to out. Below fr it changes only the output; nothing
is assumed about the cells from fr on. -/
def OfflineSpec32 (lim : Limits) (P : Program) (c : ℕ) (G : RatParams) : Prop :=
  ∀ (N D₀ aX aY aI aJ out fr : ℕ) (X : Matrix (Fin N) (Fin D₀) ℤ) (Y : Matrix (Fin D₀) (Fin N) ℤ)
    (U : ℤ) (u : ℤ) (μ : ℕ → ℤ) (WI WJ : List ℕ),
    Input31 lim G X Y aX aY fr U → OfflineInput32 X Y aX aY aI aJ out fr WI WJ μ →
    ∀ d, d + (G.L (logFour D₀) + 8) ≤ lim.depth → Meets lim P Proc.offline32 d
      [N, D₀, WI.length, u, aX, aY, aI, aJ, out, fr] μ (tOffline32 c G N D₀ WI.length)
      fun _ μ' => Seg μ' out ((WI.zip WJ).map fun q => entryN X Y q.1 q.2) ∧
        ∀ a < fr, (a < out ∨ out + WI.length ≤ a) → μ' a = μ a

/-- The specification holds for the program with more procedures appended. -/
theorem OfflineSpec32.append {c : ℕ} (h : OfflineSpec32 lim P c G) (R : Program) :
    OfflineSpec32 lim (P ++ R) c G :=
  fun N D₀ aX aY aI aJ out fr X Y U u μ WI WJ hg hin d hd =>
    (h N D₀ aX aY aI aJ out fr X Y U u μ WI WJ hg hin d hd).append R

/-- **One round**: the answer for position i joins the answers that are there. -/
theorem offlineAsk32_ends (hq : QuerySpec31 lim P G) {aI aJ out d : ℕ}
    {u : ℤ} {WI WJ : List ℕ} (hg : Input31 lim G X Y aX aY fr U)
    (hin : OfflineInput32 X Y aX aY aI aJ out fr WI WJ μ) (hd : d + 4 ≤ lim.depth) {i : ℕ}
    (hi : i < WI.length) (r : ℤ)
    (hinv : Answered (Ready31 G X Y aX aY fr) (· < fr) out
      ((WI.zip WJ).map fun q => entryN X Y q.1 q.2) μ i μ') :
    Ends lim P d offlineAsk32 ⟨frame [N, D₀, WI.length, u, aX, aY, aI, aJ, out, fr, i, r], μ'⟩
      (tQuery31 G D₀ + 20) fun σ' => ∃ (r' : ℤ) (μ'' : ℕ → ℤ),
        σ' = ⟨frame [N, D₀, WI.length, u, aX, aY, aI, aJ, out, fr, i, r'], μ''⟩ ∧
        Answered (Ready31 G X Y aX aY fr) (· < fr) out
          ((WI.zip WJ).map fun q => entryN X Y q.1 q.2) μ (i + 1) μ'' := by
  have hw := hg.lim.std.space_le
  have hspace := hg.lim.space
  have hfr3 := add_three_le_structEnd G N D₀ fr
  have hlen := hin.length_eq
  have hrows := hin.rows_le
  have hcols := hin.cols_le
  have hout := hin.out_le
  have hiJ : i < WJ.length := by omega
  have hIN : WI[i] < N := hin.rows_lt _ (List.getElem_mem hi)
  have hJN : WJ[i] < N := hin.cols_lt _ (List.getElem_mem hiJ)
  -- the two indices are still in place
  have hrow : μ' (aI + i) = ((WI[i] : ℕ) : ℤ) :=
    (hinv.read hin.rows (j := i) (by simpa using hi)
      (by rcases hin.out_rows with h | h <;> omega) (by omega)).trans (List.getElem_map _)
  have hcol : μ' (aJ + i) = ((WJ[i] : ℕ) : ℤ) :=
    (hinv.read hin.cols (j := i) (by simpa using hiJ)
      (by rcases hin.out_cols with h | h <;> omega) (by omega)).trans (List.getElem_map _)
  -- Res := query31(mem[Rows + Pos], mem[Cols + Pos], N, D, x, y, fr)
  refine Ends.callToThen (hq N D₀ aX aY fr X Y U μ' ⟨WI[i], hIN⟩ ⟨WJ[i], hJN⟩ hg hinv.ready _
    (by omega)) ?_
    (ha := by light_side [hrow, hcol])
  rintro _ μ₂ ⟨rfl, hready, hquery⟩
  -- mem[Out + Pos] := Res
  light_store (out + i) ((X * Y) ⟨WI[i], hIN⟩ ⟨WJ[i], hJN⟩)
  have hstep := hinv.step (by simpa [hlen] using hi) hquery (fun j hj => Or.inl (by omega))
    (fun a ha => Or.inl (by omega)) (ready31_congr hready
      (fun a h1 h2 => Function.update_of_ne (by rcases hin.out_matX with h | h <;> omega) _ _)
      (fun a h1 h2 => Function.update_of_ne (by rcases hin.out_matY with h | h <;> omega) _ _)
      fun a ha => Function.update_of_ne (by omega) _ _)
  rw [List.getElem_map, List.getElem_zip, entryN, dif_pos ⟨hIN, hJN⟩] at hstep
  exact ⟨_, _, rfl, hstep⟩

theorem offline32_meets {c : ℕ} (hP : P[Proc.offline32]? = some offline32Body)
    (hpre : PreSpec31 lim P c G) (hq : QuerySpec31 lim P G) : OfflineSpec32 lim P c G := by
  intro N D₀ aX aY aI aJ out fr X Y U u μ WI WJ hg hin
  refine fun d hd => ⟨offline32Body, hP, ?_⟩
  have hw := hg.lim.std.space_le
  have hspace := hg.lim.space
  have hfr3 := add_three_le_structEnd G N D₀ fr
  have hlen := hin.length_eq
  have hout := hin.out_le
  have hzip : (WI.zip WJ).length = WI.length := by simp [hlen]
  -- Res := pre31(N, D, x, y, fr)
  refine Ends.callToThen (hpre N D₀ aX aY fr X Y U μ hg hin.matX hin.matY _ (by omega)) ?_
    (hT := by simp [tOffline32]; omega)
  rintro r μ₁ ⟨hready, hblock⟩
  -- for Pos < Count: offlineAsk32
  refine Ends.for (fun i σ => ∃ (r : ℤ) (μ' : ℕ → ℤ),
      σ = ⟨frame [N, D₀, WI.length, u, aX, aY, aI, aJ, out, fr, i, r], μ'⟩ ∧
      Answered (Ready31 G X Y aX aY fr) (· < fr) out ((WI.zip WJ).map fun q => entryN X Y q.1 q.2) μ
        i μ')
    WI.length (tQuery31 G D₀ + 20) ?start ?round ?done ?bound
    (hT := by simp [tOffline32]; ring_nf; omega)
  case start =>
    exact ⟨r, μ₁, by rw [update_frame_setLocal]; rfl, hready, Seg.nil,
      SameOn.mono hblock fun a ha => Or.inl ha.2⟩
  case bound =>
    rintro i _ - - ⟨r, μ', rfl, -⟩
    simp
  case done =>
    rintro _ - ⟨r, μ', rfl, hinv⟩
    rw [← hzip, ← List.length_map (as := WI.zip WJ) fun q => entryN X Y q.1 q.2] at hinv
    refine ⟨hinv.all, fun a ha hoff => hinv.same a ⟨?_, ha⟩⟩
    simpa [hlen] using hoff
  case round =>
    rintro i _ hi - ⟨r, μ', rfl, hinv⟩
    refine (offlineAsk32_ends hq hg hin (by omega) hi r hinv).mono le_rfl ?_
    rintro _ ⟨r', μ'', rfl, hinv'⟩
    exact ⟨by simp, r', μ'', by rw [update_frame_setLocal]; rfl, hinv'⟩

end Light.Sec4

end
end

/-! ### merged from `Submission.ThreeSumApsp.Programs.Sec4.ChoosingParameters.Costs` -/

section

/-!
# Section 4.4: the costs of the programs with rational parameters

Bounds for the time and the space of the preprocessing and for the time of a query. `CostsWithin`
says of two bounds tp and tq that they dominate the two costs of Theorem 30. A quantity that is
bounded for m < m₀ and within a constant times a cost for m ≥ m₀ is then within a constant times the
bound (`exists_le_of_small_of_large`). The overheads are absorbed by the cost expression (8) of
Theorem 30: padding, copying and filling cost O(N 4^m), and N 4^m ≤ N 10^L/(√K N₀), because K N₀ 4^m
≤ 7^L (`N_mul_pow_le_cost8`); computing L and t costs O(L). For m < m₀ everything is bounded by a
constant. This gives the results that the end theorems use: `exists_tPre31_le`,
`exists_tQuery31_le`, `exists_tOffline32_le`, `exists_structEnd_sub_le`, `exists_lim31_depth_le`.
-/

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec ThreeSumApsp.WordRam

section
variable (G : RatParams)

/-- **The two bounds dominate the two costs**, at the sizes N and D: sizes and bounds are at least
1, D ≤ N, and from the threshold on the hypotheses of Theorem 30 hold and its two cost expressions,
(8) and L ∑ α_d, are at most C tp and C tq. -/
structure CostsWithin (C : ℝ) (N D₀ : ℕ) (tp tq : ℝ) : Prop where
  one_le_N : 1 ≤ N
  one_le_D : 1 ≤ D₀
  D_le_N : D₀ ≤ N
  one_le_pre : 1 ≤ tp
  one_le_query : 1 ≤ tq
  above : G.m₀ ≤ logFour D₀ → Hyp30 (parOf G N D₀) (switchOf31 G D₀) ∧
    cost8 (G.L (logFour D₀)) (logFour D₀) (switchOf31 G D₀) N ≤ C * tp ∧
    costQuery (G.L (logFour D₀)) (logFour D₀) (switchOf31 G D₀) ≤ C * tq

variable {G} in
/-- For m ≥ m₀ the hypotheses of Theorem 30 hold. -/
theorem CostsWithin.hyp {C : ℝ} {N D₀ : ℕ} {tp tq : ℝ} (h : CostsWithin G C N D₀ tp tq)
    (hm : G.m₀ ≤ logFour D₀) : G.Hyp N D₀ :=
  (h.above hm).1

variable {G} in
/-- For m ≥ m₀ the cost (8) is at most C tp. -/
theorem CostsWithin.pre_le {C : ℝ} {N D₀ : ℕ} {tp tq : ℝ} (h : CostsWithin G C N D₀ tp tq)
    (hm : G.m₀ ≤ logFour D₀) : G.preCost N D₀ ≤ C * tp :=
  (h.above hm).2.1

variable {G} in
/-- For m ≥ m₀ the cost of a query is at most C tq. -/
theorem CostsWithin.query_le {C : ℝ} {N D₀ : ℕ} {tp tq : ℝ} (h : CostsWithin G C N D₀ tp tq)
    (hm : G.m₀ ≤ logFour D₀) : G.queryCost D₀ ≤ C * tq :=
  (h.above hm).2.2

/-- A quantity that is bounded below the threshold, and at most a constant times a cost from the
threshold on, is at most a constant times every bound t ≥ 1 that dominates the cost. -/
theorem exists_le_of_small_of_large {C : ℝ} (hC : 0 ≤ C) {S K : ℝ} (hS : 0 ≤ S) (hK : 0 ≤ K) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (D₀ : ℕ) (cost t z : ℝ), 1 ≤ t → (G.m₀ ≤ logFour D₀ → cost ≤ C * t) →
      (logFour D₀ < G.m₀ → z ≤ S) → (G.m₀ ≤ logFour D₀ → z ≤ K * cost + S) → z ≤ A * t := by
  refine ⟨S + K * C, by positivity, fun D₀ cost t z ht hcost hsmall hlarge => ?_⟩
  have hsplit : (S + K * C) * t = S * t + K * (C * t) := by ring
  have hSt : S ≤ S * t := le_mul_of_one_le_right hS ht
  rw [hsplit]
  by_cases hm : logFour D₀ < G.m₀
  · linarith [hsmall hm, mul_nonneg hK (mul_nonneg hC (by linarith : (0 : ℝ) ≤ t))]
  · linarith [hlarge (by omega), mul_le_mul_of_nonneg_left (hcost (by omega)) hK]

/-! ### The preprocessing -/

/-- Setting up takes O(L + N 4^m) steps. -/
theorem exists_tPre31_le_setup : ∃ k : ℕ, ∀ c0 N D₀ : ℕ, G.m₀ ≤ logFour D₀ →
    tPre31 c0 G N D₀ ≤ k * (G.L (logFour D₀) + 1 + N * 4 ^ logFour D₀ + N)
      + tPreCore c0 (parOf G N D₀) (switchOf31 G D₀) := by
  refine ⟨20 + 20 * G.b + 20 * G.q + 352, fun c0 N D₀ hm => ?_⟩
  have ham := G.am_le (logFour D₀)
  have hpm := G.pm_le (logFour D₀)
  have hmL : logFour D₀ ≤ G.L (logFour D₀) := by have := G.ten_le_L (logFour D₀); omega
  have hDF : D₀ ≤ 4 ^ logFour D₀ := le_D_logFour D₀
  unfold tPre31
  rw [if_neg (not_lt.2 hm)]
  simp only [tLog4, tCeilMul, tPadX, tCopy, tFill, D]
  generalize tPreCore c0 (parOf G N D₀) (switchOf31 G D₀) = tp
  generalize G.L (logFour D₀) = L at *
  generalize logFour D₀ = m at *
  generalize 4 ^ m = F at *
  have hcopy : D₀ * N ≤ N * F := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hDF
  have hfill : (F - D₀) * N ≤ N * F := by
    rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have hqL : G.q * m ≤ G.q * L := Nat.mul_le_mul_left _ hmL
  have hpad : N * (16 * F + 80) = 16 * (N * F) + 80 * N := by ring
  have hk : (20 + 20 * G.b + 20 * G.q + 352) * (L + 1 + N * F + N)
      = 20 * L + 20 * (G.b * L) + 20 * (G.q * L) + (20 + 20 * G.b + 20 * G.q) * (1 + N * F + N)
        + 352 * (L + 1 + N * F + N) := by ring
  have := Nat.zero_le ((20 + 20 * G.b + 20 * G.q) * (1 + N * F + N))
  omega

/-- From the threshold on the preprocessing takes O((8)) steps. -/
theorem exists_tPre31_le_cost8 (c0 : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ N D₀ : ℕ, 1 ≤ N → G.m₀ ≤ logFour D₀ →
    G.Hyp N D₀ → (tPre31 c0 G N D₀ : ℝ) ≤ K * G.preCost N D₀ := by
  obtain ⟨k, hk⟩ := exists_tPre31_le_setup G
  obtain ⟨Cp, hCp0, hCp⟩ := exists_tPreCore_le c0
  refine ⟨k * 7 + Cp, by positivity, fun N D₀ hN hm h => ?_⟩
  have hN' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hL0 : (0 : ℝ) ≤ (G.L (logFour D₀) : ℝ) := by positivity
  have hcore : (tPreCore c0 (parOf G N D₀) (switchOf31 G D₀) : ℝ)
      ≤ Cp * G.preCost N D₀ := hCp (parOf G N D₀) (switchOf31 G D₀) h
  have hNF : (N : ℝ) * (4 : ℝ) ^ logFour D₀ ≤ G.preCost N D₀ := N_mul_pow_le_cost8 h
  have hNL : (N : ℝ) * ((G.L (logFour D₀) : ℝ) + 1) ≤ 3 * G.preCost N D₀ := N_mul_le_cost8 h
  have hsetup : (tPre31 c0 G N D₀ : ℝ)
      ≤ k * ((G.L (logFour D₀) : ℝ) + 1 + N * (4 : ℝ) ^ logFour D₀ + N)
        + (tPreCore c0 (parOf G N D₀) (switchOf31 G D₀) : ℝ) := by exact_mod_cast hk c0 N D₀ hm
  -- L + 1 ≤ N (L + 1) and N ≤ N (L + 1), so that the sum is at most 7 times (8)
  have hL : (G.L (logFour D₀) : ℝ) + 1 ≤ (N : ℝ) * ((G.L (logFour D₀) : ℝ) + 1) :=
    le_mul_of_one_le_left (by positivity) hN'
  have hNle : (N : ℝ) ≤ (N : ℝ) * ((G.L (logFour D₀) : ℝ) + 1) :=
    le_mul_of_one_le_right (by positivity) (by linarith)
  have hsum : (k : ℝ) * ((G.L (logFour D₀) : ℝ) + 1 + N * (4 : ℝ) ^ logFour D₀ + N)
      ≤ k * (7 * G.preCost N D₀) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

/-- **The time of the preprocessing** is at most a constant times every bound tp ≥ 1 that, from the
threshold on, dominates the cost (8) of Theorem 30. -/
theorem exists_tPre31_le {C : ℝ} (hC : 0 ≤ C) (c0 : ℕ) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ {N D₀ : ℕ} {tp tq : ℝ}, CostsWithin G C N D₀ tp tq → (tPre31 c0 G N D₀ : ℝ) ≤ A * tp := by
  obtain ⟨K, hK0, hK⟩ := exists_tPre31_le_cost8 G c0
  obtain ⟨A, hA0, hA⟩ := exists_le_of_small_of_large G hC
    (S := ((20 * G.m₀ + 50 : ℕ) : ℝ)) (by positivity) hK0
  refine ⟨A, hA0, fun {N D₀ tp tq} h =>
    hA D₀ _ tp _ h.one_le_pre h.pre_le (fun hm => ?_) fun hm => ?_⟩
  · have hsmall : tPre31 c0 G N D₀ ≤ 20 * G.m₀ + 50 := by
      unfold tPre31 tLog4
      rw [if_pos hm]
      omega
    exact_mod_cast hsmall
  · have := hK N D₀ h.one_le_N hm (h.hyp hm)
    have : (0 : ℝ) ≤ ((20 * G.m₀ + 50 : ℕ) : ℝ) := by positivity
    linarith

/-! ### A query -/

/-- **The time of a query** is at most a constant times every bound tq ≥ 1 that, from the threshold
on, dominates the cost L ∑ α_d of Theorem 30. -/
theorem exists_tQuery31_le {C : ℝ} (hC : 0 ≤ C) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ {N D₀ : ℕ} {tp tq : ℝ}, CostsWithin G C N D₀ tp tq → (tQuery31 G D₀ : ℝ) ≤ A * tq := by
  obtain ⟨K, hK0, hK⟩ := exists_tQueryAt_le
  obtain ⟨A, hA0, hA⟩ := exists_le_of_small_of_large G hC
    (S := ((40 * 4 ^ G.m₀ + 40 : ℕ) : ℝ)) (by positivity) hK0
  refine ⟨A, hA0, fun {N D₀ tp tq} h =>
    hA D₀ _ tq _ h.one_le_query h.query_le (fun hm => ?_) fun hm => ?_⟩
  · -- an inner product of D ≤ 4^m₀ summands
    have hD := (Nat.clog_le_iff_le_pow (by norm_num)).1 hm.le
    have hsmall : tQuery31 G D₀ ≤ 40 * 4 ^ G.m₀ + 40 := by
      unfold tQuery31 tIpAt
      rw [if_pos hm]
      omega
    exact_mod_cast hsmall
  · have hquery : (tQueryAt (G.L (logFour D₀)) (logFour D₀) (switchOf31 G D₀) : ℝ)
        ≤ K * G.queryCost D₀ :=
      hK (parOf G N D₀) (switchOf31 G D₀) (h.hyp hm)
    have htime :
        tQuery31 G D₀ = tQueryAt (G.L (logFour D₀)) (logFour D₀) (switchOf31 G D₀) + 20 := by
      unfold tQuery31
      rw [if_neg (not_lt.2 hm)]
    have h40 : (20 : ℝ) ≤ ((40 * 4 ^ G.m₀ + 40 : ℕ) : ℝ) := by exact_mod_cast (by omega)
    rw [htime]
    push_cast at h40 ⊢
    linarith

end

/-- **The time of the offline routine**, with k further steps, is at most a constant times tp + w
tq, for all bounds tp, tq ≥ 1 that dominate the two costs of Theorem 30. -/
theorem exists_tOffline32_le (G : RatParams) {C : ℝ} (hC : 0 ≤ C) (c0 k : ℕ) : ∃ A : ℝ,
    ∀ {N D₀ : ℕ} {tp tq : ℝ} (w : ℕ), CostsWithin G C N D₀ tp tq →
      (tOffline32 c0 G N D₀ w : ℝ) + k ≤ A * (tp + w * tq) := by
  obtain ⟨Ap, hAp0, hAp⟩ := exists_tPre31_le G hC c0
  obtain ⟨Aq, hAq0, hAq⟩ := exists_tQuery31_le G hC
  refine ⟨(Ap + 20 + k) + (Aq + 30), fun {N D₀ tp tq} w h => ?_⟩
  have hpre := hAp h
  have hquery := hAq h
  have htp := h.one_le_pre
  have htq := h.one_le_query
  have hw : (0 : ℝ) ≤ (w : ℝ) := by positivity
  have hk : (0 : ℝ) ≤ (k : ℝ) := by positivity
  have hwtq : 0 ≤ (w : ℝ) * tq := mul_nonneg hw (by linarith)
  have htime : (tOffline32 c0 G N D₀ w : ℝ)
      = (tPre31 c0 G N D₀ : ℝ) + (w : ℝ) * ((tQuery31 G D₀ : ℝ) + 30) + 20 := by
    simp only [tOffline32]
    push_cast
    ring
  -- the preprocessing and the k + 20 further steps against tp, the w queries against w tq
  have hfirst : (tPre31 c0 G N D₀ : ℝ) + 20 + k ≤ (Ap + 20 + k) * tp := by
    linarith [le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ 20 + (k : ℝ)) htp]
  have hsecond : (w : ℝ) * ((tQuery31 G D₀ : ℝ) + 30) ≤ (Aq + 30) * ((w : ℝ) * tq) := by
    calc (w : ℝ) * ((tQuery31 G D₀ : ℝ) + 30) ≤ (w : ℝ) * ((Aq + 30) * tq) :=
          mul_le_mul_of_nonneg_left (by linarith) hw
      _ = (Aq + 30) * ((w : ℝ) * tq) := by ring
  have hcross₁ : 0 ≤ (Ap + 20 + k) * ((w : ℝ) * tq) := mul_nonneg (by positivity) hwtq
  have hcross₂ : 0 ≤ (Aq + 30) * tp := mul_nonneg (by positivity) (by linarith)
  rw [htime]
  linarith

/-! ### Space and the nesting of calls -/

/-- **The number of cells** of a structure at fr is at most a constant times every bound tp ≥ 1
that, from the threshold on, dominates the cost (8) of Theorem 30. -/
theorem exists_structEnd_sub_le (G : RatParams) {C : ℝ} (hC : 0 ≤ C) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ {N D₀ : ℕ} {tp tq : ℝ} (fr : ℕ), CostsWithin G C N D₀ tp tq →
      ((structEnd G N D₀ fr - fr : ℕ) : ℝ) ≤ A * tp := by
  obtain ⟨K, hK0, hK⟩ := exists_top_sub_le
  obtain ⟨A, hA0, hA⟩ := exists_le_of_small_of_large G hC (S := 3) (by norm_num)
    (by positivity : (0 : ℝ) ≤ K + 2)
  refine ⟨A, hA0, fun {N D₀ tp tq} fr hc =>
    hA D₀ _ tp _ hc.one_le_pre hc.pre_le (fun hm => ?_) fun hm => ?_⟩
  · have hsmall : structEnd G N D₀ fr - fr = 3 := by rw [structEnd_small hm]; omega
    rw [hsmall]
    norm_num
  · -- three cells, the two padded matrices, and the block of Theorem 30
    have h := hc.hyp hm
    have hblock : ((G.blockEnd N D₀ fr - blockAt N D₀ fr : ℕ) : ℝ) ≤ K * G.preCost N D₀ :=
      hK (parOf G N D₀) (switchOf31 G D₀) _ h
    have hNF : (N : ℝ) * (4 : ℝ) ^ logFour D₀ ≤ G.preCost N D₀ := N_mul_pow_le_cost8 h
    have hle := (G.blockAt_lt_blockEnd N D₀ fr).le
    have hb0 : blockAt N D₀ fr = fr + (3 + 2 * (N * 4 ^ logFour D₀)) := by
      change fr + 3 + N * 4 ^ logFour D₀ + N * 4 ^ logFour D₀ = _
      ring
    have hcells : structEnd G N D₀ fr - fr = (3 + 2 * (N * 4 ^ logFour D₀))
        + (G.blockEnd N D₀ fr - blockAt N D₀ fr) := by
      rw [structEnd_large hm]
      omega
    rw [hcells]
    push_cast
    linarith

/-- The same for a structure at the address 0. -/
theorem exists_structEnd_le (G : RatParams) {C : ℝ} (hC : 0 ≤ C) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ {N D₀ : ℕ} {tp tq : ℝ}, CostsWithin G C N D₀ tp tq →
      ((structEnd G N D₀ 0 : ℕ) : ℝ) ≤ A * tp := by
  obtain ⟨A, hA0, hA⟩ := exists_structEnd_sub_le G hC
  exact ⟨A, hA0, fun h => hA 0 h⟩

/-- **The nesting of calls** that the limits allow is at most a constant times every bound tp ≥ 1
that, from the threshold on, dominates the cost (8) of Theorem 30. -/
theorem exists_lim31_depth_le (G : RatParams) {C : ℝ} (hC : 0 ≤ C) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ {N D₀ : ℕ} {tp tq : ℝ} (fr c : ℕ), CostsWithin G C N D₀ tp tq →
      ((lim31 G N D₀ fr c).depth : ℝ) ≤ A * tp := by
  obtain ⟨A, hA0, hA⟩ := exists_le_of_small_of_large G hC
    (S := ((G.L G.m₀ + 10 : ℕ) : ℝ)) (K := 3) (by positivity) (by norm_num)
  refine ⟨A, hA0, fun {N D₀ tp tq} fr c h =>
    hA D₀ _ tp _ h.one_le_pre h.pre_le (fun hm => ?_) fun hm => ?_⟩
  · rw [lim31_small hm]
  · -- L + 1 ≤ N (L + 1), which is at most 3 times (8)
    have hNL : (N : ℝ) * ((G.L (logFour D₀) : ℝ) + 1) ≤ 3 * G.preCost N D₀ := N_mul_le_cost8
            (h.hyp hm)
    have hL : (G.L (logFour D₀) : ℝ) + 1 ≤ (N : ℝ) * ((G.L (logFour D₀) : ℝ) + 1) :=
      le_mul_of_one_le_left (by positivity) (by exact_mod_cast h.one_le_N)
    have h10 : (10 : ℝ) ≤ ((G.L G.m₀ + 10 : ℕ) : ℝ) := by exact_mod_cast (by omega)
    rw [lim31_large (not_lt.2 hm)]
    push_cast at h10 ⊢
    linarith

end Light.Sec4

end
end

/-! ### merged from `Submission.ThreeSumApsp.Programs.Sec4.ChoosingParameters.OfflineLayout` -/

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

/-! ### merged from `Submission.ThreeSumApsp.Programs.Sec4.ChoosingParameters.OfflineStatement` -/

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

/-! ### merged from `Submission.ThreeSumApsp.Programs.Sec4.ChoosingParameters.Statement` -/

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

/-! ### merged from `Submission.ThreeSumApsp.Programs.Sec4.Theorem30.Layout` -/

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

/-! ### merged from `Submission.ThreeSumApsp.Programs.Sec4.Theorem30.FillList` -/

section

/-!
# The boxes with e stars go into the trie of their tile (Lemma 29)

"Given the two encodings of a tile, we can compute the values of all these boxes, and store them in
the trie for that tile, in O(L) time and space per box."  "We compute the values of the boxes in
increasing order of their number of stars."  This routine handles the boxes with e stars.  It goes
through the leaves with between e and m - t symbols P₀ in lexicographic order.  For each of them it
turns the first e nines into stars, which gives the next box with e stars; computes the value of the
box, for e = 0 as the product of the two encoded numbers at its code and for e ≥ 1 as the sum of the
values of ten boxes with e - 1 stars, looked up in the trie of the tile; and inserts the box with
its value into the trie.

1. The first section is about lists only: `fillAt` is the trie array after the first i boxes, and
   `StarBox` collects what the routine needs to know about a box with stars (`exists_starBox`).
2. `FillListArgs` holds the data of one run, `FillListPre` what the routine assumes, and
   `FillList.Callees` the specifications of the routines that are called.  `FillList.Inv` is the
   invariant of the loop, and `FillList.RoundFacts` what is known in a round once the box has been
   written.  A round is the call of starFirst, the value (`value_zero_spec`, `value_succ_spec`,
   `fillValue_spec`) and the end of the round (`tail_spec`); together they are `round_spec`, and
   `body_spec` is the whole run.  `fillList_spec` is the specification.
-/

@[expose] public section

open ThreeSumApsp

namespace Light.Sec4

open ThreeSumApsp.Spec

/-! ## The trie array after the first boxes -/

section pure

variable {L m t : ℕ} {encA encB : Leaf L → ℤ} {e tile lo : ℕ} {roots : ℕ → ℕ}
  {old : ℕ × List ℕ → Option ℤ} {T : List ℤ}

/-- The trie array after the first i boxes with e stars. -/
def fillAt (L m t : ℕ) (encA encB : Leaf L → ℤ) (root e : ℕ) (T : List ℤ) (i : ℕ) : List ℤ :=
  fillTrie (arrT encA) (arrT encB) root e ((starBoxes L m t e).take i) T

private theorem fillAt_zero (root : ℕ) : fillAt L m t encA encB root e T 0 = T := by
  simp [fillAt, fillTrie]

private theorem fillAt_length (root : ℕ) :
    fillAt L m t encA encB root e T (nineStrs L e (m - t)).length
      = fillTrie (arrT encA) (arrT encB) root e (starBoxes L m t e) T := by
  rw [fillAt, ← length_starBoxes_eq_length_nineStrs, List.take_length]

/-- One more box: it is inserted with the value computed from the array so far. -/
private theorem fillAt_succ (root : ℕ) {i : ℕ} (hi : i < (nineStrs L e (m - t)).length) :
    fillAt L m t encA encB root e T (i + 1)
      = trieInsert (fillAt L m t encA encB root e T i) root
          (starFirst e (nineStrs L e (m - t))[i])
          (boxValue (arrT encA) (arrT encB) (fillAt L m t encA encB root e T i) root e
            (starFirst e (nineStrs L e (m - t))[i])) := by
  have hi' : i < (starBoxes L m t e).length := by rwa [length_starBoxes_eq_length_nineStrs]
  have hbox : (starBoxes L m t e)[i] = starFirst e (nineStrs L e (m - t))[i] := by simp [starBoxes]
  unfold fillAt fillTrie
  rw [← List.take_append_getElem hi', List.foldl_append, hbox]
  rfl

/-- What the tries hold after the first i boxes. -/
private theorem fillAt_rep (hroot : roots tile ≠ 0)
    (hrep : TrieRep L lo T roots (storedUpTo old tile (arrT encA) (arrT encB) L m t e [])) (i : ℕ) :
    TrieRep L lo (fillAt L m t encA encB (roots tile) e T i) roots
      (storedUpTo old tile (arrT encA) (arrT encB) L m t e ((starBoxes L m t e).take i)) :=
  fillTrie_rep hroot ((starBoxes L m t e).take i) [] T (fun _ hl => List.mem_of_mem_take hl) hrep

/-- The array grows by at most 11 L cells for each box. -/
private theorem length_fillAt_le (root i : ℕ) :
    (fillAt L m t encA encB root e T i).length ≤ T.length + 11 * L * i :=
  (length_fillTrie_le (arrT encA) (arrT encB) root e L ((starBoxes L m t e).take i)
    (fun _ hl => (starBoxes_digits (List.mem_of_mem_take hl)).1) T).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (List.length_take_le _ _)) _)

/-- An entry of the array of an encoding is a value of the encoding. -/
private theorem abs_getD_arrT_le (enc : Leaf L → ℤ) {A : ℤ} (hA : ∀ τ, |enc τ| ≤ A) {c : ℕ}
    (hc : c < 10 ^ L) : |(arrT enc).getD c 0| ≤ A := by
  have hval : (arrT enc).getD c 0 = enc (decodeT L c) :=
    getD_arrStr_of_lt termEquiv enc hc
  rw [hval]
  exact hA _

/-- What the routine needs to know about a box with e + 1 stars. -/
structure StarBox (L : ℕ) (encA encB : Leaf L → ℤ) (Ti : List ℤ) (root e : ℕ) (bx : List ℕ)
    (bound : ℤ) (p : ℕ) : Prop where
  /-- p is the position of the last star. -/
  last : lastStar bx = some p
  lt : p < L
  /-- The ten strings are stored in the trie. -/
  walk : ∀ d < 10, WalkOK Ti root (bx.set p d)
  /-- The partial sums of their values are bounded. -/
  sums : ∀ j, |((tenValues (trieLookup Ti root) bx p).take j).sum| ≤ bound
  value : boxValue (arrT encA) (arrT encB) Ti root (e + 1) bx
    = (tenValues (trieLookup Ti root) bx p).sum

/-- A box with e' + 1 stars, in a trie that holds the boxes with at most e' stars, is as `StarBox`
says. -/
private theorem exists_starBox {e' : ℕ} {Ti : List ℤ} {pre : List (List ℕ)} {bx : List ℕ} {A B : ℤ}
    (hA : ∀ τ, (digitsT τ).count 9 ≤ m → |encA τ| ≤ A)
    (hB : ∀ τ, (digitsT τ).count 9 ≤ m → |encB τ| ≤ B)
    (hrep : TrieRep L lo Ti roots
      (storedUpTo old tile (arrT encA) (arrT encB) L m t (e' + 1) pre))
    (hbx : bx ∈ starBoxes L m t (e' + 1)) :
    ∃ p, StarBox L encA encB Ti (roots tile) e' bx (10 ^ (e' + 1) * (A * B)) p := by
  obtain ⟨p, hp, hset⟩ := exists_lastStar_of_mem_starBoxes hbx
  obtain ⟨π, rfl⟩ := exists_of_mem_starBoxes bx hbx
  have hpL : p < L := by
    have hstar := ((lastStar_eq_some_iff _ _).1 hp).1
    by_contra hc
    rw [List.getD_eq_default _ _ (by rw [length_digitsC]; omega)] at hstar
    omega
  have hstored : ∀ d < 10, storedUpTo old tile (arrT encA) (arrT encB) L m t (e' + 1) pre
      (tile, (digitsC π).set p d)
        = some (dpValueD (arrT encA) (arrT encB) e' ((digitsC π).set p d)) := fun d hd =>
    storedUpTo_of_lt pre (Nat.lt_succ_self e') (hset d hd)
  have hmap : tenValues (trieLookup Ti (roots tile)) (digitsC π) p
      = tenValues (dpValueD (arrT encA) (arrT encB) e') (digitsC π) p :=
    List.map_congr_left fun d hd => hrep.lookup tile _
      (starBoxes_digits (hset d (List.mem_range.1 hd))).2 _ (hstored d (List.mem_range.1 hd))
  refine ⟨p, hp, hpL, fun d hd => hrep.walkOK tile _ (starBoxes_digits (hset d hd)).2 _
    (hstored d hd), fun j => ?_, by rw [boxValue, sumAtLastStar, hp]⟩
  -- the ten boxes have e' stars: the dynamic program reads the encodings only at retained leaves,
  -- where they agree with the clipped encodings, which are bounded everywhere
  have hclip : tenValues (dpValueD (arrT encA) (arrT encB) e') (digitsC π) p
      = tenValues (dpValueD (arrT (clipT m encA)) (arrT (clipT m encB)) e') (digitsC π) p :=
    List.map_congr_left fun d hd => (dpValueD_congr (retAgree_clipT m encA)
      (retAgree_clipT m encB) e' (hset d (List.mem_range.1 hd))).symm
  rw [hmap, hclip]
  exact abs_dp_partial_sum_le (abs_clipT_le hA) (abs_clipT_le hB) e' π ⟨p, hpL⟩ j

end pure

/-! ## The program -/

namespace FillList

/-- The local variables of fillList: the arguments (the number e of stars, the root of the trie of
the tile, the addresses of the two encodings, the base of the trie area, the address of the free
pointer, the addresses of the leaf and of the box, their length, and m - t), whether there is
another leaf, the position of the last star, the value of the box, its code, and results that are
not used. -/
abbrev Stars : ℕ := 0
@[inherit_doc Stars] abbrev Root : ℕ := 1
@[inherit_doc Stars] abbrev EncA : ℕ := 2
@[inherit_doc Stars] abbrev EncB : ℕ := 3
@[inherit_doc Stars] abbrev Area : ℕ := 4
@[inherit_doc Stars] abbrev Free : ℕ := 5
@[inherit_doc Stars] abbrev LeafAt : ℕ := 6
@[inherit_doc Stars] abbrev BoxAt : ℕ := 7
@[inherit_doc Stars] abbrev Len : ℕ := 8
@[inherit_doc Stars] abbrev MaxNines : ℕ := 9
@[inherit_doc Stars] abbrev More : ℕ := 10
@[inherit_doc Stars] abbrev LastStar : ℕ := 11
@[inherit_doc Stars] abbrev Value : ℕ := 12
@[inherit_doc Stars] abbrev Code : ℕ := 13
@[inherit_doc Stars] abbrev Junk : ℕ := 14

end FillList

open FillList

/-- The value of a box without stars: the product of the two encoded numbers at its code. -/
def fillValueZero : Stmt :=
  .call Proc.horner [v BoxAt, v Len] Code ;;
  .set Value (M (v EncA +' v Code) *' M (v EncB +' v Code))

/-- The value of the box: for a box with stars, the sum of ten values looked up in the trie that is
being filled. -/
def fillValue : Stmt :=
  .ite (v Stars =' k 0) fillValueZero
    (.call Proc.sumTen [v Area, v Root, v BoxAt, v Len, v LastStar] Value)

/-- The end of a round: insert the box with its value, and form the next leaf. -/
def fillTailStmt : Stmt :=
  .call Proc.insert [v Area, v Root, v BoxAt, v Len, v Value, v Free] Junk ;;
  .call Proc.nineNext [v LeafAt, v Len, v Stars, v MaxNines] More

/-- One round: the box of the leaf, its value, the insertion, the next leaf. -/
def fillRound : Stmt :=
  .call Proc.starFirst [v LeafAt, v BoxAt, v Len, v Stars] LastStar ;;
  fillValue ;;
  fillTailStmt

/-- fillList(e, root, encA, encB, area, free, leaf, box, len, m - t): start with the least leaf, and
handle one leaf in each round as long as there is another. -/
def fillListBody : Stmt :=
  .call Proc.nineFirst [v LeafAt, v Len, v Stars] Junk ;;
  .set More (k 1) ;;
  .while (v More =' k 1) fillRound

namespace FillListArgs

variable (x : FillListArgs)

/-- The leaves that the run goes through. -/
abbrev leaves : List (List ℕ) := nineStrs x.L x.e (x.m - x.t)

/-- The trie array after the first i boxes. -/
abbrev trieAt (i : ℕ) : List ℤ := fillAt x.L x.m x.t x.encA x.encB x.root x.e x.T i

/-- The value that the routine computes for a box, from the trie array Ti. -/
abbrev value (Ti : List ℤ) (bx : List ℕ) : ℤ :=
  boxValue (arrT x.encA) (arrT x.encB) Ti x.root x.e bx

/-- The locals: the ten arguments, and then More, LastStar, Value, Code and Junk. -/
abbrev locals (more star value code junk : ℤ) : ℕ → ℤ :=
  frame [x.e, x.root, x.aA, x.aB, x.tr, x.fp, x.cur, x.box, x.L, (x.m - x.t : ℕ), more, star, value,
    code, junk]

end FillListArgs

namespace FillList

/-- The routines that fillList calls meet their specifications. -/
structure Callees (lim : Limits) (P : Program) : Prop where
  first : NineFirstSpec lim P
  next : NineNextSpec lim P
  star : StarFirstSpec lim P
  horner : HornerSpec lim P
  insert : InsertSpec lim P
  box : SumTenSpec lim P

/-- The memory ν before round number i: leaf number i, if there is one, is at cur; the first i boxes
have been inserted; the two encodings are in place. -/
structure MemInv (μ : ℕ → ℤ) (x : FillListArgs) (i : ℕ) (ν : ℕ → ℤ) : Prop where
  leaf : ∀ h : i < x.leaves.length, SegN ν x.cur x.leaves[i]
  trie : TrieMem ν x.tr x.cap x.fp (x.trieAt i)
  segA : Seg ν x.aA (arrT x.encA)
  segB : Seg ν x.aB (arrT x.encB)
  same : SameOutsideTile μ ν x.L x.tr x.cap x.fp x.cur x.box

/-- The invariant of the loop, before round number i: the arguments are in place, More says whether
there is a leaf number i, and the memory is as `MemInv` says. -/
def Inv (μ : ℕ → ℤ) (x : FillListArgs) (i : ℕ) (σ : State) : Prop :=
  ∃ (star value code junk : ℤ) (ν : ℕ → ℤ),
    σ = ⟨x.locals (if i < x.leaves.length then 1 else 0) star value code junk, ν⟩ ∧ MemInv μ x i ν

/-- What is known in round number i once the box has been written: l is the leaf, Ti the trie array
before the round, ν the memory. -/
structure RoundFacts (μ : ℕ → ℤ) (x : FillListArgs) (i : ℕ) (l : List ℕ) (Ti : List ℤ)
    (ν : ℕ → ℤ) : Prop where
  leaf_mem : l ∈ x.leaves
  box_mem : starFirst x.e l ∈ starBoxes x.L x.m x.t x.e
  /-- nineNext goes to leaf number i + 1. -/
  next : nineNext x.e (x.m - x.t) l = x.leaves[i + 1]?
  /-- The round inserts the box with its value. -/
  succ : x.trieAt (i + 1) = trieInsert Ti x.root (starFirst x.e l) (x.value Ti (starFirst x.e l))
  /-- The trie holds the boxes with fewer stars and the first i boxes with e stars. -/
  rep : TrieRep x.L x.lo Ti x.roots (x.stored ((starBoxes x.L x.m x.t x.e).take i))
  room : Ti.length + 11 * x.L ≤ x.cap
  trie : TrieMem ν x.tr x.cap x.fp Ti
  segA : Seg ν x.aA (arrT x.encA)
  segB : Seg ν x.aB (arrT x.encB)
  leaf : SegN ν x.cur l
  box : SegN ν x.box (starFirst x.e l)
  same : SameOutsideTile μ ν x.L x.tr x.cap x.fp x.cur x.box

section round

variable {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ} {x : FillListArgs} {i : ℕ} {l : List ℕ}
  {Ti : List ℤ} {ν : ℕ → ℤ} {more star value code junk : ℤ}

/-- The end of a round: the box is inserted with its value, and the next leaf is formed. -/
private theorem tail_spec (K : Callees lim P) (H : FillListPre lim μ x) (hd : d + 2 ≤ lim.depth)
    (R : RoundFacts μ x i l Ti ν) :
    Ends lim P d fillTailStmt
      ⟨x.locals more star (x.value Ti (starFirst x.e l)) code junk, ν⟩
      (tInsert x.L + tNineNext x.L + 14) (Inv μ x (i + 1)) := by
  have C := H.ctx
  have hlen := length_of_mem_nineStrs R.leaf_mem
  obtain ⟨hbox_len, hbox_digits⟩ := starBoxes_digits R.box_mem
  have hlenA := length_arrT x.encA
  have hlenB := length_arrT x.encB
  have hlayout := C.layout
  have hsame := R.same
  have hmore : (if (nineNext x.e (x.m - x.t) l).isSome then (1 : ℤ) else 0)
      = if i + 1 < x.leaves.length then 1 else 0 := by
    rw [R.next]
    simp
  -- junk := insert(area, root, box, len, value, free)
  light_call (K.insert
    { tr := x.tr, root := x.root, key := x.box, L := x.L, val := x.value Ti (starFirst x.e l),
      fp := x.fp, cap := x.cap, T := Ti, kl := starFirst x.e l } ν
    { trie := R.trie, seg := R.box, len := hbox_len, digits := hbox_digits
      walk := R.rep.insertOK x.tile H.root_ne _ hbox_len hbox_digits
      room := hbox_len ▸ R.room } _ (by omega)) with _ νins ⟨htrie, hins⟩
  dsimp only at htrie hins
  -- more := nineNext(leaf, len, stars, m - t)
  light_call (K.next x.cur x.L x.e (x.m - x.t) l νins R.leaf.keep R.leaf_mem (by omega) _
    (by omega)) with res νnext ⟨hnextLeaf, hres, hnext⟩
  rw [hmore] at hres
  rw [R.next] at hnextLeaf
  refine ⟨_, _, _, _, νnext, by rw [hres]; rfl, fun h => ?_, ?_, R.segA.keep, R.segB.keep,
    by light_keep⟩
  · rwa [List.getElem?_eq_getElem h] at hnextLeaf
  · rw [R.succ]
    exact htrie.keep

/-- The value of a box without stars. -/
private theorem value_zero_spec (K : Callees lim P) (H : FillListPre lim μ x)
    (hd : d + 2 ≤ lim.depth) (he : x.e = 0) (R : RoundFacts μ x i l Ti ν) :
    Ends lim P d fillValueZero ⟨x.locals more star value code junk, ν⟩ (tHorner x.L + 14)
      fun σ' => ∃ code' : ℤ,
        σ' = ⟨x.locals more star (x.value Ti (starFirst x.e l)) code' junk, ν⟩ := by
  have C := H.ctx
  have hw := C.std.space_le
  have hlayout := C.layout
  have hlen := length_of_mem_nineStrs R.leaf_mem
  have hdigits := ((mem_nineStrs l).1 R.leaf_mem).2.1
  obtain ⟨A, B, hA, hB, hword⟩ := C.value_le
  have hbox := R.box
  have hvalue : x.value Ti (starFirst x.e l)
      = (arrT x.encA).getD (ofDigitList 10 l) 0 * (arrT x.encB).getD (ofDigitList 10 l) 0 := by
    rw [FillListArgs.value, he, starFirst_zero, boxValue_zero _ _ Ti x.root hdigits, leafProduct]
  rw [he, starFirst_zero] at hbox
  rw [hvalue]
  have hcode : ofDigitList 10 l < 10 ^ x.L := hlen ▸ ofDigitList_lt l hdigits
  -- the leaf has at most m - t nines: the encodings agree there with the clipped ones
  have hc9 : l.count 9 ≤ x.m := ((mem_nineStrs l).1 R.leaf_mem).2.2.2.trans (Nat.sub_le _ _)
  have hAc : |(arrT x.encA).getD (ofDigitList 10 l) 0| ≤ A := by
    rw [← retAgree_clipT x.m x.encA l hlen hdigits hc9]
    exact abs_getD_arrT_le _ (abs_clipT_le hA) hcode
  have hBc : |(arrT x.encB).getD (ofDigitList 10 l) 0| ≤ B := by
    rw [← retAgree_clipT x.m x.encB l hlen hdigits hc9]
    exact abs_getD_arrT_le _ (abs_clipT_le hB) hcode
  -- code := horner(box, len)
  light_call (K.horner x.box x.L l ν hbox hlen hdigits (by omega) C.pow_le _
    (by omega)) with _ ν' ⟨rfl, hν'⟩
  obtain rfl : ν = ν' := hν'.symm
  generalize ofDigitList 10 l = c at hcode hAc hBc
  have hcellA : ν (x.aA + c) = (arrT x.encA).getD c 0 := R.segA.getD (by rwa [length_arrT]) 0
  have hcellB : ν (x.aB + c) = (arrT x.encB).getD c 0 := R.segB.getD (by rwa [length_arrT]) 0
  -- the product of two encoded numbers fits in a word
  have hprod : |(arrT x.encA).getD c 0 * (arrT x.encB).getD c 0| ≤ lim.word := by
    rw [abs_mul]
    calc |(arrT x.encA).getD c 0| * |(arrT x.encB).getD c 0|
        ≤ A * B := mul_le_mul hAc hBc (abs_nonneg _) ((abs_nonneg _).trans hAc)
      _ ≤ 10 ^ x.m * (A * B) := le_mul_of_one_le_left
          (mul_nonneg_of_abs_le (abs_clipT_le hA) (abs_clipT_le hB)) (one_le_pow₀ (by norm_num))
      _ ≤ lim.word := hword
  generalize (arrT x.encA).getD c 0 = y at hcellA hprod
  generalize (arrT x.encB).getD c 0 = z at hcellB hprod
  -- value := mem[encA + code] * mem[encB + code]
  light_set (y * z) using hcellA, hcellB, abs_le.mp hprod
  exact ⟨c, rfl⟩

/-- The value of a box with stars. -/
private theorem value_succ_spec (K : Callees lim P) (H : FillListPre lim μ x)
    (hd : d + 2 ≤ lim.depth) (he : x.e ≠ 0) (R : RoundFacts μ x i l Ti ν) :
    Ends lim P d (.call Proc.sumTen [v Area, v Root, v BoxAt, v Len, v LastStar] Value)
      ⟨x.locals more ((lastStar (starFirst x.e l)).getD 0 : ℕ) value code junk, ν⟩
      (tSumTen x.L + 7) fun σ' =>
        σ' = ⟨x.locals more ((lastStar (starFirst x.e l)).getD 0 : ℕ)
          (x.value Ti (starFirst x.e l)) code junk, ν⟩ := by
  have C := H.ctx
  obtain ⟨hbox_len, hbox_digits⟩ := starBoxes_digits R.box_mem
  obtain ⟨A, B, hA, hB, hword⟩ := C.value_le
  obtain ⟨e', he'⟩ : ∃ e', x.e = e' + 1 := ⟨x.e - 1, by omega⟩
  have hstars := H.stars_le
  have hrep := R.rep
  have hbox_mem := R.box_mem
  have hbox := R.box
  generalize starFirst x.e l = bx at hbox_mem hbox hbox_len hbox_digits ⊢
  dsimp only [FillListArgs.stored] at hrep
  rw [he'] at hrep hbox_mem
  obtain ⟨p, hstar⟩ := exists_starBox hA hB hrep hbox_mem
  have hle := R.trie.le_cap
  have hlayout := C.layout
  -- the partial sums are at most 10^{e'+1} A B ≤ 10^m A B
  have hbound : (10 : ℤ) ^ (e' + 1) * (A * B) ≤ lim.word :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega))
      (mul_nonneg_of_abs_le (abs_clipT_le hA) (abs_clipT_le hB))).trans hword
  have hvalue : x.value Ti bx
      = ((List.range 10).map fun d => trieLookup Ti x.root (bx.set p d)).sum := by
    rw [FillListArgs.value, he']
    exact hstar.value
  rw [hvalue, hstar.last]
  -- value := sumTen(area, root, box, len, lastStar)
  light_call (K.box
    { tr := x.tr, root := x.root, box := x.box, L := x.L, p := p, T := Ti, l := bx } ν
    { area := R.trie.seg, seg := hbox, len := hbox_len, star := hbox_len ▸ hstar.lt
      digits := hbox_digits, walk := hstar.walk
      sums := fun j _ => (hstar.sums j).trans hbound } _ (by omega)) with _ ν' ⟨rfl, hν'⟩
  rw [hν']
  rfl

/-- The value of the box. -/
private theorem fillValue_spec (K : Callees lim P) (H : FillListPre lim μ x)
    (hd : d + 2 ≤ lim.depth) (R : RoundFacts μ x i l Ti ν) :
    Ends lim P d fillValue
      ⟨x.locals more ((lastStar (starFirst x.e l)).getD 0 : ℕ) value code junk, ν⟩
      (tHorner x.L + tSumTen x.L + 18) fun σ' => ∃ code' : ℤ,
        σ' = ⟨x.locals more ((lastStar (starFirst x.e l)).getD 0 : ℕ)
          (x.value Ti (starFirst x.e l)) code' junk, ν⟩ := by
  have hword := H.ctx.std.const_le
  -- if stars = 0
  refine Ends.iteLast (fun hz => ?_) (fun hz => ?_)
  · light_piece (value_zero_spec K H hd (by simpa using hz) R)
  · exact (value_succ_spec K H hd (by simpa using hz) R).mono (by light_time) fun _ h => ⟨code, h⟩

/-- One round of the loop handles leaf number i. -/
private theorem round_spec (K : Callees lim P) (H : FillListPre lim μ x) (hd : d + 2 ≤ lim.depth)
    (hi : i < x.leaves.length) (I : MemInv μ x i ν) :
    Ends lim P d fillRound ⟨x.locals more star value code junk, ν⟩ (tFillRound x.L)
      (Inv μ x (i + 1)) := by
  have C := H.ctx
  have hroom : (x.trieAt i).length + 11 * x.L ≤ x.cap := by
    have hlen : (x.trieAt i).length ≤ x.T.length + 11 * x.L * i :=
      length_fillAt_le x.root i
    have hmul : 11 * x.L * (i + 1) ≤ 11 * x.L * x.leaves.length := Nat.mul_le_mul_left _ hi
    have hcap : x.T.length + 11 * x.L * x.leaves.length ≤ x.cap := by
      have hroom := H.room
      rwa [FillListArgs.boxes, length_starBoxes_eq_length_nineStrs] at hroom
    rw [Nat.mul_add_one] at hmul
    omega
  have hlenA := length_arrT x.encA
  have hlenB := length_arrT x.encB
  have hlayout := C.layout
  have hlen := length_of_mem_nineStrs (List.getElem_mem hi)
  have hsame₀ := I.same
  unfold tFillRound
  -- lastStar := starFirst(leaf, box, len, stars)
  light_call (K.star x.cur x.box x.L x.e _ ν (I.leaf hi) hlen (by omega) (by omega)
    (by omega) _ (by omega)) with _ νbox ⟨hbox, rfl, hsame⟩
  have R : RoundFacts μ x i x.leaves[i] (x.trieAt i) νbox :=
    { leaf_mem := List.getElem_mem hi, box_mem := starFirst_mem_starBoxes hi
      next := nineNext_getElem x.L x.e (x.m - x.t) i hi, succ := fillAt_succ x.root hi
      rep := fillAt_rep H.root_ne H.rep i, room := hroom
      trie := I.trie.keep, segA := I.segA.keep, segB := I.segB.keep, leaf := (I.leaf hi).keep
      box := hbox, same := by light_keep }
  -- fillValue
  light_piece (fillValue_spec K H hd R) with _ ⟨code', rfl⟩
  -- fillTailStmt
  light_piece (tail_spec K H hd R)

/-- The whole run. -/
private theorem body_spec (K : Callees lim P) (H : FillListPre lim μ x)
    (hd : d + 2 ≤ lim.depth) :
    Ends lim P d fillListBody ⟨frame x.vals, μ⟩ (tFillList x.L x.leaves.length) fun σ' =>
        TrieMem σ'.mem x.tr x.cap x.fp (x.trieAt x.leaves.length) ∧
          SameOutsideTile μ σ'.mem x.L x.tr x.cap x.fp x.cur x.box := by
  have C := H.ctx
  have hword := C.std.const_le
  have heL : x.e ≤ x.L := by have := C.ht; have := C.hmL; have := H.stars_le; omega
  have hpos := length_nineStrs_pos heL H.stars_le
  have hfirst : (nineStrs x.L x.e (x.m - x.t))[0] = nineFirst x.L x.e := getElem_nineStrs hpos
  have hlayout := C.layout
  have hlenA := length_arrT x.encA
  have hlenB := length_arrT x.encB
  unfold tFillList
  -- junk := nineFirst(leaf, len, stars)
  light_call (K.first x.cur x.L x.e μ heL (by omega) _ (by omega)) with res ν ⟨hleaf, hsame⟩
  -- more := 1
  light_set (1 : ℕ)
  -- while more = 1
  refine Ends.whileConst (Inv μ x) x.leaves.length (tFillRound x.L) ?start ?round ?done ?time
  case start =>
    refine ⟨0, 0, 0, res, ν, by rw [if_pos hpos]; rfl, fun _ => hfirst ▸ hleaf, ?_,
      H.segA.keep, H.segB.keep, by light_keep⟩
    rw [FillListArgs.trieAt, fillAt_zero]
    exact H.trie.keep
  case round =>
    rintro i _ hi ⟨star, value, code, junk, ν', rfl, I⟩
    exact ⟨by simp; omega, by simp [hi], round_spec K H hd hi I⟩
  case done =>
    rintro _ ⟨star, value, code, junk, ν', rfl, I⟩
    exact ⟨by simp; omega, by simp, I.trie, I.same⟩
  case time =>
    -- the test of the loop and a round are the time of one box
    have hstep : (v More =' k 1).cost + 1 + tFillRound x.L = tFillStep x.L := by
      simp [tFillStep]
      omega
    rw [hstep]
    light_time

end round

end FillList

/-- **fillList** inserts the boxes with e stars, with their values, into the trie of their tile. -/
theorem fillList_spec {lim : Limits} {P : Program} (hP : P[Proc.fillList]? = some fillListBody)
    (hFirst : NineFirstSpec lim P) (hNext : NineNextSpec lim P) (hStar : StarFirstSpec lim P)
    (hHorner : HornerSpec lim P) (hInsert : InsertSpec lim P) (hBox : SumTenSpec lim P) :
    FillListSpec lim P := by
  intro x μ pre d hd
  rw [FillListArgs.boxes, length_starBoxes_eq_length_nineStrs, ← fillAt_length]
  exact .of_body hP (body_spec ⟨hFirst, hNext, hStar, hHorner, hInsert, hBox⟩ pre hd)

end Light.Sec4

end
end

/-! ### merged from `Submission.ThreeSumApsp.Programs.Sec4.Theorem30.Routines` -/

section

/-!
# The routines of Section 4, assembled

The fourteen routines with the numbers 40 to 53, as a list (procs40), and the theorem that every
program that holds them at these numbers (Has40) meets all their specifications (specs40). Each
routine is proved under the specifications of the routines that it calls; here these assumptions are
discharged, in the order in which the routines call each other. For the programs of Theorem 30, its
offline form and Corollary 26, which hold the fourteen routines behind forty others
(has40_of_append), this gives the specifications of the two routines that know the memory map:
preCoreSpec_of and preCoreSpec_all for the preprocessing, queryAtSpec_all for a query.
-/

@[expose] public section

namespace Light.Sec4

/-- The bodies of the procedures number 40, 41, …, 53. -/
def procs40 : List Stmt :=
  [nineFirstBody, nineNextBody, scatterBody, starFirstBody, hornerBody, lookupBody, insertBody,
    newRootBody, sumTenBody,
    fillListBody, tileBody, allTilesBody, outDigitsBody, queryCoreBody]

/-- The program P holds the routines of Section 4 at their numbers. -/
def Has40 (P : Program) : Prop := ∀ i < 14, P[40 + i]? = procs40[i]?

/-- The specifications of all the routines of Section 4. -/
structure Specs40 (lim : Limits) (P : Program) : Prop where
  nineFirst : NineFirstSpec lim P
  nineNext : NineNextSpec lim P
  scatter : ScatterSpec lim P
  starFirst : StarFirstSpec lim P
  horner : HornerSpec lim P
  lookup : LookupSpec lim P
  insert : InsertSpec lim P
  newRoot : NewRootSpec lim P
  sumTen : SumTenSpec lim P
  fillList : FillListSpec lim P
  tile : TileSpec lim P
  allTiles : AllTilesSpec lim P
  outDigits : OutDigitsSpec lim P
  queryCore : QueryCoreSpec lim P

/-- **Every program that holds the routines of Section 4 at their numbers meets all their
specifications.** -/
theorem specs40 {lim : Limits} {P : Program} (h : Has40 P) (hs : Std lim) : Specs40 lim P := by
  have nineFirst : NineFirstSpec lim P := nineFirst_spec (h 0 (by omega)) hs
  have nineNext : NineNextSpec lim P := nineNext_spec (h 1 (by omega)) hs
  have scatter : ScatterSpec lim P := scatter_spec (h 2 (by omega)) hs
  have starFirst : StarFirstSpec lim P := starFirst_spec (h 3 (by omega)) hs
  have horner : HornerSpec lim P := horner_spec (h 4 (by omega)) hs
  have lookup : LookupSpec lim P := lookup_spec (h 5 (by omega)) hs
  have insert : InsertSpec lim P := insert_spec (h 6 (by omega)) hs
  have newRoot : NewRootSpec lim P := newRoot_spec (h 7 (by omega)) hs
  have sumTen : SumTenSpec lim P := sumTen_spec (h 8 (by omega)) lookup hs
  have fillList : FillListSpec lim P := fillList_spec
    (h 9 (by omega)) nineFirst nineNext starFirst horner insert sumTen
  have tile : TileSpec lim P := tile_spec (h 10 (by omega)) newRoot fillList
  have allTiles : AllTilesSpec lim P := allTiles_spec (h 11 (by omega)) tile
  have outDigits : OutDigitsSpec lim P := outDigits_spec (h 12 (by omega))
  have queryCore : QueryCoreSpec lim P :=
    queryCore_spec (h 13 (by omega)) ⟨nineFirst, nineNext, scatter, horner, lookup⟩
  exact ⟨nineFirst, nineNext, scatter, starFirst, horner, lookup, insert, newRoot, sumTen,
    fillList, tile, allTiles,
    outDigits, queryCore⟩

/-- The preprocessing at a given place of the memory, for a program that also holds its body and
meets the specification of the shared stage. -/
theorem preCoreSpec_of {lim : Limits} {P : Program} {c : ℕ} (h : Has40 P)
    (h54 : P[Proc.preCore]? = some preCoreBody) (hs : Std lim)
    (hShared : Sec2.SharedSpecP lim P c) : PreCoreSpec lim P c :=
  preCore_spec h54 hShared (specs40 h hs).allTiles

/-- The same for all limits: the specification assumes Lim30, which contains the standing
assumptions. -/
theorem preCoreSpec_all {P : Program} {c : ℕ} (h : Has40 P)
    (h54 : P[Proc.preCore]? = some preCoreBody)
    (hShared : ∀ lim, Std lim → Sec2.SharedSpecP lim P c) : ∀ lim, PreCoreSpec lim P c :=
  fun lim p t hmL aX aY b0 X Y U μ ht hlim =>
    preCoreSpec_of h h54 hlim.std (hShared lim hlim.std) p t hmL aX aY b0 X Y U μ ht hlim

/-- A query at a given place of the memory, for all limits. -/
theorem queryAtSpec_all {P : Program} (h : Has40 P)
    (h55 : P[Proc.queryAt]? = some queryAtBody) : ∀ lim, QueryAtSpec lim P :=
  fun _ p t hmL aX aY b0 X Y U μ I J ht hlim =>
    queryAt_spec h55 (specs40 h hlim.std).outDigits
      (specs40 h hlim.std).queryCore p t hmL aX aY b0 X Y U μ I J ht hlim

/-- A list that has forty procedures, then the routines of Section 4, then anything, holds them at
their numbers. -/
theorem has40_of_append {A B : List Stmt} (hA : A.length = 40) : Has40 (A ++ procs40 ++ B) := by
  intro i hi
  have hlen : procs40.length = 14 := rfl
  rw [List.append_assoc, List.getElem?_append_right (by omega), hA, Nat.add_sub_cancel_left,
    List.getElem?_append_left (by omega)]

end Light.Sec4

end
end

/-! ### merged from `Submission.ThreeSumApsp.Programs.Sec2.PrunedEnc.Entry` -/

section

/-!
# The entries of the pruned encoder

What `encodeP` computes, in the paper's terms: at the positions with at most r nines the output
holds the encoding of the array (`encodeP_str`), as for `encode` (`encode_str`).  The places that
the callers provide are a layout for it (`EncodePlaces.layout`), so the entries `EncodePLSpec` and
`EncodePRSpec` hold for every program that has encStep and encodeP at their numbers
(`encodePL_entry`, `encodePR_entry`), within `cEncodeP · retW n r` steps (`encPTime_le`).
-/

public section

open ThreeSumApsp

namespace Light.Sec2

open Finset ThreeSumApsp.Spec

/-! ## From positions to strings -/

section
variable {α : Type} [Fintype α] (e : α ≃ Fin 7) (coef : Term → α → ℤ)

/-- The recursion on positions computes the procedure of Section 2.4.1, if the array and the table
of coefficients are stored by digits (a copy of the lemma behind `encode_str`). -/
private theorem encIdx_eq_computeEncoding' {c : ℕ → ℤ}
    (hc : ∀ lam s, c (7 * (termIdx lam : ℕ) + (e s : ℕ)) = coef lam s) (L : ℕ)
    (A : (Fin L → α) → ℤ) {arr : ℕ → ℤ}
    (harr : ∀ j < 7 ^ L, arr j = A (decodeStr e L j)) {i : ℕ} (hi : i < 10 ^ L) :
    encIdx c L arr i = computeEncoding coef L A (decodeT L i) := by
  induction L generalizing arr i with
  | zero =>
    rw [encIdx, computeEncoding, harr 0 (by norm_num)]
    exact congrArg A (Subsingleton.elim _ _)
  | succ L ih =>
    -- The first digit of i is the digit of a term λ, and the rest of i is the code of a leaf below.
    have hpos : 0 < 10 ^ L := by positivity
    have hdigit : i / 10 ^ L < 10 := by rwa [Nat.div_lt_iff_lt_mul hpos, ← pow_succ']
    have hrest : i % 10 ^ L < 10 ^ L := Nat.mod_lt _ hpos
    obtain ⟨lam, hidx⟩ : ∃ lam : Term, ((termEquiv lam : Fin 10) : ℕ) = i / 10 ^ L :=
      ⟨termOfNat _, termIdx_termOfNat hdigit⟩
    have hleaf : decodeT (L + 1) i = Fin.cons lam (decodeT L (i % 10 ^ L)) := by
      have hcons := decodeStr_cons termEquiv lam hrest
      rwa [hidx, Nat.div_add_mod'] at hcons
    rw [encIdx, hleaf, computeEncoding, Fin.cons_zero, Fin.tail_cons]
    unfold encSlice
    -- Step (2) of the procedure: the sum over the digits is the sum over the variables.
    refine ih _ (fun j hj => ?_) hrest
    rw [← Fin.sum_univ_eq_sum_range (fun s => c (7 * (i / 10 ^ L) + s) * arr (s * 7 ^ L + j)) 7,
      ← e.sum_comp fun s : Fin 7 => c (7 * (i / 10 ^ L) + (s : ℕ)) * arr ((s : ℕ) * 7 ^ L + j)]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [sliceAt, ← hidx, show ((termEquiv lam : Fin 10) : ℕ) = termIdx lam from rfl, hc,
      harr _ (by rw [pow_succ']; exact Nat.mul_add_lt_mul (e s).isLt hj), decodeStr_cons e s hj]

end

/-! ## The specification of encodeP, on lists -/

variable {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ} {src out scr tab p7 p10 L r : ℕ} {V : ℤ}

/-- The hypotheses of encode hold if the source, the table of coefficients and the two tables of
powers are in their places and the numbers obey the bounds. -/
private theorem EncodePre.of_seg' {l T : List ℤ} (lay : EncodeLayout lim src out scr tab p7 p10 L)
    (hl : l.length = 7 ^ L) (hsrc : Seg μ src l) (hV : ∀ x ∈ l, -V ≤ x ∧ x ≤ V)
    (hT : T.length = 70) (htab : Seg μ tab T) (hc : ∀ x ∈ T, -1 ≤ x ∧ x ≤ 1)
    (h7 : ∀ i < L, μ (p7 + i) = ((7 ^ i : ℕ) : ℤ)) (h10 : ∀ i < L, μ (p10 + i) = ((10 ^ i : ℕ) : ℤ))
    (hVB : ((7 ^ L : ℕ) : ℤ) * V ≤ lim.word) :
    EncodePre lim μ src out scr tab p7 p10 V L (fun j => l.getD j 0) (fun i => T.getD i 0) :=
  { lay := lay
    srcV := fun j hj => hsrc.getD (by omega) 0
    src_bound := fun j hj => by
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact hV _ (List.getElem_mem _)
    tabV := fun i hi => htab.getD (by omega) 0
    coef_bound := fun i hi => by
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact hc _ (List.getElem_mem _)
    p7V := h7, p10V := h10, word_bound := hVB }

/-- **The pruned encoding of an array on strings**, for both alphabets at once.  If the source holds
the array A on the strings of length L, the table holds the coefficients, the tables of powers are
in their places and the numbers obey the bounds, then encodeP ends within `cEncodeP · retW L r`
steps, the output holds what the procedure of Section 2.4.1 computes at the positions with at most
r nines, and only the output and the scratch area have changed. -/
theorem encodeP_str {α : Type} [Fintype α] (e : α ≃ Fin 7) (coef : Term → α → ℤ) {T : List ℤ}
    (hT : T.length = 70) (hc : ∀ x ∈ T, -1 ≤ x ∧ x ≤ 1)
    (hcoef : ∀ lam s, T.getD (7 * (termIdx lam : ℕ) + (e s : ℕ)) 0 = coef lam s) {pS pE : ℕ}
    (hS : P[pS]? = some encStepBody) (hE : P[pE]? = some (encodePBody pS pE))
    (lay : EncodeLayout lim src out scr tab p7 p10 L) (A : (Fin L → α) → ℤ)
    (hsrc : Seg μ src (arrStr e A)) (hV : ∀ u, |A u| ≤ V) (htab : Seg μ tab T)
    (h7 : ∀ i < L, μ (p7 + i) = ((7 ^ i : ℕ) : ℤ)) (h10 : ∀ i < L, μ (p10 + i) = ((10 ^ i : ℕ) : ℤ))
    (hVB : ((7 ^ L : ℕ) : ℤ) * V ≤ lim.word) (hd : d + L ≤ lim.depth) :
    Ends lim P d (encodePBody pS pE) ⟨frame [L, src, out, scr, tab, p7, p10, r], μ⟩
      (cEncodeP * retW L r) fun σ' => RetSeg L r σ'.mem out (arrT (computeEncoding coef L A)) ∧
        SameOutside2 μ σ'.mem out (10 ^ L) scr (scrSize L) := by
  have hbound : ∀ x ∈ arrStr e A, -V ≤ x ∧ x ≤ V := fun x hx => by
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
    exact abs_le.1 (hV _)
  have pre := EncodePre.of_seg' lay (length_arrStr e A) hsrc hbound hT htab hc h7 h10 hVB
  refine (encodeP_spec hS hE hd pre).mono (by have := encPTime_le L r; omega)
    fun σ' h => ⟨?_, h.2⟩
  intro i hi hn
  rw [length_arrT] at hi
  rw [h.1 i hi hn,
    encIdx_eq_computeEncoding' e coef hcoef L A (fun j hj => getD_arrStr_of_lt e A hj) hi,
    arrT, getD_arrStr_of_lt termEquiv _ hi]
  rfl

/-! ## The entries -/

variable {n Lmax dst : ℕ}

/-- The scratch area of encode has fewer than 7^L cells. -/
private theorem scrSize_le' (L : ℕ) : scrSize L + 1 ≤ 7 ^ L := by
  induction L with
  | zero => simp [scrSize]
  | succ L ih =>
    rw [scrSize, pow_succ]
    omega

/-- A cell of a table of powers. -/
private theorem pow_of_seg' {p b : ℕ} (h : Seg μ p (powList b (Lmax + 1))) (hn : n ≤ Lmax) :
    ∀ i < n, μ (p + i) = ((b ^ i : ℕ) : ℤ) := fun i hi => by
  rw [h.get (i := i) (by simp; omega), getElem_powList]

/-- **The specification that the callers of encodeP assume**, for any alphabet of seven
variables. -/
theorem encodeP_entry {α : Type} [Fintype α] (e : α ≃ Fin 7) (coef : Term → α → ℤ)
    {T : List ℤ} (hT : T.length = 70) (hc : ∀ x ∈ T, -1 ≤ x ∧ x ≤ 1)
    (hcoef : ∀ lam s, T.getD (7 * (termIdx lam : ℕ) + (e s : ℕ)) 0 = coef lam s) (std : Std lim)
    (hS : P[pEncStep]? = some encStepBody)
    (hE : P[pEncodeP]? = some (encodePBody pEncStep pEncodeP))
    {d : ℕ} (hd : d + (n + 1) ≤ lim.depth) (hpl : EncodePlaces lim n Lmax src dst scr tab p7 p10 μ)
    (htab : Seg μ tab T) (A : (Fin n → α) → ℤ) (hsrc : Seg μ src (arrStr e A)) {V : ℤ}
    (hV : ∀ u, |A u| ≤ V) (hVB : 7 ^ (n + 1) * V ≤ lim.word) (r : ℕ) :
    Meets lim P pEncodeP d [n, src, dst, scr, tab, p7, p10, r] μ (cEncodeP * retW n r)
      fun _ μ' => RetSeg n r μ' dst (arrT (computeEncoding coef n A)) ∧
        SameOutside2 μ μ' dst (10 ^ n) scr (7 ^ n) := by
  have hV0 : 0 ≤ V := (abs_nonneg _).trans (hV fun _ => e.symm 0)
  have hVB' : ((7 ^ n : ℕ) : ℤ) * V ≤ lim.word := by
    refine le_trans ?_ hVB
    push_cast
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)) hV0
  have hscr := scrSize_le' n
  refine .of_body hE ((encodeP_str e coef hT hc hcoef hS hE (hpl.layout std) A hsrc hV htab
    (pow_of_seg' hpl.hp7 hpl.n_le) (pow_of_seg' hpl.hp10 hpl.n_le) hVB' (by omega)).mono le_rfl
    fun σ' h => ⟨h.1, h.2.mono fun x hx => by omega⟩)

/-- **The pruned encoder, for the array a.** -/
theorem encodePL_entry (std : Std lim) (hS : P[pEncStep]? = some encStepBody)
    (hE : P[pEncodeP]? = some (encodePBody pEncStep pEncodeP)) : EncodePLSpec lim P cEncodeP := by
  intro n Lmax src dst scr tab p7 p10 r μ a V hpl htab hsrc hV hVB d hd
  exact computeEncoding_phi a ▸ encodeP_entry leftEquiv phi (by decide) (by decide) phiFlat_spec
    std hS hE hd hpl htab a hsrc hV hVB r

/-- **The pruned encoder, for the array b.** -/
theorem encodePR_entry (std : Std lim) (hS : P[pEncStep]? = some encStepBody)
    (hE : P[pEncodeP]? = some (encodePBody pEncStep pEncodeP)) : EncodePRSpec lim P cEncodeP := by
  intro n Lmax src dst scr tab p7 p10 r μ b V hpl htab hsrc hV hVB d hd
  exact computeEncoding_psi b ▸ encodeP_entry rightEquiv psi (by decide) (by decide) psiFlat_spec
    std hS hE hd hpl htab b hsrc hV hVB r

end Light.Sec2

end
end

/-! ### merged from `Submission.ThreeSumApsp.Programs.Sec4.Theorem30.Program` -/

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

/-! ### merged from `Submission.ThreeSumApsp.Programs.Sec4.ChoosingParameters.Program` -/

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

/-! ### merged from `Submission.ThreeSumApsp.Sec4.Corollary26` -/

section

/-!
# Corollary 26: the parameters `L = 21m`, `t = ⌈m/9⌉`

The proof of Corollary 26 from Theorem 30, in the five steps of the paper. The parts of these steps
that hold for all `L` and `t` are proved before (`Corollary26.setting_up` to
`dominated_cost8_of_eq_10`), and Corollary 31 uses them too. The exponents `γ` and `q` of the proof
are written `gammaOf 21 (1 / 9)` and `qOf (1 / 9)`: they are the `γ` and `q` of Corollary 31 at
`c = 21` and `θ = 1/9` (`Corollary26.gamma_eq`, `Corollary26.q_eq`). The result is
`Corollary26.costs`: for `N ≥ D^18` and `m = ⌈log_4 D⌉ ≥ 60` the hypothesis `N ≥ √K N₀` of Theorem
30 holds at `L = 21m` and `t = ⌈m/9⌉`, its preprocessing cost (8) (`cost8`) is `O(N²/D^{0.063})`,
and its query cost `L ∑_{d ≤ t} α_d` (`costQuery`) is `O(D^{0.437})`.

* Setting up. The inner dimension is padded to `D = 4^m` (`Corollary26.setting_up`). This changes no
  entry of the product (`Corollary26.padding`), it changes the bounds by a constant factor
  (`padded_le`), and the hypothesis reads `N ≥ 4^{18(m-1)}` (`Corollary26.hypothesis`). The number
  `t = ⌈m/9⌉` is `switchOf (1 / 9) m`, and `t ≤ m` (`switchOf_le`).
* Boxes. `ρ < 9/20` and `ρ^t ≤ (9/20)^{m/9} = D^{-γ}` with `γ = 0.0640…` (`Corollary26.rho_lt`,
  `Corollary26.rho_pow_le`, `Corollary26.gamma_digits`), so the first term of (8) is `O(m² N²/D^γ)`
  (`Corollary26.first_term`).
* Queries. `∑_{d ≤ t} α_d ≤ 72^t (9/8)^m < 72 D^q` with `q = 0.4277…` (`sum_alpha_le`,
  `Corollary26.sum_alpha_lt`, `Corollary26.q_digits`), so a query costs `O(m D^q)`
  (`Corollary26.query_cost`).
* Encodings. Inequality (10) bounds the last term of (8) and gives the hypothesis of Theorem 30
  (`Equation10.last_term`, `Equation10.tile_fits`). The standard bound on `K` (`Corollary26.le_K`)
  shows that the left-hand side of (10) is at most `√(21m+1) Λ^m` (`Corollary26.lhs10_le`);
  `Λ = 4.198… · 10^10` is below `4^18 = 6.871… · 10^10` by a factor of more than 1.63
  (`baseLambda_numeric`, `four_pow_eighteen_numeric`, `baseLambda_mul_lt`), and
  `1.63^m ≥ 4^18 √(21m+1)` for `m ≥ 60` (`Corollary26.threshold`). Together they give (10) for all
  `m ≥ 60` (`eq_10_corollary_26`).
* Conclusion. For `m ≥ 60` the hypothesis `N ≥ √K N₀` holds and (8) is `O(m² N²/D^γ)`
  (`Corollary26.tile_fits`, `dominated_cost8_of_eq_10`, `Corollary26.preprocessing`), the powers of
  `m` are absorbed into the exponents (`dominated_pow_mul_D_rpow`, `Corollary26.conclusion`), and
  the bounds are stated in the given `D` (`Corollary26.costs`). For `|W| ≤ N²/√D` queries the total
  is `O(N²/D^{0.063})` (`corollary_26_W`).

Bounds "up to a constant" are written with `Dominated`, in the one parameter `m` or in the record
`Sizes` of the given `D`, of `N` and of `m`. Two sentences of the proof are proved with the programs
(`wordRam_corollary_26`, `wordRam_corollary_26_wanted`): "(For m < 60, D is bounded by a constant,
and the corollary holds trivially.)" and "The bound for a set W follows by asking |W| queries." The
last section shows that the parameters of this proof are those of Corollary 31 and of Table 2 at
`c = 21` and `θ = 1/9`; nothing else rests on it.
-/

@[expose] public section

open Finset

namespace ThreeSumApsp

/-! ### Setting up -/

/-- Proof of Corollary 26, "Setting up": "since the original D was larger than 4^{m-1}, the
assumption N ≥ D^18 now reads N ≥ 4^{18(m-1)}". -/
theorem Corollary26.hypothesis {D₀ N m : ℕ} (hgt : 4 ^ (m - 1) < D₀) (hN : D₀ ^ 18 ≤ N) :
    4 ^ (18 * (m - 1)) ≤ N := by
  rw [mul_comm, pow_mul]
  exact (Nat.pow_le_pow_left hgt.le 18).trans hN

/-! ### Boxes -/

/-- Proof of Corollary 26: "ρ = 9m/(L-m+1) = 9m/(20m+1) < 9/20, so 1/(1-ρ) < 2". -/
theorem Corollary26.rho_lt (m : ℕ) :
    rho (21 * m) m = 9 * (m : ℝ) / (20 * (m : ℝ) + 1) ∧ rho (21 * m) m < 9 / 20 ∧
      1 / (1 - rho (21 * m) m) < 2 := by
  have heq : rho (21 * m) m = 9 * (m : ℝ) / (20 * (m : ℝ) + 1) := by
    rw [rho]
    push_cast
    ring_nf
  have hlt : rho (21 * m) m < 9 / 20 := by
    rw [heq, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  refine ⟨heq, hlt, ?_⟩
  rw [div_lt_iff₀ (by linarith)]
  linarith

/-- Proof of Corollary 26: "since t ≥ m/9, also ρ^t ≤ (9/20)^{m/9} = D^{-γ}". -/
theorem Corollary26.rho_pow_le (m : ℕ) :
    rho (21 * m) m ^ switchOf (1 / 9) m ≤ (9 / 20 : ℝ) ^ ((m : ℝ) / 9) ∧
      (9 / 20 : ℝ) ^ ((m : ℝ) / 9) = (D m : ℝ) ^ (-gammaOf 21 (1 / 9)) := by
  obtain ⟨-, hlt, -⟩ := Corollary26.rho_lt m
  constructor
  · calc rho (21 * m) m ^ switchOf (1 / 9) m
        ≤ (9 / 20 : ℝ) ^ switchOf (1 / 9) m :=
          pow_le_pow_left₀ (rho_nonneg (by omega)) hlt.le _
      _ = (9 / 20 : ℝ) ^ ((switchOf (1 / 9) m : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (9 / 20 : ℝ) ^ ((m : ℝ) / 9) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
            ((by ring_nf : (m : ℝ) / 9 = 1 / 9 * m).le.trans (Nat.le_ceil _))
  · -- `ρ_c = 9/20` at `c = 21`
    have h := rhoC_rpow_eq_D_rpow 21 (1 / 9) (by norm_num) m
    rwa [show rhoC 21 = 9 / 20 by norm_num [rhoC], show (1 / 9 : ℝ) * m = m / 9 by ring] at h

/-- Proof of Corollary 26: "γ := ln(20/9)/(9 ln 4)". This is the `γ` of Corollary 31 at `c = 21` and
`θ = 1/9`, where `ρ_c = 9/20`; the statements of this file write it `gammaOf 21 (1 / 9)`. -/
theorem Corollary26.gamma_eq : gammaOf 21 (1 / 9) = Real.log (20 / 9) / (9 * Real.log 4) := by
  have hfour : Real.log 4 ≠ 0 := log_four_pos.ne'
  rw [gammaOf, rhoC, show (1 / (9 / (21 - 1)) : ℝ) = 20 / 9 by norm_num]
  field_simp

/-- Proof of Corollary 26: "γ := ln(20/9)/(9 ln 4) = 0.0640…". The digits come from the bounds on
logarithms proved for Table 2. -/
theorem Corollary26.gamma_digits : 0.0640 < gammaOf 21 (1 / 9) ∧ gammaOf 21 (1 / 9) < 0.0641 := by
  have heq := gammaOf_eq_mul 21 (1 / 9)
  have hmem := gammaOf_21_one_mem
  exact ⟨by linarith [heq, hmem.1], by linarith [heq, hmem.2]⟩

/-- Proof of Corollary 26: "Hence the first term of (8) is O(m² N²/D^γ)". The common factor `N²` is
left out. -/
theorem Corollary26.first_term :
    Dominated (fun _ : ℕ => True)
      (fun m => ((21 * m : ℕ) : ℝ) * m *
        (rho (21 * m) m ^ switchOf (1 / 9) m / (1 - rho (21 * m) m)))
      fun m => (m : ℝ) ^ 2 * (D m : ℝ) ^ (-gammaOf 21 (1 / 9)) := by
  refine .of_le_const_mul (C := 42) (by norm_num) fun m _ => ?_
  obtain ⟨-, hlt, htwo⟩ := Corollary26.rho_lt m
  obtain ⟨hpow, heq⟩ := Corollary26.rho_pow_le m
  rw [heq] at hpow
  -- `ρ^t/(1-ρ) ≤ 2 D^{-γ}`
  have hdecay : rho (21 * m) m ^ switchOf (1 / 9) m / (1 - rho (21 * m) m)
      ≤ (D m : ℝ) ^ (-gammaOf 21 (1 / 9)) * 2 := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul hpow htwo.le (one_div_nonneg.2 (by linarith)) (by positivity)
  calc ((21 * m : ℕ) : ℝ) * m * (rho (21 * m) m ^ switchOf (1 / 9) m / (1 - rho (21 * m) m))
      ≤ ((21 * m : ℕ) : ℝ) * m * ((D m : ℝ) ^ (-gammaOf 21 (1 / 9)) * 2) := by
        gcongr
    _ = 42 * ((m : ℝ) ^ 2 * (D m : ℝ) ^ (-gammaOf 21 (1 / 9))) := by
        push_cast
        ring

/-! ### Queries -/

/-- `72^{m/9} (9/8)^m = D^q`: at `θ = 1/9` the number `x = (1-θ)/θ` is 8. -/
private lemma rpow_div_nine_eq (m : ℕ) :
    (72 : ℝ) ^ ((m : ℝ) / 9) * (9 / 8 : ℝ) ^ m = (D m : ℝ) ^ qOf (1 / 9) := by
  have h := rpow_mul_pow_eq_D_rpow_qOf (θ := 1 / 9) (by norm_num) (by norm_num) m
  rwa [show (9 * ((1 - 1 / 9) / (1 / 9)) : ℝ) = 72 by norm_num,
    show (1 + 1 / ((1 - 1 / 9) / (1 / 9)) : ℝ) = 9 / 8 by norm_num,
    show (1 / 9 : ℝ) * m = m / 9 by ring] at h

/-- Proof of Corollary 26, the display of the step "Queries": "∑_{d=0}^{t} binom(m, d) 9^d ≤ 72^t
∑_{d=0}^{m} binom(m, d) 8^{-d} = 72^t (9/8)^m < 72 · (72 · (9/8)^9)^{m/9} = 72 D^q", with
`t = ⌈m/9⌉`. -/
theorem Corollary26.sum_alpha_lt (m : ℕ) :
    ∑ d ∈ range (switchOf (1 / 9) m + 1), (alpha m d : ℝ) < 72 * (D m : ℝ) ^ qOf (1 / 9) := by
  set t : ℕ := switchOf (1 / 9) m
  have htm : t ≤ m := switchOf_le (by norm_num) m
  -- "t < m/9 + 1"
  have htlt : (t : ℝ) < (m : ℝ) / 9 + 1 := by
    have h : (t : ℝ) < 1 / 9 * (m : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  calc ∑ d ∈ range (t + 1), (alpha m d : ℝ)
      ≤ (9 * 8) ^ t * (1 + 1 / 8 : ℝ) ^ m := sum_alpha_le (by norm_num) (by norm_num) htm
    _ = 72 ^ t * (9 / 8 : ℝ) ^ m := by norm_num
    _ < 72 * (72 : ℝ) ^ ((m : ℝ) / 9) * (9 / 8 : ℝ) ^ m := by
        gcongr
        calc (72 : ℝ) ^ t = (72 : ℝ) ^ (t : ℝ) := (Real.rpow_natCast _ _).symm
          _ < (72 : ℝ) ^ ((m : ℝ) / 9 + 1) :=
              Real.rpow_lt_rpow_of_exponent_lt (by norm_num) htlt
          _ = 72 * (72 : ℝ) ^ ((m : ℝ) / 9) := by
              rw [Real.rpow_add (by norm_num), Real.rpow_one, mul_comm]
    _ = 72 * (D m : ℝ) ^ qOf (1 / 9) := by
        rw [mul_assoc, rpow_div_nine_eq]

/-- Proof of Corollary 26: "q := ln(72 · (9/8)^9)/(9 ln 4)". This is the `q` of Corollary 31 at
`θ = 1/9`; the statements of this file write it `qOf (1 / 9)`. -/
theorem Corollary26.q_eq : qOf (1 / 9) = Real.log (72 * (9 / 8) ^ 9) / (9 * Real.log 4) := by
  have hfour := log_four_pos.ne'
  have h72 : Real.log 72 = Real.log 8 + Real.log 9 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [qOf, entropy, show (1 : ℝ) - 1 / 9 = 8 / 9 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
    Real.log_one, Real.log_mul (by norm_num) (by positivity), Real.log_pow,
    Real.log_div (by norm_num) (by norm_num), h72]
  field_simp
  ring

/-- Proof of Corollary 26: "q := ln(72 · (9/8)^9)/(9 ln 4) = 0.4277…". The digits come from the
bounds on logarithms proved for Table 2. -/
theorem Corollary26.q_digits : 0.4277 < qOf (1 / 9) ∧ qOf (1 / 9) < 0.4278 :=
  ⟨lt_of_lt_of_le (by norm_num) qOf_ninth_mem.1, lt_of_le_of_lt qOf_ninth_mem.2 (by norm_num)⟩

/-- Proof of Corollary 26: "Hence a query takes O(L D^q) = O(m D^q) time." -/
theorem Corollary26.query_cost :
    Dominated (fun _ : ℕ => True) (fun m => costQuery (21 * m) m (switchOf (1 / 9) m))
      fun m => (m : ℝ) * (D m : ℝ) ^ qOf (1 / 9) := by
  refine .of_le_const_mul (C := 21 * 72) (by norm_num) fun m _ => ?_
  calc costQuery (21 * m) m (switchOf (1 / 9) m)
      ≤ ((21 * m : ℕ) : ℝ) * (72 * (D m : ℝ) ^ qOf (1 / 9)) :=
        mul_le_mul_of_nonneg_left (Corollary26.sum_alpha_lt m).le (Nat.cast_nonneg _)
    _ = 21 * 72 * ((m : ℝ) * (D m : ℝ) ^ qOf (1 / 9)) := by
        push_cast
        ring

/-! ### Encodings -/

/-- Proof of Corollary 26: "the standard bound [...] gives K = binom(21m, m) ≥ 1/(21m+1) ·
(21^21/20^20)^m". -/
theorem Corollary26.le_K {m : ℕ} (hm : 1 ≤ m) :
    ((21 : ℝ) ^ 21 / 20 ^ 20) ^ m / (21 * (m : ℝ) + 1) ≤ (K (21 * m) m : ℝ) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  -- the standard bound at `n = 21m`, `k = m`
  have hstd : ((21 : ℝ) * m) ^ (21 * m)
      ≤ (21 * (m : ℝ) + 1) * ((K (21 * m) m : ℝ) * (m : ℝ) ^ m * ((20 : ℝ) * m) ^ (20 * m)) := by
    have h := Nat.pow_self_le_mul_choose_mul_pow_mul_pow (n := 21 * m) (k := m) (by omega)
    rw [show 21 * m - m = 20 * m by omega] at h
    unfold K
    exact_mod_cast h
  -- the powers of `m` cancel: `m^{21m} = m^m m^{20m}`
  have hsplit : (m : ℝ) ^ (21 * m) = (m : ℝ) ^ m * (m : ℝ) ^ (20 * m) := by
    rw [← pow_add]
    congr 1
    omega
  rw [mul_pow, mul_pow, hsplit] at hstd
  have hcancel : (21 : ℝ) ^ (21 * m)
      ≤ (K (21 * m) m : ℝ) * ((20 : ℝ) ^ (20 * m) * (21 * (m : ℝ) + 1)) := by
    refine le_of_mul_le_mul_right (hstd.trans_eq ?_)
      (show 0 < (m : ℝ) ^ m * (m : ℝ) ^ (20 * m) by positivity)
    ring
  rwa [div_pow, ← pow_mul, ← pow_mul, div_div, div_le_iff₀ (by positivity)]

/-- The base `Λ` of the proof of Corollary 26: "Λ := 10^21 · (20/9)^{1/9} / ((21^21/20^20)^{1/2} ·
3^20)". -/
noncomputable def baseLambda : ℝ :=
  10 ^ 21 * (20 / 9 : ℝ) ^ (1 / 9 : ℝ) / (Real.sqrt (21 ^ 21 / 20 ^ 20) * 3 ^ 20)

/-- Proof of Corollary 26: "the left-hand side of (10) is at most √(21m+1) · Λ^m". -/
theorem Corollary26.lhs10_le {m : ℕ} (hm : 1 ≤ m) :
    lhs10 (21 * m) m (gammaOf 21 (1 / 9)) ≤ Real.sqrt (21 * (m : ℝ) + 1) * baseLambda ^ m := by
  -- "D^γ = (20/9)^{m/9}, 10^L = 10^{21m}, and N₀ = 3^{20m}"
  have hD : (D m : ℝ) ^ gammaOf 21 (1 / 9) = ((20 / 9 : ℝ) ^ (1 / 9 : ℝ)) ^ m := by
    have hfour := log_four_pos.ne'
    rw [Corollary26.gamma_eq, cast_D_rpow, ← Real.rpow_mul_natCast (by norm_num),
      Real.rpow_def_of_pos (by norm_num)]
    congr 1
    field_simp
  have hN0 : (N0 (21 * m) m : ℝ) = ((3 : ℝ) ^ 20) ^ m := by
    rw [N0, show 21 * m - m = 20 * m by omega, pow_mul]
    simp only [Nat.cast_pow, Nat.cast_ofNat]
  have hroot : 0 < Real.sqrt (21 * (m : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  have hs : 0 < Real.sqrt (21 ^ 21 / 20 ^ 20) := Real.sqrt_pos.2 (by positivity)
  -- the bound on `K`, under the square root
  have hK : Real.sqrt (21 ^ 21 / 20 ^ 20) ^ m / Real.sqrt (21 * (m : ℝ) + 1)
      ≤ Real.sqrt (K (21 * m) m) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [div_pow, ← pow_mul, mul_comm m 2, pow_mul, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]
    exact Corollary26.le_K hm
  rw [lhs10, sqrtKN0, hD, hN0, pow_mul]
  calc ((20 / 9 : ℝ) ^ (1 / 9 : ℝ)) ^ m * ((10 : ℝ) ^ 21) ^ m
        / (Real.sqrt (K (21 * m) m) * ((3 : ℝ) ^ 20) ^ m)
      ≤ ((20 / 9 : ℝ) ^ (1 / 9 : ℝ)) ^ m * ((10 : ℝ) ^ 21) ^ m
        / (Real.sqrt (21 ^ 21 / 20 ^ 20) ^ m / Real.sqrt (21 * (m : ℝ) + 1)
          * ((3 : ℝ) ^ 20) ^ m) := by
        gcongr
    _ = Real.sqrt (21 * (m : ℝ) + 1) * baseLambda ^ m := by
        rw [baseLambda, div_pow, mul_pow, mul_pow]
        field_simp

/-- Proof of Corollary 26: `Λ` "= 4.198… · 10^10". Eighteenth powers are compared: `Λ^18` is a
rational number. -/
theorem baseLambda_numeric : 4.198 * 10 ^ 10 < baseLambda ∧ baseLambda < 4.199 * 10 ^ 10 := by
  have hpow : baseLambda ^ 18
      = (10 ^ 21) ^ 18 * (20 / 9) ^ 2 / ((21 ^ 21 / 20 ^ 20) ^ 9 * (3 ^ 20) ^ 18) := by
    rw [baseLambda, div_pow, mul_pow, mul_pow, ← Real.rpow_mul_natCast (by norm_num),
      pow_mul (Real.sqrt _) 2 9, Real.sq_sqrt (by positivity)]
    norm_num
  exact ⟨lt_of_pow_lt_pow_left₀ 18 (by unfold baseLambda; positivity) (by rw [hpow]; norm_num),
    lt_of_pow_lt_pow_left₀ 18 (by norm_num) (by rw [hpow]; norm_num)⟩

/-- Proof of Corollary 26: "Its base 4^18 = 6.871… · 10^10". -/
theorem four_pow_eighteen_numeric :
    6.871 * 10 ^ 10 < (4 : ℝ) ^ 18 ∧ (4 : ℝ) ^ 18 < 6.872 * 10 ^ 10 := by
  constructor <;> norm_num

/-- Proof of Corollary 26: `4^18` "is larger than Λ by a factor of more than 1.63". -/
theorem baseLambda_mul_lt : 1.63 * baseLambda < 4 ^ 18 :=
  calc 1.63 * baseLambda < 1.63 * (4.199 * 10 ^ 10) :=
        mul_lt_mul_of_pos_left baseLambda_numeric.2 (by norm_num)
    _ < 6.871 * 10 ^ 10 := by norm_num
    _ < 4 ^ 18 := four_pow_eighteen_numeric.1

/-- Proof of Corollary 26: "1.63^m ≥ 4^18 √(21m+1), which is the case for all m ≥ 60". -/
theorem Corollary26.threshold {m : ℕ} (hm : 60 ≤ m) :
    (4 : ℝ) ^ 18 * Real.sqrt (21 * (m : ℝ) + 1) ≤ 1.63 ^ m := by
  -- the squares: `4^36 (21m + 1) ≤ 1.63^{2m}`, by induction from `m = 60`
  have hsq : (4 : ℝ) ^ 36 * (21 * (m : ℝ) + 1) ≤ (1.63 ^ m) ^ 2 := by
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      have hn' : (60 : ℝ) ≤ n := by exact_mod_cast hn
      rw [pow_succ (1.63 : ℝ), mul_pow]
      push_cast
      -- `1.63²` times the bound for `n`, and `21 (n + 1) + 1 ≤ 1.63² (21n + 1)`
      linarith [ih, hn']
  rw [← le_div_iff₀' (by positivity)]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rwa [div_pow, le_div_iff₀' (by positivity), ← pow_mul]

/-- Equation (10), `D^γ · 10^L / (√K N₀) ≤ N`, where it is printed, in the proof of Corollary 26.
There `D = 4^m`, "L := 21m", "γ := ln(20/9)/(9 ln 4)", "K = binom(21m, m)", "N₀ = 3^{20m}", and "the
assumption N ≥ D^18 now reads N ≥ 4^{18(m-1)}". The inequality "holds whenever
1.63^m ≥ 4^18 √(21m+1), which is the case for all m ≥ 60". -/
theorem eq_10_corollary_26 (m N : ℕ) (hm : 60 ≤ m) (hN : 4 ^ (18 * (m - 1)) ≤ N) :
    (D m : ℝ) ^ (Real.log (20 / 9) / (9 * Real.log 4)) * (10 : ℝ) ^ (21 * m)
        / (Real.sqrt (K (21 * m) m) * (N0 (21 * m) m : ℝ))
      ≤ (N : ℝ) := by
  have hΛ0 : 0 ≤ baseLambda := by linarith [baseLambda_numeric.1]
  have hΛ : baseLambda ≤ 4 ^ 18 / 1.63 := by
    rw [le_div_iff₀' (by norm_num)]
    exact baseLambda_mul_lt.le
  rw [← Corollary26.gamma_eq]
  calc lhs10 (21 * m) m (gammaOf 21 (1 / 9))
      ≤ Real.sqrt (21 * (m : ℝ) + 1) * baseLambda ^ m := Corollary26.lhs10_le (by omega)
    _ ≤ Real.sqrt (21 * (m : ℝ) + 1) * ((4 : ℝ) ^ 18 / 1.63) ^ m := by gcongr
    _ = (4 : ℝ) ^ 18 * Real.sqrt (21 * (m : ℝ) + 1) / 1.63 ^ m * (4 : ℝ) ^ (18 * (m - 1)) := by
        obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
        rw [Nat.add_sub_cancel, div_pow, ← pow_mul]
        field_simp
        ring
    _ ≤ 1 * (4 : ℝ) ^ (18 * (m - 1)) := by
        gcongr
        exact (div_le_one (by positivity)).2 (Corollary26.threshold hm)
    _ ≤ (N : ℝ) := by
        rw [one_mul]
        exact_mod_cast hN

/-! ### Conclusion -/

/-- The range of the step "Conclusion": "m ≥ 60", and "N ≥ 4^{18(m-1)}". -/
structure Sizes.Large26 (p : Sizes) : Prop where
  m_ge : 60 ≤ p.m
  N_ge : 4 ^ (18 * (p.m - 1)) ≤ p.N

/-- Inequality (10) holds in this range (`eq_10_corollary_26`). -/
theorem Sizes.Large26.lhs10_le {p : Sizes} (h : p.Large26) :
    lhs10 (21 * p.m) p.m (gammaOf 21 (1 / 9)) ≤ p.N := by
  rw [Corollary26.gamma_eq]
  exact eq_10_corollary_26 p.m p.N h.m_ge h.N_ge

/-- Proof of Corollary 26, "Conclusion": "For m ≥ 60, Theorem 30 thus applies": its hypothesis
`N ≥ √K N₀` holds. -/
theorem Corollary26.tile_fits {p : Sizes} (h : p.Large26) : sqrtKN0 (21 * p.m) p.m ≤ p.N :=
  Equation10.tile_fits (by omega) (by linarith [Corollary26.gamma_digits.1]) h.lhs10_le

/-- Proof of Corollary 26, "Conclusion": "The preprocessing takes O(m² N²/D^γ) time and space". -/
theorem Corollary26.preprocessing :
    Dominated Sizes.Large26 (fun p => cost8 (21 * p.m) p.m (switchOf (1 / 9) p.m) p.N)
      fun p => (p.m : ℝ) ^ 2 * (D p.m : ℝ) ^ (-gammaOf 21 (1 / 9)) * (p.N : ℝ) ^ 2 :=
  dominated_cost8_of_eq_10 (Lof := fun m => 21 * m) Corollary26.first_term (fun _ _ => trivial)
    (fun p hp => le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ (Nat.one_le_cast.2 (le_trans (by norm_num) hp.m_ge))))
    fun _ hp => hp.lhs10_le

/-- Proof of Corollary 26, "Conclusion": "Since m = O(log D) and the exponents γ - 0.063 and 0.437 -
q are positive, we have m² = O(D^{γ-0.063}) and m = O(D^{0.437-q})". In general, `m^e D^a = O(D^b)`
for `D = 4^m` and `a < b`. -/
theorem dominated_pow_mul_D_rpow {a b : ℝ} (hab : a < b) (e : ℕ) :
    Dominated (fun _ : ℕ => True) (fun m => (m : ℝ) ^ e * (D m : ℝ) ^ a)
      fun m => (D m : ℝ) ^ b := by
  refine ((dominated_rpow_mul_log_pow_rpow hab e).comp (fun m : ℕ => (D m : ℝ))
    fun m (_ : True) => one_le_cast_D m).mono_left fun m _ => ?_
  have hm := cast_le_log_cast_D m
  rw [mul_comm]
  gcongr

/-- Proof of Corollary 26, "Conclusion", with `D = 4^m`: "which gives the bounds O(N²/D^{0.063}) and
O(D^{0.437}) of the corollary". -/
theorem Corollary26.conclusion :
    Dominated Sizes.Large26 (fun p => cost8 (21 * p.m) p.m (switchOf (1 / 9) p.m) p.N)
        (fun p => (D p.m : ℝ) ^ (-0.063 : ℝ) * (p.N : ℝ) ^ 2) ∧
      Dominated (fun _ : ℕ => True) (fun m => costQuery (21 * m) m (switchOf (1 / 9) m))
        fun m => (D m : ℝ) ^ (0.437 : ℝ) := by
  -- "the exponents γ - 0.063 and 0.437 - q are positive"
  have hγ : -gammaOf 21 (1 / 9) < -0.063 := by linarith [Corollary26.gamma_digits.1]
  have hq : qOf (1 / 9) < 0.437 := by linarith [Corollary26.q_digits.2]
  exact ⟨Corollary26.preprocessing.trans
      (((dominated_pow_mul_D_rpow hγ 2).comp Sizes.m fun _ _ => trivial).mul_right
        fun _ _ => sq_nonneg _),
    Corollary26.query_cost.trans (by simpa only [pow_one] using dominated_pow_mul_D_rpow hq 1)⟩

/-- The instances of Corollary 26 from the threshold on: `N ≥ D^{18}` and `m = ⌈log_4 D⌉ ≥ 60`. -/
structure Sizes.Corollary26 (p : Sizes) : Prop where
  N_ge : p.D₀ ^ 18 ≤ p.N
  m_eq : p.m = ⌈Real.logb 4 (p.D₀ : ℝ)⌉₊
  m_ge : 60 ≤ p.m

/-- `D ≥ 2`, since `m = 0` for `D ≤ 1`. -/
theorem Sizes.Corollary26.setUp {p : Sizes} (h : p.Corollary26) : p.SetUp := by
  obtain ⟨-, hm, hm60⟩ := h
  refine ⟨?_, hm⟩
  by_contra hlt
  obtain h0 | h1 : p.D₀ = 0 ∨ p.D₀ = 1 := by omega
  · simp only [h0, Nat.cast_zero, Real.logb_zero, Nat.ceil_zero] at hm
    omega
  · simp only [h1, Nat.cast_one, Real.logb_one, Nat.ceil_zero] at hm
    omega

/-- After "Setting up", these instances are in the range of the step "Conclusion". -/
theorem Sizes.Corollary26.large {p : Sizes} (h : p.Corollary26) : p.Large26 :=
  ⟨h.m_ge, Corollary26.hypothesis h.setUp.gt h.N_ge⟩

/-- Corollary 26, the costs of Theorem 30 at "L := 21m and t := ⌈m/9⌉", in terms of the given `D`:
there is a constant `C` such that for all `N ≥ D^{18}` with `m = ⌈log_4 D⌉ ≥ 60` the hypothesis
`N ≥ √K N₀` of Theorem 30 holds, the expression (8) is at most `C N²/D^{0.063}`, and the query cost
is at most `C D^{0.437}`. -/
theorem Corollary26.costs :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ D₀ N m : ℕ, D₀ ^ 18 ≤ N → m = ⌈Real.logb 4 (D₀ : ℝ)⌉₊ → 60 ≤ m →
      sqrtKN0 (21 * m) m ≤ N ∧
      cost8 (21 * m) m (switchOf (1 / 9) m) N ≤ C * ((N : ℝ) ^ 2 / (D₀ : ℝ) ^ (0.063 : ℝ)) ∧
      costQuery (21 * m) m (switchOf (1 / 9) m) ≤ C * (D₀ : ℝ) ^ (0.437 : ℝ) := by
  -- the padding "changes D by a factor less than 4, which only affects the constants"
  have hpad : ∀ a : ℝ, Dominated Sizes.Corollary26 (fun p => (D p.m : ℝ) ^ a)
      fun p => (p.D₀ : ℝ) ^ a := fun a => by
    simpa only [pow_zero, mul_one] using (padded_le a 0).mono_dom fun _ hp => hp.setUp
  have hpre := ((Corollary26.conclusion.1.mono_dom fun _ hp => hp.large).trans
    ((hpad (-0.063)).mul_right fun _ _ => sq_nonneg _)).congr (fun _ _ => rfl)
      fun p _ => show (p.D₀ : ℝ) ^ (-0.063 : ℝ) * (p.N : ℝ) ^ 2
          = (p.N : ℝ) ^ 2 / (p.D₀ : ℝ) ^ (0.063 : ℝ) by
        rw [Real.rpow_neg (Nat.cast_nonneg _)]
        ring
  have hquery := (Corollary26.conclusion.2.comp Sizes.m fun _ _ => trivial).trans (hpad 0.437)
  obtain ⟨C, hC, hboth⟩ := hpre.exists_const_and hquery (fun _ _ => by positivity)
    fun _ _ => by positivity
  exact ⟨C, hC, fun D₀ N m hN hm hm60 =>
    have hp : Sizes.Corollary26 ⟨D₀, N, m⟩ := ⟨hN, hm, hm60⟩
    ⟨Corollary26.tile_fits hp.large, hboth _ hp⟩⟩

/-- Corollary 26: `|W| D^{0.437} + N²/D^{0.063}` "is O(N²/D^{0.063}) whenever |W| ≤ N²/√D"
(with constant 2).

NOTE.  The paper states no lower bound on `D`; `D ≥ 1` is assumed, as in `Items.Corollary_26`. -/
theorem corollary_26_W (N D₀ W : ℕ) (hD : 1 ≤ D₀)
    (hW : (W : ℝ) ≤ (N : ℝ) ^ 2 / Real.sqrt (D₀ : ℝ)) :
    (W : ℝ) * (D₀ : ℝ) ^ (0.437 : ℝ) + (N : ℝ) ^ 2 / (D₀ : ℝ) ^ (0.063 : ℝ)
      ≤ 2 * ((N : ℝ) ^ 2 / (D₀ : ℝ) ^ (0.063 : ℝ)) := by
  have hD0 : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast hD
  have hpowq : 0 < (D₀ : ℝ) ^ (0.437 : ℝ) := Real.rpow_pos_of_pos hD0 _
  have hpowγ : 0 < (D₀ : ℝ) ^ (0.063 : ℝ) := Real.rpow_pos_of_pos hD0 _
  have hsqrt : 0 < Real.sqrt (D₀ : ℝ) := Real.sqrt_pos.mpr hD0
  -- `D^{0.437} D^{0.063} = √D`.
  have hprod : (D₀ : ℝ) ^ (0.437 : ℝ) * (D₀ : ℝ) ^ (0.063 : ℝ) = Real.sqrt (D₀ : ℝ) := by
    rw [← Real.rpow_add hD0, Real.sqrt_eq_rpow]
    norm_num
  have hqueries : (W : ℝ) * (D₀ : ℝ) ^ (0.437 : ℝ) ≤ (N : ℝ) ^ 2 / (D₀ : ℝ) ^ (0.063 : ℝ) := by
    calc (W : ℝ) * (D₀ : ℝ) ^ (0.437 : ℝ)
        ≤ (N : ℝ) ^ 2 / Real.sqrt (D₀ : ℝ) * (D₀ : ℝ) ^ (0.437 : ℝ) := by gcongr
      _ = (N : ℝ) ^ 2 / (D₀ : ℝ) ^ (0.063 : ℝ) := by
          rw [← hprod]
          field_simp
  linarith

/-! ### The parameters `c = 21` and `θ = 1/9` of Corollary 31 and Table 2

The sentence before Corollary 26 says: "It is the entry c = 21, q = 0.43 of Table 2". The parameters
of the proof above are those of Corollary 31 at `c = 21`, `θ = 1/9`: this holds for `L`
(`levelsOf_21`), for `γ` and `q` (`Corollary26.gamma_eq` and `Corollary26.q_eq` above), and for `Λ`
(`baseLambda_eq_exp_lnΛ`). The condition `ε < R_c(γ)` holds at `ε = 1/18` (`Corollary26.Rc_digits`),
and `N ≥ D^18` gives the condition `D ≤ N^{0.056}` of the row `c = 21` of the table, which is
`table_2_c21` (`Corollary26.row_condition`). Nothing else rests on this section. -/

/-- "L := 21m" is the `L = ⌈cm⌉` of Corollary 31 at `c = 21`. -/
theorem levelsOf_21 (m : ℕ) : levelsOf 21 m = 21 * m := by
  unfold levelsOf
  rw [show (21 : ℝ) * (m : ℝ) = ((21 * m : ℕ) : ℝ) by push_cast; ring, Nat.ceil_natCast]

/-- Section 4.4: the `Λ` of (11), whose logarithm is `lnΛ c γ`, is "the general form of the base Λ
above". At `c = 21` and `θ = 1/9` it is the `Λ` of the proof of Corollary 26. -/
theorem baseLambda_eq_exp_lnΛ : baseLambda = Real.exp (lnΛ 21 (gammaOf 21 (1 / 9))) := by
  have hfour := log_four_pos.ne'
  -- `21 H(1/21) = ln(21^21/20^20)`
  have hH : 21 * entropy (1 / 21) = Real.log ((21 : ℝ) ^ 21 / 20 ^ 20) := by
    rw [entropy, show (1 : ℝ) - 1 / 21 = 20 / 21 by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_one]
    push_cast
    ring
  have hlog : Real.log baseLambda = 21 * Real.log 10 + 1 / 9 * Real.log (20 / 9)
      - (1 / 2 * Real.log ((21 : ℝ) ^ 21 / 20 ^ 20) + 20 * Real.log 3) := by
    rw [baseLambda, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_rpow (by norm_num), Real.log_sqrt (by positivity)]
    push_cast
    ring
  rw [← Real.exp_log (show 0 < baseLambda by unfold baseLambda; positivity), hlog, ← hH, lnΛ,
    Corollary26.gamma_eq]
  congr 1
  field_simp
  ring

/-- At `c = 21` and `θ = 1/9` the number `R_c(γ)` lies between 0.0566 and 0.0567, so the condition
`ε < R_c(γ)` of Corollary 31 holds at `ε = 1/18`. -/
theorem Corollary26.Rc_digits :
    0.0566 < Rc 21 (gammaOf 21 (1 / 9)) ∧ Rc 21 (gammaOf 21 (1 / 9)) < 0.0567 ∧
      1 / 18 < Rc 21 (gammaOf 21 (1 / 9)) := by
  obtain ⟨hγlo, hγhi⟩ := Corollary26.gamma_digits
  have hlow : 0.0566 < Rc 21 (gammaOf 21 (1 / 9)) :=
    (lt_Rc_of_lnΛ_zero_mem (Γ := 0.0641) lnΛ_21_zero_mem) _ (by linarith) hγhi.le
  have hupp : Rc 21 (gammaOf 21 (1 / 9)) < 0.0567 :=
    (Rc_lt_of_lnΛ_zero_mem (γlo := 0.0640) lnΛ_21_zero_mem) _ hγlo.le
  exact ⟨hlow, hupp, lt_trans (by norm_num) hlow⟩

/-- Table 2: "every entry of the row holds whenever D ≤ N^ε", and the row `c = 21` has `ε = 0.056`.
Under the hypothesis `N ≥ D^{18}` of Corollary 26 this condition holds: `D ≤ N^{1/18}`, and
`1/18 < 0.056`. -/
theorem Corollary26.row_condition (N D₀ : ℕ) (hD : 1 ≤ D₀) (hN : D₀ ^ 18 ≤ N) :
    (D₀ : ℝ) ≤ (N : ℝ) ^ (1 / 18 : ℝ) ∧ (D₀ : ℝ) ≤ (N : ℝ) ^ (0.056 : ℝ) := by
  have hD0 : (0 : ℝ) ≤ (D₀ : ℝ) := Nat.cast_nonneg _
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
    have : 1 ≤ N := (Nat.one_le_pow _ _ hD).trans hN
    exact_mod_cast this
  have hN' : (D₀ : ℝ) ^ 18 ≤ (N : ℝ) := by exact_mod_cast hN
  have h18 : (D₀ : ℝ) ≤ (N : ℝ) ^ (1 / 18 : ℝ) := by
    calc (D₀ : ℝ) = ((D₀ : ℝ) ^ 18) ^ (1 / 18 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hD0]
          norm_num
      _ ≤ (N : ℝ) ^ (1 / 18 : ℝ) := Real.rpow_le_rpow (by positivity) hN' (by norm_num)
  exact ⟨h18, h18.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num))⟩

end ThreeSumApsp

end
end

/-! ### merged from `Submission.ThreeSumApsp.Programs.Sec4.Corollary26.Regime` -/

section

/-!
# Corollary 26: the parameters 21, 1/9 and 60, and the regime N ≥ D^18

Corollary 26 is the case c = 21, θ = 1/9 of the programs with rational parameters, with the
threshold 60 (`ratParams26`): the preprocessing calls that of Theorem 30 with L = 21 m and t = ⌈m/9⌉
if m = ⌈log₄ D⌉ ≥ 60. On the inputs with N ≥ D^18, and for m ≥ 60, the hypotheses of Theorem 30 hold
at these L and t (`hyp30_26`), and its two cost expressions are O(N²/D^{0.063}) and O(D^{0.437})
(`costs26`); both come from `Corollary26.costs`. Then the bound N²/D^{0.063} (`preBound26`) and what
is used about it. `regime26` puts this in the form in which the statements about the programs with
rational parameters ask for it (`CostsWithin`).
-/

@[expose] public section

open ThreeSumApsp

namespace Light.Sec4

open ThreeSumApsp.Spec Finset

/-! ## The parameters -/

/-- The parameters of Corollary 26 in the program text: "L := 21m and t := ⌈m/9⌉", and the 60 of
"for all m ≥ 60". -/
def ratParams26 : RatParams where
  a := 21
  b := 1
  p := 1
  q := 9
  m₀ := 60
  hb := le_rfl
  hq := by norm_num
  hc := by norm_num
  hp := le_rfl
  hθ := by norm_num
  hm₀ := by norm_num

/-- L = 21 m. -/
theorem ratParams26_L (m : ℕ) : ratParams26.L m = 21 * m := by
  simp [RatParams.L, ratParams26]

/-- t = ⌈m/9⌉. -/
theorem ratParams26_t (m : ℕ) : ratParams26.t m = (m + 8) / 9 := by
  simp [RatParams.t, ratParams26]

/-- The 60 of "for all m ≥ 60": below it the program computes inner products. -/
theorem ratParams26_m₀ : ratParams26.m₀ = 60 := rfl

/-- The parameters of Theorem 30: L = 21 m. -/
def par26 (N D₀ : ℕ) : Sec2.Par := ⟨21 * logFour D₀, logFour D₀, N⟩
/-- t = ⌈m/9⌉. -/
def switch26 (D₀ : ℕ) : ℕ := (logFour D₀ + 8) / 9

/-- At the parameters of Corollary 26, Theorem 30 is used with L = 21 m. -/
theorem parOf_ratParams26 (N D₀ : ℕ) : parOf ratParams26 N D₀ = par26 N D₀ := by
  simp only [parOf, par26, ratParams26_L]

/-- At the parameters of Corollary 26, Theorem 30 is used with t = ⌈m/9⌉. -/
theorem switchOf31_ratParams26 (D₀ : ℕ) : switchOf31 ratParams26 D₀ = switch26 D₀ := by
  simp only [switchOf31, switch26, ratParams26_t]

/-- The ceiling ⌈m/9⌉ in natural numbers. -/
theorem switchOf_ninth (m : ℕ) : switchOf (1 / 9) m = (m + 8) / 9 := by
  have h := switchOf_div 1 m (q := 9) (by norm_num)
  norm_num at h
  exact h

/-! ## The two cost expressions -/

/-- The bound of the preprocessing of Corollary 26. -/
noncomputable def preBound26 (D₀ N : ℕ) : ℝ := (N : ℝ) ^ 2 / (D₀ : ℝ) ^ (0.063 : ℝ)

/-- **The costs of Theorem 30 at the parameters of Corollary 26**, for m ≥ 60. -/
theorem costs26 : ∃ C : ℝ, 0 ≤ C ∧
    ∀ D₀ N : ℕ, D₀ ^ 18 ≤ N → 60 ≤ logFour D₀ → Hyp30 (par26 N D₀) (switch26 D₀) ∧
      cost8 (21 * logFour D₀) (logFour D₀) (switch26 D₀) N ≤ C * preBound26 D₀ N ∧
      costQuery (21 * logFour D₀) (logFour D₀) (switch26 D₀) ≤ C * (D₀ : ℝ) ^ (0.437 : ℝ) := by
  obtain ⟨C, hC, h⟩ := Corollary26.costs
  refine ⟨C, hC, fun D₀ N hN hm => ?_⟩
  obtain ⟨hN0, hcost8, hquery⟩ := h D₀ N (logFour D₀) hN (ceil_logb_four D₀).symm hm
  rw [switchOf_ninth] at hcost8 hquery
  refine ⟨⟨le_trans (by norm_num) hm, ?_, ?_, hN0⟩, hcost8, hquery⟩
  · change 10 * logFour D₀ ≤ 21 * logFour D₀
    omega
  · change (logFour D₀ + 8) / 9 ≤ logFour D₀
    omega

/-- Proof of Corollary 26: "For m ≥ 60, Theorem 30 thus applies". -/
theorem hyp30_26 {N D₀ : ℕ} (hN : D₀ ^ 18 ≤ N) (hm : 60 ≤ logFour D₀) :
    Hyp30 (par26 N D₀) (switch26 D₀) := by
  obtain ⟨_, -, hcosts⟩ := costs26
  exact (hcosts D₀ N hN hm).1

/-! ## The overheads -/

/-- `N D₀ ≤ N²/D₀^{0.063}`, because `D₀^{1.063} ≤ D₀^{18} ≤ N`. -/
theorem N_mul_D_le_preBound26 {D₀ N : ℕ} (hD : 1 ≤ D₀) (hN : D₀ ^ 18 ≤ N) :
    (N : ℝ) * (D₀ : ℝ) ≤ preBound26 D₀ N := by
  have hD1 : (1 : ℝ) ≤ (D₀ : ℝ) := by exact_mod_cast hD
  have hD0 : (0 : ℝ) < (D₀ : ℝ) := by linarith
  have hle : (D₀ : ℝ) * (D₀ : ℝ) ^ (0.063 : ℝ) ≤ (N : ℝ) :=
    calc (D₀ : ℝ) * (D₀ : ℝ) ^ (0.063 : ℝ) = (D₀ : ℝ) ^ (1.063 : ℝ) := by
          rw [show (1.063 : ℝ) = 1 + 0.063 by norm_num, Real.rpow_add hD0, Real.rpow_one]
      _ ≤ (D₀ : ℝ) ^ ((18 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
      _ ≤ (N : ℝ) := by
          rw [Real.rpow_natCast]
          exact_mod_cast hN
  rw [preBound26, le_div_iff₀ (by positivity), mul_assoc, sq]
  gcongr

/-- N ≥ 1, because N ≥ D^18. -/
theorem one_le_of_pow_eighteen_le {D₀ N : ℕ} (hD : 1 ≤ D₀) (hN : D₀ ^ 18 ≤ N) : 1 ≤ N :=
    le_trans (Nat.one_le_pow _ _ hD) hN

/-- N ≥ D, because N ≥ D^18. -/
theorem le_of_pow_eighteen_le {D₀ N : ℕ} (hD : 1 ≤ D₀) (hN : D₀ ^ 18 ≤ N) : D₀ ≤ N := by
  refine le_trans ?_ hN
  calc D₀ = D₀ ^ 1 := (pow_one _).symm
    _ ≤ D₀ ^ 18 := Nat.pow_le_pow_right hD (by norm_num)

/-- The bound of the preprocessing is at least 1. -/
theorem one_le_preBound26 {D₀ N : ℕ} (hD : 1 ≤ D₀) (hN : D₀ ^ 18 ≤ N) : 1 ≤ preBound26 D₀ N := by
  refine le_trans ?_ (N_mul_D_le_preBound26 hD hN)
  have : 1 ≤ N * D₀ := Nat.mul_pos (one_le_of_pow_eighteen_le hD hN) hD
  exact_mod_cast this

/-! ## The regime -/

/-- **The regime N ≥ D^18.** There is a constant with which, on these inputs, the two bounds of
Corollary 26 dominate the two costs of Theorem 30 at L = 21 m and t = ⌈m/9⌉ for m ≥ 60. -/
theorem regime26 : ∃ C : ℝ, 0 ≤ C ∧ ∀ N D₀ : ℕ, 1 ≤ D₀ → D₀ ^ 18 ≤ N →
    CostsWithin ratParams26 C N D₀ (preBound26 D₀ N) ((D₀ : ℝ) ^ (0.437 : ℝ)) := by
  obtain ⟨C, hC, hcost⟩ := costs26
  refine ⟨C, hC, fun N D₀ hD hN => ⟨one_le_of_pow_eighteen_le hD hN, hD,
    le_of_pow_eighteen_le hD hN, one_le_preBound26 hD hN,
    Real.one_le_rpow (by exact_mod_cast hD) (by norm_num), fun hm => ?_⟩⟩
  rw [parOf_ratParams26, switchOf31_ratParams26, ratParams26_L]
  exact hcost D₀ N hN hm

end Light.Sec4

end
end

/-! ### merged from `Submission.ThreeSumApsp.Programs.Sec4.Corollary26.AllInstances` -/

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

/-! ### merged from `Submission.ThreeSumApsp.Programs.Sec4.Corollary26.Program` -/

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

/-! ### merged from `Submission.ThreeSumApsp.Programs.Sec4.Corollary26.Claim` -/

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

/-! ### merged from `Submission.ThreeSumApsp.RunningTimes.FromClaims.Bounds` -/

section

/-!
# From a realized running time to a program with the paper's bound

A claim gives a running time `T` with `T ≤ C X`, where `X` is the bound that the paper prints, and
`RealizedWithin` gives a program that takes `c T + c` steps.  This file puts the two together.

* Bounds in several parameters, valid on a domain on which `X ≥ 1`: `exists_solves`, and
  `exists_solves_nonneg` with `exists_solves_pair` for two programs with one slope and one constant.
* Bounds `O(n^a (log n)^e)` in one size, valid for all large `n`: `solvedAt_of_realized`, and for
  every exponent `κ` of the magnitude `solvedInTime_of_claim` and `solvedInPolylogTime_of_claim`.
* An instance with numbers bounded by `n^κ` is also one with numbers bounded by `n^κ'`, `κ ≤ κ'`
  (`solvedInTimeAt_mono`), so that a bound for all `κ ≥ 1` is a bound for all `κ`
  (`solvedInTime_of_one_le`).
-/

public section

namespace ThreeSumApsp.FromClaims

open ThreeSumApsp.WordRam
open EndStatement (Instr)

/-! ## Bounds on a domain -/

/-- `c T + c ≤ (c |C| + c) X` if `T ≤ C X`, `X ≥ 1` and `c ≥ 0`. -/
private theorem mul_add_le_of_le_mul {c C T X : ℝ} (hc : 0 ≤ c) (hT : T ≤ C * X) (hX : 1 ≤ X) :
    c * T + c ≤ (c * |C| + c) * X := by
  have hCX : C * X ≤ |C| * X := mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)
  have hcT : c * T ≤ c * (|C| * X) := mul_le_mul_of_nonneg_left (hT.trans hCX) hc
  have hcX : c ≤ c * X := le_mul_of_one_le_right hc hX
  linarith

/-- The bound `U = N^c` on the numbers, as a real number. -/
theorem cast_pow_eq (N c : ℕ) : ((N ^ c : ℕ) : ℝ) = (N : ℝ) ^ ((c : ℕ) : ℝ) := by
  rw [Real.rpow_natCast]
  push_cast
  rfl

/-- If the running time `T` is realized, and `T ≤ C X` and `X ≥ 1` on the instances in `dom'`, whose
numbers are bounded by the `κ`-th power of the size, then a program solves them in `O(X)` steps. -/
theorem exists_solves_nonneg {prob : Problem} {size bound : prob.Inst → ℕ}
    {dom dom' : prob.Inst → Prop} {T X : prob.Inst → ℝ} (hR : RealizedWithin prob size bound dom T)
    (κ : ℕ) {C : ℝ} (hdom : ∀ x, dom' x → dom x ∧ 1 ≤ size x ∧ bound x = size x ^ κ)
    (hT : ∀ x, dom' x → T x ≤ C * X x) (hX : ∀ x, dom' x → 1 ≤ X x) :
    ∃ (P : List Instr) (b : ℕ) (K : ℝ), 0 ≤ K ∧ Solves prob P b dom' fun x => K * X x := by
  obtain ⟨P, b, c, hc, hS⟩ := hR κ
  exact ⟨P, b, c * |C| + c, by positivity,
    hS.mono le_rfl hdom fun x hx => mul_add_le_of_le_mul hc (hT x hx) (hX x hx)⟩

/-- `exists_solves_nonneg` without the sign of the constant: the form of the items with one program.
-/
theorem exists_solves {prob : Problem} {size bound : prob.Inst → ℕ} {dom dom' : prob.Inst → Prop}
    {T X : prob.Inst → ℝ} (hR : RealizedWithin prob size bound dom T) (κ : ℕ) {C : ℝ}
    (hdom : ∀ x, dom' x → dom x ∧ 1 ≤ size x ∧ bound x = size x ^ κ)
    (hT : ∀ x, dom' x → T x ≤ C * X x) (hX : ∀ x, dom' x → 1 ≤ X x) :
    ∃ (P : List Instr) (b : ℕ) (K : ℝ), Solves prob P b dom' fun x => K * X x := by
  obtain ⟨P, b, K, -, hS⟩ := exists_solves_nonneg hR κ hdom hT hX
  exact ⟨P, b, K, hS⟩

/-- Two programs, each with its slope and its constant, have one slope and one constant in common.
-/
theorem exists_solves_pair {prob₁ prob₂ : Problem} {dom₁ : prob₁.Inst → Prop}
    {dom₂ : prob₂.Inst → Prop} {X₁ : prob₁.Inst → ℝ} {X₂ : prob₂.Inst → ℝ}
    (h₁ : ∃ (P : List Instr) (b : ℕ) (K : ℝ), 0 ≤ K ∧ Solves prob₁ P b dom₁ fun x => K * X₁ x)
    (h₂ : ∃ (P : List Instr) (b : ℕ) (K : ℝ), 0 ≤ K ∧ Solves prob₂ P b dom₂ fun x => K * X₂ x)
    (hX₁ : ∀ x, dom₁ x → 1 ≤ X₁ x) (hX₂ : ∀ x, dom₂ x → 1 ≤ X₂ x) :
    ∃ (P₁ P₂ : List Instr) (b : ℕ) (K : ℝ),
      Solves prob₁ P₁ b dom₁ (fun x => K * X₁ x) ∧ Solves prob₂ P₂ b dom₂ (fun x => K * X₂ x) := by
  obtain ⟨P₁, b₁, K₁, hK₁, hS₁⟩ := h₁
  obtain ⟨P₂, b₂, K₂, hK₂, hS₂⟩ := h₂
  refine ⟨P₁, P₂, max b₁ b₂, K₁ + K₂, hS₁.mono (le_max_left _ _) (fun _ hx => hx) fun x hx => ?_,
    hS₂.mono (le_max_right _ _) (fun _ hx => hx) fun x hx => ?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) (zero_le_one.trans (hX₁ x hx))
  · exact mul_le_mul_of_nonneg_right (by linarith) (zero_le_one.trans (hX₂ x hx))

/-! ## Bounds in one size, for all large sizes -/

/-- From a realized running time with a bound for all large sizes to a program with that bound. -/
theorem solvedAt_of_realized {Q : EndStatement.Problem} (T : ℕ → ℝ → ℝ) (κ : ℕ)
    (hR : Realized Q T) {C a : ℝ} {e : ℕ}
    (hev : ∀ᶠ n : ℕ in Filter.atTop,
      T n ((n : ℝ) ^ ((κ : ℕ) : ℝ)) ≤ C * ((n : ℝ) ^ a * Real.log n ^ e)) :
    SolvedInTimeAt Q κ a e := by
  obtain ⟨P, b, c, hc, hS⟩ := hR κ
  have hg : ∀ n : ℕ, 0 ≤ (n : ℝ) ^ a * Real.log n ^ e := fun n =>
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (Real.log_natCast_nonneg _) _)
  -- a bound for all large `n` gives a bound for all `n`
  obtain ⟨C', hC', hb⟩ := Dominated.of_eventually_add_one hev hg
  refine solvedInTimeAt_iff.2 ⟨P, b, c * C' + c, hS.mono le_rfl (fun x hx => hx) fun x hx => ?_⟩
  have hU : ((x.U : ℕ) : ℝ) = (x.n : ℝ) ^ ((κ : ℕ) : ℝ) := by
    rw [hx]
    exact cast_pow_eq _ _
  change c * max (T x.n ((x.U : ℕ) : ℝ)) 0 + c ≤ _
  rw [hU]
  -- `c max(T, 0) + c ≤ c C' (X + 1) + c ≤ (c C' + c) (X + 1)`, where `X = n^a (log n)^e ≥ 0`
  have hcT : c * max (T x.n ((x.n : ℝ) ^ ((κ : ℕ) : ℝ))) 0 ≤
      c * (C' * ((x.n : ℝ) ^ a * Real.log x.n ^ e + 1)) :=
    mul_le_mul_of_nonneg_left (max_le (hb x.n trivial) (mul_nonneg hC' (by linarith [hg x.n]))) hc
  linarith [mul_nonneg hc (hg x.n)]

/-- A claim "solved in `O(n^a)` time on numbers of absolute value at most `n^κ`, for every `κ`", in
a reading `S` of "is solved in time T" that is realized, gives programs. -/
theorem solvedInTime_of_claim {S : (ℕ → ℝ → ℝ) → Prop} {Q : EndStatement.Problem}
    (hR : ∀ T, S T → Realized Q T) {a : ℝ} (h : Claim.SolvedAlongPow S UpperBigOPow a) :
    SolvedInTime Q a 0 := by
  intro κ
  obtain ⟨T, hT, C, hb⟩ := h κ (Nat.cast_nonneg κ)
  exact solvedAt_of_realized T κ (hR T hT) (C := C)
    (by simpa only [pow_zero, mul_one] using hb)

/-- A claim "solved in `O(n^a (log n)^{O(1)})` time on numbers of absolute value at most `n^κ`, for
every `κ`", in a reading `S` of "is solved in time T" that is realized, gives programs. -/
theorem solvedInPolylogTime_of_claim {S : (ℕ → ℝ → ℝ) → Prop} {Q : EndStatement.Problem}
    (hR : ∀ T, S T → Realized Q T) {a : ℝ} (h : Claim.SolvedAlongPow S UpperPowPolylog a) :
    SolvedInPolylogTime Q a := by
  intro κ
  obtain ⟨T, hT, C, e, hb⟩ := h κ (Nat.cast_nonneg κ)
  exact ⟨e, solvedAt_of_realized T κ (hR T hT) hb⟩

/-- The bound `U` is not in the memory: a program for numbers within `n^κ'` serves numbers within
`n^κ`, for `κ ≤ κ'`.  (At size 0, where `0^0 > 0^1`, the input is empty.) -/
theorem solvedInTimeAt_mono {Q : EndStatement.Problem} (hempty : ∀ x : Q.Instance 0, Q.input x = [])
    {κ κ' : ℕ} (hκ : κ ≤ κ') {a : ℝ} {e : ℕ} (h : SolvedInTimeAt Q κ' a e) :
    SolvedInTimeAt Q κ a e := by
  obtain ⟨P, b, C, hS⟩ := h
  refine ⟨P, b, C, fun n x hx W hW => hS n x (fun a ha => ?_) W hW⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [hempty x] at ha
    cases ha
  · exact (hx a ha).trans (Nat.pow_le_pow_right hn hκ)

/-- Some claims of the paper are about `κ ≥ 1`; the items are about all `κ`. -/
theorem solvedInTime_of_one_le {Q : EndStatement.Problem}
    (hempty : ∀ x : Q.Instance 0, Q.input x = []) {a : ℝ} {e : ℕ}
    (h : ∀ κ : ℕ, 1 ≤ κ → SolvedInTimeAt Q κ a e) : SolvedInTime Q a e := by
  intro κ
  rcases Nat.eq_zero_or_pos κ with rfl | hκ
  · exact solvedInTimeAt_mono hempty (Nat.zero_le 1) (h 1 le_rfl)
  · exact h κ hκ

end ThreeSumApsp.FromClaims

end
end

/-! ### merged from `Submission.ThreeSumApsp.Lang.TopProcedure` -/

section

/-!
# From a solver of a task to a program for the layout of the end statement

A solver gets its size, the bound on the numbers and its addresses as arguments.  A problem of the
end statement has a fixed layout: cell 0 holds the size n, then comes the input, then the output;
the bound U = n^κ is not in the memory.  For every κ one more procedure, `topBody`, is appended to
the program of the solver.  It reads n.  At size 0 it answers at once.  Otherwise it forms U = n^κ
by κ multiplications and n², computes the addresses, calls the solver, and returns the result of
the solver (for a decision problem) or 1.

`Wrap` collects what has to be said about a problem and a task for this to work.  `Wrap.body_ends`
and `Wrap.body_ends_zero` follow the procedure through its text, `Wrap.small` bounds the word size,
the memory and the depth that the run needs by a polynomial in n, and `Wrap.realized` is the
conclusion: if the task is solved in time T, then the problem is solved on the word RAM within a
constant times T.
-/

@[expose] public section

namespace Light

open ThreeSumApsp ThreeSumApsp.WordRam

variable {lim : Limits} {P : Program} {d : ℕ}

/-- Local 2 is multiplied κ times by local 1. -/
def powStmt : ℕ → Stmt
  | 0 => .skip
  | κ + 1 => powStmt κ ;; .set 2 (v 2 *' v 1)

/-- The outermost procedure.  Local 1 is n, the content of cell 0.  At size 0 the result is 0 for a
decision problem and 1 for a problem with an output.  Otherwise local 2 is U = n^κ, local 3 is n²,
and the arguments of the solver are expressions in these three; for a problem with an output the
result of the solver is replaced by 1. -/
def topBody (κ p : ℕ) (args : List Expr) (dec : Bool) : Stmt :=
  .set 1 (M (k 0)) ;;
  Stmt.iteNe (v 1) (k 0)
    (.set 2 (k 1) ;;
    powStmt κ ;;
    .set 3 (v 1 *' v 1) ;;
    .call p args 0 ;;
    (if dec then .skip else .set 0 (k 1)))
    (.set 0 (k (if dec then 0 else 1)))

/-- The loop that is written out κ times turns U = 1 into U = n^κ. -/
theorem pow_spec {n : ℕ} (hn : 1 ≤ n) (a : ℤ) (μ : ℕ → ℤ) : ∀ κ : ℕ, ((n ^ κ : ℕ) : ℤ) ≤ lim.word →
    Ends lim P d (powStmt κ) ⟨frame [a, n, 1], μ⟩ (4 * κ) (· = ⟨frame [a, n, ((n ^ κ : ℕ) : ℤ)], μ⟩)
  | 0, _ => Ends.skip (by simp)
  | κ + 1, hw => by
    have hle : ((n ^ κ : ℕ) : ℤ) ≤ ((n ^ (κ + 1) : ℕ) : ℤ) := by
      exact_mod_cast Nat.pow_le_pow_right hn (by omega)
    have hval : ((n ^ κ : ℕ) : ℤ) * n = ((n ^ (κ + 1) : ℕ) : ℤ) := by
      push_cast
      ring
    unfold powStmt
    refine Ends.next (4 * κ) ((pow_spec hn a μ κ (hle.trans hw)).mono le_rfl ?_)
    rintro _ rfl
    -- U := U * n
    refine Ends.setTo ((n ^ (κ + 1) : ℕ) : ℤ) rfl ⟨?_, ?_⟩
    · light_norm
      change |((n ^ κ : ℕ) : ℤ) * n| ≤ lim.word
      rw [hval, abs_of_nonneg (Int.natCast_nonneg _)]
      exact hw
    · exact hval

/-- The arguments n, U and four addresses 1, 1 + n², 1 + 2n², 1 + c n² are safe. -/
theorem safe_fourAddresses {c : ℕ} (hc : c ≤ 4) {n : ℕ} {lim : Limits} {σ : State}
    (h3 : σ.loc 3 = ((n * n : ℕ) : ℤ)) (hw : ((8 * (n * n + 1) : ℕ) : ℤ) ≤ lim.word) :
    ∀ e ∈ [v 1, v 2, k 1, k 1 +' v 3, k 1 +' k 2 *' v 3, k 1 +' k c *' v 3], e.Safe lim σ := by
  have hnn : (0 : ℤ) ≤ (n : ℤ) * n := by positivity
  have hcn : (c : ℤ) * ((n : ℤ) * n) ≤ 4 * ((n : ℤ) * n) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hnn
  have hcn0 : (0 : ℤ) ≤ (c : ℤ) * ((n : ℤ) * n) := by positivity
  have hc' : (c : ℤ) ≤ 4 := by exact_mod_cast hc
  push_cast at hw h3
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  simp only [Expr.Safe, Expr.val, Op.eval, h3, true_and, Nat.cast_ofNat, Nat.cast_one]
  refine ⟨by omega, ⟨by omega, abs_le.2 ⟨by omega, by omega⟩⟩,
    ⟨by omega, ⟨by omega, abs_le.2 ⟨by omega, by omega⟩⟩, abs_le.2 ⟨by omega, by omega⟩⟩,
    by omega, ⟨by omega, abs_le.2 ⟨by omega, by omega⟩⟩, abs_le.2 ⟨by omega, by omega⟩⟩

/-- The verdict that belongs to the result of a decision procedure. -/
theorem verdictOf_flag (p : Prop) : verdictOf true (ThreeSumApsp.flag p) = true ↔ p := by
  by_cases h : p
  · rw [ThreeSumApsp.flag_of h]
    simp [verdictOf, h]
  · rw [ThreeSumApsp.flag_of_not h]
    simp [verdictOf, h]

/-! ## The problems of `EndStatement` -/

section OfEnd

variable {Q : EndStatement.Problem} (x : Bounded Q)

/-- Cell 0 holds the size. -/
theorem ofEnd_cell0 (loc : ℕ → ℤ) : (M (k 0)).val ⟨loc, memOf ((ofEnd Q).input x)⟩ = x.n := by
  simp [memOf]

/-- All cells of the input are within the size and the bound. -/
theorem ofEnd_input_le : ∀ a ∈ (ofEnd Q).input x, |a| ≤ ((x.n + x.U + 1 : ℕ) : ℤ) := by
  intro a ha
  rcases List.mem_cons.1 ha with rfl | ha
  · rw [abs_of_nonneg (by positivity)]
    push_cast
    omega
  · have := Bounded.abs_le ha
    push_cast
    omega

/-- Cell 0 may be read. -/
theorem safe_cell0 {lim : Limits} {σ : State} (h0 : 0 ≤ lim.word) (h1 : 1 ≤ lim.space) :
    (M (k 0)).Safe lim σ := by
  light_norm
  exact ⟨h0, le_rfl, by omega⟩

end OfEnd

/-! ## Polynomials in the size -/

/-- A polynomial in `n` and `U = n^κ` is a polynomial in `n`. -/
private theorem polyBound_pow_le (s k κ n : ℕ) {r : ℕ} (hr : (κ + 1) * k ≤ r) :
    polyBound s k [n, n ^ κ] ≤ 2 ^ (s + k) * (n + 1) ^ r := by
  have hpos : 1 ≤ n + 1 := by omega
  have hU : n ^ κ + 1 ≤ 2 * (n + 1) ^ κ := by
    have h1 : n ^ κ ≤ (n + 1) ^ κ := Nat.pow_le_pow_left (by omega) κ
    have h2 : 1 ≤ (n + 1) ^ κ := Nat.one_le_pow _ _ hpos
    omega
  unfold polyBound
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  calc 2 ^ s * ((n + 1) * (n ^ κ + 1)) ^ k
      ≤ 2 ^ s * ((n + 1) * (2 * (n + 1) ^ κ)) ^ k :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hU) k)
    _ = 2 ^ (s + k) * (n + 1) ^ ((κ + 1) * k) := by
        rw [show (n + 1) * (2 * (n + 1) ^ κ) = 2 * (n + 1) ^ (κ + 1) by ring, mul_pow, ← pow_mul,
          pow_add]
        ring
    _ ≤ 2 ^ (s + k) * (n + 1) ^ r := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hpos hr)

/-- What connects a problem in the layout of the end statement with a task. -/
structure Wrap (Q : EndStatement.Problem) (task : Task) (dec : Bool) where
  /-- The input and the output take at most cst (n² + 1) cells. -/
  cst : ℕ := 8
  cst_pos : 1 ≤ cst := by omega
  /-- The arguments of the solver, the free pointer last, as expressions in the locals 1 (n), 2 (U)
  and 3 (n²). -/
  args : List Expr
  /-- The instance of the task. -/
  inst : Bounded Q → task.Inst
  /-- The free pointer: the first cell after the output. -/
  fr : Bounded Q → ℕ
  size_eq : ∀ x : Bounded Q, task.size (inst x) = x.n
  bound_eq : ∀ x : Bounded Q, task.bound (inst x) = x.U
  fr_pos : ∀ x : Bounded Q, 1 ≤ fr x
  fr_le : ∀ x : Bounded Q, fr x ≤ cst * (x.n * x.n + 1)
  /-- The expressions have the values that the solver expects. -/
  vals : ∀ (x : Bounded Q) (σ : State), σ.loc 1 = x.n → σ.loc 2 = x.U →
    σ.loc 3 = ((x.n * x.n : ℕ) : ℤ) → args.map (·.val σ) = task.args (inst x) ++ [(fr x : ℤ)]
  /-- They may be evaluated as soon as the addresses of the input and the output fit in a word. -/
  safe : ∀ (x : Bounded Q) (lim : Limits) (σ : State), σ.loc 1 = x.n → σ.loc 2 = x.U →
    σ.loc 3 = ((x.n * x.n : ℕ) : ℤ) → ((cst * (x.n * x.n + 1) : ℕ) : ℤ) ≤ lim.word →
    ∀ e ∈ args, e.Safe lim σ
  /-- At size 0 it is right to reject, for a decision problem, and to accept, whatever the output
  cells hold, for a problem with an output. -/
  zero : ∀ x : Bounded Q, x.n = 0 → ∀ out, (ofEnd Q).IsAnswer x (!dec) out
  /-- The input meets the precondition of the task. -/
  pre : ∀ x : Bounded Q, 1 ≤ x.n → 1 ≤ x.U →
    task.Pre (inst x) (memOf ((ofEnd Q).input x)) (fr x)
  /-- What the task promises is a right answer. -/
  post : ∀ (x : Bounded Q) r μ', 1 ≤ x.n →
    task.Post (inst x) (memOf ((ofEnd Q).input x)) (fr x) r μ' →
    (ofEnd Q).IsAnswer x (verdictOf dec (if dec then r else 1)) fun i =>
      μ' (((ofEnd Q).input x).length + i)

namespace Wrap

variable {Q : EndStatement.Problem} {task : Task} {dec : Bool}

/-- The steps of the outermost procedure, beside those of the solver. -/
def bodySteps (w : Wrap Q task dec) (κ : ℕ) : ℕ := 4 * κ + (w.args.map Expr.cost).sum + 20

/-- The steps of the outermost procedure and of its call, beside those of the solver. -/
def extra (w : Wrap Q task dec) (κ : ℕ) : ℕ := w.bodySteps κ + 4

/-- The limits of the run on an instance. -/
def limits (w : Wrap Q task dec) (need : ℕ → ℕ → Need) (x : Bounded Q) : Limits :=
  { word := ((need x.n x.U).word + (w.fr x + (need x.n x.U).cells) + w.cst * (x.n * x.n + 1) +
      x.U + x.n + 1 : ℕ)
    space := w.fr x + (need x.n x.U).cells
    depth := (need x.n x.U).depth + 2 }

/-- What the run asks of the limits. -/
structure Room (w : Wrap Q task dec) (need : ℕ → ℕ → Need) (x : Bounded Q) (lim : Limits) :
    Prop where
  /-- The addresses of the input and the output fit in a word. -/
  cells : ((w.cst * (x.n * x.n + 1) : ℕ) : ℤ) ≤ lim.word
  /-- The bound on the numbers, and 1, fit in a word. -/
  bound : ((x.U + 1 : ℕ) : ℤ) ≤ lim.word
  space : 1 ≤ lim.space
  depth : 2 ≤ lim.depth
  /-- The solver, called at depth 2 with the free pointer behind the output, has what it needs. -/
  solver : (need x.n x.U).Ok lim (w.fr x) 2

/-- The limits of the run leave that room. -/
theorem room (w : Wrap Q task dec) (need : ℕ → ℕ → Need) (x : Bounded Q) :
    w.Room need x (w.limits need x) := by
  have hfr := w.fr_pos x
  refine ⟨?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩⟩ <;> simp only [limits] <;> omega

/-- The final state holds a right answer to the instance. -/
abbrev Answered (x : Bounded Q) (dec : Bool) (σ : State) : Prop :=
  (ofEnd Q).IsAnswer x (verdictOf dec (σ.loc 0)) fun i => σ.mem (((ofEnd Q).input x).length + i)

/-- The run of the outermost procedure on an instance of size at least 1. -/
theorem body_ends (w : Wrap Q task dec) {P : Program} {p : ℕ} {Tn : ℕ → ℕ → ℕ} {need : ℕ → ℕ → Need}
    (hsol : Solves task P p Tn need) (κ : ℕ) (x : Bounded Q) (hn : 1 ≤ x.n) (hU : x.U = x.n ^ κ)
    {lim : Limits} (hroom : w.Room need x lim) :
    Ends lim (P ++ [topBody κ p w.args dec]) 1 (topBody κ p w.args dec)
      ⟨frame [0, 0], memOf ((ofEnd Q).input x)⟩ (Tn x.n x.U + w.bodySteps κ) (Answered x dec) := by
  have hbound := hroom.bound
  have hcells := hroom.cells
  have hdepth := hroom.depth
  have hcst : x.n * x.n + 1 ≤ w.cst * (x.n * x.n + 1) := Nat.le_mul_of_pos_left _ w.cst_pos
  have hsquare : ((x.n * x.n : ℕ) : ℤ) ≤ lim.word := le_trans (Nat.cast_le.2 (by omega)) hcells
  have hU1 : 1 ≤ x.U := hU ▸ Nat.one_le_pow _ _ hn
  push_cast at hbound hsquare
  unfold topBody bodySteps
  -- n := mem[0]
  refine Ends.setToThen (x.n : ℤ) ?_ ⟨safe_cell0 (by omega) hroom.space, ofEnd_cell0 x _⟩
  -- if n ≠ 0
  refine Ends.iteLast (fun h => absurd h (by simp; omega)) (fun _ => ?_)
  -- U := 1
  light_set 1
  -- U := U * n, κ times
  refine Ends.next (4 * κ) ((pow_spec hn 0 _ κ (by rw [← hU]; omega)).mono le_rfl ?_)
  rintro _ rfl
  rw [← hU]
  -- local 3 := n * n
  light_set (x.n * x.n : ℕ)
  -- result := solver(…)
  refine Ends.callToThen (hsol.meets _ (w.inst x) (w.fr x) (w.pre x hn hU1)
    (by rw [w.size_eq, w.bound_eq]; exact hroom.solver)) ?_
    ⟨w.safe x lim _ rfl rfl rfl hcells, w.vals x _ rfl rfl rfl⟩ (by omega)
    (by rw [w.size_eq, w.bound_eq]; light_time)
  intro r μ' hpost
  rw [w.size_eq, w.bound_eq]
  have hanswer := w.post x r μ' hn hpost
  -- for a problem with an output: result := 1
  cases dec
  · exact Ends.set (by light_norm; omega) (by light_time) (by simpa [Answered] using hanswer)
  · exact Ends.skip (by simpa [Answered] using hanswer)

/-- The run of the outermost procedure on an instance of size 0. -/
theorem body_ends_zero (w : Wrap Q task dec) (P : Program) (p κ : ℕ) (x : Bounded Q) (hn : x.n = 0)
    {need : ℕ → ℕ → Need} {lim : Limits} (hroom : w.Room need x lim) :
    Ends lim (P ++ [topBody κ p w.args dec]) 1 (topBody κ p w.args dec)
      ⟨frame [0, 0], memOf ((ofEnd Q).input x)⟩ 9 (Answered x dec) := by
  have hbound := hroom.bound
  push_cast at hbound
  unfold topBody
  -- n := mem[0]
  refine Ends.setToThen (x.n : ℤ) ?_ ⟨safe_cell0 (by omega) hroom.space, ofEnd_cell0 x _⟩
  -- if n ≠ 0 … else result := 0 or 1
  refine Ends.iteLast (fun _ => ?_) (fun h => absurd (by simp [hn]) h)
  have hanswer := w.zero x hn
  cases dec <;>
    exact Ends.set (by simp; omega) (by light_time) (by simpa [Answered, verdictOf] using hanswer _)

/-- The outermost call, from the run of its procedure. -/
theorem ends_of_body (w : Wrap Q task dec) {P : Program} {p κ T : ℕ} (x : Bounded Q)
    {need : ℕ → ℕ → Need}
    (h : Ends (w.limits need x) (P ++ [topBody κ p w.args dec]) 1 (topBody κ p w.args dec)
      ⟨frame [0, 0], memOf ((ofEnd Q).input x)⟩ T (Answered x dec)) :
    Ends (w.limits need x) (P ++ [topBody κ p w.args dec]) 0 (mainStmt P.length)
      ⟨frame [0, 0, 0], memOf ((ofEnd Q).input x)⟩ (T + 4) (Answered x dec) :=
  Ends.call T (by simp) (by simp) (by simp only [limits]; omega)
    (h.mono le_rfl fun _ hσ => by simpa [Answered] using hσ) (by light_time)

/-- The limits are polynomial in the size. -/
theorem small (w : Wrap Q task dec) {need : ℕ → ℕ → Need} (hpoly : PolyNeed need) (κ : ℕ) :
    ∃ s k : ℕ, ∀ x : Bounded Q, x.U = x.n ^ κ → Small s k [x.n] (w.limits need x) := by
  obtain ⟨s, k, hpoly⟩ := hpoly
  obtain ⟨r, hr⟩ : ∃ r, r = (κ + 1) * k + κ + 2 := ⟨_, rfl⟩
  refine ⟨s + k + 5 + Nat.size w.cst, r, fun x hU => ?_⟩
  obtain ⟨hword, hcells, hdepth⟩ := hpoly x.n x.U
  have hpos : 1 ≤ x.n + 1 := by omega
  have hneed := polyBound_pow_le s k κ x.n (r := r) (by omega)
  have hsquare : x.n * x.n + 1 ≤ (x.n + 1) ^ r :=
    (by nlinarith : x.n * x.n + 1 ≤ (x.n + 1) ^ 2).trans (Nat.pow_le_pow_right hpos (by omega))
  have hbound : x.n ^ κ ≤ (x.n + 1) ^ r :=
    (Nat.pow_le_pow_left (by omega) κ).trans (Nat.pow_le_pow_right hpos (by omega))
  have hsize : x.n + 1 ≤ (x.n + 1) ^ r := Nat.le_self_pow (by omega) _
  have hfr := w.fr_le x
  rw [← hU] at hneed hbound
  -- `X` bounds the parts that do not come from the solver, `Z ≥ X` those that do
  have hXZ : (x.n + 1) ^ r ≤ 2 ^ (s + k) * (x.n + 1) ^ r := Nat.le_mul_of_pos_left _ (by positivity)
  have hgoal : polyBound (s + k + 5 + Nat.size w.cst) r [x.n] =
      32 * (2 ^ Nat.size w.cst * (2 ^ (s + k) * (x.n + 1) ^ r)) := by
    unfold polyBound
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [pow_add 2 (s + k + 5) (Nat.size w.cst), pow_add 2 (s + k) 5]
    ring
  generalize 2 ^ (s + k) * (x.n + 1) ^ r = Z at *
  generalize (x.n + 1) ^ r = X at *
  -- `Y ≥ Z` takes in the constant of the layout
  have hcst : w.cst * (x.n * x.n + 1) ≤ 2 ^ Nat.size w.cst * Z :=
    Nat.mul_le_mul (Nat.lt_size_self w.cst).le (hsquare.trans hXZ)
  have hZY : Z ≤ 2 ^ Nat.size w.cst * Z := Nat.le_mul_of_pos_left _ Nat.one_le_two_pow
  generalize 2 ^ Nat.size w.cst * Z = Y at *
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [limits, hgoal] <;> omega

/-- The compiled program is run within these limits: what the interface to the machine asks for. -/
theorem topSolves (w : Wrap Q task dec) {T : ℕ → ℝ → ℝ} {P : Program} {p : ℕ} {Tn : ℕ → ℕ → ℕ}
    {need : ℕ → ℕ → Need} (hpoly : PolyNeed need) (hsol : Solves task P p Tn need)
    (hT : ∀ (n U : ℕ) (u : ℝ), 1 ≤ n → 1 ≤ U → (U : ℝ) ≤ u → (Tn n U : ℝ) ≤ T n u) (κ : ℕ) :
    ∃ s k : ℕ, ProgramSolves (ofEnd Q) (P ++ [topBody κ p w.args dec]) P.length dec s k
      (fun x => x.U = x.n ^ κ) fun x => max (T x.n x.U) 0 + w.extra κ := by
  obtain ⟨s, k, hsmall⟩ := w.small hpoly κ
  refine ⟨s, k, fun x hU => ?_⟩
  have hinput : ∀ a ∈ (ofEnd Q).input x, |a| ≤ (w.limits need x).word := fun a ha =>
    (ofEnd_input_le x a ha).trans (by simp only [limits]; omega)
  rcases Nat.eq_zero_or_pos x.n with hn | hn
  · obtain ⟨σ', c, hrun, hc, hanswer⟩ :=
      w.ends_of_body x (w.body_ends_zero P p κ x hn (w.room need x))
    have hc' : (c : ℝ) ≤ w.extra κ := by exact_mod_cast hc.trans (by unfold extra bodySteps; omega)
    exact ⟨w.limits need x, σ', c, hrun, by linarith [le_max_right (T x.n x.U) 0], hinput,
      hsmall x hU, hanswer⟩
  · obtain ⟨σ', c, hrun, hc, hanswer⟩ :=
      w.ends_of_body x (w.body_ends hsol κ x hn hU (w.room need x))
    have hc' : (c : ℝ) ≤ (Tn x.n x.U : ℝ) + w.extra κ := by
      exact_mod_cast hc.trans (by unfold extra; omega)
    have hTn := hT x.n x.U x.U hn (hU ▸ Nat.one_le_pow _ _ hn) le_rfl
    exact ⟨w.limits need x, σ', c, hrun, by linarith [le_max_left (T x.n x.U) 0], hinput,
      hsmall x hU, hanswer⟩

/-- **If the task is solved in time T, the problem is solved on the word RAM within a constant times
T.** -/
theorem realized (w : Wrap Q task dec) {T : ℕ → ℝ → ℝ} (h : SolvedIn task T) : Realized Q T := by
  obtain ⟨P, p, Tn, need, hpoly, hsol, hT⟩ := h
  intro κ
  obtain ⟨s, k, htop⟩ := w.topSolves hpoly hsol hT κ
  refine ⟨_, _, (timeConst (P ++ [topBody κ p w.args dec]) dec : ℝ) * (w.extra κ + 1),
    by positivity,
    (solves_of_programSolves htop (r := 1) fun x => by simp).mono le_rfl (fun _ hx => hx)
      fun x _ => ?_⟩
  -- `K (T + E) + K ≤ K (E + 1) T + K (E + 1)` for `K, E, T ≥ 0`
  have hT0 : (0 : ℝ) ≤ max (T x.n x.U) 0 := le_max_right _ _
  have hK : (0 : ℝ) ≤ (timeConst (P ++ [topBody κ p w.args dec]) dec : ℝ) := by positivity
  have hE : (0 : ℝ) ≤ (w.extra κ : ℝ) := by positivity
  nlinarith [mul_nonneg (mul_nonneg hK hE) hT0]

end Wrap

end Light

end
end

/-! ### merged from `Submission.ThreeSumApsp.RunningTimes.Sec3.Theorem19.Layout` -/

section

/-!
# Exact Triangle: from a solver of the task to a program for the layout of the end statement

Exact Triangle (Theorem 19).  `realized_exactTriangle`: if the task `etTask` is solved in
time T, then `EndStatement.ExactTriangle` is solved on the word RAM within a constant times T.

The input is n in cell 0 and the three matrices of weights from the cells 1, 1 + n² and 1 + 2n²; the
free pointer is 1 + 3n² (`triangleInst`).  The task speaks of the instance that is read from the
three lists, which is the instance itself (`triOf_rowMajor`).  So the input meets the task's
precondition (`pre_exactTriangle`), and the result of a solver is the right verdict
(`post_exactTriangle`).
-/

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.WordRam ThreeSumApsp.Spec

/-- The instance that is read from the three lists is the instance. -/
theorem triOf_rowMajor {n : ℕ} (T : TriangleInstance ℤ n) :
    triOf n (rowMajor T.wAB) (rowMajor T.wBC) (rowMajor T.wAC) = T := by
  cases T with
  | mk wAB wBC wAC =>
    unfold triOf
    congr 1 <;> funext i j <;> exact getD_rowMajor _ i j

/-- The input: the size and the three matrices, row by row. -/
theorem input_exactTriangle (x : Bounded EndStatement.ExactTriangle) :
    (ofEnd EndStatement.ExactTriangle).input x =
      (x.n : ℤ) :: (rowMajor x.x.1 ++ rowMajor x.x.2.1 ++ rowMajor x.x.2.2) := by
  simp only [EndStatement.ExactTriangle, rowByRow_eq]

/-- The entries of the three matrices are within the bound. -/
theorem abs_le_of_mem_exactTriangle (x : Bounded EndStatement.ExactTriangle) {a : ℤ}
    (ha : a ∈ rowMajor x.x.1 ++ rowMajor x.x.2.1 ++ rowMajor x.x.2.2) : |a| ≤ (x.U : ℤ) :=
  Bounded.abs_le (by simpa only [EndStatement.ExactTriangle, rowByRow_eq] using ha)

/-- The instance of the task: where the three matrices stand. -/
def triangleInst (x : Bounded EndStatement.ExactTriangle) : etTask.Inst :=
  ⟨x.n, x.U, 1, 1 + x.n * x.n, 1 + 2 * (x.n * x.n), rowMajor x.x.1, rowMajor x.x.2.1,
    rowMajor x.x.2.2⟩

/-- The input of the end statement meets the precondition of the task. -/
theorem pre_exactTriangle (x : Bounded EndStatement.ExactTriangle) (hn : 1 ≤ x.n) (hU : 1 ≤ x.U) :
    etTask.Pre (triangleInst x) (memOf ((ofEnd EndStatement.ExactTriangle).input x))
      (1 + 3 * (x.n * x.n)) := by
  have hAB : (rowMajor x.x.1).length = x.n * x.n := length_rowMajor _
  have hBC : (rowMajor x.x.2.1).length = x.n * x.n := length_rowMajor _
  rw [input_exactTriangle]
  exact triPre_of_arrays (base := 1) hn hU
    { len := hAB
      seg := by
        have := seg_first (x.n : ℤ) (rowMajor x.x.1) (rowMajor x.x.2.1 ++ rowMajor x.x.2.2)
        rwa [← List.append_assoc] at this
      bound := fun a (ha : a ∈ rowMajor x.x.1) => abs_le_of_mem_exactTriangle x (by simp [ha]) }
    { len := hBC
      seg := by
        have := seg_memOf ((x.n : ℤ) :: rowMajor x.x.1) (rowMajor x.x.2.1) (rowMajor x.x.2.2)
        rwa [List.length_cons, hAB, Nat.add_comm] at this
      bound := fun a (ha : a ∈ rowMajor x.x.2.1) => abs_le_of_mem_exactTriangle x (by simp [ha]) }
    { len := length_rowMajor _
      seg := by
        have := seg_second (x.n : ℤ) (rowMajor x.x.1 ++ rowMajor x.x.2.1) (rowMajor x.x.2.2)
        rwa [List.length_append, hAB, hBC, ← Nat.two_mul] at this
      bound := fun a (ha : a ∈ rowMajor x.x.2.2) => abs_le_of_mem_exactTriangle x (by simp [ha]) }

/-- The result of a solver of the task is the right verdict of the end statement's Exact
Triangle. -/
theorem post_exactTriangle (x : Bounded EndStatement.ExactTriangle) (r : ℤ) (μ' : ℕ → ℤ)
    (h : etTask.Post (triangleInst x) (memOf ((ofEnd EndStatement.ExactTriangle).input x))
      (1 + 3 * (x.n * x.n)) r μ') :
    (ofEnd EndStatement.ExactTriangle).IsAnswer x (verdictOf true r) fun i =>
      μ' (((ofEnd EndStatement.ExactTriangle).input x).length + i) := by
  obtain ⟨rfl, -⟩ := h
  exact ⟨(verdictOf_flag _).trans (iff_of_eq (congrArg TriangleInstance.HasZeroTriangle
    (triOf_rowMajor ⟨x.x.1, x.x.2.1, x.x.2.2⟩))), trivial⟩

/-- What connects Exact Triangle in the layout of the end statement with the task. -/
noncomputable def wrapTriangle : Wrap EndStatement.ExactTriangle etTask true where
  args := [v 1, v 2, k 1, k 1 +' v 3, k 1 +' k 2 *' v 3, k 1 +' k 3 *' v 3]
  inst := triangleInst
  fr x := 1 + 3 * (x.n * x.n)
  size_eq _ := rfl
  bound_eq _ := rfl
  fr_pos x := by omega
  fr_le x := by omega
  vals x σ hn hU hnn := by simp [etTask, triangleInst, hn, hU, hnn]
  safe x lim σ _ _ hnn hw := safe_fourAddresses (by omega) hnn hw
  zero x hn _ := ⟨⟨fun h => absurd h (by simp), fun ⟨a, _⟩ => absurd a.isLt (by omega)⟩, trivial⟩
  pre := pre_exactTriangle
  post x r μ' _ h := post_exactTriangle x r μ' h

/-- **Exact Triangle**: if the task is solved in time T, then Exact Triangle is solved on the word
RAM within a constant times T. -/
theorem realized_exactTriangle (T : ℕ → ℝ → ℝ) (h : SolvedIn etTask T) :
    Realized EndStatement.ExactTriangle T :=
  wrapTriangle.realized h

end Light.Sec3

end
end

/-! ### merged from `Submission.ThreeSumApsp.RunningTimes.Sec3.Theorem22.ApspLayout` -/

section

/-!
# APSP: from a solver of the task to a program for the layout of the end statement

APSP (Theorem 22).  `realized_apsp`: if the task `apTask` is solved in time T, then
`EndStatement.APSP` is solved on the word RAM within a constant times T.

The input is n in cell 0, the adjacency matrix from cell 1 and the weights from cell 1 + n².  The
answer goes to the 2n² cells from 1 + 2n², and the free pointer is 1 + 4n² (`apspInst`).  The task
speaks of the graph with weights in `WithTop ℤ` that is read from the two lists, which is the graph
of the instance (`graphOf_apsp`).  So the input meets the task's precondition (`pre_apsp`), and what
a solver leaves in the output cells is what `EndStatement.APSP` asks for (`post_apsp`).
-/

@[expose] public section

open ThreeSumApsp

namespace Light.Sec3

open ThreeSumApsp.WordRam ThreeSumApsp.Spec

/-- The adjacency matrix of an instance, as it is written into the memory. -/
def apspAdj (x : Bounded EndStatement.APSP) : List ℤ :=
  rowMajor fun i j => if (x.x.1 i j).isSome then 1 else 0

/-- The weights of an instance, as they are written into the memory. -/
def apspWeights (x : Bounded EndStatement.APSP) : List ℤ := rowMajor fun i j => (x.x.1 i j).getD 0

/-- The input: the size and the two matrices, row by row. -/
theorem input_apsp (x : Bounded EndStatement.APSP) :
    (ofEnd EndStatement.APSP).input x = (x.n : ℤ) :: (apspAdj x ++ apspWeights x) := by
  simp only [EndStatement.APSP, rowByRow_eq, apspAdj, apspWeights]

/-- The graph that is read from the two lists is the graph of the instance. -/
theorem graphOf_apsp (x : Bounded EndStatement.APSP) :
    graphOf x.n (apspAdj x) (apspWeights x) = fun i j => toTop (x.x.1 i j) := by
  funext i j
  unfold graphOf apspAdj apspWeights
  rw [getD_rowMajor _ i j, getD_rowMajor _ i j]
  cases x.x.1 i j <;> simp [toTop]

/-- The weights are within the bound. -/
theorem abs_le_of_mem_apspWeights (x : Bounded EndStatement.APSP) {a : ℤ} (ha : a ∈ apspWeights x) :
    |a| ≤ (x.U : ℤ) :=
  Bounded.abs_le (by
    simpa only [EndStatement.APSP, rowByRow_eq, apspAdj, apspWeights] using
      List.mem_append_right (apspAdj x) ha)

/-- The instance of the task: where the two matrices and the answer stand. -/
def apspInst (x : Bounded EndStatement.APSP) : GraphInst :=
  ⟨x.n, x.U, 1, 1 + x.n * x.n, 1 + 2 * (x.n * x.n), apspAdj x, apspWeights x⟩

/-- The input of the end statement meets the precondition of the task. -/
theorem pre_apsp (x : Bounded EndStatement.APSP) (hn : 1 ≤ x.n) (hU : 1 ≤ x.U) :
    apTask.Pre (apspInst x) (memOf ((ofEnd EndStatement.APSP).input x)) (1 + 4 * (x.n * x.n)) := by
  have hA : (apspAdj x).length = x.n * x.n := length_rowMajor _
  rw [input_apsp]
  exact
  { n_pos := hn
    U_pos := hU
    lenADJ := hA
    lenW := length_rowMajor _
    segADJ := seg_first _ _ _
    segW := by
      have := seg_second (x.n : ℤ) (apspAdj x) (apspWeights x)
      rwa [hA] at this
    zeroOne := by
      intro a ha
      obtain ⟨i, j, rfl⟩ := mem_rowMajor ha
      split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
    leW := fun a ha => abs_le_of_mem_apspWeights x ha
    belowADJ := by simp only [apspInst]; omega
    belowW := by simp only [apspInst]; omega
    belowOut := by simp only [apspInst]; omega
    apartADJ := Or.inl (by simp only [apspInst]; omega)
    apartW := Or.inl (by simp only [apspInst]; omega)
    noNegativeCycle :=
      (congrArg NoNegativeCycle (graphOf_apsp x)).mpr (noNegativeCycle_toTop x.x.2) }

/-- What the task leaves in the output cells is a right answer of the end statement's APSP. -/
theorem post_apsp (x : Bounded EndStatement.APSP) (r : ℤ) (μ' : ℕ → ℤ)
    (h : apTask.Post (apspInst x) (memOf ((ofEnd EndStatement.APSP).input x))
      (1 + 4 * (x.n * x.n)) r μ') :
    (ofEnd EndStatement.APSP).IsAnswer x (verdictOf false 1) fun i =>
      μ' (((ofEnd EndStatement.APSP).input x).length + i) := by
  obtain ⟨⟨dist, hdist, hcells⟩, -⟩ := h
  have hdist' : IsDistanceMatrix (fun i j => toTop (x.x.1 i j)) dist :=
    (congrArg (fun w => IsDistanceMatrix w dist) (graphOf_apsp x)).mp hdist
  have hlen : ((ofEnd EndStatement.APSP).input x).length = 1 + 2 * (x.n * x.n) := by
    have hA : (apspAdj x).length = x.n * x.n := length_rowMajor _
    have hB : (apspWeights x).length = x.n * x.n := length_rowMajor _
    rw [input_apsp, List.length_cons, List.length_append, hA, hB]
    omega
  refine ⟨by simp [verdictOf, EndStatement.APSP], output_apsp x.x _ fun i j => ?_⟩
  rw [hlen]
  exact reachable_or_not hdist' (hcells i j).1 (hcells i j).2

/-- What connects APSP in the layout of the end statement with the task.  The program always
accepts: the answer is in the output cells. -/
def wrapApsp : Wrap EndStatement.APSP apTask false where
  args := [v 1, v 2, k 1, k 1 +' v 3, k 1 +' k 2 *' v 3, k 1 +' k 4 *' v 3]
  inst := apspInst
  fr x := 1 + 4 * (x.n * x.n)
  size_eq _ := rfl
  bound_eq _ := rfl
  fr_pos x := by omega
  fr_le x := by omega
  vals x σ hn hU hnn := by simp [apTask, apspInst, hn, hU, hnn]
  safe x lim σ _ _ hnn hw := safe_fourAddresses (by omega) hnn hw
  zero x hn _ := ⟨⟨fun _ => trivial, fun _ => rfl⟩, fun i => absurd i.isLt (by omega)⟩
  pre := pre_apsp
  post x r μ' _ h := post_apsp x r μ' h

/-- **APSP**: if the task is solved in time T, then APSP is solved on the word RAM within a constant
times T. -/
theorem realized_apsp (T : ℕ → ℝ → ℝ) (h : SolvedIn apTask T) :
    Realized EndStatement.APSP T :=
  wrapApsp.realized h

end Light.Sec3

end
end

/-! ### merged from `Submission.ThreeSumApsp.RunningTimes.Sec3.Theorem22.ThreeSumLayout` -/

section

/-!
# 3SUM: from a solver of the task to a program for the layout of the end statement

3SUM (Theorem 22).  `realized_threeSum`: if the task `s3Task` is solved in time T, then
`EndStatement.ThreeSum` is solved on the word RAM within a constant times T.

The input is n in cell 0 and the n numbers in the cells 1, …, n; the free pointer is n + 1
(`threeSumInst`).  The task speaks of the vector that is read from the list of the numbers, which is
the vector of the instance (`vecOf_ofFn`).  So the input meets the task's precondition
(`pre_threeSum`), and the result of a solver is the right verdict (`post_threeSum`).
-/

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.WordRam ThreeSumApsp.Spec

/-- The numbers of a list made from a function are the values of the function. -/
theorem vecOf_ofFn {n : ℕ} (x : Fin n → ℤ) : vecOf n (List.ofFn x) = x := by
  funext i
  simp [vecOf, List.getD_eq_getElem?_getD]

/-- The instance of the task: the numbers stand from cell 1 on. -/
def threeSumInst (x : Bounded EndStatement.ThreeSum) : s3Task.Inst := ⟨x.n, x.U, 1, List.ofFn x.x⟩

/-- The input of the end statement meets the precondition of the task. -/
theorem pre_threeSum (x : Bounded EndStatement.ThreeSum) (hn : 1 ≤ x.n) (hU : 1 ≤ x.U) :
    s3Task.Pre (threeSumInst x) (memOf ((ofEnd EndStatement.ThreeSum).input x)) (x.n + 1) where
  N_pos := hn
  U_pos := hU
  len := List.length_ofFn (f := x.x)
  seg := by
    simpa [EndStatement.ThreeSum, threeSumInst] using seg_memOf [(x.n : ℤ)] (List.ofFn x.x) []
  le := fun _ ha => Bounded.abs_le ha
  below := (Nat.add_comm 1 x.n).le

/-- The result of a solver of the task is the right verdict of the end statement's 3SUM. -/
theorem post_threeSum (x : Bounded EndStatement.ThreeSum) (r : ℤ) (μ' : ℕ → ℤ)
    (h : s3Task.Post (threeSumInst x) (memOf ((ofEnd EndStatement.ThreeSum).input x)) (x.n + 1) r
      μ') :
    (ofEnd EndStatement.ThreeSum).IsAnswer x (verdictOf true r) fun i =>
      μ' (((ofEnd EndStatement.ThreeSum).input x).length + i) := by
  obtain ⟨rfl, -⟩ := h
  exact ⟨(verdictOf_flag _).trans (iff_of_eq (congrArg ThreeSum (vecOf_ofFn x.x))), trivial⟩

/-- What connects 3SUM in the layout of the end statement with the task. -/
noncomputable def wrap3Sum : Wrap EndStatement.ThreeSum s3Task true where
  args := [v 1, v 2, k 1, v 1 +' k 1]
  inst := threeSumInst
  fr x := x.n + 1
  size_eq _ := rfl
  bound_eq _ := rfl
  fr_pos x := by omega
  fr_le x := by
    have := Nat.le_mul_self x.n
    omega
  vals x σ hn hU _ := by simp [s3Task, threeSumInst, hn, hU]
  safe x lim σ hn _ _ hw := by
    have hnn : (x.n : ℤ) ≤ (x.n : ℤ) * x.n := by exact_mod_cast Nat.le_mul_self x.n
    push_cast at hw
    simp [hn, abs_le]
    omega
  zero x hn _ := ⟨⟨fun h => absurd h (by simp), fun ⟨i, _⟩ => absurd i.isLt (by omega)⟩, trivial⟩
  pre := pre_threeSum
  post x r μ' _ h := post_threeSum x r μ' h

/-- **3SUM**: if the task is solved in time T, then 3SUM is solved on the word RAM within a constant
times T. -/
theorem realized_threeSum (T : ℕ → ℝ → ℝ) (h : SolvedIn s3Task T) :
    Realized EndStatement.ThreeSum T :=
  wrap3Sum.realized h

end Light.Sec3

end
end

-- ported by pkg/scripts/port.py

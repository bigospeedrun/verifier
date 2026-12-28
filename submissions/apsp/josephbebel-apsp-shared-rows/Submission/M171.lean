module

public import Submission.M10
public import Submission.M109
public import Submission.M117
public import Submission.M119
public import Submission.M129
public import Submission.M13
public import Submission.M137
public import Submission.M165
public import Submission.M166
public import Submission.M167
public import Submission.M18
public meta import Submission.M3
public import Submission.M32
public import Submission.M35
public meta import Submission.M8
set_option autoImplicit true
set_option maxHeartbeats 800000


/-
* Math   `sr2lcp_good`: a phase map g with `2^w·phaseObj ≤ phaseTableSum` for the weighted edges
         `sr2lcpEdges` gives Sr2lcPhaseGood at 2·|cls.dedup|·(w+1). Needs `hwt`
         (wκ·CandK ≤ Dmax, and when CandK > 0: 0 < wκ and Dmax ≤ 2·wκ·CandK).
* Inner  `sr2lcpPE_ends`: one-edge RAM procedure `sr2lcpPEBody` (adds the edge's table to BUF).
* Bridge `sr2lcp_esum_eq`: the procedure's table equals `wt · sr2lcpCost x δ`.
* Greedy `sr2lcpG_ends`: class loop `sr2lcpGBody iPE` writes PH[c] = greedyPhase edges c, from
         the `Sr2lcpBuckets` (HEAD/NXT lists) and `Sr2lcpEA` (6-word edge records).
* Spec   `sr2lcp_pe_spec`: `sr2lcpPEBody` meets `Sr2lcpPESpec` for the frame edges
         (frz = `sr2lcpFrz`, qlo/qhi/HBr/wt = sr2lcpQlo/Qhi/HBr/WtE).
* Fill   `sr2lcpFill_meets` (fill a block with a constant), `sr2lcpRed_meets` (RED tables via
         srDivModTabBody).
* Key    `sr2lcpKey_meets`, `sr2lcpKeyOf` (pop + np·ofDigits B sig), `sr2lcp_keyOf_inj`, `_lt`.
* Wt     `sr2lcpWt_meets`: D = 2^L (L = clog₂ max KT) and W[k] = 2^(L − clog₂ KT[k]).
* Acc    `sr2lcpAcc_meets`: KT[k] += Σ cand over the edges whose class has key k.

Remaining, in order:
1. Rec pass (new file): for each edge p, write EA[6p..] = (ca, cb, qlo, qhi, HBr, wt), where
   ca = PCL[v·nP + a], cb = PCL[v'·nP + POOL[j]], qlo/qhi = LOFF[v'·numJ + j (+1)],
   HBr = HB + (v·numJ + j)(w+1)·Q, and wt = W[key(cls[τ])] if τ < |cls| else 0. Then insert p
   into the bucket of m = max(ca, cb): NXT[p] := HEAD[m]; HEAD[m] := p (HEAD prefilled with −1
   by the Fill procedure). This proves Sr2lcpEA and Sr2lcpBuckets with
   bk c = ((range E).filter (max a b = c)).reverse.
2. Main file: prove `sr2lcmC_phase_done : type_of% @sr2lcmC_phase`.
   * Program: main, G, PE, Fill, Red, DivMod, Key, Acc, Wt, Rec.
   * Compute w from Q by doubling. Read nCls = M(OUT+9), PCL = M(OUT+10), E = M EDG.
     Take B = Smax + 2 and NK = np·B^nb.
   * Layout: PH = BASE, BUF = PH+nCls, RED = BUF+Q, EA = RED+3(w+1)Q, HEAD = EA+6E,
     NXT = HEAD+nCls, KT = NXT+E, W = KT+NK, QUOT = W+NK.
   * Calls in order: Fill KT 0; Acc; Wt; Fill HEAD −1; Rec; Red (only if E > 0, so its
     (w+1)·Q cost is paid for by the work term); G.
   * Conclusion: g := greedyPhase; `greedyPhase_bound` gives hg. Weights:
     wκ = W[key κ] and Dmax = D. KT[key κ] = CandK κ follows from `sr2lcp_keyOf_inj` and a
     fiberwise sum over the τ ∈ ClsIdx κ. hwt follows from Nat.le_pow_clog and
     pow2Ceil_lt_two_mul.
   * Time: each edge has a nonempty donor list, so E ≤ Σ|L|. Also
     L ≤ log₂(tot) + 1, tot ≤ E·numI·Q², E ≤ numR²·numJ·nP and nP ≤ N^K0.
   * Need (word): np·B^(nb+1), 2^L ≤ 2·tot, phaseTableSum ≤ (w+1)·Q·D·tot, 3(w+1)·2^(w+1).
     Need (cells): 2nCls + 4Q + 3(w+1)Q + 7E + 2NK.
Pitfalls:
* `subst h` with `h : μj = μ` removes μ: write `subst μj`.
* Give `sr_gv_addN`/`sr_gv_var` the value explicitly ((a := …), (w := …)) when it would be a
  metavariable.
* Meets.of_body needs the postcondition in the form `fun r μ' => …`; adapt it with `.mono`.
* For time goals with NK·(…), use `Nat.mul_le_mul_left` plus linarith, or a `ring` identity
  plus omega.
* nlinarith in large contexts hits the heartbeat limit; use omega with explicit facts.
-/

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink + linreal)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
set_option linreal true


@[expose] public section


/-!
# W16(a) affine kind RAM, wTups: all descriptors as REL ranks (`ModSr2LayAffineKindRamTuSrc`)

Prefix `sr2lake3`. In the global orders (targets `[FT | OT]` = REL order, sources `[FS | OS]`),
every descriptor of TuRow is a plain rank. Row bit `kk` (order `[OT | FT]`) is REL target
`sr2lake3Rr kk`; pool bit `kk` (order `[OS | FS]`) is global source `sr2lake3Sg kk`.

* targets: **`sr2lake3_TC_eq`** (`TC kk = X (Rr kk)`), **`sr2lake3_TI_eq`**
  (`TI kk = sr2lake3TRv c (Rr kk)`, the rank among targets of the same flag);
* sources: the global donor list `sr2lake3GD c` (crossing targets in REL order, mapped to
  `Rel − FT − OT`); **`sr2lake3_GD_eq`** (`= DCrF ++ DCrO.map (FS + ·)`);
  **`sr2lake3_SC_eq`** (`SC kk ↔ Sg kk ∈ GD`), **`sr2lake3_SI_eq`**
  (`SI kk = GD.idxOf (Sg kk)` if crossing, else the rank `sr2lake3SNv` of non-donors);
* the fold `sr2lake3DSt` (what the RAM computes): **`sr2lake3_dSt_eq`**
  (`DSt WT = 2·GD.idxOf s + [s ∈ GD]`).
-/

namespace APSPResearch.Modular.SharedRows

section Src

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay)

/-- Row bit `kk` (`[OT | FT]`) as a REL target index (`[FT | OT]`). -/
def sr2lake3Rr (lay : Sr2lakLay) (kk : ℕ) : ℕ := if kk < lay.OT then lay.FT + kk else kk - lay.OT

/-- Pool bit `kk` (`[OS | FS]`) as a global source index (`[FS | OS]`). -/
def sr2lake3Sg (lay : Sr2lakLay) (kk : ℕ) : ℕ := if kk < lay.OS then lay.FS + kk else kk - lay.OS

/-- The rank of target `k` among the targets with the same flag. -/
def sr2lake3TRv (c k : ℕ) : ℕ :=
  ((List.range k).filter fun k' => sr2lake3X φ c k' == sr2lake3X φ c k).length

/-- The global donor list: the donor source of every crossing target, in REL order. -/
def sr2lake3GD (c : ℕ) : List ℕ :=
  ((List.range (lay.FT + lay.OT)).filter (sr2lake3X φ c)).map fun k =>
    sr2lake4Rel φ c k - lay.FT - lay.OT

/-- The rank of source `s` among the non-donor sources. -/
def sr2lake3SNv (c s : ℕ) : ℕ := ((List.range s).filter fun s' => decide (s' ∉ sr2lake3GD φ c)).length

/-- The donor fold: state `2·(index) + found` after `k` targets. -/
def sr2lake3DSt (c s : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    if sr2lake3DSt c s k % 2 = 1 then sr2lake3DSt c s k
    else if sr2lake3X φ c k then
      (if sr2lake4Rel φ c k = lay.FT + lay.OT + s then sr2lake3DSt c s k + 1
        else sr2lake3DSt c s k + 2)
    else sr2lake3DSt c s k

/-! ## 1. Targets -/

theorem sr2lake3_TC_eq (c kk : ℕ) (hkk : kk < lay.OT + lay.FT) :
    sr2lake3TC φ (sr2lagTbOf lay c) kk = sr2lake3X φ c (sr2lake3Rr lay kk) := by
  rw [sr2lake3_TC_rel φ c kk hkk]; unfold sr2lake3Rr; split_ifs <;> rfl

theorem sr2lake3_filter_add (p : ℕ → Bool) (a b : ℕ) :
    ((List.range (a + b)).filter p).length =
      ((List.range a).filter p).length + ((List.range b).filter fun k => p (a + k)).length := by
  rw [List.range_add, List.filter_append, List.length_append, List.filter_map,
    List.length_map]
  rfl

theorem sr2lake3_TI_eq (c kk : ℕ) (hkk : kk < lay.OT + lay.FT) :
    sr2lake3TI φ (sr2lagTbOf lay c) kk = sr2lake3TRv φ c (sr2lake3Rr lay kk) := by
  rw [sr2lake3_TI_rel φ c kk hkk]
  unfold sr2lake3TRv sr2lake3Rr
  by_cases h : kk < lay.OT
  · simp only [h, if_true]
    rw [sr2lake3_filter_add]
    cases hx : sr2lake3X φ c (lay.FT + kk) <;> simp [hx]
  · simp only [h, if_false]
    cases hx : sr2lake3X φ c (kk - lay.OT) <;> simp [hx]

/-! ## 2. Donor positions -/

theorem sr2lake3_memFS {P : ℕ × ℕ × ℕ} (hP : Sr2lalVF lay P)
    (hs : sr2lagIsSrcF (lay := lay) P = true) : P ∈ sr2lagPos lay true true := by
  obtain ⟨β, p, i⟩ := P
  rw [sr2lal_posF_gen, sr2lalp_gen_mem]
  exact ⟨hP.1, hP.2.1, hP.2.2, by simpa [sr2lagIsSrcF] using hs⟩

/-- A fixed crossing target reads a fixed source: `Rel < FT + OT + FS`. -/
theorem sr2lake3_rel_ltF (c : ℕ) {k : ℕ} (hk : k < lay.FT) (hx : sr2lake3X φ c k = true) :
    sr2lake4Rel φ c k < lay.FT + lay.OT + lay.FS := by
  have hP := (sr2lal_posFT lay 0 0 hk).1
  set P := (sr2lagPos lay true false).getD k (0, 0, 0) with hPdef
  have hQ := sr2lake3_srcF_vf φ (sr2lagTbOf lay c) hP
  unfold sr2lake3X at hx
  unfold sr2lake4Rel sr2lake4RelF at hx ⊢
  simp only [hk, if_true, ← hPdef] at hx ⊢
  cases hs : sr2lagIsSrcF (lay := lay) (sr2lagSrcF φ (sr2lagTbOf lay c) P)
  · have hm := sr2lake3_memFT hQ hs
    have := sr2lake3_idxOf_lt hm
    rw [sr2lal_lenFT] at this
    rw [hs] at hx
    have e : ∀ Q, sr2lake4Enc lay true false Q = (sr2lagPos lay true false).idxOf Q := fun _ => rfl
    rw [e] at hx; simp only [decide_eq_true_eq] at hx; omega
  · have hm := sr2lake3_memFS hQ hs
    have := sr2lake3_idxOf_lt hm
    rw [sr2lal_lenFS] at this
    simp only [sr2lake4Enc]; omega

/-- An omitted crossing target reads an omitted source: `FT + OT + FS ≤ Rel`. -/
theorem sr2lake3_rel_geO (c : ℕ) {k : ℕ} (hk : k < lay.OT)
    (hx : sr2lake3X φ c (lay.FT + k) = true) :
    lay.FT + lay.OT + lay.FS ≤ sr2lake4Rel φ c (lay.FT + k) := by
  have hP := (sr2lal_posOT lay 0 0 hk).1
  set P := (sr2lagPos lay false false).getD k (0, 0, 0) with hPdef
  have hQ := sr2lake3_srcO_vo φ (sr2lagTbOf lay c) hP
  unfold sr2lake3X at hx
  unfold sr2lake4Rel sr2lake4RelO at hx ⊢
  simp only [show ¬ lay.FT + k < lay.FT by omega, if_false, Nat.add_sub_cancel_left,
    ← hPdef] at hx ⊢
  cases hs : sr2lagIsSrcO (lay := lay) (sr2lagSrcO φ (sr2lagTbOf lay c) P)
  · have hm := sr2lake3_memOT hQ hs
    have := sr2lake3_idxOf_lt hm
    rw [sr2lal_lenOT] at this
    rw [hs] at hx
    have e : ∀ Q, sr2lake4Enc lay false false Q = lay.FT + (sr2lagPos lay false false).idxOf Q :=
      fun _ => rfl
    rw [e] at hx; simp only [decide_eq_true_eq] at hx; omega
  · simp only [sr2lake4Enc]; omega

/-- Fixed donor indices are below `FS`. -/
theorem sr2lake3_dcrF_lt (c : ℕ) : ∀ s ∈ sr2lagDCrF φ (sr2lagTbOf lay c), s < lay.FS := by
  intro s hs
  rw [sr2lake3_dcrF, List.mem_map] at hs
  obtain ⟨k, hk, rfl⟩ := hs
  rw [sr2lake3_crF_eq, List.mem_filter, List.mem_range] at hk
  have := sr2lake3_rel_ltF φ c hk.1 hk.2
  have h2 : lay.FT + lay.OT ≤ sr2lake4Rel φ c k := by
    have := hk.2; unfold sr2lake3X at this; simpa using this
  omega

/-- **The global donor list** splits into the fixed and the omitted donor lists. -/
theorem sr2lake3_GD_eq (c : ℕ) :
    sr2lake3GD φ c = sr2lagDCrF φ (sr2lagTbOf lay c) ++
      (sr2lagDCrO φ (sr2lagTbOf lay c)).map (lay.FS + ·) := by
  unfold sr2lake3GD
  rw [List.range_add, List.filter_append, List.map_append, sr2lake3_dcrF, sr2lake3_dcrO,
    sr2lake3_crF_eq, sr2lake3_crO_eq, List.filter_map, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun k hk => ?_
  simp only [List.mem_filter, List.mem_range, Function.comp_apply] at hk
  have := sr2lake3_rel_geO φ c hk.1 hk.2
  simp only [Function.comp_apply]
  omega

/-! ## 3. Source descriptors -/

theorem sr2lake3_mem_GD_F (c : ℕ) {s : ℕ} (hs : s < lay.FS) :
    s ∈ sr2lake3GD φ c ↔ s ∈ sr2lagDCrF φ (sr2lagTbOf lay c) := by
  rw [sr2lake3_GD_eq, List.mem_append, List.mem_map]
  constructor
  · rintro (h | ⟨t, -, rfl⟩)
    · exact h
    · omega
  · exact Or.inl

theorem sr2lake3_mem_GD_O (c t : ℕ) :
    lay.FS + t ∈ sr2lake3GD φ c ↔ t ∈ sr2lagDCrO φ (sr2lagTbOf lay c) := by
  rw [sr2lake3_GD_eq, List.mem_append, List.mem_map]
  constructor
  · rintro (h | ⟨t', ht', e⟩)
    · have := sr2lake3_dcrF_lt φ c _ h; omega
    · have : t' = t := by omega
      subst this; exact ht'
  · intro h; exact Or.inr ⟨t, h, rfl⟩

theorem sr2lake3_SC_eq (c kk : ℕ) (hkk : kk < lay.OS + lay.FS) :
    sr2lake3SC φ (sr2lagTbOf lay c) kk = decide (sr2lake3Sg lay kk ∈ sr2lake3GD φ c) := by
  unfold sr2lake3SC sr2lake3Sg
  by_cases h : kk < lay.OS
  · simp only [h, if_true, sr2lake3_mem_GD_O]
  · simp only [h, if_false, sr2lake3_mem_GD_F φ c (by omega : kk - lay.OS < lay.FS)]

theorem sr2lake3_idxOf_map_add (l : List ℕ) (a t : ℕ) :
    (l.map (a + ·)).idxOf (a + t) = l.idxOf t := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.idxOf_cons]
    by_cases h : x = t
    · subst h; simp
    · have : (a + x == a + t) = false := by simp; omega
      have h' : (x == t) = false := by simpa using h
      rw [this, h']; simp [ih]

/-- The non-donor rank in the global source order. -/
theorem sr2lake3_SNv_split (c t : ℕ) :
    sr2lake3SNv φ c (lay.FS + t) = (sr2lagNcF φ (sr2lagTbOf lay c)).length +
      ((List.range t).filter fun t' => decide (t' ∉ sr2lagDCrO φ (sr2lagTbOf lay c))).length := by
  unfold sr2lake3SNv
  rw [sr2lake3_filter_add]
  congr 1
  · unfold sr2lagNcF
    congr 1
    refine List.filter_congr fun s hs => ?_
    simp only [sr2lake3_mem_GD_F φ c (List.mem_range.1 hs)]
  · congr 1
    refine List.filter_congr fun s _ => ?_
    simp only [sr2lake3_mem_GD_O]

theorem sr2lake3_SI_eq (c kk : ℕ) (hkk : kk < lay.OS + lay.FS) :
    sr2lake3SI φ (sr2lagTbOf lay c) kk =
      if sr2lake3Sg lay kk ∈ sr2lake3GD φ c then (sr2lake3GD φ c).idxOf (sr2lake3Sg lay kk)
      else sr2lake3SNv φ c (sr2lake3Sg lay kk) := by
  unfold sr2lake3SI sr2lake3Sg
  by_cases h : kk < lay.OS
  · simp only [h, if_true]
    by_cases hm : kk ∈ sr2lagDCrO φ (sr2lagTbOf lay c)
    · have hm' := (sr2lake3_mem_GD_O φ c kk).2 hm
      rw [if_pos hm, if_pos hm', sr2lake3_GD_eq,
        List.idxOf_append_of_notMem (fun h' => by
          have := sr2lake3_dcrF_lt φ c _ h'; omega),
        sr2lake3_idxOf_map_add]
    · have hm' := mt (sr2lake3_mem_GD_O φ c kk).1 hm
      rw [if_neg hm, if_neg hm', sr2lake3_SNv_split]
      unfold sr2lagNcO
      rw [sr2lake3_idxOf_filter (fun k => decide (k ∉ sr2lagDCrO φ (sr2lagTbOf lay c))) h
        (by simpa using hm)]
  · simp only [h, if_false]
    have hs : kk - lay.OS < lay.FS := by omega
    by_cases hm : kk - lay.OS ∈ sr2lagDCrF φ (sr2lagTbOf lay c)
    · have hm' := (sr2lake3_mem_GD_F φ c hs).2 hm
      rw [if_pos hm, if_pos hm', sr2lake3_GD_eq, List.idxOf_append_of_mem hm]
    · have hm' := mt (sr2lake3_mem_GD_F φ c hs).1 hm
      rw [if_neg hm, if_neg hm']
      unfold sr2lagNcF sr2lake3SNv
      rw [sr2lake3_idxOf_filter _ hs (by simpa using hm)]
      congr 1
      refine List.filter_congr fun s hs' => ?_
      simp only [sr2lake3_mem_GD_F φ c (by have := List.mem_range.1 hs'; omega : s < lay.FS)]

/-! ## 4. The donor fold -/

/-- The donor list of the first `k` targets. -/
def sr2lake3GDk (c k : ℕ) : List ℕ :=
  ((List.range k).filter (sr2lake3X φ c)).map fun k => sr2lake4Rel φ c k - lay.FT - lay.OT

theorem sr2lake3_dSt_k (c s : ℕ) : ∀ k, sr2lake3DSt φ c s k =
    2 * (sr2lake3GDk φ c k).idxOf s + if s ∈ sr2lake3GDk φ c k then 1 else 0
  | 0 => by simp [sr2lake3DSt, sr2lake3GDk]
  | k + 1 => by
    have ih := sr2lake3_dSt_k c s k
    have hsplit : sr2lake3GDk φ c (k + 1) = sr2lake3GDk φ c k ++
        (if sr2lake3X φ c k then [sr2lake4Rel φ c k - lay.FT - lay.OT] else []) := by
      unfold sr2lake3GDk; rw [sr2lake3_filter_succ, List.map_append]
      split_ifs <;> simp
    simp only [sr2lake3DSt]
    rw [ih, hsplit]
    by_cases hm : s ∈ sr2lake3GDk φ c k
    · rw [if_pos (by simp [hm]), if_pos hm, List.idxOf_append_of_mem hm,
        if_pos (List.mem_append_left _ hm)]
    · rw [if_neg (by simp [hm]), List.idxOf_append_of_notMem hm, List.idxOf_of_notMem hm]
      simp only [hm, if_false, List.mem_append, false_or]
      by_cases hx : sr2lake3X φ c k = true
      · have hge : lay.FT + lay.OT ≤ sr2lake4Rel φ c k := by
          unfold sr2lake3X at hx; simpa using hx
        simp only [hx, if_true, List.mem_singleton]
        by_cases he : sr2lake4Rel φ c k = lay.FT + lay.OT + s
        · have : s = sr2lake4Rel φ c k - lay.FT - lay.OT := by omega
          rw [if_pos he, if_pos this, ← this]; simp
        · have : s ≠ sr2lake4Rel φ c k - lay.FT - lay.OT := by omega
          rw [if_neg he, if_neg this, List.idxOf_cons_ne _ (Ne.symm this)]; simp; ring
      · simp only [Bool.not_eq_true] at hx
        simp [hx]

/-- **The donor fold at the end.** -/
theorem sr2lake3_dSt_eq (c s : ℕ) :
    sr2lake3DSt φ c s (lay.FT + lay.OT) =
      2 * (sr2lake3GD φ c).idxOf s + if s ∈ sr2lake3GD φ c then 1 else 0 :=
  sr2lake3_dSt_k φ c s _

end Src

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
# W16(a) affine kind RAM, wTups: the descriptor expressions (`ModSr2LayAffineKindRamTuExD`)

Prefix `sr2lake3`. Expressions (ModSr2LayNestedKindRamPeEx) for the per-code descriptor tables,
evaluated by the call-fill loop (ModSr2LayAffineKindRamTuFill) at the environment `[H, PB, i]`:

* **TR** (`i < NTb·WT`, `c = i / WT`, `k = i % WT`): the target rank `sr2lake3TRv φ c k`;
  header `[WT, REL]`; `sr2lake3TRE`, rule **`sr2lake3_trE`**.
* **SD** (`i < NTb·WS`, `c = i / WS`, `s = i % WS`): the donor fold `sr2lake3DSt φ c s WT`;
  header `[WT, REL, WS]`; `sr2lake3SDE`, rule **`sr2lake3_sdE`**.

The REL table is read as `ν (REL + c·WT + k) = Rel φ c k` (`Sr2lake4RelAt`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

theorem sr2lake3_sum_toNat (p : ℕ → Bool) (n : ℕ) :
    ∑ j ∈ range n, (p j).toNat = ((List.range n).filter p).length := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, sr2lake3_filter_succ, List.length_append]
    cases p n <;> simp

/-- The REL crossing flag `[WT ≤ Rel]` as `0/1` (address expression `a`). -/
def sr2lake3XE (a wt : Sr2lnkrexE) : Sr2lnkrexE := lt (ld a) wt (c 0) (c 1)

/-- **TR**: env `[H, PB, i, WT, REL]`, then `c` (5), `k` (6), `x` (7), `k'` (8). -/
def sr2lake3TRE : Sr2lnkrexE :=
  sr2lake3Pre 0 0 2
    (lett (sr2lnkrexmLdiv 5 (v 2) (v 3))
      (lett (sr2lnkrexmLmd 6 (v 2) (v 3))
        (lett (sr2lake3XE (add (v 4) (v 2)) (v 3))
          (red .sum (v 6) (c 0)
            (eq (sr2lake3XE (add (v 4) (add (mul (v 5) (v 3)) (v 8))) (v 3)) (v 7) (c 1) (c 0))))))

/-- Time bound of TR. -/
def sr2lake3TRT (i WT : ℕ) : ℕ := 2 * sr2lnkrexmLdT i WT + 600 + WT * 300

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

theorem xE {env : List ℕ} {a wt : Sr2lnkrexE} {x y ta tw : ℕ} {b : Bool}
    (ha : Sr2lnkrexG W S PB D ν a env x ta) (hw : Sr2lnkrexG W S PB D ν wt env y tw)
    (hS : x < S) (hout : x < PB ∨ PB + D ≤ x) (r : ℕ) (hr : ν x = r) (hrW : (r : ℤ) ≤ W)
    (hb : b = decide (y ≤ r)) (hW1 : (1 : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lake3XE a wt) env b.toNat (ta + tw + 50) := by
  have l := ldv ha hS hout hr hrW
  have := lt l hw (p := Sr2lnkrexE.c 0) (q := Sr2lnkrexE.c 1) (fun _ => c (by omega)) (fun _ => c hW1)
  have e : (if r < y then 0 else 1) = b.toNat := by
    subst hb; by_cases h : y ≤ r <;> simp [h] <;> omega
  rw [e] at this
  exact this.mono (by omega)

end Sr2lnkrexG

section Aff

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay)

/-- The REL table and its readability at `ν`. -/
def Sr2lake3RelR (W : ℤ) (S PB D : ℕ) (ν : ℕ → ℤ) (REL : ℕ) : Prop :=
  ∀ c < sr2lagNTb lay, ∀ k < lay.FT + lay.OT,
    ν (REL + c * (lay.FT + lay.OT) + k) = (sr2lake4Rel φ c k : ℤ) ∧
      REL + c * (lay.FT + lay.OT) + k < S ∧
      (REL + c * (lay.FT + lay.OT) + k < PB ∨ PB + D ≤ REL + c * (lay.FT + lay.OT) + k) ∧
      (sr2lake4Rel φ c k : ℤ) ≤ W

theorem sr2lake3_divmod_lt {i n m : ℕ} (hi : i < n * m) : i / m < n ∧ i % m < m := by
  have hm : 0 < m := by rcases Nat.eq_zero_or_pos m with h | h <;> simp_all
  exact ⟨Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]), Nat.mod_lt _ hm⟩

set_option maxHeartbeats 4000000 in
/-- **The TR rule.** -/
theorem sr2lake3_trE {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {H REL i : ℕ}
    (hH : ν H = ((lay.FT + lay.OT : ℕ) : ℤ) ∧ ν (H + 1) = (REL : ℤ)) (hHS : H + 2 ≤ S)
    (hHo : ∀ t < 2, H + t < PB ∨ PB + D ≤ H + t) (hSW : (S : ℤ) ≤ W)
    (hrel : Sr2lake3RelR φ W S PB D ν REL)
    (hi : i < sr2lagNTb lay * (lay.FT + lay.OT))
    (hW : ((16 * (sr2lagNTb lay * (lay.FT + lay.OT) + (lay.FT + lay.OT) + 2) : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν sr2lake3TRE [H, PB, i]
      (sr2lake3TRv φ (i / (lay.FT + lay.OT)) (i % (lay.FT + lay.OT)))
      (sr2lake3TRT i (lay.FT + lay.OT) + 80 * 2) := by
  set WT := lay.FT + lay.OT with hWT
  set n := sr2lagNTb lay with hn
  obtain ⟨hc, hk⟩ := sr2lake3_divmod_lt hi
  set cc := i / WT with hcc
  set kk := i % WT with hkk
  have hWn : ∀ x : ℕ, x ≤ 16 * (n * WT + WT + 2) → (x : ℤ) ≤ W := fun x hx =>
    le_trans (by exact_mod_cast hx) hW
  have hW1 : (1 : ℤ) ≤ W := hWn 1 (by omega)
  have hiW := hWn i (by omega)
  have hWTW := hWn WT (by omega)
  have hWT0 : 0 < WT := lt_of_le_of_lt (Nat.zero_le _) hk
  have hRELS : REL + 0 * WT + 0 < S :=
    (hrel 0 (lt_of_le_of_lt (Nat.zero_le _) hc) 0 hWT0).2.1
  have hRELW : (REL : ℤ) ≤ W := le_trans (by exact_mod_cast (show REL ≤ S by omega)) hSW
  refine Sr2lnkrexG.pre (kH := 0) (H := H) (fun s => if s = 0 then WT else REL) hSW 2 0 [H, PB, i] (by simp) rfl
    (by simpa using hHS) (fun s hs => ?_) ?_
  · interval_cases s
    · exact ⟨by simpa using hH.1, by simpa using hHo 0 (by omega), by simpa using hWTW⟩
    · exact ⟨by simpa using hH.2, by simpa using hHo 1 (by omega), by simpa using hRELW⟩
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    List.cons_append, if_pos, Nat.zero_add, one_ne_zero, if_false, List.singleton_append]
  -- env `[H, PB, i, WT, REL]`
  have V : ∀ (e : List ℕ) (k y : ℕ), k < e.length → e.getD k 0 = y → (y : ℤ) ≤ W →
      Sr2lnkrexG W S PB D ν (.v k) e y 15 := fun e k y h1 h2 h3 => Sr2lnkrexG.vat h1 h2 h3
  have v2 := V [H, PB, i, WT, REL] 2 i (by simp) rfl hiW
  have dv := Sr2lnkrexG.ldiv (env := [H, PB, i, WT, REL]) (ℓ := 5) rfl v2
    (V _ 3 WT (by simp) rfl hWTW) hWT0 (hWn _ (by omega))
  have v2' := V [H, PB, i, WT, REL, cc] 2 i (by simp) rfl hiW
  have md := Sr2lnkrexG.lmd (env := [H, PB, i, WT, REL, cc]) (ℓ := 6) rfl v2'
    (V _ 3 WT (by simp) rfl hWTW) hWT0
    (hWn _ (by omega))
  -- `x`
  have hik : REL + cc * WT + kk = REL + i := by
    have := Nat.div_add_mod i WT; rw [← hcc, ← hkk] at this; rw [Nat.mul_comm] at this; omega
  obtain ⟨r1, r2, r3, r4⟩ := hrel cc hc kk hk
  rw [hik] at r1 r2 r3
  set e7 : List ℕ := [H, PB, i, WT, REL, cc, kk] with he7
  have ad := Sr2lnkrexG.add (V e7 4 REL (by simp [he7]) rfl hRELW) (V e7 2 i (by simp [he7]) rfl hiW)
    (le_trans (by exact_mod_cast r2.le) hSW)
  have xx := Sr2lnkrexG.xE ad (V e7 3 WT (by simp [he7]) rfl hWTW) r2 r3 _ r1 r4
    (b := sr2lake3X φ cc kk) (by simp [sr2lake3X, hWT]) hW1
  -- the sum
  set e8 : List ℕ := [H, PB, i, WT, REL, cc, kk, (sr2lake3X φ cc kk).toNat] with he8
  have hsum := Sr2lnkrexG.sum (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e8)
    (fun k' => (sr2lake3X φ cc k' == sr2lake3X φ cc kk).toNat)
    (V e8 6 kk (by simp [he8]) rfl (hWn kk (by omega))) (by
      have := hWn (kk + 1) (by omega); push_cast at this; exact this)
    (tb := 250) (b := eq (sr2lake3XE (add (v 4) (add (mul (v 5) (v 3)) (v 8))) (v 3)) (v 7) (c 1)
      (c 0)) (fun j hj => ?_) ?_
  · have hTR : (∑ j ∈ range kk, (sr2lake3X φ cc j == sr2lake3X φ cc kk).toNat) =
        sr2lake3TRv φ cc kk := by
      unfold sr2lake3TRv; exact sr2lake3_sum_toNat _ _
    rw [hTR] at hsum
    refine (Sr2lnkrexG.lett dv (Sr2lnkrexG.lett md (Sr2lnkrexG.lett xx hsum))).mono ?_
    unfold sr2lake3TRT
    have : kk * (250 + 50) ≤ WT * 300 := Nat.mul_le_mul (by omega) (by norm_num)
    omega
  · -- one summand
    have hj' : j < WT := by omega
    obtain ⟨q1, q2, q3, q4⟩ := hrel cc hc j hj'
    set e9 : List ℕ := e8 ++ [j] with he9
    have vR := V e9 4 REL (by simp [he9, he8]) rfl hRELW
    have vc := V e9 5 cc (by simp [he9, he8]) rfl (hWn cc (by have := Nat.div_le_self i WT; omega))
    have vW := V e9 3 WT (by simp [he9, he8]) rfl hWTW
    have vj := V e9 8 j (by simp [he9, he8]) rfl (hWn j (by omega))
    have hcW : ((cc * WT : ℕ) : ℤ) ≤ W := le_trans (by exact_mod_cast
      (show cc * WT ≤ S by have := q2; nlinarith)) hSW
    have m1 := Sr2lnkrexG.mul vc vW hcW
    have a1 := Sr2lnkrexG.add m1 vj (le_trans (by exact_mod_cast
      (show cc * WT + j ≤ S by have := q2; omega)) hSW)
    have a2 := Sr2lnkrexG.add vR a1 (le_trans (by exact_mod_cast
      (show REL + (cc * WT + j) ≤ S by have := q2; omega)) hSW)
    rw [← Nat.add_assoc] at a2
    have x2 := Sr2lnkrexG.xE a2 vW q2 q3 _ q1 q4 (b := sr2lake3X φ cc j) (by simp [sr2lake3X, hWT]) hW1
    have v7 := V e9 7 (sr2lake3X φ cc kk).toNat (by simp [he9, he8]) rfl (le_trans (by exact_mod_cast Bool.toNat_le _) hW1)
    have := Sr2lnkrexG.eq x2 v7 (p := c 1) (q := c 0) (fun _ => Sr2lnkrexG.c hW1)
      (fun _ => Sr2lnkrexG.c (by omega))
    have e : (if (sr2lake3X φ cc j).toNat = (sr2lake3X φ cc kk).toNat then 1 else 0) =
        (sr2lake3X φ cc j == sr2lake3X φ cc kk).toNat := by
      cases sr2lake3X φ cc j <;> cases sr2lake3X φ cc kk <;> rfl
    rw [e] at this
    exact this.mono (by omega)
  · have := sr2lake3_sum_toNat (fun j => sr2lake3X φ cc j == sr2lake3X φ cc kk) kk
    rw [this]
    exact hWn _ (by
      have := List.length_filter_le (fun j => sr2lake3X φ cc j == sr2lake3X φ cc kk) (List.range kk)
      simp at this; omega)

end Aff

/-! ## SD: the donor fold -/

/-- The fold step: env `…, k, acc` (levels `8, 9`); the REL word at level `10`. -/
def sr2lake3SDB : Sr2lnkrexE :=
  eq (sr2lnkrexmLmd 10 (v 9) (c 2)) (c 1) (v 9)
    (lett (ld (add (v 4) (add (mul (v 6) (v 3)) (v 8))))
      (lt (v 10) (v 3) (v 9) (eq (v 10) (add (v 3) (v 7)) (add (v 9) (c 1)) (add (v 9) (c 2)))))

/-- **SD**: env `[H, PB, i, WT, REL, WS]`, then `c` (6), `s` (7), the fold over `k < WT`. -/
def sr2lake3SDE : Sr2lnkrexE :=
  sr2lake3Pre 0 0 3
    (lett (sr2lnkrexmLdiv 6 (v 2) (v 5))
      (lett (sr2lnkrexmLmd 7 (v 2) (v 5)) (red .fold (v 3) (c 0) sr2lake3SDB)))

/-- Time bound of SD. -/
def sr2lake3SDT (i WS WT : ℕ) : ℕ :=
  2 * sr2lnkrexmLdT i WS + 600 + WT * (sr2lnkrexmLdT (2 * WT) 2 + 600)

section Aff2

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay)

theorem sr2lake3_dSt_le (c s : ℕ) : ∀ k, sr2lake3DSt φ c s k ≤ 2 * k
  | 0 => le_rfl
  | k + 1 => by
    have := sr2lake3_dSt_le c s k
    simp only [sr2lake3DSt]
    split_ifs <;> omega

theorem sr2lnkrexm_ldT_mono' {x y X : ℕ} (hx : x ≤ X) : sr2lnkrexmLdT x y ≤ sr2lnkrexmLdT X y :=
  sr2lnkrexm_ldT_mono hx le_rfl

set_option maxHeartbeats 4000000 in
/-- **The SD rule.** -/
theorem sr2lake3_sdE {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {H REL WS i : ℕ}
    (hH : ν H = ((lay.FT + lay.OT : ℕ) : ℤ) ∧ ν (H + 1) = (REL : ℤ) ∧ ν (H + 2) = (WS : ℤ))
    (hHS : H + 3 ≤ S) (hHo : ∀ t < 3, H + t < PB ∨ PB + D ≤ H + t) (hSW : (S : ℤ) ≤ W)
    (hrel : Sr2lake3RelR φ W S PB D ν REL) (hRS : REL ≤ S) (hi : i < sr2lagNTb lay * WS)
    (hW : ((16 * (sr2lagNTb lay * WS + WS + 4 * (lay.FT + lay.OT) + 4) : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν sr2lake3SDE [H, PB, i]
      (sr2lake3DSt φ (i / WS) (i % WS) (lay.FT + lay.OT))
      (sr2lake3SDT i WS (lay.FT + lay.OT) + 80 * 3) := by
  set WT := lay.FT + lay.OT with hWT
  set n := sr2lagNTb lay with hn
  obtain ⟨hc, hk⟩ := sr2lake3_divmod_lt hi
  set cc := i / WS with hcc
  set ss := i % WS with hss
  have hWn : ∀ x : ℕ, x ≤ 16 * (n * WS + WS + 4 * WT + 4) → (x : ℤ) ≤ W := fun x hx =>
    le_trans (by exact_mod_cast hx) hW
  have hW1 : (1 : ℤ) ≤ W := hWn 1 (by omega)
  have hiW := hWn i (by omega)
  have hWTW := hWn WT (by omega)
  have hWSW := hWn WS (by omega)
  have hss0 : 0 < WS := lt_of_le_of_lt (Nat.zero_le _) hk
  have V : ∀ (e : List ℕ) (k y : ℕ), k < e.length → e.getD k 0 = y → (y : ℤ) ≤ W →
      Sr2lnkrexG W S PB D ν (.v k) e y 15 := fun e k y h1 h2 h3 => Sr2lnkrexG.vat h1 h2 h3
  refine Sr2lnkrexG.pre (kH := 0) (H := H) (fun s => if s = 0 then WT else if s = 1 then REL else WS)
    hSW 3 0 [H, PB, i] (by simp) rfl (by simpa using hHS) (fun s hs => ?_) ?_
  · have hRELW : (REL : ℤ) ≤ W := le_trans (by exact_mod_cast hRS) hSW
    interval_cases s
    · exact ⟨by simpa using hH.1, by simpa using hHo 0 (by omega), by simpa using hWTW⟩
    · exact ⟨by simpa using hH.2.1, by simpa using hHo 1 (by omega), by simpa using hRELW⟩
    · exact ⟨by simpa using hH.2.2, by simpa using hHo 2 (by omega), by simpa using hWSW⟩
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    List.cons_append, Nat.zero_add, List.singleton_append]
  simp only [if_pos, one_ne_zero, if_false, if_true, show (2 : ℕ) ≠ 0 by norm_num,
    show (2 : ℕ) ≠ 1 by norm_num]
  have hRELW : (REL : ℤ) ≤ W := le_trans (by exact_mod_cast hRS) hSW
  have dv := Sr2lnkrexG.ldiv (env := [H, PB, i, WT, REL, WS]) (ℓ := 6) rfl
    (V _ 2 i (by simp) rfl hiW) (V _ 5 WS (by simp) rfl hWSW) hss0 (hWn _ (by omega))
  have md := Sr2lnkrexG.lmd (env := [H, PB, i, WT, REL, WS, cc]) (ℓ := 7) rfl
    (V _ 2 i (by simp) rfl hiW) (V _ 5 WS (by simp) rfl hWSW) hss0 (hWn _ (by omega))
  set e1 : List ℕ := [H, PB, i, WT, REL, WS, cc, ss] with he1
  have hIt := sr2lake3_dSt_le φ cc ss
  have hstep : ∀ j < WT, Sr2lnkrexG W S PB D ν sr2lake3SDB
      (sr2lnkrexBE Sr2lnkrexK.fold e1 j (sr2lake3DSt φ cc ss j))
      (sr2lake3DSt φ cc ss (j + 1)) (sr2lnkrexmLdT (2 * WT) 2 + 550) := by
    intro j hj
    set a := sr2lake3DSt φ cc ss j with ha
    have haj : a ≤ 2 * WT := le_trans (hIt j) (by omega)
    set e2 := sr2lnkrexBE Sr2lnkrexK.fold e1 j a with he2
    have e2eq : e2 = [H, PB, i, WT, REL, WS, cc, ss, j, a] := by simp [he2, he1, sr2lnkrexBE]
    rw [e2eq]
    unfold sr2lake3SDB
    have va := V [H, PB, i, WT, REL, WS, cc, ss, j, a] 9 a (by simp) rfl (hWn a (by omega))
    have m2 := Sr2lnkrexG.lmd (ℓ := 10) rfl va
      (Sr2lnkrexG.c (env := [H, PB, i, WT, REL, WS, cc, ss, j, a] ++ [a]) (hWn 2 (by omega)))
      (by norm_num) (hWn _ (by omega))
    obtain ⟨q1, q2, q3, q4⟩ := hrel cc hc j hj
    simp only [← hWT] at q1 q2 q3
    set r := sr2lake4Rel φ cc j with hr
    have e10 : List ℕ := [H, PB, i, WT, REL, WS, cc, ss, j, a]
    have vR := V [H, PB, i, WT, REL, WS, cc, ss, j, a] 4 REL (by simp) rfl hRELW
    have vc := V [H, PB, i, WT, REL, WS, cc, ss, j, a] 6 cc (by simp) rfl
      (hWn cc (by have := Nat.div_le_self i WS; omega))
    have vW := V [H, PB, i, WT, REL, WS, cc, ss, j, a] 3 WT (by simp) rfl hWTW
    have vj := V [H, PB, i, WT, REL, WS, cc, ss, j, a] 8 j (by simp) rfl (hWn j (by omega))
    have m1 := Sr2lnkrexG.mul vc vW (le_trans (by exact_mod_cast
      (show cc * WT ≤ S by have := q2; nlinarith)) hSW)
    have a1 := Sr2lnkrexG.add m1 vj (le_trans (by exact_mod_cast
      (show cc * WT + j ≤ S by have := q2; omega)) hSW)
    have a2 := Sr2lnkrexG.add vR a1 (le_trans (by exact_mod_cast
      (show REL + (cc * WT + j) ≤ S by have := q2; omega)) hSW)
    rw [← Nat.add_assoc] at a2
    have ldd := Sr2lnkrexG.ldv a2 q2 q3 q1 q4
    set e3 : List ℕ := [H, PB, i, WT, REL, WS, cc, ss, j, a] ++ [r] with he3
    have vr := V e3 10 r (by simp [he3]) rfl q4
    have vW3 := V e3 3 WT (by simp [he3]) rfl hWTW
    have va3 := V e3 9 a (by simp [he3]) rfl (hWn a (by omega))
    have vs3 := V e3 7 ss (by simp [he3]) rfl (hWn ss (by omega))
    have inner := Sr2lnkrexG.lt vr vW3 (p := Sr2lnkrexE.v 9) (fun _ => va3) (fun _ =>
      Sr2lnkrexG.eq vr (Sr2lnkrexG.add vW3 vs3 (hWn _ (by omega)))
        (p := add (Sr2lnkrexE.v 9) (Sr2lnkrexE.c 1)) (q := add (Sr2lnkrexE.v 9) (Sr2lnkrexE.c 2))
        (fun _ => Sr2lnkrexG.add va3 (Sr2lnkrexG.c (hWn 1 (by omega))) (hWn _ (by omega)))
        (fun _ => Sr2lnkrexG.add va3 (Sr2lnkrexG.c (hWn 2 (by omega))) (hWn _ (by omega))))
    have lt2 := Sr2lnkrexG.lett ldd inner
    have va2 := V [H, PB, i, WT, REL, WS, cc, ss, j, a] 9 a (by simp) rfl (hWn a (by omega))
    have outer := Sr2lnkrexG.eq m2 (Sr2lnkrexG.c (hWn 1 (by omega))) (p := Sr2lnkrexE.v 9)
      (fun _ => va2) (fun _ => lt2)
    have hval : (if a % 2 = 1 then a else if r < WT then a else if r = WT + ss then a + 1
        else a + 2) = sr2lake3DSt φ cc ss (j + 1) := by
      simp only [sr2lake3DSt, ← ha, sr2lake3X, ← hr, hWT]
      by_cases h1 : a % 2 = 1
      · simp [h1]
      · by_cases h2 : r < lay.FT + lay.OT
        · simp [h1, h2, show ¬ lay.FT + lay.OT ≤ r by omega]
        · simp [h1, h2, show lay.FT + lay.OT ≤ r by omega]
    rw [hval] at outer
    refine outer.mono ?_
    have hm := sr2lnkrexm_ldT_mono (x := a) (y := 2) (X := 2 * WT) (Y := 2) haj le_rfl
    omega
  have lp := Sr2lnkrexG.red (k := Sr2lnkrexK.fold) (sr2lake3DSt φ cc ss)
    (Sr2lnkrexG.c (env := e1) (hWn 0 (by omega))) (V e1 3 WT (by simp [he1]) rfl hWTW)
    (by have := hWn (WT + 1) (by omega); push_cast at this; exact this) rfl
    (tb := sr2lnkrexmLdT (2 * WT) 2 + 550)
    (fun j hj => ⟨_, hstep j hj, rfl, hWn _ (by have := hIt (j + 1); omega)⟩)
  refine (Sr2lnkrexG.lett dv (Sr2lnkrexG.lett md lp)).mono ?_
  unfold sr2lake3SDT
  have : WT * (sr2lnkrexmLdT (2 * WT) 2 + 550 + 50) ≤ WT * (sr2lnkrexmLdT (2 * WT) 2 + 600) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

end Aff2

/-! ## SN: the rank of the non-donor sources -/

/-- **SN**: env `[H, PB, i, WS, SD]`, then `c` (5), `s` (6), the sum over `s' < s` (7). -/
def sr2lake3SNE : Sr2lnkrexE :=
  sr2lake3Pre 0 0 2
    (lett (sr2lnkrexmLdiv 5 (v 2) (v 3))
      (lett (sr2lnkrexmLmd 6 (v 2) (v 3))
        (red .sum (v 6) (c 0)
          (eq (sr2lnkrexmLmd 8 (ld (add (v 4) (add (mul (v 5) (v 3)) (v 7)))) (c 2)) (c 0)
            (c 1) (c 0)))))

/-- Time bound of SN. -/
def sr2lake3SNT (i WS WT : ℕ) : ℕ :=
  2 * sr2lnkrexmLdT i WS + 600 + WS * (sr2lnkrexmLdT (2 * WT) 2 + 600)

/-- The SD table at `SD` and its readability at `ν`. -/
def Sr2lake3SDR {lay : Sr2lakLay} (φ : Sr2lakDig lay) (W : ℤ) (S PB D : ℕ) (ν : ℕ → ℤ)
    (SD WS : ℕ) : Prop :=
  ∀ c < sr2lagNTb lay, ∀ s < WS,
    ν (SD + c * WS + s) = (sr2lake3DSt φ c s (lay.FT + lay.OT) : ℤ) ∧ SD + c * WS + s < S ∧
      (SD + c * WS + s < PB ∨ PB + D ≤ SD + c * WS + s)

section Aff3

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay)

theorem sr2lake3_dSt_mod (c s : ℕ) :
    (sr2lake3DSt φ c s (lay.FT + lay.OT) % 2 = 0) ↔ s ∉ sr2lake3GD φ c := by
  rw [sr2lake3_dSt_eq]
  by_cases h : s ∈ sr2lake3GD φ c <;> simp [h] <;> omega

set_option maxHeartbeats 4000000 in
/-- **The SN rule.** -/
theorem sr2lake3_snE {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {H SD WS i : ℕ}
    (hH : ν H = (WS : ℤ) ∧ ν (H + 1) = (SD : ℤ)) (hHS : H + 2 ≤ S)
    (hHo : ∀ t < 2, H + t < PB ∨ PB + D ≤ H + t) (hSW : (S : ℤ) ≤ W)
    (hsd : Sr2lake3SDR φ W S PB D ν SD WS) (hSDS : SD ≤ S) (hi : i < sr2lagNTb lay * WS)
    (hW : ((16 * (sr2lagNTb lay * WS + WS + 4 * (lay.FT + lay.OT) + 4) : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν sr2lake3SNE [H, PB, i]
      (sr2lake3SNv φ (i / WS) (i % WS)) (sr2lake3SNT i WS (lay.FT + lay.OT) + 80 * 2) := by
  set WT := lay.FT + lay.OT with hWT
  set n := sr2lagNTb lay with hn
  obtain ⟨hc, hk⟩ := sr2lake3_divmod_lt hi
  set cc := i / WS with hcc
  set ss := i % WS with hss
  have hWn : ∀ x : ℕ, x ≤ 16 * (n * WS + WS + 4 * WT + 4) → (x : ℤ) ≤ W := fun x hx =>
    le_trans (by exact_mod_cast hx) hW
  have hW1 : (1 : ℤ) ≤ W := hWn 1 (by omega)
  have hiW := hWn i (by omega)
  have hWSW := hWn WS (by omega)
  have hss0 : 0 < WS := lt_of_le_of_lt (Nat.zero_le _) hk
  have hSDW : (SD : ℤ) ≤ W := le_trans (by exact_mod_cast hSDS) hSW
  have V : ∀ (e : List ℕ) (k y : ℕ), k < e.length → e.getD k 0 = y → (y : ℤ) ≤ W →
      Sr2lnkrexG W S PB D ν (.v k) e y 15 := fun e k y h1 h2 h3 => Sr2lnkrexG.vat h1 h2 h3
  refine Sr2lnkrexG.pre (kH := 0) (H := H) (fun s => if s = 0 then WS else SD)
    hSW 2 0 [H, PB, i] (by simp) rfl (by simpa using hHS) (fun s hs => ?_) ?_
  · interval_cases s
    · exact ⟨by simpa using hH.1, by simpa using hHo 0 (by omega), by simpa using hWSW⟩
    · exact ⟨by simpa using hH.2, by simpa using hHo 1 (by omega), by simpa using hSDW⟩
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    List.cons_append, Nat.zero_add, List.singleton_append, if_pos, one_ne_zero, if_false]
  have dv := Sr2lnkrexG.ldiv (env := [H, PB, i, WS, SD]) (ℓ := 5) rfl
    (V _ 2 i (by simp) rfl hiW) (V _ 3 WS (by simp) rfl hWSW) hss0 (hWn _ (by omega))
  have md := Sr2lnkrexG.lmd (env := [H, PB, i, WS, SD, cc]) (ℓ := 6) rfl
    (V _ 2 i (by simp) rfl hiW) (V _ 3 WS (by simp) rfl hWSW) hss0 (hWn _ (by omega))
  set e1 : List ℕ := [H, PB, i, WS, SD, cc, ss] with he1
  have hsum := Sr2lnkrexG.sum (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e1)
    (fun s' => (decide (s' ∉ sr2lake3GD φ cc)).toNat)
    (V e1 6 ss (by simp [he1]) rfl (hWn ss (by omega)))
    (by have := hWn (ss + 1) (by omega); push_cast at this; exact this)
    (tb := sr2lnkrexmLdT (2 * WT) 2 + 550)
    (b := eq (sr2lnkrexmLmd 8 (ld (add (v 4) (add (mul (v 5) (v 3)) (v 7)))) (c 2)) (c 0)
      (c 1) (c 0)) (fun j hj => ?_) ?_
  · have e : (∑ j ∈ Finset.range ss, (decide (j ∉ sr2lake3GD φ cc)).toNat) =
        sr2lake3SNv φ cc ss := by
      unfold sr2lake3SNv; exact sr2lake3_sum_toNat _ _
    rw [e] at hsum
    refine (Sr2lnkrexG.lett dv (Sr2lnkrexG.lett md hsum)).mono ?_
    unfold sr2lake3SNT
    have : ss * (sr2lnkrexmLdT (2 * WT) 2 + 550 + 50) ≤ WS * (sr2lnkrexmLdT (2 * WT) 2 + 600) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  · have hj' : j < WS := by omega
    obtain ⟨q1, q2, q3⟩ := hsd cc hc j hj'
    simp only [← hWT] at q1
    set e2 : List ℕ := e1 ++ [j] with he2
    have hle := sr2lake3_dSt_le φ cc j WT
    have vS := V e2 4 SD (by simp [he2, he1]) rfl hSDW
    have vc := V e2 5 cc (by simp [he2, he1]) rfl (hWn cc (by have := Nat.div_le_self i WS; omega))
    have vW := V e2 3 WS (by simp [he2, he1]) rfl hWSW
    have vj := V e2 7 j (by simp [he2, he1]) rfl (hWn j (by omega))
    have m1 := Sr2lnkrexG.mul vc vW (le_trans (by exact_mod_cast
      (show cc * WS ≤ S by have := q2; nlinarith)) hSW)
    have a1 := Sr2lnkrexG.add m1 vj (le_trans (by exact_mod_cast
      (show cc * WS + j ≤ S by have := q2; omega)) hSW)
    have a2 := Sr2lnkrexG.add vS a1 (le_trans (by exact_mod_cast
      (show SD + (cc * WS + j) ≤ S by have := q2; omega)) hSW)
    rw [← Nat.add_assoc] at a2
    have ldd := Sr2lnkrexG.ldv a2 q2 q3 q1 (hWn _ (by omega))
    have m2 := Sr2lnkrexG.lmd (ℓ := 8) (by simp [he2, he1]) ldd
      (Sr2lnkrexG.c (env := e2 ++ [sr2lake3DSt φ cc j WT]) (hWn 2 (by omega))) (by norm_num)
      (hWn _ (by omega))
    have := Sr2lnkrexG.eq m2 (Sr2lnkrexG.c (env := e2) (hWn 0 (by omega)))
      (p := Sr2lnkrexE.c 1) (q := Sr2lnkrexE.c 0) (fun _ => Sr2lnkrexG.c hW1)
      (fun _ => Sr2lnkrexG.c (hWn 0 (by omega)))
    have e : (if sr2lake3DSt φ cc j WT % 2 = 0 then 1 else 0) =
        (decide (j ∉ sr2lake3GD φ cc)).toNat := by
      by_cases h : j ∈ sr2lake3GD φ cc
      · have h2 : ¬ sr2lake3DSt φ cc j WT % 2 = 0 := fun h' => (sr2lake3_dSt_mod φ cc j).1 h' h
        rw [if_neg h2]; simp [h]
      · have h2 : sr2lake3DSt φ cc j WT % 2 = 0 := (sr2lake3_dSt_mod φ cc j).2 h
        rw [if_pos h2]; simp [h]
    rw [e] at this
    refine this.mono ?_
    have hm := sr2lnkrexm_ldT_mono (x := sr2lake3DSt φ cc j WT) (y := 2) (X := 2 * WT) (Y := 2)
      hle le_rfl
    omega
  · rw [sr2lake3_sum_toNat]
    exact hWn _ (by
      have := List.length_filter_le (fun j => decide (j ∉ sr2lake3GD φ cc)) (List.range ss)
      rw [List.length_range] at this; omega)

end Aff3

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
# W16(a) affine kind RAM, wTups: the TOFF fill (`ModSr2LayAffineKindRamTuToff`)

Prefix `sr2lake3`. The tuple offsets `TOFF[i] = sr2lake4Toff φ i` (`i ≤ NTb`) as a call-fill of one
expression `sr2lake3ToffE` at the environment `[H, PB, i]`, header (7 words, `sr2lake3ToffH`)
`[WT, REL, A, 17^dZ, 17^dX, labT, labS]` (`A` = the TOFF table itself; round `i` reads
`A[i − 1]`):

    i = 0 ? 0 : A[c] + OK(c) · 2^σ(c),   c = i − 1,

with `OK` decoded by long divisions (`sr2lake6_ok_eq`, rfl) and `σ(c) = Σ_{k<WT} [WT ≤ REL[c·WT+k]]`
(**`sr2lake3_sg_eq`**). Rule **`sr2lake3_toffE`**.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

section Math

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay)

theorem sr2lake3_split (p : ℕ → Bool) (a b : ℕ) :
    (List.range (a + b)).filter p =
      (List.range a).filter p ++ ((List.range b).filter fun k => p (a + k)).map (a + ·) := by
  rw [List.range_add, List.filter_append, List.filter_map]
  rfl

/-- **σ from the REL flags.** -/
theorem sr2lake3_sg_eq (c : ℕ) :
    sr2lake4Sg φ c = ((List.range (lay.FT + lay.OT)).filter (sr2lake3X φ c)).length := by
  unfold sr2lake4Sg sr2lagSig
  rw [sr2lake3_crF_eq, sr2lake3_crO_eq, sr2lake3_split, List.length_append, List.length_map]

theorem sr2lake3_sg_le (c : ℕ) : sr2lake4Sg φ c ≤ lay.FT + lay.OT := by
  rw [sr2lake3_sg_eq]
  have := List.length_filter_le (sr2lake3X φ c) (List.range (lay.FT + lay.OT))
  simpa using this

theorem sr2lake3_toff_succ (c : ℕ) :
    sr2lake4Toff φ (c + 1) = sr2lake4Toff φ c +
      (if sr2lake4Ok (lay := lay) c then 2 ^ sr2lake4Sg φ c else 0) := by
  unfold sr2lake4Toff; rw [sum_range_succ]

theorem sr2lake3_toff_le (c : ℕ) : sr2lake4Toff φ c ≤ c * 2 ^ (lay.FT + lay.OT) := by
  induction c with
  | zero => simp [sr2lake4Toff]
  | succ c ih =>
    rw [sr2lake3_toff_succ, Nat.succ_mul]
    have : (if sr2lake4Ok (lay := lay) c then 2 ^ sr2lake4Sg φ c else 0) ≤
        2 ^ (lay.FT + lay.OT) := by
      split_ifs
      · exact Nat.pow_le_pow_right (by norm_num) (sr2lake3_sg_le φ c)
      · exact Nat.zero_le _
    omega

theorem sr2lake3_enc_le (fixed src : Bool) (Q : ℕ × ℕ × ℕ) :
    sr2lake4Enc lay fixed src Q ≤ sr2lake4W lay := by
  have h1 := List.idxOf_le_length (a := Q) (l := sr2lagPos lay true false)
  have h2 := List.idxOf_le_length (a := Q) (l := sr2lagPos lay false false)
  have h3 := List.idxOf_le_length (a := Q) (l := sr2lagPos lay true true)
  have h4 := List.idxOf_le_length (a := Q) (l := sr2lagPos lay false true)
  rw [sr2lal_lenFT] at h1; rw [sr2lal_lenOT] at h2; rw [sr2lal_lenFS] at h3
  rw [sr2lal_lenOS] at h4
  unfold sr2lake4Enc sr2lake4W
  cases fixed <;> cases src <;> simp only <;> omega

/-- **REL entries are small.** -/
theorem sr2lake3_rel_le (c k : ℕ) : sr2lake4Rel φ c k ≤ sr2lake4W lay := by
  unfold sr2lake4Rel sr2lake4RelF sr2lake4RelO
  split_ifs <;> exact sr2lake3_enc_le _ _ _

/-- The factors of `NTb`. -/
theorem sr2lake3_ntb_fac (h : 0 < sr2lagNTb lay) :
    1 ≤ lay.labS ∧ 1 ≤ lay.labT ∧ lay.labS ≤ sr2lagNTb lay ∧ lay.labT ≤ sr2lagNTb lay ∧
      17 ^ lay.dX ≤ sr2lagNTb lay ∧ 17 ^ lay.dZ ≤ sr2lagNTb lay := by
  unfold sr2lagNTb at *
  have hS : 1 ≤ lay.labS := by
    rcases Nat.eq_zero_or_pos lay.labS with h0 | h0
    · rw [h0] at h; simp at h
    · exact h0
  have hT : 1 ≤ lay.labT := by
    rcases Nat.eq_zero_or_pos lay.labT with h0 | h0
    · rw [h0] at h; simp at h
    · exact h0
  refine ⟨hS, hT, Nat.le_of_dvd h ⟨lay.labT * lay.labS * lay.labT * 17 ^ lay.dX * 17 ^ lay.dZ,
    by ring⟩, Nat.le_of_dvd h ⟨lay.labS * lay.labS * lay.labT * 17 ^ lay.dX * 17 ^ lay.dZ,
    by ring⟩, Nat.le_of_dvd h ⟨lay.labS * lay.labT * lay.labS * lay.labT * 17 ^ lay.dZ,
    by ring⟩, Nat.le_of_dvd h ⟨lay.labS * lay.labT * lay.labS * lay.labT * 17 ^ lay.dX,
    by ring⟩⟩

end Math

/-! ## The expression -/

/-- `OK(c)` as `0/1` at env length 15 (`c` at 10, `l1 … l4` at 11 … 14; `Z, X, LT, LS` at
6 … 9). -/
def sr2lake3OkE : Sr2lnkrexE :=
  eq (sr2lnkrexmLmd 15 (v 10) (v 6)) (c 0)
    (eq (sr2lnkrexmLmd 15 (v 11) (v 7)) (c 0)
      (eq (sr2lnkrexmLmd 15 (v 14) (v 8)) (sr2lnkrexmLmd 15 (v 12) (v 8))
        (eq (sr2lnkrexmLdiv 15 (v 14) (v 8)) (sr2lnkrexmLmd 15 (v 13) (v 9)) (c 0) (c 1))
        (c 1))
      (c 1))
    (c 1)

/-- `σ(c)` at env length 15. -/
def sr2lake3SgE : Sr2lnkrexE :=
  red .sum (v 3) (c 0) (sr2lake3XE (add (v 4) (add (mul (v 10) (v 3)) (v 15))) (v 3))

/-- **TOFF**: env `[H, PB, i]`, header levels `3 … 9`. -/
def sr2lake3ToffE : Sr2lnkrexE :=
  sr2lake3Pre 0 0 7
    (eq (v 2) (c 0) (c 0)
      (lett (sub (v 2) (c 1))
        (lett (sr2lnkrexmLdiv 11 (v 10) (v 6))
          (lett (sr2lnkrexmLdiv 12 (v 11) (v 7))
            (lett (sr2lnkrexmLdiv 13 (v 12) (v 8))
              (lett (sr2lnkrexmLdiv 14 (v 13) (v 9))
                (add (ld (add (v 5) (v 10))) (mul sr2lake3OkE (pow2 sr2lake3SgE)))))))))

/-- The TOFF header `[WT, REL, A, 17^dZ, 17^dX, labT, labS]`. -/
def sr2lake3ToffH (lay : Sr2lakLay) (REL A : ℕ) : List ℕ :=
  [lay.FT + lay.OT, REL, A, 17 ^ lay.dZ, 17 ^ lay.dX, lay.labT, lay.labS]

/-- The word bound of TOFF. -/
def sr2lake3ToffB (lay : Sr2lakLay) (S : ℕ) : ℕ :=
  S + 16 * (sr2lagNTb lay * 2 ^ (lay.FT + lay.OT) + sr2lagNTb lay + sr2lake4W lay +
    17 ^ lay.dX + 17 ^ lay.dZ + lay.labS + lay.labT + 4)

/-- The time bound of TOFF. -/
def sr2lake3ToffT (lay : Sr2lakLay) : ℕ :=
  12 * sr2lnkrexmLdT (sr2lagNTb lay) (sr2lagNTb lay) + 400 * (lay.FT + lay.OT) + 4000

section Rule

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay)

theorem sr2lake3_okE_val (cc Z X LT LS : ℕ) (hZ : Z = 17 ^ lay.dZ) (hX : X = 17 ^ lay.dX)
    (hLT : LT = lay.labT) (hLS : LS = lay.labS) :
    (if cc % Z = 0 then
      (if cc / Z % X = 0 then
        (if cc / Z / X / LT / LS % LT = cc / Z / X % LT then
          (if cc / Z / X / LT / LS / LT = cc / Z / X / LT % LS then 0 else 1) else 1) else 1)
      else 1) = (sr2lake4Ok (lay := lay) cc).toNat := by
  subst hZ hX hLT hLS
  show _ = (sr2lagTbOK (sr2lagTbOf lay cc)).toNat
  unfold sr2lagTbOK sr2lagTbOf
  by_cases h1 : cc % 17 ^ lay.dZ = 0 <;> by_cases h2 : cc / 17 ^ lay.dZ % 17 ^ lay.dX = 0 <;>
    by_cases h3 : cc / 17 ^ lay.dZ / 17 ^ lay.dX / lay.labT / lay.labS % lay.labT =
      cc / 17 ^ lay.dZ / 17 ^ lay.dX % lay.labT <;>
    by_cases h4 : cc / 17 ^ lay.dZ / 17 ^ lay.dX / lay.labT / lay.labS / lay.labT =
      cc / 17 ^ lay.dZ / 17 ^ lay.dX / lay.labT % lay.labS <;>
    simp [h1, h2, h3, h4, beq_eq_decide]

set_option maxHeartbeats 8000000 in
/-- **The TOFF rule.** -/
theorem sr2lake3_toffE {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {H REL A i : ℕ}
    (hH : ∀ s < 7, ν (H + s) = ((sr2lake3ToffH lay REL A).getD s 0 : ℤ) ∧ H + s < PB)
    (hPS : PB ≤ S) (hSW : (S : ℤ) ≤ W)
    (hrel : ∀ c < sr2lagNTb lay, ∀ k < lay.FT + lay.OT,
      ν (REL + c * (lay.FT + lay.OT) + k) = (sr2lake4Rel φ c k : ℤ) ∧
        REL + c * (lay.FT + lay.OT) + k < PB)
    (hRP : REL ≤ PB) (htoff : ∀ c < i, ν (A + c) = (sr2lake4Toff φ c : ℤ)) (hA : A + i ≤ PB)
    (hi : i ≤ sr2lagNTb lay) (hW : ((sr2lake3ToffB lay S : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν sr2lake3ToffE [H, PB, i] (sr2lake4Toff φ i) (sr2lake3ToffT lay) := by
  set WT := lay.FT + lay.OT with hWT
  set n := sr2lagNTb lay with hn
  set Z := 17 ^ lay.dZ with hZ
  set X := 17 ^ lay.dX with hX
  set LT := lay.labT with hLT
  set LS := lay.labS with hLS
  set B := n * 2 ^ WT + n + sr2lake4W lay + X + Z + LS + LT with hB
  have hW' : ((S + 16 * (B + 4) : ℕ) : ℤ) ≤ W := hW
  clear_value B WT n Z X LT LS
  have hnB : 2 * n ≤ B := by
    have : n ≤ n * 2 ^ WT := Nat.le_mul_of_pos_right _ (by positivity)
    omega
  have hWn : ∀ x : ℕ, x ≤ S + 16 * (B + 4) → (x : ℤ) ≤ W := fun x hx =>
    le_trans (Int.ofNat_le.mpr hx) hW'
  have hW1 : (1 : ℤ) ≤ W := hWn 1 (by omega)
  have hWTW : WT ≤ sr2lake4W lay := by unfold sr2lake4W; omega
  have hHS : H + 7 ≤ S := by have := (hH 6 (by norm_num)).2; omega
  refine Sr2lnkrexG.mono (t := sr2lake3ToffT lay - 560 + 80 * 7) ?_
    (by unfold sr2lake3ToffT; omega)
  refine Sr2lnkrexG.pre (kH := 0) (H := H) (fun s => (sr2lake3ToffH lay REL A).getD s 0) hSW 7 0
    [H, PB, i] (by simp) rfl (by simpa using hHS) (fun s hs => ?_) ?_
  · obtain ⟨h1, h2⟩ := hH s hs
    refine ⟨by simpa using h1, Or.inl (by simpa using h2), hWn _ ?_⟩
    simp only [Nat.zero_add]
    interval_cases s <;> simp [sr2lake3ToffH] <;> omega
  have he : [H, PB, i] ++ (List.range 7).map (fun s => (sr2lake3ToffH lay REL A).getD (0 + s) 0) =
      [H, PB, i, WT, REL, A, Z, X, LT, LS] := by
    simp [List.range_succ, sr2lake3ToffH, hWT, hZ, hX, hLT, hLS]
  rw [he]
  have V : ∀ (e : List ℕ) (k y : ℕ), k < e.length → e.getD k 0 = y → (y : ℤ) ≤ W →
      Sr2lnkrexG W S PB D ν (.v k) e y 15 := fun e k y h1 h2 h3 => Sr2lnkrexG.vat h1 h2 h3
  set e0 : List ℕ := [H, PB, i, WT, REL, A, Z, X, LT, LS] with he0
  have hiW := hWn i (by omega)
  have v2 := V e0 2 i (by simp [he0]) rfl hiW
  have c0 := Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e0)
    (n := 0) (hWn 0 (by omega))
  suffices hq : ¬ i = 0 → Sr2lnkrexG W S PB D ν
      (lett (sub (v 2) (c 1))
        (lett (sr2lnkrexmLdiv 11 (v 10) (v 6))
          (lett (sr2lnkrexmLdiv 12 (v 11) (v 7))
            (lett (sr2lnkrexmLdiv 13 (v 12) (v 8))
              (lett (sr2lnkrexmLdiv 14 (v 13) (v 9))
                (add (ld (add (v 5) (v 10))) (mul sr2lake3OkE (pow2 sr2lake3SgE))))))))
      e0 (sr2lake4Toff φ i) (sr2lake3ToffT lay - 700) by
    have h := Sr2lnkrexG.eq (p := Sr2lnkrexE.c 0) v2 c0 (vp := 0) (tp := 10)
      (fun _ => Sr2lnkrexG.c (hWn 0 (by omega))) hq
    have e : (if i = 0 then 0 else sr2lake4Toff φ i) = sr2lake4Toff φ i := by
      split_ifs with h0
      · subst h0; simp [sr2lake4Toff]
      · rfl
    rw [e] at h
    exact h.mono (by unfold sr2lake3ToffT; simp only [max_def]; split_ifs <;> omega)
  intro hne
  -- the case `i ≥ 1`
  have hn0 : 0 < n := by omega
  obtain ⟨hS1, hT1, hSn, hTn, hXn, hZn⟩ := sr2lake3_ntb_fac (lay := lay) (by rw [← hn]; exact hn0)
  simp only [← hLS, ← hLT, ← hX, ← hZ, ← hn] at hS1 hT1 hSn hTn hXn hZn
  have hZ1 : 1 ≤ Z := by rw [hZ]; exact Nat.one_le_pow _ _ (by norm_num)
  have hX1 : 1 ≤ X := by rw [hX]; exact Nat.one_le_pow _ _ (by norm_num)
  set cc := i - 1 with hcc
  have hcn : cc < n := by omega
  have s1 := Sr2lnkrexG.sub v2 (Sr2lnkrexG.c (env := e0) (n := 1) hW1)
  rw [← hcc] at s1
  have hccW := hWn cc (by omega)
  set e1 := e0 ++ [cc] with he1
  set l1 := cc / Z with hl1
  set l2 := l1 / X with hl2
  set l3 := l2 / LT with hl3
  set l4 := l3 / LS with hl4
  have hl1n : l1 ≤ n := le_trans (Nat.div_le_self _ _) hcn.le
  have hl2n : l2 ≤ n := le_trans (Nat.div_le_self _ _) hl1n
  have hl3n : l3 ≤ n := le_trans (Nat.div_le_self _ _) hl2n
  have hl4n : l4 ≤ n := le_trans (Nat.div_le_self _ _) hl3n
  have hT : ∀ x y : ℕ, x ≤ n → y ≤ n → sr2lnkrexmLdT x y ≤ sr2lnkrexmLdT n n :=
    fun x y hx hy => sr2lnkrexm_ldT_mono hx hy
  have d1 := Sr2lnkrexG.ldiv (env := e1) (ℓ := 11) (by simp [he1, he0])
    (V e1 10 cc (by simp [he1, he0]) rfl hccW)
    (V (e1 ++ [cc]) 6 Z (by simp [he1, he0]) rfl (hWn Z (by omega))) hZ1 (hWn _ (by omega))
  rw [← hl1] at d1
  set e2 := e1 ++ [l1] with he2
  have d2 := Sr2lnkrexG.ldiv (env := e2) (ℓ := 12) (by simp [he2, he1, he0])
    (V e2 11 l1 (by simp [he2, he1, he0]) rfl (hWn _ (by omega)))
    (V (e2 ++ [l1]) 7 X (by simp [he2, he1, he0]) rfl (hWn X (by omega))) hX1 (hWn _ (by omega))
  rw [← hl2] at d2
  set e3 := e2 ++ [l2] with he3
  have d3 := Sr2lnkrexG.ldiv (env := e3) (ℓ := 13) (by simp [he3, he2, he1, he0])
    (V e3 12 l2 (by simp [he3, he2, he1, he0]) rfl (hWn _ (by omega)))
    (V (e3 ++ [l2]) 8 LT (by simp [he3, he2, he1, he0]) rfl (hWn LT (by omega))) hT1
    (hWn _ (by omega))
  rw [← hl3] at d3
  set e4 := e3 ++ [l3] with he4
  have d4 := Sr2lnkrexG.ldiv (env := e4) (ℓ := 14) (by simp [he4, he3, he2, he1, he0])
    (V e4 13 l3 (by simp [he4, he3, he2, he1, he0]) rfl (hWn _ (by omega)))
    (V (e4 ++ [l3]) 9 LS (by simp [he4, he3, he2, he1, he0]) rfl (hWn LS (by omega))) hS1
    (hWn _ (by omega))
  rw [← hl4] at d4
  set e5 := e4 ++ [l4] with he5
  have hl5 : e5.length = 15 := by simp [he5, he4, he3, he2, he1, he0]
  have g5 : ∀ k, k < 15 → ∀ y : ℕ, (e5 ++ [y]).getD k 0 = e5.getD k 0 := fun k hk _ =>
    sr2lnkrexm_getD_left _ (by rw [hl5]; exact hk)
  -- the lmd's of OK
  have MD : ∀ (ka kb x y : ℕ), ka < 15 → kb < 15 → e5.getD ka 0 = x → e5.getD kb 0 = y →
      x ≤ n → y ≤ n → 1 ≤ y →
      Sr2lnkrexG W S PB D ν (sr2lnkrexmLmd 15 (v ka) (v kb)) e5 (x % y)
        (sr2lnkrexmLdT n n + 200) := by
    intro ka kb x y hka hkb ex ey hx hy hy1
    have := Sr2lnkrexG.lmd (env := e5) (ℓ := 15) hl5 (V e5 ka x (by rw [hl5]; exact hka) ex (hWn x (by omega)))
      (V (e5 ++ [x]) kb y (by rw [List.length_append, hl5]; simp; omega) (by rw [sr2lnkrexm_getD_left _ (by omega), ey])
        (hWn y (by omega))) hy1 (hWn _ (by omega))
    exact this.mono (by have := hT x y hx hy; omega)
  have m1 := MD 10 6 cc Z (by norm_num) (by norm_num) rfl rfl hcn.le hZn hZ1
  have m2 := MD 11 7 l1 X (by norm_num) (by norm_num) rfl rfl hl1n hXn hX1
  have m3 := MD 14 8 l4 LT (by norm_num) (by norm_num) rfl rfl hl4n hTn hT1
  have m4 := MD 12 8 l2 LT (by norm_num) (by norm_num) rfl rfl hl2n hTn hT1
  have m5 := MD 13 9 l3 LS (by norm_num) (by norm_num) rfl rfl hl3n hSn hS1
  have dv := Sr2lnkrexG.ldiv (env := e5) (ℓ := 15) hl5
    (V e5 14 l4 (by omega) rfl (hWn _ (by omega)))
    (V (e5 ++ [l4]) 8 LT (by simp [hl5]) (by rw [sr2lnkrexm_getD_left _ (by omega)]; rfl)
      (hWn LT (by omega))) hT1 (hWn _ (by omega))
  have C : ∀ m : ℕ, m ≤ 1 → Sr2lnkrexG W S PB D ν (.c m) e5 m 10 := fun m hm =>
    Sr2lnkrexG.c (hWn m (by omega))
  have q4 := Sr2lnkrexG.eq dv m5 (fun _ => C 0 (by omega)) (fun _ => C 1 le_rfl)
  have q3 := Sr2lnkrexG.eq m3 m4 (fun _ => q4) (fun _ => C 1 le_rfl)
  have q2 := Sr2lnkrexG.eq m2 (C 0 (by omega)) (fun _ => q3) (fun _ => C 1 le_rfl)
  have q1 := Sr2lnkrexG.eq m1 (C 0 (by omega)) (fun _ => q2) (fun _ => C 1 le_rfl)
  have hok : Sr2lnkrexG W S PB D ν sr2lake3OkE e5 (sr2lake4Ok (lay := lay) cc).toNat
      (6 * sr2lnkrexmLdT n n + 2000) := by
    have e := sr2lake3_okE_val (lay := lay) cc Z X LT LS hZ hX hLT hLS
    rw [← e]
    refine q1.mono ?_
    have := hT l4 LT hl4n hTn
    simp only [max_def]; split_ifs <;> omega
  -- σ
  have hsum := Sr2lnkrexG.sum (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e5)
    (fun k => (sr2lake3X φ cc k).toNat) (V e5 3 WT (by omega) rfl (hWn WT (by omega)))
    (by have := hWn (WT + 1) (by omega); push_cast at this; exact this) (tb := 250)
    (b := sr2lake3XE (add (v 4) (add (mul (v 10) (v 3)) (v 15))) (v 3)) (fun j hj => ?_) ?_
  rotate_left
  · obtain ⟨r1, r2⟩ := hrel cc hcn j hj
    set e6 := e5 ++ [j] with he6
    have hRS : REL + cc * WT + j < S := by omega
    have vR := V e6 4 REL (by simp [he6, hl5]) (by rw [he6, g5 4 (by norm_num) j]; rfl)
      (hWn REL (by omega))
    have vc := V e6 10 cc (by simp [he6, hl5]) (by rw [he6, g5 10 (by norm_num) j]; rfl) hccW
    have vW := V e6 3 WT (by simp [he6, hl5]) (by rw [he6, g5 3 (by norm_num) j]; rfl)
      (hWn WT (by omega))
    have vj := V e6 15 j (by simp [he6, hl5]) (by
      rw [he6, List.getD_append_right _ _ _ _ (le_of_eq hl5)]; simp [hl5]) (hWn j (by omega))
    have mm := Sr2lnkrexG.mul vc vW (hWn _ (by omega))
    have a1 := Sr2lnkrexG.add mm vj (hWn _ (by omega))
    have a2 := Sr2lnkrexG.add vR a1 (hWn _ (by omega))
    rw [← Nat.add_assoc] at a2
    have hrl := sr2lake3_rel_le φ cc j
    have x := Sr2lnkrexG.xE a2 vW hRS (Or.inl r2) _ r1 (hWn _ (by omega))
      (b := sr2lake3X φ cc j) (by simp [sr2lake3X, hWT]) hW1
    exact x.mono (by omega)
  · rw [sr2lake3_sum_toNat, hWT, ← sr2lake3_sg_eq]
    exact hWn _ (by have := sr2lake3_sg_le φ cc; omega)
  rw [sr2lake3_sum_toNat, hWT, ← sr2lake3_sg_eq] at hsum
  have hsg := sr2lake3_sg_le φ cc
  rw [← hWT] at hsg
  have h2le : 2 ^ sr2lake4Sg φ cc ≤ 2 ^ WT := Nat.pow_le_pow_right (by norm_num) hsg
  have h2n : 2 ^ WT ≤ n * 2 ^ WT := Nat.le_mul_of_pos_left _ hn0
  have pw := Sr2lnkrexG.pow2 hsum (hWn _ (by omega))
  have hokle : (sr2lake4Ok (lay := lay) cc).toNat ≤ 1 := Bool.toNat_le _
  have mo := Sr2lnkrexG.mul hok pw (hWn _ (by
    have : (sr2lake4Ok (lay := lay) cc).toNat * 2 ^ sr2lake4Sg φ cc ≤ 2 ^ WT := by
      calc _ ≤ 1 * 2 ^ sr2lake4Sg φ cc := Nat.mul_le_mul_right _ hokle
        _ ≤ 2 ^ WT := by omega
    omega))
  -- `A[c]`
  have htl := sr2lake3_toff_le φ cc
  rw [← hWT] at htl
  have htc : sr2lake4Toff φ cc ≤ n * 2 ^ WT :=
    le_trans htl (Nat.mul_le_mul_right _ hcn.le)
  have aA := Sr2lnkrexG.add (V e5 5 A (by omega) rfl (hWn A (by omega)))
    (V e5 10 cc (by omega) rfl hccW) (hWn _ (by omega))
  have lA := Sr2lnkrexG.ldv aA (by omega) (Or.inl (by omega)) (htoff cc (by omega))
    (hWn _ (by omega))
  have hval : sr2lake4Toff φ cc + (sr2lake4Ok (lay := lay) cc).toNat * 2 ^ sr2lake4Sg φ cc =
      sr2lake4Toff φ i := by
    rw [show i = cc + 1 by omega, sr2lake3_toff_succ]
    cases sr2lake4Ok (lay := lay) cc <;> simp
  have htoffi : sr2lake4Toff φ i ≤ n * 2 ^ WT :=
    le_trans (by rw [hWT]; exact sr2lake3_toff_le φ i) (Nat.mul_le_mul_right _ hi)
  have top := Sr2lnkrexG.add lA mo (by rw [hval]; exact hWn _ (by omega))
  rw [hval] at top
  refine (Sr2lnkrexG.lett s1 (Sr2lnkrexG.lett d1 (Sr2lnkrexG.lett d2 (Sr2lnkrexG.lett d3
    (Sr2lnkrexG.lett d4 top))))).mono ?_
  have := hT cc Z hcn.le hZn
  have := hT l1 X hl1n hXn
  have := hT l2 LT hl2n hTn
  have := hT l3 LS hl3n hSn
  have : WT * (250 + 50) = 300 * WT := by ring
  unfold sr2lake3ToffT
  rw [← hn, ← hWT]
  have := hsg
  omega

end Rule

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
# W16(a) affine kind RAM, wTups: the TOFF fill procedure (`ModSr2LayAffineKindRamTuToffM`)

Prefix `sr2lake3`. **`sr2lake3_toff_meets`**: the call-fill loop `sr2lake3FillBody q` at `p`, with the
TOFF expression procedure `sr2lake3XBody iDiv iPow iLog sr2lake3ToffE` at `q`, called with args
`[A, NTb + 1, H, PB]`, header `sr2lake3ToffH lay REL A` at `H` (`H + 7 ≤ A`), the REL table at
`REL` (`RelEnd ≤ A`), writes `TOFF[c] = sr2lake4Toff φ c` at `A + c` for `c ≤ NTb`, and keeps every
other cell below `PB`. Scratch block `[PB, PB + sr2lake3ToffD)`. Time `sr2lake3ToffRT lay`.
Shared by the affine wTups and wEdges packages.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The scratch block of the TOFF expression procedure. -/
def sr2lake3ToffD : ℕ := 3 + sr2lnkrexDep sr2lake3ToffE

/-- The time of the TOFF fill. -/
def sr2lake3ToffRT (lay : Sr2lakLay) : ℕ :=
  sr2lake3FillT (sr2lagNTb lay + 1) (sr2lake3ToffT lay + 40)

theorem sr2lake3_rel_addr_lt {REL n WT c k : ℕ} (hc : c < n) (hk : k < WT) :
    REL + c * WT + k < REL + n * WT := by
  have : c * WT + k < n * WT := by
    calc c * WT + k < c * WT + WT := by omega
      _ = (c + 1) * WT := by ring
      _ ≤ n * WT := Nat.mul_le_mul_right _ hc
  omega

/-- **The TOFF fill.** -/
theorem sr2lake3_toff_meets {lim : Limits} {P : Program} {p d q iDiv iPow iLog : ℕ}
    (hp : P[p]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lake3XBody iDiv iPow iLog sr2lake3ToffE))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {lay : Sr2lakLay} (φ : Sr2lakDig lay)
    {μ : ℕ → ℤ} {H REL A PB : ℕ}
    (hH : ∀ s < 7, μ (H + s) = ((sr2lake3ToffH lay REL A).getD s 0 : ℤ)) (hHA : H + 7 ≤ A)
    (hrel : Sr2lake4RelAt μ REL φ) (hRA : sr2lake4RelEnd lay REL ≤ A)
    (hAP : A + sr2lagNTb lay + 1 ≤ PB) (hsp : PB + sr2lake3ToffD ≤ lim.space)
    (hW : ((sr2lake3ToffB lay lim.space : ℕ) : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 1 < lim.depth) :
    Meets lim P p d [(A : ℤ), ((sr2lagNTb lay + 1 : ℕ) : ℤ), (H : ℤ), (PB : ℤ)] μ
      (sr2lake3ToffRT lay) fun r μ' => r = 0 ∧
        (∀ c ≤ sr2lagNTb lay, μ' (A + c) = (sr2lake4Toff φ c : ℤ)) ∧
        ∀ x < PB, (x < A ∨ A + sr2lagNTb lay + 1 ≤ x) → μ' x = μ x := by
  have hm := sr2lake3FillX_meets (D := sr2lake3ToffD) (t := sr2lake3ToffT lay) hp hq hdiv hpow
    hlog (μ := μ) (A := A) (n := sr2lagNTb lay + 1) (H := H) (PB := PB)
    (fun i => sr2lake4Toff φ i) (by omega) le_rfl hsp hsw hd (fun i hi μc h1 h2 => ?_)
  · refine hm.mono le_rfl fun r μ' ⟨h1, h2, h3⟩ => ⟨h1, fun c hc => h2 c (by omega),
      fun x hx hx' => h3 x hx (by omega)⟩
  have hin : ∀ x < PB, sr2lnkrtEdIn PB [(H : ℤ), (PB : ℤ), (i : ℤ)] μc x = μc x :=
    fun x hx => sr2lake3_edIn_lt hx
  refine sr2lake3_toffE (H := H) (REL := REL) (A := A) (i := i) (PB := PB) φ (fun s hs => ?_) (by omega) hsw (fun c hc k hk => ?_)
    (by unfold sr2lake4RelEnd at hRA; omega) (fun c hc => ?_) (by omega) (by omega) hW
  · rw [hin _ (by omega), h2 _ (by omega) (Or.inl (by omega))]
    exact ⟨hH s hs, by omega⟩
  · have hlt := sr2lake3_rel_addr_lt (REL := REL) hc hk
    unfold sr2lake4RelEnd sr2lake4WT at hRA
    rw [hin _ (by omega), h2 _ (by omega) (Or.inl (by omega))]
    exact ⟨hrel.1 c hc k hk, by omega⟩
  · rw [hin _ (by omega), h1 c hc]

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
# Shared-rows 2.8532298: the engine run-sum of one outer bin (`ModSr2LayCoreRun`)

Proves `sr2lc_runsum` (`ModSr2LayCoreStubs`) as `sr2lc_runsum_done`. For one outer bin `o`, the
raw answer of the cyclic product of `sr2lcRestr inst π F o` (inner bins, class phases) at a read
whose point lies in `o` is the own bucket plus the foreign records `sr2lcFor`.

Only the frame facts `phi_on` and `phi_fun` are used (through `sr2lcr_runSum`,
`ModSr2LayCoreRunMath`), plus the decoder hypothesis `hdec`; no route `(bin, mid) ↦ row`.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Light

/-- A `Fin` value is determined by its quotient and remainder. -/
lemma sr2lcr_fin_eq_of_divmod {n M : ℕ} {x y : Fin n} (h1 : x.val / M = y.val / M)
    (h2 : x.val % M = y.val % M) : x = y :=
  Fin.ext (by rw [← Nat.div_add_mod x.val M, ← Nat.div_add_mod y.val M, h1, h2])

/-- Donors of the restricted instance: enabled in `inst` and in outer bin `o`. -/
lemma sr2lcr_restr_ne {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w}
    {π : Fin numJ → Fin nP} {F : Sr2lcFrame numR numJ nP} {o : ℕ} {v : Fin numR} {j : Fin numJ} :
    ((sr2lcRestr inst π F o).L v j).Nonempty ↔
      (inst.L v j).Nonempty ∧ (F.bin (v, π j)).val / F.dims.ACU ^ F.t = o := by
  simp only [sr2lcRestr]
  split_ifs with hb
  · exact ⟨fun h => ⟨h, hb⟩, fun h => h.1⟩
  · simp [hb]

/-- The restricted donor set equals `inst.L` inside outer bin `o`. -/
lemma sr2lcr_restr_L {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w}
    {π : Fin numJ → Fin nP} {F : Sr2lcFrame numR numJ nP} {o : ℕ} {v : Fin numR} {j : Fin numJ}
    (hb : (F.bin (v, π j)).val / F.dims.ACU ^ F.t = o) :
    (sr2lcRestr inst π F o).L v j = inst.L v j := by
  simp only [sr2lcRestr, hb, ite_true]

theorem sr2lcr_main {numR numI numJ w nP nR : ℕ} {menu : List (List IncFactor × ℕ)}
    {inst : SrListInst numR numI numJ w} {π : Fin numJ → Fin nP} {F : Sr2lcFrame numR numJ nP}
    (hF : Sr2lcFrameOK menu inst π F) (h : 0 < F.dims.ACU ^ F.t) (o : ℕ)
    (ξ : ℕ → ZMod (2 ^ w)) (decodeMid : Fin F.nMid → Option (Fin numJ))
    (hdec : ∀ v j, (inst.L v j).Nonempty → (F.bin (v, π j)).val / F.dims.ACU ^ F.t = o →
      decodeMid (F.mid v j) = some j)
    (p : ℕ → Fin nP) (hp : ∀ j : Fin numJ, p j.val = π j)
    (readBlock : Fin nR → Fin numR) (readI : Fin nR → Fin numI) (readD : Fin nR → ZMod (2 ^ w))
    (Bd PHI X_OUT Y_OUT Z_OUT : ℕ) (r : Fin nR) (a : Fin nP)
    (ho : (F.bin (readBlock r, a)).val / F.dims.ACU ^ F.t = o) :
    let x := srCyclicMenuIncInst F.ent F.t F.Φ (sr2lcRestr inst π F o) π (sr2lcInner F h) F.row
      (fun P => ξ (F.cls P).val) F.mid decodeMid Bd PHI X_OUT Y_OUT Z_OUT
    srCyclicRawAnswer x (sr2lcInner F h) F.row (fun P => ξ (F.cls P).val) readBlock readI readD
        r a =
      ((bucketCount (srInstSolSet inst readBlock readI readD) p r a : ℤ),
        (bucketSum (srInstSolSet inst readBlock readI readD) p r a : ℤ)) +
      (((sr2lcFor inst π F ξ (readBlock r) (readI r) (readD r) a).card : ℤ),
        ((∑ q ∈ sr2lcFor inst π F ξ (readBlock r) (readI r) (readD r) a, q.2.1.val : ℕ) : ℤ)) := by
  intro x
  have hdec' : ∀ b j, ((sr2lcRestr inst π F o).L b j).Nonempty → decodeMid (F.mid b j) = some j :=
    fun b j hne => hdec b j (sr2lcr_restr_ne.mp hne).1 (sr2lcr_restr_ne.mp hne).2
  have key := sr2lcr_runSum F.ent F.t F.Φ (sr2lcRestr inst π F o) π (sr2lcInner F h) F.row
    (fun P => ξ (F.cls P).val) F.mid decodeMid hdec' readBlock readI readD Bd PHI X_OUT Y_OUT Z_OUT
    hF.nI le_rfl hF.nMid hF.nRow (pow_pos hF.pos.2.2.2.2.1 _) (pow_pos hF.pos.2.2.2.2.2 _)
    (by
      intro x' nABU nCU b j hne
      have hne' := (sr2lcr_restr_ne.mp hne).1
      exact ⟨hF.phi_on b j hne', fun row hrow hac => (hF.phi_fun b j hne' row hrow hac.symm).symm⟩) r a
  refine key.trans ?_
  set pR := (readBlock r, a) with hpR
  set f : Fin numR × Fin numJ → ℤ × ℤ := fun bj =>
    ∑ _l ∈ (inst.L bj.1 bj.2).filter (fun l =>
        readD r + (l - ξ (F.cls (bj.1, π bj.2)).val + ξ (F.cls pR).val) = inst.T (readI r) bj.2),
      ((1 : ℤ), (bj.2.val : ℤ)) with hf
  set S := Finset.univ.filter (fun bj : Fin numR × Fin numJ =>
    (inst.L bj.1 bj.2).Nonempty ∧ F.bin (bj.1, π bj.2) = F.bin pR ∧
      F.row (bj.1, π bj.2) = F.row pR) with hS
  have hbin_o : ∀ bj : Fin numR × Fin numJ, F.bin (bj.1, π bj.2) = F.bin pR →
      (F.bin (bj.1, π bj.2)).val / F.dims.ACU ^ F.t = o := fun bj hb => by rw [hb]; exact ho
  calc _ = ∑ bj ∈ S, f bj := by
        refine Finset.sum_congr ?_ ?_
        · ext bj; simp only [Finset.mem_filter, Finset.mem_univ, true_and, sr2lcr_restr_ne, S]
          constructor
          · rintro ⟨⟨hen, hb⟩, hin, hrow⟩
            exact ⟨hen, sr2lcr_fin_eq_of_divmod (hb.trans ho.symm) (congrArg Fin.val hin), hrow⟩
          · rintro ⟨hen, hb, hrow⟩
            exact ⟨⟨hen, hbin_o bj hb⟩, Fin.ext (by simp only [sr2lcInner, hb]), hrow⟩
        · intro bj hbj
          have hb := hbin_o bj (Finset.mem_filter.mp hbj).2.2.1
          rw [sr2lcr_restr_L hb]; rfl
    _ = _ := by
      rw [← Finset.sum_filter_add_sum_filter_not S (fun bj => (bj.1, π bj.2) = pR) f]
      congr 1
      · have hsub : ∑ bj ∈ S.filter (fun bj => (bj.1, π bj.2) = pR), f bj =
            ∑ j ∈ Finset.univ.filter (fun j : Fin numJ =>
                (inst.L (readBlock r) j).Nonempty ∧ π j = a), f (readBlock r, j) := by
          refine Finset.sum_bij (fun bj _ => bj.2) ?_ ?_ ?_ ?_
          · intro bj hbj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, pR, Prod.mk.injEq] at hbj ⊢
            exact ⟨hbj.2.1 ▸ hbj.1.1, hbj.2.2⟩
          · intro bj₁ hbj₁ bj₂ hbj₂ hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, pR, Prod.mk.injEq] at hbj₁ hbj₂
            exact Prod.ext (hbj₁.2.1.trans hbj₂.2.1.symm) hj
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact ⟨(readBlock r, j), Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.1, by simp [pR, hj.2]⟩,
                Prod.ext rfl hj.2⟩, rfl⟩
          · rintro ⟨b, j⟩ hbj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, pR, Prod.mk.injEq] at hbj
            rw [hbj.2.1]
        rw [hsub]
        have hterm : ∀ j : Fin numJ, π j = a →
            f (readBlock r, j) =
              if inst.T (readI r) j - readD r ∈ inst.L (readBlock r) j then
                ((1 : ℤ), (j.val : ℤ)) else 0 := by
          intro j hpa; dsimp only [f, pR]; rw [hpa]
          have hfilt_eq : (inst.L (readBlock r) j).filter (fun l =>
                readD r + (l - ξ (F.cls (readBlock r, a)).val + ξ (F.cls (readBlock r, a)).val) =
                  inst.T (readI r) j) =
              if inst.T (readI r) j - readD r ∈ inst.L (readBlock r) j then
                {inst.T (readI r) j - readD r} else ∅ := by
            split_ifs with hmem
            · ext l; simp only [Finset.mem_filter, Finset.mem_singleton, sub_add_cancel]
              exact ⟨fun ⟨_, heq⟩ => eq_sub_of_add_eq' heq,
                fun heq => ⟨heq ▸ hmem, by rw [heq, add_sub_cancel]⟩⟩
            · ext l
              simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, sub_add_cancel]
              intro hl heq; exact hmem ((eq_sub_of_add_eq' heq) ▸ hl)
          rw [hfilt_eq]; split_ifs <;> simp
        rw [Finset.sum_congr rfl fun j hj => hterm j (Finset.mem_filter.mp hj).2.2,
          ← Finset.sum_filter]
        have hset : (Finset.univ.filter (fun j : Fin numJ =>
              (inst.L (readBlock r) j).Nonempty ∧ π j = a)).filter
              (fun j => inst.T (readI r) j - readD r ∈ inst.L (readBlock r) j) =
            Finset.univ.filter (fun j : Fin numJ =>
              π j = a ∧ inst.T (readI r) j - readD r ∈ inst.L (readBlock r) j) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨⟨_, hpa⟩, hm⟩ => ⟨hpa, hm⟩, fun ⟨hpa, hm⟩ => ⟨⟨⟨_, hm⟩, hpa⟩, hm⟩⟩
        rw [hset]; unfold bucketCount bucketSum srInstSolSet
        have hfilt_img :
            ((Finset.univ.filter fun j : Fin numJ =>
                inst.T (readI r) j - readD r ∈ inst.L (readBlock r) j).image Fin.val).filter
                (fun u => p u = a) =
            (Finset.univ.filter fun j : Fin numJ =>
                π j = a ∧ inst.T (readI r) j - readD r ∈ inst.L (readBlock r) j).image Fin.val := by
          ext u; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨j, hj, rfl⟩, hpu⟩; exact ⟨j, ⟨(hp j).symm.trans hpu, hj⟩, rfl⟩
          · rintro ⟨j, ⟨hpa, hj⟩, rfl⟩; exact ⟨⟨j, hj, rfl⟩, (hp j).trans hpa⟩
        rw [hfilt_img, Finset.card_image_of_injective _ Fin.val_injective,
          Finset.sum_image (fun _ _ _ _ h => Fin.val_injective h)]
        ext <;> simp [Prod.fst_sum, Prod.snd_sum]
      · set For := sr2lcFor inst π F ξ (readBlock r) (readI r) (readD r) a with hFor
        have hcast : (((For.card : ℕ) : ℤ), (((∑ q ∈ For, q.2.1.val : ℕ)) : ℤ)) =
            ∑ q ∈ For, ((1 : ℤ), (q.2.1.val : ℤ)) := by
          ext <;> simp [Prod.fst_sum, Prod.snd_sum]
        rw [hcast, ← Finset.sum_fiberwise_of_maps_to
          (t := S.filter (fun bj => ¬ (bj.1, π bj.2) = pR))
          (g := fun q : Fin numR × Fin numJ × ZMod (2 ^ w) => (q.1, q.2.1)) ?maps]
        · refine Finset.sum_congr rfl fun bj hbj => ?_
          have hfib : For.filter (fun q => (q.1, q.2.1) = bj) =
              ((inst.L bj.1 bj.2).filter (fun l =>
                readD r + (l - ξ (F.cls (bj.1, π bj.2)).val + ξ (F.cls pR).val) =
                  inst.T (readI r) bj.2)).map
                ⟨fun l => (bj.1, bj.2, l), fun l₁ l₂ hl => by simpa using hl⟩ := by
            have hbS := Finset.mem_filter.mp hbj
            have hb := Finset.mem_filter.mp hbS.1
            ext ⟨v', j', l⟩
            simp only [Finset.mem_filter, Finset.mem_map, For,
              sr2lcFor, sr2lcEdges, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨⟨_, hl, heq⟩, rfl⟩
              exact ⟨l, ⟨hl, heq⟩, rfl⟩
            · rintro ⟨l', ⟨hl, heq⟩, he⟩
              change (bj.1, bj.2, l') = (v', j', l) at he
              simp only [Prod.mk.injEq] at he
              obtain ⟨rfl, rfl, rfl⟩ := he
              exact ⟨⟨⟨hb.2.1, hbS.2, hb.2.2.1, hb.2.2.2⟩, hl, heq⟩, rfl⟩
          rw [hfib, Finset.sum_map]; rfl
        · intro q hq
          simp only [For, sr2lcFor, sr2lcEdges, Finset.mem_filter, Finset.mem_univ,
            true_and] at hq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
          exact ⟨⟨hq.1.1, hq.1.2.2.1, hq.1.2.2.2⟩, hq.1.2.1⟩

/-- **`sr2lc_runsum` proved.** -/
theorem sr2lc_runsum_done : stub_pi% @sr2lc_runsum.stmt := @sr2lcr_main

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
**Memory of the sub-procedures.** Every sub-procedure reads the CSR, the pool map and its input
tables below its free pointer `BASE`, writes its output at `BASE` (or the buckets, for (D)), and
leaves everything else below `BASE` unchanged. Times are existential naturals with a real bound,
because they depend on the instance; the assembly bounds them by `Sr2lcFamOK.work`, `price`,
`isize` and `tlog`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## Common preconditions and the histogram format -/

/-- The CSR and the pool map lie below `BASE`. -/
structure Sr2lcmBase {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) (lim : Limits) (π : Fin numJ → Fin nP) (POOL BASE : ℕ) : Prop where
  room : Sr2Room csr lim BASE
  pool : ∀ j : Fin numJ, μ (POOL + j.val) = ((π j).val : ℤ)
  pool_below : POOL + numJ ≤ BASE

/-- **Folded read histogram** of row `v` against name `j` at order `2^{j₀}`: the reads `p` of row
`v` with `eD p − T(eI p, j) ≡ x (mod 2^{j₀})`. -/
def sr2lcmHist {numR numI numJ w : ℕ} (inst : SrListInst numR numI numJ w) (rd : Sr2lcRd numI w)
    (v : Fin numR) (j : Fin numJ) (j₀ : ℕ) (hj : j₀ ≤ w) (x : ZMod (2 ^ j₀)) : ℕ :=
  ((Finset.Ico (rd.eOff v.val) (rd.eOff (v.val + 1))).filter fun p =>
    reduceMod hj (rd.eD p - inst.T (rd.eI p) j) = x).card

/-- The histograms in memory at `HB`: one block of `2^w` words per `(v, j, j₀)`, at
`HB + ((v · numJ + j) · (w + 1) + j₀) · 2^w`, entry `x < 2^{j₀}`. -/
def Sr2lcmHistAt {numR numI numJ w : ℕ} (μ : ℕ → ℤ) (HB : ℕ) (inst : SrListInst numR numI numJ w)
    (rd : Sr2lcRd numI w) : Prop :=
  ∀ (v : Fin numR) (j : Fin numJ) (j₀ : ℕ) (hj : j₀ ≤ w) (x : ZMod (2 ^ j₀)),
    μ (HB + ((v.val * numJ + j.val) * (w + 1) + j₀) * 2 ^ w + x.val) =
      (sr2lcmHist inst rd v j j₀ hj x : ℤ)

/-! ## (H) Histograms -/

set_option linter.unusedVariables false in
/-- The product runs on tile `si` of a finite tile list (the kind's setup tiles,
`η`-inflated), which must cover the instance sizes. Time: the dense-product time
`N^{matrixCurve(tile) + ε} (2^w + 1)^{1+ε}` plus the fold `numR numJ (w + 1) 2^w`. -/
def sr2lcmH_hist.stmt (tiles : List (ℚ × ℚ × ℚ))
    (_hpos : ∀ s ∈ tiles, 0 < s.1 ∧ 0 < s.2.1 ∧ 0 < s.2.2) (ε : ℝ) (_hε : 0 < ε) (_ :
    ∃ (P : Program) (i : ℕ) (need : List ℕ → Need) (C : ℝ) (K : ℕ), 0 ≤ C ∧ PolyNeedN need ∧
      ∀ (R : Program) (lim : Limits) (dp N numR numI numJ w nP : ℕ)
        (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
        (π : Fin numJ → Fin nP) (POOL SLOTS HB si : ℕ) (hsi : si < tiles.length),
        2 ≤ N →
        numR ≤ srExpSizeExact N (tiles[si]).1 → numI ≤ srExpSizeExact N (tiles[si]).2.1 →
        numJ ≤ srExpSizeExact N (tiles[si]).2.2 →
        Sr2lcmBase csr lim π POOL HB →
        (need [N, numR, numI, numJ, 2 ^ w]).Ok lim HB dp →
        ∃ T : ℕ, (T : ℝ) ≤ C * (Real.log N + 1) ^ K *
            ((N : ℝ) ^ (matrixCurve ((tiles[si]).1 : ℝ) ((tiles[si]).2.1 : ℝ)
                ((tiles[si]).2.2 : ℝ) + ε) * (((2 ^ w : ℕ) : ℝ) + 1) ^ (1 + ε) +
              ((numR * numJ * (w + 1) * 2 ^ w : ℕ) : ℝ)) ∧
          Meets lim (P ++ R) i dp (sr2lcArgs csr N nP POOL SLOTS ++ [(HB : ℤ), (si : ℤ)]) μ T
            (fun _ μ' => Sr2lcmHistAt μ' HB inst (Sr2lcRd.ofCsr csr) ∧ ∀ a < HB, μ' a = μ a)) :
    Prop := True

/-! ## (C) Phase greedy -/

set_option linter.unusedVariables false in
/-- Class entries are bounded,
`pop < np` and `σ ≤ Smax`, so a mixed-radix table of size `np (Smax + 1)^nb` gives each tuple
index its class `κ`. The procedure writes class phases `ξ` at `BASE` (`F.nCls` words). They are
good for the `2 · #classes · (w + 1)` tests (`(κ, j₀)`, `j₀ ≤ w`).

Method (concise §3, joint_cost §3, phase_csr §2):
* weights `Dmax / pow2Ceil(Cand_κ)`, which costs a factor 2;
* an edge's cost at phase difference `Δ` is `Σ_{l ∈ L(donor)} H_{v,j,j₀}[Δ − l]`;
* classes are fixed in order, each to a value in `ZMod 2^w` minimizing the cost of its edges to
  earlier classes;
* `cls_ne` makes every edge's difference uniform, so the result is at most the mean.

Math: `sr2lc_phase_mean`; the old engine is `ModSrPhaseNative` / `ModSrRealPhase*`. -/
def sr2lcmC_phase.stmt (K0 nb : ℕ) (_ :
    ∃ (P : Program) (i : ℕ) (need : List ℕ → Need) (C : ℝ), 0 ≤ C ∧ PolyNeedN need ∧
      ∀ (R : Program) (lim : Limits) (dp N numR numI numJ w nP : ℕ)
        (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
        (π : Fin numJ → Fin nP) (POOL SLOTS OUT FEND EDG CLS EEND HB BASE np Smax : ℕ)
        (menu : List (List IncFactor × ℕ)) (F : Sr2lcFrame numR numJ nP)
        (etup : Sr2lcEdge numR numJ nP → ℕ) (cls : List (ℕ × List ℕ)),
        Sr2lcmBase csr lim π POOL BASE →
        Sr2lcFrameOK menu inst π F →
        Sr2lcFrameLoc μ OUT FEND menu F → FEND ≤ BASE →
        Sr2lcEdgesLoc μ EDG CLS nb EEND inst π F etup cls → EEND ≤ BASE →
        Sr2lcmHistAt μ HB inst (Sr2lcRd.ofCsr csr) → HB + numR * numJ * (w + 1) * 2 ^ w ≤ BASE →
        F.nCls ≤ N ^ K0 → nP ≤ N ^ K0 →
        (∀ κ ∈ cls, κ.1 < np ∧ ∀ σ ∈ κ.2, σ ≤ Smax) →
        (need [N, numR, numI, numJ, 2 ^ w, np, Smax]).Ok lim BASE dp →
        ∃ T : ℕ, (T : ℝ) ≤ C * ((sr2lcWork inst π (Sr2lcRd.ofCsr csr) F cls.length : ℝ) +
            (F.nCls : ℝ) + ((np * (Smax + 1) ^ nb : ℕ) : ℝ) +
            ((np * (Smax + 1) ^ nb : ℕ) : ℝ) *
              ((w + Nat.log2 (N * numR * numI * numJ + 1) + 1 : ℕ) : ℝ)) ∧
          Meets lim (P ++ R) i dp
            (sr2lcArgs csr N nP POOL SLOTS ++
              [(OUT : ℤ), (EDG : ℤ), (CLS : ℤ), (HB : ℤ), (BASE : ℤ), (np : ℤ), (Smax : ℤ)]) μ T
            (fun _ μ' => ∃ ξ : ℕ → ZMod (2 ^ w), Sr2lcPhasesAt μ' BASE F.nCls ξ ∧
              Sr2lcPhaseGood inst π F (Sr2lcRd.ofCsr csr) etup cls ξ
                (2 * cls.dedup.length * (w + 1)) ∧
              ∀ a < BASE, μ' a = μ a)) :
    Prop := True

/-! ## (D) Products per outer bin -/

set_option linter.unusedVariables false in
/-- The pack may be a new body (`packBody`, with helper
bodies `helpers` at `iH`). Its time counts the listed donors' records instead of all of
`L_VAL`. Use: `inst' = sr2lcRestr inst π F o`, with the donors of outer bin `o`. -/
def sr2lcmD_callSub.stmt (_ :
    ∃ (packBody : ℕ → Stmt) (helpers : List Stmt), ∀ {lim : Limits} {P_IP R : Program}
      {dp iPack iIP iExtract iH : ℕ} {T_IP : List ℕ → ℕ} {need_IP : List ℕ → Need}
      (_hIP : SolvesN incProdTask P_IP iIP T_IP need_IP)
      {nB numI nJ w nP nBin nRow nMid nR nQueries Bd : ℕ}
      (s : List IncFactor × ℕ) (t : ℕ) (Φ_block : List ℤ)
      {inst : SrListInst nB numI nJ w} {μ : ℕ → ℤ}
      (csr : SrListCsr inst μ)
      (inst' : SrListInst nB numI nJ w) (_hT' : inst'.T = inst.T)
      (_hL_val : ∀ p < csr.lOff (nB * nJ),
        0 ≤ μ (csr.L_VAL + p) ∧ μ (csr.L_VAL + p) < ((2 ^ w : ℕ) : ℤ))
      (pool : Fin nJ → Fin nP)
      (pointBin : Fin nB × Fin nP → Fin nBin)
      (pointFullRow : Fin nB × Fin nP → Fin nRow)
      (pointPhase : Fin nB × Fin nP → ZMod (2 ^ w))
      (leftMiddle : Fin nB → Fin nJ → Fin nMid)
      (decodeMid : Fin nMid → Option (Fin nJ))
      (readBlock : Fin nR → Fin nB) (readI : Fin nR → Fin numI) (readD : Fin nR → ZMod (2 ^ w))
      (qRead : Fin nQueries → Fin nR) (qPool : Fin nQueries → Fin nP)
      (donors : List (Fin nB × Fin nJ)) (_hnd : donors.Nodup)
      (_hen : ∀ bj : Fin nB × Fin nJ, bj ∈ donors ↔ (inst'.L bj.1 bj.2).Nonempty)
      (_hL' : ∀ bj ∈ donors, inst'.L bj.1 bj.2 = inst.L bj.1 bj.2)
      (ar : SrCyclicPackArena nB numI nJ w nP nBin nRow nMid nR nQueries donors.length
        (csr.lOff (nB * nJ)) (incMixDims s.1 s.2) t lim.space)
      (_hLV_eq : csr.L_VAL = ar.L_VAL) (_hLO_eq : csr.L_OFF = ar.L_OFF)
      (_hT_eq : csr.T_TAB = ar.T_TAB)
      (_hPack : (P_IP ++ R)[iPack]? = some (packBody iH))
      (_hHelp : ∀ q (hq : q < helpers.length), (P_IP ++ R)[iH + q]? = some (helpers[q]'hq))
      (_hExtract : (P_IP ++ R)[iExtract]? = some srExtractCyclicZBody)
      (_hdp : dp + 1 < lim.depth) (_hsw : (lim.space : ℤ) ≤ lim.word) (_hw4 : (4 : ℤ) ≤ lim.word)
      (_hQ4_w : ((4 * 2 ^ w : ℕ) : ℤ) ≤ lim.word)
      (_hBd_ge1 : 1 ≤ Bd) (_hBd_w : (Bd : ℤ) ≤ lim.word)
      (_hd_pos : 0 < (incMixDims s.1 s.2).BC ^ t ∧ 0 < (incMixDims s.1 s.2).AB ^ t ∧
        0 < (incMixDims s.1 s.2).AC ^ t ∧ 0 < (incMixDims s.1 s.2).ACU ^ t ∧
        0 < (incMixDims s.1 s.2).ABU ^ t ∧ 0 < (incMixDims s.1 s.2).CU ^ t)
      (_hnI : numI ≤ (incMixDims s.1 s.2).BC ^ t)
      (_hnBin : nBin ≤ (incMixDims s.1 s.2).ACU ^ t)
      (_hnMid : nMid ≤ (incMixDims s.1 s.2).AB ^ t * (incMixDims s.1 s.2).ABU ^ t)
      (_hnRow : nRow ≤ (incMixDims s.1 s.2).AC ^ t * (incMixDims s.1 s.2).CU ^ t)
      (_hsplit : IncPhiSplit (incMixUs s.1 s.2) (incMixDims s.1 s.2) Φ_block)
      (_hlenΦ : Φ_block.length =
        (incMixDims s.1 s.2).ACU * (incMixDims s.1 s.2).ABU * (incMixDims s.1 s.2).CU)
      (_hbinΦ : ∀ v ∈ Φ_block, v = 0 ∨ v = 1)
      (_hPOOL : ∀ j : Fin nJ, μ (ar.POOL + j.val) = ((pool j).val : ℤ))
      (_hPB : ∀ (b : Fin nB) (a : Fin nP),
        μ (ar.POINT_BIN + b.val * nP + a.val) = ((pointBin (b, a)).val : ℤ))
      (_hPR : ∀ (b : Fin nB) (a : Fin nP),
        μ (ar.POINT_ROW + b.val * nP + a.val) = ((pointFullRow (b, a)).val : ℤ))
      (_hPP : ∀ (b : Fin nB) (a : Fin nP),
        μ (ar.POINT_PHASE + b.val * nP + a.val) = ((pointPhase (b, a)).val : ℤ))
      (_hLM : ∀ (b : Fin nB) (j : Fin nJ),
        μ (ar.LEFT_MID + b.val * nJ + j.val) = ((leftMiddle b j).val : ℤ))
      (_hDON : ∀ k (hk : k < donors.length),
        μ (ar.DONORS + 2 * k) = ((donors[k]'hk).1.val : ℤ) ∧
          μ (ar.DONORS + 2 * k + 1) = ((donors[k]'hk).2.val : ℤ))
      (_hDEC : ∀ mid : Fin nMid, μ (ar.DECODE + mid.val) =
        match decodeMid mid with | some j => (j.val : ℤ) | none => -1)
      (_hQR : ∀ q : Fin nQueries, μ (ar.Q_READ + q.val) = ((qRead q).val : ℤ))
      (_hQP : ∀ q : Fin nQueries, μ (ar.Q_POOL + q.val) = ((qPool q).val : ℤ))
      (_hRB : ∀ r : Fin nR, μ (ar.READ_BLK + r.val) = ((readBlock r).val : ℤ))
      (_hRI : ∀ r : Fin nR, μ (ar.READ_I + r.val) = ((readI r).val : ℤ))
      (_hRD : ∀ r : Fin nR, μ (ar.READ_D + r.val) = ((readD r).val : ℤ))
      (_hPHI : Seg μ ar.PHI_IN Φ_block)
      (_hCU_w : ((incMixDims s.1 s.2).CU ^ t : ℤ) ≤ lim.word)
      (_hABU_w : ((incMixDims s.1 s.2).ABU ^ t : ℤ) ≤ lim.word)
      (_hbdX : ∀ ac (bin : Fin nBin) (mid : Fin nMid) (e₁ : ℕ),
        (srCyclicLeftEntry inst' pool pointBin pointFullRow pointPhase leftMiddle
          ((incMixDims s.1 s.2).CU ^ t) ac bin mid e₁).1 ≤ Bd ∧
        (srCyclicLeftEntry inst' pool pointBin pointFullRow pointPhase leftMiddle
          ((incMixDims s.1 s.2).CU ^ t) ac bin mid e₁).2 ≤ Bd)
      (_hwb_ans : ∀ q : Fin nQueries,
        let x := srCyclicMenuIncInst s t Φ_block inst' pool pointBin pointFullRow pointPhase
          leftMiddle decodeMid Bd ar.PHI_OUT ar.X_OUT ar.Y_OUT ar.Z_OUT
        let ans := srCyclicRawAnswer x pointBin pointFullRow pointPhase readBlock readI readD
          (qRead q) (qPool q)
        |ans.1| ≤ lim.word ∧ |ans.2| ≤ lim.word)
      (_hneed : (need_IP (incProdTask.pars
        (srCyclicMenuIncInst s t Φ_block inst' pool pointBin pointFullRow pointPhase leftMiddle
          decodeMid Bd ar.PHI_OUT ar.X_OUT ar.Y_OUT ar.Z_OUT))).Ok lim ar.ipFr (dp + 1)),
      let d := incMixDims s.1 s.2
      let Q : ℕ := 2 ^ w
      let x := srCyclicMenuIncInst s t Φ_block inst' pool pointBin pointFullRow pointPhase
        leftMiddle decodeMid Bd ar.PHI_OUT ar.X_OUT ar.Y_OUT ar.Z_OUT
      Ends lim (P_IP ++ R) dp (srCyclicMenuCallBody iPack iIP iExtract)
        ⟨frame [(nRow : ℤ), nMid, numI, nP, nJ, Q, donors.length,
                d.BC ^ t, d.AB ^ t, d.AC ^ t, d.ACU ^ t, d.ABU ^ t, d.CU ^ t,
                d.ACU * d.ABU * d.CU,
                ar.POOL, ar.POINT_BIN, ar.POINT_ROW, ar.POINT_PHASE,
                ar.L_VAL, ar.L_OFF, ar.LEFT_MID, ar.DONORS, ar.DECODE, ar.T_TAB, ar.PHI_IN,
                ar.ROW_QUOT, ar.ROW_REM, ar.MID_QUOT, ar.MID_REM, ar.PHI_OUT, ar.X_OUT, ar.Y_OUT,
                d.BC, d.AB, d.AC, d.ACU, d.ABU, d.CU, t, Bd, ar.Z_OUT, ar.ipFr, ar.RAW_OUT,
                nQueries, ar.Q_READ, ar.Q_POOL, ar.READ_BLK, ar.READ_I, ar.READ_D], μ⟩
        (srCyclicMenuCallSteps d t w nRow nMid numI donors.length
          ((donors.map fun bj => (inst.L bj.1 bj.2).card).sum) nQueries
          (T_IP (incProdTask.pars x)))
        fun σ =>
          σ.loc 0 = (nQueries : ℤ) ∧
          (∀ q : Fin nQueries,
            let ans := srCyclicRawAnswer x pointBin pointFullRow pointPhase readBlock readI readD
              (qRead q) (qPool q)
            σ.mem (ar.RAW_OUT + 2 * q.val) = ans.1 ∧ σ.mem (ar.RAW_OUT + 2 * q.val + 1) = ans.2) ∧
          ∀ a < ar.ROW_QUOT, σ.mem a = μ a) :
    Prop := True

set_option linter.unusedVariables false in
/-- Inputs below `BASE`:
* the frame `F` at `OUT` (inside `[OUT, FEND)`), sound for `menu`;
* the class phases `ξ` at `PH`;
* the buckets below `OUT`, disjoint from the CSR and the pool.
For each outer bin `o` that occurs:
* gather its donors, points and queries (sort the points by outer bin, since `nOut` may be
  large);
* write `DECODE` from `MID` (by `func`) and `POINT_PHASE = ξ ∘ cls`;
* run `sr2lcmD_callSub` on `sr2lcRestr inst π F o`;
* write `(p, cnt, sum)` from `RAW_OUT`.
By `sr2lc_runsum` (proved, `ModSr2LayCoreRun`), each bucket then holds own plus `sr2lcFor`.
Time: the work count, plus per bin the product sizes (`incSize`) and the native's time at
`L = 2 · 2^w`. -/
def sr2lcmD_bins.stmt (menu : List (List IncFactor × ℕ)) (_hIP : IncProdRate menu) (K0 : ℕ)
    (ε : ℝ) (_hε : 0 < ε) (_ :
    ∃ (P : Program) (i : ℕ) (need : List ℕ → Need) (C : ℝ), 0 ≤ C ∧ PolyNeedN need ∧
      ∀ (R : Program) (lim : Limits) (dp N numR numI numJ w nP nPv : ℕ) (hPv : nP ≤ nPv)
        (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
        (π : Fin numJ → Fin nP) (POOL SLOTS BUCKETS OUT FEND PH BASE : ℕ)
        (F : Sr2lcFrame numR numJ nPv) (ξ : ℕ → ZMod (2 ^ w)),
        Sr2lcmBase csr lim π POOL BASE →
        (∀ a, (sr2stIn csr a ∨ (POOL ≤ a ∧ a < POOL + numJ)) →
          a < BUCKETS ∨ BUCKETS + 3 * (csr.eOff numR * nP) ≤ a) →
        BUCKETS + 3 * (csr.eOff numR * nP) ≤ OUT →
        Sr2lcFrameOK menu inst (fun j => Fin.castLE hPv (π j)) F →
        Sr2lcFrameLoc μ OUT FEND menu F → FEND ≤ PH →
        Sr2lcPhasesAt μ PH F.nCls ξ → PH + F.nCls ≤ BASE →
        F.ent.2 * F.t ≤ K0 * (Nat.log2 N + 1) → F.t ≤ K0 * (Nat.log2 N + 1) →
        numR * numJ ≤ 2 ^ (F.ent.2 * F.t * K0) → nP ≤ numJ + 1 → nPv ≤ N ^ K0 →
        F.nOut ≤ N ^ K0 → F.nCls ≤ N ^ K0 →
        (need [N, numR, numI, numJ, 2 ^ w]).Ok lim BASE dp →
        ∃ T : ℕ, (T : ℝ) ≤ C * ((sr2lcWork inst (fun j => Fin.castLE hPv (π j))
              (Sr2lcRd.ofCsr csr) F 0 : ℝ) +
            (F.nOut : ℝ) * (incSize F.dims F.t (2 * 2 ^ w) : ℝ) +
            (F.nOut : ℝ) * (2 : ℝ) ^ ((((F.ent.2 * F.t : ℕ) : ℝ)) * (incMixPrice F.ent.1 + ε)) *
              (((2 * 2 ^ w : ℕ) : ℝ) + 1) ^ (1 + ε)) ∧
          Meets lim (P ++ R) i dp
            (sr2lcArgs csr N nP POOL SLOTS ++
              [(BUCKETS : ℤ), (OUT : ℤ), (PH : ℤ), (BASE : ℤ), (nPv : ℤ)])
            μ T
            (fun _ μ' =>
              (∀ (v : Fin numR) (p : ℕ), csr.eOff v.val ≤ p → p < csr.eOff (v.val + 1) →
                ∀ a : Fin nP, Sr2Buckets μ' BUCKETS nP p a.val
                  ((sr2stCnt inst π v (csr.eI p) (csr.eD p) a +
                    (sr2lcFor inst (fun j => Fin.castLE hPv (π j)) F ξ v (csr.eI p) (csr.eD p)
                      (Fin.castLE hPv a)).card : ℕ) : ℤ)
                  ((sr2stSum inst π v (csr.eI p) (csr.eD p) a +
                    ∑ q ∈ sr2lcFor inst (fun j => Fin.castLE hPv (π j)) F ξ v (csr.eI p)
                      (csr.eD p) (Fin.castLE hPv a), q.2.1.val : ℕ) : ℤ)) ∧
              (∀ p < csr.eOff numR, ∀ a : Fin nP,
                μ' (BUCKETS + 3 * (p * nP + a.val) + 1) ≤ lim.word ∧
                  μ' (BUCKETS + 3 * (p * nP + a.val) + 2) ≤ lim.word) ∧
              ∀ a < BASE, (a < BUCKETS ∨ BUCKETS + 3 * (csr.eOff numR * nP) ≤ a) →
                μ' a = μ a)) :
    Prop := True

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
# Stage 1 Rectangular Demand-Histogram Light-RAM Packer (`ModSrNodeStepHistRamSub`)

Implements and verifies:
1. **Zero-fill helper (`srRectZeroArrStmt`, `srRectZeroArr_ends`)** and `srRectZModNegVal`.
2. **Rectangular Demand-Histogram Packer (`srPackRectDemHistBody`, `srPackRectDemHist_ends`)**:
   packs `X_OUT` (`nAB * nAC * Q`) and `Y_OUT` (`nBC * nAB * Q`) for `srRectDemHistInst`
   from `SrListCsr inst μ` + `EY_MASK` in `O(nAB * nAC * Q + nBC * nAB * Q + totalE)` steps.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Light

/-! ## 1. Zero-Fill Helper & `ZMod` Negation Lemma -/

/-- Zero-fills `M[base .. base + len - 1]` using scratch register `rIdx` (`rIdx ≠ rBase, rLen`). -/
def srRectZeroArrStmt (rBase rLen rIdx : ℕ) : Stmt :=
  .set rIdx (k 0) ;;
  .while (v rIdx <' v rLen)
    (.store (v rBase +' v rIdx) (k 0) ;;
     .set rIdx (v rIdx +' k 1))

lemma srRectZeroArr_ends {lim : Limits} {Prog : Program} {dp rBase rLen rIdx base len : ℕ}
    {loc μ : ℕ → ℤ}
    (hr1 : rIdx ≠ rBase) (hr2 : rIdx ≠ rLen)
    (hBase : loc rBase = (base : ℤ)) (hLen : loc rLen = (len : ℤ))
    (hsp : base + len ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hw1 : (1 : ℤ) ≤ lim.word) :
    Ends lim Prog dp (srRectZeroArrStmt rBase rLen rIdx) ⟨loc, μ⟩ (24 * len + 12) fun σ =>
      (∀ r, r ≠ rIdx → σ.loc r = loc r) ∧
      (∀ k < len, σ.mem (base + k) = 0) ∧
      (∀ a, a < base ∨ base + len ≤ a → σ.mem a = μ a) := by
  unfold srRectZeroArrStmt
  refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega)) (by light_time)
  let I (i : ℕ) (σ : State) : Prop :=
    i ≤ len ∧ (∀ r, r ≠ rIdx → σ.loc r = loc r) ∧ σ.loc rIdx = (i : ℤ) ∧
    (∀ k < i, σ.mem (base + k) = 0) ∧
    (∀ a, a < base ∨ base + i ≤ a → σ.mem a = μ a)
  refine (Ends.while (Q := I len) I len (fun _ => 20) ?_ ?_ ?_).mono (by
    have hcc : (v rIdx <' v rLen).cost = 3 := rfl
    simp only [hcc, Expr.cost, Finset.sum_const, Finset.card_range, smul_eq_mul]; omega)
    (fun _ ⟨_, hloc, _, hz, hpr⟩ => ⟨hloc, hz, hpr⟩)
  · exact ⟨Nat.zero_le _, fun r hr => by simp [Function.update_of_ne hr], by simp,
      fun _ h => by omega, fun _ _ => rfl⟩
  · intro i ⟨loci, μi⟩ hi ⟨_, hloc, hri, hz, hpr⟩; dsimp only at hloc hri hz hpr
    have hB : loci rBase = (base : ℤ) := (hloc rBase hr1.symm).trans hBase
    have hL : loci rLen = (len : ℤ) := (hloc rLen hr2.symm).trans hLen
    refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, hri, hL]; omega, ?_⟩
    refine sr_storeThen (base + i) 0 ?_
      ⟨sr_gv_addN (sr_gv_var hB) (sr_gv_var hri) (by omega), sr_gv_const (c := 0) (by omega), by omega⟩
      (by light_time)
    refine sr_set ((i + 1 : ℕ) : ℤ) ?_
      (sr_gv_addN (sr_gv_var hri) (sr_gv_const (c := 1) hw1) (by omega)) (by light_time)
    refine ⟨hi, fun r hr => by simp [Function.update_of_ne hr, hloc r hr], by simp,
      fun k hk => by
        dsimp only; rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · rw [Function.update_of_ne (by omega)]; exact hz k hlt
        · exact Function.update_self _ _ _,
      fun a ha => by dsimp only; rw [Function.update_of_ne (by omega)]; exact hpr a (by omega)⟩
  · intro ⟨locf, μf⟩ hI; have ⟨_, hloc, hri, _, _⟩ := hI; dsimp only at hloc hri
    have hL : locf rLen = (len : ℤ) := (hloc rLen hr2.symm).trans hLen
    exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, hri, hL]; omega, hI⟩

lemma srRectZModNegVal {w : ℕ} (d : ZMod (2 ^ w)) :
    (-d).val = if d.val = 0 then 0 else 2 ^ w - d.val := by
  have hd_lt : d.val < 2 ^ w := ZMod.val_lt d
  by_cases h0 : d.val = 0
  · have hd0 : d = 0 := (ZMod.val_eq_zero d).mp h0
    simp [hd0]
  · simp only [h0, ↓reduceIte]
    have hneg_add : d + (-d) = 0 := add_neg_cancel d
    have hv_lt : (-d).val < 2 ^ w := ZMod.val_lt (-d)
    have hval := congrArg ZMod.val hneg_add
    rw [ZMod.val_add, ZMod.val_zero] at hval
    have hne0 : (-d).val ≠ 0 := by
      intro hz; have : -d = 0 := (ZMod.val_eq_zero (-d)).mp hz
      have : d = 0 := by simpa using congrArg Neg.neg this
      exact h0 (by simp [this])
    have hsum_lt : d.val + (-d).val < 2 * 2 ^ w := by omega
    rcases Nat.dvd_of_mod_eq_zero hval with ⟨c, hc⟩
    have hc1 : c = 1 := by
      rcases c with _ | _ | c
      · rw [mul_zero] at hc; omega
      · rfl
      · have : 2 * 2 ^ w ≤ 2 ^ w * (c + 1 + 1) := by nlinarith
        omega
    rw [hc1, mul_one] at hc; omega

/-! ## 2. Rectangular Demand-Histogram Packer (`srPackRectDemHistBody`) -/

/-- Packs `X_OUT` (`nAB * nAC * Q` words) for `srRectDemHistInst` from `E_OFF, E_I, E_D`.
Expects regs: `0: numR, 3: nAC, 4: nAB, 6: Q, 8: E_OFF, 9: E_I, 10: E_D, 12: X_OUT`.
Scratch regs: `14..21`. -/
def srPackRectDemHistXStmt : Stmt :=
  .set 14 (v 4 *' v 3 *' v 6) ;;
  srRectZeroArrStmt 12 14 15 ;;
  .set 15 (k 0) ;;
  .while (v 15 <' v 0)
    (.set 16 (M (v 8 +' v 15)) ;;
     .set 17 (M (v 8 +' v 15 +' k 1)) ;;
     .while (v 16 <' v 17)
       (.set 18 (M (v 9 +' v 16)) ;;
        .set 19 (M (v 10 +' v 16)) ;;
        .ite (v 19 =' k 0) (.set 20 (k 0)) (.set 20 (v 6 -' v 19)) ;;
        .set 21 ((v 18 *' v 3 +' v 15) *' v 6 +' v 20) ;;
        .store (v 12 +' v 21) (M (v 12 +' v 21) +' k 1) ;;
        .set 16 (v 16 +' k 1)) ;;
     .set 15 (v 15 +' k 1))

/-- Packs `Y_OUT` (`nBC * nAB * Q` words) for `srRectDemHistInst` from `T_TAB` and `EY_MASK`.
Expects regs: `1: numI, 2: numJ, 4: nAB, 5: nBC, 6: Q, 7: T_TAB, 11: EY_MASK, 13: Y_OUT`.
Scratch regs: `14..19`. -/
def srPackRectDemHistYStmt : Stmt :=
  .set 14 (v 5 *' v 4 *' v 6) ;;
  srRectZeroArrStmt 13 14 15 ;;
  .set 15 (k 0) ;;
  .while (v 15 <' v 1)
    (.set 16 (k 0) ;;
     .while (v 16 <' v 2)
       (.set 17 (v 15 *' v 2 +' v 16) ;;
        .set 18 (M (v 11 +' v 17)) ;;
        .ite (v 18 =' k 1)
          (.set 19 (M (v 7 +' v 17)) ;;
           .store (v 13 +' ((v 16 *' v 4 +' v 15) *' v 6 +' v 19)) (k 1))
          .skip ;;
        .set 16 (v 16 +' k 1)) ;;
     .set 15 (v 15 +' k 1))

/-- Combined rectangular demand-histogram packer for `srRectDemHistInst`:
Args (`0..13`): `0: numR, 1: numI, 2: numJ, 3: nAC, 4: nAB, 5: nBC, 6: Q,`
`7: T_TAB, 8: E_OFF, 9: E_I, 10: E_D, 11: EY_MASK, 12: X_OUT, 13: Y_OUT`. -/
def srPackRectDemHistBody : Stmt :=
  srPackRectDemHistXStmt ;; srPackRectDemHistYStmt ;; .set 0 (k 0)

def srPackRectDemHistXSteps (numR nAC nAB Q totalE : ℕ) : ℕ :=
  24 * (nAB * nAC * Q) + 45 * numR + 85 * totalE + 80

def srPackRectDemHistYSteps (numI numJ nAB nBC Q : ℕ) : ℕ :=
  24 * (nBC * nAB * Q) + 95 * (numI * numJ) + 30 * numI + 80

def srPackRectDemHistSteps (numR numI numJ nAC nAB nBC Q totalE : ℕ) : ℕ :=
  srPackRectDemHistXSteps numR nAC nAB Q totalE +
  srPackRectDemHistYSteps numI numJ nAB nBC Q + 20

set_option maxHeartbeats 1200000 in
lemma srPackRectDemHistX_ends {lim : Limits} {Prog : Program}
    {dp numR numI numJ w M t Bd PHI X_OUT Y_OUT Z_OUT : ℕ} {rExp iExp jExp : ℚ}
    {inst : SrListInst numR numI numJ w} {eyMask : Fin numI → Fin numJ → Bool} {loc μ : ℕ → ℤ}
    (csr : SrListCsr inst μ)
    (hR : numR ≤ (incMixDims [IncFactor.dense rExp iExp jExp 1] M).AC ^ t)
    (hI : numI ≤ (incMixDims [IncFactor.dense rExp iExp jExp 1] M).AB ^ t)
    (hloc : loc 0 = (numR : ℤ) ∧
      loc 3 = (((incMixDims [IncFactor.dense rExp iExp jExp 1] M).AC ^ t : ℕ) : ℤ) ∧
      loc 4 = (((incMixDims [IncFactor.dense rExp iExp jExp 1] M).AB ^ t : ℕ) : ℤ) ∧
      loc 6 = ((2 ^ w : ℕ) : ℤ) ∧ loc 8 = (csr.E_OFF : ℤ) ∧
      loc 9 = (csr.E_I : ℤ) ∧ loc 10 = (csr.E_D : ℤ) ∧ loc 12 = (X_OUT : ℤ))
    (hsp_in : csr.E_OFF + numR + 1 ≤ lim.space ∧ csr.E_I + csr.eOff numR ≤ lim.space ∧
              csr.E_D + csr.eOff numR ≤ lim.space)
    (hsp_out : X_OUT + (incMixDims [IncFactor.dense rExp iExp jExp 1] M).AB ^ t *
      (incMixDims [IncFactor.dense rExp iExp jExp 1] M).AC ^ t * 2 ^ w ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw1 : (1 : ℤ) ≤ lim.word)
    (hdisj : ∀ a, X_OUT ≤ a →
      a < X_OUT + (incMixDims [IncFactor.dense rExp iExp jExp 1] M).AB ^ t *
        (incMixDims [IncFactor.dense rExp iExp jExp 1] M).AC ^ t * 2 ^ w →
      (a < csr.E_OFF ∨ csr.E_OFF + numR + 1 ≤ a) ∧
      (a < csr.E_I ∨ csr.E_I + csr.eOff numR ≤ a) ∧
      (a < csr.E_D ∨ csr.E_D + csr.eOff numR ≤ a)) :
    let d := incMixDims [IncFactor.dense rExp iExp jExp 1] M
    let nAC := d.AC ^ t; let nAB := d.AB ^ t; let Q := 2 ^ w
    let x := srRectDemHistInst rExp iExp jExp M t inst eyMask Bd PHI X_OUT Y_OUT Z_OUT
    Ends lim Prog dp srPackRectDemHistXStmt ⟨loc, μ⟩
      (srPackRectDemHistXSteps numR nAC nAB Q (csr.eOff numR)) fun σ =>
        (∀ r < 14, σ.loc r = loc r) ∧
        Seg σ.mem X_OUT x.X ∧
        (∀ a, a < X_OUT ∨ X_OUT + nAB * nAC * Q ≤ a → σ.mem a = μ a) := by
  dsimp only
  set d := incMixDims [IncFactor.dense rExp iExp jExp 1] M
  set nAC := d.AC ^ t; set nAB := d.AB ^ t; set Q := 2 ^ w
  set x := srRectDemHistInst rExp iExp jExp M t inst eyMask Bd PHI X_OUT Y_OUT Z_OUT
  have hQ_pos : 0 < Q := Nat.two_pow_pos w
  have hnAC_pos : 0 < nAC := by
    simp only [nAC, d, incMixDims, IncFactor.dims1, IncFactor.mult, incDimsMul, incDimsPow,
      List.foldr_cons, List.foldr_nil, pow_one, mul_one]; positivity
  have hnAB_pos : 0 < nAB := by
    simp only [nAB, d, incMixDims, IncFactor.dims1, IncFactor.mult, incDimsMul, incDimsPow,
      List.foldr_cons, List.foldr_nil, pow_one, mul_one]; positivity
  have hlenX_eq : nAB * nAC * Q = x.X.length := by
    simp only [x, srRectDemHistInst, List.length_map, List.length_range, nAB, nAC, d, Q]
  have hlen_le_sp : nAB * nAC * Q ≤ lim.space := by omega
  have hABAC_le_sp : nAB * nAC ≤ lim.space := le_trans (Nat.le_mul_of_pos_right _ hQ_pos) hlen_le_sp
  have hQ_le_sp : Q ≤ lim.space := le_trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos hnAB_pos hnAC_pos)) hlen_le_sp
  rcases hloc with ⟨h0, h3, h4, h6, h8, h9, h10, h12⟩
  unfold srPackRectDemHistXStmt srPackRectDemHistXSteps
  refine sr_setThen ((nAB * nAC * Q : ℕ) : ℤ) ?_
    (sr_gv_mulN (sr_gv_mulN (sr_gv_var h4) (sr_gv_var h3) (by omega)) (sr_gv_var h6) (by omega))
    (by light_time)
  set loc1 := Function.update loc 14 ((nAB * nAC * Q : ℕ) : ℤ)
  refine sr_next (24 * (nAB * nAC * Q) + 12)
    (srRectZeroArr_ends (rBase := 12) (rLen := 14) (rIdx := 15) (base := X_OUT) (len := nAB * nAC * Q)
      (by omega) (by omega) (by simp [loc1, h12]) (by simp [loc1]) hsp_out hsw hw1)
    (by simp only [Expr.cost]; omega) ?_
  rintro ⟨loc2, μ2⟩ ⟨hloc2, hzero2, hpres2⟩; dsimp only at hloc2 hzero2 hpres2
  refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega)) (by light_time)
  let valAt (vLim k : ℕ) : ℤ :=
    let e := k % Q; let r := k / Q; let v' := r % nAC; let ab := r / nAC
    if h : v' < vLim ∧ v' < numR ∧ ab < numI then
      (((inst.E ⟨v', h.2.1⟩ ⟨ab, h.2.2⟩).filter fun d => (-d).val = e).card : ℤ)
    else 0
  let Iout (vIdx : ℕ) (σ : State) : Prop :=
    vIdx ≤ numR ∧ (∀ r < 14, σ.loc r = loc r) ∧ σ.loc 15 = (vIdx : ℤ) ∧
    (∀ k < nAB * nAC * Q, σ.mem (X_OUT + k) = valAt vIdx k) ∧
    (∀ a, a < X_OUT ∨ X_OUT + nAB * nAC * Q ≤ a → σ.mem a = μ a)
  have hsum_step : ∑ vIdx ∈ Finset.range numR, (85 * (csr.eOff (vIdx + 1) - csr.eOff vIdx) + 40) =
      85 * csr.eOff numR + 40 * numR := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, ← Finset.mul_sum]
    have htele : ∀ m ≤ numR, ∑ vIdx ∈ Finset.range m, (csr.eOff (vIdx + 1) - csr.eOff vIdx) = csr.eOff m := by
      intro m; induction m with
      | zero => intro _; simp [csr.heOff_zero]
      | succ m ih =>
        intro hm; rw [Finset.sum_range_succ, ih (by omega)]
        have hmono := csr.heOff_mono m (by omega); omega
    rw [htele numR le_rfl]; ring
  refine (Ends.while (Q := Iout numR) Iout numR
    (fun vIdx => 85 * (csr.eOff (vIdx + 1) - csr.eOff vIdx) + 40) ?_ ?_ ?_).mono (by
      have hcc : (v 15 <' v 0).cost = 3 := rfl
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, hsum_step]
      simp only [hcc, Expr.cost]; omega) (fun σ ⟨_, hlocf, _, hmemf, hpresf⟩ => by
      refine ⟨hlocf, ?_, hpresf⟩
      intro k hk
      have hk' : k < nAB * nAC * Q := by omega
      rw [hmemf k hk']
      simp only [x, srRectDemHistInst, valAt, Q, nAB, nAC, d, List.getElem_map, List.getElem_range]
      split_ifs <;> simp_all)
  · refine ⟨Nat.zero_le _, fun r hr => by
      simp [Function.update_of_ne (by omega : r ≠ 15), hloc2 r (by omega), loc1,
        Function.update_of_ne (by omega : r ≠ 14)],
      by simp, fun k hk => by simp [hzero2 k hk, valAt], hpres2⟩
  · intro vIdx ⟨locv, μv⟩ hvIdx ⟨_, hlocv, h15v, hmemv, hpresv⟩; dsimp only at hlocv h15v hmemv hpresv
    have h0v : locv 0 = (numR : ℤ) := (hlocv 0 (by omega)).trans h0
    have h3v : locv 3 = (nAC : ℤ) := (hlocv 3 (by omega)).trans h3
    have h6v : locv 6 = (Q : ℤ) := (hlocv 6 (by omega)).trans h6
    have h8v : locv 8 = (csr.E_OFF : ℤ) := (hlocv 8 (by omega)).trans h8
    have h9v : locv 9 = (csr.E_I : ℤ) := (hlocv 9 (by omega)).trans h9
    have h10v : locv 10 = (csr.E_D : ℤ) := (hlocv 10 (by omega)).trans h10
    have h12v : locv 12 = (X_OUT : ℤ) := (hlocv 12 (by omega)).trans h12
    refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h15v, h0v]; omega, ?_⟩
    have hm_lo : μv (csr.E_OFF + vIdx) = (csr.eOff vIdx : ℤ) := by
      have hpr := hpresv (csr.E_OFF + vIdx) (by
        by_contra h; push Not at h; exact (hdisj _ h.1 h.2).1.elim (by omega) (by omega))
      exact hpr.trans (csr.heOff_mem vIdx (by omega))
    have hm_hi : μv (csr.E_OFF + vIdx + 1) = (csr.eOff (vIdx + 1) : ℤ) := by
      have hpr := hpresv (csr.E_OFF + vIdx + 1) (by
        by_contra h; push Not at h; exact (hdisj _ h.1 h.2).1.elim (by omega) (by omega))
      rw [show csr.E_OFF + vIdx + 1 = csr.E_OFF + (vIdx + 1) by omega] at hpr ⊢
      exact hpr.trans (csr.heOff_mem (vIdx + 1) (by omega))
    refine sr_setThen (csr.eOff vIdx : ℤ) ?_
      (sr_gv_load (sr_gv_addN (sr_gv_var h8v) (sr_gv_var h15v) (by omega)) (by omega) hm_lo) (by light_time)
    set l1 := Function.update locv 16 (csr.eOff vIdx : ℤ)
    refine sr_setThen (csr.eOff (vIdx + 1) : ℤ) ?_
      (sr_gv_load (sr_gv_addN (sr_gv_addN (sr_gv_var (by simp [l1, h8v])) (sr_gv_var (by simp [l1, h15v])) (by omega))
        (sr_gv_const (c := 1) hw1) (by omega)) (by omega) hm_hi) (by light_time)
    set l2 := Function.update l1 17 (csr.eOff (vIdx + 1) : ℤ)
    let pLo := csr.eOff vIdx; let pHi := csr.eOff (vIdx + 1)
    have hlo_le_hi : pLo ≤ pHi := csr.heOff_mono vIdx hvIdx
    have hhi_le_tot : pHi ≤ csr.eOff numR := csr.eOff_mono_le (by omega) le_rfl
    let cntIn (u i dNeg : ℕ) : ℕ :=
      ((Finset.range u).filter fun t' =>
        ∃ _ : pLo + t' < pHi,
          μ (csr.E_I + (pLo + t')) = (i : ℤ) ∧
          (if μ (csr.E_D + (pLo + t')) = 0 then 0 else Q - (μ (csr.E_D + (pLo + t'))).toNat) = dNeg).card
    let Iin (u : ℕ) (σ : State) : Prop :=
      u ≤ pHi - pLo ∧ (∀ r < 16, σ.loc r = l2 r) ∧
      σ.loc 16 = ((pLo + u : ℕ) : ℤ) ∧ σ.loc 17 = (pHi : ℤ) ∧
      (∀ k < nAB * nAC * Q,
        let e := k % Q; let r := k / Q; let v' := r % nAC; let ab := r / nAC
        σ.mem (X_OUT + k) = valAt vIdx k + if v' = vIdx then (cntIn u ab e : ℤ) else 0) ∧
      (∀ a, a < X_OUT ∨ X_OUT + nAB * nAC * Q ≤ a → σ.mem a = μ a)
    refine sr_next (85 * (pHi - pLo) + 12)
      ((Ends.while (Q := Iin (pHi - pLo)) Iin (pHi - pLo) (fun _ => 80) ?_ ?_ ?_).mono (by
        have hcc : (v 16 <' v 17).cost = 3 := rfl
        simp only [hcc, Finset.sum_const, Finset.card_range, smul_eq_mul]; omega) (fun _ h => h))
      (by simp only [Expr.cost]; omega) ?_
    · refine ⟨Nat.zero_le _, fun _ _ => rfl, by simp [l2, l1, pLo], by simp [l2, pHi],
        fun k hk => by simp [cntIn, hmemv k hk], hpresv⟩
    · intro u ⟨locu, μu⟩ hu ⟨_, hlocu, h16u, h17u, hmemu, hpresu⟩; dsimp only at hlocu h16u h17u hmemu hpresu
      set p := pLo + u
      have hp_lt : p < pHi := by omega
      have hp_tot : p < csr.eOff numR := lt_of_lt_of_le hp_lt hhi_le_tot
      have h3u : locu 3 = (nAC : ℤ) := by simpa [l2, l1, h3v] using hlocu 3 (by omega)
      have h6u : locu 6 = (Q : ℤ) := by simpa [l2, l1, h6v] using hlocu 6 (by omega)
      have h9u : locu 9 = (csr.E_I : ℤ) := by simpa [l2, l1, h9v] using hlocu 9 (by omega)
      have h10u : locu 10 = (csr.E_D : ℤ) := by simpa [l2, l1, h10v] using hlocu 10 (by omega)
      have h12u : locu 12 = (X_OUT : ℤ) := by simpa [l2, l1, h12v] using hlocu 12 (by omega)
      have h15u : locu 15 = (vIdx : ℤ) := by simpa [l2, l1, h15v] using hlocu 15 (by omega)
      refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h16u, h17u]; omega, ?_⟩
      let iF := csr.eI p; let dF := csr.eD p
      obtain ⟨hEi_m, hEd_m⟩ := csr.he_mem p hp_tot
      have hm_ei : μu (csr.E_I + p) = (iF.val : ℤ) :=
        (hpresu _ (by by_contra h; push Not at h; exact (hdisj _ h.1 h.2).2.1.elim (by omega) (by omega))).trans hEi_m
      have hm_ed : μu (csr.E_D + p) = (dF.val : ℤ) :=
        (hpresu _ (by by_contra h; push Not at h; exact (hdisj _ h.1 h.2).2.2.elim (by omega) (by omega))).trans hEd_m
      refine sr_setThen (iF.val : ℤ) ?_
        (sr_gv_load (sr_gv_addN (sr_gv_var h9u) (sr_gv_var h16u) (by omega)) (by omega) hm_ei) (by light_time)
      set lu1 := Function.update locu 18 (iF.val : ℤ)
      refine sr_setThen (dF.val : ℤ) ?_
        (sr_gv_load (sr_gv_addN (sr_gv_var (by simp [lu1, h10u])) (sr_gv_var (by simp [lu1, h16u])) (by omega))
          (by omega) hm_ed) (by light_time)
      set lu2 := Function.update lu1 19 (dF.val : ℤ)
      set dNeg : ℕ := if dF.val = 0 then 0 else Q - dF.val
      have hdF_lt : dF.val < Q := ZMod.val_lt dF
      have hdNeg_lt : dNeg < Q := by dsimp only [dNeg]; split_ifs <;> omega
      let dNegPost (σ' : State) : Prop := σ'.mem = μu ∧ σ'.loc = Function.update lu2 20 (dNeg : ℤ)
      refine sr_next 14 (Ends.ite (Q := dNegPost) 10 ⟨trivial, by simp [Expr.Safe]; omega⟩
        (fun h0' => by
          have hd0 : dF.val = 0 := by
            have : (dF.val : ℤ) = 0 := by simpa [lu2, Cond.Holds, Expr.val] using h0'
            omega
          refine sr_set (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega)) (by light_time)
          exact ⟨rfl, by simp [dNeg, hd0]⟩)
        (fun hne => by
          have hdn0 : dF.val ≠ 0 := by
            have : (dF.val : ℤ) ≠ 0 := by simpa [lu2, Cond.Holds, Expr.val] using hne
            omega
          refine sr_set ((Q - dF.val : ℕ) : ℤ) ?_
            (sr_gv_subN (sr_gv_var (by simp [lu2, lu1, h6u])) (sr_gv_var (by simp [lu2]))
              (le_of_lt hdF_lt) (by omega)) (by light_time)
          exact ⟨rfl, by simp [dNeg, hdn0]⟩) (by light_time)) (by simp only [Expr.cost]; omega) ?_
      rintro ⟨lu3, μu3⟩ ⟨hμu3, hlu3⟩; dsimp only at hμu3 hlu3; subst μu3; subst lu3
      set lu3 := Function.update lu2 20 (dNeg : ℤ)
      set idx := (iF.val * nAC + vIdx) * Q + dNeg
      have hiF_lt : iF.val < nAB := lt_of_lt_of_le iF.isLt hI
      have hv_lt : vIdx < nAC := lt_of_lt_of_le hvIdx hR
      have h1_lt : iF.val * nAC + vIdx < nAB * nAC := by
        have := Nat.mul_le_mul_right nAC hiF_lt; rw [Nat.succ_mul] at this; omega
      have hidx_lt : idx < nAB * nAC * Q := by
        have h2 := Nat.mul_le_mul_right Q h1_lt; rw [Nat.succ_mul] at h2; omega
      have hidx_gv : SrGives lim ⟨lu3, μu⟩ ((v 18 *' v 3 +' v 15) *' v 6 +' v 20) (idx : ℤ) :=
        sr_gv_addN (sr_gv_mulN (sr_gv_addN (sr_gv_mulN (sr_gv_var (by simp [lu3, lu2, lu1]))
          (sr_gv_var (by simp [lu3, lu2, lu1, h3u])) (by omega))
          (sr_gv_var (by simp [lu3, lu2, lu1, h15u])) (by omega))
          (sr_gv_var (by simp [lu3, lu2, lu1, h6u])) (by omega))
          (sr_gv_var (by simp [lu3])) (by omega)
      refine sr_setThen (idx : ℤ) ?_ hidx_gv (by light_time)
      set lu4 := Function.update lu3 21 (idx : ℤ)
      have hmodQ : idx % Q = dNeg := by dsimp only [idx]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hdNeg_lt]
      have hdivQ : idx / Q = iF.val * nAC + vIdx := by
        dsimp only [idx]; rw [mul_comm _ Q, Nat.mul_add_div hQ_pos, Nat.div_eq_of_lt hdNeg_lt, add_zero]
      have hmodN : (iF.val * nAC + vIdx) % nAC = vIdx := by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hv_lt]
      have hdivN : (iF.val * nAC + vIdx) / nAC = iF.val := by
        rw [mul_comm _ nAC, Nat.mul_add_div hnAC_pos, Nat.div_eq_of_lt hv_lt, add_zero]
      have hcur_val : μu (X_OUT + idx) = (cntIn u iF.val dNeg : ℤ) := by
        have hm := hmemu idx hidx_lt
        have hv0 : valAt vIdx idx = 0 := by dsimp only [valAt]; rw [hdivQ, hmodN]; simp
        simpa only [hmodQ, hdivQ, hmodN, hdivN, hv0, zero_add, ↓reduceIte] using hm
      have hcnt_le : cntIn u iF.val dNeg ≤ u := le_trans (Finset.card_filter_le _ _) (by simp)
      have hnew_gv : SrGives lim ⟨lu4, μu⟩ (Light.M (v 12 +' v 21) +' k 1) (((cntIn u iF.val dNeg + 1 : ℕ) : ℤ)) :=
        sr_gv_addN (sr_gv_load (sr_gv_addN (sr_gv_var (by simp [lu4, lu3, lu2, lu1, h12u]))
          (sr_gv_var (by simp [lu4])) (by omega)) (by omega) hcur_val) (sr_gv_const (c := 1) hw1) (by omega)
      refine sr_storeThen (X_OUT + idx) (((cntIn u iF.val dNeg + 1 : ℕ) : ℤ)) ?_
        ⟨sr_gv_addN (sr_gv_var (by simp [lu4, lu3, lu2, lu1, h12u])) (sr_gv_var (by simp [lu4])) (by omega),
         hnew_gv, by omega⟩ (by light_time)
      refine sr_set ((pLo + (u + 1) : ℕ) : ℤ) ?_
        (by
          have h16_4 : lu4 16 = ((pLo + u : ℕ) : ℤ) := by simp [lu4, lu3, lu2, lu1, h16u, p]
          have hadd := sr_gv_addN (lim := lim)
            (σ := ⟨lu4, Function.update μu (X_OUT + idx) ((cntIn u iF.val dNeg + 1 : ℕ) : ℤ)⟩)
            (sr_gv_var h16_4) (sr_gv_const (c := 1) hw1) (by omega)
          rwa [show pLo + u + 1 = pLo + (u + 1) by omega] at hadd) (by light_time)
      refine ⟨hu, fun r hr => by
        simp [lu4, lu3, lu2, lu1, Function.update_of_ne (by omega : r ≠ 16),
          Function.update_of_ne (by omega : r ≠ 18), Function.update_of_ne (by omega : r ≠ 19),
          Function.update_of_ne (by omega : r ≠ 20), Function.update_of_ne (by omega : r ≠ 21), hlocu r hr],
        by simp, by simp [lu4, lu3, lu2, lu1, h17u], ?_,
        fun a ha => by dsimp only; rw [Function.update_of_ne (by omega)]; exact hpresu a ha⟩
      intro k hk; dsimp only
      have hcnt_step : ∀ ab e, cntIn (u + 1) ab e =
          cntIn u ab e + if ab = iF.val ∧ e = dNeg then 1 else 0 := by
        intro ab e; dsimp only [cntIn]; rw [Finset.range_add_one, Finset.filter_insert]
        have hmem_u : ¬ (u ∈ (Finset.range u).filter fun t' =>
            ∃ _ : pLo + t' < pHi, μ (csr.E_I + (pLo + t')) = (ab : ℤ) ∧
              (if μ (csr.E_D + (pLo + t')) = 0 then 0 else Q - (μ (csr.E_D + (pLo + t'))).toNat) = e) := by
          intro hm; have := Finset.mem_range.mp (Finset.mem_filter.mp hm).1; omega
        have hcond_iff : (∃ _ : pLo + u < pHi, μ (csr.E_I + (pLo + u)) = (ab : ℤ) ∧
            (if μ (csr.E_D + (pLo + u)) = 0 then 0 else Q - (μ (csr.E_D + (pLo + u))).toNat) = e) ↔
            (ab = iF.val ∧ e = dNeg) := by
          have hEi' : μ (csr.E_I + (pLo + u)) = (iF.val : ℤ) := hEi_m
          have hEd' : μ (csr.E_D + (pLo + u)) = (dF.val : ℤ) := hEd_m
          constructor
          · rintro ⟨_, h1, h2⟩; rw [hEi'] at h1; rw [hEd'] at h2
            simp only [Int.natCast_eq_zero, Int.toNat_natCast] at h2
            exact ⟨by omega, by dsimp only [dNeg]; omega⟩
          · rintro ⟨rfl, rfl⟩; refine ⟨hp_lt, hEi', ?_⟩
            rw [hEd']; simp only [Int.natCast_eq_zero, Int.toNat_natCast]; rfl
        by_cases hc : ab = iF.val ∧ e = dNeg
        · rw [if_pos (hcond_iff.mpr hc), Finset.card_insert_of_notMem hmem_u, if_pos hc]
        · rw [if_neg (fun h => hc (hcond_iff.mp h)), if_neg hc, add_zero]
      by_cases hk_eq : k = idx
      · subst hk_eq; rw [Function.update_self]
        have hv0 : valAt vIdx idx = 0 := by dsimp only [valAt]; rw [hdivQ, hmodN]; simp
        rw [hmodQ, hdivQ, hmodN, hdivN, hv0, if_pos rfl, hcnt_step, if_pos ⟨rfl, rfl⟩]; push_cast; ring
      · rw [Function.update_of_ne (by omega), hmemu k hk, hcnt_step]
        by_cases hv_eq : k / Q % nAC = vIdx
        · rw [if_pos hv_eq, if_pos hv_eq]
          have hne_pair : ¬ (k / Q / nAC = iF.val ∧ k % Q = dNeg) := by
            rintro ⟨hab_eq, he_eq⟩; apply hk_eq
            have h1 : k = k / Q * Q + k % Q := (Nat.div_add_mod' k Q).symm
            have h2 : k / Q = k / Q / nAC * nAC + k / Q % nAC := (Nat.div_add_mod' (k / Q) nAC).symm
            dsimp only [idx]; rw [h1, h2, hab_eq, hv_eq, he_eq]
          rw [if_neg hne_pair, add_zero]
        · rw [if_neg hv_eq, if_neg hv_eq]
    · intro ⟨locf, μf⟩ hI; have ⟨_, _, h16f, h17f, _, _⟩ := hI; dsimp only at h16f h17f
      exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h16f, h17f]; omega, hI⟩
    · rintro ⟨locf, μf⟩ ⟨_, hlocf, _, _, hmemf, hpresf⟩; dsimp only at hlocf hmemf hpresf
      refine sr_set ((vIdx + 1 : ℕ) : ℤ) ?_
        (sr_gv_addN (sr_gv_var (by simpa [l2, l1, h15v] using hlocf 15 (by omega)))
          (sr_gv_const (c := 1) hw1) (by omega)) (by light_time)
      refine ⟨hvIdx, fun r hr => by
        dsimp only; rw [Function.update_of_ne (by omega : r ≠ 15), hlocf r (by omega)]
        simp [l2, l1, Function.update_of_ne (by omega : r ≠ 16), Function.update_of_ne (by omega : r ≠ 17), hlocv r hr],
        by simp, ?_, hpresf⟩
      intro k hk; dsimp only; rw [hmemf k hk]
      set e := k % Q; set r := k / Q; set v' := r % nAC; set ab := r / nAC
      by_cases hv_eq : v' = vIdx
      · rw [if_pos hv_eq]
        have hv0 : valAt vIdx k = 0 := by dsimp only [valAt]; rw [show k / Q % nAC = vIdx from hv_eq]; simp
        rw [hv0, zero_add]; dsimp only [valAt]
        change (cntIn (pHi - pLo) ab e : ℤ) = if h : v' < vIdx + 1 ∧ v' < numR ∧ ab < numI then
          (((inst.E ⟨v', h.2.1⟩ ⟨ab, h.2.2⟩).filter fun d => (-d).val = e).card : ℤ) else 0
        by_cases habn : ab < numI
        · rw [dif_pos ⟨by omega, by omega, habn⟩]
          have hbij : cntIn (pHi - pLo) ab e =
              ((inst.E ⟨v', by omega⟩ ⟨ab, habn⟩).filter fun d => (-d).val = e).card := by
            have hv'_eq : (⟨v', by omega⟩ : Fin numR) = ⟨vIdx, hvIdx⟩ := Fin.ext hv_eq
            rw [hv'_eq]
            refine Finset.card_bij (fun t' _ => csr.eD (pLo + t')) ?_ ?_ ?_
            · intro t' ht'
              rcases (Finset.mem_filter.mp ht') with ⟨_, ht_lt, hEi_t, hEd_t⟩
              obtain ⟨hEi_m, hEd_m⟩ := csr.he_mem (pLo + t') (lt_of_lt_of_le ht_lt hhi_le_tot)
              rw [hEi_m] at hEi_t
              have hi_eq : csr.eI (pLo + t') = ⟨ab, habn⟩ := Fin.ext (by exact_mod_cast hEi_t)
              rw [Finset.mem_filter]
              refine ⟨hi_eq ▸ csr.he_sound ⟨vIdx, hvIdx⟩ (pLo + t') (Nat.le_add_right _ _) ht_lt, ?_⟩
              rw [srRectZModNegVal]; rw [hEd_m] at hEd_t
              simp only [Q, Int.natCast_eq_zero, Int.toNat_natCast] at hEd_t; exact hEd_t
            · intro t₁ ht₁ t₂ ht₂ hEq
              rcases (Finset.mem_filter.mp ht₁) with ⟨_, ht₁_lt, hEi₁, _⟩
              rcases (Finset.mem_filter.mp ht₂) with ⟨_, ht₂_lt, hEi₂, _⟩
              obtain ⟨hEi₁m, _⟩ := csr.he_mem (pLo + t₁) (lt_of_lt_of_le ht₁_lt hhi_le_tot)
              obtain ⟨hEi₂m, _⟩ := csr.he_mem (pLo + t₂) (lt_of_lt_of_le ht₂_lt hhi_le_tot)
              rw [hEi₁m] at hEi₁; rw [hEi₂m] at hEi₂
              have hp_eq := csr.he_nodup ⟨vIdx, hvIdx⟩ (pLo + t₁) (pLo + t₂)
                (Nat.le_add_right _ _) ht₁_lt (Nat.le_add_right _ _) ht₂_lt (Fin.ext (by omega)) hEq
              omega
            · intro d hd
              rcases Finset.mem_filter.mp hd with ⟨hEm, hneg⟩
              obtain ⟨p, hp_lo, hp_hi, hEi_p, hEd_p⟩ := csr.he_complete ⟨vIdx, hvIdx⟩ ⟨ab, habn⟩ d hEm
              have hp_lo' : pLo ≤ p := hp_lo
              have hp_hi' : p < pHi := hp_hi
              obtain ⟨hEi_m, hEd_m⟩ := csr.he_mem p (lt_of_lt_of_le hp_hi' hhi_le_tot)
              refine ⟨p - pLo, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, ?_, ?_⟩, ?_⟩
              · rw [show pLo + (p - pLo) = p by omega, hEi_m, hEi_p]
              · rw [show pLo + (p - pLo) = p by omega, hEd_m, hEd_p]
                simp only [Int.natCast_eq_zero, Int.toNat_natCast]; rw [srRectZModNegVal] at hneg; exact hneg
              · rw [show pLo + (p - pLo) = p by omega, hEd_p]
          exact_mod_cast hbij
        · rw [dif_neg (by omega)]
          have h0' : cntIn (pHi - pLo) ab e = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            rintro t' _ ⟨ht_lt, hEi_t, _⟩
            obtain ⟨hEi_m, _⟩ := csr.he_mem (pLo + t') (lt_of_lt_of_le ht_lt hhi_le_tot)
            have := (csr.eI (pLo + t')).isLt; omega
          exact_mod_cast h0'
      · rw [if_neg hv_eq, add_zero]; dsimp only [valAt]
        change (if h : v' < vIdx ∧ v' < numR ∧ ab < numI then _ else 0) =
          if h : v' < vIdx + 1 ∧ v' < numR ∧ ab < numI then _ else 0
        by_cases h1 : v' < vIdx ∧ v' < numR ∧ ab < numI
        · rw [dif_pos h1, dif_pos ⟨by omega, h1.2.1, h1.2.2⟩]
        · rw [dif_neg h1, dif_neg (by omega)]
  · intro ⟨locf, μf⟩ hI; have ⟨_, hlocf, h15f, _, _⟩ := hI; dsimp only at hlocf h15f
    exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h15f, (hlocf 0 (by omega)).trans h0]; omega, hI⟩

set_option maxHeartbeats 1200000 in
lemma srPackRectDemHistY_ends {lim : Limits} {Prog : Program}
    {dp numR numI numJ w M t Bd PHI X_OUT Y_OUT Z_OUT T_TAB EY_MASK : ℕ} {rExp iExp jExp : ℚ}
    {inst : SrListInst numR numI numJ w} {eyMask : Fin numI → Fin numJ → Bool} {loc μ : ℕ → ℤ}
    (hT : ∀ (i : Fin numI) (j : Fin numJ), μ (T_TAB + i.val * numJ + j.val) = ((inst.T i j).val : ℤ))
    (hEY : ∀ (i : Fin numI) (j : Fin numJ), μ (EY_MASK + i.val * numJ + j.val) = if eyMask i j then 1 else 0)
    (hI : numI ≤ (incMixDims [IncFactor.dense rExp iExp jExp 1] M).AB ^ t)
    (hJ : numJ ≤ (incMixDims [IncFactor.dense rExp iExp jExp 1] M).BC ^ t)
    (hloc : loc 1 = (numI : ℤ) ∧ loc 2 = (numJ : ℤ) ∧
      loc 4 = (((incMixDims [IncFactor.dense rExp iExp jExp 1] M).AB ^ t : ℕ) : ℤ) ∧
      loc 5 = (((incMixDims [IncFactor.dense rExp iExp jExp 1] M).BC ^ t : ℕ) : ℤ) ∧
      loc 6 = ((2 ^ w : ℕ) : ℤ) ∧ loc 7 = (T_TAB : ℤ) ∧ loc 11 = (EY_MASK : ℤ) ∧ loc 13 = (Y_OUT : ℤ))
    (hsp_in : T_TAB + numI * numJ ≤ lim.space ∧ EY_MASK + numI * numJ ≤ lim.space)
    (hsp_out : Y_OUT + (incMixDims [IncFactor.dense rExp iExp jExp 1] M).BC ^ t *
      (incMixDims [IncFactor.dense rExp iExp jExp 1] M).AB ^ t * 2 ^ w ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw1 : (1 : ℤ) ≤ lim.word)
    (hdisj : ∀ a, Y_OUT ≤ a →
      a < Y_OUT + (incMixDims [IncFactor.dense rExp iExp jExp 1] M).BC ^ t *
        (incMixDims [IncFactor.dense rExp iExp jExp 1] M).AB ^ t * 2 ^ w →
      (a < T_TAB ∨ T_TAB + numI * numJ ≤ a) ∧ (a < EY_MASK ∨ EY_MASK + numI * numJ ≤ a)) :
    let d := incMixDims [IncFactor.dense rExp iExp jExp 1] M
    let nAB := d.AB ^ t; let nBC := d.BC ^ t; let Q := 2 ^ w
    let x := srRectDemHistInst rExp iExp jExp M t inst eyMask Bd PHI X_OUT Y_OUT Z_OUT
    Ends lim Prog dp srPackRectDemHistYStmt ⟨loc, μ⟩
      (srPackRectDemHistYSteps numI numJ nAB nBC Q) fun σ =>
        (∀ r < 14, σ.loc r = loc r) ∧
        Seg σ.mem Y_OUT x.Y ∧
        (∀ a, a < Y_OUT ∨ Y_OUT + nBC * nAB * Q ≤ a → σ.mem a = μ a) := by
  dsimp only
  set d := incMixDims [IncFactor.dense rExp iExp jExp 1] M
  set nAB := d.AB ^ t; set nBC := d.BC ^ t; set Q := 2 ^ w
  set x := srRectDemHistInst rExp iExp jExp M t inst eyMask Bd PHI X_OUT Y_OUT Z_OUT
  have hQ_pos : 0 < Q := Nat.two_pow_pos w
  have hnAB_pos : 0 < nAB := by
    simp only [nAB, d, incMixDims, IncFactor.dims1, IncFactor.mult, incDimsMul, incDimsPow,
      List.foldr_cons, List.foldr_nil, pow_one, mul_one]; positivity
  have hnBC_pos : 0 < nBC := by
    simp only [nBC, d, incMixDims, IncFactor.dims1, IncFactor.mult, incDimsMul, incDimsPow,
      List.foldr_cons, List.foldr_nil, pow_one, mul_one]; positivity
  have hlenY_eq : nBC * nAB * Q = x.Y.length := by
    simp only [x, srRectDemHistInst, List.length_map, List.length_range, nAB, nBC, d, Q]
  have hlen_le_sp : nBC * nAB * Q ≤ lim.space := by omega
  have hBCAB_le_sp : nBC * nAB ≤ lim.space := le_trans (Nat.le_mul_of_pos_right _ hQ_pos) hlen_le_sp
  rcases hloc with ⟨h1, h2, h4, h5, h6, h7, h11, h13⟩
  unfold srPackRectDemHistYStmt srPackRectDemHistYSteps
  refine sr_setThen ((nBC * nAB * Q : ℕ) : ℤ) ?_
    (sr_gv_mulN (sr_gv_mulN (sr_gv_var h5) (sr_gv_var h4) (by omega)) (sr_gv_var h6) (by omega))
    (by light_time)
  set loc1 := Function.update loc 14 ((nBC * nAB * Q : ℕ) : ℤ)
  refine sr_next (24 * (nBC * nAB * Q) + 12)
    (srRectZeroArr_ends (rBase := 13) (rLen := 14) (rIdx := 15) (base := Y_OUT) (len := nBC * nAB * Q)
      (by omega) (by omega) (by simp [loc1, h13]) (by simp [loc1]) hsp_out hsw hw1)
    (by simp only [Expr.cost]; omega) ?_
  rintro ⟨loc2, μ2⟩ ⟨hloc2, hzero2, hpres2⟩; dsimp only at hloc2 hzero2 hpres2
  refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega)) (by light_time)
  let valY (iLim jLim k : ℕ) : ℤ :=
    let e := k % Q; let r := k / Q; let ab := r % nAB; let bc := r / nAB
    if h : ab < numI ∧ bc < numJ ∧ (ab < iLim ∨ (ab = iLim ∧ bc < jLim)) then
      if eyMask ⟨ab, h.1⟩ ⟨bc, h.2.1⟩ = true ∧ (inst.T ⟨ab, h.1⟩ ⟨bc, h.2.1⟩).val = e then 1 else 0
    else 0
  let Iout (iIdx : ℕ) (σ : State) : Prop :=
    iIdx ≤ numI ∧ (∀ r < 14, σ.loc r = loc r) ∧ σ.loc 15 = (iIdx : ℤ) ∧
    (∀ k < nBC * nAB * Q, σ.mem (Y_OUT + k) = valY iIdx 0 k) ∧
    (∀ a, a < Y_OUT ∨ Y_OUT + nBC * nAB * Q ≤ a → σ.mem a = μ a)
  refine (Ends.while (Q := Iout numI) Iout numI (fun _ => 95 * numJ + 25) ?_ ?_ ?_).mono (by
    have hcc : (v 15 <' v 1).cost = 3 := rfl
    simp only [hcc, Expr.cost, Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hmul : numI * (3 + 1 + (95 * numJ + 25)) = 95 * (numI * numJ) + 29 * numI := by ring
    omega)
    (fun σ ⟨_, hlocf, _, hmemf, hpresf⟩ => by
      refine ⟨hlocf, ?_, hpresf⟩
      intro k hk
      have hk' : k < nBC * nAB * Q := by omega
      rw [hmemf k hk']
      simp only [x, srRectDemHistInst, valY, Q, nAB, nBC, d, List.getElem_map, List.getElem_range]
      split_ifs <;> simp_all)
  · refine ⟨Nat.zero_le _, fun r hr => by
      simp [Function.update_of_ne (by omega : r ≠ 15), hloc2 r (by omega), loc1,
        Function.update_of_ne (by omega : r ≠ 14)],
      by simp, fun k hk => by simp [hzero2 k hk, valY], hpres2⟩
  · intro iIdx ⟨loci, μi⟩ hiIdx ⟨_, hloci, h15i, hmemi, hpresi⟩; dsimp only at hloci h15i hmemi hpresi
    have h1i : loci 1 = (numI : ℤ) := (hloci 1 (by omega)).trans h1
    have h2i : loci 2 = (numJ : ℤ) := (hloci 2 (by omega)).trans h2
    have h4i : loci 4 = (nAB : ℤ) := (hloci 4 (by omega)).trans h4
    have h6i : loci 6 = (Q : ℤ) := (hloci 6 (by omega)).trans h6
    have h7i : loci 7 = (T_TAB : ℤ) := (hloci 7 (by omega)).trans h7
    have h11i : loci 11 = (EY_MASK : ℤ) := (hloci 11 (by omega)).trans h11
    have h13i : loci 13 = (Y_OUT : ℤ) := (hloci 13 (by omega)).trans h13
    refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h15i, h1i]; omega, ?_⟩
    refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega)) (by light_time)
    set li1 := Function.update loci 16 (0 : ℤ)
    let Iin (jIdx : ℕ) (σ : State) : Prop :=
      jIdx ≤ numJ ∧ (∀ r < 16, σ.loc r = loci r) ∧ σ.loc 16 = (jIdx : ℤ) ∧
      (∀ k < nBC * nAB * Q, σ.mem (Y_OUT + k) = valY iIdx jIdx k) ∧
      (∀ a, a < Y_OUT ∨ Y_OUT + nBC * nAB * Q ≤ a → σ.mem a = μ a)
    refine sr_next (95 * numJ + 10)
      ((Ends.while (Q := Iin numJ) Iin numJ (fun _ => 90) ?_ ?_ ?_).mono (by
        have hcc : (v 16 <' v 2).cost = 3 := rfl
        simp only [hcc, Finset.sum_const, Finset.card_range, smul_eq_mul]; omega) (fun _ h => h))
      (by simp only [Expr.cost]; omega) ?_
    · exact ⟨Nat.zero_le _, fun r hr => by simp [li1, Function.update_of_ne (by omega : r ≠ 16)], by simp [li1],
        hmemi, hpresi⟩
    · intro jIdx ⟨locj, μj⟩ hjIdx ⟨_, hlocj, h16j, hmemj, hpresj⟩; dsimp only at hlocj h16j hmemj hpresj
      have h2j : locj 2 = (numJ : ℤ) := (hlocj 2 (by omega)).trans h2i
      have h4j : locj 4 = (nAB : ℤ) := (hlocj 4 (by omega)).trans h4i
      have h6j : locj 6 = (Q : ℤ) := (hlocj 6 (by omega)).trans h6i
      have h7j : locj 7 = (T_TAB : ℤ) := (hlocj 7 (by omega)).trans h7i
      have h11j : locj 11 = (EY_MASK : ℤ) := (hlocj 11 (by omega)).trans h11i
      have h13j : locj 13 = (Y_OUT : ℤ) := (hlocj 13 (by omega)).trans h13i
      have h15j : locj 15 = (iIdx : ℤ) := (hlocj 15 (by omega)).trans h15i
      refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h16j, h2j]; omega, ?_⟩
      set offIJ := iIdx * numJ + jIdx
      have hij_lt : offIJ < numI * numJ := by
        have := Nat.mul_le_mul_right numJ hiIdx; rw [Nat.succ_mul] at this; omega
      refine sr_setThen (offIJ : ℤ) ?_
        (sr_gv_addN (sr_gv_mulN (sr_gv_var h15j) (sr_gv_var h2j) (by omega)) (sr_gv_var h16j) (by omega))
        (by light_time)
      set lj1 := Function.update locj 17 (offIJ : ℤ)
      set mVal : ℤ := if eyMask ⟨iIdx, hiIdx⟩ ⟨jIdx, hjIdx⟩ then 1 else 0
      have hm_ey : μj (EY_MASK + offIJ) = mVal := by
        have hpr := hpresj (EY_MASK + offIJ) (by
          by_contra h; push Not at h; exact (hdisj _ h.1 h.2).2.elim (by omega) (by omega))
        rw [show EY_MASK + offIJ = EY_MASK + iIdx * numJ + jIdx by omega] at hpr ⊢
        exact hpr.trans (hEY ⟨iIdx, hiIdx⟩ ⟨jIdx, hjIdx⟩)
      refine sr_setThen mVal ?_
        (sr_gv_load (sr_gv_addN (sr_gv_var (by simp [lj1, h11j])) (sr_gv_var (by simp [lj1])) (by omega))
          (by omega) hm_ey) (by light_time)
      set lj2 := Function.update lj1 18 mVal
      let itePost (σ' : State) : Prop :=
        (∀ r < 17, σ'.loc r = locj r) ∧
        (∀ k < nBC * nAB * Q, σ'.mem (Y_OUT + k) = valY iIdx (jIdx + 1) k) ∧
        (∀ a, a < Y_OUT ∨ Y_OUT + nBC * nAB * Q ≤ a → σ'.mem a = μ a)
      refine sr_next 55 (Ends.ite (Q := itePost) 45 ⟨trivial, by simp [Expr.Safe]; omega⟩
        (fun hm1 => by
          have hmask : eyMask ⟨iIdx, hiIdx⟩ ⟨jIdx, hjIdx⟩ = true := by
            by_contra hm; have : mVal = 0 := by simp [mVal, hm]
            simp [Cond.Holds, Expr.val, lj2, this] at hm1
          set eT : ℕ := (inst.T ⟨iIdx, hiIdx⟩ ⟨jIdx, hjIdx⟩).val
          have heT_lt : eT < Q := ZMod.val_lt _
          have hm_t : μj (T_TAB + offIJ) = (eT : ℤ) := by
            have hpr := hpresj (T_TAB + offIJ) (by
              by_contra h; push Not at h; exact (hdisj _ h.1 h.2).1.elim (by omega) (by omega))
            rw [show T_TAB + offIJ = T_TAB + iIdx * numJ + jIdx by omega] at hpr ⊢
            exact hpr.trans (hT ⟨iIdx, hiIdx⟩ ⟨jIdx, hjIdx⟩)
          refine sr_setThen (eT : ℤ) ?_
            (sr_gv_load (sr_gv_addN (sr_gv_var (by simp [lj2, lj1, h7j])) (sr_gv_var (by simp [lj2, lj1])) (by omega))
              (by omega) hm_t) (by light_time)
          set lj3 := Function.update lj2 19 (eT : ℤ)
          set idx := (jIdx * nAB + iIdx) * Q + eT
          have hi_lt : iIdx < nAB := lt_of_lt_of_le hiIdx hI
          have hj_lt : jIdx < nBC := lt_of_lt_of_le hjIdx hJ
          have hji_lt : jIdx * nAB + iIdx < nBC * nAB := by
            have := Nat.mul_le_mul_right nAB hj_lt; rw [Nat.succ_mul] at this; omega
          have hidx_lt : idx < nBC * nAB * Q := by
            have := Nat.mul_le_mul_right Q hji_lt; rw [Nat.succ_mul] at this; omega
          have hidx_gv : SrGives lim ⟨lj3, μj⟩ ((v 16 *' v 4 +' v 15) *' v 6 +' v 19) (idx : ℤ) :=
            sr_gv_addN (sr_gv_mulN (sr_gv_addN (sr_gv_mulN (sr_gv_var (by simp [lj3, lj2, lj1, h16j]))
              (sr_gv_var (by simp [lj3, lj2, lj1, h4j])) (by omega))
              (sr_gv_var (by simp [lj3, lj2, lj1, h15j])) (by omega))
              (sr_gv_var (by simp [lj3, lj2, lj1, h6j])) (by omega))
              (sr_gv_var (by simp [lj3])) (by omega)
          refine sr_store (Y_OUT + idx) 1 ?_
            ⟨sr_gv_addN (sr_gv_var (by simp [lj3, lj2, lj1, h13j])) hidx_gv (by omega),
             sr_gv_const (c := 1) hw1, by omega⟩ (by light_time)
          refine ⟨fun r hr => by simp [lj3, lj2, lj1, Function.update_of_ne (by omega : r ≠ 17),
            Function.update_of_ne (by omega : r ≠ 18), Function.update_of_ne (by omega : r ≠ 19)],
            fun k hk => ?_, fun a ha => by dsimp only; rw [Function.update_of_ne (by omega)]; exact hpresj a ha⟩
          dsimp only
          by_cases hk_eq : k = idx
          · subst hk_eq; rw [Function.update_self]
            have hmQ : idx % Q = eT := by dsimp only [idx]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt heT_lt]
            have hdQ : idx / Q = jIdx * nAB + iIdx := by
              dsimp only [idx]; rw [mul_comm _ Q, Nat.mul_add_div hQ_pos, Nat.div_eq_of_lt heT_lt, add_zero]
            have hmN : (jIdx * nAB + iIdx) % nAB = iIdx := by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hi_lt]
            have hdN : (jIdx * nAB + iIdx) / nAB = jIdx := by
              rw [mul_comm _ nAB, Nat.mul_add_div hnAB_pos, Nat.div_eq_of_lt hi_lt, add_zero]
            dsimp only [valY]; rw [hmQ, hdQ, hmN, hdN]; simp [hiIdx, hjIdx, hmask, eT]
          · rw [Function.update_of_ne (by omega), hmemj k hk]; dsimp only [valY]
            by_cases hcond : k / Q % nAB < numI ∧ k / Q / nAB < numJ ∧
                (k / Q % nAB < iIdx ∨ k / Q % nAB = iIdx ∧ k / Q / nAB < jIdx)
            · rw [dif_pos hcond, dif_pos ⟨hcond.1, hcond.2.1, by omega⟩]
            · rw [dif_neg hcond]
              by_cases hcond2 : k / Q % nAB < numI ∧ k / Q / nAB < numJ ∧
                  (k / Q % nAB < iIdx ∨ k / Q % nAB = iIdx ∧ k / Q / nAB < jIdx + 1)
              · rw [dif_pos hcond2]
                have hi_eq : k / Q % nAB = iIdx := by omega
                have hj_eq : k / Q / nAB = jIdx := by omega
                have he_ne : eT ≠ k % Q := by
                  intro heq; apply hk_eq
                  have h1' : k = k / Q * Q + k % Q := (Nat.div_add_mod' k Q).symm
                  have h2' : k / Q = k / Q / nAB * nAB + k / Q % nAB := (Nat.div_add_mod' (k / Q) nAB).symm
                  dsimp only [idx]; rw [h1', h2', hi_eq, hj_eq, heq]
                have hT_eq : (inst.T ⟨k / Q % nAB, hcond2.1⟩ ⟨k / Q / nAB, hcond2.2.1⟩).val = eT := by
                  dsimp only [eT]
                  rw [show (⟨k / Q % nAB, hcond2.1⟩ : Fin numI) = ⟨iIdx, hiIdx⟩ from Fin.ext hi_eq,
                      show (⟨k / Q / nAB, hcond2.2.1⟩ : Fin numJ) = ⟨jIdx, hjIdx⟩ from Fin.ext hj_eq]
                rw [hT_eq, if_neg (by tauto)]
              · rw [dif_neg hcond2])
        (fun hm0 => by
          have hmask : eyMask ⟨iIdx, hiIdx⟩ ⟨jIdx, hjIdx⟩ = false := by
            cases hm : eyMask ⟨iIdx, hiIdx⟩ ⟨jIdx, hjIdx⟩
            · rfl
            · exfalso; apply hm0; simp [Cond.Holds, Expr.val, lj2, mVal, hm]
          refine (Ends.skip ?_).mono (Nat.zero_le _) (fun _ h => h)
          refine ⟨fun r hr => by simp [lj2, lj1, Function.update_of_ne (by omega : r ≠ 17),
            Function.update_of_ne (by omega : r ≠ 18)], fun k hk => ?_, hpresj⟩
          dsimp only; rw [hmemj k hk]; dsimp only [valY]
          by_cases hcond : k / Q % nAB < numI ∧ k / Q / nAB < numJ ∧
              (k / Q % nAB < iIdx ∨ k / Q % nAB = iIdx ∧ k / Q / nAB < jIdx)
          · rw [dif_pos hcond, dif_pos ⟨hcond.1, hcond.2.1, by omega⟩]
          · rw [dif_neg hcond]
            by_cases hcond2 : k / Q % nAB < numI ∧ k / Q / nAB < numJ ∧
                (k / Q % nAB < iIdx ∨ k / Q % nAB = iIdx ∧ k / Q / nAB < jIdx + 1)
            · rw [dif_pos hcond2]
              have hi_eq : k / Q % nAB = iIdx := by omega
              have hj_eq : k / Q / nAB = jIdx := by omega
              have hm_eq : eyMask ⟨k / Q % nAB, hcond2.1⟩ ⟨k / Q / nAB, hcond2.2.1⟩ = false := by
                rw [show (⟨k / Q % nAB, hcond2.1⟩ : Fin numI) = ⟨iIdx, hiIdx⟩ from Fin.ext hi_eq,
                    show (⟨k / Q / nAB, hcond2.2.1⟩ : Fin numJ) = ⟨jIdx, hjIdx⟩ from Fin.ext hj_eq, hmask]
              rw [hm_eq]; simp
            · rw [dif_neg hcond2]) (by light_time)) (by simp only [Expr.cost]; omega) ?_
      rintro ⟨loca, μa⟩ ⟨hloca, hmema, hpresa⟩; dsimp only at hloca hmema hpresa
      refine sr_set ((jIdx + 1 : ℕ) : ℤ) ?_
        (sr_gv_addN (sr_gv_var ((hloca 16 (by omega)).trans h16j)) (sr_gv_const (c := 1) hw1) (by
          have : numJ ≤ lim.space := le_trans hJ (le_trans (Nat.le_mul_of_pos_right _ hnAB_pos) hBCAB_le_sp)
          omega)) (by light_time)
      exact ⟨hjIdx, fun r hr => by simp [Function.update_of_ne (by omega : r ≠ 16), hloca r (by omega), hlocj r hr],
        by simp, hmema, hpresa⟩
    · intro ⟨locf, μf⟩ hI'; have ⟨_, hlocf, h16f, _, _⟩ := hI'; dsimp only at hlocf h16f
      exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h16f, (hlocf 2 (by omega)).trans h2i]; omega, hI'⟩
    · rintro ⟨locf, μf⟩ ⟨_, hlocf, _, hmemf, hpresf⟩; dsimp only at hlocf hmemf hpresf
      refine sr_set ((iIdx + 1 : ℕ) : ℤ) ?_
        (sr_gv_addN (sr_gv_var ((hlocf 15 (by omega)).trans h15i)) (sr_gv_const (c := 1) hw1) (by
          have : numI ≤ lim.space := le_trans hI (le_trans (Nat.le_mul_of_pos_left _ hnBC_pos) hBCAB_le_sp)
          omega)) (by light_time)
      refine ⟨hiIdx, fun r hr => by simp [Function.update_of_ne (by omega : r ≠ 15), hlocf r (by omega), hloci r hr],
        by simp, fun k hk => ?_, hpresf⟩
      dsimp only; rw [hmemf k hk]; dsimp only [valY]
      by_cases h1' : k / Q % nAB < numI ∧ k / Q / nAB < numJ ∧
          (k / Q % nAB < iIdx ∨ k / Q % nAB = iIdx ∧ k / Q / nAB < numJ)
      · rw [dif_pos h1', dif_pos ⟨h1'.1, h1'.2.1, by omega⟩]
      · rw [dif_neg h1', dif_neg (fun ⟨ha, hb, hc⟩ => h1' ⟨ha, hb, by
          rcases hc with hc | ⟨_, h0'⟩
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hlt | heq
            · exact Or.inl hlt
            · exact Or.inr ⟨heq, hb⟩
          · exact absurd h0' (Nat.not_lt_zero _)⟩)]
  · intro ⟨locf, μf⟩ hI'; have ⟨_, hlocf, h15f, _, _⟩ := hI'; dsimp only at hlocf h15f
    exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h15f, (hlocf 1 (by omega)).trans h1]; omega, hI'⟩

/-- **Exact Light-RAM Specification of `srPackRectDemHistBody`**:
packs both `X_OUT` and `Y_OUT` matching `srRectDemHistInst` in
`O(nAB * nAC * Q + nBC * nAB * Q + totalE)` steps. -/
theorem srPackRectDemHist_ends {lim : Limits} {Prog : Program}
    {dp numR numI numJ w M t Bd PHI X_OUT Y_OUT Z_OUT EY_MASK : ℕ} {rExp iExp jExp : ℚ}
    {inst : SrListInst numR numI numJ w} {eyMask : Fin numI → Fin numJ → Bool} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ)
    (hEY : ∀ (i : Fin numI) (j : Fin numJ), μ (EY_MASK + i.val * numJ + j.val) = if eyMask i j then 1 else 0)
    (hR : numR ≤ (incMixDims [IncFactor.dense rExp iExp jExp 1] M).AC ^ t)
    (hI : numI ≤ (incMixDims [IncFactor.dense rExp iExp jExp 1] M).AB ^ t)
    (hJ : numJ ≤ (incMixDims [IncFactor.dense rExp iExp jExp 1] M).BC ^ t)
    (hsp_in : csr.T_TAB + numI * numJ ≤ lim.space ∧ csr.E_OFF + numR + 1 ≤ lim.space ∧
              csr.E_I + csr.eOff numR ≤ lim.space ∧ csr.E_D + csr.eOff numR ≤ lim.space ∧
              EY_MASK + numI * numJ ≤ lim.space)
    (hsp_X : X_OUT + (incMixDims [IncFactor.dense rExp iExp jExp 1] M).AB ^ t *
      (incMixDims [IncFactor.dense rExp iExp jExp 1] M).AC ^ t * 2 ^ w ≤ lim.space)
    (hsp_Y : Y_OUT + (incMixDims [IncFactor.dense rExp iExp jExp 1] M).BC ^ t *
      (incMixDims [IncFactor.dense rExp iExp jExp 1] M).AB ^ t * 2 ^ w ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw1 : (1 : ℤ) ≤ lim.word)
    (hdisjX : ∀ a, X_OUT ≤ a →
      a < X_OUT + (incMixDims [IncFactor.dense rExp iExp jExp 1] M).AB ^ t *
        (incMixDims [IncFactor.dense rExp iExp jExp 1] M).AC ^ t * 2 ^ w →
      (a < csr.T_TAB ∨ csr.T_TAB + numI * numJ ≤ a) ∧
      (a < csr.E_OFF ∨ csr.E_OFF + numR + 1 ≤ a) ∧
      (a < csr.E_I ∨ csr.E_I + csr.eOff numR ≤ a) ∧
      (a < csr.E_D ∨ csr.E_D + csr.eOff numR ≤ a) ∧
      (a < EY_MASK ∨ EY_MASK + numI * numJ ≤ a))
    (hdisjY : ∀ a, Y_OUT ≤ a →
      a < Y_OUT + (incMixDims [IncFactor.dense rExp iExp jExp 1] M).BC ^ t *
        (incMixDims [IncFactor.dense rExp iExp jExp 1] M).AB ^ t * 2 ^ w →
      (a < csr.T_TAB ∨ csr.T_TAB + numI * numJ ≤ a) ∧
      (a < EY_MASK ∨ EY_MASK + numI * numJ ≤ a) ∧
      (a < X_OUT ∨ X_OUT + (incMixDims [IncFactor.dense rExp iExp jExp 1] M).AB ^ t *
        (incMixDims [IncFactor.dense rExp iExp jExp 1] M).AC ^ t * 2 ^ w ≤ a)) :
    let d := incMixDims [IncFactor.dense rExp iExp jExp 1] M
    let nAC : ℕ := d.AC ^ t; let nAB : ℕ := d.AB ^ t; let nBC : ℕ := d.BC ^ t; let Q : ℕ := 2 ^ w
    let x := srRectDemHistInst rExp iExp jExp M t inst eyMask Bd PHI X_OUT Y_OUT Z_OUT
    Ends lim Prog dp srPackRectDemHistBody
      ⟨frame [(numR : ℤ), numI, numJ, nAC, nAB, nBC, Q,
              csr.T_TAB, csr.E_OFF, csr.E_I, csr.E_D, EY_MASK, X_OUT, Y_OUT], μ⟩
      (srPackRectDemHistSteps numR numI numJ nAC nAB nBC Q (csr.eOff numR)) fun σ =>
        σ.loc 0 = 0 ∧ Seg σ.mem X_OUT x.X ∧ Seg σ.mem Y_OUT x.Y ∧
        (∀ a, (a < X_OUT ∨ X_OUT + nAB * nAC * Q ≤ a) →
              (a < Y_OUT ∨ Y_OUT + nBC * nAB * Q ≤ a) → σ.mem a = μ a) := by
  dsimp only
  set d := incMixDims [IncFactor.dense rExp iExp jExp 1] M
  set nAC := d.AC ^ t; set nAB := d.AB ^ t; set nBC := d.BC ^ t; set Q := 2 ^ w
  unfold srPackRectDemHistBody srPackRectDemHistSteps
  refine sr_next (srPackRectDemHistXSteps numR nAC nAB Q (csr.eOff numR))
    (srPackRectDemHistX_ends (eyMask := eyMask) (Bd := Bd) (PHI := PHI) (Y_OUT := Y_OUT) (Z_OUT := Z_OUT)
      csr hR hI
      (by simp [frame, nAC, nAB, d, Q]) ⟨hsp_in.2.1, hsp_in.2.2.1, hsp_in.2.2.2.1⟩ hsp_X hsw hw1
      (fun a ha1 ha2 => ⟨(hdisjX a ha1 ha2).2.1, (hdisjX a ha1 ha2).2.2.1, (hdisjX a ha1 ha2).2.2.2.1⟩))
    (by omega) ?_
  rintro ⟨loc1, μ1⟩ ⟨hloc1, hsegX, hpres1⟩; dsimp only at hloc1 hsegX hpres1
  have hT1 : ∀ (i : Fin numI) (j : Fin numJ), μ1 (csr.T_TAB + i.val * numJ + j.val) = ((inst.T i j).val : ℤ) := by
    intro i j
    have hij : i.val * numJ + j.val < numI * numJ := by
      have := Nat.mul_le_mul_right numJ i.isLt; rw [Nat.succ_mul] at this; omega
    have hpr := hpres1 (csr.T_TAB + i.val * numJ + j.val) (by
      by_contra h; push Not at h; exact (hdisjX _ h.1 h.2).1.elim (by omega) (by omega))
    exact hpr.trans (csr.hT i j)
  have hEY1 : ∀ (i : Fin numI) (j : Fin numJ), μ1 (EY_MASK + i.val * numJ + j.val) = if eyMask i j then 1 else 0 := by
    intro i j
    have hij : i.val * numJ + j.val < numI * numJ := by
      have := Nat.mul_le_mul_right numJ i.isLt; rw [Nat.succ_mul] at this; omega
    have hpr := hpres1 (EY_MASK + i.val * numJ + j.val) (by
      by_contra h; push Not at h; exact (hdisjX _ h.1 h.2).2.2.2.2.elim (by omega) (by omega))
    exact hpr.trans (hEY i j)
  refine sr_next (srPackRectDemHistYSteps numI numJ nAB nBC Q)
    (srPackRectDemHistY_ends (Bd := Bd) (PHI := PHI) (X_OUT := X_OUT) (Z_OUT := Z_OUT)
      hT1 hEY1 hI hJ
      ⟨by simpa [frame] using hloc1 1 (by omega), by simpa [frame] using hloc1 2 (by omega),
       by simpa [frame, nAB, d] using hloc1 4 (by omega), by simpa [frame, nBC, d] using hloc1 5 (by omega),
       by simpa [frame, Q] using hloc1 6 (by omega), by simpa [frame] using hloc1 7 (by omega),
       by simpa [frame] using hloc1 11 (by omega), by simpa [frame] using hloc1 13 (by omega)⟩
      ⟨hsp_in.1, hsp_in.2.2.2.2⟩ hsp_Y hsw hw1
      (fun a ha1 ha2 => ⟨(hdisjY a ha1 ha2).1, (hdisjY a ha1 ha2).2.1⟩))
    (by omega) ?_
  rintro ⟨loc2, μ2⟩ ⟨_, hsegY, hpres2⟩; dsimp only at hsegY hpres2
  refine sr_set (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega)) (by light_time)
  refine ⟨by simp, ?_, hsegY, fun a haX haY => (hpres2 a haY).trans (hpres1 a haX)⟩
  intro k hk
  have hlenX : (srRectDemHistInst rExp iExp jExp M t inst eyMask Bd PHI X_OUT Y_OUT Z_OUT).X.length =
      nAB * nAC * Q := by simp [srRectDemHistInst, nAB, nAC, d, Q]
  have hpr := hpres2 (X_OUT + k) (by
    by_contra h; push Not at h; exact (hdisjY _ h.1 h.2).2.2.elim (by omega) (by omega))
  exact hpr.trans (hsegX k hk)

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
# Stage 1 Rectangular Request-Degree Light-RAM Packer (`ModSrNodeStepHistRamReq`)

Implements and verifies `srPackRectReqDegBody` and `srPackRectReqDeg_ends`:
packs `X_OUT` (`nAB * nAC * Q`) and `Y_OUT` (`nBC * nAB * Q`) for `srRectReqDegInst`
from `SrListCsr inst μ` + `EY_MASK` in `O(nAB * nAC * Q + nBC * nAB * Q + totalL)` steps.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Light

/-! ## Rectangular Request-Degree Packer (`srPackRectReqDegBody`) -/

/-- Packs `X_OUT` (`nAB * nAC * Q` words) for `srRectReqDegInst` from `L_OFF, L_VAL`.
Expects regs: `0: numR, 2: numJ, 3: nAC, 4: nAB, 6: Q, 8: L_OFF, 9: L_VAL, 11: X_OUT`.
Scratch regs: `13..20`. -/
def srPackRectReqDegXStmt : Stmt :=
  .set 13 (v 4 *' v 3 *' v 6) ;;
  srRectZeroArrStmt 11 13 14 ;;
  .set 14 (k 0) ;;
  .while (v 14 <' v 0)
    (.set 15 (k 0) ;;
     .while (v 15 <' v 2)
       (.set 16 (v 14 *' v 2 +' v 15) ;;
        .set 17 (M (v 8 +' v 16)) ;;
        .set 18 (M (v 8 +' v 16 +' k 1)) ;;
        .while (v 17 <' v 18)
          (.set 19 (M (v 9 +' v 17)) ;;
           .ite (v 19 <' k 0) .skip
             (.ite (v 19 <' v 6)
               (.ite (v 19 =' k 0) (.set 20 (k 0)) (.set 20 (v 6 -' v 19)) ;;
                .store (v 11 +' ((v 15 *' v 3 +' v 14) *' v 6 +' v 20)) (k 1))
               .skip) ;;
           .set 17 (v 17 +' k 1)) ;;
        .set 15 (v 15 +' k 1)) ;;
     .set 14 (v 14 +' k 1))

/-- Packs `Y_OUT` (`nBC * nAB * Q` words) for `srRectReqDegInst` from `T_TAB` and `EY_MASK`.
Expects regs: `1: numI, 2: numJ, 4: nAB, 5: nBC, 6: Q, 7: T_TAB, 10: EY_MASK, 12: Y_OUT`.
Scratch regs: `13..18`. -/
def srPackRectReqDegYStmt : Stmt :=
  .set 13 (v 5 *' v 4 *' v 6) ;;
  srRectZeroArrStmt 12 13 14 ;;
  .set 14 (k 0) ;;
  .while (v 14 <' v 1)
    (.set 15 (k 0) ;;
     .while (v 15 <' v 2)
       (.set 16 (v 14 *' v 2 +' v 15) ;;
        .set 17 (M (v 10 +' v 16)) ;;
        .ite (v 17 =' k 1)
          (.set 18 (M (v 7 +' v 16)) ;;
           .store (v 12 +' ((v 14 *' v 4 +' v 15) *' v 6 +' v 18)) (k 1))
          .skip ;;
        .set 15 (v 15 +' k 1)) ;;
     .set 14 (v 14 +' k 1))

/-- Combined rectangular request-degree packer for `srRectReqDegInst`:
Args (`0..12`): `0: numR, 1: numI, 2: numJ, 3: nAC, 4: nAB, 5: nBC, 6: Q,`
`7: T_TAB, 8: L_OFF, 9: L_VAL, 10: EY_MASK, 11: X_OUT, 12: Y_OUT`. -/
def srPackRectReqDegBody : Stmt :=
  srPackRectReqDegXStmt ;; srPackRectReqDegYStmt ;; .set 0 (k 0)

def srPackRectReqDegXSteps (numR numJ nAC nAB Q totalL : ℕ) : ℕ :=
  24 * (nAB * nAC * Q) + 95 * totalL + 55 * (numR * numJ) + 30 * numR + 80

def srPackRectReqDegYSteps (numI numJ nAB nBC Q : ℕ) : ℕ :=
  24 * (nBC * nAB * Q) + 95 * (numI * numJ) + 30 * numI + 80

def srPackRectReqDegSteps (numR numI numJ nAC nAB nBC Q totalL : ℕ) : ℕ :=
  srPackRectReqDegXSteps numR numJ nAC nAB Q totalL +
  srPackRectReqDegYSteps numI numJ nAB nBC Q + 20

set_option maxHeartbeats 1200000 in
lemma srPackRectReqDegX_ends {lim : Limits} {Prog : Program}
    {dp numR numI numJ w M t Bd PHI X_OUT Y_OUT Z_OUT : ℕ} {rExp iExp jExp : ℚ}
    {inst : SrListInst numR numI numJ w} {eyMask : Fin numI → Fin numJ → Bool} {loc μ : ℕ → ℤ}
    (csr : SrListCsr inst μ)
    (hR : numR ≤ (incMixDims [IncFactor.dense rExp jExp iExp 1] M).AC ^ t)
    (hJ : numJ ≤ (incMixDims [IncFactor.dense rExp jExp iExp 1] M).AB ^ t)
    (hloc : loc 0 = (numR : ℤ) ∧ loc 2 = (numJ : ℤ) ∧
      loc 3 = (((incMixDims [IncFactor.dense rExp jExp iExp 1] M).AC ^ t : ℕ) : ℤ) ∧
      loc 4 = (((incMixDims [IncFactor.dense rExp jExp iExp 1] M).AB ^ t : ℕ) : ℤ) ∧
      loc 6 = ((2 ^ w : ℕ) : ℤ) ∧ loc 8 = (csr.L_OFF : ℤ) ∧
      loc 9 = (csr.L_VAL : ℤ) ∧ loc 11 = (X_OUT : ℤ))
    (hsp_in : csr.L_OFF + numR * numJ + 1 ≤ lim.space ∧
              csr.L_VAL + csr.lOff (numR * numJ) ≤ lim.space)
    (hsp_out : X_OUT + (incMixDims [IncFactor.dense rExp jExp iExp 1] M).AB ^ t *
      (incMixDims [IncFactor.dense rExp jExp iExp 1] M).AC ^ t * 2 ^ w ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw1 : (1 : ℤ) ≤ lim.word)
    (hdisj : ∀ a, X_OUT ≤ a →
      a < X_OUT + (incMixDims [IncFactor.dense rExp jExp iExp 1] M).AB ^ t *
        (incMixDims [IncFactor.dense rExp jExp iExp 1] M).AC ^ t * 2 ^ w →
      (a < csr.L_OFF ∨ csr.L_OFF + numR * numJ + 1 ≤ a) ∧
      (a < csr.L_VAL ∨ csr.L_VAL + csr.lOff (numR * numJ) ≤ a)) :
    let d := incMixDims [IncFactor.dense rExp jExp iExp 1] M
    let nAC := d.AC ^ t; let nAB := d.AB ^ t; let Q := 2 ^ w
    let x := srRectReqDegInst rExp iExp jExp M t inst eyMask Bd PHI X_OUT Y_OUT Z_OUT
    Ends lim Prog dp srPackRectReqDegXStmt ⟨loc, μ⟩
      (srPackRectReqDegXSteps numR numJ nAC nAB Q (csr.lOff (numR * numJ))) fun σ =>
        (∀ r < 13, σ.loc r = loc r) ∧
        Seg σ.mem X_OUT x.X ∧
        (∀ a, a < X_OUT ∨ X_OUT + nAB * nAC * Q ≤ a → σ.mem a = μ a) := by
  dsimp only
  set d := incMixDims [IncFactor.dense rExp jExp iExp 1] M
  set nAC := d.AC ^ t; set nAB := d.AB ^ t; set Q := 2 ^ w
  set x := srRectReqDegInst rExp iExp jExp M t inst eyMask Bd PHI X_OUT Y_OUT Z_OUT
  have hQ_pos : 0 < Q := Nat.two_pow_pos w
  have hnAC_pos : 0 < nAC := by
    simp only [nAC, d, incMixDims, IncFactor.dims1, IncFactor.mult, incDimsMul, incDimsPow,
      List.foldr_cons, List.foldr_nil, pow_one, mul_one]; positivity
  have hnAB_pos : 0 < nAB := by
    simp only [nAB, d, incMixDims, IncFactor.dims1, IncFactor.mult, incDimsMul, incDimsPow,
      List.foldr_cons, List.foldr_nil, pow_one, mul_one]; positivity
  have hlenX_eq : nAB * nAC * Q = x.X.length := by
    simp only [x, srRectReqDegInst, List.length_map, List.length_range, nAB, nAC, d, Q]
  have hlen_le_sp : nAB * nAC * Q ≤ lim.space := by omega
  have hABAC_le_sp : nAB * nAC ≤ lim.space := le_trans (Nat.le_mul_of_pos_right _ hQ_pos) hlen_le_sp
  have hQ_le_sp : Q ≤ lim.space := le_trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos hnAB_pos hnAC_pos)) hlen_le_sp
  rcases hloc with ⟨h0, h2, h3, h4, h6, h8, h9, h11⟩
  unfold srPackRectReqDegXStmt srPackRectReqDegXSteps
  refine sr_setThen ((nAB * nAC * Q : ℕ) : ℤ) ?_
    (sr_gv_mulN (sr_gv_mulN (sr_gv_var h4) (sr_gv_var h3) (by omega)) (sr_gv_var h6) (by omega))
    (by light_time)
  set loc1 := Function.update loc 13 ((nAB * nAC * Q : ℕ) : ℤ)
  refine sr_next (24 * (nAB * nAC * Q) + 12)
    (srRectZeroArr_ends (rBase := 11) (rLen := 13) (rIdx := 14) (base := X_OUT) (len := nAB * nAC * Q)
      (by omega) (by omega) (by simp [loc1, h11]) (by simp [loc1]) hsp_out hsw hw1)
    (by simp only [Expr.cost]; omega) ?_
  rintro ⟨loc2, μ2⟩ ⟨hloc2, hzero2, hpres2⟩; dsimp only at hloc2 hzero2 hpres2
  refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega)) (by light_time)
  let valX (vLim jLim k : ℕ) : ℤ :=
    let e := k % Q; let r := k / Q; let v' := r % nAC; let j' := r / nAC
    if h : v' < numR ∧ j' < numJ ∧ (v' < vLim ∨ (v' = vLim ∧ j' < jLim)) then
      if (-(e : ZMod (2 ^ w))) ∈ inst.L ⟨v', h.1⟩ ⟨j', h.2.1⟩ then 1 else 0
    else 0
  let Iout (vIdx : ℕ) (σ : State) : Prop :=
    vIdx ≤ numR ∧ (∀ r < 13, σ.loc r = loc r) ∧ σ.loc 14 = (vIdx : ℤ) ∧
    (∀ k < nAB * nAC * Q, σ.mem (X_OUT + k) = valX vIdx 0 k) ∧
    (∀ a, a < X_OUT ∨ X_OUT + nAB * nAC * Q ≤ a → σ.mem a = μ a)
  have hsum_v : ∑ vIdx ∈ Finset.range numR,
      (95 * (csr.lOff ((vIdx + 1) * numJ) - csr.lOff (vIdx * numJ)) + 55 * numJ + 25) =
      95 * csr.lOff (numR * numJ) + 55 * (numR * numJ) + 25 * numR := by
    have htele_v : ∀ m ≤ numR,
        ∑ vIdx ∈ Finset.range m, (csr.lOff ((vIdx + 1) * numJ) - csr.lOff (vIdx * numJ)) = csr.lOff (m * numJ) := by
      intro m; induction m with
      | zero => intro _; simp [csr.hlOff_zero]
      | succ m ih =>
        intro hm; rw [Finset.sum_range_succ, ih (by omega)]
        have hmono : csr.lOff (m * numJ) ≤ csr.lOff ((m + 1) * numJ) :=
          csr.lOff_mono_le (Nat.mul_le_mul_right numJ (Nat.le_succ m)) (Nat.mul_le_mul_right numJ hm)
        omega
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, ← Finset.mul_sum]
    rw [htele_v numR le_rfl]; ring
  refine (Ends.while (Q := Iout numR) Iout numR
    (fun vIdx => 95 * (csr.lOff ((vIdx + 1) * numJ) - csr.lOff (vIdx * numJ)) + 55 * numJ + 25)
    ?_ ?_ ?_).mono (by
      have hcc : (v 14 <' v 0).cost = 3 := rfl
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, hsum_v]
      simp only [hcc, Expr.cost]; omega) (fun σ ⟨_, hlocf, _, hmemf, hpresf⟩ => by
      refine ⟨hlocf, ?_, hpresf⟩
      intro k hk
      have hk' : k < nAB * nAC * Q := by omega
      rw [hmemf k hk']
      simp only [x, srRectReqDegInst, valX, Q, nAB, nAC, d, List.getElem_map, List.getElem_range]
      split_ifs <;> simp_all)
  · refine ⟨Nat.zero_le _, fun r hr => by
      simp [Function.update_of_ne (by omega : r ≠ 14), hloc2 r (by omega), loc1,
        Function.update_of_ne (by omega : r ≠ 13)],
      by simp, fun k hk => by simp [hzero2 k hk, valX], hpres2⟩
  · intro vIdx ⟨locv, μv⟩ hvIdx ⟨_, hlocv, h14v, hmemv, hpresv⟩; dsimp only at hlocv h14v hmemv hpresv
    have h0v : locv 0 = (numR : ℤ) := (hlocv 0 (by omega)).trans h0
    have h2v : locv 2 = (numJ : ℤ) := (hlocv 2 (by omega)).trans h2
    have h3v : locv 3 = (nAC : ℤ) := (hlocv 3 (by omega)).trans h3
    have h6v : locv 6 = (Q : ℤ) := (hlocv 6 (by omega)).trans h6
    have h8v : locv 8 = (csr.L_OFF : ℤ) := (hlocv 8 (by omega)).trans h8
    have h9v : locv 9 = (csr.L_VAL : ℤ) := (hlocv 9 (by omega)).trans h9
    have h11v : locv 11 = (X_OUT : ℤ) := (hlocv 11 (by omega)).trans h11
    refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h14v, h0v]; omega, ?_⟩
    refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega)) (by light_time)
    set lv1 := Function.update locv 15 (0 : ℤ)
    let Ij (jIdx : ℕ) (σ : State) : Prop :=
      jIdx ≤ numJ ∧ (∀ r < 15, σ.loc r = locv r) ∧ σ.loc 15 = (jIdx : ℤ) ∧
      (∀ k < nAB * nAC * Q, σ.mem (X_OUT + k) = valX vIdx jIdx k) ∧
      (∀ a, a < X_OUT ∨ X_OUT + nAB * nAC * Q ≤ a → σ.mem a = μ a)
    have hsum_j : ∑ jIdx ∈ Finset.range numJ,
        (95 * (csr.lOff (vIdx * numJ + jIdx + 1) - csr.lOff (vIdx * numJ + jIdx)) + 50) =
        95 * (csr.lOff ((vIdx + 1) * numJ) - csr.lOff (vIdx * numJ)) + 50 * numJ := by
      have htele_j : ∀ m ≤ numJ,
          ∑ jIdx ∈ Finset.range m, (csr.lOff (vIdx * numJ + jIdx + 1) - csr.lOff (vIdx * numJ + jIdx)) =
            csr.lOff (vIdx * numJ + m) - csr.lOff (vIdx * numJ) := by
        intro m; induction m with
        | zero => intro _; simp
        | succ m ih =>
          intro hm; rw [Finset.sum_range_succ, ih (by omega)]
          have h1 : csr.lOff (vIdx * numJ) ≤ csr.lOff (vIdx * numJ + m) :=
            csr.lOff_mono_le (Nat.le_add_right _ _) (by
              have := Nat.mul_le_mul_right numJ hvIdx; rw [Nat.succ_mul] at this; omega)
          have h2 : csr.lOff (vIdx * numJ + m) ≤ csr.lOff (vIdx * numJ + m + 1) :=
            csr.hlOff_mono (vIdx * numJ + m) (by
              have := Nat.mul_le_mul_right numJ hvIdx; rw [Nat.succ_mul] at this; omega)
          rw [show vIdx * numJ + (m + 1) = vIdx * numJ + m + 1 by omega]; omega
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, ← Finset.mul_sum]
      rw [htele_j numJ le_rfl, show vIdx * numJ + numJ = (vIdx + 1) * numJ by ring]; ring
    refine sr_next (95 * (csr.lOff ((vIdx + 1) * numJ) - csr.lOff (vIdx * numJ)) + 55 * numJ + 10)
      ((Ends.while (Q := Ij numJ) Ij numJ
        (fun jIdx => 95 * (csr.lOff (vIdx * numJ + jIdx + 1) - csr.lOff (vIdx * numJ + jIdx)) + 50)
        ?_ ?_ ?_).mono (by
          have hcc : (v 15 <' v 2).cost = 3 := rfl
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, hsum_j]
          simp only [hcc]; omega) (fun _ h => h))
      (by simp only [Expr.cost]; omega) ?_
    · exact ⟨Nat.zero_le _, fun r hr => by simp [lv1, Function.update_of_ne (by omega : r ≠ 15)], by simp [lv1],
        hmemv, hpresv⟩
    · intro jIdx ⟨locj, μj⟩ hjIdx ⟨_, hlocj, h15j, hmemj, hpresj⟩; dsimp only at hlocj h15j hmemj hpresj
      have h2j : locj 2 = (numJ : ℤ) := (hlocj 2 (by omega)).trans h2v
      have h3j : locj 3 = (nAC : ℤ) := (hlocj 3 (by omega)).trans h3v
      have h6j : locj 6 = (Q : ℤ) := (hlocj 6 (by omega)).trans h6v
      have h8j : locj 8 = (csr.L_OFF : ℤ) := (hlocj 8 (by omega)).trans h8v
      have h9j : locj 9 = (csr.L_VAL : ℤ) := (hlocj 9 (by omega)).trans h9v
      have h11j : locj 11 = (X_OUT : ℤ) := (hlocj 11 (by omega)).trans h11v
      have h14j : locj 14 = (vIdx : ℤ) := (hlocj 14 (by omega)).trans h14v
      refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h15j, h2j]; omega, ?_⟩
      set vj := vIdx * numJ + jIdx
      have hvj_lt : vj < numR * numJ := by
        have := Nat.mul_le_mul_right numJ hvIdx; rw [Nat.succ_mul] at this; omega
      refine sr_setThen (vj : ℤ) ?_
        (sr_gv_addN (sr_gv_mulN (sr_gv_var h14j) (sr_gv_var h2j) (by omega)) (sr_gv_var h15j) (by omega))
        (by light_time)
      set lj1 := Function.update locj 16 (vj : ℤ)
      have hm_lo : μj (csr.L_OFF + vj) = (csr.lOff vj : ℤ) :=
        (hpresj _ (by by_contra h; push Not at h; exact (hdisj _ h.1 h.2).1.elim (by omega) (by omega))).trans
          (csr.hlOff_mem vj (by omega))
      have hm_hi : μj (csr.L_OFF + vj + 1) = (csr.lOff (vj + 1) : ℤ) := by
        have hpr := hpresj (csr.L_OFF + vj + 1) (by
          by_contra h; push Not at h; exact (hdisj _ h.1 h.2).1.elim (by omega) (by omega))
        rw [show csr.L_OFF + vj + 1 = csr.L_OFF + (vj + 1) by omega] at hpr ⊢
        exact hpr.trans (csr.hlOff_mem (vj + 1) (by omega))
      refine sr_setThen (csr.lOff vj : ℤ) ?_
        (sr_gv_load (sr_gv_addN (sr_gv_var (by simp [lj1, h8j])) (sr_gv_var (by simp [lj1])) (by omega))
          (by omega) hm_lo) (by light_time)
      set lj2 := Function.update lj1 17 (csr.lOff vj : ℤ)
      refine sr_setThen (csr.lOff (vj + 1) : ℤ) ?_
        (sr_gv_load (sr_gv_addN (sr_gv_addN (sr_gv_var (by simp [lj2, lj1, h8j])) (sr_gv_var (by simp [lj2, lj1])) (by omega))
          (sr_gv_const (c := 1) hw1) (by omega)) (by omega) hm_hi) (by light_time)
      set lj3 := Function.update lj2 18 (csr.lOff (vj + 1) : ℤ)
      let pLo := csr.lOff vj; let pHi := csr.lOff (vj + 1)
      have hlo_le_hi : pLo ≤ pHi := csr.hlOff_mono vj hvj_lt
      have hhi_le_tot : pHi ≤ csr.lOff (numR * numJ) := csr.lOff_mono_le (by omega) le_rfl
      let hitP (u e : ℕ) : Prop :=
        ∃ t' < u, 0 ≤ μ (csr.L_VAL + (pLo + t')) ∧ μ (csr.L_VAL + (pLo + t')) < (Q : ℤ) ∧
          (if μ (csr.L_VAL + (pLo + t')) = 0 then 0 else Q - (μ (csr.L_VAL + (pLo + t'))).toNat) = e
      let Ip (u : ℕ) (σ : State) : Prop :=
        u ≤ pHi - pLo ∧ (∀ r < 17, σ.loc r = lj3 r) ∧
        σ.loc 17 = ((pLo + u : ℕ) : ℤ) ∧ σ.loc 18 = (pHi : ℤ) ∧
        (∀ k < nAB * nAC * Q,
          let e := k % Q; let r := k / Q; let v' := r % nAC; let j' := r / nAC
          σ.mem (X_OUT + k) =
            if v' = vIdx ∧ j' = jIdx then (if hitP u e then 1 else 0) else valX vIdx jIdx k) ∧
        (∀ a, a < X_OUT ∨ X_OUT + nAB * nAC * Q ≤ a → σ.mem a = μ a)
      refine sr_next (95 * (pHi - pLo) + 12)
        ((Ends.while (Q := Ip (pHi - pLo)) Ip (pHi - pLo) (fun _ => 90) ?_ ?_ ?_).mono (by
          have hcc : (v 17 <' v 18).cost = 3 := rfl
          simp only [hcc, Finset.sum_const, Finset.card_range, smul_eq_mul]; omega) (fun _ h => h))
        (by simp only [Expr.cost]; omega) ?_
      · refine ⟨Nat.zero_le _, fun _ _ => rfl, by simp [lj3, lj2, pLo], by simp [lj3, pHi], fun k hk => ?_, hpresj⟩
        dsimp only; rw [hmemj k hk]
        by_cases hvj' : k / Q % nAC = vIdx ∧ k / Q / nAC = jIdx
        · rw [if_pos hvj']
          have hnot : ¬ hitP 0 (k % Q) := fun ⟨t', ht', _⟩ => by omega
          rw [if_neg hnot]; dsimp only [valX]; rw [dif_neg (by omega)]
        · rw [if_neg hvj']
      · intro u ⟨locu, μu⟩ hu ⟨_, hlocu, h17u, h18u, hmemu, hpresu⟩; dsimp only at hlocu h17u h18u hmemu hpresu
        set p := pLo + u
        have hp_lt : p < pHi := by omega
        have hp_tot : p < csr.lOff (numR * numJ) := lt_of_lt_of_le hp_lt hhi_le_tot
        have h3u : locu 3 = (nAC : ℤ) := by simpa [lj3, lj2, lj1, h3j] using hlocu 3 (by omega)
        have h6u : locu 6 = (Q : ℤ) := by simpa [lj3, lj2, lj1, h6j] using hlocu 6 (by omega)
        have h9u : locu 9 = (csr.L_VAL : ℤ) := by simpa [lj3, lj2, lj1, h9j] using hlocu 9 (by omega)
        have h11u : locu 11 = (X_OUT : ℤ) := by simpa [lj3, lj2, lj1, h11j] using hlocu 11 (by omega)
        have h14u : locu 14 = (vIdx : ℤ) := by simpa [lj3, lj2, lj1, h14j] using hlocu 14 (by omega)
        have h15u : locu 15 = (jIdx : ℤ) := by simpa [lj3, lj2, lj1, h15j] using hlocu 15 (by omega)
        refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h17u, h18u]; omega, ?_⟩
        set lVal : ℤ := μ (csr.L_VAL + p)
        have hm_lv : μu (csr.L_VAL + p) = lVal :=
          hpresu _ (by by_contra h; push Not at h; exact (hdisj _ h.1 h.2).2.elim (by omega) (by omega))
        refine sr_setThen lVal ?_
          (sr_gv_load (sr_gv_addN (sr_gv_var h9u) (sr_gv_var h17u) (by omega)) (by omega) hm_lv) (by light_time)
        set lu1 := Function.update locu 19 lVal
        let itePost (σ' : State) : Prop :=
          (∀ r < 19, σ'.loc r = locu r) ∧
          (∀ k < nAB * nAC * Q,
            let e := k % Q; let r := k / Q; let v' := r % nAC; let j' := r / nAC
            σ'.mem (X_OUT + k) =
              if v' = vIdx ∧ j' = jIdx then (if hitP (u + 1) e then 1 else 0) else valX vIdx jIdx k) ∧
          (∀ a, a < X_OUT ∨ X_OUT + nAB * nAC * Q ≤ a → σ'.mem a = μ a)
        have hskip_pf : ¬ (0 ≤ lVal ∧ lVal < (Q : ℤ)) →
            itePost ⟨lu1, μu⟩ := fun hbad => by
          refine ⟨fun r hr => by simp [lu1, Function.update_of_ne (by omega : r ≠ 19)], fun k hk => ?_, hpresu⟩
          dsimp only; rw [hmemu k hk]
          by_cases hvj' : k / Q % nAC = vIdx ∧ k / Q / nAC = jIdx
          · rw [if_pos hvj', if_pos hvj']
            have hiff : hitP (u + 1) (k % Q) ↔ hitP u (k % Q) := by
              constructor
              · rintro ⟨t', ht', h1', h2', h3'⟩
                rcases Nat.lt_succ_iff_lt_or_eq.mp ht' with hlt | rfl
                · exact ⟨t', hlt, h1', h2', h3'⟩
                · exact absurd ⟨h1', h2'⟩ hbad
              · rintro ⟨t', ht', h1', h2', h3'⟩; exact ⟨t', by omega, h1', h2', h3'⟩
            by_cases hh : hitP u (k % Q)
            · rw [if_pos hh, if_pos (hiff.mpr hh)]
            · rw [if_neg hh, if_neg (fun h => hh (hiff.mp h))]
          · rw [if_neg hvj', if_neg hvj']
        refine sr_next 68 (Ends.ite (Q := itePost) 60 ⟨trivial, by simp [Expr.Safe]; omega⟩
          (fun hneg => (Ends.skip (hskip_pf (by
            have : lVal < 0 := by simpa [Cond.Holds, Expr.val, lu1] using hneg
            omega))).mono (Nat.zero_le _) (fun _ h => h))
          (fun hnn => by
            have hl0 : 0 ≤ lVal := by
              have : ¬ lVal < 0 := by simpa [Cond.Holds, Expr.val, lu1] using hnn
              omega
            refine (Ends.ite (Q := itePost) 50 ⟨trivial, trivial⟩
              (fun hlt => by
                have hlQ : lVal < (Q : ℤ) := by simpa [Cond.Holds, Expr.val, lu1, h6u] using hlt
                set lNat : ℕ := lVal.toNat
                have hl_eq : lVal = (lNat : ℤ) := (Int.toNat_of_nonneg hl0).symm
                have hlNat_lt : lNat < Q := by omega
                set lNeg : ℕ := if lNat = 0 then 0 else Q - lNat
                have hlNeg_lt : lNeg < Q := by dsimp only [lNeg]; split_ifs <;> omega
                let negPost (σ' : State) : Prop := σ'.mem = μu ∧ σ'.loc = Function.update lu1 20 (lNeg : ℤ)
                refine sr_next 14 (Ends.ite (Q := negPost) 10 ⟨trivial, by simp [Expr.Safe]; omega⟩
                  (fun hz => by
                    have hlz : lNat = 0 := by
                      have : lVal = 0 := by simpa [Cond.Holds, Expr.val, lu1] using hz
                      omega
                    refine sr_set (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega)) (by light_time)
                    exact ⟨rfl, by simp [lNeg, hlz]⟩)
                  (fun hnz => by
                    have hlnz : lNat ≠ 0 := by
                      have : lVal ≠ 0 := by simpa [Cond.Holds, Expr.val, lu1] using hnz
                      omega
                    refine sr_set ((Q - lNat : ℕ) : ℤ) ?_
                      (sr_gv_subN (sr_gv_var (by simp [lu1, h6u])) (sr_gv_var (by simp [lu1, hl_eq]))
                        (le_of_lt hlNat_lt) (by omega)) (by light_time)
                    have hln : (lNeg : ℤ) = ((Q - lNat : ℕ) : ℤ) := by dsimp only [lNeg]; rw [if_neg hlnz]
                    exact ⟨rfl, by rw [hln]⟩) (by light_time)) (by omega) ?_
                rintro ⟨lu2, μu2⟩ ⟨hμu2, hlu2⟩; dsimp only at hμu2 hlu2; subst μu2; subst lu2
                set lu2 := Function.update lu1 20 (lNeg : ℤ)
                set idx := (jIdx * nAC + vIdx) * Q + lNeg
                have hv_lt : vIdx < nAC := lt_of_lt_of_le hvIdx hR
                have hj_lt : jIdx < nAB := lt_of_lt_of_le hjIdx hJ
                have hjv_lt : jIdx * nAC + vIdx < nAB * nAC := by
                  have := Nat.mul_le_mul_right nAC hj_lt; rw [Nat.succ_mul] at this; omega
                have hidx_lt : idx < nAB * nAC * Q := by
                  have := Nat.mul_le_mul_right Q hjv_lt; rw [Nat.succ_mul] at this; omega
                have hidx_gv : SrGives lim ⟨lu2, μu⟩ ((v 15 *' v 3 +' v 14) *' v 6 +' v 20) (idx : ℤ) :=
                  sr_gv_addN (sr_gv_mulN (sr_gv_addN (sr_gv_mulN (sr_gv_var (by simp [lu2, lu1, h15u]))
                    (sr_gv_var (by simp [lu2, lu1, h3u])) (by omega))
                    (sr_gv_var (by simp [lu2, lu1, h14u])) (by omega))
                    (sr_gv_var (by simp [lu2, lu1, h6u])) (by omega))
                    (sr_gv_var (by simp [lu2])) (by omega)
                refine sr_store (X_OUT + idx) 1 ?_
                  ⟨sr_gv_addN (sr_gv_var (by simp [lu2, lu1, h11u])) hidx_gv (by omega),
                   sr_gv_const (c := 1) hw1, by omega⟩ (by light_time)
                refine ⟨fun r hr => by simp [lu2, lu1, Function.update_of_ne (by omega : r ≠ 19),
                  Function.update_of_ne (by omega : r ≠ 20)], fun k hk => ?_,
                  fun a ha => by dsimp only; rw [Function.update_of_ne (by omega)]; exact hpresu a ha⟩
                dsimp only
                by_cases hk_eq : k = idx
                · subst hk_eq; rw [Function.update_self]
                  have hmQ : idx % Q = lNeg := by dsimp only [idx]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlNeg_lt]
                  have hdQ : idx / Q = jIdx * nAC + vIdx := by
                    dsimp only [idx]; rw [mul_comm _ Q, Nat.mul_add_div hQ_pos, Nat.div_eq_of_lt hlNeg_lt, add_zero]
                  have hmN : (jIdx * nAC + vIdx) % nAC = vIdx := by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hv_lt]
                  have hdN : (jIdx * nAC + vIdx) / nAC = jIdx := by
                    rw [mul_comm _ nAC, Nat.mul_add_div hnAC_pos, Nat.div_eq_of_lt hv_lt, add_zero]
                  rw [hmQ, hdQ, hmN, hdN, if_pos ⟨rfl, rfl⟩]
                  have hhit : hitP (u + 1) lNeg := ⟨u, Nat.lt_succ_self u, hl0, hlQ, by
                    have hl_eq' : μ (csr.L_VAL + (pLo + u)) = (lNat : ℤ) := hl_eq
                    rw [hl_eq']; simp [lNeg]⟩
                  rw [if_pos hhit]
                · rw [Function.update_of_ne (by omega), hmemu k hk]
                  by_cases hvj' : k / Q % nAC = vIdx ∧ k / Q / nAC = jIdx
                  · rw [if_pos hvj', if_pos hvj']
                    have he_ne : k % Q ≠ lNeg := by
                      intro heq; apply hk_eq
                      have h1' : k = k / Q * Q + k % Q := (Nat.div_add_mod' k Q).symm
                      have h2' : k / Q = k / Q / nAC * nAC + k / Q % nAC := (Nat.div_add_mod' (k / Q) nAC).symm
                      dsimp only [idx]; rw [h1', h2', hvj'.1, hvj'.2, heq]
                    have hiff : hitP (u + 1) (k % Q) ↔ hitP u (k % Q) := by
                      constructor
                      · rintro ⟨t', ht', h1', h2', h3'⟩
                        rcases Nat.lt_succ_iff_lt_or_eq.mp ht' with hlt | rfl
                        · exact ⟨t', hlt, h1', h2', h3'⟩
                        · exfalso; apply he_ne; rw [← h3']
                          have hl_eq' : μ (csr.L_VAL + (pLo + t')) = (lNat : ℤ) := hl_eq
                          rw [hl_eq']; simp [lNeg]
                      · rintro ⟨t', ht', h1', h2', h3'⟩; exact ⟨t', by omega, h1', h2', h3'⟩
                    by_cases hh : hitP u (k % Q)
                    · rw [if_pos hh, if_pos (hiff.mpr hh)]
                    · rw [if_neg hh, if_neg (fun h => hh (hiff.mp h))]
                  · rw [if_neg hvj', if_neg hvj'])
              (fun hge => (Ends.skip (hskip_pf (by
                have : ¬ lVal < (Q : ℤ) := by simpa [Cond.Holds, Expr.val, lu1, h6u] using hge
                omega))).mono (Nat.zero_le _) (fun _ h => h)) (by light_time)))
          (by light_time)) (by simp only [Expr.cost]; omega) ?_
        rintro ⟨loca, μa⟩ ⟨hloca, hmema, hpresa⟩; dsimp only at hloca hmema hpresa
        refine sr_set ((pLo + (u + 1) : ℕ) : ℤ) ?_
          (by
            have h17a : loca 17 = ((pLo + u : ℕ) : ℤ) := (hloca 17 (by omega)).trans h17u
            have hadd := sr_gv_addN (lim := lim) (σ := ⟨loca, μa⟩)
              (sr_gv_var h17a) (sr_gv_const (c := 1) hw1) (by omega)
            rwa [show pLo + u + 1 = pLo + (u + 1) by omega] at hadd) (by light_time)
        exact ⟨hu, fun r hr => by simp [Function.update_of_ne (by omega : r ≠ 17), hloca r (by omega), hlocu r hr],
          by simp, by simpa [Function.update_of_ne (by omega : (18 : ℕ) ≠ 17), h18u] using hloca 18 (by omega),
          hmema, hpresa⟩
      · intro ⟨locf, μf⟩ hI'; have ⟨_, _, h17f, h18f, _, _⟩ := hI'; dsimp only at h17f h18f
        exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h17f, h18f]; omega, hI'⟩
      · rintro ⟨locf, μf⟩ ⟨_, hlocf, _, _, hmemf, hpresf⟩; dsimp only at hlocf hmemf hpresf
        refine sr_set ((jIdx + 1 : ℕ) : ℤ) ?_
          (sr_gv_addN (sr_gv_var (by simpa [lj3, lj2, lj1, h15j] using hlocf 15 (by omega)))
            (sr_gv_const (c := 1) hw1) (by
              have : numJ ≤ lim.space := le_trans hJ (le_trans (Nat.le_mul_of_pos_right _ hnAC_pos) hABAC_le_sp)
              omega)) (by light_time)
        refine ⟨hjIdx, fun r hr => by
          dsimp only; rw [Function.update_of_ne (by omega : r ≠ 15), hlocf r (by omega)]
          simp [lj3, lj2, lj1, Function.update_of_ne (by omega : r ≠ 16),
            Function.update_of_ne (by omega : r ≠ 17), Function.update_of_ne (by omega : r ≠ 18), hlocj r hr],
          by simp, fun k hk => ?_, hpresf⟩
        dsimp only; rw [hmemf k hk]
        set e := k % Q; set r := k / Q; set v' := r % nAC; set j' := r / nAC
        have he_lt : e < Q := Nat.mod_lt k hQ_pos
        by_cases hvj' : v' = vIdx ∧ j' = jIdx
        · rw [if_pos hvj']
          have hiff : hitP (pHi - pLo) e ↔
              (-(e : ZMod (2 ^ w))) ∈ inst.L ⟨vIdx, hvIdx⟩ ⟨jIdx, hjIdx⟩ := by
            rw [csr.hl_mem_iff]
            constructor
            · rintro ⟨t', ht', hl0, hlQ, hneg⟩
              set m := (μ (csr.L_VAL + (pLo + t'))).toNat
              have hm_eq : μ (csr.L_VAL + (pLo + t')) = (m : ℤ) := (Int.toNat_of_nonneg hl0).symm
              have hm_lt : m < Q := by omega
              have hval_z : ((-(e : ZMod (2 ^ w))).val : ℤ) = (m : ℤ) := by
                have hneg_m : (-(m : ZMod (2 ^ w))).val = e := by
                  rw [srRectZModNegVal, ZMod.val_natCast_of_lt hm_lt]
                  simpa [hm_eq] using hneg
                have hze : -(m : ZMod (2 ^ w)) = (e : ZMod (2 ^ w)) :=
                  ZMod.val_injective (2 ^ w) (by rw [hneg_m, ZMod.val_natCast_of_lt he_lt])
                have hzm : (m : ZMod (2 ^ w)) = -(e : ZMod (2 ^ w)) := by
                  simpa using congrArg Neg.neg hze
                rw [← hzm, ZMod.val_natCast_of_lt hm_lt]
              exact ⟨pLo + t', show csr.lOff (vIdx * numJ + jIdx) ≤ pLo + t' by dsimp only [pLo, vj]; omega,
                show pLo + t' < csr.lOff (vIdx * numJ + jIdx + 1) by dsimp only [pLo, pHi, vj] at *; omega,
                hm_eq.trans hval_z.symm⟩
            · rintro ⟨p, hp_lo, hp_hi, hp_eq⟩
              have hp_lo' : pLo ≤ p := hp_lo
              have hp_hi' : p < pHi := hp_hi
              refine ⟨p - pLo, by omega, ?_, ?_, ?_⟩
              · rw [show pLo + (p - pLo) = p by omega, hp_eq]; exact Int.natCast_nonneg _
              · rw [show pLo + (p - pLo) = p by omega, hp_eq]
                exact_mod_cast ZMod.val_lt (-(e : ZMod (2 ^ w)))
              · rw [show pLo + (p - pLo) = p by omega, hp_eq]
                simp only [Int.natCast_eq_zero, Int.toNat_natCast]
                have h1 := srRectZModNegVal (-(e : ZMod (2 ^ w)))
                rw [neg_neg, ZMod.val_natCast_of_lt he_lt] at h1
                exact h1.symm
          dsimp only [valX]
          have hcond : v' < numR ∧ j' < numJ ∧ (v' < vIdx ∨ v' = vIdx ∧ j' < jIdx + 1) := by omega
          rw [dif_pos hcond]
          have hv'_eq : (⟨v', hcond.1⟩ : Fin numR) = ⟨vIdx, hvIdx⟩ := Fin.ext hvj'.1
          have hj'_eq : (⟨j', hcond.2.1⟩ : Fin numJ) = ⟨jIdx, hjIdx⟩ := Fin.ext hvj'.2
          rw [hv'_eq, hj'_eq]
          by_cases hh : hitP (pHi - pLo) e
          · rw [if_pos hh, if_pos (hiff.mp hh)]
          · rw [if_neg hh, if_neg (fun h => hh (hiff.mpr h))]
        · rw [if_neg hvj']; dsimp only [valX]; dsimp only [v', j', r] at hvj'
          by_cases h1' : k / Q % nAC < numR ∧ k / Q / nAC < numJ ∧
              (k / Q % nAC < vIdx ∨ k / Q % nAC = vIdx ∧ k / Q / nAC < jIdx)
          · rw [dif_pos h1', dif_pos ⟨h1'.1, h1'.2.1, by omega⟩]
          · rw [dif_neg h1', dif_neg (by omega)]
    · intro ⟨locf, μf⟩ hI'; have ⟨_, hlocf, h15f, _, _⟩ := hI'; dsimp only at hlocf h15f
      exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h15f, (hlocf 2 (by omega)).trans h2v]; omega, hI'⟩
    · rintro ⟨locf, μf⟩ ⟨_, hlocf, _, hmemf, hpresf⟩; dsimp only at hlocf hmemf hpresf
      refine sr_set ((vIdx + 1 : ℕ) : ℤ) ?_
        (sr_gv_addN (sr_gv_var ((hlocf 14 (by omega)).trans h14v)) (sr_gv_const (c := 1) hw1) (by
          have : numR ≤ lim.space := le_trans hR (le_trans (Nat.le_mul_of_pos_left _ hnAB_pos) hABAC_le_sp)
          omega)) (by light_time)
      refine ⟨hvIdx, fun r hr => by simp [Function.update_of_ne (by omega : r ≠ 14), hlocf r (by omega), hlocv r hr],
        by simp, fun k hk => ?_, hpresf⟩
      dsimp only; rw [hmemf k hk]; dsimp only [valX]
      by_cases h1' : k / Q % nAC < numR ∧ k / Q / nAC < numJ ∧
          (k / Q % nAC < vIdx ∨ k / Q % nAC = vIdx ∧ k / Q / nAC < numJ)
      · rw [dif_pos h1', dif_pos ⟨h1'.1, h1'.2.1, by omega⟩]
      · rw [dif_neg h1', dif_neg (fun ⟨ha, hb, hc⟩ => h1' ⟨ha, hb, by
          rcases hc with hc | ⟨_, h0'⟩
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hlt | heq
            · exact Or.inl hlt
            · exact Or.inr ⟨heq, hb⟩
          · exact absurd h0' (Nat.not_lt_zero _)⟩)]
  · intro ⟨locf, μf⟩ hI'; have ⟨_, hlocf, h14f, _, _⟩ := hI'; dsimp only at hlocf h14f
    exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h14f, (hlocf 0 (by omega)).trans h0]; omega, hI'⟩

set_option maxHeartbeats 1200000 in
lemma srPackRectReqDegY_ends {lim : Limits} {Prog : Program}
    {dp numR numI numJ w M t Bd PHI X_OUT Y_OUT Z_OUT T_TAB EY_MASK : ℕ} {rExp iExp jExp : ℚ}
    {inst : SrListInst numR numI numJ w} {eyMask : Fin numI → Fin numJ → Bool} {loc μ : ℕ → ℤ}
    (hT : ∀ (i : Fin numI) (j : Fin numJ), μ (T_TAB + i.val * numJ + j.val) = ((inst.T i j).val : ℤ))
    (hEY : ∀ (i : Fin numI) (j : Fin numJ), μ (EY_MASK + i.val * numJ + j.val) = if eyMask i j then 1 else 0)
    (hJ : numJ ≤ (incMixDims [IncFactor.dense rExp jExp iExp 1] M).AB ^ t)
    (hI : numI ≤ (incMixDims [IncFactor.dense rExp jExp iExp 1] M).BC ^ t)
    (hloc : loc 1 = (numI : ℤ) ∧ loc 2 = (numJ : ℤ) ∧
      loc 4 = (((incMixDims [IncFactor.dense rExp jExp iExp 1] M).AB ^ t : ℕ) : ℤ) ∧
      loc 5 = (((incMixDims [IncFactor.dense rExp jExp iExp 1] M).BC ^ t : ℕ) : ℤ) ∧
      loc 6 = ((2 ^ w : ℕ) : ℤ) ∧ loc 7 = (T_TAB : ℤ) ∧ loc 10 = (EY_MASK : ℤ) ∧ loc 12 = (Y_OUT : ℤ))
    (hsp_in : T_TAB + numI * numJ ≤ lim.space ∧ EY_MASK + numI * numJ ≤ lim.space)
    (hsp_out : Y_OUT + (incMixDims [IncFactor.dense rExp jExp iExp 1] M).BC ^ t *
      (incMixDims [IncFactor.dense rExp jExp iExp 1] M).AB ^ t * 2 ^ w ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw1 : (1 : ℤ) ≤ lim.word)
    (hdisj : ∀ a, Y_OUT ≤ a →
      a < Y_OUT + (incMixDims [IncFactor.dense rExp jExp iExp 1] M).BC ^ t *
        (incMixDims [IncFactor.dense rExp jExp iExp 1] M).AB ^ t * 2 ^ w →
      (a < T_TAB ∨ T_TAB + numI * numJ ≤ a) ∧ (a < EY_MASK ∨ EY_MASK + numI * numJ ≤ a)) :
    let d := incMixDims [IncFactor.dense rExp jExp iExp 1] M
    let nAB := d.AB ^ t; let nBC := d.BC ^ t; let Q := 2 ^ w
    let x := srRectReqDegInst rExp iExp jExp M t inst eyMask Bd PHI X_OUT Y_OUT Z_OUT
    Ends lim Prog dp srPackRectReqDegYStmt ⟨loc, μ⟩
      (srPackRectReqDegYSteps numI numJ nAB nBC Q) fun σ =>
        (∀ r < 13, σ.loc r = loc r) ∧
        Seg σ.mem Y_OUT x.Y ∧
        (∀ a, a < Y_OUT ∨ Y_OUT + nBC * nAB * Q ≤ a → σ.mem a = μ a) := by
  dsimp only
  set d := incMixDims [IncFactor.dense rExp jExp iExp 1] M
  set nAB := d.AB ^ t; set nBC := d.BC ^ t; set Q := 2 ^ w
  set x := srRectReqDegInst rExp iExp jExp M t inst eyMask Bd PHI X_OUT Y_OUT Z_OUT
  have hQ_pos : 0 < Q := Nat.two_pow_pos w
  have hnAB_pos : 0 < nAB := by
    simp only [nAB, d, incMixDims, IncFactor.dims1, IncFactor.mult, incDimsMul, incDimsPow,
      List.foldr_cons, List.foldr_nil, pow_one, mul_one]; positivity
  have hnBC_pos : 0 < nBC := by
    simp only [nBC, d, incMixDims, IncFactor.dims1, IncFactor.mult, incDimsMul, incDimsPow,
      List.foldr_cons, List.foldr_nil, pow_one, mul_one]; positivity
  have hlenY_eq : nBC * nAB * Q = x.Y.length := by
    simp only [x, srRectReqDegInst, List.length_map, List.length_range, nAB, nBC, d, Q]
  have hlen_le_sp : nBC * nAB * Q ≤ lim.space := by omega
  have hBCAB_le_sp : nBC * nAB ≤ lim.space := le_trans (Nat.le_mul_of_pos_right _ hQ_pos) hlen_le_sp
  rcases hloc with ⟨h1, h2, h4, h5, h6, h7, h10, h12⟩
  unfold srPackRectReqDegYStmt srPackRectReqDegYSteps
  refine sr_setThen ((nBC * nAB * Q : ℕ) : ℤ) ?_
    (sr_gv_mulN (sr_gv_mulN (sr_gv_var h5) (sr_gv_var h4) (by omega)) (sr_gv_var h6) (by omega))
    (by light_time)
  set loc1 := Function.update loc 13 ((nBC * nAB * Q : ℕ) : ℤ)
  refine sr_next (24 * (nBC * nAB * Q) + 12)
    (srRectZeroArr_ends (rBase := 12) (rLen := 13) (rIdx := 14) (base := Y_OUT) (len := nBC * nAB * Q)
      (by omega) (by omega) (by simp [loc1, h12]) (by simp [loc1]) hsp_out hsw hw1)
    (by simp only [Expr.cost]; omega) ?_
  rintro ⟨loc2, μ2⟩ ⟨hloc2, hzero2, hpres2⟩; dsimp only at hloc2 hzero2 hpres2
  refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega)) (by light_time)
  let valY (iLim jLim k : ℕ) : ℤ :=
    let e := k % Q; let r := k / Q; let j' := r % nAB; let i' := r / nAB
    if h : i' < numI ∧ j' < numJ ∧ (i' < iLim ∨ (i' = iLim ∧ j' < jLim)) then
      if eyMask ⟨i', h.1⟩ ⟨j', h.2.1⟩ = true ∧ (inst.T ⟨i', h.1⟩ ⟨j', h.2.1⟩).val = e then 1 else 0
    else 0
  let Iout (iIdx : ℕ) (σ : State) : Prop :=
    iIdx ≤ numI ∧ (∀ r < 13, σ.loc r = loc r) ∧ σ.loc 14 = (iIdx : ℤ) ∧
    (∀ k < nBC * nAB * Q, σ.mem (Y_OUT + k) = valY iIdx 0 k) ∧
    (∀ a, a < Y_OUT ∨ Y_OUT + nBC * nAB * Q ≤ a → σ.mem a = μ a)
  refine (Ends.while (Q := Iout numI) Iout numI (fun _ => 95 * numJ + 25) ?_ ?_ ?_).mono (by
    have hcc : (v 14 <' v 1).cost = 3 := rfl
    simp only [hcc, Expr.cost, Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hmul : numI * (3 + 1 + (95 * numJ + 25)) = 95 * (numI * numJ) + 29 * numI := by ring
    omega)
    (fun σ ⟨_, hlocf, _, hmemf, hpresf⟩ => by
      refine ⟨hlocf, ?_, hpresf⟩
      intro k hk
      have hk' : k < nBC * nAB * Q := by omega
      rw [hmemf k hk']
      simp only [x, srRectReqDegInst, valY, Q, nAB, nBC, d, List.getElem_map, List.getElem_range]
      split_ifs <;> simp_all)
  · refine ⟨Nat.zero_le _, fun r hr => by
      simp [Function.update_of_ne (by omega : r ≠ 14), hloc2 r (by omega), loc1,
        Function.update_of_ne (by omega : r ≠ 13)],
      by simp, fun k hk => by simp [hzero2 k hk, valY], hpres2⟩
  · intro iIdx ⟨loci, μi⟩ hiIdx ⟨_, hloci, h14i, hmemi, hpresi⟩; dsimp only at hloci h14i hmemi hpresi
    have h1i : loci 1 = (numI : ℤ) := (hloci 1 (by omega)).trans h1
    have h2i : loci 2 = (numJ : ℤ) := (hloci 2 (by omega)).trans h2
    have h4i : loci 4 = (nAB : ℤ) := (hloci 4 (by omega)).trans h4
    have h6i : loci 6 = (Q : ℤ) := (hloci 6 (by omega)).trans h6
    have h7i : loci 7 = (T_TAB : ℤ) := (hloci 7 (by omega)).trans h7
    have h10i : loci 10 = (EY_MASK : ℤ) := (hloci 10 (by omega)).trans h10
    have h12i : loci 12 = (Y_OUT : ℤ) := (hloci 12 (by omega)).trans h12
    refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h14i, h1i]; omega, ?_⟩
    refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega)) (by light_time)
    set li1 := Function.update loci 15 (0 : ℤ)
    let Iin (jIdx : ℕ) (σ : State) : Prop :=
      jIdx ≤ numJ ∧ (∀ r < 15, σ.loc r = loci r) ∧ σ.loc 15 = (jIdx : ℤ) ∧
      (∀ k < nBC * nAB * Q, σ.mem (Y_OUT + k) = valY iIdx jIdx k) ∧
      (∀ a, a < Y_OUT ∨ Y_OUT + nBC * nAB * Q ≤ a → σ.mem a = μ a)
    refine sr_next (95 * numJ + 10)
      ((Ends.while (Q := Iin numJ) Iin numJ (fun _ => 90) ?_ ?_ ?_).mono (by
        have hcc : (v 15 <' v 2).cost = 3 := rfl
        simp only [hcc, Finset.sum_const, Finset.card_range, smul_eq_mul]; omega) (fun _ h => h))
      (by simp only [Expr.cost]; omega) ?_
    · exact ⟨Nat.zero_le _, fun r hr => by simp [li1, Function.update_of_ne (by omega : r ≠ 15)], by simp [li1],
        hmemi, hpresi⟩
    · intro jIdx ⟨locj, μj⟩ hjIdx ⟨_, hlocj, h15j, hmemj, hpresj⟩; dsimp only at hlocj h15j hmemj hpresj
      have h2j : locj 2 = (numJ : ℤ) := (hlocj 2 (by omega)).trans h2i
      have h4j : locj 4 = (nAB : ℤ) := (hlocj 4 (by omega)).trans h4i
      have h6j : locj 6 = (Q : ℤ) := (hlocj 6 (by omega)).trans h6i
      have h7j : locj 7 = (T_TAB : ℤ) := (hlocj 7 (by omega)).trans h7i
      have h10j : locj 10 = (EY_MASK : ℤ) := (hlocj 10 (by omega)).trans h10i
      have h12j : locj 12 = (Y_OUT : ℤ) := (hlocj 12 (by omega)).trans h12i
      have h14j : locj 14 = (iIdx : ℤ) := (hlocj 14 (by omega)).trans h14i
      refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h15j, h2j]; omega, ?_⟩
      set offIJ := iIdx * numJ + jIdx
      have hij_lt : offIJ < numI * numJ := by
        have := Nat.mul_le_mul_right numJ hiIdx; rw [Nat.succ_mul] at this; omega
      refine sr_setThen (offIJ : ℤ) ?_
        (sr_gv_addN (sr_gv_mulN (sr_gv_var h14j) (sr_gv_var h2j) (by omega)) (sr_gv_var h15j) (by omega))
        (by light_time)
      set lj1 := Function.update locj 16 (offIJ : ℤ)
      set mVal : ℤ := if eyMask ⟨iIdx, hiIdx⟩ ⟨jIdx, hjIdx⟩ then 1 else 0
      have hm_ey : μj (EY_MASK + offIJ) = mVal := by
        have hpr := hpresj (EY_MASK + offIJ) (by
          by_contra h; push Not at h; exact (hdisj _ h.1 h.2).2.elim (by omega) (by omega))
        rw [show EY_MASK + offIJ = EY_MASK + iIdx * numJ + jIdx by omega] at hpr ⊢
        exact hpr.trans (hEY ⟨iIdx, hiIdx⟩ ⟨jIdx, hjIdx⟩)
      refine sr_setThen mVal ?_
        (sr_gv_load (sr_gv_addN (sr_gv_var (by simp [lj1, h10j])) (sr_gv_var (by simp [lj1])) (by omega))
          (by omega) hm_ey) (by light_time)
      set lj2 := Function.update lj1 17 mVal
      let itePost (σ' : State) : Prop :=
        (∀ r < 16, σ'.loc r = locj r) ∧
        (∀ k < nBC * nAB * Q, σ'.mem (Y_OUT + k) = valY iIdx (jIdx + 1) k) ∧
        (∀ a, a < Y_OUT ∨ Y_OUT + nBC * nAB * Q ≤ a → σ'.mem a = μ a)
      refine sr_next 55 (Ends.ite (Q := itePost) 45 ⟨trivial, by simp [Expr.Safe]; omega⟩
        (fun hm1 => by
          have hmask : eyMask ⟨iIdx, hiIdx⟩ ⟨jIdx, hjIdx⟩ = true := by
            by_contra hm; have : mVal = 0 := by simp [mVal, hm]
            simp [Cond.Holds, Expr.val, lj2, this] at hm1
          set eT : ℕ := (inst.T ⟨iIdx, hiIdx⟩ ⟨jIdx, hjIdx⟩).val
          have heT_lt : eT < Q := ZMod.val_lt _
          have hm_t : μj (T_TAB + offIJ) = (eT : ℤ) := by
            have hpr := hpresj (T_TAB + offIJ) (by
              by_contra h; push Not at h; exact (hdisj _ h.1 h.2).1.elim (by omega) (by omega))
            rw [show T_TAB + offIJ = T_TAB + iIdx * numJ + jIdx by omega] at hpr ⊢
            exact hpr.trans (hT ⟨iIdx, hiIdx⟩ ⟨jIdx, hjIdx⟩)
          refine sr_setThen (eT : ℤ) ?_
            (sr_gv_load (sr_gv_addN (sr_gv_var (by simp [lj2, lj1, h7j])) (sr_gv_var (by simp [lj2, lj1])) (by omega))
              (by omega) hm_t) (by light_time)
          set lj3 := Function.update lj2 18 (eT : ℤ)
          set idx := (iIdx * nAB + jIdx) * Q + eT
          have hi_lt : iIdx < nBC := lt_of_lt_of_le hiIdx hI
          have hj_lt : jIdx < nAB := lt_of_lt_of_le hjIdx hJ
          have hij_lt2 : iIdx * nAB + jIdx < nBC * nAB := by
            have := Nat.mul_le_mul_right nAB hi_lt; rw [Nat.succ_mul] at this; omega
          have hidx_lt : idx < nBC * nAB * Q := by
            have := Nat.mul_le_mul_right Q hij_lt2; rw [Nat.succ_mul] at this; omega
          have hidx_gv : SrGives lim ⟨lj3, μj⟩ ((v 14 *' v 4 +' v 15) *' v 6 +' v 18) (idx : ℤ) :=
            sr_gv_addN (sr_gv_mulN (sr_gv_addN (sr_gv_mulN (sr_gv_var (by simp [lj3, lj2, lj1, h14j]))
              (sr_gv_var (by simp [lj3, lj2, lj1, h4j])) (by omega))
              (sr_gv_var (by simp [lj3, lj2, lj1, h15j])) (by omega))
              (sr_gv_var (by simp [lj3, lj2, lj1, h6j])) (by omega))
              (sr_gv_var (by simp [lj3])) (by omega)
          refine sr_store (Y_OUT + idx) 1 ?_
            ⟨sr_gv_addN (sr_gv_var (by simp [lj3, lj2, lj1, h12j])) hidx_gv (by omega),
             sr_gv_const (c := 1) hw1, by omega⟩ (by light_time)
          refine ⟨fun r hr => by simp [lj3, lj2, lj1, Function.update_of_ne (by omega : r ≠ 16),
            Function.update_of_ne (by omega : r ≠ 17), Function.update_of_ne (by omega : r ≠ 18)],
            fun k hk => ?_, fun a ha => by dsimp only; rw [Function.update_of_ne (by omega)]; exact hpresj a ha⟩
          dsimp only
          by_cases hk_eq : k = idx
          · subst hk_eq; rw [Function.update_self]
            have hmQ : idx % Q = eT := by dsimp only [idx]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt heT_lt]
            have hdQ : idx / Q = iIdx * nAB + jIdx := by
              dsimp only [idx]; rw [mul_comm _ Q, Nat.mul_add_div hQ_pos, Nat.div_eq_of_lt heT_lt, add_zero]
            have hmN : (iIdx * nAB + jIdx) % nAB = jIdx := by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj_lt]
            have hdN : (iIdx * nAB + jIdx) / nAB = iIdx := by
              rw [mul_comm _ nAB, Nat.mul_add_div hnAB_pos, Nat.div_eq_of_lt hj_lt, add_zero]
            dsimp only [valY]; rw [hmQ, hdQ, hmN, hdN]; simp [hiIdx, hjIdx, hmask, eT]
          · rw [Function.update_of_ne (by omega), hmemj k hk]; dsimp only [valY]
            by_cases hcond : k / Q / nAB < numI ∧ k / Q % nAB < numJ ∧
                (k / Q / nAB < iIdx ∨ k / Q / nAB = iIdx ∧ k / Q % nAB < jIdx)
            · rw [dif_pos hcond, dif_pos ⟨hcond.1, hcond.2.1, by omega⟩]
            · rw [dif_neg hcond]
              by_cases hcond2 : k / Q / nAB < numI ∧ k / Q % nAB < numJ ∧
                  (k / Q / nAB < iIdx ∨ k / Q / nAB = iIdx ∧ k / Q % nAB < jIdx + 1)
              · rw [dif_pos hcond2]
                have hi_eq : k / Q / nAB = iIdx := by omega
                have hj_eq : k / Q % nAB = jIdx := by omega
                have he_ne : eT ≠ k % Q := by
                  intro heq; apply hk_eq
                  have h1' : k = k / Q * Q + k % Q := (Nat.div_add_mod' k Q).symm
                  have h2' : k / Q = k / Q / nAB * nAB + k / Q % nAB := (Nat.div_add_mod' (k / Q) nAB).symm
                  dsimp only [idx]; rw [h1', h2', hi_eq, hj_eq, heq]
                have hT_eq : (inst.T ⟨k / Q / nAB, hcond2.1⟩ ⟨k / Q % nAB, hcond2.2.1⟩).val = eT := by
                  dsimp only [eT]
                  rw [show (⟨k / Q / nAB, hcond2.1⟩ : Fin numI) = ⟨iIdx, hiIdx⟩ from Fin.ext hi_eq,
                      show (⟨k / Q % nAB, hcond2.2.1⟩ : Fin numJ) = ⟨jIdx, hjIdx⟩ from Fin.ext hj_eq]
                rw [hT_eq, if_neg (by tauto)]
              · rw [dif_neg hcond2])
        (fun hm0 => by
          have hmask : eyMask ⟨iIdx, hiIdx⟩ ⟨jIdx, hjIdx⟩ = false := by
            cases hm : eyMask ⟨iIdx, hiIdx⟩ ⟨jIdx, hjIdx⟩
            · rfl
            · exfalso; apply hm0; simp [Cond.Holds, Expr.val, lj2, mVal, hm]
          refine (Ends.skip ?_).mono (Nat.zero_le _) (fun _ h => h)
          refine ⟨fun r hr => by simp [lj2, lj1, Function.update_of_ne (by omega : r ≠ 16),
            Function.update_of_ne (by omega : r ≠ 17)], fun k hk => ?_, hpresj⟩
          dsimp only; rw [hmemj k hk]; dsimp only [valY]
          by_cases hcond : k / Q / nAB < numI ∧ k / Q % nAB < numJ ∧
              (k / Q / nAB < iIdx ∨ k / Q / nAB = iIdx ∧ k / Q % nAB < jIdx)
          · rw [dif_pos hcond, dif_pos ⟨hcond.1, hcond.2.1, by omega⟩]
          · rw [dif_neg hcond]
            by_cases hcond2 : k / Q / nAB < numI ∧ k / Q % nAB < numJ ∧
                (k / Q / nAB < iIdx ∨ k / Q / nAB = iIdx ∧ k / Q % nAB < jIdx + 1)
            · rw [dif_pos hcond2]
              have hi_eq : k / Q / nAB = iIdx := by omega
              have hj_eq : k / Q % nAB = jIdx := by omega
              have hm_eq : eyMask ⟨k / Q / nAB, hcond2.1⟩ ⟨k / Q % nAB, hcond2.2.1⟩ = false := by
                rw [show (⟨k / Q / nAB, hcond2.1⟩ : Fin numI) = ⟨iIdx, hiIdx⟩ from Fin.ext hi_eq,
                    show (⟨k / Q % nAB, hcond2.2.1⟩ : Fin numJ) = ⟨jIdx, hjIdx⟩ from Fin.ext hj_eq, hmask]
              rw [hm_eq]; simp
            · rw [dif_neg hcond2]) (by light_time)) (by simp only [Expr.cost]; omega) ?_
      rintro ⟨loca, μa⟩ ⟨hloca, hmema, hpresa⟩; dsimp only at hloca hmema hpresa
      refine sr_set ((jIdx + 1 : ℕ) : ℤ) ?_
        (sr_gv_addN (sr_gv_var ((hloca 15 (by omega)).trans h15j)) (sr_gv_const (c := 1) hw1) (by
          have : numJ ≤ lim.space := le_trans hJ (le_trans (Nat.le_mul_of_pos_left _ hnBC_pos) hBCAB_le_sp)
          omega)) (by light_time)
      exact ⟨hjIdx, fun r hr => by simp [Function.update_of_ne (by omega : r ≠ 15), hloca r (by omega), hlocj r hr],
        by simp, hmema, hpresa⟩
    · intro ⟨locf, μf⟩ hI'; have ⟨_, hlocf, h15f, _, _⟩ := hI'; dsimp only at hlocf h15f
      exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h15f, (hlocf 2 (by omega)).trans h2i]; omega, hI'⟩
    · rintro ⟨locf, μf⟩ ⟨_, hlocf, _, hmemf, hpresf⟩; dsimp only at hlocf hmemf hpresf
      refine sr_set ((iIdx + 1 : ℕ) : ℤ) ?_
        (sr_gv_addN (sr_gv_var ((hlocf 14 (by omega)).trans h14i)) (sr_gv_const (c := 1) hw1) (by
          have : numI ≤ lim.space := le_trans hI (le_trans (Nat.le_mul_of_pos_right _ hnAB_pos) hBCAB_le_sp)
          omega)) (by light_time)
      refine ⟨hiIdx, fun r hr => by simp [Function.update_of_ne (by omega : r ≠ 14), hlocf r (by omega), hloci r hr],
        by simp, fun k hk => ?_, hpresf⟩
      dsimp only; rw [hmemf k hk]; dsimp only [valY]
      by_cases h1' : k / Q / nAB < numI ∧ k / Q % nAB < numJ ∧
          (k / Q / nAB < iIdx ∨ k / Q / nAB = iIdx ∧ k / Q % nAB < numJ)
      · rw [dif_pos h1', dif_pos ⟨h1'.1, h1'.2.1, by omega⟩]
      · rw [dif_neg h1', dif_neg (fun ⟨ha, hb, hc⟩ => h1' ⟨ha, hb, by
          rcases hc with hc | ⟨_, h0'⟩
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hlt | heq
            · exact Or.inl hlt
            · exact Or.inr ⟨heq, hb⟩
          · exact absurd h0' (Nat.not_lt_zero _)⟩)]
  · intro ⟨locf, μf⟩ hI'; have ⟨_, hlocf, h14f, _, _⟩ := hI'; dsimp only at hlocf h14f
    exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h14f, (hlocf 1 (by omega)).trans h1]; omega, hI'⟩

/-- **Exact Light-RAM Specification of `srPackRectReqDegBody`**:
packs both `X_OUT` and `Y_OUT` matching `srRectReqDegInst` in
`O(nAB * nAC * Q + nBC * nAB * Q + totalL)` steps. -/
theorem srPackRectReqDeg_ends {lim : Limits} {Prog : Program}
    {dp numR numI numJ w M t Bd PHI X_OUT Y_OUT Z_OUT EY_MASK : ℕ} {rExp iExp jExp : ℚ}
    {inst : SrListInst numR numI numJ w} {eyMask : Fin numI → Fin numJ → Bool} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ)
    (hEY : ∀ (i : Fin numI) (j : Fin numJ), μ (EY_MASK + i.val * numJ + j.val) = if eyMask i j then 1 else 0)
    (hR : numR ≤ (incMixDims [IncFactor.dense rExp jExp iExp 1] M).AC ^ t)
    (hJ : numJ ≤ (incMixDims [IncFactor.dense rExp jExp iExp 1] M).AB ^ t)
    (hI : numI ≤ (incMixDims [IncFactor.dense rExp jExp iExp 1] M).BC ^ t)
    (hsp_in : csr.T_TAB + numI * numJ ≤ lim.space ∧ csr.L_OFF + numR * numJ + 1 ≤ lim.space ∧
              csr.L_VAL + csr.lOff (numR * numJ) ≤ lim.space ∧ EY_MASK + numI * numJ ≤ lim.space)
    (hsp_X : X_OUT + (incMixDims [IncFactor.dense rExp jExp iExp 1] M).AB ^ t *
      (incMixDims [IncFactor.dense rExp jExp iExp 1] M).AC ^ t * 2 ^ w ≤ lim.space)
    (hsp_Y : Y_OUT + (incMixDims [IncFactor.dense rExp jExp iExp 1] M).BC ^ t *
      (incMixDims [IncFactor.dense rExp jExp iExp 1] M).AB ^ t * 2 ^ w ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw1 : (1 : ℤ) ≤ lim.word)
    (hdisjX : ∀ a, X_OUT ≤ a →
      a < X_OUT + (incMixDims [IncFactor.dense rExp jExp iExp 1] M).AB ^ t *
        (incMixDims [IncFactor.dense rExp jExp iExp 1] M).AC ^ t * 2 ^ w →
      (a < csr.T_TAB ∨ csr.T_TAB + numI * numJ ≤ a) ∧
      (a < csr.L_OFF ∨ csr.L_OFF + numR * numJ + 1 ≤ a) ∧
      (a < csr.L_VAL ∨ csr.L_VAL + csr.lOff (numR * numJ) ≤ a) ∧
      (a < EY_MASK ∨ EY_MASK + numI * numJ ≤ a))
    (hdisjY : ∀ a, Y_OUT ≤ a →
      a < Y_OUT + (incMixDims [IncFactor.dense rExp jExp iExp 1] M).BC ^ t *
        (incMixDims [IncFactor.dense rExp jExp iExp 1] M).AB ^ t * 2 ^ w →
      (a < csr.T_TAB ∨ csr.T_TAB + numI * numJ ≤ a) ∧
      (a < EY_MASK ∨ EY_MASK + numI * numJ ≤ a) ∧
      (a < X_OUT ∨ X_OUT + (incMixDims [IncFactor.dense rExp jExp iExp 1] M).AB ^ t *
        (incMixDims [IncFactor.dense rExp jExp iExp 1] M).AC ^ t * 2 ^ w ≤ a)) :
    let d := incMixDims [IncFactor.dense rExp jExp iExp 1] M
    let nAC : ℕ := d.AC ^ t; let nAB : ℕ := d.AB ^ t; let nBC : ℕ := d.BC ^ t; let Q : ℕ := 2 ^ w
    let x := srRectReqDegInst rExp iExp jExp M t inst eyMask Bd PHI X_OUT Y_OUT Z_OUT
    Ends lim Prog dp srPackRectReqDegBody
      ⟨frame [(numR : ℤ), numI, numJ, nAC, nAB, nBC, Q,
              csr.T_TAB, csr.L_OFF, csr.L_VAL, EY_MASK, X_OUT, Y_OUT], μ⟩
      (srPackRectReqDegSteps numR numI numJ nAC nAB nBC Q (csr.lOff (numR * numJ))) fun σ =>
        σ.loc 0 = 0 ∧ Seg σ.mem X_OUT x.X ∧ Seg σ.mem Y_OUT x.Y ∧
        (∀ a, (a < X_OUT ∨ X_OUT + nAB * nAC * Q ≤ a) →
              (a < Y_OUT ∨ Y_OUT + nBC * nAB * Q ≤ a) → σ.mem a = μ a) := by
  dsimp only
  set d := incMixDims [IncFactor.dense rExp jExp iExp 1] M
  set nAC := d.AC ^ t; set nAB := d.AB ^ t; set nBC := d.BC ^ t; set Q := 2 ^ w
  unfold srPackRectReqDegBody srPackRectReqDegSteps
  refine sr_next (srPackRectReqDegXSteps numR numJ nAC nAB Q (csr.lOff (numR * numJ)))
    (srPackRectReqDegX_ends (eyMask := eyMask) (Bd := Bd) (PHI := PHI) (Y_OUT := Y_OUT) (Z_OUT := Z_OUT)
      csr hR hJ
      (by simp [frame, nAC, nAB, d, Q]) ⟨hsp_in.2.1, hsp_in.2.2.1⟩ hsp_X hsw hw1
      (fun a ha1 ha2 => ⟨(hdisjX a ha1 ha2).2.1, (hdisjX a ha1 ha2).2.2.1⟩))
    (by omega) ?_
  rintro ⟨loc1, μ1⟩ ⟨hloc1, hsegX, hpres1⟩; dsimp only at hloc1 hsegX hpres1
  have hT1 : ∀ (i : Fin numI) (j : Fin numJ), μ1 (csr.T_TAB + i.val * numJ + j.val) = ((inst.T i j).val : ℤ) := by
    intro i j
    have hij : i.val * numJ + j.val < numI * numJ := by
      have := Nat.mul_le_mul_right numJ i.isLt; rw [Nat.succ_mul] at this; omega
    have hpr := hpres1 (csr.T_TAB + i.val * numJ + j.val) (by
      by_contra h; push Not at h; exact (hdisjX _ h.1 h.2).1.elim (by omega) (by omega))
    exact hpr.trans (csr.hT i j)
  have hEY1 : ∀ (i : Fin numI) (j : Fin numJ), μ1 (EY_MASK + i.val * numJ + j.val) = if eyMask i j then 1 else 0 := by
    intro i j
    have hij : i.val * numJ + j.val < numI * numJ := by
      have := Nat.mul_le_mul_right numJ i.isLt; rw [Nat.succ_mul] at this; omega
    have hpr := hpres1 (EY_MASK + i.val * numJ + j.val) (by
      by_contra h; push Not at h; exact (hdisjX _ h.1 h.2).2.2.2.elim (by omega) (by omega))
    exact hpr.trans (hEY i j)
  refine sr_next (srPackRectReqDegYSteps numI numJ nAB nBC Q)
    (srPackRectReqDegY_ends (Bd := Bd) (PHI := PHI) (X_OUT := X_OUT) (Z_OUT := Z_OUT)
      hT1 hEY1 hJ hI
      ⟨by simpa [frame] using hloc1 1 (by omega), by simpa [frame] using hloc1 2 (by omega),
       by simpa [frame, nAB, d] using hloc1 4 (by omega), by simpa [frame, nBC, d] using hloc1 5 (by omega),
       by simpa [frame, Q] using hloc1 6 (by omega), by simpa [frame] using hloc1 7 (by omega),
       by simpa [frame] using hloc1 10 (by omega), by simpa [frame] using hloc1 12 (by omega)⟩
      ⟨hsp_in.1, hsp_in.2.2.2⟩ hsp_Y hsw hw1
      (fun a ha1 ha2 => ⟨(hdisjY a ha1 ha2).1, (hdisjY a ha1 ha2).2.1⟩))
    (by omega) ?_
  rintro ⟨loc2, μ2⟩ ⟨_, hsegY, hpres2⟩; dsimp only at hsegY hpres2
  refine sr_set (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega)) (by light_time)
  refine ⟨by simp, ?_, hsegY, fun a haX haY => (hpres2 a haY).trans (hpres1 a haX)⟩
  intro k hk
  have hlenX : (srRectReqDegInst rExp iExp jExp M t inst eyMask Bd PHI X_OUT Y_OUT Z_OUT).X.length =
      nAB * nAC * Q := by simp [srRectReqDegInst, nAB, nAC, d, Q]
  have hpr := hpres2 (X_OUT + k) (by
    by_contra h; push Not at h; exact (hdisjY _ h.1 h.2).2.2.elim (by omega) (by omega))
  exact hpr.trans (hsegX k hk)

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
# Stage 1 Rectangular Histogram Light-RAM Extractors (`ModSrNodeStepHistRamExt`)

Implements and verifies the generic cyclic-convolution fold extractor `srExtractRectFoldBody`
and its concrete instantiations for `srRectDemHistInst` (`srExtractRectDemHistBody`,
`srExtractRectDemHist_ends`) and `srRectReqDegInst` (`srExtractRectReqDegBody`,
`srExtractRectReqDeg_ends`).
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Light

/-! ## 1. Generic Cyclic-Convolution Fold Extractor (`srExtractRectFoldBody`) -/

/-- Generic cyclic-convolution fold extractor:
reads `Z_OUT[(b * nAC + a) * (2 * Q - 1) + δ]` (+ `... + Q` if `δ + Q < 2 * Q - 1`)
and writes `H_OUT[(a * nInner + b) * Q + δ]` for `a < nOuter`, `b < nInner`, `δ < Q`.
Args (`0..5`): `0: nOuter, 1: nInner, 2: nAC, 3: Q, 4: Z_OUT, 5: H_OUT`. -/
def srExtractRectFoldBody : Stmt :=
  .set 6 (k 2 *' v 3 -' k 1) ;;
  .set 7 (k 0) ;;
  .while (v 7 <' v 0)
    (.set 8 (k 0) ;;
     .while (v 8 <' v 1)
       (.set 9 ((v 8 *' v 2 +' v 7) *' v 6) ;;
        .set 10 ((v 7 *' v 1 +' v 8) *' v 3) ;;
        .set 11 (k 0) ;;
        .while (v 11 <' v 3)
          (.set 12 (M (v 4 +' v 9 +' v 11)) ;;
           .ite (v 11 +' v 3 <' v 6)
             (.set 12 (v 12 +' M (v 4 +' v 9 +' v 11 +' v 3)))
             .skip ;;
           .store (v 5 +' v 10 +' v 11) (v 12) ;;
           .set 11 (v 11 +' k 1)) ;;
        .set 8 (v 8 +' k 1)) ;;
     .set 7 (v 7 +' k 1)) ;;
  .set 0 (v 0 *' v 1 *' v 3)

def srExtractRectFoldSteps (nOuter nInner Q : ℕ) : ℕ :=
  75 * (nOuter * nInner * Q) + 45 * (nOuter * nInner) + 30 * nOuter + 60

set_option maxHeartbeats 1200000 in
theorem srExtractRectFold_ends {lim : Limits} {Prog : Program}
    {dp nOuter nInner nAC nBC Q Z_OUT H_OUT : ℕ} {Z : List ℤ} {μ : ℕ → ℤ}
    (hQ : 1 ≤ Q) (hBC_pos : 1 ≤ nBC) (hOut : nOuter ≤ nAC) (hIn : nInner ≤ nBC)
    (hlenZ : Z.length = nBC * nAC * (2 * Q - 1))
    (hsegZ : Seg μ Z_OUT Z)
    (hsp_Z : Z_OUT + nBC * nAC * (2 * Q - 1) ≤ lim.space)
    (hsp_H : H_OUT + nOuter * nInner * Q ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw2Q : ((2 * Q : ℕ) : ℤ) ≤ lim.word)
    (hdisj : ∀ a, H_OUT ≤ a → a < H_OUT + nOuter * nInner * Q →
      a < Z_OUT ∨ Z_OUT + nBC * nAC * (2 * Q - 1) ≤ a)
    (hval_w : ∀ a < nOuter, ∀ b < nInner, ∀ δ < Q,
      |Z.getD ((b * nAC + a) * (2 * Q - 1) + δ) 0 +
        (if δ + Q < 2 * Q - 1 then Z.getD ((b * nAC + a) * (2 * Q - 1) + δ + Q) 0 else 0)| ≤ lim.word) :
    Ends lim Prog dp srExtractRectFoldBody
      ⟨frame [(nOuter : ℤ), nInner, nAC, Q, Z_OUT, H_OUT], μ⟩
      (srExtractRectFoldSteps nOuter nInner Q) fun σ =>
        σ.loc 0 = ((nOuter * nInner * Q : ℕ) : ℤ) ∧
        (∀ a < nOuter, ∀ b < nInner, ∀ δ < Q,
          σ.mem (H_OUT + (a * nInner + b) * Q + δ) =
            Z.getD ((b * nAC + a) * (2 * Q - 1) + δ) 0 +
              if δ + Q < 2 * Q - 1 then Z.getD ((b * nAC + a) * (2 * Q - 1) + δ + Q) 0 else 0) ∧
        (∀ a, a < H_OUT ∨ H_OUT + nOuter * nInner * Q ≤ a → σ.mem a = μ a) := by
  have hw1 : (1 : ℤ) ≤ lim.word := by omega
  have hw2 : (2 : ℤ) ≤ lim.word := by omega
  have h2Q1_pos : 0 < 2 * Q - 1 := by omega
  let foldVal (a b δ : ℕ) : ℤ :=
    Z.getD ((b * nAC + a) * (2 * Q - 1) + δ) 0 +
      if δ + Q < 2 * Q - 1 then Z.getD ((b * nAC + a) * (2 * Q - 1) + δ + Q) 0 else 0
  let initL : List ℤ := [(nOuter : ℤ), nInner, nAC, Q, Z_OUT, H_OUT]
  unfold srExtractRectFoldBody srExtractRectFoldSteps
  refine sr_setThen ((2 * Q - 1 : ℕ) : ℤ) ?_
    (sr_gv_subN (sr_gv_mulN (sr_gv_const (c := 2) hw2) (sr_gv_var (by simp [frame])) (by omega))
      (sr_gv_const (c := 1) hw1) (by omega) (by omega)) (by light_time)
  set loc1 := Function.update (frame initL) 6 ((2 * Q - 1 : ℕ) : ℤ)
  refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega)) (by light_time)
  let Iout (aIdx : ℕ) (σ : State) : Prop :=
    aIdx ≤ nOuter ∧ (∀ r < 7, σ.loc r = loc1 r) ∧ σ.loc 7 = (aIdx : ℤ) ∧
    (∀ a < aIdx, ∀ b < nInner, ∀ δ < Q, σ.mem (H_OUT + (a * nInner + b) * Q + δ) = foldVal a b δ) ∧
    (∀ addr, addr < H_OUT ∨ H_OUT + nOuter * nInner * Q ≤ addr → σ.mem addr = μ addr)
  refine sr_next (75 * (nOuter * nInner * Q) + 45 * (nOuter * nInner) + 30 * nOuter + 10)
    ((Ends.while (Q := Iout nOuter) Iout nOuter (fun _ => 75 * (nInner * Q) + 45 * nInner + 25)
      ?_ ?_ ?_).mono (by
        have hcc : (v 7 <' v 0).cost = 3 := rfl
        simp only [hcc, Expr.cost, Finset.sum_const, Finset.card_range, smul_eq_mul]
        have hm : nOuter * (3 + 1 + (75 * (nInner * Q) + 45 * nInner + 25)) =
            75 * (nOuter * nInner * Q) + 45 * (nOuter * nInner) + 29 * nOuter := by ring
        omega) (fun _ h => h))
    (by simp only [Expr.cost]; omega) ?_
  · exact ⟨Nat.zero_le _, fun r hr => by simp [Function.update_of_ne (by omega : r ≠ 7)], by simp,
      fun _ h => by omega, fun _ _ => rfl⟩
  · intro aIdx ⟨loca, μa⟩ haIdx ⟨_, hloca, h7a, hmema, hpresa⟩; dsimp only at hloca h7a hmema hpresa
    have h0a : loca 0 = (nOuter : ℤ) := by simpa [loc1, initL, frame] using hloca 0 (by omega)
    have h1a : loca 1 = (nInner : ℤ) := by simpa [loc1, initL, frame] using hloca 1 (by omega)
    have h2a : loca 2 = (nAC : ℤ) := by simpa [loc1, initL, frame] using hloca 2 (by omega)
    have h3a : loca 3 = (Q : ℤ) := by simpa [loc1, initL, frame] using hloca 3 (by omega)
    have h4a : loca 4 = (Z_OUT : ℤ) := by simpa [loc1, initL, frame] using hloca 4 (by omega)
    have h5a : loca 5 = (H_OUT : ℤ) := by simpa [loc1, initL, frame] using hloca 5 (by omega)
    have h6a : loca 6 = ((2 * Q - 1 : ℕ) : ℤ) := by simpa [loc1] using hloca 6 (by omega)
    refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h7a, h0a]; omega, ?_⟩
    refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega)) (by light_time)
    set la1 := Function.update loca 8 (0 : ℤ)
    let Imid (bIdx : ℕ) (σ : State) : Prop :=
      bIdx ≤ nInner ∧ (∀ r < 8, σ.loc r = loca r) ∧ σ.loc 8 = (bIdx : ℤ) ∧
      (∀ a < aIdx, ∀ b < nInner, ∀ δ < Q, σ.mem (H_OUT + (a * nInner + b) * Q + δ) = foldVal a b δ) ∧
      (∀ b < bIdx, ∀ δ < Q, σ.mem (H_OUT + (aIdx * nInner + b) * Q + δ) = foldVal aIdx b δ) ∧
      (∀ addr, addr < H_OUT ∨ H_OUT + nOuter * nInner * Q ≤ addr → σ.mem addr = μ addr)
    refine sr_next (75 * (nInner * Q) + 45 * nInner + 10)
      ((Ends.while (Q := Imid nInner) Imid nInner (fun _ => 75 * Q + 40) ?_ ?_ ?_).mono (by
        have hcc : (v 8 <' v 1).cost = 3 := rfl
        simp only [hcc, Expr.cost, Finset.sum_const, Finset.card_range, smul_eq_mul]
        have hm : nInner * (3 + 1 + (75 * Q + 40)) = 75 * (nInner * Q) + 44 * nInner := by ring
        omega) (fun _ h => h))
      (by simp only [Expr.cost]; omega) ?_
    · exact ⟨Nat.zero_le _, fun r hr => by simp [la1, Function.update_of_ne (by omega : r ≠ 8)], by simp [la1],
        hmema, fun _ h => by omega, hpresa⟩
    · intro bIdx ⟨locb, μb⟩ hbIdx ⟨_, hlocb, h8b, hmema', hmemb, hpresb⟩
      dsimp only at hlocb h8b hmema' hmemb hpresb
      have h1b : locb 1 = (nInner : ℤ) := (hlocb 1 (by omega)).trans h1a
      have h2b : locb 2 = (nAC : ℤ) := (hlocb 2 (by omega)).trans h2a
      have h3b : locb 3 = (Q : ℤ) := (hlocb 3 (by omega)).trans h3a
      have h4b : locb 4 = (Z_OUT : ℤ) := (hlocb 4 (by omega)).trans h4a
      have h5b : locb 5 = (H_OUT : ℤ) := (hlocb 5 (by omega)).trans h5a
      have h6b : locb 6 = ((2 * Q - 1 : ℕ) : ℤ) := (hlocb 6 (by omega)).trans h6a
      have h7b : locb 7 = (aIdx : ℤ) := (hlocb 7 (by omega)).trans h7a
      refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h8b, h1b]; omega, ?_⟩
      set zBase := (bIdx * nAC + aIdx) * (2 * Q - 1)
      set hBase := (aIdx * nInner + bIdx) * Q
      have ha_lt : aIdx < nAC := lt_of_lt_of_le haIdx hOut
      have hb_lt : bIdx < nBC := lt_of_lt_of_le hbIdx hIn
      have hba_lt : bIdx * nAC + aIdx < nBC * nAC := by
        have := Nat.mul_le_mul_right nAC hb_lt; rw [Nat.succ_mul] at this; omega
      have hab_lt : aIdx * nInner + bIdx < nOuter * nInner := by
        have := Nat.mul_le_mul_right nInner haIdx; rw [Nat.succ_mul] at this; omega
      have hz_hi : zBase + (2 * Q - 1) ≤ nBC * nAC * (2 * Q - 1) := by
        have := Nat.mul_le_mul_right (2 * Q - 1) hba_lt; rw [Nat.succ_mul] at this; exact this
      have hh_hi : hBase + Q ≤ nOuter * nInner * Q := by
        have := Nat.mul_le_mul_right Q hab_lt; rw [Nat.succ_mul] at this; exact this
      have hbcac_le : nBC * nAC ≤ lim.space :=
        le_trans (Nat.le_mul_of_pos_right _ h2Q1_pos) (by omega)
      have hio_le : nOuter * nInner ≤ lim.space :=
        le_trans (Nat.le_mul_of_pos_right _ hQ) (by omega)
      refine sr_setThen (zBase : ℤ) ?_
        (sr_gv_mulN (sr_gv_addN (sr_gv_mulN (sr_gv_var h8b) (sr_gv_var h2b) (by omega))
          (sr_gv_var h7b) (by omega)) (sr_gv_var h6b) (by omega)) (by light_time)
      set lb1 := Function.update locb 9 (zBase : ℤ)
      refine sr_setThen (hBase : ℤ) ?_
        (sr_gv_mulN (sr_gv_addN (sr_gv_mulN (sr_gv_var (by simp [lb1, h7b])) (sr_gv_var (by simp [lb1, h1b])) (by omega))
          (sr_gv_var (by simp [lb1, h8b])) (by omega)) (sr_gv_var (by simp [lb1, h3b])) (by omega)) (by light_time)
      set lb2 := Function.update lb1 10 (hBase : ℤ)
      refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega)) (by light_time)
      set lb3 := Function.update lb2 11 (0 : ℤ)
      let Iin (δ : ℕ) (σ : State) : Prop :=
        δ ≤ Q ∧ (∀ r < 11, σ.loc r = lb2 r) ∧ σ.loc 11 = (δ : ℤ) ∧
        (∀ a < aIdx, ∀ b < nInner, ∀ d' < Q, σ.mem (H_OUT + (a * nInner + b) * Q + d') = foldVal a b d') ∧
        (∀ b < bIdx, ∀ d' < Q, σ.mem (H_OUT + (aIdx * nInner + b) * Q + d') = foldVal aIdx b d') ∧
        (∀ d' < δ, σ.mem (H_OUT + hBase + d') = foldVal aIdx bIdx d') ∧
        (∀ addr, addr < H_OUT ∨ H_OUT + nOuter * nInner * Q ≤ addr → σ.mem addr = μ addr)
      refine sr_next (75 * Q + 10)
        ((Ends.while (Q := Iin Q) Iin Q (fun _ => 70) ?_ ?_ ?_).mono (by
          have hcc : (v 11 <' v 3).cost = 3 := rfl
          simp only [hcc, Finset.sum_const, Finset.card_range, smul_eq_mul]; omega) (fun _ h => h))
        (by simp only [Expr.cost]; omega) ?_
      · exact ⟨Nat.zero_le _, fun r hr => by simp [lb3, Function.update_of_ne (by omega : r ≠ 11)], by simp [lb3],
          hmema', hmemb, fun _ h => by omega, hpresb⟩
      · intro δ ⟨locd, μd⟩ hδ ⟨_, hlocd, h11d, hmema'', hmemb'', hmemd, hpresd⟩
        dsimp only at hlocd h11d hmema'' hmemb'' hmemd hpresd
        have h3d : locd 3 = (Q : ℤ) := by simpa [lb2, lb1, h3b] using hlocd 3 (by omega)
        have h4d : locd 4 = (Z_OUT : ℤ) := by simpa [lb2, lb1, h4b] using hlocd 4 (by omega)
        have h5d : locd 5 = (H_OUT : ℤ) := by simpa [lb2, lb1, h5b] using hlocd 5 (by omega)
        have h6d : locd 6 = ((2 * Q - 1 : ℕ) : ℤ) := by simpa [lb2, lb1, h6b] using hlocd 6 (by omega)
        have h9d : locd 9 = (zBase : ℤ) := by simpa [lb2, lb1] using hlocd 9 (by omega)
        have h10d : locd 10 = (hBase : ℤ) := by simpa [lb2] using hlocd 10 (by omega)
        refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h11d, h3d]; omega, ?_⟩
        have hz1_lt : zBase + δ < Z.length := by omega
        have hm_z1 : μd (Z_OUT + zBase + δ) = Z.getD (zBase + δ) 0 := by
          have hpr := hpresd (Z_OUT + zBase + δ) (by
            by_contra h; push Not at h; exact (hdisj _ h.1 h.2).elim (by omega) (by omega))
          rw [show Z_OUT + zBase + δ = Z_OUT + (zBase + δ) by omega] at hpr ⊢
          rw [hpr, hsegZ (zBase + δ) hz1_lt, List.getD_eq_getElem _ _ hz1_lt]
        refine sr_setThen (Z.getD (zBase + δ) 0) ?_
          (sr_gv_load (sr_gv_addN (sr_gv_addN (sr_gv_var h4d) (sr_gv_var h9d) (by omega))
            (sr_gv_var h11d) (by omega)) (by omega) hm_z1) (by light_time)
        set ld1 := Function.update locd 12 (Z.getD (zBase + δ) 0)
        let itePost (σ' : State) : Prop := σ'.mem = μd ∧ σ'.loc = Function.update locd 12 (foldVal aIdx bIdx δ)
        refine sr_next 32 (Ends.ite (Q := itePost) 24
          ⟨⟨trivial, trivial, by simp [Expr.val, Op.eval, ld1, h11d, h3d]; rw [abs_of_nonneg (by omega)]; omega⟩, trivial⟩
          (fun hlt => by
            have hlt' : δ + Q < 2 * Q - 1 := by
              have : (δ : ℤ) + (Q : ℤ) < ((2 * Q - 1 : ℕ) : ℤ) := by
                simpa [Cond.Holds, Expr.val, Op.eval, ld1, h11d, h3d, h6d] using hlt
              omega
            have hz2_lt : zBase + δ + Q < Z.length := by omega
            have hm_z2 : μd (Z_OUT + zBase + δ + Q) = Z.getD (zBase + δ + Q) 0 := by
              have hpr := hpresd (Z_OUT + zBase + δ + Q) (by
                by_contra h; push Not at h; exact (hdisj _ h.1 h.2).elim (by omega) (by omega))
              rw [show Z_OUT + zBase + δ + Q = Z_OUT + (zBase + δ + Q) by omega] at hpr ⊢
              rw [hpr, hsegZ (zBase + δ + Q) hz2_lt, List.getD_eq_getElem _ _ hz2_lt]
            have hsum_w : |Z.getD (zBase + δ) 0 + Z.getD (zBase + δ + Q) 0| ≤ lim.word := by
              have hw := hval_w aIdx haIdx bIdx hbIdx δ hδ
              simpa [zBase, hlt'] using hw
            have hload2 : SrGives lim ⟨ld1, μd⟩ (Light.M (v 4 +' v 9 +' v 11 +' v 3)) (Z.getD (zBase + δ + Q) 0) :=
              sr_gv_load (sr_gv_addN (sr_gv_addN (sr_gv_addN (sr_gv_var (by simp [ld1, h4d]))
                (sr_gv_var (by simp [ld1, h9d])) (by omega)) (sr_gv_var (by simp [ld1, h11d])) (by omega))
                (sr_gv_var (by simp [ld1, h3d])) (by omega)) (by omega) hm_z2
            have hsum_gv : SrGives lim ⟨ld1, μd⟩ (v 12 +' Light.M (v 4 +' v 9 +' v 11 +' v 3))
                (Z.getD (zBase + δ) 0 + Z.getD (zBase + δ + Q) 0) :=
              ⟨⟨trivial, hload2.1, by
                change |Expr.val ⟨ld1, μd⟩ (v 12) + Expr.val ⟨ld1, μd⟩ (Light.M (v 4 +' v 9 +' v 11 +' v 3))| ≤ lim.word
                rw [hload2.2]; simp only [Expr.val, ld1, Function.update_self]; exact hsum_w⟩,
               by
                change Expr.val ⟨ld1, μd⟩ (v 12) + Expr.val ⟨ld1, μd⟩ (Light.M (v 4 +' v 9 +' v 11 +' v 3)) = _
                rw [hload2.2]; simp only [Expr.val, ld1, Function.update_self]⟩
            refine sr_set (Z.getD (zBase + δ) 0 + Z.getD (zBase + δ + Q) 0) ?_ hsum_gv (by light_time)
            refine ⟨rfl, ?_⟩
            simp [ld1, foldVal, zBase, hlt'])
          (fun hge => by
            have hge' : ¬ (δ + Q < 2 * Q - 1) := by
              have : ¬ ((δ : ℤ) + (Q : ℤ) < ((2 * Q - 1 : ℕ) : ℤ)) := by
                simpa [Cond.Holds, Expr.val, Op.eval, ld1, h11d, h3d, h6d] using hge
              omega
            refine (Ends.skip ?_).mono (Nat.zero_le _) (fun _ h => h)
            exact ⟨rfl, by simp [ld1, foldVal, zBase, hge']⟩) (by light_time)) (by simp only [Expr.cost]; omega) ?_
        rintro ⟨ld2, μd2⟩ ⟨hμd2, hld2⟩; dsimp only at hμd2 hld2; subst μd2; subst ld2
        set ld2 := Function.update locd 12 (foldVal aIdx bIdx δ)
        refine sr_storeThen (H_OUT + hBase + δ) (foldVal aIdx bIdx δ) ?_
          ⟨sr_gv_addN (sr_gv_addN (sr_gv_var (by simp [ld2, h5d])) (sr_gv_var (by simp [ld2, h10d])) (by omega))
            (sr_gv_var (by simp [ld2, h11d])) (by omega),
           sr_gv_var (by simp [ld2]), by omega⟩ (by light_time)
        refine sr_set ((δ + 1 : ℕ) : ℤ) ?_
          (sr_gv_addN (sr_gv_var (by simp [ld2, h11d])) (sr_gv_const (c := 1) hw1) (by omega)) (by light_time)
        refine ⟨hδ, fun r hr => by simp [ld2, Function.update_of_ne (by omega : r ≠ 11),
          Function.update_of_ne (by omega : r ≠ 12), hlocd r hr], by simp, ?_, ?_, ?_, ?_⟩
        · intro a ha b hb d' hd'; dsimp only
          have hne : H_OUT + (a * nInner + b) * Q + d' ≠ H_OUT + hBase + δ := by
            have h1 : a * nInner + b < aIdx * nInner + bIdx := by
              have := Nat.mul_le_mul_right nInner ha; rw [Nat.succ_mul] at this; omega
            have h2 := Nat.mul_le_mul_right Q h1; rw [Nat.succ_mul] at h2; omega
          rw [Function.update_of_ne hne]; exact hmema'' a ha b hb d' hd'
        · intro b hb d' hd'; dsimp only
          have hne : H_OUT + (aIdx * nInner + b) * Q + d' ≠ H_OUT + hBase + δ := by
            have h1 : aIdx * nInner + b < aIdx * nInner + bIdx := by omega
            have h2 := Nat.mul_le_mul_right Q h1; rw [Nat.succ_mul] at h2; omega
          rw [Function.update_of_ne hne]; exact hmemb'' b hb d' hd'
        · intro d' hd'; dsimp only
          rcases Nat.lt_succ_iff_lt_or_eq.mp hd' with hlt | rfl
          · rw [Function.update_of_ne (by omega)]; exact hmemd d' hlt
          · exact Function.update_self _ _ _
        · intro addr haddr; dsimp only; rw [Function.update_of_ne (by omega)]; exact hpresd addr haddr
      · intro ⟨locf, μf⟩ hI'; have ⟨_, hlocf, h11f, _, _, _, _⟩ := hI'; dsimp only at hlocf h11f
        exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h11f,
          by simpa [lb2, lb1, h3b] using hlocf 3 (by omega)]; omega, hI'⟩
      · rintro ⟨locf, μf⟩ ⟨_, hlocf, _, hmema'', hmemb'', hmemd, hpresf⟩
        dsimp only at hlocf hmema'' hmemb'' hmemd hpresf
        refine sr_set ((bIdx + 1 : ℕ) : ℤ) ?_
          (sr_gv_addN (sr_gv_var (by simpa [lb2, lb1, h8b] using hlocf 8 (by omega)))
            (sr_gv_const (c := 1) hw1) (by
              have := Nat.le_mul_of_pos_right (nOuter * nInner) hQ
              have h1 : nInner ≤ nOuter * nInner := Nat.le_mul_of_pos_left _ (by omega)
              omega)) (by light_time)
        refine ⟨hbIdx, fun r hr => by
          dsimp only; rw [Function.update_of_ne (by omega : r ≠ 8), hlocf r (by omega)]
          simp [lb2, lb1, Function.update_of_ne (by omega : r ≠ 9), Function.update_of_ne (by omega : r ≠ 10), hlocb r hr],
          by simp, hmema'', fun b hb d' hd' => ?_, hpresf⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hlt | rfl
        · exact hmemb'' b hlt d' hd'
        · exact hmemd d' hd'
    · intro ⟨locf, μf⟩ hI'; have ⟨_, hlocf, h8f, _, _, _⟩ := hI'; dsimp only at hlocf h8f
      exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h8f, (hlocf 1 (by omega)).trans h1a]; omega, hI'⟩
    · rintro ⟨locf, μf⟩ ⟨_, hlocf, _, hmema', hmemb, hpresf⟩; dsimp only at hlocf hmema' hmemb hpresf
      refine sr_set ((aIdx + 1 : ℕ) : ℤ) ?_
        (sr_gv_addN (sr_gv_var ((hlocf 7 (by omega)).trans h7a)) (sr_gv_const (c := 1) hw1) (by
          have : nOuter ≤ lim.space := by
            have h1 : nAC ≤ nBC * nAC := Nat.le_mul_of_pos_left _ hBC_pos
            have h2 : nBC * nAC ≤ nBC * nAC * (2 * Q - 1) := Nat.le_mul_of_pos_right _ h2Q1_pos
            omega
          omega)) (by light_time)
      refine ⟨haIdx, fun r hr => by simp [Function.update_of_ne (by omega : r ≠ 7), hlocf r (by omega), hloca r hr],
        by simp, fun a ha b hb d' hd' => ?_, hpresf⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp ha with hlt | rfl
      · exact hmema' a hlt b hb d' hd'
      · exact hmemb b hb d' hd'
  · intro ⟨locf, μf⟩ hI'; have ⟨_, hlocf, h7f, _, _⟩ := hI'; dsimp only at hlocf h7f
    exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h7f,
      by simpa [loc1, initL, frame] using hlocf 0 (by omega)]; omega, hI'⟩
  · rintro ⟨locf, μf⟩ ⟨_, hlocf, _, hmemf, hpresf⟩; dsimp only at hlocf hmemf hpresf
    refine sr_set ((nOuter * nInner * Q : ℕ) : ℤ) ?_
      (sr_gv_mulN (sr_gv_mulN (sr_gv_var (by simpa [loc1, initL, frame] using hlocf 0 (by omega)))
        (sr_gv_var (by simpa [loc1, initL, frame] using hlocf 1 (by omega))) (by
          have := Nat.le_mul_of_pos_right (nOuter * nInner) hQ; omega))
        (sr_gv_var (by simpa [loc1, initL, frame] using hlocf 3 (by omega))) (by omega)) (by light_time)
    exact ⟨by simp, hmemf, hpresf⟩

/-! ## 2. Concrete Extractors (`srExtractRectDemHist*` & `srExtractRectReqDeg*`) -/

/-- Rectangular demand-histogram extractor (`H_DEM[(v * numJ + j) * Q + δ] = srDemHist ...`). -/
abbrev srExtractRectDemHistBody : Stmt := srExtractRectFoldBody
abbrev srExtractRectDemHistSteps (numR numJ Q : ℕ) : ℕ := srExtractRectFoldSteps numR numJ Q

/-- Rectangular request-degree extractor (`H_REQ[(v * numI + i) * Q + d] = srReqDegHist ...`). -/
abbrev srExtractRectReqDegBody : Stmt := srExtractRectFoldBody
abbrev srExtractRectReqDegSteps (numR numI Q : ℕ) : ℕ := srExtractRectFoldSteps numR numI Q



end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Stage 1 Rectangular Histogram Combined Light-RAM Driver & Rate (`ModSrNodeStepHistRam`)

Completes Module (A) of the unconditional `ModSrNodeArena` pipeline:
1. **Combined Stage-1 Driver (`srNodeStepHistDriverBody`, `srNodeStepHistDriver_ends`)**:
   composes `PHI := [1]` → `srPackRectDemHistBody` → `iHistIP` → `srExtractRectDemHistBody` →
   `srPackRectReqDegBody` → `iHistIP` → `srExtractRectReqDegBody`, producing BOTH
   `H_DEM[(v * numJ + j) * Q + δ] = srDemHist inst eyMask w v j δ` and
   `H_REQ[(v * numI + i) * Q + d] = srReqDegHist inst eyMask v i d`.
2. **Asymptotic Stage-1 Rate Theorem (`srNodeStepHistDriver_rate`)**:
   proves total Stage-1 Light-RAM steps `≤ C * N ^ ((state.F - rate : ℚ) + ε)` under
   `srCheckListSetup`.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Light

/-! ## 1. Combined Stage-1 Driver (`srNodeStepHistDriverBody` & `srNodeStepHistDriver_ends`) -/




/-- Disjointness and space layout bundle for `srNodeStepHistDriver_ends`:
places `PHI, X_OUT, Y_OUT, H_DEM, H_REQ` strictly below `Z_OUT` and all inputs `< fr`,
with `Z_OUT + max lenZ1 lenZ2 ≤ fr ≤ lim.space`. -/
structure SrNodeStepHistLayout (lim : Limits)
    {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) (rExp iExp jExp : ℚ) (M t : ℕ)
    (EY_MASK PHI X_OUT Y_OUT Z_OUT H_DEM H_REQ fr : ℕ) : Prop where
  hR : numR ≤ (incMixDims [IncFactor.dense rExp iExp jExp 1] M).AC ^ t
  hI : numI ≤ (incMixDims [IncFactor.dense rExp iExp jExp 1] M).AB ^ t
  hJ : numJ ≤ (incMixDims [IncFactor.dense rExp iExp jExp 1] M).BC ^ t
  hfr_sp : fr ≤ lim.space
  hsw : (lim.space : ℤ) ≤ lim.word
  hw2Q : ((2 * 2 ^ w : ℕ) : ℤ) ≤ lim.word
  hcapA_w : (inst.capA : ℤ) ≤ lim.word
  hnumJ_w : (numJ : ℤ) ≤ lim.word
  hIn_fr : csr.T_TAB + numI * numJ ≤ fr ∧ csr.E_OFF + numR + 1 ≤ fr ∧
    csr.E_I + csr.eOff numR ≤ fr ∧ csr.E_D + csr.eOff numR ≤ fr ∧
    csr.L_OFF + numR * numJ + 1 ≤ fr ∧ csr.L_VAL + csr.lOff (numR * numJ) ≤ fr ∧
    EY_MASK + numI * numJ ≤ fr
  hPHI_Z : PHI + 1 ≤ Z_OUT
  hX_Z : X_OUT + max ((incMixDims [IncFactor.dense rExp iExp jExp 1] M).AB ^ t)
      ((incMixDims [IncFactor.dense rExp iExp jExp 1] M).BC ^ t) *
      (incMixDims [IncFactor.dense rExp iExp jExp 1] M).AC ^ t * 2 ^ w ≤ Z_OUT
  hY_Z : Y_OUT + (incMixDims [IncFactor.dense rExp iExp jExp 1] M).BC ^ t *
      (incMixDims [IncFactor.dense rExp iExp jExp 1] M).AB ^ t * 2 ^ w ≤ Z_OUT
  hHD_Z : H_DEM + numR * numJ * 2 ^ w ≤ Z_OUT
  hHR_Z : H_REQ + numR * numI * 2 ^ w ≤ Z_OUT
  hZ_fr : Z_OUT + max ((incMixDims [IncFactor.dense rExp iExp jExp 1] M).BC ^ t)
      ((incMixDims [IncFactor.dense rExp iExp jExp 1] M).AB ^ t) *
      (incMixDims [IncFactor.dense rExp iExp jExp 1] M).AC ^ t * (2 * 2 ^ w - 1) ≤ fr
  hdisj_work :
    let nAC := (incMixDims [IncFactor.dense rExp iExp jExp 1] M).AC ^ t
    let nAB := (incMixDims [IncFactor.dense rExp iExp jExp 1] M).AB ^ t
    let nBC := (incMixDims [IncFactor.dense rExp iExp jExp 1] M).BC ^ t
    let Q := 2 ^ w
    let lenX := max nAB nBC * nAC * Q
    let lenY := nBC * nAB * Q
    let lenZ := max nBC nAB * nAC * (2 * Q - 1)
    let inReg (a : ℕ) : Prop :=
      (csr.T_TAB ≤ a ∧ a < csr.T_TAB + numI * numJ) ∨
      (csr.E_OFF ≤ a ∧ a < csr.E_OFF + numR + 1) ∨
      (csr.E_I ≤ a ∧ a < csr.E_I + csr.eOff numR) ∨
      (csr.E_D ≤ a ∧ a < csr.E_D + csr.eOff numR) ∨
      (csr.L_OFF ≤ a ∧ a < csr.L_OFF + numR * numJ + 1) ∨
      (csr.L_VAL ≤ a ∧ a < csr.L_VAL + csr.lOff (numR * numJ)) ∨
      (EY_MASK ≤ a ∧ a < EY_MASK + numI * numJ)
    (∀ a, (a = PHI ∨ (X_OUT ≤ a ∧ a < X_OUT + lenX) ∨ (Y_OUT ≤ a ∧ a < Y_OUT + lenY) ∨
      (Z_OUT ≤ a ∧ a < Z_OUT + lenZ) ∨ (H_DEM ≤ a ∧ a < H_DEM + numR * numJ * Q) ∨
      (H_REQ ≤ a ∧ a < H_REQ + numR * numI * Q)) → ¬ inReg a) ∧
    (PHI < X_OUT ∨ X_OUT + lenX ≤ PHI) ∧ (PHI < Y_OUT ∨ Y_OUT + lenY ≤ PHI) ∧
    (PHI < H_DEM ∨ H_DEM + numR * numJ * Q ≤ PHI) ∧ (PHI < H_REQ ∨ H_REQ + numR * numI * Q ≤ PHI) ∧
    (X_OUT + lenX ≤ Y_OUT ∨ Y_OUT + lenY ≤ X_OUT) ∧
    (X_OUT + lenX ≤ H_DEM ∨ H_DEM + numR * numJ * Q ≤ X_OUT) ∧
    (X_OUT + lenX ≤ H_REQ ∨ H_REQ + numR * numI * Q ≤ X_OUT) ∧
    (Y_OUT + lenY ≤ H_DEM ∨ H_DEM + numR * numJ * Q ≤ Y_OUT) ∧
    (Y_OUT + lenY ≤ H_REQ ∨ H_REQ + numR * numI * Q ≤ Y_OUT) ∧
    (H_DEM + numR * numJ * Q ≤ H_REQ ∨ H_REQ + numR * numI * Q ≤ H_DEM)


/-! ## 2. Asymptotic Stage-1 Driver Rate (`srNodeStepHistDriver_rate`) -/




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
# Shared-rows 2.8532298: folded histograms, the math (`ModSr2LayCoreRamHistMath`)

For `sr2lcmH_hist` (`ModSr2LayCoreRamStubs`):
* `sr2lchM_hist_eq`: the folded read histogram `sr2lcmHist` at order `2^{j₀}` is the fold of the
  full demand histogram `srDemHist` (unmasked, order `2^w`) under `δ ↦ −δ mod 2^{j₀}`;
* `sr2lchM_dem_le`: a full-order demand-histogram entry is at most `numI` (one `d` per `i`);
* `sr2lchM_negmod`: the value of `−δ mod 2^{j₀}` as the program computes it.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Light

/-- The all-true mask. -/
def sr2lchAll {numI numJ : ℕ} : Fin numI → Fin numJ → Bool := fun _ _ => true

/-- Reads of row `v`, as pairs `(i, d)`, whose `d − T(i, j)` reduces to `x`. -/
theorem sr2lchM_hist_pairs {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w}
    {μ : ℕ → ℤ} (csr : SrListCsr inst μ) (v : Fin numR) (j : Fin numJ) (j₀ : ℕ) (hj : j₀ ≤ w)
    (x : ZMod (2 ^ j₀)) :
    sr2lcmHist inst (Sr2lcRd.ofCsr csr) v j j₀ hj x =
      ∑ i : Fin numI, ((inst.E v i).filter fun d => reduceMod hj (d - inst.T i j) = x).card := by
  let S : Finset (Fin numI × ZMod (2 ^ w)) :=
    Finset.univ.filter fun q => q.2 ∈ inst.E v q.1 ∧ reduceMod hj (q.2 - inst.T q.1 j) = x
  have hcardS : S.card =
      ∑ i : Fin numI, ((inst.E v i).filter fun d => reduceMod hj (d - inst.T i j) = x).card := by
    rw [Finset.card_filter]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.card_filter]
    congr 1; ext d; simp
  rw [← hcardS]
  unfold sr2lcmHist
  simp only [Sr2lcRd.ofCsr]
  refine Finset.card_bij (fun p _ => (csr.eI p, csr.eD p)) ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp1, hp2⟩
    rcases Finset.mem_Ico.mp hp1 with ⟨hlo, hhi⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, csr.he_sound v p hlo hhi, hp2⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    rcases Finset.mem_Ico.mp (Finset.mem_filter.mp hp₁).1 with ⟨h1, h2⟩
    rcases Finset.mem_Ico.mp (Finset.mem_filter.mp hp₂).1 with ⟨h3, h4⟩
    exact csr.he_nodup v p₁ p₂ h1 h2 h3 h4 (congrArg Prod.fst heq) (congrArg Prod.snd heq)
  · intro q hq
    rcases Finset.mem_filter.mp hq with ⟨_, hqE, hqx⟩
    obtain ⟨p, hlo, hhi, hpi, hpd⟩ := csr.he_complete v q.1 q.2 hqE
    refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hlo, hhi⟩, ?_⟩, ?_⟩
    · rw [hpi, hpd]; exact hqx
    · rw [hpi, hpd]

/-- The full-order unmasked demand histogram, without casts. -/
theorem sr2lchM_dem_eq {numR numI numJ w : ℕ} (inst : SrListInst numR numI numJ w)
    (v : Fin numR) (j : Fin numJ) (δ : ZMod (2 ^ w)) :
    srDemHist inst sr2lchAll w v j δ =
      ∑ i : Fin numI, ((inst.E v i).filter fun d => inst.T i j - d = δ).card := by
  unfold srDemHist sr2lchAll
  simp only [if_true]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1; ext d; simp [ZMod.natCast_zmod_val]

/-- **The folded histogram is the fold of the demand histogram** under `δ ↦ −δ mod 2^{j₀}`. -/
theorem sr2lchM_hist_eq {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w}
    {μ : ℕ → ℤ} (csr : SrListCsr inst μ) (v : Fin numR) (j : Fin numJ) (j₀ : ℕ) (hj : j₀ ≤ w)
    (x : ZMod (2 ^ j₀)) :
    sr2lcmHist inst (Sr2lcRd.ofCsr csr) v j j₀ hj x =
      ∑ δ : ZMod (2 ^ w), if reduceMod hj (-δ) = x then srDemHist inst sr2lchAll w v j δ else 0 := by
  rw [sr2lchM_hist_pairs csr v j j₀ hj x]
  simp only [sr2lchM_dem_eq]
  have hswap : (∑ δ : ZMod (2 ^ w), if reduceMod hj (-δ) = x then
        ∑ i : Fin numI, ((inst.E v i).filter fun d => inst.T i j - d = δ).card else 0) =
      ∑ i : Fin numI, ∑ δ : ZMod (2 ^ w), if reduceMod hj (-δ) = x then
        ((inst.E v i).filter fun d => inst.T i j - d = δ).card else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun δ _ => ?_
    split_ifs <;> simp
  rw [hswap]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_filter]
  rw [Finset.card_eq_sum_card_fiberwise (f := fun d => inst.T i j - d)
    (t := Finset.univ.filter fun δ : ZMod (2 ^ w) => reduceMod hj (-δ) = x)]
  · refine Finset.sum_congr rfl fun δ hδ => ?_
    have hP := (Finset.mem_filter.mp hδ).2
    congr 1; ext d; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hd, _⟩, h⟩; exact ⟨hd, h⟩
    · rintro ⟨hd, h⟩
      refine ⟨⟨hd, ?_⟩, h⟩
      have : d - inst.T i j = -δ := by rw [← h]; ring
      rw [this]; exact hP
  · intro d hd
    rcases Finset.mem_filter.mp hd with ⟨_, hdx⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have : -(inst.T i j - d) = d - inst.T i j := by ring
    rw [this]; exact hdx

/-- A full-order demand-histogram entry is at most `numI`. -/
theorem sr2lchM_dem_le {numR numI numJ w : ℕ} (inst : SrListInst numR numI numJ w)
    (v : Fin numR) (j : Fin numJ) (δ : ZMod (2 ^ w)) :
    srDemHist inst sr2lchAll w v j δ ≤ numI := by
  rw [sr2lchM_dem_eq]
  calc ∑ i : Fin numI, ((inst.E v i).filter fun d => inst.T i j - d = δ).card
      ≤ ∑ _i : Fin numI, 1 := Finset.sum_le_sum fun i _ => by
        refine Finset.card_le_one.mpr fun a ha b hb => ?_
        have h1 := (Finset.mem_filter.mp ha).2; have h2 := (Finset.mem_filter.mp hb).2
        have : inst.T i j - a = inst.T i j - b := h1.trans h2.symm
        exact sub_right_injective this
    _ = numI := by simp

/-- The value of `−δ mod 2^{j₀}`, as the fold computes it: `(p − δ mod p) mod p`, `p = 2^{j₀}`. -/
theorem sr2lchM_negmod {w j₀ : ℕ} (hj : j₀ ≤ w) (δ : ZMod (2 ^ w)) :
    (reduceMod hj (-δ)).val = (2 ^ j₀ - δ.val % 2 ^ j₀) % 2 ^ j₀ := by
  rw [reduceMod_val]
  have hdvd : 2 ^ j₀ ∣ 2 ^ w := Nat.pow_dvd_pow 2 hj
  have hp : 0 < 2 ^ j₀ := Nat.two_pow_pos _
  rcases eq_or_ne δ 0 with rfl | hδ
  · simp
  · have hδv : δ.val ≠ 0 := by rwa [Ne, ZMod.val_eq_zero]
    rw [ZMod.neg_val, if_neg hδ]
    have hlt := ZMod.val_lt δ
    obtain ⟨c, hc⟩ := hdvd
    generalize δ.val = a at hlt hδv ⊢
    rw [hc] at hlt ⊢
    have hc1 : 1 ≤ c := by
      rcases Nat.eq_zero_or_pos c with h0 | h0
      · subst h0; simp at hlt
      · exact h0
    have hd := Nat.div_add_mod a (2 ^ j₀)
    have hm : a % 2 ^ j₀ < 2 ^ j₀ := Nat.mod_lt _ hp
    have hq : a / 2 ^ j₀ < c := by
      rw [Nat.div_lt_iff_lt_mul hp]; rw [mul_comm]; exact hlt
    have e1 : 2 ^ j₀ * c - a = 2 ^ j₀ * (c - 1 - a / 2 ^ j₀) + (2 ^ j₀ - a % 2 ^ j₀) := by
      have h2 : 2 ^ j₀ * c = 2 ^ j₀ * (c - 1 - a / 2 ^ j₀) + 2 ^ j₀ * (a / 2 ^ j₀) + 2 ^ j₀ := by
        rw [← mul_add, ← Nat.mul_succ]; congr 1; omega
      omega
    rw [e1, Nat.mul_add_mod]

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
# Shared-rows 2.8532298: folded histograms, one fold (`ModSr2LayCoreRamHistFold`)

`sr2lchFold1Body`, args `[src, dst, Q, p]` (`1 ≤ p`): zeroes `dst[0 .. p)`, then for `δ < Q` adds
`src[δ]` to `dst[(p − δ mod p) mod p]`. The cursor `x = (p − δ mod p) mod p` is kept in a register
and stepped down (`x := x − 1`, or `p − 1` after `0`), so no division is needed.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Light

theorem sr2lchGvEq {lim : Limits} {σ : State} {e : Expr} {a b : ℤ}
    (h : SrGives lim σ e a) (hab : a = b) : SrGives lim σ e b := hab ▸ h

theorem sr2lchGvAdd {lim : Limits} {σ : State} {e1 e2 : Expr} {a b : ℤ}
    (h1 : SrGives lim σ e1 a) (h2 : SrGives lim σ e2 b) (hb : |a + b| ≤ lim.word) :
    SrGives lim σ (e1 +' e2) (a + b) :=
  ⟨⟨h1.1, h2.1, by simpa [Op.eval, h1.2, h2.2] using hb⟩, by simp [Expr.val, Op.eval, h1.2, h2.2]⟩

/-- The fold cursor at step `δ`: `(p − δ mod p) mod p`. -/
def sr2lchCur (p δ : ℕ) : ℕ := (p - δ % p) % p

theorem sr2lchCur_zero (p : ℕ) : sr2lchCur p 0 = 0 := by simp [sr2lchCur]

theorem sr2lchCur_lt {p : ℕ} (hp : 0 < p) (δ : ℕ) : sr2lchCur p δ < p := Nat.mod_lt _ hp

/-- The cursor steps down by one, wrapping from `0` to `p − 1`. -/
theorem sr2lchCur_succ {p : ℕ} (hp : 0 < p) (δ : ℕ) :
    sr2lchCur p (δ + 1) = if sr2lchCur p δ = 0 then p - 1 else sr2lchCur p δ - 1 := by
  unfold sr2lchCur
  obtain ⟨q, a, ha, rfl⟩ : ∃ q a, a < p ∧ δ = p * q + a :=
    ⟨δ / p, δ % p, Nat.mod_lt δ hp, (Nat.div_add_mod δ p).symm⟩
  have h1 : (p * q + a) % p = a := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ha]
  have h2 : (p * q + a + 1) % p = if a + 1 = p then 0 else a + 1 := by
    split_ifs with h
    · rw [Nat.add_assoc, h, ← Nat.mul_succ, Nat.mul_mod_right]
    · rw [Nat.add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt (show a + 1 < p by omega)]
  rw [h1, h2]
  rcases Nat.eq_zero_or_pos a with rfl | ha0
  · rw [Nat.sub_zero, Nat.mod_self, if_pos rfl]
    by_cases h : 0 + 1 = p
    · rw [if_pos h, Nat.sub_zero, Nat.mod_self]; omega
    · rw [if_neg h, Nat.mod_eq_of_lt (show p - (0 + 1) < p by omega)]
  · have e1 : (p - a) % p = p - a := Nat.mod_eq_of_lt (by omega)
    rw [e1, if_neg (show p - a ≠ 0 by omega)]
    by_cases h : a + 1 = p
    · rw [if_pos h, Nat.sub_zero, Nat.mod_self]; omega
    · rw [if_neg h, Nat.mod_eq_of_lt (show p - (a + 1) < p by omega)]; omega

/-- The fold of `src[0 .. j)` at residue `x`. -/
noncomputable def sr2lchFoldV (μ : ℕ → ℤ) (src p j x : ℕ) : ℤ :=
  ∑ δ ∈ Finset.range j, if sr2lchCur p δ = x then μ (src + δ) else 0

theorem sr2lchFoldV_succ (μ : ℕ → ℤ) (src p j x : ℕ) :
    sr2lchFoldV μ src p (j + 1) x =
      sr2lchFoldV μ src p j x + if sr2lchCur p j = x then μ (src + j) else 0 := by
  unfold sr2lchFoldV; rw [Finset.sum_range_succ]

theorem sr2lchFoldV_bounds (μ : ℕ → ℤ) {src p j x B : ℕ}
    (hb : ∀ δ < j, 0 ≤ μ (src + δ) ∧ μ (src + δ) ≤ B) :
    0 ≤ sr2lchFoldV μ src p j x ∧ sr2lchFoldV μ src p j x ≤ j * B := by
  unfold sr2lchFoldV
  constructor
  · refine Finset.sum_nonneg fun δ hδ => ?_
    split_ifs
    · exact (hb δ (Finset.mem_range.mp hδ)).1
    · exact le_rfl
  · calc (∑ δ ∈ Finset.range j, if sr2lchCur p δ = x then μ (src + δ) else 0)
        ≤ ∑ _δ ∈ Finset.range j, (B : ℤ) := Finset.sum_le_sum fun δ hδ => by
          split_ifs
          · exact (hb δ (Finset.mem_range.mp hδ)).2
          · exact_mod_cast Nat.zero_le B
      _ = ((j * B : ℕ) : ℤ) := by simp

/-- One fold. Args `[src, dst, Q, p]`; registers `4` (counter), `5` (cursor). -/
def sr2lchFold1Body : Stmt :=
  Stmt.for 4 (v 3) (.store (v 1 +' v 4) (k 0)) ;;
  .set 5 (k 0) ;;
  Stmt.for 4 (v 2)
    (.store (v 1 +' v 5) (M (v 1 +' v 5) +' M (v 0 +' v 4)) ;;
     .ite (v 5 =' k 0) (.set 5 (v 3 -' k 1)) (.set 5 (v 5 -' k 1))) ;;
  .set 0 (k 0)

def sr2lchFold1Steps (Q p : ℕ) : ℕ := 30 * (p + Q) + 30

set_option maxHeartbeats 1600000 in
theorem sr2lchFold1_ends {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ}
    {src dst Q p B : ℕ} (hp : 1 ≤ p)
    (hsS : src + Q ≤ lim.space) (hsD : dst + p ≤ lim.space)
    (hdis : src + Q ≤ dst ∨ dst + p ≤ src)
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (hb : ∀ δ < Q, 0 ≤ μ (src + δ) ∧ μ (src + δ) ≤ B) (hQB : ((Q * B : ℕ) : ℤ) ≤ lim.word) :
    Ends lim P d sr2lchFold1Body ⟨frame [(src : ℤ), (dst : ℤ), (Q : ℤ), (p : ℤ)], μ⟩
      (sr2lchFold1Steps Q p) fun σ =>
        σ.loc 0 = 0 ∧ (∀ x < p, σ.mem (dst + x) = sr2lchFoldV μ src p Q x) ∧
        ∀ a, (a < dst ∨ dst + p ≤ a) → σ.mem a = μ a := by
  unfold sr2lchFold1Body sr2lchFold1Steps
  have hpw : (p : ℤ) ≤ lim.word := by
    have : (p : ℤ) ≤ lim.space := by exact_mod_cast (by omega : p ≤ lim.space)
    omega
  have hQw : (Q : ℤ) ≤ lim.word := by
    have : (Q : ℤ) ≤ lim.space := by exact_mod_cast (by omega : Q ≤ lim.space)
    omega
  have hsp : ∀ n : ℕ, n < lim.space → (n : ℤ) ≤ lim.word := fun n hn => by
    have : (n : ℤ) ≤ lim.space := by exact_mod_cast hn.le
    omega
  set l0 : ℕ → ℤ := frame [(src : ℤ), (dst : ℤ), (Q : ℤ), (p : ℤ)] with hl0
  have l00 : l0 0 = src := by simp [hl0, frame]
  have l01 : l0 1 = dst := by simp [hl0, frame]
  have l02 : l0 2 = Q := by simp [hl0, frame]
  have l03 : l0 3 = p := by simp [hl0, frame]
  -- zero loop
  let Iz (j : ℕ) (μ' : ℕ → ℤ) : Prop :=
    (∀ x < j, μ' (dst + x) = 0) ∧ ∀ a, (a < dst ∨ dst + j ≤ a) → μ' a = μ a
  refine sr_next (p * 20 + 10) (Q1 := fun σ => σ.loc = Function.update l0 4 p ∧ Iz p σ.mem)
    ?_ (by omega) ?_
  · refine Ends.forMem Iz p 8 ⟨fun x hx => by omega, fun _ _ => rfl⟩ ?_ ?_ ?_ hpw (by light_time)
    · intro j μ' hj ⟨hz, hout⟩
      set lj := Function.update l0 4 (j : ℤ) with hlj
      have gA : SrGives lim ⟨lj, μ'⟩ (v 1 +' v 4) ((dst + j : ℕ) : ℤ) :=
        sr_gv_addN (sr_gv_var (by simp [hlj, l01])) (sr_gv_var (by simp [hlj]))
          (hsp _ (by omega))
      refine sr_store (dst + j) 0 ?_ ⟨gA, sr_gv_const (c := 0) (by omega), by omega⟩
        (by simp [Expr.cost])
      refine ⟨rfl, fun x hx => ?_, fun a ha => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hx | rfl
        · dsimp only; rw [Function.update_of_ne (by omega)]; exact hz x hx
        · simp
      · dsimp only; rw [Function.update_of_ne (by omega)]; exact hout a (by omega)
    · intro μ' hI; exact ⟨rfl, hI⟩
    · intro j μ' _ _; exact ⟨trivial, by simp [Expr.val, l03]⟩
  rintro ⟨loc1, μ1⟩ ⟨hloc1, hz1, hout1⟩
  dsimp only at hloc1 hz1 hout1
  subst hloc1
  refine sr_setThen 0 ?_ (sr_gv_const (c := 0) (by omega)) (by simp only [Expr.cost]; omega)
  -- accumulate loop
  let I (j : ℕ) (σ : State) : Prop :=
    σ.loc 0 = src ∧ σ.loc 1 = dst ∧ σ.loc 2 = Q ∧ σ.loc 3 = p ∧ σ.loc 5 = sr2lchCur p j ∧
    (∀ x < p, σ.mem (dst + x) = sr2lchFoldV μ src p j x) ∧
    ∀ a, (a < dst ∨ dst + p ≤ a) → σ.mem a = μ a
  refine sr_next (Q * 30 + 10) (Q1 := fun σ => I Q σ) ?_ (by simp only [Expr.cost]; omega) ?_
  · refine Ends.for I Q 22 ?_ ?_ ?_ ?_ hQw (by light_time)
    · refine ⟨by simp [l00], by simp [l01], by simp [l02], by simp [l03],
        by simp [sr2lchCur_zero], fun x hx => ?_, fun a ha => ?_⟩
      · simp only; rw [hz1 x hx]; simp [sr2lchFoldV]
      · simp only; exact hout1 a ha
    · rintro j ⟨loc', μ'⟩ hj hc ⟨g0, g1, g2, g3, g5, hacc, hout⟩
      dsimp only at hc g0 g1 g2 g3 g5 hacc hout
      have hcl := sr2lchCur_lt (by omega : 0 < p) j
      set c := sr2lchCur p j with hcdef
      have hold := hacc c hcl
      have hsj : μ' (src + j) = μ (src + j) := hout _ (by omega)
      have hFB := sr2lchFoldV_bounds μ (src := src) (p := p) (j := j + 1) (x := c) (B := B)
        (fun δ hδ => hb δ (by omega))
      rw [sr2lchFoldV_succ, if_pos rfl] at hFB
      have hFB' : sr2lchFoldV μ src p j c + μ (src + j) ≤ (Q * B : ℕ) := by
        have : (((j + 1) * B : ℕ) : ℤ) ≤ ((Q * B : ℕ) : ℤ) := by
          exact_mod_cast Nat.mul_le_mul_right B (by omega)
        have h2 := hFB.2
        push_cast at this h2 ⊢; linarith
      have hF0 := (sr2lchFoldV_bounds μ (src := src) (p := p) (j := j) (x := c) (B := B)
        (fun δ hδ => hb δ (by omega))).1
      have hbj := hb j hj
      have gA : SrGives lim ⟨loc', μ'⟩ (v 1 +' v 5) ((dst + c : ℕ) : ℤ) :=
        sr_gv_addN (sr_gv_var g1) (sr_gv_var g5) (hsp _ (by omega))
      have gS : SrGives lim ⟨loc', μ'⟩ (v 0 +' v 4) ((src + j : ℕ) : ℤ) :=
        sr_gv_addN (sr_gv_var g0) (sr_gv_var hc) (hsp _ (by omega))
      have gL1 := sr_gv_load gA (by omega) (show μ' (dst + c) = _ from hold)
      have gL2 := sr_gv_load gS (by omega) (show μ' (src + j) = _ from hsj)
      have gE : SrGives lim ⟨loc', μ'⟩ (M (v 1 +' v 5) +' M (v 0 +' v 4))
          (sr2lchFoldV μ src p j c + μ (src + j)) :=
        sr2lchGvAdd gL1 gL2 (by
          rw [abs_le]; constructor <;> push_cast at hQB hFB' ⊢ <;> linarith [hbj.1, hF0])
      refine sr_storeThen (dst + c) _ ?_ ⟨gA, gE, by omega⟩ (by simp [Expr.cost])
      set μ2 := Function.update μ' (dst + c) (sr2lchFoldV μ src p j c + μ (src + j)) with hμ2
      have hacc2 : ∀ x < p, μ2 (dst + x) = sr2lchFoldV μ src p (j + 1) x := by
        intro x hx
        rw [sr2lchFoldV_succ]
        by_cases hxc : x = c
        · rw [hxc, hμ2, Function.update_self, if_pos hcdef.symm]
        · rw [hμ2, Function.update_of_ne (by omega), hacc x hx, if_neg (Ne.symm hxc)]; simp
      have hout2 : ∀ a, (a < dst ∨ dst + p ≤ a) → μ2 a = μ a := fun a ha => by
        rw [hμ2, Function.update_of_ne (by omega)]; exact hout a ha
      have g5' : SrGives lim ⟨loc', μ2⟩ (v 5) (c : ℤ) := sr_gv_var g5
      refine Ends.ite 4 ⟨g5'.1, (sr_gv_const (c := 0) (by omega)).1⟩ ?_ ?_ (by simp [Expr.cost, Cond.cost])
      · intro hcz
        have hc0 : c = 0 := by
          have : (c : ℤ) = 0 := by simpa [Cond.Holds, Expr.val, g5] using hcz
          omega
        refine sr_set ((p - 1 : ℕ) : ℤ) ?_
          (sr_gv_subN (sr_gv_var g3) (sr_gv_const (c := 1) (by omega)) hp (hsp _ (by omega)))
          (by simp [Expr.cost])
        refine ⟨by simp [hc], by simp [g0], by simp [g1], by simp [g2], by simp [g3], ?_, hacc2, hout2⟩
        dsimp only
        rw [Function.update_of_ne (show (5 : ℕ) ≠ 4 by omega), Function.update_self]
        rw [sr2lchCur_succ (by omega), ← hcdef, if_pos hc0]
      · intro hcz
        have hc0 : c ≠ 0 := by
          intro h0; apply hcz; simp [Cond.Holds, Expr.val, g5, h0]
        refine sr_set ((c - 1 : ℕ) : ℤ) ?_
          (sr_gv_subN (sr_gv_var g5) (sr_gv_const (c := 1) (by omega)) (by omega) (hsp _ (by omega)))
          (by simp [Expr.cost])
        refine ⟨by simp [hc], by simp [g0], by simp [g1], by simp [g2], by simp [g3], ?_, hacc2, hout2⟩
        dsimp only
        rw [Function.update_of_ne (show (5 : ℕ) ≠ 4 by omega), Function.update_self]
        rw [sr2lchCur_succ (by omega), ← hcdef, if_neg hc0]
    · rintro ⟨loc', μ'⟩ hc hI; exact hI
    · rintro j ⟨loc', μ'⟩ _ hc ⟨_, _, g2, _⟩; exact ⟨trivial, by simpa [Expr.val] using g2⟩
  rintro ⟨loc2, μ2⟩ ⟨_, _, _, _, _, hacc, hout⟩
  refine Ends.setLast ?_ (by light_side) (by light_time)
  exact ⟨by simp, hacc, hout⟩

theorem sr2lchFoldV_congr {μ μ' : ℕ → ℤ} {src p Q : ℕ} (h : ∀ δ < Q, μ' (src + δ) = μ (src + δ))
    (x : ℕ) : sr2lchFoldV μ' src p Q x = sr2lchFoldV μ src p Q x := by
  unfold sr2lchFoldV
  refine Finset.sum_congr rfl fun δ hδ => ?_
  rw [h δ (Finset.mem_range.mp hδ)]

/-! ## All folds -/

/-- All folds. Args `[HD, HB, Q, nG]`: for `g < nG` and `p = 2^{j₀} ≤ Q`, fold `HD[g·Q ..]` to
order `p` at the cursor `HB + (g·(w+1) + j₀)·Q`. Registers `4` (g), `5` (p), `6` (cursor). -/
def sr2lchFoldAllBody (iF : ℕ) : Stmt :=
  .set 6 (v 1) ;;
  Stmt.for 4 (v 3)
    (.set 5 (k 1) ;;
     .while (v 5 <' v 2 +' k 1)
       (.call iF [v 0 +' v 4 *' v 2, v 6, v 2, v 5] 7 ;;
        .set 6 (v 6 +' v 2) ;;
        .set 5 (v 5 *' k 2))) ;;
  .set 0 (k 0)

def sr2lchFoldAllSteps (nG w Q : ℕ) : ℕ := nG * ((w + 1) * (60 * Q + 60) + 20) + 20

/-- The block of `(g, j₀)`. -/
def sr2lchBlk (HB w Q g j : ℕ) : ℕ := HB + (g * (w + 1) + j) * Q

/-- The memory after the folds before `(g, j)`. -/
def sr2lchInv (μ : ℕ → ℤ) (HD HB w Q g j : ℕ) (μ' : ℕ → ℤ) : Prop :=
  (∀ g' < g, ∀ j' ≤ w, ∀ x < 2 ^ j',
    μ' (sr2lchBlk HB w Q g' j' + x) = sr2lchFoldV μ (HD + g' * Q) (2 ^ j') Q x) ∧
  (∀ j' < j, ∀ x < 2 ^ j',
    μ' (sr2lchBlk HB w Q g j' + x) = sr2lchFoldV μ (HD + g * Q) (2 ^ j') Q x) ∧
  ∀ a, (a < HB ∨ sr2lchBlk HB w Q g j ≤ a) → μ' a = μ a

theorem sr2lchBlk_succ (HB w Q g j : ℕ) :
    sr2lchBlk HB w Q g j + Q = sr2lchBlk HB w Q g (j + 1) := by
  unfold sr2lchBlk; ring

theorem sr2lchBlk_wrap (HB w Q g : ℕ) :
    sr2lchBlk HB w Q g (w + 1) = sr2lchBlk HB w Q (g + 1) 0 := by
  unfold sr2lchBlk; ring

theorem sr2lchBlk_mono {HB w Q g g' j j' : ℕ} (h : g' < g ∨ (g' = g ∧ j' < j)) (hj' : j' ≤ w) :
    sr2lchBlk HB w Q g' j' + Q ≤ sr2lchBlk HB w Q g j := by
  unfold sr2lchBlk
  rcases h with h | ⟨rfl, h⟩
  · have : g' * (w + 1) + j' + 1 ≤ g * (w + 1) := by
      have := Nat.mul_le_mul_right (w + 1) (Nat.succ_le_of_lt h); rw [Nat.succ_mul] at this; omega
    have := Nat.mul_le_mul_right Q this; rw [Nat.add_mul, one_mul] at this
    have := Nat.zero_le (j * Q); nlinarith
  · have : (g' * (w + 1) + j' + 1) * Q ≤ (g' * (w + 1) + j) * Q := Nat.mul_le_mul_right Q (by omega)
    rw [Nat.add_mul, one_mul] at this; omega

theorem sr2lchInv_start (μ : ℕ → ℤ) (HD HB w Q : ℕ) : sr2lchInv μ HD HB w Q 0 0 μ :=
  ⟨fun g' hg' => absurd hg' (Nat.not_lt_zero _), fun j' hj' => absurd hj' (Nat.not_lt_zero _),
    fun _ _ => rfl⟩

theorem sr2lchInv_wrap {μ μ' : ℕ → ℤ} {HD HB w Q g : ℕ} (h : sr2lchInv μ HD HB w Q g (w + 1) μ') :
    sr2lchInv μ HD HB w Q (g + 1) 0 μ' := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun g' hg' j' hj' x hx => ?_, fun j' hj' => absurd hj' (Nat.not_lt_zero _), ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hg' with hg' | rfl
    · exact h1 g' hg' j' hj' x hx
    · exact h2 j' (by omega) x hx
  · rw [← sr2lchBlk_wrap]; exact h3

set_option maxHeartbeats 3200000 in
theorem sr2lchFoldAll_ends {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ}
    {iF HD HB w nG B : ℕ} (hF : P[iF]? = some sr2lchFold1Body) (hdep : d < lim.depth)
    (hsH : HD + nG * 2 ^ w ≤ lim.space) (hsO : HB + nG * ((w + 1) * 2 ^ w) ≤ lim.space)
    (hdis : HD + nG * 2 ^ w ≤ HB ∨ HB + nG * ((w + 1) * 2 ^ w) ≤ HD)
    (hsw : (lim.space : ℤ) ≤ lim.word) (h2Q : ((2 * 2 ^ w : ℕ) : ℤ) ≤ lim.word)
    (hb : ∀ δ < nG * 2 ^ w, 0 ≤ μ (HD + δ) ∧ μ (HD + δ) ≤ B)
    (hQB : ((2 ^ w * B : ℕ) : ℤ) ≤ lim.word) (hnG : (nG : ℤ) ≤ lim.word) :
    Ends lim P d (sr2lchFoldAllBody iF) ⟨frame [(HD : ℤ), (HB : ℤ), ((2 ^ w : ℕ) : ℤ), (nG : ℤ)], μ⟩
      (sr2lchFoldAllSteps nG w (2 ^ w)) fun σ =>
        σ.loc 0 = 0 ∧
        (∀ g < nG, ∀ j ≤ w, ∀ x < 2 ^ j,
          σ.mem (HB + (g * (w + 1) + j) * 2 ^ w + x) =
            sr2lchFoldV μ (HD + g * 2 ^ w) (2 ^ j) (2 ^ w) x) ∧
        ∀ a, (a < HB ∨ HB + nG * ((w + 1) * 2 ^ w) ≤ a) → σ.mem a = μ a := by
  unfold sr2lchFoldAllBody sr2lchFoldAllSteps
  set Q : ℕ := 2 ^ w with hQ
  have hQ1 : 1 ≤ Q := Nat.one_le_two_pow
  have hsp : ∀ n : ℕ, n ≤ lim.space → (n : ℤ) ≤ lim.word := fun n hn => by
    have : (n : ℤ) ≤ lim.space := by exact_mod_cast hn
    omega
  have hend : ∀ g ≤ nG, sr2lchBlk HB w Q g 0 ≤ HB + nG * ((w + 1) * Q) := fun g hg => by
    unfold sr2lchBlk
    have := Nat.mul_le_mul_right ((w + 1) * Q) hg
    rw [← mul_assoc] at this ⊢; nlinarith
  set l0 : ℕ → ℤ := frame [(HD : ℤ), (HB : ℤ), (Q : ℤ), (nG : ℤ)] with hl0
  refine sr_setThen (HB : ℤ) ?_ (sr_gv_var (by simp [hl0, frame])) (by simp [Expr.cost])
  -- outer loop
  let I (g : ℕ) (σ : State) : Prop :=
    σ.loc 0 = HD ∧ σ.loc 1 = HB ∧ σ.loc 2 = Q ∧ σ.loc 3 = nG ∧
    σ.loc 6 = sr2lchBlk HB w Q g 0 ∧ sr2lchInv μ HD HB w Q g 0 σ.mem
  refine sr_next (nG * ((w + 1) * (60 * Q + 60) + 20) + 16) (Q1 := fun σ => I nG σ) ?_
    (by simp only [Expr.cost]; omega) ?_
  · refine Ends.for I nG ((w + 1) * (60 * Q + 60) + 12) ?_ ?_ ?_ ?_ hnG (by light_time)
    · refine ⟨by simp [hl0, frame], by simp [hl0, frame], by simp [hl0, frame],
        by simp [hl0, frame], by simp [sr2lchBlk], sr2lchInv_start μ HD HB w Q⟩
    · rintro g ⟨loc', μ'⟩ hg hc ⟨g0, g1, g2, g3, g6, hinv⟩
      dsimp only at hc g0 g1 g2 g3 g6 hinv
      refine sr_setThen 1 ?_ (sr_gv_const (c := 1) (by omega)) (by simp [Expr.cost])
      -- inner loop
      let J (j : ℕ) (σ : State) : Prop :=
        σ.loc 0 = HD ∧ σ.loc 1 = HB ∧ σ.loc 2 = Q ∧ σ.loc 3 = nG ∧ σ.loc 4 = g ∧
        σ.loc 5 = ((2 ^ j : ℕ) : ℤ) ∧ σ.loc 6 = sr2lchBlk HB w Q g j ∧
        sr2lchInv μ HD HB w Q g j σ.mem
      have hgo : sr2lchBlk HB w Q (g + 1) 0 ≤ HB + nG * ((w + 1) * Q) := hend (g + 1) hg
      have gC : ∀ loc2 μ2, loc2 2 = (Q : ℤ) →
          SrGives lim ⟨loc2, μ2⟩ (v 2 +' k 1) ((Q + 1 : ℕ) : ℤ) := fun loc2 μ2 h =>
        sr_gv_addN (sr_gv_var h) (sr_gv_const (c := 1) (by omega)) (by push_cast at h2Q ⊢; omega)
      refine Ends.whileConst J (w + 1) (60 * Q + 50) ?_ ?_ ?_ (by simp only [Cond.cost, Expr.cost]; apply Nat.le_sub_of_add_le; nlinarith)
      · refine ⟨by simp [g0], by simp [g1], by simp [g2], by simp [g3], by simp [hc], by simp,
          by simp [g6], by simpa using hinv⟩
      · rintro j ⟨loc2, μ2⟩ hj ⟨k0, k1, k2, k3, k4, k5, k6, hinv2⟩
        dsimp only at k0 k1 k2 k3 k4 k5 k6 hinv2
        have hpj : 2 ^ j ≤ Q := Nat.pow_le_pow_right (by norm_num) (by omega)
        have hblk : sr2lchBlk HB w Q g j + Q ≤ HB + nG * ((w + 1) * Q) := by
          have := sr2lchBlk_succ HB w Q g j
          have := sr2lchBlk_mono (HB := HB) (w := w) (Q := Q) (g := g + 1) (g' := g) (j := 0) (j' := j)
            (Or.inl (by omega)) (by omega)
          omega
        have hsrc : HD + g * Q + Q ≤ HD + nG * Q := by
          have := Nat.mul_le_mul_right Q (Nat.succ_le_of_lt hg); rw [Nat.succ_mul] at this; omega
        have hblk0 : HB ≤ sr2lchBlk HB w Q g j := by unfold sr2lchBlk; omega
        refine ⟨⟨trivial, (gC loc2 μ2 k2).1⟩, ?_, ?_⟩
        · show (Expr.val ⟨loc2, μ2⟩ (v 5)) < Expr.val ⟨loc2, μ2⟩ (v 2 +' k 1)
          rw [(gC loc2 μ2 k2).2]
          simp only [Expr.val, k5]; exact_mod_cast (show 2 ^ j < Q + 1 by omega)
        -- the call
        have gS : SrGives lim ⟨loc2, μ2⟩ (v 0 +' v 4 *' v 2) ((HD + g * Q : ℕ) : ℤ) :=
          sr_gv_addN (sr_gv_var k0) (sr_gv_mulN (sr_gv_var k4) (sr_gv_var k2)
            (hsp _ (by nlinarith))) (hsp _ (by omega))
        have hpre : ∀ δ < Q, μ2 (HD + g * Q + δ) = μ (HD + g * Q + δ) := fun δ hδ => by
          refine hinv2.2.2 (HD + g * Q + δ) ?_
          rcases hdis with h | h
          · left; omega
          · right; omega
        have hdisF : HD + g * Q + Q ≤ sr2lchBlk HB w Q g j ∨
            sr2lchBlk HB w Q g j + 2 ^ j ≤ HD + g * Q := by
          rcases hdis with h | h
          · left; omega
          · right; omega
        have hF1 := sr2lchFold1_ends (P := P) (d := d + 1) (μ := μ2) (src := HD + g * Q)
          (dst := sr2lchBlk HB w Q g j) (Q := Q) (p := 2 ^ j) (B := B) Nat.one_le_two_pow
          (by omega) (by omega) hdisF hsw
          (fun δ hδ => by rw [hpre δ hδ, Nat.add_assoc]; exact hb _ (by omega)) hQB
        have hM : Meets lim P iF (d + 1)
            [((HD + g * Q : ℕ) : ℤ), ((sr2lchBlk HB w Q g j : ℕ) : ℤ), (Q : ℤ), ((2 ^ j : ℕ) : ℤ)] μ2
            (sr2lchFold1Steps Q (2 ^ j)) (fun r m => r = 0 ∧
              (∀ x < 2 ^ j, m (sr2lchBlk HB w Q g j + x) = sr2lchFoldV μ2 (HD + g * Q) (2 ^ j) Q x) ∧
              ∀ a, (a < sr2lchBlk HB w Q g j ∨ sr2lchBlk HB w Q g j + 2 ^ j ≤ a) → m a = μ2 a) :=
          Meets.of_body hF hF1
        have hpre' : ∀ x, sr2lchFoldV μ2 (HD + g * Q) (2 ^ j) Q x =
            sr2lchFoldV μ (HD + g * Q) (2 ^ j) Q x := sr2lchFoldV_congr hpre
        refine Ends.callThen hM ?_ ⟨?_, ?_⟩ hdep (by simp [Expr.cost, sr2lchFold1Steps]; omega)
        · rintro r μ3 ⟨-, hacc3, hout3⟩
          refine sr_setThen ((sr2lchBlk HB w Q g j + Q : ℕ) : ℤ) ?_
            (sr_gv_addN (sr_gv_var (w := ((sr2lchBlk HB w Q g j : ℕ) : ℤ)) (by simp [k6]))
              (sr_gv_var (w := ((Q : ℕ) : ℤ)) (by simp [k2])) (hsp _ (by omega)))
            (by simp only [Expr.cost, sr2lchFold1Steps, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)
          refine sr_set ((2 ^ (j + 1) : ℕ) : ℤ) ?_
            (sr2lchGvEq (sr_gv_mulN (sr_gv_var (w := ((2 ^ j : ℕ) : ℤ)) (by simp [k5])) (sr_gv_const (c := 2) (by omega))
              (le_trans (by exact_mod_cast (show 2 ^ j * 2 ≤ 2 * Q by omega)) h2Q))
              (by rw [pow_succ]))
            (by simp only [Expr.cost, sr2lchFold1Steps, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)
          refine ⟨by simp [k0], by simp [k1], by simp [k2], by simp [k3], by simp [k4], by simp,
            ?_, ?_, ?_, ?_⟩
          · dsimp only
            rw [Function.update_of_ne (by decide : (6 : ℕ) ≠ 5), Function.update_self,
              sr2lchBlk_succ]
          · intro g' hg' j' hj' x hx
            have hlt := sr2lchBlk_mono (HB := HB) (w := w) (Q := Q) (g := g) (g' := g') (j := j)
              (j' := j') (Or.inl hg') hj'
            have hxQ : x < Q := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) hj')
            dsimp only
            rw [hout3 _ (Or.inl (by omega))]
            exact hinv2.1 g' hg' j' hj' x hx
          · intro j' hj' x hx
            dsimp only
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hj' | rfl
            · have hlt := sr2lchBlk_mono (HB := HB) (w := w) (Q := Q) (g := g) (g' := g) (j := j)
                (j' := j') (Or.inr ⟨rfl, hj'⟩) (by omega)
              have hxQ : x < Q := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega))
              rw [hout3 _ (Or.inl (by omega))]
              exact hinv2.2.1 j' hj' x hx
            · rw [hacc3 x hx]; exact hpre' x
          · intro a ha
            dsimp only
            have hs := sr2lchBlk_succ HB w Q g j
            rw [hout3 a (by rcases ha with ha | ha <;> [left; right] <;> omega)]
            exact hinv2.2.2 a (by rcases ha with ha | ha <;> [left; right] <;> omega)
        · intro e he
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl
          · exact gS.1
          all_goals trivial
        · simp only [List.map_cons, List.map_nil]
          rw [gS.2]
          simp [Expr.val, k6, k2, k5]
      · rintro ⟨loc2, μ2⟩ ⟨k0, k1, k2, k3, k4, k5, k6, hinv2⟩
        dsimp only at k0 k1 k2 k3 k4 k5 k6 hinv2
        have hQ2 : 2 ^ (w + 1) = 2 * Q := by rw [hQ, pow_succ]; ring
        refine ⟨⟨trivial, (gC loc2 μ2 k2).1⟩, ?_, ?_⟩
        · show ¬ (Expr.val ⟨loc2, μ2⟩ (v 5) < Expr.val ⟨loc2, μ2⟩ (v 2 +' k 1))
          rw [(gC loc2 μ2 k2).2]
          simp only [Expr.val, k5, hQ2]; push_cast; omega
        · refine ⟨by simpa using k4, by simp [k0], by simp [k1], by simp [k2], by simp [k3],
            by simp [k6, sr2lchBlk_wrap], ?_⟩
          exact sr2lchInv_wrap hinv2
    · intro σ _ hI; exact hI
    · rintro j ⟨loc', μ'⟩ _ _ ⟨_, _, _, g3, _⟩
      exact ⟨trivial, by simpa [Expr.val] using g3⟩
  rintro ⟨loc', μ'⟩ ⟨_, _, _, _, _, hinv⟩
  refine Ends.setLast ?_ (by light_side) (by light_time)
  have hE : sr2lchBlk HB w Q nG 0 = HB + nG * ((w + 1) * Q) := by unfold sr2lchBlk; ring
  refine ⟨by simp, fun g hg j hj x hx => hinv.1 g hg j hj x hx, fun a ha => hinv.2.2 a ?_⟩
  rw [hE]; exact ha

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
# Shared-rows 2.8532298, outer-bin loop: math (`ModSr2LayCoreRamBinsMath`)

Pure facts for `sr2lcmD_bins`:
* segments of a counting sort (`sr2lbSeg*`): the items of key `o` stand at places
  `[cntLt o, cntLt (o+1))`;
* the own bucket of the run-sum is `sr2stCnt`/`sr2stSum` (`sr2lb_bucket_eq`);
* left entries of one outer bin's product are at most `(numR, numR · numJ)`
  (`sr2lb_leftEntry_le`);
* raw answers of one outer bin are at most `(numJ + numR numJ, (numR + 1) numJ²)`.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Light ThreeSumApsp

/-! ## Counting-sort segments -/

lemma sr2lb_cntLt_mono (kf : ℕ → ℕ) (n : ℕ) {s t : ℕ} (h : s ≤ t) : cntLt kf s n ≤ cntLt kf t n :=
  cntLt_mono_left kf h n

/-- An item has key `o` iff its place lies in the segment of `o`. -/
lemma sr2lb_key_iff (kf : ℕ → ℕ) {n x : ℕ} (hx : x < n) (o : ℕ) :
    kf x = o ↔ cntLt kf o n ≤ sortPos kf n x ∧ sortPos kf n x < cntLt kf (o + 1) n := by
  constructor
  · rintro rfl
    exact ⟨Nat.le_add_right _ _, sortPos_lt_cntLt_succ hx⟩
  · rintro ⟨h1, h2⟩
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have := sortPos_lt_cntLt_succ (kf := kf) hx
      have := sr2lb_cntLt_mono kf n (show kf x + 1 ≤ o by omega)
      omega
    · have h3 : cntLt kf (kf x) n ≤ sortPos kf n x := Nat.le_add_right _ _
      have := sr2lb_cntLt_mono kf n (show o + 1 ≤ kf x by omega)
      omega

/-- The item at place `cntLt o + q` of the segment of key `o`. -/
noncomputable def sr2lbSeg (kf : ℕ → ℕ) (n o q : ℕ) : ℕ :=
  if h : cntLt kf o n + q < n then Classical.choose (exists_sortPos_eq kf h) else 0

lemma sr2lbSeg_spec (kf : ℕ → ℕ) {n o q : ℕ} (hq : q < cntLt kf (o + 1) n - cntLt kf o n) :
    sr2lbSeg kf n o q < n ∧ sortPos kf n (sr2lbSeg kf n o q) = cntLt kf o n + q ∧
      kf (sr2lbSeg kf n o q) = o := by
  have hle : cntLt kf (o + 1) n ≤ n := cntLt_le (kf := kf) _ _
  have h : cntLt kf o n + q < n := by omega
  have hs := Classical.choose_spec (exists_sortPos_eq kf h)
  have e : sr2lbSeg kf n o q = Classical.choose (exists_sortPos_eq kf h) := by
    simp [sr2lbSeg, h]
  rw [e]
  refine ⟨hs.1, hs.2, ?_⟩
  rw [sr2lb_key_iff kf hs.1 o, hs.2]
  omega

lemma sr2lbSeg_inj (kf : ℕ → ℕ) {n o q q' : ℕ} (hq : q < cntLt kf (o + 1) n - cntLt kf o n)
    (hq' : q' < cntLt kf (o + 1) n - cntLt kf o n) (h : sr2lbSeg kf n o q = sr2lbSeg kf n o q') :
    q = q' := by
  have a := (sr2lbSeg_spec kf hq).2.1
  have b := (sr2lbSeg_spec kf hq').2.1
  rw [h] at a
  omega

lemma sr2lbSeg_surj (kf : ℕ → ℕ) {n x o : ℕ} (hx : x < n) (hk : kf x = o) :
    ∃ q < cntLt kf (o + 1) n - cntLt kf o n, sr2lbSeg kf n o q = x := by
  have hr := (sr2lb_key_iff kf hx o).mp hk
  refine ⟨sortPos kf n x - cntLt kf o n, by omega, ?_⟩
  have hq : sortPos kf n x - cntLt kf o n < cntLt kf (o + 1) n - cntLt kf o n := by omega
  have hs := sr2lbSeg_spec kf hq
  exact eq_of_sortPos_eq hs.1 hx (by rw [hs.2.1]; omega)

/-- Sum of the segment lengths of keys `< m` is the number of items with key `< m`. -/
lemma sr2lbSeg_len_sum (kf : ℕ → ℕ) (n m : ℕ) :
    ∑ o ∈ Finset.range m, (cntLt kf (o + 1) n - cntLt kf o n) = cntLt kf m n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have := sr2lb_cntLt_mono kf n (Nat.le_succ m)
    simp only [Nat.succ_eq_add_one] at *
    omega

/-! ## The own bucket -/

lemma sr2lb_bucket_eq {numR numI numJ w nP nR : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (p : ℕ → Fin nP) (hp : ∀ j : Fin numJ, p j.val = π j)
    (readBlock : Fin nR → Fin numR) (readI : Fin nR → Fin numI) (readD : Fin nR → ZMod (2 ^ w))
    (r : Fin nR) (a : Fin nP) :
    bucketCount (srInstSolSet inst readBlock readI readD) p r a =
        sr2stCnt inst π (readBlock r) (readI r) (readD r) a ∧
      bucketSum (srInstSolSet inst readBlock readI readD) p r a =
        sr2stSum inst π (readBlock r) (readI r) (readD r) a := by
  have himg : ((Finset.univ.filter fun j : Fin numJ =>
        inst.T (readI r) j - readD r ∈ inst.L (readBlock r) j).image Fin.val).filter
        (fun u => p u = a) =
      (Finset.univ.filter fun j : Fin numJ =>
        π j = a ∧ inst.T (readI r) j - readD r ∈ inst.L (readBlock r) j).image Fin.val := by
    ext u; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨j, hj, rfl⟩, hpu⟩; exact ⟨j, ⟨(hp j).symm.trans hpu, hj⟩, rfl⟩
    · rintro ⟨j, ⟨hpa, hj⟩, rfl⟩; exact ⟨⟨j, hj, rfl⟩, (hp j).trans hpa⟩
  unfold bucketCount bucketSum srInstSolSet sr2stCnt sr2stSum
  rw [himg, Finset.card_image_of_injective _ Fin.val_injective,
    Finset.sum_image (fun _ _ _ _ h => Fin.val_injective h)]
  exact ⟨rfl, rfl⟩

/-! ## Bounds -/

lemma sr2lb_own_le {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (v : Fin numR) (i : Fin numI) (e : ZMod (2 ^ w)) (a : Fin nP) :
    sr2stCnt inst π v i e a ≤ numJ ∧ sr2stSum inst π v i e a ≤ numJ * numJ := by
  unfold sr2stCnt sr2stSum
  have h1 : (Finset.univ.filter fun j : Fin numJ => π j = a ∧ inst.T i j - e ∈ inst.L v j).card
      ≤ numJ := (Finset.card_filter_le _ _).trans (by simp)
  refine ⟨h1, ?_⟩
  calc _ ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin numJ => π j = a ∧ inst.T i j - e ∈ inst.L v j),
        numJ := Finset.sum_le_sum fun j _ => j.isLt.le
    _ ≤ numJ * numJ := by rw [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ h1

lemma sr2lb_for_le {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (F : Sr2lcFrame numR numJ nP) (ξ : ℕ → ZMod (2 ^ w))
    (v : Fin numR) (i : Fin numI) (e : ZMod (2 ^ w)) (a : Fin nP) :
    (sr2lcFor inst π F ξ v i e a).card ≤ numR * numJ ∧
      ∑ q ∈ sr2lcFor inst π F ξ v i e a, q.2.1.val ≤ numR * numJ * numJ := by
  have hinj : Set.InjOn (fun q : Fin numR × Fin numJ × ZMod (2 ^ w) => (q.1, q.2.1))
      (sr2lcFor inst π F ξ v i e a : Set _) := by
    rintro ⟨v1, j1, l1⟩ h1 ⟨v2, j2, l2⟩ h2 heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    simp only [sr2lcFor, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at h1 h2
    have := h1.2.2.trans h2.2.2.symm
    have : l1 = l2 := by
      have h := add_left_cancel this
      have h' := congrArg (fun z => z + ξ (F.cls (v1, π j1)).val - ξ (F.cls (v, a)).val) h
      simpa using h'
    rw [this]
  have hc : (sr2lcFor inst π F ξ v i e a).card ≤ numR * numJ := by
    calc _ = ((sr2lcFor inst π F ξ v i e a).image fun q => (q.1, q.2.1)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin numR × Fin numJ)).card := Finset.card_le_univ _
      _ = numR * numJ := by simp
  refine ⟨hc, ?_⟩
  calc _ ≤ ∑ _q ∈ sr2lcFor inst π F ξ v i e a, numJ := Finset.sum_le_sum fun q _ => q.2.1.isLt.le
    _ ≤ numR * numJ * numJ := by rw [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hc

/-- Left entries of one outer bin's product: at most `numR` records, name sum at most
`numR · numJ`. -/
lemma sr2lb_leftEntry_le {numR numI numJ w nP : ℕ} {menu : List (List IncFactor × ℕ)}
    {inst : SrListInst numR numI numJ w} {π : Fin numJ → Fin nP} {F : Sr2lcFrame numR numJ nP}
    (hF : Sr2lcFrameOK menu inst π F) (h : 0 < F.dims.ACU ^ F.t) (o : ℕ)
    (phase : Fin numR × Fin nP → ZMod (2 ^ w)) (nCU ac : ℕ)
    (bin : Fin (F.dims.ACU ^ F.t)) (mid : Fin F.nMid) (e₁ : ℕ) :
    (srCyclicLeftEntry (sr2lcRestr inst π F o) π (sr2lcInner F h) F.row phase F.mid nCU ac bin
        mid e₁).1 ≤ numR ∧
      (srCyclicLeftEntry (sr2lcRestr inst π F o) π (sr2lcInner F h) F.row phase F.mid nCU ac bin
        mid e₁).2 ≤ numR * numJ := by
  classical
  set S := Finset.univ.filter (fun bj : Fin numR × Fin numJ =>
      ((sr2lcRestr inst π F o).L bj.1 bj.2).Nonempty ∧
      sr2lcInner F h (bj.1, π bj.2) = bin ∧
      (F.row (bj.1, π bj.2)).val / nCU = ac ∧ F.mid bj.1 bj.2 = mid) with hS
  -- all donors of `S` share one name
  have hone : ∀ x ∈ S, ∀ y ∈ S, x.2 = y.2 := by
    intro x hx y hy
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and, sr2lcr_restr_ne] at hx hy
    refine hF.func x.1 y.1 x.2 y.2 hx.1.1 hy.1.1 (hx.1.2.trans hy.1.2.symm) (hx.2.2.2.trans hy.2.2.2.symm)
  have hcard : S.card ≤ numR := by
    rcases S.eq_empty_or_nonempty with he | ⟨x0, hx0⟩
    · rw [he]; simp
    · have hsub : S ⊆ (Finset.univ : Finset (Fin numR)).image fun v => (v, x0.2) := by
        intro y hy
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨y.1, Prod.ext rfl (hone x0 hx0 y hy)⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  have hinner : ∀ bj : Fin numR × Fin numJ,
      (((sr2lcRestr inst π F o).L bj.1 bj.2).filter
        (fun l => (-l + phase (bj.1, π bj.2)).val = e₁)).card ≤ 1 := by
    intro bj
    refine Finset.card_le_one.mpr fun l1 h1 l2 h2 => ?_
    simp only [Finset.mem_filter] at h1 h2
    have : -l1 + phase (bj.1, π bj.2) = -l2 + phase (bj.1, π bj.2) :=
      ZMod.val_injective _ (h1.2.trans h2.2.symm)
    simpa using this
  unfold srCyclicLeftEntry
  rw [← hS, Prod.fst_sum, Prod.snd_sum]
  constructor
  · calc ∑ bj ∈ S, (∑ _l ∈ ((sr2lcRestr inst π F o).L bj.1 bj.2).filter
            (fun l => (-l + phase (bj.1, π bj.2)).val = e₁), ((1 : ℤ), (bj.2.val : ℤ))).1
        ≤ ∑ _bj ∈ S, (1 : ℤ) := by
          refine Finset.sum_le_sum fun bj _ => ?_
          rw [Prod.fst_sum]; simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast hinner bj
      _ ≤ numR := by simp only [Finset.sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast hcard
  · calc ∑ bj ∈ S, (∑ _l ∈ ((sr2lcRestr inst π F o).L bj.1 bj.2).filter
            (fun l => (-l + phase (bj.1, π bj.2)).val = e₁), ((1 : ℤ), (bj.2.val : ℤ))).2
        ≤ ∑ _bj ∈ S, (numJ : ℤ) := by
          refine Finset.sum_le_sum fun bj _ => ?_
          rw [Prod.snd_sum]; simp only [Finset.sum_const, nsmul_eq_mul]
          have h1 : ((((sr2lcRestr inst π F o).L bj.1 bj.2).filter
              (fun l => (-l + phase (bj.1, π bj.2)).val = e₁)).card : ℤ) ≤ 1 := by
            exact_mod_cast hinner bj
          have h2 : (bj.2.val : ℤ) ≤ numJ := by exact_mod_cast bj.2.isLt.le
          have h3 : (0 : ℤ) ≤ bj.2.val := by positivity
          nlinarith
      _ ≤ (numR * numJ : ℕ) := by
          simp only [Finset.sum_const, nsmul_eq_mul]; push_cast
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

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
# Shared-rows 2.8532298: phase greedy, the math (`ModSr2LayCoreRamPhaseMath`)

The phase greedy of `sr2lcmC_phase` runs the linear phase selector `greedyPhase`
(`ModSrCoreMath`) on one `PhaseEdge` per frame edge:
* vertices are the phase classes (`V = F.nCls`, `Q = 2^w`), `a` = receiver class, `b` = donor
  class (`a ≠ b` by `cls_ne`);
* the cost at difference `d = ξ_a − ξ_b` is `wt x · Σ_{j₀ ≤ w} 2^{j₀} inc_{x,j₀}(d)`, with class
  weight `wt x = wκ (cls[etup x])` (`0` outside the class table).

`sr2lcp_good`: if `Q · phaseObj ≤ phaseTableSum` (the bound `greedyPhase_bound`) and the class
weights satisfy `wκ · Cand_κ ≤ Dmax ≤ 2 wκ Cand_κ`, the phases are `Sr2lcPhaseGood` at
`2 · #classes · (w + 1)` tests.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

variable {numR numI numJ w nP : ℕ}

/-- Incidence of one edge at order `2^{j₀}` and phase difference `δ = ξ_P − ξ_D`. -/
def sr2lcpIncAt (inst : SrListInst numR numI numJ w) (rd : Sr2lcRd numI w)
    (x : Sr2lcEdge numR numJ nP) (j₀ : ℕ) (hj : j₀ ≤ w) (δ : ZMod (2 ^ w)) : ℕ :=
  ∑ p ∈ Finset.Ico (rd.eOff x.2.2.1.val) (rd.eOff (x.2.2.1.val + 1)),
    ((inst.L x.1 x.2.1).filter fun l =>
      reduceMod hj (rd.eD p + (l + δ)) = reduceMod hj (inst.T (rd.eI p) x.2.1)).card

/-- The test-weighted incidence of one edge: `Σ_{j₀ ≤ w} 2^{j₀} inc_{j₀}(δ)`. -/
def sr2lcpCost (inst : SrListInst numR numI numJ w) (rd : Sr2lcRd numI w)
    (x : Sr2lcEdge numR numJ nP) (δ : ZMod (2 ^ w)) : ℕ :=
  ∑ j : Fin (w + 1), 2 ^ j.val * sr2lcpIncAt inst rd x j.val (Nat.lt_succ_iff.mp j.isLt) δ

/-- Candidate count of one edge. -/
def sr2lcpCandE (inst : SrListInst numR numI numJ w) (rd : Sr2lcRd numI w)
    (x : Sr2lcEdge numR numJ nP) : ℕ :=
  (rd.eOff (x.2.2.1.val + 1) - rd.eOff x.2.2.1.val) * (inst.L x.1 x.2.1).card

/-- Edge weight from class weights. -/
def sr2lcpWt (etup : Sr2lcEdge numR numJ nP → ℕ) (cls : List (ℕ × List ℕ))
    (wκ : ℕ × List ℕ → ℕ) (x : Sr2lcEdge numR numJ nP) : ℕ :=
  ((cls[etup x]?).map wκ).getD 0

/-- Class candidate mass. -/
def sr2lcpCandK (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (F : Sr2lcFrame numR numJ nP) (rd : Sr2lcRd numI w) (etup : Sr2lcEdge numR numJ nP → ℕ)
    (cls : List (ℕ × List ℕ)) (κ : ℕ × List ℕ) : ℕ :=
  ∑ τ ∈ sr2lcClsIdx cls κ, sr2lcCand inst π F rd etup τ

/-- The phase edges. -/
def sr2lcpEdges {menu : List (List IncFactor × ℕ)} {inst : SrListInst numR numI numJ w}
    {π : Fin numJ → Fin nP} {F : Sr2lcFrame numR numJ nP} (hF : Sr2lcFrameOK menu inst π F)
    (rd : Sr2lcRd numI w) (wt : Sr2lcEdge numR numJ nP → ℕ) (lst : List (Sr2lcEdge numR numJ nP))
    (hsub : ∀ x ∈ lst, x ∈ sr2lcEdges inst π F) (e : Fin lst.length) :
    PhaseEdge F.nCls (2 ^ w) where
  a := F.cls (lst[e].2.2.1, lst[e].2.2.2)
  b := F.cls (lst[e].1, π lst[e].2.1)
  hne := by
    have hm := (Finset.mem_filter.mp (hsub _ (List.getElem_mem e.isLt))).2
    exact fun h => hF.cls_ne _ _ _ _ hm.1 hm.2.1 hm.2.2.1 hm.2.2.2 h.symm
  cost := fun d => wt lst[e] * sr2lcpCost inst rd lst[e] ((d.val : ℕ) : ZMod (2 ^ w))

/-! ## Elementary lemmas -/

theorem sr2lcp_fin_sub_cast {Q : ℕ} [NeZero Q] (x y : Fin Q) :
    (((x - y : Fin Q).val : ℕ) : ZMod Q) = (x.val : ZMod Q) - (y.val : ZMod Q) := by
  rw [Fin.sub_def]
  simp only
  rw [ZMod.natCast_mod]
  push_cast [Nat.cast_sub y.isLt.le]
  simp; ring

theorem sr2lcp_castFin_bij (w : ℕ) :
    Function.Bijective (fun d : Fin (2 ^ w) => ((d.val : ℕ) : ZMod (2 ^ w))) := by
  have : NeZero (2 ^ w) := ⟨by positivity⟩
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun d₁ d₂ h => ?_, by simp [ZMod.card]⟩
  have := congrArg ZMod.val h
  simp only [ZMod.val_natCast, Nat.mod_eq_of_lt d₁.isLt, Nat.mod_eq_of_lt d₂.isLt] at this
  exact Fin.ext this

/-- Number of phase differences with a given residue, times `2^{j₀}`. -/
theorem sr2lcp_fiber_nat {j₀ : ℕ} (hj : j₀ ≤ w) (c : ZMod (2 ^ w)) (t : ZMod (2 ^ j₀)) :
    2 ^ j₀ * (#{d : Fin (2 ^ w) | reduceMod hj (c + ((d.val : ℕ) : ZMod (2 ^ w))) = t}) =
      2 ^ w := by
  have hb := sr2lcp_castFin_bij w
  have hcard : #{d : Fin (2 ^ w) | reduceMod hj (c + ((d.val : ℕ) : ZMod (2 ^ w))) = t} =
      #{s : ZMod (2 ^ w) | reduceMod hj (s + c) = t} := by
    rw [Finset.card_filter, Finset.card_filter]
    exact Fintype.sum_bijective _ hb _ _ fun d => by rw [add_comm]
  have hr := sr2lcPh_fiber hj c t
  rw [hcard]
  have h2 : (0 : ℝ) < 2 ^ j₀ := by positivity
  have : ((2 ^ j₀ * #{s : ZMod (2 ^ w) | reduceMod hj (s + c) = t} : ℕ) : ℝ) = ((2 ^ w : ℕ) : ℝ) := by
    push_cast; rw [hr]; field_simp
  exact_mod_cast this

/-- Sum of an edge incidence over all differences. -/
theorem sr2lcp_sum_inc (inst : SrListInst numR numI numJ w) (rd : Sr2lcRd numI w)
    (x : Sr2lcEdge numR numJ nP) (j₀ : ℕ) (hj : j₀ ≤ w) :
    2 ^ j₀ * ∑ d : Fin (2 ^ w), sr2lcpIncAt inst rd x j₀ hj ((d.val : ℕ) : ZMod (2 ^ w)) =
      2 ^ w * sr2lcpCandE inst rd x := by
  unfold sr2lcpIncAt sr2lcpCandE
  rw [Finset.sum_comm, Finset.mul_sum, ← Nat.card_Ico, Finset.card_eq_sum_ones, Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Finset.card_filter]
  rw [Finset.sum_comm, Finset.mul_sum, one_mul, Finset.card_eq_sum_ones, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_one, ← Finset.card_filter]
  have := sr2lcp_fiber_nat hj (rd.eD p + l) (reduceMod hj (inst.T (rd.eI p) x.2.1))
  refine Eq.trans ?_ this
  congr 2
  ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and, add_assoc]

theorem sr2lcp_inc_le (inst : SrListInst numR numI numJ w) (rd : Sr2lcRd numI w)
    (x : Sr2lcEdge numR numJ nP) (j₀ : ℕ) (hj : j₀ ≤ w) (δ : ZMod (2 ^ w)) :
    sr2lcpIncAt inst rd x j₀ hj δ ≤ sr2lcpCandE inst rd x := by
  unfold sr2lcpIncAt sr2lcpCandE
  rw [← Nat.card_Ico, ← smul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun p _ => Finset.card_filter_le _ _

theorem sr2lcp_inc_le_cost (inst : SrListInst numR numI numJ w) (rd : Sr2lcRd numI w)
    (x : Sr2lcEdge numR numJ nP) (j₀ : ℕ) (hj : j₀ ≤ w) (δ : ZMod (2 ^ w)) :
    2 ^ j₀ * sr2lcpIncAt inst rd x j₀ hj δ ≤ sr2lcpCost inst rd x δ := by
  unfold sr2lcpCost
  exact Finset.single_le_sum (f := fun j : Fin (w + 1) =>
    2 ^ j.val * sr2lcpIncAt inst rd x j.val (Nat.lt_succ_iff.mp j.isLt) δ)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨j₀, Nat.lt_succ_of_le hj⟩)

/-- Regrouping per class: a sum over the class's tuple indices of the per-tuple edge sums is the
sum over the class's edges. -/
theorem sr2lcp_cls_sum {inst : SrListInst numR numI numJ w} {π : Fin numJ → Fin nP}
    {F : Sr2lcFrame numR numJ nP} (etup : Sr2lcEdge numR numJ nP → ℕ) (cls : List (ℕ × List ℕ))
    (κ : ℕ × List ℕ) (f : Sr2lcEdge numR numJ nP → ℕ) :
    ∑ τ ∈ sr2lcClsIdx cls κ, ∑ x ∈ (sr2lcEdges inst π F).filter (fun x => etup x = τ), f x =
      ∑ x ∈ (sr2lcEdges inst π F).filter (fun x => cls[etup x]? = some κ), f x := by
  rw [← Finset.sum_fiberwise_of_maps_to
    (s := (sr2lcEdges inst π F).filter (fun x => cls[etup x]? = some κ))
    (t := sr2lcClsIdx cls κ) (g := etup) ?_ f]
  · refine Finset.sum_congr rfl fun τ hτ => ?_
    have hτ' := (Finset.mem_filter.mp hτ).2
    congr 1
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by rw [h2]; exact hτ'⟩, h2⟩
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
  · intro x hx
    have h := (Finset.mem_filter.mp hx).2
    have hlt : etup x < cls.length := by
      by_contra hc; rw [List.getElem?_eq_none (by omega)] at h; exact absurd h (by simp)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, h⟩

/-! ## The main reduction -/

theorem sr2lcp_good {menu : List (List IncFactor × ℕ)} {inst : SrListInst numR numI numJ w}
    {π : Fin numJ → Fin nP} {F : Sr2lcFrame numR numJ nP} (hF : Sr2lcFrameOK menu inst π F)
    (rd : Sr2lcRd numI w) (etup : Sr2lcEdge numR numJ nP → ℕ) (cls : List (ℕ × List ℕ))
    (lst : List (Sr2lcEdge numR numJ nP)) (hnd : lst.Nodup)
    (hset : lst.toFinset = sr2lcEdges inst π F)
    (wκ : ℕ × List ℕ → ℕ) (Dmax : ℕ)
    (hwt : ∀ κ ∈ cls, wκ κ * sr2lcpCandK inst π F rd etup cls κ ≤ Dmax ∧
      (0 < sr2lcpCandK inst π F rd etup cls κ →
        0 < wκ κ ∧ Dmax ≤ 2 * (wκ κ * sr2lcpCandK inst π F rd etup cls κ)))
    (hsub : ∀ x ∈ lst, x ∈ sr2lcEdges inst π F)
    (g : Fin F.nCls → Fin (2 ^ w))
    (hg : haveI : NeZero (2 ^ w) := ⟨by positivity⟩
      2 ^ w * phaseObj (sr2lcpEdges hF rd (sr2lcpWt etup cls wκ) lst hsub) g ≤
        phaseTableSum (sr2lcpEdges hF rd (sr2lcpWt etup cls wκ) lst hsub)) :
    Sr2lcPhaseGood inst π F rd etup cls (sr2lcExt fun c => (((g c).val : ℕ) : ZMod (2 ^ w)))
      (2 * cls.dedup.length * (w + 1)) := by
  haveI : NeZero (2 ^ w) := ⟨by positivity⟩
  set ξ : ℕ → ZMod (2 ^ w) := sr2lcExt fun c => (((g c).val : ℕ) : ZMod (2 ^ w)) with hξ
  set wt := sr2lcpWt etup cls wκ with hwtdef
  set E := sr2lcEdges inst π F with hE
  set edges := sr2lcpEdges hF rd wt lst hsub
  -- the difference of an edge
  let δ : Sr2lcEdge numR numJ nP → ZMod (2 ^ w) := fun x =>
    ξ (F.cls (x.2.2.1, x.2.2.2)).val - ξ (F.cls (x.1, π x.2.1)).val
  have hlist : ∀ f : Sr2lcEdge numR numJ nP → ℕ, ∑ e : Fin lst.length, f lst[e] = ∑ x ∈ E, f x := by
    intro f; refine (Fin.sum_univ_fun_getElem lst f).trans ?_; rw [← hset, List.sum_toFinset _ hnd]
  -- objective
  have hobj : phaseObj edges g = ∑ x ∈ E, wt x * sr2lcpCost inst rd x (δ x) := by
    unfold phaseObj
    rw [← hlist (fun x => wt x * sr2lcpCost inst rd x (δ x))]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [edges, sr2lcpEdges, δ, hξ, sr2lcPh_ext_cls]
    rw [sr2lcp_fin_sub_cast]
  -- table sum
  have htab : phaseTableSum edges = 2 ^ w * ((w + 1) * ∑ x ∈ E, wt x * sr2lcpCandE inst rd x) := by
    unfold phaseTableSum
    rw [Finset.mul_sum, Finset.mul_sum,
      ← hlist (fun x => 2 ^ w * ((w + 1) * (wt x * sr2lcpCandE inst rd x)))]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [edges, sr2lcpEdges, sr2lcpCost, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ j : Fin (w + 1), ∑ d : Fin (2 ^ w), wt lst[e] * (2 ^ j.val * sr2lcpIncAt inst rd lst[e]
        j.val (Nat.lt_succ_iff.mp j.isLt) ((d.val : ℕ) : ZMod (2 ^ w))) =
        wt lst[e] * (2 ^ w * sr2lcpCandE inst rd lst[e]) := by
      intro j; rw [← Finset.mul_sum, ← Finset.mul_sum, sr2lcp_sum_inc]
    rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    ring
  -- per-class regrouping
  have hgroup : ∀ f : Sr2lcEdge numR numJ nP → ℕ,
      ∑ x ∈ E, wt x * f x =
        ∑ κ ∈ cls.toFinset, wκ κ * ∑ x ∈ E.filter (fun x => cls[etup x]? = some κ), f x := by
    intro f
    have h1 : ∀ x ∈ E, wt x * f x =
        ∑ κ ∈ cls.toFinset, if cls[etup x]? = some κ then wκ κ * f x else 0 := by
      intro x _
      rcases hc : cls[etup x]? with _ | κ0
      · simp [wt, sr2lcpWt, hc]
      · have hmem : κ0 ∈ cls.toFinset := by
          rw [List.mem_toFinset]; exact List.mem_of_getElem? hc
        rw [Finset.sum_eq_single κ0 (fun b _ hb => by simp [Ne.symm hb])
          (fun h => absurd hmem h)]
        simp [wt, sr2lcpWt, hc]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [Finset.mul_sum, Finset.sum_filter]
  have hcandK : ∀ κ, sr2lcpCandK inst π F rd etup cls κ =
      ∑ x ∈ E.filter (fun x => cls[etup x]? = some κ), sr2lcpCandE inst rd x := by
    intro κ; unfold sr2lcpCandK sr2lcCand; exact sr2lcp_cls_sum etup cls κ _
  -- bound on the objective
  have hΦ : phaseObj edges g ≤ (w + 1) * (cls.dedup.length * Dmax) := by
    have h1 : 2 ^ w * phaseObj edges g ≤ 2 ^ w * ((w + 1) * ∑ x ∈ E, wt x * sr2lcpCandE inst rd x) :=
      htab ▸ hg
    have h2 := Nat.le_of_mul_le_mul_left h1 (by positivity)
    refine h2.trans (Nat.mul_le_mul_left _ ?_)
    rw [hgroup, ← List.card_toFinset]
    calc ∑ κ ∈ cls.toFinset, wκ κ * ∑ x ∈ E.filter (fun x => cls[etup x]? = some κ),
          sr2lcpCandE inst rd x
        ≤ ∑ _κ ∈ cls.toFinset, Dmax := Finset.sum_le_sum fun κ hκ => by
          rw [← hcandK]; exact (hwt κ (List.mem_toFinset.mp hκ)).1
      _ = _ := by rw [Finset.sum_const, smul_eq_mul]
  intro κ hκ j₀ hj
  set A := ∑ x ∈ E.filter (fun x => cls[etup x]? = some κ), sr2lcpIncAt inst rd x j₀ hj (δ x)
  have hInc : ∑ τ ∈ sr2lcClsIdx cls κ, sr2lcInc inst π F rd ξ etup τ j₀ hj = A := by
    refine Eq.trans ?_ (sr2lcp_cls_sum (inst := inst) (π := π) (F := F) etup cls κ
      (fun x => sr2lcpIncAt inst rd x j₀ hj (δ x)))
    unfold sr2lcInc
    refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun x _ => ?_
    unfold sr2lcpIncAt
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    refine Finset.filter_congr fun l _ => ?_
    have : rd.eD p + (l + δ x) = rd.eD p + (l - ξ (F.cls (x.1, π x.2.1)).val +
        ξ (F.cls (x.2.2.1, x.2.2.2)).val) := by simp only [δ]; ring
    rw [this]
  rw [hInc]
  have hcandR : ∑ τ ∈ sr2lcClsIdx cls κ, (sr2lcCand inst π F rd etup τ : ℝ) =
      (sr2lcpCandK inst π F rd etup cls κ : ℝ) := by
    unfold sr2lcpCandK; push_cast; rfl
  rw [hcandR]
  -- lower bound
  have hlow : wκ κ * (2 ^ j₀ * A) ≤ phaseObj edges g := by
    rw [hobj, Finset.mul_sum, Finset.mul_sum]
    calc ∑ x ∈ E.filter (fun x => cls[etup x]? = some κ),
          wκ κ * (2 ^ j₀ * sr2lcpIncAt inst rd x j₀ hj (δ x))
        ≤ ∑ x ∈ E.filter (fun x => cls[etup x]? = some κ), wt x * sr2lcpCost inst rd x (δ x) :=
          Finset.sum_le_sum fun x hx => by
            have hc := (Finset.mem_filter.mp hx).2
            have : wt x = wκ κ := by simp [wt, sr2lcpWt, hc]
            rw [this]; exact Nat.mul_le_mul_left _ (sr2lcp_inc_le_cost inst rd x j₀ hj _)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => Nat.zero_le _)
  have hAle : A ≤ sr2lcpCandK inst π F rd etup cls κ := by
    rw [hcandK]; exact Finset.sum_le_sum fun x _ => sr2lcp_inc_le inst rd x j₀ hj _
  rcases Nat.eq_zero_or_pos (sr2lcpCandK inst π F rd etup cls κ) with h0 | hpos
  · have : A = 0 := by omega
    rw [this, h0]; simp
  · obtain ⟨hwpos, hD⟩ := (hwt κ hκ).2 hpos
    have hnat : 2 ^ j₀ * A ≤ 2 * cls.dedup.length * (w + 1) * sr2lcpCandK inst π F rd etup cls κ := by
      have h3 : wκ κ * (2 ^ j₀ * A) ≤
          wκ κ * (2 * cls.dedup.length * (w + 1) * sr2lcpCandK inst π F rd etup cls κ) := by
        calc wκ κ * (2 ^ j₀ * A) ≤ (w + 1) * (cls.dedup.length * Dmax) := hlow.trans hΦ
          _ ≤ (w + 1) * (cls.dedup.length *
                (2 * (wκ κ * sr2lcpCandK inst π F rd etup cls κ))) := by gcongr
          _ = _ := by ring
      exact Nat.le_of_mul_le_mul_left h3 hwpos
    have : ((2 ^ j₀ * A : ℕ) : ℝ) ≤
        ((2 * cls.dedup.length * (w + 1) * sr2lcpCandK inst π F rd etup cls κ : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at this ⊢
    linarith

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
# Shared-rows 2.8532298: phase greedy, inner cost loops (`ModSr2LayCoreRamPhaseInner`)

The innermost loop of the phase greedy: for every value `s < Q` of the current class,
`BUF[s] += pw · H[HBb + RED[REDb + (K + sg·s)]]`, where `RED` holds residues modulo `2^{j₀}` and
`H` is a folded histogram block.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## Integer-valued expression helpers -/

theorem sr2lcp_gvAdd {lim : Limits} {σ : State} {e1 e2 : Expr} {a b : ℤ}
    (h1 : SrGives lim σ e1 a) (h2 : SrGives lim σ e2 b) (hb : |a + b| ≤ lim.word) :
    SrGives lim σ (e1 +' e2) (a + b) :=
  ⟨⟨h1.1, h2.1, by simpa [Op.eval, h1.2, h2.2] using hb⟩, by simp [Expr.val, Op.eval, h1.2, h2.2]⟩

theorem sr2lcp_gvSub {lim : Limits} {σ : State} {e1 e2 : Expr} {a b : ℤ}
    (h1 : SrGives lim σ e1 a) (h2 : SrGives lim σ e2 b) (hb : |a - b| ≤ lim.word) :
    SrGives lim σ (e1 -' e2) (a - b) :=
  ⟨⟨h1.1, h2.1, by simpa [Op.eval, h1.2, h2.2] using hb⟩, by simp [Expr.val, Op.eval, h1.2, h2.2]⟩

theorem sr2lcp_gvMul {lim : Limits} {σ : State} {e1 e2 : Expr} {a b : ℤ}
    (h1 : SrGives lim σ e1 a) (h2 : SrGives lim σ e2 b) (hb : |a * b| ≤ lim.word) :
    SrGives lim σ (e1 *' e2) (a * b) :=
  ⟨⟨h1.1, h2.1, by simpa [Op.eval, h1.2, h2.2] using hb⟩, by simp [Expr.val, Op.eval, h1.2, h2.2]⟩

theorem sr2lcp_gvEq {lim : Limits} {σ : State} {e : Expr} {a b : ℤ}
    (h : SrGives lim σ e a) (hab : a = b) : SrGives lim σ e b := hab ▸ h


/-! ## The value loop -/

/-- `for s < Q: BUF[s] += pw · H[HBb + RED[REDb + K + sg·s]]`.
Registers: `0 BUF, 1 Q, 13 K, 14 sg, 15 pw, 17 HBb, 18 REDb, 19 s`. -/
def sr2lcpSLoop : Stmt :=
  Stmt.for 19 (v 1)
    (.store (v 0 +' v 19)
      (M (v 0 +' v 19) +' v 15 *' M (v 17 +' M (v 18 +' (v 13 +' v 14 *' v 19)))))

/-- The residue index of value `s`. -/
def sr2lcpIdx (K sg : ℤ) (s : ℕ) : ℕ := (K + sg * s).toNat

theorem sr2lcpSLoop_ends {lim : Limits} {P : Program} {d : ℕ} {loc μ : ℕ → ℤ}
    {BUF Q pw HBb REDb m : ℕ} {K sg : ℤ} (hv : ℕ → ℕ) (b0 : ℕ → ℕ)
    (h0 : loc 0 = BUF) (h1 : loc 1 = Q) (h13 : loc 13 = K) (h14 : loc 14 = sg)
    (h15 : loc 15 = pw) (h17 : loc 17 = HBb) (h18 : loc 18 = REDb)
    (hsg : sg = 1 ∨ sg = -1) (hidx : ∀ s < Q, 0 ≤ K + sg * s ∧ K + sg * s < 3 * Q)
    (hm : 0 < m)
    (hred : ∀ n < 3 * Q, μ (REDb + n) = ((n % m : ℕ) : ℤ))
    (hhist : ∀ x < m, μ (HBb + x) = (hv x : ℤ))
    (hbuf : ∀ s < Q, μ (BUF + s) = (b0 s : ℤ))
    (hdR : BUF + Q ≤ REDb ∨ REDb + 3 * Q ≤ BUF) (hdH : BUF + Q ≤ HBb ∨ HBb + m ≤ BUF)
    (hspB : BUF + Q ≤ lim.space) (hspR : REDb + 3 * Q ≤ lim.space) (hspH : HBb + m ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hQw : (3 * Q : ℤ) ≤ lim.word)
    (hword : ∀ s < Q, ((b0 s + pw * hv (sr2lcpIdx K sg s % m) : ℕ) : ℤ) ≤ lim.word) :
    Ends lim P d sr2lcpSLoop ⟨loc, μ⟩ (30 * Q + 10) fun σ =>
      σ.loc = Function.update loc 19 Q ∧
      (∀ s < Q, σ.mem (BUF + s) = ((b0 s + pw * hv (sr2lcpIdx K sg s % m) : ℕ) : ℤ)) ∧
      ∀ a, (a < BUF ∨ BUF + Q ≤ a) → σ.mem a = μ a := by
  unfold sr2lcpSLoop
  let I (j : ℕ) (μ' : ℕ → ℤ) : Prop :=
    (∀ s < j, μ' (BUF + s) = ((b0 s + pw * hv (sr2lcpIdx K sg s % m) : ℕ) : ℤ)) ∧
    (∀ s, j ≤ s → s < Q → μ' (BUF + s) = (b0 s : ℤ)) ∧
    ∀ a, (a < BUF ∨ BUF + Q ≤ a) → μ' a = μ a
  refine Ends.forMem I Q 22 ⟨fun s hs => by omega, fun s _ hs => hbuf s hs, fun _ _ => rfl⟩
    ?_ ?_ ?_ (by omega) (by light_time)
  · intro j μ' hj ⟨hdone, hrest, hout⟩
    set lj := Function.update loc 19 (j : ℤ) with hlj
    have g0 : SrGives lim ⟨lj, μ'⟩ (v 0) (BUF : ℤ) := sr_gv_var (by simp [hlj, h0])
    have g19 : SrGives lim ⟨lj, μ'⟩ (v 19) (j : ℤ) := sr_gv_var (by simp [hlj])
    have gA : SrGives lim ⟨lj, μ'⟩ (v 0 +' v 19) ((BUF + j : ℕ) : ℤ) :=
      sr_gv_addN g0 g19 (by omega)
    obtain ⟨hi0, hi1⟩ := hidx j hj
    set n := sr2lcpIdx K sg j with hn
    have hnK : K + sg * j = (n : ℤ) := by simp only [hn, sr2lcpIdx]; omega
    have hn3 : n < 3 * Q := by omega
    have gsj : SrGives lim ⟨lj, μ'⟩ (v 14 *' v 19) (sg * j) :=
      sr2lcp_gvMul (sr_gv_var (by simp [hlj, h14])) g19 (by
        rcases hsg with rfl | rfl <;> simp [abs_le] <;> omega)
    have gn : SrGives lim ⟨lj, μ'⟩ (v 13 +' v 14 *' v 19) (K + sg * j) :=
      sr2lcp_gvAdd (sr_gv_var (by simp [hlj, h13])) gsj (by rw [abs_le]; omega)
    have gRa : SrGives lim ⟨lj, μ'⟩ (v 18 +' (v 13 +' v 14 *' v 19)) ((REDb + n : ℕ) : ℤ) :=
      sr2lcp_gvEq (sr2lcp_gvAdd (sr_gv_var (w := (REDb : ℤ)) (by simp [hlj, h18])) gn (by
        rw [abs_le]; constructor <;> omega)) (by push_cast; omega)
    have hm1 : n % m < m := Nat.mod_lt _ hm
    have gR : SrGives lim ⟨lj, μ'⟩ (M (v 18 +' (v 13 +' v 14 *' v 19))) ((n % m : ℕ) : ℤ) :=
      sr_gv_load gRa (by omega) (by show μ' _ = _; rw [hout _ (by omega)]; exact hred n hn3)
    have gHa : SrGives lim ⟨lj, μ'⟩ (v 17 +' M (v 18 +' (v 13 +' v 14 *' v 19)))
        ((HBb + n % m : ℕ) : ℤ) :=
      sr_gv_addN (sr_gv_var (by simp [hlj, h17])) gR (by omega)
    have gH : SrGives lim ⟨lj, μ'⟩ (M (v 17 +' M (v 18 +' (v 13 +' v 14 *' v 19))))
        ((hv (n % m) : ℕ) : ℤ) :=
      sr_gv_load gHa (by omega) (by show μ' _ = _; rw [hout _ (by omega)]; exact hhist _ hm1)
    have hwj := hword j hj
    rw [← hn] at hwj
    have gP : SrGives lim ⟨lj, μ'⟩ (v 15 *' M (v 17 +' M (v 18 +' (v 13 +' v 14 *' v 19))))
        ((pw * hv (n % m) : ℕ) : ℤ) :=
      sr_gv_mulN (sr_gv_var (by simp [hlj, h15])) gH (by push_cast at hwj ⊢; omega)
    have gB : SrGives lim ⟨lj, μ'⟩ (M (v 0 +' v 19)) ((b0 j : ℕ) : ℤ) :=
      sr_gv_load gA (by omega) (hrest j le_rfl hj)
    have gE := sr_gv_addN gB gP hwj
    refine sr_store (BUF + j) _ ?_ ⟨gA, gE, by omega⟩ (by light_time)
    refine ⟨rfl, fun s hs => ?_, fun s hs hsQ => ?_, fun a ha => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hs | rfl
      · dsimp only; rw [Function.update_of_ne (by omega)]; exact hdone s hs
      · simp [hn]
    · dsimp only; rw [Function.update_of_ne (by omega)]; exact hrest s (by omega) hsQ
    · dsimp only; rw [Function.update_of_ne (by omega)]; exact hout a ha
  · intro μ' ⟨hdone, _, hout⟩
    exact ⟨rfl, hdone, hout⟩
  · intro j μ' _ _
    exact ⟨trivial, by simp [h1]⟩

/-! ## The order loop -/

/-- `for j₀ ≤ w: HBb := HBr + j₀ Q; REDb := RED + 3 j₀ Q; value loop; pw := 2 pw`.
Registers: `0 BUF, 1 Q, 2 w, 3 RED, 7 HBr, 13 K, 14 sg, 15 pw, 16 j₀, 17 HBb, 18 REDb, 19 s`. -/
def sr2lcpJLoop : Stmt :=
  Stmt.for 16 (v 2 +' k 1)
    (.set 17 (v 7 +' v 16 *' v 1) ;; .set 18 (v 3 +' k 3 *' v 16 *' v 1) ;; sr2lcpSLoop ;;
      .set 15 (v 15 *' k 2))

/-- The total added by the order loop at value `s`. -/
def sr2lcpJSum (w wt : ℕ) (hv : ℕ → ℕ → ℕ) (K sg : ℤ) (s : ℕ) (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range n, wt * 2 ^ j * hv j (sr2lcpIdx K sg s % 2 ^ j)

theorem sr2lcpJLoop_ends {lim : Limits} {P : Program} {d : ℕ} {loc μ : ℕ → ℤ}
    {BUF w RED HBr wt : ℕ} {K sg : ℤ} (hv : ℕ → ℕ → ℕ) (b0 : ℕ → ℕ)
    (h0 : loc 0 = BUF) (h1 : loc 1 = ((2 ^ w : ℕ) : ℤ)) (h2 : loc 2 = w) (h3 : loc 3 = RED)
    (h7 : loc 7 = HBr) (h13 : loc 13 = K) (h14 : loc 14 = sg) (h15 : loc 15 = wt)
    (hsg : sg = 1 ∨ sg = -1)
    (hidx : ∀ s : ℕ, s < 2 ^ w → 0 ≤ K + sg * s ∧ K + sg * s < 3 * 2 ^ w)
    (hred : ∀ j ≤ w, ∀ n < 3 * 2 ^ w, μ (RED + 3 * j * 2 ^ w + n) = ((n % 2 ^ j : ℕ) : ℤ))
    (hhist : ∀ j ≤ w, ∀ x < 2 ^ j, μ (HBr + j * 2 ^ w + x) = (hv j x : ℤ))
    (hbuf : ∀ s < 2 ^ w, μ (BUF + s) = (b0 s : ℤ))
    (hdR : BUF + 2 ^ w ≤ RED ∨ RED + 3 * (w + 1) * 2 ^ w ≤ BUF)
    (hdH : BUF + 2 ^ w ≤ HBr ∨ HBr + (w + 1) * 2 ^ w ≤ BUF)
    (hspB : BUF + 2 ^ w ≤ lim.space) (hspR : RED + 3 * (w + 1) * 2 ^ w ≤ lim.space)
    (hspH : HBr + (w + 1) * 2 ^ w ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hQw : (3 * (w + 1) * 2 ^ w : ℤ) ≤ lim.word)
    (hpw : ((wt * 2 ^ (w + 1) : ℕ) : ℤ) ≤ lim.word)
    (hword : ∀ s < 2 ^ w, ((b0 s + sr2lcpJSum w wt hv K sg s (w + 1) : ℕ) : ℤ) ≤ lim.word) :
    Ends lim P d sr2lcpJLoop ⟨loc, μ⟩ ((w + 1) * (30 * 2 ^ w + 40) + 8) fun σ =>
      (∀ r, r ≠ 15 → r ≠ 16 → r ≠ 17 → r ≠ 18 → r ≠ 19 → σ.loc r = loc r) ∧
      (∀ s < 2 ^ w, σ.mem (BUF + s) = ((b0 s + sr2lcpJSum w wt hv K sg s (w + 1) : ℕ) : ℤ)) ∧
      ∀ a, (a < BUF ∨ BUF + 2 ^ w ≤ a) → σ.mem a = μ a := by
  unfold sr2lcpJLoop
  have hQ : 0 < 2 ^ w := by positivity
  have hJmono : ∀ s n, n ≤ w + 1 → sr2lcpJSum w wt hv K sg s n ≤ sr2lcpJSum w wt hv K sg s (w + 1) :=
    fun s n hn => Finset.sum_le_sum_of_subset (Finset.range_mono hn)
  let I (j : ℕ) (σ : State) : Prop :=
    (∀ r, r ≠ 15 → r ≠ 16 → r ≠ 17 → r ≠ 18 → r ≠ 19 → σ.loc r = loc r) ∧
    σ.loc 15 = ((wt * 2 ^ j : ℕ) : ℤ) ∧
    (∀ s < 2 ^ w, σ.mem (BUF + s) = ((b0 s + sr2lcpJSum w wt hv K sg s j : ℕ) : ℤ)) ∧
    ∀ a, (a < BUF ∨ BUF + 2 ^ w ≤ a) → σ.mem a = μ a
  have hle : ∀ a : ℕ, a ≤ lim.space → ((a : ℕ) : ℤ) ≤ lim.word :=
    fun a ha => le_trans (by exact_mod_cast ha) hsw
  have hQw' : ∀ a : ℕ, a ≤ 3 * (w + 1) * 2 ^ w → ((a : ℕ) : ℤ) ≤ lim.word :=
    fun a ha => le_trans (by exact_mod_cast ha) hQw
  refine Ends.for I (w + 1) (30 * 2 ^ w + 30) ?_ ?_ ?_ ?_ (hQw' _ (by nlinarith)) (by light_time)
  · refine ⟨fun r h15' h16' _ _ _ => by simp [Function.update_of_ne h16'], by simp [h15],
      fun s hs => by simp [sr2lcpJSum, hbuf s hs], fun _ _ => rfl⟩
  · rintro j ⟨lj, μj⟩ hj hc ⟨hl, hl15, hb, hout⟩
    dsimp only at hc hl hl15 hb hout
    have e0 : lj 0 = BUF := (hl 0 (by omega) (by omega) (by omega) (by omega) (by omega)).trans h0
    have e1 : lj 1 = ((2 ^ w : ℕ) : ℤ) := (hl 1 (by omega) (by omega) (by omega) (by omega) (by omega)).trans h1
    have e3 : lj 3 = RED := (hl 3 (by omega) (by omega) (by omega) (by omega) (by omega)).trans h3
    have e7 : lj 7 = HBr := (hl 7 (by omega) (by omega) (by omega) (by omega) (by omega)).trans h7
    have e13 : lj 13 = K := (hl 13 (by omega) (by omega) (by omega) (by omega) (by omega)).trans h13
    have e14 : lj 14 = sg := (hl 14 (by omega) (by omega) (by omega) (by omega) (by omega)).trans h14
    have hjw : j ≤ w := by omega
    have hjQ : j * 2 ^ w ≤ w * 2 ^ w := Nat.mul_le_mul_right _ hjw
    have hpj : 2 ^ j ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hjw
    have hjH : HBr + j * 2 ^ w + 2 ^ j ≤ HBr + (w + 1) * 2 ^ w := by nlinarith
    have h2j : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have h3j : 3 * (j + 1) ≤ 3 * (w + 1) * 2 ^ w :=
      le_trans (by omega) (Nat.le_mul_of_pos_right _ (by positivity))
    have h2w : 1 ≤ 2 ^ w := Nat.one_le_two_pow
    have hjR : RED + 3 * j * 2 ^ w + 3 * 2 ^ w ≤ RED + 3 * (w + 1) * 2 ^ w := by nlinarith
    refine sr_setThen ((HBr + j * 2 ^ w : ℕ) : ℤ) ?_
      (sr_gv_addN (a := HBr) (b := j * 2 ^ w) (sr_gv_var e7)
        (sr_gv_mulN (a := j) (b := 2 ^ w) (sr_gv_var hc) (sr_gv_var e1) (hle _ (by omega)))
        (hle _ (by omega))) (by light_time)
    refine sr_setThen ((RED + 3 * j * 2 ^ w : ℕ) : ℤ) ?_
      (sr_gv_addN (a := RED) (b := 3 * j * 2 ^ w) (sr_gv_var (by rw [Function.update_of_ne (by decide)]; exact e3))
        (sr_gv_mulN (a := 3 * j) (b := 2 ^ w) (sr_gv_mulN (a := 3) (b := j)
          (sr_gv_const (c := 3) (hQw' _ (le_trans (by omega) h3j)))
          (sr_gv_var (by rw [Function.update_of_ne (by decide)]; exact hc)) (hQw' _ (le_trans (by omega) h3j)))
          (sr_gv_var (by rw [Function.update_of_ne (by decide)]; exact e1))
          (hle _ (by omega)))
        (hle _ (by omega))) (by light_time)
    set lj2 := Function.update (Function.update lj 17 ((HBr + j * 2 ^ w : ℕ) : ℤ)) 18
      ((RED + 3 * j * 2 ^ w : ℕ) : ℤ) with hlj2
    have hS := sr2lcpSLoop_ends (lim := lim) (P := P) (d := d) (loc := lj2) (μ := μj)
      (BUF := BUF) (Q := 2 ^ w) (pw := wt * 2 ^ j) (HBb := HBr + j * 2 ^ w)
      (REDb := RED + 3 * j * 2 ^ w) (m := 2 ^ j) (K := K) (sg := sg) (hv j)
      (fun s => b0 s + sr2lcpJSum w wt hv K sg s j)
      (by simp [hlj2, e0]) (by simp [hlj2, e1]) (by simp [hlj2, e13]) (by simp [hlj2, e14])
      (by simp [hlj2, hl15]) (by simp [hlj2]) (by simp [hlj2]) hsg
      (fun s hs => by have := hidx s hs; push_cast at this ⊢; exact this) (by positivity)
      (fun n hn => by rw [hout _ (by omega)]; exact hred j hjw n hn)
      (fun x hx => by rw [hout _ (by omega)]; exact hhist j hjw x hx)
      hb (by omega) (by omega) (by omega) (by omega) (by omega) hsw
      (by have := hQw' (3 * 2 ^ w) (Nat.mul_le_mul_right _ (by omega)); push_cast at this ⊢; exact this)
      (fun s hs => by
        refine le_trans ?_ (hword s hs)
        have := hJmono s (j + 1) (by omega)
        simp only [sr2lcpJSum, Finset.sum_range_succ] at this ⊢
        push_cast at this ⊢
        linarith)
    refine sr_next (30 * 2 ^ w + 10) hS (by light_time) ?_
    rintro ⟨lj3, μj3⟩ ⟨hl3, hb3, hout3⟩
    dsimp only at hl3 hb3 hout3
    subst hl3
    refine sr_set ((wt * 2 ^ (j + 1) : ℕ) : ℤ) ?_
      (sr2lcp_gvEq (sr_gv_mulN (a := wt * 2 ^ j) (b := 2) (sr_gv_var (by simp [hlj2, hl15]))
        (sr_gv_const (c := 2) (by omega)) (by
          have : wt * 2 ^ j * 2 ≤ wt * 2 ^ (w + 1) := by
            rw [mul_assoc, ← pow_succ]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
          exact le_trans (by exact_mod_cast this) hpw)) (by rw [pow_succ, mul_assoc])) (by light_time)
    refine ⟨by simp [hlj2, hc], fun r h15' h16' h17' h18' h19' => ?_, by simp, fun s hs => ?_,
      fun a ha => ?_⟩
    · simp [Function.update_of_ne h15', Function.update_of_ne h16', Function.update_of_ne h17',
        Function.update_of_ne h18', Function.update_of_ne h19', hlj2]
      exact hl r h15' h16' h17' h18' h19'
    · dsimp only; rw [hb3 s hs]; simp only [sr2lcpJSum, Finset.sum_range_succ]; push_cast; ring
    · dsimp only; rw [hout3 a ha]; exact hout a ha
  · rintro ⟨lf, μf⟩ _ ⟨hl, _, hb, hout⟩
    exact ⟨hl, hb, hout⟩
  · rintro j ⟨lj, μj⟩ _ _ ⟨hl, _⟩
    have e2 : lj 2 = w := (hl 2 (by omega) (by omega) (by omega) (by omega) (by omega)).trans h2
    have hw1 := hQw' (w + 1) (le_trans (by omega) (Nat.le_mul_of_pos_right _ (by positivity)))
    push_cast at hw1
    exact ⟨⟨trivial, by simp [Expr.Safe]; omega, by
      simp [Op.eval, e2]; rw [abs_of_nonneg (by positivity)]; omega⟩,
      by simp [Expr.val, Op.eval, e2]⟩

/-! ## One edge: the donor-key loop -/

/-- Procedure body: one edge's cost table added into `BUF`.
Args: `0 BUF, 1 Q, 2 w, 3 RED, 4 LV, 5 qlo, 6 qhi, 7 HBr, 8 ξo, 9 dir, 10 wt`.
For every donor key `l = LV[q]`, `q ∈ [qlo, qhi)`: `K := ξo + 2Q − l, sg := −1` if `dir = 1`,
else `K := 2Q − ξo − l, sg := 1`; then the order loop with `pw := wt`. -/
def sr2lcpPEBody : Stmt :=
  .set 11 (v 5) ;;
  .while (v 11 <' v 6)
    (.set 12 (M (v 4 +' v 11)) ;;
     .ite (v 9 =' k 1)
       (.set 13 ((v 8 +' k 2 *' v 1) -' v 12) ;; .set 14 (k 0 -' k 1))
       (.set 13 ((k 2 *' v 1 -' v 8) -' v 12) ;; .set 14 (k 1)) ;;
     .set 15 (v 10) ;;
     sr2lcpJLoop ;;
     .set 11 (v 11 +' k 1))

/-- The residue offset of donor key `l`. -/
def sr2lcpK (Q ξo dir l : ℕ) : ℤ :=
  if dir = 1 then (ξo : ℤ) + 2 * Q - l else 2 * Q - ξo - l

/-- The sign of the value in the residue index. -/
def sr2lcpSg (dir : ℕ) : ℤ := if dir = 1 then -1 else 1

/-- The total added at value `s` by one edge. -/
def sr2lcpESum (w wt : ℕ) (hv : ℕ → ℕ → ℕ) (ξo dir : ℕ) (lv : ℕ → ℕ) (qlo qhi s : ℕ) : ℕ :=
  ∑ q ∈ Finset.Ico qlo qhi,
    sr2lcpJSum w wt hv (sr2lcpK (2 ^ w) ξo dir (lv q)) (sr2lcpSg dir) s (w + 1)

/-- Time of one edge. -/
def sr2lcpPETime (w qlo qhi : ℕ) : ℕ := (qhi - qlo) * ((w + 1) * (30 * 2 ^ w + 40) + 44) + 6

set_option maxHeartbeats 1000000 in
theorem sr2lcpPE_ends {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ}
    {BUF w RED LV qlo qhi HBr ξo dir wt : ℕ} (hv : ℕ → ℕ → ℕ) (b0 lv : ℕ → ℕ)
    (hdir : dir = 0 ∨ dir = 1) (hξo : ξo < 2 ^ w) (hqq : qlo ≤ qhi)
    (hlv : ∀ q, qlo ≤ q → q < qhi → μ (LV + q) = (lv q : ℤ) ∧ lv q < 2 ^ w)
    (hred : ∀ j ≤ w, ∀ n < 3 * 2 ^ w, μ (RED + 3 * j * 2 ^ w + n) = ((n % 2 ^ j : ℕ) : ℤ))
    (hhist : ∀ j ≤ w, ∀ x < 2 ^ j, μ (HBr + j * 2 ^ w + x) = (hv j x : ℤ))
    (hbuf : ∀ s < 2 ^ w, μ (BUF + s) = (b0 s : ℤ))
    (hdR : BUF + 2 ^ w ≤ RED ∨ RED + 3 * (w + 1) * 2 ^ w ≤ BUF)
    (hdH : BUF + 2 ^ w ≤ HBr ∨ HBr + (w + 1) * 2 ^ w ≤ BUF)
    (hdL : BUF + 2 ^ w ≤ LV + qlo ∨ LV + qhi ≤ BUF)
    (hspB : BUF + 2 ^ w ≤ lim.space) (hspR : RED + 3 * (w + 1) * 2 ^ w ≤ lim.space)
    (hspH : HBr + (w + 1) * 2 ^ w ≤ lim.space) (hspL : LV + qhi ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hQw : (3 * (w + 1) * 2 ^ w : ℤ) ≤ lim.word)
    (hpw : ((wt * 2 ^ (w + 1) : ℕ) : ℤ) ≤ lim.word)
    (hword : ∀ s < 2 ^ w,
      ((b0 s + sr2lcpESum w wt hv ξo dir lv qlo qhi s : ℕ) : ℤ) ≤ lim.word) :
    Ends lim P d sr2lcpPEBody
      ⟨frame [(BUF : ℤ), ((2 ^ w : ℕ) : ℤ), (w : ℤ), (RED : ℤ), (LV : ℤ), (qlo : ℤ), (qhi : ℤ),
        (HBr : ℤ), (ξo : ℤ), (dir : ℤ), (wt : ℤ)], μ⟩
      (sr2lcpPETime w qlo qhi) fun σ =>
      (∀ s < 2 ^ w, σ.mem (BUF + s) =
        ((b0 s + sr2lcpESum w wt hv ξo dir lv qlo qhi s : ℕ) : ℤ)) ∧
      ∀ a, (a < BUF ∨ BUF + 2 ^ w ≤ a) → σ.mem a = μ a := by
  unfold sr2lcpPEBody sr2lcpPETime
  set args : List ℤ := [(BUF : ℤ), ((2 ^ w : ℕ) : ℤ), (w : ℤ), (RED : ℤ), (LV : ℤ), (qlo : ℤ),
    (qhi : ℤ), (HBr : ℤ), (ξo : ℤ), (dir : ℤ), (wt : ℤ)] with hargs
  have hQ1 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  have hle : ∀ a : ℕ, a ≤ lim.space → ((a : ℕ) : ℤ) ≤ lim.word :=
    fun a ha => le_trans (by exact_mod_cast ha) hsw
  have hQw' : ∀ a : ℕ, a ≤ 3 * (w + 1) * 2 ^ w → ((a : ℕ) : ℤ) ≤ lim.word :=
    fun a ha => le_trans (by exact_mod_cast ha) hQw
  have hEmono : ∀ s n, qlo + n ≤ qhi →
      sr2lcpESum w wt hv ξo dir lv qlo (qlo + n) s ≤ sr2lcpESum w wt hv ξo dir lv qlo qhi s :=
    fun s n hn => Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico le_rfl hn)
  have hfr : ∀ r, r < 11 → frame args r = args.getD r 0 := fun r _ => rfl
  let I (i : ℕ) (σ : State) : Prop :=
    (∀ r, r < 11 → σ.loc r = frame args r) ∧ σ.loc 11 = ((qlo + i : ℕ) : ℤ) ∧
    (∀ s < 2 ^ w, σ.mem (BUF + s) =
      ((b0 s + sr2lcpESum w wt hv ξo dir lv qlo (qlo + i) s : ℕ) : ℤ)) ∧
    ∀ a, (a < BUF ∨ BUF + 2 ^ w ≤ a) → σ.mem a = μ a
  refine sr_setThen ((qlo : ℕ) : ℤ) ?_ (sr_gv_var (by simp [hargs, frame])) (by light_time)
  refine (Ends.whileConst I (qhi - qlo) ((w + 1) * (30 * 2 ^ w + 40) + 40) ?_ ?_ ?_ ?_)
  · refine ⟨fun r hr => by simp [Function.update_of_ne (show r ≠ 11 by omega)], by simp,
      fun s hs => by simp [sr2lcpESum, hbuf s hs], fun _ _ => rfl⟩
  · rintro i ⟨li, μi⟩ hi ⟨hl, h11, hb, hout⟩
    dsimp only at hl h11 hb hout
    have e : ∀ r (hr : r < 11), li r = args.getD r 0 := fun r hr => hl r hr
    have e1 : li 1 = ((2 ^ w : ℕ) : ℤ) := by simpa [hargs] using e 1 (by omega)
    have e2 : li 2 = w := by simpa [hargs] using e 2 (by omega)
    have e4 : li 4 = LV := by simpa [hargs] using e 4 (by omega)
    have e6 : li 6 = qhi := by simpa [hargs] using e 6 (by omega)
    have e8 : li 8 = ξo := by simpa [hargs] using e 8 (by omega)
    have e9 : li 9 = dir := by simpa [hargs] using e 9 (by omega)
    have e10 : li 10 = wt := by simpa [hargs] using e 10 (by omega)
    set q := qlo + i with hq
    have hqi : q < qhi := by omega
    obtain ⟨hlq, hlqQ⟩ := hlv q (by omega) hqi
    refine ⟨⟨trivial, trivial⟩, by simp [Cond.Holds, Expr.val, h11, e6]; omega, ?_⟩
    refine sr_setThen ((lv q : ℕ) : ℤ) ?_
      (sr_gv_load (sr_gv_addN (sr_gv_var e4) (sr_gv_var h11) (hle _ (by omega))) (by omega)
        (by show μi _ = _; rw [hout _ (by omega)]; exact hlq)) (by light_time)
    set li1 := Function.update li 12 ((lv q : ℕ) : ℤ) with hli1
    have hQ3 : (3 * (2 : ℤ) ^ w) ≤ lim.word := by
      have := hQw' (3 * 2 ^ w) (Nat.mul_le_mul_right _ (by omega)); push_cast at this; exact this
    have hξz : (ξo : ℤ) < 2 ^ w := by exact_mod_cast hξo
    have hlz : ((lv q : ℕ) : ℤ) < 2 ^ w := by exact_mod_cast hlqQ
    let Qd (σ : State) : Prop := σ.loc = Function.update (Function.update li1 13
      (sr2lcpK (2 ^ w) ξo dir (lv q))) 14 (sr2lcpSg dir) ∧ σ.mem = μi
    refine sr_next (Q1 := Qd) 16 (Ends.ite 12 ⟨trivial, by simp [Expr.Safe]; omega⟩
      (fun hc => ?_) (fun hc => ?_) (by light_time)) (by light_time) ?_
    · have hd1 : dir = 1 := by
        simp [Cond.Holds, Expr.val, hli1, e9] at hc; exact_mod_cast hc
      refine sr_setThen (sr2lcpK (2 ^ w) ξo dir (lv q)) ?_
        (sr2lcp_gvEq (sr2lcp_gvSub (sr2lcp_gvAdd (sr_gv_var (w := (ξo : ℤ)) (by simp [hli1, e8]))
          (sr2lcp_gvMul (sr_gv_const (c := 2) (by omega)) (sr_gv_var (w := ((2 ^ w : ℕ) : ℤ)) (by simp [hli1, e1]))
            (by rw [abs_le]; constructor <;> push_cast <;> omega))
          (by rw [abs_le]; constructor <;> push_cast <;> omega))
          (sr_gv_var (w := ((lv q : ℕ) : ℤ)) (by simp [hli1]))
          (by rw [abs_le]; constructor <;> push_cast <;> omega))
          (by simp [sr2lcpK, hd1]; try (push_cast; ring))) (by light_time)
      refine sr_set (sr2lcpSg dir) ?_ (sr2lcp_gvEq (sr2lcp_gvSub (sr_gv_const (c := 0) (by omega))
        (sr_gv_const (c := 1) (by omega)) (by simp; omega)) (by simp [sr2lcpSg, hd1]))
        (by light_time)
      exact ⟨rfl, rfl⟩
    · have hd0 : dir = 0 := by
        rcases hdir with h | h
        · exact h
        · exact absurd (by simp [Cond.Holds, Expr.val, hli1, e9, h]) hc
      refine sr_setThen (sr2lcpK (2 ^ w) ξo dir (lv q)) ?_
        (sr2lcp_gvEq (sr2lcp_gvSub (sr2lcp_gvSub
          (sr2lcp_gvMul (sr_gv_const (c := 2) (by omega)) (sr_gv_var (w := ((2 ^ w : ℕ) : ℤ)) (by simp [hli1, e1]))
            (by rw [abs_le]; constructor <;> push_cast <;> omega))
          (sr_gv_var (w := (ξo : ℤ)) (by simp [hli1, e8]))
          (by rw [abs_le]; constructor <;> push_cast <;> omega))
          (sr_gv_var (w := ((lv q : ℕ) : ℤ)) (by simp [hli1]))
          (by rw [abs_le]; constructor <;> push_cast <;> omega))
          (by simp [sr2lcpK, hd0])) (by light_time)
      refine sr_set (sr2lcpSg dir) ?_ (sr2lcp_gvEq (sr_gv_const (c := 1) (by omega))
        (by simp [sr2lcpSg, hd0])) (by light_time)
      exact ⟨rfl, rfl⟩
    rintro ⟨li2, μi2⟩ ⟨hl2, hm2⟩
    dsimp only at hl2 hm2
    subst hl2
    rw [hm2]
    refine sr_setThen ((wt : ℕ) : ℤ) ?_ (sr_gv_var (by simp [hli1, e10])) (by light_time)
    have hJ := sr2lcpJLoop_ends (lim := lim) (P := P) (d := d)
      (loc := Function.update (Function.update (Function.update li1 13
        (sr2lcpK (2 ^ w) ξo dir (lv q))) 14 (sr2lcpSg dir)) 15 (wt : ℤ)) (μ := μi)
      (BUF := BUF) (w := w) (RED := RED) (HBr := HBr) (wt := wt)
      (K := sr2lcpK (2 ^ w) ξo dir (lv q)) (sg := sr2lcpSg dir) hv
      (fun s => b0 s + sr2lcpESum w wt hv ξo dir lv qlo q s)
      (by simp [hli1, e, hargs]) (by simp [hli1, e1]) (by simp [hli1, e2])
      (by simp [hli1, e, hargs]) (by simp [hli1, e, hargs]) (by simp) (by simp) (by simp)
      (by unfold sr2lcpSg; split_ifs <;> simp)
      (fun s hs => by
        have hsz : (s : ℤ) < 2 ^ w := by exact_mod_cast hs
        unfold sr2lcpK sr2lcpSg
        split_ifs <;> push_cast <;> constructor <;> omega)
      (fun j hj n hn => by
        have : 3 * j * 2 ^ w + n < 3 * (w + 1) * 2 ^ w := by nlinarith
        rw [hout _ (by omega)]; exact hred j hj n hn)
      (fun j hj x hx => by
        have : x < 2 ^ w := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) hj)
        have : j * 2 ^ w + x < (w + 1) * 2 ^ w := by nlinarith
        rw [hout _ (by omega)]; exact hhist j hj x hx)
      (fun s hs => hb s hs) hdR hdH hspB hspR hspH hsw hQw hpw
      (fun s hs => by
        refine le_trans (Nat.cast_le.mpr ?_) (hword s hs)
        have := hEmono s (i + 1) (by omega)
        simp only [sr2lcpESum] at this ⊢
        rw [show qlo + (i + 1) = q + 1 by omega, Finset.sum_Ico_succ_top (by omega)] at this
        omega)
    refine sr_next ((w + 1) * (30 * 2 ^ w + 40) + 8) hJ (by light_time) ?_
    rintro ⟨li3, μi3⟩ ⟨hl3, hb3, hout3⟩
    dsimp only at hl3 hb3 hout3
    have g11 : li3 11 = ((q : ℕ) : ℤ) := by
      rw [hl3 11 (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [hli1, h11]
    have g11' : SrGives lim ⟨li3, μi3⟩ (v 11 +' k 1) ((q + 1 : ℕ) : ℤ) :=
      sr_gv_addN (sr_gv_var g11) (sr_gv_const (c := 1) (by omega)) (hle _ (by omega))
    refine sr_set ((qlo + (i + 1) : ℕ) : ℤ) ?_ (sr2lcp_gvEq g11' (by push_cast; omega))
      (by light_time)
    refine ⟨fun r hr => ?_, by simp, fun s hs => ?_, fun a ha => ?_⟩
    · dsimp only
      rw [Function.update_of_ne (by omega), hl3 r (by omega) (by omega) (by omega) (by omega)
        (by omega)]
      rw [Function.update_of_ne (show r ≠ 15 by omega), Function.update_of_ne (show r ≠ 14 by omega),
        Function.update_of_ne (show r ≠ 13 by omega), hli1, Function.update_of_ne (show r ≠ 12 by omega)]
      exact hl r hr
    · dsimp only
      rw [hb3 s hs]
      simp only [sr2lcpESum]
      rw [show qlo + (i + 1) = q + 1 by omega, Finset.sum_Ico_succ_top (by omega)]
      push_cast; ring
    · dsimp only; rw [hout3 a ha]; exact hout a ha
  · rintro ⟨lf, μf⟩ ⟨hl, h11, hb, hout⟩
    dsimp only at hl h11 hb hout
    have e6 : lf 6 = qhi := by simpa [hargs] using hl 6 (by omega)
    refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h11, e6]; push_cast; omega,
      fun s hs => ?_, hout⟩
    show μf _ = _
    rw [hb s hs, show qlo + (qhi - qlo) = qhi by omega]
  · simp only [Cond.cost, Expr.cost]; ring_nf; omega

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
# Shared-rows 2.8532298: phase greedy, one edge's table equals its cost (`ModSr2LayCoreRamPhaseBridge`)

`sr2lcp_esum_eq`: what the one-edge procedure `sr2lcpPEBody` adds at value `s` (a sum over the
donor keys and orders of folded-histogram entries) is `wt · sr2lcpCost x δ` with
`δ = s − ξo` (receiver is current, `dir = 1`) or `δ = ξo − s` (donor is current).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

variable {numR numI numJ w : ℕ}

/-- Histogram values of receiver `vr` against name `jn`, as a function of order and index. -/
def sr2lcpHv (inst : SrListInst numR numI numJ w) (rd : Sr2lcRd numI w) (vr : Fin numR)
    (jn : Fin numJ) : ℕ → ℕ → ℕ :=
  fun j y => if h : j ≤ w then sr2lcmHist inst rd vr jn j h (y : ZMod (2 ^ j)) else 0

/-- Donor key at `L_VAL` position `q`. -/
def sr2lcpLv (μ : ℕ → ℤ) (LV : ℕ) : ℕ → ℕ := fun q => (μ (LV + q)).toNat

theorem sr2lcp_lOff_mono {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) : ∀ a b, a ≤ b → b ≤ numR * numJ → csr.lOff a ≤ csr.lOff b := by
  intro a b hab hb
  induction b with
  | zero => have : a = 0 := by omega
            subst this; exact le_rfl
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact (ih (by omega) (by omega)).trans (csr.hlOff_mono b (by omega))

/-- The reduced residue index. -/
theorem sr2lcp_reduce_idx {j : ℕ} (hj : j ≤ w) (n : ℕ) :
    reduceMod hj ((n : ℕ) : ZMod (2 ^ w)) = (((n % 2 ^ j : ℕ) : ℕ) : ZMod (2 ^ j)) := by
  rw [map_natCast, ZMod.natCast_mod]

/-- A donor-key sum over the list `L` is a sum over its CSR positions. -/
theorem sr2lcp_sum_L {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ} (csr : SrListCsr inst μ)
    (hlr : ∀ p < csr.lOff (numR * numJ), 0 ≤ μ (csr.L_VAL + p) ∧ μ (csr.L_VAL + p) < ((2 ^ w : ℕ) : ℤ))
    (v' : Fin numR) (jn : Fin numJ) (f : ZMod (2 ^ w) → ℕ) :
    ∑ l ∈ inst.L v' jn, f l =
      ∑ q ∈ Ico (csr.lOff (v'.val * numJ + jn.val)) (csr.lOff (v'.val * numJ + jn.val + 1)),
        f ((sr2lcpLv μ csr.L_VAL q : ℕ) : ZMod (2 ^ w)) := by
  have hidx : v'.val * numJ + jn.val + 1 ≤ numR * numJ := by
    have := v'.isLt; have := jn.isLt; nlinarith
  have hend := sr2lcp_lOff_mono csr _ _ hidx le_rfl
  have hval : ∀ q ∈ Ico (csr.lOff (v'.val * numJ + jn.val)) (csr.lOff (v'.val * numJ + jn.val + 1)),
      (((sr2lcpLv μ csr.L_VAL q : ℕ) : ZMod (2 ^ w))).val = sr2lcpLv μ csr.L_VAL q ∧
      μ (csr.L_VAL + q) = (sr2lcpLv μ csr.L_VAL q : ℤ) := by
    intro q hq
    have hq' := Finset.mem_Ico.mp hq
    obtain ⟨h0, h1⟩ := hlr q (by omega)
    refine ⟨?_, by simp [sr2lcpLv, Int.toNat_of_nonneg h0]⟩
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
    simp only [sr2lcpLv]; omega
  classical
  symm
  refine Finset.sum_nbij' (fun q => ((sr2lcpLv μ csr.L_VAL q : ℕ) : ZMod (2 ^ w)))
    (fun l => if h : ∃ p, csr.lOff (v'.val * numJ + jn.val) ≤ p ∧
        p < csr.lOff (v'.val * numJ + jn.val + 1) ∧ μ (csr.L_VAL + p) = (l.val : ℤ)
      then h.choose else 0) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro q hq
    have hq' := Finset.mem_Ico.mp hq
    exact (csr.hl_mem_iff v' jn _).mpr ⟨q, hq'.1, hq'.2, by rw [(hval q hq).1]; exact (hval q hq).2⟩
  · intro l hl
    have hex := (csr.hl_mem_iff v' jn l).mp hl
    rw [dif_pos hex]
    exact Finset.mem_Ico.mpr ⟨hex.choose_spec.1, hex.choose_spec.2.1⟩
  · intro q hq
    have hq' := Finset.mem_Ico.mp hq
    have hex : ∃ p, csr.lOff (v'.val * numJ + jn.val) ≤ p ∧
        p < csr.lOff (v'.val * numJ + jn.val + 1) ∧
        μ (csr.L_VAL + p) = ((((sr2lcpLv μ csr.L_VAL q : ℕ) : ZMod (2 ^ w))).val : ℤ) :=
      ⟨q, hq'.1, hq'.2, by rw [(hval q hq).1]; exact (hval q hq).2⟩
    rw [dif_pos hex]
    have hs := hex.choose_spec
    -- the positions are strictly sorted, so equal keys mean equal positions
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have := csr.hl_sorted v' jn _ _ hs.1 hlt hq'.2
      rw [hs.2.2, (hval q hq).1, (hval q hq).2] at this; exact lt_irrefl _ this
    · have := csr.hl_sorted v' jn _ _ hq'.1 hlt hs.2.1
      rw [hs.2.2, (hval q hq).1, (hval q hq).2] at this; exact lt_irrefl _ this
  · intro l hl
    have hex := (csr.hl_mem_iff v' jn l).mp hl
    rw [dif_pos hex]
    have hs := hex.choose_spec
    have hmem : hex.choose ∈ Ico (csr.lOff (v'.val * numJ + jn.val))
        (csr.lOff (v'.val * numJ + jn.val + 1)) := Finset.mem_Ico.mpr ⟨hs.1, hs.2.1⟩
    have h2 := (hval _ hmem).2
    rw [hs.2.2] at h2
    have : sr2lcpLv μ csr.L_VAL hex.choose = l.val := by exact_mod_cast h2.symm
    rw [this, ZMod.natCast_zmod_val]

/-- One edge's incidence as a donor-key sum of histogram entries. -/
theorem sr2lcp_incAt_hist {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) {nP : ℕ}
    (hlr : ∀ p < csr.lOff (numR * numJ), 0 ≤ μ (csr.L_VAL + p) ∧ μ (csr.L_VAL + p) < ((2 ^ w : ℕ) : ℤ))
    (x : Sr2lcEdge numR numJ nP) (j : ℕ) (hj : j ≤ w) (δ : ZMod (2 ^ w)) :
    sr2lcpIncAt inst (Sr2lcRd.ofCsr csr) x j hj δ =
      ∑ q ∈ Ico (csr.lOff (x.1.val * numJ + x.2.1.val)) (csr.lOff (x.1.val * numJ + x.2.1.val + 1)),
        sr2lcmHist inst (Sr2lcRd.ofCsr csr) x.2.2.1 x.2.1 j hj
          (reduceMod hj (-(((sr2lcpLv μ csr.L_VAL q : ℕ) : ZMod (2 ^ w)) + δ))) := by
  rw [← sr2lcp_sum_L csr hlr x.1 x.2.1
    (fun l => sr2lcmHist inst (Sr2lcRd.ofCsr csr) x.2.2.1 x.2.1 j hj (reduceMod hj (-(l + δ))))]
  unfold sr2lcpIncAt sr2lcmHist
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun p _ => ?_
  simp only [map_add, map_sub, map_neg]
  congr 1
  apply propext
  constructor <;> intro h <;> linear_combination h

theorem sr2lcp_idx_cast {Q : ℕ} (ξo dir l s : ℕ) (hξo : ξo < Q)
    (hl : l < Q) (hs : s < Q) :
    ((sr2lcpIdx (sr2lcpK Q ξo dir l) (sr2lcpSg dir) s : ℕ) : ZMod Q) =
      -((l : ZMod Q) + (if dir = 1 then (s : ZMod Q) - ξo else (ξo : ZMod Q) - s)) := by
  have h0 : 0 ≤ sr2lcpK Q ξo dir l + sr2lcpSg dir * s := by
    unfold sr2lcpK sr2lcpSg; split_ifs <;> omega
  have hQ0 : ((Q : ℕ) : ZMod Q) = 0 := ZMod.natCast_self _
  rw [sr2lcpIdx, ← Int.cast_natCast, Int.toNat_of_nonneg h0]
  unfold sr2lcpK sr2lcpSg
  split_ifs <;> push_cast <;> linear_combination 2 * hQ0

/-- **One edge's table is its cost.** -/
theorem sr2lcp_esum_eq {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) {nP : ℕ}
    (hlr : ∀ p < csr.lOff (numR * numJ), 0 ≤ μ (csr.L_VAL + p) ∧ μ (csr.L_VAL + p) < ((2 ^ w : ℕ) : ℤ))
    (x : Sr2lcEdge numR numJ nP) (wt ξo dir s : ℕ)
    (hξo : ξo < 2 ^ w) (hs : s < 2 ^ w) :
    sr2lcpESum w wt (sr2lcpHv inst (Sr2lcRd.ofCsr csr) x.2.2.1 x.2.1) ξo dir
        (sr2lcpLv μ csr.L_VAL) (csr.lOff (x.1.val * numJ + x.2.1.val))
        (csr.lOff (x.1.val * numJ + x.2.1.val + 1)) s =
      wt * sr2lcpCost inst (Sr2lcRd.ofCsr csr) x
        (if dir = 1 then (s : ZMod (2 ^ w)) - ξo else (ξo : ZMod (2 ^ w)) - s) := by
  set δ : ZMod (2 ^ w) := if dir = 1 then (s : ZMod (2 ^ w)) - ξo else (ξo : ZMod (2 ^ w)) - s
  have hidx : x.1.val * numJ + x.2.1.val + 1 ≤ numR * numJ := by
    have := x.1.isLt; have := x.2.1.isLt; nlinarith
  have hend := sr2lcp_lOff_mono csr _ _ hidx le_rfl
  unfold sr2lcpESum sr2lcpJSum sr2lcpCost
  have hcost : ∑ j : Fin (w + 1), 2 ^ j.val *
      sr2lcpIncAt inst (Sr2lcRd.ofCsr csr) x j.val (Nat.lt_succ_iff.mp j.isLt) δ =
      ∑ j ∈ range (w + 1), (if h : j ≤ w then 2 ^ j * sr2lcpIncAt inst (Sr2lcRd.ofCsr csr) x j h δ
        else 0) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dif_pos (Nat.lt_succ_iff.mp j.isLt)]
  rw [hcost, Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjw : j ≤ w := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [dif_pos hjw, sr2lcp_incAt_hist csr hlr x j hjw δ, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq' := Finset.mem_Ico.mp hq
  obtain ⟨hl0, hl1⟩ := hlr q (by omega)
  have hlq : sr2lcpLv μ csr.L_VAL q < 2 ^ w := by simp only [sr2lcpLv]; omega
  rw [← mul_assoc]
  congr 1
  simp only [sr2lcpHv, dif_pos hjw]
  congr 1
  rw [← sr2lcp_reduce_idx hjw, sr2lcp_idx_cast ξo dir _ s hξo hlq hs]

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
# Shared-rows 2.8532298: phase greedy, the one-edge procedure meets its spec (`ModSr2LayCoreRamPhaseSpec`)

`sr2lcp_pe_spec`: `sr2lcpPEBody` (at `iPE`) meets `Sr2lcpPESpec` for the phase edges
`sr2lcpEdges hF rd wt lst hsub` of the frame, with the edge arguments
`qlo p = lOff(v'·numJ + j)`, `qhi p = lOff(v'·numJ + j + 1)`, `HBr p = HB + (v·numJ + j)(w+1)2^w`,
for any memory that agrees with `μ₀` outside the phase and buffer blocks.
-/

namespace APSPResearch.Modular.SharedRows

open Light

variable {numR numI numJ w nP : ℕ}

/-- Donor-list start of edge `p` of `lst`. -/
def sr2lcpQlo {μ : ℕ → ℤ} {inst : SrListInst numR numI numJ w} (csr : SrListCsr inst μ)
    (lst : List (Sr2lcEdge numR numJ nP)) (p : ℕ) : ℕ :=
  if hp : p < lst.length then csr.lOff (lst[p].1.val * numJ + lst[p].2.1.val) else 0

/-- Donor-list end of edge `p` of `lst`. -/
def sr2lcpQhi {μ : ℕ → ℤ} {inst : SrListInst numR numI numJ w} (csr : SrListCsr inst μ)
    (lst : List (Sr2lcEdge numR numJ nP)) (p : ℕ) : ℕ :=
  if hp : p < lst.length then csr.lOff (lst[p].1.val * numJ + lst[p].2.1.val + 1) else 0

/-- Histogram block of edge `p` of `lst`. -/
def sr2lcpHBr (HB : ℕ) (lst : List (Sr2lcEdge numR numJ nP)) (p : ℕ) : ℕ :=
  if hp : p < lst.length then HB + (lst[p].2.2.1.val * numJ + lst[p].2.1.val) * (w + 1) * 2 ^ w
  else HB

/-- Weight of edge `p` of `lst`. -/
def sr2lcpWtE (wt : Sr2lcEdge numR numJ nP → ℕ) (lst : List (Sr2lcEdge numR numJ nP)) (p : ℕ) : ℕ :=
  if hp : p < lst.length then wt lst[p] else 0

/-- The memory the greedy may not change: everything outside `[PH, PH + V)` and `[BUF, BUF + Q)`. -/
def sr2lcpFrz (μ₀ : ℕ → ℤ) (PH V BUF Q : ℕ) (μ' : ℕ → ℤ) : Prop :=
  ∀ a, (a < PH ∨ PH + V ≤ a) → (a < BUF ∨ BUF + Q ≤ a) → μ' a = μ₀ a

theorem sr2lcp_frzG (μ₀ : ℕ → ℤ) (PH V BUF Q : ℕ) (μ' μ'' : ℕ → ℤ)
    (h1 : sr2lcpFrz μ₀ PH V BUF Q μ')
    (h2 : ∀ a, (a < PH ∨ PH + V ≤ a) → (a < BUF ∨ BUF + Q ≤ a) → μ'' a = μ' a) :
    sr2lcpFrz μ₀ PH V BUF Q μ'' := fun a ha hb => (h2 a ha hb).trans (h1 a ha hb)

theorem sr2lcp_lOff_le_L {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) (v : Fin numR) (j : Fin numJ) :
    csr.lOff (v.val * numJ + j.val) ≤ csr.lOff (v.val * numJ + j.val + 1) ∧
      csr.lOff (v.val * numJ + j.val + 1) ≤ csr.lOff (numR * numJ) := by
  have hidx : v.val * numJ + j.val + 1 ≤ numR * numJ := by
    have := v.isLt; have := j.isLt; nlinarith
  exact ⟨csr.hlOff_mono _ (by omega), sr2lcp_lOff_mono csr _ _ hidx le_rfl⟩

set_option maxHeartbeats 1000000 in
/-- **The one-edge procedure meets the class loop's spec.** -/
theorem sr2lcp_pe_spec {menu : List (List IncFactor × ℕ)} {inst : SrListInst numR numI numJ w}
    {π : Fin numJ → Fin nP} {F : Sr2lcFrame numR numJ nP} (hF : Sr2lcFrameOK menu inst π F)
    {μ₀ : ℕ → ℤ} (csr : SrListCsr inst μ₀) (wt : Sr2lcEdge numR numJ nP → ℕ)
    (lst : List (Sr2lcEdge numR numJ nP)) (hsub : ∀ x ∈ lst, x ∈ sr2lcEdges inst π F)
    {lim : Limits} {P : Program} {iPE PH BUF RED HB : ℕ}
    (hP : P[iPE]? = some sr2lcpPEBody)
    (hlr : ∀ p < csr.lOff (numR * numJ),
      0 ≤ μ₀ (csr.L_VAL + p) ∧ μ₀ (csr.L_VAL + p) < ((2 ^ w : ℕ) : ℤ))
    (hred : ∀ j ≤ w, ∀ n < 3 * 2 ^ w, μ₀ (RED + 3 * j * 2 ^ w + n) = ((n % 2 ^ j : ℕ) : ℤ))
    (hhist : Sr2lcmHistAt μ₀ HB inst (Sr2lcRd.ofCsr csr))
    (hdLP : csr.L_VAL + csr.lOff (numR * numJ) ≤ PH ∨ PH + F.nCls ≤ csr.L_VAL)
    (hdLB : csr.L_VAL + csr.lOff (numR * numJ) ≤ BUF ∨ BUF + 2 ^ w ≤ csr.L_VAL)
    (hdRP : RED + 3 * (w + 1) * 2 ^ w ≤ PH ∨ PH + F.nCls ≤ RED)
    (hdRB : RED + 3 * (w + 1) * 2 ^ w ≤ BUF ∨ BUF + 2 ^ w ≤ RED)
    (hdHP : HB + numR * numJ * (w + 1) * 2 ^ w ≤ PH ∨ PH + F.nCls ≤ HB)
    (hdHB : HB + numR * numJ * (w + 1) * 2 ^ w ≤ BUF ∨ BUF + 2 ^ w ≤ HB)
    (hspB : BUF + 2 ^ w ≤ lim.space) (hspR : RED + 3 * (w + 1) * 2 ^ w ≤ lim.space)
    (hspH : HB + numR * numJ * (w + 1) * 2 ^ w ≤ lim.space)
    (hspL : csr.L_VAL + csr.lOff (numR * numJ) ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hQw : (3 * (w + 1) * 2 ^ w : ℤ) ≤ lim.word)
    (hpw : ∀ x ∈ lst, ((wt x * 2 ^ (w + 1) : ℕ) : ℤ) ≤ lim.word) :
    haveI : NeZero (2 ^ w) := ⟨by positivity⟩
    Sr2lcpPESpec lim P iPE (sr2lcpEdges hF (Sr2lcRd.ofCsr csr) wt lst hsub) w BUF RED csr.L_VAL
      (sr2lcpQlo csr lst) (sr2lcpQhi csr lst) (sr2lcpHBr (w := w) HB lst) (sr2lcpWtE wt lst)
      (fun p => sr2lcpPETime w (sr2lcpQlo csr lst p) (sr2lcpQhi csr lst p))
      (sr2lcpFrz μ₀ PH F.nCls BUF (2 ^ w)) := by
  haveI : NeZero (2 ^ w) := ⟨by positivity⟩
  intro d p μ' b0 ξo dir hp hfrz hξo hdir hbuf hword
  set x := lst[p] with hx
  have hQ1 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  obtain ⟨hL1, hL2⟩ := sr2lcp_lOff_le_L csr x.1 x.2.1
  have hqlo : sr2lcpQlo csr lst p = csr.lOff (x.1.val * numJ + x.2.1.val) := by
    simp [sr2lcpQlo, hp, hx]
  have hqhi : sr2lcpQhi csr lst p = csr.lOff (x.1.val * numJ + x.2.1.val + 1) := by
    simp [sr2lcpQhi, hp, hx]
  have hHBr : sr2lcpHBr (w := w) HB lst p =
      HB + (x.2.2.1.val * numJ + x.2.1.val) * (w + 1) * 2 ^ w := by
    simp [sr2lcpHBr, hp, hx]
  have hwtp : sr2lcpWtE wt lst p = wt x := by simp [sr2lcpWtE, hp, hx]
  have hblk : (x.2.2.1.val * numJ + x.2.1.val) * (w + 1) * 2 ^ w + (w + 1) * 2 ^ w ≤
      numR * numJ * (w + 1) * 2 ^ w := by
    have h1 : x.2.2.1.val * numJ + x.2.1.val + 1 ≤ numR * numJ := by
      have := x.2.2.1.isLt; have := x.2.1.isLt; nlinarith
    have := Nat.mul_le_mul_right ((w + 1) * 2 ^ w) h1
    nlinarith
  -- the cost of the edge equals the table the procedure adds
  have hcost : ∀ s < 2 ^ w, sr2lcpECost (sr2lcpEdges hF (Sr2lcRd.ofCsr csr) wt lst hsub) p ξo dir s =
      sr2lcpESum w (wt x) (sr2lcpHv inst (Sr2lcRd.ofCsr csr) x.2.2.1 x.2.1) ξo dir
        (sr2lcpLv μ₀ csr.L_VAL) (csr.lOff (x.1.val * numJ + x.2.1.val))
        (csr.lOff (x.1.val * numJ + x.2.1.val + 1)) s := by
    intro s hs
    rw [sr2lcp_esum_eq csr hlr x (wt x) ξo dir s hξo hs]
    unfold sr2lcpECost
    rw [dif_pos hp]
    show wt lst[p] * sr2lcpCost inst (Sr2lcRd.ofCsr csr) lst[p] _ = _
    rw [← hx]
    congr 2
    split_ifs
    · rw [sr2lcp_fin_sub_cast]; simp [Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hξo]
    · rw [sr2lcp_fin_sub_cast]; simp [Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hξo]
  refine Meets.of_body hP ?_
  rw [hqlo, hqhi, hHBr, hwtp]
  refine (sr2lcpPE_ends (μ := μ') (BUF := BUF) (w := w) (RED := RED) (LV := csr.L_VAL)
    (qlo := csr.lOff (x.1.val * numJ + x.2.1.val)) (qhi := csr.lOff (x.1.val * numJ + x.2.1.val + 1))
    (HBr := HB + (x.2.2.1.val * numJ + x.2.1.val) * (w + 1) * 2 ^ w) (ξo := ξo) (dir := dir)
    (wt := wt x) (sr2lcpHv inst (Sr2lcRd.ofCsr csr) x.2.2.1 x.2.1) b0 (sr2lcpLv μ₀ csr.L_VAL)
    hdir hξo hL1 ?_ ?_ ?_ hbuf ?_ ?_ ?_ hspB hspR ?_ (by omega) hsw hQw
    (hpw x (List.getElem_mem hp)) ?_).mono (by simp only [hqlo, hqhi]; exact le_rfl) ?_
  · intro q hq1 hq2
    obtain ⟨h0, h1⟩ := hlr q (by omega)
    rw [hfrz _ (by omega) (by omega)]
    refine ⟨by simp [sr2lcpLv, Int.toNat_of_nonneg h0], ?_⟩
    simp only [sr2lcpLv]; omega
  · intro j hj n hn
    have : 3 * j * 2 ^ w + n < 3 * (w + 1) * 2 ^ w := by nlinarith
    rw [hfrz _ (by omega) (by omega)]; exact hred j hj n hn
  · intro j hj y hy
    have hy' : y < 2 ^ w := lt_of_lt_of_le hy (Nat.pow_le_pow_right (by norm_num) hj)
    have hjb : j * 2 ^ w + y < (w + 1) * 2 ^ w := by nlinarith
    rw [hfrz _ (by omega) (by omega)]
    have := hhist x.2.2.1 x.2.1 j hj (y : ZMod (2 ^ j))
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hy] at this
    simp only [sr2lcpHv, dif_pos hj]
    rw [← this]; congr 1; ring
  · omega
  · omega
  · omega
  · omega
  · intro s hs
    rw [← hcost s hs]; exact hword s hs
  · rintro σ ⟨h1, h2⟩
    exact ⟨fun s hs => by rw [h1 s hs, hcost s hs], h2⟩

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
# Shared-rows 2.8532298: phase greedy, class candidate totals (`ModSr2LayCoreRamPhaseAcc`)

`sr2lcpAccBody iK`: one pass over the edge table adding each edge's candidate count
`(eOff(v+1) − eOff v) · |L(v', j)|` into `KT[key(cls[τ])]` (edges with `τ < |cls|`).
Args `[EDG, CLS, nb, np, B, KT, E_OFF, L_OFF, numJ]`; temps `9 p, 10 base, 11 τ, 12 key,
13 cand, 14 v', 15 j, 16 v`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

variable {numR numI numJ w nP : ℕ}

/-- The key of an edge's class (meaningful when its tuple index is in range). -/
def sr2lcpKeyE (np B : ℕ) (etup : Sr2lcEdge numR numJ nP → ℕ) (cls : List (ℕ × List ℕ))
    (x : Sr2lcEdge numR numJ nP) : ℕ :=
  sr2lcpKeyOf np B (cls.getD (etup x) (0, []))

/-- The key-table total after the first `n` edges of `lst`. -/
def sr2lcpKT (np B : ℕ) (etup : Sr2lcEdge numR numJ nP → ℕ) (cls : List (ℕ × List ℕ))
    (lst : List (Sr2lcEdge numR numJ nP)) (cand : Sr2lcEdge numR numJ nP → ℕ) (n kk : ℕ) : ℕ :=
  ∑ p ∈ Finset.range n, if h : p < lst.length then
    (if etup lst[p] < cls.length ∧ sr2lcpKeyE np B etup cls lst[p] = kk then cand lst[p] else 0)
  else 0

theorem sr2lcp_card_L {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ} (csr : SrListCsr inst μ)
    (hlr : ∀ p < csr.lOff (numR * numJ),
      0 ≤ μ (csr.L_VAL + p) ∧ μ (csr.L_VAL + p) < ((2 ^ w : ℕ) : ℤ))
    (v' : Fin numR) (jn : Fin numJ) :
    (inst.L v' jn).card = csr.lOff (v'.val * numJ + jn.val + 1) - csr.lOff (v'.val * numJ + jn.val) := by
  have := sr2lcp_sum_L csr hlr v' jn (fun _ => 1)
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Nat.card_Ico] at this
  exact this

theorem sr2lcp_eOff_mono {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) : ∀ a b, a ≤ b → b ≤ numR → csr.eOff a ≤ csr.eOff b := by
  intro a b hab hb
  induction b with
  | zero => have : a = 0 := by omega
            subst this; exact le_rfl
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact (ih (by omega) (by omega)).trans (csr.heOff_mono b (by omega))

/-- `for p < E: if τ_p < |cls| then KT[key] += cand_p`. -/
def sr2lcpAccBody (iK : ℕ) : Stmt :=
  Stmt.for 9 (M (v 0))
    (.set 10 (v 0 +' k 1 +' k 5 *' v 9) ;;
     .set 11 (M (v 10 +' k 4)) ;;
     .ite (v 11 <' M (v 1))
       (.call iK [v 1 +' k 1 +' (k 1 +' v 2) *' v 11, v 2, v 3, v 4] 12 ;;
        .set 14 (M (v 10)) ;; .set 15 (M (v 10 +' k 1)) ;; .set 16 (M (v 10 +' k 2)) ;;
        .set 13 ((M (v 6 +' v 16 +' k 1) -' M (v 6 +' v 16)) *'
          (M (v 7 +' v 14 *' v 8 +' v 15 +' k 1) -' M (v 7 +' v 14 *' v 8 +' v 15))) ;;
        .store (v 5 +' v 12) (M (v 5 +' v 12) +' v 13))
       .skip)

/-- Time of the pass. -/
def sr2lcpAccTime (nb E : ℕ) : ℕ := E * (sr2lcpKeyTime nb + 150) + 10

set_option maxHeartbeats 4000000 in
theorem sr2lcpAcc_meets {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ} (csr : SrListCsr inst μ)
    {lim : Limits} {P : Program} {d iA iK : ℕ}
    {EDG CLS nb np B KT : ℕ} (etup : Sr2lcEdge numR numJ nP → ℕ) (cls : List (ℕ × List ℕ))
    (lst : List (Sr2lcEdge numR numJ nP)) (kt0 : ℕ → ℕ)
    (hP : P[iA]? = some (sr2lcpAccBody iK)) (hPK : P[iK]? = some sr2lcpKeyBody)
    (hlr : ∀ p < csr.lOff (numR * numJ),
      0 ≤ μ (csr.L_VAL + p) ∧ μ (csr.L_VAL + p) < ((2 ^ w : ℕ) : ℤ))
    (hE : μ EDG = (lst.length : ℤ))
    (hEq : ∀ q (hq : q < lst.length),
      μ (EDG + 1 + 5 * q) = ((lst[q]).1.val : ℤ) ∧
      μ (EDG + 1 + 5 * q + 1) = ((lst[q]).2.1.val : ℤ) ∧
      μ (EDG + 1 + 5 * q + 2) = ((lst[q]).2.2.1.val : ℤ) ∧
      μ (EDG + 1 + 5 * q + 3) = ((lst[q]).2.2.2.val : ℤ) ∧
      μ (EDG + 1 + 5 * q + 4) = (etup lst[q] : ℤ))
    (hC : μ CLS = (cls.length : ℤ))
    (hCq : ∀ τ (hτ : τ < cls.length), μ (CLS + 1 + (1 + nb) * τ) = ((cls[τ]).1 : ℤ) ∧
      (cls[τ]).2.length = nb ∧
      ∀ r (hr : r < (cls[τ]).2.length), μ (CLS + 1 + (1 + nb) * τ + 1 + r) = ((cls[τ]).2[r] : ℤ))
    (hcb : ∀ κ ∈ cls, κ.1 < np ∧ ∀ s ∈ κ.2, s < B) (hB : 1 < B)
    (hkt : ∀ kk < np * B ^ nb, μ (KT + kk) = (kt0 kk : ℤ))
    (hbelow : EDG + 1 + 5 * lst.length ≤ KT ∧ CLS + 1 + (1 + nb) * cls.length ≤ KT ∧
      csr.E_OFF + numR + 1 ≤ KT ∧ csr.L_OFF + numR * numJ + 1 ≤ KT)
    (hspK : KT + np * B ^ nb ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hwk : ((np * B ^ (nb + 1) : ℕ) : ℤ) ≤ lim.word)
    (hwc : ∀ kk < np * B ^ nb, ((kt0 kk + ∑ x ∈ lst.toFinset, sr2lcpCandE inst (Sr2lcRd.ofCsr csr) x
      : ℕ) : ℤ) ≤ lim.word)
    (hnd : lst.Nodup) (hEsp : csr.eOff numR ≤ lim.space) (hLsp : csr.lOff (numR * numJ) ≤ lim.space)
    (hd : d + 1 < lim.depth) :
    Meets lim P iA d [(EDG : ℤ), (CLS : ℤ), (nb : ℤ), (np : ℤ), (B : ℤ), (KT : ℤ),
        (csr.E_OFF : ℤ), (csr.L_OFF : ℤ), (numJ : ℤ)] μ (sr2lcpAccTime nb lst.length) fun _ μ' =>
      (∀ kk < np * B ^ nb, μ' (KT + kk) = ((kt0 kk + sr2lcpKT np B etup cls lst
        (sr2lcpCandE inst (Sr2lcRd.ofCsr csr)) lst.length kk : ℕ) : ℤ)) ∧
      ∀ a, (a < KT ∨ KT + np * B ^ nb ≤ a) → μ' a = μ a := by
  refine Meets.of_body hP ?_
  unfold sr2lcpAccBody sr2lcpAccTime
  set E := lst.length with hEdef
  set NK := np * B ^ nb with hNK
  set cand := sr2lcpCandE inst (Sr2lcRd.ofCsr csr) with hcand
  set args : List ℤ := [(EDG : ℤ), (CLS : ℤ), (nb : ℤ), (np : ℤ), (B : ℤ), (KT : ℤ),
    (csr.E_OFF : ℤ), (csr.L_OFF : ℤ), (numJ : ℤ)] with hargs
  obtain ⟨hbE, hbC, hbO, hbL⟩ := hbelow
  have hle : ∀ a : ℕ, a ≤ lim.space → ((a : ℕ) : ℤ) ≤ lim.word :=
    fun a ha => le_trans (by exact_mod_cast ha) hsw
  have hNKs : NK ≤ np * B ^ (nb + 1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  -- the total candidate count bounds every partial sum
  set tot := ∑ x ∈ lst.toFinset, cand x with htot
  have hcand_le : ∀ p (hp : p < E), cand lst[p] ≤ tot := fun p hp =>
    Finset.single_le_sum (f := cand) (fun _ _ => Nat.zero_le _) (List.mem_toFinset.mpr (List.getElem_mem hp))
  have hsumE : ∑ p ∈ Finset.range E, (if h : p < lst.length then cand lst[p] else 0) = tot := by
    rw [htot, List.sum_toFinset _ hnd, Finset.sum_range]
    rw [← Fin.sum_univ_fun_getElem lst cand]
    exact Finset.sum_congr rfl fun i _ => by rw [dif_pos i.isLt]
  have hKT_le : ∀ n ≤ E, ∀ kk, sr2lcpKT np B etup cls lst cand n kk ≤ tot := by
    intro n hn kk
    rw [← hsumE]
    unfold sr2lcpKT
    refine le_trans (Finset.sum_le_sum fun p _ => ?_) (Finset.sum_le_sum_of_subset
      (Finset.range_subset_range.mpr hn))
    split_ifs <;> simp
  have hKT_succ : ∀ n (hn : n < E) kk, sr2lcpKT np B etup cls lst cand (n + 1) kk =
      sr2lcpKT np B etup cls lst cand n kk +
        (if etup lst[n] < cls.length ∧ sr2lcpKeyE np B etup cls lst[n] = kk then cand lst[n]
          else 0) := by
    intro n hn kk
    unfold sr2lcpKT
    rw [Finset.sum_range_succ, dif_pos hn]
  let I (j : ℕ) (σ : State) : Prop :=
    (∀ r < 9, σ.loc r = frame args r) ∧
    (∀ kk < NK, σ.mem (KT + kk) = ((kt0 kk + sr2lcpKT np B etup cls lst cand j kk : ℕ) : ℤ)) ∧
    ∀ a, (a < KT ∨ KT + NK ≤ a) → σ.mem a = μ a
  have hEs : E ≤ lim.space := by omega
  refine Ends.for I E (sr2lcpKeyTime nb + 140)
    ⟨fun r hr => by simp [Function.update_of_ne (show r ≠ 9 by omega)],
     fun kk hk => by simp [hkt kk hk, sr2lcpKT], fun _ _ => rfl⟩ ?_ (fun σ _ h => ⟨h.2.1, h.2.2⟩) ?_
    (hle _ hEs) (by
      simp only [Expr.cost]
      have := Nat.mul_le_mul_left E (show 1 + 1 + (sr2lcpKeyTime nb + 140) + 7 ≤ sr2lcpKeyTime nb + 150
        by omega)
      omega)
  · rintro j ⟨lj, μj⟩ hj h9 ⟨hl, hkj, hout⟩
    dsimp only at hl hkj hout h9
    have hmj : ∀ a < KT, μj a = μ a := fun a ha => hout a (Or.inl ha)
    have e : ∀ r (hr : r < 9), lj r = args.getD r 0 := fun r hr => hl r hr
    have e0 : lj 0 = EDG := by simpa [hargs] using e 0 (by omega)
    have e1 : lj 1 = CLS := by simpa [hargs] using e 1 (by omega)
    have e2 : lj 2 = nb := by simpa [hargs] using e 2 (by omega)
    have e3 : lj 3 = np := by simpa [hargs] using e 3 (by omega)
    have e4 : lj 4 = B := by simpa [hargs] using e 4 (by omega)
    have e5 : lj 5 = KT := by simpa [hargs] using e 5 (by omega)
    have e6 : lj 6 = csr.E_OFF := by simpa [hargs] using e 6 (by omega)
    have e7 : lj 7 = csr.L_OFF := by simpa [hargs] using e 7 (by omega)
    have e8 : lj 8 = numJ := by simpa [hargs] using e 8 (by omega)
    set x := lst[j] with hx
    obtain ⟨m0, m1, m2, m3, m4⟩ := hEq j hj
    rw [← hx] at m0 m1 m2 m3 m4
    have h5j : 5 * j + 5 ≤ 5 * E := by omega
    refine sr_setThen ((EDG + 1 + 5 * j : ℕ) : ℤ) ?_
      (sr_gv_addN (sr_gv_addN (sr_gv_var e0) (sr_gv_const (c := 1) (by omega)) (hle _ (by omega)))
        (sr_gv_mulN (a := 5) (b := j) (sr_gv_const (by omega)) (sr_gv_var h9) (hle _ (by omega)))
        (hle _ (by omega))) (by light_time)
    set l1 := Function.update lj 10 ((EDG + 1 + 5 * j : ℕ) : ℤ) with hl1
    have g10 : ∀ c : ℕ, c ≤ 4 → SrGives lim ⟨l1, μj⟩ (v 10 +' k c) ((EDG + 1 + 5 * j + c : ℕ) : ℤ) :=
      fun c hc => sr_gv_addN (a := EDG + 1 + 5 * j) (sr_gv_var (by simp [hl1])) (sr_gv_const (by omega)) (hle _ (by omega))
    refine sr_setThen ((etup x : ℕ) : ℤ) ?_
      (sr_gv_load (g10 4 (by omega)) (by omega) (by show μj _ = _; rw [hmj _ (by omega), m4]))
      (by light_time)
    set l2 := Function.update l1 11 ((etup x : ℕ) : ℤ) with hl2
    have hCLS : μj CLS = (cls.length : ℤ) := by rw [hmj _ (by omega), hC]
    refine Ends.ite (sr2lcpKeyTime nb + 120) ⟨trivial, ⟨trivial, by simp [hl2, hl1, e1]; try omega,
        by simp [hl2, hl1, e1]; try omega⟩⟩ (fun hcnd => ?_) (fun hcnd => ?_) (by light_time)
    · -- τ in range
      have hτ : etup x < cls.length := by
        simp [Cond.Holds, Expr.val, hl2, hl1, e1, hCLS] at hcnd; exact_mod_cast hcnd
      set κ := cls[etup x] with hκ
      have hκm : κ ∈ cls := List.getElem_mem hτ
      obtain ⟨hpop, hdig⟩ := hcb κ hκm
      obtain ⟨c0, clen, cdig⟩ := hCq (etup x) hτ
      rw [← hκ] at c0 clen cdig
      have hCB : CLS + 1 + (1 + nb) * etup x + 1 + nb ≤ KT := by
        have : (1 + nb) * etup x + (1 + nb) ≤ (1 + nb) * cls.length := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hτ
        omega
      have hKM := sr2lcpKey_meets (lim := lim) (P := P) (d := d + 1) (iK := iK) (μ := μj)
        (CB := CLS + 1 + (1 + nb) * etup x) (nb := nb) (np := np) (B := B) κ hPK clen hpop hB hdig
        (by rw [hmj _ (by omega), c0])
        (fun r hr => by
          rw [hmj _ (by omega)]
          have := cdig r (by omega)
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
          exact this)
        (by omega) hsw hwk
      have gCB : SrGives lim ⟨l2, μj⟩ (v 1 +' k 1 +' (k 1 +' v 2) *' v 11)
          ((CLS + 1 + (1 + nb) * etup x : ℕ) : ℤ) :=
        sr_gv_addN (sr_gv_addN (sr_gv_var (by simp [hl2, hl1, e1])) (sr_gv_const (c := 1) (by omega))
          (hle _ (by omega)))
          (sr_gv_mulN (sr_gv_addN (sr_gv_const (c := 1) (by omega)) (sr_gv_var (by simp [hl2, hl1, e2]))
            (hle _ (by omega))) (sr_gv_var (by simp [hl2])) (hle _ (by omega))) (hle _ (by omega))
      refine Ends.callThen hKM (fun r μ' hR => ?_)
        ⟨by simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
            exact ⟨gCB.1, (sr_gv_var (w := (nb : ℤ)) (by simp [hl2, hl1, e2])).1,
              (sr_gv_var (w := (np : ℤ)) (by simp [hl2, hl1, e3])).1,
              (sr_gv_var (w := (B : ℤ)) (by simp [hl2, hl1, e4])).1⟩,
         by simp only [List.map_cons, List.map_nil, gCB.2]
            simp [Expr.val, hl2, hl1, e2, e3, e4]⟩ (by omega)
        (by simp only [List.map_cons, List.map_nil, Expr.cost, List.sum_cons, List.sum_nil]; omega)
      obtain ⟨hr, hμ'⟩ := hR
      subst hr
      rw [hμ']
      set key := sr2lcpKeyOf np B κ with hkey
      have hkeyE : sr2lcpKeyE np B etup cls x = key := by
        simp [sr2lcpKeyE, hkey, hκ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hτ]
      have hkNK : key < NK := by
        have := sr2lcp_keyOf_lt (np := np) (B := B) (κ := κ) hpop hB hdig
        rw [clen] at this; exact this
      set l3 := Function.update l2 12 (key : ℤ) with hl3
      have g10' : ∀ c : ℕ, c ≤ 4 → SrGives lim ⟨l3, μj⟩ (v 10 +' k c) ((EDG + 1 + 5 * j + c : ℕ) : ℤ) :=
        fun c hc => sr_gv_addN (a := EDG + 1 + 5 * j) (sr_gv_var (by simp [hl3, hl2, hl1]))
          (sr_gv_const (by omega)) (hle _ (by omega))
      refine sr_setThen ((x.1.val : ℕ) : ℤ) ?_ (sr_gv_load (sr_gv_var
        (w := ((EDG + 1 + 5 * j : ℕ) : ℤ)) (by simp [hl3, hl2, hl1]))
        (by omega) (by show μj _ = _; rw [hmj _ (by omega), m0])) (by light_time)
      set l4 := Function.update l3 14 ((x.1.val : ℕ) : ℤ) with hl4
      refine sr_setThen ((x.2.1.val : ℕ) : ℤ) ?_ (sr_gv_load (sr_gv_addN (a := EDG + 1 + 5 * j) (sr_gv_var
        (by simp [hl4, hl3, hl2, hl1])) (sr_gv_const (c := 1) (by omega)) (hle _ (by omega)))
        (by omega) (by show μj _ = _; rw [hmj _ (by omega), m1])) (by light_time)
      set l5 := Function.update l4 15 ((x.2.1.val : ℕ) : ℤ) with hl5
      refine sr_setThen ((x.2.2.1.val : ℕ) : ℤ) ?_ (sr_gv_load (sr_gv_addN (a := EDG + 1 + 5 * j) (sr_gv_var
        (by simp [hl5, hl4, hl3, hl2, hl1])) (sr_gv_const (c := 2) (by omega)) (hle _ (by omega)))
        (by omega) (by show μj _ = _; rw [hmj _ (by omega), m2])) (by light_time)
      set l6 := Function.update l5 16 ((x.2.2.1.val : ℕ) : ℤ) with hl6
      -- candidate count
      have hv := x.2.2.1.isLt
      have hv' := x.1.isLt
      have hjn := x.2.1.isLt
      obtain ⟨hL1, hL2⟩ := sr2lcp_lOff_le_L csr x.1 x.2.1
      have hidx : x.1.val * numJ + x.2.1.val + 1 ≤ numR * numJ := by nlinarith
      have hEo := csr.heOff_mono x.2.2.1.val hv
      have hEm1 := csr.heOff_mem (x.2.2.1.val + 1) (by omega)
      have hEm0 := csr.heOff_mem x.2.2.1.val (by omega)
      have hLm1 := csr.hlOff_mem (x.1.val * numJ + x.2.1.val + 1) hidx
      have hLm0 := csr.hlOff_mem (x.1.val * numJ + x.2.1.val) (by omega)
      have hcx : cand x = (csr.eOff (x.2.2.1.val + 1) - csr.eOff x.2.2.1.val) *
          (csr.lOff (x.1.val * numJ + x.2.1.val + 1) - csr.lOff (x.1.val * numJ + x.2.1.val)) := by
        simp only [hcand, sr2lcpCandE, Sr2lcRd.ofCsr]; rw [sr2lcp_card_L csr hlr]
      have hcxt : cand x ≤ tot := hcand_le j hj
      have hwt := hwc key hkNK
      have hEOs : csr.E_OFF + numR + 1 ≤ lim.space := by omega
      have hLOs : csr.L_OFF + numR * numJ + 1 ≤ lim.space := by omega
      have gE1 : SrGives lim ⟨l6, μj⟩ (M (v 6 +' v 16 +' k 1)) ((csr.eOff (x.2.2.1.val + 1) : ℕ) : ℤ) :=
        sr_gv_load (sr_gv_addN (a := csr.E_OFF + x.2.2.1.val) (b := 1)
          (sr_gv_addN (a := csr.E_OFF) (b := x.2.2.1.val)
          (sr_gv_var (by simp [hl6, hl5, hl4, hl3, hl2, hl1, e6]))
          (sr_gv_var (by simp [hl6])) (hle _ (by omega))) (sr_gv_const (c := 1) (by omega))
          (hle _ (by omega))) (by omega) (by show μj _ = _; rw [hmj _ (by omega), ← hEm1, Nat.add_assoc])
      have gE0 : SrGives lim ⟨l6, μj⟩ (M (v 6 +' v 16)) ((csr.eOff x.2.2.1.val : ℕ) : ℤ) :=
        sr_gv_load (sr_gv_addN (a := csr.E_OFF) (b := x.2.2.1.val)
          (sr_gv_var (by simp [hl6, hl5, hl4, hl3, hl2, hl1, e6]))
          (sr_gv_var (by simp [hl6])) (hle _ (by omega))) (by omega)
          (by show μj _ = _; rw [hmj _ (by omega), ← hEm0])
      have gLa : SrGives lim ⟨l6, μj⟩ (v 7 +' v 14 *' v 8 +' v 15)
          ((csr.L_OFF + x.1.val * numJ + x.2.1.val : ℕ) : ℤ) :=
        sr_gv_addN (sr_gv_addN (sr_gv_var (by simp [hl6, hl5, hl4, hl3, hl2, hl1, e7]))
          (sr_gv_mulN (sr_gv_var (by simp [hl6, hl5, hl4])) (sr_gv_var (by simp [hl6, hl5, hl4, hl3, hl2, hl1, e8]))
            (hle _ (by omega))) (hle _ (by omega))) (sr_gv_var (by simp [hl6, hl5]))
          (hle _ (by omega))
      have gL1 : SrGives lim ⟨l6, μj⟩ (M (v 7 +' v 14 *' v 8 +' v 15 +' k 1))
          ((csr.lOff (x.1.val * numJ + x.2.1.val + 1) : ℕ) : ℤ) :=
        sr_gv_load (sr_gv_addN gLa (sr_gv_const (c := 1) (by omega)) (hle _ (by omega)))
          (by omega) (by show μj _ = _; rw [hmj _ (by omega), ← hLm1]; congr 1; omega)
      have gL0 : SrGives lim ⟨l6, μj⟩ (M (v 7 +' v 14 *' v 8 +' v 15))
          ((csr.lOff (x.1.val * numJ + x.2.1.val) : ℕ) : ℤ) :=
        sr_gv_load gLa (by omega) (by show μj _ = _; rw [hmj _ (by omega), ← hLm0]; congr 1; ring)
      have heO_le : csr.eOff (x.2.2.1.val + 1) ≤ lim.space :=
        (sr2lcp_eOff_mono csr _ _ (by omega) le_rfl).trans hEsp
      have hlO_le : csr.lOff (x.1.val * numJ + x.2.1.val + 1) ≤ lim.space :=
        (sr2lcp_lOff_mono csr _ _ hidx le_rfl).trans hLsp
      have gC : SrGives lim ⟨l6, μj⟩ ((M (v 6 +' v 16 +' k 1) -' M (v 6 +' v 16)) *'
          (M (v 7 +' v 14 *' v 8 +' v 15 +' k 1) -' M (v 7 +' v 14 *' v 8 +' v 15)))
          ((cand x : ℕ) : ℤ) := by
        rw [hcx]
        exact sr_gv_mulN (sr_gv_subN gE1 gE0 hEo (hle _ (by omega)))
          (sr_gv_subN gL1 gL0 hL1 (hle _ (by omega))) (by rw [← hcx]; push_cast at hwt ⊢; omega)
      refine sr_setThen ((cand x : ℕ) : ℤ) ?_ gC (by light_time)
      set l7 := Function.update l6 13 ((cand x : ℕ) : ℤ) with hl7
      have gK : SrGives lim ⟨l7, μj⟩ (v 5 +' v 12) ((KT + key : ℕ) : ℤ) :=
        sr_gv_addN (sr_gv_var (by simp [hl7, hl6, hl5, hl4, hl3, hl2, hl1, e5]))
          (sr_gv_var (by simp [hl7, hl6, hl5, hl4, hl3])) (hle _ (by omega))
      have hKTj1 := hKT_le (j + 1) (by omega) key
      have hsucc := hKT_succ j hj key
      rw [if_pos ⟨hτ, hkeyE⟩, ← hx] at hsucc
      refine sr_store (KT + key) _ ?_ ⟨gK, sr_gv_addN (sr_gv_load gK (by omega) (hkj key hkNK))
        (sr_gv_var (w := ((cand x : ℕ) : ℤ)) (by simp [hl7])) (by
          have := hKT_le (j + 1) (by omega) key
          rw [hsucc] at this; push_cast at hwt ⊢; omega), by omega⟩
        (by light_time)
      refine ⟨by simp [hl7, hl6, hl5, hl4, hl3, hl2, hl1, h9], fun r hr => ?_, fun kk hk => ?_,
        fun a ha => ?_⟩
      · simp [hl7, hl6, hl5, hl4, hl3, hl2, hl1, Function.update_of_ne (show r ≠ 9 by omega),
          Function.update_of_ne (show r ≠ 10 by omega), Function.update_of_ne (show r ≠ 11 by omega),
          Function.update_of_ne (show r ≠ 12 by omega), Function.update_of_ne (show r ≠ 13 by omega),
          Function.update_of_ne (show r ≠ 14 by omega), Function.update_of_ne (show r ≠ 15 by omega),
          Function.update_of_ne (show r ≠ 16 by omega), hl r hr]
      · dsimp only
        by_cases hkk : kk = key
        · subst hkk; rw [Function.update_self, hsucc]; push_cast; ring
        · rw [Function.update_of_ne (by omega), hkj kk hk, hKT_succ j hj kk,
            if_neg (fun (h : etup lst[j] < cls.length ∧ sr2lcpKeyE np B etup cls lst[j] = kk) =>
              hkk (by rw [← h.2, ← hx, hkeyE]))]; rfl
      · dsimp only; rw [Function.update_of_ne (by omega)]; exact hout a ha
    · -- τ out of range
      have hτ : ¬ etup x < cls.length := by
        intro h; apply hcnd
        simp [Cond.Holds, Expr.val, hl2, hl1, e1, hCLS]; exact_mod_cast h
      refine Ends.skip ⟨by simp [hl2, hl1, h9], fun r hr => ?_, fun kk hk => ?_, fun a ha => ?_⟩
      · simp [hl2, hl1, Function.update_of_ne (show r ≠ 9 by omega),
          Function.update_of_ne (show r ≠ 10 by omega), Function.update_of_ne (show r ≠ 11 by omega),
          hl r hr]
      · dsimp only; rw [hkj kk hk, hKT_succ j hj kk, if_neg (fun h => hτ h.1)]; rfl
      · exact hout a ha
  · rintro j ⟨lj, μj⟩ _ _ ⟨hl, _, hout⟩
    dsimp only at hl hout
    have e0 : lj 0 = EDG := by simpa [hargs] using hl 0 (by omega)
    exact ⟨⟨trivial, by simp [Expr.val, e0], by simp [Expr.val, e0]; omega⟩,
      by simp [Expr.val, e0, hout EDG (Or.inl (by omega)), hE]⟩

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
# W16(a) affine kind RAM, class tests: generic coordinate laws (`ModSr2LayAffineKindRamQOLaw`)

Prefix `sr2lakqo`. Generic in `nd, rad` (no layout):

* `sr2lakqo_res_eq`: the residue mod `r ∣ rad` of a free digit is uniform (`1/r`);
* coordinates `Sr2lakqoC` (value `Y`, digit set `S`, law `W`, radix `r`, mass `M`) and the
  predicate `Sr2lakqoGood` (values `< r`, `Y` reads only `S`, `meanQ([Y = x]) · M = W.ev x`);
* **`sr2lakqo_prod`**: for pairwise disjoint good coordinates, the joint law is the product;
* mixed radix: `sr2lakqoEnc`, `sr2lakqo_dec_enc`, `sr2lakqo_enc_dec`, `sr2lakqo_sum_dec`;
* **`sr2lakqo_law`**: `meanQ([T(Y) = σ]) · Π M = Σ_{v < Π r} [T(Dec v) = σ] · Π_k W_k.ev(v_k)`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Res

variable {nd rad : ℕ}

/-- A free digit's residue mod `r ∣ rad` moves by one under the increment. -/
theorem sr2lakqo_inc_res (hrad : 0 < rad) {r : ℕ} (hr : r ∣ rad) (i₀ : Fin nd)
    (φ : Fin nd → Fin rad) :
    (((sr2lakqrInc hrad i₀ φ i₀).val : ℕ) : ZMod r) = ((φ i₀).val : ZMod r) + 1 := by
  simp only [sr2lakqrInc, Function.update_self]
  rw [← ZMod.natCast_mod _ r, Nat.mod_mod_of_dvd _ hr, ZMod.natCast_mod]
  push_cast; ring

/-- **Residue law**: the residue mod `r ∣ rad` of a free digit is uniform. -/
theorem sr2lakqo_res_eq (hrad : 0 < rad) {r : ℕ} [NeZero r] (hr : r ∣ rad) (pre : List ℕ)
    (hlen : pre.length ≤ nd) (hlt : ∀ x ∈ pre, x < rad) {i₀ : Fin nd}
    (hi₀ : pre.length ≤ i₀.val) (t : ZMod r) :
    sr2lakrMeanQ (fun φ : Fin nd → Fin rad =>
      if (((φ i₀).val : ℕ) : ZMod r) = t then (1 : ℚ) else 0) pre = 1 / r := by
  set G : (Fin nd → Fin rad) → ZMod r := fun φ => (((φ i₀).val : ℕ) : ZMod r) with hGdef
  have hG : ∀ φ, G (sr2lakqrInc hrad i₀ φ) = G φ + 1 := fun φ => sr2lakqo_inc_res hrad hr i₀ φ
  change sr2lakrMeanQ (fun φ => if G φ = t then (1 : ℚ) else 0) pre = 1 / r
  set E := sr2lceExt nd rad pre with hE
  set m : ZMod r → ℚ := fun u => ∑ φ ∈ E, if G φ = u then (1 : ℚ) else 0 with hm
  have hstep : ∀ u, m u = m (u - 1) := by
    intro u
    simp only [hm]
    refine sum_nbij' (sr2lakqrDec hrad i₀) (sr2lakqrInc hrad i₀)
      (fun φ hφ => sr2lakqr_dec_mem hrad pre hlen hi₀ hφ)
      (fun φ hφ => sr2lakqr_inc_mem hrad pre hlen hi₀ hφ)
      (fun φ _ => sr2lakqr_inc_dec hrad i₀ φ) (fun φ _ => sr2lakqr_dec_inc hrad i₀ φ) ?_
    intro φ _
    have e : G φ = G (sr2lakqrDec hrad i₀ φ) + 1 := by
      rw [← hG, sr2lakqr_inc_dec]
    rw [e]
    by_cases h : G (sr2lakqrDec hrad i₀ φ) = u - 1
    · rw [if_pos h, if_pos (by rw [h]; ring)]
    · rw [if_neg h, if_neg (by intro h'; exact h (by rw [← h']; ring))]
  have hk : ∀ (k : ℕ) (u : ZMod r), m u = m (u - (k : ZMod r)) := by
    intro k
    induction k with
    | zero => intro u; simp
    | succ k ih =>
      intro u
      rw [ih u, hstep (u - (k : ZMod r))]
      congr 1; push_cast; ring
  have hconst : ∀ u, m u = m t := by
    intro u
    have e : u = t - (((t - u).val : ℕ) : ZMod r) := by
      rw [ZMod.natCast_zmod_val]; ring
    rw [e, ← hk]
  have htot : ∑ u : ZMod r, m u = (E.card : ℚ) := by
    simp only [hm]
    rw [sum_comm]
    rw [card_eq_sum_ones, Nat.cast_sum]
    refine sum_congr rfl fun φ _ => ?_
    rw [sum_ite_eq]; simp
  rw [sum_congr rfl fun u _ => hconst u, sum_const, card_univ, ZMod.card, nsmul_eq_mul] at htot
  have hc := sr2lakqg_card_pos hrad pre hlen hlt
  unfold sr2lakrMeanQ
  rw [← hE]
  change m t / (E.card : ℚ) = 1 / r
  rw [← htot]
  have hr0 : (r : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne r
  have : m t ≠ 0 := by
    intro h0; rw [h0] at htot; rw [mul_zero] at htot; rw [← htot] at hc; simp at hc
  field_simp

/-- **Residue law, natural form**: for `x < r`, `meanQ([φ i₀ % r = x]) = 1/r` (free digit). -/
theorem sr2lakqo_res_nat (hrad : 0 < rad) {r : ℕ} (hr0 : 0 < r) (hr : r ∣ rad) (pre : List ℕ)
    (hlen : pre.length ≤ nd) (hlt : ∀ x ∈ pre, x < rad) {i₀ : Fin nd}
    (hi₀ : pre.length ≤ i₀.val) {x : ℕ} (hx : x < r) :
    sr2lakrMeanQ (fun φ : Fin nd → Fin rad => if (φ i₀).val % r = x then (1 : ℚ) else 0) pre =
      1 / r := by
  haveI : NeZero r := ⟨by omega⟩
  have h := sr2lakqo_res_eq hrad hr pre hlen hlt hi₀ (x : ZMod r)
  rw [← h]
  congr 1; funext φ
  congr 1
  apply propext
  rw [← ZMod.natCast_mod, ZMod.natCast_eq_natCast_iff']
  rw [Nat.mod_mod, Nat.mod_eq_of_lt hx]

end Res

/-! ## Coordinates and the product law -/

/-- A local coordinate: value `Y`, digit set `S`, law `W`, radix `r`, mass `M`. -/
structure Sr2lakqoC (nd rad : ℕ) where
  Y : (Fin nd → Fin rad) → ℕ
  S : Finset ℕ
  W : Sr2lakqbOm
  r : ℕ
  M : ℕ

/-- A good coordinate at prefix `pre`. -/
def Sr2lakqoGood {nd rad : ℕ} (pre : List ℕ) (c : Sr2lakqoC nd rad) : Prop :=
  0 < c.r ∧ (∀ φ, c.Y φ < c.r) ∧ Sr2lakqgDep c.S c.Y ∧
    ∀ x < c.r, sr2lakrMeanQ (fun φ => if c.Y φ = x then (1 : ℚ) else 0) pre * c.M = c.W.ev x

section Prod

variable {nd rad : ℕ}

/-- The values of a coordinate list. -/
def sr2lakqoVals (cs : List (Sr2lakqoC nd rad)) (φ : Fin nd → Fin rad) : List ℕ :=
  cs.map fun c => c.Y φ

/-- The value list reads only the union of the digit sets. -/
theorem sr2lakqo_vals_congr (pre : List ℕ) (cs : List (Sr2lakqoC nd rad))
    (hg : ∀ c ∈ cs, Sr2lakqoGood pre c) {φ ψ : Fin nd → Fin rad}
    (h : ∀ c ∈ cs, ∀ i : Fin nd, i.val ∈ c.S → φ i = ψ i) :
    sr2lakqoVals cs φ = sr2lakqoVals cs ψ := by
  unfold sr2lakqoVals
  exact List.map_congr_left fun c hc => (hg c hc).2.2.1 φ ψ (h c hc)

/-- **The product law** of pairwise disjoint good coordinates. -/
theorem sr2lakqo_prod (hrad : 0 < rad) (pre : List ℕ) (hlen : pre.length ≤ nd)
    (hlt : ∀ x ∈ pre, x < rad) (cs : List (Sr2lakqoC nd rad))
    (hg : ∀ c ∈ cs, Sr2lakqoGood pre c) (hd : cs.Pairwise fun a b => Disjoint a.S b.S)
    (w : List ℕ) (hw : List.Forall₂ (fun c x => x < c.r) cs w) :
    sr2lakrMeanQ (fun φ => if sr2lakqoVals cs φ = w then (1 : ℚ) else 0) pre *
        ((cs.map fun c => c.M).prod : ℚ) =
      ((List.zipWith (fun c x => c.W.ev x) cs w).prod : ℚ) := by
  induction hw with
  | nil =>
    simp only [sr2lakqoVals, List.map_nil, if_true, List.prod_nil, List.zipWith_nil_left]
    rw [sr2lakqg_mean_const hrad pre hlen hlt]; norm_num
  | @cons c x cs' w' hx hw' ih =>
    have hgc := hg c (by simp)
    have hg' : ∀ c' ∈ cs', Sr2lakqoGood pre c' := fun c' hc' => hg c' (by simp [hc'])
    rw [List.pairwise_cons] at hd
    have hfun : (fun φ => if sr2lakqoVals (c :: cs') φ = x :: w' then (1 : ℚ) else 0) =
        fun φ => (if c.Y φ = x then (1 : ℚ) else 0) *
          (if sr2lakqoVals cs' φ = w' then (1 : ℚ) else 0) := by
      funext φ
      simp only [sr2lakqoVals, List.map_cons, List.cons.injEq]
      by_cases h1 : c.Y φ = x <;> by_cases h2 : cs'.map (fun c => c.Y φ) = w' <;> simp [h1, h2]
    rw [hfun, sr2lakqg_mean_mul hrad pre hlen hlt (fun i : Fin nd => i.val ∈ c.S)
      (fun φ => if c.Y φ = x then (1 : ℚ) else 0)
      (fun φ => if sr2lakqoVals cs' φ = w' then (1 : ℚ) else 0)
      (fun φ ψ h => by rw [hgc.2.2.1 φ ψ h])
      (fun φ ψ h => by
        rw [sr2lakqo_vals_congr pre cs' hg' (φ := φ) (ψ := ψ) fun c' hc' i hi =>
          h i fun hi' => (disjoint_left.1 (hd.1 c' hc') hi') hi])]
    simp only [List.map_cons, List.prod_cons, List.zipWith_cons_cons, Nat.cast_mul]
    rw [← ih hg' hd.2]
    have := hgc.2.2.2 x hx
    rw [← this]
    ring

end Prod

/-! ## Mixed radix -/

/-- Mixed-radix encoding, low coordinate first. -/
def sr2lakqoEnc : List ℕ → List ℕ → ℕ
  | [], _ => 0
  | _ :: _, [] => 0
  | r :: rs, x :: xs => x + r * sr2lakqoEnc rs xs

theorem sr2lakqo_dec_enc (rs w : List ℕ) (hw : List.Forall₂ (fun r x => x < r) rs w) :
    sr2lakqbDec rs (sr2lakqoEnc rs w) = w ∧ sr2lakqoEnc rs w < rs.prod := by
  induction hw with
  | nil => simp [sr2lakqbDec, sr2lakqoEnc]
  | @cons r x rs' w' hx _ ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hr : 0 < r := by omega
    simp only [sr2lakqoEnc, sr2lakqbDec, List.prod_cons]
    refine ⟨?_, ?_⟩
    · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.add_mul_div_left _ _ hr,
        Nat.div_eq_of_lt hx, zero_add, ih1]
    · have : sr2lakqoEnc rs' w' + 1 ≤ rs'.prod := ih2
      nlinarith

theorem sr2lakqo_enc_dec (rs : List ℕ) (v : ℕ) (hv : v < rs.prod) :
    sr2lakqoEnc rs (sr2lakqbDec rs v) = v := by
  induction rs generalizing v with
  | nil => simp [sr2lakqoEnc] at hv ⊢; omega
  | cons r rs ih =>
    simp only [List.prod_cons] at hv
    have hr : 0 < r := by
      rcases Nat.eq_zero_or_pos r with h | h
      · simp [h] at hv
      · exact h
    simp only [sr2lakqbDec, sr2lakqoEnc]
    rw [ih (v / r) (by rw [Nat.div_lt_iff_lt_mul hr]; linarith [mul_comm r rs.prod])]
    exact Nat.mod_add_div v r

theorem sr2lakqo_dec_lt (rs : List ℕ) (hrs : ∀ r ∈ rs, 0 < r) (v : ℕ) :
    List.Forall₂ (fun r x => x < r) rs (sr2lakqbDec rs v) := by
  induction rs generalizing v with
  | nil => exact List.Forall₂.nil
  | cons r rs ih =>
    exact List.Forall₂.cons (Nat.mod_lt _ (hrs r (by simp)))
      (ih (fun r' h => hrs r' (by simp [h])) _)

/-- Summing over the codes picks the code of `w`. -/
theorem sr2lakqo_sum_dec (rs w : List ℕ) (hw : List.Forall₂ (fun r x => x < r) rs w)
    (f : ℕ → ℚ) :
    ∑ v ∈ range rs.prod, (if w = sr2lakqbDec rs v then f v else 0) = f (sr2lakqoEnc rs w) := by
  obtain ⟨h1, h2⟩ := sr2lakqo_dec_enc rs w hw
  rw [sum_eq_single (sr2lakqoEnc rs w)]
  · rw [if_pos h1.symm]
  · intro v hv hne
    rw [if_neg]
    intro h
    apply hne
    rw [h, sr2lakqo_enc_dec rs v (mem_range.1 hv)]
  · intro h; exact absurd (mem_range.2 h2) h

/-! ## The block law -/

theorem sr2lakqo_forall2_map {nd rad : ℕ} (cs : List (Sr2lakqoC nd rad)) (w : List ℕ) :
    List.Forall₂ (fun r x => x < r) (cs.map fun c => c.r) w ↔
      List.Forall₂ (fun c x => x < c.r) cs w := by
  rw [List.forall₂_map_left_iff]

/-- **The block law**: for pairwise disjoint good coordinates and a table `T`,
`meanQ([T(Y) = σ]) · Π M = Σ_{v < Π r} [T(Dec v) = σ] · Π_k W_k.ev(v_k)`. -/
theorem sr2lakqo_law {nd rad : ℕ} (hrad : 0 < rad) (pre : List ℕ) (hlen : pre.length ≤ nd)
    (hlt : ∀ x ∈ pre, x < rad) (cs : List (Sr2lakqoC nd rad))
    (hg : ∀ c ∈ cs, Sr2lakqoGood pre c) (hd : cs.Pairwise fun a b => Disjoint a.S b.S)
    (T : List ℕ → ℕ) (σ : ℕ) :
    sr2lakrMeanQ (fun φ => if T (sr2lakqoVals cs φ) = σ then (1 : ℚ) else 0) pre *
        ((cs.map fun c => c.M).prod : ℚ) =
      ((∑ v ∈ range (cs.map fun c => c.r).prod,
        if T (sr2lakqbDec (cs.map fun c => c.r) v) = σ then
          (List.zipWith Sr2lakqbOm.ev (cs.map fun c => c.W)
            (sr2lakqbDec (cs.map fun c => c.r) v)).prod
        else 0 : ℕ) : ℚ) := by
  set rs := cs.map fun c => c.r with hrs
  have hrpos : ∀ r ∈ rs, 0 < r := by
    intro r hr
    rw [hrs, List.mem_map] at hr
    obtain ⟨c, hc, rfl⟩ := hr
    exact (hg c hc).1
  have hbox : ∀ φ, List.Forall₂ (fun r x => x < r) rs (sr2lakqoVals cs φ) := by
    intro φ
    rw [hrs, sr2lakqo_forall2_map]
    unfold sr2lakqoVals
    rw [List.forall₂_map_right_iff]
    exact List.forall₂_same.2 fun c hc => (hg c hc).2.1 φ
  have hpt : ∀ φ, (if T (sr2lakqoVals cs φ) = σ then (1 : ℚ) else 0) =
      ∑ v ∈ range rs.prod, (if T (sr2lakqbDec rs v) = σ then (1 : ℚ) else 0) *
        (if sr2lakqoVals cs φ = sr2lakqbDec rs v then (1 : ℚ) else 0) := by
    intro φ
    have := sr2lakqo_sum_dec rs (sr2lakqoVals cs φ) (hbox φ)
      (fun v => if T (sr2lakqbDec rs v) = σ then (1 : ℚ) else 0)
    rw [sr2lakqo_dec_enc rs _ (hbox φ) |>.1] at this
    rw [← this]
    refine sum_congr rfl fun v _ => ?_
    split_ifs <;> simp
  simp_rw [hpt]
  rw [sr2lakqg_mean_sum, sum_mul]
  push_cast
  refine sum_congr rfl fun v _ => ?_
  rw [sr2lakqg_mean_smul]
  split_ifs with hT
  · rw [one_mul]
    have hf2 : List.Forall₂ (fun c x => x < c.r) cs (sr2lakqbDec rs v) :=
      (sr2lakqo_forall2_map cs _).1 (sr2lakqo_dec_lt rs hrpos v)
    rw [sr2lakqo_prod hrad pre hlen hlt cs hg hd _ hf2, List.zipWith_map_left, List.map_zipWith]
  · simp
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
# W16(a) affine kind RAM, class tests: the local coordinates of a block (`ModSr2LayAffineKindRamQBCs`)

Prefix `sr2lakqb`. The coordinate list `sr2lakqbCs lay τ pre β` (generic coordinates
`Sr2lakqoC`) whose laws, radices and masses are `sr2lakqbWs`, `sr2lakqbRs` and `BDen`
(`sr2lakqb_cs_W`, `sr2lakqb_cs_r`, `sr2lakqb_cs_M`), and the values of the coordinates at a digit
vector (`sr2lakqb_val_*`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Cs

variable (lay : Sr2lakLay)

/-- Frame coordinate: the residue mod `r` of digit `idx`. -/
def sr2lakqbFrC (pre : List ℕ) (r idx : ℕ) : Sr2lakqoC (sr2lagND lay) (sr2lagRad lay) where
  Y φ := sr2lagD φ idx % r
  S := {idx}
  W := sr2lakqbDig pre (sr2lagRad lay) r idx
  r := r
  M := sr2lagRad lay

/-- Constant coordinate `x` (radix `r`, mass `w`). -/
def sr2lakqbCstC (x r w : ℕ) : Sr2lakqoC (sr2lagND lay) (sr2lagRad lay) where
  Y _ := x
  S := ∅
  W := .pt x w
  r := r
  M := w

/-- Row coordinate: the linear form `c0 + Σ_{i<d} c_i · (digit (base + i) % 17)`. -/
def sr2lakqbRowC (pre : List ℕ) (c0 : ZMod 17) (c : ℕ → ZMod 17) (base d : ℕ) :
    Sr2lakqoC (sr2lagND lay) (sr2lagRad lay) where
  Y φ := (c0 + ∑ i ∈ range d, c i * sr2lagF17 φ (base + i)).val
  S := Finset.Ico base (base + d)
  W := sr2lakqbForm pre c0 ((List.range d).map fun i => (c i, base + i))
  r := 17
  M := 17

/-- The coordinates of one frame. -/
def sr2lakqbFrCs (pre : List ℕ) (n base : ℕ) : List (Sr2lakqoC (sr2lagND lay) (sr2lagRad lay)) :=
  (List.range (n + 1)).map fun j =>
    sr2lakqbFrC lay pre (if j = 0 then Nat.factorial n else 272) (base + j)

/-- An aliased frame: constants `0` of mass `rad`. -/
def sr2lakqbAlC (n : ℕ) : List (Sr2lakqoC (sr2lagND lay) (sr2lagRad lay)) :=
  (List.range (n + 1)).map fun j =>
    sr2lakqbCstC lay 0 (if j = 0 then Nat.factorial n else 272) (sr2lagRad lay)

/-- The `J_c` coordinate. -/
def sr2lakqbJC (τ : Sr2lagTb) (pre : List ℕ) (β c : ℕ) : Sr2lakqoC (sr2lagND lay) (sr2lagRad lay) :=
  if lay.off (·.nJ) β + c < lay.dX then
    sr2lakqbCstC lay (sr2lakqbV τ.dx (lay.off (·.nJ) β + c)).val 17 17
  else sr2lakqbRowC lay pre
    (sr2lagSPd lay τ.lsR (lay.off (·.nJ) β + c - lay.dX) -
      sr2lagSPd lay τ.lsD (lay.off (·.nJ) β + c - lay.dX))
    (sr2lakqbV τ.dx) (sr2lagOffT lay + (lay.off (·.nJ) β + c - lay.dX) * lay.dX) lay.dX

/-- **The coordinates of block `β`** at base tuple `τ` and prefix `pre`. -/
def sr2lakqbCs (τ : Sr2lagTb) (pre : List ℕ) (β : ℕ) :
    List (Sr2lakqoC (sr2lagND lay) (sr2lagRad lay)) :=
  sr2lakqbFrCs lay pre (lay.ty β).nF (sr2lagFFix lay τ.lsR β) ++
    (if τ.lsD = τ.lsR then sr2lakqbAlC lay (lay.ty β).nF
      else sr2lakqbFrCs lay pre (lay.ty β).nF (sr2lagFFix lay τ.lsD β)) ++
    [sr2lakqbCstC lay (if τ.lsD = τ.lsR then 1 else 0) 2 1] ++
    sr2lakqbFrCs lay pre (lay.ty β).nO (sr2lagOFix lay β (sr2lagKap (lay := lay) τ.lsR τ.ltR β)) ++
    (if sr2lagKap (lay := lay) τ.lsD τ.ltD β = sr2lagKap (lay := lay) τ.lsR τ.ltR β then
        sr2lakqbAlC lay (lay.ty β).nO
      else sr2lakqbFrCs lay pre (lay.ty β).nO
        (sr2lagOFix lay β (sr2lagKap (lay := lay) τ.lsD τ.ltD β))) ++
    [sr2lakqbCstC lay (if sr2lagKap (lay := lay) τ.lsD τ.ltD β =
      sr2lagKap (lay := lay) τ.lsR τ.ltR β then 1 else 0) 2 1] ++
    (List.range (lay.ty β).nF).map (fun q =>
      sr2lakqbRowC lay pre 0 (sr2lakqbV τ.dx) ((lay.off (·.nF) β + q) * lay.dX) lay.dX) ++
    (List.range (lay.ty β).ap).map (fun c =>
      sr2lakqbCstC lay (sr2lakqbApb lay τ.lsR β c - sr2lakqbApb lay τ.lsD β c).val 17 1) ++
    (List.range (lay.ty β).tp).map (fun c =>
      sr2lakqbCstC lay (sr2lakqbTpb lay τ.ltR β c - sr2lakqbTpb lay τ.ltD β c).val 17 1) ++
    (List.range (lay.ty β).nJ).map (fun c => sr2lakqbJC lay τ pre β c) ++
    (List.range (lay.ty β).rho).map (fun r =>
      sr2lakqbRowC lay pre 0 (sr2lakqbPw lay τ) (sr2lagOffP lay +
        (lay.off (·.rho) β + r) * lay.dIn) lay.dIn)

/-! ## Laws, radices, masses -/

theorem sr2lakqb_range_succ_map {α : Type*} (n : ℕ) (f : ℕ → α) :
    (List.range (n + 1)).map f = f 0 :: (List.range n).map fun j => f (j + 1) := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]; rfl

theorem sr2lakqb_cs_W (τ : Sr2lagTb) (pre : List ℕ) (β : ℕ) :
    (sr2lakqbCs lay τ pre β).map (fun c => c.W) = sr2lakqbWs lay τ pre β := by
  unfold sr2lakqbCs sr2lakqbWs
  simp only [List.map_append, List.map_map, List.map_cons, List.map_nil]
  have hJ : (List.range (lay.ty β).nJ).map ((fun c => c.W) ∘ fun c => sr2lakqbJC lay τ pre β c) =
      (List.range (lay.ty β).nJ).map (fun c =>
        if lay.off (·.nJ) β + c < lay.dX then
          Sr2lakqbOm.pt (sr2lakqbV τ.dx (lay.off (·.nJ) β + c)).val 17
        else sr2lakqbForm pre (sr2lagSPd lay τ.lsR (lay.off (·.nJ) β + c - lay.dX) -
            sr2lagSPd lay τ.lsD (lay.off (·.nJ) β + c - lay.dX))
          (sr2lakqbJcs lay τ (lay.off (·.nJ) β + c))) := by
    refine List.map_congr_left fun c _ => ?_
    simp only [Function.comp_apply, sr2lakqbJC]
    split_ifs <;> rfl
  rw [hJ]
  split_ifs <;> simp [sr2lakqbAlC, sr2lakqbFrCs, sr2lakqbFrW, sr2lakqbFrC, sr2lakqbCstC,
    sr2lakqbRowC, Function.comp_def, List.map_const', sr2lakqbEcs, sr2lakqbPcs] <;> rfl

theorem sr2lakqb_frcs_r (pre : List ℕ) (n base : ℕ) :
    (sr2lakqbFrCs lay pre n base).map (fun c => c.r) = sr2lakqbFrR n := by
  unfold sr2lakqbFrCs sr2lakqbFrR
  rw [List.map_map, sr2lakqb_range_succ_map]
  simp [sr2lakqbFrC, Function.comp_def, List.map_const']

theorem sr2lakqb_alc_r (n : ℕ) :
    (sr2lakqbAlC lay n).map (fun c => c.r) = sr2lakqbFrR n := by
  unfold sr2lakqbAlC sr2lakqbFrR
  rw [List.map_map, sr2lakqb_range_succ_map]
  simp [sr2lakqbCstC, Function.comp_def, List.map_const']

theorem sr2lakqb_cs_r (τ : Sr2lagTb) (pre : List ℕ) (β : ℕ) :
    (sr2lakqbCs lay τ pre β).map (fun c => c.r) = sr2lakqbRs (lay.ty β) := by
  have hJ : (List.range (lay.ty β).nJ).map ((fun c => c.r) ∘ fun c => sr2lakqbJC lay τ pre β c) =
      List.replicate (lay.ty β).nJ 17 := by
    rw [List.eq_replicate_iff]
    refine ⟨by simp, fun b hb => ?_⟩
    simp only [List.mem_map, List.mem_range, Function.comp_apply] at hb
    obtain ⟨c, _, rfl⟩ := hb
    unfold sr2lakqbJC
    split_ifs <;> rfl
  unfold sr2lakqbCs sr2lakqbRs
  simp only [List.map_append, List.map_map, List.map_cons, List.map_nil]
  rw [hJ]
  have e1 : ((if τ.lsD = τ.lsR then sr2lakqbAlC lay (lay.ty β).nF
      else sr2lakqbFrCs lay pre (lay.ty β).nF (sr2lagFFix lay τ.lsD β)).map fun c => c.r) =
      sr2lakqbFrR (lay.ty β).nF := by
    split_ifs
    · exact sr2lakqb_alc_r lay _
    · exact sr2lakqb_frcs_r lay _ _ _
  have e2 : ((if sr2lagKap (lay := lay) τ.lsD τ.ltD β = sr2lagKap (lay := lay) τ.lsR τ.ltR β then
        sr2lakqbAlC lay (lay.ty β).nO
      else sr2lakqbFrCs lay pre (lay.ty β).nO
        (sr2lagOFix lay β (sr2lagKap (lay := lay) τ.lsD τ.ltD β))).map fun c => c.r) =
      sr2lakqbFrR (lay.ty β).nO := by
    split_ifs
    · exact sr2lakqb_alc_r lay _
    · exact sr2lakqb_frcs_r lay _ _ _
  rw [e1, e2, sr2lakqb_frcs_r, sr2lakqb_frcs_r]
  simp only [Function.comp_def, sr2lakqbRowC, sr2lakqbCstC, List.map_const', List.append_assoc,
    List.replicate_append_replicate, List.cons_append, List.nil_append]
  simp only [List.length_range]

theorem sr2lakqb_frcs_M (pre : List ℕ) (n base : ℕ) :
    ((sr2lakqbFrCs lay pre n base).map (fun c => c.M)).prod = sr2lagRad lay ^ (n + 1) := by
  unfold sr2lakqbFrCs
  simp [sr2lakqbFrC, Function.comp_def, List.map_const', List.prod_replicate]

theorem sr2lakqb_alc_M (n : ℕ) :
    ((sr2lakqbAlC lay n).map (fun c => c.M)).prod = sr2lagRad lay ^ (n + 1) := by
  unfold sr2lakqbAlC
  simp [sr2lakqbCstC, Function.comp_def, List.map_const', List.prod_replicate]

theorem sr2lakqb_cs_M (τ : Sr2lagTb) (pre : List ℕ) (β : ℕ) :
    ((sr2lakqbCs lay τ pre β).map (fun c => c.M)).prod = sr2lakqBDen lay β := by
  have hJ : (List.range (lay.ty β).nJ).map ((fun c => c.M) ∘ fun c => sr2lakqbJC lay τ pre β c) =
      List.replicate (lay.ty β).nJ 17 := by
    rw [List.eq_replicate_iff]
    refine ⟨by simp, fun b hb => ?_⟩
    simp only [List.mem_map, List.mem_range, Function.comp_apply] at hb
    obtain ⟨c, _, rfl⟩ := hb
    unfold sr2lakqbJC
    split_ifs <;> rfl
  have e1 : ((if τ.lsD = τ.lsR then sr2lakqbAlC lay (lay.ty β).nF
      else sr2lakqbFrCs lay pre (lay.ty β).nF (sr2lagFFix lay τ.lsD β)).map fun c => c.M).prod =
      sr2lagRad lay ^ ((lay.ty β).nF + 1) := by
    split_ifs
    · exact sr2lakqb_alc_M lay _
    · exact sr2lakqb_frcs_M lay _ _ _
  have e2 : ((if sr2lagKap (lay := lay) τ.lsD τ.ltD β = sr2lagKap (lay := lay) τ.lsR τ.ltR β then
        sr2lakqbAlC lay (lay.ty β).nO
      else sr2lakqbFrCs lay pre (lay.ty β).nO
        (sr2lagOFix lay β (sr2lagKap (lay := lay) τ.lsD τ.ltD β))).map fun c => c.M).prod =
      sr2lagRad lay ^ ((lay.ty β).nO + 1) := by
    split_ifs
    · exact sr2lakqb_alc_M lay _
    · exact sr2lakqb_frcs_M lay _ _ _
  unfold sr2lakqbCs
  simp only [List.map_append, List.prod_append]
  rw [e1, e2, sr2lakqb_frcs_M, sr2lakqb_frcs_M]
  simp only [List.map_map]
  rw [hJ]
  simp only [List.map_map, Function.comp_def, sr2lakqbRowC, sr2lakqbCstC, List.map_const',
    List.prod_replicate, List.length_range, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, one_pow, mul_one]
  unfold sr2lakqBDen
  ring

end Cs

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
# W16(a) affine kind RAM, class tests: the table identity (`ModSr2LayAffineKindRamQBTab`)

Prefix `sr2lakqb`. The values of the local coordinates at a digit vector (`sr2lakqb_v*`) and
**`sr2lakqb_tab`**: `Tab (vals φ) = CF_β + CO_β` (`sr2lsecCF`, `sr2lsecCO`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Seg

theorem sr2lakqb_getD_seg {α : Type*} (l1 l2 : List α) (d : α) (k n : ℕ)
    (hn : n = l1.length + k) : (l1 ++ l2).getD n d = l2.getD k d := by
  rw [List.getD_append_right _ _ _ _ (by omega)]
  congr 1; omega

theorem sr2lakqb_getD_map_range {α : Type*} (n j : ℕ) (f : ℕ → α) (d : α) (h : j < n) :
    ((List.range n).map f).getD j d = f j := by
  rw [List.getD_eq_getElem _ _ (by simpa using h)]; simp

end Seg

section Vals

variable (lay : Sr2lakLay) (τ : Sr2lagTb) (pre : List ℕ) (β : ℕ) (φ : Sr2lakDig lay)

theorem sr2lakqb_len_frcs (n b : ℕ) : (sr2lakqbFrCs lay pre n b).length = n + 1 := by
  simp [sr2lakqbFrCs]

theorem sr2lakqb_len_alc (n : ℕ) : (sr2lakqbAlC lay n).length = n + 1 := by
  simp [sr2lakqbAlC]

theorem sr2lakqb_len_ite (p : Prop) [Decidable p] (n b : ℕ) :
    (if p then sr2lakqbAlC lay n else sr2lakqbFrCs lay pre n b).length = n + 1 := by
  split_ifs
  · exact sr2lakqb_len_alc lay n
  · exact sr2lakqb_len_frcs lay pre n b

/-- Side goals: list lengths and offsets. -/
syntax "qb_len" : tactic
macro_rules
  | `(tactic| qb_len) => `(tactic| (simp only [List.length_append, List.length_map, List.length_range, List.length_cons, List.length_nil, sr2lakqb_len_frcs, sr2lakqb_len_alc, sr2lakqb_len_ite, sr2lakqbOFD, sr2lakqbOFl, sr2lakqbOOR, sr2lakqbOOD, sr2lakqbOOl, sr2lakqbOE, sr2lakqbOIn] <;> omega))

/-- The value list as an append of its segments. -/
theorem sr2lakqb_vals_eq : sr2lakqoVals (sr2lakqbCs lay τ pre β) φ =
    (sr2lakqbFrCs lay pre (lay.ty β).nF (sr2lagFFix lay τ.lsR β)).map (fun c => c.Y φ) ++
    (if τ.lsD = τ.lsR then sr2lakqbAlC lay (lay.ty β).nF
      else sr2lakqbFrCs lay pre (lay.ty β).nF (sr2lagFFix lay τ.lsD β)).map (fun c => c.Y φ) ++
    [if τ.lsD = τ.lsR then 1 else 0] ++
    (sr2lakqbFrCs lay pre (lay.ty β).nO
      (sr2lagOFix lay β (sr2lagKap (lay := lay) τ.lsR τ.ltR β))).map (fun c => c.Y φ) ++
    (if sr2lagKap (lay := lay) τ.lsD τ.ltD β = sr2lagKap (lay := lay) τ.lsR τ.ltR β then
        sr2lakqbAlC lay (lay.ty β).nO
      else sr2lakqbFrCs lay pre (lay.ty β).nO
        (sr2lagOFix lay β (sr2lagKap (lay := lay) τ.lsD τ.ltD β))).map (fun c => c.Y φ) ++
    [if sr2lagKap (lay := lay) τ.lsD τ.ltD β = sr2lagKap (lay := lay) τ.lsR τ.ltR β then 1 else 0] ++
    (List.range (lay.ty β).nF).map (fun q =>
      (sr2lakqbRowC lay pre 0 (sr2lakqbV τ.dx) ((lay.off (·.nF) β + q) * lay.dX) lay.dX).Y φ) ++
    (List.range (lay.ty β).ap).map (fun c =>
      (sr2lakqbApb lay τ.lsR β c - sr2lakqbApb lay τ.lsD β c).val) ++
    (List.range (lay.ty β).tp).map (fun c =>
      (sr2lakqbTpb lay τ.ltR β c - sr2lakqbTpb lay τ.ltD β c).val) ++
    (List.range (lay.ty β).nJ).map (fun c => (sr2lakqbJC lay τ pre β c).Y φ) ++
    (List.range (lay.ty β).rho).map (fun r =>
      (sr2lakqbRowC lay pre 0 (sr2lakqbPw lay τ) (sr2lagOffP lay +
        (lay.off (·.rho) β + r) * lay.dIn) lay.dIn).Y φ) := by
  unfold sr2lakqoVals sr2lakqbCs
  simp only [List.map_append, List.map_map, List.map_cons, List.map_nil, Function.comp_def]
  rfl

theorem sr2lakqb_v_fr (j : ℕ) (hj : j ≤ (lay.ty β).nF) :
    (sr2lakqoVals (sr2lakqbCs lay τ pre β) φ).getD j 0 =
      sr2lagD φ (sr2lagFFix lay τ.lsR β + j) % (if j = 0 then Nat.factorial (lay.ty β).nF else 272) := by
  rw [sr2lakqb_vals_eq]
  repeat rw [List.getD_append _ _ _ _ (by qb_len)]
  unfold sr2lakqbFrCs
  rw [List.map_map, sr2lakqb_getD_map_range _ _ _ _ (by omega)]
  rfl


/-- Peel the value list down to the segment at offset `k` of the prefix `l1`. -/
syntax "qb_peel" : tactic
macro_rules
  | `(tactic| qb_peel) => `(tactic| (rw [sr2lakqb_vals_eq]; repeat (rw [List.getD_append]; swap; qb_len)))

theorem sr2lakqb_v_fd (h : τ.lsD ≠ τ.lsR) (n j : ℕ) (hj : j ≤ (lay.ty β).nF)
    (hn : n = sr2lakqbOFD (lay.ty β) + j) :
    (sr2lakqoVals (sr2lakqbCs lay τ pre β) φ).getD n 0 =
      sr2lagD φ (sr2lagFFix lay τ.lsD β + j) % (if j = 0 then Nat.factorial (lay.ty β).nF else 272) := by
  subst hn
  qb_peel
  rw [sr2lakqb_getD_seg _ _ _ j _ (by qb_len), if_neg h]
  unfold sr2lakqbFrCs
  rw [List.map_map, sr2lakqb_getD_map_range _ _ _ _ (by omega)]
  rfl

theorem sr2lakqb_v_fl (n : ℕ) (hn : n = sr2lakqbOFl (lay.ty β)) :
    (sr2lakqoVals (sr2lakqbCs lay τ pre β) φ).getD n 0 = if τ.lsD = τ.lsR then 1 else 0 := by
  subst hn
  qb_peel
  rw [sr2lakqb_getD_seg _ _ _ 0 _ (by qb_len)]
  rfl

theorem sr2lakqb_v_or (n j : ℕ) (hj : j ≤ (lay.ty β).nO) (hn : n = sr2lakqbOOR (lay.ty β) + j) :
    (sr2lakqoVals (sr2lakqbCs lay τ pre β) φ).getD n 0 =
      sr2lagD φ (sr2lagOFix lay β (sr2lagKap (lay := lay) τ.lsR τ.ltR β) + j) %
        (if j = 0 then Nat.factorial (lay.ty β).nO else 272) := by
  subst hn
  qb_peel
  rw [sr2lakqb_getD_seg _ _ _ j _ (by qb_len)]
  unfold sr2lakqbFrCs
  rw [List.map_map, sr2lakqb_getD_map_range _ _ _ _ (by omega)]
  rfl

theorem sr2lakqb_v_od (h : sr2lagKap (lay := lay) τ.lsD τ.ltD β ≠ sr2lagKap (lay := lay) τ.lsR τ.ltR β)
    (n j : ℕ) (hj : j ≤ (lay.ty β).nO) (hn : n = sr2lakqbOOD (lay.ty β) + j) :
    (sr2lakqoVals (sr2lakqbCs lay τ pre β) φ).getD n 0 =
      sr2lagD φ (sr2lagOFix lay β (sr2lagKap (lay := lay) τ.lsD τ.ltD β) + j) %
        (if j = 0 then Nat.factorial (lay.ty β).nO else 272) := by
  subst hn
  qb_peel
  rw [sr2lakqb_getD_seg _ _ _ j _ (by qb_len), if_neg h]
  unfold sr2lakqbFrCs
  rw [List.map_map, sr2lakqb_getD_map_range _ _ _ _ (by omega)]
  rfl

theorem sr2lakqb_v_ol (n : ℕ) (hn : n = sr2lakqbOOl (lay.ty β)) :
    (sr2lakqoVals (sr2lakqbCs lay τ pre β) φ).getD n 0 =
      if sr2lagKap (lay := lay) τ.lsD τ.ltD β = sr2lagKap (lay := lay) τ.lsR τ.ltR β then 1 else 0 := by
  subst hn
  qb_peel
  rw [sr2lakqb_getD_seg _ _ _ 0 _ (by qb_len)]
  rfl

theorem sr2lakqb_v_e (n q : ℕ) (hq : q < (lay.ty β).nF) (hn : n = sr2lakqbOE (lay.ty β) + q) :
    (sr2lakqoVals (sr2lakqbCs lay τ pre β) φ).getD n 0 =
      (sr2lakqbRowC lay pre 0 (sr2lakqbV τ.dx) ((lay.off (·.nF) β + q) * lay.dX) lay.dX).Y φ := by
  subst hn
  qb_peel
  rw [sr2lakqb_getD_seg _ _ _ q _ (by qb_len), sr2lakqb_getD_map_range _ _ _ _ hq]

theorem sr2lakqb_v_ap (n c : ℕ) (hc : c < (lay.ty β).ap) (hn : n = sr2lakqbOIn (lay.ty β) + c) :
    (sr2lakqoVals (sr2lakqbCs lay τ pre β) φ).getD n 0 =
      (sr2lakqbApb lay τ.lsR β c - sr2lakqbApb lay τ.lsD β c).val := by
  subst hn
  qb_peel
  rw [sr2lakqb_getD_seg _ _ _ c _ (by qb_len), sr2lakqb_getD_map_range _ _ _ _ hc]

theorem sr2lakqb_v_tp (n c : ℕ) (hc : c < (lay.ty β).tp)
    (hn : n = sr2lakqbOIn (lay.ty β) + (lay.ty β).ap + c) :
    (sr2lakqoVals (sr2lakqbCs lay τ pre β) φ).getD n 0 =
      (sr2lakqbTpb lay τ.ltR β c - sr2lakqbTpb lay τ.ltD β c).val := by
  subst hn
  qb_peel
  rw [sr2lakqb_getD_seg _ _ _ c _ (by qb_len), sr2lakqb_getD_map_range _ _ _ _ hc]

theorem sr2lakqb_v_j (n c : ℕ) (hc : c < (lay.ty β).nJ)
    (hn : n = sr2lakqbOIn (lay.ty β) + (lay.ty β).ap + (lay.ty β).tp + c) :
    (sr2lakqoVals (sr2lakqbCs lay τ pre β) φ).getD n 0 = (sr2lakqbJC lay τ pre β c).Y φ := by
  subst hn
  qb_peel
  rw [sr2lakqb_getD_seg _ _ _ c _ (by qb_len), sr2lakqb_getD_map_range _ _ _ _ hc]

theorem sr2lakqb_v_po (n r : ℕ) (hr : r < (lay.ty β).rho)
    (hn : n = sr2lakqbOIn (lay.ty β) + (lay.ty β).ap + (lay.ty β).tp + (lay.ty β).nJ + r) :
    (sr2lakqoVals (sr2lakqbCs lay τ pre β) φ).getD n 0 =
      (sr2lakqbRowC lay pre 0 (sr2lakqbPw lay τ) (sr2lagOffP lay +
        (lay.off (·.rho) β + r) * lay.dIn) lay.dIn).Y φ := by
  subst hn
  qb_peel
  rw [sr2lakqb_getD_seg _ _ _ r _ (by qb_len), sr2lakqb_getD_map_range _ _ _ _ hr]


theorem sr2lakqb_perm_mod (n d q : ℕ) : sr2lagPerm n (d % Nat.factorial n) q = sr2lagPerm n d q := by
  unfold sr2lagPerm; rw [Nat.mod_mod]

theorem sr2lakqb_aff_mod (d : ℕ) : sr2lagAff (d % 272) = sr2lagAff d := by
  unfold sr2lagAff
  have h1 : d % 272 % 16 = d % 16 := by omega
  have h2 : d % 272 / 16 % 17 = d / 16 % 17 := by omega
  refine Prod.ext (Units.ext ?_) ?_
  · simp only [ZMod.coe_unitOfCoprime, h1]
  · simp only [h2]

theorem sr2lakqb_dfr (j : ℕ) (hj : j ≤ (lay.ty β).nF) (hj0 : j ≠ 0) :
    sr2lagAff ((sr2lakqoVals (sr2lakqbCs lay τ pre β) φ).getD j 0) =
      sr2lagAff (sr2lagD φ (sr2lagFFix lay τ.lsR β + j)) := by
  rw [sr2lakqb_v_fr lay τ pre β φ j hj, if_neg hj0, sr2lakqb_aff_mod]

/-- The `E` shift from its coordinate. -/
theorem sr2lakqb_E_eq (q : ℕ) (hq : q < (lay.ty β).nF) :
    (((sr2lakqoVals (sr2lakqbCs lay τ pre β) φ).getD (sr2lakqbOE (lay.ty β) + q) 0 : ℕ) :
      ZMod 17) = sr2ltbrE φ τ β q := by
  rw [sr2lakqb_v_e lay τ pre β φ _ q hq rfl]
  simp only [sr2lakqbRowC, ZMod.natCast_zmod_val, zero_add]
  unfold sr2ltbrE
  rw [← Fin.sum_univ_eq_sum_range (fun i => sr2lakqbV τ.dx i *
    sr2lagF17 φ ((lay.off (·.nF) β + q) * lay.dX + i))]
  refine sum_congr rfl fun i _ => ?_
  unfold sr2lagE sr2lagVec sr2lakqbV
  ring

/-- **The fixed table identity.** -/
theorem sr2lakqb_tabF : sr2lakqbTabF (lay.ty β) (sr2lakqoVals (sr2lakqbCs lay τ pre β) φ) =
    sr2lsecCF φ τ β := by
  unfold sr2lakqbTabF sr2lsecCF
  simp only []
  rw [sr2lakqb_v_fl lay τ pre β φ _ rfl]
  refine sum_congr rfl fun q hq => ?_
  have hq' := mem_range.1 hq
  rw [sr2lakqb_v_fr lay τ pre β φ 0 (Nat.zero_le _), sr2lakqb_dfr lay τ pre β φ (1 + q) (by omega)
    (by omega), sr2lakqb_E_eq lay τ pre β φ q hq']
  simp only [if_true, add_zero, sr2lakqb_perm_mod]
  unfold sr2lagFSlot sr2lagFOri
  by_cases h : τ.lsD = τ.lsR
  · simp only [h, if_true, sr2lakqb_dfr lay τ pre β φ (1 + q) (by omega) (by omega),
      sr2lakqb_v_fr lay τ pre β φ 0 (Nat.zero_le _), add_zero, if_true, sr2lakqb_perm_mod]
    rw [show sr2lagFFix lay τ.lsR β + (1 + q) = sr2lagFFix lay τ.lsR β + 1 + q by ring]
  · have h10 : ¬ ((0 : ℕ) = 1) := by omega
    simp only [h, if_false, h10]
    rw [sr2lakqb_v_fd lay τ pre β φ h _ 0 (Nat.zero_le _) (by simp),
      sr2lakqb_v_fd lay τ pre β φ h _ (1 + q) (by omega) (by unfold sr2lakqbOFD; ring)]
    simp only [if_true, add_zero, sr2lakqb_perm_mod, show 1 + q ≠ 0 by omega, if_false,
      sr2lakqb_aff_mod]
    rw [show sr2lagFFix lay τ.lsR β + (1 + q) = sr2lagFFix lay τ.lsR β + 1 + q by ring,
      show sr2lagFFix lay τ.lsD β + (1 + q) = sr2lagFFix lay τ.lsD β + 1 + q by ring]



/-- The `J` input from its coordinate. -/
theorem sr2lakqb_J_eq (c : ℕ) :
    (((sr2lakqbJC lay τ pre β c).Y φ : ℕ) : ZMod 17) =
      sr2lagJ φ 0 (sr2lagSPd lay τ.lsR) β c +
        sr2lagJ φ (sr2lagVec lay.dX τ.dx) (fun _ => 0) β c - sr2lagJ φ 0 (sr2lagSPd lay τ.lsD) β c := by
  unfold sr2lakqbJC sr2lagJ sr2lagM
  split_ifs with hm
  · simp only [sr2lakqbCstC, ZMod.natCast_zmod_val, Pi.zero_apply, zero_add, sub_zero]
    rfl
  · simp only [sr2lakqbRowC, ZMod.natCast_zmod_val, mul_zero, sum_const_zero, add_zero,
      Pi.zero_apply, zero_add]
    have e : ∑ i : Fin lay.dX, sr2lagT φ (lay.off (·.nJ) β + c - lay.dX) i * sr2lagVec lay.dX τ.dx i =
        ∑ i ∈ range lay.dX, sr2lakqbV τ.dx i * sr2lagF17 φ (sr2lagOffT lay +
          (lay.off (·.nJ) β + c - lay.dX) * lay.dX + i) := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => sr2lakqbV τ.dx i * sr2lagF17 φ (sr2lagOffT lay +
          (lay.off (·.nJ) β + c - lay.dX) * lay.dX + i))]
      refine sum_congr rfl fun i _ => ?_
      unfold sr2lagT sr2lagVec sr2lakqbV
      ring
    rw [e]; ring


/-- The pure input from its coordinate. -/
theorem sr2lakqb_PO_eq (r : ℕ) :
    (((sr2lakqbRowC lay pre 0 (sr2lakqbPw lay τ) (sr2lagOffP lay +
        (lay.off (·.rho) β + r) * lay.dIn) lay.dIn).Y φ : ℕ) : ZMod 17) =
      sr2lagPout φ 0 0 (sr2lagLabCoord lay τ.lsR τ.ltR) β r +
        sr2lagPout φ (sr2lagVec lay.dX τ.dx) (sr2lagVec lay.dZ τ.dk) (fun _ => 0) β r -
        sr2lagPout φ 0 0 (sr2lagLabCoord lay τ.lsD τ.ltD) β r := by
  simp only [sr2lakqbRowC, ZMod.natCast_zmod_val, zero_add]
  unfold sr2lagPout
  simp only [Pi.zero_apply, mul_zero, sum_const_zero, zero_add, add_zero]
  set K := lay.AP + lay.SP + lay.RL + (lay.TP + lay.RT) with hK
  have hd : lay.dIn = lay.dX + (lay.dZ + K) := by
    rw [hK]; unfold Sr2lakLay.dIn; ring
  set B := sr2lagOffP lay + (lay.off (·.rho) β + r) * lay.dIn with hB
  rw [sum_congr (show range lay.dIn = range (lay.dX + (lay.dZ + K)) by rw [hd]) fun _ _ => rfl,
    sum_range_add, sum_range_add]
  have h1 : ∑ x ∈ range lay.dX, sr2lakqbPw lay τ x * sr2lagF17 φ (B + x) =
      ∑ i : Fin lay.dX, sr2lagP φ β r i * sr2lagVec lay.dX τ.dx i := by
    rw [← Fin.sum_univ_eq_sum_range (fun x => sr2lakqbPw lay τ x * sr2lagF17 φ (B + x))]
    refine sum_congr rfl fun i _ => ?_
    unfold sr2lakqbPw sr2lagP sr2lagVec sr2lakqbV
    rw [if_pos i.isLt, hB]; ring
  have h2 : ∑ x ∈ range lay.dZ, sr2lakqbPw lay τ (lay.dX + x) * sr2lagF17 φ (B + (lay.dX + x)) =
      ∑ i : Fin lay.dZ, sr2lagP φ β r (lay.dX + i) * sr2lagVec lay.dZ τ.dk i := by
    rw [← Fin.sum_univ_eq_sum_range (fun x => sr2lakqbPw lay τ (lay.dX + x) *
      sr2lagF17 φ (B + (lay.dX + x)))]
    refine sum_congr rfl fun i _ => ?_
    unfold sr2lakqbPw sr2lagP sr2lagVec sr2lakqbV
    rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left, hB]; ring
  have h3 : ∑ x ∈ range K, sr2lakqbPw lay τ (lay.dX + (lay.dZ + x)) *
        sr2lagF17 φ (B + (lay.dX + (lay.dZ + x))) =
      ∑ c ∈ range K, sr2lagP φ β r (lay.dX + lay.dZ + c) * sr2lagLabCoord lay τ.lsR τ.ltR c -
        ∑ c ∈ range K, sr2lagP φ β r (lay.dX + lay.dZ + c) * sr2lagLabCoord lay τ.lsD τ.ltD c := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    unfold sr2lakqbPw sr2lagP
    rw [if_neg (by omega), if_neg (by omega),
      show lay.dX + (lay.dZ + x) - lay.dX - lay.dZ = x by omega, hB,
      show sr2lagOffP lay + (lay.off (·.rho) β + r) * lay.dIn + (lay.dX + (lay.dZ + x)) =
        sr2lagOffP lay + (lay.off (·.rho) β + r) * lay.dIn + (lay.dX + lay.dZ + x) by ring]
    ring
  rw [h1, h2, h3]; ring

/-- **The omitted site shift** from the coordinates. -/
theorem sr2lakqb_EO_eq (q : ℕ) :
    sr2lakqbEO (lay.ty β) (sr2lakqoVals (sr2lakqbCs lay τ pre β) φ) q = sr2lsecEO φ τ β q := by
  unfold sr2lakqbEO sr2lsecEO sr2lagVis sr2lagOH sr2lagLoc
  rw [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun c hc => ?_
  rw [← mul_add, ← mul_sub]
  congr 1
  have hc' := mem_range.1 hc
  unfold Sr2lakTy.nIn at hc'
  unfold sr2lagInp
  by_cases h1 : c < (lay.ty β).ap
  · simp only [h1, if_true]
    rw [sr2lakqb_v_ap lay τ pre β φ _ c h1 rfl, ZMod.natCast_zmod_val]
    unfold sr2lakqbApb; simp only [add_zero]
  by_cases h2 : c < (lay.ty β).ap + (lay.ty β).tp
  · simp only [h1, h2, if_true, if_false]
    rw [sr2lakqb_v_tp lay τ pre β φ _ (c - (lay.ty β).ap) (by omega) (by omega),
      ZMod.natCast_zmod_val]
    unfold sr2lakqbTpb; simp only [add_zero]
  by_cases h3 : c < (lay.ty β).ap + (lay.ty β).tp + (lay.ty β).nJ
  · simp only [h1, h2, h3, if_true, if_false]
    rw [sr2lakqb_v_j lay τ pre β φ _ (c - (lay.ty β).ap - (lay.ty β).tp) (by omega) (by omega),
      sr2lakqb_J_eq]
  · simp only [h1, h2, h3, if_false]
    rw [sr2lakqb_v_po lay τ pre β φ _ (c - (lay.ty β).ap - (lay.ty β).tp - (lay.ty β).nJ)
      (by omega) (by omega), sr2lakqb_PO_eq]

theorem sr2lakqb_dor (j : ℕ) (hj : j ≤ (lay.ty β).nO) (hj0 : j ≠ 0) :
    sr2lagAff ((sr2lakqoVals (sr2lakqbCs lay τ pre β) φ).getD (sr2lakqbOOR (lay.ty β) + j) 0) =
      sr2lagAff (sr2lagD φ (sr2lagOFix lay β (sr2lagKap (lay := lay) τ.lsR τ.ltR β) + j)) := by
  rw [sr2lakqb_v_or lay τ pre β φ _ j hj rfl, if_neg hj0, sr2lakqb_aff_mod]

/-- **The omitted table identity.** -/
theorem sr2lakqb_tabO : sr2lakqbTabO (lay.ty β) (sr2lakqoVals (sr2lakqbCs lay τ pre β) φ) =
    sr2lsecCO φ τ β := by
  unfold sr2lakqbTabO sr2lsecCO
  simp only []
  rw [sr2lakqb_v_ol lay τ pre β φ _ rfl]
  refine sum_congr rfl fun q hq => ?_
  have hq' := mem_range.1 hq
  rw [sr2lakqb_v_or lay τ pre β φ _ 0 (Nat.zero_le _) (by simp),
    show sr2lakqbOOR (lay.ty β) + 1 + q = sr2lakqbOOR (lay.ty β) + (1 + q) by ring,
    sr2lakqb_dor lay τ pre β φ (1 + q) (by omega) (by omega), sr2lakqb_EO_eq]
  simp only [if_true, add_zero, sr2lakqb_perm_mod]
  unfold sr2lagOSlot sr2lagOOri
  by_cases h : sr2lagKap (lay := lay) τ.lsD τ.ltD β = sr2lagKap (lay := lay) τ.lsR τ.ltR β
  · simp only [h, if_true, sr2lakqb_perm_mod]
    rw [sr2lakqb_dor lay τ pre β φ (1 + q) (by omega) (by omega)]
    rw [show sr2lagOFix lay β (sr2lagKap (lay := lay) τ.lsR τ.ltR β) + (1 + q) =
      sr2lagOFix lay β (sr2lagKap (lay := lay) τ.lsR τ.ltR β) + 1 + q by ring]
  · have h10 : ¬ ((0 : ℕ) = 1) := by omega
    simp only [h, if_false, h10]
    rw [sr2lakqb_v_od lay τ pre β φ h _ 0 (Nat.zero_le _) (by simp),
      sr2lakqb_v_od lay τ pre β φ h _ (1 + q) (by omega) (by unfold sr2lakqbOOD; ring)]
    simp only [if_true, add_zero, sr2lakqb_perm_mod, show 1 + q ≠ 0 by omega, if_false,
      sr2lakqb_aff_mod]
    rw [show sr2lagOFix lay β (sr2lagKap (lay := lay) τ.lsR τ.ltR β) + (1 + q) =
        sr2lagOFix lay β (sr2lagKap (lay := lay) τ.lsR τ.ltR β) + 1 + q by ring,
      show sr2lagOFix lay β (sr2lagKap (lay := lay) τ.lsD τ.ltD β) + (1 + q) =
        sr2lagOFix lay β (sr2lagKap (lay := lay) τ.lsD τ.ltD β) + 1 + q by ring]

/-- **The table identity**: `Tab (vals φ) = CF_β + CO_β`. -/
theorem sr2lakqb_tab : sr2lakqbTab (lay.ty β) (sr2lakqoVals (sr2lakqbCs lay τ pre β) φ) =
    sr2lsecCF φ τ β + sr2lsecCO φ τ β := by
  unfold sr2lakqbTab
  rw [sr2lakqb_tabF, sr2lakqb_tabO]

end Vals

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
# W16(a) affine kind RAM, class tests: the coordinate laws (`ModSr2LayAffineKindRamQBGood`)

Prefix `sr2lakqb`. Every coordinate of `sr2lakqbCs` is good (`Sr2lakqoGood`): its value is below
its radix, it reads only its digit set, and its law times its mass is its weight
(`sr2lakqb_cs_good`). Frame digits: `sr2lakqo_res_nat`; rows: `sr2lakqr_row`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Good

variable (lay : Sr2lakLay)

theorem sr2lakqb_rad_pos : 0 < sr2lagRad lay := by
  unfold sr2lagRad; positivity

theorem sr2lakqb_D_eq {φ : Sr2lakDig lay} {i : ℕ} (hi : i < sr2lagND lay) :
    sr2lagD φ i = (φ ⟨i, hi⟩).val := by
  unfold sr2lagD; rw [dif_pos hi]

/-- Constant coordinates are good. -/
theorem sr2lakqb_cst_good (pre : List ℕ) (hlen : pre.length ≤ sr2lagND lay)
    (hlt : ∀ x ∈ pre, x < sr2lagRad lay) {x r : ℕ} (w : ℕ) (hx : x < r) :
    Sr2lakqoGood pre (sr2lakqbCstC lay x r w) := by
  refine ⟨show 0 < r by omega, fun _ => hx, fun _ _ _ => rfl, fun y _ => ?_⟩
  show sr2lakrMeanQ (fun _ => if x = y then (1 : ℚ) else 0) pre * (w : ℚ) =
    ((Sr2lakqbOm.pt x w).ev y : ℚ)
  simp only [Sr2lakqbOm.ev]
  rw [sr2lakqg_mean_const (sr2lakqb_rad_pos lay) pre hlen hlt]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h, if_neg (Ne.symm h)]; simp

/-- Frame coordinates are good. -/
theorem sr2lakqb_fr_good (pre : List ℕ) (hlen : pre.length ≤ sr2lagND lay)
    (hlt : ∀ x ∈ pre, x < sr2lagRad lay) {r idx : ℕ} (hr : 0 < r) (hrd : r ∣ sr2lagRad lay)
    (hidx : idx < sr2lagND lay) : Sr2lakqoGood pre (sr2lakqbFrC lay pre r idx) := by
  have hrad := sr2lakqb_rad_pos lay
  refine ⟨hr, fun φ => Nat.mod_lt _ hr, fun φ ψ h => ?_, fun x hx => ?_⟩
  · simp only [sr2lakqbFrC, sr2lakqb_D_eq lay hidx]
    rw [h ⟨idx, hidx⟩ (Finset.mem_singleton_self _)]
  · show sr2lakrMeanQ (fun φ => if sr2lagD φ idx % r = x then (1 : ℚ) else 0) pre *
      (sr2lagRad lay : ℚ) = ((sr2lakqbDig pre (sr2lagRad lay) r idx).ev x : ℚ)
    unfold sr2lakqbDig
    split_ifs with hfix
    · -- fixed digit
      have hcon : ∀ φ ∈ sr2lceExt (sr2lagND lay) (sr2lagRad lay) pre,
          (if sr2lagD φ idx % r = x then (1 : ℚ) else 0) =
            if pre.getD idx 0 % r = x then 1 else 0 := by
        intro φ hφ
        rw [sr2lakqg_mem pre hlen] at hφ
        rw [sr2lakqb_D_eq lay hidx, hφ ⟨idx, hidx⟩ hfix]
      have hm : sr2lakrMeanQ (fun φ : Sr2lakDig lay => if sr2lagD φ idx % r = x then (1 : ℚ) else 0)
          pre = if pre.getD idx 0 % r = x then 1 else 0 := by
        unfold sr2lakrMeanQ
        rw [sum_congr rfl hcon, sum_const, nsmul_eq_mul]
        have hc := sr2lakqg_card_pos hrad pre hlen hlt
        field_simp
      rw [hm]
      simp only [Sr2lakqbOm.ev]
      by_cases h : pre.getD idx 0 % r = x
      · rw [if_pos h, if_pos h.symm]; simp
      · rw [if_neg h, if_neg (Ne.symm h)]; simp
    · have hm := sr2lakqo_res_nat hrad hr hrd pre hlen hlt (i₀ := ⟨idx, hidx⟩)
        (by simp only; omega) hx
      have he : (fun φ : Sr2lakDig lay => if sr2lagD φ idx % r = x then (1 : ℚ) else 0) =
          fun φ => if (φ ⟨idx, hidx⟩).val % r = x then (1 : ℚ) else 0 := by
        funext φ; rw [sr2lakqb_D_eq lay hidx]
      rw [he, hm]
      simp only [Sr2lakqbOm.ev]
      rw [Nat.cast_div hrd (by exact_mod_cast hr.ne')]
      field_simp

theorem sr2lakqb_list_sum_range (d : ℕ) (f : ℕ → ZMod 17) :
    ((List.range d).map f).sum = ∑ i ∈ range d, f i :=
  by intros; rfl

/-- Row coordinates are good. -/
theorem sr2lakqb_row_good (pre : List ℕ) (hlen : pre.length ≤ sr2lagND lay)
    (hlt : ∀ x ∈ pre, x < sr2lagRad lay) (h17 : 17 ∣ sr2lagRad lay) (c0 : ZMod 17)
    (c : ℕ → ZMod 17) {base d : ℕ} (hbd : base + d ≤ sr2lagND lay) :
    Sr2lakqoGood pre (sr2lakqbRowC lay pre c0 c base d) := by
  have hrad := sr2lakqb_rad_pos lay
  refine ⟨show 0 < 17 by norm_num, fun φ => show ZMod.val _ < 17 from ZMod.val_lt _,
    fun φ ψ h => ?_, fun x hx => ?_⟩
  · simp only [sr2lakqbRowC]
    congr 2
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.1 hi
    unfold sr2lagF17
    rw [sr2lakqb_D_eq lay (show base + i < sr2lagND lay by omega),
      sr2lakqb_D_eq lay (show base + i < sr2lagND lay by omega),
      h ⟨base + i, by omega⟩
        (Finset.mem_Ico.2 ⟨Nat.le_add_right _ _, by omega⟩ : base + i ∈ Finset.Ico base (base + d))]
  · replace hx : x < 17 := hx
    let ι : Fin d → Fin (sr2lagND lay) := fun i => ⟨base + i.val, by omega⟩
    have hι : Function.Injective ι := by
      intro i j hij
      have : base + i.val = base + j.val := congrArg Fin.val hij
      exact Fin.ext (by omega)
    let c' : Fin d → ZMod 17 := fun i => c i.val
    classical
    have hrow := sr2lakqr_row hrad h17 pre hlen hlt ι hι c' ((x : ZMod 17) - c0)
    have hY : ∀ φ : Sr2lakDig lay, ((sr2lakqbRowC lay pre c0 c base d).Y φ = x ↔
        sr2lakqrForm ι c' φ = (x : ZMod 17) - c0) := by
      intro φ
      have hform : (∑ i ∈ range d, c i * sr2lagF17 φ (base + i)) = sr2lakqrForm ι c' φ := by
        unfold sr2lakqrForm
        rw [← Fin.sum_univ_eq_sum_range (fun i => c i * sr2lagF17 φ (base + i))]
        refine sum_congr rfl fun i _ => ?_
        unfold sr2lagF17
        rw [sr2lakqb_D_eq lay (show base + i.val < sr2lagND lay by omega)]
      simp only [sr2lakqbRowC]
      rw [hform]
      constructor
      · intro h
        rw [← h, ZMod.natCast_zmod_val]; ring
      · intro h
        rw [eq_sub_iff_add_eq] at h
        rw [add_comm, h, ZMod.val_natCast, Nat.mod_eq_of_lt hx]
    have he : (fun φ : Sr2lakDig lay =>
        if (sr2lakqbRowC lay pre c0 c base d).Y φ = x then (1 : ℚ) else 0) =
        fun φ => if sr2lakqrForm ι c' φ = (x : ZMod 17) - c0 then (1 : ℚ) else 0 := by
      funext φ
      by_cases h : (sr2lakqbRowC lay pre c0 c base d).Y φ = x
      · rw [if_pos h, if_pos ((hY φ).1 h)]
      · rw [if_neg h, if_neg (fun h' => h ((hY φ).2 h'))]
    rw [he, hrow]
    have hfree : Sr2lakqrFree pre ι c' ↔
        ((List.range d).map fun i => (c i, base + i)).any
          (fun p => decide (p.1 ≠ 0 ∧ pre.length ≤ p.2)) = true := by
      simp only [Sr2lakqrFree, List.any_eq_true, List.mem_map, List.mem_range, decide_eq_true_eq]
      constructor
      · rintro ⟨i, hi, hc⟩
        exact ⟨(c i, base + i), ⟨i, i.isLt, rfl⟩, hc, hi⟩
      · rintro ⟨p, ⟨i, hi, rfl⟩, hc, hp⟩
        exact ⟨⟨i, hi⟩, hp, hc⟩
    simp only [sr2lakqbRowC, sr2lakqbForm]
    by_cases hF : Sr2lakqrFree pre ι c'
    · rw [if_pos hF, if_pos (hfree.1 hF)]
      simp [Sr2lakqbOm.ev]
    · rw [if_neg hF, if_neg (fun h => hF (hfree.2 h))]
      have hfix : sr2lakqrFix pre ι c' =
          (((List.range d).map fun i => (c i, base + i)).map
            (fun p : ZMod 17 × ℕ => p.1 * ((pre.getD p.2 0 % 17 : ℕ) : ZMod 17))).sum := by
        rw [List.map_map]
        rw [show ((fun p : ZMod 17 × ℕ => p.1 * ((pre.getD p.2 0 % 17 : ℕ) : ZMod 17)) ∘
          fun i => (c i, base + i)) = fun i => c i * ((pre.getD (base + i) 0 % 17 : ℕ) : ZMod 17)
          from rfl]
        rw [sr2lakqb_list_sum_range d (fun i => c i * ((pre.getD (base + i) 0 % 17 : ℕ) : ZMod 17))]
        unfold sr2lakqrFix
        rw [← Fin.sum_univ_eq_sum_range (fun i => c i * ((pre.getD (base + i) 0 % 17 : ℕ) : ZMod 17))]
      rw [← hfix]
      simp only [Sr2lakqbOm.ev]
      have hiff : sr2lakqrFix pre ι c' = (x : ZMod 17) - c0 ↔
          x = (c0 + sr2lakqrFix pre ι c').val := by
        constructor
        · intro h
          rw [h, add_sub_cancel, ZMod.val_natCast, Nat.mod_eq_of_lt hx]
        · intro h
          rw [h, ZMod.natCast_zmod_val]; ring
      by_cases h : sr2lakqrFix pre ι c' = (x : ZMod 17) - c0
      · rw [if_pos h, if_pos (hiff.1 h)]; norm_num
      · rw [if_neg h, if_neg (fun h' => h (hiff.2 h'))]; norm_num

end Good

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
# W16(a) affine kind RAM, class tests: digit sets of the coordinates (`ModSr2LayAffineKindRamQBDig`)

Prefix `sr2lakqb`. The digit sets of the coordinates of `sr2lakqbCs lay τ pre β`:

* `sr2lakqbIn lay β x`: digit `x` lies in block `β`'s part of a region (`E` rows, `P` rows,
  `T` rows of the `J` chunk, fixed frames, omitted frames); `sr2lakqb_in_uniq`: at most one block;
* `sr2lakqb_cs_in`: every coordinate digit of block `β` is in block `β`;
* `sr2lakqb_cs_pw`: the coordinates of one block read pairwise disjoint digit sets.

Hypotheses: `β < nB`, `lsR, lsD < labS`, `JT ≤ dX + SP`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Gen

theorem sr2lakqb_pw_flatten {C : Type*} (S : C → Finset ℕ) (lab : ℕ → ℕ × ℕ)
    (segs : List (List C × (ℕ × ℕ)))
    (hin : ∀ p ∈ segs, p.1.Pairwise (fun a b => Disjoint (S a) (S b)) ∧
      ∀ a ∈ p.1, ∀ x ∈ S a, lab x = p.2)
    (hnd : (segs.map (·.2)).Nodup) :
    (segs.map (·.1)).flatten.Pairwise (fun a b => Disjoint (S a) (S b)) := by
  rw [List.pairwise_flatten]
  refine ⟨fun l hl => ?_, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hl
    exact (hin p hp).1
  · rw [List.pairwise_map]
    have h2 : segs.Pairwise (fun p q => p.2 ≠ q.2) := List.pairwise_map.1 hnd
    refine h2.imp_of_mem fun {p q} hp hq hne a ha b hb => ?_
    rw [Finset.disjoint_left]
    intro x hxa hxb
    exact hne (((hin p hp).2 a ha x hxa).symm.trans ((hin q hq).2 b hb x hxb))

theorem sr2lakqb_iv_uniq (f : ℕ → ℕ) (hf : ∀ a b, a ≤ b → f a ≤ f b) {β β' x : ℕ}
    (h1 : f β ≤ x) (h2 : x < f (β + 1)) (h3 : f β' ≤ x) (h4 : x < f (β' + 1)) : β = β' := by
  rcases lt_trichotomy β β' with h | h | h
  · have := hf _ _ (show β + 1 ≤ β' by omega); omega
  · exact h
  · have := hf _ _ (show β' + 1 ≤ β by omega); omega

theorem sr2lakqb_div_mod (F ls y : ℕ) (hy : y < F) :
    (ls * F + y) / F = ls ∧ (ls * F + y) % F = y := by
  have hF : 0 < F := by omega
  rw [show ls * F + y = y + F * ls by ring]
  refine ⟨?_, ?_⟩
  · rw [Nat.add_mul_div_left _ _ hF, Nat.div_eq_of_lt hy, zero_add]
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]

end Gen

section Dig

variable (lay : Sr2lakLay)

theorem sr2lakqb_off_mono (f : Sr2lakTy → ℕ) (a b : ℕ) (h : a ≤ b) : lay.off f a ≤ lay.off f b :=
  Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr h)

theorem sr2lakqb_off_succ (f : Sr2lakTy → ℕ) (β : ℕ) :
    lay.off f (β + 1) = lay.off f β + f (lay.ty β) := by
  unfold Sr2lakLay.off; rw [sum_range_succ]

/-- Block `β`'s part of the digit regions. -/
def sr2lakqbIn (β x : ℕ) : Prop :=
  (lay.off (·.nF) β * lay.dX ≤ x ∧ x < lay.off (·.nF) (β + 1) * lay.dX) ∨
  (sr2lagOffP lay + lay.off (·.rho) β * lay.dIn ≤ x ∧
    x < sr2lagOffP lay + lay.off (·.rho) (β + 1) * lay.dIn) ∨
  (sr2lagOffT lay + (lay.off (·.nJ) β - lay.dX) * lay.dX ≤ x ∧
    x < sr2lagOffT lay + (lay.off (·.nJ) (β + 1) - lay.dX) * lay.dX) ∨
  (sr2lagOffFF lay ≤ x ∧ x < sr2lagOffOF lay ∧
    sr2lthkOff (sr2lagFW lay) β ≤ (x - sr2lagOffFF lay) % sr2lagFFW lay ∧
    (x - sr2lagOffFF lay) % sr2lagFFW lay < sr2lthkOff (sr2lagFW lay) (β + 1)) ∨
  (sr2lagOffOF lay + sr2lagOFoff lay β ≤ x ∧ x < sr2lagOffOF lay + sr2lagOFoff lay (β + 1))

/-- **At most one block** owns a digit. -/
theorem sr2lakqb_in_uniq (hJ : lay.JT ≤ lay.dX + lay.SP) {β β' x : ℕ} (hβ : β < lay.nB)
    (hβ' : β' < lay.nB) (h : sr2lakqbIn lay β x) (h' : sr2lakqbIn lay β' x) : β = β' := by
  have hA : ∀ b, b < lay.nB → lay.off (·.nF) (b + 1) * lay.dX ≤ sr2lagOffP lay := fun b hb =>
    Nat.mul_le_mul_right _ (sr2lakqb_off_mono lay _ _ _ (by omega))
  have hB : ∀ b, b < lay.nB → sr2lagOffP lay + lay.off (·.rho) (b + 1) * lay.dIn ≤ sr2lagOffT lay :=
    fun b hb => by
      have := Nat.mul_le_mul_right lay.dIn (sr2lakqb_off_mono lay (·.rho) _ _ (show b + 1 ≤ lay.nB by omega))
      unfold sr2lagOffT; omega
  have hC : ∀ b, b < lay.nB →
      sr2lagOffT lay + (lay.off (·.nJ) (b + 1) - lay.dX) * lay.dX ≤ sr2lagOffFF lay := fun b hb => by
    have h1 := sr2lakqb_off_mono lay (·.nJ) _ _ (show b + 1 ≤ lay.nB by omega)
    have h2 : lay.off (·.nJ) lay.nB = lay.JT := rfl
    have := Nat.mul_le_mul_right lay.dX (show lay.off (·.nJ) (b + 1) - lay.dX ≤ lay.SP by omega)
    unfold sr2lagOffFF; omega
  have hFO : sr2lagOffFF lay ≤ sr2lagOffOF lay := by unfold sr2lagOffOF; omega
  have hPT : sr2lagOffP lay ≤ sr2lagOffT lay := by unfold sr2lagOffT; omega
  have hTF : sr2lagOffT lay ≤ sr2lagOffFF lay := by unfold sr2lagOffFF; omega
  have mA : ∀ a b : ℕ, a ≤ b → lay.off (·.nF) a * lay.dX ≤ lay.off (·.nF) b * lay.dX :=
    fun a b h => Nat.mul_le_mul_right _ (sr2lakqb_off_mono lay _ _ _ h)
  have mB : ∀ a b : ℕ, a ≤ b → sr2lagOffP lay + lay.off (·.rho) a * lay.dIn ≤
      sr2lagOffP lay + lay.off (·.rho) b * lay.dIn :=
    fun a b h => Nat.add_le_add_left (Nat.mul_le_mul_right _ (sr2lakqb_off_mono lay _ _ _ h)) _
  have mC : ∀ a b : ℕ, a ≤ b → sr2lagOffT lay + (lay.off (·.nJ) a - lay.dX) * lay.dX ≤
      sr2lagOffT lay + (lay.off (·.nJ) b - lay.dX) * lay.dX :=
    fun a b h => Nat.add_le_add_left (Nat.mul_le_mul_right _
      (Nat.sub_le_sub_right (sr2lakqb_off_mono lay _ _ _ h) _)) _
  have mF : ∀ a b : ℕ, a ≤ b → sr2lthkOff (sr2lagFW lay) a ≤ sr2lthkOff (sr2lagFW lay) b :=
    fun a b h => sr2lthk_off_mono _ h
  have mO : ∀ a b : ℕ, a ≤ b → sr2lagOffOF lay + sr2lagOFoff lay a ≤
      sr2lagOffOF lay + sr2lagOFoff lay b :=
    fun a b h => Nat.add_le_add_left (sr2lsec_OFoff_mono lay h) _
  have hA1 := hA β hβ
  have hA2 := hA β' hβ'
  have hB1 := hB β hβ
  have hB2 := hB β' hβ'
  have hC1 := hC β hβ
  have hC2 := hC β' hβ'
  unfold sr2lakqbIn at h h'
  rcases h with h | h | h | h | h <;> rcases h' with h' | h' | h' | h' | h'
  all_goals first
    | omega
    | exact sr2lakqb_iv_uniq _ mA h.1 h.2 h'.1 h'.2
    | exact sr2lakqb_iv_uniq _ mB h.1 h.2 h'.1 h'.2
    | exact sr2lakqb_iv_uniq _ mC h.1 h.2 h'.1 h'.2
    | exact sr2lakqb_iv_uniq _ mF h.2.2.1 h.2.2.2 h'.2.2.1 h'.2.2.2
    | exact sr2lakqb_iv_uniq _ mO h.1 h.2 h'.1 h'.2


/-- The region label of digit `x` (within block `β`). -/
def sr2lakqbLab (β x : ℕ) : ℕ × ℕ :=
  if x < sr2lagOffP lay then (0, 0) else if x < sr2lagOffT lay then (1, 0)
  else if x < sr2lagOffFF lay then (2, 0)
  else if x < sr2lagOffOF lay then (3, (x - sr2lagOffFF lay) / sr2lagFFW lay)
  else (4, (x - sr2lagOffOF lay - sr2lagOFoff lay β) / sr2lagOW lay β)

/-- A segment of coordinates: pairwise disjoint, one label, in block `β`. -/
def Sr2lakqbSeg {nd rad : ℕ} (β : ℕ) (seg : List (Sr2lakqoC nd rad)) (ℓ : ℕ × ℕ) : Prop :=
  seg.Pairwise (fun a b => Disjoint a.S b.S) ∧
    ∀ a ∈ seg, ∀ x ∈ a.S, sr2lakqbLab lay β x = ℓ ∧ sr2lakqbIn lay β x

theorem sr2lakqb_regs : sr2lagOffP lay ≤ sr2lagOffT lay ∧ sr2lagOffT lay ≤ sr2lagOffFF lay ∧
    sr2lagOffFF lay ≤ sr2lagOffOF lay := by
  unfold sr2lagOffOF sr2lagOffFF sr2lagOffT; omega

theorem sr2lakqb_seg_empty {nd rad : ℕ} (β : ℕ) (seg : List (Sr2lakqoC nd rad)) (ℓ : ℕ × ℕ)
    (h : ∀ a ∈ seg, a.S = ∅) : Sr2lakqbSeg lay β seg ℓ := by
  refine ⟨List.pairwise_of_forall_mem_list fun a ha b _ => by rw [h a ha]; exact disjoint_empty_left _,
    fun a ha x hx => ?_⟩
  rw [h a ha] at hx; simp at hx

variable (pre : List ℕ)

theorem sr2lakqb_seg_fr {ls β : ℕ} (hls : ls < lay.labS) (hβ : β < lay.nB) :
    Sr2lakqbSeg lay β (sr2lakqbFrCs lay pre (lay.ty β).nF (sr2lagFFix lay ls β)) (3, ls) := by
  have hr := sr2lakqb_regs lay
  refine ⟨?_, fun a ha x hx => ?_⟩
  · unfold sr2lakqbFrCs
    rw [List.pairwise_map]
    refine (List.pairwise_lt_range (n := (lay.ty β).nF + 1)).imp fun {a b} h => ?_
    simp only [sr2lakqbFrC, Finset.disjoint_singleton]
    omega
  · unfold sr2lakqbFrCs at ha
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
    simp only [sr2lakqbFrC, Finset.mem_singleton] at hx
    subst hx
    have hj' : j < sr2lagFW lay β := by unfold sr2lagFW; simp at hj; omega
    obtain ⟨h1, h2⟩ := sr2lsec_FFix_lt_OF lay hls hβ hj'
    have he := sr2lsec_FFix_eq lay ls β j
    have hlt : sr2lthkOff (sr2lagFW lay) β + j < sr2lagFFW lay := sr2lthk_off_lt _ hβ hj'
    obtain ⟨hd, hm⟩ := sr2lakqb_div_mod (sr2lagFFW lay) ls _ hlt
    have hx : sr2lagFFix lay ls β + j - sr2lagOffFF lay =
        ls * sr2lagFFW lay + (sr2lthkOff (sr2lagFW lay) β + j) := by
      rw [he]; unfold sr2lsecLoF; omega
    refine ⟨?_, ?_⟩
    · unfold sr2lakqbLab
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h2, hx, hd]
    · right; right; right; left
      rw [hx, hm, sr2lthk_off_succ]
      exact ⟨h1, h2, by omega, by omega⟩

theorem sr2lakqb_seg_or {κ β : ℕ} (hκ : κ < 2 ^ ((lay.ty β).ap + (lay.ty β).tp)) :
    Sr2lakqbSeg lay β (sr2lakqbFrCs lay pre (lay.ty β).nO (sr2lagOFix lay β κ)) (4, κ) := by
  have hr := sr2lakqb_regs lay
  refine ⟨?_, fun a ha x hx => ?_⟩
  · unfold sr2lakqbFrCs
    rw [List.pairwise_map]
    refine (List.pairwise_lt_range (n := (lay.ty β).nO + 1)).imp fun {a b} h => ?_
    simp only [sr2lakqbFrC, Finset.disjoint_singleton]
    omega
  · unfold sr2lakqbFrCs at ha
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
    simp only [sr2lakqbFrC, Finset.mem_singleton] at hx
    subst hx
    have hj' : j < sr2lagOW lay β := by unfold sr2lagOW; simp at hj; omega
    obtain ⟨h1, h2⟩ := sr2lsec_OFix_region lay hκ hj'
    obtain ⟨hd, -⟩ := sr2lakqb_div_mod (sr2lagOW lay β) κ j hj'
    have hx : sr2lagOFix lay β κ + j - sr2lagOffOF lay - sr2lagOFoff lay β =
        κ * sr2lagOW lay β + j := by
      unfold sr2lagOFix; omega
    refine ⟨?_, ?_⟩
    · unfold sr2lakqbLab
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), hx, hd]
    · right; right; right; right
      exact ⟨h1, h2⟩

variable (τ : Sr2lagTb)

theorem sr2lakqb_seg_e {β : ℕ} (hβ : β < lay.nB) :
    Sr2lakqbSeg lay β ((List.range (lay.ty β).nF).map (fun q =>
      sr2lakqbRowC lay pre 0 (sr2lakqbV τ.dx) ((lay.off (·.nF) β + q) * lay.dX) lay.dX)) (0, 0) := by
  have hr := sr2lakqb_regs lay
  have hs := sr2lakqb_off_succ lay (·.nF) β
  have hm := sr2lakqb_off_mono lay (·.nF) (β + 1) lay.nB (by omega)
  refine ⟨?_, fun a ha x hx => ?_⟩
  · rw [List.pairwise_map]
    refine (List.pairwise_lt_range (n := (lay.ty β).nF)).imp fun {a b} h => ?_
    have := Nat.mul_le_mul_right lay.dX (show lay.off (·.nF) β + a + 1 ≤ lay.off (·.nF) β + b by omega)
    rw [Nat.succ_mul] at this
    simp only [sr2lakqbRowC]
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Finset.mem_Ico] at h1 h2
    omega
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
    simp only [List.mem_range] at hq
    simp only [sr2lakqbRowC, Finset.mem_Ico] at hx
    have h1 := Nat.mul_le_mul_right lay.dX (show lay.off (·.nF) β + q + 1 ≤ lay.off (·.nF) (β + 1) by
      simp only [hs]; omega)
    rw [Nat.succ_mul] at h1
    have h2 := Nat.mul_le_mul_right lay.dX hm
    have h3 := Nat.mul_le_mul_right lay.dX (show lay.off (·.nF) β ≤ lay.off (·.nF) β + q by omega)
    have hP : lay.off (·.nF) lay.nB * lay.dX = sr2lagOffP lay := rfl
    refine ⟨?_, ?_⟩
    · unfold sr2lakqbLab; rw [if_pos (by omega)]
    · left; exact ⟨by omega, by omega⟩

theorem sr2lakqb_seg_po {β : ℕ} (hβ : β < lay.nB) :
    Sr2lakqbSeg lay β ((List.range (lay.ty β).rho).map (fun r =>
      sr2lakqbRowC lay pre 0 (sr2lakqbPw lay τ) (sr2lagOffP lay +
        (lay.off (·.rho) β + r) * lay.dIn) lay.dIn)) (1, 0) := by
  have hr := sr2lakqb_regs lay
  have hs := sr2lakqb_off_succ lay (·.rho) β
  have hm := sr2lakqb_off_mono lay (·.rho) (β + 1) lay.nB (by omega)
  refine ⟨?_, fun a ha x hx => ?_⟩
  · rw [List.pairwise_map]
    refine (List.pairwise_lt_range (n := (lay.ty β).rho)).imp fun {a b} h => ?_
    have := Nat.mul_le_mul_right lay.dIn (show lay.off (·.rho) β + a + 1 ≤ lay.off (·.rho) β + b by omega)
    rw [Nat.succ_mul] at this
    simp only [sr2lakqbRowC]
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Finset.mem_Ico] at h1 h2
    omega
  · obtain ⟨r, hr', rfl⟩ := List.mem_map.1 ha
    simp only [List.mem_range] at hr'
    simp only [sr2lakqbRowC, Finset.mem_Ico] at hx
    have h1 := Nat.mul_le_mul_right lay.dIn (show lay.off (·.rho) β + r + 1 ≤ lay.off (·.rho) (β + 1) by
      simp only [hs]; omega)
    rw [Nat.succ_mul] at h1
    have h2 := Nat.mul_le_mul_right lay.dIn hm
    have h3 := Nat.mul_le_mul_right lay.dIn (show lay.off (·.rho) β ≤ lay.off (·.rho) β + r by omega)
    have hT : sr2lagOffT lay = sr2lagOffP lay + lay.off (·.rho) lay.nB * lay.dIn := rfl
    refine ⟨?_, ?_⟩
    · unfold sr2lakqbLab; rw [if_neg (by omega), if_pos (by omega)]
    · right; left; exact ⟨by omega, by omega⟩

theorem sr2lakqb_seg_j (hJ : lay.JT ≤ lay.dX + lay.SP) {β : ℕ} (hβ : β < lay.nB) :
    Sr2lakqbSeg lay β ((List.range (lay.ty β).nJ).map (fun c => sr2lakqbJC lay τ pre β c)) (2, 0) := by
  have hr := sr2lakqb_regs lay
  have hs := sr2lakqb_off_succ lay (·.nJ) β
  have hm := sr2lakqb_off_mono lay (·.nJ) (β + 1) lay.nB (by omega)
  have hJT : lay.off (·.nJ) lay.nB = lay.JT := rfl
  have hFF : sr2lagOffFF lay = sr2lagOffT lay + lay.SP * lay.dX := rfl
  refine ⟨?_, fun a ha x hx => ?_⟩
  · rw [List.pairwise_map]
    refine (List.pairwise_lt_range (n := (lay.ty β).nJ)).imp fun {a b} h => ?_
    unfold sr2lakqbJC
    split_ifs with h1 h2 h2
    · exact disjoint_empty_left _
    · exact disjoint_empty_left _
    · exact disjoint_empty_right _
    · have := Nat.mul_le_mul_right lay.dX
        (show lay.off (·.nJ) β + a - lay.dX + 1 ≤ lay.off (·.nJ) β + b - lay.dX by omega)
      rw [Nat.succ_mul] at this
      simp only [sr2lakqbRowC]
      rw [Finset.disjoint_left]
      intro x h1 h2
      simp only [Finset.mem_Ico] at h1 h2
      omega
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha
    simp only [List.mem_range] at hc
    unfold sr2lakqbJC at hx
    split_ifs at hx with h0
    · simp [sr2lakqbCstC] at hx
    · simp only [sr2lakqbRowC, Finset.mem_Ico] at hx
      have h1 := Nat.mul_le_mul_right lay.dX (show lay.off (·.nJ) β + c - lay.dX + 1 ≤
          lay.off (·.nJ) (β + 1) - lay.dX by simp only [hs]; omega)
      rw [Nat.succ_mul] at h1
      have h2 := Nat.mul_le_mul_right lay.dX (show lay.off (·.nJ) (β + 1) - lay.dX ≤ lay.SP by omega)
      have h3 := Nat.mul_le_mul_right lay.dX (show lay.off (·.nJ) β - lay.dX ≤
          lay.off (·.nJ) β + c - lay.dX by omega)
      refine ⟨?_, ?_⟩
      · unfold sr2lakqbLab; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      · right; right; left; exact ⟨by omega, by omega⟩


/-- The segments of `sr2lakqbCs` with their labels. -/
def sr2lakqbSegs (β : ℕ) : List (List (Sr2lakqoC (sr2lagND lay) (sr2lagRad lay)) × (ℕ × ℕ)) :=
  let κR := sr2lagKap (lay := lay) τ.lsR τ.ltR β
  let κD := sr2lagKap (lay := lay) τ.lsD τ.ltD β
  [(sr2lakqbFrCs lay pre (lay.ty β).nF (sr2lagFFix lay τ.lsR β), (3, τ.lsR)),
   (if τ.lsD = τ.lsR then sr2lakqbAlC lay (lay.ty β).nF
      else sr2lakqbFrCs lay pre (lay.ty β).nF (sr2lagFFix lay τ.lsD β),
    if τ.lsD = τ.lsR then (5, 0) else (3, τ.lsD)),
   ([sr2lakqbCstC lay (if τ.lsD = τ.lsR then 1 else 0) 2 1], (5, 1)),
   (sr2lakqbFrCs lay pre (lay.ty β).nO (sr2lagOFix lay β κR), (4, κR)),
   (if κD = κR then sr2lakqbAlC lay (lay.ty β).nO
      else sr2lakqbFrCs lay pre (lay.ty β).nO (sr2lagOFix lay β κD),
    if κD = κR then (5, 2) else (4, κD)),
   ([sr2lakqbCstC lay (if κD = κR then 1 else 0) 2 1], (5, 3)),
   ((List.range (lay.ty β).nF).map (fun q =>
      sr2lakqbRowC lay pre 0 (sr2lakqbV τ.dx) ((lay.off (·.nF) β + q) * lay.dX) lay.dX), (0, 0)),
   ((List.range (lay.ty β).ap).map (fun c =>
      sr2lakqbCstC lay (sr2lakqbApb lay τ.lsR β c - sr2lakqbApb lay τ.lsD β c).val 17 1), (5, 4)),
   ((List.range (lay.ty β).tp).map (fun c =>
      sr2lakqbCstC lay (sr2lakqbTpb lay τ.ltR β c - sr2lakqbTpb lay τ.ltD β c).val 17 1), (5, 5)),
   ((List.range (lay.ty β).nJ).map (fun c => sr2lakqbJC lay τ pre β c), (2, 0)),
   ((List.range (lay.ty β).rho).map (fun r =>
      sr2lakqbRowC lay pre 0 (sr2lakqbPw lay τ) (sr2lagOffP lay +
        (lay.off (·.rho) β + r) * lay.dIn) lay.dIn), (1, 0))]

theorem sr2lakqb_cs_flatten (β : ℕ) :
    sr2lakqbCs lay τ pre β = ((sr2lakqbSegs lay pre τ β).map (·.1)).flatten := by
  unfold sr2lakqbCs sr2lakqbSegs
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.append_assoc]

theorem sr2lakqb_segs_ok (hJ : lay.JT ≤ lay.dX + lay.SP) {β : ℕ} (hβ : β < lay.nB)
    (hR : τ.lsR < lay.labS) (hD : τ.lsD < lay.labS) :
    ∀ p ∈ sr2lakqbSegs lay pre τ β, Sr2lakqbSeg lay β p.1 p.2 := by
  have hcst : ∀ (l : List (Sr2lakqoC (sr2lagND lay) (sr2lagRad lay))) ℓ,
      (∀ a ∈ l, a.S = ∅) → Sr2lakqbSeg lay β l ℓ := fun l ℓ h => sr2lakqb_seg_empty lay β l ℓ h
  have hal : ∀ n (a : Sr2lakqoC (sr2lagND lay) (sr2lagRad lay)), a ∈ sr2lakqbAlC lay n → a.S = ∅ := by
    intro n a ha
    unfold sr2lakqbAlC at ha
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 ha
    rfl
  intro p hp
  unfold sr2lakqbSegs at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sr2lakqb_seg_fr lay pre hR hβ
  · dsimp only
    split_ifs
    · exact hcst _ _ (hal _)
    · exact sr2lakqb_seg_fr lay pre hD hβ
  · exact hcst _ _ (by intro a ha; simp at ha; subst ha; rfl)
  · exact sr2lakqb_seg_or lay pre (sr2lsec_kap_lt lay _ _ _)
  · dsimp only
    split_ifs
    · exact hcst _ _ (hal _)
    · exact sr2lakqb_seg_or lay pre (sr2lsec_kap_lt lay _ _ _)
  · exact hcst _ _ (by intro a ha; simp at ha; subst ha; rfl)
  · exact sr2lakqb_seg_e lay pre τ hβ
  · exact hcst _ _ (by intro a ha; obtain ⟨c, _, rfl⟩ := List.mem_map.1 ha; rfl)
  · exact hcst _ _ (by intro a ha; obtain ⟨c, _, rfl⟩ := List.mem_map.1 ha; rfl)
  · exact sr2lakqb_seg_j lay pre τ hJ hβ
  · exact sr2lakqb_seg_po lay pre τ hβ

theorem sr2lakqb_segs_nodup (β : ℕ) : ((sr2lakqbSegs lay pre τ β).map (·.2)).Nodup := by
  unfold sr2lakqbSegs
  by_cases h1 : τ.lsD = τ.lsR <;>
    by_cases h2 : sr2lagKap (lay := lay) τ.lsD τ.ltD β = sr2lagKap (lay := lay) τ.lsR τ.ltR β
  · simp only [if_pos h1, if_pos h2]; simp
  · simp only [if_pos h1, if_neg h2]; simp [h2, Ne.symm h2]
  · simp only [if_neg h1, if_pos h2]; simp [h1, Ne.symm h1]
  · simp only [if_neg h1, if_neg h2]; simp [h1, h2, Ne.symm h1, Ne.symm h2]

/-- **Pairwise disjoint coordinates** of block `β`, all inside block `β`. -/
theorem sr2lakqb_cs_pw (hJ : lay.JT ≤ lay.dX + lay.SP) {β : ℕ} (hβ : β < lay.nB)
    (hR : τ.lsR < lay.labS) (hD : τ.lsD < lay.labS) :
    (sr2lakqbCs lay τ pre β).Pairwise (fun a b => Disjoint a.S b.S) ∧
      ∀ c ∈ sr2lakqbCs lay τ pre β, ∀ x ∈ c.S, sr2lakqbIn lay β x := by
  have hok := sr2lakqb_segs_ok lay pre τ hJ hβ hR hD
  rw [sr2lakqb_cs_flatten lay pre τ β]
  refine ⟨sr2lakqb_pw_flatten (fun a => a.S) (sr2lakqbLab lay β) _ (fun p hp =>
      ⟨(hok p hp).1, fun a ha x hx => ((hok p hp).2 a ha x hx).1⟩) (sr2lakqb_segs_nodup lay pre τ β),
    fun c hc x hx => ?_⟩
  obtain ⟨l, hl, hcl⟩ := List.mem_flatten.1 hc
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hl
  exact ((hok p hp).2 c hcl x hx).2

end Dig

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
# W16(a) affine kind RAM, class tests: the per-block law (E4a) (`ModSr2LayAffineKindRamQBLaw`)

Prefix `sr2lakqb`. Hypotheses: `JT ≤ dX + SP`, `β < nB`, `lsR, lsD < labS`, valid prefix.

* `sr2lakqb_cs_good`: every coordinate is good;
* **`sr2lakqb_law_eq`** (E4a): `(sr2lakqbLaw lay τ pre β σ : ℚ) = meanQ([CF_β + CO_β = σ], pre) · BDen β`;
* the block digit set `sr2lakqbSB lay τ pre β`, `sr2lakqb_dep` (`CF_β + CO_β` reads only it) and
  `sr2lakqb_sb_disj` (blocks read disjoint digit sets).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Law

variable (lay : Sr2lakLay) (pre : List ℕ) (τ : Sr2lagTb)

theorem sr2lakqb_nd_ge : sr2lagOffOF lay ≤ sr2lagND lay := by unfold sr2lagND; omega

/-- **Every coordinate is good.** -/
theorem sr2lakqb_cs_good (hJ : lay.JT ≤ lay.dX + lay.SP) {β : ℕ} (hβ : β < lay.nB)
    (hR : τ.lsR < lay.labS) (hD : τ.lsD < lay.labS) (hlen : pre.length ≤ sr2lagND lay)
    (hlt : ∀ x ∈ pre, x < sr2lagRad lay) :
    ∀ c ∈ sr2lakqbCs lay τ pre β, Sr2lakqoGood pre c := by
  have hr := sr2lakqb_regs lay
  have hND := sr2lakqb_nd_ge lay
  have h272 := sr2lsec_272_dvd lay
  have h17 : 17 ∣ sr2lagRad lay := dvd_trans (by norm_num) h272
  have hfr : ∀ (ls : ℕ), ls < lay.labS → ∀ c ∈ sr2lakqbFrCs lay pre (lay.ty β).nF (sr2lagFFix lay ls β),
      Sr2lakqoGood pre c := by
    intro ls hls c hc
    unfold sr2lakqbFrCs at hc
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hc
    simp only [List.mem_range] at hj
    have hj' : j < sr2lagFW lay β := by unfold sr2lagFW; omega
    have hb := sr2lsec_FFix_lt_OF lay hls hβ hj'
    split_ifs
    · exact sr2lakqb_fr_good lay pre hlen hlt (Nat.factorial_pos _) (sr2lsec_factF_dvd lay hβ)
        (by omega)
    · exact sr2lakqb_fr_good lay pre hlen hlt (by norm_num) h272 (by omega)
  have hor : ∀ κ, κ < 2 ^ ((lay.ty β).ap + (lay.ty β).tp) →
      ∀ c ∈ sr2lakqbFrCs lay pre (lay.ty β).nO (sr2lagOFix lay β κ), Sr2lakqoGood pre c := by
    intro κ hκ c hc
    unfold sr2lakqbFrCs at hc
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hc
    simp only [List.mem_range] at hj
    have hj' : j < sr2lagOW lay β := by unfold sr2lagOW; omega
    have hb := sr2lsec_OFix_lt lay hβ hκ hj'
    split_ifs
    · exact sr2lakqb_fr_good lay pre hlen hlt (Nat.factorial_pos _) (sr2lsec_factO_dvd lay hβ) hb
    · exact sr2lakqb_fr_good lay pre hlen hlt (by norm_num) h272 hb
  have hal : ∀ n, ∀ c ∈ sr2lakqbAlC lay n, Sr2lakqoGood pre c := by
    intro n c hc
    unfold sr2lakqbAlC at hc
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hc
    split_ifs
    · exact sr2lakqb_cst_good lay pre hlen hlt _ (Nat.factorial_pos _)
    · exact sr2lakqb_cst_good lay pre hlen hlt _ (by norm_num)
  intro c hc
  rw [sr2lakqb_cs_flatten lay pre τ β] at hc
  obtain ⟨l, hl, hcl⟩ := List.mem_flatten.1 hc
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hl
  unfold sr2lakqbSegs at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hfr _ hR c hcl
  · dsimp only at hcl
    split_ifs at hcl
    · exact hal _ c hcl
    · exact hfr _ hD c hcl
  · simp only [List.mem_singleton] at hcl; subst hcl
    exact sr2lakqb_cst_good lay pre hlen hlt _ (by split_ifs <;> norm_num)
  · exact hor _ (sr2lsec_kap_lt lay _ _ _) c hcl
  · dsimp only at hcl
    split_ifs at hcl
    · exact hal _ c hcl
    · exact hor _ (sr2lsec_kap_lt lay _ _ _) c hcl
  · simp only [List.mem_singleton] at hcl; subst hcl
    exact sr2lakqb_cst_good lay pre hlen hlt _ (by split_ifs <;> norm_num)
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hcl
    simp only [List.mem_range] at hq
    have h1 := Nat.mul_le_mul_right lay.dX (show lay.off (·.nF) β + q + 1 ≤ lay.off (·.nF) lay.nB by
      have := sr2lakqb_off_succ lay (·.nF) β
      have := sr2lakqb_off_mono lay (·.nF) (β + 1) lay.nB (by omega)
      simp only at *; omega)
    rw [Nat.succ_mul] at h1
    have hP : lay.off (·.nF) lay.nB * lay.dX = sr2lagOffP lay := rfl
    exact sr2lakqb_row_good lay pre hlen hlt h17 _ _ (by omega)
  · obtain ⟨c', _, rfl⟩ := List.mem_map.1 hcl
    exact sr2lakqb_cst_good lay pre hlen hlt _ (ZMod.val_lt _)
  · obtain ⟨c', _, rfl⟩ := List.mem_map.1 hcl
    exact sr2lakqb_cst_good lay pre hlen hlt _ (ZMod.val_lt _)
  · obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hcl
    simp only [List.mem_range] at hc'
    unfold sr2lakqbJC
    split_ifs with h0
    · exact sr2lakqb_cst_good lay pre hlen hlt _ (ZMod.val_lt _)
    · have hs := sr2lakqb_off_succ lay (·.nJ) β
      have hm := sr2lakqb_off_mono lay (·.nJ) (β + 1) lay.nB (by omega)
      have hJT : lay.off (·.nJ) lay.nB = lay.JT := rfl
      have hFF : sr2lagOffFF lay = sr2lagOffT lay + lay.SP * lay.dX := rfl
      have h1 := Nat.mul_le_mul_right lay.dX (show lay.off (·.nJ) β + c' - lay.dX + 1 ≤ lay.SP by
        simp only at *; omega)
      rw [Nat.succ_mul] at h1
      exact sr2lakqb_row_good lay pre hlen hlt h17 _ _ (by omega)
  · obtain ⟨r, hr', rfl⟩ := List.mem_map.1 hcl
    simp only [List.mem_range] at hr'
    have hs := sr2lakqb_off_succ lay (·.rho) β
    have hm := sr2lakqb_off_mono lay (·.rho) (β + 1) lay.nB (by omega)
    have hT : sr2lagOffT lay = sr2lagOffP lay + lay.off (·.rho) lay.nB * lay.dIn := rfl
    have h1 := Nat.mul_le_mul_right lay.dIn (show lay.off (·.rho) β + r + 1 ≤ lay.off (·.rho) lay.nB by
      simp only at *; omega)
    rw [Nat.succ_mul] at h1
    exact sr2lakqb_row_good lay pre hlen hlt h17 _ _ (by omega)

/-- The crossing count of block `β`. -/
def sr2lakqbSig (β : ℕ) (φ : Sr2lakDig lay) : ℕ := sr2lsecCF φ τ β + sr2lsecCO φ τ β

/-- **E4a: the per-block law.** -/
theorem sr2lakqb_law_eq (hJ : lay.JT ≤ lay.dX + lay.SP) {β : ℕ} (hβ : β < lay.nB)
    (hR : τ.lsR < lay.labS) (hD : τ.lsD < lay.labS) (hlen : pre.length ≤ sr2lagND lay)
    (hlt : ∀ x ∈ pre, x < sr2lagRad lay) (σ : ℕ) :
    (sr2lakqbLaw lay τ pre β σ : ℚ) =
      sr2lakrMeanQ (fun φ => if sr2lakqbSig lay τ β φ = σ then (1 : ℚ) else 0) pre *
        (sr2lakqBDen lay β : ℚ) := by
  have h := sr2lakqo_law (sr2lakqb_rad_pos lay) pre hlen hlt (sr2lakqbCs lay τ pre β)
    (sr2lakqb_cs_good lay pre τ hJ hβ hR hD hlen hlt) (sr2lakqb_cs_pw lay pre τ hJ hβ hR hD).1
    (sr2lakqbTab (lay.ty β)) σ
  have hM : (List.map (fun c => ((c.M : ℕ) : ℚ)) (sr2lakqbCs lay τ pre β)).prod =
      (sr2lakqBDen lay β : ℚ) := by
    rw [← sr2lakqb_cs_M lay τ pre β, Nat.cast_list_prod, List.map_map]; rfl
  rw [sr2lakqb_cs_r, sr2lakqb_cs_W, hM] at h
  have e : (fun φ : Sr2lakDig lay => if sr2lakqbSig lay τ β φ = σ then (1 : ℚ) else 0) =
      fun φ => if sr2lakqbTab (lay.ty β) (sr2lakqoVals (sr2lakqbCs lay τ pre β) φ) = σ then
        (1 : ℚ) else 0 := by
    funext φ
    rw [sr2lakqb_tab]
    rfl
  rw [e]
  exact h.symm

/-- The digit set of block `β`. -/
def sr2lakqbSB (β : ℕ) : Finset ℕ :=
  ((sr2lakqbCs lay τ pre β).map fun c => c.S).foldr (· ∪ ·) ∅

theorem sr2lakqb_mem_sb {β x : ℕ} :
    x ∈ sr2lakqbSB lay pre τ β ↔ ∃ c ∈ sr2lakqbCs lay τ pre β, x ∈ c.S := by
  unfold sr2lakqbSB
  induction sr2lakqbCs lay τ pre β with
  | nil => simp
  | cons a l ih => simp [ih]

/-- The crossing count of block `β` reads only its digit set. -/
theorem sr2lakqb_dep (hJ : lay.JT ≤ lay.dX + lay.SP) {β : ℕ} (hβ : β < lay.nB)
    (hR : τ.lsR < lay.labS) (hD : τ.lsD < lay.labS) (hlen : pre.length ≤ sr2lagND lay)
    (hlt : ∀ x ∈ pre, x < sr2lagRad lay) :
    Sr2lakqgDep (sr2lakqbSB lay pre τ β) (sr2lakqbSig lay τ β) := by
  intro φ ψ h
  unfold sr2lakqbSig
  rw [← sr2lakqb_tab lay τ pre β φ, ← sr2lakqb_tab lay τ pre β ψ,
    sr2lakqo_vals_congr pre _ (sr2lakqb_cs_good lay pre τ hJ hβ hR hD hlen hlt)
      (fun c hc i hi => h i ((sr2lakqb_mem_sb lay pre τ).2 ⟨c, hc, hi⟩))]

/-- Blocks read disjoint digit sets. -/
theorem sr2lakqb_sb_disj (hJ : lay.JT ≤ lay.dX + lay.SP) (hR : τ.lsR < lay.labS)
    (hD : τ.lsD < lay.labS) {β β' : ℕ} (hβ : β < lay.nB) (hβ' : β' < lay.nB) (hne : β ≠ β') :
    Disjoint (sr2lakqbSB lay pre τ β) (sr2lakqbSB lay pre τ β') := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨c, hc, hxc⟩ := (sr2lakqb_mem_sb lay pre τ).1 hx
  obtain ⟨c', hc', hxc'⟩ := (sr2lakqb_mem_sb lay pre τ).1 hx'
  exact hne (sr2lakqb_in_uniq lay hJ hβ hβ'
    ((sr2lakqb_cs_pw lay pre τ hJ hβ hR hD).2 c hc x hxc)
    ((sr2lakqb_cs_pw lay pre τ hJ hβ' hR hD).2 c' hc' x hxc'))

/-- The crossing count of block `β` is at most `17 (nF + nO)`. -/
theorem sr2lakqb_sig_le (β : ℕ) (φ : Sr2lakDig lay) :
    sr2lakqbSig lay τ β φ ≤ 17 * ((lay.ty β).nF + (lay.ty β).nO) := by
  unfold sr2lakqbSig sr2lsecCF sr2lsecCO
  have h1 : ∑ q ∈ range (lay.ty β).nF,
      srSiteExch ((lay.ty β).fM.getD (sr2lagFSlot φ τ.lsD β q) 0)
        ((lay.ty β).fM.getD (sr2lagFSlot φ τ.lsR β q) 0)
        (sr2ltfRel (sr2lagFOri φ τ.lsR β q) (sr2ltbrE φ τ β q) (sr2lagFOri φ τ.lsD β q)) ≤
      ∑ q ∈ range (lay.ty β).nF, 17 := sum_le_sum fun q _ => srSiteExch_le_17 _ _ _
  have h2 : ∑ q ∈ range (lay.ty β).nO,
      srSiteExch ((lay.ty β).oM.getD (sr2lagOSlot φ β (sr2lagKap (lay := lay) τ.lsD τ.ltD β) q) 0)
        ((lay.ty β).oM.getD (sr2lagOSlot φ β (sr2lagKap (lay := lay) τ.lsR τ.ltR β) q) 0)
        (sr2ltfRel (sr2lagOOri φ β (sr2lagKap (lay := lay) τ.lsR τ.ltR β) q) (sr2lsecEO φ τ β q)
          (sr2lagOOri φ β (sr2lagKap (lay := lay) τ.lsD τ.ltD β) q)) ≤
      ∑ q ∈ range (lay.ty β).nO, 17 := sum_le_sum fun q _ => srSiteExch_le_17 _ _ _
  simp only [sum_const, card_range, smul_eq_mul] at h1 h2
  linarith

end Law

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
# W16(a) affine kind RAM, wTups: the 9-word edge table (`ModSr2LayAffineKindRamTuE9`)

Prefix `sr2lake3`. Entry `i < 9·nE` (`q = i / 9`, `f = i % 9`) of the core's edge table
`[v', j, v, a, SLOT, 0, 0, v'·nP + π j, v·nP + a]` from the wEdges table at `EDG + 1 + 5q`
(`[v', j, v, a, etup]`), with `SLOT = SB[et] + ER[q]·CJ[et] + EN[q]`. Expression `sr2lake3E9E`,
header `[EDG, SB, ER, CJ, EN, POOL, nP]`; value `sr2lake3E9V`; rule **`sr2lake3_e9E`**.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-- The slot word (levels: `10` q, `12` the edge base, `13` et). -/
def sr2lake3SlE : Sr2lnkrexE :=
  lett (ld (add (v 12) (c 4)))
    (add (add (ld (add (v 4) (v 13))) (mul (ld (add (v 5) (v 10))) (ld (add (v 6) (v 13)))))
      (ld (add (v 7) (v 10))))

/-- **E9**: header `[EDG, SB, ER, CJ, EN, POOL, nP]` at `3 … 9`; `10` q, `11` f, `12` base. -/
def sr2lake3E9E : Sr2lnkrexE :=
  sr2lake3Pre 0 0 7
    (lett (sr2lnkrexmLdiv 10 (v 2) (c 9))
      (lett (sr2lnkrexmLmd 11 (v 2) (c 9))
        (lett (add (v 3) (add (c 1) (mul (c 5) (v 10))))
          (lt (v 11) (c 4) (ld (add (v 12) (v 11)))
            (eq (v 11) (c 4) sr2lake3SlE
              (lt (v 11) (c 7) (c 0)
                (eq (v 11) (c 7) (add (mul (ld (v 12)) (v 9)) (ld (add (v 8) (ld (add (v 12) (c 1))))))
                  (add (mul (ld (add (v 12) (c 2))) (v 9)) (ld (add (v 12) (c 3)))))))))))

/-- The value of E9. -/
def sr2lake3E9V (ed : ℕ → ℕ → ℕ) (sb cj er en pool : ℕ → ℕ) (nP q f : ℕ) : ℕ :=
  if f < 4 then ed q f else if f = 4 then sb (ed q 4) + er q * cj (ed q 4) + en q
  else if f < 7 then 0 else if f = 7 then ed q 0 * nP + pool (ed q 1) else ed q 2 * nP + ed q 3

/-- The time of E9. -/
def sr2lake3E9T (i : ℕ) : ℕ := 2 * sr2lnkrexmLdT i 9 + 2000

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxHeartbeats 16000000 in
/-- **The E9 rule.** -/
theorem sr2lake3_e9E {H EDG SB ER CJ EN POOL nP nE i B : ℕ} (ed : ℕ → ℕ → ℕ)
    (sb cj er en pool : ℕ → ℕ)
    (hH : ∀ s < 7, ν (H + s) = (([EDG, SB, ER, CJ, EN, POOL, nP] : List ℕ).getD s 0 : ℤ) ∧
      H + s < PB)
    (hPS : PB ≤ S) (hi : i < nE * 9)
    (hed : ∀ q < nE, ∀ t < 5, ν (EDG + 1 + 5 * q + t) = (ed q t : ℤ) ∧
      EDG + 1 + 5 * q + t < PB ∧ ed q t ≤ B)
    (hsb : ∀ q < nE, ν (SB + ed q 4) = (sb (ed q 4) : ℤ) ∧ SB + ed q 4 < PB)
    (hcj : ∀ q < nE, ν (CJ + ed q 4) = (cj (ed q 4) : ℤ) ∧ CJ + ed q 4 < PB)
    (her : ∀ q < nE, ν (ER + q) = (er q : ℤ) ∧ ER + q < PB)
    (hen : ∀ q < nE, ν (EN + q) = (en q : ℤ) ∧ EN + q < PB)
    (hpl : ∀ q < nE, ν (POOL + ed q 1) = (pool (ed q 1) : ℤ) ∧ POOL + ed q 1 < PB)
    (hB : ∀ q < nE, sb (ed q 4) + er q * cj (ed q 4) + en q ≤ B ∧ er q ≤ B ∧ cj (ed q 4) ≤ B ∧
      ed q 0 * nP + pool (ed q 1) ≤ B ∧ ed q 2 * nP + ed q 3 ≤ B)
    (hnP : nP ≤ B) (hW : ((S + 16 * (B + i + 20) : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν sr2lake3E9E [H, PB, i]
      (sr2lake3E9V ed sb cj er en pool nP (i / 9) (i % 9)) (sr2lake3E9T i + 80 * 7) := by
  have hWn : ∀ x : ℕ, x ≤ S + 16 * (B + i + 20) → (x : ℤ) ≤ W := fun x hx =>
    le_trans (Int.ofNat_le.mpr hx) hW
  have hSW : (S : ℤ) ≤ W := hWn S (by omega)
  obtain ⟨hq, hf, -⟩ := sr2lake3g_divmod (n := nE) (m := 9) hi
  have hqi : i / 9 ≤ i := Nat.div_le_self _ _
  generalize hqd : i / 9 = q at hq hqi
  generalize hfd : i % 9 = f at hf
  obtain ⟨b1, b1r, b1c, b2, b3⟩ := hB q hq
  have he0 := hed q hq 0 (by norm_num)
  have he1 := hed q hq 1 (by norm_num)
  have he2 := hed q hq 2 (by norm_num)
  have he3 := hed q hq 3 (by norm_num)
  have he4 := hed q hq 4 (by norm_num)
  have hs := hsb q hq; have hc := hcj q hq; have hr := her q hq; have hn := hen q hq
  have hp := hpl q hq
  have hHS : H + 7 ≤ S := by have := (hH 6 (by norm_num)).2; omega
  refine pre (kH := 0) (H := H) (fun s => ([EDG, SB, ER, CJ, EN, POOL, nP] : List ℕ).getD s 0)
    hSW 7 0 [H, PB, i] (by simp) rfl (by simpa using hHS) (fun s hs' => ?_) ?_
  · obtain ⟨h1, h2⟩ := hH s hs'
    refine ⟨by simpa using h1, Or.inl (by simpa using h2), hWn _ ?_⟩
    simp only [Nat.zero_add]
    have := hs.2; have := hc.2; have := hr.2; have := hn.2; have := hp.2; have := he0.2.1
    interval_cases s <;> simp <;> omega
  have he : [H, PB, i] ++ (List.range 7).map
      (fun s => ([EDG, SB, ER, CJ, EN, POOL, nP] : List ℕ).getD (0 + s) 0) =
      [H, PB, i, EDG, SB, ER, CJ, EN, POOL, nP] := by simp [List.range_succ]
  rw [he]
  have V : ∀ (e : List ℕ) (k y : ℕ), k < e.length → e.getD k 0 = y → (y : ℤ) ≤ W →
      Sr2lnkrexG W S PB D ν (.v k) e y 15 := fun e k y h1 h2 h3 => vat h1 h2 h3
  have C : ∀ (e : List ℕ) (m : ℕ), m ≤ 9 → Sr2lnkrexG W S PB D ν (.c m) e m 10 := fun e m hm =>
    c (hWn m (by omega))
  set E10 := [H, PB, i, EDG, SB, ER, CJ, EN, POOL, nP] with hE10
  have dq := ldiv (ℓ := 10) (by rw [hE10]; rfl) (V E10 2 i (by rw [hE10]; simp) (by rw [hE10]; rfl)
    (hWn i (by omega))) (C (E10 ++ [i]) 9 le_rfl) (by norm_num) (hWn _ (by omega))
  rw [hqd] at dq
  have df := lmd (ℓ := 11) (by rw [hE10]; rfl)
    (V (E10 ++ [q]) 2 i (by rw [hE10]; simp) (by rw [hE10]; rfl) (hWn i (by omega)))
    (C (E10 ++ [q] ++ [i]) 9 le_rfl) (by norm_num) (hWn _ (by omega))
  rw [hfd] at df
  set E12 := E10 ++ [q] ++ [f] with hE12
  have hb := add (V E12 3 EDG (by rw [hE12, hE10]; simp) (by rw [hE12, hE10]; rfl)
      (hWn EDG (by omega)))
    (add (C E12 1 (by norm_num)) (mul (C E12 5 (by norm_num))
      (V E12 10 q (by rw [hE12, hE10]; simp) (by rw [hE12, hE10]; rfl) (hWn q (by omega)))
      (hWn (5 * q) (by omega))) (hWn (1 + 5 * q) (by omega))) (hWn _ (by omega))
  rw [← Nat.add_assoc] at hb
  set E13 := E12 ++ [EDG + 1 + 5 * q] with hE13
  have hl13 : E13.length = 13 := by rw [hE13, hE12, hE10]; rfl
  have g11 : E13.getD 11 0 = f := by rw [hE13, hE12, hE10]; rfl
  have g12 : E13.getD 12 0 = EDG + 1 + 5 * q := by rw [hE13, hE12, hE10]; rfl
  have vf := V E13 11 f (by omega) g11 (hWn f (by omega))
  have vb := V E13 12 _ (by omega) g12 (hWn _ (by omega))
  -- word t of the edge
  have LD : ∀ t < 5, ∀ (o : Sr2lnkrexE), Sr2lnkrexG W S PB D ν o E13 t 15 →
      Sr2lnkrexG W S PB D ν (.ld (.add (.v 12) o)) E13 (ed q t) 65 := by
    intro t ht o ho
    obtain ⟨a1, a2, a3⟩ := hed q hq t ht
    exact ldv (add vb ho (hWn _ (by omega))) (by omega) (Or.inl a2) a1 (hWn _ (by omega))
  have Ct : ∀ t ≤ 9, Sr2lnkrexG W S PB D ν (.c t) E13 t 15 := fun t ht =>
    (C E13 t ht).mono (by omega)
  -- f < 4
  have w03 : f < 4 → Sr2lnkrexG W S PB D ν (.ld (.add (.v 12) (.v 11))) E13 (ed q f) 65 :=
    fun h => LD f (by omega) _ vf
  -- f = 4: the slot
  have l4 := LD 4 (by norm_num) _ (Ct 4 (by norm_num))
  set E14 := E13 ++ [ed q 4] with hE14
  have G14 : ∀ k < 13, E14.getD k 0 = E13.getD k 0 := fun k hk =>
    sr2lnkrexm_getD_left _ (by omega)
  have g13 : E14.getD 13 0 = ed q 4 := by rw [hE14]; simp [hl13]
  have hl14 : E14.length = 14 := by rw [hE14]; simp [hl13]
  have v13 := V E14 13 (ed q 4) (by omega) g13 (hWn _ (by omega))
  have vk : ∀ k y, k < 13 → E13.getD k 0 = y → (y : ℤ) ≤ W →
      Sr2lnkrexG W S PB D ν (.v k) E14 y 15 := fun k y hk e hy =>
    V E14 k y (by omega) (by rw [G14 k hk]; exact e) hy
  have g4 : E13.getD 4 0 = SB := by rw [hE13, hE12, hE10]; rfl
  have g5 : E13.getD 5 0 = ER := by rw [hE13, hE12, hE10]; rfl
  have g6 : E13.getD 6 0 = CJ := by rw [hE13, hE12, hE10]; rfl
  have g7 : E13.getD 7 0 = EN := by rw [hE13, hE12, hE10]; rfl
  have g8 : E13.getD 8 0 = POOL := by rw [hE13, hE12, hE10]; rfl
  have g9 : E13.getD 9 0 = nP := by rw [hE13, hE12, hE10]; rfl
  have g10 : E13.getD 10 0 = q := by rw [hE13, hE12, hE10]; rfl
  have hsbB : sb (ed q 4) ≤ B := by omega
  have henB : en q ≤ B := by omega
  have hrcB : er q * cj (ed q 4) ≤ B := by omega
  have ls := ldv (add (vk 4 SB (by norm_num) g4 (hWn SB (by omega))) v13 (hWn _ (by omega)))
    (by omega) (Or.inl hs.2) hs.1 (hWn _ (by omega))
  have lr := ldv (add (vk 5 ER (by norm_num) g5 (hWn ER (by omega)))
    (vk 10 q (by norm_num) g10 (hWn q (by omega))) (hWn _ (by omega)))
    (by omega) (Or.inl hr.2) hr.1 (hWn (er q) (by omega))
  have lc := ldv (add (vk 6 CJ (by norm_num) g6 (hWn CJ (by omega))) v13 (hWn _ (by omega)))
    (by omega) (Or.inl hc.2) hc.1 (hWn _ (by omega))
  have ln := ldv (add (vk 7 EN (by norm_num) g7 (hWn EN (by omega)))
    (vk 10 q (by norm_num) g10 (hWn q (by omega))) (hWn _ (by omega)))
    (by omega) (Or.inl hn.2) hn.1 (hWn (en q) (by omega))
  have sl := add (add ls (mul lr lc (hWn _ (by omega))) (hWn _ (by omega))) ln (hWn _ (by omega))
  rw [hE14] at sl
  have w4 := lett l4 sl
  -- f = 7, 8
  have hb0 := hed q hq 0 (by norm_num)
  have ld0 := ldv vb (by omega) (Or.inl (by simpa using hb0.2.1)) (by simpa using hb0.1)
    (hWn _ (by omega))
  have v9 := V E13 9 nP (by omega) g9 (hWn nP (by omega))
  have v8 := V E13 8 POOL (by omega) g8 (hWn POOL (by omega))
  have l1 := LD 1 (by norm_num) _ (Ct 1 (by norm_num))
  have lp := ldv (add v8 l1 (hWn _ (by omega))) (by omega) (Or.inl hp.2) hp.1 (hWn _ (by omega))
  have w7 := add (mul ld0 v9 (hWn _ (by omega))) lp (hWn _ (by omega))
  have w8 := add (mul (LD 2 (by norm_num) _ (Ct 2 (by norm_num))) v9 (hWn _ (by omega)))
    (LD 3 (by norm_num) _ (Ct 3 (by norm_num))) (hWn _ (by omega))
  have w78 := (eq vf (Ct 7 (by norm_num)) (fun _ => w7) (fun _ => w8)).mono (t' := 300)
    (by rw [max_def]; split_ifs <;> omega)
  have w5 := (lt vf (Ct 7 (by norm_num)) (fun _ => Ct 0 (by norm_num)) (fun _ => w78)).mono
    (t' := 350) (by rw [max_def]; split_ifs <;> omega)
  have w45 := (eq vf (Ct 4 (by norm_num)) (fun _ => w4) (fun _ => w5)).mono (t' := 500)
    (by rw [max_def]; split_ifs <;> omega)
  have w := (lt vf (Ct 4 (by norm_num)) w03 (fun _ => w45)).mono (t' := 560)
    (by rw [max_def]; split_ifs <;> omega)
  have hv : sr2lake3E9V ed sb cj er en pool nP q f = (if f < 4 then ed q f else
      if f = 4 then sb (ed q 4) + er q * cj (ed q 4) + en q else if f < 7 then 0 else
      if f = 7 then ed q 0 * nP + pool (ed q 1) else ed q 2 * nP + ed q 3) := rfl
  rw [hv]
  refine (lett dq (lett df (lett hb w))).mono ?_
  unfold sr2lake3E9T
  have : sr2lnkrexmLdT q 9 ≤ sr2lnkrexmLdT i 9 := sr2lnkrexm_ldT_mono' hqi
  omega

end Sr2lnkrexG

end APSPResearch.Modular.SharedRows

end
end

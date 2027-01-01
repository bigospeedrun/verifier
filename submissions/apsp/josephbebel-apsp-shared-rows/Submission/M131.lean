module

public import Submission.M119
public import Submission.M127
public import Submission.M128
public import Submission.M129
public import Submission.M133
public import Submission.M134
public meta import Submission.M3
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
# S1a: the band loop (`ModSr2StepNodeLoop`)

The procedure `sr2nlBody` runs the bands `[0, Kd0]`, `[Kd0 + 1, 2 Kd0]`, `[2 Kd0 + 1, 4 Kd0]`, …
until `hi ≥ numJ`. Each round builds the adapted band CSR at `Bb` (procedure `iB`) and calls the
band solver (procedure `iBand`) with `Kd = hi` and the band degree table `HB = H + numR numI Q`
(order `Q'`, see `Sr2NbHistOK`), writing after the records so far.

Args (`0..18`, then `es` at `19 ..`):
`0 N, 1 numR, 2 numI, 3 numJ, 4 Q, 5 Q', 6 h, 7 T_TAB, 8 E_OFF, 9 E_I, 10 E_D, 11 L_OFF,
12 L_VAL, 13 EY_MASK, 14 H, 15 Kd0, 16 SOLS_OUT, 17 Bb, 18 SCRB`.
Locals from `c = 19 + m`: `c cnt, c+1 lo, c+2 hi, c+3 done, c+4 call results,
c+5 .. c+10 band CSR addresses, c+11 eTot`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Helpers -/

/-- Transport a CSR along a memory change that keeps its regions. -/
def sr2nlCsrMove {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ μ' : ℕ → ℤ}
    (csr : SrListCsr inst μ) (h : ∀ a, sr2stIn csr a → μ' a = μ a) : SrListCsr inst μ' where
  T_TAB := csr.T_TAB
  E_OFF := csr.E_OFF
  E_I := csr.E_I
  E_D := csr.E_D
  L_OFF := csr.L_OFF
  L_VAL := csr.L_VAL
  eOff := csr.eOff
  eI := csr.eI
  eD := csr.eD
  lOff := csr.lOff
  hT := fun i j => by
    rw [h _ (Or.inl ⟨by omega, by have := sr2ma_cell_lt i.isLt j.isLt; omega⟩)]
    exact csr.hT i j
  heOff_zero := csr.heOff_zero
  heOff_mono := csr.heOff_mono
  heOff_mem := fun v hv => by
    rw [h _ (Or.inr (Or.inl ⟨by omega, by omega⟩))]; exact csr.heOff_mem v hv
  he_mem := fun p hp => by
    rw [h _ (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))),
      h _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))]
    exact csr.he_mem p hp
  he_sound := csr.he_sound
  he_nodup := csr.he_nodup
  he_complete := csr.he_complete
  hlOff_zero := csr.hlOff_zero
  hlOff_mono := csr.hlOff_mono
  hlOff_mem := fun idx hidx => by
    rw [h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))]
    exact csr.hlOff_mem idx hidx
  hl_len := csr.hl_len
  hl_sorted := fun v j p₁ p₂ h1 h2 h3 => by
    have hm := sr2ma_lOff_mono csr (sr2ma_slot_le v.isLt j.isLt) le_rfl
    rw [h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))),
      h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))))]
    exact csr.hl_sorted v j p₁ p₂ h1 h2 h3
  hl_mem_iff := fun v j l => by
    have hm := sr2ma_lOff_mono csr (sr2ma_slot_le v.isLt j.isLt) le_rfl
    rw [csr.hl_mem_iff v j l]
    constructor
    · rintro ⟨p, h1, h2, h3⟩
      exact ⟨p, h1, h2, by
        rw [h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))))]; exact h3⟩
    · rintro ⟨p, h1, h2, h3⟩
      exact ⟨p, h1, h2, by
        rw [h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))))] at h3; exact h3⟩

@[simp] lemma sr2nlCsrMove_eOff {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w}
    {μ μ' : ℕ → ℤ} (csr : SrListCsr inst μ) (h : ∀ a, sr2stIn csr a → μ' a = μ a) :
    (sr2nlCsrMove csr h).eOff = csr.eOff := rfl

@[simp] lemma sr2nlCsrMove_lOff {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w}
    {μ μ' : ℕ → ℤ} (csr : SrListCsr inst μ) (h : ∀ a, sr2stIn csr a → μ' a = μ a) :
    (sr2nlCsrMove csr h).lOff = csr.lOff := rfl

@[simp] lemma sr2nlCsrMove_args {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w}
    {μ μ' : ℕ → ℤ} (csr : SrListCsr inst μ) (h : ∀ a, sr2stIn csr a → μ' a = μ a) :
    sr2stCsrArgs (sr2nlCsrMove csr h) = sr2stCsrArgs csr := rfl


theorem sr2nl_seg_append {μ : ℕ → ℤ} {a : ℕ} {l₁ l₂ : List ℤ} (h₁ : Seg μ a l₁)
    (h₂ : Seg μ (a + l₁.length) l₂) : Seg μ a (l₁ ++ l₂) := by
  intro i hi
  by_cases hi1 : i < l₁.length
  · rw [List.getElem_append_left hi1]; exact h₁ i hi1
  · rw [List.getElem_append_right (by omega)]
    have := h₂ (i - l₁.length) (by simp at hi; omega)
    rw [← this]; congr 1; omega

lemma sr2nl_masked_all {numR numI numJ w : ℕ} (inst : SrListInst numR numI numJ w) :
    srListSolsMasked inst sr2stAll = srListSols inst := by
  ext t; simp [srListSolsMasked, sr2stAll]

/-! ## 2. Band sequence -/

/-- Upper end of band `j`: `Kd0 · 2^j`. -/
def sr2nlHi (Kd0 j : ℕ) : ℕ := Kd0 * 2 ^ j

/-- Lower end of band `j`: `0`, then `Kd0 · 2^{j-1} + 1`. -/
def sr2nlLo (Kd0 : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => sr2nlHi Kd0 j + 1

theorem sr2nl_exists (Kd0 numJ : ℕ) (hK : 1 ≤ Kd0) : ∃ j, numJ ≤ sr2nlHi Kd0 j :=
  ⟨numJ, le_trans (Nat.lt_two_pow_self).le (by unfold sr2nlHi; nlinarith [Nat.one_le_two_pow (n := numJ)])⟩

/-- Number of rounds: one more than the first band reaching `numJ`. -/
noncomputable def sr2nlN (Kd0 numJ : ℕ) : ℕ :=
  if h : 1 ≤ Kd0 then Nat.find (sr2nl_exists Kd0 numJ h) + 1 else 1

theorem sr2nlN_spec {Kd0 numJ : ℕ} (hK : 1 ≤ Kd0) :
    1 ≤ sr2nlN Kd0 numJ ∧ numJ ≤ sr2nlHi Kd0 (sr2nlN Kd0 numJ - 1) ∧
      ∀ j < sr2nlN Kd0 numJ - 1, sr2nlHi Kd0 j < numJ := by
  simp only [sr2nlN, dif_pos hK, Nat.add_sub_cancel]
  exact ⟨by omega, Nat.find_spec (sr2nl_exists Kd0 numJ hK),
    fun j hj => Nat.lt_of_not_le (Nat.find_min (sr2nl_exists Kd0 numJ hK) hj)⟩

theorem sr2nl_lo_le_hi (Kd0 j : ℕ) (hK : 1 ≤ Kd0) : sr2nlLo Kd0 j ≤ sr2nlHi Kd0 j + 1 := by
  cases j with
  | zero => simp [sr2nlLo]
  | succ j => simp only [sr2nlLo, sr2nlHi, pow_succ]; nlinarith [Nat.one_le_two_pow (n := j)]

/-! ## 3. The program -/

/-- The forwarded parameters `es` (locals `19 ..`). -/
def sr2nlEsArgs (m : ℕ) : List Expr := (List.range m).map fun q => v (19 + q)

lemma sr2nl_esArgs_safe {lim : Limits} {σ : State} (m : ℕ) :
    ∀ e ∈ sr2nlEsArgs m, e.Safe lim σ := by
  intro e he
  simp only [sr2nlEsArgs, List.mem_map, List.mem_range] at he
  obtain ⟨q, -, rfl⟩ := he
  trivial

lemma sr2nl_esArgs_val {σ : State} {m : ℕ} {es : List ℕ} (hm : es.length = m)
    (h : ∀ q < m, σ.loc (19 + q) = (es.map (fun e : ℕ => (e : ℤ))).getD q 0) :
    (sr2nlEsArgs m).map (·.val σ) = es.map (fun e : ℕ => (e : ℤ)) := by
  apply List.ext_getElem
  · simp [sr2nlEsArgs, hm]
  · intro q h1 h2
    simp only [sr2nlEsArgs, List.map_map, List.getElem_map, List.getElem_range,
      Function.comp_apply, Expr.val]
    have hq : q < m := by simpa [sr2nlEsArgs] using h1
    rw [h q hq, List.getD_eq_getElem _ _ h2, List.getElem_map]

lemma sr2nl_esArgs_cost (m : ℕ) : ((sr2nlEsArgs m).map Expr.cost).sum = m := by
  have : (Expr.cost ∘ fun q => v (19 + q)) = fun _ => 1 := by funext q; rfl
  simp [sr2nlEsArgs, this]

/-- One round: build band `[lo, hi]`, solve it, append, advance. -/
def sr2nlIter (iB iBand m : ℕ) : Stmt :=
  .call iB [v 1, v 2, v 3, v 4, v 6, v 7, v 8, v 9, v 10, v 11, v 12, v 13, v 14,
    v (19 + m + 1), v (19 + m + 2), v 17] (19 + m + 4) ;;
  .call iBand ([v 0, v 1, v 2, v 3, v 5, v (19 + m + 5), v (19 + m + 6), v (19 + m + 7),
    v (19 + m + 8), v (19 + m + 9), v (19 + m + 10), v (19 + m + 2), v 14 +' v 1 *' v 2 *' v 4,
    v 16 +' k 5 *' v (19 + m), v 18] ++ sr2nlEsArgs m) (19 + m + 4) ;;
  .set (19 + m) (v (19 + m) +' v (19 + m + 4)) ;;
  .ite (v (19 + m + 2) <' v 3)
    (.set (19 + m + 1) (v (19 + m + 2) +' k 1) ;;
      .set (19 + m + 2) (v (19 + m + 2) +' v (19 + m + 2)))
    (.set (19 + m + 3) (k 1))

/-- The band loop procedure. -/
def sr2nlBody (iB iBand m : ℕ) : Stmt :=
  .set (19 + m + 11) (M (v 8 +' v 1)) ;;
  .set (19 + m + 5) (v 17) ;;
  .set (19 + m + 6) (v 17 +' v 2 *' v 3) ;;
  .set (19 + m + 7) (v (19 + m + 6) +' v 1 +' k 1) ;;
  .set (19 + m + 8) (v (19 + m + 7) +' v (19 + m + 11)) ;;
  .set (19 + m + 9) (v (19 + m + 8) +' v (19 + m + 11)) ;;
  .set (19 + m + 10) (v (19 + m + 9) +' v 1 *' v 3 +' k 1) ;;
  .set (19 + m) (k 0) ;;
  .set (19 + m + 1) (k 0) ;;
  .set (19 + m + 2) (v 15) ;;
  .set (19 + m + 3) (k 0) ;;
  .while (v (19 + m + 3) <' k 1) (sr2nlIter iB iBand m) ;;
  .set 0 (v (19 + m))

/-! ## 4. Locals during the loop -/

/-- The locals at the loop head: arguments, counter, band ends, flag, addresses. -/
structure Sr2nlLoc (A : List ℤ) (c : ℕ) (adr : List ℕ) (cnt lo hi dn : ℕ) (loc : ℕ → ℤ) :
    Prop where
  args : ∀ q < c, loc q = A.getD q 0
  cnt : loc c = cnt
  lo : loc (c + 1) = lo
  hi : loc (c + 2) = hi
  dn : loc (c + 3) = dn
  adr : ∀ q < 6, loc (c + 5 + q) = (adr.getD q 0 : ℕ)

lemma Sr2nlLoc.upd4 {A : List ℤ} {c : ℕ} {adr : List ℕ} {cnt lo hi dn : ℕ} {loc : ℕ → ℤ}
    (h : Sr2nlLoc A c adr cnt lo hi dn loc) (r : ℤ) :
    Sr2nlLoc A c adr cnt lo hi dn (Function.update loc (c + 4) r) := by
  refine ⟨fun q hq => ?_, ?_, ?_, ?_, ?_, fun q hq => ?_⟩ <;>
    (rw [Function.update_of_ne (by omega)]) <;>
    first | exact h.args q hq | exact h.cnt | exact h.lo | exact h.hi | exact h.dn |
      exact h.adr q hq

lemma Sr2nlLoc.updCnt {A : List ℤ} {c : ℕ} {adr : List ℕ} {cnt lo hi dn : ℕ} {loc : ℕ → ℤ}
    (h : Sr2nlLoc A c adr cnt lo hi dn loc) (cnt' : ℕ) :
    Sr2nlLoc A c adr cnt' lo hi dn (Function.update loc c (cnt' : ℤ)) := by
  refine ⟨fun q hq => ?_, by simp, ?_, ?_, ?_, fun q hq => ?_⟩ <;>
    (try rw [Function.update_of_ne (by omega)]) <;>
    first | exact h.args q hq | exact h.lo | exact h.hi | exact h.dn | exact h.adr q hq

lemma Sr2nlLoc.updLo {A : List ℤ} {c : ℕ} {adr : List ℕ} {cnt lo hi dn : ℕ} {loc : ℕ → ℤ}
    (h : Sr2nlLoc A c adr cnt lo hi dn loc) (lo' : ℕ) :
    Sr2nlLoc A c adr cnt lo' hi dn (Function.update loc (c + 1) (lo' : ℤ)) := by
  refine ⟨fun q hq => ?_, ?_, by simp, ?_, ?_, fun q hq => ?_⟩ <;>
    (try rw [Function.update_of_ne (by omega)]) <;>
    first | exact h.args q hq | exact h.cnt | exact h.hi | exact h.dn | exact h.adr q hq

lemma Sr2nlLoc.updHi {A : List ℤ} {c : ℕ} {adr : List ℕ} {cnt lo hi dn : ℕ} {loc : ℕ → ℤ}
    (h : Sr2nlLoc A c adr cnt lo hi dn loc) (hi' : ℕ) :
    Sr2nlLoc A c adr cnt lo hi' dn (Function.update loc (c + 2) (hi' : ℤ)) := by
  refine ⟨fun q hq => ?_, ?_, ?_, by simp, ?_, fun q hq => ?_⟩ <;>
    (try rw [Function.update_of_ne (by omega)]) <;>
    first | exact h.args q hq | exact h.cnt | exact h.lo | exact h.dn | exact h.adr q hq

lemma Sr2nlLoc.updDn {A : List ℤ} {c : ℕ} {adr : List ℕ} {cnt lo hi dn : ℕ} {loc : ℕ → ℤ}
    (h : Sr2nlLoc A c adr cnt lo hi dn loc) (dn' : ℕ) :
    Sr2nlLoc A c adr cnt lo hi dn' (Function.update loc (c + 3) (dn' : ℤ)) := by
  refine ⟨fun q hq => ?_, ?_, ?_, ?_, by simp, fun q hq => ?_⟩ <;>
    (try rw [Function.update_of_ne (by omega)]) <;>
    first | exact h.args q hq | exact h.cnt | exact h.lo | exact h.hi | exact h.adr q hq

/-! ## 5. Hypotheses and invariant -/

/-- The arguments of the loop procedure. -/
def sr2nlArgs (N numR numI numJ w s : ℕ) (csrArgs : List ℤ) (EY_MASK H Kd0 SOLS_OUT Bb SCRB : ℕ)
    (es : List ℕ) : List ℤ :=
  [(N : ℤ), (numR : ℤ), (numI : ℤ), (numJ : ℤ), ((2 ^ w : ℕ) : ℤ), ((2 ^ (w + s) : ℕ) : ℤ),
    ((2 ^ s : ℕ) : ℤ)] ++ csrArgs ++
    [(EY_MASK : ℤ), (H : ℤ), (Kd0 : ℤ), (SOLS_OUT : ℤ), (Bb : ℤ), (SCRB : ℤ)] ++
    es.map (fun e : ℕ => (e : ℤ))

/-- The adapted band instance of round `j`. -/
abbrev sr2nlBand {numR numI numJ w : ℕ} (s : ℕ) (inst : SrListInst numR numI numJ w)
    (mask : Fin numI → Fin numJ → Bool) (Kd0 j : ℕ) : SrListInst numR numI numJ (w + s) :=
  sr2maInst (sr2nbInst inst (srReqDegHist inst mask) (sr2nlLo Kd0 j) (sr2nlHi Kd0 j)) mask s

/-- Postcondition of the builder (as in `Sr2NbBuildOK`). -/
def sr2nlBuildPost {numR numI numJ w : ℕ} (s : ℕ) (inst : SrListInst numR numI numJ w)
    (mask : Fin numI → Fin numJ → Bool) (lo hi eTot lTot B : ℕ) (μ : ℕ → ℤ) :
    ℤ → (ℕ → ℤ) → Prop :=
  fun _ μ' =>
    ∃ csr' : SrListCsr (sr2maInst (sr2nbInst inst (srReqDegHist inst mask) lo hi) mask s) μ',
      [csr'.T_TAB, csr'.E_OFF, csr'.E_I, csr'.E_D, csr'.L_OFF, csr'.L_VAL] =
        sr2nbAddr numR numI numJ eTot B ∧
      csr'.eOff numR ≤ eTot ∧ csr'.lOff (numR * numJ) ≤ lTot ∧
      (∀ p < csr'.lOff (numR * numJ),
        0 ≤ μ' (csr'.L_VAL + p) ∧ μ' (csr'.L_VAL + p) < 2 ^ (w + s)) ∧
      ∀ a, (a < B ∨ B + sr2nbSize numR numI numJ eTot lTot ≤ a) → μ' a = μ a

section loop

variable {lim : Limits} {P : Program} {dp iB iBand CB m : ℕ} {numR numI numJ w s : ℕ}
  {inst : SrListInst numR numI numJ w} {mask : Fin numI → Fin numJ → Bool} {μ0 : ℕ → ℤ}
  {csr0 : SrListCsr inst μ0} {N Kd0 EY_MASK H SOLS_OUT Bb : ℕ} {es : List ℕ}
  {stepsB : ℕ → ℕ → ℕ}

/-- Hypotheses of the loop. -/
structure Sr2nlHyp (lim : Limits) (P : Program) (dp iB iBand CB m : ℕ) {numR numI numJ w : ℕ}
    (s : ℕ) (inst : SrListInst numR numI numJ w) (mask : Fin numI → Fin numJ → Bool)
    (μ0 : ℕ → ℤ) (csr0 : SrListCsr inst μ0) (N Kd0 EY_MASK H SOLS_OUT Bb : ℕ) (es : List ℕ)
    (stepsB : ℕ → ℕ → ℕ) : Prop where
  hs : 1 ≤ s
  hK : 1 ≤ Kd0
  hm : es.length = m
  hmask : ∀ (i : Fin numI) (j : Fin numJ),
    μ0 (EY_MASK + i.val * numJ + j.val) = if mask i j then 1 else 0
  hhist : ∀ (v : Fin numR) (i : Fin numI) (d : ZMod (2 ^ w)),
    μ0 (H + (v.val * numI + i.val) * 2 ^ w + d.val) = (srReqDegHist inst mask v i d : ℤ)
  inB : ∀ a, (sr2stIn csr0 a ∨ (EY_MASK ≤ a ∧ a < EY_MASK + numI * numJ) ∨
      (H ≤ a ∧ a < H + numR * numI * 2 ^ w + numR * numI * 2 ^ (w + s))) →
    a < Bb ∧ (a < SOLS_OUT ∨ SOLS_OUT + 5 * (srListSolsMasked inst mask).card ≤ a)
  hHB : H + numR * numI * 2 ^ w + numR * numI * 2 ^ (w + s) ≤ Bb
  hbdeg : ∀ (v : Fin numR) (i : Fin numI) (x : ZMod (2 ^ (w + s))),
    (sr2stDeg (sr2maInst inst mask s) v i x : ℤ) ≤
      μ0 (H + numR * numI * 2 ^ w + (v.val * numI + i.val) * 2 ^ (w + s) + x.val)
  hbsum : ∀ (v : Fin numR) (i : Fin numI),
    ∑ x : ZMod (2 ^ (w + s)), μ0 (H + numR * numI * 2 ^ w + (v.val * numI + i.val) * 2 ^ (w + s) + x.val) ≤
      2 * (inst.capB : ℤ)
  outB : SOLS_OUT + 5 * (srListSolsMasked inst mask).card ≤ Bb
  space : Bb + sr2nbSize numR numI numJ (csr0.eOff numR) (csr0.lOff (numR * numJ)) ≤ lim.space
  sw : (lim.space : ℤ) ≤ lim.word
  w5 : (5 : ℤ) ≤ lim.word
  hiw : ∀ j < sr2nlN Kd0 numJ, ((2 * sr2nlHi Kd0 j + 1 : ℕ) : ℤ) ≤ lim.word
  depth : dp < lim.depth
  bld : ∀ j < sr2nlN Kd0 numJ, ∀ (μ : ℕ → ℤ) (csr : SrListCsr inst μ),
    csr.eOff numR = csr0.eOff numR → csr.lOff (numR * numJ) = csr0.lOff (numR * numJ) →
    (∀ a, sr2stIn csr a → sr2stIn csr0 a) →
    (∀ (i : Fin numI) (j : Fin numJ),
      μ (EY_MASK + i.val * numJ + j.val) = if mask i j then 1 else 0) →
    (∀ (v : Fin numR) (i : Fin numI) (d : ZMod (2 ^ w)),
      μ (H + (v.val * numI + i.val) * 2 ^ w + d.val) = (srReqDegHist inst mask v i d : ℤ)) →
    Meets lim P iB (dp + 1)
      ([(numR : ℤ), (numI : ℤ), (numJ : ℤ), ((2 ^ w : ℕ) : ℤ), ((2 ^ s : ℕ) : ℤ)] ++
        sr2stCsrArgs csr ++
        [(EY_MASK : ℤ), (H : ℤ), (sr2nlLo Kd0 j : ℤ), (sr2nlHi Kd0 j : ℤ), (Bb : ℤ)]) μ
      (CB * (numI * numJ + numR * numJ + csr0.eOff numR + csr0.lOff (numR * numJ) + numR + 1))
      (sr2nlBuildPost s inst mask (sr2nlLo Kd0 j) (sr2nlHi Kd0 j) (csr0.eOff numR)
        (csr0.lOff (numR * numJ)) Bb μ)
  band : ∀ j < sr2nlN Kd0 numJ, ∀ (μ : ℕ → ℤ) (csr' : SrListCsr (sr2nlBand s inst mask Kd0 j) μ)
    (OUT : ℕ),
    [csr'.T_TAB, csr'.E_OFF, csr'.E_I, csr'.E_D, csr'.L_OFF, csr'.L_VAL] =
      sr2nbAddr numR numI numJ (csr0.eOff numR) Bb →
    (∀ p < csr'.lOff (numR * numJ), 0 ≤ μ (csr'.L_VAL + p) ∧ μ (csr'.L_VAL + p) < 2 ^ (w + s)) →
    csr'.eOff numR ≤ csr0.eOff numR → csr'.lOff (numR * numJ) ≤ csr0.lOff (numR * numJ) →
    OUT + 5 * (srListSols (sr2nlBand s inst mask Kd0 j)).card ≤ Bb →
    SOLS_OUT ≤ OUT →
    OUT + 5 * (srListSols (sr2nlBand s inst mask Kd0 j)).card ≤
      SOLS_OUT + 5 * (srListSolsMasked inst mask).card →
    (∀ (v : Fin numR) (i : Fin numI) (x : ZMod (2 ^ (w + s))),
      (sr2stDeg (sr2nlBand s inst mask Kd0 j) v i x : ℤ) ≤
        μ (H + numR * numI * 2 ^ w + (v.val * numI + i.val) * 2 ^ (w + s) + x.val)) →
    (∀ (v : Fin numR) (i : Fin numI),
      ∑ x : ZMod (2 ^ (w + s)), μ (H + numR * numI * 2 ^ w + (v.val * numI + i.val) * 2 ^ (w + s) + x.val) ≤
        ((sr2nlBand s inst mask Kd0 j).capB : ℤ)) →
    Meets lim P iBand (dp + 1)
      ([(N : ℤ), (numR : ℤ), (numI : ℤ), (numJ : ℤ), ((2 ^ (w + s) : ℕ) : ℤ)] ++
        sr2stCsrArgs csr' ++
        [(sr2nlHi Kd0 j : ℤ), ((H + numR * numI * 2 ^ w : ℕ) : ℤ), (OUT : ℤ),
          ((Bb + sr2nbSize numR numI numJ (csr0.eOff numR) (csr0.lOff (numR * numJ)) : ℕ) : ℤ)] ++
        es.map (fun e : ℕ => (e : ℤ))) μ
      (stepsB (sr2nbReads inst mask (sr2nlLo Kd0 j) (sr2nlHi Kd0 j)) (sr2nlHi Kd0 j))
      (sr2fsPost (sr2nlBand s inst mask Kd0 j) sr2stAll OUT
        (Bb + sr2nbSize numR numI numJ (csr0.eOff numR) (csr0.lOff (numR * numJ))) μ)

variable (s inst mask csr0 N Kd0 EY_MASK H SOLS_OUT Bb es m) in
/-- The loop invariant before round `j`. -/
def sr2nlInv (j : ℕ) (σ : State) : Prop :=
  ∃ Lacc : List (SrSol numR numI numJ (w + s)),
    Sr2nlLoc (sr2nlArgs N numR numI numJ w s (sr2stCsrArgs csr0) EY_MASK H Kd0 SOLS_OUT Bb
        (Bb + sr2nbSize numR numI numJ (csr0.eOff numR) (csr0.lOff (numR * numJ))) es) (19 + m)
      (sr2nbAddr numR numI numJ (csr0.eOff numR) Bb) Lacc.length
      (sr2nlLo Kd0 (min j (sr2nlN Kd0 numJ - 1))) (sr2nlHi Kd0 (min j (sr2nlN Kd0 numJ - 1)))
      (if j < sr2nlN Kd0 numJ then 0 else 1) σ.loc ∧
    Sr2nbBelow inst mask (sr2nlLo Kd0 j) Lacc ∧
    Seg σ.mem SOLS_OUT (Lacc.flatMap srSolWords) ∧
    ∀ a < Bb, (a < SOLS_OUT ∨ SOLS_OUT + 5 * Lacc.length ≤ a) → σ.mem a = μ0 a

end loop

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
# Shared-rows 2.8532298: the core RAM, (a) greedy frame selection (`ModSr2LayCoreRamSel`)

The procedure `sr2lcmASelBody iPe m` chooses the frame digits one by one. At position `s` it tries
every digit `d < rad`, writing it at `FR + s` and calling the kind's estimator `iPe` on the prefix
of length `s + 1`, and keeps the first digit with the least estimate. By `pe_step` that least
estimate is at most the estimate of the prefix, so the final digit string `pre` has
`pe pre ≤ pe []`.

Args (`0..17`, then `es` at `18 ..`): `0..13` the 14 words `sr2lcArgs`, `14 nd`, `15 rad`,
`16 FR`, `17 BASE`. Locals from `c = 18 + m`: `c s`, `c+1 d`, `c+2 best`, `c+3 bd`, `c+4 r`.

`sr2lcmASel_ends` is abstract in the estimator: it needs only that `iPe` returns `pe pre` on
every memory that agrees with the input below `BASE` outside `[FR, FR + nd)`, and keeps memory
below `BASE`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. The program -/

/-- The arguments of an estimator call on the prefix of length `s + 1` (`s` in local `c`). -/
def sr2lcmAPeArgs (m : ℕ) : List Expr :=
  (List.range 14).map v ++ [v (18 + m) +' k 1, v 16, v 17] ++
    (List.range m).map fun q => v (18 + q)

/-- One try of digit `d` (local `c+1`) at position `s`. -/
def sr2lcmAInner (iPe m : ℕ) : Stmt :=
  .store (v 16 +' v (18 + m)) (v (18 + m + 1)) ;;
  .call iPe (sr2lcmAPeArgs m) (18 + m + 4) ;;
  .ite (v (18 + m + 4) <' v (18 + m + 2))
    (.set (18 + m + 2) (v (18 + m + 4)) ;; .set (18 + m + 3) (v (18 + m + 1))) .skip ;;
  .set (18 + m + 1) (v (18 + m + 1) +' k 1)

/-- One position `s`: digit `0`, then digits `1 .. rad − 1`, then the best one. -/
def sr2lcmAOuter (iPe m : ℕ) : Stmt :=
  .store (v 16 +' v (18 + m)) (k 0) ;;
  .call iPe (sr2lcmAPeArgs m) (18 + m + 2) ;;
  .set (18 + m + 3) (k 0) ;;
  .set (18 + m + 1) (k 1) ;;
  .while (v (18 + m + 1) <' v 15) (sr2lcmAInner iPe m) ;;
  .store (v 16 +' v (18 + m)) (v (18 + m + 3)) ;;
  .set (18 + m) (v (18 + m) +' k 1)

/-- The selection procedure. -/
def sr2lcmASelBody (iPe m : ℕ) : Stmt :=
  .set (18 + m) (k 0) ;;
  .while (v (18 + m) <' v 14) (sr2lcmAOuter iPe m)

/-- Its time: `nd · (rad · (Tpe + m + 44) + 8) + 6`. -/
def sr2lcmASelSteps (nd rad Tpe m : ℕ) : ℕ := nd * (rad * (Tpe + m + 44) + 8) + 6

/-! ## 2. Arguments -/

/-- The argument words of the procedure. -/
def sr2lcmAArgs (A0 : List ℤ) (nd rad FR BASE : ℕ) (esZ : List ℤ) : List ℤ :=
  A0 ++ [(nd : ℤ), (rad : ℤ), (FR : ℤ), (BASE : ℤ)] ++ esZ

/-- The locals below `c` hold the arguments. -/
def Sr2lcmALoc (A : List ℤ) (c : ℕ) (loc : ℕ → ℤ) : Prop := ∀ q < c, loc q = A.getD q 0

lemma Sr2lcmALoc.upd {A : List ℤ} {c : ℕ} {loc : ℕ → ℤ} (h : Sr2lcmALoc A c loc) {x : ℕ}
    (hx : c ≤ x) (z : ℤ) : Sr2lcmALoc A c (Function.update loc x z) := by
  intro q hq
  rw [Function.update_of_ne (by omega)]
  exact h q hq

lemma sr2lcmA_range_map {n : ℕ} {L : List ℤ} (hL : L.length = n) (f : ℕ → ℤ)
    (hf : ∀ q (hq : q < n), f q = L[q]'(by omega)) : (List.range n).map f = L := by
  apply List.ext_getElem
  · simp [hL]
  · intro q h1 h2
    simp only [List.getElem_map, List.getElem_range]
    exact hf q (by simpa using h1)

lemma sr2lcmA_peArgs_safe {lim : Limits} {σ : State} {m : ℕ} (h1 : (1 : ℤ) ≤ lim.word)
    (hs : |σ.loc (18 + m) + 1| ≤ lim.word) :
    ∀ e ∈ sr2lcmAPeArgs m, e.Safe lim σ := by
  intro e he
  simp only [sr2lcmAPeArgs, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false] at he
  rcases he with (⟨q, -, rfl⟩ | rfl | rfl | rfl) | ⟨q, -, rfl⟩
  · trivial
  · exact ⟨trivial, by simpa [Expr.Safe] using h1, by simpa [Expr.val, Op.eval] using hs⟩
  · trivial
  · trivial
  · trivial

lemma sr2lcmA_peArgs_cost (m : ℕ) : ((sr2lcmAPeArgs m).map Expr.cost).sum = m + 19 := by
  have h1 : ((List.range m).map fun q => v (18 + q)).map Expr.cost = List.replicate m 1 := by
    rw [List.map_map]
    apply List.ext_getElem <;> simp [Expr.cost]
  have h2 : ((List.range 14).map v).map Expr.cost = List.replicate 14 1 := by rfl
  simp only [sr2lcmAPeArgs, List.map_append, h1, h2, List.sum_append, List.sum_replicate,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost, smul_eq_mul, mul_one]
  omega

lemma sr2lcmA_peArgs_val {σ : State} {m : ℕ} {A0 esZ : List ℤ} {nd rad FR BASE s : ℕ}
    (hA0 : A0.length = 14) (hes : esZ.length = m)
    (hloc : Sr2lcmALoc (sr2lcmAArgs A0 nd rad FR BASE esZ) (18 + m) σ.loc)
    (hs : σ.loc (18 + m) = (s : ℤ)) :
    (sr2lcmAPeArgs m).map (·.val σ) =
      A0 ++ [((s + 1 : ℕ) : ℤ), (FR : ℤ), (BASE : ℤ)] ++ esZ := by
  simp only [sr2lcmAPeArgs, List.map_append, List.map_map, List.map_cons, List.map_nil]
  have hA : ∀ q (hq : q < 14), (sr2lcmAArgs A0 nd rad FR BASE esZ).getD q 0 = A0[q]'(by omega) := by
    intro q hq
    simp only [sr2lcmAArgs, List.append_assoc]
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by omega)]
  have hE : ∀ q (hq : q < m), (sr2lcmAArgs A0 nd rad FR BASE esZ).getD (18 + q) 0 =
      esZ[q]'(by omega) := by
    intro q hq
    simp only [sr2lcmAArgs]
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_right (by simp; omega)]
    congr 1; simp; omega
  have h1 : (List.range 14).map ((fun e : Expr => e.val σ) ∘ v) = A0 :=
    sr2lcmA_range_map hA0 _ fun q hq => by
      simp only [Function.comp_apply, Expr.val]
      rw [hloc q (by omega), hA q hq]
  have h2 : (List.range m).map ((fun e : Expr => e.val σ) ∘ fun q => v (18 + q)) = esZ :=
    sr2lcmA_range_map hes _ fun q hq => by
      simp only [Function.comp_apply, Expr.val]
      rw [hloc (18 + q) (by omega), hE q hq]
  rw [h1, h2]
  have h16 : σ.loc 16 = (FR : ℤ) := by
    rw [hloc 16 (by omega)]
    simp only [sr2lcmAArgs, List.append_assoc, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega), hA0]; rfl
  have h17 : σ.loc 17 = (BASE : ℤ) := by
    rw [hloc 17 (by omega)]
    simp only [sr2lcmAArgs, List.append_assoc, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega), hA0]; rfl
  simp only [Expr.val, Op.eval, hs, h16, h17]
  push_cast
  rfl

lemma sr2lcmA_loc_vals {A0 esZ : List ℤ} {nd rad FR BASE m : ℕ} {loc : ℕ → ℤ}
    (hA0 : A0.length = 14) (hloc : Sr2lcmALoc (sr2lcmAArgs A0 nd rad FR BASE esZ) (18 + m) loc) :
    loc 14 = nd ∧ loc 15 = rad ∧ loc 16 = FR ∧ loc 17 = BASE := by
  have hg : ∀ q, 14 ≤ q → (sr2lcmAArgs A0 nd rad FR BASE esZ).getD q 0 =
      ([(nd : ℤ), (rad : ℤ), (FR : ℤ), (BASE : ℤ)] ++ esZ).getD (q - 14) 0 := by
    intro q hq
    simp only [sr2lcmAArgs, List.append_assoc, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega), hA0]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hloc 14 (by omega), hg 14 le_rfl]; rfl
  · rw [hloc 15 (by omega), hg 15 (by omega)]; rfl
  · rw [hloc 16 (by omega), hg 16 (by omega)]; rfl
  · rw [hloc 17 (by omega), hg 17 (by omega)]; rfl

/-! ## 3. The loop -/

/-- Memory kept: below `BASE`, outside the digit cells. -/
def Sr2lcmAKeep (μ0 : ℕ → ℤ) (FR nd BASE : ℕ) (μ : ℕ → ℤ) : Prop :=
  ∀ a < BASE, (a < FR ∨ FR + nd ≤ a) → μ a = μ0 a

/-- Digits `pre` at `FR` (as `Sr2lcDigitsAt`). -/
def Sr2lcmADig (μ : ℕ → ℤ) (FR : ℕ) (pre : List ℕ) : Prop :=
  ∀ s (hs : s < pre.length), μ (FR + s) = (pre[s] : ℤ)

/-- The hypotheses of the selection loop. -/
structure Sr2lcmAHyp (lim : Limits) (P : Program) (dp iPe m : ℕ) (A0 esZ : List ℤ)
    (nd rad FR BASE Tpe : ℕ) (pe : List ℕ → ℕ) (μ0 : ℕ → ℤ) : Prop where
  hA0 : A0.length = 14
  hes : esZ.length = m
  rad_pos : 0 < nd → 0 < rad
  hFR : FR + nd ≤ BASE
  hsp : BASE ≤ lim.space
  hsw : (lim.space : ℤ) ≤ lim.word
  hrad : (rad : ℤ) ≤ lim.word
  hone : (1 : ℤ) ≤ lim.word
  hdp : dp < lim.depth
  pe_call : ∀ (μ' : ℕ → ℤ) (pre : List ℕ), Sr2lcmAKeep μ0 FR nd BASE μ' → pre.length ≤ nd →
    (∀ x ∈ pre, x < rad) → Sr2lcmADig μ' FR pre →
    Meets lim P iPe (dp + 1) (A0 ++ [(pre.length : ℤ), (FR : ℤ), (BASE : ℤ)] ++ esZ) μ' Tpe
      (fun res μ'' => res = (pe pre : ℤ) ∧ ∀ a < BASE, μ'' a = μ' a)
  step : ∀ pre : List ℕ, pre.length < nd → (∀ x ∈ pre, x < rad) →
    ∃ d < rad, pe (pre ++ [d]) ≤ pe pre

/-- Inner invariant: digit `j + 1` is next; `bd ≤ j` is the first best digit so far. -/
def Sr2lcmAJ (A : List ℤ) (m : ℕ) (pe : List ℕ → ℕ) (μ0 : ℕ → ℤ) (FR nd BASE s : ℕ)
    (pre : List ℕ) (j : ℕ) (σ : State) : Prop :=
  Sr2lcmALoc A (18 + m) σ.loc ∧ σ.loc (18 + m) = (s : ℤ) ∧ σ.loc (18 + m + 1) = ((j + 1 : ℕ) : ℤ) ∧
    (∃ bd ≤ j, σ.loc (18 + m + 3) = (bd : ℤ) ∧ σ.loc (18 + m + 2) = (pe (pre ++ [bd]) : ℤ) ∧
      ∀ d' ≤ j, pe (pre ++ [bd]) ≤ pe (pre ++ [d'])) ∧
    Sr2lcmAKeep μ0 FR nd BASE σ.mem ∧ Sr2lcmADig σ.mem FR pre

lemma sr2lcmA_keep_store {μ0 μ : ℕ → ℤ} {FR nd BASE s : ℕ} (h : Sr2lcmAKeep μ0 FR nd BASE μ)
    (hs : s < nd) (z : ℤ) : Sr2lcmAKeep μ0 FR nd BASE (Function.update μ (FR + s) z) := by
  intro a ha hout
  rw [Function.update_of_ne (by omega)]
  exact h a ha hout

lemma sr2lcmA_keep_below {μ0 μ μ' : ℕ → ℤ} {FR nd BASE : ℕ} (h : Sr2lcmAKeep μ0 FR nd BASE μ)
    (h' : ∀ a < BASE, μ' a = μ a) : Sr2lcmAKeep μ0 FR nd BASE μ' := by
  intro a ha hout
  rw [h' a ha]
  exact h a ha hout

lemma sr2lcmA_dig_store {μ : ℕ → ℤ} {FR : ℕ} {pre : List ℕ} (h : Sr2lcmADig μ FR pre) (z : ℤ) :
    Sr2lcmADig (Function.update μ (FR + pre.length) z) FR pre := by
  intro s hs
  rw [Function.update_of_ne (by omega)]
  exact h s hs

lemma sr2lcmA_dig_snoc {μ : ℕ → ℤ} {FR : ℕ} {pre : List ℕ} (h : Sr2lcmADig μ FR pre) (d : ℕ) :
    Sr2lcmADig (Function.update μ (FR + pre.length) (d : ℤ)) FR (pre ++ [d]) := by
  intro s hs
  by_cases h1 : s < pre.length
  · rw [Function.update_of_ne (by omega), List.getElem_append_left h1]
    exact h s h1
  · have h2 : s = pre.length := by simp at hs; omega
    subst h2
    simp

lemma sr2lcmA_dig_below {μ μ' : ℕ → ℤ} {FR BASE nd : ℕ} {pre : List ℕ} (h : Sr2lcmADig μ FR pre)
    (hlen : pre.length ≤ nd) (hFR : FR + nd ≤ BASE) (h' : ∀ a < BASE, μ' a = μ a) :
    Sr2lcmADig μ' FR pre := by
  intro s hs
  rw [h' _ (by omega)]
  exact h s hs

section Loop

variable {lim : Limits} {P : Program} {dp iPe m : ℕ} {A0 esZ : List ℤ} {nd rad FR BASE Tpe : ℕ}
  {pe : List ℕ → ℕ} {μ0 : ℕ → ℤ}

theorem sr2lcmA_inner_round (H : Sr2lcmAHyp lim P dp iPe m A0 esZ nd rad FR BASE Tpe pe μ0)
    {s : ℕ} {pre : List ℕ} (hlen : pre.length = s) (hs : s < nd) (hdig : ∀ x ∈ pre, x < rad)
    {j : ℕ} (hj : j + 1 < rad) {σ : State}
    (hJ : Sr2lcmAJ (sr2lcmAArgs A0 nd rad FR BASE esZ) m pe μ0 FR nd BASE s pre j σ) :
    Ends lim P dp (sr2lcmAInner iPe m) σ (Tpe + m + 40)
      (Sr2lcmAJ (sr2lcmAArgs A0 nd rad FR BASE esZ) m pe μ0 FR nd BASE s pre (j + 1)) := by
  obtain ⟨loc, mem⟩ := σ
  obtain ⟨hloc, hcs, hcd, ⟨bd, hbd, hbdl, hbest, hmin⟩, hkeep, hdg⟩ := hJ
  simp only at hloc hcs hcd hbdl hbest hkeep hdg
  obtain ⟨h14, h15, h16, h17⟩ := sr2lcmA_loc_vals (m := m) H.hA0 hloc
  have hsp := H.hsp
  have hsw := H.hsw
  have hFR := H.hFR
  have hrad := H.hrad
  unfold sr2lcmAInner
  have ea : (v 16 +' v (18 + m)).val ⟨loc, mem⟩ = ((FR + s : ℕ) : ℤ) := by
    simp [Expr.val, Op.eval, h16, hcs]
  have ee : (v (18 + m + 1)).val ⟨loc, mem⟩ = ((j + 1 : ℕ) : ℤ) := by simp [Expr.val, hcd]
  refine Ends.storeThen ?_ ?_ ?_
  rotate_left
  · refine ⟨⟨trivial, trivial, ?_⟩, trivial, ?_⟩
    · show |(v 16 +' v (18 + m)).val ⟨loc, mem⟩| ≤ lim.word
      rw [ea, abs_le]; constructor <;> push_cast <;> omega
    · rw [ea]; simp only [Limits.Addr]; constructor <;> push_cast <;> omega
  · simp [Expr.cost]
  rw [ea, ee, Int.toNat_natCast]
  have hk1 := sr2lcmA_keep_store hkeep hs ((j + 1 : ℕ) : ℤ)
  have hd1 : Sr2lcmADig (Function.update mem (FR + s) ((j + 1 : ℕ) : ℤ)) FR (pre ++ [j + 1]) := by
    have := sr2lcmA_dig_snoc hdg (j + 1); rwa [hlen] at this
  have hp := H.pe_call _ (pre ++ [j + 1]) hk1 (by simp; omega)
    (by intro x hx; simp at hx; rcases hx with hx | rfl; exact hdig x hx; omega) hd1
  rw [show ((pre ++ [j + 1]).length : ℤ) = ((s + 1 : ℕ) : ℤ) by simp [hlen]] at hp
  refine Ends.callThen hp ?_ ⟨sr2lcmA_peArgs_safe H.hone ?_,
    sr2lcmA_peArgs_val (σ := ⟨loc, _⟩) H.hA0 H.hes hloc hcs⟩ H.hdp ?_
  rotate_left
  · show |loc (18 + m) + 1| ≤ lim.word
    rw [hcs, abs_le]; constructor <;> push_cast <;> omega
  · rw [sr2lcmA_peArgs_cost]; simp [Expr.cost]; omega
  rintro r μ'' ⟨rfl, hμ''⟩
  rw [sr2lcmA_peArgs_cost]
  have hk2 := sr2lcmA_keep_below hk1 hμ''
  have hd2 := sr2lcmA_dig_below (sr2lcmA_dig_store (z := ((j + 1 : ℕ) : ℤ)) hdg)
    (by omega) hFR (by rw [hlen] at *; exact hμ'')
  refine Ends.iteThen ?_ ?_ ?_ ?_
  · intro hlt
    simp only [Cond.Holds, Expr.val] at hlt
    rw [Function.update_self, Function.update_of_ne (by omega), hbest] at hlt
    refine Ends.seqAssoc (Ends.setThen (Ends.setThen (Ends.setLast ?_ ?_ ?_) ?_ ?_) ?_ ?_)
    · refine ⟨fun q hq => ?_, ?_, ?_, ⟨j + 1, le_rfl, ?_, ?_, ?_⟩, hk2, hd2⟩
      · simp only [Function.update_apply, Expr.val, Op.eval]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        exact hloc q hq
      · simp [Expr.val, Op.eval, hcs]
      · simp [Expr.val, Op.eval, hcd]
      · simp [Expr.val, Op.eval, hcd]
      · simp [Expr.val, Op.eval]
      · intro d' hd'
        rcases Nat.lt_or_ge d' (j + 1) with h | h
        · have := hmin d' (by omega); omega
        · obtain rfl : d' = j + 1 := by omega
          exact le_rfl
    all_goals first | trivial | (simp [Expr.cost, Cond.cost]; omega) | skip
    refine ⟨trivial, by simpa [Expr.Safe] using H.hone, ?_⟩
    simp [Expr.val, Op.eval, hcd]
    rw [abs_le]; constructor <;> push_cast <;> omega
  · intro hlt
    simp only [Cond.Holds, Expr.val] at hlt
    rw [Function.update_self, Function.update_of_ne (by omega), hbest] at hlt
    refine Ends.skipThen (Ends.setLast ?_ ?_ ?_)
    · refine ⟨fun q hq => ?_, ?_, ?_, ⟨bd, by omega, ?_, ?_, ?_⟩, hk2, hd2⟩
      · simp only [Function.update_apply, Expr.val, Op.eval]
        rw [if_neg (by omega), if_neg (by omega)]
        exact hloc q hq
      · simp [Expr.val, Op.eval, hcs]
      · simp [Expr.val, Op.eval, hcd]
      · simp [Expr.val, Op.eval, hbdl]
      · simp [Expr.val, Op.eval, hbest]
      · intro d' hd'
        rcases Nat.lt_or_ge d' (j + 1) with h | h
        · exact hmin d' (by omega)
        · obtain rfl : d' = j + 1 := by omega
          omega
    · refine ⟨trivial, by simpa [Expr.Safe] using H.hone, ?_⟩
      simp [Expr.val, Op.eval, hcd]
      rw [abs_le]; constructor <;> push_cast <;> omega
    · simp [Expr.cost, Cond.cost]; omega
  · trivial
  · simp [Cond.cost, Expr.cost]; omega

/-- Outer invariant: position `s` is next, the digits `pre` so far sit at `FR`. -/
def Sr2lcmAI (A : List ℤ) (m : ℕ) (pe : List ℕ → ℕ) (μ0 : ℕ → ℤ) (FR nd BASE rad s : ℕ)
    (σ : State) : Prop :=
  Sr2lcmALoc A (18 + m) σ.loc ∧ σ.loc (18 + m) = (s : ℤ) ∧
    ∃ pre : List ℕ, pre.length = s ∧ (∀ x ∈ pre, x < rad) ∧ pe pre ≤ pe [] ∧
      Sr2lcmAKeep μ0 FR nd BASE σ.mem ∧ Sr2lcmADig σ.mem FR pre

theorem sr2lcmA_outer_round (H : Sr2lcmAHyp lim P dp iPe m A0 esZ nd rad FR BASE Tpe pe μ0)
    {s : ℕ} (hs : s < nd) {σ : State}
    (hI : Sr2lcmAI (sr2lcmAArgs A0 nd rad FR BASE esZ) m pe μ0 FR nd BASE rad s σ) :
    Ends lim P dp (sr2lcmAOuter iPe m) σ (rad * (Tpe + m + 44) + 4)
      (Sr2lcmAI (sr2lcmAArgs A0 nd rad FR BASE esZ) m pe μ0 FR nd BASE rad (s + 1)) := by
  obtain ⟨loc, mem⟩ := σ
  obtain ⟨hloc, hcs, pre, hlen, hdig, hpe, hkeep, hdg⟩ := hI
  simp only at hloc hcs hkeep hdg
  obtain ⟨h14, h15, h16, h17⟩ := sr2lcmA_loc_vals (m := m) H.hA0 hloc
  have hsp := H.hsp
  have hsw := H.hsw
  have hFR := H.hFR
  have hrad := H.hrad
  obtain ⟨r', rfl⟩ : ∃ r', rad = r' + 1 := ⟨rad - 1, by have := H.rad_pos (by omega); omega⟩
  rw [Nat.succ_mul]
  unfold sr2lcmAOuter
  have ea : (v 16 +' v (18 + m)).val ⟨loc, mem⟩ = ((FR + s : ℕ) : ℤ) := by
    simp [Expr.val, Op.eval, h16, hcs]
  refine Ends.storeThen ?_ ?_ ?_
  rotate_left
  · refine ⟨⟨trivial, trivial, ?_⟩, by simpa [Expr.Safe] using H.hone.trans' (by norm_num), ?_⟩
    · show |(v 16 +' v (18 + m)).val ⟨loc, mem⟩| ≤ lim.word
      rw [ea, abs_le]; constructor <;> omega
    · rw [ea]; simp only [Limits.Addr]; constructor <;> omega
  · simp [Expr.cost]; nlinarith
  rw [ea, Int.toNat_natCast]
  have e0 : (k 0).val ⟨loc, mem⟩ = ((0 : ℕ) : ℤ) := rfl
  rw [e0]
  have hk1 := sr2lcmA_keep_store hkeep hs ((0 : ℕ) : ℤ)
  have hd1 : Sr2lcmADig (Function.update mem (FR + s) ((0 : ℕ) : ℤ)) FR (pre ++ [0]) := by
    have := sr2lcmA_dig_snoc hdg 0; rwa [hlen] at this
  have hp := H.pe_call _ (pre ++ [0]) hk1 (by simp; omega)
    (by intro x hx; simp at hx; rcases hx with hx | rfl; exact hdig x hx; omega) hd1
  rw [show (((pre ++ [(0 : ℕ)]).length : ℕ) : ℤ) = ((s + 1 : ℕ) : ℤ) by simp [hlen]] at hp
  refine Ends.callThen hp ?_ ⟨sr2lcmA_peArgs_safe H.hone ?_,
    sr2lcmA_peArgs_val (σ := ⟨loc, _⟩) H.hA0 H.hes hloc hcs⟩ H.hdp ?_
  rotate_left
  · show |loc (18 + m) + 1| ≤ lim.word
    rw [hcs, abs_le]; constructor <;> push_cast <;> omega
  · rw [sr2lcmA_peArgs_cost]; simp [Expr.cost]; omega
  rintro r μ'' ⟨rfl, hμ''⟩
  rw [sr2lcmA_peArgs_cost]
  have hk2 := sr2lcmA_keep_below hk1 hμ''
  have hd2 := sr2lcmA_dig_below (sr2lcmA_dig_store (z := ((0 : ℕ) : ℤ)) hdg)
    (by omega) hFR (by rw [hlen] at *; exact hμ'')
  refine Ends.setThen (Ends.setThen (Ends.next (r' * (Tpe + m + 44) + 4) ?_ ?_) ?_ ?_) ?_ ?_
  rotate_left
  all_goals first | trivial | (simp [Expr.cost]; omega) | skip
  refine Ends.whileConst (Sr2lcmAJ (sr2lcmAArgs A0 nd (r' + 1) FR BASE esZ) m pe μ0 FR nd BASE s pre)
    r' (Tpe + m + 40) ?_ ?_ ?_ ?_
  · refine ⟨fun q hq => ?_, ?_, ?_, ⟨0, le_rfl, ?_, ?_, ?_⟩, hk2, hd2⟩
    · simp only [Function.update_apply]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      exact hloc q hq
    · simp [hcs]
    · simp [Expr.val]
    · simp [Expr.val]
    · simp
    · intro d' hd'
      obtain rfl : d' = 0 := by omega
      exact le_rfl
  · intro i σ hi hJ
    refine ⟨⟨trivial, trivial⟩, ?_, sr2lcmA_inner_round H hlen hs hdig (by omega) hJ⟩
    obtain ⟨hl, -, hd, -⟩ := hJ
    obtain ⟨-, h15', -, -⟩ := sr2lcmA_loc_vals (m := m) H.hA0 hl
    simp only [Cond.Holds, Expr.val, hd, h15']
    push_cast; omega
  · intro σ hJ
    obtain ⟨loc', mem'⟩ := σ
    obtain ⟨hl, hs', hd, ⟨bd, hbd, hbdl, hbest, hmin⟩, hk, hdg'⟩ := hJ
    simp only at hl hs' hd hbdl hbest hk hdg'
    obtain ⟨-, h15', h16', -⟩ := sr2lcmA_loc_vals (m := m) H.hA0 hl
    refine ⟨⟨trivial, trivial⟩, ?_, ?_⟩
    · simp only [Cond.Holds, Expr.val, hd, h15']
      push_cast; omega
    have ea' : (v 16 +' v (18 + m)).val ⟨loc', mem'⟩ = ((FR + s : ℕ) : ℤ) := by
      simp [Expr.val, Op.eval, h16', hs']
    refine Ends.storeThen ?_ ?_ ?_
    rotate_left
    · refine ⟨⟨trivial, trivial, ?_⟩, trivial, ?_⟩
      · show |(v 16 +' v (18 + m)).val ⟨loc', mem'⟩| ≤ lim.word
        rw [ea', abs_le]; constructor <;> omega
      · rw [ea']; simp only [Limits.Addr]; constructor <;> omega
    · simp [Expr.cost]; omega
    rw [ea', Int.toNat_natCast]
    have eb : (v (18 + m + 3)).val ⟨loc', mem'⟩ = (bd : ℤ) := hbdl
    rw [eb]
    refine Ends.setLast ?_ ?_ ?_
    · refine ⟨fun q hq => ?_, ?_, pre ++ [bd], by simp [hlen], ?_, ?_,
        sr2lcmA_keep_store hk hs _, ?_⟩
      · exact (hl.upd (by omega) _) q hq
      · simp [Expr.val, Op.eval, hs']
      · intro x hx; simp at hx; rcases hx with hx | rfl; exact hdig x hx; omega
      · obtain ⟨d0, hd0, hd0pe⟩ := H.step pre (by omega) hdig
        exact (hmin d0 (by omega)).trans (hd0pe.trans hpe)
      · have := sr2lcmA_dig_snoc hdg' bd; rwa [hlen] at this
    · refine ⟨trivial, by simpa [Expr.Safe] using H.hone, ?_⟩
      simp [Expr.val, Op.eval, hs']
      rw [abs_le]; constructor <;> push_cast <;> omega
    · simp [Expr.cost]; omega
  · simp [Cond.cost, Expr.cost]; ring_nf; omega

/-- **The selection procedure.** From memory `μ0`, it leaves digits `pre` at `FR` with
`pe pre ≤ pe []`, every digit below `rad`, and memory below `BASE` outside `[FR, FR + nd)`
unchanged. -/
theorem sr2lcmASel_meets (H : Sr2lcmAHyp lim P dp iPe m A0 esZ nd rad FR BASE Tpe pe μ0)
    {p : ℕ} (hP : P[p]? = some (sr2lcmASelBody iPe m)) :
    Meets lim P p dp (sr2lcmAArgs A0 nd rad FR BASE esZ) μ0 (sr2lcmASelSteps nd rad Tpe m)
      (fun _ μ' => ∃ pre : List ℕ, pre.length = nd ∧ (∀ x ∈ pre, x < rad) ∧ pe pre ≤ pe [] ∧
        Sr2lcmAKeep μ0 FR nd BASE μ' ∧ Sr2lcmADig μ' FR pre) := by
  refine Meets.of_body hP ?_
  have hloc0 : Sr2lcmALoc (sr2lcmAArgs A0 nd rad FR BASE esZ) (18 + m)
      (frame (sr2lcmAArgs A0 nd rad FR BASE esZ)) := fun q _ => rfl
  obtain ⟨h14, -, -, -⟩ := sr2lcmA_loc_vals (m := m) H.hA0 hloc0
  unfold sr2lcmASelBody sr2lcmASelSteps
  refine Ends.setThen ?_ (by have := H.hone; simp [Expr.Safe]; omega) (by simp [Expr.cost])
  refine Ends.whileConst
    (Sr2lcmAI (sr2lcmAArgs A0 nd rad FR BASE esZ) m pe μ0 FR nd BASE rad) nd
    (rad * (Tpe + m + 44) + 4) ?_ ?_ ?_ ?_
  · refine ⟨hloc0.upd le_rfl _, by simp [Expr.val], [], rfl, by simp, le_rfl,
      fun _ _ _ => rfl, fun s hs => by simp at hs⟩
  · intro i σ hi hI
    refine ⟨⟨trivial, trivial⟩, ?_, sr2lcmA_outer_round H hi hI⟩
    obtain ⟨hl, hs, -⟩ := hI
    obtain ⟨h14', -, -, -⟩ := sr2lcmA_loc_vals (m := m) H.hA0 hl
    simp only [Cond.Holds, Expr.val, hs, h14']
    push_cast; omega
  · intro σ hI
    obtain ⟨hl, hs, pre, hlen, hdig, hpe, hk, hdg⟩ := hI
    obtain ⟨h14', -, -, -⟩ := sr2lcmA_loc_vals (m := m) H.hA0 hl
    refine ⟨⟨trivial, trivial⟩, ?_, pre, hlen, hdig, hpe, hk, hdg⟩
    simp only [Cond.Holds, Expr.val, hs, h14']
    omega
  · simp only [Cond.cost, Expr.cost]
    have : nd * (rad * (Tpe + m + 44) + 8) = nd * (1 + 1 + 1 + 1 + (rad * (Tpe + m + 44) + 4)) := by
      ring
    omega

end Loop

/-! ## 4. The kind's estimator -/

/-- Transport of the core preconditions along a memory change below the old base, to a higher
base. -/
def sr2lcmPreMove {S : Sr2NodeSpec} {η : ℚ} {N : ℕ} {es : List ℕ} {numR numI numJ w nP : ℕ}
    {inst : SrListInst numR numI numJ w} {μ μ' : ℕ → ℤ} {csr : SrListCsr inst μ} {lim : Limits}
    {π : Fin numJ → Fin nP} {POOL SLOTS B0 : ℕ}
    (hP : Sr2lcPre S η N es inst μ csr lim π POOL SLOTS B0) (h : ∀ a < B0, μ' a = μ a) :
    SrListCsr inst μ' :=
  sr2nlCsrMove csr fun a ha => h a (hP.room.below a ha)

lemma sr2lcmPreMove_pre {S : Sr2NodeSpec} {η : ℚ} {N : ℕ} {es : List ℕ} {numR numI numJ w nP : ℕ}
    {inst : SrListInst numR numI numJ w} {μ μ' : ℕ → ℤ} {csr : SrListCsr inst μ} {lim : Limits}
    {π : Fin numJ → Fin nP} {POOL SLOTS B0 B1 : ℕ}
    (hP : Sr2lcPre S η N es inst μ csr lim π POOL SLOTS B0) (h : ∀ a < B0, μ' a = μ a)
    (hB : B0 ≤ B1) :
    Sr2lcPre S η N es inst μ' (sr2lcmPreMove hP h) lim π POOL SLOTS B1 where
  dom := hP.dom
  size := hP.size
  ord := hP.ord
  pool := by
    obtain ⟨h1, h2⟩ := hP.pool
    refine ⟨fun j => ?_, h2⟩
    rw [h _ (by have := hP.pool_below; omega)]
    exact h1 j
  room :=
    { below := fun a ha => lt_of_lt_of_le (hP.room.below a ha) hB
      sentinel := hP.room.sentinel
      lrange := fun p hp => by
        change p < csr.lOff (numR * numJ) at hp
        show 0 ≤ μ' (csr.L_VAL + p) ∧ μ' (csr.L_VAL + p) < 2 ^ w
        have hin : sr2stIn csr (csr.L_VAL + p) :=
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))
        rw [h _ (hP.room.below _ hin)]
        exact hP.room.lrange p hp }
  pool_below := hP.pool_below.trans hB

/-- A digit string of length `nd` as a frame index. -/
lemma sr2lcmA_phi {nd rad : ℕ} {pre : List ℕ} (hlen : pre.length = nd) (hdig : ∀ x ∈ pre, x < rad) :
    ∃ φ : Fin nd → Fin rad, sr2lcDigits φ = pre := by
  refine ⟨fun s => ⟨pre[s.val]'(by omega), hdig _ (List.getElem_mem _)⟩, ?_⟩
  apply List.ext_getElem
  · simp [sr2lcDigits, hlen]
  · intro i h1 h2
    simp [sr2lcDigits]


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
# Shared-rows 2.8532298: the core RAM, the main body (`ModSr2LayCoreRamBody`)

The main procedure of `sr2lcm_ram`. It is called with the tally arguments
`0..15 = [N, numR, numI, numJ, 2^w, T_TAB, E_OFF, E_I, E_D, L_OFF, L_VAL, nP, POOL, SLOTS,
BUCKETS, TUP]`, followed by `es` at `16 .. 16 + m − 1`. Its locals start at `c = 16 + m`
(`Sr2lcmML`).

**Memory layout.** Everything from `TUP` on is scratch, inside `TUP + need.cells`.

| region | contents | written by |
|---|---|---|
| `TUP .. TUP+4` | `nd, rad, si, nPv` | kind `dims` (OUT = TUP) |
| `FR = TUP+4 .. FR+nd` | digits of φ | selection `sr2lcmASelBody` (BASE = FR+nd) |
| `OUT = FR+nd .. FEND` | frame φ | kind `wFrame` |
| `FEND` | `CLS` | kind `wEdges` (OUTC = FEND) |
| `EDG = FEND+1 .. EEND` | edge and class tables, the class table at `CLS` | kind `wEdges` |
| `HB = EEND .. PH` | histograms, with `PH = HB + numR·numJ·2^w·2^w`, which covers the `(w+1)·2^w` stride | `sr2lcmH_hist` |
| `PH .. BB = PH + nCls` | phases ξ | `sr2lcmC_phase` (BASE = PH) |
| above `BB` | bin scratch | `sr2lcmD_bins` (BASE = BB) |
| `TUP2 = BB + 1 + 16·len .. TEND` | tuple system at `TUP2` | kind `wTups` (TUP = TUP2) |
| `TUP .. TUP + 1 + 16·len` | the header words, copied down | `sr2lcmECopyBody` |

**Values the body reads.**
- `nCls` comes from the frame header at `OUT + 9`.
- `len = μ CLS` comes from the class table. It is the number of tuples, and `Sr2lcFamOK.shape` makes it the same at every phase assignment.
- `Smax = K0 · (Nat.log2 N + 1)` is computed by a doubling loop; it is the signature bound `sig_le`.

**Memory the steps keep.**
- The buckets change only in the bins step.
- The CSR and the pool lie below `TUP`, outside the buckets (`Sr2TallyPre.buck_disj`). So every later kind call sees them unchanged.
- Transport `Sr2lcPre` with `sr2lcmPreMove_pre`. After the bins step, use agreement on the CSR and pool regions only.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The local slots of the main body, from `c = 16 + m`. -/
structure Sr2lcmML where
  c : ℕ

namespace Sr2lcmML
variable (L : Sr2lcmML)
def nd : ℕ := L.c
def rad : ℕ := L.c + 1
def si : ℕ := L.c + 2
def FR : ℕ := L.c + 3
def OUT : ℕ := L.c + 4
def FEND : ℕ := L.c + 5
def EDG : ℕ := L.c + 6
def EEND : ℕ := L.c + 7
def CLS : ℕ := L.c + 8
def HB : ℕ := L.c + 9
def PH : ℕ := L.c + 10
def nCls : ℕ := L.c + 11
def Smax : ℕ := L.c + 12
def x : ℕ := L.c + 13
def BB : ℕ := L.c + 14
def lenT : ℕ := L.c + 15
def TUP2 : ℕ := L.c + 16
def TEND : ℕ := L.c + 17
def dummy : ℕ := L.c + 18
def nPv : ℕ := L.c + 19
end Sr2lcmML

/-- The first 14 arguments (`sr2lcArgs`), forwarded. -/
def sr2lcmMBase : List Expr := (List.range 14).map v

/-- The first 14 arguments with the pool count replaced by the box size `nPv` (local `iv`). -/
def sr2lcmMBaseV (iv : ℕ) : List Expr := (List.range 11).map v ++ [v iv, v 12, v 13]

/-- The parameters `es`, forwarded. -/
def sr2lcmMEs (m : ℕ) : List Expr := (List.range m).map fun q => v (16 + q)

/-- The procedure indices the main body calls. -/
structure Sr2lcmMIdx where
  iDims : ℕ
  iSel : ℕ
  iFr : ℕ
  iEd : ℕ
  iH : ℕ
  iC : ℕ
  iD : ℕ
  iTu : ℕ
  iCopy : ℕ

/-- S1: dimensions (`nd, rad, si, nPv` at `TUP`), then `FR := TUP + 4`. -/
def sr2lcmMS1 (I : Sr2lcmMIdx) (m : ℕ) : Stmt :=
  let L : Sr2lcmML := ⟨16 + m⟩
  .call I.iDims (sr2lcmMBase ++ [v 15] ++ sr2lcmMEs m) L.dummy ;;
  .set L.nd (.load (v 15)) ;;
  .set L.rad (.load (v 15 +' k 1)) ;;
  .set L.si (.load (v 15 +' k 2)) ;;
  .set L.nPv (.load (v 15 +' k 3)) ;;
  .set L.FR (v 15 +' k 4)

/-- S2: greedy selection of φ (digits at `FR`, base `FR + nd`). -/
def sr2lcmMS2 (I : Sr2lcmMIdx) (m : ℕ) : Stmt :=
  let L : Sr2lcmML := ⟨16 + m⟩
  .call I.iSel (sr2lcmMBase ++ [v L.nd, v L.rad, v L.FR, v L.FR +' v L.nd] ++ sr2lcmMEs m)
    L.dummy

/-- S3: the frame at `OUT = FR + nd`. -/
def sr2lcmMS3 (I : Sr2lcmMIdx) (m : ℕ) : Stmt :=
  let L : Sr2lcmML := ⟨16 + m⟩
  .set L.OUT (v L.FR +' v L.nd) ;;
  .call I.iFr (sr2lcmMBase ++ [v L.FR, v L.OUT] ++ sr2lcmMEs m) L.FEND

/-- S4: the edge and class tables at `EDG = FEND + 1` (`CLS` stored at `FEND`). -/
def sr2lcmMS4 (I : Sr2lcmMIdx) (m : ℕ) : Stmt :=
  let L : Sr2lcmML := ⟨16 + m⟩
  .set L.EDG (v L.FEND +' k 1) ;;
  .call I.iEd (sr2lcmMBase ++ [v L.FR, v L.FEND, v L.EDG] ++ sr2lcmMEs m) L.EEND ;;
  .set L.CLS (.load (v L.FEND))

/-- S5: the histograms at `HB = EEND`, on tile `si`. -/
def sr2lcmMS5 (I : Sr2lcmMIdx) (m : ℕ) : Stmt :=
  let L : Sr2lcmML := ⟨16 + m⟩
  .set L.HB (v L.EEND) ;;
  .call I.iH (sr2lcmMBase ++ [v L.HB, v L.si]) L.dummy

/-- S6: `PH`, `nCls`, `Smax = K0 · (log2 N + 1)` (doubling `x` while `x < N + 1`), then the
phases at `PH`. -/
def sr2lcmMS6 (I : Sr2lcmMIdx) (m np K0 : ℕ) : Stmt :=
  let L : Sr2lcmML := ⟨16 + m⟩
  .set L.PH (v L.HB +' v 1 *' v 3 *' v 4 *' v 4) ;;
  .set L.nCls (.load (v L.OUT +' k 9)) ;;
  .set L.Smax (k 0) ;;
  .set L.x (k 1) ;;
  .while (v L.x <' v 0 +' k 1) (.set L.x (v L.x +' v L.x) ;; .set L.Smax (v L.Smax +' k K0)) ;;
  .call I.iC (sr2lcmMBaseV L.nPv ++ [v L.OUT, v L.EDG, v L.CLS, v L.HB, v L.PH, k np, v L.Smax])
    L.dummy

/-- S7: the outer bins and the bucket writes (scratch from `BB = PH + nCls`). -/
def sr2lcmMS7 (I : Sr2lcmMIdx) (m : ℕ) : Stmt :=
  let L : Sr2lcmML := ⟨16 + m⟩
  .set L.BB (v L.PH +' v L.nCls) ;;
  .call I.iD (sr2lcmMBase ++ [v 14, v L.OUT, v L.PH, v L.BB, v L.nPv]) L.dummy

/-- S8: the tuples at `TUP2 = BB + 1 + 16 · len`. -/
def sr2lcmMS8 (I : Sr2lcmMIdx) (m : ℕ) : Stmt :=
  let L : Sr2lcmML := ⟨16 + m⟩
  .set L.lenT (.load (v L.CLS)) ;;
  .set L.TUP2 (v L.BB +' k 1 +' k 16 *' v L.lenT) ;;
  .call I.iTu (sr2lcmMBase ++ [v L.FR, v L.PH, v L.TUP2] ++ sr2lcmMEs m) L.TEND

/-- S9: copy the header words down to `TUP`, return `TEND`. -/
def sr2lcmMS9 (I : Sr2lcmMIdx) (m : ℕ) : Stmt :=
  let L : Sr2lcmML := ⟨16 + m⟩
  .call I.iCopy [v L.TUP2, v 15, k 1 +' k 16 *' v L.lenT] L.dummy ;;
  .set 0 (v L.TEND)

/-- **The main body.** -/
def sr2lcmMBody (I : Sr2lcmMIdx) (m np K0 : ℕ) : Stmt :=
  sr2lcmMS1 I m ;; sr2lcmMS2 I m ;; sr2lcmMS3 I m ;; sr2lcmMS4 I m ;; sr2lcmMS5 I m ;;
    sr2lcmMS6 I m np K0 ;; sr2lcmMS7 I m ;; sr2lcmMS8 I m ;; sr2lcmMS9 I m

/-! ## Argument forwarding -/

lemma sr2lcmM_base_cost : (sr2lcmMBase.map Expr.cost).sum = 14 := rfl

lemma sr2lcmM_es_cost (m : ℕ) : ((sr2lcmMEs m).map Expr.cost).sum = m := by
  have h1 : (sr2lcmMEs m).map Expr.cost = List.replicate m 1 := by
    unfold sr2lcmMEs
    rw [List.map_map]
    apply List.ext_getElem <;> simp [Expr.cost]
  rw [h1, List.sum_replicate, smul_eq_mul, mul_one]

lemma sr2lcmM_base_safe {lim : Limits} {σ : State} : ∀ e ∈ sr2lcmMBase, e.Safe lim σ := by
  intro e he
  simp only [sr2lcmMBase, List.mem_map, List.mem_range] at he
  obtain ⟨q, -, rfl⟩ := he
  trivial

lemma sr2lcmM_es_safe {lim : Limits} {σ : State} {m : ℕ} : ∀ e ∈ sr2lcmMEs m, e.Safe lim σ := by
  intro e he
  simp only [sr2lcmMEs, List.mem_map, List.mem_range] at he
  obtain ⟨q, -, rfl⟩ := he
  trivial

lemma sr2lcmM_base_val {σ : State} {A0 : List ℤ} (hA0 : A0.length = 14)
    (h : ∀ q (hq : q < 14), σ.loc q = A0[q]'(by omega)) :
    sr2lcmMBase.map (·.val σ) = A0 := by
  unfold sr2lcmMBase
  rw [List.map_map]
  exact sr2lcmA_range_map hA0 _ fun q hq => by simpa [Expr.val] using h q hq

lemma sr2lcmM_es_val {σ : State} {m : ℕ} {esZ : List ℤ} (hes : esZ.length = m)
    (h : ∀ q (hq : q < m), σ.loc (16 + q) = esZ[q]'(by omega)) :
    (sr2lcmMEs m).map (·.val σ) = esZ := by
  unfold sr2lcmMEs
  rw [List.map_map]
  exact sr2lcmA_range_map hes _ fun q hq => by simpa [Expr.val] using h q hq

/-! ## Transport of the preconditions along region agreement -/

/-- The CSR, moved along agreement on its regions. -/
def sr2lcmPreMoveR {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ μ' : ℕ → ℤ}
    (csr : SrListCsr inst μ) (h : ∀ a, sr2stIn csr a → μ' a = μ a) : SrListCsr inst μ' :=
  sr2nlCsrMove csr h

lemma sr2lcmPreMoveR_pre {S : Sr2NodeSpec} {η : ℚ} {N : ℕ} {es : List ℕ} {numR numI numJ w nP : ℕ}
    {inst : SrListInst numR numI numJ w} {μ μ' : ℕ → ℤ} {csr : SrListCsr inst μ} {lim : Limits}
    {π : Fin numJ → Fin nP} {POOL SLOTS B0 B1 : ℕ}
    (hP : Sr2lcPre S η N es inst μ csr lim π POOL SLOTS B0)
    (h : ∀ a, sr2stIn csr a → μ' a = μ a)
    (hpool : ∀ a, POOL ≤ a → a < POOL + numJ → μ' a = μ a) (hB : B0 ≤ B1) :
    Sr2lcPre S η N es inst μ' (sr2lcmPreMoveR csr h) lim π POOL SLOTS B1 where
  dom := hP.dom
  size := hP.size
  ord := hP.ord
  pool := by
    obtain ⟨h1, h2⟩ := hP.pool
    refine ⟨fun j => ?_, h2⟩
    rw [hpool _ (by omega) (by omega)]
    exact h1 j
  room :=
    { below := fun a ha => lt_of_lt_of_le (hP.room.below a ha) hB
      sentinel := hP.room.sentinel
      lrange := fun p hp => by
        change p < csr.lOff (numR * numJ) at hp
        show 0 ≤ μ' (csr.L_VAL + p) ∧ μ' (csr.L_VAL + p) < 2 ^ w
        rw [h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))))]
        exact hP.room.lrange p hp }
  pool_below := hP.pool_below.trans hB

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
# Shared-rows 2.8532298: kind RAM library, the param-block wrapper (`ModSr2LayKindRamLibWrap`)

Family-agnostic (prefix `sr2lkrw`). A kind procedure (`Sr2lcKindRam`: `dims`, `pe`, `wFrame`,
`wEdges`, `wTups`) of a visible-type family needs the instance-independent integers of the family
at `(N, es)` (geometry widths, repetitions, copies, menu index, …): the **param block**. One
procedure (the only one that needs `Sr2LamImpl`) writes it from `[N, PB] ++ es`; every kind
procedure is then the wrapper

    PB := F + bnd ; _ := par(N, PB, es…) ; result := cons(args…, PB)

where `F` is the procedure's free address (`OUT`, `BASE`, `EDG`, `TUP`) and `bnd` an expression
in the arguments (a polynomial in `N, numR, numI, numJ, 2^w` bounding the output region). The
consumer `cons` writes the output in `[F, F + bnd)` and may use everything at or above `PB` as
scratch.

`sr2lkrw_meets`: the wrapper meets any postcondition that the consumer meets after the param
procedure.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- **The wrapper body.** The procedure has `n` arguments (locals `0 … n−1`): `N` in local `0`,
the free address in local `f`, the `m` parameters `es` in the last `m` locals. Local `n` holds
`PB = F + bnd`, local `n + 1` receives the (ignored) result of the param procedure. -/
def sr2lkrwBody (n f m iPar iCons : ℕ) (bnd : Expr) : Stmt :=
  .set n (v f +' bnd) ;;
    (.call iPar ([v 0, v n] ++ (List.range m).map fun i => v (n - m + i)) (n + 1) ;;
      .call iCons ((List.range (n + 1)).map v) 0)

lemma sr2lkrw_cost_vars (l : List ℕ) : ((l.map v).map Expr.cost).sum = l.length := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.map_cons, List.sum_cons, Expr.cost] at ih ⊢; omega

lemma sr2lkrw_safe_vars (lim : Limits) (σ : State) (l : List ℕ) :
    ∀ e ∈ l.map v, e.Safe lim σ := by
  intro e he
  obtain ⟨x, -, rfl⟩ := List.mem_map.mp he
  trivial

/-- The values of the consumer arguments. -/
lemma sr2lkrw_vals_cons {vals : List ℤ} {n : ℕ} (hlen : vals.length = n) (PB r : ℤ)
    (μ : ℕ → ℤ) :
    ((List.range (n + 1)).map v).map (·.val ⟨Function.update (Function.update (frame vals) n PB)
      (n + 1) r, μ⟩) = vals ++ [PB] := by
  apply List.ext_getElem
  · simp [hlen]
  · intro i h1 h2
    simp only [List.map_map, List.getElem_map, List.getElem_range, Function.comp, Expr.val]
    have hi : i < n + 1 := by simpa using h1
    rw [Function.update_of_ne (by omega)]
    by_cases hin : i = n
    · subst hin
      rw [Function.update_self, List.getElem_append_right (by omega)]
      simp [hlen]
    · rw [Function.update_of_ne hin, List.getElem_append_left (by omega)]
      simp [frame, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < vals.length
        by omega)]

/-- The values of the param-procedure arguments. -/
lemma sr2lkrw_vals_par {pre esv : List ℤ} {n m : ℕ} (hlen : pre.length + esv.length = n)
    (hm : esv.length = m) (hpre : 0 < pre.length) (PB : ℤ) (μ : ℕ → ℤ) :
    ([v 0, v n] ++ (List.range m).map fun i => v (n - m + i)).map
        (·.val ⟨Function.update (frame (pre ++ esv)) n PB, μ⟩) =
      [pre.getD 0 0, PB] ++ esv := by
  simp only [List.map_append, List.map_cons, List.map_nil, Expr.val]
  rw [Function.update_of_ne (by omega), Function.update_self]
  congr 1
  · simp [frame, List.getD_eq_getElem?_getD, List.getElem?_append_left hpre]
  · apply List.ext_getElem
    · simp [hm]
    · intro i h1 h2
      simp only [List.map_map, List.getElem_map, List.getElem_range, Function.comp, Expr.val]
      have hi : i < m := by simpa using h1
      rw [Function.update_of_ne (by omega)]
      simp only [frame, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by omega), show n - m + i - pre.length = i by omega,
        List.getElem?_eq_getElem (by omega)]
      rfl

/-- **The wrapper meets** what the consumer meets after the param procedure. `pre` are the
arguments before the parameters `esv`; `F = pre[f]`; `PB = F + bnd`. -/
theorem sr2lkrw_meets {lim : Limits} {Q : Program} {p iPar iCons dp n f m : ℕ} {bnd : Expr}
    (hp : Q[p]? = some (sr2lkrwBody n f m iPar iCons bnd))
    {pre esv : List ℤ} (hlen : pre.length + esv.length = n) (hm : esv.length = m)
    (hf : f < pre.length) {μ : ℕ → ℤ} {PB : ℤ}
    (hPB : PB = pre.getD f 0 + bnd.val ⟨frame (pre ++ esv), μ⟩)
    (hbs : bnd.Safe lim ⟨frame (pre ++ esv), μ⟩) (hPBw : |PB| ≤ lim.word)
    {Tp Tc : ℕ} {Rp : (ℕ → ℤ) → Prop} {Rq : ℤ → (ℕ → ℤ) → Prop}
    (hpar : Meets lim Q iPar (dp + 1) ([pre.getD 0 0, PB] ++ esv) μ Tp fun _ μ' => Rp μ')
    (hcons : ∀ μ', Rp μ' → Meets lim Q iCons (dp + 1) (pre ++ esv ++ [PB]) μ' Tc Rq)
    (hd : dp < lim.depth) :
    Meets lim Q p dp (pre ++ esv) μ (Tp + Tc + bnd.cost + n + m + 10) Rq := by
  have hpre : 0 < pre.length := by omega
  refine Meets.of_body hp ?_
  unfold sr2lkrwBody
  have hF : (frame (pre ++ esv)) f = pre.getD f 0 := by
    simp [frame, List.getD_eq_getElem?_getD, List.getElem?_append_left hf]
  refine Ends.setThen ?_ ⟨trivial, hbs, by
    simp only [Expr.val, Op.eval]; rw [hF, ← hPB]; exact hPBw⟩ (by simp [Expr.cost]; omega)
  have hval : (v f +' bnd).val ⟨frame (pre ++ esv), μ⟩ = PB := by
    simp only [Expr.val, Op.eval]; rw [hF, hPB]
  rw [hval]
  refine Ends.callThen hpar (fun r μ' hR => ?_) ⟨fun e he => by
      simp only [List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at he
      rcases he with ((rfl | rfl) | ⟨_, _, rfl⟩) <;> trivial,
      sr2lkrw_vals_par hlen hm hpre PB μ⟩ hd ?_
  · refine Ends.callLast (hcons μ' hR) (fun r' μ'' hQ => ?_)
      ⟨sr2lkrw_safe_vars lim _ _, ?_⟩ hd ?_
    · simpa using hQ
    · exact sr2lkrw_vals_cons (vals := pre ++ esv) (n := n) (by simp; omega) PB r μ'
    · rw [sr2lkrw_cost_vars]
      simp only [List.length_range, List.map_append, List.map_cons, List.map_nil,
        List.sum_append, List.sum_cons, List.sum_nil, Expr.cost]
      have := sr2lkrw_cost_vars ((List.range m).map fun i => n - m + i)
      simp only [List.map_map, List.length_map, List.length_range] at this
      simp only [List.map_map, Function.comp_def] at *
      simp [Expr.cost] at this ⊢
      omega
  · simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
      List.sum_nil, Expr.cost, List.map_map, Function.comp_def]
    simp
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
# Shared-rows 2.8532298: kind RAM library, kind procedures from a param block
(`ModSr2LayKindRamLibWrapKind`)

Family-agnostic (prefix `sr2lkrw`). `Sr2lkrwParts S L menu η fam` packages
* a **param procedure** `par` (args `[N, PB] ++ es`): writes the param block `parOf N es`
  (`np` words) at `PB`, touches nothing below `PB`;
* five **consumers** `dims, pe, wFrame, wEdges, wTups`, with the arguments of the kind procedure
  followed by `PB`, where `PB = F + bnd`, `F` the free address of the procedure and
  `bnd = c (N + numR + numI + numJ + 2^w + 1)^d` (`sr2lkrwBnd`). A consumer may assume the param
  block at `PB` and its need at `PB + np`; it writes its output in `[F, F + bnd)`.

`sr2lkrw_kindRam X har : Sr2lcKindRam S L menu η fam` builds the five kind procedures with the
wrapper `sr2lkrwBody` (ModSr2LayKindRamLibWrap); times `sr2lkrwT` = param time + consumer time +
`12 d + 2 m + 50`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. The bound expression -/

/-- `N + numR + numI + numJ + 2^w + 1` from the first five locals. -/
def sr2lkrwS : Expr := v 0 +' v 1 +' v 2 +' v 3 +' v 4 +' k 1

/-- `c · S^d`. -/
def sr2lkrwPolyE (c : ℕ) : ℕ → Expr
  | 0 => k c
  | d + 1 => sr2lkrwS *' sr2lkrwPolyE c d

/-- The sum `N + numR + numI + numJ + 2^w + 1` of a parameter list. -/
def sr2lkrwSum (ps : List ℕ) : ℕ :=
  ps.getD 0 0 + ps.getD 1 0 + ps.getD 2 0 + ps.getD 3 0 + ps.getD 4 0 + 1

/-- The output bound `c · S^d`. -/
def sr2lkrwBnd (c d : ℕ) (ps : List ℕ) : ℕ := c * sr2lkrwSum ps ^ d

lemma sr2lkrwPolyE_cost (c d : ℕ) : (sr2lkrwPolyE c d).cost = 12 * d + 1 := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [sr2lkrwPolyE, Expr.cost, sr2lkrwS, ih]; ring

lemma sr2lkrwS_val {σ : State} {ps : List ℕ} (h : ∀ i < 5, σ.loc i = (ps.getD i 0 : ℤ)) :
    sr2lkrwS.val σ = (sr2lkrwSum ps : ℤ) := by
  simp only [sr2lkrwS, Expr.val, Op.eval, h 0 (by norm_num), h 1 (by norm_num),
    h 2 (by norm_num), h 3 (by norm_num), h 4 (by norm_num), sr2lkrwSum]
  push_cast; ring

lemma sr2lkrwPolyE_val {σ : State} {ps : List ℕ} (h : ∀ i < 5, σ.loc i = (ps.getD i 0 : ℤ))
    (c d : ℕ) : (sr2lkrwPolyE c d).val σ = (sr2lkrwBnd c d ps : ℤ) := by
  induction d with
  | zero => simp [sr2lkrwPolyE, Expr.val, sr2lkrwBnd]
  | succ d ih =>
    simp only [sr2lkrwPolyE, Expr.val, Op.eval, ih, sr2lkrwS_val h, sr2lkrwBnd]
    push_cast; ring

lemma sr2lkrwPolyE_safe {lim : Limits} {σ : State} {ps : List ℕ}
    (h : ∀ i < 5, σ.loc i = (ps.getD i 0 : ℤ)) (c d : ℕ)
    (hw : (((c + 1) * sr2lkrwSum ps ^ (d + 1) : ℕ) : ℤ) ≤ lim.word) :
    (sr2lkrwPolyE c d).Safe lim σ := by
  have hS1 : 1 ≤ sr2lkrwSum ps := by unfold sr2lkrwSum; omega
  have hSw : (sr2lkrwSum ps : ℤ) ≤ lim.word := by
    refine le_trans ?_ hw
    have : sr2lkrwSum ps ≤ (c + 1) * sr2lkrwSum ps ^ (d + 1) :=
      calc sr2lkrwSum ps = 1 * sr2lkrwSum ps ^ 1 := by ring
        _ ≤ (c + 1) * sr2lkrwSum ps ^ (d + 1) :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hS1 (by omega))
    exact_mod_cast this
  have hSs : sr2lkrwS.Safe lim σ := by
    have e0 := h 0 (by norm_num); have e1 := h 1 (by norm_num); have e2 := h 2 (by norm_num)
    have e3 := h 3 (by norm_num); have e4 := h 4 (by norm_num)
    have hs : (sr2lkrwSum ps : ℤ) = ((ps.getD 0 0 : ℕ) : ℤ) + (ps.getD 1 0 : ℕ) +
        (ps.getD 2 0 : ℕ) + (ps.getD 3 0 : ℕ) + (ps.getD 4 0 : ℕ) + 1 := by
      unfold sr2lkrwSum; push_cast; ring
    have n0 : (0 : ℤ) ≤ (ps.getD 0 0 : ℕ) := Nat.cast_nonneg _
    have n1 : (0 : ℤ) ≤ (ps.getD 1 0 : ℕ) := Nat.cast_nonneg _
    have n2 : (0 : ℤ) ≤ (ps.getD 2 0 : ℕ) := Nat.cast_nonneg _
    have n3 : (0 : ℤ) ≤ (ps.getD 3 0 : ℕ) := Nat.cast_nonneg _
    have n4 : (0 : ℤ) ≤ (ps.getD 4 0 : ℕ) := Nat.cast_nonneg _
    simp only [sr2lkrwS, Expr.Safe, Expr.val, Op.eval, e0, e1, e2, e3, e4]
    repeat' apply And.intro
    all_goals first
      | trivial
      | (rw [abs_of_nonneg (by positivity)]; linarith)
      | (push_cast; linarith)
  induction d with
  | zero =>
    show ((c : ℕ) : ℤ) ≤ lim.word
    refine le_trans ?_ hw
    have : c ≤ (c + 1) * sr2lkrwSum ps ^ (0 + 1) := by rw [zero_add, pow_one]; nlinarith
    exact_mod_cast this
  | succ d ih =>
    have hw' : (((c + 1) * sr2lkrwSum ps ^ (d + 1) : ℕ) : ℤ) ≤ lim.word := le_trans
      (by exact_mod_cast Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hS1 (by omega))) hw
    refine ⟨hSs, ih hw', ?_⟩
    show |sr2lkrwS.val σ * (sr2lkrwPolyE c d).val σ| ≤ lim.word
    rw [sr2lkrwS_val h, sr2lkrwPolyE_val h, abs_of_nonneg (by positivity)]
    refine le_trans ?_ hw
    have : sr2lkrwSum ps * sr2lkrwBnd c d ps ≤ (c + 1) * sr2lkrwSum ps ^ (d + 1 + 1) := by
      unfold sr2lkrwBnd
      calc sr2lkrwSum ps * (c * sr2lkrwSum ps ^ d) = c * sr2lkrwSum ps ^ (d + 1) := by ring
        _ ≤ (c + 1) * sr2lkrwSum ps ^ (d + 1 + 1) :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hS1 (by omega))
    push_cast at this ⊢; exact_mod_cast this

/-! ## 2. The need of a wrapped kind procedure -/

/-- The total of a need. -/
def sr2lkrwNTot (n : Need) : ℕ := n.word + n.cells + n.depth

/-- The common need bound of the wrapped kind procedures at `ps = [N, numR, numI, numJ, 2^w]`:
the bound expression, the param block, the param procedure (at `[N]`), the consumers. -/
def sr2lkrwNB (c d np : ℕ) (needP needC : List ℕ → Need) (ps : List ℕ) : ℕ :=
  (c + 1) * sr2lkrwSum ps ^ (d + 1) + np + sr2lkrwNTot (needP [ps.getD 0 0]) +
    sr2lkrwNTot (needC ps) + 1

/-- The need of the wrapped kind procedures. -/
def sr2lkrwNeedK (c d np : ℕ) (needP needC : List ℕ → Need) (ps : List ℕ) : Need :=
  ⟨sr2lkrwNB c d np needP needC ps, sr2lkrwNB c d np needP needC ps,
    sr2lkrwNB c d np needP needC ps⟩

lemma sr2lkrw_bnd_le (c d : ℕ) (ps : List ℕ) :
    sr2lkrwBnd c d ps ≤ (c + 1) * sr2lkrwSum ps ^ (d + 1) := by
  have hS1 : 1 ≤ sr2lkrwSum ps := by unfold sr2lkrwSum; omega
  unfold sr2lkrwBnd
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hS1 (by omega))

/-- **Splitting the need**: the param procedure at `F + bnd`, the consumer at `F + bnd + np`, one
level deeper; the bound and `PB` fit in a word. -/
lemma sr2lkrw_need_split {c d np : ℕ} {needP needC : List ℕ → Need} {ps : List ℕ}
    {lim : Limits} {F dp : ℕ} (h : (sr2lkrwNeedK c d np needP needC ps).Ok lim F dp) :
    (needP [ps.getD 0 0]).Ok lim (F + sr2lkrwBnd c d ps) (dp + 1) ∧
      (needC ps).Ok lim (F + sr2lkrwBnd c d ps + np) (dp + 1) ∧ dp < lim.depth ∧
      (((F + sr2lkrwBnd c d ps : ℕ) : ℤ) ≤ lim.word) ∧
      ((((c + 1) * sr2lkrwSum ps ^ (d + 1) : ℕ) : ℤ) ≤ lim.word) := by
  obtain ⟨hw, hc, hs, hd⟩ := h
  simp only [sr2lkrwNeedK] at hw hc hd
  have hb := sr2lkrw_bnd_le c d ps
  set B := sr2lkrwNB c d np needP needC ps with hB
  have hBe : B = (c + 1) * sr2lkrwSum ps ^ (d + 1) + np + sr2lkrwNTot (needP [ps.getD 0 0]) +
      sr2lkrwNTot (needC ps) + 1 := rfl
  unfold sr2lkrwNTot at hBe
  have hle : ∀ x : ℕ, x ≤ B → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hw
  have hcZ : ((F + sr2lkrwBnd c d ps : ℕ) : ℤ) ≤ (lim.space : ℤ) := by
    exact_mod_cast (show F + sr2lkrwBnd c d ps ≤ lim.space by omega)
  refine ⟨⟨hle _ (by omega), by omega, hs, by omega⟩, ⟨hle _ (by omega), by omega, hs, by omega⟩,
    by omega, hcZ.trans hs, hle _ (by omega)⟩

theorem sr2lkrw_getD_le (ps : List ℕ) (i : ℕ) : ps.getD i 0 + 1 ≤ (ps.map (· + 1)).prod := by
  induction ps generalizing i with
  | nil => simp
  | cons a t ih =>
    have h1 : 1 ≤ (t.map (· + 1)).prod := by
      have := Light.one_le_polyBound 0 1 t; simpa [polyBound] using this
    cases i with
    | zero => simp only [List.getD_cons_zero, List.map_cons, List.prod_cons]; nlinarith
    | succ i =>
      simp only [List.getD_cons_succ, List.map_cons, List.prod_cons]
      have := ih i; nlinarith

/-- The total need is polynomial. -/
theorem sr2lkrwNeedK_poly (c d np : ℕ) {needP needC : List ℕ → Need} (hP : PolyNeedN needP)
    (hC : PolyNeedN needC) : PolyNeedN (sr2lkrwNeedK c d np needP needC) := by
  obtain ⟨sP, kP, hP⟩ := hP
  obtain ⟨sC, kC, hC⟩ := hC
  set KA := d + 1 + kP + kC + 1 with hKA
  set Ct := (c + 1) * 32 ^ (d + 1) + np + 3 * 2 ^ sP + 3 * 2 ^ sC + 1 with hCt
  refine ⟨Ct, KA, fun ps => ?_⟩
  set U := (ps.map (· + 1)).prod with hU
  have hU1 : 1 ≤ U := by have := Light.one_le_polyBound 0 1 ps; simpa [polyBound] using this
  have hg : ∀ i, ps.getD i 0 + 1 ≤ U := sr2lkrw_getD_le ps
  have hPK : ∀ a, a ≤ KA → U ^ a ≤ U ^ KA := fun a ha => Nat.pow_le_pow_right hU1 ha
  have hpb : polyBound Ct KA ps = 2 ^ Ct * U ^ KA := rfl
  have hCt2 : Ct ≤ 2 ^ Ct := (Nat.lt_two_pow_self).le
  have hS : sr2lkrwSum ps ≤ 32 * U := by
    unfold sr2lkrwSum
    have := hg 0; have := hg 1; have := hg 2; have := hg 3; have := hg 4; omega
  have t1 : (c + 1) * sr2lkrwSum ps ^ (d + 1) ≤ (c + 1) * 32 ^ (d + 1) * U ^ KA := by
    have : sr2lkrwSum ps ^ (d + 1) ≤ (32 * U) ^ (d + 1) := Nat.pow_le_pow_left hS _
    rw [mul_pow] at this
    have h2 := hPK (d + 1) (by omega)
    calc (c + 1) * sr2lkrwSum ps ^ (d + 1) ≤ (c + 1) * (32 ^ (d + 1) * U ^ (d + 1)) :=
          Nat.mul_le_mul_left _ this
      _ ≤ (c + 1) * (32 ^ (d + 1) * U ^ KA) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)
      _ = _ := by ring
  have t2 : sr2lkrwNTot (needP [ps.getD 0 0]) ≤ 3 * (2 ^ sP * U ^ KA) := by
    obtain ⟨a1, a2, a3⟩ := hP [ps.getD 0 0]
    have hb : polyBound sP kP [ps.getD 0 0] ≤ 2 ^ sP * U ^ KA := by
      simp only [polyBound, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (hg 0) _).trans (hPK kP (by omega)))
    unfold sr2lkrwNTot; omega
  have t3 : sr2lkrwNTot (needC ps) ≤ 3 * (2 ^ sC * U ^ KA) := by
    obtain ⟨a1, a2, a3⟩ := hC ps
    have hb : polyBound sC kC ps ≤ 2 ^ sC * U ^ KA :=
      Nat.mul_le_mul_left _ (hPK kC (by omega))
    unfold sr2lkrwNTot; omega
  have hU' : 1 ≤ U ^ KA := Nat.one_le_pow _ _ hU1
  have hall : sr2lkrwNB c d np needP needC ps ≤ Ct * U ^ KA := by
    unfold sr2lkrwNB
    have : Ct * U ^ KA = (c + 1) * 32 ^ (d + 1) * U ^ KA + np * U ^ KA + 3 * (2 ^ sP * U ^ KA) +
        3 * (2 ^ sC * U ^ KA) + U ^ KA := by rw [hCt]; ring
    rw [this]
    have : np ≤ np * U ^ KA := Nat.le_mul_of_pos_right _ hU'
    omega
  have hfin : sr2lkrwNB c d np needP needC ps ≤ polyBound Ct KA ps := by
    rw [hpb]; exact hall.trans (Nat.mul_le_mul_right _ hCt2)
  exact ⟨hfin, hfin, hfin⟩

/-! ## 3. One wrapped kind procedure -/

/-- The need parameters `[N, numR, numI, numJ, 2^w]` of a kind procedure. -/
abbrev sr2lkrwPs (N numR numI numJ w : ℕ) : List ℕ := [N, numR, numI, numJ, 2 ^ w]

lemma sr2lkrw_args_len {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) (N nP POOL SLOTS : ℕ) :
    (sr2lcArgs csr N nP POOL SLOTS).length = 14 := by
  simp [sr2lcArgs, sr2stCsrArgs]

lemma sr2lkrw_args_loc {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w}
    {μ : ℕ → ℤ} (csr : SrListCsr inst μ) (N nP POOL SLOTS : ℕ) (Y : List ℤ) (μ' : ℕ → ℤ) :
    ∀ i < 5, (⟨frame (sr2lcArgs csr N nP POOL SLOTS ++ Y), μ'⟩ : State).loc i =
      ((sr2lkrwPs N numR numI numJ w).getD i 0 : ℤ) := by
  intro i hi
  interval_cases i <;> simp [frame, sr2lcArgs]

/-- **Running a wrapped kind procedure**: `X` are the procedure's own arguments after
`sr2lcArgs` (the free address `F` at `X[f]`), `es` the parameters. -/
theorem sr2lkrw_run {lim : Limits} {Q : Program} {p iPar iCons dp x m : ℕ} {c d np : ℕ}
    {needP needC : List ℕ → Need} {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w}
    {μ : ℕ → ℤ} (csr : SrListCsr inst μ) {N POOL SLOTS : ℕ} (X : List ℤ) (es : List ℕ)
    {F f : ℕ} (hx : X.length = x) (hm : es.length = m) (hf : f < x) (hF : X.getD f 0 = (F : ℤ))
    (hp : Q[p]? = some (sr2lkrwBody (14 + x + m) (14 + f) m iPar iCons (sr2lkrwPolyE c d)))
    (hK : (sr2lkrwNeedK c d np needP needC (sr2lkrwPs N numR numI numJ w)).Ok lim F dp)
    {Tp Tc : ℕ} {Rp : (ℕ → ℤ) → Prop} {Rq : ℤ → (ℕ → ℤ) → Prop}
    (hpar : Meets lim Q iPar (dp + 1)
      ([(N : ℤ), ((F + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) : ℕ) : ℤ)] ++
        es.map (fun e : ℕ => (e : ℤ))) μ Tp fun _ μ' => Rp μ')
    (hcons : ∀ μ', Rp μ' → Meets lim Q iCons (dp + 1)
      (sr2lcArgs csr N nP POOL SLOTS ++ X ++ es.map (fun e : ℕ => (e : ℤ)) ++
        [((F + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) : ℕ) : ℤ)]) μ' Tc Rq) :
    Meets lim Q p dp (sr2lcArgs csr N nP POOL SLOTS ++ X ++ es.map (fun e : ℕ => (e : ℤ))) μ
      (Tp + Tc + 12 * d + 2 * m + x + 30) Rq := by
  obtain ⟨-, -, hdp, hPBw, hbw⟩ := sr2lkrw_need_split hK
  have h14 := sr2lkrw_args_len csr N nP POOL SLOTS
  have hloc := sr2lkrw_args_loc csr N nP POOL SLOTS (X ++ es.map (fun e : ℕ => (e : ℤ))) μ
  rw [← List.append_assoc] at hloc
  have h0 : (sr2lcArgs csr N nP POOL SLOTS ++ X).getD 0 0 = (N : ℤ) := by simp [sr2lcArgs]
  have hgf : (sr2lcArgs csr N nP POOL SLOTS ++ X).getD (14 + f) 0 = (F : ℤ) := by
    rw [← hF]
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega), h14, show 14 + f - 14 = f by omega]
  have hm' := sr2lkrw_meets (pre := sr2lcArgs csr N nP POOL SLOTS ++ X)
    (esv := es.map (fun e : ℕ => (e : ℤ)))
    (PB := ((F + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) : ℕ) : ℤ)) hp
    (by simp [h14, hx, hm]) (by simp [hm]) (by simp [h14, hx]; omega)
    (by rw [hgf, sr2lkrwPolyE_val hloc]; push_cast; ring)
    (sr2lkrwPolyE_safe hloc c d hbw) (by rw [abs_of_nonneg (by positivity)]; exact hPBw)
    (by rw [h0]; exact hpar) hcons hdp
  exact hm'.mono_time (by rw [sr2lkrwPolyE_cost]; omega)

/-! ## 4. The parts and the kind procedures -/

/-- **The parts of a param-block kind RAM**: one program holding the param procedure and the five
consumers. Every consumer has the contract of the kind procedure, with the param block at
`PB = F + bnd` as an extra last argument, its need at `PB + np`, and its output inside
`[F, F + bnd)`. -/
structure Sr2lkrwParts (S : Sr2NodeSpec) (L : Sr2LaySpec) (menu : List (List IncFactor × ℕ))
    (η : ℚ) (fam : Sr2lcFamMap) where
  P : Program
  iPar : ℕ
  iDm : ℕ
  iPe : ℕ
  iFr : ℕ
  iEd : ℕ
  iTu : ℕ
  /-- Size threshold: the five consumers are claimed only for `N0 ≤ N` (default `0`). -/
  N0 : ℕ := 0
  /-- Length of the param block. -/
  np : ℕ
  /-- The param block at `(N, es)`. -/
  parOf : ℕ → List ℕ → List ℤ
  /-- The output bound `c (N + numR + numI + numJ + 2^w + 1)^d`. -/
  c : ℕ
  d : ℕ
  needP : List ℕ → Need
  needC : List ℕ → Need
  hneedP : PolyNeedN needP
  hneedC : PolyNeedN needC
  Tpar : ℕ → List ℕ → ℕ
  Tdm : ℕ → List ℕ → ℕ
  Tpe : ℕ → List ℕ → ℕ
  Tfr : ℕ → List ℕ → ℕ
  Ted : ℕ → List ℕ → ℕ
  Ttu : ℕ → List ℕ → ℕ
  /-- The param procedure: args `[N, PB] ++ es`. -/
  par : ∀ (R : Program) (lim : Limits) (dp N : ℕ) (es : List ℕ) (μ : ℕ → ℤ) (PB : ℕ),
    S.dom (es.map (srExchRate N)) → (needP [N]).Ok lim PB dp →
    Meets lim (P ++ R) iPar dp ([(N : ℤ), (PB : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ))) μ
      (Tpar N es) (fun _ μ' => Seg μ' PB (parOf N es) ∧ ∀ a < PB, μ' a = μ a)
  dims : ∀ (R : Program) (lim : Limits) (dp N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
      (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
      (π : Fin numJ → Fin nP) (POOL SLOTS OUT : ℕ),
      N0 ≤ N → Sr2lcPre S η N es inst μ csr lim π POOL SLOTS OUT →
      Seg μ (OUT + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w)) (parOf N es) →
      (needC (sr2lkrwPs N numR numI numJ w)).Ok lim (OUT + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) + np) dp →
      Meets lim (P ++ R) iDm dp
        (sr2lcArgs csr N nP POOL SLOTS ++ [(OUT : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ)) ++
          [((OUT + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) : ℕ) : ℤ)]) μ
        (Tdm N es)
        (fun _ μ' => μ' OUT = ((fam N es inst π (Sr2lcRd.ofCsr csr)).nd : ℤ) ∧
          μ' (OUT + 1) = ((fam N es inst π (Sr2lcRd.ofCsr csr)).rad : ℤ) ∧
          μ' (OUT + 2) = ((fam N es inst π (Sr2lcRd.ofCsr csr)).si : ℤ) ∧
          μ' (OUT + 3) = ((fam N es inst π (Sr2lcRd.ofCsr csr)).nPv : ℤ) ∧
          ∀ a < OUT, μ' a = μ a)
  pe : ∀ (R : Program) (lim : Limits) (dp N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
      (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
      (π : Fin numJ → Fin nP) (POOL SLOTS FR BASE : ℕ) (pre : List ℕ),
      N0 ≤ N → Sr2lcPre S η N es inst μ csr lim π POOL SLOTS BASE →
      pre.length ≤ (fam N es inst π (Sr2lcRd.ofCsr csr)).nd →
      (∀ x ∈ pre, x < (fam N es inst π (Sr2lcRd.ofCsr csr)).rad) →
      Sr2lcDigitsAt μ FR pre → FR + (fam N es inst π (Sr2lcRd.ofCsr csr)).nd ≤ BASE →
      Seg μ (BASE + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w)) (parOf N es) →
      (needC (sr2lkrwPs N numR numI numJ w)).Ok lim (BASE + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) + np) dp →
      Meets lim (P ++ R) iPe dp
        (sr2lcArgs csr N nP POOL SLOTS ++ [(pre.length : ℤ), (FR : ℤ), (BASE : ℤ)] ++
          es.map (fun e : ℕ => (e : ℤ)) ++ [((BASE + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) : ℕ) : ℤ)]) μ
        (Tpe N es)
        (fun res μ' => res = ((fam N es inst π (Sr2lcRd.ofCsr csr)).pe pre : ℤ) ∧
          ∀ a < BASE, μ' a = μ a)
  wFrame : ∀ (R : Program) (lim : Limits) (dp N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
      (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
      (π : Fin numJ → Fin nP) (POOL SLOTS FR OUT : ℕ)
      (φ : Fin (fam N es inst π (Sr2lcRd.ofCsr csr)).nd →
        Fin (fam N es inst π (Sr2lcRd.ofCsr csr)).rad),
      N0 ≤ N → Sr2lcPre S η N es inst μ csr lim π POOL SLOTS OUT →
      (fam N es inst π (Sr2lcRd.ofCsr csr)).pe (sr2lcDigits φ) ≤
        (fam N es inst π (Sr2lcRd.ofCsr csr)).peB →
      Sr2lcDigitsAt μ FR (sr2lcDigits φ) → FR + (fam N es inst π (Sr2lcRd.ofCsr csr)).nd ≤ OUT →
      Seg μ (OUT + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w)) (parOf N es) →
      (needC (sr2lkrwPs N numR numI numJ w)).Ok lim (OUT + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) + np) dp →
      Meets lim (P ++ R) iFr dp
        (sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (OUT : ℤ)] ++
          es.map (fun e : ℕ => (e : ℤ)) ++ [((OUT + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) : ℕ) : ℤ)]) μ
        (Tfr N es)
        (fun res μ' => ∃ END : ℕ, res = (END : ℤ) ∧ OUT ≤ END ∧ END ≤ OUT + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) ∧
          Sr2lcFrameLoc μ' OUT END menu ((fam N es inst π (Sr2lcRd.ofCsr csr)).frame φ) ∧
          ∀ a < OUT, μ' a = μ a)
  wEdges : ∀ (R : Program) (lim : Limits) (dp N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
      (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
      (π : Fin numJ → Fin nP) (POOL SLOTS FR OUTC EDG : ℕ)
      (φ : Fin (fam N es inst π (Sr2lcRd.ofCsr csr)).nd →
        Fin (fam N es inst π (Sr2lcRd.ofCsr csr)).rad),
      N0 ≤ N → Sr2lcPre S η N es inst μ csr lim π POOL SLOTS OUTC →
      (fam N es inst π (Sr2lcRd.ofCsr csr)).pe (sr2lcDigits φ) ≤
        (fam N es inst π (Sr2lcRd.ofCsr csr)).peB →
      Sr2lcDigitsAt μ FR (sr2lcDigits φ) →
      FR + (fam N es inst π (Sr2lcRd.ofCsr csr)).nd ≤ OUTC → OUTC < EDG →
      Seg μ (EDG + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w)) (parOf N es) →
      (needC (sr2lkrwPs N numR numI numJ w)).Ok lim (EDG + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) + np) dp →
      Meets lim (P ++ R) iEd dp
        (sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (OUTC : ℤ), (EDG : ℤ)] ++
          es.map (fun e : ℕ => (e : ℤ)) ++ [((EDG + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) : ℕ) : ℤ)]) μ
        (Ted N es)
        (fun res μ' => ∃ CLS END : ℕ, res = (END : ℤ) ∧ μ' OUTC = (CLS : ℤ) ∧ EDG ≤ CLS ∧
          CLS ≤ END ∧ END ≤ EDG + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) ∧
          Sr2lcEdgesLoc μ' EDG CLS L.nb END inst
            ((fam N es inst π (Sr2lcRd.ofCsr csr)).pv π)
            ((fam N es inst π (Sr2lcRd.ofCsr csr)).frame φ)
            ((fam N es inst π (Sr2lcRd.ofCsr csr)).etup φ)
            (((fam N es inst π (Sr2lcRd.ofCsr csr)).tups φ sr2lcξ0).map fun c => (c.pop, c.sig)) ∧
          (∀ a < EDG, a ≠ OUTC → μ' a = μ a))
  wTups : ∀ (R : Program) (lim : Limits) (dp N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
      (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
      (π : Fin numJ → Fin nP) (POOL SLOTS FR PH TUP : ℕ)
      (φ : Fin (fam N es inst π (Sr2lcRd.ofCsr csr)).nd →
        Fin (fam N es inst π (Sr2lcRd.ofCsr csr)).rad)
      (ξ : ℕ → ZMod (2 ^ w)),
      N0 ≤ N → Sr2lcPre S η N es inst μ csr lim π POOL SLOTS TUP →
      (fam N es inst π (Sr2lcRd.ofCsr csr)).pe (sr2lcDigits φ) ≤
        (fam N es inst π (Sr2lcRd.ofCsr csr)).peB →
      Sr2lcDigitsAt μ FR (sr2lcDigits φ) → FR + (fam N es inst π (Sr2lcRd.ofCsr csr)).nd ≤ TUP →
      Sr2lcPhasesAt μ PH ((fam N es inst π (Sr2lcRd.ofCsr csr)).frame φ).nCls ξ →
      PH + ((fam N es inst π (Sr2lcRd.ofCsr csr)).frame φ).nCls ≤ TUP →
      Seg μ (TUP + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w)) (parOf N es) →
      (needC (sr2lkrwPs N numR numI numJ w)).Ok lim (TUP + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) + np) dp →
      Meets lim (P ++ R) iTu dp
        (sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (PH : ℤ), (TUP : ℤ)] ++
          es.map (fun e : ℕ => (e : ℤ)) ++ [((TUP + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) : ℕ) : ℤ)]) μ
        (Ttu N es)
        (fun res μ' => ∃ TEND : ℕ, res = (TEND : ℤ) ∧ TUP ≤ TEND ∧ TEND ≤ TUP + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) ∧
          Sr2TupMemLoc μ' TUP TEND ((fam N es inst π (Sr2lcRd.ofCsr csr)).tups φ ξ) ∧
          ∀ a < TUP, μ' a = μ a)

/-- The five wrapper bodies (dims, pe, wFrame, wEdges, wTups). -/
def sr2lkrwW (m iPar iDm iPe iFr iEd iTu c d : ℕ) : Program :=
  [sr2lkrwBody (14 + 1 + m) (14 + 0) m iPar iDm (sr2lkrwPolyE c d),
    sr2lkrwBody (14 + 3 + m) (14 + 2) m iPar iPe (sr2lkrwPolyE c d),
    sr2lkrwBody (14 + 2 + m) (14 + 1) m iPar iFr (sr2lkrwPolyE c d),
    sr2lkrwBody (14 + 3 + m) (14 + 2) m iPar iEd (sr2lkrwPolyE c d),
    sr2lkrwBody (14 + 3 + m) (14 + 2) m iPar iTu (sr2lkrwPolyE c d)]

lemma sr2lkrw_bnd_le_cells (c d np : ℕ) (needP needC : List ℕ → Need) (ps : List ℕ) :
    sr2lkrwBnd c d ps ≤ (sr2lkrwNeedK c d np needP needC ps).cells := by
  have := sr2lkrw_bnd_le c d ps
  simp only [sr2lkrwNeedK, sr2lkrwNB]
  omega

namespace Sr2lkrwParts

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {menu : List (List IncFactor × ℕ)} {η : ℚ}
  {fam : Sr2lcFamMap}

/-- The program of the kind procedures: the parts, then the five wrappers. -/
def prog (X : Sr2lkrwParts S L menu η fam) (m : ℕ) : Program :=
  X.P ++ sr2lkrwW m X.iPar X.iDm X.iPe X.iFr X.iEd X.iTu X.c X.d

lemma prog_get (X : Sr2lkrwParts S L menu η fam) (m : ℕ) (R : Program) (i : ℕ) (hi : i < 5) :
    (X.P ++ (sr2lkrwW m X.iPar X.iDm X.iPe X.iFr X.iEd X.iTu X.c X.d ++ R))[X.P.length + i]? =
      (sr2lkrwW m X.iPar X.iDm X.iPe X.iFr X.iEd X.iTu X.c X.d)[i]? := by
  rw [List.getElem?_append_right (by omega), show X.P.length + i - X.P.length = i by omega,
    List.getElem?_append_left (by simp [sr2lkrwW]; omega)]

/-- **The kind procedures from the parts.** -/
def kindRam (X : Sr2lkrwParts S L menu η fam) (m : ℕ) (har : Sr2Arity S m) :
    Sr2lcKindRam S L menu η fam where
  P := X.prog m
  iDims := X.P.length + 0
  iPe := X.P.length + 1
  iFrame := X.P.length + 2
  iEdges := X.P.length + 3
  iTups := X.P.length + 4
  need := sr2lkrwNeedK X.c X.d X.np X.needP X.needC
  N0 := X.N0
  hneed := sr2lkrwNeedK_poly _ _ _ X.hneedP X.hneedC
  Tdm N es := X.Tpar N es + X.Tdm N es + 12 * X.d + 2 * m + 1 + 30
  Tpe N es := X.Tpar N es + X.Tpe N es + 12 * X.d + 2 * m + 3 + 30
  Tfr N es := X.Tpar N es + X.Tfr N es + 12 * X.d + 2 * m + 2 + 30
  Ted N es := X.Tpar N es + X.Ted N es + 12 * X.d + 2 * m + 3 + 30
  Ttu N es := X.Tpar N es + X.Ttu N es + 12 * X.d + 2 * m + 3 + 30
  dims := by
    intro R lim dp N es numR numI numJ w nP inst μ csr π POOL SLOTS OUT hN0 hpre hneed
    have hm : es.length = m := by simpa using har _ hpre.dom
    obtain ⟨hnP, hnC, -, -, -⟩ := sr2lkrw_need_split hneed
    unfold prog
    rw [List.append_assoc]
    refine sr2lkrw_run (x := 1) (f := 0) csr [(OUT : ℤ)] es rfl hm (by norm_num) rfl
      (by rw [prog_get X m R 0 (by norm_num)]; rfl) hneed
      (X.par _ lim (dp + 1) N es μ _ hpre.dom hnP) (fun μ' ⟨hseg, hkeep⟩ => ?_)
    have hreg : ∀ a, sr2stIn csr a → μ' a = μ a := fun a ha =>
      hkeep a (by have := hpre.room.below a ha; omega)
    have hpool : ∀ a, POOL ≤ a → a < POOL + numJ → μ' a = μ a := fun a _ h2 =>
      hkeep a (by have := hpre.pool_below; omega)
    refine (X.dims _ lim (dp + 1) N es numR numI numJ w nP inst μ' (sr2lcmPreMoveR csr hreg) π
      POOL SLOTS OUT hN0 (sr2lcmPreMoveR_pre hpre hreg hpool le_rfl) hseg hnC).mono le_rfl
      fun r μ'' h => ?_
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun a ha => (h.2.2.2.2 a ha).trans (hkeep a (by omega))⟩
  pe := by
    intro R lim dp N es numR numI numJ w nP inst μ csr π POOL SLOTS FR BASE pre hN0 hpre
      hlen hrad
      hdig hFR hneed
    have hm : es.length = m := by simpa using har _ hpre.dom
    obtain ⟨hnP, hnC, -, -, -⟩ := sr2lkrw_need_split hneed
    unfold prog
    rw [List.append_assoc]
    refine sr2lkrw_run (x := 3) (f := 2) csr [(pre.length : ℤ), (FR : ℤ), (BASE : ℤ)] es rfl hm
      (by norm_num) rfl (by rw [prog_get X m R 1 (by norm_num)]; rfl) hneed
      (X.par _ lim (dp + 1) N es μ _ hpre.dom hnP) (fun μ' ⟨hseg, hkeep⟩ => ?_)
    have hreg : ∀ a, sr2stIn csr a → μ' a = μ a := fun a ha =>
      hkeep a (by have := hpre.room.below a ha; omega)
    have hpool : ∀ a, POOL ≤ a → a < POOL + numJ → μ' a = μ a := fun a _ h2 =>
      hkeep a (by have := hpre.pool_below; omega)
    have hdig' : Sr2lcDigitsAt μ' FR pre := fun s hs => by
      rw [hkeep _ (by omega)]; exact hdig s hs
    refine (X.pe _ lim (dp + 1) N es numR numI numJ w nP inst μ' (sr2lcmPreMoveR csr hreg) π
      POOL SLOTS FR BASE pre hN0 (sr2lcmPreMoveR_pre hpre hreg hpool le_rfl) hlen hrad hdig' hFR
      hseg hnC).mono le_rfl fun r μ'' h => ?_
    exact ⟨h.1, fun a ha => (h.2 a ha).trans (hkeep a (by omega))⟩
  wFrame := by
    intro R lim dp N es numR numI numJ w nP inst μ csr π POOL SLOTS FR OUT φ hN0 hpre hgood
      hdig hFR
      hneed
    have hm : es.length = m := by simpa using har _ hpre.dom
    obtain ⟨hnP, hnC, -, -, -⟩ := sr2lkrw_need_split hneed
    have hcells : sr2lkrwBnd X.c X.d (sr2lkrwPs N numR numI numJ w) ≤
        (sr2lkrwNeedK X.c X.d X.np X.needP X.needC [N, numR, numI, numJ, 2 ^ w]).cells :=
      sr2lkrw_bnd_le_cells X.c X.d X.np X.needP X.needC (sr2lkrwPs N numR numI numJ w)
    unfold prog
    rw [List.append_assoc]
    refine sr2lkrw_run (x := 2) (f := 1) csr [(FR : ℤ), (OUT : ℤ)] es rfl hm
      (by norm_num) rfl (by rw [prog_get X m R 2 (by norm_num)]; rfl) hneed
      (X.par _ lim (dp + 1) N es μ _ hpre.dom hnP) (fun μ' ⟨hseg, hkeep⟩ => ?_)
    have hreg : ∀ a, sr2stIn csr a → μ' a = μ a := fun a ha =>
      hkeep a (by have := hpre.room.below a ha; omega)
    have hpool : ∀ a, POOL ≤ a → a < POOL + numJ → μ' a = μ a := fun a _ h2 =>
      hkeep a (by have := hpre.pool_below; omega)
    have hdig' : Sr2lcDigitsAt μ' FR (sr2lcDigits φ) := fun s hs => by
      have hs' : s < (fam N es inst π (Sr2lcRd.ofCsr csr)).nd := by
        simpa [sr2lcDigits] using hs
      rw [hkeep _ (by omega)]; exact hdig s hs
    refine (X.wFrame _ lim (dp + 1) N es numR numI numJ w nP inst μ' (sr2lcmPreMoveR csr hreg) π
      POOL SLOTS FR OUT φ hN0 (sr2lcmPreMoveR_pre hpre hreg hpool le_rfl) hgood hdig' hFR
      hseg hnC).mono le_rfl fun r μ'' h => ?_
    obtain ⟨END, h1, h2, h3, h4, h5⟩ := h
    exact ⟨END, h1, h2, by omega, h4, fun a ha => (h5 a ha).trans (hkeep a (by omega))⟩
  wEdges := by
    intro R lim dp N es numR numI numJ w nP inst μ csr π POOL SLOTS FR OUTC EDG φ hN0 hpre
      hgood hdig
      hFR hlt hneed
    have hm : es.length = m := by simpa using har _ hpre.dom
    obtain ⟨hnP, hnC, -, -, -⟩ := sr2lkrw_need_split hneed
    have hcells : sr2lkrwBnd X.c X.d (sr2lkrwPs N numR numI numJ w) ≤
        (sr2lkrwNeedK X.c X.d X.np X.needP X.needC [N, numR, numI, numJ, 2 ^ w]).cells :=
      sr2lkrw_bnd_le_cells X.c X.d X.np X.needP X.needC (sr2lkrwPs N numR numI numJ w)
    unfold prog
    rw [List.append_assoc]
    refine sr2lkrw_run (x := 3) (f := 2) csr [(FR : ℤ), (OUTC : ℤ), (EDG : ℤ)] es rfl hm
      (by norm_num) rfl (by rw [prog_get X m R 3 (by norm_num)]; rfl) hneed
      (X.par _ lim (dp + 1) N es μ _ hpre.dom hnP) (fun μ' ⟨hseg, hkeep⟩ => ?_)
    have hreg : ∀ a, sr2stIn csr a → μ' a = μ a := fun a ha =>
      hkeep a (by have := hpre.room.below a ha; omega)
    have hpool : ∀ a, POOL ≤ a → a < POOL + numJ → μ' a = μ a := fun a _ h2 =>
      hkeep a (by have := hpre.pool_below; omega)
    have hdig' : Sr2lcDigitsAt μ' FR (sr2lcDigits φ) := fun s hs => by
      have hs' : s < (fam N es inst π (Sr2lcRd.ofCsr csr)).nd := by
        simpa [sr2lcDigits] using hs
      rw [hkeep _ (by omega)]; exact hdig s hs
    refine (X.wEdges _ lim (dp + 1) N es numR numI numJ w nP inst μ' (sr2lcmPreMoveR csr hreg) π
      POOL SLOTS FR OUTC EDG φ hN0 (sr2lcmPreMoveR_pre hpre hreg hpool le_rfl) hgood hdig' hFR
      hlt
      hseg hnC).mono le_rfl fun r μ'' h => ?_
    obtain ⟨CLS, END, h1, h2, h3, h4, h5, h6, h7⟩ := h
    exact ⟨CLS, END, h1, h2, h3, h4, by omega, h6,
      fun a ha hne => (h7 a ha hne).trans (hkeep a (by omega))⟩
  wTups := by
    intro R lim dp N es numR numI numJ w nP inst μ csr π POOL SLOTS FR PH TUP φ ξ hN0 hpre
      hgood hdig
      hFR hph hPH hneed
    have hm : es.length = m := by simpa using har _ hpre.dom
    obtain ⟨hnP, hnC, -, -, -⟩ := sr2lkrw_need_split hneed
    have hcells : sr2lkrwBnd X.c X.d (sr2lkrwPs N numR numI numJ w) ≤
        (sr2lkrwNeedK X.c X.d X.np X.needP X.needC [N, numR, numI, numJ, 2 ^ w]).cells :=
      sr2lkrw_bnd_le_cells X.c X.d X.np X.needP X.needC (sr2lkrwPs N numR numI numJ w)
    unfold prog
    rw [List.append_assoc]
    refine sr2lkrw_run (x := 3) (f := 2) csr [(FR : ℤ), (PH : ℤ), (TUP : ℤ)] es rfl hm
      (by norm_num) rfl (by rw [prog_get X m R 4 (by norm_num)]; rfl) hneed
      (X.par _ lim (dp + 1) N es μ _ hpre.dom hnP) (fun μ' ⟨hseg, hkeep⟩ => ?_)
    have hreg : ∀ a, sr2stIn csr a → μ' a = μ a := fun a ha =>
      hkeep a (by have := hpre.room.below a ha; omega)
    have hpool : ∀ a, POOL ≤ a → a < POOL + numJ → μ' a = μ a := fun a _ h2 =>
      hkeep a (by have := hpre.pool_below; omega)
    have hdig' : Sr2lcDigitsAt μ' FR (sr2lcDigits φ) := fun s hs => by
      have hs' : s < (fam N es inst π (Sr2lcRd.ofCsr csr)).nd := by
        simpa [sr2lcDigits] using hs
      rw [hkeep _ (by omega)]; exact hdig s hs
    have hph' : Sr2lcPhasesAt μ' PH ((fam N es inst π (Sr2lcRd.ofCsr csr)).frame φ).nCls ξ :=
      fun c hc => by rw [hkeep _ (by omega)]; exact hph c hc
    refine (X.wTups _ lim (dp + 1) N es numR numI numJ w nP inst μ' (sr2lcmPreMoveR csr hreg) π
      POOL SLOTS FR PH TUP φ ξ hN0 (sr2lcmPreMoveR_pre hpre hreg hpool le_rfl) hgood hdig' hFR
      hph'
      hPH hseg hnC).mono le_rfl fun r μ'' h => ?_
    obtain ⟨TEND, h1, h2, h3, h4, h5⟩ := h
    exact ⟨TEND, h1, h2, by omega, h4, fun a ha => (h5 a ha).trans (hkeep a (by omega))⟩

end Sr2lkrwParts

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
# Shared-rows 2.8532298: kind RAM library, the `dims` consumer (`ModSr2LayKindRamLibDims`)

Family-agnostic (prefix `sr2lkrd`). For a family with single receivers (`nPv = nP`) whose param
block starts with `[nd, rad, si]`, the `dims` consumer (args `sr2lcArgs ++ [OUT] ++ es ++ [PB]`)
copies the three words from `PB` to `OUT … OUT + 2` and writes `nP` (local `11`) at `OUT + 3`:
`sr2lkrd_meets`, in `40` steps.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The `dims` consumer for `m` parameters: `PB` is local `15 + m`, `OUT` local `14`, `nP`
local `11`. -/
def sr2lkrdBody (m : ℕ) : Stmt :=
  .store (v 14) (.load (v (15 + m))) ;;
    (.store (v 14 +' k 1) (.load (v (15 + m) +' k 1)) ;;
      (.store (v 14 +' k 2) (.load (v (15 + m) +' k 2)) ;;
        .store (v 14 +' k 3) (v 11)))

/-- **The `dims` consumer meets** its contract. -/
theorem sr2lkrd_meets {lim : Limits} {P : Program} {p dp m : ℕ} (hp : P[p]? = some (sr2lkrdBody m))
    {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) {N POOL SLOTS OUT PB : ℕ} (es : List ℕ) (hm : es.length = m)
    {l : List ℤ} (hseg : Seg μ PB l) (hl : 3 ≤ l.length) (hgap : OUT + 4 ≤ PB)
    (hsp : PB + 3 ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) :
    Meets lim P p dp (sr2lcArgs csr N nP POOL SLOTS ++ [(OUT : ℤ)] ++
        es.map (fun e : ℕ => (e : ℤ)) ++ [(PB : ℤ)]) μ 40
      (fun _ μ' => μ' OUT = l[0]'(by omega) ∧ μ' (OUT + 1) = l[1]'(by omega) ∧
        μ' (OUT + 2) = l[2]'(by omega) ∧ μ' (OUT + 3) = (nP : ℤ) ∧ ∀ a < OUT, μ' a = μ a) := by
  refine Meets.of_body hp ?_
  set vals := sr2lcArgs csr N nP POOL SLOTS ++ [(OUT : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ)) ++
    [(PB : ℤ)] with hvals
  have h14 := sr2lkrw_args_len csr N nP POOL SLOTS
  have hO : frame vals 14 = (OUT : ℤ) := by
    simp only [hvals, frame, List.getD_eq_getElem?_getD]
    rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by omega), h14]
    simp
  have hP : frame vals (15 + m) = (PB : ℤ) := by
    simp only [frame, List.getD_eq_getElem?_getD]
    rw [hvals, List.getElem?_append_right (by simp [h14, hm]; omega)]
    simp [h14, hm, show 15 + m - (14 + (m + 1)) = 0 by omega]
  have hN : frame vals 11 = (nP : ℤ) := by
    simp only [hvals, frame, List.getD_eq_getElem?_getD]
    rw [List.append_assoc, List.append_assoc, List.getElem?_append_left (by omega)]
    simp [sr2lcArgs, sr2stCsrArgs]
  have hw : ∀ x : ℕ, x ≤ lim.space → |(x : ℤ)| ≤ lim.word := fun x hx => by
    rw [abs_of_nonneg (by positivity)]; exact le_trans (by exact_mod_cast hx) hsw
  have ad : ∀ x : ℕ, x < lim.space → lim.Addr (x : ℤ) := fun x hx =>
    ⟨by positivity, by exact_mod_cast hx⟩
  have hl0 := hseg 0 (by omega)
  have hl1 := hseg 1 (by omega)
  have hl2 := hseg 2 (by omega)
  simp only [Nat.add_zero] at hl0
  have hO' : (OUT : ℤ) + 4 ≤ PB := by exact_mod_cast hgap
  have hP' : (PB : ℤ) + 3 ≤ lim.space := by exact_mod_cast hsp
  unfold sr2lkrdBody
  generalize frame vals = loc at hO hP hN ⊢
  refine Ends.storeThen ?_ (by light_side [hO, hP]) (by light_time)
  refine Ends.storeThen ?_ (by light_side [hO, hP]) (by light_time)
  refine Ends.storeThen ?_ (by light_side [hO, hP]) (by light_time)
  refine Ends.storeLast ?_ (by light_side [hO, hP, hN]) (by light_time)
  simp only [Expr.val, Op.eval, hO, hP, hN]
  have e1 : ((OUT : ℤ) + 1).toNat = OUT + 1 := by omega
  have e2 : ((OUT : ℤ) + 2).toNat = OUT + 2 := by omega
  have e3 : ((OUT : ℤ) + 3).toNat = OUT + 3 := by omega
  have f1 : ((PB : ℤ) + 1).toNat = PB + 1 := by omega
  have f2 : ((PB : ℤ) + 2).toNat = PB + 2 := by omega
  simp only [Nat.cast_one, Nat.cast_ofNat, e1, e2, e3, f1, f2, Int.toNat_natCast]
  refine ⟨?_, ?_, ?_, ?_, fun a ha => ?_⟩
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_self, hl0]
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_self, Function.update_of_ne (by omega), hl1]
  · rw [Function.update_of_ne (by omega), Function.update_self,
      Function.update_of_ne (by omega), Function.update_of_ne (by omega), hl2]
  · rw [Function.update_self]
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega)]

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
# W16(d) nested kind RAM: the `dims` consumer with a pool box (`ModSr2LayNestedKindRamDims`)

Prefix `sr2lnkrd`. Like `sr2lkrdBody` (ModSr2LayKindRamLibDims), but for a family whose pool box
is `nPv = max nP PA` (`sr2lnkdNPv`): the param block starts with `[nd, rad, si, PA]`; the
consumer copies the first three words to `OUT … OUT + 2` and writes `max nP PA` at `OUT + 3`
(`sr2lnkrd_meets`, `40` steps).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The box `dims` consumer for `m` parameters: `PB` is local `15 + m`, `OUT` local `14`, `nP`
local `11`. -/
def sr2lnkrdBody (m : ℕ) : Stmt :=
  .store (v 14) (.load (v (15 + m))) ;;
    (.store (v 14 +' k 1) (.load (v (15 + m) +' k 1)) ;;
      (.store (v 14 +' k 2) (.load (v (15 + m) +' k 2)) ;;
        .ite (v 11 <' .load (v (15 + m) +' k 3))
          (.store (v 14 +' k 3) (.load (v (15 + m) +' k 3)))
          (.store (v 14 +' k 3) (v 11))))

/-- **The box `dims` consumer meets** its contract. -/
theorem sr2lnkrd_meets {lim : Limits} {P : Program} {p dp m : ℕ}
    (hp : P[p]? = some (sr2lnkrdBody m))
    {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) {N POOL SLOTS OUT PB : ℕ} (es : List ℕ) (hm : es.length = m)
    {l : List ℤ} (hseg : Seg μ PB l) (hl : 4 ≤ l.length) (hgap : OUT + 4 ≤ PB)
    (hsp : PB + 4 ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hnP : (nP : ℤ) ≤ lim.word) (hl3 : |l[3]'(by omega)| ≤ lim.word) :
    Meets lim P p dp (sr2lcArgs csr N nP POOL SLOTS ++ [(OUT : ℤ)] ++
        es.map (fun e : ℕ => (e : ℤ)) ++ [(PB : ℤ)]) μ 40
      (fun _ μ' => μ' OUT = l[0]'(by omega) ∧ μ' (OUT + 1) = l[1]'(by omega) ∧
        μ' (OUT + 2) = l[2]'(by omega) ∧ μ' (OUT + 3) = max (nP : ℤ) (l[3]'(by omega)) ∧
        ∀ a < OUT, μ' a = μ a) := by
  refine Meets.of_body hp ?_
  set vals := sr2lcArgs csr N nP POOL SLOTS ++ [(OUT : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ)) ++
    [(PB : ℤ)] with hvals
  have h14 := sr2lkrw_args_len csr N nP POOL SLOTS
  have hO : frame vals 14 = (OUT : ℤ) := by
    simp only [hvals, frame, List.getD_eq_getElem?_getD]
    rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by omega), h14]
    simp
  have hP : frame vals (15 + m) = (PB : ℤ) := by
    simp only [frame, List.getD_eq_getElem?_getD]
    rw [hvals, List.getElem?_append_right (by simp [h14, hm]; omega)]
    simp [h14, hm, show 15 + m - (14 + (m + 1)) = 0 by omega]
  have hN : frame vals 11 = (nP : ℤ) := by
    simp only [hvals, frame, List.getD_eq_getElem?_getD]
    rw [List.append_assoc, List.append_assoc, List.getElem?_append_left (by omega)]
    simp [sr2lcArgs, sr2stCsrArgs]
  have hl0 := hseg 0 (by omega)
  have hl1 := hseg 1 (by omega)
  have hl2 := hseg 2 (by omega)
  have hl3' := hseg 3 (by omega)
  simp only [Nat.add_zero] at hl0
  have hO' : (OUT : ℤ) + 4 ≤ PB := by exact_mod_cast hgap
  have hP' : (PB : ℤ) + 4 ≤ lim.space := by exact_mod_cast hsp
  have e1 : ((OUT : ℤ) + 1).toNat = OUT + 1 := by omega
  have e2 : ((OUT : ℤ) + 2).toNat = OUT + 2 := by omega
  have e3 : ((OUT : ℤ) + 3).toNat = OUT + 3 := by omega
  have f1 : ((PB : ℤ) + 1).toNat = PB + 1 := by omega
  have f2 : ((PB : ℤ) + 2).toNat = PB + 2 := by omega
  have f3 : ((PB : ℤ) + 3).toNat = PB + 3 := by omega
  unfold sr2lnkrdBody
  generalize frame vals = loc at hO hP hN ⊢
  refine Ends.storeThen ?_ (by light_side [hO, hP]) (by light_time)
  refine Ends.storeThen ?_ (by light_side [hO, hP]) (by light_time)
  refine Ends.storeThen ?_ (by light_side [hO, hP]) (by light_time)
  -- the memory after the three copies
  have r0 : Function.update μ OUT (μ PB) (PB + 1) = μ (PB + 1) :=
    Function.update_of_ne (by omega) _ _
  have r1 : Function.update (Function.update μ OUT (μ PB)) (OUT + 1) (μ (PB + 1)) (PB + 2) =
      μ (PB + 2) := by
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  simp only [Expr.val, Op.eval, hO, hP, Nat.cast_one, Nat.cast_ofNat, Int.toNat_natCast, e1, e2,
    f1, f2, r0, r1]
  set μ3 := Function.update (Function.update (Function.update μ OUT (μ PB)) (OUT + 1)
    (μ (PB + 1))) (OUT + 2) (μ (PB + 2)) with hμ3
  have m3 : μ3 (PB + 3) = l[3]'(by omega) := by
    rw [hμ3, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), hl3']
  have m0 : μ3 OUT = l[0]'(by omega) := by
    rw [hμ3, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_self, hl0]
  have m1 : μ3 (OUT + 1) = l[1]'(by omega) := by
    rw [hμ3, Function.update_of_ne (by omega), Function.update_self, hl1]
  have m2 : μ3 (OUT + 2) = l[2]'(by omega) := by
    rw [hμ3, Function.update_self, hl2]
  have mk : ∀ a < OUT, μ3 a = μ a := fun a ha => by
    rw [hμ3, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
  have hl3a := abs_le.1 hl3
  have hval3 : (Expr.load (v (15 + m) +' k 3)).val ⟨loc, μ3⟩ = l[3]'(by omega) := by
    simp only [Expr.val, Op.eval, hP, Nat.cast_ofNat, f3]; exact m3
  have hsafe3 : (Expr.load (v (15 + m) +' k 3)).Safe lim ⟨loc, μ3⟩ := by
    light_side [hP]
  refine Ends.iteLast (fun hc => ?_) (fun hc => ?_) ⟨by light_side [hN], hsafe3⟩
    (by light_time)
  · have hlt : (nP : ℤ) < l[3]'(by omega) := by
      simp only [Cond.Holds] at hc; rw [hval3] at hc; simpa [Expr.val, hN] using hc
    refine Ends.storeLast ?_ ⟨by light_side [hO], hsafe3, by light_side [hO]⟩ (by light_time)
    rw [hval3]
    simp only [Expr.val, Op.eval, hO, Nat.cast_ofNat, e3]
    refine ⟨?_, ?_, ?_, ?_, fun a ha => ?_⟩
    · rw [Function.update_of_ne (by omega), m0]
    · rw [Function.update_of_ne (by omega), m1]
    · rw [Function.update_of_ne (by omega), m2]
    · rw [Function.update_self, max_eq_right hlt.le]
    · rw [Function.update_of_ne (by omega), mk a ha]
  · have hle : l[3]'(by omega) ≤ (nP : ℤ) := by
      simp only [Cond.Holds] at hc; rw [hval3] at hc; simpa [Expr.val, hN] using hc
    refine Ends.storeLast ?_ ⟨by light_side [hO], by light_side [hN], by light_side [hO]⟩
      (by light_time)
    simp only [Expr.val, Op.eval, hO, hN, Nat.cast_ofNat, e3]
    refine ⟨?_, ?_, ?_, ?_, fun a ha => ?_⟩
    · rw [Function.update_of_ne (by omega), m0]
    · rw [Function.update_of_ne (by omega), m1]
    · rw [Function.update_of_ne (by omega), m2]
    · rw [Function.update_self, max_eq_left hle]
    · rw [Function.update_of_ne (by omega), mk a ha]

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
# Dense visible kind, param block: cells as family quantities (`ModSr2LayVisKindDenseRamBr`)

Prefix `sr2lvkdx`. The cells of the dense param block `sr2lvkdqPar L W η N es` (the final block
`sr2lvkdxG = run of sr2lvkdqL at sr2lvkdqG0`) are the quantities of the family
`sr2lvkdFamAt S L W η N es …` (`sr2lvkdx_vals`, structure `Sr2lvkdxVals`): `nd = nT·Bt`, `rad`,
`si`, `n`, `nK`, the section widths, the copies `Ns`, `t`, `ks`, the menu index of the entry,
`nc`, the weight powers and the offsets.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- The final param block (as a function). -/
noncomputable def sr2lvkdxG (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) : ℕ → ℤ :=
  sr2lkriRun 0 (sr2lvkdqL L W η) (sr2lvkdqG0 L W η N es)

/-! ## 1. Range sums -/

/-- A per-block function on `ℕ` (`0` outside `nb`). -/
def sr2lvkdxN {nb : ℕ} (f : Fin nb → ℕ) (i : ℕ) : ℕ := if h : i < nb then f ⟨i, h⟩ else 0

theorem sr2lvkdx_sum_lt {nb : ℕ} (f : Fin nb → ℕ) (j : Fin nb) :
    ∑ i ∈ univ.filter (· < j), f i = ∑ i ∈ range j.val, sr2lvkdxN f i := by
  have hmap : (univ.filter (· < j)).map Fin.valEmbedding = range j.val := by
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hx; exact ⟨⟨x, by omega⟩, by simpa [Fin.lt_def] using hx, rfl⟩
  rw [← hmap, sum_map]
  refine sum_congr rfl fun i _ => ?_
  simp [sr2lvkdxN, i.isLt]

theorem sr2lvkdx_sum_all {nb : ℕ} (f : Fin nb → ℕ) :
    ∑ i, f i = ∑ i ∈ range nb, sr2lvkdxN f i := by
  rw [Finset.sum_range (sr2lvkdxN f)]
  refine sum_congr rfl fun i _ => ?_
  simp [sr2lvkdxN, i.isLt]

/-! ## 2. The linear-form cells -/

theorem sr2lvkdx_sp_val (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (x : ℕ)
    (lf : ℕ → ℤ × ℤ) (n : ℕ) :
    (sr2lvkdqSp L W η x).val lf n = (sr2lvkdqSp0 L W η x).val lf n := rfl

theorem sr2lvkdx_gz (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) (x : ℕ) (h3 : 3 ≤ x) (hx : x < sr2lvkdqE L.nb) :
    sr2lvkdyGZ L W η N es x =
      ((sr2lvkdqSp0 L W η x).val (sr2lvkdqLf0 L N es) (Nat.log2 N) : ℤ) := by
  rw [sr2lvkdy_gz_lin L W η N es x h3 hx, sr2lvkdx_sp_val]

theorem sr2lvkdx_lf (L : Sr2LaySpec) (N : ℕ) (es : List ℕ) :
    ∀ j : Fin L.nb, 0 < (sr2lvkdqLf0 L N es j).2 ∧
      L.lam (sr2lvkdXs N es) j = (sr2lvkdqLf0 L N es j).1 / (sr2lvkdqLf0 L N es j).2 :=
  sr2lvkdq_lf0 L N es

section vals

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L) (W : Fin L.nb → Sr2VisWord)
  {η : ℚ} {N : ℕ} {es : List ℕ} (hdom : S.dom (sr2lvkdXs N es))
include hL hdom

theorem sr2lvkdx_lam_sum : ∑ j, L.lam (sr2lvkdXs N es) j = 1 := hL.lam_sum _ hdom

theorem sr2lvkdx_gz3 : sr2lvkdyGZ L W η N es 3 = (Nat.log2 N : ℤ) := by
  rw [sr2lvkdx_gz L W η N es 3 le_rfl (by unfold sr2lvkdqE; omega)]
  simp only [sr2lvkdqSp0, ite_true]
  rw [sr2lvkdpb_val_form (sr2lvkdqNS L) (fun _ => (1 : ℚ)) rfl (by simp [sr2lvkdqNS])
    (by simp [sr2lvkdqNS]) _ _ (sr2lvkdx_lf L N es)]
  simp only [sr2lvkdqNS, Bool.false_eq_true, ite_false, one_mul, add_zero]
  rw [sr2lvkdx_lam_sum hL hdom, one_mul, Nat.floor_natCast]

omit hL hdom in
theorem sr2lvkdx_gz4 : sr2lvkdyGZ L W η N es 4 = ((sr2lvkdGeoOf L W N es).nK : ℤ) := by
  rw [sr2lvkdx_gz L W η N es 4 (by omega) (by unfold sr2lvkdqE; omega)]
  simp only [sr2lvkdqSp0, show (4 : ℕ) ≠ 3 by omega, ite_false, ite_true]
  rw [sr2lvkdpb_nK_val L W N es _ (sr2lvkdx_lf L N es)]

theorem sr2lvkdx_gz56 :
    sr2lvkdyGZ L W η N es 5 = (⌈((S.st (sr2lvkdXs N es)).R + (S.st (sr2lvkdXs N es)).B -
      L.k (sr2lvkdXs N es)) * ((Nat.log2 N : ℚ) + 1)⌉₊ : ℤ) ∧
    sr2lvkdyGZ L W η N es 6 = (⌈((S.st (sr2lvkdXs N es)).B -
      L.k (sr2lvkdXs N es)) * ((Nat.log2 N : ℚ) + 1)⌉₊ : ℤ) := by
  have h := sr2lvkdpb_Pw_val S L N es (hL.st _ hdom) _ (sr2lvkdx_lf L N es)
  rw [sr2lvkdx_gz L W η N es 5 (by omega) (by unfold sr2lvkdqE; omega),
    sr2lvkdx_gz L W η N es 6 (by omega) (by unfold sr2lvkdqE; omega)]
  simp only [sr2lvkdqSp0, show (5 : ℕ) ≠ 3 by omega, show (5 : ℕ) ≠ 4 by omega,
    show (6 : ℕ) ≠ 3 by omega, show (6 : ℕ) ≠ 4 by omega, show (6 : ℕ) ≠ 5 by omega,
    ite_false, ite_true]
  exact ⟨by rw [h.1], by rw [h.2]⟩

/-- The three tile-index rates. -/
theorem sr2lvkdx_mix3 :
    ∑ j, L.lam (sr2lvkdXs N es) j * (L.blk j).s.R = (S.st (sr2lvkdXs N es)).R ∧
    ∑ j, L.lam (sr2lvkdXs N es) j * ((L.blk j).s.A - (L.blk j).s.X) =
      (S.st (sr2lvkdXs N es)).A - (S.st (sr2lvkdXs N es)).X ∧
    ∑ j, L.lam (sr2lvkdXs N es) j * ((L.blk j).s.B - (L.blk j).s.G) =
      (S.st (sr2lvkdXs N es)).B - (S.st (sr2lvkdXs N es)).G := by
  rw [hL.st _ hdom]
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Sr2LaySpec.st, Sr2LaySpec.mix, mul_sub, Finset.sum_sub_distrib]

theorem sr2lvkdx_gz789 :
    sr2lvkdyGZ L W η N es 7 =
      (⌈((S.st (sr2lvkdXs N es)).R + η) / sr2lvkdStep η⌉₊ : ℤ) ∧
    sr2lvkdyGZ L W η N es 8 = (⌈((S.st (sr2lvkdXs N es)).A - (S.st (sr2lvkdXs N es)).X + η) /
      sr2lvkdStep η⌉₊ : ℤ) ∧
    sr2lvkdyGZ L W η N es 9 = (⌈((S.st (sr2lvkdXs N es)).B - (S.st (sr2lvkdXs N es)).G + η) /
      sr2lvkdStep η⌉₊ : ℤ) := by
  obtain ⟨m1, m2, m3⟩ := sr2lvkdx_mix3 hL hdom
  have hs := sr2lvkdx_lam_sum hL hdom
  rw [sr2lvkdx_gz L W η N es 7 (by omega) (by unfold sr2lvkdqE; omega),
    sr2lvkdx_gz L W η N es 8 (by omega) (by unfold sr2lvkdqE; omega),
    sr2lvkdx_gz L W η N es 9 (by omega) (by unfold sr2lvkdqE; omega)]
  simp only [sr2lvkdqSp0, show (7 : ℕ) ≠ 3 by omega, show (7 : ℕ) ≠ 4 by omega,
    show (7 : ℕ) ≠ 5 by omega, show (7 : ℕ) ≠ 6 by omega,
    show (8 : ℕ) ≠ 3 by omega, show (8 : ℕ) ≠ 4 by omega, show (8 : ℕ) ≠ 5 by omega,
    show (8 : ℕ) ≠ 6 by omega, show (8 : ℕ) ≠ 7 by omega,
    show (9 : ℕ) ≠ 3 by omega, show (9 : ℕ) ≠ 4 by omega, show (9 : ℕ) ≠ 5 by omega,
    show (9 : ℕ) ≠ 6 by omega, show (9 : ℕ) ≠ 7 by omega, show (9 : ℕ) ≠ 8 by omega,
    ite_false, ite_true]
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [sr2lvkdpb_Si_val _ _ _ _ _ _ (sr2lvkdx_lf L N es) hs]
  · rw [m1]
  · rw [m2]
  · rw [m3]

omit hL hdom in
theorem sr2lvkdx_gzb (j : Fin L.nb) :
    sr2lvkdyGZ L W η N es (10 + 5 * j.val) = ((sr2lvkdGeoOf L W N es).mF j : ℤ) ∧
    sr2lvkdyGZ L W η N es (10 + 5 * j.val + 1) = ((sr2lvkdGeoOf L W N es).fF j : ℤ) ∧
    sr2lvkdyGZ L W η N es (10 + 5 * j.val + 2) = ((sr2lvkdGeoOf L W N es).mO j : ℤ) ∧
    sr2lvkdyGZ L W η N es (10 + 5 * j.val + 3) = ((sr2lvkdGeoOf L W N es).fO j : ℤ) := by
  have hj := j.isLt
  obtain ⟨g0, g1, g2, g3⟩ := sr2lvkdpb_geo_val L W N es _ (sr2lvkdx_lf L N es) j
  have key : ∀ r < 4, sr2lvkdyGZ L W η N es (10 + 5 * j.val + r) =
      ((sr2lvkdpbGeoS L W j r).val (sr2lvkdqLf0 L N es) (Nat.log2 N) : ℤ) := by
    intro r hr
    rw [sr2lvkdx_gz L W η N es _ (by omega) (by unfold sr2lvkdqE; omega)]
    have e1 : (10 + 5 * j.val + r - 10) / 5 = j.val := by omega
    have e2 : (10 + 5 * j.val + r - 10) % 5 = r := by omega
    unfold sr2lvkdqSp0
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), dif_pos (by rw [e1]; exact hj)]
    simp only [e2, show r ≠ 4 by omega, ite_false]
    congr 3
    exact Fin.ext e1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show 10 + 5 * j.val = 10 + 5 * j.val + 0 by rfl, key 0 (by omega), g0]
  · rw [key 1 (by omega), g1]
  · rw [key 2 (by omega), g2]
  · rw [key 3 (by omega), g3]

omit hL hdom in
theorem sr2lvkdx_gzNs (hη : 0 ≤ η) (j : Fin L.nb) :
    sr2lvkdyGZ L W η N es (10 + 5 * j.val + 4) = (sr2lvkdNs L W η N es j : ℤ) := by
  have hj := j.isLt
  rw [sr2lvkdx_gz L W η N es _ (by omega) (by unfold sr2lvkdqE; omega)]
  have e1 : (10 + 5 * j.val + 4 - 10) / 5 = j.val := by omega
  have e2 : (10 + 5 * j.val + 4 - 10) % 5 = 4 := by omega
  unfold sr2lvkdqSp0
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), dif_pos (by rw [e1]; exact hj)]
  simp only [e2, ite_true]
  rw [← sr2lvkdpb_Ns_val L W hη N es _ (sr2lvkdx_lf L N es) j]
  congr 3
  exact Fin.ext e1

end vals

/-! ## 3. Digits of the menu key -/

theorem sr2lvkdx_key_lt {b : ℕ} (hb : 0 < b) (d : ℕ → ℕ) (hd : ∀ i, d i < b) :
    ∀ j, ∑ i ∈ range j, d i * b ^ i < b ^ j
  | 0 => by simp
  | j + 1 => by
    rw [sum_range_succ, pow_succ]
    have ih := sr2lvkdx_key_lt hb d hd j
    have h1 : d j * b ^ j ≤ (b - 1) * b ^ j := Nat.mul_le_mul_right _ (by have := hd j; omega)
    have h2 : (b - 1) * b ^ j + b ^ j = b ^ j * b := by
      rw [mul_comm (b ^ j) b, ← Nat.succ_mul]; congr 1; omega
    omega

theorem sr2lvkdx_key_dig {b : ℕ} (hb : 0 < b) (d : ℕ → ℕ) (hd : ∀ i, d i < b) :
    ∀ j, ∀ i < j, (∑ r ∈ range j, d r * b ^ r) / b ^ i % b = d i
  | 0, i, hi => absurd hi (by omega)
  | j + 1, i, hi => by
    rw [sum_range_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · have e : d j * b ^ j = (d j * b ^ (j - i - 1) * b) * b ^ i := by
        rw [show b ^ j = b ^ (j - i - 1) * b * b ^ i by
          rw [← pow_succ, ← pow_add]; congr 1; omega]
        ring
      rw [e, Nat.add_mul_div_right _ _ (by positivity), Nat.add_mul_mod_self_right]
      exact sr2lvkdx_key_dig hb d hd j i hi
    · rw [Nat.add_mul_div_right _ _ (by positivity),
        Nat.div_eq_of_lt (sr2lvkdx_key_lt hb d hd i), zero_add, Nat.mod_eq_of_lt (hd i)]

/-- `⌈n/t⌉ ≤ 2K` when `t = ⌊T/K⌋` and `n ≤ T`. -/
theorem sr2lvkdx_copies_le {K T n : ℕ} (hK : 0 < K) (hn : n ≤ T) :
    sr2itCopies (sr2itRep K T) n ≤ 2 * K := by
  unfold sr2itCopies
  rcases Nat.eq_zero_or_pos (sr2itRep K T) with h0 | hpos
  · rw [h0]; simp
  · have hT := sr2itRep_lt K T hK
    have h2 : K * sr2itRep K T + K ≤ 2 * K * sr2itRep K T := by nlinarith
    have h3 : n + sr2itRep K T - 1 < (2 * K + 1) * sr2itRep K T := by
      have : (2 * K + 1) * sr2itRep K T = 2 * K * sr2itRep K T + sr2itRep K T := by ring
      omega
    exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hpos).mpr h3)

/-! ## 4. Prefix sums -/

theorem sr2lvkdx_pre {nb : ℕ} (g : ℕ → ℤ) (rs : List ℕ) (f : Fin nb → ℕ)
    (h : ∀ i (hi : i < nb), (rs.map fun r => g (10 + 5 * i + r)).sum = (f ⟨i, hi⟩ : ℤ)) :
    ∀ j ≤ nb, sr2lvkdvPre g rs j = ((∑ i ∈ range j, sr2lvkdxN f i : ℕ) : ℤ) := by
  intro j hj
  unfold sr2lvkdvPre
  push_cast
  refine sum_congr rfl fun i hi => ?_
  have hi' : i < nb := by simp at hi; omega
  rw [h i hi']
  simp [sr2lvkdxN, hi']

/-! ## 5. The final cells -/

/-- **The cells of the dense param block** as family quantities. -/
structure Sr2lvkdxVals (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ)
    (N : ℕ) (es : List ℕ) (g : ℕ → ℤ) : Prop where
  nd : g 0 = (((sr2lvkdGeoOf L W N es).nT * (sr2lvkdGeoOf L W N es).Bt : ℕ) : ℤ)
  rad : g 1 = 2
  si : g 2 = (sr2lvkdSi η (sr2lvkdHist S η N es).1 (sr2lvkdHist S η N es).2.1
    (sr2lvkdHist S η N es).2.2 : ℤ)
  n : g 3 = (Nat.log2 N : ℤ)
  nK : g 4 = ((sr2lvkdGeoOf L W N es).nK : ℤ)
  mF : ∀ j : Fin L.nb, g (10 + 5 * j.val) = ((sr2lvkdGeoOf L W N es).mF j : ℤ)
  fF : ∀ j : Fin L.nb, g (10 + 5 * j.val + 1) = ((sr2lvkdGeoOf L W N es).fF j : ℤ)
  mO : ∀ j : Fin L.nb, g (10 + 5 * j.val + 2) = ((sr2lvkdGeoOf L W N es).mO j : ℤ)
  fO : ∀ j : Fin L.nb, g (10 + 5 * j.val + 3) = ((sr2lvkdGeoOf L W N es).fO j : ℤ)
  ns : ∀ j : Fin L.nb, g (10 + 5 * j.val + 4) = (sr2lvkdNs L W η N es j : ℤ)
  bt : g (sr2lvkdqE L.nb) = ((sr2lvkdGeoOf L W N es).Bt : ℤ)
  nf : g (sr2lvkdqE L.nb + 1) = ((sr2lvkdGeoOf L W N es).NF : ℤ)
  ff : g (sr2lvkdqE L.nb + 2) = ((sr2lvkdGeoOf L W N es).FF : ℤ)
  no : g (sr2lvkdqE L.nb + 3) = ((sr2lvkdGeoOf L W N es).NO : ℤ)
  fo : g (sr2lvkdqE L.nb + 4) = ((sr2lvkdGeoOf L W N es).FO : ℤ)
  t : g (sr2lvkdqE L.nb + 5) = (sr2lvkdT L W η N es : ℤ)
  ie : ∃ ie : ℕ, g (sr2lvkdqE L.nb + 6) = (ie : ℤ) ∧
    (sr2lvkdMenu L W)[ie]? = some (sr2lvkdEnt L W η N es)
  nc : g (sr2lvkdqE L.nb + 7) = ((sr2lvkdGeoOf L W N es).nc : ℤ)
  pH : g (sr2lvkdqE L.nb + 8) = (sr2lvkdPw N ((S.st (sr2lvkdXs N es)).R +
    (S.st (sr2lvkdXs N es)).B - L.k (sr2lvkdXs N es)) : ℤ)
  pL : g (sr2lvkdqE L.nb + 9) = (sr2lvkdPw N ((S.st (sr2lvkdXs N es)).B -
    L.k (sr2lvkdXs N es)) : ℤ)
  nT : g (sr2lvkdqE L.nb + 11) = ((sr2lvkdGeoOf L W N es).nT : ℤ)
  offF : ∀ j : Fin L.nb, g (sr2lvkdqE L.nb + 16 + 3 * j.val) =
    ((sr2lvkdGeoOf L W N es).offF j : ℤ)
  offO : ∀ j : Fin L.nb, g (sr2lvkdqE L.nb + 16 + 3 * j.val + 1) =
    ((sr2lvkdGeoOf L W N es).offO j : ℤ)
  ks : ∀ j : Fin L.nb, g (sr2lvkdqE L.nb + 16 + 3 * j.val + 2) = (sr2lvkdKs L W η N es j : ℤ)
  ks_le : ∀ j : Fin L.nb, sr2lvkdKs L W η N es j ≤ sr2lvkdB L W

set_option maxHeartbeats 1000000 in
/-- **The values of the dense param block.** -/
theorem sr2lvkdx_vals {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (W : Fin L.nb → Sr2VisWord) {η : ℚ} (hη : 0 < η) {N : ℕ} {es : List ℕ}
    (hdom : S.dom (sr2lvkdXs N es)) : Sr2lvkdxVals S L W η N es (sr2lvkdxG L W η N es) := by
  show Sr2lvkdxVals S L W η N es (sr2lkriRun 0 (sr2lvkdqL L W η) (sr2lvkdqG0 L W η N es))
  have F := sr2lvkdy_fin L W η N es
  set G := sr2lvkdGeoOf L W N es with hG
  set gz := sr2lvkdyGZ L W η N es with hgz
  set c := sr2lvkdyC L W η with hc
  have cnb : c.nb = L.nb := rfl
  have cK : c.K = sr2lvkdK L W := rfl
  have cB : c.B = sr2lvkdB L W := rfl
  have ccap : c.cap = sr2lvkdCap η := rfl
  have ctab : c.tab = sr2lvkdqTab L W := rfl
  have hK := sr2lvkdm_K_pos L W
  have z3 := sr2lvkdx_gz3 (η := η) hL W hdom
  have z4 := sr2lvkdx_gz4 (η := η) W (N := N) (es := es)
  have z56 := sr2lvkdx_gz56 (η := η) hL W hdom
  have z789 := sr2lvkdx_gz789 (η := η) hL W hdom
  have zb := sr2lvkdx_gzb (η := η) W (N := N) (es := es)
  have zN := sr2lvkdx_gzNs (η := η) W (N := N) (es := es) hη.le
  rw [← hgz] at z3 z4 z56 z789 zb zN
  rw [← hG] at z4 zb
  have glin : ∀ x, 10 ≤ x → x < sr2lvkdqE L.nb →
      sr2lkriRun 0 (sr2lvkdqL L W η) (sr2lvkdqG0 L W η N es) x = gz x := fun x h1 h2 =>
    F.lin x (by omega) h2 (by omega) (by omega) (by omega)
  -- prefix sums
  have pF : c.nF gz = (G.NF : ℤ) := by
    unfold Sr2lvkdvC.nF
    rw [cnb, sr2lvkdx_pre gz [0, 1] G.wF (fun i hi => ?_) L.nb le_rfl, Sr2lvkdGeo.NF,
      sr2lvkdx_sum_all]
    have := zb ⟨i, hi⟩
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Sr2lvkdGeo.wF] at this ⊢
    rw [this.1, this.2.1]; push_cast; ring
  have pO : c.nO gz = (G.NO : ℤ) := by
    unfold Sr2lvkdvC.nO
    rw [cnb, sr2lvkdx_pre gz [2, 3] G.wO (fun i hi => ?_) L.nb le_rfl, Sr2lvkdGeo.NO,
      sr2lvkdx_sum_all]
    have := zb ⟨i, hi⟩
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Sr2lvkdGeo.wO] at this ⊢
    rw [this.2.2.1, this.2.2.2]; push_cast; ring
  have pS : c.nS gz = ((∑ j, sr2lvkdNs L W η N es j : ℕ) : ℤ) := by
    unfold Sr2lvkdvC.nS
    rw [cnb, sr2lvkdx_pre gz [4] (sr2lvkdNs L W η N es) (fun i hi => ?_) L.nb le_rfl,
      sr2lvkdx_sum_all]
    have := zN ⟨i, hi⟩
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at this ⊢
    exact this
  have ct : c.t gz = sr2lvkdT L W η N es := by
    unfold Sr2lvkdvC.t
    rw [pS, Int.toNat_natCast, cK]; rfl
  have cks : ∀ j : Fin L.nb, c.ks gz j.val = sr2lvkdKs L W η N es j := by
    intro j
    unfold Sr2lvkdvC.ks
    rw [zN j, Int.toNat_natCast, ct]; rfl
  have ks_le : ∀ j : Fin L.nb, sr2lvkdKs L W η N es j ≤ sr2lvkdB L W := by
    intro j
    refine (sr2lvkdx_copies_le hK ?_).trans (by unfold sr2lvkdB; omega)
    exact Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ j)
  have Fbt := F.bt; simp only [cnb] at Fbt
  have Fnf := F.nf; simp only [cnb] at Fnf
  have Fff := F.ff; simp only [cnb] at Fff
  have Fno := F.no; simp only [cnb] at Fno
  have Ffo := F.fo; simp only [cnb] at Ffo
  have Ft := F.t; simp only [cnb] at Ft
  have Fie := F.ie; simp only [cnb] at Fie
  have Fnc := F.nc; simp only [cnb] at Fnc
  have FpH := F.pH; simp only [cnb] at FpH
  have FpL := F.pL; simp only [cnb] at FpL
  have FnT := F.nT; simp only [cnb] at FnT
  have FoffF := F.offF; simp only [cnb] at FoffF
  have FoffO := F.offO; simp only [cnb] at FoffO
  have Fks := F.ks; simp only [cnb] at Fks
  refine ⟨?_, F.rad, ?_, ?_, ?_, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_,
    fun j => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun j => ?_, fun j => ?_,
    fun j => ?_, ks_le⟩
  · rw [F.nd, z4, pF, pO]; push_cast; simp only [Int.toNat_natCast]; rfl
  · rw [F.si]
    unfold Sr2lvkdvC.si Sr2lvkdvC.i7 Sr2lvkdvC.i8 Sr2lvkdvC.i9
    rw [z789.1, z789.2.1, z789.2.2, ccap]
    simp only [sr2lvkdSi, sr2lvkdIdx, sr2lvkdHist]
    push_cast
    rfl
  · rw [F.lin 3 le_rfl (by unfold sr2lvkdqE; omega) (by omega) (by omega) (by omega), z3]
  · rw [F.lin 4 (by omega) (by unfold sr2lvkdqE; omega) (by omega) (by omega) (by omega), z4]
  · rw [glin _ (by omega) (by have := j.isLt; unfold sr2lvkdqE; omega), zb j |>.1]
  · rw [glin _ (by omega) (by have := j.isLt; unfold sr2lvkdqE; omega), zb j |>.2.1]
  · rw [glin _ (by omega) (by have := j.isLt; unfold sr2lvkdqE; omega), zb j |>.2.2.1]
  · rw [glin _ (by omega) (by have := j.isLt; unfold sr2lvkdqE; omega), zb j |>.2.2.2]
  · rw [glin _ (by omega) (by have := j.isLt; unfold sr2lvkdqE; omega), zN j]
  · rw [Fbt, pF, pO]; push_cast; rfl
  · rw [Fnf, pF]
  · rw [Fff, sr2lvkdx_pre gz [1] G.fF (fun i hi => ?_) L.nb le_rfl, Sr2lvkdGeo.FF,
      sr2lvkdx_sum_all]
    have := zb ⟨i, hi⟩
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at this ⊢
    exact this.2.1
  · rw [Fno, pO]
  · rw [Ffo, sr2lvkdx_pre gz [3] G.fO (fun i hi => ?_) L.nb le_rfl, Sr2lvkdGeo.FO,
      sr2lvkdx_sum_all]
    have := zb ⟨i, hi⟩
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at this ⊢
    exact this.2.2.2
  · rw [Ft, ct]
  · classical
    refine ⟨_, Fie, ?_⟩
    have hb : 0 < sr2lvkdB L W + 1 := by omega
    set d := sr2lvkdxN (sr2lvkdKs L W η N es) with hd
    have hdb : ∀ i, d i < sr2lvkdB L W + 1 := by
      intro i; simp only [hd, sr2lvkdxN]; split_ifs with h
      · exact Nat.lt_succ_of_le (ks_le _)
      · omega
    have hkey : c.key gz = ∑ i ∈ range L.nb, d i * (sr2lvkdB L W + 1) ^ i := by
      unfold Sr2lvkdvC.key Sr2lvkdvC.keyH
      rw [cnb, cB]
      refine sum_congr rfl fun i hi => ?_
      have hi' : i < L.nb := by simpa using hi
      rw [cks ⟨i, hi'⟩]
      simp [hd, sr2lvkdxN, hi']
    have hlt := sr2lvkdx_key_lt hb d hdb L.nb
    rw [← hkey] at hlt
    have hdig : sr2lvkdqDig L.nb (sr2lvkdB L W) (c.key gz) = sr2lvkdKs L W η N es := by
      funext j
      unfold sr2lvkdqDig
      rw [hkey, sr2lvkdx_key_dig hb d hdb L.nb j.val j.isLt]
      simp [hd, sr2lvkdxN, j.isLt]
    have hmem : sr2lvkdEnt L W η N es ∈ sr2lvkdMenu L W :=
      sr2itMenu_mem _ _ (fun j => ks_le j)
    rw [ctab, sr2lvkdqTab, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hlt]
    simp only [Option.map_some, Option.getD_some, hdig]
    convert List.getElem?_idxOf hmem using 2
    rfl
  · rw [Fnc, z3, Int.toNat_natCast]; rfl
  · rw [FpH, z56.1, Int.toNat_natCast]; rfl
  · rw [FpL, z56.2, Int.toNat_natCast]; rfl
  · rw [FnT, z4, Int.toNat_natCast]; rfl
  · rw [FoffF j.val j.isLt, sr2lvkdx_pre gz [0, 1] G.wF (fun i hi => ?_) j.val j.isLt.le,
      Sr2lvkdGeo.offF, sr2lvkdx_sum_lt]
    have := zb ⟨i, hi⟩
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Sr2lvkdGeo.wF] at this ⊢
    rw [this.1, this.2.1]; push_cast; ring
  · rw [FoffO j.val j.isLt, sr2lvkdx_pre gz [2, 3] G.wO (fun i hi => ?_) j.val j.isLt.le,
      Sr2lvkdGeo.offO, sr2lvkdx_sum_lt]
    have := zb ⟨i, hi⟩
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Sr2lvkdGeo.wO] at this ⊢
    rw [this.2.2.1, this.2.2.2]; push_cast; ring
  · rw [Fks j.val j.isLt, cks j]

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
# Dense visible kind RAM: the program and the `par`, `dims` fields (`ModSr2LayVisKindDenseRamProg`)

Prefix `sr2lvkdk`. The program of the dense kind's parts (`Sr2lkrwParts`) is

    Pl ++ [srLog2Body, srDivNatBody, paPow2Body, sr2lvkdqBody …, sr2lkrdBody m] ++ Cs

with `Pl` the λ program of `hlam : Sr2LamImpl S L m` (procedure `il`), at indices
`nl = Pl.length`: `log2 = nl`, `div = nl + 1`, `pow2 = nl + 2`, **`iPar = nl + 3`**,
**`iDm = nl + 4`**, and the consumers `Cs` (pe, wFrame, wEdges, wTups) from `nl + 5`.

* `sr2lvkdk_par`: the `par` field (param block `sr2lvkdqPar`, need `sr2lvkdqNeed … sr2lvkdyVeng`,
  time `sr2lvkdqTpar`).
* `sr2lvkdk_dims`: the `dims` field (time `40`), for any output bound with `4 ≤ bnd`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The fixed procedures after the λ program. -/
noncomputable def sr2lvkdkTail (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (m il nl : ℕ) :
    Program :=
  [srLog2Body, srDivNatBody, paPow2Body, sr2lvkdqBody L W η m il nl (nl + 1) (nl + 2),
    sr2lkrdBody m]

/-- The program of the parts. -/
noncomputable def sr2lvkdkP (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (m : ℕ)
    (Pl : Program) (il : ℕ) (Cs : Program) : Program :=
  Pl ++ sr2lvkdkTail L W η m il Pl.length ++ Cs

theorem sr2lvkdk_get (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (m : ℕ)
    (Pl : Program) (il : ℕ) (Cs R : Program) (i : ℕ) (hi : i < 5) :
    (sr2lvkdkP L W η m Pl il Cs ++ R)[Pl.length + i]? =
      (sr2lvkdkTail L W η m il Pl.length)[i]? := by
  unfold sr2lvkdkP
  rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by omega),
    show Pl.length + i - Pl.length = i by omega,
    List.getElem?_append_left (by simp [sr2lvkdkTail]; omega)]

theorem sr2lvkdk_get_cs (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (m : ℕ)
    (Pl : Program) (il : ℕ) (Cs R : Program) (i : ℕ) (hi : i < Cs.length) :
    (sr2lvkdkP L W η m Pl il Cs ++ R)[Pl.length + 5 + i]? = Cs[i]? := by
  unfold sr2lvkdkP
  rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by omega),
    show Pl.length + 5 + i - Pl.length = 5 + i by omega,
    List.getElem?_append_right (by simp [sr2lvkdkTail]),
    List.getElem?_append_left (by simp [sr2lvkdkTail]; omega)]
  simp [sr2lvkdkTail]

/-- The λ program contract (the shape of `Sr2LamImpl`). -/
def Sr2lvkdkLam (S : Sr2NodeSpec) (L : Sr2LaySpec) (m : ℕ) (Pl : Program) (il CL KL : ℕ)
    (needL : List ℕ → Need) : Prop :=
  ∀ (R : Program) (lim : Limits) (dp N : ℕ) (es : List ℕ) (OUT : ℕ) (μ : ℕ → ℤ),
    es.length = m → S.dom (es.map (srExchRate N)) → (needL [N]).Ok lim OUT dp →
    Meets lim (Pl ++ R) il dp ([(N : ℤ), (OUT : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ))) μ
      (CL * (Nat.log2 N + es.sum + 2) ^ KL)
      (fun _ μ' => (∀ j : Fin L.nb, ∃ num den : ℕ, 0 < den ∧ num ≤ (N + 2) ^ KL ∧
          den ≤ (N + 2) ^ KL ∧ μ' (OUT + 2 * j.val) = num ∧ μ' (OUT + 2 * j.val + 1) = den ∧
          L.lam (es.map (srExchRate N)) j = (num : ℚ) / den) ∧ ∀ a < OUT, μ' a = μ a)

/-- `Sr2LamImpl` unpacked. -/
theorem sr2lvkdk_lam {S : Sr2NodeSpec} {L : Sr2LaySpec} {m : ℕ} (h : Sr2LamImpl S L m) :
    ∃ (Pl : Program) (il CL KL : ℕ) (needL : List ℕ → Need), PolyNeedN needL ∧
      Sr2lvkdkLam S L m Pl il CL KL needL := h

/-- **The `par` field.** -/
theorem sr2lvkdk_par {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (W : Fin L.nb → Sr2VisWord) {η : ℚ} (hη : 0 ≤ η) {m : ℕ} (har : Sr2Arity S m)
    {Pl : Program} {il CL KL : ℕ} {needL : List ℕ → Need}
    (hlam : Sr2lvkdkLam S L m Pl il CL KL needL) (Cs R : Program) (lim : Limits) (dp N : ℕ)
    (es : List ℕ) (μ : ℕ → ℤ) (PB : ℕ) (hdom : S.dom (es.map (srExchRate N)))
    (hneed : (sr2lvkdqNeed L W η KL needL (sr2lvkdyVeng L W η) [N]).Ok lim PB dp) :
    Meets lim (sr2lvkdkP L W η m Pl il Cs ++ R) (Pl.length + 3) dp
      ([(N : ℤ), (PB : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ))) μ
      (sr2lvkdqTpar L W η m CL KL N es)
      (fun _ μ' => Seg μ' PB (sr2lvkdqPar L W η N es) ∧ ∀ a < PB, μ' a = μ a) := by
  have g := sr2lvkdk_get L W η m Pl il Cs R
  refine sr2lvkdy_par_meets S L hL W hη har (iLam := il) (iLog := Pl.length)
    (iDiv := Pl.length + 1) (iPow := Pl.length + 2) (CL := CL) (KL := KL) (needL := needL)
    (by rw [g 3 (by norm_num)]; rfl) (by rw [← Nat.add_zero Pl.length, g 0 (by norm_num)]; rfl)
    (by rw [g 1 (by norm_num)]; rfl) (by rw [g 2 (by norm_num)]; rfl) ?_ lim dp N es μ PB hdom
    hneed
  intro lim dp N es OUT μ hm hdom hok
  have := hlam (sr2lvkdkTail L W η m il Pl.length ++ Cs ++ R) lim dp N es OUT μ hm hdom hok
  have e : sr2lvkdkP L W η m Pl il Cs ++ R = Pl ++ (sr2lvkdkTail L W η m il Pl.length ++ Cs ++ R) := by
    simp [sr2lvkdkP]
  rw [e]
  exact this

/-- The family's `nd`, `rad`, `si`, `nPv` (definitional). -/
theorem sr2lvkdk_fam (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ)
    (N : ℕ) (es : List ℕ) {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI w) :
    (sr2lvkdFam S L W η N es inst π rd).nd =
      (sr2lvkdGeoOf L W N es).nT * (sr2lvkdGeoOf L W N es).Bt ∧
    (sr2lvkdFam S L W η N es inst π rd).rad = 2 ∧
    (sr2lvkdFam S L W η N es inst π rd).si = sr2lvkdSi η (sr2lvkdHist S η N es).1
      (sr2lvkdHist S η N es).2.1 (sr2lvkdHist S η N es).2.2 ∧
    (sr2lvkdFam S L W η N es inst π rd).nPv = nP := ⟨rfl, rfl, rfl, rfl⟩


/-- **The `dims` field** (the consumer `sr2lkrdBody m` at `Pl.length + 4`). -/
theorem sr2lvkdk_dims {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (W : Fin L.nb → Sr2VisWord) {η : ℚ} (hη : 0 < η) {m : ℕ} (har : Sr2Arity S m)
    (Pl : Program) (il : ℕ) (Cs R : Program) (bnd : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
    (hbnd : ∀ N numR numI numJ w, 4 ≤ bnd N numR numI numJ w) (needC : List ℕ → Need)
    (lim : Limits) (dp N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
    (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
    (π : Fin numJ → Fin nP) (POOL SLOTS OUT : ℕ)
    (hpre : Sr2lcPre S η N es inst μ csr lim π POOL SLOTS OUT)
    (hseg : Seg μ (OUT + bnd N numR numI numJ w) (sr2lvkdqPar L W η N es))
    (hneed : (needC (sr2lkrwPs N numR numI numJ w)).Ok lim
      (OUT + bnd N numR numI numJ w + sr2lvkdqNp L.nb) dp) :
    Meets lim (sr2lvkdkP L W η m Pl il Cs ++ R) (Pl.length + 4) dp
      (sr2lcArgs csr N nP POOL SLOTS ++ [(OUT : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ)) ++
        [((OUT + bnd N numR numI numJ w : ℕ) : ℤ)]) μ 40
      (fun _ μ' => μ' OUT = ((sr2lvkdFam S L W η N es inst π (Sr2lcRd.ofCsr csr)).nd : ℤ) ∧
        μ' (OUT + 1) = ((sr2lvkdFam S L W η N es inst π (Sr2lcRd.ofCsr csr)).rad : ℤ) ∧
        μ' (OUT + 2) = ((sr2lvkdFam S L W η N es inst π (Sr2lcRd.ofCsr csr)).si : ℤ) ∧
        μ' (OUT + 3) = ((sr2lvkdFam S L W η N es inst π (Sr2lcRd.ofCsr csr)).nPv : ℤ) ∧
        ∀ a < OUT, μ' a = μ a) := by
  have hm : es.length = m := by simpa using har _ hpre.dom
  have hV := sr2lvkdx_vals hL W hη (N := N) (es := es) hpre.dom
  obtain ⟨f1, f2, f3, f4⟩ := sr2lvkdk_fam S L W η N es inst π (Sr2lcRd.ofCsr csr)
  have hnp : 3 ≤ (sr2lvkdqPar L W η N es).length := by
    rw [sr2lvkdqPar_length]; unfold sr2lvkdqNp; omega
  have hb := hbnd N numR numI numJ w
  refine (sr2lkrd_meets (by rw [sr2lvkdk_get L W η m Pl il Cs R 4 (by norm_num)]; rfl) csr es hm
    hseg hnp (by omega) (by have := hneed.cells; unfold sr2lvkdqNp at this; omega)
    hneed.space).mono le_rfl fun r μ' h => ?_
  have e : ∀ x (hx : x < sr2lvkdqNp L.nb),
      (sr2lvkdqPar L W η N es)[x]'(by rw [sr2lvkdqPar_length]; exact hx) =
        sr2lvkdxG L W η N es x := by
    intro x hx
    have := sr2lvkdy_par_get L W η N es x hx
    rw [List.getElem?_eq_getElem (by rw [sr2lvkdqPar_length]; exact hx)] at this
    exact Option.some.inj this
  have n3 : 3 ≤ sr2lvkdqNp L.nb := by unfold sr2lvkdqNp; omega
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, ?_, ?_, h4⟩
  · rw [h0, e 0 (by omega), hV.nd, f1]
  · rw [h1, e 1 (by omega), hV.rad, f2]; rfl
  · rw [h2, e 2 (by omega), hV.si, f3]
  · rw [h3, f4]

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
# Nested kind RAM: the program and the `par`, `dims` fields (`ModSr2LayNestedKindRamProg`)

Prefix `sr2lnkrg`. The program of the nested kind's parts (`Sr2lkrwParts`) is

    Pl ++ [srLog2Body, srDivNatBody, paPow2Body, sr2lnkrqBody …, sr2lnkrdBody m] ++ Cs

with `Pl` the λ program of `hlam : Sr2LamImpl S L m` (procedure `il`) and `nl = Pl.length`. The indices are
`log2 = nl`, `div = nl + 1`, `pow2 = nl + 2`, **`iPar = nl + 3`** and **`iDm = nl + 4`**. The consumers
`Cs` (pe, wFrame, wEdges, wTups) start at `nl + 5`. This is the same layout as the dense kind
(ModSr2LayVisKindDenseRamProg).

* `sr2lnkrg_par`: the `par` field (param block `sr2lnkrqPar …`, need `sr2lnkrqNeed …
  sr2lnkrxVeng`, time `sr2lnkrqT …`).
* `sr2lnkrg_dims`: the `dims` field (time `40`), for any output bound with `4 ≤ bnd` and any
  consumer need whose word is at least `sr2lnkrxVeng`.
-/

namespace APSPResearch.Modular.SharedRows

open Light


/-- The fixed procedures after the λ program. -/
noncomputable def sr2lnkrgTail (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) (nX : ℕ)
    (ssX : List Sr2lvkdrLS) (m il nl : ℕ) : Program :=
  [srLog2Body, srDivNatBody, paPow2Body,
    sr2lnkrqBody (sr2lnkrmNp L.nb nX) (sr2lnkrbSs L nc η ssX) (sr2lnkrbL L nc η) m il nl (nl + 1)
      (nl + 2),
    sr2lnkrdBody m]

/-- The program of the parts. -/
noncomputable def sr2lnkrgP (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) (nX : ℕ) (ssX : List Sr2lvkdrLS)
    (m : ℕ) (Pl : Program) (il : ℕ) (Cs : Program) : Program :=
  Pl ++ sr2lnkrgTail L nc η nX ssX m il Pl.length ++ Cs

theorem sr2lnkrg_get (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) (nX : ℕ) (ssX : List Sr2lvkdrLS) (m : ℕ)
    (Pl : Program) (il : ℕ) (Cs R : Program) (i : ℕ) (hi : i < 5) :
    (sr2lnkrgP L nc η nX ssX m Pl il Cs ++ R)[Pl.length + i]? =
      (sr2lnkrgTail L nc η nX ssX m il Pl.length)[i]? := by
  unfold sr2lnkrgP
  rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by omega),
    show Pl.length + i - Pl.length = i by omega,
    List.getElem?_append_left (by simp [sr2lnkrgTail]; omega)]

theorem sr2lnkrg_get_cs (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) (nX : ℕ) (ssX : List Sr2lvkdrLS)
    (m : ℕ) (Pl : Program) (il : ℕ) (Cs R : Program) (i : ℕ) (hi : i < Cs.length) :
    (sr2lnkrgP L nc η nX ssX m Pl il Cs ++ R)[Pl.length + 5 + i]? = Cs[i]? := by
  unfold sr2lnkrgP
  rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by omega),
    show Pl.length + 5 + i - Pl.length = 5 + i by omega,
    List.getElem?_append_right (by simp [sr2lnkrgTail]),
    List.getElem?_append_left (by simp [sr2lnkrgTail]; omega)]
  simp [sr2lnkrgTail]

/-- **The `par` field.** -/
theorem sr2lnkrg_par {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) (nc : ℕ) {η : ℚ} (hη : 0 ≤ η) {nX : ℕ} {ssX : List Sr2lvkdrLS}
    (hX : Sr2lnkrbXOk L.nb nX ssX) {m : ℕ} (har : Sr2Arity S m)
    {Pl : Program} {il CL KL : ℕ} {needL : List ℕ → Need}
    (hlam : Sr2lvkdkLam S L m Pl il CL KL needL) (Cs R : Program) (lim : Limits) (dp N : ℕ)
    (es : List ℕ) (μ : ℕ → ℤ) (PB : ℕ) (hdom : S.dom (es.map (srExchRate N)))
    (hneed : (sr2lnkrqNeed (sr2lnkrmNp L.nb nX) L.nb (sr2lnkrbSs L nc η ssX) KL needL
      (sr2lnkrxVeng L nc η) [N]).Ok lim PB dp) :
    Meets lim (sr2lnkrgP L nc η nX ssX m Pl il Cs ++ R) (Pl.length + 3) dp
      ([(N : ℤ), (PB : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ))) μ
      (sr2lnkrqT L (sr2lnkrmNp L.nb nX) (sr2lnkrbSs L nc η ssX) (sr2lnkrbL L nc η) m CL KL N es)
      (fun _ μ' => Seg μ' PB (sr2lnkrqPar L (sr2lnkrmNp L.nb nX) (sr2lnkrbSs L nc η ssX)
        (sr2lnkrbL L nc η) N es) ∧ ∀ a < PB, μ' a = μ a) := by
  have g := sr2lnkrg_get L nc η nX ssX m Pl il Cs R
  refine sr2lnkrx_par_meets hk hL nc hη hX har (iLam := il) (iLog := Pl.length)
    (iDiv := Pl.length + 1) (iPow := Pl.length + 2) (CL := CL) (KL := KL) (needL := needL)
    (by rw [g 3 (by norm_num)]; rfl) (by rw [← Nat.add_zero Pl.length, g 0 (by norm_num)]; rfl)
    (by rw [g 1 (by norm_num)]; rfl) (by rw [g 2 (by norm_num)]; rfl) ?_ lim dp N es μ PB hdom
    hneed
  intro lim dp N es OUT μ hm hdom hok
  have := hlam (sr2lnkrgTail L nc η nX ssX m il Pl.length ++ Cs ++ R) lim dp N es OUT μ hm hdom
    hok
  have e : sr2lnkrgP L nc η nX ssX m Pl il Cs ++ R =
      Pl ++ (sr2lnkrgTail L nc η nX ssX m il Pl.length ++ Cs ++ R) := by
    simp [sr2lnkrgP]
  rw [e]
  exact this

/-- The entries of the param block. -/
theorem sr2lnkrg_par_get (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) (nX : ℕ) (ssX : List Sr2lvkdrLS)
    (N : ℕ) (es : List ℕ) (i : ℕ)
    (hi : i < (sr2lnkrqPar L (sr2lnkrmNp L.nb nX) (sr2lnkrbSs L nc η ssX) (sr2lnkrbL L nc η) N
      es).length) :
    (sr2lnkrqPar L (sr2lnkrmNp L.nb nX) (sr2lnkrbSs L nc η ssX) (sr2lnkrbL L nc η) N es)[i] =
      sr2lkriRun 0 (sr2lnkrbL L nc η) (sr2lnkrqG0 L (sr2lnkrbSs L nc η ssX) N es) i := by
  simp [sr2lnkrqPar]

/-- **The `dims` field** (the consumer `sr2lnkrdBody m` at `Pl.length + 4`). -/
theorem sr2lnkrg_dims {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) (nc : ℕ) (om : Sr2lnkxOm L nc)
    (lab : Sr2lnkxLabMap L nc (sr2lnkp_caps hk hL nc) om) (est : Sr2lnkxEstMap)
    {η : ℚ} (hη : 0 < η) {nX : ℕ} {ssX : List Sr2lvkdrLS} (hX : Sr2lnkrbXOk L.nb nX ssX)
    {m : ℕ} (har : Sr2Arity S m) (Pl : Program) (il : ℕ) (Cs R : Program)
    (bnd : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (hbnd : ∀ N numR numI numJ w, 4 ≤ bnd N numR numI numJ w)
    (needC : List ℕ → Need) (hC : ∀ ps, sr2lnkrxVeng L nc η (ps.getD 0 0) ≤ (needC ps).word)
    (lim : Limits) (dp N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
    (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
    (π : Fin numJ → Fin nP) (POOL SLOTS OUT : ℕ)
    (hpre : Sr2lcPre S η N es inst μ csr lim π POOL SLOTS OUT)
    (hseg : Seg μ (OUT + bnd N numR numI numJ w) (sr2lnkrqPar L (sr2lnkrmNp L.nb nX)
      (sr2lnkrbSs L nc η ssX) (sr2lnkrbL L nc η) N es))
    (hneed : (needC (sr2lkrwPs N numR numI numJ w)).Ok lim
      (OUT + bnd N numR numI numJ w + sr2lnkrmNp L.nb nX) dp) :
    Meets lim (sr2lnkrgP L nc η nX ssX m Pl il Cs ++ R) (Pl.length + 4) dp
      (sr2lcArgs csr N nP POOL SLOTS ++ [(OUT : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ)) ++
        [((OUT + bnd N numR numI numJ w : ℕ) : ℤ)]) μ 40
      (fun _ μ' =>
        μ' OUT = ((sr2lnkFamOf hk hL nc om lab est (sr2lnkhT S) η N es inst π
          (Sr2lcRd.ofCsr csr)).nd : ℤ) ∧
        μ' (OUT + 1) = ((sr2lnkFamOf hk hL nc om lab est (sr2lnkhT S) η N es inst π
          (Sr2lcRd.ofCsr csr)).rad : ℤ) ∧
        μ' (OUT + 2) = ((sr2lnkFamOf hk hL nc om lab est (sr2lnkhT S) η N es inst π
          (Sr2lcRd.ofCsr csr)).si : ℤ) ∧
        μ' (OUT + 3) = ((sr2lnkFamOf hk hL nc om lab est (sr2lnkhT S) η N es inst π
          (Sr2lcRd.ofCsr csr)).nPv : ℤ) ∧
        ∀ a < OUT, μ' a = μ a) := by
  have hm : es.length = m := by simpa using har _ hpre.dom
  obtain ⟨v0, v1, v2, v3⟩ := sr2lnkrb_vals hk hL nc om hη hX hpre.dom numR numI numJ
  have hpa := sr2lnkrx_pa_le hk hL nc hη.le hX hpre.dom
  set l := sr2lnkrqPar L (sr2lnkrmNp L.nb nX) (sr2lnkrbSs L nc η ssX) (sr2lnkrbL L nc η) N es
    with hl
  have hlen : l.length = sr2lnkrmNp L.nb nX := sr2lnkrqPar_length _ _ _ _ _ _
  have hnp : 4 ≤ sr2lnkrmNp L.nb nX := by unfold sr2lnkrmNp sr2lnkrmX; omega
  have hb := hbnd N numR numI numJ w
  have hcells := hneed.cells
  have hword := hneed.word
  have hsw := hneed.space
  have hCw := hC (sr2lkrwPs N numR numI numJ w)
  simp only [sr2lkrwPs, List.getD_cons_zero] at hCw
  have hnP : (nP : ℤ) ≤ lim.word := by
    have h1 := hpre.pool.2.2.2.2.1
    have h2 := hpre.pool_below
    have : (nP : ℤ) ≤ lim.space := by
      have : nP ≤ lim.space := by omega
      exact_mod_cast this
    exact this.trans hsw
  have e3 : l[3]'(by omega) = sr2lkriRun 0 (sr2lnkrbL L nc η)
      (sr2lnkrqG0 L (sr2lnkrbSs L nc η ssX) N es) 3 := sr2lnkrg_par_get L nc η nX ssX N es 3 _
  have hl3 : |l[3]'(by omega)| ≤ lim.word := by
    rw [e3, abs_of_nonneg hpa.1]
    refine hpa.2.trans (le_trans ?_ hword)
    exact_mod_cast hCw
  refine (sr2lnkrd_meets (by rw [sr2lnkrg_get L nc η nX ssX m Pl il Cs R 4 (by norm_num)]; rfl)
    csr es hm hseg (by omega) (by omega) (by omega) hsw hnP hl3).mono le_rfl fun r μ' h => ?_
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, ?_, ?_, h4⟩
  · rw [h0, sr2lnkrg_par_get L nc η nX ssX N es 0 _, v0]; rfl
  · rw [h1, sr2lnkrg_par_get L nc η nX ssX N es 1 _, v1]; rfl
  · rw [h2, sr2lnkrg_par_get L nc η nX ssX N es 2 _, v2]; rfl
  · rw [h3, e3, v3]
    show _ = ((max nP _ : ℕ) : ℤ)
    push_cast
    rfl

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
Prefix `sr2lnkra`. The assembly of `sr2lnkr_ram` (ModSr2LayNestedKindRamAsm) builds one
`Sr2lkrwParts` per `0 < η ≤ sr2lnkEmax L` from
* the λ program (`Sr2LamImpl`, unpacked by `sr2lvkdk_lam`);
* the param procedure and `dims` (ModSr2LayNestedKindRamProg: program `sr2lnkrgP … Cs`,
  `log2 = nl`, `div = nl + 1`, `pow2 = nl + 2`, `iPar = nl + 3`, `iDm = nl + 4`,
  `nl = Pl.length`);
* four **packages** (below): pe, wFrame, wEdges, wTups.

**The program layout** (fixed): `Cs = [pe, fr, ed, tu] ++ HPe ++ HFr ++ HEd ++ HTu`, so
`iPe = nl + 5`, `iFr = nl + 6`, `iEd = nl + 7`, `iTu = nl + 8`, and the helper blocks start at
`hbPe = nl + 9`, `hbFr = hbPe + |HPe|`, `hbEd = hbFr + |HFr|`, `hbTu = hbEd + |HEd|`.

**A package** gives `body η nl hb np : Stmt` and helpers `H η nl hb np : List Stmt`
(`np` = the param-block length `sr2lnkrmNp L.nb nX`; the consumer need sits at `PB + np`).
Its `meets` gives the field contract (`Sr2lkrwParts.pe/wFrame/wEdges/wTups`, with `P ++ R`
replaced by **any** program `Q`) for every `Q` with `Sr2lnkraAt Q nl i hb body H`
(`srLog2Body`, `srDivNatBody`, `paPow2Body` at `nl, nl+1, nl+2`, the body at `i`, the helpers at
`hb, hb+1, …`); for every output bound `c (Σps+1)^d` with `c ≥ c0 η`, `d ≥ d0 η`; and at the
param block `sr2lnkraPar L nc η nX ssX` for **every** admissible extra-form list
(`Sr2lnkrbXOk L.nb nX ssX`; the pe package chooses the actual one). The consumers read only the
generic cells (`sr2lnkrv_out`, `sr2lnkrfPB_vals`), which do not depend on `ssX`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The nested family at the concrete label and estimator. -/
noncomputable abbrev sr2lnkraFam (S : Sr2NodeSpec) (L : Sr2LaySpec) (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) (nc : ℕ) (om : Sr2lnkxOm L nc) : ℚ → Sr2lcFamMap :=
  sr2lnkFamOf hk hL nc om (sr2lnkiLab hk hL nc om) (sr2lnkiEst hk hL nc S om) (sr2lnkhT S)

/-- The nested param block at the extra forms `(nX, ssX)`. -/
noncomputable abbrev sr2lnkraPar (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) (nX : ℕ)
    (ssX : List Sr2lvkdrLS) : ℕ → List ℕ → List ℤ :=
  sr2lnkrqPar L (sr2lnkrmNp L.nb nX) (sr2lnkrbSs L nc η ssX) (sr2lnkrbL L nc η)

/-- The shape of a field contract: `(η, Q, index, np, c, d, parOf, needC, T, N0)`. -/
abbrev Sr2lnkraField :=
  ℚ → Program → ℕ → ℕ → ℕ → ℕ → (ℕ → List ℕ → List ℤ) → (List ℕ → Need) → (ℕ → List ℕ → ℕ) →
    ℕ → Prop

section Contracts

variable (S : Sr2NodeSpec) (L : Sr2LaySpec) (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
  (nc : ℕ) (om : Sr2lnkxOm L nc)

/-- **The `pe` contract** (the `pe` field of `Sr2lkrwParts`, located at `Q`). -/
def Sr2lnkraPeC : Sr2lnkraField := fun η Q iPe np c d parOf needC Tpe N0 =>
  ∀ (lim : Limits) (dp N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
    (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
    (π : Fin numJ → Fin nP) (POOL SLOTS FR BASE : ℕ) (pre : List ℕ),
    N0 ≤ N → Sr2lcPre S η N es inst μ csr lim π POOL SLOTS BASE →
    pre.length ≤ (sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).nd →
    (∀ x ∈ pre, x < (sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).rad) →
    Sr2lcDigitsAt μ FR pre →
    FR + (sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).nd ≤ BASE →
    Seg μ (BASE + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w)) (parOf N es) →
    (needC (sr2lkrwPs N numR numI numJ w)).Ok lim
      (BASE + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) + np) dp →
    Meets lim Q iPe dp
      (sr2lcArgs csr N nP POOL SLOTS ++ [(pre.length : ℤ), (FR : ℤ), (BASE : ℤ)] ++
        es.map (fun e : ℕ => (e : ℤ)) ++
          [((BASE + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) : ℕ) : ℤ)]) μ
      (Tpe N es)
      (fun res μ' =>
        res = ((sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).pe pre : ℤ) ∧
        ∀ a < BASE, μ' a = μ a)

/-- **The `wFrame` contract** (the `wFrame` field of `Sr2lkrwParts`, located at `Q`). -/
def Sr2lnkraFrC : Sr2lnkraField := fun η Q iFr np c d parOf needC Tfr N0 =>
  ∀ (lim : Limits) (dp N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
    (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
    (π : Fin numJ → Fin nP) (POOL SLOTS FR OUT : ℕ)
    (φ : Fin (sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).nd →
      Fin (sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).rad),
    N0 ≤ N → Sr2lcPre S η N es inst μ csr lim π POOL SLOTS OUT →
    (sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).pe (sr2lcDigits φ) ≤
      (sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).peB →
    Sr2lcDigitsAt μ FR (sr2lcDigits φ) →
    FR + (sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).nd ≤ OUT →
    Seg μ (OUT + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w)) (parOf N es) →
    (needC (sr2lkrwPs N numR numI numJ w)).Ok lim
      (OUT + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) + np) dp →
    Meets lim Q iFr dp
      (sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (OUT : ℤ)] ++
        es.map (fun e : ℕ => (e : ℤ)) ++
          [((OUT + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) : ℕ) : ℤ)]) μ
      (Tfr N es)
      (fun res μ' => ∃ END : ℕ, res = (END : ℤ) ∧ OUT ≤ END ∧
        END ≤ OUT + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) ∧
        Sr2lcFrameLoc μ' OUT END (sr2lnkMenu L (sr2lnkpN L nc))
          ((sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).frame φ) ∧
        ∀ a < OUT, μ' a = μ a)

/-- **The `wEdges` contract** (the `wEdges` field of `Sr2lkrwParts`, located at `Q`). -/
def Sr2lnkraEdC : Sr2lnkraField := fun η Q iEd np c d parOf needC Ted N0 =>
  ∀ (lim : Limits) (dp N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
    (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
    (π : Fin numJ → Fin nP) (POOL SLOTS FR OUTC EDG : ℕ)
    (φ : Fin (sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).nd →
      Fin (sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).rad),
    N0 ≤ N → Sr2lcPre S η N es inst μ csr lim π POOL SLOTS OUTC →
    (sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).pe (sr2lcDigits φ) ≤
      (sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).peB →
    Sr2lcDigitsAt μ FR (sr2lcDigits φ) →
    FR + (sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).nd ≤ OUTC →
    OUTC < EDG →
    Seg μ (EDG + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w)) (parOf N es) →
    (needC (sr2lkrwPs N numR numI numJ w)).Ok lim
      (EDG + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) + np) dp →
    Meets lim Q iEd dp
      (sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (OUTC : ℤ), (EDG : ℤ)] ++
        es.map (fun e : ℕ => (e : ℤ)) ++
          [((EDG + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) : ℕ) : ℤ)]) μ
      (Ted N es)
      (fun res μ' => ∃ CLS END : ℕ, res = (END : ℤ) ∧ μ' OUTC = (CLS : ℤ) ∧ EDG ≤ CLS ∧
        CLS ≤ END ∧ END ≤ EDG + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) ∧
        Sr2lcEdgesLoc μ' EDG CLS L.nb END inst
          ((sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).pv π)
          ((sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).frame φ)
          ((sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).etup φ)
          (((sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).tups φ
            sr2lcξ0).map fun c => (c.pop, c.sig)) ∧
        (∀ a < EDG, a ≠ OUTC → μ' a = μ a))

/-- **The `wTups` contract** (the `wTups` field of `Sr2lkrwParts`, located at `Q`). -/
def Sr2lnkraTuC : Sr2lnkraField := fun η Q iTu np c d parOf needC Ttu N0 =>
  ∀ (lim : Limits) (dp N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
    (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
    (π : Fin numJ → Fin nP) (POOL SLOTS FR PH TUP : ℕ)
    (φ : Fin (sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).nd →
      Fin (sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).rad)
    (ξ : ℕ → ZMod (2 ^ w)),
    N0 ≤ N → Sr2lcPre S η N es inst μ csr lim π POOL SLOTS TUP →
    (sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).pe (sr2lcDigits φ) ≤
      (sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).peB →
    Sr2lcDigitsAt μ FR (sr2lcDigits φ) →
    FR + (sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).nd ≤ TUP →
    Sr2lcPhasesAt μ PH
      ((sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).frame φ).nCls ξ →
    PH + ((sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).frame φ).nCls ≤ TUP →
    Seg μ (TUP + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w)) (parOf N es) →
    (needC (sr2lkrwPs N numR numI numJ w)).Ok lim
      (TUP + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) + np) dp →
    Meets lim Q iTu dp
      (sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (PH : ℤ), (TUP : ℤ)] ++
        es.map (fun e : ℕ => (e : ℤ)) ++
          [((TUP + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) : ℕ) : ℤ)]) μ
      (Ttu N es)
      (fun res μ' => ∃ TEND : ℕ, res = (TEND : ℤ) ∧ TUP ≤ TEND ∧
        TEND ≤ TUP + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) ∧
        Sr2TupMemLoc μ' TUP TEND
          ((sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).tups φ ξ) ∧
        ∀ a < TUP, μ' a = μ a)

end Contracts

/-- The cost exponent `F − d + kη η` of the nested kind. -/
noncomputable def sr2lnkraE (S : Sr2NodeSpec) (L : Sr2LaySpec) (η : ℚ) (N : ℕ)
    (es : List ℕ) : ℚ :=
  sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) + sr2lnkwKeta L * η

/-- **The located code facts** of a package at `(nl, i, hb)`: the three library procedures at
`nl, nl+1, nl+2`, the body at `i`, the helpers at `hb, hb+1, …`. -/
def Sr2lnkraAt (Q : Program) (nl i hb : ℕ) (body : Stmt) (H : List Stmt) : Prop :=
  Q[nl]? = some srLog2Body ∧ Q[nl + 1]? = some srDivNatBody ∧ Q[nl + 2]? = some paPow2Body ∧
    Q[i]? = some body ∧ ∀ j < H.length, Q[hb + j]? = H[j]?

/-- **A consumer package** (wFrame, wEdges or wTups) for the field contract `F`. -/
structure Sr2lnkraPkg (S : Sr2NodeSpec) (L : Sr2LaySpec) (nc : ℕ) (F : Sr2lnkraField) where
  /-- The body at `(η, nl, hb, np)`. -/
  body : ℚ → ℕ → ℕ → ℕ → Stmt
  /-- The helper procedures at `(η, nl, hb, np)`, placed at `hb, hb + 1, …`. -/
  H : ℚ → ℕ → ℕ → ℕ → List Stmt
  c0 : ℚ → ℕ
  d0 : ℚ → ℕ
  T : ℚ → ℕ → List ℕ → ℕ
  need : ℚ → List ℕ → Need
  hneed : ∀ η : ℚ, 0 < η → PolyNeedN (need η)
  /-- Size threshold at `η` (the contract is claimed for `N0 η ≤ N`; `0` if none). -/
  N0 : ℚ → ℕ
  /-- `T ≤ N^{F − d + kη η}` up to polylog. -/
  cost : ∀ η : ℚ, 0 < η → η ≤ sr2lnkEmax L → ∃ (N1 : ℕ) (C : ℝ) (K : ℕ), 0 ≤ C ∧
    ∀ (N : ℕ) (es : List ℕ), N1 ≤ N → S.dom (es.map (srExchRate N)) →
      ((T η N es : ℕ) : ℝ) ≤ sr2lcPow C K N (sr2lnkraE S L η N es)
  meets : ∀ (η : ℚ) (Q : Program) (nl i hb nX : ℕ) (ssX : List Sr2lvkdrLS), 0 < η →
    η ≤ sr2lnkEmax L → Sr2lnkrbXOk L.nb nX ssX →
    Sr2lnkraAt Q nl i hb (body η nl hb (sr2lnkrmNp L.nb nX)) (H η nl hb (sr2lnkrmNp L.nb nX)) →
    ∀ c d : ℕ, c0 η ≤ c → d0 η ≤ d →
      F η Q i (sr2lnkrmNp L.nb nX) c d (sr2lnkraPar L nc η nX ssX) (need η) (T η) (N0 η)

/-- **The pe package.** It also chooses the extra param forms `(nX, ssX)` (the weight exponents
of the pe), and its need carries the word of the param machine (`sr2lnkrxVeng`). -/
structure Sr2lnkraPe (S : Sr2NodeSpec) (L : Sr2LaySpec) (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) (nc : ℕ) (om : Sr2lnkxOm L nc) where
  nX : ℚ → ℕ
  ssX : ℚ → List Sr2lvkdrLS
  hX : ∀ η : ℚ, Sr2lnkrbXOk L.nb (nX η) (ssX η)
  body : ℚ → ℕ → ℕ → ℕ → Stmt
  H : ℚ → ℕ → ℕ → ℕ → List Stmt
  T : ℚ → ℕ → List ℕ → ℕ
  need : ℚ → List ℕ → Need
  hneed : ∀ η : ℚ, 0 < η → PolyNeedN (need η)
  hveng : ∀ (η : ℚ) (ps : List ℕ), sr2lnkrxVeng L nc η (ps.getD 0 0) ≤ (need η ps).word
  /-- The least output-bound constant (the pe uses `[BASE, BASE + bnd)` as its work block). -/
  c0 : ℚ → ℕ
  N0 : ℚ → ℕ
  /-- `nd · rad · (T + 1) ≤ N^{F − d + kη η}` up to polylog. -/
  cost : ∀ η : ℚ, 0 < η → η ≤ sr2lnkEmax L → ∃ (N1 : ℕ) (C : ℝ) (K : ℕ), 0 ≤ C ∧
    ∀ (N : ℕ) (es : List ℕ) {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
      (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI w), N1 ≤ N → S.dom (es.map (srExchRate N)) →
      (((sr2lnkraFam S L hk hL nc om η N es inst π rd).nd *
          (sr2lnkraFam S L hk hL nc om η N es inst π rd).rad * (T η N es + 1) : ℕ) : ℝ) ≤
        sr2lcPow C K N (sr2lnkraE S L η N es)
  meets : ∀ (η : ℚ) (Q : Program) (nl i hb : ℕ), 0 < η → η ≤ sr2lnkEmax L →
    Sr2lnkraAt Q nl i hb (body η nl hb (sr2lnkrmNp L.nb (nX η)))
      (H η nl hb (sr2lnkrmNp L.nb (nX η))) →
    ∀ c d : ℕ, c0 η ≤ c →
      Sr2lnkraPeC S L hk hL nc om η Q i (sr2lnkrmNp L.nb (nX η)) c d
        (sr2lnkraPar L nc η (nX η) (ssX η)) (need η) (T η) (N0 η)

section Stubs

variable (S : Sr2NodeSpec) (L : Sr2LaySpec)

set_option linter.unusedVariables false in
def sr2lnkra_pe.stmt (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L) (hset : Sr2StepSetup S L)
    {m : ℕ} (har : Sr2Arity S m) (hF : Sr2StepFBound S) (hlam : Sr2LamImpl S L m)
    (hbd : Sr2DomBd S) (nc : ℕ) (hnc : 0 < nc) (om : Sr2lnkxOm L nc) (_ :
    Nonempty (Sr2lnkraPe S L hk hL nc om)) :
    Prop := True

set_option linter.unusedVariables false in
def sr2lnkra_fr.stmt (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L) (hset : Sr2StepSetup S L)
    {m : ℕ} (har : Sr2Arity S m) (hF : Sr2StepFBound S) (hlam : Sr2LamImpl S L m)
    (hbd : Sr2DomBd S) (nc : ℕ) (hnc : 0 < nc) (om : Sr2lnkxOm L nc) (_ :
    Nonempty (Sr2lnkraPkg S L nc (Sr2lnkraFrC S L hk hL nc om))) :
    Prop := True



end Stubs

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, frame writer: Horner codes and bit slices (`ModSr2LayNestedKindRamFrMath`)

Prefix `sr2lnkrf`. Pure math for the frame writer.

* `sr2lnkrfHo top r d n`: Horner over positions `0 … n−1` (position `0` most significant),
  starting from `top`. `sr2lnkrf_ho_eq`: `= top · Π r + sr2itEncS (ofFn r) d`. Every code of
  the nested frame (`bin`, `row`, `mid`, the outer bin, the tag, …) is such a Horner value of
  digits the RAM computes; the RAM loop is `sr2lnkrfHoBody` (ModSr2LayNestedKindRamFrHo).
* `sr2lnkrf_split_ofFn`: a digit of a mixed-radix code is `x / (Π_{j<k<n} r k) % r j`.
  With power-of-two radices `r = 2^W` it is the bit slice `x / 2^{off j} % 2^{W j}`
  (`sr2lnkrf_split_pow`, `off j = Σ_{j<k<n} W k`), which the RAM reads from the bit array of `x`.
* `sr2lnkrf_fld_eq`: the fields `sr2lnklFld` of a word under radices `sr2lnklR ks w` are bit
  slices, with widths `sr2lnkrfW ks w` (`w g q` on real copies `c < ks g`, else `0`).
* `sr2lnkrf_enc_ho`: the flat codes `sr2lnklEnc` are Horner values, plus an overflow on top.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Horner -/

/-- Horner over positions `0 … n−1` from `top` (position `0` is the most significant). -/
def sr2lnkrfHo (top : ℕ) (r d : ℕ → ℕ) : ℕ → ℕ
  | 0 => top
  | n + 1 => sr2lnkrfHo top r d n * r n + d n

theorem sr2lnkrf_encS_concat : ∀ (bs : List ℕ) (b : ℕ) (g : ℕ → ℕ),
    sr2itEncS (bs ++ [b]) g = sr2itEncS bs g * b + g bs.length
  | [], b, g => by simp [sr2itEncS]
  | a :: bs, b, g => by
    simp only [List.cons_append, sr2itEncS, List.prod_append, List.prod_cons, List.prod_nil,
      mul_one, List.length_cons]
    rw [sr2lnkrf_encS_concat bs b (fun j => g (j + 1))]
    ring

/-- The radix list of positions `< n`. -/
def sr2lnkrfRs (r : ℕ → ℕ) (n : ℕ) : List ℕ := List.ofFn fun i : Fin n => r i

theorem sr2lnkrfRs_succ (r : ℕ → ℕ) (n : ℕ) :
    sr2lnkrfRs r (n + 1) = sr2lnkrfRs r n ++ [r n] := by
  unfold sr2lnkrfRs
  rw [List.ofFn_succ_last]
  rfl

theorem sr2lnkrfRs_len (r : ℕ → ℕ) (n : ℕ) : (sr2lnkrfRs r n).length = n := List.length_ofFn

/-- **Horner is the mixed-radix code plus the top on top.** -/
theorem sr2lnkrf_ho_eq (top : ℕ) (r d : ℕ → ℕ) : ∀ n,
    sr2lnkrfHo top r d n = top * (sr2lnkrfRs r n).prod + sr2itEncS (sr2lnkrfRs r n) d
  | 0 => by simp [sr2lnkrfHo, sr2lnkrfRs, sr2itEncS]
  | n + 1 => by
    rw [sr2lnkrfHo, sr2lnkrf_ho_eq top r d n, sr2lnkrfRs_succ, List.prod_append,
      sr2lnkrf_encS_concat, sr2lnkrfRs_len]
    simp only [List.prod_cons, List.prod_nil, mul_one]
    ring

theorem sr2lnkrf_ho_congr {top : ℕ} {r r' d d' : ℕ → ℕ} : ∀ {n : ℕ},
    (∀ i < n, r i = r' i) → (∀ i < n, d i = d' i) →
    sr2lnkrfHo top r d n = sr2lnkrfHo top r' d' n
  | 0, _, _ => rfl
  | n + 1, hr, hd => by
    simp only [sr2lnkrfHo]
    rw [sr2lnkrf_ho_congr (fun i hi => hr i (by omega)) (fun i hi => hd i (by omega)),
      hr n (by omega), hd n (by omega)]


/-! ## 2. Digits of a mixed-radix code -/

theorem sr2lnkrf_drop_ofFn (r : ℕ → ℕ) (n j : ℕ) :
    ((sr2lnkrfRs r n).drop j).prod = ∏ k ∈ Ico j n, r k := by
  induction n with
  | zero => simp [sr2lnkrfRs]
  | succ n ih =>
    rw [sr2lnkrfRs_succ]
    by_cases hj : j ≤ n
    · rw [List.drop_append_of_le_length (by rw [sr2lnkrfRs_len]; exact hj), List.prod_append, ih,
        Finset.prod_Ico_succ_top hj]
      simp
    · rw [List.drop_eq_nil_of_le (by simp [sr2lnkrfRs_len]; omega),
        Finset.Ico_eq_empty (by omega)]
      simp





/-! ## 3. Flat block codes -/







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
# Nested kind RAM, frame writer: the two-level codes as flat Horner values
(`ModSr2LayNestedKindRamFrBin`)

Prefix `sr2lnkrf`. Pure math. The bin, row and middle numbers of a mixed frame are
`sr2lnkfEnc bs t pre dig` (ModSr2LayNestedKindFamFrame) with group digits
`dig s g = sr2itEncD (u g) (b s g ·) (ks g)` (sparse) or `0` (dense, `u g = 1`)
(`sr2lnkrfGD`). `sr2lnkrf_fenc_flat` writes this as ONE Horner value over the flat positions
`p = (s'·G + g)·Kc + c'` (`s = t − 1 − s'`, real copy `c = ks g − 1 − c'` when `c' < ks g`):

    sr2lnkfEnc bs t pre (sr2lnkrfGD ks u dn b) =
      sr2lnkrfHo pre (sr2lnkrfFR G Kc ks u) (sr2lnkrfFD t G Kc ks dn b) (t·(G·Kc))

with radix `u g` on real copies (`1` on padding) and digit `b s g c` on real sparse copies
(`0` otherwise). The RAM computes it with one `sr2lnkrfHoBody` call over digit/radix arrays.

General Horner facts: `sr2lnkrf_ho_add` (split), `sr2lnkrf_ho_top`, `sr2lnkrf_ho_blocks`
(blocks of `m`), `sr2lnkrf_encD_ho`, `sr2lnkrf_encS_ho`, `sr2lnkrf_ho_pad`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Horner algebra -/

theorem sr2lnkrf_ho_add (top : ℕ) (r d : ℕ → ℕ) (n : ℕ) : ∀ k,
    sr2lnkrfHo top r d (n + k) =
      sr2lnkrfHo (sr2lnkrfHo top r d n) (fun i => r (n + i)) (fun i => d (n + i)) k
  | 0 => rfl
  | k + 1 => by
    show sr2lnkrfHo top r d (n + k) * r (n + k) + d (n + k) = _
    rw [sr2lnkrf_ho_add top r d n k]
    rfl

theorem sr2lnkrf_rs_prod (r : ℕ → ℕ) (n : ℕ) : (sr2lnkrfRs r n).prod = ∏ i ∈ range n, r i := by
  have := sr2lnkrf_drop_ofFn r n 0
  rw [List.drop_zero] at this
  rw [this, range_eq_Ico]

/-- `Ho top = top · Π r + Ho 0`. -/
theorem sr2lnkrf_ho_top (top : ℕ) (r d : ℕ → ℕ) (n : ℕ) :
    sr2lnkrfHo top r d n = top * ∏ i ∈ range n, r i + sr2lnkrfHo 0 r d n := by
  rw [sr2lnkrf_ho_eq, sr2lnkrf_ho_eq 0, sr2lnkrf_rs_prod]
  ring

/-- **Blocks**: Horner over `N·m` positions is Horner over `N` blocks of `m`. -/
theorem sr2lnkrf_ho_blocks (top : ℕ) (r d : ℕ → ℕ) (m : ℕ) : ∀ N,
    sr2lnkrfHo top r d (N * m) =
      sr2lnkrfHo top (fun B => ∏ j ∈ range m, r (B * m + j))
        (fun B => sr2lnkrfHo 0 (fun j => r (B * m + j)) (fun j => d (B * m + j)) m) N
  | 0 => by simp [sr2lnkrfHo]
  | N + 1 => by
    rw [show (N + 1) * m = N * m + m by ring, sr2lnkrf_ho_add, sr2lnkrf_ho_blocks top r d m N,
      sr2lnkrf_ho_top]
    rfl

/-- Little-endian powers as Horner: the last digit is the most significant. -/
theorem sr2lnkrf_encD_ho (D : ℕ) (g : ℕ → ℕ) : ∀ t,
    sr2itEncD D g t = sr2lnkrfHo 0 (fun _ => D) (fun s' => g (t - 1 - s')) t
  | 0 => rfl
  | t + 1 => by
    rw [show t + 1 = 1 + t by ring, sr2lnkrf_ho_add, sr2lnkrf_ho_top]
    simp only [sr2lnkrfHo, zero_mul, zero_add, prod_const, card_range]
    rw [show 1 + t = t + 1 by ring, sr2itEncD, sr2lnkrf_encD_ho D g t, add_comm]
    simp only [Nat.add_sub_cancel, Nat.sub_zero]
    congr 1
    exact sr2lnkrf_ho_congr (fun _ _ => rfl) (fun i hi => by congr 1; omega)

theorem sr2lnkrf_rs_getD (bs : List ℕ) : sr2lnkrfRs (fun i => bs.getD i 1) bs.length = bs := by
  unfold sr2lnkrfRs
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp [List.getD_eq_getElem _ _ h2]

/-- Big-endian mixed radix as Horner. -/
theorem sr2lnkrf_encS_ho (bs : List ℕ) (g : ℕ → ℕ) :
    sr2itEncS bs g = sr2lnkrfHo 0 (fun i => bs.getD i 1) g bs.length := by
  rw [sr2lnkrf_ho_eq, sr2lnkrf_rs_getD]
  ring

/-- Padding with radix `1` and digit `0` does nothing. -/
theorem sr2lnkrf_ho_pad (top : ℕ) {r d : ℕ → ℕ} : ∀ {k : ℕ}, (∀ i < k, r i = 1 ∧ d i = 0) →
    sr2lnkrfHo top r d k = top
  | 0, _ => rfl
  | k + 1, h => by
    show sr2lnkrfHo top r d k * r k + d k = top
    rw [sr2lnkrf_ho_pad top (fun i hi => h i (by omega)), (h k (by omega)).1,
      (h k (by omega)).2]
    ring

/-! ## 2. The flat form of a two-level code -/

section Flat

variable (t G Kc : ℕ) (ks : ℕ → ℕ) (u : ℕ → ℕ) (dn : ℕ → Bool) (b : ℕ → ℕ → ℕ → ℕ)

/-- Flat radices: `u g` on real copies, `1` on padding. -/
def sr2lnkrfFR (p : ℕ) : ℕ := if p % Kc < ks (p / Kc % G) then u (p / Kc % G) else 1

/-- Flat digits: `b s g c` on real copies of sparse groups (`s = t−1−s'`, `c = ks g − 1 − c'`). -/
def sr2lnkrfFD (p : ℕ) : ℕ :=
  if p % Kc < ks (p / Kc % G) ∧ dn (p / Kc % G) = false then
    b (t - 1 - p / Kc / G) (p / Kc % G) (ks (p / Kc % G) - 1 - p % Kc)
  else 0

/-- The group digit of a two-level code. -/
def sr2lnkrfGD (s g : ℕ) : ℕ := if dn g then 0 else sr2itEncD (u g) (b s g) (ks g)

end Flat

theorem sr2lnkrf_divmod3 {s' g c' G Kc : ℕ} (hg : g < G) (hc : c' < Kc) :
    ((s' * G + g) * Kc + c') % Kc = c' ∧ ((s' * G + g) * Kc + c') / Kc % G = g ∧
      ((s' * G + g) * Kc + c') / Kc / G = s' := by
  obtain ⟨h1, h2⟩ := sr2lnkl_divmod (x := s' * G + g) hc
  obtain ⟨h3, h4⟩ := sr2lnkl_divmod (x := s') hg
  exact ⟨h2, by rw [h1, h4], by rw [h1, h3]⟩

theorem sr2lnkrf_prod_blocks (f : ℕ → ℕ) (m : ℕ) : ∀ N,
    ∏ j ∈ range (N * m), f j = ∏ B ∈ range N, ∏ j ∈ range m, f (B * m + j)
  | 0 => by simp
  | N + 1 => by
    rw [show (N + 1) * m = N * m + m by ring, prod_range_add, sr2lnkrf_prod_blocks f m N,
      prod_range_succ]

theorem sr2lnkrf_bs_prod (bs : List ℕ) : bs.prod = ∏ g ∈ range bs.length, bs.getD g 1 := by
  conv_lhs => rw [← sr2lnkrf_rs_getD bs]
  rw [sr2lnkrf_rs_prod]

/-- **A two-level code is one flat Horner value.** -/
theorem sr2lnkrf_fenc_flat (t G Kc : ℕ) (ks u : ℕ → ℕ) (dn : ℕ → Bool) (b : ℕ → ℕ → ℕ → ℕ)
    (bs : List ℕ) (pre : ℕ) (hlen : bs.length = G) (hks : ∀ g < G, ks g ≤ Kc)
    (hbs : ∀ g < G, bs.getD g 1 = u g ^ ks g) (hdn : ∀ g < G, dn g = true → u g = 1) :
    sr2lnkfEnc bs t pre (sr2lnkrfGD ks u dn b) =
      sr2lnkrfHo pre (sr2lnkrfFR G Kc ks u) (sr2lnkrfFD t G Kc ks dn b) (t * (G * Kc)) := by
  -- the group blocks
  have hgrp : ∀ s' g, g < G →
      sr2lnkrfHo 0 (fun c' => sr2lnkrfFR G Kc ks u ((s' * G + g) * Kc + c'))
        (fun c' => sr2lnkrfFD t G Kc ks dn b ((s' * G + g) * Kc + c')) Kc =
        sr2lnkrfGD ks u dn b (t - 1 - s') g ∧
      ∏ c' ∈ range Kc, sr2lnkrfFR G Kc ks u ((s' * G + g) * Kc + c') = u g ^ ks g := by
    intro s' g hg
    have hR : ∀ c' < Kc, sr2lnkrfFR G Kc ks u ((s' * G + g) * Kc + c') =
        if c' < ks g then u g else 1 := fun c' hc => by
      obtain ⟨e1, e2, -⟩ := sr2lnkrf_divmod3 (s' := s') hg hc
      simp only [sr2lnkrfFR, e1, e2]
    have hD : ∀ c' < Kc, sr2lnkrfFD t G Kc ks dn b ((s' * G + g) * Kc + c') =
        if c' < ks g ∧ dn g = false then b (t - 1 - s') g (ks g - 1 - c') else 0 :=
      fun c' hc => by
      obtain ⟨e1, e2, e3⟩ := sr2lnkrf_divmod3 (s' := s') hg hc
      simp only [sr2lnkrfFD, e1, e2, e3]
    have hk := hks g hg
    constructor
    · have hsplit := sr2lnkrf_ho_add 0
        (fun c' => sr2lnkrfFR G Kc ks u ((s' * G + g) * Kc + c'))
        (fun c' => sr2lnkrfFD t G Kc ks dn b ((s' * G + g) * Kc + c')) (ks g) (Kc - ks g)
      rw [Nat.add_sub_cancel' hk] at hsplit
      rw [hsplit, sr2lnkrf_ho_pad _ (fun i hi => by
          rw [hR _ (by omega), hD _ (by omega)]; simp only [show ¬ (ks g + i < ks g) by omega,
            if_false, false_and, and_self])]
      rw [sr2lnkrf_ho_congr (n := ks g) (r' := fun _ => u g)
        (d' := fun c' => if dn g = false then b (t - 1 - s') g (ks g - 1 - c') else 0)
        (fun i hi => by rw [hR _ (by omega), if_pos hi])
        (fun i hi => by rw [hD _ (by omega)]; simp [hi])]
      unfold sr2lnkrfGD
      cases hd : dn g
      · simp only [Bool.false_eq_true, if_false, if_true]
        rw [sr2lnkrf_encD_ho]
      · simp only [if_true, Bool.true_eq_false, if_false]
        exact sr2lnkrf_ho_pad 0 fun i _ => ⟨hdn g hg hd, rfl⟩
    · rw [prod_congr rfl fun c' hc' => hR c' (mem_range.1 hc'), prod_ite, prod_const,
        prod_const_one, mul_one]
      congr 1
      have : (range Kc).filter (fun c' => c' < ks g) = range (ks g) := by
        ext c'; simp only [mem_filter, mem_range]; omega
      rw [this, card_range]
  -- the repetition blocks
  have e2 : ∀ s' g j, s' * (G * Kc) + (g * Kc + j) = (s' * G + g) * Kc + j := fun s' g j => by
    ring
  have hrep : ∀ s', sr2lnkrfHo 0 (fun j => sr2lnkrfFR G Kc ks u (s' * (G * Kc) + j))
        (fun j => sr2lnkrfFD t G Kc ks dn b (s' * (G * Kc) + j)) (G * Kc) =
        sr2itEncS bs (sr2lnkrfGD ks u dn b (t - 1 - s')) ∧
      ∏ j ∈ range (G * Kc), sr2lnkrfFR G Kc ks u (s' * (G * Kc) + j) = bs.prod := by
    intro s'
    have e1 := sr2lnkrf_ho_blocks 0 (fun j => sr2lnkrfFR G Kc ks u (s' * (G * Kc) + j))
      (fun j => sr2lnkrfFD t G Kc ks dn b (s' * (G * Kc) + j)) Kc G
    simp only [e2] at e1
    constructor
    · rw [e1, sr2lnkrf_encS_ho, hlen]
      refine sr2lnkrf_ho_congr (fun g hg => ?_) (fun g hg => (hgrp s' g hg).1)
      rw [(hgrp s' g hg).2, hbs g hg]
    · rw [sr2lnkrf_prod_blocks, sr2lnkrf_bs_prod, hlen]
      exact prod_congr rfl fun g hg => by
        have hg' := mem_range.1 hg
        rw [hbs g hg', ← (hgrp s' g hg').2]
        exact prod_congr rfl fun c _ => by rw [e2]
  -- assemble
  rw [sr2lnkrf_ho_blocks, sr2lnkrf_ho_top]
  unfold sr2lnkfEnc sr2lnkfLow
  rw [prod_congr rfl fun s' _ => (hrep s').2, prod_const, card_range,
    sr2lnkrf_ho_congr (n := t) (r' := fun _ => bs.prod)
      (d' := fun s' => sr2itEncS bs (sr2lnkrfGD ks u dn b (t - 1 - s')))
      (fun s' _ => (hrep s').2) (fun s' _ => (hrep s').1),
    sr2lnkrf_encD_ho]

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
# Nested kind RAM: the constant permutation tables (`ModSr2LayNestedKindRamFrTab`)

Prefix `sr2lnkrf`. Shared by the frame writer and the edge/tuple writers.

**Concatenated tables** (`sr2lnkrfCat m len ent`): sections `j < m` of lengths `len j`, entry
`i` of section `j` at `COff j + i` (`sr2lnkrf_cat_get`, `COff j = Σ_{k<j} len k`).

**The nested tables** `sr2lnkrfTab L nc om` (program constants: they depend only on `L, nc, om`).
Section `j = 6g + κ` (`g < L.nb`, `κ < 6`) has `TR g κ` rows of `2^{TW g κ}` columns; entry
`(r, x)` is `sr2lnkrfTE L nc om g κ r x = sr2lnkbPw (TW g κ) (permutation) x`:
* `κ = 0`: `ι`-part `cast (ext (Lehmer (fT+bW) r))` (rows `(fT+bW)!`), `κ = 1`: `φ`-part
  `cast (Lehmer (fT+bW+fW) r)` (rows `(fT+fS)!`), on `fT + fS` bits;
* `κ = 2, 3`: their inverses;
* `κ = 4`: the omitted chunk permutation `om g r` (identity on dense groups; rows `2^{ch}`),
  on `oT + oS` bits; `κ = 5`: its inverse.
`sr2lnkrf_tab_get`: `tab.getD (sr2lnkrfTOff g κ + r·2^{TW} + x) 0 = TE g κ r x`.
The meta table `sr2lnkrfMeta` holds `[TOff, 2^{TW}, TR]` at `3(6g+κ)`.

**Bridges to the instance geometry** (`Γ = sr2lnksGeo …`, `Z = sr2lnkdSplitOf …`):
* `sr2lnkrf_pw_mul`: `Pw (σ τ) x = Pw σ (Pw τ x)`.
* `sr2lnkrf_fixW_tab`: `Γ.fixW (Z.fp t φ) t v a s g c = TE g 1 (dφ % (fT+fS)!) (TE g 0 (dι % (fT+bW)!) cf)`
  with `dι = Z.dig φ (Z.ιIx t s g c (Γ.tag t a))`, `dφ = Z.dig φ (Z.φIx …)`, `cf = vf₀ + 2^{fT} af₂`.
* `sr2lnkrf_fpInv_tab`: `Pw (Z.fp t φ s g c x).symm w = TE g 2 (dι %) (TE g 3 (dφ %) w)` (any tag word `x`).
* `sr2lnkrf_po_tab`: `Pw (Γ.nktPO t lam s g c) w = TE g 4 (Γ.af t lam s g c 1) w`, and the inverse
  with `κ = 5`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Concatenated tables -/

/-- Sections `j < m` of lengths `len j` and entries `ent j i`, concatenated. -/
def sr2lnkrfCat (m : ℕ) (len : ℕ → ℕ) (ent : ℕ → ℕ → ℕ) : List ℕ :=
  (List.range m).flatMap fun j => List.ofFn fun i : Fin (len j) => ent j i

/-- Start of section `j`. -/
def sr2lnkrfCOff (len : ℕ → ℕ) (j : ℕ) : ℕ := ∑ k ∈ range j, len k

theorem sr2lnkrf_cat_succ (m : ℕ) (len : ℕ → ℕ) (ent : ℕ → ℕ → ℕ) :
    sr2lnkrfCat (m + 1) len ent =
      sr2lnkrfCat m len ent ++ List.ofFn fun i : Fin (len m) => ent m i := by
  unfold sr2lnkrfCat
  rw [List.range_succ, List.flatMap_append]
  simp

theorem sr2lnkrf_cat_len (len : ℕ → ℕ) (ent : ℕ → ℕ → ℕ) : ∀ m,
    (sr2lnkrfCat m len ent).length = sr2lnkrfCOff len m
  | 0 => by simp [sr2lnkrfCat, sr2lnkrfCOff]
  | m + 1 => by
    rw [sr2lnkrf_cat_succ, List.length_append, sr2lnkrf_cat_len len ent m, List.length_ofFn]
    simp [sr2lnkrfCOff, sum_range_succ]

theorem sr2lnkrf_coff_mono (len : ℕ → ℕ) {j m : ℕ} (h : j < m) :
    sr2lnkrfCOff len j + len j ≤ sr2lnkrfCOff len m := by
  unfold sr2lnkrfCOff
  rw [← sum_range_succ]
  exact sum_le_sum_of_subset (fun x hx => by simp only [mem_range] at hx ⊢; omega)

/-- **Lookup in a concatenated table.** -/
theorem sr2lnkrf_cat_get (len : ℕ → ℕ) (ent : ℕ → ℕ → ℕ) : ∀ {m j i : ℕ}, j < m → i < len j →
    (sr2lnkrfCat m len ent).getD (sr2lnkrfCOff len j + i) 0 = ent j i
  | 0, _, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | m + 1, j, i, hj, hi => by
    rw [sr2lnkrf_cat_succ, List.getD_eq_getElem?_getD]
    rcases Nat.lt_or_ge j m with h | h
    · have hl := sr2lnkrf_coff_mono len h
      rw [List.getElem?_append_left (by rw [sr2lnkrf_cat_len]; omega), ← List.getD_eq_getElem?_getD,
        sr2lnkrf_cat_get len ent h hi]
    · have hjm : j = m := by omega
      subst hjm
      rw [List.getElem?_append_right (by rw [sr2lnkrf_cat_len]; omega), sr2lnkrf_cat_len,
        show sr2lnkrfCOff len j + i - sr2lnkrfCOff len j = i by omega]
      simp [hi]

/-! ## 2. The nested permutation tables -/

section Tab

variable (L : Sr2LaySpec) (nc : ℕ) (om : Sr2lnkxOm L nc)

theorem sr2lnkrf_hS (g : ℕ) :
    sr2lnksFT L nc g + (sr2lnksPos L nc g).b + (sr2lnksPos L nc g).f =
      sr2lnksFT L nc g + sr2lnksFS L nc g := by
  unfold sr2lnksFS; ring

/-- The `ι`-part permutation of Lehmer digit `r`. -/
def sr2lnkrfPI (g r : ℕ) : Equiv.Perm (Fin (sr2lnksFT L nc g + sr2lnksFS L nc g)) :=
  sr2lnkdCast (sr2lnkrf_hS L nc g)
    (sr2lnkdExt (q := (sr2lnksPos L nc g).f) (sr2lnkdPerm (sr2lnksFT L nc g + (sr2lnksPos L nc g).b) r))

/-- The `φ`-part permutation of Lehmer digit `r`. -/
def sr2lnkrfPP (g r : ℕ) : Equiv.Perm (Fin (sr2lnksFT L nc g + sr2lnksFS L nc g)) :=
  sr2lnkdCast (sr2lnkrf_hS L nc g)
    (sr2lnkdPerm (sr2lnksFT L nc g + (sr2lnksPos L nc g).b + (sr2lnksPos L nc g).f) r)

/-- The omitted chunk permutation of chunk `r` (identity on dense groups). -/
def sr2lnkrfPO (g r : ℕ) : Equiv.Perm (Fin (sr2lnksOT L nc g + sr2lnksOS L nc g)) :=
  if sr2lnklmDense (sr2lnkTy L (sr2lnkpN L nc)) g then 1 else om g r

/-- Word width of table kind `κ`. -/
def sr2lnkrfTW (g κ : ℕ) : ℕ :=
  if κ < 4 then sr2lnksFT L nc g + sr2lnksFS L nc g else sr2lnksOT L nc g + sr2lnksOS L nc g

/-- Rows of table kind `κ`. -/
def sr2lnkrfTR (g κ : ℕ) : ℕ :=
  if κ = 0 ∨ κ = 2 then (sr2lnksFT L nc g + (sr2lnksPos L nc g).b).factorial
  else if κ = 1 ∨ κ = 3 then (sr2lnksFT L nc g + sr2lnksFS L nc g).factorial
  else 2 ^ sr2lnksCH L nc g

/-- Entry `(r, x)` of table kind `κ`. -/
def sr2lnkrfTE (g κ r x : ℕ) : ℕ :=
  if κ = 0 then sr2lnkbPw _ (sr2lnkrfPI L nc g r) x
  else if κ = 1 then sr2lnkbPw _ (sr2lnkrfPP L nc g r) x
  else if κ = 2 then sr2lnkbPw _ (sr2lnkrfPI L nc g r).symm x
  else if κ = 3 then sr2lnkbPw _ (sr2lnkrfPP L nc g r).symm x
  else if κ = 4 then sr2lnkbPw _ (sr2lnkrfPO L nc om g r) x
  else sr2lnkbPw _ (sr2lnkrfPO L nc om g r).symm x

/-- Section length. -/
def sr2lnkrfTL (j : ℕ) : ℕ := sr2lnkrfTR L nc (j / 6) (j % 6) * 2 ^ sr2lnkrfTW L nc (j / 6) (j % 6)

/-- Section entries. -/
def sr2lnkrfTS (j i : ℕ) : ℕ :=
  sr2lnkrfTE L nc om (j / 6) (j % 6) (i / 2 ^ sr2lnkrfTW L nc (j / 6) (j % 6))
    (i % 2 ^ sr2lnkrfTW L nc (j / 6) (j % 6))

/-- **The nested permutation tables.** -/
def sr2lnkrfTab : List ℕ := sr2lnkrfCat (6 * L.nb) (sr2lnkrfTL L nc) (sr2lnkrfTS L nc om)

/-- Start of table `(g, κ)`. -/
def sr2lnkrfTOff (g κ : ℕ) : ℕ := sr2lnkrfCOff (sr2lnkrfTL L nc) (6 * g + κ)

theorem sr2lnkrf_j_dec {g κ : ℕ} (hκ : κ < 6) : (6 * g + κ) / 6 = g ∧ (6 * g + κ) % 6 = κ := by
  omega

/-- **Lookup in the nested tables.** -/
theorem sr2lnkrf_tab_get {g κ r x : ℕ} (hg : g < L.nb) (hκ : κ < 6) (hr : r < sr2lnkrfTR L nc g κ)
    (hx : x < 2 ^ sr2lnkrfTW L nc g κ) :
    (sr2lnkrfTab L nc om).getD (sr2lnkrfTOff L nc g κ + (r * 2 ^ sr2lnkrfTW L nc g κ + x)) 0 =
      sr2lnkrfTE L nc om g κ r x := by
  obtain ⟨e1, e2⟩ := sr2lnkrf_j_dec (g := g) hκ
  have hpos : 0 < 2 ^ sr2lnkrfTW L nc g κ := by positivity
  have hi : r * 2 ^ sr2lnkrfTW L nc g κ + x < sr2lnkrfTL L nc (6 * g + κ) := by
    unfold sr2lnkrfTL; rw [e1, e2]
    calc r * 2 ^ sr2lnkrfTW L nc g κ + x < r * 2 ^ sr2lnkrfTW L nc g κ + 2 ^ sr2lnkrfTW L nc g κ :=
          by omega
      _ = (r + 1) * 2 ^ sr2lnkrfTW L nc g κ := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hr
  unfold sr2lnkrfTab sr2lnkrfTOff
  rw [sr2lnkrf_cat_get _ _ (by omega) hi]
  unfold sr2lnkrfTS
  obtain ⟨d1, d2⟩ := sr2lnkl_divmod (x := r) hx
  rw [e1, e2, d1, d2]

/-- **The meta table**: `[TOff g κ, 2^{TW g κ}, TR g κ]` at `3 (6g + κ)`. -/
def sr2lnkrfMeta : List ℕ :=
  (List.range (6 * L.nb)).flatMap fun j =>
    [sr2lnkrfTOff L nc (j / 6) (j % 6), 2 ^ sr2lnkrfTW L nc (j / 6) (j % 6),
      sr2lnkrfTR L nc (j / 6) (j % 6)]

theorem sr2lnkrf_meta_eq :
    sr2lnkrfMeta L nc = sr2lnkrfCat (6 * L.nb) (fun _ => 3) fun j i =>
      [sr2lnkrfTOff L nc (j / 6) (j % 6), 2 ^ sr2lnkrfTW L nc (j / 6) (j % 6),
        sr2lnkrfTR L nc (j / 6) (j % 6)].getD i 0 := by
  unfold sr2lnkrfMeta sr2lnkrfCat
  congr 1

/-- **Lookup in the meta table.** -/
theorem sr2lnkrf_meta_get {g κ : ℕ} (hg : g < L.nb) (hκ : κ < 6) :
    (sr2lnkrfMeta L nc).getD (3 * (6 * g + κ)) 0 = sr2lnkrfTOff L nc g κ ∧
      (sr2lnkrfMeta L nc).getD (3 * (6 * g + κ) + 1) 0 = 2 ^ sr2lnkrfTW L nc g κ ∧
      (sr2lnkrfMeta L nc).getD (3 * (6 * g + κ) + 2) 0 = sr2lnkrfTR L nc g κ := by
  obtain ⟨e1, e2⟩ := sr2lnkrf_j_dec (g := g) hκ
  have hc : ∀ j, sr2lnkrfCOff (fun _ => 3) j = 3 * j := by
    intro j; simp [sr2lnkrfCOff, mul_comm]
  have hj : 6 * g + κ < 6 * L.nb := by omega
  rw [sr2lnkrf_meta_eq]
  refine ⟨?_, ?_, ?_⟩
  · have := sr2lnkrf_cat_get (fun _ => 3) (fun j i =>
      [sr2lnkrfTOff L nc (j / 6) (j % 6), 2 ^ sr2lnkrfTW L nc (j / 6) (j % 6),
        sr2lnkrfTR L nc (j / 6) (j % 6)].getD i 0) hj (i := 0) (by norm_num)
    rw [hc, Nat.add_zero] at this; rw [this, e1, e2]; rfl
  · have := sr2lnkrf_cat_get (fun _ => 3) (fun j i =>
      [sr2lnkrfTOff L nc (j / 6) (j % 6), 2 ^ sr2lnkrfTW L nc (j / 6) (j % 6),
        sr2lnkrfTR L nc (j / 6) (j % 6)].getD i 0) hj (i := 1) (by norm_num)
    rw [hc] at this; rw [this, e1, e2]; rfl
  · have := sr2lnkrf_cat_get (fun _ => 3) (fun j i =>
      [sr2lnkrfTOff L nc (j / 6) (j % 6), 2 ^ sr2lnkrfTW L nc (j / 6) (j % 6),
        sr2lnkrfTR L nc (j / 6) (j % 6)].getD i 0) hj (i := 2) (by norm_num)
    rw [hc] at this; rw [this, e1, e2]; rfl

/-- Entries of the permutation tables are words of their width. -/
theorem sr2lnkrf_TE_lt (g κ r x : ℕ) :
    sr2lnkrfTE L nc om g κ r x < 2 ^ sr2lnkrfTW L nc g κ := by
  unfold sr2lnkrfTE sr2lnkrfTW
  split_ifs <;> first | omega | exact sr2lnkb_pw_lt _ _ _

end Tab

/-! ## 3. Bridges to the instance geometry -/

/-- **Composition**: `Pw (σ τ) x = Pw σ (Pw τ x)`. -/
theorem sr2lnkrf_pw_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (x : ℕ) :
    sr2lnkbPw n (σ * τ) x = sr2lnkbPw n σ (sr2lnkbPw n τ x) := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · rw [sr2lnkb_pw_testBit _ _ _ hi, sr2lnkb_pw_testBit _ _ _ hi,
      sr2lnkb_pw_testBit _ _ _ (σ.symm ⟨i, hi⟩).isLt]
    simp [Equiv.Perm.mul_def]
  · simp [sr2lnkbPw, sr2lvg_enc_testBit, hi]

theorem sr2lnkrf_PP_mod (g d : ℕ) :
    sr2lnkrfPP L nc g (d % (sr2lnksFT L nc g + sr2lnksFS L nc g).factorial) =
      sr2lnkrfPP L nc g d := by
  unfold sr2lnkrfPP
  have e : (sr2lnksFT L nc g + sr2lnksFS L nc g).factorial =
      (sr2lnksFT L nc g + (sr2lnksPos L nc g).b + (sr2lnksPos L nc g).f).factorial := by
    rw [sr2lnkrf_hS]
  rw [e, sr2lnkdPerm_mod]

theorem sr2lnkrf_PI_mod (g d : ℕ) :
    sr2lnkrfPI L nc g (d % (sr2lnksFT L nc g + (sr2lnksPos L nc g).b).factorial) =
      sr2lnkrfPI L nc g d := by
  unfold sr2lnkrfPI
  rw [sr2lnkdPerm_mod]

section Geo

variable {L : Sr2LaySpec} {n nc : ℕ} {hcap : Sr2lnksCaps L n nc} {om : Sr2lnkxOm L nc} {η : ℚ}
  {N : ℕ} {es : List ℕ}

/-- The digit permutations are table permutations. -/
theorem sr2lnkrf_fp_eq (t : ℕ) {rad : ℕ}
    (φ : Fin ((sr2lnkdSplitOf L n nc hcap η N es om).nd t) → Fin rad) (s g c x : ℕ) :
    (sr2lnkdSplitOf L n nc hcap η N es om).fp t φ s g c x =
      sr2lnkrfPP L nc g (Sr2lnkdSplit.dig φ
          ((sr2lnkdSplitOf L n nc hcap η N es om).φIx t s g c x)) *
        sr2lnkrfPI L nc g (Sr2lnkdSplit.dig φ
          ((sr2lnkdSplitOf L n nc hcap η N es om).ιIx t s g c x)) := rfl

/-- **The fixed word by two table lookups.** -/
theorem sr2lnkrf_fixW_tab (t : ℕ) {rad : ℕ}
    (φ : Fin ((sr2lnkdSplitOf L n nc hcap η N es om).nd t) → Fin rad) (v a s g c : ℕ) :
    (sr2lnksGeo L n nc hcap η N es om).fixW ((sr2lnkdSplitOf L n nc hcap η N es om).fp t φ)
        t v a s g c =
      sr2lnkrfTE L nc om g 1 (Sr2lnkdSplit.dig φ
          ((sr2lnkdSplitOf L n nc hcap η N es om).φIx t s g c
            ((sr2lnksGeo L n nc hcap η N es om).tag t a)) % sr2lnkrfTR L nc g 1)
        (sr2lnkrfTE L nc om g 0 (Sr2lnkdSplit.dig φ
          ((sr2lnkdSplitOf L n nc hcap η N es om).ιIx t s g c
            ((sr2lnksGeo L n nc hcap η N es om).tag t a)) % sr2lnkrfTR L nc g 0)
          ((sr2lnksGeo L n nc hcap η N es om).vf t v s g c 0 +
            2 ^ sr2lnksFT L nc g * (sr2lnksGeo L n nc hcap η N es om).af t a s g c 2)) := by
  have e0 : sr2lnkrfTR L nc g 0 = (sr2lnksFT L nc g + (sr2lnksPos L nc g).b).factorial := by
    simp [sr2lnkrfTR]
  have e1 : sr2lnkrfTR L nc g 1 = (sr2lnksFT L nc g + sr2lnksFS L nc g).factorial := by
    simp [sr2lnkrfTR]
  rw [e0, e1]
  simp only [sr2lnkrfTE, if_true, one_ne_zero, if_false, sr2lnkrf_PP_mod, sr2lnkrf_PI_mod]
  rw [← sr2lnkrf_pw_mul, ← sr2lnkrf_fp_eq]
  rfl

/-- **The inverse fixed-word permutation by two table lookups** (any tag word `x`). -/
theorem sr2lnkrf_fpInv_tab (t : ℕ) {rad : ℕ}
    (φ : Fin ((sr2lnkdSplitOf L n nc hcap η N es om).nd t) → Fin rad) (s g c x w : ℕ) :
    sr2lnkbPw _ ((sr2lnkdSplitOf L n nc hcap η N es om).fp t φ s g c x).symm w =
      sr2lnkrfTE L nc om g 2 (Sr2lnkdSplit.dig φ
          ((sr2lnkdSplitOf L n nc hcap η N es om).ιIx t s g c x) % sr2lnkrfTR L nc g 2)
        (sr2lnkrfTE L nc om g 3 (Sr2lnkdSplit.dig φ
          ((sr2lnkdSplitOf L n nc hcap η N es om).φIx t s g c x) % sr2lnkrfTR L nc g 3) w) := by
  have e2 : sr2lnkrfTR L nc g 2 = (sr2lnksFT L nc g + (sr2lnksPos L nc g).b).factorial := by
    simp [sr2lnkrfTR]
  have e3 : sr2lnkrfTR L nc g 3 = (sr2lnksFT L nc g + sr2lnksFS L nc g).factorial := by
    simp [sr2lnkrfTR]
  rw [e2, e3]
  simp only [sr2lnkrfTE, show (2 : ℕ) ≠ 0 by norm_num, show (2 : ℕ) ≠ 1 by norm_num,
    show (3 : ℕ) ≠ 0 by norm_num, show (3 : ℕ) ≠ 1 by norm_num, show (3 : ℕ) ≠ 2 by norm_num,
    if_true, if_false, sr2lnkrf_PP_mod, sr2lnkrf_PI_mod]
  rw [← sr2lnkrf_pw_mul, sr2lnkrf_fp_eq]
  rfl

/-- **The omitted-word permutation by one table lookup.** -/
theorem sr2lnkrf_po_tab {hcap : Sr2lnksCaps L (sr2lnkpN L nc) nc} (t lam s g c w : ℕ) :
    sr2lnkbPw _ ((sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).nktPO t lam s g c) w =
        sr2lnkrfTE L nc om g 4 ((sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).af t lam s g c 1) w ∧
      sr2lnkbPw _ ((sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).nktPO t lam s g c).symm w =
        sr2lnkrfTE L nc om g 5 ((sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).af t lam s g c 1) w := by
  simp only [sr2lnkrfTE, show (4 : ℕ) ≠ 0 by norm_num, show (4 : ℕ) ≠ 1 by norm_num,
    show (4 : ℕ) ≠ 2 by norm_num, show (4 : ℕ) ≠ 3 by norm_num, show (5 : ℕ) ≠ 0 by norm_num,
    show (5 : ℕ) ≠ 1 by norm_num, show (5 : ℕ) ≠ 2 by norm_num, show (5 : ℕ) ≠ 3 by norm_num,
    show (5 : ℕ) ≠ 4 by norm_num, if_true, if_false]
  constructor <;> rfl

end Geo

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
# Nested kind RAM, edge writer: table lookups and bit tests as expressions (`ModSr2LayNestedKindRamEdXT`)

Prefix `sr2lnkrtEdX`.

* `sr2lnkrtEdXTE Tab Meta ℓ lj ld lw`: the permutation-table lookup of section `j` (level `lj`),
  row `d % R` (digit `d` at level `ld`) and column `w` (level `lw`), with `[O, Q, R]` the meta
  entries `3j, 3j+1, 3j+2`. Value `sr2lnkrtEdXTEv Tab Meta j d w` (**`Sr2lnkrexG.sr2lnkrtEdX_te`**).
  For the nested tables (`sr2lnkrfTab`, `sr2lnkrfMeta`, `j = 6g + κ`) this is
  `sr2lnkrfTE g κ (d % TR g κ) w` (**`sr2lnkrtEdX_te_eq`**).
* `sr2lnkrtEdXBt ℓ lw li`: bit `i` of `w` (long division). Value `(w / 2^i) % 2`
  (**`Sr2lnkrexG.sr2lnkrtEdX_bt`**), `= if w.testBit i then 1 else 0` (**`sr2lnkrtEdX_bt_eq`**).
-/

namespace APSPResearch.Modular.SharedRows

open Sr2lnkrexE

/-- **Table lookup** (environment length `ℓ`; section, digit and column at levels). -/
def sr2lnkrtEdXTE (Tab Meta : List ℕ) (ℓ lj ld lw : ℕ) : Sr2lnkrexE :=
  tab Tab (add (tab Meta (mul (c 3) (v lj)))
    (add (mul (sr2lnkrexmLmd ℓ (v ld) (tab Meta (add (mul (c 3) (v lj)) (c 2))))
      (tab Meta (add (mul (c 3) (v lj)) (c 1)))) (v lw)))

/-- The value of a table lookup. -/
def sr2lnkrtEdXTEv (Tab Meta : List ℕ) (j d w : ℕ) : ℕ :=
  Tab.getD (Meta.getD (3 * j) 0 +
    (d % Meta.getD (3 * j + 2) 0 * Meta.getD (3 * j + 1) 0 + w)) 0

/-- The time of a table lookup. -/
def sr2lnkrtEdXTET (lT lM d R : ℕ) : ℕ := 1000 + 15 * lT + 45 * lM + sr2lnkrexmLdT d R

/-- **Bit `i` of `w`** (environment length `ℓ`; `w`, `i` at levels). -/
def sr2lnkrtEdXBt (ℓ lw li : ℕ) : Sr2lnkrexE :=
  sr2lnkrexmLmd ℓ (sr2lnkrexmLdiv ℓ (v lw) (pow2 (v li))) (c 2)

/-- The time of a bit test. -/
def sr2lnkrtEdXBtT (w i : ℕ) : ℕ := 500 + 30 * i + sr2lnkrexmLdT w (2 ^ i) + sr2lnkrexmLdT w 2

theorem sr2lnkrtEdX_bt_eq (w i : ℕ) : w / 2 ^ i % 2 = if w.testBit i then 1 else 0 := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ i) with h | h <;> simp [h, Nat.one_and_eq_mod_two]

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}

set_option maxHeartbeats 2000000 in
/-- **A table lookup.** `M` is a word bound. -/
theorem sr2lnkrtEdX_te {Tab Meta : List ℕ} {ℓ lj ld lw j d w M : ℕ} (hℓ : env.length = ℓ)
    (hj : lj < ℓ) (hd : ld < ℓ) (hw : lw < ℓ) (vj : env.getD lj 0 = j) (vd : env.getD ld 0 = d)
    (vw : env.getD lw 0 = w) (hMW : (M : ℤ) ≤ W) (hT : ∀ y ∈ Tab, y ≤ M) (hTl : Tab.length ≤ M)
    (hMe : ∀ y ∈ Meta, y ≤ M) (hMl : Meta.length ≤ M) (hR : 1 ≤ Meta.getD (3 * j + 2) 0)
    (hM : 16 * (d + Meta.getD (3 * j + 2) 0 + 2) + 3 * j + 2 + Meta.getD (3 * j) 0 +
      Meta.getD (3 * j + 2) 0 * Meta.getD (3 * j + 1) 0 + w ≤ M) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtEdXTE Tab Meta ℓ lj ld lw) env (sr2lnkrtEdXTEv Tab Meta j d w)
      (sr2lnkrtEdXTET Tab.length Meta.length d (Meta.getD (3 * j + 2) 0)) := by
  subst hℓ
  have hWn : ∀ a : ℕ, a ≤ M → (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) hMW
  have hMeW : ∀ y ∈ Meta, (y : ℤ) ≤ W := fun y hy => hWn y (hMe y hy)
  have hTW : ∀ y ∈ Tab, (y : ℤ) ≤ W := fun y hy => hWn y (hT y hy)
  have hrq : d % Meta.getD (3 * j + 2) 0 * Meta.getD (3 * j + 1) 0 ≤
      Meta.getD (3 * j + 2) 0 * Meta.getD (3 * j + 1) 0 :=
    Nat.mul_le_mul_right _ (Nat.mod_lt _ (by omega)).le
  -- the meta reads, at `env` and at `env ++ [d]`
  have hmeta : ∀ (e : List ℕ), lj < e.length → e.getD lj 0 = j → ∀ k < 3,
      Sr2lnkrexG W S PB D ν (if k = 0 then Sr2lnkrexE.tab Meta (.mul (.c 3) (.v lj))
        else Sr2lnkrexE.tab Meta (.add (.mul (.c 3) (.v lj)) (.c k))) e (Meta.getD (3 * j + k) 0)
        (100 + 15 * (Meta.length + 1)) := by
    intro e hl hv k hk
    have g3 := c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e) (n := 3) (hWn 3 (by omega))
    have gj := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) hl hv (hWn j (by omega))
    have gm := mul g3 gj (hWn _ (by omega))
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · simpa using (tab gm hMeW (hWn _ hMl)).mono (by omega)
    · have gk := c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e) (n := 1) (hWn 1 (by omega))
      simpa using (tab (add gm gk (hWn (3 * j + 1) (by omega))) hMeW (hWn _ hMl)).mono (by omega)
    · have gk := c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e) (n := 2) (hWn 2 (by omega))
      simpa using (tab (add gm gk (hWn (3 * j + 2) (by omega))) hMeW (hWn _ hMl)).mono (by omega)
  have mO := hmeta env hj vj 0 (by omega)
  have mQ := hmeta env hj vj 1 (by omega)
  have mR := hmeta (env ++ [d]) (by simp only [List.length_append, List.length_singleton]; omega) (by rw [sr2lnkrexm_getD_left _ hj, vj]) 2 (by omega)
  simp only [ite_true, one_ne_zero, ite_false, show (2 : ℕ) ≠ 0 by norm_num, Nat.add_zero] at mO mQ mR
  have gd := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) hd vd (hWn d (by omega))
  have gw := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) hw vw (hWn w (by omega))
  have gmd := lmd rfl gd mR hR (hWn _ (by omega))
  have g1 := mul gmd mQ (hWn _ (by omega))
  have g2 := add g1 gw (hWn _ (by omega))
  have g3 := add mO g2 (hWn _ (by omega))
  have g4 := tab g3 hTW (hWn _ hTl)
  refine g4.mono ?_
  unfold sr2lnkrtEdXTET
  omega

set_option maxHeartbeats 2000000 in
/-- **A bit test.** -/
theorem sr2lnkrtEdX_bt {ℓ lw li w i M : ℕ} (hℓ : env.length = ℓ) (hw : lw < ℓ) (hi : li < ℓ)
    (vw : env.getD lw 0 = w) (vi : env.getD li 0 = i) (hMW : (M : ℤ) ≤ W)
    (hM : 16 * (w + 2 ^ i + 4) + i ≤ M) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtEdXBt ℓ lw li) env (w / 2 ^ i % 2) (sr2lnkrtEdXBtT w i) := by
  subst hℓ
  have hWn : ∀ a : ℕ, a ≤ M → (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) hMW
  have hp : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have hq : w / 2 ^ i ≤ w := Nat.div_le_self _ _
  have gw := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) hw vw (hWn w (by omega))
  have gi := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ [w]) (k := li)
    (by simp only [List.length_append, List.length_singleton]; omega) (by rw [sr2lnkrexm_getD_left _ hi]; exact vi) (hWn i (by omega))
  have gp := pow2 gi (hWn _ (by omega))
  have gq := ldiv rfl gw gp hp (hWn _ (by omega))
  have g2 := c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ [w / 2 ^ i])
    (n := 2) (hWn 2 (by omega))
  have gm := lmd rfl gq g2 (by norm_num) (hWn _ (by omega))
  refine gm.mono ?_
  have := sr2lnkrexm_ldT_mono (x := w / 2 ^ i) (y := 2) hq le_rfl
  unfold sr2lnkrtEdXBtT
  omega

end Sr2lnkrexG

/-! ## A table bundle -/

/-- **Table bundle**: sections `j < J`, digits `≤ Dm`, words and entries `≤ Wm`, rows `≤ Rm`,
word bound `M`. -/
structure Sr2lnkrtEdXTB (Tab Meta : List ℕ) (J Dm Wm Rm M : ℕ) : Prop where
  tab : ∀ y ∈ Tab, y ≤ Wm
  tabl : Tab.length ≤ M
  mt : ∀ y ∈ Meta, y ≤ M
  mtl : Meta.length ≤ M
  R1 : ∀ j < J, 1 ≤ Meta.getD (3 * j + 2) 0
  Rm : ∀ j < J, Meta.getD (3 * j + 2) 0 ≤ Rm
  bd : ∀ j < J, 16 * (Dm + Meta.getD (3 * j + 2) 0 + 2) + 3 * j + 2 + Meta.getD (3 * j) 0 +
    Meta.getD (3 * j + 2) 0 * Meta.getD (3 * j + 1) 0 + Wm ≤ M

theorem Sr2lnkrtEdXTB.WmM {Tab Meta : List ℕ} {J Dm Wm Rm M : ℕ}
    (H : Sr2lnkrtEdXTB Tab Meta J Dm Wm Rm M) {j : ℕ} (hj : j < J) : Wm ≤ M := by
  have := H.bd j hj; omega

theorem sr2lnkrtEdX_tev_le {Tab Meta : List ℕ} {J Dm Wm Rm M : ℕ}
    (H : Sr2lnkrtEdXTB Tab Meta J Dm Wm Rm M) (j d w : ℕ) : sr2lnkrtEdXTEv Tab Meta j d w ≤ Wm := by
  unfold sr2lnkrtEdXTEv
  rw [List.getD_eq_getElem?_getD]
  cases h : Tab[Meta.getD (3 * j) 0 + (d % Meta.getD (3 * j + 2) 0 * Meta.getD (3 * j + 1) 0 + w)]? with
  | none => simp
  | some y => simpa using H.tab y (List.mem_of_getElem? h)

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}

/-- **A table lookup** under a bundle. -/
theorem sr2lnkrtEdX_teB {Tab Meta : List ℕ} {J Dm Wm Rm M : ℕ}
    (H : Sr2lnkrtEdXTB Tab Meta J Dm Wm Rm M) (hMW : (M : ℤ) ≤ W) {ℓ lj ld lw j d w : ℕ}
    (hℓ : env.length = ℓ) (hlj : lj < ℓ) (hld : ld < ℓ) (hlw : lw < ℓ) (vj : env.getD lj 0 = j)
    (vd : env.getD ld 0 = d) (vw : env.getD lw 0 = w) (hj : j < J) (hd : d ≤ Dm) (hw : w ≤ Wm) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtEdXTE Tab Meta ℓ lj ld lw) env (sr2lnkrtEdXTEv Tab Meta j d w)
      (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm) := by
  have hb := H.bd j hj
  refine (sr2lnkrtEdX_te hℓ hlj hld hlw vj vd vw hMW (fun y hy => (H.tab y hy).trans
    (H.WmM hj)) H.tabl H.mt H.mtl (H.R1 j hj) (by omega)).mono ?_
  unfold sr2lnkrtEdXTET
  have := sr2lnkrexm_ldT_mono hd (H.Rm j hj)
  omega

end Sr2lnkrexG

/-! ## The nested tables -/

section Nested

variable (L : Sr2LaySpec) (nc : ℕ) (om : Sr2lnkxOm L nc)

theorem sr2lnkrtEdX_TR_pos (g κ : ℕ) : 0 < sr2lnkrfTR L nc g κ := by
  unfold sr2lnkrfTR; split_ifs <;> positivity


/-- **The lookup value on the nested tables.** -/
theorem sr2lnkrtEdX_te_eq {g κ : ℕ} (hg : g < L.nb) (hκ : κ < 6) (d : ℕ) {w : ℕ}
    (hw : w < 2 ^ sr2lnkrfTW L nc g κ) :
    sr2lnkrtEdXTEv (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (6 * g + κ) d w =
      sr2lnkrfTE L nc om g κ (d % sr2lnkrfTR L nc g κ) w := by
  obtain ⟨e1, e2, e3⟩ := sr2lnkrf_meta_get L nc hg hκ
  unfold sr2lnkrtEdXTEv
  rw [e1, e2, e3]
  exact sr2lnkrf_tab_get L nc om hg hκ (Nat.mod_lt _ (sr2lnkrtEdX_TR_pos L nc g κ)) hw

end Nested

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
# Nested kind RAM, edge writer: chained table lookups (`ModSr2LayNestedKindRamEdDt`)

Prefix `sr2lnkrtEdDt`. Generic: a word expression `eW`, then one (`sr2lnkrtEdDtT1`) or two
(`sr2lnkrtEdDtT2`) permutation-table lookups (ModSr2LayNestedKindRamEdXT) with section and digit
expressions. The sub-expressions are given by judgements at every extension `env ++ xs` of the
environment (so they may read any level of `env`).
* **`Sr2lnkrexG.sr2lnkrtEdDt_t1`**: value `TEv j d w`;
* **`Sr2lnkrexG.sr2lnkrtEdDt_t2`**: value `TEv j₂ d₂ (TEv j₁ d₁ w)`.
For the donor words (E5): `fixW = TE(6g+1, dφ, TE(6g+0, dι, nktCF))` (`sr2lnkrf_fixW_tab`),
`nktWO = TE(6g+4, af a 1, nktCO)` (`sr2lnkrf_po_tab`).
-/

namespace APSPResearch.Modular.SharedRows

open Sr2lnkrexE

/-- One lookup: word `eW`, section `eJ`, digit `eD` (environment length `ℓ`). -/
def sr2lnkrtEdDtT1 (Tab Meta : List ℕ) (ℓ : ℕ) (eW eJ eD : Sr2lnkrexE) : Sr2lnkrexE :=
  lett eW (lett eJ (lett eD (sr2lnkrtEdXTE Tab Meta (ℓ + 3) (ℓ + 1) (ℓ + 2) ℓ)))

/-- Two lookups. -/
def sr2lnkrtEdDtT2 (Tab Meta : List ℕ) (ℓ : ℕ) (eW eJ1 eD1 eJ2 eD2 : Sr2lnkrexE) : Sr2lnkrexE :=
  lett eW (lett eJ1 (lett eD1 (lett (sr2lnkrtEdXTE Tab Meta (ℓ + 3) (ℓ + 1) (ℓ + 2) ℓ)
    (lett eJ2 (lett eD2 (sr2lnkrtEdXTE Tab Meta (ℓ + 6) (ℓ + 4) (ℓ + 5) (ℓ + 3)))))))

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}

theorem sr2lnkrtEdDt_gd (env xs : List ℕ) {ℓ : ℕ} (hℓ : env.length = ℓ) (k : ℕ) :
    (env ++ xs).getD (ℓ + k) 0 = xs.getD k 0 := by
  subst hℓ; exact sr2lnkrexm_getD_app env xs k

/-- **One lookup.** -/
theorem sr2lnkrtEdDt_t1 {Tab Meta : List ℕ} {J Dm Wm Rm M : ℕ}
    (HT : Sr2lnkrtEdXTB Tab Meta J Dm Wm Rm M) (hMW : (M : ℤ) ≤ W) {ℓ : ℕ}
    (hℓ : env.length = ℓ) {eW eJ eD : Sr2lnkrexE} {w j d tW tJ tD : ℕ}
    (gW : Sr2lnkrexG W S PB D ν eW env w tW)
    (gJ : ∀ xs, Sr2lnkrexG W S PB D ν eJ (env ++ xs) j tJ)
    (gD : ∀ xs, Sr2lnkrexG W S PB D ν eD (env ++ xs) d tD)
    (hj : j < J) (hd : d ≤ Dm) (hw : w ≤ Wm) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtEdDtT1 Tab Meta ℓ eW eJ eD) env (sr2lnkrtEdXTEv Tab Meta j d w)
      (tW + tJ + tD + sr2lnkrtEdXTET Tab.length Meta.length Dm Rm + 45) := by
  have t1 : Sr2lnkrexG W S PB D ν (sr2lnkrtEdXTE Tab Meta (ℓ + 3) (ℓ + 1) (ℓ + 2) ℓ)
      (env ++ [w, j, d]) (sr2lnkrtEdXTEv Tab Meta j d w)
      (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm) :=
    sr2lnkrtEdX_teB HT hMW (by simp [hℓ]) (by omega) (by omega) (by omega)
      (sr2lnkrtEdDt_gd env _ hℓ 1) (sr2lnkrtEdDt_gd env _ hℓ 2)
      (by simpa using sr2lnkrtEdDt_gd env [w, j, d] hℓ 0) hj hd hw
  have gJ' : Sr2lnkrexG W S PB D ν eJ (env ++ [w]) j tJ := gJ _
  have gD' : Sr2lnkrexG W S PB D ν eD (env ++ [w] ++ [j]) d tD := by
    rw [List.append_assoc]; exact gD _
  have t1' : Sr2lnkrexG W S PB D ν (sr2lnkrtEdXTE Tab Meta (ℓ + 3) (ℓ + 1) (ℓ + 2) ℓ)
      (env ++ [w] ++ [j] ++ [d]) (sr2lnkrtEdXTEv Tab Meta j d w)
      (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm) := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using t1
  exact (lett gW (lett gJ' (lett gD' t1'))).mono (by omega)

/-- **Two lookups.** -/
theorem sr2lnkrtEdDt_t2 {Tab Meta : List ℕ} {J Dm Wm Rm M : ℕ}
    (HT : Sr2lnkrtEdXTB Tab Meta J Dm Wm Rm M) (hMW : (M : ℤ) ≤ W) {ℓ : ℕ}
    (hℓ : env.length = ℓ) {eW eJ1 eD1 eJ2 eD2 : Sr2lnkrexE} {w j1 d1 j2 d2 tW tJ1 tD1 tJ2 tD2 : ℕ}
    (gW : Sr2lnkrexG W S PB D ν eW env w tW)
    (gJ1 : ∀ xs, Sr2lnkrexG W S PB D ν eJ1 (env ++ xs) j1 tJ1)
    (gD1 : ∀ xs, Sr2lnkrexG W S PB D ν eD1 (env ++ xs) d1 tD1)
    (gJ2 : ∀ xs, Sr2lnkrexG W S PB D ν eJ2 (env ++ xs) j2 tJ2)
    (gD2 : ∀ xs, Sr2lnkrexG W S PB D ν eD2 (env ++ xs) d2 tD2)
    (hj1 : j1 < J) (hd1 : d1 ≤ Dm) (hj2 : j2 < J) (hd2 : d2 ≤ Dm) (hw : w ≤ Wm) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtEdDtT2 Tab Meta ℓ eW eJ1 eD1 eJ2 eD2) env
      (sr2lnkrtEdXTEv Tab Meta j2 d2 (sr2lnkrtEdXTEv Tab Meta j1 d1 w))
      (tW + tJ1 + tD1 + tJ2 + tD2 + 2 * sr2lnkrtEdXTET Tab.length Meta.length Dm Rm + 90) := by
  set u := sr2lnkrtEdXTEv Tab Meta j1 d1 w
  have hu : u ≤ Wm := sr2lnkrtEdX_tev_le HT _ _ _
  have t1 : Sr2lnkrexG W S PB D ν (sr2lnkrtEdXTE Tab Meta (ℓ + 3) (ℓ + 1) (ℓ + 2) ℓ)
      (env ++ [w, j1, d1]) u (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm) :=
    sr2lnkrtEdX_teB HT hMW (by simp [hℓ]) (by omega) (by omega) (by omega)
      (sr2lnkrtEdDt_gd env _ hℓ 1) (sr2lnkrtEdDt_gd env _ hℓ 2)
      (by simpa using sr2lnkrtEdDt_gd env [w, j1, d1] hℓ 0) hj1 hd1 hw
  have t2 : Sr2lnkrexG W S PB D ν (sr2lnkrtEdXTE Tab Meta (ℓ + 6) (ℓ + 4) (ℓ + 5) (ℓ + 3))
      (env ++ [w, j1, d1, u, j2, d2]) (sr2lnkrtEdXTEv Tab Meta j2 d2 u)
      (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm) :=
    sr2lnkrtEdX_teB HT hMW (by simp [hℓ]) (by omega) (by omega) (by omega)
      (sr2lnkrtEdDt_gd env _ hℓ 4) (sr2lnkrtEdDt_gd env _ hℓ 5) (sr2lnkrtEdDt_gd env _ hℓ 3)
      hj2 hd2 hu
  have r : ∀ xs ys : List ℕ, env ++ xs ++ ys = env ++ (xs ++ ys) := fun _ _ => List.append_assoc ..
  have gJ1' : Sr2lnkrexG W S PB D ν eJ1 (env ++ [w]) j1 tJ1 := gJ1 _
  have gD1' : Sr2lnkrexG W S PB D ν eD1 (env ++ [w] ++ [j1]) d1 tD1 := by rw [r]; exact gD1 _
  have t1' : Sr2lnkrexG W S PB D ν (sr2lnkrtEdXTE Tab Meta (ℓ + 3) (ℓ + 1) (ℓ + 2) ℓ)
      (env ++ [w] ++ [j1] ++ [d1]) u (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm) := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using t1
  have gJ2' : Sr2lnkrexG W S PB D ν eJ2 (env ++ [w] ++ [j1] ++ [d1] ++ [u]) j2 tJ2 := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using gJ2 [w, j1, d1, u]
  have gD2' : Sr2lnkrexG W S PB D ν eD2 (env ++ [w] ++ [j1] ++ [d1] ++ [u] ++ [j2]) d2 tD2 := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using
      gD2 [w, j1, d1, u, j2]
  have t2' : Sr2lnkrexG W S PB D ν (sr2lnkrtEdXTE Tab Meta (ℓ + 6) (ℓ + 4) (ℓ + 5) (ℓ + 3))
      (env ++ [w] ++ [j1] ++ [d1] ++ [u] ++ [j2] ++ [d2]) (sr2lnkrtEdXTEv Tab Meta j2 d2 u)
      (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm) := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using t2
  exact (lett gW (lett gJ1' (lett gD1' (lett t1' (lett gJ2' (lett gD2' t2')))))).mono
    (by omega)

end Sr2lnkrexG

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
# W16(d) nested kind RAM: mixed-radix digits as expressions (`ModSr2LayNestedKindRamPeExR`)

Prefix `sr2lnkrexr`. A **radix family** is a field count `nk` and a constant width table `wl`
(`wl[g·nk + q]`). With `t`, `Kc` (environment levels `lt`, `lK`) and the copy counts `ks g`
(memory, `P + kOff + g`, param base `P` at level `lP`), its radix list is
`sr2lnklBs t G Kc nk (sr2lnklR ks w)` (ModSr2LayNestedKindFamLay), `w g q = wl[g·nk + q]`.

* `sr2lnkrexrR ℓ ie`: radix `i` (**`Sr2lnkrexG.rR`**);
* `sr2lnkrexrSuf ℓ li`: the suffix product `(bs.drop (i + 1)).prod` (**`rSuf`**);
* `sr2lnkrexrDig ℓ xe ie` / `sr2lnkrexrDigL` (long division): the digit `incSplitDigit bs x i`
  (**`rDig`**, **`rDigL`**).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-! ## 1. List facts -/

theorem sr2lnkrexr_prod_eq : ∀ l : List ℕ, l.prod = ∏ k ∈ range l.length, l.getD k 1
  | [] => by simp
  | a :: l => by
    rw [List.prod_cons, sr2lnkrexr_prod_eq l, List.length_cons, prod_range_succ']
    simp [mul_comm]

theorem sr2lnkrexr_drop_getD (l : List ℕ) (m k : ℕ) : (l.drop m).getD k 1 = l.getD (m + k) 1 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem sr2lnkrexr_drop_prod (l : List ℕ) (m : ℕ) :
    (l.drop m).prod = ∏ k ∈ range (l.length - m), l.getD (m + k) 1 := by
  rw [sr2lnkrexr_prod_eq, List.length_drop]
  exact prod_congr rfl fun k _ => sr2lnkrexr_drop_getD l m k

theorem sr2lnkrexr_getD_last (env : List ℕ) (x k : ℕ) (hk : k = env.length) :
    (env ++ [x]).getD k 0 = x := by
  subst hk; rw [← Nat.add_zero env.length, sr2lnkrexm_getD_app]; simp

/-! ## 2. The expressions -/

/-- A radix family: field count and width table `wl[g·nk + q]`. -/
structure Sr2lnkrexrF where
  nk : ℕ
  wl : List ℕ

/-- The layout of the radix data: group count `G`, `ks` offset in the param block, and the
levels of the param base, `t` and `Kc`. -/
structure Sr2lnkrexrL where
  G : ℕ
  kOff : ℕ
  lP : ℕ
  lt : ℕ
  lK : ℕ

variable (F : Sr2lnkrexrF) (Λ : Sr2lnkrexrL)

/-- The width function of a family. -/
def Sr2lnkrexrF.w (g q : ℕ) : ℕ := F.wl.getD (g * F.nk + q) 0

/-- The radix list of a family. -/
def Sr2lnkrexrF.bs (t Kc : ℕ) (ks : ℕ → ℕ) : List ℕ :=
  sr2lnklBs t Λ.G Kc F.nk (sr2lnklR ks F.w)

/-- The flat length `t G Kc nk`. -/
def Sr2lnkrexrL.nE (Λ : Sr2lnkrexrL) (nk : ℕ) : Sr2lnkrexE :=
  mul (mul (mul (v Λ.lt) (c Λ.G)) (v Λ.lK)) (c nk)

/-- **Radix `i`** (`ie` at length `ℓ`). -/
def sr2lnkrexrR (ℓ : ℕ) (ie : Sr2lnkrexE) : Sr2lnkrexE :=
  lett ie (lett (Sr2lnkrexE.div (v ℓ) (c F.nk))
    (lett (sr2lnkrexmMd (ℓ + 2) (Sr2lnkrexE.div (v (ℓ + 1)) (v Λ.lK)) (c Λ.G))
      (Sr2lnkrexE.lt (sr2lnkrexmMd (ℓ + 3) (v (ℓ + 1)) (v Λ.lK))
        (ld (add (v Λ.lP) (add (c Λ.kOff) (v (ℓ + 2)))))
        (pow2 (tab F.wl (add (mul (v (ℓ + 2)) (c F.nk)) (sr2lnkrexmMd (ℓ + 3) (v ℓ) (c F.nk)))))
        (c 1))))

/-- **The suffix product** after position `i` (level `li`). -/
def sr2lnkrexrSuf (ℓ li : ℕ) : Sr2lnkrexE :=
  red .prod (sub (sub (Λ.nE F.nk) (v li)) (c 1)) (c 1)
    (sr2lnkrexrR F Λ (ℓ + 1) (add (add (v li) (c 1)) (v ℓ)))


/-- **Digit `i` of `x`** (long division). -/
def sr2lnkrexrDigL (ℓ : ℕ) (xe ie : Sr2lnkrexE) : Sr2lnkrexE :=
  lett xe (lett ie (sr2lnkrexmLmd (ℓ + 2)
    (sr2lnkrexmLdiv (ℓ + 2) (v ℓ) (sr2lnkrexrSuf F Λ (ℓ + 3) (ℓ + 1)))
    (sr2lnkrexrR F Λ (ℓ + 3) (v (ℓ + 1)))))

/-! ## 3. Hypotheses -/

/-- The environment and memory facts of the radix data at environment `env`. -/
structure Sr2lnkrexrH (W : ℤ) (S PB D : ℕ) (ν : ℕ → ℤ) (env : List ℕ) (P t Kc : ℕ)
    (ks : ℕ → ℕ) : Prop where
  lP : Λ.lP < env.length
  lt : Λ.lt < env.length
  lK : Λ.lK < env.length
  vP : env.getD Λ.lP 0 = P
  vt : env.getD Λ.lt 0 = t
  vK : env.getD Λ.lK 0 = Kc
  hks : ∀ g < Λ.G, ν (P + (Λ.kOff + g)) = ks g
  kS : P + Λ.kOff + Λ.G ≤ S
  kB : PB + D ≤ P
  Kc0 : 0 < Kc
  ksle : ∀ g < Λ.G, ks g ≤ Kc
  SW : (S : ℤ) ≤ W

variable {F Λ}

theorem Sr2lnkrexrH.app {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ} {P t Kc : ℕ}
    {ks : ℕ → ℕ} (H : Sr2lnkrexrH Λ W S PB D ν env P t Kc ks) (xs : List ℕ) :
    Sr2lnkrexrH Λ W S PB D ν (env ++ xs) P t Kc ks where
  lP := by simp; have := H.lP; omega
  lt := by simp; have := H.lt; omega
  lK := by simp; have := H.lK; omega
  vP := by rw [sr2lnkrexm_getD_left _ H.lP, H.vP]
  vt := by rw [sr2lnkrexm_getD_left _ H.lt, H.vt]
  vK := by rw [sr2lnkrexm_getD_left _ H.lK, H.vK]
  hks := H.hks
  kS := H.kS
  kB := H.kB
  Kc0 := H.Kc0
  ksle := H.ksle
  SW := H.SW

/-- The word bound of the radix data (`n` the flat length, `wm` a width bound). -/
def sr2lnkrexrB (n Kc G nk len wm : ℕ) : ℕ := n + Kc + G * nk + G + nk + len + 2 ^ wm + wm + 8

/-- The time of a radix. -/
def sr2lnkrexrTR (n len wm : ℕ) : ℕ := 2000 + 200 * n + 30 * wm + 15 * len

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ} {P t Kc : ℕ} {ks : ℕ → ℕ}

theorem sr2lnkrexr_divs (a b : ℕ) : srDivNatSteps a b ≤ 30 * a + 35 := by
  unfold srDivNatSteps; have := Nat.div_le_self a b; omega

set_option maxHeartbeats 4000000 in
/-- **A radix.** -/
theorem rR (H : Sr2lnkrexrH Λ W S PB D ν env P t Kc ks) (hℓ : env.length = ℓ) {ie : Sr2lnkrexE}
    {i ti : ℕ} (hi : Sr2lnkrexG W S PB D ν ie env i ti) (hin : i < t * Λ.G * Kc * F.nk)
    {wm : ℕ} (hwl : ∀ x ∈ F.wl, x ≤ wm)
    (hW : ((sr2lnkrexrB (t * Λ.G * Kc * F.nk) Kc Λ.G F.nk F.wl.length wm : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrexrR F Λ ℓ ie) env ((F.bs Λ t Kc ks).getD i 1)
      (ti + sr2lnkrexrTR (t * Λ.G * Kc * F.nk) F.wl.length wm) := by
  subst hℓ
  set n := t * Λ.G * Kc * F.nk with hn
  have hWn : ∀ a : ℕ, a ≤ sr2lnkrexrB n Kc Λ.G F.nk F.wl.length wm → (a : ℤ) ≤ W :=
    fun a ha => le_trans (by exact_mod_cast ha) hW
  have hG : 0 < Λ.G := by
    rcases Nat.eq_zero_or_pos Λ.G with h | h
    · rw [hn, h] at hin; simp at hin
    · exact h
  have hnk : 0 < F.nk := by
    rcases Nat.eq_zero_or_pos F.nk with h | h
    · rw [hn, h] at hin; simp at hin
    · exact h
  have hKc := H.Kc0
  have hGn1 : F.nk ≤ Λ.G * F.nk := Nat.le_mul_of_pos_left _ hG
  have hGn2 : Λ.G ≤ Λ.G * F.nk := Nat.le_mul_of_pos_right _ hnk
  have hp1 : 1 ≤ 2 ^ wm := Nat.one_le_two_pow
  unfold sr2lnkrexrB at hWn
  set ℓ := env.length with hℓ
  -- level ℓ: i, ℓ+1: i/nk, ℓ+2: g
  set e1 := env ++ [i] with he1
  set e2 := e1 ++ [i / F.nk] with he2
  set gg := i / F.nk / Kc % Λ.G with hgg
  set e3 := e2 ++ [gg] with he3
  have l1 : e1.length = ℓ + 1 := by simp [he1, hℓ]
  have l2 : e2.length = ℓ + 2 := by simp [he2, l1]
  have l3 : e3.length = ℓ + 3 := by simp [he3, l2]
  have hi_n : i / F.nk ≤ n := (Nat.div_le_self _ _).trans hin.le
  have g0 : e3.getD ℓ 0 = i := by
    rw [he3, he2, he1, List.append_assoc, List.append_assoc, ← Nat.add_zero ℓ, hℓ,
      sr2lnkrexm_getD_app]; simp
  have g1 : e3.getD (ℓ + 1) 0 = i / F.nk := by
    rw [he3, he2, he1, List.append_assoc, List.append_assoc, hℓ, sr2lnkrexm_getD_app]; simp
  have g2 : e3.getD (ℓ + 2) 0 = gg := by
    rw [he3, he2, he1, List.append_assoc, List.append_assoc, hℓ, sr2lnkrexm_getD_app]; simp
  have H3 := H.app ([i] ++ [i / F.nk] ++ [gg])
  rw [← List.append_assoc, ← List.append_assoc, ← he1, ← he2, ← he3] at H3
  have H2 := H.app ([i] ++ [i / F.nk])
  rw [← List.append_assoc, ← he1, ← he2] at H2
  have H1 := H.app [i]
  rw [← he1] at H1
  -- step 2: i / nk
  have s2 : Sr2lnkrexG W S PB D ν (.div (.v ℓ) (.c F.nk)) e1 (i / F.nk)
      (15 + 10 + 25 + srDivNatSteps i F.nk) :=
    div (vat (by rw [l1]; omega) (sr2lnkrexr_getD_last _ _ _ hℓ)
      (hWn i (by omega))) (c (hWn _ (by omega))) hnk (hWn _ (by omega))
  -- step 3: g
  have vq : Sr2lnkrexG W S PB D ν (.v (ℓ + 1)) e2 (i / F.nk) 15 :=
    vat (by rw [l2]; omega) (sr2lnkrexr_getD_last _ _ _ l1.symm) (hWn _ (by omega))
  have vK2 : Sr2lnkrexG W S PB D ν (.v Λ.lK) e2 Kc 15 := vat H2.lK H2.vK (hWn _ (by omega))
  have hqK : i / F.nk / Kc ≤ n := (Nat.div_le_self _ _).trans hi_n
  have s3a := div vq vK2 hKc (hWn _ (by omega))
  have s3 := md (ℓ := ℓ + 2) l2 s3a (c (env := e2 ++ [i / F.nk / Kc]) (hWn Λ.G (by omega)))
    hG (hWn _ (by omega))
  -- step 4: the test
  have vq3 : Sr2lnkrexG W S PB D ν (.v (ℓ + 1)) e3 (i / F.nk) 15 :=
    vat (by rw [l3]; omega) g1 (hWn _ (by omega))
  have vK3 : Sr2lnkrexG W S PB D ν (.v Λ.lK) (e3 ++ [i / F.nk]) Kc 15 :=
    vat (H3.app _).lK (H3.app _).vK (hWn _ (by omega))
  have tc := md (ℓ := ℓ + 3) l3 vq3 vK3 hKc (hWn _ (by omega))
  have hg_lt : gg < Λ.G := Nat.mod_lt _ hG
  have hPS : P + Λ.kOff + Λ.G ≤ S := H.kS
  have hSW := H.SW
  have hWS : ∀ a : ℕ, a ≤ S → (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) hSW
  have vP3 : Sr2lnkrexG W S PB D ν (.v Λ.lP) e3 P 15 := vat H3.lP H3.vP (hWS P (by omega))
  have vg3 : Sr2lnkrexG W S PB D ν (.v (ℓ + 2)) e3 gg 15 :=
    vat (by rw [l3]; omega) g2 (hWn _ (by omega))
  have addr := add vP3 (add (c (hWS Λ.kOff (by omega))) vg3 (hWS _ (by omega))) (hWS _ (by omega))
  have ldk := ldv addr (by omega) (Or.inr (by have := H.kB; omega)) (H.hks gg hg_lt)
    (hWn _ (by have := H.ksle gg hg_lt; omega))
  have vi3 : Sr2lnkrexG W S PB D ν (.v ℓ) e3 i 15 := vat (by rw [l3]; omega) g0 (hWn i (by omega))
  have hq : i % F.nk < F.nk := Nat.mod_lt _ hnk
  have hgn : gg * F.nk + i % F.nk ≤ Λ.G * F.nk := by
    have : (gg + 1) * F.nk ≤ Λ.G * F.nk := Nat.mul_le_mul_right _ hg_lt
    rw [add_mul] at this; omega
  have imd := md (ℓ := ℓ + 3) l3 vi3 (c (env := e3 ++ [i]) (hWn F.nk (by omega))) hnk
    (hWn _ (by omega))
  have idx := add (mul vg3 (c (hWn F.nk (by omega))) (hWn _ (by omega))) imd
    (hWn _ (by omega))
  have hwl' : ∀ y ∈ F.wl, (y : ℤ) ≤ W := fun y hy => hWn y (by have := hwl y hy; omega)
  have tb := tab idx hwl' (hWn _ (by omega))
  have hwle : F.wl.getD (gg * F.nk + i % F.nk) 0 ≤ wm := by
    rw [List.getD_eq_getElem?_getD]
    cases h : F.wl[gg * F.nk + i % F.nk]? with
    | none => simp
    | some y => simpa using hwl y (List.mem_of_getElem? h)
  have h2w : 2 ^ F.wl.getD (gg * F.nk + i % F.nk) 0 ≤ 2 ^ wm :=
    Nat.pow_le_pow_right (by norm_num) hwle
  have pw := pow2 tb (hWn _ (by omega))
  have tlt := Sr2lnkrexG.lt tc ldk (fun _ => pw) (fun _ => c (hWn 1 (by omega)))
  have hall := lett hi (lett s2 (lett s3 tlt))
  have hval : (F.bs Λ t Kc ks).getD i 1 =
      if i / F.nk % Kc < ks gg then 2 ^ F.wl.getD (gg * F.nk + i % F.nk) 0 else 1 := by
    unfold Sr2lnkrexrF.bs
    rw [sr2lnkl_bs_getD_pos _ hin]
    rfl
  rw [hval]
  refine hall.mono ?_
  have d1 := sr2lnkrexr_divs i F.nk
  have d2 := sr2lnkrexr_divs (i / F.nk) Kc
  have d3 := sr2lnkrexr_divs (i / F.nk / Kc) Λ.G
  have d4 := sr2lnkrexr_divs (i / F.nk) Kc
  have d5 := sr2lnkrexr_divs i F.nk
  have : 30 * F.wl.getD (gg * F.nk + i % F.nk) 0 ≤ 30 * wm := by omega
  unfold sr2lnkrexrTR
  simp only [max_def]
  split_ifs <;> omega

theorem nE {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ} {P t Kc : ℕ} {ks : ℕ → ℕ}
    (H : Sr2lnkrexrH Λ W S PB D ν env P t Kc ks) (nk : ℕ)
    (hW : ((t * Λ.G * Kc * nk + t * Λ.G * Kc + t * Λ.G + t + Λ.G + Kc + nk : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (Λ.nE nk) env (t * Λ.G * Kc * nk) 110 := by
  have hWn : ∀ a : ℕ, a ≤ t * Λ.G * Kc * nk + t * Λ.G * Kc + t * Λ.G + t + Λ.G + Kc + nk →
      (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) hW
  unfold Sr2lnkrexrL.nE
  exact (mul (mul (mul (vat H.lt H.vt (hWn t (by omega))) (c (hWn Λ.G (by omega)))
    (hWn _ (by omega))) (vat H.lK H.vK (hWn Kc (by omega))) (hWn _ (by omega)))
    (c (hWn nk (by omega))) (hWn _ (by omega))).mono (by omega)

theorem sr2lnkrexr_bs_len (t Kc : ℕ) (ks : ℕ → ℕ) :
    (F.bs Λ t Kc ks).length = t * Λ.G * Kc * F.nk := sr2lnkl_bs_len _ _ _ _ _

theorem sr2lnkrexr_bs_pos (t Kc : ℕ) (ks : ℕ → ℕ) (i : ℕ) : 1 ≤ (F.bs Λ t Kc ks).getD i 1 := by
  unfold Sr2lnkrexrF.bs
  rw [List.getD_eq_getElem?_getD]
  cases h : (sr2lnklBs t Λ.G Kc F.nk (sr2lnklR ks F.w))[i]? with
  | none => simp
  | some y =>
    simp only [Option.getD_some]
    have hm := List.mem_of_getElem? h
    unfold sr2lnklBs at hm
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hm
    exact sr2lnklR_pos _ _ _ _ _

theorem sr2lnkrexr_partial_le (t Kc : ℕ) (ks : ℕ → ℕ) (i j : ℕ)
    (hj : j ≤ (F.bs Λ t Kc ks).length - (i + 1)) :
    ∏ k ∈ range j, (F.bs Λ t Kc ks).getD (i + 1 + k) 1 ≤ (F.bs Λ t Kc ks).prod := by
  calc ∏ k ∈ range j, (F.bs Λ t Kc ks).getD (i + 1 + k) 1
      ≤ ∏ k ∈ range ((F.bs Λ t Kc ks).length - (i + 1)), (F.bs Λ t Kc ks).getD (i + 1 + k) 1 :=
        Finset.prod_le_prod_of_subset_of_one_le' (Finset.range_subset_range.2 hj)
          fun k _ _ => sr2lnkrexr_bs_pos t Kc ks _
    _ = ((F.bs Λ t Kc ks).drop (i + 1)).prod := (sr2lnkrexr_drop_prod (F.bs Λ t Kc ks) (i + 1)).symm
    _ ≤ (F.bs Λ t Kc ks).prod := by
        rw [← List.prod_take_mul_prod_drop (F.bs Λ t Kc ks) (i + 1)]
        refine Nat.le_mul_of_pos_left _ (List.prod_pos fun a ha => ?_)
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
        rw [List.getElem_take]
        have := sr2lnkrexr_bs_pos (F := F) (Λ := Λ) t Kc ks k
        rw [List.getD_eq_getElem _ _ (by rw [List.length_take] at hk; omega)] at this
        exact this

/-- The time of a suffix product. -/
def sr2lnkrexrTS (n len wm : ℕ) : ℕ := 300 + n * (sr2lnkrexrTR n len wm + 200)

set_option maxHeartbeats 4000000 in
/-- **A suffix product.** -/
theorem rSuf {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ} {P t Kc : ℕ} {ks : ℕ → ℕ}
    (H : Sr2lnkrexrH Λ W S PB D ν env P t Kc ks) (hℓ : env.length = ℓ) {li i : ℕ}
    (hli : li < ℓ) (hiv : env.getD li 0 = i) (hin : i < t * Λ.G * Kc * F.nk)
    {wm : ℕ} (hwl : ∀ x ∈ F.wl, x ≤ wm)
    (hW : ((sr2lnkrexrB (t * Λ.G * Kc * F.nk) Kc Λ.G F.nk F.wl.length wm +
      t * Λ.G * Kc * F.nk + t * Λ.G * Kc + t * Λ.G + t + (F.bs Λ t Kc ks).prod : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrexrSuf F Λ ℓ li) env ((F.bs Λ t Kc ks).drop (i + 1)).prod
      (sr2lnkrexrTS (t * Λ.G * Kc * F.nk) F.wl.length wm) := by
  have hWn : ∀ a : ℕ, a ≤ sr2lnkrexrB (t * Λ.G * Kc * F.nk) Kc Λ.G F.nk F.wl.length wm +
      (t * Λ.G * Kc * F.nk) + t * Λ.G * Kc + t * Λ.G + t + (F.bs Λ t Kc ks).prod → (a : ℤ) ≤ W :=
    fun a ha => le_trans (by exact_mod_cast ha) hW
  have hB : (t * Λ.G * Kc * F.nk) + Kc + Λ.G + F.nk ≤ sr2lnkrexrB (t * Λ.G * Kc * F.nk) Kc Λ.G F.nk F.wl.length wm := by
    unfold sr2lnkrexrB; generalize 2 ^ wm = p; omega
  have hlen := sr2lnkrexr_bs_len (F := F) (Λ := Λ) t Kc ks
  have hnE := nE H F.nk (hWn _ (by omega))
  have hvi : Sr2lnkrexG W S PB D ν (.v li) env i 15 :=
    vat (by omega) hiv (hWn i (by omega))
  have hcnt := sub (sub hnE hvi) (c (hWn 1 (by omega)))
  rw [sr2lnkrexr_drop_prod, hlen]
  refine (prod (tb := 100 + sr2lnkrexrTR (t * Λ.G * Kc * F.nk) F.wl.length wm)
    (fun k => (F.bs Λ t Kc ks).getD (i + 1 + k) 1) hcnt
    (by have := hWn (t * Λ.G * Kc * F.nk) (by omega); omega)
    (fun k hk => ?_) (fun j hj => hWn _ (by
      have := sr2lnkrexr_partial_le (F := F) (Λ := Λ) t Kc ks i j (by rw [hlen]; omega)
      omega))).mono ?_
  · have Hk := H.app [k]
    have hl1 : (env ++ [k]).length = ℓ + 1 := by simp [hℓ]
    have hvk : Sr2lnkrexG W S PB D ν (.v ℓ) (env ++ [k]) k 15 :=
      vat (by omega) (by rw [← hℓ, ← Nat.add_zero env.length, sr2lnkrexm_getD_app]; simp)
        (hWn k (by omega))
    have hvi' : Sr2lnkrexG W S PB D ν (.v li) (env ++ [k]) i 15 :=
      vat (by simp; omega) (by rw [sr2lnkrexm_getD_left _ (by omega), hiv]) (hWn i (by omega))
    have hie := add (add hvi' (c (hWn 1 (by omega))) (hWn _ (by omega))) hvk (hWn _ (by omega))
    exact (rR Hk hl1 hie (by omega) hwl (hWn _ (by omega))).mono (by omega)
  · unfold sr2lnkrexrTS
    have : ((t * Λ.G * Kc * F.nk) - i - 1) * (100 + sr2lnkrexrTR (t * Λ.G * Kc * F.nk) F.wl.length wm + 50) ≤
        (t * Λ.G * Kc * F.nk) * (sr2lnkrexrTR (t * Λ.G * Kc * F.nk) F.wl.length wm + 200) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega



end Sr2lnkrexG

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
# W16(d) nested kind RAM: mixed-radix encodings as expressions (`ModSr2LayNestedKindRamPeExE`)

Prefix `sr2lnkrexe`. **`Sr2lnkrexG.rEnc`**: the expression `sr2lnkrexeEnc F Λ ℓ ve` computes the
mixed-radix encoding `sr2itEncS bs (fun i => val i % bs[i])` of a family (ModSr2LayNestedKindRamPeExR)
from an expression `ve` of the field value `val i` (written at length `ℓ + 1`, the flat index `i` at
level `ℓ`). `sr2lnkrexe_enc_eq` links it to `sr2lnklEnc`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-- `sr2itEncS` as a sum over positions. -/
theorem sr2lnkrexe_encS_sum : ∀ (bs : List ℕ) (f : ℕ → ℕ),
    sr2itEncS bs f = ∑ i ∈ range bs.length, f i * (bs.drop (i + 1)).prod
  | [], _ => by simp [sr2itEncS]
  | b :: bs, f => by
    rw [sr2itEncS, sr2lnkrexe_encS_sum bs, List.length_cons, sum_range_succ']
    simp only [List.drop_succ_cons, List.drop_zero]
    ring

theorem sr2lnkrexe_drop_prod_le (bs : List ℕ) (m : ℕ) (h : ∀ x ∈ bs, 1 ≤ x) :
    (bs.drop m).prod ≤ bs.prod := by
  rw [← List.prod_take_mul_prod_drop bs m]
  refine Nat.le_mul_of_pos_left _ (List.prod_pos fun a ha => h a (List.mem_of_mem_take ha))

theorem sr2lnkrexe_term_le (bs : List ℕ) (i y : ℕ) (hi : i < bs.length) (hy : y < bs.getD i 1)
    (h : ∀ x ∈ bs, 1 ≤ x) : y * (bs.drop (i + 1)).prod ≤ bs.prod := by
  have e : (bs.drop i).prod = bs.getD i 1 * (bs.drop (i + 1)).prod := by
    rw [List.drop_eq_getElem_cons hi, List.prod_cons, List.getD_eq_getElem _ _ hi]
  calc y * (bs.drop (i + 1)).prod ≤ bs.getD i 1 * (bs.drop (i + 1)).prod :=
        Nat.mul_le_mul_right _ hy.le
    _ = (bs.drop i).prod := e.symm
    _ ≤ bs.prod := sr2lnkrexe_drop_prod_le bs i h

variable (F : Sr2lnkrexrF) (Λ : Sr2lnkrexrL)

/-- **The encoding** of field values `ve` (`ve` at length `ℓ + 1`, index at level `ℓ`). -/
def sr2lnkrexeEnc (ℓ : ℕ) (ve : Sr2lnkrexE) : Sr2lnkrexE :=
  red .sum (Λ.nE F.nk) (c 0)
    (mul (sr2lnkrexmMd (ℓ + 1) ve (sr2lnkrexrR F Λ (ℓ + 2) (v ℓ))) (sr2lnkrexrSuf F Λ (ℓ + 1) ℓ))

variable {F Λ}

theorem sr2lnkrexe_bs_one (t Kc : ℕ) (ks : ℕ → ℕ) : ∀ x ∈ F.bs Λ t Kc ks, 1 ≤ x := by
  intro x hx
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
  have := Sr2lnkrexG.sr2lnkrexr_bs_pos (F := F) (Λ := Λ) t Kc ks k
  rwa [List.getD_eq_getElem _ _ hk] at this

/-- The time of an encoding. -/
def sr2lnkrexeTE (n len wm V tv : ℕ) : ℕ :=
  200 + n * (tv + sr2lnkrexrTR n len wm + Sr2lnkrexG.sr2lnkrexrTS n len wm + 30 * V + 450)

namespace Sr2lnkrexG

set_option maxHeartbeats 4000000 in
/-- **An encoding.** -/
theorem rEnc {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ} {P t Kc : ℕ} {ks : ℕ → ℕ}
    (H : Sr2lnkrexrH Λ W S PB D ν env P t Kc ks) (hℓ : env.length = ℓ) {ve : Sr2lnkrexE}
    {val : ℕ → ℕ} {tv V : ℕ}
    (hv : ∀ i < t * Λ.G * Kc * F.nk, Sr2lnkrexG W S PB D ν ve (env ++ [i]) (val i) tv)
    (hvV : ∀ i < t * Λ.G * Kc * F.nk, val i ≤ V) {wm : ℕ} (hwl : ∀ y ∈ F.wl, y ≤ wm)
    (hW : ((sr2lnkrexrB (t * Λ.G * Kc * F.nk) Kc Λ.G F.nk F.wl.length wm +
      t * Λ.G * Kc * F.nk + t * Λ.G * Kc + t * Λ.G + t + (F.bs Λ t Kc ks).prod + V : ℕ) : ℤ)
        ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrexeEnc F Λ ℓ ve) env
      (sr2itEncS (F.bs Λ t Kc ks) fun i => val i % (F.bs Λ t Kc ks).getD i 1)
      (sr2lnkrexeTE (t * Λ.G * Kc * F.nk) F.wl.length wm V tv) := by
  subst hℓ
  have hWn : ∀ a : ℕ, a ≤ sr2lnkrexrB (t * Λ.G * Kc * F.nk) Kc Λ.G F.nk F.wl.length wm +
      t * Λ.G * Kc * F.nk + t * Λ.G * Kc + t * Λ.G + t + (F.bs Λ t Kc ks).prod + V →
      (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) hW
  have hB : t * Λ.G * Kc * F.nk + Kc + Λ.G + F.nk + 2 ^ wm + 1 ≤
      sr2lnkrexrB (t * Λ.G * Kc * F.nk) Kc Λ.G F.nk F.wl.length wm := by
    unfold sr2lnkrexrB; generalize 2 ^ wm = p; omega
  have hp1 : 1 ≤ 2 ^ wm := Nat.one_le_two_pow
  have hlen := sr2lnkrexr_bs_len (F := F) (Λ := Λ) t Kc ks
  have hone := sr2lnkrexe_bs_one (F := F) (Λ := Λ) t Kc ks
  have hnE := nE H F.nk (hWn _ (by omega))
  rw [sr2lnkrexe_encS_sum, hlen]
  have hsum_le : ∑ i ∈ range (t * Λ.G * Kc * F.nk),
      val i % (F.bs Λ t Kc ks).getD i 1 * ((F.bs Λ t Kc ks).drop (i + 1)).prod ≤
        (F.bs Λ t Kc ks).prod := by
    have := sr2itEncS_lt (F.bs Λ t Kc ks) (fun i => val i % (F.bs Λ t Kc ks).getD i 1)
      fun j _ => Nat.mod_lt _ (sr2lnkrexr_bs_pos t Kc ks j)
    rw [sr2lnkrexe_encS_sum, hlen] at this
    omega
  refine (sum (tb := tv + sr2lnkrexrTR (t * Λ.G * Kc * F.nk) F.wl.length wm +
      sr2lnkrexrTS (t * Λ.G * Kc * F.nk) F.wl.length wm + 30 * V + 400) _ hnE
    (by have := hWn (t * Λ.G * Kc * F.nk) (by omega); omega) (fun i hi => ?_)
    (hWn _ (by omega))).mono ?_
  · have Hi := H.app [i]
    have l1 : (env ++ [i]).length = env.length + 1 := by simp
    have hvi : Sr2lnkrexG W S PB D ν (.v env.length) ((env ++ [i]) ++ [val i]) i 15 :=
      vat (by simp) (by rw [sr2lnkrexm_getD_left _ (by simp),
        sr2lnkrexr_getD_last _ _ _ rfl]) (hWn i (by omega))
    have hr := rR (ℓ := env.length + 2) (Hi.app _) (by simp) hvi hi hwl (hWn _ (by omega))
    have hrle : (F.bs Λ t Kc ks).getD i 1 ≤ 2 ^ wm := by
      unfold Sr2lnkrexrF.bs
      rw [sr2lnkl_bs_getD_pos _ hi]
      unfold sr2lnklR
      split_ifs
      · refine Nat.pow_le_pow_right (by norm_num) ?_
        unfold Sr2lnkrexrF.w
        rw [List.getD_eq_getElem?_getD]
        generalize (i / F.nk / Kc % Λ.G) * F.nk + i % F.nk = idx
        cases h : F.wl[idx]? with
        | none => simp
        | some y => simpa using hwl y (List.mem_of_getElem? h)
      · exact Nat.one_le_two_pow
    have hvle := hvV i hi
    have hm := md (ℓ := env.length + 1) l1 (hv i hi) hr (sr2lnkrexr_bs_pos t Kc ks i)
      (hWn _ (by omega))
    have hs := rSuf (ℓ := env.length + 1) Hi l1 (li := env.length) (by omega)
      (sr2lnkrexr_getD_last _ _ _ rfl) hi hwl (hWn _ (by omega))
    have hmod : val i % (F.bs Λ t Kc ks).getD i 1 < (F.bs Λ t Kc ks).getD i 1 :=
      Nat.mod_lt _ (sr2lnkrexr_bs_pos t Kc ks i)
    have hterm := sr2lnkrexe_term_le _ i _ (by omega) hmod hone
    have hd := Sr2lnkrexG.sr2lnkrexr_divs (val i) ((F.bs Λ t Kc ks).getD i 1)
    exact (mul hm hs (hWn _ (by omega))).mono (by omega)
  · unfold sr2lnkrexeTE
    have := Nat.mul_le_mul_left (t * Λ.G * Kc * F.nk)
      (show tv + sr2lnkrexrTR (t * Λ.G * Kc * F.nk) F.wl.length wm +
          sr2lnkrexrTS (t * Λ.G * Kc * F.nk) F.wl.length wm + 30 * V + 400 + 50 ≤
        tv + sr2lnkrexrTR (t * Λ.G * Kc * F.nk) F.wl.length wm +
          sr2lnkrexrTS (t * Λ.G * Kc * F.nk) F.wl.length wm + 30 * V + 450 by omega)
    omega

end Sr2lnkrexG


/-- The time of a digit (long division; values `x ≤ X`, `P` the radix product). -/
def sr2lnkrexeTDL (X P n len wm : ℕ) : ℕ :=
  600 + Sr2lnkrexG.sr2lnkrexrTS n len wm + sr2lnkrexrTR n len wm + sr2lnkrexmLdT X P +
    sr2lnkrexmLdT X (2 ^ wm)

namespace Sr2lnkrexG

set_option maxHeartbeats 4000000 in
/-- **A digit** (long division). -/
theorem rDigL {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ} {P t Kc : ℕ} {ks : ℕ → ℕ}
    (H : Sr2lnkrexrH Λ W S PB D ν env P t Kc ks) (hℓ : env.length = ℓ) {xe ie : Sr2lnkrexE}
    {x i tx ti X : ℕ} (hx : Sr2lnkrexG W S PB D ν xe env x tx)
    (hi : Sr2lnkrexG W S PB D ν ie (env ++ [x]) i ti) (hxX : x ≤ X)
    (hin : i < t * Λ.G * Kc * F.nk) {wm : ℕ} (hwl : ∀ y ∈ F.wl, y ≤ wm)
    (hW : ((16 * (sr2lnkrexrB (t * Λ.G * Kc * F.nk) Kc Λ.G F.nk F.wl.length wm +
      t * Λ.G * Kc * F.nk + t * Λ.G * Kc + t * Λ.G + t + (F.bs Λ t Kc ks).prod + X + 4) : ℕ) : ℤ)
        ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrexrDigL F Λ ℓ xe ie) env (incSplitDigit (F.bs Λ t Kc ks) x i)
      (tx + ti + sr2lnkrexeTDL X (F.bs Λ t Kc ks).prod (t * Λ.G * Kc * F.nk) F.wl.length wm) := by
  subst hℓ
  have hWn : ∀ a : ℕ, a ≤ 16 * (sr2lnkrexrB (t * Λ.G * Kc * F.nk) Kc Λ.G F.nk F.wl.length wm +
      t * Λ.G * Kc * F.nk + t * Λ.G * Kc + t * Λ.G + t + (F.bs Λ t Kc ks).prod + X + 4) →
      (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) hW
  have hB : 2 ^ wm + 1 ≤ sr2lnkrexrB (t * Λ.G * Kc * F.nk) Kc Λ.G F.nk F.wl.length wm := by
    unfold sr2lnkrexrB; generalize 2 ^ wm = p; omega
  have hp1 : 1 ≤ 2 ^ wm := Nat.one_le_two_pow
  set ℓ := env.length with hℓ
  set e2 := (env ++ [x]) ++ [i] with he2
  have l2 : e2.length = ℓ + 2 := by simp [he2, hℓ]
  have H2 := H.app ([x] ++ [i])
  rw [← List.append_assoc, ← he2] at H2
  have g0 : e2.getD ℓ 0 = x := by
    rw [he2, List.append_assoc, ← Nat.add_zero ℓ, hℓ, sr2lnkrexm_getD_app]; simp
  have g1 : e2.getD (ℓ + 1) 0 = i := by
    rw [he2, List.append_assoc, hℓ, sr2lnkrexm_getD_app]; simp
  have hvx : Sr2lnkrexG W S PB D ν (.v ℓ) e2 x 15 := vat (by omega) g0 (hWn x (by omega))
  have H3 := H2.app [x]
  have g1' : (e2 ++ [x]).getD (ℓ + 1) 0 = i := by rw [sr2lnkrexm_getD_left _ (by omega), g1]
  have hsuf := rSuf (ℓ := ℓ + 3) H3 (by simp [l2]) (li := ℓ + 1) (by omega) g1' hin hwl
    (hWn _ (by omega))
  have hsuf1 : 1 ≤ ((F.bs Λ t Kc ks).drop (i + 1)).prod := by
    suffices h : 0 < ((F.bs Λ t Kc ks).drop (i + 1)).prod by omega
    exact List.prod_pos fun a ha => sr2lnkrexe_bs_one t Kc ks a (List.mem_of_mem_drop ha)
  have hsufle : ((F.bs Λ t Kc ks).drop (i + 1)).prod ≤ (F.bs Λ t Kc ks).prod :=
    sr2lnkrexe_drop_prod_le _ _ (sr2lnkrexe_bs_one t Kc ks)
  have hq := ldiv (ℓ := ℓ + 2) l2 hvx hsuf hsuf1 (hWn _ (by omega))
  have hqle : x / ((F.bs Λ t Kc ks).drop (i + 1)).prod ≤ X := (Nat.div_le_self _ _).trans hxX
  have hvi : Sr2lnkrexG W S PB D ν (.v (ℓ + 1)) (e2 ++ [x / ((F.bs Λ t Kc ks).drop (i + 1)).prod]) i 15 :=
    vat (by simp [l2]) (by rw [sr2lnkrexm_getD_left _ (by omega), g1]) (hWn i (by omega))
  have hr := rR (ℓ := ℓ + 3) (H2.app _) (by simp [l2]) hvi hin hwl (hWn _ (by omega))
  have hrle : (F.bs Λ t Kc ks).getD i 1 ≤ 2 ^ wm := by
    unfold Sr2lnkrexrF.bs
    rw [sr2lnkl_bs_getD_pos _ hin]
    unfold sr2lnklR
    split_ifs
    · refine Nat.pow_le_pow_right (by norm_num) ?_
      unfold Sr2lnkrexrF.w
      rw [List.getD_eq_getElem?_getD]
      generalize (i / F.nk / Kc % Λ.G) * F.nk + i % F.nk = idx
      cases h : F.wl[idx]? with
      | none => simp
      | some y => simpa using hwl y (List.mem_of_getElem? h)
    · exact Nat.one_le_two_pow
  have hm := lmd (ℓ := ℓ + 2) l2 hq hr (sr2lnkrexr_bs_pos t Kc ks i) (hWn _ (by omega))
  have hall := lett hx (lett hi hm)
  refine hall.mono ?_
  unfold sr2lnkrexeTDL
  have d1 := sr2lnkrexm_ldT_mono hxX hsufle
  have d2 := sr2lnkrexm_ldT_mono hqle hrle
  omega

end Sr2lnkrexG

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
# Nested kind RAM pe: encodings with in-range field values (`ModSr2LayNestedKindRamPeEn0`)

Prefix `sr2lnkren0`. `rEnc0` is `rEnc` (ExE) with the extra hypothesis `val i < radix i`: the slow
modulus then costs `35` (quotient `0`), so the time `sr2lnkren0TE` has no `30 * V` term.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-- The time of an encoding with in-range fields. -/
def sr2lnkren0TE (n len wm tv : ℕ) : ℕ :=
  200 + n * (tv + sr2lnkrexrTR n len wm + Sr2lnkrexG.sr2lnkrexrTS n len wm + 450)

namespace Sr2lnkrexG

set_option maxHeartbeats 4000000 in
/-- **An encoding.** -/
theorem rEnc0 {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ} {P t Kc : ℕ} {ks : ℕ → ℕ}
    (H : Sr2lnkrexrH Λ W S PB D ν env P t Kc ks) (hℓ : env.length = ℓ) {ve : Sr2lnkrexE}
    {val : ℕ → ℕ} {tv V : ℕ}
    (hv : ∀ i < t * Λ.G * Kc * F.nk, Sr2lnkrexG W S PB D ν ve (env ++ [i]) (val i) tv)
    (hvV : ∀ i < t * Λ.G * Kc * F.nk, val i ≤ V)
    (hlt : ∀ i < t * Λ.G * Kc * F.nk, val i < (F.bs Λ t Kc ks).getD i 1) {wm : ℕ} (hwl : ∀ y ∈ F.wl, y ≤ wm)
    (hW : ((sr2lnkrexrB (t * Λ.G * Kc * F.nk) Kc Λ.G F.nk F.wl.length wm +
      t * Λ.G * Kc * F.nk + t * Λ.G * Kc + t * Λ.G + t + (F.bs Λ t Kc ks).prod + V : ℕ) : ℤ)
        ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrexeEnc F Λ ℓ ve) env
      (sr2itEncS (F.bs Λ t Kc ks) fun i => val i % (F.bs Λ t Kc ks).getD i 1)
      (sr2lnkren0TE (t * Λ.G * Kc * F.nk) F.wl.length wm tv) := by
  subst hℓ
  have hWn : ∀ a : ℕ, a ≤ sr2lnkrexrB (t * Λ.G * Kc * F.nk) Kc Λ.G F.nk F.wl.length wm +
      t * Λ.G * Kc * F.nk + t * Λ.G * Kc + t * Λ.G + t + (F.bs Λ t Kc ks).prod + V →
      (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) hW
  have hB : t * Λ.G * Kc * F.nk + Kc + Λ.G + F.nk + 2 ^ wm + 1 ≤
      sr2lnkrexrB (t * Λ.G * Kc * F.nk) Kc Λ.G F.nk F.wl.length wm := by
    unfold sr2lnkrexrB; generalize 2 ^ wm = p; omega
  have hp1 : 1 ≤ 2 ^ wm := Nat.one_le_two_pow
  have hlen := sr2lnkrexr_bs_len (F := F) (Λ := Λ) t Kc ks
  have hone := sr2lnkrexe_bs_one (F := F) (Λ := Λ) t Kc ks
  have hnE := nE H F.nk (hWn _ (by omega))
  rw [sr2lnkrexe_encS_sum, hlen]
  have hsum_le : ∑ i ∈ range (t * Λ.G * Kc * F.nk),
      val i % (F.bs Λ t Kc ks).getD i 1 * ((F.bs Λ t Kc ks).drop (i + 1)).prod ≤
        (F.bs Λ t Kc ks).prod := by
    have := sr2itEncS_lt (F.bs Λ t Kc ks) (fun i => val i % (F.bs Λ t Kc ks).getD i 1)
      fun j _ => Nat.mod_lt _ (sr2lnkrexr_bs_pos t Kc ks j)
    rw [sr2lnkrexe_encS_sum, hlen] at this
    omega
  refine (sum (tb := tv + sr2lnkrexrTR (t * Λ.G * Kc * F.nk) F.wl.length wm +
      sr2lnkrexrTS (t * Λ.G * Kc * F.nk) F.wl.length wm + 400) _ hnE
    (by have := hWn (t * Λ.G * Kc * F.nk) (by omega); omega) (fun i hi => ?_)
    (hWn _ (by omega))).mono ?_
  · have Hi := H.app [i]
    have l1 : (env ++ [i]).length = env.length + 1 := by simp
    have hvi : Sr2lnkrexG W S PB D ν (.v env.length) ((env ++ [i]) ++ [val i]) i 15 :=
      vat (by simp) (by rw [sr2lnkrexm_getD_left _ (by simp),
        sr2lnkrexr_getD_last _ _ _ rfl]) (hWn i (by omega))
    have hr := rR (ℓ := env.length + 2) (Hi.app _) (by simp) hvi hi hwl (hWn _ (by omega))
    have hrle : (F.bs Λ t Kc ks).getD i 1 ≤ 2 ^ wm := by
      unfold Sr2lnkrexrF.bs
      rw [sr2lnkl_bs_getD_pos _ hi]
      unfold sr2lnklR
      split_ifs
      · refine Nat.pow_le_pow_right (by norm_num) ?_
        unfold Sr2lnkrexrF.w
        rw [List.getD_eq_getElem?_getD]
        generalize (i / F.nk / Kc % Λ.G) * F.nk + i % F.nk = idx
        cases h : F.wl[idx]? with
        | none => simp
        | some y => simpa using hwl y (List.mem_of_getElem? h)
      · exact Nat.one_le_two_pow
    have hvle := hvV i hi
    have hm := md (ℓ := env.length + 1) l1 (hv i hi) hr (sr2lnkrexr_bs_pos t Kc ks i)
      (hWn _ (by omega))
    have hs := rSuf (ℓ := env.length + 1) Hi l1 (li := env.length) (by omega)
      (sr2lnkrexr_getD_last _ _ _ rfl) hi hwl (hWn _ (by omega))
    have hmod : val i % (F.bs Λ t Kc ks).getD i 1 < (F.bs Λ t Kc ks).getD i 1 :=
      Nat.mod_lt _ (sr2lnkrexr_bs_pos t Kc ks i)
    have hterm := sr2lnkrexe_term_le _ i _ (by omega) hmod hone
    have hd : srDivNatSteps (val i) ((F.bs Λ t Kc ks).getD i 1) = 35 := by
      unfold srDivNatSteps; rw [Nat.div_eq_of_lt (hlt i hi)]
    exact (mul hm hs (hWn _ (by omega))).mono (by omega)
  · unfold sr2lnkren0TE
    have := Nat.mul_le_mul_left (t * Λ.G * Kc * F.nk)
      (show tv + sr2lnkrexrTR (t * Λ.G * Kc * F.nk) F.wl.length wm +
          sr2lnkrexrTS (t * Λ.G * Kc * F.nk) F.wl.length wm + 400 + 50 ≤
        tv + sr2lnkrexrTR (t * Λ.G * Kc * F.nk) F.wl.length wm +
          sr2lnkrexrTS (t * Λ.G * Kc * F.nk) F.wl.length wm + 450 by omega)
    omega


end Sr2lnkrexG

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
# W16(d) nested kind RAM: the omitted crossing of outside pairs (`ModSr2LayNestedKindRamPeO`)

Prefix `sr2lnkreo`.

For an outside pair `k = (true, λ, κ)` at a real block `(s, g, c)`, the receiving envelope `Q =
env κ` meets the omitted word of the block in a set that depends only on `g` and the family field
`F = Fld_{rF}(κ, s, g, c, 1)` of `κ`:

    part₁ (env κ) = pos '' (⋃_{j < 2^{yi g}} Tf_{oT}(po g (F 2^{yi} + j)) ∪ Tf_{oT+oi}(po g (F 2^{yi})))

with `po g a = 1` on dense groups and `om g a` otherwise (`sr2lnkreoEnv`). Hence
* **`sr2lnkreo_O_out`**: `O = sr2lnkreoOout g (af λ 1) F`, a constant table;
* **`sr2lnkreo_part1_card`**: `|part₁ (env κ)| = sr2lnkreoQt g F`, so the outside `QB` is
  `Σ_{real blocks} (fT + bW + sr2lnkreoQt g F)` (**`sr2lnkreo_QB_out`**).
-/

set_option linter.deprecated false

namespace APSPResearch.Modular.SharedRows

open Finset

section

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Y : Sr2lnkdSplit Γ)

/-- The omitted permutation of a block of group `g` at chunk field `a`. -/
def sr2lnkreoPo (g a : ℕ) : Equiv.Perm (Fin (Γ.oT g + Γ.oS g)) :=
  if Γ.dense g then 1 else Γ.om g a

theorem sr2lnkreo_PO (t x s g c : ℕ) :
    Γ.nktPO t x s g c = sr2lnkreoPo (Γ := Γ) g (Γ.af t x s g c 1) := rfl

/-- The omitted part of the envelope of a family with chunk field `F`, in block coordinates. -/
def sr2lnkreoEnv (g F : ℕ) : Finset (Fin (Γ.oT g + Γ.oS g)) :=
  ((range (2 ^ Y.yi g)).biUnion fun j =>
      sr2lnkbrTf (m := Γ.oT g) (sr2lnkreoPo (Γ := Γ) g (F * 2 ^ Y.yi g + j))) ∪
    sr2lnkbrTf (m := Γ.oT g + Y.oi g) (sr2lnkreoPo (Γ := Γ) g (F * 2 ^ Y.yi g))

/-- **The outside omitted-crossing table.** -/
def sr2lnkreoOout (g a F : ℕ) : ℕ :=
  (sr2lnkbrTf (m := Γ.oT g) (sr2lnkreoPo (Γ := Γ) g a) \ sr2lnkreoEnv Y g F).card

/-- **The outside envelope-size table.** -/
def sr2lnkreoQt (g F : ℕ) : ℕ := (sr2lnkreoEnv Y g F).card


variable (t : ℕ)

/-- The family field of a family code. -/
def sr2lnkreoF (κ s g c : ℕ) : ℕ := sr2lnklFld t (sr2lnklG ent) Γ.Kc 2 Y.rF κ s g c 1

theorem sr2lnkreo_fld_zero (s g c q : ℕ) :
    sr2lnklFld t (sr2lnklG ent) Γ.Kc 2 (sr2lnktRI Y) 0 s g c q = 0 := by
  unfold sr2lnklFld incSplitDigit; simp

/-- The chunk fields of the individuals of a family at a block are exactly `F 2^{yi} + j`. -/
theorem sr2lnkreo_af_mk (hZ : ∀ g, Y.hi g ≤ Γ.tg g ∧ Y.yi g ≤ Γ.ch g) {s g c : ℕ} (hs : s < t)
    (hg : g < sr2lnklG ent) (hc : c < Γ.ks g) (κ i : ℕ) :
    Γ.af t (sr2lnktMk Y t κ i) s g c 1 =
      sr2lnkreoF Y t κ s g c * 2 ^ Y.yi g +
        sr2lnklFld t (sr2lnklG ent) Γ.Kc 2 (sr2lnktRI Y) i s g c 1 := by
  rw [sr2lnkt_mk_af hZ hs hg hc (by norm_num) κ i, if_pos (by norm_num)]
  simp [sr2lnktWI, sr2lnkreoF]

theorem sr2lnkreo_ind_lt {s g c : ℕ} (hs : s < t) (hg : g < sr2lnklG ent) (hc : c < Γ.ks g)
    (i : ℕ) : sr2lnklFld t (sr2lnklG ent) Γ.Kc 2 (sr2lnktRI Y) i s g c 1 < 2 ^ Y.yi g := by
  have hrI : ∀ g c q, 0 < sr2lnktRI Y g c q := sr2lnklR_pos _ _
  have h := sr2lnkl_fld_lt hrI hs hg (lt_of_lt_of_le hc (Γ.ks_le g)) (by norm_num : 1 < 2) i
  rw [sr2lnkt_rI hc] at h
  simpa [sr2lnktWI] using h

/-- Every low chunk value is the field of some individual. -/
theorem sr2lnkreo_ind_surj {s g c : ℕ} (hs : s < t) (hg : g < sr2lnklG ent) (hc : c < Γ.ks g)
    {j : ℕ} (hj : j < 2 ^ Y.yi g) :
    ∃ i < sr2lnktNI Y t, sr2lnklFld t (sr2lnklG ent) Γ.Kc 2 (sr2lnktRI Y) i s g c 1 = j := by
  have hrI : ∀ g c q, 0 < sr2lnktRI Y g c q := sr2lnklR_pos _ _
  refine ⟨sr2lnklEnc t (sr2lnklG ent) Γ.Kc 2 (sr2lnktRI Y) fun _ _ _ _ => j,
    sr2lnkl_enc_lt hrI _, ?_⟩
  rw [sr2lnkl_enc_fld hrI _ hs hg (lt_of_lt_of_le hc (Γ.ks_le g)) (by norm_num), sr2lnkt_rI hc]
  simpa [sr2lnktWI] using Nat.mod_eq_of_lt hj

/-- **The omitted part of the envelope** of a family at a real block. -/
theorem sr2lnkreo_part1 (hZ : ∀ g, Y.hi g ≤ Γ.tg g ∧ Y.yi g ≤ Γ.ch g)
    (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))) {s g c : ℕ} (hs : s < t)
    (hg : g < sr2lnklG ent) (hc : c < Γ.ks g) (κ : ℕ) :
    sr2lnkbrPart Γ s g c 1 ((sr2lnktYOf Y t fp).env κ) =
      (sr2lnkreoEnv Y g (sr2lnkreoF Y t κ s g c)).image fun i => Γ.nktPos s g c 1 i.val := by
  show sr2lnkbrPart Γ s g c 1 (((range (sr2lnktNI Y t)).biUnion fun i =>
      Γ.nktTgt fp t (sr2lnktMk Y t κ i)) ∪ sr2lnktEnvF Y t fp κ) = _
  have hu : ∀ A B : Finset ℕ, sr2lnkbrPart Γ s g c 1 (A ∪ B) =
      sr2lnkbrPart Γ s g c 1 A ∪ sr2lnkbrPart Γ s g c 1 B := fun A B => filter_union _ _ _
  rw [hu, sr2lnkbr_part_biUnion, sr2lnkte_part1 Y t fp hs hg hc]
  unfold sr2lnkreoEnv
  rw [image_union]
  congr 1
  · ext p
    simp only [mem_biUnion, mem_range, mem_image]
    constructor
    · rintro ⟨i, hi, hp⟩
      rw [sr2lnkbr_part_tgtO Γ fp hs hg hc, sr2lnkreo_PO, sr2lnkreo_af_mk Y t hZ hs hg hc] at hp
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hp
      exact ⟨x, ⟨_, sr2lnkreo_ind_lt Y t hs hg hc i, hx⟩, rfl⟩
    · rintro ⟨x, ⟨j, hj, hx⟩, rfl⟩
      obtain ⟨i, hi, rfl⟩ := sr2lnkreo_ind_surj Y t hs hg hc hj
      refine ⟨i, hi, ?_⟩
      rw [sr2lnkbr_part_tgtO Γ fp hs hg hc, sr2lnkreo_PO, sr2lnkreo_af_mk Y t hZ hs hg hc]
      exact mem_image_of_mem _ hx
  · rw [sr2lnkreo_PO, sr2lnkreo_af_mk Y t hZ hs hg hc, sr2lnkreo_fld_zero, Nat.add_zero]

/-- **The outside omitted crossing is a table entry.** -/
theorem sr2lnkreo_O_out (hZ : ∀ g, Y.hi g ≤ Γ.tg g ∧ Y.yi g ≤ Γ.ch g) {s g c : ℕ} (hs : s < t)
    (hg : g < sr2lnklG ent) (hc : c < Γ.ks g) (l κ : ℕ) :
    sr2lnkprO Y t (true, l, κ) (s, g, c) =
      sr2lnkreoOout Y g (Γ.af t l s g c 1) (sr2lnkreoF Y t κ s g c) := by
  unfold sr2lnkprO
  simp only [sr2lnktQ, ↓reduceIte]
  rw [sr2lnkbr_part_sdiff, sr2lnkbr_part_tgtO Γ _ hs hg hc, sr2lnkreo_part1 Y t hZ _ hs hg hc]
  have hinj : Function.Injective fun i : Fin (Γ.oT g + Γ.oS g) => Γ.nktPos s g c 1 i.val :=
    (sr2lnkbr_pos_inj Γ s g c 1).comp Fin.val_injective
  rw [← image_sdiff _ _ hinj, card_image_of_injective _ hinj, sr2lnkreo_PO]
  rfl

/-- **The size of the omitted part of an envelope** is a table entry. -/
theorem sr2lnkreo_part1_card (hZ : ∀ g, Y.hi g ≤ Γ.tg g ∧ Y.yi g ≤ Γ.ch g)
    (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))) {s g c : ℕ} (hs : s < t)
    (hg : g < sr2lnklG ent) (hc : c < Γ.ks g) (κ : ℕ) :
    (sr2lnkbrPart Γ s g c 1 ((sr2lnktYOf Y t fp).env κ)).card =
      sr2lnkreoQt Y g (sr2lnkreoF Y t κ s g c) := by
  rw [sr2lnkreo_part1 Y t hZ fp hs hg hc]
  exact card_image_of_injective _ ((sr2lnkbr_pos_inj Γ s g c 1).comp Fin.val_injective)

/-- **The outside `QB`** as a sum of block-table entries. -/
theorem sr2lnkreo_QB_out (hZ : ∀ g, Y.hi g ≤ Γ.tg g ∧ Y.yi g ≤ Γ.ch g) (l κ : ℕ) :
    sr2lnkesQB Y t (true, l, κ) =
      ∑ j ∈ range (sr2lnklG ent), ∑ s ∈ range t, ∑ c ∈ range (Γ.ks j),
        (Γ.fT j + Y.bW j + sr2lnkreoQt Y j (sr2lnkreoF Y t κ s j c)) := by
  unfold sr2lnkesQB
  simp only [↓reduceIte]
  refine sum_congr rfl fun j hj => sum_congr rfl fun s hs => sum_congr rfl fun c hc => ?_
  simp only [sr2lnktQ, ↓reduceIte]
  rw [sr2lnkreo_part1_card Y t hZ _ (mem_range.1 hs) (mem_range.1 hj) (mem_range.1 hc)]

/-- The inside `QB` is the target size. -/
theorem sr2lnkreo_QB_in (l κ : ℕ) : sr2lnkesQB Y t (false, l, κ) = sr2lnkbrPc Γ t := by
  unfold sr2lnkesQB; simp

/-- Bounds of the tables. -/
theorem sr2lnkreo_Oout_le (g a F : ℕ) : sr2lnkreoOout Y g a F ≤ Γ.oT g := by
  unfold sr2lnkreoOout
  refine (card_le_card sdiff_subset).trans ?_
  rw [sr2lnkbr_tf_card (by omega)]

end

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
# W16(d) nested kind RAM: tags as (family, individual) pairs (`ModSr2LayNestedKindRamPeTg`)

Prefix `sr2lnkretg`. The tag words below `PA` are exactly the words `mkT κ j` with `κ < nFam`
and `j < nI`, and `(κ, j) ↦ mkT κ j` is injective there. So sums over the tags (and over the
pairs `sr2lnktPairs`) become sums over `range nFam × range nI`:

* **`sr2lnkretg_inside`**: `Σ_{inside pairs} F = Σ_κ Σ_j Σ_{j' ≠ j} F (false, mk κ j, mk κ j')`.
* **`sr2lnkretg_outside`**: `Σ_{outside pairs} F = Σ_κ Σ_j Σ_{κ' ≠ κ} F (true, mk κ j, κ')`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Tg

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Y : Sr2lnkdSplit Γ) (t : ℕ)

/-- The tag of family `κ` and individual `j`. -/
abbrev sr2lnkretgMk (κ j : ℕ) : ℕ := sr2lnktMk Y t κ j

variable {Y t}

theorem sr2lnkretg_mk_lt (κ j : ℕ) : sr2lnktMk Y t κ j < Γ.PA t :=
  sr2lnkl_enc_lt (sr2lnklR_pos _ _) _

theorem sr2lnkretg_div_eq {x y : ℕ} (hx : x < Γ.PA t) (hy : y < Γ.PA t) :
    x / (sr2lnklBs t (sr2lnklG ent) Γ.Kc 5 Γ.rA).prod =
      y / (sr2lnklBs t (sr2lnklG ent) Γ.Kc 5 Γ.rA).prod := by
  rw [Nat.div_eq_of_lt (show x < (sr2lnklBs t (sr2lnklG ent) Γ.Kc 5 Γ.rA).prod from hx),
    Nat.div_eq_of_lt (show y < (sr2lnklBs t (sr2lnklG ent) Γ.Kc 5 Γ.rA).prod from hy)]

theorem sr2lnkretg_tag2 (a : ℕ) {s g c q : ℕ} (hs : s < t) (hg : g < sr2lnklG ent)
    (hc : c < Γ.Kc) (hq : q < 5) (h1 : ¬ q ≤ 1) : Γ.af t (Γ.tag t a) s g c q = 0 := by
  show sr2lnklFld t (sr2lnklG ent) Γ.Kc 5 Γ.rA (Γ.tag t a) s g c q = 0
  have hrA : ∀ g c q, 0 < Γ.rA g c q := sr2lnklR_pos _ _
  unfold Sr2lnklGeo.tag
  rw [sr2lnkl_enc_fld hrA _ hs hg hc hq, if_neg h1, Nat.zero_mod]

theorem sr2lnkretg_split (hZ : ∀ g, Y.hi g ≤ Γ.tg g ∧ Y.yi g ≤ Γ.ch g) (κ i : ℕ) {s g c q : ℕ}
    (hs : s < t) (hg : g < sr2lnklG ent) (hc : c < Γ.ks g) (hq : q < 2) :
    Γ.af t (sr2lnktMk Y t κ i) s g c q / 2 ^ sr2lnktWI Y g q =
        sr2lnklFld t (sr2lnklG ent) Γ.Kc 2 Y.rF κ s g c q ∧
      Γ.af t (sr2lnktMk Y t κ i) s g c q % 2 ^ sr2lnktWI Y g q =
        sr2lnklFld t (sr2lnklG ent) Γ.Kc 2 (sr2lnktRI Y) i s g c q := by
  have hrI : ∀ g c q, 0 < sr2lnktRI Y g c q := sr2lnklR_pos _ _
  have hI := sr2lnkl_fld_lt hrI hs hg (lt_of_lt_of_le hc (Γ.ks_le g)) hq i
  rw [sr2lnkt_rI hc] at hI
  rw [sr2lnkt_mk_af hZ hs hg hc (by omega), if_pos (by omega)]
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hI, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hI]

/-- `mk κ j` is a tag. -/
theorem sr2lnkretg_tag_mk (hZ : ∀ g, Y.hi g ≤ Γ.tg g ∧ Y.yi g ≤ Γ.ch g) (κ j : ℕ) :
    Γ.tag t (sr2lnktMk Y t κ j) = sr2lnktMk Y t κ j := by
  have hrA : ∀ g c q, 0 < Γ.rA g c q := sr2lnklR_pos _ _
  refine sr2lnkl_eq hrA (sr2lnkretg_div_eq (Γ.tag_lt t _) (sr2lnkretg_mk_lt κ j))
    fun s hs g hg c hcK q hq h1 => ?_
  have hc := sr2lnklR_ne_one h1
  show Γ.af t _ s g c q = Γ.af t _ s g c q
  by_cases hq1 : q ≤ 1
  · exact Γ.nkt_af_tag hs hg hcK hq1 _
  · rw [sr2lnkretg_tag2 _ hs hg hcK hq hq1, sr2lnkt_mk_af hZ hs hg hc hq, if_neg hq1]

/-- The family of `mk κ j` is `κ`. -/
theorem sr2lnkretg_fam_mk (hZ : ∀ g, Y.hi g ≤ Γ.tg g ∧ Y.yi g ≤ Γ.ch g) {κ : ℕ}
    (hκ : κ < Y.nFam t) (j : ℕ) : Y.famIx t (sr2lnktMk Y t κ j) = κ := by
  have hrF : ∀ g c q, 0 < Y.rF g c q := sr2lnklR_pos _ _
  refine sr2lnkl_eq hrF (by
      rw [Nat.div_eq_of_lt (show Y.famIx t _ < (sr2lnklBs t (sr2lnklG ent) Γ.Kc 2 Y.rF).prod from
        sr2lnkec_famIx_lt Y t _), Nat.div_eq_of_lt (show κ < (sr2lnklBs t (sr2lnklG ent) Γ.Kc 2 Y.rF).prod from hκ)])
    fun s hs g hg c hcK q hq h1 => ?_
  have hc := sr2lnklR_ne_one h1
  rw [sr2lnkt_fam_fld hZ hs hg hc hq, (sr2lnkretg_split hZ κ j hs hg hc hq).1]

/-- The individual of `mk κ j` is `j`. -/
theorem sr2lnkretg_ind_mk (hZ : ∀ g, Y.hi g ≤ Γ.tg g ∧ Y.yi g ≤ Γ.ch g) (κ : ℕ) {j : ℕ}
    (hj : j < sr2lnktNI Y t) : sr2lnktInd Y t (sr2lnktMk Y t κ j) = j := by
  have hrI : ∀ g c q, 0 < sr2lnktRI Y g c q := sr2lnklR_pos _ _
  refine sr2lnkl_eq hrI (by rw [Nat.div_eq_of_lt (show sr2lnktInd Y t _ <
      (sr2lnklBs t (sr2lnklG ent) Γ.Kc 2 (sr2lnktRI Y)).prod from sr2lnkl_enc_lt hrI _),
      Nat.div_eq_of_lt
      (show j < (sr2lnklBs t (sr2lnklG ent) Γ.Kc 2 (sr2lnktRI Y)).prod from hj)])
    fun s hs g hg c hcK q hq h1 => ?_
  have hc := sr2lnklR_ne_one h1
  rw [sr2lnkt_ind_fld hs hg hc hq, (sr2lnkretg_split hZ κ j hs hg hc hq).2]

/-- Every tag is `mk (fam) (ind)`. -/
theorem sr2lnkretg_mk_eq (hZ : ∀ g, Y.hi g ≤ Γ.tg g ∧ Y.yi g ≤ Γ.ch g) {x : ℕ}
    (hx : Γ.tag t x = x) : sr2lnktMk Y t (Y.famIx t x) (sr2lnktInd Y t x) = x := by
  have h := (sr2lnkt_yOf_ok (Z := Y) (t := t) hZ (sr2lnkprFp0 Γ)).mk_tag x
  simp only [sr2lnktYOf, hx] at h
  exact h

/-- Membership in the tag list. -/
theorem sr2lnkretg_mem_tags {x : ℕ} : x ∈ sr2lnktTags Γ t ↔ Γ.tag t x = x := by
  unfold sr2lnktTags
  simp only [List.mem_filter, List.mem_range, beq_iff_eq]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ Γ.tag_lt t x, h⟩⟩

theorem sr2lnkretg_tags_nodup : (sr2lnktTags Γ t).Nodup :=
  (List.nodup_range).filter _

theorem sr2lnkretg_ind_lt (x : ℕ) : sr2lnktInd Y t x < sr2lnktNI Y t :=
  sr2lnkl_enc_lt (sr2lnklR_pos _ _) _

/-- **The tag set** is the image of `range nFam × range nI`. -/
theorem sr2lnkretg_tags_eq (hZ : ∀ g, Y.hi g ≤ Γ.tg g ∧ Y.yi g ≤ Γ.ch g) :
    (sr2lnktTags Γ t).toFinset =
      (range (Y.nFam t) ×ˢ range (sr2lnktNI Y t)).image fun x => sr2lnktMk Y t x.1 x.2 := by
  ext x
  simp only [List.mem_toFinset, sr2lnkretg_mem_tags, mem_image, mem_product, mem_range,
    Prod.exists]
  constructor
  · intro hx
    exact ⟨_, _, ⟨sr2lnkec_famIx_lt Y t x, sr2lnkretg_ind_lt x⟩, sr2lnkretg_mk_eq hZ hx⟩
  · rintro ⟨κ, j, -, rfl⟩
    exact sr2lnkretg_tag_mk hZ κ j

theorem sr2lnkretg_inj (hZ : ∀ g, Y.hi g ≤ Γ.tg g ∧ Y.yi g ≤ Γ.ch g) :
    Set.InjOn (fun x : ℕ × ℕ => sr2lnktMk Y t x.1 x.2)
      ↑(range (Y.nFam t) ×ˢ range (sr2lnktNI Y t)) := by
  rintro ⟨κ, j⟩ h1 ⟨κ', j'⟩ h2 he
  simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio] at h1 h2
  simp only at he
  have a1 := sr2lnkretg_fam_mk hZ h1.1 j
  have a2 := sr2lnkretg_ind_mk hZ κ h1.2
  rw [he] at a1 a2
  rw [sr2lnkretg_fam_mk hZ h2.1] at a1
  rw [sr2lnkretg_ind_mk hZ κ' h2.2] at a2
  rw [a1, a2]

/-- Sum over the tags. -/
theorem sr2lnkretg_sum_tags (hZ : ∀ g, Y.hi g ≤ Γ.tg g ∧ Y.yi g ≤ Γ.ch g) {M : Type*}
    [AddCommMonoid M] (F : ℕ → M) :
    ((sr2lnktTags Γ t).map F).sum =
      ∑ κ ∈ range (Y.nFam t), ∑ j ∈ range (sr2lnktNI Y t), F (sr2lnktMk Y t κ j) := by
  rw [← List.sum_toFinset _ (sr2lnkretg_tags_nodup), sr2lnkretg_tags_eq hZ,
    sum_image (sr2lnkretg_inj hZ), sum_product]

/-- The families of the tags. -/
theorem sr2lnkretg_fams_eq (hZ : ∀ g, Y.hi g ≤ Γ.tg g ∧ Y.yi g ≤ Γ.ch g) :
    ((sr2lnktTags Γ t).map (Y.famIx t)).dedup.toFinset = range (Y.nFam t) := by
  ext κ
  simp only [List.mem_toFinset, List.mem_dedup, List.mem_map, sr2lnkretg_mem_tags, mem_range]
  constructor
  · rintro ⟨x, -, rfl⟩; exact sr2lnkec_famIx_lt Y t x
  · intro hκ
    exact ⟨_, sr2lnkretg_tag_mk hZ κ 0, sr2lnkretg_fam_mk hZ hκ 0⟩

/-- Filtered sums as sums of indicator terms. -/
theorem sr2lnkretg_filter_sum {α M : Type*} [AddCommMonoid M] (p : α → Bool) (G : α → M) :
    ∀ l : List α, ((l.filter p).map G).sum = (l.map fun x => if p x then G x else 0).sum
  | [] => rfl
  | x :: l => by
    rw [List.filter_cons]
    by_cases h : p x
    · simp [h, sr2lnkretg_filter_sum p G l]
    · simp [h, sr2lnkretg_filter_sum p G l]

theorem sr2lnkretg_sum_flatMap {α M : Type*} [AddCommMonoid M] (f : α → List M) :
    ∀ l : List α, (l.flatMap f).sum = (l.map fun x => (f x).sum).sum
  | [] => rfl
  | x :: l => by
    rw [List.flatMap_cons, List.sum_append, sr2lnkretg_sum_flatMap f l, List.map_cons,
      List.sum_cons]

variable (Y t)

/-- **Inside pairs.** -/
theorem sr2lnkretg_inside (hZ : ∀ g, Y.hi g ≤ Γ.tg g ∧ Y.yi g ≤ Γ.ch g) {M : Type*}
    [AddCommMonoid M] (F : Bool × ℕ × ℕ → M) :
    (((sr2lnktTags Γ t).flatMap fun l =>
      ((sr2lnktTags Γ t).filter fun l' => Y.famIx t l' == Y.famIx t l && l' != l).map fun l' =>
        (false, l, l')).map F).sum =
      ∑ κ ∈ range (Y.nFam t), ∑ j ∈ range (sr2lnktNI Y t),
        ∑ j' ∈ (range (sr2lnktNI Y t)).filter (· ≠ j),
          F (false, sr2lnktMk Y t κ j, sr2lnktMk Y t κ j') := by
  rw [List.map_flatMap, sr2lnkretg_sum_flatMap, sr2lnkretg_sum_tags hZ]
  refine sum_congr rfl fun κ hκ => sum_congr rfl fun j hj => ?_
  rw [mem_range] at hκ hj
  rw [List.map_map, sr2lnkretg_filter_sum, sr2lnkretg_sum_tags hZ]
  rw [sum_eq_single κ]
  · rw [sum_filter]
    refine sum_congr rfl fun j' hj' => ?_
    rw [mem_range] at hj'
    simp only [Function.comp_apply, sr2lnkretg_fam_mk hZ hκ, beq_self_eq_true, Bool.true_and,
      bne_iff_ne, ne_eq]
    by_cases h : j' = j
    · subst h; simp
    · have : sr2lnktMk Y t κ j' ≠ sr2lnktMk Y t κ j := fun he =>
        h (by rw [← sr2lnkretg_ind_mk hZ κ hj', he, sr2lnkretg_ind_mk hZ κ hj])
      simp [h, this]
  · intro κ' hκ' hne
    rw [mem_range] at hκ'
    refine sum_eq_zero fun j' _ => ?_
    simp [sr2lnkretg_fam_mk hZ hκ', sr2lnkretg_fam_mk hZ hκ, hne]
  · intro h; exact absurd (mem_range.2 hκ) h

/-- **Outside pairs.** -/
theorem sr2lnkretg_outside (hZ : ∀ g, Y.hi g ≤ Γ.tg g ∧ Y.yi g ≤ Γ.ch g)
    {M : Type*} [AddCommMonoid M] (F : Bool × ℕ × ℕ → M) :
    (((sr2lnktTags Γ t).flatMap fun l =>
      ((((sr2lnktTags Γ t).map (Y.famIx t)).dedup.filter fun κ => κ != Y.famIx t l).map fun κ =>
        (true, l, κ))).map F).sum =
      ∑ κ ∈ range (Y.nFam t), ∑ j ∈ range (sr2lnktNI Y t),
        ∑ κ' ∈ (range (Y.nFam t)).filter (· ≠ κ), F (true, sr2lnktMk Y t κ j, κ') := by
  rw [List.map_flatMap, sr2lnkretg_sum_flatMap, sr2lnkretg_sum_tags hZ]
  refine sum_congr rfl fun κ hκ => sum_congr rfl fun j _ => ?_
  rw [mem_range] at hκ
  rw [List.map_map, sr2lnkretg_filter_sum, ← List.sum_toFinset _ (List.nodup_dedup _),
    sr2lnkretg_fams_eq hZ, sum_filter]
  refine sum_congr rfl fun κ' _ => ?_
  simp [sr2lnkretg_fam_mk hZ hκ]

end Tg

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
# W16(d) nested kind RAM: the tag code `Tix κ j` as an expression (`ModSr2LayNestedKindRamPeTx`)

Prefix `sr2lnkretx`.

* `sr2lnkretx_bs_congr`, `sr2lnkretx_R_congr`: `sr2lnklBs` only reads `r g c q` for `g < G`,
  `c < Kc`, `q < nk`; a radix family read from memory (`ks`) and a constant width list (`wl`)
  gives the geometry's radix list (`sr2lnkretx_fam_bs`).
* **`sr2lnkretx_tix`** (math): with `bsT, bsF, bsI` the radix lists of `rT`, `rF`, `RI` (all
  `nk = 2`, one flat index),
  `tagIx (mk κ j) = sr2itEncS bsT (i ↦ (dig bsF κ i · bsI[i] + dig bsI j i) % bsT[i])`.
* **`Sr2lnkrexG.tix`**: the expression `sr2lnkretxE FT FF FI Λ ℓ lκ lj` (an `rEnc` over the rT
  family with field `DigL_rF(κ, i) · R_RI(i) + DigL_RI(j, i)`) computes `tagIx (mk κ j)` when
  `κ`, `j` sit at levels `lκ`, `lj`. Hypotheses: the radix data `Sr2lnkrexrH` at `Kc = Γ.Kc`,
  the family bundle `Sr2lnkretxH`, and one word bound `16 · sr2lnkretxM … ≤ W`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-! ## 1. Congruence of radix lists -/

theorem sr2lnkretx_bs_congr {t G Kc nk : ℕ} {r r' : ℕ → ℕ → ℕ → ℕ}
    (h : ∀ g < G, ∀ c < Kc, ∀ q < nk, r g c q = r' g c q) :
    sr2lnklBs t G Kc nk r = sr2lnklBs t G Kc nk r' := by
  unfold sr2lnklBs
  congr 1
  funext i
  obtain ⟨-, hg, hc, hq, -⟩ := sr2lnkl_ix_surj i.2
  exact h _ hg _ hc _ hq

theorem sr2lnkretx_R_congr {G Kc nk : ℕ} {ks ks' : ℕ → ℕ} {w w' : ℕ → ℕ → ℕ}
    (hk : ∀ g < G, ks g = ks' g) (hw : ∀ g < G, ∀ q < nk, w g q = w' g q) :
    ∀ g < G, ∀ c < Kc, ∀ q < nk, sr2lnklR ks w g c q = sr2lnklR ks' w' g c q := by
  intro g hg c _ q hq
  unfold sr2lnklR
  rw [hk g hg, hw g hg q hq]

/-- A family's radix list is the geometry's, given agreeing `ks` and widths. -/
theorem sr2lnkretx_fam_bs {F : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {t Kc : ℕ} {ks ks' : ℕ → ℕ}
    {w : ℕ → ℕ → ℕ} (hk : ∀ g < Λ.G, ks g = ks' g) (hw : ∀ g < Λ.G, ∀ q < F.nk, F.w g q = w g q) :
    F.bs Λ t Kc ks = sr2lnklBs t Λ.G Kc F.nk (sr2lnklR ks' w) :=
  sr2lnkretx_bs_congr (sr2lnkretx_R_congr hk hw)

/-! ## 2. The tag code of `mk κ j` -/

section Math

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Y : Sr2lnkdSplit Γ) (t : ℕ)

/-- The radix list of the compact tag code. -/
abbrev sr2lnkretxBT : List ℕ := sr2lnklBs t (sr2lnklG ent) Γ.Kc 2 Y.rT
/-- The radix list of the compact family code. -/
abbrev sr2lnkretxBF : List ℕ := sr2lnklBs t (sr2lnklG ent) Γ.Kc 2 Y.rF
/-- The radix list of the individual code. -/
abbrev sr2lnkretxBI : List ℕ := sr2lnklBs t (sr2lnklG ent) Γ.Kc 2 (sr2lnktRI Y)

/-- **The tag code of `mk κ j`, flat form.** -/
theorem sr2lnkretx_tix (hZ : ∀ g, Y.hi g ≤ Γ.tg g ∧ Y.yi g ≤ Γ.ch g) (κ j : ℕ) :
    Y.tagIx t (sr2lnktMk Y t κ j) =
      sr2itEncS (sr2lnkretxBT Y t) fun i =>
        (incSplitDigit (sr2lnkretxBF Y t) κ i * (sr2lnkretxBI Y t).getD i 1 +
          incSplitDigit (sr2lnkretxBI Y t) j i) % (sr2lnkretxBT Y t).getD i 1 := by
  unfold Sr2lnkdSplit.tagIx sr2lnklEnc
  refine sr2itEncS_congr _ fun i hi => ?_
  rw [sr2lnkl_bs_len] at hi
  obtain ⟨hs, hg, hc, hq, he⟩ := sr2lnkl_ix_surj hi
  rw [sr2lnkl_bs_getD_pos _ hi, sr2lnkl_bs_getD_pos _ hi]
  by_cases hcs : i / 2 % Γ.Kc < Γ.ks (i / 2 / Γ.Kc % sr2lnklG ent)
  · beta_reduce
    rw [sr2lnkt_mk_af hZ hs hg hcs (q := i % 2) (by omega), if_pos (by omega)]
    have hRI : sr2lnktRI Y (i / 2 / Γ.Kc % sr2lnklG ent) (i / 2 % Γ.Kc) (i % 2) =
        2 ^ sr2lnktWI Y (i / 2 / Γ.Kc % sr2lnklG ent) (i % 2) := by
      unfold sr2lnktRI sr2lnklR; rw [if_pos hcs]
    rw [hRI]
    unfold sr2lnklFld
    rw [he]
  · have h1 : Y.rT (i / 2 / Γ.Kc % sr2lnklG ent) (i / 2 % Γ.Kc) (i % 2) = 1 := by
      unfold Sr2lnkdSplit.rT sr2lnklR; simp [hcs]
    rw [h1, Nat.mod_one, Nat.mod_one]

/-- **The chunk field of `mk κ j`** at a real block, flat form. -/
theorem sr2lnkretx_af (hZ : ∀ g, Y.hi g ≤ Γ.tg g ∧ Y.yi g ≤ Γ.ch g) {s g c q : ℕ} (hs : s < t)
    (hg : g < sr2lnklG ent) (hc : c < Γ.ks g) (hq : q < 2) (κ j : ℕ) :
    Γ.af t (sr2lnktMk Y t κ j) s g c q =
      incSplitDigit (sr2lnkretxBF Y t) κ (sr2lnklIx (sr2lnklG ent) Γ.Kc 2 s g c q) *
          (sr2lnkretxBI Y t).getD (sr2lnklIx (sr2lnklG ent) Γ.Kc 2 s g c q) 1 +
        incSplitDigit (sr2lnkretxBI Y t) j (sr2lnklIx (sr2lnklG ent) Γ.Kc 2 s g c q) := by
  rw [sr2lnkt_mk_af hZ hs hg hc (by omega), if_pos (by omega)]
  have hcK := lt_of_lt_of_le hc (Γ.ks_le g)
  rw [sr2lnkl_bs_getD (sr2lnktRI Y) hs hg hcK hq]
  have hRI : sr2lnktRI Y g c q = 2 ^ sr2lnktWI Y g q := by
    unfold sr2lnktRI sr2lnklR; simp [hc]
  rw [hRI]
  rfl

end Math

/-! ## 3. Digit bounds -/

theorem sr2lnkretx_getD_pos {bs : List ℕ} (h : ∀ x ∈ bs, 1 ≤ x) (i : ℕ) : 1 ≤ bs.getD i 1 := by
  rw [List.getD_eq_getElem?_getD]
  cases hc : bs[i]? with
  | none => simp
  | some y => simpa using h y (List.mem_of_getElem? hc)

theorem sr2lnkretx_getD_le : ∀ {bs : List ℕ}, (∀ x ∈ bs, 1 ≤ x) → ∀ i, bs.getD i 1 ≤ bs.prod
  | [], _, i => by simp
  | b :: bs, h, i => by
    have hb : 1 ≤ b := h b (by simp)
    have h' : ∀ x ∈ bs, 1 ≤ x := fun x hx => h x (by simp [hx])
    have hp : 1 ≤ bs.prod := List.one_le_prod_of_one_le h'
    cases i with
    | zero => simp only [List.getD_cons_zero, List.prod_cons]; nlinarith
    | succ i =>
      simp only [List.getD_cons_succ, List.prod_cons]
      have := sr2lnkretx_getD_le h' i; nlinarith

theorem sr2lnkretx_dig_lt {bs : List ℕ} (h : ∀ x ∈ bs, 1 ≤ x) (x i : ℕ) :
    incSplitDigit bs x i < bs.getD i 1 :=
  Nat.mod_lt _ (sr2lnkretx_getD_pos h i)

theorem sr2lnkretx_dig_le {bs : List ℕ} (h : ∀ x ∈ bs, 1 ≤ x) (x i : ℕ) :
    incSplitDigit bs x i ≤ bs.prod :=
  (sr2lnkretx_dig_lt h x i).le.trans (sr2lnkretx_getD_le h i)

/-- The compact tag radix is the product of the family radix and the individual radix. -/
theorem sr2lnkretx_rT_mul {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Y : Sr2lnkdSplit Γ)
    (hZ : ∀ g, Y.hi g ≤ Γ.tg g ∧ Y.yi g ≤ Γ.ch g) (g c q : ℕ) :
    Y.rT g c q = Y.rF g c q * sr2lnktRI Y g c q := by
  unfold Sr2lnkdSplit.rT Sr2lnkdSplit.rF sr2lnktRI sr2lnklR sr2lnktWI
  have := hZ g
  by_cases h1 : c < Γ.ks g
  · by_cases h2 : q = 0
    · simp only [h1, h2, ite_true]; rw [← pow_add]; congr 1; omega
    · simp only [h1, h2, ite_true, ite_false]; rw [← pow_add]; congr 1; omega
  · simp [h1]

theorem sr2lnkretx_bsT_mul {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Y : Sr2lnkdSplit Γ)
    (t : ℕ) (hZ : ∀ g, Y.hi g ≤ Γ.tg g ∧ Y.yi g ≤ Γ.ch g) {i : ℕ}
    (hi : i < t * sr2lnklG ent * Γ.Kc * 2) :
    (sr2lnkretxBT Y t).getD i 1 = (sr2lnkretxBF Y t).getD i 1 * (sr2lnkretxBI Y t).getD i 1 := by
  unfold sr2lnkretxBT sr2lnkretxBF sr2lnkretxBI
  rw [sr2lnkl_bs_getD_pos _ hi, sr2lnkl_bs_getD_pos _ hi, sr2lnkl_bs_getD_pos _ hi]
  exact sr2lnkretx_rT_mul Y hZ _ _ _

/-! ## 4. The expression -/

/-- The radix-family bundle of the tag code (`rT`, `rF`, `RI`, all `nk = 2`). -/
structure Sr2lnkretxH {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Y : Sr2lnkdSplit Γ)
    (FT FF FI : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (ks : ℕ → ℕ) (wm : ℕ) : Prop where
  G : Λ.G = sr2lnklG ent
  nT : FT.nk = 2
  nF : FF.nk = 2
  nI : FI.nk = 2
  wT : ∀ g < Λ.G, ∀ q < 2, FT.w g q = if q = 0 then Γ.tg g else Γ.ch g
  wF : ∀ g < Λ.G, ∀ q < 2, FF.w g q = if q = 0 then Γ.tg g - Y.hi g else Γ.ch g - Y.yi g
  wI : ∀ g < Λ.G, ∀ q < 2, FI.w g q = sr2lnktWI Y g q
  ks : ∀ g < Λ.G, ks g = Γ.ks g
  mT : ∀ y ∈ FT.wl, y ≤ wm
  mF : ∀ y ∈ FF.wl, y ≤ wm
  mI : ∀ y ∈ FI.wl, y ≤ wm

namespace Sr2lnkretxH

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} {Y : Sr2lnkdSplit Γ}
  {FT FF FI : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {ks : ℕ → ℕ} {wm : ℕ}

theorem bsT (H : Sr2lnkretxH Y FT FF FI Λ ks wm) (t : ℕ) :
    FT.bs Λ t Γ.Kc ks = sr2lnkretxBT Y t := by
  rw [sr2lnkretx_fam_bs (w := fun g q => if q = 0 then Γ.tg g else Γ.ch g) H.ks
    (fun g hg q hq => H.wT g hg q (by rw [← H.nT]; exact hq)), H.G, H.nT]
  rfl

theorem bsF (H : Sr2lnkretxH Y FT FF FI Λ ks wm) (t : ℕ) :
    FF.bs Λ t Γ.Kc ks = sr2lnkretxBF Y t := by
  rw [sr2lnkretx_fam_bs (w := fun g q => if q = 0 then Γ.tg g - Y.hi g else Γ.ch g - Y.yi g)
    H.ks (fun g hg q hq => H.wF g hg q (by rw [← H.nF]; exact hq)), H.G, H.nF]
  rfl

theorem bsI (H : Sr2lnkretxH Y FT FF FI Λ ks wm) (t : ℕ) :
    FI.bs Λ t Γ.Kc ks = sr2lnkretxBI Y t := by
  rw [sr2lnkretx_fam_bs (w := sr2lnktWI Y) H.ks
    (fun g hg q hq => H.wI g hg q (by rw [← H.nI]; exact hq)), H.G, H.nI]
  rfl

end Sr2lnkretxH

/-- **The chunk-field value** `dig_rF(κ, i) · R_RI(i) + dig_RI(j, i)` at the flat index at level
`ℓ` (environment length `ℓ + 1`; `κ`, `j` at levels `lκ`, `lj`). -/
def sr2lnkretxV (FF FI : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (ℓ lκ lj : ℕ) : Sr2lnkrexE :=
  add (mul (sr2lnkrexrDigL FF Λ (ℓ + 1) (v lκ) (v ℓ)) (sr2lnkrexrR FI Λ (ℓ + 1) (v ℓ)))
    (sr2lnkrexrDigL FI Λ (ℓ + 1) (v lj) (v ℓ))

/-- **The expression of `Tix κ j`** (`κ`, `j` at levels `lκ`, `lj`, environment length `ℓ`). -/
def sr2lnkretxE (FT FF FI : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (ℓ lκ lj : ℕ) : Sr2lnkrexE :=
  sr2lnkrexeEnc FT Λ ℓ (sr2lnkretxV FF FI Λ ℓ lκ lj)

/-- The word bound of the tag code (`X` bounds `κ` and `j`). -/
def sr2lnkretxM (n Kc G t lT lF lI wm PT PF PI X : ℕ) : ℕ :=
  sr2lnkrexrB n Kc G 2 (lT + lF + lI) wm + n + t * G * Kc + t * G + t + PT + (PF + 1) * (PI + 1) +
    X + 4

/-- The per-field time of the tag code. -/
def sr2lnkretxTv (n lF lI wm PF PI X : ℕ) : ℕ :=
  30 + sr2lnkrexeTDL X PF n lF wm + 15 + sr2lnkrexrTR n lI wm + 30 + sr2lnkrexeTDL X PI n lI wm +
    40

/-- The time of the tag code. -/
def sr2lnkretxT (n lT lF lI wm PF PI X : ℕ) : ℕ :=
  sr2lnkren0TE n lT wm (sr2lnkretxTv n lF lI wm PF PI X)

namespace Sr2lnkrexG

set_option maxHeartbeats 4000000 in
/-- **The chunk-field value** at a flat index. -/
theorem fv {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} {Y : Sr2lnkdSplit Γ}
    {FT FF FI : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {ks : ℕ → ℕ} {wm : ℕ}
    (HF : Sr2lnkretxH Y FT FF FI Λ ks wm) {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}
    {P t : ℕ} (H : Sr2lnkrexrH Λ W S PB D ν env P t Γ.Kc ks) {ℓ lκ lj : ℕ}
    (hℓ : env.length = ℓ + 1) {κ j X i : ℕ} (hκ : lκ < ℓ + 1) (hj : lj < ℓ + 1)
    (vκ : env.getD lκ 0 = κ) (vj : env.getD lj 0 = j) (vi : env.getD ℓ 0 = i)
    (hi : i < t * Λ.G * Γ.Kc * 2) (hκX : κ ≤ X) (hjX : j ≤ X)
    (hW : ((16 * sr2lnkretxM (t * Λ.G * Γ.Kc * 2) Γ.Kc Λ.G t FT.wl.length FF.wl.length
      FI.wl.length wm (sr2lnkretxBT Y t).prod (sr2lnkretxBF Y t).prod (sr2lnkretxBI Y t).prod X :
        ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkretxV FF FI Λ ℓ lκ lj) env
      (incSplitDigit (sr2lnkretxBF Y t) κ i * (sr2lnkretxBI Y t).getD i 1 +
        incSplitDigit (sr2lnkretxBI Y t) j i)
      (sr2lnkretxTv (t * Λ.G * Γ.Kc * 2) FF.wl.length FI.wl.length wm (sr2lnkretxBF Y t).prod
        (sr2lnkretxBI Y t).prod X) := by
  have eF := HF.bsF t
  have eI := HF.bsI t
  obtain ⟨nkF, wlF⟩ := FF
  obtain ⟨nkI, wlI⟩ := FI
  obtain rfl : nkF = 2 := HF.nF
  obtain rfl : nkI = 2 := HF.nI
  dsimp only at hW eF eI ⊢
  set n := t * Λ.G * Γ.Kc * 2 with hn
  set PT := (sr2lnkretxBT Y t).prod
  set PF := (sr2lnkretxBF Y t).prod
  set PI := (sr2lnkretxBI Y t).prod
  have hWn : ∀ a : ℕ, a ≤ 16 * sr2lnkretxM n Γ.Kc Λ.G t FT.wl.length wlF.length
      wlI.length wm PT PF PI X → (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) hW
  have hp1 : 1 ≤ 2 ^ wm := Nat.one_le_two_pow
  have oneF := sr2lnkrexe_bs_one (F := ⟨2, wlF⟩) (Λ := Λ) t Γ.Kc ks
  have oneI := sr2lnkrexe_bs_one (F := ⟨2, wlI⟩) (Λ := Λ) t Γ.Kc ks
  rw [eF] at oneF
  rw [eI] at oneI
  have hM : ∀ a b, a ≤ PF → b ≤ PI → a * b + PI ≤ (PF + 1) * (PI + 1) := fun a b ha hb => by
    have := Nat.mul_le_mul ha hb; nlinarith
  have hMx : sr2lnkrexrB n Γ.Kc Λ.G 2 (FT.wl.length + wlF.length + wlI.length) wm + n +
      t * Λ.G * Γ.Kc + t * Λ.G + t + PT + (PF + 1) * (PI + 1) + X + 4 =
      sr2lnkretxM n Γ.Kc Λ.G t FT.wl.length wlF.length wlI.length wm PT PF PI X := rfl
  have hPF : PF ≤ (PF + 1) * (PI + 1) := by nlinarith
  have hPI : PI ≤ (PF + 1) * (PI + 1) := by nlinarith
  have gκ : Sr2lnkrexG W S PB D ν (.v lκ) env κ 15 :=
    vat (by omega) vκ (hWn κ (by
      rw [← hMx]; omega))
  have gj : Sr2lnkrexG W S PB D ν (.v lj) env j 15 :=
    vat (by omega) vj (hWn j (by
      rw [← hMx]; omega))
  have gi : ∀ x, Sr2lnkrexG W S PB D ν (.v ℓ) (env ++ [x]) i 15 := fun x =>
    vat (by simp; omega) (by rw [sr2lnkrexm_getD_left _ (by omega), vi])
      (hWn i (by rw [← hMx]; omega))
  have gi0 : Sr2lnkrexG W S PB D ν (.v ℓ) env i 15 :=
    vat (by omega) vi (hWn i (by rw [← hMx]; omega))
  have dF := rDigL (F := ⟨2, wlF⟩) (X := X) H hℓ gκ (gi κ) hκX hi HF.mF (hWn _ (by
    dsimp only; rw [eF]; unfold sr2lnkretxM sr2lnkrexrB; omega))
  have dI := rDigL (F := ⟨2, wlI⟩) (X := X) H hℓ gj (gi j) hjX hi HF.mI (hWn _ (by
    dsimp only; rw [eI]; unfold sr2lnkretxM sr2lnkrexrB; omega))
  have rI := rR (F := ⟨2, wlI⟩) H hℓ gi0 hi HF.mI (hWn _ (by
    dsimp only; unfold sr2lnkretxM sr2lnkrexrB; omega))
  dsimp only at dF dI rI
  rw [eF] at dF
  rw [eI] at dI rI
  have hdF := sr2lnkretx_dig_le oneF κ i
  have hdI := sr2lnkretx_dig_le oneI j i
  have hrI := sr2lnkretx_getD_le oneI i
  have hm := hM _ _ hdF hrI
  have m1 := mul dF rI (hWn _ (by rw [← hMx]; omega))
  have a1 := add m1 dI (hWn _ (by rw [← hMx]; omega))
  have e1 : sr2lnkrexeTDL X (sr2lnkretxBF Y t).prod (t * Λ.G * Γ.Kc * 2) wlF.length wm =
      sr2lnkrexeTDL X PF n wlF.length wm := rfl
  have e2 : sr2lnkrexeTDL X (sr2lnkretxBI Y t).prod (t * Λ.G * Γ.Kc * 2) wlI.length wm =
      sr2lnkrexeTDL X PI n wlI.length wm := rfl
  have e3 : sr2lnkrexrTR (t * Λ.G * Γ.Kc * 2) wlI.length wm = sr2lnkrexrTR n wlI.length wm := rfl
  exact a1.mono (by unfold sr2lnkretxTv; omega)

set_option maxHeartbeats 4000000 in
/-- **The tag code `Tix κ j`.** -/
theorem tix {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} {Y : Sr2lnkdSplit Γ}
    (hZ : ∀ g, Y.hi g ≤ Γ.tg g ∧ Y.yi g ≤ Γ.ch g)
    {FT FF FI : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {ks : ℕ → ℕ} {wm : ℕ}
    (HF : Sr2lnkretxH Y FT FF FI Λ ks wm) {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}
    {P t : ℕ} (H : Sr2lnkrexrH Λ W S PB D ν env P t Γ.Kc ks) {ℓ lκ lj : ℕ}
    (hℓ : env.length = ℓ) {κ j X : ℕ} (hκ : lκ < ℓ) (hj : lj < ℓ) (vκ : env.getD lκ 0 = κ)
    (vj : env.getD lj 0 = j) (hκX : κ ≤ X) (hjX : j ≤ X)
    (hW : ((16 * sr2lnkretxM (t * Λ.G * Γ.Kc * 2) Γ.Kc Λ.G t FT.wl.length FF.wl.length
      FI.wl.length wm (sr2lnkretxBT Y t).prod (sr2lnkretxBF Y t).prod (sr2lnkretxBI Y t).prod X :
        ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkretxE FT FF FI Λ ℓ lκ lj) env
      (Y.tagIx t (sr2lnktMk Y t κ j))
      (sr2lnkretxT (t * Λ.G * Γ.Kc * 2) FT.wl.length FF.wl.length FI.wl.length wm
        (sr2lnkretxBF Y t).prod (sr2lnkretxBI Y t).prod X) := by
  subst hℓ
  have eT := HF.bsT t
  have eF := HF.bsF t
  have eI := HF.bsI t
  obtain ⟨nkT, wlT⟩ := FT
  obtain ⟨nkF, wlF⟩ := FF
  obtain ⟨nkI, wlI⟩ := FI
  obtain rfl : nkT = 2 := HF.nT
  obtain rfl : nkF = 2 := HF.nF
  obtain rfl : nkI = 2 := HF.nI
  dsimp only at hW eT eF eI ⊢
  set n := t * Λ.G * Γ.Kc * 2 with hn
  set PT := (sr2lnkretxBT Y t).prod
  set PF := (sr2lnkretxBF Y t).prod
  set PI := (sr2lnkretxBI Y t).prod
  have hWn : ∀ a : ℕ, a ≤ 16 * sr2lnkretxM n Γ.Kc Λ.G t wlT.length wlF.length
      wlI.length wm PT PF PI X → (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) hW
  have hp1 : 1 ≤ 2 ^ wm := Nat.one_le_two_pow
  have oneF := sr2lnkrexe_bs_one (F := ⟨2, wlF⟩) (Λ := Λ) t Γ.Kc ks
  have oneI := sr2lnkrexe_bs_one (F := ⟨2, wlI⟩) (Λ := Λ) t Γ.Kc ks
  rw [eF] at oneF
  rw [eI] at oneI
  have hM : ∀ a b, a ≤ PF → b ≤ PI → a * b + PI ≤ (PF + 1) * (PI + 1) := fun a b ha hb => by
    have := Nat.mul_le_mul ha hb; nlinarith
  have hBm : sr2lnkrexrB n Γ.Kc Λ.G 2 wlF.length wm + sr2lnkrexrB n Γ.Kc Λ.G 2 wlI.length wm +
      sr2lnkrexrB n Γ.Kc Λ.G 2 wlT.length wm ≤
      3 * sr2lnkrexrB n Γ.Kc Λ.G 2 (wlT.length + wlF.length + wlI.length) wm := by
    unfold sr2lnkrexrB; omega
  have hB1 : ∀ l, l ≤ wlT.length + wlF.length + wlI.length →
      sr2lnkrexrB n Γ.Kc Λ.G 2 l wm ≤
        sr2lnkrexrB n Γ.Kc Λ.G 2 (wlT.length + wlF.length + wlI.length) wm := fun l hl => by
    unfold sr2lnkrexrB; omega
  have hMx : sr2lnkrexrB n Γ.Kc Λ.G 2 (wlT.length + wlF.length + wlI.length) wm + n +
      t * Λ.G * Γ.Kc + t * Λ.G + t + PT + (PF + 1) * (PI + 1) + X + 4 =
      sr2lnkretxM n Γ.Kc Λ.G t wlT.length wlF.length wlI.length wm PT PF PI X := rfl
  have hPF : PF ≤ (PF + 1) * (PI + 1) := by nlinarith
  have hPI : PI ≤ (PF + 1) * (PI + 1) := by nlinarith
  have hv : ∀ i < t * Λ.G * Γ.Kc * ({ nk := 2, wl := wlT } : Sr2lnkrexrF).nk,
      Sr2lnkrexG W S PB D ν (sr2lnkretxV ⟨2, wlF⟩ ⟨2, wlI⟩ Λ env.length lκ lj) (env ++ [i])
      (incSplitDigit (sr2lnkretxBF Y t) κ i * (sr2lnkretxBI Y t).getD i 1 +
        incSplitDigit (sr2lnkretxBI Y t) j i)
      (sr2lnkretxTv n wlF.length wlI.length wm PF PI X) := fun i hi =>
    fv HF (H.app [i]) (by simp) (by omega) (by omega)
      (by rw [sr2lnkrexm_getD_left _ hκ, vκ]) (by rw [sr2lnkrexm_getD_left _ hj, vj])
      (sr2lnkrexr_getD_last _ _ _ rfl) hi hκX hjX hW
  have hvV : ∀ i < t * Λ.G * Γ.Kc * 2,
      incSplitDigit (sr2lnkretxBF Y t) κ i * (sr2lnkretxBI Y t).getD i 1 +
        incSplitDigit (sr2lnkretxBI Y t) j i ≤ PF * PI + PI := fun i _ => by
    have h1 : incSplitDigit (sr2lnkretxBF Y t) κ i * (sr2lnkretxBI Y t).getD i 1 ≤ PF * PI :=
      Nat.mul_le_mul (sr2lnkretx_dig_le oneF κ i) (sr2lnkretx_getD_le oneI i)
    have h2 : incSplitDigit (sr2lnkretxBI Y t) j i ≤ PI := sr2lnkretx_dig_le oneI j i
    omega
  have hV : (sr2lnkretxBF Y t).prod * (sr2lnkretxBI Y t).prod + (sr2lnkretxBI Y t).prod ≤
      (PF + 1) * (PI + 1) := hM _ _ le_rfl le_rfl
  have key : sr2lnkrexrB n Γ.Kc Λ.G 2 wlT.length wm + n + t * Λ.G * Γ.Kc + t * Λ.G + t + PT +
      (PF * PI + PI) ≤ 16 * sr2lnkretxM n Γ.Kc Λ.G t wlT.length wlF.length wlI.length wm PT PF
        PI X := by
    have := hM PF PI le_rfl le_rfl
    unfold sr2lnkretxM sr2lnkrexrB; omega
  have hlt : ∀ i < t * Λ.G * Γ.Kc * 2,
      incSplitDigit (sr2lnkretxBF Y t) κ i * (sr2lnkretxBI Y t).getD i 1 +
        incSplitDigit (sr2lnkretxBI Y t) j i < (sr2lnkretxBT Y t).getD i 1 := fun i hi => by
    have hi' : i < t * sr2lnklG ent * Γ.Kc * 2 := by rw [← HF.G]; exact hi
    rw [sr2lnkretx_bsT_mul Y t hZ hi']
    have d1 := sr2lnkretx_dig_lt oneF κ i
    have d2 := sr2lnkretx_dig_lt oneI j i
    have d3 : (incSplitDigit (sr2lnkretxBF Y t) κ i + 1) * (sr2lnkretxBI Y t).getD i 1 ≤
        (sr2lnkretxBF Y t).getD i 1 * (sr2lnkretxBI Y t).getD i 1 :=
      Nat.mul_le_mul_right _ d1
    nlinarith
  have hE := rEnc0 (F := ⟨2, wlT⟩) (Λ := Λ) H rfl hv hvV (by dsimp only; rw [eT]; exact hlt)
    HF.mT (hWn _ (by
    dsimp only; rw [eT]; exact key))
  dsimp only at hE
  rw [eT] at hE
  rw [sr2lnkretx_tix Y t hZ κ j]
  exact hE

/-- **The chunk field `Af κ j β`** at an index expression `ie` (value `i`). -/
theorem af {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} {Y : Sr2lnkdSplit Γ}
    {FT FF FI : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {ks : ℕ → ℕ} {wm : ℕ}
    (HF : Sr2lnkretxH Y FT FF FI Λ ks wm) {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}
    {P t : ℕ} (H : Sr2lnkrexrH Λ W S PB D ν env P t Γ.Kc ks) {ℓ lκ lj : ℕ}
    (hℓ : env.length = ℓ) {κ j X i ti : ℕ} {ie : Sr2lnkrexE}
    (hie : Sr2lnkrexG W S PB D ν ie env i ti) (hκ : lκ < ℓ) (hj : lj < ℓ)
    (vκ : env.getD lκ 0 = κ) (vj : env.getD lj 0 = j)
    (hi : i < t * Λ.G * Γ.Kc * 2) (hκX : κ ≤ X) (hjX : j ≤ X)
    (hW : ((16 * sr2lnkretxM (t * Λ.G * Γ.Kc * 2) Γ.Kc Λ.G t FT.wl.length FF.wl.length
      FI.wl.length wm (sr2lnkretxBT Y t).prod (sr2lnkretxBF Y t).prod (sr2lnkretxBI Y t).prod X :
        ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (.lett ie (sr2lnkretxV FF FI Λ ℓ lκ lj)) env
      (incSplitDigit (sr2lnkretxBF Y t) κ i * (sr2lnkretxBI Y t).getD i 1 +
        incSplitDigit (sr2lnkretxBI Y t) j i)
      (ti + sr2lnkretxTv (t * Λ.G * Γ.Kc * 2) FF.wl.length FI.wl.length wm
        (sr2lnkretxBF Y t).prod (sr2lnkretxBI Y t).prod X + 15) := by
  subst hℓ
  exact lett hie (fv HF (H.app [i]) (by simp) (by omega) (by omega)
    (by rw [sr2lnkrexm_getD_left _ hκ, vκ]) (by rw [sr2lnkrexm_getD_left _ hj, vj])
    (sr2lnkrexr_getD_last _ _ _ rfl) hi hκX hjX hW)

end Sr2lnkrexG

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
# Nested kind RAM, edge writer: block fields as expressions (`ModSr2LayNestedKindRamEdDw`)

Prefix `sr2lnkrtEdDw`.
* `sr2lnkrtEdDwIx Λ nk ls lg lc q`: the flat index `sr2lnklIx G Kc nk s g c q`
  (**`Sr2lnkrexG.sr2lnkrtEdDw_ix`**);
* `sr2lnkrtEdDwFd F Λ ℓ lx ls lg lc q`: the field `q` of block `(s, g, c)` of the word `x`,
  `incSplitDigit (F.bs …) x (sr2lnklIx …)` (**`Sr2lnkrexG.sr2lnkrtEdDw_fd`**); with
  `F.bs = sr2lnklBs t G Kc nk r` this is `sr2lnklFld … r x s g c q`, i.e. `Γ.vf` / `Γ.af`
  by definition;
* `sr2lnkrtEdDwCw FV FA WT Λ ℓ lv la ls lg lc q`: the content word
  `field_q(v) + 2 ^ WT[g] · field_{q+2}(a)` (`q = 0`: `nktCF`, `q = 1`: `nktCO`)
  (**`Sr2lnkrexG.sr2lnkrtEdDw_cw`**).
-/

namespace APSPResearch.Modular.SharedRows

open Sr2lnkrexE

/-- The flat index `((s·G + g)·Kc + c)·nk + q` (levels `ls, lg, lc`; `Kc` at `Λ.lK`). -/
def sr2lnkrtEdDwIx (Λ : Sr2lnkrexrL) (nk ls lg lc q : ℕ) : Sr2lnkrexE :=
  add (mul (add (mul (add (mul (v ls) (c Λ.G)) (v lg)) (v Λ.lK)) (v lc)) (c nk)) (c q)

/-- Field `q` of block `(s, g, c)` of the word at level `lx` (environment length `ℓ`). -/
def sr2lnkrtEdDwFd (F : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (ℓ lx ls lg lc q : ℕ) : Sr2lnkrexE :=
  sr2lnkrexrDigL F Λ ℓ (v lx) (sr2lnkrtEdDwIx Λ F.nk ls lg lc q)

/-- The content word `field_q(v) + 2 ^ WT[g] · field_{q+2}(a)`. -/
def sr2lnkrtEdDwCw (FV FA : Sr2lnkrexrF) (WT : List ℕ) (Λ : Sr2lnkrexrL)
    (ℓ lv la ls lg lc q : ℕ) : Sr2lnkrexE :=
  add (sr2lnkrtEdDwFd FV Λ ℓ lv ls lg lc q)
    (mul (pow2 (tab WT (v lg))) (sr2lnkrtEdDwFd FA Λ ℓ la ls lg lc (q + 2)))

/-- The word bound of a field (`n` the flat length). -/
def sr2lnkrtEdDwB (n Kc G nk len wm t Pr X : ℕ) : ℕ :=
  16 * (sr2lnkrexrB n Kc G nk len wm + n + t * G * Kc + t * G + t + Pr + X + 4)

/-- The time of a field. -/
def sr2lnkrtEdDwFdT (X Pr n len wm : ℕ) : ℕ := 15 + 210 + sr2lnkrexeTDL X Pr n len wm

theorem sr2lnkrtEdDw_B_ge (n Kc G nk len wm t Pr X : ℕ) :
    n + Kc + G + nk ≤ sr2lnkrtEdDwB n Kc G nk len wm t Pr X := by
  unfold sr2lnkrtEdDwB sr2lnkrexrB; generalize 2 ^ wm = p; omega

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

theorem sr2lnkrtEdDw_ix {Λ : Sr2lnkrexrL} {env : List ℕ} {nk ls lg lc q s g cc Kc t M : ℕ}
    (vs : ls < env.length ∧ env.getD ls 0 = s) (vg : lg < env.length ∧ env.getD lg 0 = g)
    (vc : lc < env.length ∧ env.getD lc 0 = cc) (vK : Λ.lK < env.length ∧ env.getD Λ.lK 0 = Kc)
    (hs : s < t) (hg : g < Λ.G) (hc : cc < Kc) (hq : q < nk)
    (hM : t * Λ.G * Kc * nk + Kc + Λ.G + nk ≤ M) (hMW : (M : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtEdDwIx Λ nk ls lg lc q) env
      (sr2lnklIx Λ.G Kc nk s g cc q) 210 := by
  have hWn : ∀ a : ℕ, a ≤ M → (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) hMW
  have hlt := sr2lnkl_ix_lt hs hg hc hq
  unfold sr2lnklIx at hlt ⊢
  have e1 : s * Λ.G + g < t * Λ.G := by nlinarith
  have e2 : (s * Λ.G + g) * Kc + cc < t * Λ.G * Kc := by nlinarith
  have e3 : ((s * Λ.G + g) * Kc + cc) * nk + q < t * Λ.G * Kc * nk := hlt
  have e4 : ((s * Λ.G + g) * Kc + cc) * nk ≤ ((s * Λ.G + g) * Kc + cc) * nk + q := by omega
  have e5 : t * Λ.G ≤ t * Λ.G * Kc * nk := by
    have : 1 ≤ Kc * nk := Nat.mul_pos (by omega) (by omega)
    calc t * Λ.G = t * Λ.G * 1 := by ring
      _ ≤ t * Λ.G * (Kc * nk) := Nat.mul_le_mul_left _ this
      _ = _ := by ring
  have e6 : t * Λ.G * Kc ≤ t * Λ.G * Kc * nk := Nat.le_mul_of_pos_right _ (by omega)
  have V : ∀ {k y : ℕ}, k < env.length ∧ env.getD k 0 = y → y ≤ M →
      Sr2lnkrexG W S PB D ν (.v k) env y 15 := fun h hy => vat h.1 h.2 (hWn _ hy)
  have C : ∀ {n : ℕ}, n ≤ M → Sr2lnkrexG W S PB D ν (.c n) env n 10 := fun hn => c (hWn _ hn)
  have a1 := mul (V vs (by nlinarith)) (C (n := Λ.G) (by omega)) (hWn _ (by nlinarith))
  have a2 := add a1 (V vg (by omega)) (hWn _ (by omega))
  have a3 := mul a2 (V vK (by omega)) (hWn _ (by omega))
  have a4 := add a3 (V vc (by omega)) (hWn _ (by omega))
  have a5 := mul a4 (C (n := nk) (by omega)) (hWn _ (by omega))
  exact add a5 (C (n := q) (by omega)) (hWn _ (by omega))

set_option maxHeartbeats 4000000 in
/-- **A block field** of the word at level `lx`. -/
theorem sr2lnkrtEdDw_fd {F : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {env : List ℕ} {P t Kc : ℕ}
    {ks : ℕ → ℕ} (H : Sr2lnkrexrH Λ W S PB D ν env P t Kc ks) {ℓ lx ls lg lc q x s g cc X wm : ℕ}
    (hℓ : env.length = ℓ) (vx : lx < ℓ ∧ env.getD lx 0 = x) (vs : ls < ℓ ∧ env.getD ls 0 = s)
    (vg : lg < ℓ ∧ env.getD lg 0 = g) (vc : lc < ℓ ∧ env.getD lc 0 = cc)
    (hs : s < t) (hg : g < Λ.G) (hc : cc < Kc) (hq : q < F.nk) (hxX : x ≤ X)
    (hwl : ∀ y ∈ F.wl, y ≤ wm)
    (hW : ((sr2lnkrtEdDwB (t * Λ.G * Kc * F.nk) Kc Λ.G F.nk F.wl.length wm t
      (F.bs Λ t Kc ks).prod X : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtEdDwFd F Λ ℓ lx ls lg lc q) env
      (incSplitDigit (F.bs Λ t Kc ks) x (sr2lnklIx Λ.G Kc F.nk s g cc q))
      (sr2lnkrtEdDwFdT X (F.bs Λ t Kc ks).prod (t * Λ.G * Kc * F.nk) F.wl.length wm) := by
  subst hℓ
  have hWn : ∀ a : ℕ, a ≤ sr2lnkrtEdDwB (t * Λ.G * Kc * F.nk) Kc Λ.G F.nk F.wl.length wm t
      (F.bs Λ t Kc ks).prod X → (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) hW
  have gx := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) vx.1 vx.2
    (hWn x (by unfold sr2lnkrtEdDwB; omega))
  have gl : ∀ {k y : ℕ}, k < env.length ∧ env.getD k 0 = y →
      k < (env ++ [x]).length ∧ (env ++ [x]).getD k 0 = y := fun h =>
    ⟨by simp; omega, by rw [sr2lnkrexm_getD_left _ h.1, h.2]⟩
  have gi := sr2lnkrtEdDw_ix (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (Λ := Λ)
    (env := env ++ [x]) (nk := F.nk) (q := q) (t := t)
    (M := sr2lnkrtEdDwB (t * Λ.G * Kc * F.nk) Kc Λ.G F.nk F.wl.length wm t
      (F.bs Λ t Kc ks).prod X) (gl vs) (gl vg) (gl vc) (gl ⟨H.lK, H.vK⟩) hs hg hc hq
    (sr2lnkrtEdDw_B_ge _ _ _ _ _ _ _ _ _) hW
  have hd := rDigL (F := F) (X := X) H rfl gx gi hxX (sr2lnkl_ix_lt hs hg hc hq) hwl hW
  exact hd.mono (by unfold sr2lnkrtEdDwFdT; omega)

theorem sr2lnkrtEdDw_getD_le {l : List ℕ} {m : ℕ} (h : ∀ y ∈ l, y ≤ m) (k : ℕ) :
    l.getD k 0 ≤ m := by
  by_cases hk : k < l.length
  · rw [List.getD_eq_getElem _ _ hk]; exact h _ (List.getElem_mem hk)
  · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _

set_option maxHeartbeats 4000000 in
/-- **A content word** `field_q(v) + 2 ^ WT[g] · field_{q+2}(a)`. -/
theorem sr2lnkrtEdDw_cw {FV FA : Sr2lnkrexrF} {WT : List ℕ} {Λ : Sr2lnkrexrL} {env : List ℕ}
    {P t Kc : ℕ} {ks : ℕ → ℕ} (H : Sr2lnkrexrH Λ W S PB D ν env P t Kc ks)
    {ℓ lv la ls lg lc q vv a s g cc X wm : ℕ}
    (hℓ : env.length = ℓ) (vv' : lv < ℓ ∧ env.getD lv 0 = vv) (va : la < ℓ ∧ env.getD la 0 = a)
    (vs : ls < ℓ ∧ env.getD ls 0 = s) (vg : lg < ℓ ∧ env.getD lg 0 = g)
    (vc : lc < ℓ ∧ env.getD lc 0 = cc) (hs : s < t) (hg : g < Λ.G) (hc : cc < Kc)
    (hqV : q < FV.nk) (hqA : q + 2 < FA.nk) (hvX : vv ≤ X) (haX : a ≤ X)
    (hwV : ∀ y ∈ FV.wl, y ≤ wm) (hwA : ∀ y ∈ FA.wl, y ≤ wm) (hwT : ∀ y ∈ WT, y ≤ wm)
    (hWV : ((sr2lnkrtEdDwB (t * Λ.G * Kc * FV.nk) Kc Λ.G FV.nk FV.wl.length wm t
      (FV.bs Λ t Kc ks).prod X : ℕ) : ℤ) ≤ W)
    (hWA : ((sr2lnkrtEdDwB (t * Λ.G * Kc * FA.nk) Kc Λ.G FA.nk FA.wl.length wm t
      (FA.bs Λ t Kc ks).prod X : ℕ) : ℤ) ≤ W)
    (hWc : (((FV.bs Λ t Kc ks).prod + 2 ^ wm * (FA.bs Λ t Kc ks).prod + 2 ^ wm + wm +
      WT.length + Λ.G + 2 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtEdDwCw FV FA WT Λ ℓ lv la ls lg lc q) env
      (incSplitDigit (FV.bs Λ t Kc ks) vv (sr2lnklIx Λ.G Kc FV.nk s g cc q) +
        2 ^ WT.getD g 0 * incSplitDigit (FA.bs Λ t Kc ks) a (sr2lnklIx Λ.G Kc FA.nk s g cc (q + 2)))
      (sr2lnkrtEdDwFdT X (FV.bs Λ t Kc ks).prod (t * Λ.G * Kc * FV.nk) FV.wl.length wm +
        sr2lnkrtEdDwFdT X (FA.bs Λ t Kc ks).prod (t * Λ.G * Kc * FA.nk) FA.wl.length wm +
        15 * WT.length + 30 * wm + 160) := by
  have hWn : ∀ y : ℕ, y ≤ (FV.bs Λ t Kc ks).prod + 2 ^ wm * (FA.bs Λ t Kc ks).prod + 2 ^ wm +
      wm + WT.length + Λ.G + 2 → (y : ℤ) ≤ W := fun y hy => le_trans (by exact_mod_cast hy) hWc
  have oneV := sr2lnkrexe_bs_one (F := FV) (Λ := Λ) t Kc ks
  have oneA := sr2lnkrexe_bs_one (F := FA) (Λ := Λ) t Kc ks
  have dV := sr2lnkrtEdDw_fd H hℓ vv' vs vg vc hs hg hc hqV hvX hwV hWV
  have dA := sr2lnkrtEdDw_fd H hℓ va vs vg vc hs hg hc hqA haX hwA hWA
  have hdV := sr2lnkretx_dig_le oneV vv (sr2lnklIx Λ.G Kc FV.nk s g cc q)
  have hdA := sr2lnkretx_dig_le oneA a (sr2lnklIx Λ.G Kc FA.nk s g cc (q + 2))
  have hew : WT.getD g 0 ≤ wm := sr2lnkrtEdDw_getD_le hwT g
  have h2e : 2 ^ WT.getD g 0 ≤ 2 ^ wm := Nat.pow_le_pow_right (by norm_num) hew
  have hwlt : wm < 2 ^ wm := Nat.lt_two_pow_self
  have gg := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (hℓ ▸ vg.1) vg.2
    (hWn g (by omega))
  have gt := tab (l := WT) gg (fun y hy => hWn y (by have := hwT y hy; omega)) (hWn _ (by omega))
  have gp := pow2 gt (hWn _ (by omega))
  have hm : 2 ^ WT.getD g 0 * incSplitDigit (FA.bs Λ t Kc ks) a
      (sr2lnklIx Λ.G Kc FA.nk s g cc (q + 2)) ≤ 2 ^ wm * (FA.bs Λ t Kc ks).prod :=
    Nat.mul_le_mul h2e hdA
  have gm := mul gp dA (hWn _ (by omega))
  have ga := add dV gm (hWn _ (by omega))
  exact ga.mono (by omega)

end Sr2lnkrexG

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
# Nested kind RAM, edge writer: the receiver decode per block (`ModSr2LayNestedKindRamEdXD`)

Prefix `sr2lnkrtEdX`.

At block `β` of group `g`, receiver tag index `x` with family index `κ` (levels), the staged
donor words `w_k = ν (DW + 3β + k)` and the frame digits `ν (FR + i)`:
* `sr2lnkrtEdXDF`: `DecF = TE(6g+2, dι, TE(6g+3, dφ, w₀))` with `dι = ν (FR + (β nT + x))`,
  `dφ = ν (FR + (nB nT + (β nF + κ)))` (**`Sr2lnkrexG.sr2lnkrtEdX_dF`**);
* `sr2lnkrtEdXDO`: `DecO = TE(6g+5, digit_{2β+1}(x), w₁)`, the digit in a radix family `FT`
  (the tag radices `rT`) (**`Sr2lnkrexG.sr2lnkrtEdX_dO`**).
The values are pure; ModSr2LayNestedKindRamEdXDb bridges them to `nktDecF` / `nktDecO`.
-/

namespace APSPResearch.Modular.SharedRows

open Sr2lnkrexE

/-- `DecF` of block `β` (levels: `FR, DW, nT, nF, nB, x, κ, β, g`; environment length `ℓ`). -/
def sr2lnkrtEdXDF (Tab Meta : List ℕ) (ℓ lFR lDW lnT lnF lnB lx lκ lβ lg : ℕ) : Sr2lnkrexE :=
  lett (add (mul (c 6) (v lg)) (c 3))
  (lett (ld (add (v lFR) (add (mul (v lnB) (v lnT)) (add (mul (v lβ) (v lnF)) (v lκ)))))
  (lett (ld (add (v lDW) (mul (c 3) (v lβ))))
  (lett (sr2lnkrtEdXTE Tab Meta (ℓ + 3) ℓ (ℓ + 1) (ℓ + 2))
  (lett (add (mul (c 6) (v lg)) (c 2))
  (lett (ld (add (v lFR) (add (mul (v lβ) (v lnT)) (v lx))))
  (sr2lnkrtEdXTE Tab Meta (ℓ + 6) (ℓ + 4) (ℓ + 5) (ℓ + 3)))))))

/-- `DecO` of block `β` (levels: `DW, x, β, g`; tag radix family `FT`, layout `Λ`). -/
def sr2lnkrtEdXDO (Tab Meta : List ℕ) (FT : Sr2lnkrexrF) (Λ : Sr2lnkrexrL)
    (ℓ lDW lx lβ lg : ℕ) : Sr2lnkrexE :=
  lett (add (mul (c 6) (v lg)) (c 5))
  (lett (sr2lnkrexrDigL FT Λ (ℓ + 1) (v lx) (add (mul (c 2) (v lβ)) (c 1)))
  (lett (ld (add (add (v lDW) (mul (c 3) (v lβ))) (c 1)))
  (sr2lnkrtEdXTE Tab Meta (ℓ + 3) ℓ (ℓ + 1) (ℓ + 2))))

/-- The time of `DecF`. -/
def sr2lnkrtEdXDFT (TT : ℕ) : ℕ := 2 * TT + 2000

/-- The time of `DecO` (`TD` the digit time). -/
def sr2lnkrtEdXDOT (TT TD : ℕ) : ℕ := TT + TD + 1000

theorem sr2lnkrtEdX_gl {env : List ℕ} (xs : List ℕ) {k y : ℕ} (hk : k < env.length)
    (hv : env.getD k 0 = y) : k < (env ++ xs).length ∧ (env ++ xs).getD k 0 = y :=
  ⟨by simp; omega, by rw [sr2lnkrexm_getD_left _ hk, hv]⟩

theorem sr2lnkrtEdX_glast (env : List ℕ) (y : ℕ) :
    env.length < (env ++ [y]).length ∧ (env ++ [y]).getD env.length 0 = y :=
  ⟨by simp, sr2lnkrexr_getD_last _ _ _ rfl⟩

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}

/-- A variable with a value below a word bound. -/
theorem sr2lnkrtEdX_vM {M k y : ℕ} (hMW : (M : ℤ) ≤ W) (h : k < env.length ∧ env.getD k 0 = y)
    (hy : y ≤ M) : Sr2lnkrexG W S PB D ν (.v k) env y 15 :=
  vat h.1 h.2 (le_trans (by exact_mod_cast hy) hMW)

/-- A constant below a word bound. -/
theorem sr2lnkrtEdX_cM {M n : ℕ} (hMW : (M : ℤ) ≤ W) (hn : n ≤ M) :
    Sr2lnkrexG W S PB D ν (.c n) env n 10 :=
  c (le_trans (by exact_mod_cast hn) hMW)


set_option maxHeartbeats 4000000 in
/-- **`DecO` of a block.** -/
theorem sr2lnkrtEdX_dO {Tab Meta : List ℕ} {J Dm Wm Rm M : ℕ}
    (HT : Sr2lnkrtEdXTB Tab Meta J Dm Wm Rm M) (hMW : (M : ℤ) ≤ W) (hSM : S ≤ M)
    {FT : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {P t Kc : ℕ} {ks : ℕ → ℕ}
    (H : Sr2lnkrexrH Λ W S PB D ν env P t Kc ks)
    {ℓ lDW lx lβ lg : ℕ} (hℓ : env.length = ℓ) {DW x β g w1 X wm : ℕ}
    (vDW : lDW < ℓ ∧ env.getD lDW 0 = DW) (vx : lx < ℓ ∧ env.getD lx 0 = x)
    (vβ : lβ < ℓ ∧ env.getD lβ 0 = β) (vg : lg < ℓ ∧ env.getD lg 0 = g) (hJ : 6 * g + 5 < J)
    (hDW : DW + 3 * β + 3 ≤ PB ∨ PB + D ≤ DW) (hS1 : DW + 3 * β + 1 < S) (hw1 : ν (DW + 3 * β + 1) = w1)
    (hw1W : w1 ≤ Wm) (hin : 2 * β + 1 < t * Λ.G * Kc * FT.nk) (hxX : x ≤ X)
    (hwl : ∀ y ∈ FT.wl, y ≤ wm)
    (hWD : ((16 * (sr2lnkrexrB (t * Λ.G * Kc * FT.nk) Kc Λ.G FT.nk FT.wl.length wm +
      t * Λ.G * Kc * FT.nk + t * Λ.G * Kc + t * Λ.G + t + (FT.bs Λ t Kc ks).prod + X + 4) : ℕ) : ℤ)
        ≤ W)
    (hdD : incSplitDigit (FT.bs Λ t Kc ks) x (2 * β + 1) ≤ Dm) (hV : DW + x + β ≤ M) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtEdXDO Tab Meta FT Λ ℓ lDW lx lβ lg) env
      (sr2lnkrtEdXTEv Tab Meta (6 * g + 5) (incSplitDigit (FT.bs Λ t Kc ks) x (2 * β + 1)) w1)
      (sr2lnkrtEdXDOT (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm)
        (sr2lnkrexeTDL X (FT.bs Λ t Kc ks).prod (t * Λ.G * Kc * FT.nk) FT.wl.length wm)) := by
  subst hℓ
  have hWm := HT.WmM (j := 6 * g + 5) hJ
  have hgM : 6 * g + 5 ≤ M := by have := HT.bd _ hJ; omega
  have h48 : 32 ≤ M := by have := HT.bd _ hJ; omega
  set dg := incSplitDigit (FT.bs Λ t Kc ks) x (2 * β + 1) with hdg
  have g5 : Sr2lnkrexG W S PB D ν (.add (.mul (.c 6) (.v lg)) (.c 5)) env (6 * g + 5) 75 :=
    (add (mul (sr2lnkrtEdX_cM (S := S) (PB := PB) (D := D) (ν := ν) (n := 6) hMW (by omega)) (sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW vg (by omega))
      (le_trans (by exact_mod_cast (show 6 * g ≤ M by omega)) hMW))
      (sr2lnkrtEdX_cM (S := S) (PB := PB) (D := D) (ν := ν) (n := 5) hMW (by omega))
      (le_trans (by exact_mod_cast hgM) hMW)).mono (by omega)
  set e1 := env ++ [6 * g + 5]
  have l1 : e1.length = env.length + 1 := by simp [e1]
  have vx1 := sr2lnkrtEdX_gl [6 * g + 5] vx.1 vx.2
  have vβ2 := sr2lnkrtEdX_gl [x] (sr2lnkrtEdX_gl [6 * g + 5] vβ.1 vβ.2).1
    (sr2lnkrtEdX_gl [6 * g + 5] vβ.1 vβ.2).2
  have gi : Sr2lnkrexG W S PB D ν (.add (.mul (.c 2) (.v lβ)) (.c 1)) (e1 ++ [x]) (2 * β + 1) 75 :=
    (add (mul (sr2lnkrtEdX_cM (S := S) (PB := PB) (D := D) (ν := ν) (n := 2) hMW (by omega)) (sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW vβ2 (by omega))
      (le_trans (by exact_mod_cast (show 2 * β ≤ M by omega)) hMW))
      (sr2lnkrtEdX_cM (S := S) (PB := PB) (D := D) (ν := ν) (n := 1) hMW (by omega))
      (le_trans (by exact_mod_cast (show 2 * β + 1 ≤ M by omega)) hMW)).mono (by omega)
  have gd := rDigL (H.app [6 * g + 5]) l1 (sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW vx1 (by omega)) gi hxX hin hwl hWD
  rw [← hdg] at gd
  set e2 := e1 ++ [dg]
  have l2 : e2.length = env.length + 2 := by simp [e2, l1]
  have vDW2 := sr2lnkrtEdX_gl [dg] (sr2lnkrtEdX_gl [6 * g + 5] vDW.1 vDW.2).1
    (sr2lnkrtEdX_gl [6 * g + 5] vDW.1 vDW.2).2
  have vβ2' := sr2lnkrtEdX_gl [dg] (sr2lnkrtEdX_gl [6 * g + 5] vβ.1 vβ.2).1
    (sr2lnkrtEdX_gl [6 * g + 5] vβ.1 vβ.2).2
  have gw : Sr2lnkrexG W S PB D ν (.ld (.add (.add (.v lDW) (.mul (.c 3) (.v lβ))) (.c 1))) e2 w1 125 := by
    have a1 := mul (sr2lnkrtEdX_cM (S := S) (PB := PB) (D := D) (ν := ν) (n := 3) hMW (by omega)) (sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW vβ2' (by omega))
      (le_trans (by exact_mod_cast (show 3 * β ≤ M by omega)) hMW)
    have a2 := add (sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW vDW2 (by omega)) a1
      (le_trans (by exact_mod_cast (show DW + 3 * β ≤ M by omega)) hMW)
    have a3 := add a2 (sr2lnkrtEdX_cM (S := S) (PB := PB) (D := D) (ν := ν) (n := 1) hMW (by omega))
      (le_trans (by exact_mod_cast (show DW + 3 * β + 1 ≤ M by omega)) hMW)
    exact (ldv a3 hS1 (hDW.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))) hw1 (le_trans (by exact_mod_cast hw1W.trans hWm) hMW)).mono
      (by omega)
  set e3 := e2 ++ [w1]
  have l3 : e3.length = env.length + 3 := by simp [e3, l2]
  have p0 : e3.getD env.length 0 = 6 * g + 5 := by
    have h := sr2lnkrtEdX_glast env (6 * g + 5)
    exact (sr2lnkrtEdX_gl [w1] (sr2lnkrtEdX_gl [dg] h.1 h.2).1 (sr2lnkrtEdX_gl [dg] h.1 h.2).2).2
  have p1 : e3.getD (env.length + 1) 0 = dg := by
    have h := sr2lnkrtEdX_glast e1 dg
    rw [l1] at h
    exact (sr2lnkrtEdX_gl [w1] h.1 h.2).2
  have p2 : e3.getD (env.length + 2) 0 = w1 := by
    have h := sr2lnkrtEdX_glast e2 w1
    rw [l2] at h; exact h.2
  have t1 := sr2lnkrtEdX_teB (S := S) (PB := PB) (D := D) (ν := ν) HT hMW l3 (by omega) (by omega) (by omega) p0 p1 p2 hJ hdD hw1W
  have all := lett g5 (lett gd (lett gw t1))
  refine all.mono ?_
  unfold sr2lnkrtEdXDOT
  omega

end Sr2lnkrexG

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
# Nested kind RAM, edge writer: the donor words as one expression (`ModSr2LayNestedKindRamEdW5`)

Prefix `sr2lnkrtEdW5`.
`sr2lnkrtEdW5E`: word `k` of block `β` of the point `(v, a)` (levels for `FR, nT, nF, nB, v, a,
tx, fx, β, k`, and `P, t, Kc` through the radix layout `Λ`), with `c = β % Kc`,
`g = β / Kc % G`, `s = β / Kc / G`:
* padding block (`c ≥ ks g`, `ks g` read from the param block): `0`;
* `k = 0`: `TE(6g+1, dφ, TE(6g+0, dι, Cw₀))` with `dι = ν (FR + (β nT + tx))`,
  `dφ = ν (FR + (nB nT + (β nF + fx)))` (the fixed word, `sr2lnkrf_fixW_tab`);
* `k = 1`: `TE(6g+4, Fd_A(a, 1), Cw₁)` (the omitted word, `sr2lnkrf_po_tab`);
* `k = 2`: `Fd_A(a, 4)`.
**`Sr2lnkrexG.sr2lnkrtEdW5`** gives the value `sr2lnkrtEdW5V` (pure, flat form);
ModSr2LayNestedKindRamEdW5b bridges it to `nktRd (nktBit fp t v a) s g c k`.
-/

namespace APSPResearch.Modular.SharedRows

open Sr2lnkrexE

/-- Section index `6 g + κ` (`g` at level `lg`). -/
def sr2lnkrtEdW5Sc (lg κ : ℕ) : Sr2lnkrexE := add (mul (c 6) (v lg)) (c κ)

/-- The `ι` digit `ν (FR + (β nT + x))`. -/
def sr2lnkrtEdW5DI (lFR lnT lβ lx : ℕ) : Sr2lnkrexE :=
  ld (add (v lFR) (add (mul (v lβ) (v lnT)) (v lx)))

/-- The `φ` digit `ν (FR + (nB nT + (β nF + κ)))`. -/
def sr2lnkrtEdW5DP (lFR lnT lnF lnB lβ lκ : ℕ) : Sr2lnkrexE :=
  ld (add (v lFR) (add (mul (v lnB) (v lnT)) (add (mul (v lβ) (v lnF)) (v lκ))))

/-- **Word `k` of block `β`** (environment length `ℓ`). -/
def sr2lnkrtEdW5E (Tab Meta WF WO : List ℕ) (FV FA : Sr2lnkrexrF) (Λ : Sr2lnkrexrL)
    (ℓ lFR lnT lnF lnB lv la ltx lfx lβ lk : ℕ) : Sr2lnkrexE :=
  lett (sr2lnkrexmMd ℓ (v lβ) (v Λ.lK))
  (lett (sr2lnkrexmMd (ℓ + 1) (.div (v lβ) (v Λ.lK)) (c Λ.G))
  (lett (.div (.div (v lβ) (v Λ.lK)) (c Λ.G))
  (.lt (v ℓ) (ld (add (v Λ.lP) (add (c Λ.kOff) (v (ℓ + 1)))))
    (.eq (v lk) (c 0)
      (sr2lnkrtEdDtT2 Tab Meta (ℓ + 3)
        (sr2lnkrtEdDwCw FV FA WF Λ (ℓ + 3) lv la (ℓ + 2) (ℓ + 1) ℓ 0)
        (sr2lnkrtEdW5Sc (ℓ + 1) 0) (sr2lnkrtEdW5DI lFR lnT lβ ltx)
        (sr2lnkrtEdW5Sc (ℓ + 1) 1) (sr2lnkrtEdW5DP lFR lnT lnF lnB lβ lfx))
      (.eq (v lk) (c 1)
        (lett (sr2lnkrtEdDwFd FA Λ (ℓ + 3) la (ℓ + 2) (ℓ + 1) ℓ 1)
          (sr2lnkrtEdDtT1 Tab Meta (ℓ + 4)
            (sr2lnkrtEdDwCw FV FA WO Λ (ℓ + 4) lv la (ℓ + 2) (ℓ + 1) ℓ 1)
            (sr2lnkrtEdW5Sc (ℓ + 1) 4) (v (ℓ + 3))))
        (sr2lnkrtEdDwFd FA Λ (ℓ + 3) la (ℓ + 2) (ℓ + 1) ℓ 4)))
    (c 0))))

/-- A field of the point (flat index in a radix list `bs` with `nk` fields). -/
def sr2lnkrtEdW5Fd (bs : List ℕ) (G Kc nk x s g c q : ℕ) : ℕ :=
  incSplitDigit bs x (sr2lnklIx G Kc nk s g c q)

/-- The content word `field_q(v) + 2 ^ WT[g] field_{q+2}(a)`. -/
def sr2lnkrtEdW5Cw (bsV bsA WT : List ℕ) (G Kc nkV nkA vv a s g c q : ℕ) : ℕ :=
  sr2lnkrtEdW5Fd bsV G Kc nkV vv s g c q + 2 ^ WT.getD g 0 * sr2lnkrtEdW5Fd bsA G Kc nkA a s g c (q + 2)

/-- The word at block coordinates `(s, g, c)`, kind `k` (real block). -/
def sr2lnkrtEdW5Wd (Tab Meta WF WO bsV bsA : List ℕ) (G Kc nkV nkA : ℕ) (dg : ℕ → ℕ)
    (nT nF nB vv a tx fx β s g c k : ℕ) : ℕ :=
  if k = 0 then
    sr2lnkrtEdXTEv Tab Meta (6 * g + 1) (dg (nB * nT + (β * nF + fx)))
      (sr2lnkrtEdXTEv Tab Meta (6 * g + 0) (dg (β * nT + tx))
        (sr2lnkrtEdW5Cw bsV bsA WF G Kc nkV nkA vv a s g c 0))
  else if k = 1 then
    sr2lnkrtEdXTEv Tab Meta (6 * g + 4) (sr2lnkrtEdW5Fd bsA G Kc nkA a s g c 1)
      (sr2lnkrtEdW5Cw bsV bsA WO G Kc nkV nkA vv a s g c 1)
  else sr2lnkrtEdW5Fd bsA G Kc nkA a s g c 4

/-- **The value**: the word on a real block, `0` on a padding block. -/
def sr2lnkrtEdW5V (Tab Meta WF WO bsV bsA : List ℕ) (G Kc nkV nkA : ℕ) (ks : ℕ → ℕ)
    (dg : ℕ → ℕ) (nT nF nB vv a tx fx β k : ℕ) : ℕ :=
  if β % Kc < ks (β / Kc % G) then
    sr2lnkrtEdW5Wd Tab Meta WF WO bsV bsA G Kc nkV nkA dg nT nF nB vv a tx fx β (β / Kc / G)
      (β / Kc % G) (β % Kc) k
  else 0

/-- **Static bounds** of the donor-word expression. -/
structure Sr2lnkrtEdW5B (W : ℤ) (Tab Meta WF WO : List ℕ) (FV FA : Sr2lnkrexrF)
    (Λ : Sr2lnkrexrL) (t Kc : ℕ) (ks : ℕ → ℕ) (X wm M Dm Wm Rm : ℕ) : Prop where
  TB : Sr2lnkrtEdXTB Tab Meta (6 * Λ.G) Dm Wm Rm M
  MW : (M : ℤ) ≤ W
  nkV : FV.nk = 2
  nkA : FA.nk = 5
  wV : ∀ y ∈ FV.wl, y ≤ wm
  wA : ∀ y ∈ FA.wl, y ≤ wm
  wF : ∀ y ∈ WF, y ≤ wm
  wO : ∀ y ∈ WO, y ≤ wm
  BV : ((sr2lnkrtEdDwB (t * Λ.G * Kc * FV.nk) Kc Λ.G FV.nk FV.wl.length wm t
    (FV.bs Λ t Kc ks).prod X : ℕ) : ℤ) ≤ W
  BA : ((sr2lnkrtEdDwB (t * Λ.G * Kc * FA.nk) Kc Λ.G FA.nk FA.wl.length wm t
    (FA.bs Λ t Kc ks).prod X : ℕ) : ℤ) ≤ W
  BcF : (((FV.bs Λ t Kc ks).prod + 2 ^ wm * (FA.bs Λ t Kc ks).prod + 2 ^ wm + wm +
    WF.length + Λ.G + 2 : ℕ) : ℤ) ≤ W
  BcO : (((FV.bs Λ t Kc ks).prod + 2 ^ wm * (FA.bs Λ t Kc ks).prod + 2 ^ wm + wm +
    WO.length + Λ.G + 2 : ℕ) : ℤ) ≤ W
  cwW : (FV.bs Λ t Kc ks).prod + 2 ^ wm * (FA.bs Λ t Kc ks).prod ≤ Wm
  fdD : (FA.bs Λ t Kc ks).prod ≤ Dm
  G1 : 1 ≤ Λ.G
  GM : 6 * Λ.G + 6 + Λ.kOff ≤ M

/-- The time of a block field. -/
abbrev sr2lnkrtEdW5TF (F : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (t Kc : ℕ) (ks : ℕ → ℕ) (X wm : ℕ) : ℕ :=
  sr2lnkrtEdDwFdT X (F.bs Λ t Kc ks).prod (t * Λ.G * Kc * F.nk) F.wl.length wm

/-- The time of the branches. -/
def sr2lnkrtEdW5TB (TV TA lF lO wm TT : ℕ) : ℕ :=
  TV + 2 * TA + 15 * (lF + lO) + 30 * wm + 2 * TT + 1100

/-- The time of the donor-word expression. -/
def sr2lnkrtEdW5T (TV TA lF lO wm TT β : ℕ) : ℕ :=
  2 * TV + 3 * TA + 15 * (lF + lO) + 60 * wm + 2 * TT + 3000 + 200 * β

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

theorem sr2lnkrtEdW5_sc {env : List ℕ} {M lg g κ : ℕ} (hMW : (M : ℤ) ≤ W)
    (vg : lg < env.length ∧ env.getD lg 0 = g) (hM : 6 * g + κ + 6 ≤ M) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtEdW5Sc lg κ) env (6 * g + κ) 75 := by
  have hWn : ∀ a : ℕ, a ≤ M → (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) hMW
  have g6 := c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env) (n := 6)
    (hWn 6 (by omega))
  have gk := c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env) (n := κ)
    (hWn κ (by omega))
  have gg := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) vg.1 vg.2 (hWn g (by omega))
  exact add (mul g6 gg (hWn _ (by omega))) gk (hWn _ (by omega))

/-- A digit read `ν (A + i)` with `A`, `i` given as judgements. -/
theorem sr2lnkrtEdW5_dr {env : List ℕ} {M : ℕ} (hMW : (M : ℤ) ≤ W) (hSM : S ≤ M)
    {eA eI : Sr2lnkrexE} {A i tA tI y : ℕ}
    (gA : Sr2lnkrexG W S PB D ν eA env A tA) (gI : Sr2lnkrexG W S PB D ν eI env i tI)
    (hAS : A + i < S) (hout : A + i < PB ∨ PB + D ≤ A) (hy : ν (A + i) = y) (hyM : y ≤ M) :
    Sr2lnkrexG W S PB D ν (.ld (.add eA eI)) env y (tA + tI + 35) := by
  have hWn : ∀ a : ℕ, a ≤ M → (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) hMW
  exact ldv (add gA gI (hWn _ (by omega))) hAS (hout.imp_right fun h => by omega) hy (hWn _ hyM)

theorem sr2lnkrtEdW5_vl {env : List ℕ} {M k y : ℕ} (hMW : (M : ℤ) ≤ W)
    (h : k < env.length ∧ env.getD k 0 = y) (hy : y ≤ M) :
    Sr2lnkrexG W S PB D ν (.v k) env y 15 :=
  vat h.1 h.2 (le_trans (by exact_mod_cast hy) hMW)

theorem sr2lnkrtEdW5_ι {env : List ℕ} {M lFR lnT lβ lx FR nT β x y : ℕ} (hMW : (M : ℤ) ≤ W)
    (hSM : S ≤ M) (vFR : lFR < env.length ∧ env.getD lFR 0 = FR)
    (vnT : lnT < env.length ∧ env.getD lnT 0 = nT) (vβ : lβ < env.length ∧ env.getD lβ 0 = β)
    (vx : lx < env.length ∧ env.getD lx 0 = x) (hb : nT + β ≤ M) (hAS : FR + (β * nT + x) < S)
    (hout : FR + (β * nT + x) < PB ∨ PB + D ≤ FR) (hy : ν (FR + (β * nT + x)) = y) (hyM : y ≤ M) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtEdW5DI lFR lnT lβ lx) env y 135 := by
  have hWn : ∀ a : ℕ, a ≤ M → (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) hMW
  have V := fun {k y : ℕ} (h : k < env.length ∧ env.getD k 0 = y) (hy : y ≤ M) =>
    sr2lnkrtEdW5_vl (S := S) (PB := PB) (D := D) (ν := ν) hMW h hy
  have g1 := mul (V vβ (by omega)) (V vnT (by omega)) (hWn _ (by omega))
  have g2 := add g1 (V vx (by omega)) (hWn _ (by omega))
  exact (sr2lnkrtEdW5_dr hMW hSM (V vFR (by omega)) g2 hAS hout hy hyM).mono (by omega)

theorem sr2lnkrtEdW5_φ {env : List ℕ} {M lFR lnT lnF lnB lβ lx FR nT nF nB β x y : ℕ}
    (hMW : (M : ℤ) ≤ W) (hSM : S ≤ M) (vFR : lFR < env.length ∧ env.getD lFR 0 = FR)
    (vnT : lnT < env.length ∧ env.getD lnT 0 = nT) (vnF : lnF < env.length ∧ env.getD lnF 0 = nF)
    (vnB : lnB < env.length ∧ env.getD lnB 0 = nB) (vβ : lβ < env.length ∧ env.getD lβ 0 = β)
    (vx : lx < env.length ∧ env.getD lx 0 = x) (hb : nT + nF + nB + β ≤ M)
    (hAS : FR + (nB * nT + (β * nF + x)) < S)
    (hout : FR + (nB * nT + (β * nF + x)) < PB ∨ PB + D ≤ FR)
    (hy : ν (FR + (nB * nT + (β * nF + x))) = y) (hyM : y ≤ M) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtEdW5DP lFR lnT lnF lnB lβ lx) env y 210 := by
  have hWn : ∀ a : ℕ, a ≤ M → (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) hMW
  have V := fun {k y : ℕ} (h : k < env.length ∧ env.getD k 0 = y) (hy : y ≤ M) =>
    sr2lnkrtEdW5_vl (S := S) (PB := PB) (D := D) (ν := ν) hMW h hy
  have g1 := mul (V vnB (by omega)) (V vnT (by omega)) (hWn _ (by omega))
  have g2 := mul (V vβ (by omega)) (V vnF (by omega)) (hWn _ (by omega))
  have g3 := add g1 (add g2 (V vx (by omega)) (hWn _ (by omega))) (hWn _ (by omega))
  exact (sr2lnkrtEdW5_dr hMW hSM (V vFR (by omega)) g3 hAS hout hy hyM).mono (by omega)


set_option maxHeartbeats 8000000 in
/-- **The three kinds** at block `(s, g, c)` (environment `env ++ [c, g, s]`). -/
theorem sr2lnkrtEdW5_in {Tab Meta WF WO : List ℕ} {FV FA : Sr2lnkrexrF} {Λ : Sr2lnkrexrL}
    {env : List ℕ} {P t Kc : ℕ} {ks : ℕ → ℕ} {X wm M Dm Wm Rm : ℕ}
    (B : Sr2lnkrtEdW5B W Tab Meta WF WO FV FA Λ t Kc ks X wm M Dm Wm Rm)
    (H : Sr2lnkrexrH Λ W S PB D ν env P t Kc ks) (hSM : S ≤ M)
    {ℓ lFR lnT lnF lnB lv la ltx lfx lβ lk : ℕ} (hℓ : env.length = ℓ)
    {FR nT nF nB vv a tx fx β k s g cc : ℕ} {dg : ℕ → ℕ}
    (vFR : lFR < ℓ ∧ env.getD lFR 0 = FR) (vnT : lnT < ℓ ∧ env.getD lnT 0 = nT)
    (vnF : lnF < ℓ ∧ env.getD lnF 0 = nF) (vnB : lnB < ℓ ∧ env.getD lnB 0 = nB)
    (vv' : lv < ℓ ∧ env.getD lv 0 = vv) (va : la < ℓ ∧ env.getD la 0 = a)
    (vtx : ltx < ℓ ∧ env.getD ltx 0 = tx) (vfx : lfx < ℓ ∧ env.getD lfx 0 = fx)
    (vβ : lβ < ℓ ∧ env.getD lβ 0 = β) (vk : lk < ℓ ∧ env.getD lk 0 = k)
    (hs : s < t) (hg : g < Λ.G) (hc : cc < Kc) (hβ : β < nB) (hk : k < 3) (htx : tx < nT)
    (hfx : fx < nF) (hvX : vv ≤ X) (haX : a ≤ X) (hFR : FR + nB * (nT + nF) ≤ PB ∨ PB + D ≤ FR)
    (hFS : FR + nB * (nT + nF) ≤ S)
    (hdg : ∀ i < nB * (nT + nF), ν (FR + i) = (dg i : ℤ))
    (hdD : ∀ i < nB * (nT + nF), dg i ≤ Dm) (hb : nT + nF + 2 * nB ≤ M) :
    Sr2lnkrexG W S PB D ν
      (.eq (.v lk) (.c 0)
        (sr2lnkrtEdDtT2 Tab Meta (ℓ + 3)
          (sr2lnkrtEdDwCw FV FA WF Λ (ℓ + 3) lv la (ℓ + 2) (ℓ + 1) ℓ 0)
          (sr2lnkrtEdW5Sc (ℓ + 1) 0) (sr2lnkrtEdW5DI lFR lnT lβ ltx)
          (sr2lnkrtEdW5Sc (ℓ + 1) 1) (sr2lnkrtEdW5DP lFR lnT lnF lnB lβ lfx))
        (.eq (.v lk) (.c 1)
          (.lett (sr2lnkrtEdDwFd FA Λ (ℓ + 3) la (ℓ + 2) (ℓ + 1) ℓ 1)
            (sr2lnkrtEdDtT1 Tab Meta (ℓ + 4)
              (sr2lnkrtEdDwCw FV FA WO Λ (ℓ + 4) lv la (ℓ + 2) (ℓ + 1) ℓ 1)
              (sr2lnkrtEdW5Sc (ℓ + 1) 4) (.v (ℓ + 3))))
          (sr2lnkrtEdDwFd FA Λ (ℓ + 3) la (ℓ + 2) (ℓ + 1) ℓ 4)))
      (env ++ [cc, g, s])
      (sr2lnkrtEdW5Wd Tab Meta WF WO (FV.bs Λ t Kc ks) (FA.bs Λ t Kc ks) Λ.G Kc FV.nk FA.nk dg
        nT nF nB vv a tx fx β s g cc k)
      (sr2lnkrtEdW5TB (sr2lnkrtEdW5TF FV Λ t Kc ks X wm) (sr2lnkrtEdW5TF FA Λ t Kc ks X wm)
        WF.length WO.length wm (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm) + 74) := by
  have hWn : ∀ a : ℕ, a ≤ M → (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) B.MW
  have hDM : Dm ≤ M := by have := B.TB.bd 0 (by have := B.G1; omega); omega
  have hWmM : Wm ≤ M := B.TB.WmM (j := 0) (by have := B.G1; omega)
  have hGM := B.GM
  have hgM : 6 * g + 6 ≤ M := by omega
  set e3 := env ++ [cc, g, s] with he3
  have hℓ3 : e3.length = ℓ + 3 := by simp [he3, hℓ]
  have H3 : Sr2lnkrexrH Λ W S PB D ν e3 P t Kc ks := H.app _
  have up : ∀ {k y : ℕ}, k < ℓ ∧ env.getD k 0 = y → k < ℓ + 3 ∧ e3.getD k 0 = y :=
    fun h => ⟨by omega, (sr2lnkrtEdX_gl [cc, g, s] (by rw [hℓ]; exact h.1) h.2).2⟩
  have vc3 : ℓ < ℓ + 3 ∧ e3.getD ℓ 0 = cc :=
    ⟨by omega, by rw [he3, ← hℓ, ← Nat.add_zero env.length, sr2lnkrexm_getD_app]; rfl⟩
  have vg3 : ℓ + 1 < ℓ + 3 ∧ e3.getD (ℓ + 1) 0 = g :=
    ⟨by omega, by rw [he3, ← hℓ, sr2lnkrexm_getD_app]; rfl⟩
  have vs3 : ℓ + 2 < ℓ + 3 ∧ e3.getD (ℓ + 2) 0 = s :=
    ⟨by omega, by rw [he3, ← hℓ, sr2lnkrexm_getD_app]; rfl⟩
  have ext : ∀ (xs : List ℕ) {k y : ℕ}, k < ℓ + 3 ∧ e3.getD k 0 = y →
      k < (e3 ++ xs).length ∧ (e3 ++ xs).getD k 0 = y := by
    intro xs k y h; exact sr2lnkrtEdX_gl xs (by rw [hℓ3]; exact h.1) h.2
  have oneV := sr2lnkrexe_bs_one (F := FV) (Λ := Λ) t Kc ks
  have oneA := sr2lnkrexe_bs_one (F := FA) (Λ := Λ) t Kc ks
  have nkV := B.nkV
  have nkA := B.nkA
  -- the indices of the digits
  have hι : β * nT + tx < nB * (nT + nF) := by
    have : (β + 1) * nT ≤ nB * nT := Nat.mul_le_mul_right _ hβ
    have : nB * nT ≤ nB * (nT + nF) := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.add_mul, one_mul] at *; omega
  have hφ : nB * nT + (β * nF + fx) < nB * (nT + nF) := by
    have : (β + 1) * nF ≤ nB * nF := Nat.mul_le_mul_right _ hβ
    rw [Nat.add_mul, one_mul] at this; rw [Nat.mul_add]; omega
  -- kind 0
  have gW0 := sr2lnkrtEdDw_cw (q := 0) H3 hℓ3 (up vv') (up va) vs3 vg3 vc3 hs hg hc (by omega)
    (by omega) hvX haX B.wV B.wA B.wF B.BV B.BA B.BcF
  have hcwb : ∀ (WT : List ℕ) (q : ℕ), (∀ y ∈ WT, y ≤ wm) →
      sr2lnkrtEdW5Cw (FV.bs Λ t Kc ks) (FA.bs Λ t Kc ks) WT Λ.G Kc FV.nk FA.nk vv a s g cc q ≤ Wm := by
    intro WT q hT
    have h1 := sr2lnkretx_dig_le oneV vv (sr2lnklIx Λ.G Kc FV.nk s g cc q)
    have h2 := sr2lnkretx_dig_le oneA a (sr2lnklIx Λ.G Kc FA.nk s g cc (q + 2))
    have h3 : 2 ^ WT.getD g 0 ≤ 2 ^ wm :=
      Nat.pow_le_pow_right (by norm_num) (sr2lnkrtEdDw_getD_le hT g)
    have := Nat.mul_le_mul h3 h2
    have := B.cwW
    unfold sr2lnkrtEdW5Cw sr2lnkrtEdW5Fd; omega
  have gJ1 : ∀ xs, Sr2lnkrexG W S PB D ν (sr2lnkrtEdW5Sc (ℓ + 1) 0) (e3 ++ xs) (6 * g + 0) 75 :=
    fun xs => sr2lnkrtEdW5_sc B.MW (ext xs vg3) (by omega)
  have gJ2 : ∀ xs, Sr2lnkrexG W S PB D ν (sr2lnkrtEdW5Sc (ℓ + 1) 1) (e3 ++ xs) (6 * g + 1) 75 :=
    fun xs => sr2lnkrtEdW5_sc B.MW (ext xs vg3) (by omega)
  have gD1 : ∀ xs, Sr2lnkrexG W S PB D ν (sr2lnkrtEdW5DI lFR lnT lβ ltx) (e3 ++ xs)
      (dg (β * nT + tx)) 135 := fun xs =>
    sr2lnkrtEdW5_ι B.MW hSM (ext xs (up vFR)) (ext xs (up vnT)) (ext xs (up vβ))
      (ext xs (up vtx)) (by omega) (by omega) (hFR.imp_left fun h => by omega) (hdg _ hι) ((hdD _ hι).trans hDM)
  have gD2 : ∀ xs, Sr2lnkrexG W S PB D ν (sr2lnkrtEdW5DP lFR lnT lnF lnB lβ lfx) (e3 ++ xs)
      (dg (nB * nT + (β * nF + fx))) 210 := fun xs =>
    sr2lnkrtEdW5_φ B.MW hSM (ext xs (up vFR)) (ext xs (up vnT)) (ext xs (up vnF))
      (ext xs (up vnB)) (ext xs (up vβ)) (ext xs (up vfx)) (by omega) (by omega)
      (hFR.imp_left fun h => by omega)
      (hdg _ hφ) ((hdD _ hφ).trans hDM)
  have k0 := sr2lnkrtEdDt_t2 B.TB B.MW hℓ3 gW0 gJ1 gD1 gJ2 gD2 (by omega) (hdD _ hι) (by omega)
    (hdD _ hφ) (hcwb WF 0 B.wF)
  -- kind 1
  have gF1 := sr2lnkrtEdDw_fd (q := 1) H3 hℓ3 (up va) vs3 vg3 vc3 hs hg hc (by omega) haX B.wA B.BA
  set d1 := incSplitDigit (FA.bs Λ t Kc ks) a (sr2lnklIx Λ.G Kc FA.nk s g cc 1) with hd1
  have hd1D : d1 ≤ Dm := (sr2lnkretx_dig_le oneA a _).trans B.fdD
  set e4 := e3 ++ [d1] with he4
  have hℓ4 : e4.length = ℓ + 4 := by simp [he4, hℓ3]
  have H4 : Sr2lnkrexrH Λ W S PB D ν e4 P t Kc ks := H3.app _
  have up4 : ∀ {k y : ℕ}, k < ℓ + 3 ∧ e3.getD k 0 = y → k < ℓ + 4 ∧ e4.getD k 0 = y :=
    fun h => ⟨by omega, (sr2lnkrtEdX_gl [d1] (by rw [hℓ3]; exact h.1) h.2).2⟩
  have gW1 := sr2lnkrtEdDw_cw (q := 1) H4 hℓ4 (up4 (up vv')) (up4 (up va)) (up4 vs3) (up4 vg3)
    (up4 vc3) hs hg hc (by omega) (by omega) hvX haX B.wV B.wA B.wO B.BV B.BA B.BcO
  have vd4 : ℓ + 3 < ℓ + 4 ∧ e4.getD (ℓ + 3) 0 = d1 :=
    ⟨by omega, sr2lnkrexr_getD_last _ _ _ hℓ3.symm⟩
  have gJ4 : ∀ xs, Sr2lnkrexG W S PB D ν (sr2lnkrtEdW5Sc (ℓ + 1) 4) (e4 ++ xs) (6 * g + 4) 75 :=
    fun xs => sr2lnkrtEdW5_sc B.MW (sr2lnkrtEdX_gl xs (by rw [hℓ4]; omega) (up4 vg3).2) (by omega)
  have gDv : ∀ xs, Sr2lnkrexG W S PB D ν (.v (ℓ + 3)) (e4 ++ xs) d1 15 := fun xs =>
    sr2lnkrtEdW5_vl B.MW (sr2lnkrtEdX_gl xs (by rw [hℓ4]; omega) vd4.2) (hd1D.trans hDM)
  have k1 := Sr2lnkrexG.lett gF1 (sr2lnkrtEdDt_t1 B.TB B.MW hℓ4 gW1 gJ4 gDv (by omega) hd1D
    (hcwb WO 1 B.wO))
  -- kind 2
  have k2 := sr2lnkrtEdDw_fd (q := 4) H3 hℓ3 (up va) vs3 vg3 vc3 hs hg hc (by omega) haX B.wA B.BA
  -- combine
  have gk : Sr2lnkrexG W S PB D ν (.v lk) e3 k 15 := sr2lnkrtEdW5_vl B.MW ⟨by rw [hℓ3]; exact (up vk).1, (up vk).2⟩ (by omega)
  have c0 : Sr2lnkrexG W S PB D ν (.c 0) e3 0 10 := c (hWn 0 (by omega))
  have c1 : Sr2lnkrexG W S PB D ν (.c 1) e3 1 10 := c (hWn 1 (by omega))
  set TBr := sr2lnkrtEdW5TB (sr2lnkrtEdW5TF FV Λ t Kc ks X wm) (sr2lnkrtEdW5TF FA Λ t Kc ks X wm)
    WF.length WO.length wm (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm) with hTBr
  have hin := Sr2lnkrexG.eq gk c1 (fun _ => k1.mono (show _ ≤ TBr by
      simp only [hTBr, sr2lnkrtEdW5TB, sr2lnkrtEdW5TF]; omega))
    (fun _ => k2.mono (show _ ≤ TBr by simp only [hTBr, sr2lnkrtEdW5TB, sr2lnkrtEdW5TF]; omega))
  have hout := Sr2lnkrexG.eq gk c0 (fun _ => k0.mono (show _ ≤ TBr + 37 by
      simp only [hTBr, sr2lnkrtEdW5TB, sr2lnkrtEdW5TF]; omega))
    (fun _ => hin.mono (show _ ≤ TBr + 37 by rw [max_self]; omega))
  exact hout.mono (by rw [max_self]; omega)

set_option maxHeartbeats 8000000 in
/-- **The donor word** `k` of block `β`. -/
theorem sr2lnkrtEdW5 {Tab Meta WF WO : List ℕ} {FV FA : Sr2lnkrexrF} {Λ : Sr2lnkrexrL}
    {env : List ℕ} {P t Kc : ℕ} {ks : ℕ → ℕ} {X wm M Dm Wm Rm : ℕ}
    (B : Sr2lnkrtEdW5B W Tab Meta WF WO FV FA Λ t Kc ks X wm M Dm Wm Rm)
    (H : Sr2lnkrexrH Λ W S PB D ν env P t Kc ks) (hSM : S ≤ M)
    {ℓ lFR lnT lnF lnB lv la ltx lfx lβ lk : ℕ} (hℓ : env.length = ℓ)
    {FR nT nF nB vv a tx fx β k : ℕ} {dg : ℕ → ℕ}
    (vFR : lFR < ℓ ∧ env.getD lFR 0 = FR) (vnT : lnT < ℓ ∧ env.getD lnT 0 = nT)
    (vnF : lnF < ℓ ∧ env.getD lnF 0 = nF) (vnB : lnB < ℓ ∧ env.getD lnB 0 = nB)
    (vv' : lv < ℓ ∧ env.getD lv 0 = vv) (va : la < ℓ ∧ env.getD la 0 = a)
    (vtx : ltx < ℓ ∧ env.getD ltx 0 = tx) (vfx : lfx < ℓ ∧ env.getD lfx 0 = fx)
    (vβ : lβ < ℓ ∧ env.getD lβ 0 = β) (vk : lk < ℓ ∧ env.getD lk 0 = k)
    (hnB : nB = t * Λ.G * Kc) (hβ : β < nB) (hk : k < 3) (htx : tx < nT)
    (hfx : fx < nF) (hvX : vv ≤ X) (haX : a ≤ X) (hFR : FR + nB * (nT + nF) ≤ PB ∨ PB + D ≤ FR)
    (hFS : FR + nB * (nT + nF) ≤ S)
    (hdg : ∀ i < nB * (nT + nF), ν (FR + i) = (dg i : ℤ))
    (hdD : ∀ i < nB * (nT + nF), dg i ≤ Dm) (hb : nT + nF + 2 * nB ≤ M) :
    Sr2lnkrexG W S PB D ν
      (sr2lnkrtEdW5E Tab Meta WF WO FV FA Λ ℓ lFR lnT lnF lnB lv la ltx lfx lβ lk) env
      (sr2lnkrtEdW5V Tab Meta WF WO (FV.bs Λ t Kc ks) (FA.bs Λ t Kc ks) Λ.G Kc FV.nk FA.nk ks dg
        nT nF nB vv a tx fx β k)
      (sr2lnkrtEdW5T (sr2lnkrtEdW5TF FV Λ t Kc ks X wm) (sr2lnkrtEdW5TF FA Λ t Kc ks X wm)
        WF.length WO.length wm (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm) β) := by
  have hWn : ∀ a : ℕ, a ≤ M → (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) B.MW
  have hK1 : 1 ≤ Kc := H.Kc0
  have hG1 := B.G1
  have hGM := B.GM
  have ht1 : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · subst h; simp at hnB; omega
    · exact h
  have hKn : Kc ≤ nB := by
    rw [hnB]; exact Nat.le_mul_of_pos_left _ (Nat.mul_pos ht1 hG1)
  have hKM : Kc ≤ M := by omega
  have hβM : β ≤ M := by omega
  have hq1 : β / Kc ≤ β := Nat.div_le_self _ _
  have hq2 : β / Kc / Λ.G ≤ β / Kc := Nat.div_le_self _ _
  have hs : β / Kc / Λ.G < t := by
    rw [Nat.div_lt_iff_lt_mul (by omega), Nat.div_lt_iff_lt_mul (by omega)]
    rw [hnB] at hβ; exact hβ
  have hg : β / Kc % Λ.G < Λ.G := Nat.mod_lt _ (by omega)
  have hc : β % Kc < Kc := Nat.mod_lt _ (by omega)
  have ds1 := sr2lnkrexr_divs β Kc
  have ds2 := sr2lnkrexr_divs (β / Kc) Λ.G
  set cc := β % Kc with hcc
  set g := β / Kc % Λ.G with hgg
  set s := β / Kc / Λ.G with hss
  have lift : ∀ (e : List ℕ) (xs : List ℕ) {k y : ℕ}, k < e.length → e.getD k 0 = y →
      k < (e ++ xs).length ∧ (e ++ xs).getD k 0 = y := fun e xs _ _ h1 h2 =>
    sr2lnkrtEdX_gl xs h1 h2
  have V := fun {e : List ℕ} {k y : ℕ} (h : k < e.length ∧ e.getD k 0 = y) (hy : y ≤ M) =>
    sr2lnkrtEdW5_vl (S := S) (PB := PB) (D := D) (ν := ν) B.MW h hy
  have hlK := H.lK
  have hvK := H.vK
  -- c
  have gc := md hℓ (V ⟨by omega, vβ.2⟩ hβM) (V (lift env [β] (by omega) hvK) hKM) hK1
    (hWn _ (by omega))
  set e1 := env ++ [cc] with he1
  have hl1 : e1.length = ℓ + 1 := by simp [he1, hℓ]
  -- g
  have gd := div (V (lift env [cc] (by omega) vβ.2) hβM) (V (lift env [cc] (by omega) hvK) hKM)
    hK1 (hWn _ (by omega))
  have gG := c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e1 ++ [β / Kc]) (n := Λ.G)
    (hWn _ (by omega))
  have gg := md hl1 gd gG hG1 (hWn _ (by omega))
  set e2 := e1 ++ [g] with he2
  -- s
  have hβ2 : lβ < e2.length ∧ e2.getD lβ 0 = β :=
    ⟨by simp [he2, he1]; omega, by rw [he2, he1, List.append_assoc]; exact (lift env _ (by omega) vβ.2).2⟩
  have hK2 : Λ.lK < e2.length ∧ e2.getD Λ.lK 0 = Kc :=
    ⟨by simp [he2, he1]; omega, by rw [he2, he1, List.append_assoc]; exact (lift env _ (by omega) hvK).2⟩
  have gs := div (div (V hβ2 hβM) (V hK2 hKM) hK1 (hWn _ (by omega)))
    (c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e2) (n := Λ.G) (hWn _ (by omega)))
    hG1 (hWn _ (by omega))
  set e3 := e2 ++ [s] with he3
  have e3eq : e3 = env ++ [cc, g, s] := by simp [he3, he2, he1]
  -- the block test
  have H3 : Sr2lnkrexrH Λ W S PB D ν e3 P t Kc ks := by rw [e3eq]; exact H.app _
  have vc3 : ℓ < e3.length ∧ e3.getD ℓ 0 = cc :=
    ⟨by rw [e3eq]; simp [hℓ], by rw [e3eq, ← hℓ, ← Nat.add_zero env.length, sr2lnkrexm_getD_app]; rfl⟩
  have vg3 : ℓ + 1 < e3.length ∧ e3.getD (ℓ + 1) 0 = g :=
    ⟨by rw [e3eq]; simp [hℓ], by rw [e3eq, ← hℓ, sr2lnkrexm_getD_app]; rfl⟩
  have hks := H.hks g hg
  have hkle := H.ksle g hg
  have hkS := H.kS
  have hkB := H.kB
  have gP := V ⟨H3.lP, H3.vP⟩ (show P ≤ M by omega)
  have gO := c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e3) (n := Λ.kOff)
    (hWn _ (by omega))
  have gks := ldv (add gP (add gO (V vg3 (by omega)) (hWn _ (by omega))) (hWn _ (by omega)))
    (show P + (Λ.kOff + g) < S by omega) (Or.inr (by omega)) hks (hWn _ (by omega))
  have hin := sr2lnkrtEdW5_in B H hSM hℓ vFR vnT vnF vnB vv' va vtx vfx vβ vk hs hg hc hβ hk htx
    hfx hvX haX hFR hFS hdg hdD hb
  rw [← e3eq] at hin
  set TI := sr2lnkrtEdW5TB (sr2lnkrtEdW5TF FV Λ t Kc ks X wm) (sr2lnkrtEdW5TF FA Λ t Kc ks X wm)
    WF.length WO.length wm (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm) + 74 with hTI
  have c0 := (c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e3) (n := 0)
    (hWn _ (by omega))).mono (show 10 ≤ TI by omega)
  have hlt := Sr2lnkrexG.lt (V vc3 (by omega)) gks (fun _ => hin) (fun _ => c0)
  rw [max_self] at hlt
  have hall := lett gc (lett gg (lett gs hlt))
  refine hall.mono ?_
  simp only [hTI, sr2lnkrtEdW5TB, sr2lnkrtEdW5T]
  omega

end Sr2lnkrexG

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
# W16(d) nested kind: `tagIx` is injective on tag words (`ModSr2LayNestedKindZbTag`)

Prefix `sr2lnkzt`. This discharges the hypothesis `htagIx` of `sr2lnkzs_Z_le`
(ModSr2LayNestedKindZbSum): a tag word `x` (`Γ.tag t x = x`) is determined by its tag fields
(kinds `0, 1`), and `tagIx` re-encodes exactly those fields at the same radices.
-/

namespace APSPResearch.Modular.SharedRows

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent}

theorem sr2lnkzt_rT_eq (Y : Sr2lnkdSplit Γ) {g c q : ℕ} (hq : q < 2) :
    Y.rT g c q = Γ.rA g c q := by
  unfold Sr2lnkdSplit.rT Sr2lnklGeo.rA sr2lnklR Sr2lnklGeo.wA
  interval_cases q <;> simp

/-- **`tagIx` is injective on tag words.** -/
theorem sr2lnkzt_tagIx_inj (Y : Sr2lnkdSplit Γ) (t : ℕ) {x y : ℕ} (hx : Γ.tag t x = x)
    (hy : Γ.tag t y = y) (h : Y.tagIx t x = Y.tagIx t y) : x = y := by
  have hrA : ∀ g c q, 0 < Γ.rA g c q := sr2lnklR_pos _ _
  have hrT : ∀ g c q, 0 < Y.rT g c q := sr2lnklR_pos _ _
  -- the tag fields agree
  have hf : ∀ s < t, ∀ g < sr2lnklG ent, ∀ c < Γ.Kc, ∀ q < 2, Γ.af t x s g c q = Γ.af t y s g c q := by
    intro s hs g hg c hc q hq
    have e := congrArg (fun z => sr2lnklFld t (sr2lnklG ent) Γ.Kc 2 Y.rT z s g c q) h
    simp only [Sr2lnkdSplit.tagIx] at e
    rw [sr2lnkl_enc_fld hrT _ hs hg hc hq, sr2lnkl_enc_fld hrT _ hs hg hc hq,
      sr2lnkzt_rT_eq Y hq] at e
    have h1 : Γ.af t x s g c q < Γ.rA g c q := sr2lnkl_fld_lt hrA hs hg hc (by omega) x
    have h2 : Γ.af t y s g c q < Γ.rA g c q := sr2lnkl_fld_lt hrA hs hg hc (by omega) y
    rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at e
  have hx' : Γ.tag t x < (sr2lnklBs t (sr2lnklG ent) Γ.Kc 5 Γ.rA).prod := Γ.tag_lt t x
  have hy' : Γ.tag t y < (sr2lnklBs t (sr2lnklG ent) Γ.Kc 5 Γ.rA).prod := Γ.tag_lt t y
  rw [← hx, ← hy]
  refine sr2lnkl_eq (t := t) (G := sr2lnklG ent) (Kc := Γ.Kc) (nk := 5) hrA
    (by rw [Nat.div_eq_of_lt hx', Nat.div_eq_of_lt hy'])
    fun s hs g hg c hc q hq _ => ?_
  unfold Sr2lnklGeo.tag
  rw [sr2lnkl_enc_fld hrA _ hs hg hc hq, sr2lnkl_enc_fld hrA _ hs hg hc hq]
  split_ifs with hq1
  · rw [hf s hs g hg c hc q (by omega)]
  · rfl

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
# Nested kind RAM, edge writer: the exactly-once enumeration (`ModSr2LayNestedKindRamEdEn`)

Prefix `sr2lnkrtEdEn`. Phase A (ModSr2LayNestedKindRamEdPl) enumerates donors `v < numR`,
`j < numJ` and then receivers by **tag index** `x < nTag`, with the tag word `lam x`.
* `sr2lnkrtEdEnRf` / `sr2lnkrtEdEnEn`: the receiver step and the enabled test on raw indices.
* **`sr2lnkrtEdEn_perm`**: if `(range nT).map lam` is a permutation of `sr2lnktTags`, the phase A
  list `sr2lnkrtEdPlR` is a permutation of the edge list `sr2lnkrtEdL`. Hence
  **`sr2lnkrtEdEn_nodup`** and **`sr2lnkrtEdEn_toFinset`** (= the edges of the nested frame).
* **`sr2lnkrtEdEn_tags_perm`**: the permutation holds as soon as `lam` inverts `tagIx` on
  `range (nTag)`: `lam x` is a tag word below `PA` with `tagIx (lam x) = x` (`Sr2lnkrtEdEnLam`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section EdEn

variable {ent : List IncFactor × ℕ} (Γ : Sr2lnklGeo ent) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
  {numR numI numJ w nPv : ℕ}

/-- The receiver step on raw indices: donor `(v, j)`, tag index `x`, tag word `lam x`. -/
def sr2lnkrtEdEnRf (lam : ℕ → ℕ) (π : Fin numJ → Fin nPv) (v j x : ℕ) :
    Option (Sr2lcEdge numR numJ nPv) :=
  if h : v < numR ∧ j < numJ then sr2lnkrtEdAt Γ t fp π ⟨v, h.1⟩ ⟨j, h.2⟩ (lam x) else none

/-- The enabled test on raw indices. -/
def sr2lnkrtEdEnEn (inst : SrListInst numR numI numJ w) (v j : ℕ) : Bool :=
  if h : v < numR ∧ j < numJ then decide (inst.L ⟨v, h.1⟩ ⟨j, h.2⟩).Nonempty else false

/-- **Phase A enumerates the edge list**, up to order. -/
theorem sr2lnkrtEdEn_perm (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
    {lam : ℕ → ℕ} {nT : ℕ} (hlam : ((List.range nT).map lam).Perm (sr2lnktTags Γ t)) :
    (sr2lnkrtEdPlR (sr2lnkrtEdEnEn inst) (sr2lnkrtEdEnRf Γ t fp lam π) nT numJ numR).Perm
      (sr2lnkrtEdL Γ t fp inst π) := by
  unfold sr2lnkrtEdPlR sr2lnkrtEdL
  rw [show List.range numR = (List.finRange numR).map Fin.val from
    List.map_coe_finRange_eq_range.symm, List.flatMap_map]
  refine List.Perm.flatMap_left _ fun v _ => ?_
  unfold sr2lnkrtEdPlJ
  rw [show List.range numJ = (List.finRange numJ).map Fin.val from
    List.map_coe_finRange_eq_range.symm, List.flatMap_map]
  refine List.Perm.flatMap_left _ fun j _ => ?_
  have hvj : v.val < numR ∧ j.val < numJ := ⟨v.2, j.2⟩
  unfold sr2lnkrtEdPlD sr2lnkrtEdEnEn
  rw [dif_pos hvj]
  by_cases hL : (inst.L v j).Nonempty
  · have e1 : decide (inst.L ⟨v.val, hvj.1⟩ ⟨j.val, hvj.2⟩).Nonempty = true := by
      simpa using hL
    rw [e1, if_pos rfl, ite_cond_eq_true _ _ (eq_true hL)]
    unfold sr2lnkrtEdPlX sr2lnkrtEdDon
    have e2 : (List.range nT).filterMap (sr2lnkrtEdEnRf Γ t fp lam π v.val j.val) =
        ((List.range nT).map lam).filterMap (sr2lnkrtEdAt Γ t fp π v j) := by
      rw [List.filterMap_map]
      refine List.filterMap_congr fun x _ => ?_
      simp only [sr2lnkrtEdEnRf, dif_pos hvj, Function.comp]
    rw [e2]
    exact hlam.filterMap _
  · have e1 : decide (inst.L ⟨v.val, hvj.1⟩ ⟨j.val, hvj.2⟩).Nonempty = false := by
      simpa using hL
    rw [e1]
    simp [hL]

theorem sr2lnkrtEdEn_nodup (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
    {lam : ℕ → ℕ} {nT : ℕ} (hlam : ((List.range nT).map lam).Perm (sr2lnktTags Γ t)) :
    (sr2lnkrtEdPlR (sr2lnkrtEdEnEn inst) (sr2lnkrtEdEnRf Γ t fp (numR := numR) lam π) nT numJ
      numR).Nodup :=
  (sr2lnkrtEdEn_perm Γ t fp inst π hlam).nodup_iff.2 (sr2lnkrtEd_nodup Γ t fp inst π)

theorem sr2lnkrtEdEn_toFinset (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
    (nP : ℕ) {lam : ℕ → ℕ} {nT : ℕ} (hlam : ((List.range nT).map lam).Perm (sr2lnktTags Γ t)) :
    (sr2lnkrtEdPlR (sr2lnkrtEdEnEn inst) (sr2lnkrtEdEnRf Γ t fp (numR := numR) lam π) nT numJ
      numR).toFinset =
      sr2lcEdges inst π (sr2lnkfFrame (Γ.addr t numR numJ nP nPv π fp) Γ.phis) := by
  ext x
  rw [List.mem_toFinset, (sr2lnkrtEdEn_perm Γ t fp inst π hlam).mem_iff,
    sr2lnkrtEd_mem Γ t fp inst π x]

/-- The tag table by index: `lam x` is a tag word below `PA` with tag index `x`. -/
def Sr2lnkrtEdEnLam (Y : Sr2lnkdSplit Γ) (lam : ℕ → ℕ) : Prop :=
  ∀ x < Y.nTag t, lam x < Γ.PA t ∧ Γ.tag t (lam x) = lam x ∧ Y.tagIx t (lam x) = x

/-- **Enumeration by tag index is a bijection** onto the tag words. -/
theorem sr2lnkrtEdEn_tags_perm (Y : Sr2lnkdSplit Γ) {lam : ℕ → ℕ}
    (hlam : Sr2lnkrtEdEnLam Γ t Y lam) :
    ((List.range (Y.nTag t)).map lam).Perm (sr2lnktTags Γ t) := by
  refine (List.perm_ext_iff_of_nodup ?_ ?_).2 fun l => ?_
  · refine List.Nodup.map_on (fun x hx y hy hxy => ?_) (List.nodup_range)
    rw [List.mem_range] at hx hy
    rw [← (hlam x hx).2.2, ← (hlam y hy).2.2, hxy]
  · exact (List.nodup_range).filter _
  · rw [sr2lnkrtEd_tags_iff, List.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [List.mem_range] at hx
      exact ⟨(hlam x hx).1, (hlam x hx).2.1⟩
    · rintro ⟨hl, ht⟩
      have hx := sr2lnkec_tagIx_lt Y t l
      refine ⟨Y.tagIx t l, List.mem_range.2 hx, ?_⟩
      exact sr2lnkzt_tagIx_inj Y t (hlam _ hx).2.1 ht (hlam _ hx).2.2

/-- **The tag word of tag index `x`**: the tag fields are the digits of `x` at the tag-code
radices (`rT = rA` on kinds `0, 1`), the other fields are `0`. -/
def sr2lnkrtEdEnLamOf (Y : Sr2lnkdSplit Γ) (x : ℕ) : ℕ :=
  sr2lnklEnc t (sr2lnklG ent) Γ.Kc 5 Γ.rA fun s g c q =>
    if q ≤ 1 then sr2lnklFld t (sr2lnklG ent) Γ.Kc 2 Y.rT x s g c q else 0

theorem sr2lnkrtEdEn_lamOf_af (Y : Sr2lnkdSplit Γ) {s g c q : ℕ} (hs : s < t)
    (hg : g < sr2lnklG ent) (hc : c < Γ.Kc) (hq : q < 5) (x : ℕ) :
    Γ.af t (sr2lnkrtEdEnLamOf Γ t Y x) s g c q =
      if q ≤ 1 then sr2lnklFld t (sr2lnklG ent) Γ.Kc 2 Y.rT x s g c q else 0 := by
  have hrA : ∀ g c q, 0 < Γ.rA g c q := sr2lnklR_pos _ _
  have hrT : ∀ g c q, 0 < Y.rT g c q := sr2lnklR_pos _ _
  unfold Sr2lnklGeo.af sr2lnkrtEdEnLamOf
  rw [sr2lnkl_enc_fld hrA _ hs hg hc hq]
  split_ifs with h
  · refine Nat.mod_eq_of_lt ?_
    rw [← sr2lnkzt_rT_eq Y (by omega : q < 2)]
    exact sr2lnkl_fld_lt hrT hs hg hc (by omega) x
  · exact Nat.zero_mod _

/-- **The tag table inverts `tagIx`.** -/
theorem sr2lnkrtEdEn_lamOf_ok (Y : Sr2lnkdSplit Γ) :
    Sr2lnkrtEdEnLam Γ t Y (sr2lnkrtEdEnLamOf Γ t Y) := by
  have hrA : ∀ g c q, 0 < Γ.rA g c q := sr2lnklR_pos _ _
  have hrT : ∀ g c q, 0 < Y.rT g c q := sr2lnklR_pos _ _
  intro x hx
  have hlt : sr2lnkrtEdEnLamOf Γ t Y x < Γ.PA t := sr2lnkl_enc_lt hrA _
  refine ⟨hlt, ?_, ?_⟩
  · have htl : Γ.tag t (sr2lnkrtEdEnLamOf Γ t Y x) < Γ.PA t := Γ.tag_lt t _
    unfold Sr2lnklGeo.PA at hlt htl
    unfold Sr2lnklGeo.tag
    unfold Sr2lnklGeo.tag at htl
    refine sr2lnkl_eq hrA (by rw [Nat.div_eq_of_lt htl, Nat.div_eq_of_lt hlt])
      fun s hs g hg c hc q hq _ => ?_
    rw [sr2lnkl_enc_fld hrA _ hs hg hc hq]
    show _ = Γ.af t (sr2lnkrtEdEnLamOf Γ t Y x) s g c q
    rw [sr2lnkrtEdEn_lamOf_af Γ t Y hs hg hc hq]
    split_ifs with h
    · refine Nat.mod_eq_of_lt ?_
      rw [← sr2lnkzt_rT_eq Y (by omega : q < 2)]
      exact sr2lnkl_fld_lt hrT hs hg hc (by omega) x
    · exact Nat.zero_mod _
  · have hx' : x < (sr2lnklBs t (sr2lnklG ent) Γ.Kc 2 Y.rT).prod := hx
    unfold Sr2lnkdSplit.tagIx
    refine sr2lnkl_eq hrT (by rw [Nat.div_eq_of_lt (sr2lnkl_enc_lt hrT _), Nat.div_eq_of_lt hx'])
      fun s hs g hg c hc q hq _ => ?_
    rw [sr2lnkl_enc_fld hrT _ hs hg hc hq, sr2lnkrtEdEn_lamOf_af Γ t Y hs hg hc (by omega),
      if_pos (by omega)]
    exact Nat.mod_eq_of_lt (sr2lnkl_fld_lt hrT hs hg hc hq x)

/-- **Enumeration by tag index with the tag table `sr2lnkrtEdEnLamOf`.** -/
theorem sr2lnkrtEdEn_lamOf_perm (Y : Sr2lnkdSplit Γ) :
    ((List.range (Y.nTag t)).map (sr2lnkrtEdEnLamOf Γ t Y)).Perm (sr2lnktTags Γ t) :=
  sr2lnkrtEdEn_tags_perm Γ t Y (sr2lnkrtEdEn_lamOf_ok Γ t Y)

end EdEn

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
# Nested kind RAM, edge writer: the decode bridges (`ModSr2LayNestedKindRamEdXDb`)

Prefix `sr2lnkrtEdX`. Item E6, pure half: the values of `sr2lnkrtEdXDF` / `sr2lnkrtEdXDO`
(ModSr2LayNestedKindRamEdXD) are the decoded words of the instance.
* **`sr2lnkrtEdX_decF_eq`**: `TEv(6g+2, dig ιIx, TEv(6g+3, dig φIx, nktRd f s g c 0)) = nktDecF`.
* **`sr2lnkrtEdX_decO_eq`**: `TEv(6g+5, af lam s g c 1, nktRd f s g c 1) = nktDecO` (real blocks).
* `sr2lnkrtEdX_ιIx`, `sr2lnkrtEdX_φIx`: the digit indices in the cell form `β nT + x`,
  `nB nT + (β nF + κ)`; `sr2lnkrtEdX_digT`: the `rT` digit at `2β + 1` is the field
  `sr2lnklFld … rT x s g c 1` (`= af (lamOf x) s g c 1`, `sr2lnkrtEdEn_lamOf_af`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Ix

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ)

theorem sr2lnkrtEdX_ιIx (t s g c a : ℕ) :
    Z.ιIx t s g c a = Z.bIx s g c * Z.nTag t + Z.tagIx t a := rfl

theorem sr2lnkrtEdX_φIx (t s g c a : ℕ) :
    Z.φIx t s g c a = Z.nBlk t * Z.nTag t + (Z.bIx s g c * Z.nFam t + Z.famIx t a) := by
  unfold Sr2lnkdSplit.φIx; ring

theorem sr2lnkrtEdX_digT (t s g c x : ℕ) :
    incSplitDigit (sr2lnkretxBT Z t) x (2 * Z.bIx s g c + 1) =
      sr2lnklFld t (sr2lnklG ent) Γ.Kc 2 Z.rT x s g c 1 := by
  unfold sr2lnklFld sr2lnklIx Sr2lnkdSplit.bIx
  congr 1; ring

end Ix

section Geo

variable {L : Sr2LaySpec} {n nc : ℕ} {hcap : Sr2lnksCaps L n nc} {om : Sr2lnkxOm L nc} {η : ℚ}
  {N : ℕ} {es : List ℕ}

theorem sr2lnkrtEdX_rd_lt (f : ℕ → Bool) (s g c k : ℕ) :
    (sr2lnksGeo L n nc hcap η N es om).nktRd f s g c k <
      2 ^ (sr2lnksGeo L n nc hcap η N es om).nktWd g k := by
  unfold Sr2lnklGeo.nktRd; exact sr2lvg_enc_lt _ _

/-- **The decoded fixed word.** -/
theorem sr2lnkrtEdX_decF_eq (t : ℕ) {rad : ℕ}
    (φ : Fin ((sr2lnkdSplitOf L n nc hcap η N es om).nd t) → Fin rad) {s g c : ℕ} (hg : g < L.nb)
    (lam : ℕ) (f : ℕ → Bool) :
    sr2lnkrtEdXTEv (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (6 * g + 2)
        (Sr2lnkdSplit.dig φ ((sr2lnkdSplitOf L n nc hcap η N es om).ιIx t s g c lam))
        (sr2lnkrtEdXTEv (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (6 * g + 3)
          (Sr2lnkdSplit.dig φ ((sr2lnkdSplitOf L n nc hcap η N es om).φIx t s g c lam))
          ((sr2lnksGeo L n nc hcap η N es om).nktRd f s g c 0)) =
      (sr2lnksGeo L n nc hcap η N es om).nktDecF ((sr2lnkdSplitOf L n nc hcap η N es om).fp t φ)
        lam f s g c := by
  have hw0 : (sr2lnksGeo L n nc hcap η N es om).nktRd f s g c 0 < 2 ^ sr2lnkrfTW L nc g 3 := by
    have := sr2lnkrtEdX_rd_lt (hcap := hcap) (om := om) (η := η) (N := N) (es := es) f s g c 0
    unfold Sr2lnklGeo.nktWd at this
    unfold sr2lnkrfTW
    simp only [↓reduceIte, show (3 : ℕ) < 4 by norm_num] at this ⊢
    exact this
  rw [sr2lnkrtEdX_te_eq L nc om hg (by norm_num) _ hw0]
  have h1 := sr2lnkrf_TE_lt L nc om g 3
    (Sr2lnkdSplit.dig φ ((sr2lnkdSplitOf L n nc hcap η N es om).φIx t s g c lam) %
      sr2lnkrfTR L nc g 3) ((sr2lnksGeo L n nc hcap η N es om).nktRd f s g c 0)
  have e23 : sr2lnkrfTW L nc g 3 = sr2lnkrfTW L nc g 2 := by simp [sr2lnkrfTW]
  rw [e23] at h1
  rw [sr2lnkrtEdX_te_eq L nc om hg (by norm_num) _ h1, ← sr2lnkrf_fpInv_tab]
  rfl

/-- **The decoded omitted word** (real blocks). -/
theorem sr2lnkrtEdX_decO_eq {hcap : Sr2lnksCaps L (sr2lnkpN L nc) nc} (t : ℕ) {s g c : ℕ}
    (hs : s < t) (hg : g < L.nb) (hc : c < (sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).ks g)
    (lam : ℕ) (f : ℕ → Bool) :
    sr2lnkrtEdXTEv (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (6 * g + 5)
        ((sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).af t lam s g c 1)
        ((sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).nktRd f s g c 1) =
      (sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).nktDecO t lam f s g c := by
  set Γ := sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om with hΓ
  have hw1 : Γ.nktRd f s g c 1 < 2 ^ sr2lnkrfTW L nc g 5 := by
    have := sr2lnkrtEdX_rd_lt (hcap := hcap) (om := om) (η := η) (N := N) (es := es) f s g c 1
    unfold Sr2lnklGeo.nktWd at this
    unfold sr2lnkrfTW
    simp only [↓reduceIte, one_ne_zero, show ¬ (5 : ℕ) < 4 by norm_num] at this ⊢
    exact this
  rw [sr2lnkrtEdX_te_eq L nc om hg (by norm_num) _ hw1]
  have hG : g < sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es) := by rw [sr2lnks_G]; exact hg
  have ha := Γ.af_lt hs hG hc (by norm_num : 1 < 5) lam
  have hR : sr2lnkrfTR L nc g 5 = 2 ^ Γ.wA g 1 := by
    simp [sr2lnkrfTR, Sr2lnklGeo.wA]; rfl
  rw [hR, Nat.mod_eq_of_lt ha, ← (sr2lnkrf_po_tab (hcap := hcap) (η := η) (N := N) (es := es)
      (om := om) t lam s g c _).2]
  rfl

end Geo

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
# Nested kind RAM, edge writer: the donor words, instance bridge (`ModSr2LayNestedKindRamEdW5b`)

Prefix `sr2lnkrtEdW5`. Item E5, pure half: on the nested instance (`Γ = sr2lnksGeo …`,
`Z = sr2lnkdSplitOf …`, the nested tables, the frame digits `dg = Z.dig φ`) the value
`sr2lnkrtEdW5V` of ModSr2LayNestedKindRamEdW5 is the donor table entry
`Γ.nktRd (Γ.nktBit (Z.fp t φ) t v a) s g c k` (**`sr2lnkrtEdW5_eq`**).
* `sr2lnkrtEdW5_fx_tag`: `famIx (tag a) = famIx a`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Ix

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ)

/-- `famIx` only reads the tag fields. -/
theorem sr2lnkrtEdW5_fx_tag (t a : ℕ) : Z.famIx t (Γ.tag t a) = Z.famIx t a := by
  unfold Sr2lnkdSplit.famIx
  refine sr2lnkl_enc_congr fun s hs g hg c hc q hq _ => ?_
  rw [Γ.nkt_af_tag hs hg hc (by norm_num) a, Γ.nkt_af_tag hs hg hc le_rfl a]

/-- `tagIx` only reads the tag fields. -/
theorem sr2lnkrtEdW5_tx_tag (t a : ℕ) : Z.tagIx t (Γ.tag t a) = Z.tagIx t a := by
  unfold Sr2lnkdSplit.tagIx
  refine sr2lnkl_enc_congr fun s hs g hg c hc q hq _ => ?_
  exact Γ.nkt_af_tag hs hg hc (by omega) a

end Ix

section Geo

variable {L : Sr2LaySpec} {nc : ℕ} {hcap : Sr2lnksCaps L (sr2lnkpN L nc) nc} {om : Sr2lnkxOm L nc}
  {η : ℚ} {N : ℕ} {es : List ℕ}

set_option maxHeartbeats 4000000 in
/-- **The donor word value on the instance.** -/
theorem sr2lnkrtEdW5_eq (t : ℕ) {rad : ℕ}
    (φ : Fin ((sr2lnkdSplitOf L (sr2lnkpN L nc) nc hcap η N es om).nd t) → Fin rad)
    {G Kc : ℕ} {bsV bsA WF WO : List ℕ} {ks dg : ℕ → ℕ} {nT nF nB vv a tx fx β k : ℕ}
    (hG : G = L.nb) (hK : Kc = (sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).Kc)
    (hbV : bsV = sr2lnklBs t L.nb Kc 2 (sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).rV)
    (hbA : bsA = sr2lnklBs t L.nb Kc 5 (sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).rA)
    (hWF : ∀ g < L.nb, WF.getD g 0 = (sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).fT g)
    (hWO : ∀ g < L.nb, WO.getD g 0 = (sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).oT g)
    (hks : ∀ g < L.nb, ks g = (sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).ks g)
    (hdg : ∀ i, dg i = Sr2lnkdSplit.dig φ i)
    (hnT : nT = (sr2lnkdSplitOf L (sr2lnkpN L nc) nc hcap η N es om).nTag t)
    (hnF : nF = (sr2lnkdSplitOf L (sr2lnkpN L nc) nc hcap η N es om).nFam t)
    (hnB : nB = (sr2lnkdSplitOf L (sr2lnkpN L nc) nc hcap η N es om).nBlk t)
    (htx : tx = (sr2lnkdSplitOf L (sr2lnkpN L nc) nc hcap η N es om).tagIx t a)
    (hfx : fx = (sr2lnkdSplitOf L (sr2lnkpN L nc) nc hcap η N es om).famIx t a)
    (hβ : β < nB) (hk : k < 3) :
    sr2lnkrtEdW5V (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) WF WO bsV bsA G Kc 2 5 ks dg
        nT nF nB vv a tx fx β k =
      (sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).nktRd
        ((sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om).nktBit
          ((sr2lnkdSplitOf L (sr2lnkpN L nc) nc hcap η N es om).fp t φ) t vv a)
        (β / Kc / G) (β / Kc % G) (β % Kc) k := by
  set Γ := sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om with hΓ
  have hGe : sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es) = L.nb :=
    sr2lnks_G _ _ _ _ _ _
  subst hG hK hbV hbA hnT hnF hnB htx hfx
  have hK0 : 0 < Γ.Kc := by
    rcases Nat.eq_zero_or_pos Γ.Kc with h | h
    · exfalso; unfold Sr2lnkdSplit.nBlk at hβ; rw [h] at hβ; simp at hβ
    · exact h
  have hG0 : 0 < L.nb := by
    rcases Nat.eq_zero_or_pos L.nb with h | h
    · exfalso; unfold Sr2lnkdSplit.nBlk at hβ; rw [hGe, h] at hβ; simp at hβ
    · exact h
  set s := β / Γ.Kc / L.nb with hs'
  set g := β / Γ.Kc % L.nb with hg'
  set c := β % Γ.Kc with hc'
  have hs : s < t := by
    rw [hs', Nat.div_lt_iff_lt_mul hG0, Nat.div_lt_iff_lt_mul hK0]
    unfold Sr2lnkdSplit.nBlk at hβ; rw [hGe] at hβ; exact hβ
  have hg : g < L.nb := Nat.mod_lt _ hG0
  have hc : c < Γ.Kc := Nat.mod_lt _ hK0
  have hgG : g < sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es) := by rw [hGe]; exact hg
  have hβe : β = (s * L.nb + g) * Γ.Kc + c := by
    rw [hs', hg', hc', Nat.div_add_mod' (β / Γ.Kc) L.nb, Nat.div_add_mod' β Γ.Kc]
  have hbx : (sr2lnkdSplitOf L (sr2lnkpN L nc) nc hcap η N es om).bIx s g c = β := by
    unfold Sr2lnkdSplit.bIx; rw [hGe, hβe]
  rw [Sr2lnklGeo.sr2lnkrtEdNb_rd Γ _ hs hgG hc hk]
  unfold sr2lnkrtEdW5V
  rw [hks g hg]
  split_ifs with hcs
  swap; · rfl
  -- the fields
  have fV : ∀ q, sr2lnkrtEdW5Fd (sr2lnklBs t L.nb Γ.Kc 2 Γ.rV) L.nb Γ.Kc 2 vv s g c q =
      Γ.vf t vv s g c q := by
    intro q; unfold sr2lnkrtEdW5Fd Sr2lnklGeo.vf sr2lnklFld; rw [hGe]
  have fA : ∀ q, sr2lnkrtEdW5Fd (sr2lnklBs t L.nb Γ.Kc 5 Γ.rA) L.nb Γ.Kc 5 a s g c q =
      Γ.af t a s g c q := by
    intro q; unfold sr2lnkrtEdW5Fd Sr2lnklGeo.af sr2lnklFld; rw [hGe]
  unfold sr2lnkrtEdW5Wd Sr2lnklGeo.nktWord
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · -- the fixed word
    simp only [↓reduceIte]
    have hcw : sr2lnkrtEdW5Cw (sr2lnklBs t L.nb Γ.Kc 2 Γ.rV) (sr2lnklBs t L.nb Γ.Kc 5 Γ.rA) WF
        L.nb Γ.Kc 2 5 vv a s g c 0 = Γ.nktCF t vv a s g c := by
      unfold sr2lnkrtEdW5Cw Sr2lnklGeo.nktCF; rw [fV, fA, hWF g hg]
    rw [hcw]
    have hw0 : Γ.nktCF t vv a s g c < 2 ^ sr2lnkrfTW L nc g 0 := by
      have := Γ.nkt_cf_lt hs hgG hcs vv a
      unfold sr2lnkrfTW; simp only [show (0 : ℕ) < 4 by norm_num, ↓reduceIte]; exact this
    rw [sr2lnkrtEdX_te_eq L nc om hg (by norm_num) _ hw0]
    have h1 := sr2lnkrf_TE_lt L nc om g 0
      (dg (β * (sr2lnkdSplitOf L (sr2lnkpN L nc) nc hcap η N es om).nTag t + (sr2lnkdSplitOf L (sr2lnkpN L nc) nc hcap η N es om).tagIx t a) % sr2lnkrfTR L nc g 0) (Γ.nktCF t vv a s g c)
    have e01 : sr2lnkrfTW L nc g 0 = sr2lnkrfTW L nc g 1 := by simp [sr2lnkrfTW]
    rw [e01] at h1
    rw [sr2lnkrtEdX_te_eq L nc om hg (by norm_num) _ h1, sr2lnkrf_fixW_tab, hdg, hdg]
    have eι : (sr2lnkdSplitOf L (sr2lnkpN L nc) nc hcap η N es om).ιIx t s g c (Γ.tag t a) = β * (sr2lnkdSplitOf L (sr2lnkpN L nc) nc hcap η N es om).nTag t + (sr2lnkdSplitOf L (sr2lnkpN L nc) nc hcap η N es om).tagIx t a := by
      rw [sr2lnkrtEdX_ιIx, hbx, sr2lnkrtEdW5_tx_tag]
    have eφ : (sr2lnkdSplitOf L (sr2lnkpN L nc) nc hcap η N es om).φIx t s g c (Γ.tag t a) = (sr2lnkdSplitOf L (sr2lnkpN L nc) nc hcap η N es om).nBlk t * (sr2lnkdSplitOf L (sr2lnkpN L nc) nc hcap η N es om).nTag t + (β * (sr2lnkdSplitOf L (sr2lnkpN L nc) nc hcap η N es om).nFam t + (sr2lnkdSplitOf L (sr2lnkpN L nc) nc hcap η N es om).famIx t a) := by
      rw [sr2lnkrtEdX_φIx, hbx, sr2lnkrtEdW5_fx_tag]
    rw [eι, eφ]
    rfl
  · -- the omitted word
    simp only [one_ne_zero, ↓reduceIte]
    have hcw : sr2lnkrtEdW5Cw (sr2lnklBs t L.nb Γ.Kc 2 Γ.rV) (sr2lnklBs t L.nb Γ.Kc 5 Γ.rA) WO
        L.nb Γ.Kc 2 5 vv a s g c 1 = Γ.nktCO t vv a s g c := by
      unfold sr2lnkrtEdW5Cw Sr2lnklGeo.nktCO; rw [fV, fA, hWO g hg]
    rw [hcw, fA]
    have hw1 : Γ.nktCO t vv a s g c < 2 ^ sr2lnkrfTW L nc g 4 := by
      have := Γ.nkt_co_lt hs hgG hcs vv a
      unfold sr2lnkrfTW; simp only [show ¬ (4 : ℕ) < 4 by norm_num, ↓reduceIte]; exact this
    rw [sr2lnkrtEdX_te_eq L nc om hg (by norm_num) _ hw1]
    have ha := Γ.af_lt hs hgG hcs (by norm_num : 1 < 5) a
    have hR : sr2lnkrfTR L nc g 4 = 2 ^ Γ.wA g 1 := by
      simp [sr2lnkrfTR, Sr2lnklGeo.wA]; rfl
    rw [hR, Nat.mod_eq_of_lt ha, ← (sr2lnkrf_po_tab (hcap := hcap) (η := η) (N := N) (es := es)
      (om := om) t a s g c _).1]
    unfold Sr2lnklGeo.nktWO
    rw [Γ.nkt_po_tag t a s g c hs hgG (lt_of_lt_of_le hcs (Γ.ks_le g))]
  · -- the last word
    simp only [show (2 : ℕ) ≠ 0 by norm_num, show (2 : ℕ) ≠ 1 by norm_num, ↓reduceIte]
    exact fA 4

end Geo

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wEdges package: instance abbreviations and the fam bridge (`ModSr2LayNestedKindRamEdDn1`)

Prefix `sr2lnkre`. Part Dn1 (constants) starts here with the instance names; the pure bridge from the
family `sr2lnkraFam` to the geometry `Γ`, the split `Z` and the labelling (Dn5a):
* `sr2lnkreΓ`, `sr2lnkreZ`, `sr2lnkreY`: the geometry, the split and the `Y` of the instance;
* **`sr2lnkre_edges_bridge`**: `Sr2lcEdgesLoc` of the phase A + tail conclusion (trips, `popF`, `sigF`)
  is the `Sr2lcEdgesLoc` of the contract at `fam.pv π`, `fam.frame φ`, `fam.etup φ`,
  `(fam.tups φ ξ0).map (pop, sig)`.
-/

namespace APSPResearch.Modular.SharedRows

section Inst

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ) (N : ℕ) (es : List ℕ)

/-- The geometry of the instance. -/
noncomputable abbrev sr2lnkreΓ :=
  sr2lnksGeo L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om

/-- The split of the instance. -/
noncomputable abbrev sr2lnkreZ :=
  sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om

/-- The `Y` of a digit vector. -/
noncomputable abbrev sr2lnkreY {rad : ℕ}
    (φ : Fin ((sr2lnkreZ hk hL nc om η N es).nd (sr2lnksT L nc η N es)) → Fin rad) :=
  sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es)
    ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)

/-- **The contract's edge location is the phase A + tail conclusion.** -/
theorem sr2lnkre_edges_bridge (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L) (nc : ℕ)
    (om : Sr2lnkxOm L nc) (η : ℚ) (N : ℕ) (es : List ℕ)
    {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (rd : Sr2lcRd numI w)
    (φ : Fin (sr2lnkraFam S L hk hL nc om η N es inst π rd).nd →
      Fin (sr2lnkraFam S L hk hL nc om η N es inst π rd).rad)
    {μ' : ℕ → ℤ} {EDG CLS END : ℕ}
    (h : Sr2lcEdgesLoc μ' EDG CLS L.nb END inst
      ((sr2lnkraFam S L hk hL nc om η N es inst π rd).pv π)
      ((sr2lnkraFam S L hk hL nc om η N es inst π rd).frame φ)
      (fun x => (sr2lnktTrips (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es)
          ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)
          (sr2lnkreY hk hL nc om η N es φ) inst
          ((sr2lnkraFam S L hk hL nc om η N es inst π rd).pv π)
          ((sr2lnkraFam S L hk hL nc om η N es inst π rd).frame φ)).idxOf
        (sr2lnktEdgeT (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es)
          ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)
          (sr2lnkreY hk hL nc om η N es φ)
          ((sr2lnkraFam S L hk hL nc om η N es inst π rd).pv π) x))
      ((sr2lnktTrips (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es)
          ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)
          (sr2lnkreY hk hL nc om η N es φ) inst
          ((sr2lnkraFam S L hk hL nc om η N es inst π rd).pv π)
          ((sr2lnkraFam S L hk hL nc om η N es inst π rd).frame φ)).map
        fun e => (sr2lnkrtEdBrPop 0 (L.np - 1) e,
          sr2lnkrtEdBrSig (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es)
            ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)
            (sr2lnkreY hk hL nc om η N es φ) e))) :
    Sr2lcEdgesLoc μ' EDG CLS L.nb END inst
      ((sr2lnkraFam S L hk hL nc om η N es inst π rd).pv π)
      ((sr2lnkraFam S L hk hL nc om η N es inst π rd).frame φ)
      ((sr2lnkraFam S L hk hL nc om η N es inst π rd).etup φ)
      (((sr2lnkraFam S L hk hL nc om η N es inst π rd).tups φ sr2lcξ0).map
        fun c => (c.pop, c.sig)) := by
  have e1 := sr2lnkrtEdBr_cls (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es)
    ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)
    (sr2lnkreY hk hL nc om η N es φ) inst
    ((sr2lnkraFam S L hk hL nc om η N es inst π rd).pv π)
    ((sr2lnkraFam S L hk hL nc om η N es inst π rd).frame φ) rd sr2lcξ0 0 (L.np - 1) nP nP
  have e2 := sr2lnkrtEdBr_etup (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es)
    ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)
    (sr2lnkreY hk hL nc om η N es φ) inst
    ((sr2lnkraFam S L hk hL nc om η N es inst π rd).pv π)
    ((sr2lnkraFam S L hk hL nc om η N es inst π rd).frame φ) 0 (L.np - 1) nP
  convert h using 2
  · rename_i x; exact e2 x
  · exact e1

end Inst

end APSPResearch.Modular.SharedRows

end
end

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
# W16(d) nested kind RAM: the cell-mean lemma (`ModSr2LayNestedKindRamCm`)

Pure math.

A nested cell reads four digit indices `[i₀, i₁, i₂, i₃]`. Its conditional mean
`Sr2lnkeCell.cm nd rad pre` is an average over functions on the subtype of the digit indices it
reads. Here it is rewritten as an average over 4-tuples of naturals:

* `sr2lnkrcmT rad pre ix`: the tuples `w ∈ [0, rad)^4` that agree with the prefix at fixed digits
  (`sr2lnkrcmS`) and are consistent on repeated indices.
* **`sr2lnkrcm_cm_eq`**: `cm = (Σ_{w ∈ T} loc w) / |T|` (all `i_j < nd`, prefix digits `< rad`).
* **`sr2lnkrcm_card_dvd`**: `|T| ∣ rad^4`, so `rad^4 · cm = (rad^4 / |T|) · Σ_{w∈T} loc w`
  (`sr2lnkrcm_cm_scaled`). The denominator `rad^4` does not depend on the prefix.
* The **descriptor form** `sr2lnkrcmTd rad v₀ v₁ v₂ v₃ e₀₁ e₂₃` (`v_j = rad` means "free";
  `e₀₁ = (i₀ = i₁)`, `e₂₃ = (i₂ = i₃)`) and `sr2lnkrcm_T_eq_Td` when `{i₀, i₁} ∩ {i₂, i₃} = ∅`.
* The **dyadic table entry** `sr2lnkrcmEnt rad E u σ O v e` and
  **`sr2lnkrcm_ent_eq`**: `rad^4 · 2^E · cm = Ent` for local factors `2^{−⌊u (σ d + O)⌋}`
  once `⌊u (σ d + O)⌋ ≤ E` on `[0, rad)^4`.
-/

set_option linter.deprecated false

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Tuples -/

/-- A 4-tuple as a list. -/
def sr2lnkrcmL (w : ℕ × ℕ × ℕ × ℕ) : List ℕ := [w.1, w.2.1, w.2.2.1, w.2.2.2]

/-- The allowed values of digit `i` under prefix `pre`. -/
def sr2lnkrcmS (rad : ℕ) (pre : List ℕ) (i : ℕ) : Finset ℕ :=
  if i < pre.length then {pre.getD i 0} else range rad

/-- The assignments of a 4-index cell that agree with the prefix and repeat repeated indices. -/
def sr2lnkrcmT (rad : ℕ) (pre : List ℕ) (ix : List ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (range rad ×ˢ range rad ×ˢ range rad ×ˢ range rad).filter fun w =>
    ∀ j : Fin 4, (sr2lnkrcmL w).getD j 0 ∈ sr2lnkrcmS rad pre (ix.getD j 0) ∧
      ∀ k : Fin 4, ix.getD j 0 = ix.getD k 0 →
        (sr2lnkrcmL w).getD j 0 = (sr2lnkrcmL w).getD k 0

/-- The first position of `x` among `[i₀, i₁, i₂, _]`. -/
def sr2lnkrcmPos (i0 i1 i2 x : ℕ) : Fin 4 :=
  if x = i0 then 0 else if x = i1 then 1 else if x = i2 then 2 else 3

theorem sr2lnkrcm_pos_spec {i0 i1 i2 i3 x : ℕ} (hx : x ∈ [i0, i1, i2, i3]) :
    [i0, i1, i2, i3].getD (sr2lnkrcmPos i0 i1 i2 x) 0 = x := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  unfold sr2lnkrcmPos
  split_ifs with h0 h1 h2 <;> simp_all

/-- Reading digit `i` of an assignment on the cell's digits (as in `Sr2lnkeCell.evA`). -/
def sr2lnkrcmE {nd rad : ℕ} (ix : List ℕ) (a : (j : {i : Fin nd // i.val ∈ ix}) → Fin rad)
    (i : ℕ) : ℕ :=
  if h : i < nd ∧ i ∈ ix then (a ⟨⟨i, h.1⟩, h.2⟩).val else 0

/-- A value as a digit (`0` when out of range). -/
def sr2lnkrcmMk {rad : ℕ} (hrad : 0 < rad) (x : ℕ) : Fin rad :=
  if h : x < rad then ⟨x, h⟩ else ⟨0, hrad⟩

theorem sr2lnkrcm_L_lt {rad : ℕ} {pre ix : List ℕ} {w : ℕ × ℕ × ℕ × ℕ}
    (hw : w ∈ sr2lnkrcmT rad pre ix) (q : Fin 4) : (sr2lnkrcmL w).getD q 0 < rad := by
  unfold sr2lnkrcmT at hw
  rw [mem_filter] at hw
  obtain ⟨h1, -⟩ := hw
  simp only [mem_product, mem_range] at h1
  fin_cases q <;> simp [sr2lnkrcmL] <;> omega

theorem sr2lnkrcm_getD_mem (i0 i1 i2 i3 : ℕ) (j : Fin 4) :
    [i0, i1, i2, i3].getD j 0 ∈ [i0, i1, i2, i3] := by
  fin_cases j <;> simp

/-! ## 2. The cell mean as a tuple average -/

/-- **The cell-mean lemma.** -/
theorem sr2lnkrcm_cm_eq {nd rad : ℕ} (hrad : 0 < rad) {pre : List ℕ} (hv : ∀ x ∈ pre, x < rad)
    {i0 i1 i2 i3 : ℕ} (hnd : ∀ i ∈ [i0, i1, i2, i3], i < nd) (loc : List ℕ → ℚ) :
    (⟨[i0, i1, i2, i3], loc⟩ : Sr2lnkeCell).cm nd rad pre =
      (∑ w ∈ sr2lnkrcmT rad pre [i0, i1, i2, i3], loc (sr2lnkrcmL w)) /
        ((sr2lnkrcmT rad pre [i0, i1, i2, i3]).card : ℚ) ∧
    (sr2lnkrcmT rad pre [i0, i1, i2, i3]).card =
      (Fintype.piFinset fun j : {i : Fin nd // i.val ∈ [i0, i1, i2, i3]} =>
        sr2lnkeBox rad pre j.1).card := by
  set ix := [i0, i1, i2, i3] with hixdef
  set T := sr2lnkrcmT rad pre ix with hT
  set P := Fintype.piFinset fun j : {i : Fin nd // i.val ∈ ix} => sr2lnkeBox rad pre j.1 with hP
  let f : ((j : {i : Fin nd // i.val ∈ ix}) → Fin rad) → ℕ × ℕ × ℕ × ℕ := fun a =>
    (sr2lnkrcmE ix a i0, sr2lnkrcmE ix a i1, sr2lnkrcmE ix a i2, sr2lnkrcmE ix a i3)
  let g : ℕ × ℕ × ℕ × ℕ → (j : {i : Fin nd // i.val ∈ ix}) → Fin rad := fun w j =>
    sr2lnkrcmMk hrad ((sr2lnkrcmL w).getD (sr2lnkrcmPos i0 i1 i2 j.1.val) 0)
  have hfL : ∀ a (j : Fin 4), (sr2lnkrcmL (f a)).getD j 0 = sr2lnkrcmE ix a (ix.getD j 0) := by
    intro a j; fin_cases j <;> rfl
  have hEval : ∀ (a : (j : {i : Fin nd // i.val ∈ ix}) → Fin rad) (j : {i : Fin nd // i.val ∈ ix}),
      sr2lnkrcmE ix a j.1.val = (a j).val := by
    intro a j
    unfold sr2lnkrcmE
    rw [dif_pos ⟨j.1.isLt, j.2⟩]
  -- values of an assignment in the box
  have hboxv : ∀ a ∈ P, ∀ j : {i : Fin nd // i.val ∈ ix},
      (a j).val ∈ sr2lnkrcmS rad pre j.1.val := by
    intro a ha j
    have hj := Fintype.mem_piFinset.1 ha j
    unfold sr2lnkeBox at hj
    unfold sr2lnkrcmS
    split at hj
    · rename_i hl
      have hlt := hv _ (List.getElem_mem hl)
      rw [dif_pos hlt, mem_singleton] at hj
      rw [if_pos hl, hj, mem_singleton, List.getD_eq_getElem _ _ hl]
    · rename_i hl
      rw [if_neg hl, mem_range]; exact (a j).isLt
  have hfT : ∀ a ∈ P, f a ∈ T := by
    intro a ha
    rw [hT, sr2lnkrcmT, mem_filter]
    refine ⟨?_, fun j => ⟨?_, fun k hjk => by rw [hfL, hfL, hjk]⟩⟩
    · have hl : ∀ i, sr2lnkrcmE ix a i < rad := by
        intro i; unfold sr2lnkrcmE; split
        · exact (a _).isLt
        · exact hrad
      simp only [mem_product, mem_range]
      exact ⟨hl _, hl _, hl _, hl _⟩
    · rw [hfL]
      have hm := sr2lnkrcm_getD_mem i0 i1 i2 i3 j
      have hlt := hnd _ hm
      have := hEval a ⟨⟨ix.getD j 0, hlt⟩, hm⟩
      simp only at this
      rw [this]
      exact hboxv a ha _
  have hgP : ∀ w ∈ T, g w ∈ P := by
    intro w hw
    rw [hP, Fintype.mem_piFinset]
    intro j
    set q := sr2lnkrcmPos i0 i1 i2 j.1.val
    have hq : ix.getD q 0 = j.1.val := sr2lnkrcm_pos_spec j.2
    have hwq := ((mem_filter.1 hw).2 q).1
    rw [hq] at hwq
    have hlt := sr2lnkrcm_L_lt hw q
    show sr2lnkrcmMk hrad ((sr2lnkrcmL w).getD q 0) ∈ _
    unfold sr2lnkeBox
    unfold sr2lnkrcmS at hwq
    split
    · rename_i hl
      rw [if_pos hl, mem_singleton, List.getD_eq_getElem _ _ hl] at hwq
      have hlt' := hv _ (List.getElem_mem hl)
      rw [dif_pos hlt', mem_singleton]
      unfold sr2lnkrcmMk
      rw [dif_pos hlt]
      exact Fin.ext hwq
    · exact mem_univ _
  have hgf : ∀ a ∈ P, g (f a) = a := by
    intro a _
    funext j
    show sr2lnkrcmMk hrad ((sr2lnkrcmL (f a)).getD (sr2lnkrcmPos i0 i1 i2 j.1.val) 0) = a j
    rw [hfL, sr2lnkrcm_pos_spec j.2, hEval]
    unfold sr2lnkrcmMk
    rw [dif_pos (a j).isLt]
  have hfg : ∀ w ∈ T, f (g w) = w := by
    intro w hw
    have key : ∀ j : Fin 4, (sr2lnkrcmL (f (g w))).getD j 0 = (sr2lnkrcmL w).getD j 0 := by
      intro j
      rw [hfL]
      have hm := sr2lnkrcm_getD_mem i0 i1 i2 i3 j
      have hlt := hnd _ hm
      have h1 := hEval (g w) ⟨⟨ix.getD j 0, hlt⟩, hm⟩
      simp only at h1
      rw [h1]
      set q := sr2lnkrcmPos i0 i1 i2 (ix.getD j 0)
      show (sr2lnkrcmMk hrad ((sr2lnkrcmL w).getD q 0)).val = _
      unfold sr2lnkrcmMk
      rw [dif_pos (sr2lnkrcm_L_lt hw q)]
      exact ((mem_filter.1 hw).2 q).2 j (sr2lnkrcm_pos_spec hm)
    have k0 := key 0
    have k1 := key 1
    have k2 := key 2
    have k3 := key 3
    simp only [sr2lnkrcmL, Fin.val_zero, Fin.val_one, Fin.val_two, List.getD_cons_zero,
      List.getD_cons_succ] at k0 k1 k2 k3
    have k3' : (f (g w)).2.2.2 = w.2.2.2 := by simpa [sr2lnkrcmL] using key 3
    exact Prod.ext k0 (Prod.ext k1 (Prod.ext k2 k3'))
  refine ⟨?_, (card_nbij' f g hfT hgP hgf hfg).symm⟩
  unfold Sr2lnkeCell.cm sr2lnkeAvg
  rw [← hP, card_nbij' f g hfT hgP hgf hfg]
  congr 1
  exact sum_nbij' f g hfT hgP hgf hfg fun a _ => rfl

/-! ## 3. The prefix-independent denominator -/

theorem sr2lnkrcm_card_dvd {nd rad : ℕ} (hrad : 0 < rad) {pre : List ℕ} (hv : ∀ x ∈ pre, x < rad)
    {i0 i1 i2 i3 : ℕ} (hnd : ∀ i ∈ [i0, i1, i2, i3], i < nd) :
    (sr2lnkrcmT rad pre [i0, i1, i2, i3]).card ∣ rad ^ 4 ∧
      0 < (sr2lnkrcmT rad pre [i0, i1, i2, i3]).card := by
  rw [(sr2lnkrcm_cm_eq (nd := nd) hrad hv hnd (fun _ => 0)).2, Fintype.card_piFinset]
  set ix := [i0, i1, i2, i3]
  have hb : ∀ j : {i : Fin nd // i.val ∈ ix}, (sr2lnkeBox rad pre j.1).card ∣ rad ∧
      0 < (sr2lnkeBox rad pre j.1).card := by
    intro j
    unfold sr2lnkeBox
    split
    · rename_i hl
      rw [dif_pos (hv _ (List.getElem_mem hl)), card_singleton]
      exact ⟨one_dvd _, one_pos⟩
    · rw [card_univ, Fintype.card_fin]; exact ⟨dvd_rfl, hrad⟩
  have hcard : Fintype.card {i : Fin nd // i.val ∈ ix} ≤ 4 := by
    have h := Fintype.card_le_of_injective
      (fun j : {i : Fin nd // i.val ∈ ix} => (⟨j.1.val, List.mem_toFinset.2 j.2⟩ : ix.toFinset))
      (fun x y hxy => by
        apply Subtype.ext; apply Fin.ext
        have := congrArg Subtype.val hxy
        simpa using this)
    rw [Fintype.card_coe] at h
    exact h.trans (List.toFinset_card_le _)
  refine ⟨?_, prod_pos fun j _ => (hb j).2⟩
  calc ∏ j, (sr2lnkeBox rad pre j.1).card ∣ ∏ _j : {i : Fin nd // i.val ∈ ix}, rad :=
        prod_dvd_prod_of_dvd _ _ fun j _ => (hb j).1
    _ = rad ^ Fintype.card {i : Fin nd // i.val ∈ ix} := by rw [prod_const, card_univ]
    _ ∣ rad ^ 4 := pow_dvd_pow _ hcard

/-- **Scaled cell mean**: `rad^4 · cm = (rad^4 / |T|) · Σ_{w∈T} loc w`. -/
theorem sr2lnkrcm_cm_scaled {nd rad : ℕ} (hrad : 0 < rad) {pre : List ℕ}
    (hv : ∀ x ∈ pre, x < rad) {i0 i1 i2 i3 : ℕ} (hnd : ∀ i ∈ [i0, i1, i2, i3], i < nd)
    (loc : List ℕ → ℚ) :
    (rad : ℚ) ^ 4 * (⟨[i0, i1, i2, i3], loc⟩ : Sr2lnkeCell).cm nd rad pre =
      ((rad ^ 4 / (sr2lnkrcmT rad pre [i0, i1, i2, i3]).card : ℕ) : ℚ) *
        ∑ w ∈ sr2lnkrcmT rad pre [i0, i1, i2, i3], loc (sr2lnkrcmL w) := by
  obtain ⟨hd, hpos⟩ := sr2lnkrcm_card_dvd (nd := nd) hrad hv hnd
  rw [(sr2lnkrcm_cm_eq hrad hv hnd loc).1, Nat.cast_div hd (by exact_mod_cast hpos.ne')]
  have : ((sr2lnkrcmT rad pre [i0, i1, i2, i3]).card : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
  push_cast
  field_simp

/-! ## 4. The descriptor form -/

/-- The allowed values of a digit with descriptor `v` (`v < rad`: fixed to `v`; else free). -/
def sr2lnkrcmSv (rad v : ℕ) : Finset ℕ := if v < rad then {v} else range rad

/-- The descriptor of digit `i` under prefix `pre`: its value if fixed, `rad` if free. -/
def sr2lnkrcmD (rad : ℕ) (pre : List ℕ) (i : ℕ) : ℕ :=
  if i < pre.length then pre.getD i 0 else rad

/-- The tuple set of a descriptor (`e₀₁`: positions 0, 1 tied; `e₂₃`: positions 2, 3 tied). -/
def sr2lnkrcmTd (rad v0 v1 v2 v3 : ℕ) (e01 e23 : Bool) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (sr2lnkrcmSv rad v0 ×ˢ sr2lnkrcmSv rad v1 ×ˢ sr2lnkrcmSv rad v2 ×ˢ sr2lnkrcmSv rad v3).filter
    fun w => (e01 = true → w.1 = w.2.1) ∧ (e23 = true → w.2.2.1 = w.2.2.2)

theorem sr2lnkrcm_S_eq {rad : ℕ} {pre : List ℕ} (hv : ∀ x ∈ pre, x < rad) (i : ℕ) :
    sr2lnkrcmS rad pre i = sr2lnkrcmSv rad (sr2lnkrcmD rad pre i) := by
  unfold sr2lnkrcmS sr2lnkrcmSv sr2lnkrcmD
  split
  · rename_i hl
    rw [List.getD_eq_getElem _ _ hl, if_pos (hv _ (List.getElem_mem hl))]
  · rw [if_neg (lt_irrefl _)]

theorem sr2lnkrcm_Sv_lt {rad v x : ℕ} (h : x ∈ sr2lnkrcmSv rad v) : x < rad := by
  unfold sr2lnkrcmSv at h
  split at h
  · rename_i hv; rw [mem_singleton] at h; omega
  · exact mem_range.1 h

/-- **The tuple set of a nested cell** (`{i₀, i₁} ∩ {i₂, i₃} = ∅`) is its descriptor set. -/
theorem sr2lnkrcm_T_eq_Td {rad : ℕ} {pre : List ℕ} (hv : ∀ x ∈ pre, x < rad) {i0 i1 i2 i3 : ℕ}
    (h02 : i0 ≠ i2) (h03 : i0 ≠ i3) (h12 : i1 ≠ i2) (h13 : i1 ≠ i3) :
    sr2lnkrcmT rad pre [i0, i1, i2, i3] =
      sr2lnkrcmTd rad (sr2lnkrcmD rad pre i0) (sr2lnkrcmD rad pre i1) (sr2lnkrcmD rad pre i2)
        (sr2lnkrcmD rad pre i3) (decide (i0 = i1)) (decide (i2 = i3)) := by
  ext ⟨w0, w1, w2, w3⟩
  simp only [sr2lnkrcmT, sr2lnkrcmTd, mem_filter, mem_product, mem_range, ← sr2lnkrcm_S_eq hv,
    decide_eq_true_eq]
  constructor
  · rintro ⟨-, h⟩
    have a0 := h 0
    have a1 := h 1
    have a2 := h 2
    have a3 := h 3
    simp only [sr2lnkrcmL, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      List.getD_cons_zero, List.getD_cons_succ] at a0 a1 a2 a3
    refine ⟨⟨a0.1, a1.1, a2.1, ?_⟩, fun e => ?_, fun e => ?_⟩
    · simpa [sr2lnkrcmL] using a3.1
    · exact a0.2 1 (by simpa using e)
    · simpa [sr2lnkrcmL] using a2.2 3 (by simpa using e)
  · rintro ⟨⟨b0, b1, b2, b3⟩, e01, e23⟩
    have hS : ∀ i x, x ∈ sr2lnkrcmS rad pre i → x < rad := fun i x hx =>
      sr2lnkrcm_Sv_lt (by rwa [sr2lnkrcm_S_eq hv] at hx)
    refine ⟨⟨hS _ _ b0, hS _ _ b1, hS _ _ b2, hS _ _ b3⟩, fun j => ?_⟩
    fin_cases j <;> refine ⟨by simpa [sr2lnkrcmL] using ‹_›, fun k hk => ?_⟩ <;>
      fin_cases k <;> simp_all [sr2lnkrcmL]

/-! ## 5. Dyadic local factors: the table entry -/

/-- **The dyadic table entry**: `rad^4 · 2^E` times the mean of `2^{−⌊u (σ d + O)⌋}` over the
descriptor set. -/
noncomputable def sr2lnkrcmEnt (rad E : ℕ) (u : ℚ) (σ : List ℕ → ℕ) (O v0 v1 v2 v3 : ℕ)
    (e01 e23 : Bool) : ℕ :=
  rad ^ 4 / (sr2lnkrcmTd rad v0 v1 v2 v3 e01 e23).card *
    ∑ w ∈ sr2lnkrcmTd rad v0 v1 v2 v3 e01 e23,
      2 ^ ((E : ℤ) - ⌊u * ((σ (sr2lnkrcmL w) + O : ℕ) : ℚ)⌋).toNat

theorem sr2lnkrcm_dy_scale (u : ℚ) (e E : ℕ) (h : ⌊u * (e : ℚ)⌋ ≤ E) :
    (2 : ℚ) ^ E * sr2lnkprDy u e = ((2 ^ ((E : ℤ) - ⌊u * (e : ℚ)⌋).toNat : ℕ) : ℚ) := by
  unfold sr2lnkprDy
  push_cast
  rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), ← zpow_natCast,
    Int.toNat_of_nonneg (by omega)]
  ring_nf

/-- **The table entry is exact**: `rad^4 · 2^E · cm = Ent` for a nested cell with dyadic local
factor `2^{−⌊u (σ d + O)⌋}`, once `⌊u (σ d + O)⌋ ≤ E` for all `d`. -/
theorem sr2lnkrcm_ent_eq {nd rad : ℕ} (hrad : 0 < rad) {pre : List ℕ} (hv : ∀ x ∈ pre, x < rad)
    {i0 i1 i2 i3 : ℕ} (hnd : ∀ i ∈ [i0, i1, i2, i3], i < nd)
    (h02 : i0 ≠ i2) (h03 : i0 ≠ i3) (h12 : i1 ≠ i2) (h13 : i1 ≠ i3)
    (u : ℚ) (σ : List ℕ → ℕ) (O E : ℕ)
    (hE : ∀ d, ⌊u * ((σ d + O : ℕ) : ℚ)⌋ ≤ E) :
    (rad : ℚ) ^ 4 * 2 ^ E *
        (⟨[i0, i1, i2, i3], fun d => sr2lnkprDy u (σ d + O)⟩ : Sr2lnkeCell).cm nd rad pre =
      (sr2lnkrcmEnt rad E u σ O (sr2lnkrcmD rad pre i0) (sr2lnkrcmD rad pre i1)
        (sr2lnkrcmD rad pre i2) (sr2lnkrcmD rad pre i3) (decide (i0 = i1))
        (decide (i2 = i3)) : ℚ) := by
  rw [mul_right_comm, sr2lnkrcm_cm_scaled hrad hv hnd, sr2lnkrcm_T_eq_Td hv h02 h03 h12 h13]
  unfold sr2lnkrcmEnt
  rw [Nat.cast_mul, mul_assoc, sum_mul, Nat.cast_sum]
  congr 1
  refine sum_congr rfl fun w _ => ?_
  rw [mul_comm, sr2lnkrcm_dy_scale u _ E (hE _)]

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
# W16(d) nested kind RAM: the integer form of the estimator (`ModSr2LayNestedKindRamCt`)

Pure math. It turns
`(sr2lnkesData …).pe nd rad pre` into the integer fraction engine `sr2lnkreVal`
(ModSr2LayNestedKindRamEf):

* Integer weights: `sr2lnkesPw N x = PN/PD` (`sr2lnkrct_pw`), `WD · sr2lnkesWt = WN`
  (`sr2lnkrct_wt`) with `WD = 2^pc · PD(x₁) PD(x₂) PD(x₃)`. It depends on the test only, not on
  the pair.
* The cell entry of pair `k` at block `β` (`sr2lnkrctEnt`), i.e. `sr2lnkrcmEnt` at the four digit
  indices `ι_β(λ), ι_β(x₂), φ_β(λ), φ_β(x₂)`. **`sr2lnkrct_cell`**: `rad^4 2^E · cm = Ent`.
* `sr2lnkrctA … p α pre = Σ_{pairs k of population p} WN(k) · Π_{β} Ent(k, β, pre)`, an integer.
  **`sr2lnkrct_test`**: `WD_p (rad^4 2^E)^{#blocks} · testCm = A`.
* **`sr2lnkrct_pe_eq`**: `pe nd rad pre = sr2lnkreVal 1 (nA + 1) f nA` with
  `f i = sr2lnkrePair (A (i/K) (i%K) pre) (A (i/K) (i%K) [])`, for valid prefixes, given
  `⌊u (σ + O)⌋ ≤ E` at every cell (`Sr2lnkrctEAll`).
-/

set_option linter.deprecated false

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Integer weights -/

/-- Numerator of `sr2lnkesPw N x`. -/
noncomputable def sr2lnkrctPN (N : ℕ) (x : ℚ) : ℕ :=
  if 0 ≤ x then 2 ^ ⌈x * ((Nat.log2 N : ℚ) + 1)⌉₊ else 1

/-- Denominator of `sr2lnkesPw N x`. -/
noncomputable def sr2lnkrctPD (N : ℕ) (x : ℚ) : ℕ :=
  if 0 ≤ x then 1 else 2 ^ ⌊-x * Nat.log2 N⌋₊

theorem sr2lnkrct_PD_pos (N : ℕ) (x : ℚ) : 0 < sr2lnkrctPD N x := by
  unfold sr2lnkrctPD; split_ifs <;> positivity

theorem sr2lnkrct_pw (N : ℕ) (x : ℚ) :
    sr2lnkesPw N x = (sr2lnkrctPN N x : ℚ) / sr2lnkrctPD N x := by
  unfold sr2lnkesPw sr2lnkrctPN sr2lnkrctPD
  split_ifs <;> push_cast <;> simp [div_eq_mul_inv]

/-- The three child-rate exponents of the weight of population `p`. -/
noncomputable def sr2lnkrctX1 (S : Sr2NodeSpec) (L : Sr2LaySpec) (N : ℕ) (es : List ℕ) (p : ℕ) :
    ℚ :=
  (sr2stChild S L N es [] p false).A + (sr2stChild S L N es [] p false).B +
    (sr2stChild S L N es [] p false).R

noncomputable def sr2lnkrctX2 (S : Sr2NodeSpec) (L : Sr2LaySpec) (N : ℕ) (es : List ℕ) (p : ℕ) :
    ℚ :=
  (sr2stChild S L N es [] p false).A + (sr2stChild S L N es [] p false).B

noncomputable def sr2lnkrctX3 (S : Sr2NodeSpec) (L : Sr2LaySpec) (N : ℕ) (es : List ℕ) (p : ℕ) :
    ℚ :=
  (sr2stChild S L N es [] p false).A

/-- The weight denominator of population `p` (pair-independent). -/
noncomputable def sr2lnkrctWD (S : Sr2NodeSpec) (L : Sr2LaySpec) (N : ℕ) (es : List ℕ)
    (p pc : ℕ) : ℕ :=
  2 ^ pc * sr2lnkrctPD N (sr2lnkrctX1 S L N es p) * sr2lnkrctPD N (sr2lnkrctX2 S L N es p) *
    sr2lnkrctPD N (sr2lnkrctX3 S L N es p)

/-- The integer weight numerator. -/
noncomputable def sr2lnkrctWN (S : Sr2NodeSpec) (L : Sr2LaySpec) (N : ℕ) (es : List ℕ)
    (p q pc r m : ℕ) : ℕ :=
  sr2lnkrctPN N (sr2lnkrctX1 S L N es p) * 2 ^ q * sr2lnkrctPD N (sr2lnkrctX2 S L N es p) *
      sr2lnkrctPD N (sr2lnkrctX3 S L N es p) +
    sr2lnkrctPN N (sr2lnkrctX2 S L N es p) * 2 ^ q * r * 2 ^ pc *
      sr2lnkrctPD N (sr2lnkrctX1 S L N es p) * sr2lnkrctPD N (sr2lnkrctX3 S L N es p) +
    sr2lnkrctPN N (sr2lnkrctX3 S L N es p) * m * 2 ^ pc *
      sr2lnkrctPD N (sr2lnkrctX1 S L N es p) * sr2lnkrctPD N (sr2lnkrctX2 S L N es p)

theorem sr2lnkrct_WD_pos (S : Sr2NodeSpec) (L : Sr2LaySpec) (N : ℕ) (es : List ℕ) (p pc : ℕ) :
    0 < sr2lnkrctWD S L N es p pc := by
  unfold sr2lnkrctWD
  have := sr2lnkrct_PD_pos N
  have h1 := this (sr2lnkrctX1 S L N es p)
  have h2 := this (sr2lnkrctX2 S L N es p)
  have h3 := this (sr2lnkrctX3 S L N es p)
  positivity

/-- **Integer weights**: `WD · wt = WN`. -/
theorem sr2lnkrct_wt (S : Sr2NodeSpec) (L : Sr2LaySpec) (N : ℕ) (es : List ℕ) (p q pc r m : ℕ) :
    (sr2lnkrctWD S L N es p pc : ℚ) * sr2lnkesWt S L N es p q pc r m =
      sr2lnkrctWN S L N es p q pc r m := by
  have h1 := sr2lnkrct_PD_pos N (sr2lnkrctX1 S L N es p)
  have h2 := sr2lnkrct_PD_pos N (sr2lnkrctX2 S L N es p)
  have h3 := sr2lnkrct_PD_pos N (sr2lnkrctX3 S L N es p)
  have e : sr2lnkesWt S L N es p q pc r m =
      sr2lnkesPw N (sr2lnkrctX1 S L N es p) * 2 ^ q / 2 ^ pc +
        sr2lnkesPw N (sr2lnkrctX2 S L N es p) * 2 ^ q * r +
        sr2lnkesPw N (sr2lnkrctX3 S L N es p) * m := rfl
  rw [e, sr2lnkrct_pw, sr2lnkrct_pw, sr2lnkrct_pw]
  unfold sr2lnkrctWD sr2lnkrctWN
  have h1' : (sr2lnkrctPD N (sr2lnkrctX1 S L N es p) : ℚ) ≠ 0 := by exact_mod_cast h1.ne'
  have h2' : (sr2lnkrctPD N (sr2lnkrctX2 S L N es p) : ℚ) ≠ 0 := by exact_mod_cast h2.ne'
  have h3' : (sr2lnkrctPD N (sr2lnkrctX3 S L N es p) : ℚ) ≠ 0 := by exact_mod_cast h3.ne'
  push_cast
  field_simp

/-! ## 2. Products over blocks -/

theorem sr2lnkrct_prod_scale {α : Type*} (c : ℚ) (f : α → ℚ) (g : α → ℕ) :
    ∀ l : List α, (∀ x ∈ l, c * f x = g x) →
      c ^ l.length * (l.map f).prod = ((l.map g).prod : ℕ)
  | [], _ => by simp
  | x :: l, h => by
    simp only [List.length_cons, List.map_cons, List.prod_cons, Nat.cast_mul]
    rw [← sr2lnkrct_prod_scale c f g l fun y hy => h y (List.mem_cons_of_mem _ hy),
      ← h x List.mem_cons_self, pow_succ]
    ring

/-! ## 3. Cells of a pair -/

section Cells

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Y : Sr2lnkdSplit Γ) (t : ℕ)

theorem sr2lnkrct_iota_lt {s g c : ℕ} (hs : s < t) (hg : g < sr2lnklG ent) (hc : c < Γ.Kc)
    (x : ℕ) : Y.ιIx t s g c x < Y.nBlk t * Y.nTag t :=
  sr2lnkf_mul_add_lt (sr2lnkec_bIx_lt Y hs hg hc) (sr2lnkec_tagIx_lt Y t x)

theorem sr2lnkrct_phi_ge (s g c x : ℕ) : Y.nBlk t * Y.nTag t ≤ Y.φIx t s g c x := by
  unfold Sr2lnkdSplit.φIx; omega

theorem sr2lnkrct_phi_lt {s g c : ℕ} (hs : s < t) (hg : g < sr2lnklG ent) (hc : c < Γ.Kc)
    (x : ℕ) : Y.φIx t s g c x < Y.nd t := by
  have h := sr2lnkf_mul_add_lt (sr2lnkec_bIx_lt Y hs hg hc) (sr2lnkec_famIx_lt Y t x)
  unfold Sr2lnkdSplit.φIx Sr2lnkdSplit.nd
  rw [Nat.mul_add]
  omega

/-- **The cell entry** of pair `k` at block `β` under prefix `pre`. -/
noncomputable def sr2lnkrctEnt (L : Sr2LaySpec) (rad E p α : ℕ) (k : Bool × ℕ × ℕ)
    (pre : List ℕ) (β : ℕ × ℕ × ℕ) : ℕ :=
  sr2lnkrcmEnt rad E (sr2lnkprU L p α β.2.1) (sr2lnkprSc Y k β) (sr2lnkprO Y t k β)
    (sr2lnkrcmD rad pre (Y.ιIx t β.1 β.2.1 β.2.2 k.2.1))
    (sr2lnkrcmD rad pre (Y.ιIx t β.1 β.2.1 β.2.2 (sr2lnkprX2 Y t k)))
    (sr2lnkrcmD rad pre (Y.φIx t β.1 β.2.1 β.2.2 k.2.1))
    (sr2lnkrcmD rad pre (Y.φIx t β.1 β.2.1 β.2.2 (sr2lnkprX2 Y t k)))
    (decide (Y.ιIx t β.1 β.2.1 β.2.2 k.2.1 = Y.ιIx t β.1 β.2.1 β.2.2 (sr2lnkprX2 Y t k)))
    (decide (Y.φIx t β.1 β.2.1 β.2.2 k.2.1 = Y.φIx t β.1 β.2.1 β.2.2 (sr2lnkprX2 Y t k)))

/-- The exponent cap `E` bounds every dyadic exponent of pair `k` at block `β`. -/
def Sr2lnkrctEOK (L : Sr2LaySpec) (E p α : ℕ) (k : Bool × ℕ × ℕ) (β : ℕ × ℕ × ℕ) : Prop :=
  ∀ d, ⌊sr2lnkprU L p α β.2.1 * ((sr2lnkprSc Y k β d + sr2lnkprO Y t k β : ℕ) : ℚ)⌋ ≤ E

/-- **Cell entries are exact.** -/
theorem sr2lnkrct_cell (L : Sr2LaySpec) {rad : ℕ} (hrad : 0 < rad) {pre : List ℕ}
    (hv : ∀ x ∈ pre, x < rad) (E p α : ℕ) (k : Bool × ℕ × ℕ) {β : ℕ × ℕ × ℕ}
    (hβ : β ∈ sr2lnkecBlocks Γ t) (hE : Sr2lnkrctEOK Y t L E p α k β) :
    (rad : ℚ) ^ 4 * 2 ^ E * (⟨sr2lnkecIx Y t β k.2.1 (sr2lnkprX2 Y t k),
        sr2lnkprLoc Y t L p α k β⟩ : Sr2lnkeCell).cm (Y.nd t) rad pre =
      (sr2lnkrctEnt Y t L rad E p α k pre β : ℚ) := by
  obtain ⟨hs, hg, hc⟩ := (sr2lnkec_mem_blocks Γ).1 hβ
  have hc' := lt_of_lt_of_le hc (Γ.ks_le _)
  have a1 := sr2lnkrct_iota_lt Y t hs hg hc' k.2.1
  have a2 := sr2lnkrct_iota_lt Y t hs hg hc' (sr2lnkprX2 Y t k)
  have b1 := sr2lnkrct_phi_ge Y t β.1 β.2.1 β.2.2 k.2.1
  have b2 := sr2lnkrct_phi_ge Y t β.1 β.2.1 β.2.2 (sr2lnkprX2 Y t k)
  have c1 := sr2lnkrct_phi_lt Y t hs hg hc' k.2.1
  have c2 := sr2lnkrct_phi_lt Y t hs hg hc' (sr2lnkprX2 Y t k)
  have hnd : Y.nBlk t * Y.nTag t ≤ Y.nd t := by
    unfold Sr2lnkdSplit.nd; rw [Nat.mul_add]; omega
  exact sr2lnkrcm_ent_eq hrad hv (by
      intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> omega)
    (by omega) (by omega) (by omega) (by omega) _ _ _ E hE

/-- **The exponent cap from block constants**: `⌈|u_g|⌉ (fT g + oT g) ≤ E` suffices
(`σ ≤ fT g`, `O ≤ oT g`). -/
theorem sr2lnkrct_eok (L : Sr2LaySpec) (E p α : ℕ) (k : Bool × ℕ × ℕ) {β : ℕ × ℕ × ℕ}
    (hβ : β ∈ sr2lnkecBlocks Γ t)
    (hE : ⌈|sr2lnkprU L p α β.2.1|⌉₊ * (Γ.fT β.2.1 + Γ.oT β.2.1) ≤ E) :
    Sr2lnkrctEOK Y t L E p α k β := by
  obtain ⟨hs, hg, hc⟩ := (sr2lnkec_mem_blocks Γ).1 hβ
  intro d
  have hSc : sr2lnkprSc Y k β d ≤ Γ.fT β.2.1 := by
    unfold sr2lnkprSc sr2lnkecSigOut sr2lnkecSigIn
    split
    · exact (card_le_card sdiff_subset).trans (sr2lnTgt_card _ _).le
    · exact (card_le_card sdiff_subset).trans (sr2lnTgt_card _ _).le
  have hO : sr2lnkprO Y t k β ≤ Γ.oT β.2.1 := by
    unfold sr2lnkprO
    rw [sr2lnkbr_part_sdiff, sr2lnkbr_part_tgtO Γ (sr2lnkprFp0 Γ) hs hg hc]
    refine (card_le_card sdiff_subset).trans (card_image_le.trans ?_)
    rw [sr2lnkbr_tf_card (by omega)]
  set e := sr2lnkprSc Y k β d + sr2lnkprO Y t k β
  have he : e ≤ Γ.fT β.2.1 + Γ.oT β.2.1 := by omega
  set u := sr2lnkprU L p α β.2.1
  have h1 : u * (e : ℚ) ≤ (⌈|u|⌉₊ : ℚ) * (Γ.fT β.2.1 + Γ.oT β.2.1 : ℕ) := by
    have hu : u ≤ (⌈|u|⌉₊ : ℚ) := (le_abs_self u).trans (Nat.le_ceil _)
    have he' : (e : ℚ) ≤ (Γ.fT β.2.1 + Γ.oT β.2.1 : ℕ) := by exact_mod_cast he
    have hc0 : (0 : ℚ) ≤ ⌈|u|⌉₊ := Nat.cast_nonneg _
    have he0 : (0 : ℚ) ≤ e := Nat.cast_nonneg _
    calc u * (e : ℚ) ≤ (⌈|u|⌉₊ : ℚ) * e := mul_le_mul_of_nonneg_right hu he0
      _ ≤ _ := mul_le_mul_of_nonneg_left he' hc0
  have h2 : ((⌈|u|⌉₊ * (Γ.fT β.2.1 + Γ.oT β.2.1) : ℕ) : ℚ) ≤ (E : ℚ) := by exact_mod_cast hE
  have h3 := Int.floor_le (u * (e : ℚ))
  push_cast at h2
  have : ((⌊u * (e : ℚ)⌋ : ℤ) : ℚ) ≤ ((E : ℤ) : ℚ) := by push_cast; push_cast at h1; linarith
  exact_mod_cast this

end Cells

/-! ## 4. Tests -/

section Tests

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Y : Sr2lnkdSplit Γ) (t : ℕ)

/-- The integer weight numerator of pair `k`. -/
noncomputable def sr2lnkrctWk (S : Sr2NodeSpec) (L : Sr2LaySpec) (N : ℕ) (es : List ℕ)
    {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
    (p : ℕ) (k : Bool × ℕ × ℕ) : ℕ :=
  sr2lnkrctWN S L N es p (sr2lnkesQB Y t k) (sr2lnkbrPc Γ t) (numR / Γ.PV t + 1)
    (sr2lnkprMass Γ t inst π k.2.1)

/-- **The scaled test value**: `Σ_{pairs k of population p} WN(k) · Π_β Ent(k, β, pre)`. -/
noncomputable def sr2lnkrctA (S : Sr2NodeSpec) (L : Sr2LaySpec) (N : ℕ) (es : List ℕ)
    {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
    (pIn pOut rad E p α : ℕ) (pre : List ℕ) : ℕ :=
  (((sr2lnktPairs Γ t (sr2lnktYOf Y t (sr2lnkprFp0 Γ))).filter fun k =>
      decide (sr2lnkprPop pIn pOut k = p)).map fun k =>
    sr2lnkrctWk Y t S L N es inst π p k *
      ((sr2lnkecBlocks Γ t).map (sr2lnkrctEnt Y t L rad E p α k pre)).prod).sum

/-- The per-test scale `WD_p · (rad^4 2^E)^{#blocks}`. -/
noncomputable def sr2lnkrctM (S : Sr2NodeSpec) (L : Sr2LaySpec) (N : ℕ) (es : List ℕ)
    (rad E p : ℕ) : ℕ :=
  sr2lnkrctWD S L N es p (sr2lnkbrPc Γ t) * (rad ^ 4 * 2 ^ E) ^ (sr2lnkecBlocks Γ t).length

theorem sr2lnkrct_M_pos (S : Sr2NodeSpec) (L : Sr2LaySpec) (N : ℕ) (es : List ℕ) {rad : ℕ}
    (hrad : 0 < rad) (E p : ℕ) : 0 < sr2lnkrctM (Γ := Γ) t S L N es rad E p := by
  unfold sr2lnkrctM
  have := sr2lnkrct_WD_pos S L N es p (sr2lnkbrPc Γ t)
  positivity

/-- The exponent cap holds at every pair and real block. -/
def Sr2lnkrctEAll (L : Sr2LaySpec) (E p α : ℕ) : Prop :=
  ∀ k ∈ sr2lnktPairs Γ t (sr2lnktYOf Y t (sr2lnkprFp0 Γ)), ∀ β ∈ sr2lnkecBlocks Γ t,
    Sr2lnkrctEOK Y t L E p α k β

/-- **The scaled test**: `M_p · testCm = A`. -/
theorem sr2lnkrct_test (S : Sr2NodeSpec) (L : Sr2LaySpec) (N : ℕ) (es : List ℕ)
    {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
    (pIn pOut : ℕ) {rad : ℕ} (hrad : 0 < rad) {pre : List ℕ} (hv : ∀ x ∈ pre, x < rad)
    (E p α : ℕ) (hE : Sr2lnkrctEAll Y t L E p α) :
    (sr2lnkrctM (Γ := Γ) t S L N es rad E p : ℚ) *
        sr2lnkeTestCm ((sr2lnkesTst Y t S L N es inst π pIn pOut p α).map fun e =>
          sr2lnkecTerm Y t e.1 e.2.1 e.2.2.1 e.2.2.2) (Y.nd t) rad pre =
      (sr2lnkrctA Y t S L N es inst π pIn pOut rad E p α pre : ℚ) := by
  unfold sr2lnkeTestCm sr2lnkrctA sr2lnkesTst
  rw [Nat.cast_list_sum, ← List.sum_map_mul_left]
  simp only [List.map_map]
  congr 1
  refine List.map_congr_left fun k hk => ?_
  have hk' := (List.mem_filter.1 hk).1
  have hprod := sr2lnkrct_prod_scale ((rad : ℚ) ^ 4 * 2 ^ E)
    (fun β => (⟨sr2lnkecIx Y t β k.2.1 (sr2lnkprX2 Y t k), sr2lnkprLoc Y t L p α k β⟩ :
      Sr2lnkeCell).cm (Y.nd t) rad pre)
    (sr2lnkrctEnt Y t L rad E p α k pre) (sr2lnkecBlocks Γ t)
    fun β hβ => sr2lnkrct_cell Y t L hrad hv E p α k hβ (hE k hk' β hβ)
  simp only [Function.comp_apply, Sr2lnkeTerm.cm, sr2lnkecTerm, List.map_map]
  unfold sr2lnkrctM sr2lnkrctWk
  rw [Nat.cast_mul (sr2lnkrctWN _ _ _ _ _ _ _ _ _), ← sr2lnkrct_wt, ← hprod]
  simp only [Function.comp_def]
  push_cast
  ring

/-- **The estimator in integer form.** -/
theorem sr2lnkrct_pe_eq (S : Sr2NodeSpec) (L : Sr2LaySpec) (N : ℕ) (es : List ℕ)
    {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
    (pIn pOut : ℕ) {rad : ℕ} (hrad : 0 < rad) {pre : List ℕ} (hv : ∀ x ∈ pre, x < rad) (E : ℕ)
    (hE : ∀ i < L.np * sr2lnkesK L,
      Sr2lnkrctEAll Y t L E (i / sr2lnkesK L) (i % sr2lnkesK L)) :
    (sr2lnkesData Y t S L N es inst π pIn pOut).pe (Y.nd t) rad pre =
      sr2lnkreVal 1 (1 * (L.np * sr2lnkesK L) + 1)
        (fun i => sr2lnkrePair
          (sr2lnkrctA Y t S L N es inst π pIn pOut rad E (i / sr2lnkesK L) (i % sr2lnkesK L) pre)
          (sr2lnkrctA Y t S L N es inst π pIn pOut rad E (i / sr2lnkesK L) (i % sr2lnkesK L) []))
        (L.np * sr2lnkesK L) := by
  refine sr2lnkre_pe_eq (sr2lnkesData Y t S L N es inst π pIn pOut) (Y.nd t) rad pre _
    (fun i => sr2lnkre_pair_pos _ _) ?_
  intro i hi
  have hi' : i < L.np * sr2lnkesK L := hi
  have hM := sr2lnkrct_M_pos (Γ := Γ) t S L N es hrad E (i / sr2lnkesK L)
  have hM' : (sr2lnkrctM (Γ := Γ) t S L N es rad E (i / sr2lnkesK L) : ℚ) ≠ 0 := by
    exact_mod_cast hM.ne'
  rw [← sr2lnkre_pair hM]
  have h1 := sr2lnkrct_test Y t S L N es inst π pIn pOut hrad hv E _ _ (hE i hi')
  have h0 := sr2lnkrct_test Y t S L N es inst π pIn pOut hrad
    (fun _ h => absurd h List.not_mem_nil) E _ _ (hE i hi')
  rw [← h1, ← h0, mul_div_cancel_left₀ _ hM', mul_div_cancel_left₀ _ hM']
  rfl

end Tests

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
# W16(d) nested kind RAM: the flattened cell table (`ModSr2LayNestedKindRamTb`)

Pure math.

* Mixed-radix codes: `sr2lnkrtbEnc rs ds = d₀ + r₀ (d₁ + r₁ (…))` and `sr2lnkrtbDec`, with
  `sr2lnkrtb_dec_enc` and `sr2lnkrtb_enc_lt` (`< Π rs`).
* The key of a cell `sr2lnkrtbKey` has digits (least significant first)
  `[e₂₃, e₀₁, v₃, v₂, v₁, v₀, O, b, g, α, p]` and radices
  `sr2lnkrtbRs np K G OB rad = [2, 2, R, R, R, R, OB+1, 2, G, K, np]` (`R = rad + 1`).
* The table `sr2lnkrtbList … = (range (Π rs)).map sr2lnkrtbTab` holds constants of
  `(L, Γ, Y, rad, E)`. **`sr2lnkrtb_ent`**: `sr2lnkrctEnt Y t L rad E p α k pre β` is the table entry
  at the key of `(p, α, g, k.1, O, descriptors, ties)`, given `p < np`, `α < K`, `g < G`,
  `O ≤ OB` and a valid prefix.
-/

set_option linter.deprecated false

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Mixed-radix codes -/

/-- Mixed-radix encoding (least significant digit first). -/
def sr2lnkrtbEnc : List ℕ → List ℕ → ℕ
  | r :: rs, d :: ds => d + r * sr2lnkrtbEnc rs ds
  | _, _ => 0

/-- Mixed-radix decoding. -/
def sr2lnkrtbDec : List ℕ → ℕ → List ℕ
  | [], _ => []
  | r :: rs, x => x % r :: sr2lnkrtbDec rs (x / r)

theorem sr2lnkrtb_dec_enc : ∀ (rs ds : List ℕ), List.Forall₂ (· < ·) ds rs →
    sr2lnkrtbDec rs (sr2lnkrtbEnc rs ds) = ds
  | [], [], _ => rfl
  | r :: rs, d :: ds, h => by
    obtain ⟨hd, h'⟩ := List.forall₂_cons.1 h
    have hr : 0 < r := lt_of_le_of_lt (Nat.zero_le _) hd
    simp only [sr2lnkrtbEnc, sr2lnkrtbDec]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd, Nat.add_mul_div_left _ _ hr,
      Nat.div_eq_of_lt hd, zero_add, sr2lnkrtb_dec_enc rs ds h']

theorem sr2lnkrtb_enc_lt : ∀ (rs ds : List ℕ), List.Forall₂ (· < ·) ds rs →
    sr2lnkrtbEnc rs ds < rs.prod
  | [], [], _ => by simp [sr2lnkrtbEnc]
  | r :: rs, d :: ds, h => by
    obtain ⟨hd, h'⟩ := List.forall₂_cons.1 h
    have ih := sr2lnkrtb_enc_lt rs ds h'
    simp only [sr2lnkrtbEnc, List.prod_cons]
    calc d + r * sr2lnkrtbEnc rs ds < r + r * sr2lnkrtbEnc rs ds := by omega
      _ = r * (sr2lnkrtbEnc rs ds + 1) := by ring
      _ ≤ r * rs.prod := Nat.mul_le_mul_left _ ih

/-! ## 2. The cell table -/

/-- The radices of a cell key. -/
def sr2lnkrtbRs (np K G OB rad : ℕ) : List ℕ :=
  [2, 2, rad + 1, rad + 1, rad + 1, rad + 1, OB + 1, 2, G, K, np]

/-- The key of a cell. -/
def sr2lnkrtbKey (np K G OB rad p α g b O v0 v1 v2 v3 : ℕ) (e01 e23 : Bool) : ℕ :=
  sr2lnkrtbEnc (sr2lnkrtbRs np K G OB rad)
    [if e23 then 1 else 0, if e01 then 1 else 0, v3, v2, v1, v0, O, b, g, α, p]

section

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Y : Sr2lnkdSplit Γ)

/-- The table entry at the digits `d` of a key. -/
noncomputable def sr2lnkrtbF (L : Sr2LaySpec) (rad E : ℕ) (d : List ℕ) : ℕ :=
  sr2lnkrcmEnt rad E (sr2lnkprU L (d.getD 10 0) (d.getD 9 0) (d.getD 8 0))
    (if d.getD 7 0 = 1 then sr2lnkecSigOut (Γ.fT (d.getD 8 0)) (Y.bW (d.getD 8 0)) (Y.fW (d.getD 8 0))
      else sr2lnkecSigIn (Γ.fT (d.getD 8 0)) (Y.bW (d.getD 8 0)) (Y.fW (d.getD 8 0)))
    (d.getD 6 0) (d.getD 5 0) (d.getD 4 0) (d.getD 3 0) (d.getD 2 0)
    (decide (d.getD 1 0 = 1)) (decide (d.getD 0 0 = 1))

/-- The table value at a code. -/
noncomputable def sr2lnkrtbTab (L : Sr2LaySpec) (np K G OB rad E i : ℕ) : ℕ :=
  sr2lnkrtbF Y L rad E (sr2lnkrtbDec (sr2lnkrtbRs np K G OB rad) i)

/-- **The cell table** (a program constant). -/
noncomputable def sr2lnkrtbList (L : Sr2LaySpec) (np K G OB rad E : ℕ) : List ℕ :=
  (List.range (sr2lnkrtbRs np K G OB rad).prod).map (sr2lnkrtbTab Y L np K G OB rad E)

theorem sr2lnkrtb_key_lt {np K G OB rad p α g b O v0 v1 v2 v3 : ℕ} {e01 e23 : Bool}
    (hp : p < np) (hα : α < K) (hg : g < G) (hb : b < 2) (hO : O ≤ OB) (h0 : v0 ≤ rad)
    (h1 : v1 ≤ rad) (h2 : v2 ≤ rad) (h3 : v3 ≤ rad) :
    List.Forall₂ (· < ·) [if e23 then 1 else 0, if e01 then 1 else 0, v3, v2, v1, v0, O, b, g, α, p]
      (sr2lnkrtbRs np K G OB rad) := by
  unfold sr2lnkrtbRs
  simp only [List.forall₂_cons, List.Forall₂.nil, and_true]
  refine ⟨by split <;> omega, by split <;> omega, by omega, by omega, by omega, by omega, by omega,
    hb, hg, hα, hp⟩

/-- **Reading the table**: the entry at a key. -/
theorem sr2lnkrtb_get (L : Sr2LaySpec) {np K G OB rad E p α g b O v0 v1 v2 v3 : ℕ}
    {e01 e23 : Bool} (hp : p < np) (hα : α < K) (hg : g < G) (hb : b < 2) (hO : O ≤ OB)
    (h0 : v0 ≤ rad) (h1 : v1 ≤ rad) (h2 : v2 ≤ rad) (h3 : v3 ≤ rad) :
    ∃ h : sr2lnkrtbKey np K G OB rad p α g b O v0 v1 v2 v3 e01 e23 <
        (sr2lnkrtbList Y L np K G OB rad E).length,
      (sr2lnkrtbList Y L np K G OB rad E)[sr2lnkrtbKey np K G OB rad p α g b O v0 v1 v2 v3 e01 e23]
        = sr2lnkrcmEnt rad E (sr2lnkprU L p α g)
          (if b = 1 then sr2lnkecSigOut (Γ.fT g) (Y.bW g) (Y.fW g)
            else sr2lnkecSigIn (Γ.fT g) (Y.bW g) (Y.fW g)) O v0 v1 v2 v3 e01 e23 := by
  have hk := sr2lnkrtb_key_lt (e01 := e01) (e23 := e23) hp hα hg hb hO h0 h1 h2 h3
  have hlt := sr2lnkrtb_enc_lt _ _ hk
  refine ⟨by simpa [sr2lnkrtbList, sr2lnkrtbKey] using hlt, ?_⟩
  simp only [sr2lnkrtbList, List.getElem_map, List.getElem_range]
  unfold sr2lnkrtbTab sr2lnkrtbKey
  rw [sr2lnkrtb_dec_enc _ _ hk]
  unfold sr2lnkrtbF
  cases e01 <;> cases e23 <;> simp

/-- The descriptor of a digit is at most `rad`. -/
theorem sr2lnkrtb_D_le {rad : ℕ} {pre : List ℕ} (hv : ∀ x ∈ pre, x < rad) (i : ℕ) :
    sr2lnkrcmD rad pre i ≤ rad := by
  unfold sr2lnkrcmD
  split
  · rename_i h; rw [List.getD_eq_getElem _ _ h]; exact (hv _ (List.getElem_mem h)).le
  · exact le_rfl

/-- **The cell entry of a pair is a table entry.** -/
theorem sr2lnkrtb_ent (t : ℕ) (L : Sr2LaySpec) {np K G OB rad E p α : ℕ} {pre : List ℕ}
    (hv : ∀ x ∈ pre, x < rad) (k : Bool × ℕ × ℕ) (β : ℕ × ℕ × ℕ) (hp : p < np) (hα : α < K)
    (hg : β.2.1 < G) (hO : sr2lnkprO Y t k β ≤ OB) :
    ∃ h, (sr2lnkrtbList Y L np K G OB rad E)[sr2lnkrtbKey np K G OB rad p α β.2.1
        (if k.1 then 1 else 0) (sr2lnkprO Y t k β)
        (sr2lnkrcmD rad pre (Y.ιIx t β.1 β.2.1 β.2.2 k.2.1))
        (sr2lnkrcmD rad pre (Y.ιIx t β.1 β.2.1 β.2.2 (sr2lnkprX2 Y t k)))
        (sr2lnkrcmD rad pre (Y.φIx t β.1 β.2.1 β.2.2 k.2.1))
        (sr2lnkrcmD rad pre (Y.φIx t β.1 β.2.1 β.2.2 (sr2lnkprX2 Y t k)))
        (decide (Y.ιIx t β.1 β.2.1 β.2.2 k.2.1 = Y.ιIx t β.1 β.2.1 β.2.2 (sr2lnkprX2 Y t k)))
        (decide (Y.φIx t β.1 β.2.1 β.2.2 k.2.1 = Y.φIx t β.1 β.2.1 β.2.2 (sr2lnkprX2 Y t k)))]'h =
      sr2lnkrctEnt Y t L rad E p α k pre β := by
  obtain ⟨h, he⟩ := sr2lnkrtb_get Y L (E := E) hp hα hg
    (by split <;> omega : (if k.1 then 1 else 0) < 2) hO (sr2lnkrtb_D_le hv _)
    (sr2lnkrtb_D_le hv _) (sr2lnkrtb_D_le hv _) (sr2lnkrtb_D_le hv _)
    (e01 := decide (Y.ιIx t β.1 β.2.1 β.2.2 k.2.1 = Y.ιIx t β.1 β.2.1 β.2.2 (sr2lnkprX2 Y t k)))
    (e23 := decide (Y.φIx t β.1 β.2.1 β.2.2 k.2.1 = Y.φIx t β.1 β.2.1 β.2.2 (sr2lnkprX2 Y t k)))
  refine ⟨h, he.trans ?_⟩
  unfold sr2lnkrctEnt
  congr 1
  unfold sr2lnkprSc
  cases k.1 <;> simp

end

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
# Nested kind RAM, edge writer: expression procedures for the shells (`ModSr2LayNestedKindRamEdRx`)

Prefix `sr2lnkrtEdRx`. **`sr2lnkrtEdRx_meets`**: an expression procedure `sr2lnkrexBody`
(ModSr2LayNestedKindRamPeEx) called on natural-number arguments returns the value of a
`Sr2lnkrexG` judgement (ModSr2LayNestedKindRamPeExG) and keeps every cell below its block `PB`.
This is the form of the value hypotheses of the shells in ModSr2LayNestedKindRamEdRv.
`sr2lnkrtEdRx_rd`: the memory the expression sees agrees with `μ` below `PB`.
-/

namespace APSPResearch.Modular.SharedRows

open Light


theorem sr2lnkrtEdRx_map (args : List ℕ) :
    (args.map fun a : ℕ => (a : ℤ)).map Int.toNat = args := by
  simp [List.map_map, Function.comp_def]

set_option maxHeartbeats 1000000 in
/-- `sr2lnkrex_meets` with the full frame: every cell outside the block `[PB, PB + D)` is kept. -/
theorem sr2lnkrtEdRx_meetsZ {lim : Limits} {P : Program} {dp p na pb iDiv iPow iLog PB D : ℕ}
    {e : Sr2lnkrexE} (hp : P[p]? = some (sr2lnkrexBody na pb iDiv iPow iLog e))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {args : List ℤ} {μ : ℕ → ℤ}
    (hlen : args.length = na) (hpb : pb < na) (hPB : args.getD pb 0 = (PB : ℤ))
    (hD : na + sr2lnkrexDep e ≤ D) (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hd : dp < lim.depth) (hnn : ∀ a ∈ args, 0 ≤ a)
    (hok : sr2lnkrexOk lim.word lim.space PB D (sr2lnkrtEdIn PB args μ) e
      (args.map Int.toNat)) :
    Meets lim P p dp args μ
      (10 * na + sr2lnkrexT (sr2lnkrtEdIn PB args μ) e (args.map Int.toNat) + 10)
      fun res μ' => res = (sr2lnkrexEv (sr2lnkrtEdIn PB args μ) e (args.map Int.toNat) : ℤ) ∧
        ∀ a, (a < PB ∨ PB + D ≤ a) → μ' a = μ a := by
  subst hlen
  set μ0 := sr2lnkrtEdIn PB args μ with hμ0
  have hR := sr2lnkrex_rel_args (PB := PB) (μ := μ) hnn
  have hsq := sr2lnkrex_spec (S := lim.space) (PB := PB) (D := D) e args.length _ _ _ μ0 hR
    (by omega) hok
  obtain ⟨hok', hT, ⟨g', ν', hrep, hv, hval, -⟩, hkeep⟩ := hsq μ0 ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hwf := sr2lnkrex_wf (D := D) e args.length (List.range args.length)
    (fun x hx => by have := List.mem_range.1 hx; omega) hD
  have hm := sr2lnkrtEdBw_meets (lim := lim) (dp := dp) (PB := PB) (D := D) hp hdiv hpow hlog
    rfl hpb hPB le_rfl (by have := sr2lnkrex_dep_pos e; omega)
    (by have := sr2lnkrex_dep_pos e; omega) hsp hsw hd hwf hok'
  rw [← hμ0] at hm
  refine hm.mono (by unfold sr2lnkrtEdBwT; omega) fun res μ' ⟨h1, h2⟩ => ⟨?_, fun a ha => ?_⟩
  · rw [h2, hrep.1 _ (by have := sr2lnkrex_dep_pos e; omega), hval]
  · rw [h1, hrep.2 a ha, hv, hμ0, sr2lnkrtEd_in_out]
    rcases ha with ha | ha
    · exact Or.inl ha
    · exact Or.inr (by have := sr2lnkrex_dep_pos e; omega)

set_option maxHeartbeats 1000000 in
/-- **An expression procedure from a `Sr2lnkrexG` judgement.** -/
theorem sr2lnkrtEdRx_meets {lim : Limits} {P : Program} {dp p na pb iDiv iPow iLog PB D : ℕ}
    {e : Sr2lnkrexE} (hp : P[p]? = some (sr2lnkrexBody na pb iDiv iPow iLog e))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {args : List ℕ} {μ : ℕ → ℤ} {val t : ℕ}
    (hlen : args.length = na) (hpb : pb < na) (hPB : args.getD pb 0 = PB)
    (hD : na + sr2lnkrexDep e ≤ D) (hsp : PB + D ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : dp < lim.depth)
    (hG : Sr2lnkrexG lim.word lim.space PB D
      (sr2lnkrtEdIn PB (args.map fun a : ℕ => (a : ℤ)) μ) e args val t) :
    Meets lim P p dp (args.map fun a : ℕ => (a : ℤ)) μ (10 * na + t + 10)
      fun res μ' => res = (val : ℤ) ∧ ∀ a, (a < PB ∨ PB + D ≤ a) → μ' a = μ a := by
  have hPB' : (args.map fun a : ℕ => (a : ℤ)).getD pb 0 = (PB : ℤ) := by
    rw [← hPB, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases args[pb]? <;> simp
  have hm := sr2lnkrtEdRx_meetsZ (e := e) hp hdiv hpow hlog (args := args.map fun a : ℕ => (a : ℤ))
    (μ := μ) (by simp [hlen]) hpb hPB' hD hsp hsw hd (by simp)
    (by rw [sr2lnkrtEdRx_map]; exact hG.2.1)
  simp only [sr2lnkrtEdRx_map] at hm
  refine hm.mono (by have := hG.2.2; omega) fun res μ' ⟨h1, h2⟩ => ⟨?_, h2⟩
  rw [h1, hG.1]


/-! ## The context reads and the address expression -/

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}

/-- A read of cell `k` of a record whose address sits at level `lC`. -/
theorem sr2lnkrtEdRx_cx {lC Cv k y : ℕ} (hl : lC < env.length) (hC : env.getD lC 0 = Cv)
    (hS : Cv + k < S) (hout : Cv + k < PB ∨ PB + D ≤ Cv + k) (hy : ν (Cv + k) = y)
    (hW : (y : ℤ) ≤ W) (hSW : (S : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (.ld (.add (.v lC) (.c k))) env y 60 := by
  have hk : ((Cv + k : ℕ) : ℤ) ≤ W := le_trans (by exact_mod_cast hS.le) hSW
  have h1 := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) hl hC
    (le_trans (by exact_mod_cast (show Cv ≤ Cv + k by omega)) hk)
  have h2 := c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env) (n := k)
    (le_trans (by exact_mod_cast (show k ≤ Cv + k by omega)) hk)
  exact (ldv (add h1 h2 hk) hS hout hy hW).mono (by omega)

end Sr2lnkrexG

/-- Cell `k` of the context record (address at level `lC`). -/
def sr2lnkrtEdRxCx (lC k : ℕ) : Sr2lnkrexE := .ld (.add (.v lC) (.c k))

/-- **The address expression** (args `[r, x, cnt, v, j, C, PB]`): `REC, SIDE, EX, w` are cells
`2, 3, 4, 5` of the context record. -/
def sr2lnkrtEdRxAE : Sr2lnkrexE :=
  .lt (.v 0) (.c 8) (.add (.add (sr2lnkrtEdRxCx 5 2) (.mul (.c 8) (.v 2))) (.v 0))
    (.lt (.v 0) (.add (.c 8) (sr2lnkrtEdRxCx 5 5))
      (.add (.add (sr2lnkrtEdRxCx 5 3) (.mul (.v 2) (sr2lnkrtEdRxCx 5 5))) (.sub (.v 0) (.c 8)))
      (.add (.add (sr2lnkrtEdRxCx 5 4) (.mul (.c 4) (.v 2)))
        (.sub (.sub (.v 0) (.c 8)) (sr2lnkrtEdRxCx 5 5))))

set_option maxHeartbeats 2000000 in
/-- **The address expression computes `sr2lnkrtEdRvA`.** -/
theorem sr2lnkrtEdRx_A {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {r x c vv j C REC SIDE EX w cap : ℕ}
    (hc : c < cap) (hr : r < 12 + w) (hRS : REC + 8 * cap ≤ SIDE) (hSX : SIDE + cap * w ≤ EX)
    (hXS : EX + 4 * cap ≤ S) (hCS : C + 6 ≤ S) (hSW : (S : ℤ) ≤ W)
    (hout : ∀ k < 6, C + k < PB ∨ PB + D ≤ C + k)
    (h2 : ν (C + 2) = REC) (h3 : ν (C + 3) = SIDE) (h4 : ν (C + 4) = EX) (h5 : ν (C + 5) = w) :
    Sr2lnkrexG W S PB D ν sr2lnkrtEdRxAE [r, x, c, vv, j, C, PB]
      (sr2lnkrtEdRvA REC SIDE EX w c r) 1000 := by
  have hcw : c * w + w ≤ cap * w := by nlinarith
  have hcw' : c * w ≤ cap * w := by nlinarith
  have hW : ∀ n : ℕ, n ≤ S → (n : ℤ) ≤ W := fun n hn => le_trans (by exact_mod_cast hn) hSW
  have hl : 5 < [r, x, c, vv, j, C, PB].length := by simp
  have hgC : [r, x, c, vv, j, C, PB].getD 5 0 = C := rfl
  have cR := Sr2lnkrexG.sr2lnkrtEdRx_cx (W := W) (D := D) (ν := ν) hl hgC (by omega) (hout 2 (by omega))
    h2 (hW _ (by omega)) hSW
  have cS := Sr2lnkrexG.sr2lnkrtEdRx_cx (W := W) (D := D) (ν := ν) hl hgC (by omega) (hout 3 (by omega))
    h3 (hW _ (by omega)) hSW
  have cX := Sr2lnkrexG.sr2lnkrtEdRx_cx (W := W) (D := D) (ν := ν) hl hgC (by omega) (hout 4 (by omega))
    h4 (hW _ (by omega)) hSW
  have cw := Sr2lnkrexG.sr2lnkrtEdRx_cx (W := W) (D := D) (ν := ν) hl hgC (by omega) (hout 5 (by omega))
    h5 (hW _ (by omega)) hSW
  have vr := Sr2lnkrexG.v (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := [r, x, c, vv, j, C, PB]) (k := 0) (by simp) (hW r (by omega))
  have vc := Sr2lnkrexG.v (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := [r, x, c, vv, j, C, PB]) (k := 2) (by simp) (hW c (by omega))
  simp only [List.getD_cons_zero, List.getD_cons_succ] at vr vc
  have k8 := Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := [r, x, c, vv, j, C, PB]) (n := 8) (hW 8 (by omega))
  have k4 := Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := [r, x, c, vv, j, C, PB]) (n := 4) (hW 4 (by omega))
  have hval := Sr2lnkrexG.lt vr k8
    (fun _ => Sr2lnkrexG.add (Sr2lnkrexG.add cR (Sr2lnkrexG.mul k8 vc (hW _ (by omega)))
      (hW _ (by omega))) vr (hW _ (by omega)))
    (fun _ => Sr2lnkrexG.lt vr (Sr2lnkrexG.add k8 cw (hW _ (by omega)))
      (fun _ => Sr2lnkrexG.add (Sr2lnkrexG.add cS (Sr2lnkrexG.mul vc cw (hW _ (by omega)))
        (hW _ (by omega))) (Sr2lnkrexG.sub vr k8) (hW _ (by omega)))
      (fun _ => Sr2lnkrexG.add (Sr2lnkrexG.add cX (Sr2lnkrexG.mul k4 vc (hW _ (by omega)))
        (hW _ (by omega))) (Sr2lnkrexG.sub (Sr2lnkrexG.sub vr k8) cw) (hW _ (by omega))))
  exact ⟨hval.1, hval.2.1, le_trans hval.2.2 (by norm_num)⟩

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# `sr2lnkra_ed_done`: the number of tuples is at most the enumeration size (`ModSr2LayNestedKindRamEdDn11j`)

Prefix `sr2lnkre`. `sr2lnkre_trips_le`: from a nodup enumeration `ys` of the edges (`toFinset = sr2lcEdges`) of length
`≤ cap`, `(sr2lnktTrips ..).length ≤ cap` (the `len ≤ cap` of `sr2lnkrePostContract`).
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2lnkre_trips_le {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} {t : ℕ}
    {fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))} {Y : Sr2lnktFS Γ}
    {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
    (F : Sr2lcFrame numR numJ nPv) {ys : List (Sr2lcEdge numR numJ nPv)} {cap : ℕ}
    (hnd : ys.Nodup) (hset : ys.toFinset = sr2lcEdges inst π F) (hlen : ys.length ≤ cap) :
    (sr2lnktTrips Γ t fp Y inst π F).length ≤ cap := by
  have h1 : (sr2lcEdges inst π F).card = ys.length := by
    rw [← hset]; exact List.toFinset_card_of_nodup hnd
  unfold sr2lnktTrips
  calc _ ≤ (((sr2lnktEdgeL inst π F).map (sr2lnktEdgeT Γ t fp Y π)).mergeSort sr2lnktLe).length :=
        (List.dedup_sublist _).length_le
    _ = (sr2lnktEdgeL inst π F).length := by simp
    _ = ys.length := by rw [sr2lnkt_edgeL_len, h1]
    _ ≤ cap := hlen

end APSPResearch.Modular.SharedRows

end
end

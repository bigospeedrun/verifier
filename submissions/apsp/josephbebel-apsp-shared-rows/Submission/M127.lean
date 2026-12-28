module

public import Submission.M115
public import Submission.M116
public import Submission.M117
public import Submission.M119
public import Submission.M124
public meta import Submission.M3
public import Submission.M51
public import Submission.M53
public import Submission.M54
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
# W16(a): affine layout, block data (`ModSr2LayAffineDefs`)

The affine-specific facts the affine layout uses about its blocks (concise §4 "Affine", §5
"Affine frames", "Only two moments", §6 "Multiplication and setup"), extracted once from the
block ledger check `Sr2BlockOK` (a passing `sr2LAffineLog … none`):

* `sr2laProd s w d a pw` : the affine product record of the log (bin/row/middle/column rates
  `B* = B − w − k + z + t + m − o`, `L = R − t + o − m − z`, `W = w − G + o + k − z − t`,
  `C = A − X` with `m = F.target`, `o = O.source`) and its sparse gate
  `r = n_o + o − ρ` (`O.target + O.source − ρ`), `m_U = o + a′ + x_f` (`O.source + xf + vy`),
  `d_U = o − ρ − b′` (`O.source − ρ − vt`);
* `Sr2laAffOK σ κ s parent w d a pw` : the state invariant, the prime, valid mask sections,
  positive labels, the row/bin fits, the column guards, the product (`Sr2ProductOK`), the powers
  in `(0, 1]` and the two-moment intercepts of W17 (`sr2MomLedger_affine_sound`);
* `sr2la_affOK_of_log`, `sr2la_affOK_of_blockOK` : extraction from the ledger;
* spec level (`L.kind = .affine`): every block is affine (`sr2la_blk_affine`), two populations
  (main `p = 0`, pure `p = 1`) with one alternative each (`sr2la_np`, `sr2la_sel`), the populations
  (`sr2la_pop0`, `sr2la_pop1`), the mixed gains and key rate (`sr2la_gain0`, `sr2la_gain1`).
-/

namespace APSPResearch.Modular.SharedRows

/-! ## 1. The affine product record -/

/-- The affine product record of `sr2LAffineLog s parent w d a pw none`. -/
def sr2laProd (s : Sr2Lists) (w d : ℚ) (a : Sr2Affine) (pw : ℚ × ℚ) : Sr2ProductRec :=
  ⟨s, w, d, a.k, (sr2LEvalF a pw.1).target, (sr2LEvalO a pw.1 pw.2).source, a.t, a.z,
    some ⟨(sr2LEvalO a pw.1 pw.2).target + (sr2LEvalO a pw.1 pw.2).source - a.rho,
      (sr2LEvalO a pw.1 pw.2).source + a.xf + a.vy,
      (sr2LEvalO a pw.1 pw.2).source - a.rho - a.vt, a.fan⟩, none⟩

/-- The affine log splits as state log, layout guards, product log, powers and the record. -/
theorem sr2la_log_eq (s : Sr2Lists) (parent w d : ℚ) (a : Sr2Affine) (pw : ℚ × ℚ) :
    sr2LAffineLog s parent w d a pw none =
      sr2LStateLog s parent w d a.k a.t ++
      [ .req .field (a.prime == 17),
        .req .masks ((sr2LEvalF a pw.1).valid && (sr2LEvalO a pw.1 pw.2).valid),
        .req .masks (sr2LMaskOK a pw.1),
        .guard .affine a.k, .guard .affine a.y, .guard .affine a.t, .guard .affine a.z,
        .guard .affine a.xf, .guard .affine a.vy, .guard .affine a.vt,
        .guard .affine (a.k - a.y - a.t - a.z),
        .guard .affine (s.R - a.t - (sr2LEvalF a pw.1).target - (sr2LEvalO a pw.1 pw.2).target),
        .guard .affine (s.B - w - a.y - (sr2LEvalF a pw.1).source -
          (sr2LEvalO a pw.1 pw.2).source),
        .guard .columns ((sr2LEvalF a pw.1).free - (a.k - a.y - a.t - a.z)),
        .guard .columns ((sr2LEvalF a pw.1).source - (a.k - a.y - a.t - a.z)),
        .guard .columns ((sr2LEvalO a pw.1 pw.2).free - a.rho), .guard .columns (a.rho - a.z),
        .guard .columns ((sr2LEvalO a pw.1 pw.2).source - a.rho - a.vt),
        .guard .columns (a.y - a.vy), .guard .columns (a.t - a.vt),
        .guard .columns (a.y + (a.k - a.y - a.t - a.z) - a.vy - a.xf) ] ++
      sr2LProductLog (sr2laProd s w d a pw) ++
      [ .req .tiltPower (decide (0 < pw.1) && decide (pw.1 ≤ 1) && decide (0 < pw.2) &&
          decide (pw.2 ≤ 1)),
        .affine ⟨a, pw, sr2LGains a pw⟩ ] := rfl

/-! ## 2. Everything the layout uses about one affine block -/

/-- **Affine block facts** (σ-quantitative, as certified by the ledger). With
`Fe = sr2LEvalF a pw.1`, `Oe = sr2LEvalO a pw.1 pw.2`, `f = k − y − t − z`. -/
structure Sr2laAffOK (σ κ : ℚ) (s : Sr2Lists) (parent w d : ℚ) (a : Sr2Affine) (pw : ℚ × ℚ) :
    Prop where
  state : Sr2StateInv σ s parent w d a.k a.t
  prime : a.prime = 17
  masksF : (sr2LEvalF a pw.1).valid = true
  masksO : (sr2LEvalO a pw.1 pw.2).valid = true
  /-- Site masks distinct per section; shared F/O masks with equal weights at `u`. -/
  maskOK : sr2LMaskOK a pw.1 = true
  k_pos : σ ≤ a.k
  y_pos : σ ≤ a.y
  t_pos : σ ≤ a.t
  z_pos : σ ≤ a.z
  xf_pos : σ ≤ a.xf
  vy_pos : σ ≤ a.vy
  vt_pos : σ ≤ a.vt
  f_pos : σ ≤ a.k - a.y - a.t - a.z
  /-- Row fit: `t + F.target + O.target < R`. -/
  rowFit : σ ≤ s.R - a.t - (sr2LEvalF a pw.1).target - (sr2LEvalO a pw.1 pw.2).target
  /-- Bin fit: `w + y + F.source + O.source < B`. -/
  binFit : σ ≤ s.B - w - a.y - (sr2LEvalF a pw.1).source - (sr2LEvalO a pw.1 pw.2).source
  /-- Fixed section rates strictly above `f` (orbit count). -/
  colF_free : σ ≤ (sr2LEvalF a pw.1).free - (a.k - a.y - a.t - a.z)
  colF_src : σ ≤ (sr2LEvalF a pw.1).source - (a.k - a.y - a.t - a.z)
  /-- Omitted section rate strictly above `ρ`, and `ρ > z`. -/
  colO_free : σ ≤ (sr2LEvalO a pw.1 pw.2).free - a.rho
  rho_z : σ ≤ a.rho - a.z
  colO_src : σ ≤ (sr2LEvalO a pw.1 pw.2).source - a.rho - a.vt
  /-- Projected chunk sizes `a′ < y`, `b′ < t`, `a′ + x_f < y + f`. -/
  vy_lt : σ ≤ a.y - a.vy
  vt_lt : σ ≤ a.t - a.vt
  mixed : σ ≤ a.y + (a.k - a.y - a.t - a.z) - a.vy - a.xf
  prod : Sr2ProductOK σ κ (sr2laProd s w d a pw)
  u_pos : 0 < pw.1
  u_le : pw.1 ≤ 1
  v_pos : 0 < pw.2
  v_le : pw.2 ≤ 1
  /-- W17: every six-class intercept dominates its moment gain. -/
  mom_le : ∀ c : SrTupleClass, sr2MomSel (sr2LGains a pw) (sr2MomOf c) ≤
    sr2MomIcQ (sr2MomFe a pw) (sr2MomOe a pw) pw a.k a.y a.t a.z a.xf a.vy a.vt a.rho c
  /-- W17: the six-class intercepts at `(u, u, v, v, u, u)`. -/
  mom_ints : srIntercepts (sr2MomFe a pw) (sr2MomOe a pw) (sr2MomList pw) a.k a.y a.t a.z a.xf
    a.vy a.vt a.rho =
      some (sr2MomInts (sr2MomFe a pw) (sr2MomOe a pw) pw a.k a.y a.t a.z a.xf a.vy a.vt a.rho)

/-- **Extraction from a passing affine log.** -/
theorem sr2la_affOK_of_log {σ κ : ℚ} (hσ : 0 < σ) {s : Sr2Lists} {parent w d : ℚ}
    {a : Sr2Affine} {pw : ℚ × ℚ} (h : Sr2LOk σ κ (sr2LAffineLog s parent w d a pw none)) :
    Sr2laAffOK σ κ s parent w d a pw := by
  have hp := h
  rw [sr2la_log_eq] at hp
  have hst := hp.left.left.left
  have hmid := hp.left.left.right
  have hpr := hp.left.right
  have htl := hp.right
  have hpl : (sr2LAffineLog s parent w d a pw none).all (sr2LEntryOk (κ + 1)) = true :=
    h.plain hσ (by linarith)
  obtain ⟨hmle, hmints⟩ := sr2MomLedger_affine_sound hpl
  have hf := hmid.req (tag := .field) (b := a.prime == 17) (by simp)
  have hm := hmid.req (tag := .masks)
    (b := (sr2LEvalF a pw.1).valid && (sr2LEvalO a pw.1 pw.2).valid) (by simp)
  have htp := htl.req (tag := .tiltPower) (b := decide (0 < pw.1) && decide (pw.1 ≤ 1) &&
    decide (0 < pw.2) && decide (pw.2 ≤ 1)) (by simp)
  have hmk := hmid.req (tag := .masks) (b := sr2LMaskOK a pw.1) (by simp)
  simp only [beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at hf hm htp
  exact
    { state := sr2LS_state_sound hst
      prime := hf
      masksF := hm.1
      masksO := hm.2
      maskOK := hmk
      k_pos := hmid.guard (tag := .affine) (by simp)
      y_pos := hmid.guard (tag := .affine) (by simp)
      t_pos := hmid.guard (tag := .affine) (by simp)
      z_pos := hmid.guard (tag := .affine) (by simp)
      xf_pos := hmid.guard (tag := .affine) (by simp)
      vy_pos := hmid.guard (tag := .affine) (by simp)
      vt_pos := hmid.guard (tag := .affine) (by simp)
      f_pos := hmid.guard (tag := .affine) (by simp)
      rowFit := hmid.guard (tag := .affine) (by simp)
      binFit := hmid.guard (tag := .affine) (by simp)
      colF_free := hmid.guard (tag := .columns) (by simp)
      colF_src := hmid.guard (tag := .columns) (by simp)
      colO_free := hmid.guard (tag := .columns) (by simp)
      rho_z := hmid.guard (tag := .columns) (by simp)
      colO_src := hmid.guard (tag := .columns) (by simp)
      vy_lt := hmid.guard (tag := .columns) (by simp)
      vt_lt := hmid.guard (tag := .columns) (by simp)
      mixed := hmid.guard (tag := .columns) (by simp)
      prod := sr2LS_product_sound hσ hpr
      u_pos := htp.1.1.1
      u_le := htp.1.1.2
      v_pos := htp.1.2
      v_le := htp.2
      mom_le := hmle
      mom_ints := hmints }

/-- **Extraction from the block check.** -/
theorem sr2la_affOK_of_blockOK {b : Sr2Block} {a : Sr2Affine} {pw : ℚ × ℚ}
    (hb : Sr2BlockOK b) (hr : b.lrec = .affine a pw) :
    Sr2laAffOK sr2LSlack sr2LBillCap b.s b.parent b.w b.d a pw := by
  unfold Sr2BlockOK at hb
  rw [hr] at hb
  exact sr2la_affOK_of_log sr2LSlack_pos hb

/-! ## 3. Affine specs -/


theorem sr2la_kind_affine {r : Sr2LayRec} (h : r.kind = .affine) :
    ∃ a pw, r = .affine a pw := by
  cases r with
  | affine a pw => exact ⟨a, pw, rfl⟩
  | visible v _ =>
    simp only [Sr2LayRec.kind] at h
    split at h <;> cases h
  | fixed _ => cases h
  | nested _ _ _ => cases h
  | terminal _ _ _ _ => cases h

section Spec

variable {S : Sr2NodeSpec} {L : Sr2LaySpec}

/-- Every block of an affine spec is affine. -/
theorem sr2la_blk_affine (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L) (j : Fin L.nb) :
    ∃ a pw, (L.blk j).lrec = .affine a pw := by
  rcases hL.kind j with h | ⟨h, _⟩
  · exact sr2la_kind_affine (h.trans hk)
  · rw [hk] at h; cases h


/-- Two populations: main (`p = 0`) and pure (`p = 1`). -/
theorem sr2la_np (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L) : L.np = 2 := by
  obtain ⟨a, pw, h⟩ := sr2la_blk_affine hk hL ⟨0, hL.nb_pos⟩
  rw [← hL.np ⟨0, hL.nb_pos⟩, sr2stBlockPops, h]
  rfl

/-- One alternative per population: every selector of an affine spec picks alternative `0`. -/
theorem sr2la_sel (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L) (j : Fin L.nb) {p : ℕ}
    (hp : p < L.np) {α : ℕ} (hα : α < L.na p) : L.sel p α j = 0 := by
  have hs := hL.na j p hp α hα
  obtain ⟨a, pw, h⟩ := sr2la_blk_affine hk hL j
  rw [sr2la_np hk hL] at hp
  interval_cases p <;> simp [Sr2LaySpec.pop, sr2stBlockPops, h] at hs <;> omega

/-- The main population of an affine block: `(y, t, 0, 0)` at power `u`, gain `main − k`. -/
theorem sr2la_pop0 {j : Fin L.nb} {a : Sr2Affine} {pw : ℚ × ℚ}
    (h : (L.blk j).lrec = .affine a pw) :
    L.pop j 0 = ⟨a.y, a.t, 0, 0, [⟨pw.1, (sr2LGains a pw).1⟩]⟩ := by
  simp only [Sr2LaySpec.pop, sr2stBlockPops, h]; rfl

/-- The pure population of an affine block: `(y, t, 0, 0)` at power `v`, gain `pure − z − t`. -/
theorem sr2la_pop1 {j : Fin L.nb} {a : Sr2Affine} {pw : ℚ × ℚ}
    (h : (L.blk j).lrec = .affine a pw) :
    L.pop j 1 = ⟨a.y, a.t, 0, 0, [⟨pw.2, (sr2LGains a pw).2⟩]⟩ := by
  simp only [Sr2LaySpec.pop, sr2stBlockPops, h]; rfl

/-- The single alternative of the main population. -/
theorem sr2la_alt0 {j : Fin L.nb} {a : Sr2Affine} {pw : ℚ × ℚ} {α : ℕ}
    (h : (L.blk j).lrec = .affine a pw) (hs : L.sel 0 α j = 0) :
    L.alt j 0 α = ⟨pw.1, (sr2LGains a pw).1⟩ := by
  simp only [Sr2LaySpec.alt, sr2la_pop0 h, hs]; rfl

/-- The single alternative of the pure population. -/
theorem sr2la_alt1 {j : Fin L.nb} {a : Sr2Affine} {pw : ℚ × ℚ} {α : ℕ}
    (h : (L.blk j).lrec = .affine a pw) (hs : L.sel 1 α j = 0) :
    L.alt j 1 α = ⟨pw.2, (sr2LGains a pw).2⟩ := by
  simp only [Sr2LaySpec.alt, sr2la_pop1 h, hs]; rfl


end Spec


/-! ## 4. The gate factor of an affine block -/

/-- The product record is a product of the affine log. -/
theorem sr2la_prod_mem (s : Sr2Lists) (parent w d : ℚ) (a : Sr2Affine) (pw : ℚ × ℚ) :
    sr2laProd s w d a pw ∈ sr2LProducts (sr2LAffineLog s parent w d a pw none) := by
  unfold sr2LProducts
  refine List.mem_filterMap.2 ⟨.product (sr2laProd s w d a pw), ?_, rfl⟩
  rw [sr2la_log_eq]
  refine List.mem_append_left _ (List.mem_append_right _ ?_)
  unfold sr2LProductLog
  cases (sr2laProd s w d a pw).isDense <;> simp [sr2laProd]

/-- The gate of the affine product. -/
def sr2laGate (a : Sr2Affine) (pw : ℚ × ℚ) : Sr2Gate :=
  ⟨(sr2LEvalO a pw.1 pw.2).target + (sr2LEvalO a pw.1 pw.2).source - a.rho,
    (sr2LEvalO a pw.1 pw.2).source + a.xf + a.vy,
    (sr2LEvalO a pw.1 pw.2).source - a.rho - a.vt, a.fan⟩

theorem sr2la_prod_gate (s : Sr2Lists) (w d : ℚ) (a : Sr2Affine) (pw : ℚ × ℚ) :
    (sr2laProd s w d a pw).gate = some (sr2laGate a pw) := rfl

/-- **The incidence factor of an affine block** with multiplicity `k`: the dense shape
`(L, W, C)` if the product passes the dense test, else the gate axes `(L, W, r, m_U, d_U, a)/C`. -/
def sr2laFactor (s : Sr2Lists) (w d : ℚ) (a : Sr2Affine) (pw : ℚ × ℚ) (k : ℕ) : IncFactor :=
  if (sr2laProd s w d a pw).isDense then
    .dense (sr2laProd s w d a pw).l (sr2laProd s w d a pw).u (sr2laProd s w d a pw).c k
  else .sparse ((sr2laProd s w d a pw).axes (sr2laGate a pw)) k

/-- **Menu certification of an affine block**: with the spec's gate field, the block's factor is
admissible for the new menus (`sr2FactorOK`), at every multiplicity. -/
theorem sr2la_factorOK {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L) {j : Fin L.nb}
    {a : Sr2Affine} {pw : ℚ × ℚ} (h : (L.blk j).lrec = .affine a pw) (k : ℕ) :
    sr2FactorOK (sr2laFactor (L.blk j).s (L.blk j).w (L.blk j).d a pw k) := by
  have hA := sr2la_affOK_of_blockOK (hL.blk j) h
  unfold sr2laFactor
  split_ifs with hd
  · have := hA.prod.u_pos; have := hA.prod.u_lt_l; have := hA.prod.u_lt_c
    have := sr2LSlack_pos
    simp only [sr2FactorOK]
    refine ⟨by linarith, by linarith, by linarith⟩
  · have hg := hL.gate j
    unfold Sr2laGateOK at hg
    have hmem : sr2laProd (L.blk j).s (L.blk j).w (L.blk j).d a pw ∈
        sr2LProducts (sr2stBlockLog (L.blk j)) := by
      unfold sr2stBlockLog; rw [h]; exact sr2la_prod_mem _ _ _ _ _ _
    exact hg _ hmem (by simpa using hd) _ (sr2la_prod_gate _ _ _ _ _)

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# W16(a): affine layout, menu restriction (`ModSr2LayAffineStubs`)

`sr2la_core` is the affine layout core: it names a finite incidence-product menu whose factors
are affine block gates (`sr2laFactor`, the block's dense shape or sparse gate axes) or positive
dense shapes (padding / zero-rate wires, W13), and from the incidence-product native of that
menu it builds the layout core `Sr2LayCore` (install, product, raw marks, tuple system with the
moment and phase guarantees, cost). `ModSr2LayAffine` proves `sr2st_layout_affine` from it;
the menu certification (`sr2la_factorOK`, using the spec's `gate` field) is already proved.
-/

namespace APSPResearch.Modular.SharedRows

/-- A factor allowed in an affine layout's menu: some block's gate factor (any multiplicity),
or a positive dense shape. -/
def Sr2laMenuFactor (L : Sr2LaySpec) (f : IncFactor) : Prop :=
  (∃ (j : Fin L.nb) (a : Sr2Affine) (pw : ℚ × ℚ) (k : ℕ), (L.blk j).lrec = .affine a pw ∧
    f = sr2laFactor (L.blk j).s (L.blk j).w (L.blk j).d a pw k) ∨
  (∃ (l w c : ℚ) (k : ℕ), f = .dense l w c k ∧ 0 < l ∧ 0 < w ∧ 0 < c)

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# W16(a): the affine incidence-product menu (`ModSr2LayAffineMenu`)

The menu of an affine spec `L` is the W14 type-grouping menu (`sr2itMenu`, ModSr2IncTypes) over
the block templates: type `j` is block `j`'s gate factor (`sr2laFactor`, dense shape or sparse
gate axes) with a base multiplicity `mult j` (W13: `m_j · M = b′ C_j`). Every entry with copy
counts `ks ≤ B` at block size `M` is on the menu.

* `sr2laTy L mult j` : the template of block `j` (a fixed positive dense shape for a non-affine
  record, which never occurs in an affine spec).
* `sr2laMenu L mult B M := sr2itMenu (sr2laTy L mult) B M`.
* `sr2laMenu_factor` : every factor of every entry is an affine menu factor
  (`Sr2laMenuFactor L`), so `sr2la_menuFactor_ok` certifies it.
* `sr2la_core_of_kind` : the affine core from kind data whose menu is affine, given the shared
  core's conclusion (`sr2lc_core`, ModSr2LayCore) for that kind data.
-/

namespace APSPResearch.Modular.SharedRows

/-- The gate factor template of a block record (multiplicity `m`). -/
def sr2laTyOf (b : Sr2Block) (m : ℕ) : IncFactor :=
  match b.lrec with
  | .affine a pw => sr2laFactor b.s b.w b.d a pw m
  | _ => .dense 1 1 1 m

/-- The block templates of a spec. -/
def sr2laTy (L : Sr2LaySpec) (mult : Fin L.nb → ℕ) (j : Fin L.nb) : IncFactor :=
  sr2laTyOf (L.blk j) (mult j)

/-- **The affine menu**: all W14 groupings of the block templates with copy counts `≤ B`. -/
noncomputable def sr2laMenu (L : Sr2LaySpec) (mult : Fin L.nb → ℕ) (B M : ℕ) :
    List (List IncFactor × ℕ) :=
  sr2itMenu (sr2laTy L mult) B M

theorem sr2laFactor_scale (s : Sr2Lists) (w d : ℚ) (a : Sr2Affine) (pw : ℚ × ℚ) (k m : ℕ) :
    sr2itScale k (sr2laFactor s w d a pw m) = sr2laFactor s w d a pw (k * m) := by
  unfold sr2laFactor
  split_ifs <;> rfl

/-- A scaled template is an affine menu factor. -/
theorem sr2laTy_scale_factor (L : Sr2LaySpec) (mult : Fin L.nb → ℕ) (j : Fin L.nb) (k : ℕ) :
    Sr2laMenuFactor L (sr2itScale k (sr2laTy L mult j)) := by
  unfold sr2laTy sr2laTyOf
  split
  · next a pw h =>
    rw [sr2laFactor_scale]
    exact Or.inl ⟨j, a, pw, k * mult j, h, rfl⟩
  · exact Or.inr ⟨1, 1, 1, k * mult j, rfl, one_pos, one_pos, one_pos⟩

/-- **Every factor of the affine menu is an affine menu factor.** -/
theorem sr2laMenu_factor (L : Sr2LaySpec) (mult : Fin L.nb → ℕ) (B M : ℕ) :
    ∀ s ∈ sr2laMenu L mult B M, ∀ f ∈ s.1, Sr2laMenuFactor L f := by
  intro s hs f hf
  unfold sr2laMenu sr2itMenu at hs
  obtain ⟨ks, -, rfl⟩ := List.mem_map.1 hs
  simp only [sr2itFactors, List.mem_ofFn] at hf
  obtain ⟨i, rfl⟩ := hf
  exact sr2laTy_scale_factor L mult i (ks i)

/-- **Glue to the shared core**: kind data with an affine menu and the shared core's conclusion
for it give the statement of `sr2la_core`. -/
theorem sr2la_core_of_kind {S : Sr2NodeSpec} {L : Sr2LaySpec} {b : ℕ → ℕ → List ℚ → ℚ}
    {wc : ℕ → ℕ → List ℕ → List ℕ → ℚ} {menu : List (List IncFactor × ℕ)}
    (hmenu : ∀ s ∈ menu, ∀ f ∈ s.1, Sr2laMenuFactor L f)
    (hcore : IncProdRate menu → Sr2LayCore S L b wc) :
    ∃ menu : List (List IncFactor × ℕ), (∀ s ∈ menu, ∀ f ∈ s.1, Sr2laMenuFactor L f) ∧
      (IncProdRate menu → Sr2LayCore S L b wc) :=
  ⟨menu, hmenu, hcore⟩

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
Once `sr2lc_core (K : Sr2lcKindData S L) : IncProdRate K.menu → Sr2LayCore S L b wc`
(ModSr2LayCore) is built, `sr2la_core` is
`let ⟨K, hK⟩ := sr2la_kind …; sr2la_core_of_kind hK (sr2lc_core K)`.

`sr2la_kind` is the affine-specific obligation: a menu of the form `sr2laMenu L mult B M`
(certified by `sr2laMenu_factor`), the slack multiplier, the prime-17 frame family
(digits: site orders and affine orientations of the F/O sections, the E, P, T columns of the
mixed projection; frame: bin = fixed-word representative, row = pure-orbit representative and
rank, middle = encoded `(a, x)` ++ omitted sources ++ slot ++ neighbor ordinal (W12)), its
tuples (main/pure populations, `sr2la_pop0/1`), the two-moment estimator (W17
`sr2Mom_derand_exists` intercepts, `Sr2laAffOK.mom_le/mom_ints`), and the four RAM procedures
with their cost.
-/

namespace APSPResearch.Modular.SharedRows

set_option linter.unusedVariables false in
def sr2la_kind.stmt (S : Sr2NodeSpec) (L : Sr2LaySpec) (hk : L.kind = .affine)
    (hL : Sr2LaySpecOK S L) (hset : Sr2StepSetup S L) {m : ℕ} (har : Sr2Arity S m)
    (hF : Sr2StepFBound S) (hlam : Sr2LamImpl S L m) (hbd : Sr2DomBd S) (_ :
    ∃ K : Sr2lcKindData S L, ∀ s ∈ K.menu, ∀ f ∈ s.1, Sr2laMenuFactor L f) :
    Prop := True

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# W16(a): the affine layout core from the shared core (`ModSr2LayAffineCore`)

`sr2la_core`: an affine spec has a menu of affine factors and, from its incidence-product
native, the layout core. Proof: the affine kind data `sr2la_kind` (ModSr2LayAffineKindStubs)
fed to the shared core `sr2lc_core` (ModSr2LayCoreStubs).
-/

namespace APSPResearch.Modular.SharedRows

/-- Bounds of a spec from its setup estimate (`hS` of the shared core): nonnegative `R, A, B`
and order at most `1/3`. -/
theorem sr2la_setup_bounds {S : Sr2NodeSpec} {L : Sr2LaySpec} (hset : Sr2StepSetup S L) :
    ∃ W : ℚ, ∀ xs, S.dom xs →
      0 ≤ (S.st xs).R ∧ 0 ≤ (S.st xs).A ∧ 0 ≤ (S.st xs).B ∧ S.w xs ≤ W := by
  refine ⟨1 / 3, fun xs hxs => ?_⟩
  obtain ⟨parent, t, ht, h⟩ := hset xs hxs
  have hσ : (0 : ℚ) < sr2LSlack := sr2LSlack_pos
  have := h.w_lt; have := h.A_gt; have := h.B_gt; have := h.RG; have := h.G_lt
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩


end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# W16(a): the affine layout (`ModSr2LayAffine`)
-/

namespace APSPResearch.Modular.SharedRows

/-- Every factor of an affine menu is admissible. -/
theorem sr2la_menuFactor_ok {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    {f : IncFactor} (hf : Sr2laMenuFactor L f) : sr2FactorOK f := by
  rcases hf with ⟨j, a, pw, k, h, rfl⟩ | ⟨l, w, c, k, rfl, hl, hw, hc⟩
  · exact sr2la_factorOK hL h k
  · exact ⟨hl, hw, hc⟩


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
# W16(d) nested layout: blocks, populations and child states (`ModSr2LayNestedPops`)

For a layout spec of kind `.nested` (`Sr2LaySpecOK`):

* `sr2ln_blk_nested`: every block is a `.nested pc row grouped` record, with
  `Sr2HighOK` (`ModSr2LayNestedHigh`) at its own state;
* `sr2ln_outAlt`, `sr2ln_inAlt`: an alternative is a grid slope `u ∈ [0,1]` with its gain, and
  the score's χ preconditions hold at `u ≠ 0`;
* `sr2ln_child_F`: the child state (3) satisfies `F' + D + σ = F − y − t + r`.
-/

namespace APSPResearch.Modular.SharedRows

/-- Every block of a nested spec is a nested record. -/
theorem sr2ln_blk_nested {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) (j : Fin L.nb) :
    ∃ pc row grouped, (L.blk j).lrec = .nested pc row grouped := by
  have h := (hL.kind j).resolve_right (by simp [hk])
  rw [hk] at h
  cases hr : (L.blk j).lrec with
  | nested pc row grouped => exact ⟨pc, row, grouped, rfl⟩
  | affine a pw => rw [hr] at h; simp [Sr2LayRec.kind] at h
  | visible v loss =>
    rw [hr] at h; simp only [Sr2LayRec.kind] at h; split at h <;> simp at h
  | fixed fw => rw [hr] at h; simp [Sr2LayRec.kind] at h
  | terminal s0 ell term right => rw [hr] at h; simp [Sr2LayRec.kind] at h

/-- The ledger facts of a nested block. -/
theorem sr2ln_blk_ok {b : Sr2Block} {pc : ℚ} {row : Sr2HighAnchor} {grouped : Bool}
    (hr : b.lrec = .nested pc row grouped) (hb : Sr2BlockOK b) :
    b.parent = pc ∧ b.w = row.w ∧ b.d = row.d ∧
      Sr2HighOK sr2LSlack sr2LBillCap pc b.s grouped row := by
  unfold Sr2BlockOK at hb
  rw [hr] at hb
  exact ⟨hb.1, hb.2.1, hb.2.2.1, sr2ln_high_sound sr2LSlack_pos hb.2.2.2⟩

/-- The outside population of a nested block. -/
def sr2lnOutPop (b : Sr2Block) (row : Sr2HighAnchor) : Sr2PopVal :=
  ⟨row.k, 0, row.h, row.S,
    (sr2stGridSlopes row.outside ((b.w + b.s.X + row.h) / 2)).map fun u =>
      ⟨u, (row.outsideScore b.s).eval u - row.k⟩⟩

/-- The inside population of a grouped nested block with inside grid `br`. -/
def sr2lnInPop (b : Sr2Block) (row : Sr2HighAnchor) (br : Sr2Branch) : Sr2PopVal :=
  ⟨row.k, 0, 0, 0, (sr2stGridSlopes br ((b.w + b.s.X) / 2)).map fun u =>
    ⟨u, (row.insideScore b.s).eval u - row.h⟩⟩

/-- The populations of a nested record. -/
def sr2lnPops (b : Sr2Block) (row : Sr2HighAnchor) (grouped : Bool) : List Sr2PopVal :=
  match grouped, row.inside with
  | true, some br => [sr2lnInPop b row br, sr2lnOutPop b row]
  | _, _ => [sr2lnOutPop b row]

/-- **Populations of a nested block.** -/
theorem sr2ln_pops_nested {b : Sr2Block} {pc : ℚ} {row : Sr2HighAnchor} {grouped : Bool}
    (hr : b.lrec = .nested pc row grouped) : sr2stBlockPops b = sr2lnPops b row grouped := by
  unfold sr2stBlockPops; simp only [hr]; rfl

/-- A grouped nested block in a passing log has an inside grid, so two populations; an
individual one has one. -/
theorem sr2ln_pops_length {b : Sr2Block} {pc : ℚ} {row : Sr2HighAnchor} {grouped : Bool}
    (hr : b.lrec = .nested pc row grouped) (hb : Sr2BlockOK b) :
    (sr2stBlockPops b).length = if grouped then 2 else 1 := by
  rw [sr2ln_pops_nested hr]
  cases grouped with
  | false => simp [sr2lnPops]
  | true =>
    obtain ⟨br, hbr, -⟩ := (sr2ln_blk_ok hr hb).2.2.2.inside rfl
    simp [sr2lnPops, hbr]

/-- Key rate of a nested block. -/
theorem sr2ln_blockK {b : Sr2Block} {pc : ℚ} {row : Sr2HighAnchor} {grouped : Bool}
    (hr : b.lrec = .nested pc row grouped) : sr2stBlockK b = row.k := by
  unfold sr2stBlockK; rw [hr]

/-- **Outside alternatives**: each is a slope of the outside grid in `[0,1]` with gain
`S_out(u) − k`, and the χ preconditions hold at `u ≠ 0`. -/
theorem sr2ln_outAlt {b : Sr2Block} {pc : ℚ} {row : Sr2HighAnchor} {grouped : Bool}
    (hr : b.lrec = .nested pc row grouped) (hb : Sr2BlockOK b) {a : Sr2Alt}
    (ha : a ∈ (sr2lnOutPop b row).alts) :
    a.gain = (row.outsideScore b.s).eval a.u - row.k ∧ 0 ≤ a.u ∧ a.u ≤ 1 ∧
      (a.u ≠ 0 → Sr2ScoreOK (row.outsideScore b.s) a.u) := by
  obtain ⟨-, hw, -, hH⟩ := sr2ln_blk_ok hr hb
  simp only [sr2lnOutPop, List.mem_map] at ha
  obtain ⟨u, hu, rfl⟩ := ha
  have hu' : u ∈ (sr2LGridRows row.outside ((row.w + b.s.X + row.h) / 2)).dropLast.map (·.t) := by
    simpa [sr2stGridSlopes, hw] using hu
  have hsh := hH.outside.shape.2.2.2.2.2 u hu'
  exact ⟨rfl, hsh.1, hsh.2, fun h0 => sr2ln_highOK_outside_score hH hu' h0⟩

/-- **Inside alternatives**: slopes of the inside grid with gain `S_in(u) − h`. -/
theorem sr2ln_inAlt {b : Sr2Block} {pc : ℚ} {row : Sr2HighAnchor} {br : Sr2Branch}
    (hr : b.lrec = .nested pc row true) (hb : Sr2BlockOK b) (hbr : row.inside = some br)
    {a : Sr2Alt} (ha : a ∈ (sr2lnInPop b row br).alts) :
    a.gain = (row.insideScore b.s).eval a.u - row.h ∧ 0 ≤ a.u ∧ a.u ≤ 1 ∧
      (a.u ≠ 0 → Sr2ScoreOK (row.insideScore b.s) a.u) := by
  obtain ⟨-, hw, -, hH⟩ := sr2ln_blk_ok hr hb
  simp only [sr2lnInPop, List.mem_map] at ha
  obtain ⟨u, hu, rfl⟩ := ha
  have hu' : u ∈ (sr2LGridRows br ((row.w + b.s.X + 0) / 2)).dropLast.map (·.t) := by
    simpa [sr2stGridSlopes, hw] using hu
  obtain ⟨br', hbr', hg⟩ := hH.inside rfl
  rw [hbr] at hbr'; cases hbr'
  have hsh := hg.shape.2.2.2.2.2 u hu'
  exact ⟨rfl, hsh.1, hsh.2, fun h0 => sr2ln_highOK_inside_score hH hbr hu' h0⟩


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
# W16(d): the nested family-permutation layout (`ModSr2LayNested`)

Proved here:
* `sr2st_layout_nested_of_coreMenu`: the same, from `Sr2lnCoreMenu`.
* The first conjunct of `Sr2LayoutRate`: `sr2ln_menuFactor_ok`, from `Sr2LaySpecOK.gate`, via
  `sr2ln_prod_mem` (the envelope product is a product of the block's log).

Nested math (imports):
* `ModSr2LayNestedChi`: χ at block scale (`sr2ln_chi_scaled`, `sr2ln_subset_mean_le`).
* `ModSr2LayNestedPerm`: a uniform permutation is equivalent to uniform subsets; the nested block
  model `sr2lnTgt ι φ` / `sr2lnEnv φ`; `sr2ln_inside_mean_le` (χ(m,b)) and
  `sr2ln_outside_mean_le` (χ(m,f;b)).
* `ModSr2LayNestedScore`: both words; equal chunks give omitted crossing 0; block products;
  the collision sum; `sr2ln_score_split` to reach `Sr2Score.eval`.
* `ModSr2LayNestedChunks`: disjoint chunks over many blocks, over all pairs
  (`sr2ln_chunk_moment_le`).
* `ModSr2LayNestedHigh`: `Sr2HighOK` from the block log.
* `ModSr2LayNestedPops`: blocks, populations, alternatives (slopes in `[0,1]`, χ preconditions),
  and the child identity.

Remaining, in order (each is a field of `Sr2lcKindData` / `Sr2lcFamOK`):
1. **Menu** (`K.menu`): one `sr2lnFactor` per block type, grouped with `sr2itMenu`
   (ModSr2IncTypes). The menu is fixed before `ε`, so choose the block size and grouping
   constant `K` from the ledger slack `sr2LSlack`, not from `ε`.
2. **Frames** (`Sr2lcFam.frame`, `Sr2lcFrameOK`). A point `(v, a)` is a bit word: row bits are
   targets, and pool bits minus the `k` tag bits are sources. In each block the tag
   `λ = (family, individual)` acts on the fixed word by `ι_λ` on `m + b` positions, then `φ_fam`
   on `m + b + f` positions. On the omitted word it acts by the chunk-indexed `κ[y_i]` on
   `n_o + o_i`, then `ψ[y_f]` on `n_o + o_i + o_f`. Bin = fixed word plus unused sources. Row =
   omitted word plus unused targets. Middle = original omitted sources, tag, slot and the
   neighbor ordinal of W12 (`Sr2IncRec`, `srDerandPrefixBal_tab_exact`); the ordinal is what
   makes `func`/`phi_fun` hold. Gate `r = L`, `m_U = o + y_i + y_f`, `d_U = o`.
3. **Tuples and exactness** (`tups`, `exact_cnt/sum`, `inc`, `cand`, `sizes`). Inside, there is
   one receiver tag at a time: population 0, child `(k,0,0,0)`, crossing
   `sr2lnSigIn`. Outside, the receiving family's envelope: population 1 (0 if not grouped),
   child `(k,0,h,S)`, crossing `sr2lnSigOut`. Use concise §3 "A rectangle" and
   `sr2ln_child_F`.
4. **Estimator** (`pe`, `pe_step/init/final`). Take conditional means over the table digits
   (srCondSum/srGreedy of ModSrMomentSub, `sr2Sel_weighted_*`). The final bound per population
   and slope comes from `sr2ln_inside_block_le` / `sr2ln_outside_block_le`, the equal-chunk
   lemmas, `sr2ln_chunk_moment_le` and `sr2ln_score_split`. Alternatives come from
   `sr2ln_outAlt` / `sr2ln_inAlt` (slope `u = 0`: `srChi … 0 … = 0`, gain `−penalty`).
5. RAM procedures (`Sr2lcKindRam`) and `cost`.

Pitfalls:
* The inside grid top is `(w + X + 0)/2` in `Sr2GridOK` but `(w + X)/2` in `sr2stBlockPops`
  (use `add_zero`).
* `srChi` is not homogeneous. At block scale, go through the real formula `sr2lnChiR` with the
  rate-level witness `srChiZ m f u s` (done in `sr2ln_chi_scaled`).
-/

namespace APSPResearch.Modular.SharedRows

/-- The envelope product of a nested block is a product of its log (when sparse and gated). -/
theorem sr2ln_prod_mem {pc : ℚ} {s : Sr2Lists} {row : Sr2HighAnchor} {grouped : Bool}
    (hd : (sr2lnProd s row).isDense = false) {g : Sr2Gate}
    (hg : (sr2lnProd s row).gate = some g) :
    sr2lnProd s row ∈ sr2LProducts (sr2LHighLog pc s row grouped) := by
  unfold sr2LProducts
  rw [List.mem_filterMap]
  refine ⟨.product (sr2lnProd s row), ?_, rfl⟩
  have hmem : Sr2Entry.product (sr2lnProd s row) ∈ sr2LProductLog (sr2lnProd s row) := by
    unfold sr2LProductLog; rw [hd, hg]; simp
  unfold sr2LHighLog
  rcases hc : row.chunks with ⟨oi, of, yi, yf⟩
  have heq : sr2lnProd s row = ⟨s, row.w, row.d, row.k, row.m, oi + of, 0, 0,
      (match row.sec with
        | some sc => if oi + of = 0 then none else
            some ⟨s.R - row.m + (oi + of), oi + of + yi + yf, oi + of, sc.fan⟩
        | none => none), none⟩ := by
    unfold sr2lnProd; rw [hc]; rfl
  rw [heq] at hmem ⊢
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inr hmem))

/-- **The incidence factor of a nested block** with multiplicity `k`: the gate axes of the
envelope product if sparse, else its dense shape `(L, W, C)`. -/
def sr2lnFactor (s : Sr2Lists) (row : Sr2HighAnchor) (k : ℕ) : IncFactor :=
  match (sr2lnProd s row).isDense, (sr2lnProd s row).gate with
  | false, some g => .sparse ((sr2lnProd s row).axes g) k
  | _, _ => .dense (sr2lnProd s row).l (sr2lnProd s row).u (sr2lnProd s row).c k

/-- A factor allowed in a nested menu: some block's envelope factor (any multiplicity), or a
positive dense shape (padding, zero-rate wires). -/
def Sr2lnMenuFactor (L : Sr2LaySpec) (f : IncFactor) : Prop :=
  (∃ (j : Fin L.nb) (pc : ℚ) (row : Sr2HighAnchor) (grouped : Bool) (k : ℕ),
    (L.blk j).lrec = .nested pc row grouped ∧ f = sr2lnFactor (L.blk j).s row k) ∨
  (∃ (l w c : ℚ) (k : ℕ), f = .dense l w c k ∧ 0 < l ∧ 0 < w ∧ 0 < c)

/-- Every factor of a nested menu is admissible (gate certificates from `Sr2LaySpecOK.gate`). -/
theorem sr2ln_menuFactor_ok {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    {f : IncFactor} (hf : Sr2lnMenuFactor L f) : sr2FactorOK f := by
  have hσ : (0 : ℚ) < sr2LSlack := sr2LSlack_pos
  rcases hf with ⟨j, pc, row, grouped, k, hr, rfl⟩ | ⟨l, w, c, k, rfl, hl, hw, hc⟩
  · have hP := (sr2ln_blk_ok hr (hL.blk j)).2.2.2.product
    have := hP.u_pos; have := hP.u_lt_l; have := hP.u_lt_c
    unfold sr2lnFactor
    split
    · rename_i g hd hg
      have hgate := hL.gate j
      unfold Sr2laGateOK sr2stBlockLog at hgate
      rw [hr] at hgate
      exact hgate _ (sr2ln_prod_mem hd hg) hd g hg
    · simp only [sr2FactorOK]
      refine ⟨by linarith, by linarith, by linarith⟩
  · exact ⟨hl, hw, hc⟩

/-- **The nested layout core with its menu** (what remains of `sr2st_layout_nested`): a finite
incidence-product menu of nested factors, and from its native the layout core. -/
def Sr2lnCoreMenu (S : Sr2NodeSpec) (L : Sr2LaySpec) (b : ℕ → ℕ → List ℚ → ℚ)
    (wc : ℕ → ℕ → List ℕ → List ℕ → ℚ) : Prop :=
  ∃ menu : List (List IncFactor × ℕ), (∀ s ∈ menu, ∀ f ∈ s.1, Sr2lnMenuFactor L f) ∧
    (IncProdRate menu → Sr2LayCore S L b wc)

/-- **W16(d) from the nested core.** -/
theorem sr2st_layout_nested_of_coreMenu (S : Sr2NodeSpec) (L : Sr2LaySpec)
    (b : ℕ → ℕ → List ℚ → ℚ) (wc : ℕ → ℕ → List ℕ → List ℕ → ℚ) (hL : Sr2LaySpecOK S L)
    (h : Sr2lnCoreMenu S L b wc) : Sr2LayoutRate S L b wc := by
  obtain ⟨menu, hmenu, hcore⟩ := h
  exact ⟨menu, fun _ s hs f hf => sr2ln_menuFactor_ok hL (hmenu s hs f hf), hcore⟩

/-- **W16(d) from shared-core kind data**: nested kind data whose menu consists of nested
factors, plus the generic core (`sr2lc_core`). -/
theorem sr2st_layout_nested_of_kind (S : Sr2NodeSpec) (L : Sr2LaySpec)
    (b : ℕ → ℕ → List ℚ → ℚ) (wc : ℕ → ℕ → List ℕ → List ℕ → ℚ) (hL : Sr2LaySpecOK S L)
    (K : Sr2lcKindData S L) (hmenu : ∀ s ∈ K.menu, ∀ f ∈ s.1, Sr2lnMenuFactor L f)
    (hcore : IncProdRate K.menu → Sr2LayCore S L b wc) : Sr2LayoutRate S L b wc :=
  sr2st_layout_nested_of_coreMenu S L b wc hL ⟨K.menu, hmenu, hcore⟩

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
# W16(d) nested kind, item 1: the menu (`ModSr2LayNestedKindMenu`)

The menu of a nested spec `L` is the W14 type-grouping menu (`sr2itMenu`) over the block
templates. Type `j` is block `j`'s envelope factor `sr2lnFactor (L.blk j).s row (mult j)`; a
non-nested record, which never occurs in a nested spec, gets a fixed positive dense shape.

**The constants are fixed by `L` and the ledger slack, never by `ε`/`η`.**
* `sr2lnkCol L j`: the column rate `C_j` of a template: `c = A − X` for a sparse gate (its axes
  are normalized by `c`) and `1` for a dense shape (unnormalized axes).
* `sr2lnkQ L`: a common denominator of every rate of every block (state, order, saving, anchor
  rates, chunks, column rate). For `n ≥ 1` the block length `b′ = n · M · Q` makes all of
  `b′ · rate` natural numbers (`sr2lnk_bp_rate_nat`).
* `sr2lnkM L`: the base `M`, a common denominator of the normalized template lengths
  (`sr2ibMenuDen`), so all template floors are exact (`sr2lnk_exact`).
* `sr2lnkMult L n j = b′ C_j / M` (W13 `sr2ibMult`), exact: `mult_j · M = b′ · C_j`
  (`sr2lnkMult_spec`).
* `sr2lnkK L`: the grouping constant, `> 4 Σ_j c_j / sr2LSlack` for the per-unit costs
  `c_j = C_j · P_j` (`P_j` the template price per column), so the grouping overhead
  `(T/K) Σ c_j` of `sr2it_cost_le` is at most a quarter of the slack per unit of `T`
  (`sr2lnk_K_spec`).
* `sr2lnkB L = 2K + nb` bounds every copy count (`sr2it_copies_sum_lt`).
* `sr2lnkMenu L n = sr2itMenu (sr2lnkTy L n) (sr2lnkB L) (sr2lnkM L)`.

Results: `sr2lnkMenu_factor` (every factor is an `Sr2lnMenuFactor`, so `sr2ln_menuFactor_ok`
certifies it), `sr2lnkMenu_mem` (every grouping `ks ≤ B` is an entry), `sr2lnkTy_price`
(`M · price(ty_j) = b′ · c_j`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Templates -/

/-- The envelope factor template of a block record with multiplicity `m`. -/
def sr2lnkTyOf (b : Sr2Block) (m : ℕ) : IncFactor :=
  match b.lrec with
  | .nested _ row _ => sr2lnFactor b.s row m
  | _ => .dense 1 1 1 m

/-- Scaling a nested factor multiplies its multiplicity. -/
theorem sr2lnFactor_scale (s : Sr2Lists) (row : Sr2HighAnchor) (k m : ℕ) :
    sr2itScale k (sr2lnFactor s row m) = sr2lnFactor s row (k * m) := by
  unfold sr2lnFactor
  split <;> rfl

theorem sr2lnkTyOf_scale (b : Sr2Block) (k m : ℕ) :
    sr2itScale k (sr2lnkTyOf b m) = sr2lnkTyOf b (k * m) := by
  unfold sr2lnkTyOf
  split
  · exact sr2lnFactor_scale _ _ _ _
  · rfl

/-- Column rate of a block template: `c` (sparse gate) or `1` (dense or non-nested). -/
def sr2lnkColOf (b : Sr2Block) : ℚ :=
  match b.lrec with
  | .nested _ row _ =>
      match (sr2lnProd b.s row).isDense, (sr2lnProd b.s row).gate with
      | false, some _ => (sr2lnProd b.s row).c
      | _, _ => 1
  | _ => 1

/-- All rates of a block whose multiples by the block length must be natural numbers. -/
def sr2lnkRatesOf (b : Sr2Block) : List ℚ :=
  [sr2lnkColOf b, b.s.R, b.s.A, b.s.B, b.s.X, b.s.G, b.w, b.d, b.parent] ++
    match b.lrec with
    | .nested _ row _ =>
        [row.w, row.d, row.k, row.m, row.f, row.h, row.S, row.chunks.1, row.chunks.2.1,
          row.chunks.2.2.1, row.chunks.2.2.2, b.s.R - row.m, row.k - row.h]
    | _ => []

/-- The template rates `sr2ibFactorRates` at multiplicity `1`. -/
def sr2lnkTplRates (L : Sr2LaySpec) : List IncFactor :=
  (List.finRange L.nb).map fun j => sr2lnkTyOf (L.blk j) 1

/-- **The base `M`**: a common denominator of all normalized template lengths. -/
def sr2lnkM (L : Sr2LaySpec) : ℕ := sr2ibMenuDen (sr2lnkTplRates L)

/-- **The rate denominator `Q`** of all blocks. -/
def sr2lnkQ (L : Sr2LaySpec) : ℕ :=
  sr2ibDen ((List.finRange L.nb).flatMap fun j => sr2lnkRatesOf (L.blk j))

theorem sr2lnkM_pos (L : Sr2LaySpec) : 0 < sr2lnkM L := sr2ibMenuDen_pos _

theorem sr2lnkQ_pos (L : Sr2LaySpec) : 0 < sr2lnkQ L := sr2ibDen_pos _

/-- **The block length** `b′ = n · M · Q`. -/
def sr2lnkBp (L : Sr2LaySpec) (n : ℕ) : ℕ := n * (sr2lnkM L * sr2lnkQ L)

/-- Column rate of type `j`. -/
def sr2lnkCol (L : Sr2LaySpec) (j : Fin L.nb) : ℚ := sr2lnkColOf (L.blk j)

/-- **Copy count of type `j`** at block length `b′`: `b′ C_j / M`. -/
def sr2lnkMult (L : Sr2LaySpec) (n : ℕ) (j : Fin L.nb) : ℕ :=
  sr2ibMult (sr2lnkBp L n) (sr2lnkM L) (sr2lnkCol L j)

/-- The templates. -/
def sr2lnkTy (L : Sr2LaySpec) (n : ℕ) (j : Fin L.nb) : IncFactor :=
  sr2lnkTyOf (L.blk j) (sr2lnkMult L n j)

/-! ## 2. Exactness of the constants -/

theorem sr2lnk_rate_den_dvd (L : Sr2LaySpec) (j : Fin L.nb) {q : ℚ}
    (hq : q ∈ sr2lnkRatesOf (L.blk j)) : q.den ∣ sr2lnkQ L := by
  apply sr2ibDen_dvd
  exact List.mem_flatMap.mpr ⟨j, List.mem_finRange j, hq⟩

theorem sr2lnkCol_mem (L : Sr2LaySpec) (j : Fin L.nb) :
    sr2lnkCol L j ∈ sr2lnkRatesOf (L.blk j) := by
  simp [sr2lnkRatesOf, sr2lnkCol]

/-- **Every rate of a block times the block length is a natural number.** -/
theorem sr2lnk_bp_rate_nat (L : Sr2LaySpec) (n : ℕ) (j : Fin L.nb) {q : ℚ}
    (hq : q ∈ sr2lnkRatesOf (L.blk j)) (hq0 : 0 ≤ q) :
    ((⌊(sr2lnkBp L n : ℚ) * q⌋₊ : ℕ) : ℚ) = (sr2lnkBp L n : ℚ) * q := by
  apply sr2ib_mul_nat hq0
  exact (sr2lnk_rate_den_dvd L j hq).trans ⟨n * sr2lnkM L, by unfold sr2lnkBp; ring⟩

/-- The column rate of a nested block is positive (its envelope product passes the ledger). -/
theorem sr2lnkColOf_pos {b : Sr2Block} {pc : ℚ} {row : Sr2HighAnchor} {grouped : Bool}
    (hr : b.lrec = .nested pc row grouped) (hb : Sr2BlockOK b) : 0 < sr2lnkColOf b := by
  have hP := (sr2ln_blk_ok hr hb).2.2.2.product
  have := hP.u_pos; have := hP.u_lt_c; have := sr2LSlack_pos
  simp only [sr2lnkColOf, hr]
  split
  · linarith
  · exact one_pos

theorem sr2lnkColOf_nonneg (b : Sr2Block) (hb : Sr2BlockOK b) : 0 ≤ sr2lnkColOf b := by
  cases hr : b.lrec with
  | nested pc row grouped => exact (sr2lnkColOf_pos hr hb).le
  | _ => simp [sr2lnkColOf, hr]

/-- **Copy counts are exact**: `mult_j · M = b′ · C_j`. -/
theorem sr2lnkMult_spec {L : Sr2LaySpec} (hblk : ∀ j, Sr2BlockOK (L.blk j)) (n : ℕ)
    (j : Fin L.nb) :
    ((sr2lnkMult L n j : ℕ) : ℚ) * sr2lnkM L = (sr2lnkBp L n : ℚ) * sr2lnkCol L j := by
  apply sr2ibMult_spec (sr2lnkM_pos L) (sr2lnkColOf_nonneg _ (hblk j))
    (sr2lnk_rate_den_dvd L j (sr2lnkCol_mem L j))
  exact Dvd.intro_left n rfl


/-! ## 3. The grouping constant -/

/-- Per-unit cost of a template: `C_j · P_j` (sparse: column rate times normalized price;
dense: the matrix curve). -/
noncomputable def sr2lnkCostOf (b : Sr2Block) : ℝ :=
  match b.lrec with
  | .nested _ row _ =>
      match (sr2lnProd b.s row).isDense, (sr2lnProd b.s row).gate with
      | false, some g => ((sr2lnProd b.s row).c : ℝ) * (((sr2lnProd b.s row).axes g).price : ℝ)
      | _, _ => matrixCurve (sr2lnProd b.s row).l (sr2lnProd b.s row).u (sr2lnProd b.s row).c
  | _ => matrixCurve 1 1 1

/-- Per-unit cost of type `j`. -/
noncomputable def sr2lnkCost (L : Sr2LaySpec) (j : Fin L.nb) : ℝ := sr2lnkCostOf (L.blk j)

/-- Outer-bin rate `B_* = B − w − k − o + m` of a nested block (`0` otherwise). -/
def sr2lnkOuterRate (b : Sr2Block) : ℚ :=
  match b.lrec with
  | .nested _ row _ => b.s.B - b.w - row.k - (row.chunks.1 + row.chunks.2.1) + row.m
  | _ => 0

/-- **The grouping constant** `K`, from the ledger slack: `K > 4 (Σ_j |c_j| + Σ_j |B_*j|) / σ`
(the outer bins are grouped too, so their overhead `(Lr/K) Σ_j B_*j` must also be small). -/
noncomputable def sr2lnkK (L : Sr2LaySpec) : ℕ :=
  ⌈4 * ((∑ j, |sr2lnkCost L j|) + ∑ j, |((sr2lnkOuterRate (L.blk j) : ℚ) : ℝ)| +
      ∑ j, |((sr2stBlockK (L.blk j) : ℚ) : ℝ)| +
      ∑ j, |(((L.blk j).s.B - (L.blk j).w : ℚ) : ℝ)| +
      ∑ j, |(((L.blk j).s.R : ℚ) : ℝ)|) /
    (sr2LSlack : ℝ)⌉₊ + 1

theorem sr2lnkK_pos (L : Sr2LaySpec) : 0 < sr2lnkK L := Nat.succ_pos _

/-- **The grouping constant dominates the full sum**
`4 (Σ|c_j| + Σ|B_*j| + Σ|k_j| + Σ|B_j − w_j| + Σ|R_j|) / σ` (the row words of the nested
estimator are grouped too: their overhead `(Lr/K) Σ_j R_j` must fit the slack). -/
theorem sr2lnk_K_ge_R (L : Sr2LaySpec) :
    4 * ((∑ j, |sr2lnkCost L j|) + ∑ j, |((sr2lnkOuterRate (L.blk j) : ℚ) : ℝ)| +
      ∑ j, |((sr2stBlockK (L.blk j) : ℚ) : ℝ)| +
      ∑ j, |(((L.blk j).s.B - (L.blk j).w : ℚ) : ℝ)| +
      ∑ j, |(((L.blk j).s.R : ℚ) : ℝ)|) / (sr2LSlack : ℝ) + 1 ≤
      (sr2lnkK L : ℝ) := by
  unfold sr2lnkK; push_cast
  have := Nat.le_ceil (R := ℝ) (4 * ((∑ j, |sr2lnkCost L j|) + ∑ j, |((sr2lnkOuterRate (L.blk j) : ℚ) : ℝ)| +
      ∑ j, |((sr2stBlockK (L.blk j) : ℚ) : ℝ)| +
      ∑ j, |(((L.blk j).s.B - (L.blk j).w : ℚ) : ℝ)| +
      ∑ j, |(((L.blk j).s.R : ℚ) : ℝ)|) / (sr2LSlack : ℝ))
  push_cast at this
  linarith

/-- The grouping constant dominates `4 (Σ|c_j| + Σ|B_*j| + Σ|k_j| + Σ|B_j − w_j|) / σ` (the key
classes and the pool words are grouped too: their overheads `(Lr/K) Σ_j k_j` and
`(Lr/K) Σ_j (B_j − w_j)` must be at most `σ/4`). -/
theorem sr2lnk_K_ge_all (L : Sr2LaySpec) :
    4 * ((∑ j, |sr2lnkCost L j|) + ∑ j, |((sr2lnkOuterRate (L.blk j) : ℚ) : ℝ)| +
      ∑ j, |((sr2stBlockK (L.blk j) : ℚ) : ℝ)| +
      ∑ j, |(((L.blk j).s.B - (L.blk j).w : ℚ) : ℝ)|) / (sr2LSlack : ℝ) ≤
      (sr2lnkK L : ℝ) := by
  refine le_trans (le_trans ?_ (le_add_of_nonneg_right zero_le_one)) (sr2lnk_K_ge_R L)
  have hσ : (0 : ℝ) < (sr2LSlack : ℝ) := by sr2_slack
  have hr : (0 : ℝ) ≤ ∑ j, |(((L.blk j).s.R : ℚ) : ℝ)| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  apply div_le_div_of_nonneg_right _ hσ.le
  linarith

/-- The grouping constant dominates `4 (Σ|c_j| + Σ|B_*j|) / σ`. -/
theorem sr2lnk_K_ge (L : Sr2LaySpec) :
    4 * ((∑ j, |sr2lnkCost L j|) + ∑ j, |((sr2lnkOuterRate (L.blk j) : ℚ) : ℝ)|) /
      (sr2LSlack : ℝ) ≤ (sr2lnkK L : ℝ) := by
  refine le_trans ?_ (sr2lnk_K_ge_all L)
  have hσ : (0 : ℝ) < (sr2LSlack : ℝ) := by sr2_slack
  have hk : (0 : ℝ) ≤ ∑ j, |((sr2stBlockK (L.blk j) : ℚ) : ℝ)| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hp : (0 : ℝ) ≤ ∑ j, |(((L.blk j).s.B - (L.blk j).w : ℚ) : ℝ)| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  apply div_le_div_of_nonneg_right _ hσ.le
  linarith

/-- `x / K ≤ σ/4` for every `0 ≤ x ≤ Σ|c_j| + Σ|B_*j|`. -/
theorem sr2lnk_K_spec_of (L : Sr2LaySpec) {x : ℝ}
    (hx : x ≤ (∑ j, |sr2lnkCost L j|) + ∑ j, |((sr2lnkOuterRate (L.blk j) : ℚ) : ℝ)|) :
    x / (sr2lnkK L : ℝ) ≤ (sr2LSlack : ℝ) / 4 := by
  have hσ : (0 : ℝ) < (sr2LSlack : ℝ) := by sr2_slack
  have hK : (0 : ℝ) < (sr2lnkK L : ℝ) := by exact_mod_cast sr2lnkK_pos L
  have h1 := sr2lnk_K_ge L
  rw [div_le_iff₀ hσ] at h1
  rw [div_le_iff₀ hK]
  nlinarith



/-- **The key grouping overhead per unit is at most a quarter of the slack.** -/
theorem sr2lnk_K_spec_key (L : Sr2LaySpec) :
    (∑ j, |((sr2stBlockK (L.blk j) : ℚ) : ℝ)|) / (sr2lnkK L : ℝ) ≤ (sr2LSlack : ℝ) / 4 := by
  have hσ : (0 : ℝ) < (sr2LSlack : ℝ) := by sr2_slack
  have hK : (0 : ℝ) < (sr2lnkK L : ℝ) := by exact_mod_cast sr2lnkK_pos L
  have h1 := sr2lnk_K_ge_all L
  have hc : (0 : ℝ) ≤ ∑ j, |sr2lnkCost L j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hb : (0 : ℝ) ≤ ∑ j, |((sr2lnkOuterRate (L.blk j) : ℚ) : ℝ)| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hp : (0 : ℝ) ≤ ∑ j, |(((L.blk j).s.B - (L.blk j).w : ℚ) : ℝ)| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [div_le_iff₀ hσ] at h1
  rw [div_le_iff₀ hK]
  nlinarith

/-- **The pool-word grouping overhead per unit is at most a quarter of the slack.** -/
theorem sr2lnk_K_spec_pool (L : Sr2LaySpec) :
    (∑ j, |(((L.blk j).s.B - (L.blk j).w : ℚ) : ℝ)|) / (sr2lnkK L : ℝ) ≤
      (sr2LSlack : ℝ) / 4 := by
  have hσ : (0 : ℝ) < (sr2LSlack : ℝ) := by sr2_slack
  have hK : (0 : ℝ) < (sr2lnkK L : ℝ) := by exact_mod_cast sr2lnkK_pos L
  have h1 := sr2lnk_K_ge_all L
  have hc : (0 : ℝ) ≤ ∑ j, |sr2lnkCost L j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hb : (0 : ℝ) ≤ ∑ j, |((sr2lnkOuterRate (L.blk j) : ℚ) : ℝ)| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hk : (0 : ℝ) ≤ ∑ j, |((sr2stBlockK (L.blk j) : ℚ) : ℝ)| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [div_le_iff₀ hσ] at h1
  rw [div_le_iff₀ hK]
  nlinarith

/-- **The copy bound** `B = 2K + nb`. -/
noncomputable def sr2lnkB (L : Sr2LaySpec) : ℕ := 2 * sr2lnkK L + L.nb

/-! ## 4. The menu -/

/-- **The nested menu** at block multiplier `n`: all groupings of the templates with copy counts
`≤ B`, at base `M`. -/
noncomputable def sr2lnkMenu (L : Sr2LaySpec) (n : ℕ) : List (List IncFactor × ℕ) :=
  sr2itMenu (sr2lnkTy L n) (sr2lnkB L) (sr2lnkM L)

/-- A scaled template is a nested menu factor. -/
theorem sr2lnkTy_scale_factor (L : Sr2LaySpec) (n : ℕ) (j : Fin L.nb) (k : ℕ) :
    Sr2lnMenuFactor L (sr2itScale k (sr2lnkTy L n j)) := by
  unfold sr2lnkTy
  rw [sr2lnkTyOf_scale]
  unfold sr2lnkTyOf
  split
  · next pc row grouped h => exact Or.inl ⟨j, pc, row, grouped, _, h, rfl⟩
  · exact Or.inr ⟨1, 1, 1, _, rfl, one_pos, one_pos, one_pos⟩

/-- **Every factor of the nested menu is a nested menu factor.** -/
theorem sr2lnkMenu_factor (L : Sr2LaySpec) (n : ℕ) :
    ∀ s ∈ sr2lnkMenu L n, ∀ f ∈ s.1, Sr2lnMenuFactor L f := by
  intro s hs f hf
  unfold sr2lnkMenu sr2itMenu at hs
  obtain ⟨ks, -, rfl⟩ := List.mem_map.1 hs
  simp only [sr2itFactors, List.mem_ofFn] at hf
  obtain ⟨i, rfl⟩ := hf
  exact sr2lnkTy_scale_factor L n i (ks i)

/-- Every grouping with copy counts `≤ B` is a menu entry. -/
theorem sr2lnkMenu_mem (L : Sr2LaySpec) (n : ℕ) {ks : Fin L.nb → ℕ}
    (hks : ∀ j, ks j ≤ sr2lnkB L) :
    (sr2itFactors (sr2lnkTy L n) ks, sr2lnkM L) ∈ sr2lnkMenu L n :=
  sr2itMenu_mem _ _ hks

/-- Every factor of the menu is admissible, given the gate certificates. -/
theorem sr2lnkMenu_ok {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L) (n : ℕ) :
    ∀ s ∈ sr2lnkMenu L n, ∀ f ∈ s.1, sr2FactorOK f :=
  fun s hs f hf => sr2ln_menuFactor_ok hL (sr2lnkMenu_factor L n s hs f hf)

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
# W16(d) nested kind, item 1 (arithmetic): grouping a mixture (`ModSr2LayNestedKindGroup`)

The mixture weights `λ_j = L.lam xs j` vary with the parameters, but the menu is fixed. For a
total length `Lr` (bits at `N`-scale, `≈ (1 + O(η)) log₂ N`) and block length `b′`, block type `j`
needs `λ_j Lr` bits. Take `n_j = ⌈λ_j Lr / b′⌉` real blocks, `T = Σ n_j`, `t = ⌊T/K⌋` repetitions
and `k_j = ⌈n_j / t⌉` copies per mixed block (W14). Then (`sr2lnk_group`), once `Lr ≥ K b′`:

* `t ≥ 1` and every `k_j ≤ B = 2K + H` (so the grouping is a menu entry, `sr2lnkMenu_mem`);
* coverage: `λ_j Lr ≤ t k_j b′`;
* cost: for per-unit costs `c_j ≥ 0`,
  `b′ t Σ k_j c_j ≤ Lr Σ λ_j c_j + (Lr / K) Σ c_j + b′ (1 + H/K) Σ c_j`;
  with `K = sr2lnkK L` the middle term is `≤ (σ/4) Lr` (`sr2lnk_K_spec`) and the last one is a
  constant (absorbed in `C0`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- Real blocks of type `j`: `⌈λ_j Lr / b′⌉`. -/
noncomputable def sr2lnkNs {H : ℕ} (lam : Fin H → ℝ) (Lr : ℝ) (bp : ℕ) (j : Fin H) : ℕ :=
  ⌈lam j * Lr / bp⌉₊

/-- **Grouping a mixture.** -/
theorem sr2lnk_group {H : ℕ} (lam : Fin H → ℝ) (hlam : ∀ j, 0 ≤ lam j) (hsum : ∑ j, lam j = 1)
    {Lr : ℝ} {bp K : ℕ} (hbp : 0 < bp) (hK : 0 < K) (hLr : (K : ℝ) * bp ≤ Lr)
    (c : Fin H → ℝ) (hc : ∀ j, 0 ≤ c j) :
    let ns := sr2lnkNs lam Lr bp
    let t := sr2itRep K (∑ j, ns j)
    let ks := fun j => sr2itCopies t (ns j)
    0 < t ∧ (∀ j, ks j ≤ 2 * K + H) ∧ (∀ j, lam j * Lr ≤ (t * ks j * bp : ℕ)) ∧
      (bp : ℝ) * (t * ∑ j, (ks j : ℝ) * c j) ≤
        Lr * ∑ j, lam j * c j + Lr / K * ∑ j, c j + bp * (1 + H / K) * ∑ j, c j := by
  intro ns t ks
  have hbpR : (0 : ℝ) < bp := by exact_mod_cast hbp
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have hLr0 : 0 ≤ Lr := le_trans (by positivity) hLr
  -- `n_j` bounds
  have hn_ge : ∀ j, lam j * Lr / bp ≤ ns j := fun j => Nat.le_ceil _
  have hn_le : ∀ j, (ns j : ℝ) < lam j * Lr / bp + 1 := fun j =>
    Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (hlam j) hLr0) hbpR.le)
  have hT_ge : Lr / bp ≤ ((∑ j, ns j : ℕ) : ℝ) := by
    push_cast
    calc Lr / bp = ∑ j, lam j * Lr / bp := by
          rw [← Finset.sum_div, ← Finset.sum_mul, hsum, one_mul]
      _ ≤ ∑ j, (ns j : ℝ) := Finset.sum_le_sum fun j _ => hn_ge j
  have hKT : K ≤ ∑ j, ns j := by
    have : (K : ℝ) ≤ ((∑ j, ns j : ℕ) : ℝ) :=
      le_trans (by rw [le_div_iff₀ hbpR]; exact hLr) hT_ge
    exact_mod_cast this
  have ht : 0 < t := sr2itRep_pos hK hKT
  refine ⟨ht, fun j => ?_, fun j => ?_, ?_⟩
  · have := sr2it_copies_sum_lt ns hK hKT
    have hle : sr2itCopies t (ns j) ≤ ∑ i, sr2itCopies t (ns i) :=
      Finset.single_le_sum (f := fun i => sr2itCopies t (ns i)) (fun i _ => Nat.zero_le _)
        (mem_univ j)
    exact (hle.trans_lt this).le
  · have h1 : ns j ≤ t * ks j := sr2itCopies_ge ht (ns j)
    have h1' : (ns j : ℝ) ≤ (t * ks j : ℕ) := by exact_mod_cast h1
    have := hn_ge j
    rw [div_le_iff₀ hbpR] at this
    push_cast at h1' ⊢
    nlinarith
  · have hcost := sr2it_cost_le (K := K) ns c hc
    have hsc : 0 ≤ ∑ j, c j := Finset.sum_nonneg fun j _ => hc j
    have hT_le : ((∑ j, ns j : ℕ) : ℝ) ≤ Lr / bp + H := by
      push_cast
      calc ∑ j, (ns j : ℝ) ≤ ∑ j, (lam j * Lr / bp + 1) :=
            Finset.sum_le_sum fun j _ => (hn_le j).le
        _ = Lr / bp + H := by
            rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul, hsum, one_mul]
            simp
    have hnc : ∑ j, (ns j : ℝ) * c j ≤ Lr / bp * ∑ j, lam j * c j + ∑ j, c j := by
      calc ∑ j, (ns j : ℝ) * c j ≤ ∑ j, (lam j * Lr / bp + 1) * c j :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hn_le j).le (hc j)
        _ = Lr / bp * ∑ j, lam j * c j + ∑ j, c j := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => by ring
    have hTK : ((∑ j, ns j : ℕ) : ℝ) / K * ∑ j, c j ≤ (Lr / bp + H) / K * ∑ j, c j := by
      gcongr
    have key : (t : ℝ) * ∑ j, (ks j : ℝ) * c j ≤
        Lr / bp * ∑ j, lam j * c j + ∑ j, c j + (Lr / bp + H) / K * ∑ j, c j := by
      have := hcost.trans (add_le_add hnc hTK)
      simpa [ks, t] using this
    calc (bp : ℝ) * (t * ∑ j, (ks j : ℝ) * c j)
        ≤ bp * (Lr / bp * ∑ j, lam j * c j + ∑ j, c j + (Lr / bp + H) / K * ∑ j, c j) :=
          mul_le_mul_of_nonneg_left key hbpR.le
      _ = Lr * ∑ j, lam j * c j + Lr / K * ∑ j, c j + bp * (1 + H / K) * ∑ j, c j := by
          field_simp
          ring

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# W16(d) nested kind data: glue (`ModSr2LayNestedKind`)

Remaining, in order:
1. **Dims bounds** for `sr2lnkd_frame_ok`: `numI ≤ BC^t`, `PR t ≤ AC^t`, and
   `PM t·(numJ/nP/PJ t + 1) ≤ AB^t` (`sr2lnklm_slot_ov` + `sr2lnks_slots_lt` remove the slot
   overflow). They need the template dims (`IncFactor.dims1`, `sr2ib_ofAxes_exp`), argued as in
   `sr2lnks_size_core`. Then the price: `nOut ≤ 4 PO` (`sr2lnklm_nOut_le`), `sr2lnkmp_mix`, and
   the `b′/b = n/nc` inflation, absorbed by choosing `nc` large.
2. **Choice of `nc`** (hence `n = sr2lnkcN L nc`) from the estimator's block-scale error
   (`sr2ln_chi_scaled`) and the content/capacity ratio. Choose `om` (the omitted permutations)
   by finite search (`sr2lsf_exists_tests_le`).
3. **Tuples** with the multi-receiver builder (ModSr2LayTupMulti, ModSr2LayTupMultiOK; proved,
   standard axioms). The bundle `sr2ltm_ok hlab hmono hPv` gives shape (with lMass),
   exact_cnt/sum at `fam.box a`, etup_lt, inc (`redI = sr2lcInc`), pre_ne, epre_lt and
   cand ≤ capA·lMass; `sr2ltm_lMass` (phase-independent). For cand ≤ N^η ω, combine
   `sr2ltm_cand` with `sr2lvkdt_omega`. Both populations use it because the frame is on the box.
   The obligation is `Sr2ltmLabOK`. In particular:
   * `all` (completeness): every label of a donor's tuple must have a box point, virtual if
     ≥ nP.
   * `cls`: in union mode the class depends only on `(τ, ρ, label)`. This holds for
     `addr.cls = tag a + PA·v`.
   The outside population uses union mode (labels = receiving individuals). The inside one uses
   donor mode or union mode with a single label.
4. **Estimator**: rational, built from `sr2lakrPotQ` + `sr2lakr_pot_final`
   (ModSr2LayAffineKindRat). Tests run over inside tag pairs of one family and outside
   (tag, other family) pairs. The per-block factor is `θ^{σ}` with a rational `θ ≥ 2^{−u}`
   (`sr2lvkdTheta`). Digits of distinct tags and families are independent, so the means factor
   per block (`sr2ln_inside/outside_block_le`). The RAM computes the per-block means by brute
   force over the constant-size permutation sets.
5. Define `sr2lnkFam` with `n := sr2lnkcN L nc` and `hcap := sr2lnkc_caps hk hL nc`, or keep
   `hcap` as a parameter and instantiate it.
Pitfalls:
* With `variable (Z : Sr2lnkdSplit Γ)`, a def whose body does not mention `Z` does not take it,
  so `Z.foo` fails. Give such defs an explicit `(Y : Sr2lnkdSplit Γ)` binder.
* In `sr2lnkc_tmpl`, `split` on the `sr2lnklmDense` match splits the wrong match. State the
  `sr2lnFactor` unfolding as an `rfl` lemma and `cases` on `isDense`/`gate`.
* Large `nlinarith` calls time out in the caps proof. Prove an explicit `ring` identity and
  finish with `linarith`.

Remaining, in order:
1. **Sizes.**
   * Choose the content length `b` and the widths per template: `fT = b·m`, `fS = b(S−o_i+f)`,
     `oT = b·n_o`, `oS = b·o`, `tg = b(k − y)`, `ch = b·y`, `us = b·U`, `sl = b(w−G)`.
   * The totals are `Σ` over `Lr` with `t`/`ks` from `sr2lnk_group`. Set `nPv := max nP PA` (or
     `PA`). Show `numR ≤ PV`, `nP ≤ PA`, `SLOTS < PJ` from `Sr2SizeEta`/`Sr2PoolIn` at
     `Lr = (1+O(η))log₂N`.
   * The price is `nOut·2^{Mt·price} ≤ 4·PO·…`, using `PO = 2^{Σ b(fT+fS+us)} = 2^{Lr·B_*}` and
     `sr2lnkmp_mix`.
2. **Digits `fp`.** Fixed-word permutations per (block, tag) are the `φ`-digits. Their decoding
   (`rad`, `nd`) is a design choice; it must fit the estimator.
3. **Tuples.** `sr2lvt` (ModSr2LayVisKindTup) is single-receiver (`rp` unique per tuple) and
   takes the frame on `nP`, not the box `nPv`.
   * Inside population (one receiver tag): usable once `nPv = nP`, or after a box variant.
   * Outside population (union, labels g): needs a labelled/box generalization of `sr2lvt` (ePre
     labels, `rpool` per label). Plan it with the steward before building.
4. **Estimator.** Main's constraint (14:2x): the core RAM computes `pe` exactly in integers, so
   the potential must be rational. Replace real `2^{−u}` by rational upper bounds
   `θ ≥ 2^{−u}` within a factor `1 + 1/n²` (O(1) loss). Reuse candidate: ModSr2LayVisKindEst
   (`sr2lve*`: binary tag digits, pluggable per-pair factor `T`, `sr2lvePeC`).
5.
Pitfalls:
* In `sr2lnkl_enc_inj_lt`, use `have e := …; exact e`. With an expected type, `val` unifies with
  the field definition (`jf`, `af` unfold to `sr2lnklFld`) and the application mismatches.
* `Γ.dense g` is a `Bool`. Use `cases hd : Γ.dense g` and
  `simp only [gAbu, hd, Bool.false_eq_true, ↓reduceIte]`.

* `nd·rad ≈ #blocks·(N^k + N^{k−h})·const`.
* `Tpe` recomputed from scratch is ≲ `N^{R+2k}` (closed-form per-block means over rows × ordered
  tag pairs) plus input scans `N^{R+A} + N^{R+B}`.
* Setup gives `k + d + σ ≤ w ≤ 1/3`, `A, B ≥ 3/4` and `R > 2/3 − w`. So
  `F − d − (R + 3k) > 1/2` and `F − d − (R + A + k) ≥ B − d − k > 0`.

Remaining, in order:
1.  Blocks `β = (s, g, c)` with
   `c < ks_g`. Each block takes consecutive content slices: targets of `v` (`m + n_o`); tag of
   `a` (`k`, chunks inside); sources of `a` (`b + f` fixed, `o_i + o_f` omitted, `U` unused);
   slot bits of `j / nP`. Put the content at length `b < b′` so the ABU capacity
   `2^{b′(o+y)} ≥ 2^{sO+nC}·2K` (`sr2ib_capacity_nat`).
   * Sparse block: acu/cu from `sr2lnkb*`; abu = key·E + ordinal; outer += the permuted fixed
     word `sr2lnkbPw (fixPerm tag)` and the unused sources; mpre += slot + tag minus chunks.
   * Dense block (`ACU = ABU = CU = 1`, digits 0, table `fun _ _ _ => 1`): rpre += the raw omitted
     word; mpre += slot + full tag + original omitted sources.
   * Classes: `cls (v, a) = (v, tag a)` with `nCls = numR · 2^{tag bits} ≤ numR · nPv`
     (new `sz` conjunct). `nPv = 2^{pool content bits}`.
   * Then `sr2lnkf_ok` gives the frame field.
2.
   Then carve `Sr2lnkRam S L n sr2lnkFam kη` into
   `ModSr2LayNestedKindRamStubs`.
3. `Sr2lnkMath`: price from `sr2lnk_group` + `sr2lnkmp_mix`; tuples/exactness; estimator.

Pitfalls: `sr2lnkfA/B/C ent` are defs over `incMixUs`. `rw` does not see through them, so use
`show`/`.trans` (see `sr2lnkf_phi_at`). Keep `Sr2Tup`/StepDefs current: labelled ePre, `rpool`,
`nLab` (steward ad5f9553197fcb3cf).

New files:
* `ModSr2LayNestedKindStubs`: the split `Sr2lnkMath S L n fam` (kη, tiles, famOK, tile_at)
  + `Sr2lnkRam S L n fam kη` (ram, cost), assembled by `sr2lnk_kind_of_parts har M R`. Stub
  `sr2lnk_kind (hk hL hset har) : Sr2lnkKind S L`.
* `ModSr2LayNestedDone`: `sr2st_layout_nested_done : type_of% @sr2st_layout_nested` from
  `sr2lnk_kind` and `sr2lc_core`. So W16(d) = `sr2lnk_kind` + the shared core.

* **Labelled preimages** (approved by main). Union tuples of the outside population need them:
  with pool-free ePre, two receiving tags of one family at the same row v get cross-credited. New
  `Sr2Tup`: ePre entries `(p, g)` (read position, receiver label); lPre pool-free, ONE record
  per donor; `rpool : donor → label → Option (Fin nP)`. rpool is stored as a per-donor table
  (pool+1 or 0) behind the 4th donor word, with `nLab` labels; single receivers use g = 0. redI is
  the full product |ePre|·|lPre|.
* **Pool box** (applied in LayCoreDefs): `Sr2lcFam.nPv ≥ nP`. Frames, edges, inc and cand live on
  box points, so union pairs whose receiving pool is ≥ nP are (virtual) edges and `inc` holds.
  Do NOT split union rows per label: that costs N^h in cR and lMass.
* Strict cross cap `G + sr2stCrossCap < A` in Sr2LaySpecOK, with cap
  `max(min m (S−o_i) + min (R−m) o_i, min m f + min (R−m) o_f)`. `G′ ≤ B′` is structural
  (`sr2lnk_cross_B`).

1. **Finite local tables are constants, not digits.** `incPhi` repeats ONE block table over the
   `t` repetitions, so the omitted chunk tables κ (y_i ↦ perm of n_o+o_i), ψ (y_f ↦ perm of
   n_o+o_i+o_f) and the W12 balanced prefix permutation `pre` (Sr2IncRec, on 2^{b(n_o+o)} words)
   are one choice per block type, independent of N. Choose them by finite search, minimizing
   Σ_tests (local omitted factor)/(its mean); this loses a constant per block, absorbed by n.
   The RAM program embeds them as constants. The only N-dependent digits are the fixed-word
   permutations: ι per (block, full tag) on m+b positions and φ per (block, family) on m+b+f.
   So nd ≈ #blocks·(N^k + N^{k−h}) and rad is constant. CHECK that Tpe ≤ N^{F−d−k+O(η)}:
   pe is a sum over tag pairs, N^{k+h} inside and N^{2k−h} outside.
2. **Content vs capacity.** ABU = 2^{b′(o+y)} must also hold the ordinal (log E bits). So the
   words use a content length b < b′ (e.g. b = (n−n₀)MQ) inside the b′-capacity dims
   (`sr2ib_capacity_nat`).
3. **Dense nested blocks** (o = 0, `sr2lnFactor = .dense l u c`, ACU = ABU = CU = 1) need a separate
   frame: row = omitted targets in AC, no Sr2IncRec. The dense price
   `matrixCurve ≤ dense < bound` is still open.
4. **Total length** Lr = ⌈(1 + η/δ_L)·log₂N⌉ + O(1), with δ_L > 0 the least per-block margin
   (R_j > 1/3, room U_j ≥ σ, w_j − G_j > 0). Then the target, pool and slot bits of an instance
   with `Sr2SizeEta … η` fit, and the price stays within N^{O(η)}.
5. **Tuples.** Inside: τ = (λ, λ′, values of the donor sources at Q∖P). Child row = values at
   Q∩P (cR ≈ N^{R−σ}), vOf from the receiver's permutation; child name = remaining sources + slot
   (row-independent jOf). Outside: τ = (λ, family F′, values at env∖P), child row = envelope
   values at env∩P, labels g = receiving individual names. The receiving point of a label is a
   box point; rpool(D, g) is enc(F′, g, the donor's bits at g's source positions).
   It
   owns only the dense visible frame (ModSr2LayVisKindFrame, prefix sr2lvf, per-tag position
   assignment). The projected/IncRec frame layer is ours.
6. **Classes** cls(v, a) = (v, tag a) on box points.
7.
   * ModSr2LaySparseFrame `sr2lsf_ok`: generic `Sr2lcFrameOK` for sparse entries. Instantiate
     with nP := nPv and π := fam.pv π.
   * `sr2lsf_powTab_grpFun`: k identical copies per group.
   * `sr2lsf_phi_one_types`.
   * `sr2lsf_exists_tests_le`: the finite-search "table good for all tests" step of decision 1.
   * ModSr2LayVisKindProjTable `sr2lvkpt_good_table`.
   * ModSr2LayVisKindProjXfer: edges, For, Inc, Cand and keycls transfer between frames with the
     same key relation and classes.

Proved:
It needs `hset`, `Sr2lnkKind`,
  and the core in the form of `sr2lc_core`, including its bounded-state hypothesis `hS`, which
  `sr2lnk_state_bdd` discharges from `Sr2StepSetup` with `W = 1/3`.
* Item 1, the menu (ModSr2LayNestedKindMenu). Every constant comes from `L` and `sr2LSlack`
  only: `M`, `Q`, `b′ = n·M·Q`, the copy counts `mult_j` (exact: `sr2lnkMult_spec`), `K`
  (`sr2lnk_K_spec`) and `B = 2K + nb`. `sr2lnkMenu_factor` and `sr2lnkMenu_mem` hold. The block
  multiplier `n` is still free: fix it in item 4 from the χ block-scale error
  (`sr2ln_chi_scaled`: `(M+S+F+1)` factor per block, so `n` with `log(b′)/b′ ≤ σ/8` per unit)
  and from the ordinal bits (W13 `sr2ib_capacity_nat`).
* Item 1, the arithmetic (ModSr2LayNestedKindGroup). `sr2lnk_group` turns any mixture weights
  `λ` at total length `Lr ≥ K b′` into a menu grouping `(t, ks)`, with coverage and the price
  bound `b′ t Σ k_j c_j ≤ Lr Σ λ_j c_j + (Lr/K) Σ c_j + O(1)`.
* Item 2, the generic part (ModSr2LayNestedKindPhi):
  * `Sr2lnkLocFun` (one nonzero `cu` per `(acu, abu)`) gives `phi_fun` from `phi_on`
    (`sr2lnk_phi_fields`).
  * `sr2lnk_locFun_split`: a Kronecker product `sr2itPhi` of locally functional group tables is
    locally functional.
  * `sr2lnk_incRec_grpFun`: the W12 indicator `Sr2IncRec.phi` is locally functional.
  * `sr2lnk_phi_one` gives `phi_on` blockwise.
  * `sr2lnk_func_of_dec` gives `func` from a name decoder `(outer bin, mid) ↦ j`.
  * `sr2lnk_cls_ne_of_inj` gives `cls_ne` from injectivity of `P ↦ (bin, row, cls)`.

* Item 2, the price ledger (ModSr2LayNestedKindPrice). `sr2lnk_cost_sparse`: the per-unit
  cost of a sparse template is its envelope allowance. `sr2lnk_budget_eq`:
  `alloc + w + B_* = F − d − sr2Eps` with `B_* = B − w − k − o + m` (`sr2lnkOuterOf`).
  `sr2lnk_budget_mix` mixes this over `λ`:
  `Σ λ_j (alloc_j + w_j + B_*j) ≤ F(S.st) − S.d − sr2Eps`. With `sr2lnk_group`
  (overhead `≤ σ/4`), this pays `price` for the sparse blocks. Dense blocks are still open:
  they need `matrixCurve l u c ≤ dense < bound`.

Later interface changes (12:45–13:05; re-read ModSr2LayCoreDefs and ModSr2StepDefs before
writing fields):
* `Sr2lcFamOK.child_G`: `cs.G ≤ cs.B ∧ cs.G ≤ cs.A` for every tuple.
* `Sr2lcFamOK.work`: the core's own work `sr2lcWork … ≤ N^{F−d+η}`.
* `Sr2lcFamOK.sz`: `nd, rad ≤ N^K0`, and `nCls, nOut ≤ N^K0` at good digits.
* `Sr2lcKindRam` gains `iDims/Tdm/dims` (it writes `nd, rad`); cost
  `nd·rad·(Tpe+1) + Tdm + …`.
* `sr2lc_core K b wc hS` (the `core` hypothesis below has exactly this shape).
* Histogram product: `Sr2lcFam.si/tile`, `Sr2lcKindData.tiles/tiles_pos/tile_at`,
  `Sr2lcFamOK.hist` (from the setup-cost histogram term) and `tsz`; `dims` also writes `si`.
* Pool box: `Sr2lcFam.nPv`, `hPv : nP ≤ nPv`. Frames and `etup` live on `nPv` (`fam.pv π`,
  `fam.box a`), tuples on `nP`. **Nested:** pick `nPv` (e.g. a power of two) so that virtual
  receivers (label `g` of row `v`) are box points `(v, a)` with `a ≥ nP`; then every `redI` pair
  is an edge incidence and `inc` holds with the full product.
* `Sr2lcKindData` has `m : ℕ` and `har : Sr2Arity S m`.
* `Sr2Tup.ePre` is pool-free (`Finset ℕ`), the debit is at the donor's own pool, and
  `epre_lt` is `q < rd.eOff numR`.

* `Sr2lcFrame` has `nOut` (outer bins `bin / ACU^t`), `nCls` and `cls` (phase classes;
  `ξ : ℕ → ZMod 2^w` is indexed by class).
* `func` only concludes `j₁ = j₂`, from equal *outer* bin and mid.
* `phi_on`/`phi_fun` use the inner bin `bin % ACU^t`.
* `price`/`isize` are multiplied by `nOut`.
* Every φ-field of `Sr2lcFamOK` is required only at good digits (`pe (digits φ) ≤ peB`).

Remaining, in order:
2. **Frames.** A point `(v, a)`: the bits of `v` are targets. `a` = tag (k bits: family k−h,
   individual h) + sources. Names `j ↔ (π j, j / nP)` (`Sr2PoolIn`). Per repetition `s < t` and
   per type-`j` copy, a block of `b′` N-scale bits holds `b′·rate` positions of each word.
   * Fixed word: `m` targets, `b` individual sources and `f` family sources, permuted by the
     tag's local permutations `ι_λ` (on `m+b`) and then `φ_fam` (on `m+b+f`). These are digits
     of `φ`, one local permutation per (tag, block), and they go to the outer bin together with
     the unused sources.
   * Omitted word: `n_o = R−m` targets and `o_i, o_f` sources, permuted by `κ[chunk y_i]` and
     `ψ[chunk y_f]`. The targets go to the inner bin (ACU: rate `r−d = n_o`) and the sources go
     to the row suffix (CU: rate `d = o`). The unused targets go to the row prefix.
   * Middle (AB·ABU): slot, tag, original omitted source bits, the chunks `y_i + y_f`, and the
     W12 neighbor ordinal (`Sr2IncRec` per block type, `sr2if_balanced_exists`).
   * Φ: per group `sr2itPhi` of the W12 `phiList`. Then `split/lenΦ/binΦ` come from
     `sr2itPhi_mix`/`sr2itPhi_bin`, `phi_fun` from `sr2lnk_phi_fields`, and `func` from
     `sr2lnk_func_of_dec`.
   * Classes: `cls(v, a) = (v, tag a)` for the outside population, and the point itself
     inside. `cls_ne` comes from `sr2lnk_cls_ne_of_inj`, since bin, row and tag determine the
     sources.
   * Sizes (`nI/nBin/nMid/nRow`, `price`, `isize`, `tlog`) come from `sr2lnk_group` with
     `Lr = (1 + O(η)) log₂ N` and the ledger: per block `alloc_j + w_j + outer_j ≤ F_j − d_j`,
     where `outer = B − w − k − o + m` (`B_*` of family_axes (1)), then mix with
     `Sr2LaySpecOK.st/w/d`.
3. **Tuples and exactness.** Use concise §3 "A rectangle" with `sr2ln_child_F`. Inside: one
   receiver tag at a time, population 0, child `(k,0,0,0)`, crossing `sr2lnSigIn`. Outside: the
   receiving family's envelope, population 1 (or 0 when individual), child `(k,0,h,S)`, crossing
   `sr2lnSigOut`. Note the new `L.sel` selector (main, 12:3x): `alt j p α` uses `sel p α j`.
4. **Estimator.** Potential `Σ_{p,α} moment/bound` through `ModSr2LayCondMean`. The mean bound
   per block comes from `sr2ln_inside/outside_block_le`, `sr2ln_chunk_moment_le` and
   `sr2ln_score_split`, and the product over blocks from `sr2ln_chunk_pair_sum`.
5. **RAM procedures** (`Sr2lcKindRam`) and `cost`.

Pitfalls: `sr2lnkK` is noncomputable (a real ceiling); the menu is too, through `sr2itMenu`.
In `sr2lnk_group` the `let`-bound `t`/`ks` do not unfold for `omega`, so state the bounds with
`Finset.single_le_sum (f := …)` and close them with `trans`.
-/

namespace APSPResearch.Modular.SharedRows

/-- **Nested kind data**: kind data for the shared core whose menu is the nested menu at some
block multiplier `n`. -/
def Sr2lnkKind (S : Sr2NodeSpec) (L : Sr2LaySpec) : Prop :=
  ∃ (n : ℕ) (K : Sr2lcKindData S L), K.menu = sr2lnkMenu L n

/-- W16(d) from nested kind data with the nested menu and the core for it. -/
theorem sr2lnk_layout_of_kind (S : Sr2NodeSpec) (L : Sr2LaySpec) (b : ℕ → ℕ → List ℚ → ℚ)
    (wc : ℕ → ℕ → List ℕ → List ℕ → ℚ) (hL : Sr2LaySpecOK S L) (n : ℕ)
    (K : Sr2lcKindData S L) (hm : K.menu = sr2lnkMenu L n)
    (hcore : IncProdRate K.menu → Sr2LayCore S L b wc) : Sr2LayoutRate S L b wc :=
  sr2st_layout_nested_of_kind S L b wc hL K (by rw [hm]; exact sr2lnkMenu_factor L n) hcore

theorem sr2st_layout_nested_of_nestedKind (S : Sr2NodeSpec) (L : Sr2LaySpec)
    (b : ℕ → ℕ → List ℚ → ℚ) (wc : ℕ → ℕ → List ℕ → List ℕ → ℚ) (hL : Sr2LaySpecOK S L)
    (hK : Sr2lnkKind S L)
    (hcore : ∀ K : Sr2lcKindData S L, IncProdRate K.menu → Sr2LayCore S L b wc) :
    Sr2LayoutRate S L b wc := by
  obtain ⟨n, K, hm⟩ := hK
  exact sr2lnk_layout_of_kind S L b wc hL n K hm (hcore K)

/-- **Bounded states from the setup estimate** (the hypothesis `hS` of `sr2lc_core`):
`R, A, B ≥ 0` and `w ≤ 1/3` at every served parameter (`Sr2StateInv`: `w ≤ 1/3 − σ`,
`A, B ≥ 3/4 + σ`, `R + G ≥ 2/3 + σ + t`, `G < w`). -/
theorem sr2lnk_state_bdd {S : Sr2NodeSpec} {L : Sr2LaySpec} (hset : Sr2StepSetup S L) :
    ∃ W : ℚ, ∀ xs, S.dom xs → 0 ≤ (S.st xs).R ∧ 0 ≤ (S.st xs).A ∧ 0 ≤ (S.st xs).B ∧
      S.w xs ≤ W := by
  refine ⟨1 / 3, fun xs hxs => ?_⟩
  obtain ⟨parent, t, ht, h⟩ := hset xs hxs
  have hσ : (0 : ℚ) < sr2LSlack := sr2LSlack_pos
  have := h.w_lt; have := h.A_gt; have := h.B_gt; have := h.RG; have := h.G_lt
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem sr2st_layout_nested_of_core (S : Sr2NodeSpec) (L : Sr2LaySpec)
    (b : ℕ → ℕ → List ℚ → ℚ) (wc : ℕ → ℕ → List ℕ → List ℕ → ℚ) (hL : Sr2LaySpecOK S L)
    (hset : Sr2StepSetup S L) (hK : Sr2lnkKind S L)
    (core : ∀ K : Sr2lcKindData S L,
      (∃ W : ℚ, ∀ xs, S.dom xs → 0 ≤ (S.st xs).R ∧ 0 ≤ (S.st xs).A ∧ 0 ≤ (S.st xs).B ∧
        S.w xs ≤ W) → IncProdRate K.menu → Sr2LayCore S L b wc) :
    Sr2LayoutRate S L b wc :=
  sr2st_layout_nested_of_nestedKind S L b wc hL hK fun K => core K (sr2lnk_state_bdd hset)

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# W16(d) nested kind data: the split into math and RAM (`ModSr2LayNestedKindStubs`)

`Sr2lcKindData S L` (ModSr2LayCoreDefs) is split at a family map `fam : ℚ → Sr2lcFamMap` into
* `Sr2lnkRam S L n fam kη ηmax`: the four kind procedures plus `dims`, and their cost (item 5).

`sr2lnk_kind_of_parts` assembles them into `Sr2lnkKind S L`.

Stub: `sr2lnk_kind`, the whole nested kind data. `ModSr2LayNestedDone` closes
`sr2st_layout_nested` from it and the shared core `sr2lc_core`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- **The math half of nested kind data** at the family map `fam`: every field of
`Sr2lcKindData` except the arity and the RAM procedures, with the menu fixed to
`sr2lnkMenu L n`. -/
structure Sr2lnkMath (S : Sr2NodeSpec) (L : Sr2LaySpec) (n : ℕ) (fam : ℚ → Sr2lcFamMap) where
  kη : ℕ
  tiles : ℚ → List (ℚ × ℚ × ℚ)
  tiles_pos : ∀ η, ∀ s ∈ tiles η, 0 < s.1 ∧ 0 < s.2.1 ∧ 0 < s.2.2
  /-- The largest slack of the math (`sr2lnkEmax`). -/
  ηmax : ℚ
  ηmax_pos : 0 < ηmax
  famOK : ∀ η : ℚ, 0 < η → η ≤ ηmax → ∃ (N0 : ℕ) (C0 : ℝ) (K0 : ℕ), 1 ≤ N0 ∧ 0 ≤ C0 ∧
    ∀ (lim : Light.Limits) (N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
      (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
      (π : Fin numJ → Fin nP) (POOL SLOTS BASE : ℕ),
      N0 ≤ N → Sr2lcPre S η N es inst μ csr lim π POOL SLOTS BASE →
      Sr2lcFamOK S L (sr2lnkMenu L n) N es (kη * η) C0 K0 inst π (Sr2lcRd.ofCsr csr)
        (fam η N es inst π (Sr2lcRd.ofCsr csr))
  tile_at : ∀ (η : ℚ) (N : ℕ) (es : List ℕ) {numR numI numJ w nP : ℕ}
    (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI w),
    (tiles η)[(fam η N es inst π rd).si]? = some (fam η N es inst π rd).tile

/-- **The RAM half of nested kind data** at the family map `fam` and slack multiplier `kη`:
the kind procedures at every slack and their cost at slacks `η ≤ ηmax`. -/
structure Sr2lnkRam (S : Sr2NodeSpec) (L : Sr2LaySpec) (n : ℕ) (fam : ℚ → Sr2lcFamMap)
    (kη : ℕ) (ηmax : ℚ) where
  ram : ∀ η : ℚ, 0 < η → η ≤ ηmax → Sr2lcKindRam S L (sr2lnkMenu L n) η (fam η)
  cost : ∀ (η : ℚ) (hη : 0 < η) (hηm : η ≤ ηmax), ∃ (N0 : ℕ) (C : ℝ) (K : ℕ), 0 ≤ C ∧ ∀ (N : ℕ) (es : List ℕ)
    {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (rd : Sr2lcRd numI w), N0 ≤ N → S.dom (es.map (srExchRate N)) →
    (((fam η N es inst π rd).nd * (fam η N es inst π rd).rad * ((ram η hη hηm).Tpe N es + 1) +
        (ram η hη hηm).Tdm N es + (ram η hη hηm).Tfr N es + (ram η hη hηm).Ted N es +
        (ram η hη hηm).Ttu N es : ℕ) : ℝ) ≤
      sr2lcPow C K N (sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) +
        kη * η)

/-- **Assembly**: the math and RAM halves at a common family map give nested kind data. -/
noncomputable def sr2lnkKindData {S : Sr2NodeSpec} {L : Sr2LaySpec} {m : ℕ} (har : Sr2Arity S m) {n : ℕ}
    {fam : ℚ → Sr2lcFamMap} (M : Sr2lnkMath S L n fam) (R : Sr2lnkRam S L n fam M.kη M.ηmax) :
    Sr2lcKindData S L where
  menu := sr2lnkMenu L n
  m := m
  har := har
  kη := M.kη
  tiles := M.tiles
  tiles_pos := M.tiles_pos
  fam := fam
  ηmax := M.ηmax
  ηmax_pos := M.ηmax_pos
  famOK := fun η hη hηm => M.famOK η hη hηm
  tile_at := M.tile_at
  ram := fun η hη hηm => R.ram η hη hηm
  cost := fun η hη hηm => R.cost η hη hηm

theorem sr2lnk_kind_of_parts {S : Sr2NodeSpec} {L : Sr2LaySpec} {m : ℕ} (har : Sr2Arity S m)
    {n : ℕ} {fam : ℚ → Sr2lcFamMap} (M : Sr2lnkMath S L n fam) (R : Sr2lnkRam S L n fam M.kη M.ηmax) :
    Sr2lnkKind S L :=
  ⟨n, sr2lnkKindData har M R, rfl⟩

set_option linter.unusedVariables false in
def sr2lnk_kind.stmt (S : Sr2NodeSpec) (L : Sr2LaySpec) (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) (hset : Sr2StepSetup S L) {m : ℕ} (har : Sr2Arity S m)
    (hF : Sr2StepFBound S) (hlam : Sr2LamImpl S L m) (hbd : Sr2DomBd S) (_ :
    Sr2lnkKind S L) :
    Prop := True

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
# W16(d) nested kind, item 2 (generic part): `phi_on` / `phi_fun` from one local table
(`ModSr2LayNestedKindPhi`)

The frame's `U`-leg table `Φ` is one block table, repeated `t` times (`incPhi`). If the block
table is **locally functional** (`Sr2lnkLocFun`: for each `(acu, abu)` at most one `cu` with a
nonzero entry), then:
* `sr2lnk_phi_digits`: a nonzero `phi acu abu cu` and a nonzero `phi acu abu cu₀` force all `t`
  low digits of `cu` and `cu₀` to agree, i.e. `cu % CU^t = cu₀ % CU^t`;
* `sr2lnk_phi_one`: `phi = 1` as soon as every block entry is `1`;
* `sr2lnk_phi_fun`: the field `phi_fun` of `Sr2lcFrameOK` at a donor, from `phi_on` at that
  donor and local functionality (equal row prefix and equal suffix give equal rows).

This is independent of the kind: any frame whose block table is the W12 functional indicator
(`Sr2IncRec.phi`, one suffix per (prefix, enlarged middle)) is locally functional.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- **Local functionality** of a block table with dimensions `d`: for each `(acu, abu)` at most
one `cu < CU` has a nonzero entry. -/
def Sr2lnkLocFun (d : ShareDims) (Φ : List ℤ) : Prop :=
  ∀ acu abu c c', acu < d.ACU → abu < d.ABU → c < d.CU → c' < d.CU → Φ.getD ((acu * d.ABU + abu) * d.CU + c) 0 ≠ 0 →
    Φ.getD ((acu * d.ABU + abu) * d.CU + c') 0 ≠ 0 → c = c'

namespace Sr2lcFrame

variable {numR numJ nP : ℕ} (F : Sr2lcFrame numR numJ nP)

/-- `phi` as the product over the `t` repetitions of the block table. -/
theorem phi_eq (acu abu cu : ℕ) :
    F.phi acu abu cu = ∏ s ∈ range F.t,
      F.Φ.getD ((incDigit F.dims.ACU acu s * F.dims.ABU + incDigit F.dims.ABU abu s) *
        F.dims.CU + incDigit F.dims.CU cu s) 0 := rfl

end Sr2lcFrame

theorem sr2lnk_prod_ne_zero {ι : Type*} {s : Finset ι} {f : ι → ℤ} (h : ∏ i ∈ s, f i ≠ 0)
    {i : ι} (hi : i ∈ s) : f i ≠ 0 := fun h0 => h (Finset.prod_eq_zero hi h0)

/-- **Equal low digits.** Two nonzero values of `phi` at the same `(acu, abu)` have the same row
suffix. -/
theorem sr2lnk_phi_digits {numR numJ nP : ℕ} (F : Sr2lcFrame numR numJ nP)
    (hACU : 0 < F.dims.ACU) (hABU : 0 < F.dims.ABU) (hCU : 0 < F.dims.CU)
    (hloc : Sr2lnkLocFun F.dims F.Φ) {acu abu cu cu₀ : ℕ}
    (h : F.phi acu abu cu ≠ 0) (h₀ : F.phi acu abu cu₀ ≠ 0) :
    cu % F.dims.CU ^ F.t = cu₀ % F.dims.CU ^ F.t := by
  rw [← sr2itEncD_mod, ← sr2itEncD_mod]
  refine sr2itEncD_congr fun s hs => ?_
  rw [Sr2lcFrame.phi_eq] at h h₀
  exact hloc _ _ _ _ (Nat.mod_lt _ hACU) (Nat.mod_lt _ hABU) (Nat.mod_lt _ hCU) (Nat.mod_lt _ hCU)
    (sr2lnk_prod_ne_zero h (mem_range.mpr hs)) (sr2lnk_prod_ne_zero h₀ (mem_range.mpr hs))

/-- `phi = 1` when every block entry is `1`. -/
theorem sr2lnk_phi_one {numR numJ nP : ℕ} (F : Sr2lcFrame numR numJ nP) {acu abu cu : ℕ}
    (h : ∀ s < F.t, F.Φ.getD ((incDigit F.dims.ACU acu s * F.dims.ABU +
      incDigit F.dims.ABU abu s) * F.dims.CU + incDigit F.dims.CU cu s) 0 = 1) :
    F.phi acu abu cu = 1 := by
  rw [Sr2lcFrame.phi_eq]
  exact Finset.prod_eq_one fun s hs => h s (mem_range.mp hs)

/-- Equal prefix and equal suffix: equal rows. -/
theorem sr2lnk_row_eq {D : ℕ} {r r' : ℕ} (h1 : r / D = r' / D) (h2 : r % D = r' % D) : r = r' := by
  rw [← Nat.div_add_mod r D, ← Nat.div_add_mod r' D, h1, h2]

/-- **`phi_fun` from `phi_on` and local functionality**, for any point map. -/
theorem sr2lnk_phi_fun {numR numJ nP : ℕ} (F : Sr2lcFrame numR numJ nP)
    (hACU : 0 < F.dims.ACU) (hABU : 0 < F.dims.ABU) (hCU : 0 < F.dims.CU)
    (hloc : Sr2lnkLocFun F.dims F.Φ) {acu abu : ℕ} (row₀ : Fin F.nRow)
    (hon : F.phi acu abu (row₀.val % F.dims.CU ^ F.t) = 1) (r : Fin F.nRow)
    (hr : F.phi acu abu (r.val % F.dims.CU ^ F.t) ≠ 0)
    (hpre : r.val / F.dims.CU ^ F.t = row₀.val / F.dims.CU ^ F.t) : r = row₀ := by
  have h := sr2lnk_phi_digits F hACU hABU hCU hloc hr (by rw [hon]; exact one_ne_zero)
  simp only [Nat.mod_mod] at h
  exact Fin.ext (sr2lnk_row_eq hpre h)

/-- **The two `Φ` fields of `Sr2lcFrameOK`** from a locally functional block table and
`phi_on` at every enabled donor. -/
theorem sr2lnk_phi_fields {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (F : Sr2lcFrame numR numJ nP) (hACU : 0 < F.dims.ACU)
    (hABU : 0 < F.dims.ABU) (hCU : 0 < F.dims.CU) (hloc : Sr2lnkLocFun F.dims F.Φ)
    (hon : ∀ (v : Fin numR) (j : Fin numJ), (inst.L v j).Nonempty →
      F.phi ((F.bin (v, π j)).val % F.dims.ACU ^ F.t) ((F.mid v j).val % F.dims.ABU ^ F.t)
        ((F.row (v, π j)).val % F.dims.CU ^ F.t) = 1) :
    ∀ (v : Fin numR) (j : Fin numJ), (inst.L v j).Nonempty → ∀ r : Fin F.nRow,
      F.phi ((F.bin (v, π j)).val % F.dims.ACU ^ F.t) ((F.mid v j).val % F.dims.ABU ^ F.t)
          (r.val % F.dims.CU ^ F.t) ≠ 0 →
        r.val / F.dims.CU ^ F.t = (F.row (v, π j)).val / F.dims.CU ^ F.t → r = F.row (v, π j) :=
  fun v j hne r hr hpre => sr2lnk_phi_fun F hACU hABU hCU hloc _ (hon v j hne) r hr hpre

/-! ## Local functionality of split tables and of the W12 indicator -/

/-- Local functionality of one group table on its own dimensions `(·, ·, CU_g)`. -/
def Sr2lnkGrpFun (CU : ℕ) (φ : ℕ → ℕ → ℕ → ℤ) : Prop :=
  ∀ a b c c', c < CU → c' < CU → φ a b c ≠ 0 → φ a b c' ≠ 0 → c = c'

/-- **A Kronecker product of locally functional group tables is locally functional.** -/
theorem sr2lnk_locFun_split (us : List (ℕ × ℕ × ℕ)) (φs : ℕ → ℕ → ℕ → ℕ → ℤ) (d : ShareDims)
    (hA : d.ACU = (us.map (·.1)).prod) (hB : d.ABU = (us.map (·.2.1)).prod)
    (hC : d.CU = (us.map (·.2.2)).prod)
    (hg : ∀ g < us.length, Sr2lnkGrpFun ((us.map (·.2.2)).getD g 1) (φs g)) :
    Sr2lnkLocFun d (sr2itPhi us φs) := by
  intro acu abu c c' hacu habu hc hc' h h'
  rw [hB, hC] at h h'
  rw [hA] at hacu; rw [hB] at habu; rw [hC] at hc hc'
  rw [sr2itPhi_getD us φs hacu habu hc] at h
  rw [sr2itPhi_getD us φs hacu habu hc'] at h'
  rw [← sr2itEncS_digits _ hc, ← sr2itEncS_digits _ hc']
  refine sr2itEncS_congr _ fun g hgl => ?_
  have hgl' : g < us.length := by simpa using hgl
  have hpos : 0 < (us.map (·.2.2)).getD g 1 := by
    rcases Nat.eq_zero_or_pos ((us.map (·.2.2)).getD g 1) with h0 | h0
    · exfalso
      have hmem : (us.map (·.2.2)).getD g 1 ∈ us.map (·.2.2) := by
        rw [List.getD_eq_getElem _ _ hgl]; exact List.getElem_mem _
      rw [h0] at hmem
      have := List.prod_eq_zero hmem
      omega
    · exact h0
  exact hg g hgl' _ _ _ _ (sr2it_splitDigit_lt _ _ _ hpos) (sr2it_splitDigit_lt _ _ _ hpos)
    (sr2lnk_prod_ne_zero h (mem_range.mpr hgl')) (sr2lnk_prod_ne_zero h' (mem_range.mpr hgl'))

/-- **The W12 functional indicator is locally functional** (one suffix per lookup). -/
theorem sr2lnk_incRec_grpFun (R : Sr2IncRec) (CU : ℕ) : Sr2lnkGrpFun CU R.phi := by
  intro a b c c' _ _ h h'
  unfold Sr2IncRec.phi at h h'
  split_ifs at h h' with e e'
  · omega
  · exact absurd rfl h'
  · exact absurd rfl h
  · exact absurd rfl h

/-! ## `func` and `cls_ne` from decoders -/


/-- **`cls_ne` from injectivity of (bin, row, class)**: points with the same key and class are
equal. -/
theorem sr2lnk_cls_ne_of_inj {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (F : Sr2lcFrame numR numJ nP)
    (hinj : ∀ P Q : Fin numR × Fin nP, F.bin P = F.bin Q → F.row P = F.row Q →
      F.cls P = F.cls Q → P = Q) :
    ∀ (v' : Fin numR) (j : Fin numJ) (v : Fin numR) (a : Fin nP),
      (inst.L v' j).Nonempty → (v', π j) ≠ (v, a) → F.bin (v', π j) = F.bin (v, a) →
        F.row (v', π j) = F.row (v, a) → F.cls (v', π j) ≠ F.cls (v, a) :=
  fun _ _ _ _ _ hne hb hr hc => hne (hinj _ _ hb hr hc)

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
# W16(d) nested kind: generic mixed frames (`ModSr2LayNestedKindFamFrame`)

A **mixed frame** of a menu entry `ent = (fs, M)` at power `t` is given by address data
`Sr2lnkfAddr`:
* per point `P`: an outer bin `outer P < nOut`, a row prefix `rpre P < nRP`, and for every
  repetition `s < t` and group `g` (one group per factor of `fs`, `incMixUs`) an inner-bin digit
  `acu P s g < ACU_g` and a row-suffix digit `cu P s g < CU_g`;
* per donor `(v, j)`: a middle prefix `mpre v j < nMP` and middle-suffix digits `abu v j s g`;
* phase classes.

The frame (`sr2lnkfFrame`) encodes them as
`bin = outer · ACU^t + Σ_s EncS(acu · s) ACU^s` (`sr2lnkfEnc`), and likewise `row` (prefix
`rpre`, base `CU`) and `mid` (prefix `mpre`, base `ABU`), with `Φ = sr2itPhi us φs` for one table
`φs g` per group.

`sr2lnkf_ok`: the frame is sound (`Sr2lcFrameOK`) when the entry is on the menu, the prefixes fit
`AC^t`, `AB^t` and the reads fit `BC^t`, the group tables are `0/1` and locally functional
(`Sr2lnkGrpFun`), every enabled donor meets its tables (`φs g (acu) (abu) (cu) = 1` at every
`s, g`), outer bin plus middle determine the name, and (outer, row prefix, digits, class) determine
the point. Dense groups have `ACU_g = ABU_g = CU_g = 1` (all digits `0`, table `1`).

Nothing here is specific to nested words; the projected-menu kind can use it as well.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Positive dimensions -/

theorem sr2lnkf_dims1_pos (M : ℕ) (f : IncFactor) :
    0 < (f.dims1 M).BC ∧ 0 < (f.dims1 M).AB ∧ 0 < (f.dims1 M).AC ∧ 0 < (f.dims1 M).ACU ∧
      0 < (f.dims1 M).ABU ∧ 0 < (f.dims1 M).CU := by
  cases f with
  | sparse a k =>
    simp only [IncFactor.dims1, ShareDims.ofAxes]
    exact ⟨by positivity, by positivity, by positivity, by positivity, by positivity,
      by positivity⟩
  | dense l w c k =>
    simp only [IncFactor.dims1]
    exact ⟨by positivity, by positivity, by positivity, one_pos, one_pos, one_pos⟩

/-- **Every dimension of a mixed block is positive.** -/
theorem sr2lnkf_mixDims_pos (M : ℕ) : ∀ fs : List IncFactor,
    0 < (incMixDims fs M).BC ∧ 0 < (incMixDims fs M).AB ∧ 0 < (incMixDims fs M).AC ∧
      0 < (incMixDims fs M).ACU ∧ 0 < (incMixDims fs M).ABU ∧ 0 < (incMixDims fs M).CU
  | [] => by simp [incMixDims]
  | f :: fs => by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := sr2lnkf_mixDims_pos M fs
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := sr2lnkf_dims1_pos M f
    have e : incMixDims (f :: fs) M = incDimsMul (incDimsPow (f.dims1 M) f.mult)
        (incMixDims fs M) := rfl
    rw [e]
    simp only [incDimsMul, incDimsPow]
    exact ⟨Nat.mul_pos (pow_pos g1 _) h1, Nat.mul_pos (pow_pos g2 _) h2,
      Nat.mul_pos (pow_pos g3 _) h3, Nat.mul_pos (pow_pos g4 _) h4,
      Nat.mul_pos (pow_pos g5 _) h5, Nat.mul_pos (pow_pos g6 _) h6⟩

/-! ## 2. Two-level codes -/

/-- Digit bounds of a code over the groups `bs`. -/
def Sr2lnkfDigOK (bs : List ℕ) (t : ℕ) (dig : ℕ → ℕ → ℕ) : Prop :=
  ∀ s < t, ∀ g < bs.length, dig s g < bs.getD g 1

/-- The low part: `t` digits of base `bs.prod`, digit `s` the split code of `dig s`. -/
def sr2lnkfLow (bs : List ℕ) (t : ℕ) (dig : ℕ → ℕ → ℕ) : ℕ :=
  sr2itEncD bs.prod (fun s => sr2itEncS bs (dig s)) t

/-- **The code** `pre · D^t + low` with `D = bs.prod`. -/
def sr2lnkfEnc (bs : List ℕ) (t pre : ℕ) (dig : ℕ → ℕ → ℕ) : ℕ :=
  pre * bs.prod ^ t + sr2lnkfLow bs t dig

section Codes

variable {bs : List ℕ} {t : ℕ} {dig dig' : ℕ → ℕ → ℕ}

theorem sr2lnkf_low_lt (hd : Sr2lnkfDigOK bs t dig) : sr2lnkfLow bs t dig < bs.prod ^ t :=
  sr2itEncD_lt fun s hs => sr2itEncS_lt bs _ (hd s hs)

theorem sr2lnkf_mul_add_lt {x y n D : ℕ} (hx : x < n) (hy : y < D) : x * D + y < n * D :=
  calc x * D + y < x * D + D := by omega
    _ = (x + 1) * D := by ring
    _ ≤ n * D := Nat.mul_le_mul_right _ hx

theorem sr2lnkf_enc_lt {pre n : ℕ} (hpre : pre < n) (hd : Sr2lnkfDigOK bs t dig) :
    sr2lnkfEnc bs t pre dig < n * bs.prod ^ t :=
  sr2lnkf_mul_add_lt hpre (sr2lnkf_low_lt hd)

theorem sr2lnkf_enc_div {pre : ℕ} (hd : Sr2lnkfDigOK bs t dig) :
    sr2lnkfEnc bs t pre dig / bs.prod ^ t = pre := by
  have hl := sr2lnkf_low_lt hd
  have hD : 0 < bs.prod ^ t := lt_of_le_of_lt (Nat.zero_le _) hl
  unfold sr2lnkfEnc
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt hl, zero_add]

theorem sr2lnkf_enc_mod {pre : ℕ} (hd : Sr2lnkfDigOK bs t dig) :
    sr2lnkfEnc bs t pre dig % bs.prod ^ t = sr2lnkfLow bs t dig := by
  unfold sr2lnkfEnc
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (sr2lnkf_low_lt hd)]

/-- Digit `s` of the low part is the split code of `dig s`. -/
theorem sr2lnkf_low_digit (hpos : 0 < bs.prod) (hd : Sr2lnkfDigOK bs t dig) {s : ℕ}
    (hs : s < t) : incDigit bs.prod (sr2lnkfLow bs t dig) s = sr2itEncS bs (dig s) :=
  sr2itEncD_digit hpos (fun s hs => sr2itEncS_lt bs _ (hd s hs)) s hs

/-- **Decoding a group digit.** -/
theorem sr2lnkf_low_split (hpos : 0 < bs.prod) (hd : Sr2lnkfDigOK bs t dig) {s : ℕ}
    (hs : s < t) {g : ℕ} (hg : g < bs.length) :
    incSplitDigit bs (incDigit bs.prod (sr2lnkfLow bs t dig) s) g = dig s g := by
  rw [sr2lnkf_low_digit hpos hd hs]
  exact sr2itEncS_digit bs _ (hd s hs) g hg

/-- **Equal codes have equal prefixes and digits.** -/
theorem sr2lnkf_enc_inj (hpos : 0 < bs.prod) {pre pre' : ℕ} (hd : Sr2lnkfDigOK bs t dig)
    (hd' : Sr2lnkfDigOK bs t dig')
    (h : sr2lnkfEnc bs t pre dig = sr2lnkfEnc bs t pre' dig') :
    pre = pre' ∧ ∀ s < t, ∀ g < bs.length, dig s g = dig' s g := by
  refine ⟨by rw [← sr2lnkf_enc_div (pre := pre) hd, ← sr2lnkf_enc_div (pre := pre') hd', h],
    fun s hs g hg => ?_⟩
  have hl : sr2lnkfLow bs t dig = sr2lnkfLow bs t dig' := by
    rw [← sr2lnkf_enc_mod (pre := pre) hd, ← sr2lnkf_enc_mod (pre := pre') hd', h]
  rw [← sr2lnkf_low_split hpos hd hs hg, ← sr2lnkf_low_split hpos hd' hs hg, hl]

end Codes

/-! ## 3. Address data and the frame -/

/-- The group split of an entry. -/
def sr2lnkfUs (ent : List IncFactor × ℕ) : List (ℕ × ℕ × ℕ) := incMixUs ent.1 ent.2

/-- The three group-size lists. -/
def sr2lnkfA (ent : List IncFactor × ℕ) : List ℕ := (sr2lnkfUs ent).map (·.1)
def sr2lnkfB (ent : List IncFactor × ℕ) : List ℕ := (sr2lnkfUs ent).map (·.2.1)
def sr2lnkfC (ent : List IncFactor × ℕ) : List ℕ := (sr2lnkfUs ent).map (·.2.2)

theorem sr2lnkf_prods (ent : List IncFactor × ℕ) :
    (sr2lnkfA ent).prod = (incMixDims ent.1 ent.2).ACU ∧
      (sr2lnkfB ent).prod = (incMixDims ent.1 ent.2).ABU ∧
      (sr2lnkfC ent).prod = (incMixDims ent.1 ent.2).CU :=
  ipUs_prod ent.2 ent.1

theorem sr2lnkf_lenA (ent : List IncFactor × ℕ) :
    (sr2lnkfA ent).length = (sr2lnkfUs ent).length := List.length_map _
theorem sr2lnkf_lenB (ent : List IncFactor × ℕ) :
    (sr2lnkfB ent).length = (sr2lnkfUs ent).length := List.length_map _
theorem sr2lnkf_lenC (ent : List IncFactor × ℕ) :
    (sr2lnkfC ent).length = (sr2lnkfUs ent).length := List.length_map _

/-- **Address data of a mixed frame** at entry `ent` and power `t`. -/
structure Sr2lnkfAddr (ent : List IncFactor × ℕ) (t numR numJ nP : ℕ) where
  nOut : ℕ
  nRP : ℕ
  nMP : ℕ
  outer : Fin numR × Fin nP → ℕ
  rpre : Fin numR × Fin nP → ℕ
  mpre : Fin numR → Fin numJ → ℕ
  acu : Fin numR × Fin nP → ℕ → ℕ → ℕ
  cu : Fin numR × Fin nP → ℕ → ℕ → ℕ
  abu : Fin numR → Fin numJ → ℕ → ℕ → ℕ
  nCls : ℕ
  cls : Fin numR × Fin nP → Fin nCls
  outer_lt : ∀ P, outer P < nOut
  rpre_lt : ∀ P, rpre P < nRP
  mpre_lt : ∀ v j, mpre v j < nMP
  acu_ok : ∀ P, Sr2lnkfDigOK (sr2lnkfA ent) t (acu P)
  cu_ok : ∀ P, Sr2lnkfDigOK (sr2lnkfC ent) t (cu P)
  abu_ok : ∀ v j, Sr2lnkfDigOK (sr2lnkfB ent) t (abu v j)

namespace Sr2lnkfAddr

variable {ent : List IncFactor × ℕ} {t numR numJ nP : ℕ} (A : Sr2lnkfAddr ent t numR numJ nP)

/-- Bin, row and middle numbers. -/
def binN (P : Fin numR × Fin nP) : ℕ := sr2lnkfEnc (sr2lnkfA ent) t (A.outer P) (A.acu P)
def rowN (P : Fin numR × Fin nP) : ℕ := sr2lnkfEnc (sr2lnkfC ent) t (A.rpre P) (A.cu P)
def midN (v : Fin numR) (j : Fin numJ) : ℕ :=
  sr2lnkfEnc (sr2lnkfB ent) t (A.mpre v j) (A.abu v j)

theorem binN_lt (P : Fin numR × Fin nP) : A.binN P < A.nOut * (sr2lnkfA ent).prod ^ t :=
  sr2lnkf_enc_lt (A.outer_lt P) (A.acu_ok P)
theorem rowN_lt (P : Fin numR × Fin nP) : A.rowN P < A.nRP * (sr2lnkfC ent).prod ^ t :=
  sr2lnkf_enc_lt (A.rpre_lt P) (A.cu_ok P)
theorem midN_lt (v : Fin numR) (j : Fin numJ) : A.midN v j < A.nMP * (sr2lnkfB ent).prod ^ t :=
  sr2lnkf_enc_lt (A.mpre_lt v j) (A.abu_ok v j)

end Sr2lnkfAddr

/-- **The mixed frame** of address data `A` and group tables `φs`. -/
def sr2lnkfFrame {ent : List IncFactor × ℕ} {t numR numJ nP : ℕ}
    (A : Sr2lnkfAddr ent t numR numJ nP) (φs : ℕ → ℕ → ℕ → ℕ → ℤ) :
    Sr2lcFrame numR numJ nP where
  ent := ent
  t := t
  Φ := sr2itPhi (sr2lnkfUs ent) φs
  nOut := A.nOut
  nBin := A.nOut * (sr2lnkfA ent).prod ^ t
  nRow := A.nRP * (sr2lnkfC ent).prod ^ t
  nMid := A.nMP * (sr2lnkfB ent).prod ^ t
  bin := fun P => ⟨A.binN P, A.binN_lt P⟩
  row := fun P => ⟨A.rowN P, A.rowN_lt P⟩
  mid := fun v j => ⟨A.midN v j, A.midN_lt v j⟩
  nCls := A.nCls
  cls := A.cls

/-! ## 4. Soundness -/

section Sound

variable {ent : List IncFactor × ℕ} {t numR numJ nP : ℕ} (A : Sr2lnkfAddr ent t numR numJ nP)
  (φs : ℕ → ℕ → ℕ → ℕ → ℤ)

theorem sr2lnkf_dims : (sr2lnkfFrame A φs).dims = incMixDims ent.1 ent.2 := rfl

/-- `phi` of the frame at the codes of a point and a donor: the product of the group tables at
the digits. -/
theorem sr2lnkf_phi_at (P : Fin numR × Fin nP) (v : Fin numR) (j : Fin numJ)
    (hon : ∀ s < t, ∀ g < (sr2lnkfUs ent).length,
      φs g (A.acu P s g) (A.abu v j s g) (A.cu P s g) = 1) :
    (sr2lnkfFrame A φs).phi (A.binN P % (incMixDims ent.1 ent.2).ACU ^ t)
      (A.midN v j % (incMixDims ent.1 ent.2).ABU ^ t)
      (A.rowN P % (incMixDims ent.1 ent.2).CU ^ t) = 1 := by
  obtain ⟨hA, hB, hC⟩ := sr2lnkf_prods ent
  obtain ⟨-, -, -, pA, pB, pC⟩ := sr2lnkf_mixDims_pos ent.2 ent.1
  apply sr2lnk_phi_one
  intro s hs
  have ht : (sr2lnkfFrame A φs).t = t := rfl
  rw [ht] at hs
  show (sr2itPhi (sr2lnkfUs ent) φs).getD
    ((incDigit (incMixDims ent.1 ent.2).ACU (A.binN P % (incMixDims ent.1 ent.2).ACU ^ t) s *
      (incMixDims ent.1 ent.2).ABU +
      incDigit (incMixDims ent.1 ent.2).ABU (A.midN v j % (incMixDims ent.1 ent.2).ABU ^ t) s) *
      (incMixDims ent.1 ent.2).CU +
      incDigit (incMixDims ent.1 ent.2).CU (A.rowN P % (incMixDims ent.1 ent.2).CU ^ t) s) 0 = 1
  rw [← hA, ← hB, ← hC]
  rw [← hA] at pA; rw [← hB] at pB; rw [← hC] at pC
  simp only [Sr2lnkfAddr.binN, Sr2lnkfAddr.midN, Sr2lnkfAddr.rowN]
  rw [sr2lnkf_enc_mod (A.acu_ok P), sr2lnkf_enc_mod (A.abu_ok v j), sr2lnkf_enc_mod (A.cu_ok P)]
  have dA := sr2lnkf_low_digit pA (A.acu_ok P) hs
  have dB := sr2lnkf_low_digit pB (A.abu_ok v j) hs
  have dC := sr2lnkf_low_digit pC (A.cu_ok P) hs
  rw [dA, dB, dC]
  refine (sr2itPhi_getD (sr2lnkfUs ent) φs
    (sr2itEncS_lt _ _ (A.acu_ok P s hs)) (sr2itEncS_lt _ _ (A.abu_ok v j s hs))
    (sr2itEncS_lt _ _ (A.cu_ok P s hs))).trans ?_
  refine Finset.prod_eq_one fun g hg => ?_
  have hg' : g < (sr2lnkfUs ent).length := mem_range.mp hg
  show φs g (incSplitDigit (sr2lnkfA ent) (sr2itEncS (sr2lnkfA ent) (A.acu P s)) g)
    (incSplitDigit (sr2lnkfB ent) (sr2itEncS (sr2lnkfB ent) (A.abu v j s)) g)
    (incSplitDigit (sr2lnkfC ent) (sr2itEncS (sr2lnkfC ent) (A.cu P s)) g) = 1
  rw [sr2itEncS_digit _ _ (A.acu_ok P s hs) g (by rw [sr2lnkf_lenA]; exact hg'),
    sr2itEncS_digit _ _ (A.abu_ok v j s hs) g (by rw [sr2lnkf_lenB]; exact hg'),
    sr2itEncS_digit _ _ (A.cu_ok P s hs) g (by rw [sr2lnkf_lenC]; exact hg')]
  exact hon s hs g hg'

end Sound

/-- **Soundness of a mixed frame.** -/
theorem sr2lnkf_ok {numR numI numJ w nP : ℕ} {menu : List (List IncFactor × ℕ)}
    {inst : SrListInst numR numI numJ w} {π : Fin numJ → Fin nP} {ent : List IncFactor × ℕ}
    {t : ℕ} (A : Sr2lnkfAddr ent t numR numJ nP) (φs : ℕ → ℕ → ℕ → ℕ → ℤ)
    (hent : ent ∈ menu) (hI : numI ≤ (incMixDims ent.1 ent.2).BC ^ t)
    (hRP : A.nRP ≤ (incMixDims ent.1 ent.2).AC ^ t) (hMP : A.nMP ≤ (incMixDims ent.1 ent.2).AB ^ t)
    (hbin : ∀ g a b c, φs g a b c = 0 ∨ φs g a b c = 1)
    (hfun : ∀ g < (sr2lnkfUs ent).length, Sr2lnkGrpFun ((sr2lnkfC ent).getD g 1) (φs g))
    (hon : ∀ (v : Fin numR) (j : Fin numJ), (inst.L v j).Nonempty →
      ∀ s < t, ∀ g < (sr2lnkfUs ent).length,
        φs g (A.acu (v, π j) s g) (A.abu v j s g) (A.cu (v, π j) s g) = 1)
    (hfunc : ∀ (v₁ v₂ : Fin numR) (j₁ j₂ : Fin numJ), (inst.L v₁ j₁).Nonempty →
      (inst.L v₂ j₂).Nonempty → A.outer (v₁, π j₁) = A.outer (v₂, π j₂) →
      A.mpre v₁ j₁ = A.mpre v₂ j₂ →
      (∀ s < t, ∀ g < (sr2lnkfUs ent).length, A.abu v₁ j₁ s g = A.abu v₂ j₂ s g) → j₁ = j₂)
    (hinj : ∀ P Q : Fin numR × Fin nP, A.outer P = A.outer Q → A.rpre P = A.rpre Q →
      (∀ s < t, ∀ g < (sr2lnkfUs ent).length, A.acu P s g = A.acu Q s g ∧ A.cu P s g = A.cu Q s g) →
      A.cls P = A.cls Q → P = Q) :
    Sr2lcFrameOK menu inst π (sr2lnkfFrame A φs) := by
  obtain ⟨hA, hB, hC⟩ := sr2lnkf_prods ent
  obtain ⟨p1, p2, p3, pA, pB, pC⟩ := sr2lnkf_mixDims_pos ent.2 ent.1
  have hdims := sr2lnkf_dims A φs
  have pA' : 0 < (sr2lnkfA ent).prod := hA ▸ pA
  have pB' : 0 < (sr2lnkfB ent).prod := hB ▸ pB
  have pC' : 0 < (sr2lnkfC ent).prod := hC ▸ pC
  -- `phi_on`
  have hon' : ∀ (v : Fin numR) (j : Fin numJ), (inst.L v j).Nonempty →
      (sr2lnkfFrame A φs).phi (((sr2lnkfFrame A φs).bin (v, π j)).val %
        (sr2lnkfFrame A φs).dims.ACU ^ (sr2lnkfFrame A φs).t)
        (((sr2lnkfFrame A φs).mid v j).val % (sr2lnkfFrame A φs).dims.ABU ^ (sr2lnkfFrame A φs).t)
        (((sr2lnkfFrame A φs).row (v, π j)).val %
          (sr2lnkfFrame A φs).dims.CU ^ (sr2lnkfFrame A φs).t) = 1 := by
    intro v j hne
    rw [hdims]
    exact sr2lnkf_phi_at A φs (v, π j) v j (hon v j hne)
  -- local functionality
  have hloc : Sr2lnkLocFun (sr2lnkfFrame A φs).dims (sr2lnkfFrame A φs).Φ := by
    rw [hdims]
    exact sr2lnk_locFun_split (sr2lnkfUs ent) φs _ hA.symm hB.symm hC.symm hfun
  refine ⟨hent, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hon', ?_, ?_⟩
  · rw [hdims]; exact ⟨p1, p2, p3, pA, pB, pC⟩
  · rw [hdims]; exact hI
  · show A.nOut * (sr2lnkfA ent).prod ^ t ≤ A.nOut * (incMixDims ent.1 ent.2).ACU ^ t
    rw [hA]
  · show A.nMP * (sr2lnkfB ent).prod ^ t ≤
      (incMixDims ent.1 ent.2).AB ^ t * (incMixDims ent.1 ent.2).ABU ^ t
    rw [hB]; exact Nat.mul_le_mul_right _ hMP
  · show A.nRP * (sr2lnkfC ent).prod ^ t ≤
      (incMixDims ent.1 ent.2).AC ^ t * (incMixDims ent.1 ent.2).CU ^ t
    rw [hC]; exact Nat.mul_le_mul_right _ hRP
  · exact (sr2itPhi_mix ent.1 ent.2 φs).1
  · exact (sr2itPhi_mix ent.1 ent.2 φs).2
  · exact sr2itPhi_bin _ hbin
  · intro v₁ v₂ j₁ j₂ h₁ h₂ hb hm
    have hb' : A.binN (v₁, π j₁) / (sr2lnkfA ent).prod ^ t =
        A.binN (v₂, π j₂) / (sr2lnkfA ent).prod ^ t := by
      have := hb; rw [hdims, ← hA] at this; exact this
    simp only [Sr2lnkfAddr.binN, sr2lnkf_enc_div (A.acu_ok _)] at hb'
    have hm' : A.midN v₁ j₁ = A.midN v₂ j₂ := congrArg Fin.val hm
    obtain ⟨hpre, hdig⟩ := sr2lnkf_enc_inj pB' (A.abu_ok v₁ j₁) (A.abu_ok v₂ j₂) hm'
    exact hfunc v₁ v₂ j₁ j₂ h₁ h₂ hb' hpre fun s hs g hg =>
      hdig s hs g (by rw [sr2lnkf_lenB]; exact hg)
  · exact sr2lnk_phi_fields inst π _ (by rw [hdims]; exact pA) (by rw [hdims]; exact pB)
      (by rw [hdims]; exact pC) hloc hon'
  · refine sr2lnk_cls_ne_of_inj inst π _ fun P Q hb hr hc => ?_
    have hb' : A.binN P = A.binN Q := congrArg Fin.val hb
    have hr' : A.rowN P = A.rowN Q := congrArg Fin.val hr
    obtain ⟨ho, hda⟩ := sr2lnkf_enc_inj pA' (A.acu_ok P) (A.acu_ok Q) hb'
    obtain ⟨hrp, hdc⟩ := sr2lnkf_enc_inj pC' (A.cu_ok P) (A.cu_ok Q) hr'
    exact hinj P Q ho hrp (fun s hs g hg => ⟨hda s hs g (by rw [sr2lnkf_lenA]; exact hg),
      hdc s hs g (by rw [sr2lnkf_lenC]; exact hg)⟩) hc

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
# Shared-rows 2.8532298: dense frames of the visible kind (`ModSr2LayVisKindFrame`)

A **dense frame**: the menu entry has only dense factors, so `ACU = ABU = CU = 1`, `Φ = [1]`,
the whole bin is the outer bin (`nOut = nBin`), and every point is its own phase class
(`cls (v, a) = v·nP + a`). `sr2lvf_ok`: such a frame is sound (`Sr2lcFrameOK`) as soon as the
entry is on the menu, the inner, middle and row sizes fit the entry's `BC^t, AB^t, AC^t`, and
bin plus middle determine the name (`func`). Nothing here is specific to visible words.
-/

namespace APSPResearch.Modular.SharedRows

/-- A dense factor. -/
def sr2lvfIsDense : IncFactor → Prop
  | .sparse _ _ => False
  | .dense _ _ _ _ => True

/-- Dimensions of one dense factor (all copies): no `U` legs, positive `BC, AB, AC`. -/
theorem sr2lvf_pow_dense {f : IncFactor} (hf : sr2lvfIsDense f) (M : ℕ) :
    (incDimsPow (f.dims1 M) f.mult).ACU = 1 ∧ (incDimsPow (f.dims1 M) f.mult).ABU = 1 ∧
      (incDimsPow (f.dims1 M) f.mult).CU = 1 ∧ 0 < (incDimsPow (f.dims1 M) f.mult).BC ∧
      0 < (incDimsPow (f.dims1 M) f.mult).AB ∧ 0 < (incDimsPow (f.dims1 M) f.mult).AC := by
  cases f with
  | sparse a k => exact hf.elim
  | dense l w c k =>
    simp only [incDimsPow, IncFactor.dims1, IncFactor.mult]
    exact ⟨by simp, by simp, by simp, by positivity, by positivity, by positivity⟩

/-- Dimensions of an all-dense mixed block. -/
theorem sr2lvf_mix_dense (fs : List IncFactor) (M : ℕ) (h : ∀ f ∈ fs, sr2lvfIsDense f) :
    (incMixDims fs M).ACU = 1 ∧ (incMixDims fs M).ABU = 1 ∧ (incMixDims fs M).CU = 1 ∧
      0 < (incMixDims fs M).BC ∧ 0 < (incMixDims fs M).AB ∧ 0 < (incMixDims fs M).AC := by
  induction fs with
  | nil => simp [incMixDims]
  | cons f fs ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih fun g hg => h g (List.mem_cons_of_mem _ hg)
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := sr2lvf_pow_dense (h f (List.mem_cons_self ..)) M
    have e : incMixDims (f :: fs) M = incDimsMul (incDimsPow (f.dims1 M) f.mult)
        (incMixDims fs M) := rfl
    rw [e]
    simp only [incDimsMul]
    rw [h1, h2, h3, g1, g2, g3]
    exact ⟨rfl, rfl, rfl, Nat.mul_pos g4 h4, Nat.mul_pos g5 h5, Nat.mul_pos g6 h6⟩

/-- The `U`-leg split of an all-dense block is trivial. -/
theorem sr2lvf_us_dense (fs : List IncFactor) (M : ℕ) (h : ∀ f ∈ fs, sr2lvfIsDense f) :
    ∀ u ∈ incMixUs fs M, u = (1, 1, 1) := by
  intro u hu
  simp only [incMixUs, List.mem_map] at hu
  obtain ⟨f, hf, rfl⟩ := hu
  obtain ⟨g1, g2, g3, -⟩ := sr2lvf_pow_dense (h f hf) M
  rw [g1, g2, g3]

theorem sr2lvf_prod_ones (l : List ℕ) (h : ∀ x ∈ l, x = 1) : l.prod = 1 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.prod_cons, h a (List.mem_cons_self ..), ih fun x hx => h x (List.mem_cons_of_mem _ hx),
      one_mul]

/-- The point class `v·nP + a`. -/
def sr2lvfCls {numR nP : ℕ} (P : Fin numR × Fin nP) : Fin (numR * nP) :=
  ⟨P.1.val * nP + P.2.val, by
    have h1 := P.1.2; have h2 := P.2.2
    calc P.1.val * nP + P.2.val < P.1.val * nP + nP := by omega
      _ = (P.1.val + 1) * nP := by ring
      _ ≤ numR * nP := Nat.mul_le_mul_right _ h1⟩

theorem sr2lvf_cls_inj {numR nP : ℕ} {P Q : Fin numR × Fin nP} (h : sr2lvfCls P = sr2lvfCls Q) :
    P = Q := by
  have hv := congrArg Fin.val h
  simp only [sr2lvfCls] at hv
  have hP : 0 < nP := lt_of_le_of_lt (Nat.zero_le _) P.2.2
  have e1 : (P.1.val * nP + P.2.val) / nP = P.1.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt P.2.2, zero_add]
  have e2 : (Q.1.val * nP + Q.2.val) / nP = Q.1.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt Q.2.2, zero_add]
  have e3 : (P.1.val * nP + P.2.val) % nP = P.2.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt P.2.2]
  have e4 : (Q.1.val * nP + Q.2.val) % nP = Q.2.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt Q.2.2]
  exact Prod.ext (Fin.ext (by rw [← e1, ← e2, hv])) (Fin.ext (by rw [← e3, ← e4, hv]))

/-- **The dense frame** with entry `ent`, power `t`, and address maps `bin, row, mid`. -/
def sr2lvfFrame {numR numJ nP : ℕ} (ent : List IncFactor × ℕ) (t nBin nRow nMid : ℕ)
    (bin : Fin numR × Fin nP → Fin nBin) (row : Fin numR × Fin nP → Fin nRow)
    (mid : Fin numR → Fin numJ → Fin nMid) : Sr2lcFrame numR numJ nP where
  ent := ent
  t := t
  Φ := [1]
  nOut := nBin
  nBin := nBin
  nRow := nRow
  nMid := nMid
  bin := bin
  row := row
  mid := mid
  nCls := numR * nP
  cls := sr2lvfCls

/-- **Soundness of a dense frame.** -/
theorem sr2lvf_ok {numR numI numJ w nP : ℕ} {menu : List (List IncFactor × ℕ)}
    {inst : SrListInst numR numI numJ w} {π : Fin numJ → Fin nP} {ent : List IncFactor × ℕ}
    {t nBin nRow nMid : ℕ} {bin : Fin numR × Fin nP → Fin nBin}
    {row : Fin numR × Fin nP → Fin nRow} {mid : Fin numR → Fin numJ → Fin nMid}
    (hent : ent ∈ menu) (hd : ∀ f ∈ ent.1, sr2lvfIsDense f)
    (hI : numI ≤ (incMixDims ent.1 ent.2).BC ^ t) (hM : nMid ≤ (incMixDims ent.1 ent.2).AB ^ t)
    (hR : nRow ≤ (incMixDims ent.1 ent.2).AC ^ t)
    (hfunc : ∀ (v₁ v₂ : Fin numR) (j₁ j₂ : Fin numJ), (inst.L v₁ j₁).Nonempty →
      (inst.L v₂ j₂).Nonempty → bin (v₁, π j₁) = bin (v₂, π j₂) → mid v₁ j₁ = mid v₂ j₂ →
        j₁ = j₂) :
    Sr2lcFrameOK menu inst π (sr2lvfFrame ent t nBin nRow nMid bin row mid) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := sr2lvf_mix_dense ent.1 ent.2 hd
  have hus := sr2lvf_us_dense ent.1 ent.2 hd
  have hdims : (sr2lvfFrame (numJ := numJ) ent t nBin nRow nMid bin row mid).dims =
      incMixDims ent.1 ent.2 := rfl
  have hphi : ∀ a b c, (sr2lvfFrame (numJ := numJ) ent t nBin nRow nMid bin row mid).phi a b c
      = 1 := by
    intro a b c
    simp only [Sr2lcFrame.phi, incPhi, incDigit, hdims, h1, h2, h3]
    simp [sr2lvfFrame, Nat.mod_one]
  refine ⟨hent, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hdims, h1, h2, h3]; exact ⟨h4, h5, h6, one_pos, one_pos, one_pos⟩
  · rw [hdims]; exact hI
  · show nBin ≤ nBin * _
    rw [hdims, h1, one_pow, mul_one]
  · show nMid ≤ _
    rw [hdims, h2, one_pow, mul_one]; exact hM
  · show nRow ≤ _
    rw [hdims, h3, one_pow, mul_one]; exact hR
  · show IncPhiSplit (incMixUs ent.1 ent.2) (incMixDims ent.1 ent.2) [1]
    refine ⟨?_, ?_, ?_, fun _ _ _ _ => 1, ?_⟩
    · rw [h1, sr2lvf_prod_ones]; intro x hx
      simp only [List.mem_map] at hx; obtain ⟨u, hu, rfl⟩ := hx; rw [hus u hu]
    · rw [h2, sr2lvf_prod_ones]; intro x hx
      simp only [List.mem_map] at hx; obtain ⟨u, hu, rfl⟩ := hx; rw [hus u hu]
    · rw [h3, sr2lvf_prod_ones]; intro x hx
      simp only [List.mem_map] at hx; obtain ⟨u, hu, rfl⟩ := hx; rw [hus u hu]
    · intro acu hacu abu habu cu hcu
      rw [h1] at hacu; rw [h2] at habu; rw [h3] at hcu
      have : acu = 0 := by omega
      have : abu = 0 := by omega
      have : cu = 0 := by omega
      subst acu abu cu
      simp
  · show [(1 : ℤ)].length = _
    rw [hdims, h1, h2, h3]; rfl
  · intro v hv; simp only [sr2lvfFrame, List.mem_singleton] at hv; exact Or.inr hv
  · intro v₁ v₂ j₁ j₂ hn₁ hn₂ hb hm
    rw [hdims, h1, one_pow, Nat.div_one, Nat.div_one] at hb
    exact hfunc v₁ v₂ j₁ j₂ hn₁ hn₂ (Fin.ext hb) hm
  · intro v j _; exact hphi _ _ _
  · intro v j _ r _ hr
    rw [hdims, h3, one_pow, Nat.div_one, Nat.div_one] at hr
    exact Fin.ext hr
  · intro v' j v a _ hne _ _ hc
    exact hne (sr2lvf_cls_inj hc)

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
# Shared-rows 2.8532298: bit geometry of the dense visible frame (`ModSr2LayVisKindGeo`)

concise §4 "Visible" (unprojected), at the level of bits. A pool `a` has `nK` low **tag** bits
(`tag a = a mod 2^nK`), then `FF` fixed sources, `FO` omitted sources, then unused sources. A row
`v` has `MF = NF − FF` fixed targets, `MO = NO − FO` omitted targets, then unused targets.
Per tag `λ`, a forbidden set `SF λ` of `FF` among the `NF` fixed slots and `SO λ` of `FO` among the
`NO` omitted slots (the digits of the family) interleave the bits:
* fixed word: slot `s ∈ SF λ` carries the fixed source of rank `s` in `SF λ`; otherwise the fixed
  target of rank `s` in the complement. The omitted word is the same, with `SO λ`.
* `bin = fixed word + 2^NF · unused sources`, `row = omitted word + 2^NO · unused targets`,
  `mid = slot + SL · (omitted sources + 2^FO · tag)`.

`sr2lvg_frame_ok`: the frame is sound (`Sr2lcFrameOK`). Bin plus middle determine the pool, and
then slot plus pool determine the name.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Bit words and ranks -/

/-- The number with bits `f 0, …, f (n−1)`. -/
def sr2lvgEnc : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | n + 1, f => Nat.bit (f 0) (sr2lvgEnc n fun i => f (i + 1))

theorem sr2lvg_enc_testBit : ∀ (n : ℕ) (f : ℕ → Bool) (i : ℕ),
    (sr2lvgEnc n f).testBit i = (decide (i < n) && f i)
  | 0, f, i => by simp [sr2lvgEnc]
  | n + 1, f, 0 => by simp [sr2lvgEnc]
  | n + 1, f, i + 1 => by
    rw [sr2lvgEnc, Nat.testBit_bit_succ, sr2lvg_enc_testBit n]
    simp

theorem sr2lvg_enc_lt : ∀ (n : ℕ) (f : ℕ → Bool), sr2lvgEnc n f < 2 ^ n
  | 0, f => by simp [sr2lvgEnc]
  | n + 1, f => by
    rw [sr2lvgEnc, Nat.bit_val, pow_succ]
    have := sr2lvg_enc_lt n (fun i => f (i + 1))
    cases f 0 <;> simp <;> omega

/-- Equal words agree bitwise below their length. -/
theorem sr2lvg_enc_eq {n : ℕ} {f g : ℕ → Bool} (h : sr2lvgEnc n f = sr2lvgEnc n g) {i : ℕ}
    (hi : i < n) : f i = g i := by
  have := congrArg (fun x => x.testBit i) h
  simpa [sr2lvg_enc_testBit, hi] using this

/-- Split `x + 2^n y` with `x < 2^n`. -/
theorem sr2lvg_split {n x y x' y' : ℕ} (hx : x < 2 ^ n) (hx' : x' < 2 ^ n)
    (h : x + 2 ^ n * y = x' + 2 ^ n * y') : x = x' ∧ y = y' := by
  have hp : 0 < 2 ^ n := by positivity
  have h1 : (x + 2 ^ n * y) % 2 ^ n = x := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
  have h2 : (x' + 2 ^ n * y') % 2 ^ n = x' := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx']
  have h3 : (x + 2 ^ n * y) / 2 ^ n = y := by
    rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hx, zero_add]
  have h4 : (x' + 2 ^ n * y') / 2 ^ n = y' := by
    rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hx', zero_add]
  exact ⟨by rw [← h1, ← h2, h], by rw [← h3, ← h4, h]⟩

/-- Rank of `s` in `S`: the number of smaller elements. -/
def sr2lvgRank (S : Finset ℕ) (s : ℕ) : ℕ := (S.filter (· < s)).card

theorem sr2lvg_rank_lt {S : Finset ℕ} {s : ℕ} (hs : s ∈ S) : sr2lvgRank S s < S.card :=
  card_lt_card (filter_ssubset.2 ⟨s, hs, lt_irrefl _⟩)

theorem sr2lvg_rank_strict {S : Finset ℕ} {s t : ℕ} (hs : s ∈ S) (hst : s < t) :
    sr2lvgRank S s < sr2lvgRank S t := by
  refine card_lt_card ⟨fun x hx => ?_, fun h => ?_⟩
  · simp only [mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.trans hst⟩
  · have := h (mem_filter.2 ⟨hs, hst⟩)
    simp at this

theorem sr2lvg_rank_inj {S : Finset ℕ} {s t : ℕ} (hs : s ∈ S) (ht : t ∈ S)
    (h : sr2lvgRank S s = sr2lvgRank S t) : s = t := by
  rcases lt_trichotomy s t with hst | hst | hst
  · exact absurd h (sr2lvg_rank_strict hs hst).ne
  · exact hst
  · exact absurd h (sr2lvg_rank_strict ht hst).ne'

theorem sr2lvg_rank_surj {S : Finset ℕ} {r : ℕ} (hr : r < S.card) :
    ∃ s ∈ S, sr2lvgRank S s = r := by
  have hsub : S.image (sr2lvgRank S) ⊆ range S.card := by
    intro x hx
    simp only [mem_image] at hx
    obtain ⟨s, hs, rfl⟩ := hx
    exact mem_range.2 (sr2lvg_rank_lt hs)
  have hcard : (range S.card).card ≤ (S.image (sr2lvgRank S)).card := by
    rw [card_range, card_image_of_injOn fun s hs t ht h => sr2lvg_rank_inj hs ht h]
  have := eq_of_subset_of_card_le hsub hcard
  have hr' : r ∈ S.image (sr2lvgRank S) := by rw [this]; exact mem_range.2 hr
  simpa using hr'

/-- The element of rank `r` in `S` (`0` if none). -/
def sr2lvgUnrank (S : Finset ℕ) (r : ℕ) : ℕ := ∑ s ∈ S, if sr2lvgRank S s = r then s else 0

theorem sr2lvg_unrank_rank {S : Finset ℕ} {s : ℕ} (hs : s ∈ S) :
    sr2lvgUnrank S (sr2lvgRank S s) = s := by
  unfold sr2lvgUnrank
  rw [sum_eq_single s (fun t ht hts => by
    rw [if_neg fun h => hts (sr2lvg_rank_inj ht hs h)]) (fun h => absurd hs h), if_pos rfl]

theorem sr2lvg_unrank_mem {S : Finset ℕ} {r : ℕ} (hr : r < S.card) :
    sr2lvgUnrank S r ∈ S ∧ sr2lvgRank S (sr2lvgUnrank S r) = r := by
  obtain ⟨s, hs, rfl⟩ := sr2lvg_rank_surj hr
  rw [sr2lvg_unrank_rank hs]
  exact ⟨hs, rfl⟩

/-- The bits `f s`, `s ∈ S`, packed in rank order. -/
def sr2lvgPack (S : Finset ℕ) (f : ℕ → Bool) : ℕ := sr2lvgEnc S.card fun r => f (sr2lvgUnrank S r)

theorem sr2lvg_pack_lt (S : Finset ℕ) (f : ℕ → Bool) : sr2lvgPack S f < 2 ^ S.card :=
  sr2lvg_enc_lt _ _

theorem sr2lvg_pack_testBit {S : Finset ℕ} (f : ℕ → Bool) {s : ℕ} (hs : s ∈ S) :
    (sr2lvgPack S f).testBit (sr2lvgRank S s) = f s := by
  unfold sr2lvgPack
  rw [sr2lvg_enc_testBit, sr2lvg_unrank_rank hs]
  simp [sr2lvg_rank_lt hs]

/-- Packs agree iff the bits agree on `S`. -/
theorem sr2lvg_pack_eq {S : Finset ℕ} {f g : ℕ → Bool} (h : sr2lvgPack S f = sr2lvgPack S g)
    {s : ℕ} (hs : s ∈ S) : f s = g s := by
  rw [← sr2lvg_pack_testBit f hs, ← sr2lvg_pack_testBit g hs, h]

theorem sr2lvg_pack_ext {S : Finset ℕ} {f g : ℕ → Bool} (h : ∀ s ∈ S, f s = g s) :
    sr2lvgPack S f = sr2lvgPack S g := by
  unfold sr2lvgPack
  apply Nat.eq_of_testBit_eq
  intro i
  rw [sr2lvg_enc_testBit, sr2lvg_enc_testBit]
  by_cases hi : i < S.card
  · rw [h _ (sr2lvg_unrank_mem hi).1]
  · simp [hi]

/-! ## 2. Geometry -/

/-- The bit geometry: tag bits `nK`; fixed slots `NF` with `FF` sources; omitted slots `NO`
with `FO` sources; per-tag forbidden sets `SF`, `SO`. -/
structure Sr2lvgPar where
  nK : ℕ
  NF : ℕ
  FF : ℕ
  NO : ℕ
  FO : ℕ
  SF : ℕ → Finset ℕ
  SO : ℕ → Finset ℕ

namespace Sr2lvgPar

variable (g : Sr2lvgPar)

/-- Valid forbidden sets. -/
def OK : Prop :=
  ∀ l, g.SF l ⊆ range g.NF ∧ (g.SF l).card = g.FF ∧ g.SO l ⊆ range g.NO ∧ (g.SO l).card = g.FO

/-- Fixed and omitted target widths. -/
def MF : ℕ := g.NF - g.FF
def MO : ℕ := g.NO - g.FO

/-- The tag of a pool. -/
def tag (a : ℕ) : ℕ := a % 2 ^ g.nK

/-- Source bit `r` (after the tag). -/
def sbit (a r : ℕ) : Bool := a.testBit (g.nK + r)

/-- The fixed word of `(v, a)` under the forbidden sets of tag `l`, at slot `s`. -/
def fw (l v a s : ℕ) : Bool :=
  if s ∈ g.SF l then g.sbit a (sr2lvgRank (g.SF l) s)
  else v.testBit (sr2lvgRank (range g.NF \ g.SF l) s)

/-- The omitted word. -/
def ow (l v a s : ℕ) : Bool :=
  if s ∈ g.SO l then g.sbit a (g.FF + sr2lvgRank (g.SO l) s)
  else v.testBit (g.MF + sr2lvgRank (range g.NO \ g.SO l) s)

/-- Unused sources and targets; omitted sources. -/
def unS (a : ℕ) : ℕ := a / 2 ^ (g.nK + g.FF + g.FO)
def unT (v : ℕ) : ℕ := v / 2 ^ (g.MF + g.MO)
def omS (a : ℕ) : ℕ := a / 2 ^ (g.nK + g.FF) % 2 ^ g.FO

/-- Bin, row and middle numbers. -/
def binN (v a : ℕ) : ℕ := sr2lvgEnc g.NF (g.fw (g.tag a) v a) + 2 ^ g.NF * g.unS a
def rowN (v a : ℕ) : ℕ := sr2lvgEnc g.NO (g.ow (g.tag a) v a) + 2 ^ g.NO * g.unT v
def midN (SL slot a : ℕ) : ℕ := slot + SL * (g.omS a + 2 ^ g.FO * g.tag a)

theorem tag_lt (a : ℕ) : g.tag a < 2 ^ g.nK := Nat.mod_lt _ (by positivity)
theorem omS_lt (a : ℕ) : g.omS a < 2 ^ g.FO := Nat.mod_lt _ (by positivity)

theorem binN_lt {a nP : ℕ} (v : ℕ) (ha : a < nP) : g.binN v a < 2 ^ g.NF * (g.unS nP + 1) := by
  have h1 := sr2lvg_enc_lt g.NF (g.fw (g.tag a) v a)
  have h2 : g.unS a ≤ g.unS nP := Nat.div_le_div_right ha.le
  unfold binN
  calc _ < 2 ^ g.NF + 2 ^ g.NF * g.unS a := by omega
    _ = 2 ^ g.NF * (g.unS a + 1) := by ring
    _ ≤ 2 ^ g.NF * (g.unS nP + 1) := Nat.mul_le_mul_left _ (by omega)

theorem rowN_lt {v numR : ℕ} (a : ℕ) (hv : v < numR) :
    g.rowN v a < 2 ^ g.NO * (g.unT numR + 1) := by
  have h1 := sr2lvg_enc_lt g.NO (g.ow (g.tag a) v a)
  have h2 : g.unT v ≤ g.unT numR := Nat.div_le_div_right hv.le
  unfold rowN
  calc _ < 2 ^ g.NO + 2 ^ g.NO * g.unT v := by omega
    _ = 2 ^ g.NO * (g.unT v + 1) := by ring
    _ ≤ 2 ^ g.NO * (g.unT numR + 1) := Nat.mul_le_mul_left _ (by omega)

theorem midN_lt {SL slot : ℕ} (a : ℕ) (hs : slot < SL) :
    g.midN SL slot a < SL * 2 ^ (g.FO + g.nK) := by
  have h1 := g.omS_lt a
  have h2 := g.tag_lt a
  have hX : g.omS a + 2 ^ g.FO * g.tag a + 1 ≤ 2 ^ (g.FO + g.nK) := by
    rw [pow_add]
    calc g.omS a + 2 ^ g.FO * g.tag a + 1 ≤ 2 ^ g.FO + 2 ^ g.FO * g.tag a := by omega
      _ = 2 ^ g.FO * (g.tag a + 1) := by ring
      _ ≤ 2 ^ g.FO * 2 ^ g.nK := Nat.mul_le_mul_left _ h2
  unfold midN
  calc _ < SL + SL * (g.omS a + 2 ^ g.FO * g.tag a) := by omega
    _ = SL * (g.omS a + 2 ^ g.FO * g.tag a + 1) := by ring
    _ ≤ SL * 2 ^ (g.FO + g.nK) := Nat.mul_le_mul_left _ hX

/-- Equal middles: equal slot, omitted sources and tag. -/
theorem midN_inj {SL s₁ s₂ a₁ a₂ : ℕ} (h₁ : s₁ < SL) (h₂ : s₂ < SL)
    (h : g.midN SL s₁ a₁ = g.midN SL s₂ a₂) : s₁ = s₂ ∧ g.omS a₁ = g.omS a₂ ∧ g.tag a₁ = g.tag a₂ := by
  unfold midN at h
  have hSL : 0 < SL := lt_of_le_of_lt (Nat.zero_le _) h₁
  have e1 : (s₁ + SL * (g.omS a₁ + 2 ^ g.FO * g.tag a₁)) % SL = s₁ := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h₁]
  have e2 : (s₂ + SL * (g.omS a₂ + 2 ^ g.FO * g.tag a₂)) % SL = s₂ := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h₂]
  have e3 : (s₁ + SL * (g.omS a₁ + 2 ^ g.FO * g.tag a₁)) / SL = g.omS a₁ + 2 ^ g.FO * g.tag a₁ := by
    rw [Nat.add_mul_div_left _ _ hSL, Nat.div_eq_of_lt h₁, zero_add]
  have e4 : (s₂ + SL * (g.omS a₂ + 2 ^ g.FO * g.tag a₂)) / SL = g.omS a₂ + 2 ^ g.FO * g.tag a₂ := by
    rw [Nat.add_mul_div_left _ _ hSL, Nat.div_eq_of_lt h₂, zero_add]
  have hq : g.omS a₁ + 2 ^ g.FO * g.tag a₁ = g.omS a₂ + 2 ^ g.FO * g.tag a₂ := by
    rw [← e3, ← e4, h]
  obtain ⟨ho, ht⟩ := sr2lvg_split (g.omS_lt a₁) (g.omS_lt a₂) hq
  exact ⟨by rw [← e1, ← e2, h], ho, ht⟩

/-- **Bin plus tag plus omitted sources determine the pool.** -/
theorem pool_eq (hOK : g.OK) {v₁ a₁ v₂ a₂ : ℕ} (hb : g.binN v₁ a₁ = g.binN v₂ a₂)
    (ht : g.tag a₁ = g.tag a₂) (ho : g.omS a₁ = g.omS a₂) : a₁ = a₂ := by
  obtain ⟨hw, hu⟩ := sr2lvg_split (sr2lvg_enc_lt _ _) (sr2lvg_enc_lt _ _) hb
  obtain ⟨hSF, hcF, -, -⟩ := hOK (g.tag a₁)
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h1 : i < g.nK
  · have := congrArg (fun x => x.testBit i) ht
    simpa [tag, Nat.testBit_mod_two_pow, h1] using this
  by_cases h2 : i < g.nK + g.FF
  · obtain ⟨s, hs, hr⟩ := sr2lvg_rank_surj (S := g.SF (g.tag a₁)) (r := i - g.nK) (by omega)
    have hsN : s < g.NF := mem_range.1 (hSF hs)
    have := sr2lvg_enc_eq hw hsN
    rw [← ht] at this
    simp only [fw, hs, ite_true, sbit, hr] at this
    rwa [show g.nK + (i - g.nK) = i by omega] at this
  by_cases h3 : i < g.nK + g.FF + g.FO
  · have := congrArg (fun x => x.testBit (i - (g.nK + g.FF))) ho
    simp only [omS, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow] at this
    rwa [show i - (g.nK + g.FF) + (g.nK + g.FF) = i by omega,
      show decide (i - (g.nK + g.FF) < g.FO) = true by simp; omega, Bool.true_and,
      Bool.true_and] at this
  · have := congrArg (fun x => x.testBit (i - (g.nK + g.FF + g.FO))) hu
    simp only [unS, Nat.testBit_div_two_pow] at this
    rwa [show i - (g.nK + g.FF + g.FO) + (g.nK + g.FF + g.FO) = i by omega] at this


/-- **Bin, row and tag determine the point** (so edges join distinct tags). -/
theorem point_eq (hOK : g.OK) {v₁ a₁ v₂ a₂ : ℕ} (hb : g.binN v₁ a₁ = g.binN v₂ a₂)
    (hr : g.rowN v₁ a₁ = g.rowN v₂ a₂) (ht : g.tag a₁ = g.tag a₂) : a₁ = a₂ ∧ v₁ = v₂ := by
  obtain ⟨hw, -⟩ := sr2lvg_split (sr2lvg_enc_lt _ _) (sr2lvg_enc_lt _ _) hb
  obtain ⟨ho, hu⟩ := sr2lvg_split (sr2lvg_enc_lt _ _) (sr2lvg_enc_lt _ _) hr
  obtain ⟨hSF, hcF, hSO, hcO⟩ := hOK (g.tag a₁)
  have hom : g.omS a₁ = g.omS a₂ := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [omS, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    by_cases hi : i < g.FO
    · simp only [hi, decide_true, Bool.true_and]
      obtain ⟨s, hs, hrk⟩ := sr2lvg_rank_surj (S := g.SO (g.tag a₁)) (r := i) (by omega)
      have hsN : s < g.NO := mem_range.1 (hSO hs)
      have := sr2lvg_enc_eq ho hsN
      rw [← ht] at this
      simp only [ow, hs, ite_true, sbit, hrk] at this
      rwa [show g.nK + (g.FF + i) = i + (g.nK + g.FF) by omega] at this
    · simp [hi]
  have ha : a₁ = a₂ := g.pool_eq hOK hb ht hom
  refine ⟨ha, ?_⟩
  subst ha
  have hcF' : (range g.NF \ g.SF (g.tag a₁)).card = g.MF := by
    rw [card_sdiff_of_subset hSF, card_range, hcF]; rfl
  have hcO' : (range g.NO \ g.SO (g.tag a₁)).card = g.MO := by
    rw [card_sdiff_of_subset hSO, card_range, hcO]; rfl
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h1 : i < g.MF
  · obtain ⟨s, hs, hrk⟩ := sr2lvg_rank_surj (S := range g.NF \ g.SF (g.tag a₁)) (r := i)
      (by omega)
    have hs' := mem_sdiff.1 hs
    have := sr2lvg_enc_eq hw (mem_range.1 hs'.1)
    simp only [fw, hs'.2, ite_false, hrk] at this
    exact this
  by_cases h2 : i < g.MF + g.MO
  · obtain ⟨s, hs, hrk⟩ := sr2lvg_rank_surj (S := range g.NO \ g.SO (g.tag a₁))
      (r := i - g.MF) (by omega)
    have hs' := mem_sdiff.1 hs
    have := sr2lvg_enc_eq ho (mem_range.1 hs'.1)
    simp only [ow, hs'.2, ite_false, hrk] at this
    rwa [show g.MF + (i - g.MF) = i by omega] at this
  · have := congrArg (fun x => x.testBit (i - (g.MF + g.MO))) hu
    simp only [unT, Nat.testBit_div_two_pow] at this
    rwa [show i - (g.MF + g.MO) + (g.MF + g.MO) = i by omega] at this

end Sr2lvgPar

/-! ## 3. The frame -/

/-- Number of slots `numJ / nP + 1`. -/
def sr2lvgSL (numJ nP : ℕ) : ℕ := numJ / nP + 1

theorem sr2lvg_slot_lt {numJ nP : ℕ} (j : Fin numJ) : j.val / nP < sr2lvgSL numJ nP :=
  Nat.lt_succ_of_le (Nat.div_le_div_right j.2.le)

/-- **The dense visible frame** of geometry `g`, entry `ent`, power `t`. -/
def sr2lvgFrame (g : Sr2lvgPar) (ent : List IncFactor × ℕ) (t : ℕ) {numR numJ nP : ℕ}
    (π : Fin numJ → Fin nP) : Sr2lcFrame numR numJ nP :=
  sr2lvfFrame ent t (2 ^ g.NF * (g.unS nP + 1)) (2 ^ g.NO * (g.unT numR + 1))
    (sr2lvgSL numJ nP * 2 ^ (g.FO + g.nK))
    (fun P => ⟨g.binN P.1.val P.2.val, g.binN_lt _ P.2.2⟩)
    (fun P => ⟨g.rowN P.1.val P.2.val, g.rowN_lt _ P.1.2⟩)
    (fun _ j => ⟨g.midN (sr2lvgSL numJ nP) (j.val / nP) (π j).val, g.midN_lt _ (sr2lvg_slot_lt j)⟩)

/-- **Soundness of the dense visible frame.** -/
theorem sr2lvg_frame_ok {numR numI numJ w nP : ℕ} {menu : List (List IncFactor × ℕ)}
    {inst : SrListInst numR numI numJ w} {π : Fin numJ → Fin nP} (g : Sr2lvgPar)
    (hOK : g.OK) {ent : List IncFactor × ℕ} {t : ℕ}
    (hdec : ∀ j j' : Fin numJ, π j = π j' → j.val / nP = j'.val / nP → j = j')
    (hent : ent ∈ menu) (hd : ∀ f ∈ ent.1, sr2lvfIsDense f)
    (hI : numI ≤ (incMixDims ent.1 ent.2).BC ^ t)
    (hM : sr2lvgSL numJ nP * 2 ^ (g.FO + g.nK) ≤ (incMixDims ent.1 ent.2).AB ^ t)
    (hR : 2 ^ g.NO * (g.unT numR + 1) ≤ (incMixDims ent.1 ent.2).AC ^ t) :
    Sr2lcFrameOK menu inst π (sr2lvgFrame g ent t (numR := numR) π) := by
  refine sr2lvf_ok hent hd hI hM hR ?_
  intro v₁ v₂ j₁ j₂ _ _ hb hm
  have hb' := congrArg Fin.val hb
  have hm' := congrArg Fin.val hm
  simp only at hb' hm'
  obtain ⟨hs, ho, ht⟩ := g.midN_inj (sr2lvg_slot_lt j₁) (sr2lvg_slot_lt j₂) hm'
  exact hdec j₁ j₂ (Fin.ext (g.pool_eq hOK hb' ht ho)) hs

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
# W16(d) nested kind: the omitted word of one sparse block (`ModSr2LayNestedKindFamBlock`)

One sparse nested block at content length `b` has `nO = b·n_o` omitted targets, `sO = b·o`
omitted sources and `nC = b·(y_i + y_f)` chunk bits. A point with omitted targets `t < 2^nO`,
omitted sources `s < 2^sO` and chunks `c < 2^nC` has the **raw omitted word**
`raw t s c = om c (t + 2^nO s)` (`sr2lnkbRaw`; `om c` is the chunk-indexed local permutation
`ψ[y_f] ∘ κ[y_i]`, a constant per block type, abstract here). The **key** of a donor is
`s + 2^sO c` (its original omitted sources and chunks, the `ABU` content).

The W12 record of the block (`sr2lnkbRec`): the incidence set of a key is
`{raw t s c : t < 2^nO}` (`sr2lnkbS`, at most `2^nO` words), and the balanced prefix permutation
`σ` (`sr2lnkbSig`, from `sr2if_balanced_exists` with ordinal radix `2K`,
`K = max 16 (nO + sO + nC)`) maps a raw word to (inner-bin digit, row-suffix digit) =
`(σ y / 2^sO, σ y % 2^sO)`.

* `sr2lnkb_on`: every point is a `1` of the block table at its own key and ordinal
  (`Sr2IncRec.phi … = 1`), with explicit bounds (the per-block `phi_on`).
* `sr2lnkb_dec`: at a common chunk, (inner-bin digit, row-suffix digit) determine `(t, s)`
  (the per-block part of `cls_ne`).
* `sr2lnkbPw`: words permuted by a position permutation, with inverse and injectivity (also used
  for the fixed word).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Permuted words -/

/-- The word `x` (low `n` bits) with positions permuted by `p`: bit `i` is bit `p⁻¹ i` of `x`. -/
def sr2lnkbPw (n : ℕ) (p : Equiv.Perm (Fin n)) (x : ℕ) : ℕ :=
  sr2lvgEnc n fun i => if h : i < n then x.testBit (p.symm ⟨i, h⟩).val else false

theorem sr2lnkb_pw_lt (n : ℕ) (p : Equiv.Perm (Fin n)) (x : ℕ) : sr2lnkbPw n p x < 2 ^ n :=
  sr2lvg_enc_lt _ _

theorem sr2lnkb_pw_testBit (n : ℕ) (p : Equiv.Perm (Fin n)) (x : ℕ) {i : ℕ} (hi : i < n) :
    (sr2lnkbPw n p x).testBit i = x.testBit (p.symm ⟨i, hi⟩).val := by
  simp [sr2lnkbPw, sr2lvg_enc_testBit, hi]

/-- **Inverse.** -/
theorem sr2lnkb_pw_symm {n : ℕ} (p : Equiv.Perm (Fin n)) {x : ℕ} (hx : x < 2 ^ n) :
    sr2lnkbPw n p.symm (sr2lnkbPw n p x) = x := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · rw [sr2lnkb_pw_testBit _ _ _ hi, sr2lnkb_pw_testBit _ _ _ (p.symm.symm ⟨i, hi⟩).isLt]
    simp
  · have h1 : (sr2lnkbPw n p.symm (sr2lnkbPw n p x)).testBit i = false := by
      simp [sr2lnkbPw, sr2lvg_enc_testBit, hi]
    have h2 : x.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right two_pos (by omega)))
    rw [h1, h2]

theorem sr2lnkb_pw_inj {n : ℕ} (p : Equiv.Perm (Fin n)) {x y : ℕ} (hx : x < 2 ^ n)
    (hy : y < 2 ^ n) (h : sr2lnkbPw n p x = sr2lnkbPw n p y) : x = y := by
  rw [← sr2lnkb_pw_symm p hx, h, sr2lnkb_pw_symm p hy]

/-! ## 2. The raw omitted word and the incidence sets -/

theorem sr2lnkb_cat_lt {nO sO t s : ℕ} (ht : t < 2 ^ nO) (hs : s < 2 ^ sO) :
    t + 2 ^ nO * s < 2 ^ (nO + sO) := by
  rw [pow_add]
  calc t + 2 ^ nO * s < 2 ^ nO + 2 ^ nO * s := by omega
    _ = 2 ^ nO * (s + 1) := by ring
    _ ≤ 2 ^ nO * 2 ^ sO := Nat.mul_le_mul_left _ hs

/-- The raw omitted word: targets `t`, sources `s`, permuted by the chunk permutation `om c`. -/
def sr2lnkbRaw (nO sO : ℕ) (om : ℕ → Equiv.Perm (Fin (nO + sO))) (t s c : ℕ) : ℕ :=
  sr2lnkbPw (nO + sO) (om c) (t + 2 ^ nO * s)

theorem sr2lnkb_raw_lt (nO sO : ℕ) (om : ℕ → Equiv.Perm (Fin (nO + sO))) (t s c : ℕ) :
    sr2lnkbRaw nO sO om t s c < 2 ^ nO * 2 ^ sO := by
  rw [← pow_add]; exact sr2lnkb_pw_lt _ _ _

/-- The raw word as a name of the record. -/
def sr2lnkbRawF (nO sO : ℕ) (om : ℕ → Equiv.Perm (Fin (nO + sO))) (t s c : ℕ) :
    Fin (2 ^ nO * 2 ^ sO) :=
  ⟨sr2lnkbRaw nO sO om t s c, sr2lnkb_raw_lt nO sO om t s c⟩

/-- At a common chunk, the raw word determines targets and sources. -/
theorem sr2lnkb_raw_inj {nO sO : ℕ} (om : ℕ → Equiv.Perm (Fin (nO + sO))) {t s t' s' c : ℕ}
    (ht : t < 2 ^ nO) (hs : s < 2 ^ sO) (ht' : t' < 2 ^ nO) (hs' : s' < 2 ^ sO)
    (h : sr2lnkbRaw nO sO om t s c = sr2lnkbRaw nO sO om t' s' c) : t = t' ∧ s = s' :=
  sr2lvg_split ht ht' (sr2lnkb_pw_inj (om c) (sr2lnkb_cat_lt ht hs) (sr2lnkb_cat_lt ht' hs') h)

/-- The incidence set of key `key = s + 2^sO c`: all raw words with sources `s`, chunk `c`. -/
def sr2lnkbS (nO sO nC : ℕ) (om : ℕ → Equiv.Perm (Fin (nO + sO))) (key : Fin (2 ^ (sO + nC))) :
    Finset (Fin (2 ^ nO * 2 ^ sO)) :=
  (univ : Finset (Fin (2 ^ nO))).image fun t =>
    sr2lnkbRawF nO sO om t.val (key.val % 2 ^ sO) (key.val / 2 ^ sO)

theorem sr2lnkb_S_card (nO sO nC : ℕ) (om : ℕ → Equiv.Perm (Fin (nO + sO)))
    (key : Fin (2 ^ (sO + nC))) : (sr2lnkbS nO sO nC om key).card ≤ 2 ^ nO := by
  unfold sr2lnkbS
  exact (card_image_le).trans (by simp)

/-- The incidence lists of the record. -/
def sr2lnkbAdj (nO sO nC : ℕ) (om : ℕ → Equiv.Perm (Fin (nO + sO))) : List (List ℕ) :=
  (List.range (2 ^ (sO + nC))).map fun key =>
    (List.range (2 ^ nO)).map fun t => sr2lnkbRaw nO sO om t (key % 2 ^ sO) (key / 2 ^ sO)

theorem sr2lnkb_adj_rep (nO sO nC : ℕ) (om : ℕ → Equiv.Perm (Fin (nO + sO))) :
    Sr2IfAdjRep (sr2lnkbS nO sO nC om) (sr2lnkbAdj nO sO nC om) := by
  refine ⟨by simp [sr2lnkbAdj], fun key x => ?_⟩
  rw [List.getD_eq_getElem _ _ (by simp [sr2lnkbAdj])]
  simp only [sr2lnkbAdj, List.getElem_map, List.getElem_range, List.mem_map, List.mem_range,
    sr2lnkbS, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨_, ⟨⟨t, ht⟩, rfl⟩, rfl⟩
  · rintro ⟨y, ⟨t, rfl⟩, rfl⟩
    exact ⟨t.val, t.isLt, rfl⟩

/-! ## 3. The balanced record -/

/-- Half the ordinal radix: `K = max 16 (nO + sO + nC)`. -/
def sr2lnkbK (nO sO nC : ℕ) : ℕ := max 16 (nO + sO + nC)

theorem sr2lnkb_K_ge (nO sO nC : ℕ) : 16 ≤ sr2lnkbK nO sO nC := le_max_left _ _

theorem sr2lnkb_K_cap (nO sO nC : ℕ) :
    2 ^ (sO + nC) * 2 ^ nO ≤ 2 ^ (2 * (2 * sr2lnkbK nO sO nC)) := by
  rw [← pow_add]
  apply Nat.pow_le_pow_right two_pos
  have := le_max_right 16 (nO + sO + nC)
  unfold sr2lnkbK; omega

/-- **The balanced prefix permutation** of the block (a constant per block type). -/
noncomputable def sr2lnkbSig (nO sO nC : ℕ) (om : ℕ → Equiv.Perm (Fin (nO + sO))) :
    Equiv.Perm (Fin (2 ^ nO * 2 ^ sO)) :=
  Classical.choose (sr2if_balanced_exists (sr2lnkbS nO sO nC om) (pow_pos two_pos sO)
    (sr2lnkb_K_ge nO sO nC) (sr2lnkb_S_card nO sO nC om) (sr2lnkb_K_cap nO sO nC))

/-- **The W12 record of the block.** -/
noncomputable def sr2lnkbRec (nO sO nC : ℕ) (om : ℕ → Equiv.Perm (Fin (nO + sO))) : Sr2IncRec :=
  sr2ifOfPerm (2 ^ nO) (2 ^ sO) (2 * sr2lnkbK nO sO nC) (2 ^ (sO + nC)) []
    (sr2lnkbSig nO sO nC om) (sr2lnkbAdj nO sO nC om)

/-- The permuted raw word of a point: `σ (raw t s c)`. -/
noncomputable def sr2lnkbZ (nO sO nC : ℕ) (om : ℕ → Equiv.Perm (Fin (nO + sO))) (t s c : ℕ) : ℕ :=
  (sr2lnkbSig nO sO nC om (sr2lnkbRawF nO sO om t s c)).val

/-- Inner-bin digit `σ y / 2^sO` and row-suffix digit `σ y % 2^sO`. -/
noncomputable def sr2lnkbAcu (nO sO nC : ℕ) (om : ℕ → Equiv.Perm (Fin (nO + sO))) (t s c : ℕ) :
    ℕ := sr2lnkbZ nO sO nC om t s c / 2 ^ sO
noncomputable def sr2lnkbCu (nO sO nC : ℕ) (om : ℕ → Equiv.Perm (Fin (nO + sO))) (t s c : ℕ) :
    ℕ := sr2lnkbZ nO sO nC om t s c % 2 ^ sO

/-- The middle digit of a donor: key and ordinal. -/
noncomputable def sr2lnkbAbu (nO sO nC : ℕ) (om : ℕ → Equiv.Perm (Fin (nO + sO))) (t s c : ℕ) :
    ℕ :=
  (sr2lnkbRec nO sO nC om).mid (s + 2 ^ sO * c)
    ((sr2lnkbRec nO sO nC om).ordOf (s + 2 ^ sO * c) (sr2lnkbAcu nO sO nC om t s c)
      (sr2lnkbCu nO sO nC om t s c))

theorem sr2lnkb_acu_lt (nO sO nC : ℕ) (om : ℕ → Equiv.Perm (Fin (nO + sO))) (t s c : ℕ) :
    sr2lnkbAcu nO sO nC om t s c < 2 ^ nO :=
  Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact (sr2lnkbSig nO sO nC om _).isLt)

theorem sr2lnkb_cu_lt (nO sO nC : ℕ) (om : ℕ → Equiv.Perm (Fin (nO + sO))) (t s c : ℕ) :
    sr2lnkbCu nO sO nC om t s c < 2 ^ sO :=
  Nat.mod_lt _ (pow_pos two_pos _)

theorem sr2lnkb_key_lt {sO nC s c : ℕ} (hs : s < 2 ^ sO) (hc : c < 2 ^ nC) :
    s + 2 ^ sO * c < 2 ^ (sO + nC) := by
  rw [pow_add]
  calc s + 2 ^ sO * c < 2 ^ sO + 2 ^ sO * c := by omega
    _ = 2 ^ sO * (c + 1) := by ring
    _ ≤ 2 ^ sO * 2 ^ nC := Nat.mul_le_mul_left _ hc

/-- **Per-block `phi_on`**: every point with omitted targets `t`, sources `s` and chunk `c` is a
`1` of the block table at its key and ordinal; the middle digit is below `2^{sO+nC} · 2K`. -/
theorem sr2lnkb_on (nO sO nC : ℕ) (om : ℕ → Equiv.Perm (Fin (nO + sO))) {t s c : ℕ}
    (ht : t < 2 ^ nO) (hs : s < 2 ^ sO) (hc : c < 2 ^ nC) :
    (sr2lnkbRec nO sO nC om).phi (sr2lnkbAcu nO sO nC om t s c) (sr2lnkbAbu nO sO nC om t s c)
        (sr2lnkbCu nO sO nC om t s c) = 1 ∧
      sr2lnkbAbu nO sO nC om t s c < 2 ^ (sO + nC) * (2 * sr2lnkbK nO sO nC) := by
  have hspec := Classical.choose_spec (sr2if_balanced_exists (sr2lnkbS nO sO nC om) (pow_pos two_pos sO)
    (sr2lnkb_K_ge nO sO nC) (sr2lnkb_S_card nO sO nC om) (sr2lnkb_K_cap nO sO nC)) []
    (sr2lnkbAdj nO sO nC om) (sr2lnkb_adj_rep nO sO nC om)
  set key : Fin (2 ^ (sO + nC)) := ⟨s + 2 ^ sO * c, sr2lnkb_key_lt hs hc⟩
  have hmod : key.val % 2 ^ sO = s := by
    show (s + 2 ^ sO * c) % 2 ^ sO = s
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]
  have hdiv : key.val / 2 ^ sO = c := by
    show (s + 2 ^ sO * c) / 2 ^ sO = c
    rw [Nat.add_mul_div_left _ _ (pow_pos two_pos _), Nat.div_eq_of_lt hs, zero_add]
  have hy : sr2lnkbRawF nO sO om t s c ∈ sr2lnkbS nO sO nC om key := by
    unfold sr2lnkbS
    rw [mem_image]
    exact ⟨⟨t, ht⟩, mem_univ _, by rw [hmod, hdiv]⟩
  obtain ⟨-, -, -, hmid, hphi⟩ := hspec.2 key _ hy
  rw [sr2if_preIx_val, sr2if_suffix_val] at hmid hphi
  exact ⟨hphi, hmid⟩

/-- **Per-block decoding**: at a common chunk, equal (inner-bin, row-suffix) digits give equal
omitted targets and sources. -/
theorem sr2lnkb_dec (nO sO nC : ℕ) (om : ℕ → Equiv.Perm (Fin (nO + sO))) {t s t' s' c : ℕ}
    (ht : t < 2 ^ nO) (hs : s < 2 ^ sO) (ht' : t' < 2 ^ nO) (hs' : s' < 2 ^ sO)
    (ha : sr2lnkbAcu nO sO nC om t s c = sr2lnkbAcu nO sO nC om t' s' c)
    (hu : sr2lnkbCu nO sO nC om t s c = sr2lnkbCu nO sO nC om t' s' c) : t = t' ∧ s = s' := by
  have hz : sr2lnkbZ nO sO nC om t s c = sr2lnkbZ nO sO nC om t' s' c := by
    rw [← Nat.div_add_mod (sr2lnkbZ nO sO nC om t s c) (2 ^ sO),
      ← Nat.div_add_mod (sr2lnkbZ nO sO nC om t' s' c) (2 ^ sO)]
    exact congrArg₂ (fun a b => 2 ^ sO * a + b) ha hu
  have hraw := (sr2lnkbSig nO sO nC om).injective (Fin.ext hz)
  exact sr2lnkb_raw_inj om ht hs ht' hs' (congrArg Fin.val hraw)

/-! ## 4. Copies of a block in one group -/

/-- **Group `phi_on` from copies**: if the group digits are the copy codes (`sr2itEncD`, copy `cc`
at weight `u^cc`) of per-copy digits within the per-copy dimensions `u`, and every copy is a `1` of
the block table `ψ`, then the `k`-fold power table is `1`. -/
theorem sr2lnkb_powTab_on (u : ℕ × ℕ × ℕ) (k : ℕ) (ψ : ℕ → ℕ → ℕ → ℤ) {a b c : ℕ → ℕ}
    (ha : ∀ cc < k, a cc < u.1) (hb : ∀ cc < k, b cc < u.2.1) (hc : ∀ cc < k, c cc < u.2.2)
    (hon : ∀ cc < k, ψ (a cc) (b cc) (c cc) = 1) :
    sr2itPowTab u k ψ (sr2itEncD u.1 a k) (sr2itEncD u.2.1 b k) (sr2itEncD u.2.2 c k) = 1 := by
  unfold sr2itPowTab
  refine Finset.prod_eq_one fun cc hcc => ?_
  have hcc' := mem_range.mp hcc
  have p1 : 0 < u.1 := lt_of_le_of_lt (Nat.zero_le _) (ha cc hcc')
  have p2 : 0 < u.2.1 := lt_of_le_of_lt (Nat.zero_le _) (hb cc hcc')
  have p3 : 0 < u.2.2 := lt_of_le_of_lt (Nat.zero_le _) (hc cc hcc')
  rw [sr2itEncD_digit p1 ha cc hcc', sr2itEncD_digit p2 hb cc hcc', sr2itEncD_digit p3 hc cc hcc']
  exact hon cc hcc'


/-- Copy codes determine the copies. -/
theorem sr2lnkb_copies_inj {D k : ℕ} {a a' : ℕ → ℕ} (ha : ∀ cc < k, a cc < D)
    (ha' : ∀ cc < k, a' cc < D) (h : sr2itEncD D a k = sr2itEncD D a' k) :
    ∀ cc < k, a cc = a' cc := by
  intro cc hcc
  have hD : 0 < D := lt_of_le_of_lt (Nat.zero_le _) (ha cc hcc)
  rw [← sr2itEncD_digit hD ha cc hcc, ← sr2itEncD_digit hD ha' cc hcc, h]

/-- The block table of a sparse block is `0/1` and locally functional. -/
theorem sr2lnkb_rec_ok (nO sO nC : ℕ) (om : ℕ → Equiv.Perm (Fin (nO + sO))) (CU : ℕ) :
    (∀ a b c, (sr2lnkbRec nO sO nC om).phi a b c = 0 ∨ (sr2lnkbRec nO sO nC om).phi a b c = 1) ∧
      Sr2lnkGrpFun CU (sr2lnkbRec nO sO nC om).phi :=
  ⟨fun a b c => (sr2lnkbRec nO sO nC om).phi_bin a b c, sr2lnk_incRec_grpFun _ CU⟩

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
# Shared-rows 2.8532298: soundness of sparse frames (`ModSr2LaySparseFrame`)

Kind-independent (projected visible, nested, …); the sparse analogue of `sr2lvf_ok`
(ModSr2LayVisKindFrame). A **sparse frame** has a menu entry with sparse (and possibly dense)
factors. Its block table is split per factor group, `Φ = sr2itPhi (incMixUs ent) φs`
(`ModSr2IncTypes`), each group table `0/1` and **locally functional** (`Sr2lnkGrpFun`: for each
(prefix, enlarged middle) at most one suffix), e.g. the W12 indicator `Sr2IncRec.phi`
(`sr2lnk_incRec_grpFun`) or its Kronecker powers (`sr2lsf_powTab_grpFun`).

* `sr2lsf_ok`: such a frame is sound (`Sr2lcFrameOK`) from the size bounds, a name decoder on
  (outer bin, middle) (`func`), `phi_on` at enabled donors, and injectivity of
  (bin, row, class) (`cls_ne`).
* `sr2lsf_powTab_grpFun`: a Kronecker power of a locally functional table is locally functional.
* `sr2lsf_phi_one_types`: `phi_on` from the slot values: if every slot `(s, j, c)` of the donor's
  (inner bin, middle, row suffix) is a `1` of its type table, `phi = 1`.
* `sr2lsf_exists_le_mean`, `sr2lsf_exists_tests_le`: the finite-search step "some element of a
  finite nonempty set has value at most the mean"; for several nonnegative tests normalized by
  their means, some element has every test at most `#tests × mean` (used for constant local
  tables chosen once per block type).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Group tables -/

/-- **A Kronecker power of a locally functional table is locally functional.** -/
theorem sr2lsf_powTab_grpFun (u : ℕ × ℕ × ℕ) (k : ℕ) {ψ : ℕ → ℕ → ℕ → ℤ} (hu : 0 < u.2.2)
    (hψ : Sr2lnkGrpFun u.2.2 ψ) : Sr2lnkGrpFun (u.2.2 ^ k) (sr2itPowTab u k ψ) := by
  intro a b c c' hc hc' h h'
  unfold sr2itPowTab at h h'
  rw [← sr2itEncD_digits hc, ← sr2itEncD_digits hc']
  refine sr2itEncD_congr fun cc hcc => ?_
  exact hψ _ _ _ _ (Nat.mod_lt _ hu) (Nat.mod_lt _ hu)
    (sr2lnk_prod_ne_zero h (mem_range.mpr hcc)) (sr2lnk_prod_ne_zero h' (mem_range.mpr hcc))

/-! ## 2. Soundness -/


/-! ## 3. `phi_on` from slot values -/


/-! ## 4. Finite search: some element is at most the mean -/

/-- **Some element of a finite nonempty set has value at most the mean.** -/
theorem sr2lsf_exists_le_mean {α : Type*} (U : Finset α) (hU : U.Nonempty) (f : α → ℝ) :
    ∃ x ∈ U, (U.card : ℝ) * f x ≤ ∑ y ∈ U, f y := by
  by_contra hcon
  simp only [not_exists, not_and, not_le] at hcon
  have hlt : ∑ _y ∈ U, (∑ y ∈ U, f y) < ∑ y ∈ U, (U.card : ℝ) * f y :=
    sum_lt_sum_of_nonempty hU fun x hx => hcon x hx
  rw [sum_const, nsmul_eq_mul, ← mul_sum] at hlt
  exact lt_irrefl _ hlt

/-- **Several tests normalized by their means.** For finitely many nonnegative tests `f i` on a
finite nonempty set, some element has every test at most `|I| ×` its mean:
`|U| · f i x ≤ |I| · Σ_y f i y`. -/
theorem sr2lsf_exists_tests_le {α ι : Type*} (U : Finset α) (hU : U.Nonempty) (I : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ I, ∀ x ∈ U, 0 ≤ f i x) :
    ∃ x ∈ U, ∀ i ∈ I, (U.card : ℝ) * f i x ≤ (I.card : ℝ) * ∑ y ∈ U, f i y := by
  -- normalized sum `g x = Σ_i f i x / mean_i` (tests with zero total are identically zero on U)
  set g : α → ℝ := fun x => ∑ i ∈ I, if ∑ y ∈ U, f i y = 0 then 0 else
    f i x / ∑ y ∈ U, f i y
  obtain ⟨x, hx, hg⟩ := sr2lsf_exists_le_mean U hU g
  refine ⟨x, hx, fun i hi => ?_⟩
  have hS0 : 0 ≤ ∑ y ∈ U, f i y := sum_nonneg fun y hy => hf i hi y hy
  have hsum : ∑ y ∈ U, g y ≤ I.card := by
    simp only [g]
    rw [sum_comm]
    calc ∑ i ∈ I, ∑ y ∈ U, (if ∑ y ∈ U, f i y = 0 then 0 else f i y / ∑ y ∈ U, f i y)
        ≤ ∑ _i ∈ I, (1 : ℝ) := by
          refine sum_le_sum fun i' _ => ?_
          split_ifs with h0
          · simp
          · rw [← sum_div, div_self h0]
      _ = I.card := by simp
  have hterm : ∀ i' ∈ I, 0 ≤ (if ∑ y ∈ U, f i' y = 0 then (0 : ℝ) else
      f i' x / ∑ y ∈ U, f i' y) := by
    intro i' hi'
    split_ifs
    · exact le_refl _
    · exact div_nonneg (hf i' hi' x hx) (sum_nonneg fun y hy => hf i' hi' y hy)
  have hone : (if ∑ y ∈ U, f i y = 0 then (0 : ℝ) else f i x / ∑ y ∈ U, f i y) ≤ g x :=
    single_le_sum hterm hi
  by_cases h0 : ∑ y ∈ U, f i y = 0
  · have hz : f i x = 0 := by
      have := (sum_eq_zero_iff_of_nonneg fun y hy => hf i hi y hy).1 h0 x hx
      exact this
    rw [hz, h0]; simp
  · simp only [h0, ↓reduceIte] at hone
    have hpos : 0 < ∑ y ∈ U, f i y := lt_of_le_of_ne hS0 (Ne.symm h0)
    have hc : (U.card : ℝ) * (f i x / ∑ y ∈ U, f i y) ≤ I.card := by
      calc (U.card : ℝ) * (f i x / ∑ y ∈ U, f i y) ≤ U.card * g x :=
            mul_le_mul_of_nonneg_left hone (Nat.cast_nonneg _)
        _ ≤ ∑ y ∈ U, g y := hg
        _ ≤ I.card := hsum
    rw [mul_div_assoc', div_le_iff₀ hpos] at hc
    exact hc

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
# W16(d) nested kind: the global bit layout (`ModSr2LayNestedKindFamLay`)

## Blocks and words

A mixed frame at entry `ent` and power `t` has one group `g` per factor of `ent`
(`G = (sr2lnkfUs ent).length`) and, per repetition `s < t`, `ks g` copies (blocks) of group `g`.
A block is a triple `β = (s, g, c)` with `c < ks g`; the copy bound `Kc ≥ ks g` pads the index
space (padding positions have radix `1`, so they carry no bits).

Three words of a donor/point are cut into per-block fields (`sr2lnklBs`, flat mixed radix with
`incSplitDigit`; radix `2^width` at real blocks):
* the **row word** `v` (kinds `0` fixed targets `m`, `1` omitted targets `n_o`);
* the **pool word** `a` (box pool; kinds `0` tag minus chunks, `1` chunks `y_i + y_f`,
  `2` fixed sources `b + f`, `3` omitted sources `o_i + o_f`, `4` unused sources `U`);
* the **slot word** `j / nP` (kind `0`, slot bits `w − G`).
Bits above the fields (`v / PV`, `a / PA`, `j / nP / PJ`) are *overflow*; they go to the outer
bin (row and pool) or the middle prefix (slot). Under the size preconditions they are `0`.

## Addresses (`sr2lnklAddr`)

* **tag** `sr2lnklTag a`: the pool word restricted to kinds `0, 1` (all blocks).
* **outer bin**: per block the fixed word `Pw_{fp β (tag a)}(fixed targets + 2^m fixed sources)`
  (kind `0`) and the unused sources (kind `1`), then the row and pool overflow.
* **row prefix**: dense blocks only, the omitted targets and sources (the raw omitted word).
* **middle prefix**: per block the slot (kind `0`), the tag minus chunks (kind `1`), and for dense
  blocks the chunks (kind `2`) and the omitted sources (kind `3`); then the slot overflow.
* **digits** (sparse groups, `sr2lnkb*` per copy, copy codes `sr2itEncD`): inner-bin digit
  `acu`, row-suffix digit `cu`, middle digit `abu` (key `oS + 2^{sO} ch`, then ordinal).
  Dense groups: all digits `0`, table `1`.
* **classes** `(v, tag a)`.

`sr2lnkl_ok`: the frame is sound (`Sr2lcFrameOK`) given the capacity facts of the geometry
(`Sr2lnklGeo`), the three size bounds `numI ≤ BC^t`, `nRP ≤ AC^t`, `nMP ≤ AB^t`, and the pool map
fact `π j = π j' → j / nP = j' / nP → j = j'` (`Sr2PoolIn`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Flat block codes -/

/-- Flat index of field `q` of block `(s, g, c)`. -/
def sr2lnklIx (G Kc nk s g c q : ℕ) : ℕ := ((s * G + g) * Kc + c) * nk + q

/-- The radix list of a flat block code: position `i` is field `i % nk` of copy `i / nk % Kc` of
group `i / nk / Kc % G`, radix `r g c q`. -/
def sr2lnklBs (t G Kc nk : ℕ) (r : ℕ → ℕ → ℕ → ℕ) : List ℕ :=
  List.ofFn fun i : Fin (t * G * Kc * nk) => r (i.val / nk / Kc % G) (i.val / nk % Kc) (i.val % nk)

theorem sr2lnkl_divmod {x y D : ℕ} (hy : y < D) : (x * D + y) / D = x ∧ (x * D + y) % D = y := by
  have hD : 0 < D := lt_of_le_of_lt (Nat.zero_le _) hy
  refine ⟨?_, ?_⟩
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt hy, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy]

theorem sr2lnkl_ix_lt {t G Kc nk s g c q : ℕ} (hs : s < t) (hg : g < G) (hc : c < Kc)
    (hq : q < nk) : sr2lnklIx G Kc nk s g c q < t * G * Kc * nk :=
  sr2lnkf_mul_add_lt (sr2lnkf_mul_add_lt (sr2lnkf_mul_add_lt hs hg) hc) hq

/-- Decoding a flat index. -/
theorem sr2lnkl_ix_dec {G Kc nk s g c q : ℕ} (hg : g < G) (hc : c < Kc) (hq : q < nk) :
    sr2lnklIx G Kc nk s g c q / nk / Kc % G = g ∧ sr2lnklIx G Kc nk s g c q / nk % Kc = c ∧
      sr2lnklIx G Kc nk s g c q % nk = q ∧ sr2lnklIx G Kc nk s g c q / nk / Kc / G = s := by
  obtain ⟨h1, h2⟩ := sr2lnkl_divmod (x := (s * G + g) * Kc + c) hq
  obtain ⟨h3, h4⟩ := sr2lnkl_divmod (x := s * G + g) hc
  obtain ⟨h5, h6⟩ := sr2lnkl_divmod (x := s) hg
  unfold sr2lnklIx
  rw [h1, h3]
  exact ⟨by rw [h6], by rw [h4], h2, by rw [h5]⟩

/-- Every position is a flat index. -/
theorem sr2lnkl_ix_surj {t G Kc nk i : ℕ} (hi : i < t * G * Kc * nk) :
    i / nk / Kc / G < t ∧ i / nk / Kc % G < G ∧ i / nk % Kc < Kc ∧ i % nk < nk ∧
      sr2lnklIx G Kc nk (i / nk / Kc / G) (i / nk / Kc % G) (i / nk % Kc) (i % nk) = i := by
  have hnk : 0 < nk := Nat.pos_of_ne_zero fun h => by simp [h] at hi
  have hKc : 0 < Kc := Nat.pos_of_ne_zero fun h => by simp [h] at hi
  have hG : 0 < G := Nat.pos_of_ne_zero fun h => by simp [h] at hi
  refine ⟨?_, Nat.mod_lt _ hG, Nat.mod_lt _ hKc, Nat.mod_lt _ hnk, ?_⟩
  · rw [Nat.div_lt_iff_lt_mul hG, Nat.div_lt_iff_lt_mul hKc, Nat.div_lt_iff_lt_mul hnk]
    exact hi
  · unfold sr2lnklIx
    rw [Nat.mul_comm (i / nk / Kc / G) G, Nat.div_add_mod, Nat.mul_comm (i / nk / Kc) Kc,
      Nat.div_add_mod, Nat.mul_comm (i / nk) nk, Nat.div_add_mod]

theorem sr2lnkl_bs_len (t G Kc nk : ℕ) (r : ℕ → ℕ → ℕ → ℕ) :
    (sr2lnklBs t G Kc nk r).length = t * G * Kc * nk := List.length_ofFn

theorem sr2lnkl_bs_getD_pos {t G Kc nk i : ℕ} (r : ℕ → ℕ → ℕ → ℕ) (hi : i < t * G * Kc * nk) :
    (sr2lnklBs t G Kc nk r).getD i 1 = r (i / nk / Kc % G) (i / nk % Kc) (i % nk) := by
  rw [List.getD_eq_getElem _ _ (by rw [sr2lnkl_bs_len]; exact hi)]
  simp [sr2lnklBs]

theorem sr2lnkl_bs_getD {t G Kc nk s g c q : ℕ} (r : ℕ → ℕ → ℕ → ℕ) (hs : s < t) (hg : g < G)
    (hc : c < Kc) (hq : q < nk) :
    (sr2lnklBs t G Kc nk r).getD (sr2lnklIx G Kc nk s g c q) 1 = r g c q := by
  obtain ⟨d1, d2, d3, -⟩ := sr2lnkl_ix_dec (s := s) hg hc hq
  rw [sr2lnkl_bs_getD_pos r (sr2lnkl_ix_lt hs hg hc hq), d1, d2, d3]

theorem sr2lnkl_bs_prod_pos {t G Kc nk : ℕ} {r : ℕ → ℕ → ℕ → ℕ} (hr : ∀ g c q, 0 < r g c q) :
    0 < (sr2lnklBs t G Kc nk r).prod := by
  apply List.prod_pos
  intro a ha
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  exact hr _ _ _

/-- Digits of `x % bs.prod` are digits of `x`. -/
theorem sr2lnkl_digit_mod : ∀ (bs : List ℕ) (x j : ℕ),
    incSplitDigit bs (x % bs.prod) j = incSplitDigit bs x j
  | [], x, j => by simp [incSplitDigit]
  | b :: bs, x, j => by
    cases j with
    | zero =>
      simp only [incSplitDigit, List.drop_succ_cons, List.drop_zero, List.prod_cons,
        List.getD_cons_zero]
      rw [Nat.mod_mul_left_div_self, Nat.mod_mod]
    | succ j =>
      rw [ipDigit_succ, ipDigit_succ, List.prod_cons, Nat.mod_mul_left_mod]

/-- Equal digits and equal overflow give equal numbers. -/
theorem sr2lnkl_eq_of_digits (bs : List ℕ) (hpos : 0 < bs.prod) {x y : ℕ}
    (hd : x / bs.prod = y / bs.prod)
    (h : ∀ j < bs.length, incSplitDigit bs x j = incSplitDigit bs y j) : x = y := by
  have hm : x % bs.prod = y % bs.prod := by
    rw [← sr2itEncS_digits bs (Nat.mod_lt x hpos), ← sr2itEncS_digits bs (Nat.mod_lt y hpos)]
    exact sr2itEncS_congr bs fun j hj => by rw [sr2lnkl_digit_mod, sr2lnkl_digit_mod, h j hj]
  rw [← Nat.div_add_mod x bs.prod, ← Nat.div_add_mod y bs.prod, hd, hm]

/-- A field of a flat code. -/
def sr2lnklFld (t G Kc nk : ℕ) (r : ℕ → ℕ → ℕ → ℕ) (x s g c q : ℕ) : ℕ :=
  incSplitDigit (sr2lnklBs t G Kc nk r) x (sr2lnklIx G Kc nk s g c q)

theorem sr2lnkl_fld_lt {t G Kc nk s g c q : ℕ} {r : ℕ → ℕ → ℕ → ℕ} (hr : ∀ g c q, 0 < r g c q)
    (hs : s < t) (hg : g < G) (hc : c < Kc) (hq : q < nk) (x : ℕ) :
    sr2lnklFld t G Kc nk r x s g c q < r g c q := by
  unfold sr2lnklFld
  rw [← sr2lnkl_bs_getD r hs hg hc hq]
  exact Nat.mod_lt _ (by rw [sr2lnkl_bs_getD r hs hg hc hq]; exact hr g c q)

/-- **Fields determine the word**: equal overflow and equal fields at every position of radix
`≠ 1` give equal words. -/
theorem sr2lnkl_eq {t G Kc nk : ℕ} {r : ℕ → ℕ → ℕ → ℕ} (hr : ∀ g c q, 0 < r g c q) {x y : ℕ}
    (hd : x / (sr2lnklBs t G Kc nk r).prod = y / (sr2lnklBs t G Kc nk r).prod)
    (hf : ∀ s < t, ∀ g < G, ∀ c < Kc, ∀ q < nk, r g c q ≠ 1 →
      sr2lnklFld t G Kc nk r x s g c q = sr2lnklFld t G Kc nk r y s g c q) : x = y := by
  refine sr2lnkl_eq_of_digits _ (sr2lnkl_bs_prod_pos hr) hd fun j hj => ?_
  rw [sr2lnkl_bs_len] at hj
  obtain ⟨hs, hg, hc, hq, he⟩ := sr2lnkl_ix_surj hj
  by_cases h1 : r (j / nk / Kc % G) (j / nk % Kc) (j % nk) = 1
  · have hg1 : (sr2lnklBs t G Kc nk r).getD j 1 = 1 := by rw [sr2lnkl_bs_getD_pos r hj, h1]
    simp only [incSplitDigit, hg1, Nat.mod_one]
  · have := hf _ hs _ hg _ hc _ hq h1
    unfold sr2lnklFld at this
    rwa [he] at this

/-- **Encoding** of field values `val s g c q` (reduced modulo the radix). -/
def sr2lnklEnc (t G Kc nk : ℕ) (r : ℕ → ℕ → ℕ → ℕ) (val : ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ :=
  sr2itEncS (sr2lnklBs t G Kc nk r) fun i =>
    val (i / nk / Kc / G) (i / nk / Kc % G) (i / nk % Kc) (i % nk) %
      r (i / nk / Kc % G) (i / nk % Kc) (i % nk)

theorem sr2lnkl_enc_ok {t G Kc nk : ℕ} {r : ℕ → ℕ → ℕ → ℕ} (hr : ∀ g c q, 0 < r g c q)
    (val : ℕ → ℕ → ℕ → ℕ → ℕ) : ∀ j < (sr2lnklBs t G Kc nk r).length,
      val (j / nk / Kc / G) (j / nk / Kc % G) (j / nk % Kc) (j % nk) %
        r (j / nk / Kc % G) (j / nk % Kc) (j % nk) < (sr2lnklBs t G Kc nk r).getD j 1 := by
  intro j hj
  rw [sr2lnkl_bs_len] at hj
  rw [sr2lnkl_bs_getD_pos r hj]
  exact Nat.mod_lt _ (hr _ _ _)

theorem sr2lnkl_enc_lt {t G Kc nk : ℕ} {r : ℕ → ℕ → ℕ → ℕ} (hr : ∀ g c q, 0 < r g c q)
    (val : ℕ → ℕ → ℕ → ℕ → ℕ) :
    sr2lnklEnc t G Kc nk r val < (sr2lnklBs t G Kc nk r).prod :=
  sr2itEncS_lt _ _ (sr2lnkl_enc_ok hr val)

/-- The field of an encoding is the reduced value. -/
theorem sr2lnkl_enc_fld {t G Kc nk s g c q : ℕ} {r : ℕ → ℕ → ℕ → ℕ} (hr : ∀ g c q, 0 < r g c q)
    (val : ℕ → ℕ → ℕ → ℕ → ℕ) (hs : s < t) (hg : g < G) (hc : c < Kc) (hq : q < nk) :
    sr2lnklFld t G Kc nk r (sr2lnklEnc t G Kc nk r val) s g c q = val s g c q % r g c q := by
  unfold sr2lnklFld sr2lnklEnc
  have hlt := sr2lnkl_ix_lt hs hg hc hq
  rw [sr2itEncS_digit _ _ (sr2lnkl_enc_ok hr val) _ (by rw [sr2lnkl_bs_len]; exact hlt)]
  obtain ⟨d1, d2, d3, d4⟩ := sr2lnkl_ix_dec (s := s) hg hc hq
  rw [d1, d2, d3, d4]

/-- Equal encodings have equal reduced values. -/
theorem sr2lnkl_enc_inj {t G Kc nk s g c q : ℕ} {r : ℕ → ℕ → ℕ → ℕ} (hr : ∀ g c q, 0 < r g c q)
    {val val' : ℕ → ℕ → ℕ → ℕ → ℕ}
    (h : sr2lnklEnc t G Kc nk r val = sr2lnklEnc t G Kc nk r val')
    (hs : s < t) (hg : g < G) (hc : c < Kc) (hq : q < nk) :
    val s g c q % r g c q = val' s g c q % r g c q := by
  rw [← sr2lnkl_enc_fld hr val hs hg hc hq, ← sr2lnkl_enc_fld hr val' hs hg hc hq, h]

/-- Code plus overflow: `x = enc + P · hi` splits. -/
theorem sr2lnkl_split {P e e' h h' : ℕ} (he : e < P) (he' : e' < P) (heq : e + P * h = e' + P * h') :
    e = e' ∧ h = h' := by
  have hP : 0 < P := lt_of_le_of_lt (Nat.zero_le _) he
  have h1 : (e + P * h) % P = e := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt he]
  have h2 : (e' + P * h') % P = e' := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt he']
  have h3 : (e + P * h) / P = h := by
    rw [Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt he, zero_add]
  have h4 : (e' + P * h') / P = h' := by
    rw [Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt he', zero_add]
  exact ⟨by rw [← h1, ← h2, heq], by rw [← h3, ← h4, heq]⟩

theorem sr2lnkl_enc_hi_lt {P e h n : ℕ} (he : e < P) (hh : h < n) : e + P * h < P * n := by
  calc e + P * h < P + P * h := by omega
    _ = P * (h + 1) := by ring
    _ ≤ P * n := Nat.mul_le_mul_left _ hh

/-- Encodings agree when the values agree at every position of radix `≠ 1`. -/
theorem sr2lnkl_enc_congr {t G Kc nk : ℕ} {r : ℕ → ℕ → ℕ → ℕ} {val val' : ℕ → ℕ → ℕ → ℕ → ℕ}
    (h : ∀ s < t, ∀ g < G, ∀ c < Kc, ∀ q < nk, r g c q ≠ 1 → val s g c q = val' s g c q) :
    sr2lnklEnc t G Kc nk r val = sr2lnklEnc t G Kc nk r val' := by
  unfold sr2lnklEnc
  refine sr2itEncS_congr _ fun j hj => ?_
  rw [sr2lnkl_bs_len] at hj
  obtain ⟨hs, hg, hc, hq, -⟩ := sr2lnkl_ix_surj hj
  by_cases h1 : r (j / nk / Kc % G) (j / nk % Kc) (j % nk) = 1
  · rw [h1, Nat.mod_one, Nat.mod_one]
  · rw [h _ hs _ hg _ hc _ hq h1]

/-- Equal encodings of in-range values have equal values. -/
theorem sr2lnkl_enc_inj_lt {t G Kc nk s g c q : ℕ} {r : ℕ → ℕ → ℕ → ℕ}
    (hr : ∀ g c q, 0 < r g c q) {val val' : ℕ → ℕ → ℕ → ℕ → ℕ}
    (h : sr2lnklEnc t G Kc nk r val = sr2lnklEnc t G Kc nk r val')
    (hs : s < t) (hg : g < G) (hc : c < Kc) (hq : q < nk) (h1 : val s g c q < r g c q)
    (h2 : val' s g c q < r g c q) : val s g c q = val' s g c q := by
  have := sr2lnkl_enc_inj hr h hs hg hc hq
  rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at this

/-- **Key decoding** of a sparse block's middle digit: `abu / 2K = oS + 2^{sO} ch`. -/
theorem sr2lnkl_abu_key (nO sO nC : ℕ) (om : ℕ → Equiv.Perm (Fin (nO + sO))) {t s c : ℕ}
    (ht : t < 2 ^ nO) (hs : s < 2 ^ sO) (hc : c < 2 ^ nC) :
    sr2lnkbAbu nO sO nC om t s c / (2 * sr2lnkbK nO sO nC) = s + 2 ^ sO * c := by
  have hspec := Classical.choose_spec (sr2if_balanced_exists (sr2lnkbS nO sO nC om)
    (pow_pos two_pos sO) (sr2lnkb_K_ge nO sO nC) (sr2lnkb_S_card nO sO nC om)
    (sr2lnkb_K_cap nO sO nC)) [] (sr2lnkbAdj nO sO nC om) (sr2lnkb_adj_rep nO sO nC om)
  set key : Fin (2 ^ (sO + nC)) := ⟨s + 2 ^ sO * c, sr2lnkb_key_lt hs hc⟩
  have hmod : key.val % 2 ^ sO = s := by
    show (s + 2 ^ sO * c) % 2 ^ sO = s
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]
  have hdiv : key.val / 2 ^ sO = c := by
    show (s + 2 ^ sO * c) / 2 ^ sO = c
    rw [Nat.add_mul_div_left _ _ (pow_pos two_pos _), Nat.div_eq_of_lt hs, zero_add]
  have hy : sr2lnkbRawF nO sO om t s c ∈ sr2lnkbS nO sO nC om key := by
    unfold sr2lnkbS
    rw [mem_image]
    exact ⟨⟨t, ht⟩, mem_univ _, by rw [hmod, hdiv]⟩
  obtain ⟨-, hord, -, -, -⟩ := hspec.2 key _ hy
  rw [sr2if_preIx_val, sr2if_suffix_val] at hord
  exact (sr2lnkl_divmod hord).1

/-! ## 2. Geometry -/

/-- Radix of a field: `2^{w g q}` at a real copy `c < ks g`, else `1`. -/
def sr2lnklR (ks : ℕ → ℕ) (w : ℕ → ℕ → ℕ) (g c q : ℕ) : ℕ := if c < ks g then 2 ^ w g q else 1

theorem sr2lnklR_pos (ks : ℕ → ℕ) (w : ℕ → ℕ → ℕ) : ∀ g c q, 0 < sr2lnklR ks w g c q := by
  intro g c q; unfold sr2lnklR; split <;> positivity

theorem sr2lnklR_ne_one {ks : ℕ → ℕ} {w : ℕ → ℕ → ℕ} {g c q : ℕ}
    (h : sr2lnklR ks w g c q ≠ 1) : c < ks g := by
  unfold sr2lnklR at h; split at h
  · assumption
  · exact absurd rfl h

theorem sr2lnklR_of_lt {ks : ℕ → ℕ} (w : ℕ → ℕ → ℕ) {g c : ℕ} (q : ℕ) (hc : c < ks g) :
    sr2lnklR ks w g c q = 2 ^ w g q := by simp [sr2lnklR, hc]

/-- Number of groups of an entry. -/
def sr2lnklG (ent : List IncFactor × ℕ) : ℕ := (sr2lnkfUs ent).length

/-- **Geometry of a nested mixed frame** at entry `ent`: per group `g` the copy count `ks g`
(`≤ Kc`), whether it is dense, the per-block capacity dims `u g = (ACU, ABU, CU)` of one block,
the content widths of one block, and the constant omitted permutations `om g` (per chunk). -/
structure Sr2lnklGeo (ent : List IncFactor × ℕ) where
  Kc : ℕ
  ks : ℕ → ℕ
  ks_le : ∀ g, ks g ≤ Kc
  dense : ℕ → Bool
  u : ℕ → ℕ × ℕ × ℕ
  /-- Fixed targets `m`. -/
  fT : ℕ → ℕ
  /-- Fixed sources `b + f`. -/
  fS : ℕ → ℕ
  /-- Omitted targets `n_o`. -/
  oT : ℕ → ℕ
  /-- Omitted sources `o_i + o_f`. -/
  oS : ℕ → ℕ
  /-- Tag minus chunks `k − y_i − y_f`. -/
  tg : ℕ → ℕ
  /-- Chunks `y_i + y_f`. -/
  ch : ℕ → ℕ
  /-- Unused sources `U`. -/
  us : ℕ → ℕ
  /-- Slot `w − G`. -/
  sl : ℕ → ℕ
  om : (g : ℕ) → ℕ → Equiv.Perm (Fin (oT g + oS g))
  hA : ∀ g < sr2lnklG ent, (sr2lnkfA ent).getD g 1 = (u g).1 ^ ks g
  hB : ∀ g < sr2lnklG ent, (sr2lnkfB ent).getD g 1 = (u g).2.1 ^ ks g
  hC : ∀ g < sr2lnklG ent, (sr2lnkfC ent).getD g 1 = (u g).2.2 ^ ks g
  capA : ∀ g, dense g = false → 2 ^ oT g ≤ (u g).1
  capB : ∀ g, dense g = false →
    2 ^ (oS g + ch g) * (2 * sr2lnkbK (oT g) (oS g) (ch g)) ≤ (u g).2.1
  capC : ∀ g, dense g = false → 2 ^ oS g ≤ (u g).2.2
  dU : ∀ g, dense g = true → u g = (1, 1, 1)

namespace Sr2lnklGeo

variable {ent : List IncFactor × ℕ} (Γ : Sr2lnklGeo ent)

/-- Widths of the row word (`0` fixed targets, `1` omitted targets). -/
def wV (g q : ℕ) : ℕ := if q = 0 then Γ.fT g else Γ.oT g
/-- Widths of the pool word (`0` tag minus chunks, `1` chunks, `2` fixed sources,
`3` omitted sources, `4` unused sources). -/
def wA (g q : ℕ) : ℕ :=
  if q = 0 then Γ.tg g else if q = 1 then Γ.ch g else if q = 2 then Γ.fS g else
    if q = 3 then Γ.oS g else Γ.us g
/-- Widths of the slot word. -/
def wJ (g _q : ℕ) : ℕ := Γ.sl g
/-- Widths of the outer bin (`0` fixed word, `1` unused sources). -/
def wO (g q : ℕ) : ℕ := if q = 0 then Γ.fT g + Γ.fS g else Γ.us g
/-- Widths of the middle prefix (`0` slot, `1` tag minus chunks, dense only: `2` chunks,
`3` omitted sources). -/
def wM (g q : ℕ) : ℕ :=
  if q = 0 then Γ.sl g else if q = 1 then Γ.tg g else
    if Γ.dense g then (if q = 2 then Γ.ch g else Γ.oS g) else 0
/-- Widths of the row prefix (dense only: `0` omitted targets, `1` omitted sources). -/
def wR (g q : ℕ) : ℕ := if Γ.dense g then (if q = 0 then Γ.oT g else Γ.oS g) else 0

/-- Radices. -/
def rV : ℕ → ℕ → ℕ → ℕ := sr2lnklR Γ.ks Γ.wV
def rA : ℕ → ℕ → ℕ → ℕ := sr2lnklR Γ.ks Γ.wA
def rJ : ℕ → ℕ → ℕ → ℕ := sr2lnklR Γ.ks Γ.wJ
def rO : ℕ → ℕ → ℕ → ℕ := sr2lnklR Γ.ks Γ.wO
def rM : ℕ → ℕ → ℕ → ℕ := sr2lnklR Γ.ks Γ.wM
def rR : ℕ → ℕ → ℕ → ℕ := sr2lnklR Γ.ks Γ.wR

/-- Field `q` of block `(s, g, c)` of a row word, pool word and slot. -/
def vf (t v s g c q : ℕ) : ℕ := sr2lnklFld t (sr2lnklG ent) Γ.Kc 2 Γ.rV v s g c q
def af (t a s g c q : ℕ) : ℕ := sr2lnklFld t (sr2lnklG ent) Γ.Kc 5 Γ.rA a s g c q
def jf (t x s g c : ℕ) : ℕ := sr2lnklFld t (sr2lnklG ent) Γ.Kc 1 Γ.rJ x s g c 0

/-- The products of the radices (field capacities of the words and codes). -/
def PV (t : ℕ) : ℕ := (sr2lnklBs t (sr2lnklG ent) Γ.Kc 2 Γ.rV).prod
def PA (t : ℕ) : ℕ := (sr2lnklBs t (sr2lnklG ent) Γ.Kc 5 Γ.rA).prod
def PJ (t : ℕ) : ℕ := (sr2lnklBs t (sr2lnklG ent) Γ.Kc 1 Γ.rJ).prod
def PO (t : ℕ) : ℕ := (sr2lnklBs t (sr2lnklG ent) Γ.Kc 2 Γ.rO).prod
def PM (t : ℕ) : ℕ := (sr2lnklBs t (sr2lnklG ent) Γ.Kc 4 Γ.rM).prod
def PR (t : ℕ) : ℕ := (sr2lnklBs t (sr2lnklG ent) Γ.Kc 2 Γ.rR).prod

/-- **The tag** of a pool word: its fields of kinds `0, 1` (tag minus chunks, chunks). -/
def tag (t a : ℕ) : ℕ :=
  sr2lnklEnc t (sr2lnklG ent) Γ.Kc 5 Γ.rA fun s g c q => if q ≤ 1 then Γ.af t a s g c q else 0

/-- **The fixed word** of block `(s, g, c)`: fixed targets and fixed sources, permuted by the
digit permutation `fp s g c (tag)`. -/
def fixW (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))) (t v a s g c : ℕ) : ℕ :=
  sr2lnkbPw (Γ.fT g + Γ.fS g) (fp s g c (Γ.tag t a))
    (Γ.vf t v s g c 0 + 2 ^ Γ.fT g * Γ.af t a s g c 2)

/-- Per-copy digits of a sparse block at row word `v` and pool word `a`. -/
noncomputable def bAcu (t v a s g c : ℕ) : ℕ :=
  sr2lnkbAcu (Γ.oT g) (Γ.oS g) (Γ.ch g) (Γ.om g) (Γ.vf t v s g c 1) (Γ.af t a s g c 3)
    (Γ.af t a s g c 1)
noncomputable def bCu (t v a s g c : ℕ) : ℕ :=
  sr2lnkbCu (Γ.oT g) (Γ.oS g) (Γ.ch g) (Γ.om g) (Γ.vf t v s g c 1) (Γ.af t a s g c 3)
    (Γ.af t a s g c 1)
noncomputable def bAbu (t v a s g c : ℕ) : ℕ :=
  sr2lnkbAbu (Γ.oT g) (Γ.oS g) (Γ.ch g) (Γ.om g) (Γ.vf t v s g c 1) (Γ.af t a s g c 3)
    (Γ.af t a s g c 1)

/-- Group digits: copy codes of the per-copy digits (sparse), `0` (dense). -/
noncomputable def gAcu (t v a s g : ℕ) : ℕ :=
  if Γ.dense g then 0 else sr2itEncD (Γ.u g).1 (fun c => Γ.bAcu t v a s g c) (Γ.ks g)
noncomputable def gCu (t v a s g : ℕ) : ℕ :=
  if Γ.dense g then 0 else sr2itEncD (Γ.u g).2.2 (fun c => Γ.bCu t v a s g c) (Γ.ks g)
noncomputable def gAbu (t v a s g : ℕ) : ℕ :=
  if Γ.dense g then 0 else sr2itEncD (Γ.u g).2.1 (fun c => Γ.bAbu t v a s g c) (Γ.ks g)

/-- **The group tables**: the `ks g`-fold power of the block's W12 table (sparse), `1` (dense). -/
noncomputable def phis (g : ℕ) : ℕ → ℕ → ℕ → ℤ :=
  if Γ.dense g then fun _ _ _ => 1 else
    sr2itPowTab (Γ.u g) (Γ.ks g) (sr2lnkbRec (Γ.oT g) (Γ.oS g) (Γ.ch g) (Γ.om g)).phi

/-! ### Field bounds -/

theorem vf_lt {t s g c : ℕ} (hs : s < t) (hg : g < sr2lnklG ent) (hc : c < Γ.ks g) {q : ℕ}
    (hq : q < 2) (v : ℕ) : Γ.vf t v s g c q < 2 ^ Γ.wV g q := by
  have := sr2lnkl_fld_lt (sr2lnklR_pos Γ.ks Γ.wV) hs hg (lt_of_lt_of_le hc (Γ.ks_le g)) hq v
  rwa [sr2lnklR_of_lt _ _ hc] at this

theorem af_lt {t s g c : ℕ} (hs : s < t) (hg : g < sr2lnklG ent) (hc : c < Γ.ks g) {q : ℕ}
    (hq : q < 5) (a : ℕ) : Γ.af t a s g c q < 2 ^ Γ.wA g q := by
  have := sr2lnkl_fld_lt (sr2lnklR_pos Γ.ks Γ.wA) hs hg (lt_of_lt_of_le hc (Γ.ks_le g)) hq a
  rwa [sr2lnklR_of_lt _ _ hc] at this

theorem jf_lt {t s g c : ℕ} (hs : s < t) (hg : g < sr2lnklG ent) (hc : c < Γ.ks g) (x : ℕ) :
    Γ.jf t x s g c < 2 ^ Γ.sl g := by
  have := sr2lnkl_fld_lt (sr2lnklR_pos Γ.ks Γ.wJ) hs hg (lt_of_lt_of_le hc (Γ.ks_le g))
    Nat.zero_lt_one x
  rwa [sr2lnklR_of_lt _ _ hc] at this

theorem oT_lt {t s g c : ℕ} (hs : s < t) (hg : g < sr2lnklG ent) (hc : c < Γ.ks g) (v : ℕ) :
    Γ.vf t v s g c 1 < 2 ^ Γ.oT g := Γ.vf_lt hs hg hc (by norm_num) v
theorem fT_lt {t s g c : ℕ} (hs : s < t) (hg : g < sr2lnklG ent) (hc : c < Γ.ks g) (v : ℕ) :
    Γ.vf t v s g c 0 < 2 ^ Γ.fT g := Γ.vf_lt hs hg hc (by norm_num) v
theorem tg_lt {t s g c : ℕ} (hs : s < t) (hg : g < sr2lnklG ent) (hc : c < Γ.ks g) (a : ℕ) :
    Γ.af t a s g c 0 < 2 ^ Γ.tg g := Γ.af_lt hs hg hc (by norm_num) a
theorem ch_lt {t s g c : ℕ} (hs : s < t) (hg : g < sr2lnklG ent) (hc : c < Γ.ks g) (a : ℕ) :
    Γ.af t a s g c 1 < 2 ^ Γ.ch g := Γ.af_lt hs hg hc (by norm_num) a
theorem fS_lt {t s g c : ℕ} (hs : s < t) (hg : g < sr2lnklG ent) (hc : c < Γ.ks g) (a : ℕ) :
    Γ.af t a s g c 2 < 2 ^ Γ.fS g := Γ.af_lt hs hg hc (by norm_num) a
theorem oS_lt {t s g c : ℕ} (hs : s < t) (hg : g < sr2lnklG ent) (hc : c < Γ.ks g) (a : ℕ) :
    Γ.af t a s g c 3 < 2 ^ Γ.oS g := Γ.af_lt hs hg hc (by norm_num) a
theorem us_lt {t s g c : ℕ} (hs : s < t) (hg : g < sr2lnklG ent) (hc : c < Γ.ks g) (a : ℕ) :
    Γ.af t a s g c 4 < 2 ^ Γ.us g := Γ.af_lt hs hg hc (by norm_num) a

theorem PA_pos (t : ℕ) : 0 < Γ.PA t := sr2lnkl_bs_prod_pos (sr2lnklR_pos _ _)
theorem PV_pos (t : ℕ) : 0 < Γ.PV t := sr2lnkl_bs_prod_pos (sr2lnklR_pos _ _)
theorem PO_pos (t : ℕ) : 0 < Γ.PO t := sr2lnkl_bs_prod_pos (sr2lnklR_pos _ _)

theorem tag_lt (t a : ℕ) : Γ.tag t a < Γ.PA t := sr2lnkl_enc_lt (sr2lnklR_pos _ _) _

/-! ### Group digits -/

theorem gAcu_lt (t s g v a : ℕ) :
    Γ.gAcu t v a s g < (Γ.u g).1 ^ Γ.ks g := by
  unfold gAcu
  cases hd : Γ.dense g
  · exact sr2itEncD_lt fun c _ => (sr2lnkb_acu_lt _ _ _ _ _ _ _).trans_le (Γ.capA g hd)
  · simp [Γ.dU g hd]

theorem gCu_lt (t s g v a : ℕ) :
    Γ.gCu t v a s g < (Γ.u g).2.2 ^ Γ.ks g := by
  unfold gCu
  cases hd : Γ.dense g
  · exact sr2itEncD_lt fun c _ => (sr2lnkb_cu_lt _ _ _ _ _ _ _).trans_le (Γ.capC g hd)
  · simp [Γ.dU g hd]

theorem bAbu_lt {t s g c : ℕ} (hs : s < t) (hg : g < sr2lnklG ent) (hc : c < Γ.ks g)
    (hd : Γ.dense g = false) (v a : ℕ) : Γ.bAbu t v a s g c < (Γ.u g).2.1 :=
  (sr2lnkb_on _ _ _ _ (Γ.oT_lt hs hg hc v) (Γ.oS_lt hs hg hc a) (Γ.ch_lt hs hg hc a)).2.trans_le
    (Γ.capB g hd)

theorem gAbu_lt {t s g : ℕ} (hs : s < t) (hg : g < sr2lnklG ent) (v a : ℕ) :
    Γ.gAbu t v a s g < (Γ.u g).2.1 ^ Γ.ks g := by
  unfold gAbu
  cases hd : Γ.dense g
  · exact sr2itEncD_lt fun c hc => Γ.bAbu_lt hs hg hc hd v a
  · simp [Γ.dU g hd]

/-! ### Codes of the addresses -/

/-- The outer code: fixed words (kind `0`) and unused sources (kind `1`). -/
def outerEnc (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))) (t v a : ℕ) : ℕ :=
  sr2lnklEnc t (sr2lnklG ent) Γ.Kc 2 Γ.rO fun s g c q =>
    if q = 0 then Γ.fixW fp t v a s g c else Γ.af t a s g c 4

/-- **The outer bin**: outer code, then row and pool overflow. -/
def outerN (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))) (t numR v a : ℕ) : ℕ :=
  Γ.outerEnc fp t v a + Γ.PO t * (v / Γ.PV t + (numR / Γ.PV t + 1) * (a / Γ.PA t))

/-- **The row prefix** (dense blocks: omitted targets and sources). -/
def rpreN (t v a : ℕ) : ℕ :=
  sr2lnklEnc t (sr2lnklG ent) Γ.Kc 2 Γ.rR fun s g c q =>
    if q = 0 then Γ.vf t v s g c 1 else Γ.af t a s g c 3

/-- The middle code: slot, tag minus chunks, and (dense) chunks and omitted sources. -/
def mpreEnc (t x a : ℕ) : ℕ :=
  sr2lnklEnc t (sr2lnklG ent) Γ.Kc 4 Γ.rM fun s g c q =>
    if q = 0 then Γ.jf t x s g c else if q = 1 then Γ.af t a s g c 0 else
      if q = 2 then Γ.af t a s g c 1 else Γ.af t a s g c 3

/-- **The middle prefix** at slot word `x` and pool word `a`: middle code, then slot overflow. -/
def mpreN (t x a : ℕ) : ℕ := Γ.mpreEnc t x a + Γ.PM t * (x / Γ.PJ t)

theorem ov_lt {numR v : ℕ} (hv : v < numR) (P : ℕ) : v / P < numR / P + 1 :=
  Nat.lt_succ_of_le (Nat.div_le_div_right hv.le)

/-- **The address data** of the layout at pool map `π` (into the box `nPv`) and fixed-word
permutations `fp`. -/
noncomputable def addr (t numR numJ nP nPv : ℕ) (π : Fin numJ → Fin nPv)
    (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))) :
    Sr2lnkfAddr ent t numR numJ nPv where
  nOut := Γ.PO t * ((numR / Γ.PV t + 1) * (nPv / Γ.PA t + 1))
  nRP := Γ.PR t
  nMP := Γ.PM t * (numJ / nP / Γ.PJ t + 1)
  outer P := Γ.outerN fp t numR P.1.val P.2.val
  rpre P := Γ.rpreN t P.1.val P.2.val
  mpre v j := Γ.mpreN t (j.val / nP) (π j).val
  acu P := Γ.gAcu t P.1.val P.2.val
  cu P := Γ.gCu t P.1.val P.2.val
  abu v j := Γ.gAbu t v.val (π j).val
  nCls := Γ.PA t * numR
  cls P := ⟨Γ.tag t P.2.val + Γ.PA t * P.1.val, sr2lnkl_enc_hi_lt (Γ.tag_lt t _) P.1.isLt⟩
  outer_lt P := sr2lnkl_enc_hi_lt (sr2lnkl_enc_lt (sr2lnklR_pos _ _) _)
    (sr2lnkl_enc_hi_lt (Sr2lnklGeo.ov_lt P.1.isLt _) (Sr2lnklGeo.ov_lt P.2.isLt _))
  rpre_lt P := sr2lnkl_enc_lt (sr2lnklR_pos _ _) _
  mpre_lt v j := sr2lnkl_enc_hi_lt (sr2lnkl_enc_lt (sr2lnklR_pos _ _) _)
    (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.div_le_div_right j.isLt.le)))
  acu_ok P s hs g hg := by
    rw [sr2lnkf_lenA] at hg
    rw [Γ.hA g hg]; exact Γ.gAcu_lt _ _ _ _ _
  cu_ok P s hs g hg := by
    rw [sr2lnkf_lenC] at hg
    rw [Γ.hC g hg]; exact Γ.gCu_lt _ _ _ _ _
  abu_ok v j s hs g hg := by
    rw [sr2lnkf_lenB] at hg
    rw [Γ.hB g hg]; exact Γ.gAbu_lt hs hg _ _

/-! ### Soundness -/

theorem rO0 {g c : ℕ} (hc : c < Γ.ks g) : Γ.rO g c 0 = 2 ^ (Γ.fT g + Γ.fS g) := by
  simp [rO, sr2lnklR, hc, wO]
theorem rO1 {g c : ℕ} (hc : c < Γ.ks g) : Γ.rO g c 1 = 2 ^ Γ.us g := by
  simp [rO, sr2lnklR, hc, wO]
theorem rM0 {g c : ℕ} (hc : c < Γ.ks g) : Γ.rM g c 0 = 2 ^ Γ.sl g := by
  simp [rM, sr2lnklR, hc, wM]
theorem rM1 {g c : ℕ} (hc : c < Γ.ks g) : Γ.rM g c 1 = 2 ^ Γ.tg g := by
  simp [rM, sr2lnklR, hc, wM]
theorem rM2 {g c : ℕ} (hc : c < Γ.ks g) (hd : Γ.dense g = true) : Γ.rM g c 2 = 2 ^ Γ.ch g := by
  simp [rM, sr2lnklR, hc, wM, hd]
theorem rM3 {g c : ℕ} (hc : c < Γ.ks g) (hd : Γ.dense g = true) : Γ.rM g c 3 = 2 ^ Γ.oS g := by
  simp [rM, sr2lnklR, hc, wM, hd]
theorem rR1 {g c : ℕ} (hc : c < Γ.ks g) (hd : Γ.dense g = true) : Γ.rR g c 1 = 2 ^ Γ.oS g := by
  simp [rR, sr2lnklR, hc, wR, hd]
theorem rA_eq {g c : ℕ} (hc : c < Γ.ks g) (q : ℕ) : Γ.rA g c q = 2 ^ Γ.wA g q :=
  sr2lnklR_of_lt _ _ hc

/-- **Pool words agree** when the outer bins, the tag fields and the omitted-source fields agree. -/
theorem pool_eq (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
    {t numR v₁ v₂ a₁ a₂ : ℕ} (hv₁ : v₁ < numR) (hv₂ : v₂ < numR)
    (hout : Γ.outerN fp t numR v₁ a₁ = Γ.outerN fp t numR v₂ a₂)
    (htg : ∀ s < t, ∀ g < sr2lnklG ent, ∀ c < Γ.ks g, Γ.af t a₁ s g c 0 = Γ.af t a₂ s g c 0)
    (hch : ∀ s < t, ∀ g < sr2lnklG ent, ∀ c < Γ.ks g, Γ.af t a₁ s g c 1 = Γ.af t a₂ s g c 1)
    (hoS : ∀ s < t, ∀ g < sr2lnklG ent, ∀ c < Γ.ks g, Γ.af t a₁ s g c 3 = Γ.af t a₂ s g c 3) :
    a₁ = a₂ := by
  have hr := sr2lnklR_pos Γ.ks Γ.wO
  obtain ⟨henc, hhi⟩ := sr2lnkl_split (sr2lnkl_enc_lt hr _) (sr2lnkl_enc_lt hr _) hout
  obtain ⟨-, hov⟩ := sr2lnkl_split (Sr2lnklGeo.ov_lt hv₁ (Γ.PV t))
    (Sr2lnklGeo.ov_lt hv₂ (Γ.PV t)) hhi
  have htag : Γ.tag t a₁ = Γ.tag t a₂ := by
    unfold tag
    refine sr2lnkl_enc_congr fun s hs g hg c _ q hq h1 => ?_
    have hc := sr2lnklR_ne_one h1
    split_ifs with hq1
    · rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl
      · exact htg s hs g hg c hc
      · exact hch s hs g hg c hc
    · rfl
  refine sr2lnkl_eq (sr2lnklR_pos Γ.ks Γ.wA) hov fun s hs g hg c hcK q hq h1 => ?_
  have hc := sr2lnklR_ne_one h1
  change Γ.af t a₁ s g c q = Γ.af t a₂ s g c q
  rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4) with rfl | rfl | rfl | rfl | rfl
  · exact htg s hs g hg c hc
  · exact hch s hs g hg c hc
  · have b1 : Γ.fixW fp t v₁ a₁ s g c < Γ.rO g c 0 := by rw [Γ.rO0 hc]; exact sr2lnkb_pw_lt _ _ _
    have b2 : Γ.fixW fp t v₂ a₂ s g c < Γ.rO g c 0 := by rw [Γ.rO0 hc]; exact sr2lnkb_pw_lt _ _ _
    have e : Γ.fixW fp t v₁ a₁ s g c = Γ.fixW fp t v₂ a₂ s g c :=
      sr2lnkl_enc_inj_lt hr henc hs hg hcK (q := 0) (by norm_num) b1 b2
    unfold fixW at e
    rw [htag] at e
    have := sr2lnkb_pw_inj _ (sr2lnkb_cat_lt (Γ.fT_lt hs hg hc v₁) (Γ.fS_lt hs hg hc a₁))
      (sr2lnkb_cat_lt (Γ.fT_lt hs hg hc v₂) (Γ.fS_lt hs hg hc a₂)) e
    exact (sr2lvg_split (Γ.fT_lt hs hg hc v₁) (Γ.fT_lt hs hg hc v₂) this).2
  · exact hoS s hs g hg c hc
  · have b1 : Γ.af t a₁ s g c 4 < Γ.rO g c 1 := by rw [Γ.rO1 hc]; exact Γ.us_lt hs hg hc _
    have b2 : Γ.af t a₂ s g c 4 < Γ.rO g c 1 := by rw [Γ.rO1 hc]; exact Γ.us_lt hs hg hc _
    exact sr2lnkl_enc_inj_lt hr henc hs hg hcK (q := 1) (by norm_num) b1 b2

/-- **`func`**: outer bin, middle prefix and middle digits determine the name. -/
theorem func_ok {t numR numJ nP nPv : ℕ} (π : Fin numJ → Fin nPv)
    (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
    (hπ : ∀ j j' : Fin numJ, π j = π j' → j.val / nP = j'.val / nP → j = j')
    (v₁ v₂ : Fin numR) (j₁ j₂ : Fin numJ)
    (hout : Γ.outerN fp t numR v₁.val (π j₁).val = Γ.outerN fp t numR v₂.val (π j₂).val)
    (hm : Γ.mpreN t (j₁.val / nP) (π j₁).val = Γ.mpreN t (j₂.val / nP) (π j₂).val)
    (hab : ∀ s < t, ∀ g < sr2lnklG ent,
      Γ.gAbu t v₁.val (π j₁).val s g = Γ.gAbu t v₂.val (π j₂).val s g) : j₁ = j₂ := by
  have hrM := sr2lnklR_pos Γ.ks Γ.wM
  obtain ⟨henc, hhi⟩ := sr2lnkl_split (sr2lnkl_enc_lt hrM _) (sr2lnkl_enc_lt hrM _) hm
  have hx : j₁.val / nP = j₂.val / nP := by
    refine sr2lnkl_eq (sr2lnklR_pos Γ.ks Γ.wJ) hhi fun s hs g hg c hcK q hq h1 => ?_
    have hc := sr2lnklR_ne_one h1
    obtain rfl : q = 0 := by omega
    have b1 : Γ.jf t (j₁.val / nP) s g c < Γ.rM g c 0 := by rw [Γ.rM0 hc]; exact Γ.jf_lt hs hg hc _
    have b2 : Γ.jf t (j₂.val / nP) s g c < Γ.rM g c 0 := by rw [Γ.rM0 hc]; exact Γ.jf_lt hs hg hc _
    have e := sr2lnkl_enc_inj_lt hrM henc hs hg hcK (q := 0) (by norm_num) b1 b2
    exact e
  have htg : ∀ s < t, ∀ g < sr2lnklG ent, ∀ c < Γ.ks g,
      Γ.af t (π j₁).val s g c 0 = Γ.af t (π j₂).val s g c 0 := by
    intro s hs g hg c hc
    have b1 : Γ.af t (π j₁).val s g c 0 < Γ.rM g c 1 := by rw [Γ.rM1 hc]; exact Γ.tg_lt hs hg hc _
    have b2 : Γ.af t (π j₂).val s g c 0 < Γ.rM g c 1 := by rw [Γ.rM1 hc]; exact Γ.tg_lt hs hg hc _
    have e := sr2lnkl_enc_inj_lt hrM henc hs hg (lt_of_lt_of_le hc (Γ.ks_le g)) (q := 1)
      (by norm_num) b1 b2
    exact e
  have hco : ∀ s < t, ∀ g < sr2lnklG ent, ∀ c < Γ.ks g,
      Γ.af t (π j₁).val s g c 1 = Γ.af t (π j₂).val s g c 1 ∧
        Γ.af t (π j₁).val s g c 3 = Γ.af t (π j₂).val s g c 3 := by
    intro s hs g hg c hc
    have hcK := lt_of_lt_of_le hc (Γ.ks_le g)
    cases hd : Γ.dense g
    · have h := hab s hs g hg
      simp only [gAbu, hd, Bool.false_eq_true, ↓reduceIte] at h
      have hcp := sr2lnkb_copies_inj (fun cc hcc => Γ.bAbu_lt hs hg hcc hd _ _)
        (fun cc hcc => Γ.bAbu_lt hs hg hcc hd _ _) h c hc
      unfold bAbu at hcp
      have k := congrArg (· / (2 * sr2lnkbK (Γ.oT g) (Γ.oS g) (Γ.ch g))) hcp
      rw [sr2lnkl_abu_key _ _ _ _ (Γ.oT_lt hs hg hc _) (Γ.oS_lt hs hg hc _) (Γ.ch_lt hs hg hc _),
        sr2lnkl_abu_key _ _ _ _ (Γ.oT_lt hs hg hc _) (Γ.oS_lt hs hg hc _)
          (Γ.ch_lt hs hg hc _)] at k
      obtain ⟨h1, h2⟩ := sr2lvg_split (Γ.oS_lt hs hg hc _) (Γ.oS_lt hs hg hc _) k
      exact ⟨h2, h1⟩
    · have b1 : Γ.af t (π j₁).val s g c 1 < Γ.rM g c 2 := by
        rw [Γ.rM2 hc hd]; exact Γ.ch_lt hs hg hc _
      have b2 : Γ.af t (π j₂).val s g c 1 < Γ.rM g c 2 := by
        rw [Γ.rM2 hc hd]; exact Γ.ch_lt hs hg hc _
      have b3 : Γ.af t (π j₁).val s g c 3 < Γ.rM g c 3 := by
        rw [Γ.rM3 hc hd]; exact Γ.oS_lt hs hg hc _
      have b4 : Γ.af t (π j₂).val s g c 3 < Γ.rM g c 3 := by
        rw [Γ.rM3 hc hd]; exact Γ.oS_lt hs hg hc _
      have e1 := sr2lnkl_enc_inj_lt hrM henc hs hg hcK (q := 2) (by norm_num) b1 b2
      have e2 := sr2lnkl_enc_inj_lt hrM henc hs hg hcK (q := 3) (by norm_num) b3 b4
      exact ⟨e1, e2⟩
  have ha : (π j₁).val = (π j₂).val := Γ.pool_eq fp v₁.isLt v₂.isLt hout htg
    (fun s hs g hg c hc => (hco s hs g hg c hc).1) (fun s hs g hg c hc => (hco s hs g hg c hc).2)
  exact hπ j₁ j₂ (Fin.ext ha) hx

/-- **Points are determined** by outer bin, row prefix, digits and class. -/
theorem inj_ok {t numR nPv : ℕ} (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
    (P Q : Fin numR × Fin nPv)
    (hout : Γ.outerN fp t numR P.1.val P.2.val = Γ.outerN fp t numR Q.1.val Q.2.val)
    (hrp : Γ.rpreN t P.1.val P.2.val = Γ.rpreN t Q.1.val Q.2.val)
    (hdig : ∀ s < t, ∀ g < sr2lnklG ent,
      Γ.gAcu t P.1.val P.2.val s g = Γ.gAcu t Q.1.val Q.2.val s g ∧
        Γ.gCu t P.1.val P.2.val s g = Γ.gCu t Q.1.val Q.2.val s g)
    (hcls : Γ.tag t P.2.val + Γ.PA t * P.1.val = Γ.tag t Q.2.val + Γ.PA t * Q.1.val) :
    P = Q := by
  obtain ⟨htag, hv⟩ := sr2lnkl_split (Γ.tag_lt t _) (Γ.tag_lt t _) hcls
  have hrA := sr2lnklR_pos Γ.ks Γ.wA
  unfold tag at htag
  have htf : ∀ s < t, ∀ g < sr2lnklG ent, ∀ c < Γ.ks g, ∀ q ≤ 1,
      Γ.af t P.2.val s g c q = Γ.af t Q.2.val s g c q := by
    intro s hs g hg c hc q hq
    have b1 : (if q ≤ 1 then Γ.af t P.2.val s g c q else 0) < Γ.rA g c q := by
      simp only [hq, ↓reduceIte]; rw [Γ.rA_eq hc]; exact Γ.af_lt hs hg hc (by omega) _
    have b2 : (if q ≤ 1 then Γ.af t Q.2.val s g c q else 0) < Γ.rA g c q := by
      simp only [hq, ↓reduceIte]; rw [Γ.rA_eq hc]; exact Γ.af_lt hs hg hc (by omega) _
    have := sr2lnkl_enc_inj_lt hrA htag hs hg (lt_of_lt_of_le hc (Γ.ks_le g)) (q := q) (by omega)
      b1 b2
    simpa [hq] using this
  have hoS : ∀ s < t, ∀ g < sr2lnklG ent, ∀ c < Γ.ks g,
      Γ.af t P.2.val s g c 3 = Γ.af t Q.2.val s g c 3 := by
    intro s hs g hg c hc
    have hcK := lt_of_lt_of_le hc (Γ.ks_le g)
    cases hd : Γ.dense g
    · obtain ⟨h1, h2⟩ := hdig s hs g hg
      simp only [gAcu, gCu, hd, Bool.false_eq_true, ↓reduceIte] at h1 h2
      have e1 := sr2lnkb_copies_inj
        (fun cc _ => (sr2lnkb_acu_lt _ _ _ _ _ _ _).trans_le (Γ.capA g hd))
        (fun cc _ => (sr2lnkb_acu_lt _ _ _ _ _ _ _).trans_le (Γ.capA g hd)) h1 c hc
      have e2 := sr2lnkb_copies_inj
        (fun cc _ => (sr2lnkb_cu_lt _ _ _ _ _ _ _).trans_le (Γ.capC g hd))
        (fun cc _ => (sr2lnkb_cu_lt _ _ _ _ _ _ _).trans_le (Γ.capC g hd)) h2 c hc
      rw [htf s hs g hg c hc 1 le_rfl] at e1 e2
      exact (sr2lnkb_dec _ _ _ _ (Γ.oT_lt hs hg hc _) (Γ.oS_lt hs hg hc _) (Γ.oT_lt hs hg hc _)
        (Γ.oS_lt hs hg hc _) e1 e2).2
    · unfold rpreN at hrp
      have b1 : Γ.af t P.2.val s g c 3 < Γ.rR g c 1 := by
        rw [Γ.rR1 hc hd]; exact Γ.oS_lt hs hg hc _
      have b2 : Γ.af t Q.2.val s g c 3 < Γ.rR g c 1 := by
        rw [Γ.rR1 hc hd]; exact Γ.oS_lt hs hg hc _
      exact sr2lnkl_enc_inj_lt (sr2lnklR_pos Γ.ks Γ.wR) hrp hs hg hcK (q := 1) (by norm_num) b1 b2
  have ha := Γ.pool_eq fp P.1.isLt Q.1.isLt hout
    (fun s hs g hg c hc => htf s hs g hg c hc 0 (by norm_num))
    (fun s hs g hg c hc => htf s hs g hg c hc 1 le_rfl) hoS
  exact Prod.ext (Fin.ext hv) (Fin.ext ha)

end Sr2lnklGeo

/-! ## 3. Frame soundness -/

/-- **Soundness of the global nested layout.** Given the geometry `Γ` of the entry, the size
bounds `numI ≤ BC^t`, `PR ≤ AC^t`, `PM · (numJ / nP / PJ + 1) ≤ AB^t`, and the pool-map fact
from `Sr2PoolIn`, the frame `sr2lnkfFrame (Γ.addr …) Γ.phis` is sound. -/
theorem sr2lnkl_ok {numR numI numJ w nP nPv : ℕ} {menu : List (List IncFactor × ℕ)}
    {inst : SrListInst numR numI numJ w} {ent : List IncFactor × ℕ} (Γ : Sr2lnklGeo ent) (t : ℕ)
    (π : Fin numJ → Fin nPv) (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
    (hent : ent ∈ menu) (hI : numI ≤ (incMixDims ent.1 ent.2).BC ^ t)
    (hRP : Γ.PR t ≤ (incMixDims ent.1 ent.2).AC ^ t)
    (hMP : Γ.PM t * (numJ / nP / Γ.PJ t + 1) ≤ (incMixDims ent.1 ent.2).AB ^ t)
    (hπ : ∀ j j' : Fin numJ, π j = π j' → j.val / nP = j'.val / nP → j = j') :
    Sr2lcFrameOK menu inst π (sr2lnkfFrame (Γ.addr t numR numJ nP nPv π fp) Γ.phis) := by
  refine sr2lnkf_ok _ _ hent hI hRP hMP ?_ ?_ ?_ ?_ ?_
  · intro g a b c
    unfold Sr2lnklGeo.phis
    cases Γ.dense g
    · exact sr2itPowTab_bin _ _ (sr2lnkb_rec_ok _ _ _ _ 1).1 a b c
    · right; rfl
  · intro g hg
    rw [Γ.hC g hg]
    unfold Sr2lnklGeo.phis
    cases hd : Γ.dense g
    · exact sr2lsf_powTab_grpFun _ _ ((pow_pos two_pos _).trans_le (Γ.capC g hd))
        (sr2lnkb_rec_ok _ _ _ _ _).2
    · rw [Γ.dU g hd]
      intro a b c c' hc hc' _ _
      simp only [one_pow] at hc hc' ⊢
      omega
  · intro v j _ s hs g hg
    show Γ.phis g (Γ.gAcu t v.val (π j).val s g) (Γ.gAbu t v.val (π j).val s g)
      (Γ.gCu t v.val (π j).val s g) = 1
    unfold Sr2lnklGeo.phis Sr2lnklGeo.gAcu Sr2lnklGeo.gAbu Sr2lnklGeo.gCu
    cases hd : Γ.dense g
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine sr2lnkb_powTab_on _ _ _
        (fun cc _ => (sr2lnkb_acu_lt _ _ _ _ _ _ _).trans_le (Γ.capA g hd))
        (fun cc hcc => Γ.bAbu_lt hs hg hcc hd _ _)
        (fun cc _ => (sr2lnkb_cu_lt _ _ _ _ _ _ _).trans_le (Γ.capC g hd)) fun cc hcc => ?_
      exact (sr2lnkb_on _ _ _ _ (Γ.oT_lt hs hg hcc _) (Γ.oS_lt hs hg hcc _)
        (Γ.ch_lt hs hg hcc _)).1
    · simp
  · intro v₁ v₂ j₁ j₂ _ _ hout hm hab
    exact Γ.func_ok π fp hπ v₁ v₂ j₁ j₂ hout hm hab
  · intro P Q hout hrp hdig hcls
    exact Γ.inj_ok fp P Q hout hrp hdig (congrArg Fin.val hcls)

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
# W16(d) nested kind: physical words of points (`ModSr2LayNestedKindTupBits`)

Nested item 3 (tuples), part 1. Prefix `nkt` inside `Sr2lnklGeo`, `sr2lnkt` outside.

For the nested layout `Γ.addr t … fp`, a point `(v, a)` has, per real block `β = (s, g, c)`
(`c < ks g`), three **physical words**:
* the fixed word `Γ.fixW fp t v a s g c = Pw_{fp β (tag a)}(vf₀ + 2^{fT} af₂)`;
* the omitted word `Γ.nktWO t v a s g c = Pw_{pO}(vf₁ + 2^{oT} af₃)`, with `pO = om g (af₁)`
  (sparse) or `1` (dense, `nktPO`);
* the unused sources `af₄`;
and the overflows `v / PV`, `a / PA`.

* `nkt_same_of_key`: equal outer bin, row prefix and digits give equal physical words and
  overflows (`nktSame`).
* `nkt_key_of_same`: conversely, equal physical words and overflows give equal outer bins, row
  prefixes and digits.

So two points share a product key iff they have the same physical words. A point is recovered
from its tag and its physical words (ModSr2LayNestedKindTupRec).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

namespace Sr2lnklGeo

variable {ent : List IncFactor × ℕ} (Γ : Sr2lnklGeo ent)

/-! ## 1. Words -/

/-- Omitted position permutation of block `(s, g, c)` at tag word `lam`: the chunk permutation
(sparse) or the identity (dense). -/
def nktPO (t lam s g c : ℕ) : Equiv.Perm (Fin (Γ.oT g + Γ.oS g)) :=
  if Γ.dense g then 1 else Γ.om g (Γ.af t lam s g c 1)

/-- Fixed content word (targets, then sources). -/
def nktCF (t v a s g c : ℕ) : ℕ := Γ.vf t v s g c 0 + 2 ^ Γ.fT g * Γ.af t a s g c 2

/-- Omitted content word (targets, then sources). -/
def nktCO (t v a s g c : ℕ) : ℕ := Γ.vf t v s g c 1 + 2 ^ Γ.oT g * Γ.af t a s g c 3

/-- The physical omitted word. -/
def nktWO (t v a s g c : ℕ) : ℕ :=
  sr2lnkbPw (Γ.oT g + Γ.oS g) (Γ.nktPO t (Γ.tag t a) s g c) (Γ.nktCO t v a s g c)

/-- **Same physical words** (and overflows) of two points. -/
def nktSame (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))) (t v₁ a₁ v₂ a₂ : ℕ) :
    Prop :=
  v₁ / Γ.PV t = v₂ / Γ.PV t ∧ a₁ / Γ.PA t = a₂ / Γ.PA t ∧
    ∀ s < t, ∀ g < sr2lnklG ent, ∀ c < Γ.ks g,
      Γ.fixW fp t v₁ a₁ s g c = Γ.fixW fp t v₂ a₂ s g c ∧
      Γ.nktWO t v₁ a₁ s g c = Γ.nktWO t v₂ a₂ s g c ∧
      Γ.af t a₁ s g c 4 = Γ.af t a₂ s g c 4

theorem nkt_cf_lt {t s g c : ℕ} (hs : s < t) (hg : g < sr2lnklG ent) (hc : c < Γ.ks g)
    (v a : ℕ) : Γ.nktCF t v a s g c < 2 ^ (Γ.fT g + Γ.fS g) :=
  sr2lnkb_cat_lt (Γ.fT_lt hs hg hc v) (Γ.fS_lt hs hg hc a)

theorem nkt_co_lt {t s g c : ℕ} (hs : s < t) (hg : g < sr2lnklG ent) (hc : c < Γ.ks g)
    (v a : ℕ) : Γ.nktCO t v a s g c < 2 ^ (Γ.oT g + Γ.oS g) :=
  sr2lnkb_cat_lt (Γ.oT_lt hs hg hc v) (Γ.oS_lt hs hg hc a)

/-- Fields of kinds `0, 1` of the tag are those of the word. -/
theorem nkt_af_tag {t s g c q : ℕ} (hs : s < t) (hg : g < sr2lnklG ent) (hc : c < Γ.Kc)
    (hq : q ≤ 1) (a : ℕ) : Γ.af t (Γ.tag t a) s g c q = Γ.af t a s g c q := by
  have hr : ∀ g c q, 0 < Γ.rA g c q := sr2lnklR_pos _ _
  show sr2lnklFld t (sr2lnklG ent) Γ.Kc 5 Γ.rA (Γ.tag t a) s g c q = Γ.af t a s g c q
  unfold tag
  rw [sr2lnkl_enc_fld hr _ hs hg hc (by omega)]
  simp only [hq, ↓reduceIte]
  exact Nat.mod_eq_of_lt (sr2lnkl_fld_lt hr hs hg hc (by omega) a)

/-- The tag is idempotent. -/
theorem nkt_tag_tag (t a : ℕ) : Γ.tag t (Γ.tag t a) = Γ.tag t a := by
  unfold tag
  refine sr2lnkl_enc_congr fun s hs g hg c hc q hq _ => ?_
  split_ifs with h1
  · exact Γ.nkt_af_tag hs hg hc h1 a
  · rfl

theorem nkt_po_tag (t a s g c : ℕ) (hs : s < t) (hg : g < sr2lnklG ent) (hc : c < Γ.Kc) :
    Γ.nktPO t (Γ.tag t a) s g c = Γ.nktPO t a s g c := by
  unfold nktPO
  rw [Γ.nkt_af_tag hs hg hc le_rfl]

theorem nkt_rR0 {g c : ℕ} (hc : c < Γ.ks g) (hd : Γ.dense g = true) :
    Γ.rR g c 0 = 2 ^ Γ.oT g := by
  simp [rR, sr2lnklR, hc, wR, hd]

theorem nkt_rR_sparse {g c q : ℕ} (hd : Γ.dense g = false) : Γ.rR g c q = 1 := by
  simp [rR, sr2lnklR, wR, hd]

/-- The `σ`-permuted word `Z` of a sparse block depends only on the raw omitted word. -/
theorem sr2lnkt_Z_congr (nO sO nC : ℕ) (om : ℕ → Equiv.Perm (Fin (nO + sO))) {t s c t' s' c' : ℕ}
    (h : sr2lnkbRaw nO sO om t s c = sr2lnkbRaw nO sO om t' s' c') :
    sr2lnkbZ nO sO nC om t s c = sr2lnkbZ nO sO nC om t' s' c' := by
  unfold sr2lnkbZ
  have : sr2lnkbRawF nO sO om t s c = sr2lnkbRawF nO sO om t' s' c' := Fin.ext h
  rw [this]

/-- The raw omitted word of a sparse block is the physical omitted word. -/
theorem nkt_raw_eq {t s g c : ℕ} (hs : s < t) (hg : g < sr2lnklG ent) (hc : c < Γ.Kc)
    (hd : Γ.dense g = false) (v a : ℕ) :
    sr2lnkbRaw (Γ.oT g) (Γ.oS g) (Γ.om g) (Γ.vf t v s g c 1) (Γ.af t a s g c 3)
      (Γ.af t a s g c 1) = Γ.nktWO t v a s g c := by
  unfold nktWO nktPO sr2lnkbRaw nktCO
  rw [Γ.nkt_af_tag hs hg hc le_rfl]
  simp [hd]

/-! ## 2. Same key ⇒ same words -/

/-- **Equal key data give equal physical words** (and overflows). -/
theorem nkt_same_of_key (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
    {t numR v₁ v₂ a₁ a₂ : ℕ} (hv₁ : v₁ < numR) (hv₂ : v₂ < numR)
    (hout : Γ.outerN fp t numR v₁ a₁ = Γ.outerN fp t numR v₂ a₂)
    (hrp : Γ.rpreN t v₁ a₁ = Γ.rpreN t v₂ a₂)
    (hdig : ∀ s < t, ∀ g < sr2lnklG ent,
      Γ.gAcu t v₁ a₁ s g = Γ.gAcu t v₂ a₂ s g ∧ Γ.gCu t v₁ a₁ s g = Γ.gCu t v₂ a₂ s g) :
    Γ.nktSame fp t v₁ a₁ v₂ a₂ := by
  have hr := sr2lnklR_pos Γ.ks Γ.wO
  obtain ⟨henc, hhi⟩ := sr2lnkl_split (sr2lnkl_enc_lt hr _) (sr2lnkl_enc_lt hr _) hout
  obtain ⟨hov, hova⟩ := sr2lnkl_split (Sr2lnklGeo.ov_lt hv₁ (Γ.PV t))
    (Sr2lnklGeo.ov_lt hv₂ (Γ.PV t)) hhi
  refine ⟨hov, hova, fun s hs g hg c hc => ?_⟩
  have hcK := lt_of_lt_of_le hc (Γ.ks_le g)
  refine ⟨?_, ?_, ?_⟩
  · have b1 : Γ.fixW fp t v₁ a₁ s g c < Γ.rO g c 0 := by rw [Γ.rO0 hc]; exact sr2lnkb_pw_lt _ _ _
    have b2 : Γ.fixW fp t v₂ a₂ s g c < Γ.rO g c 0 := by rw [Γ.rO0 hc]; exact sr2lnkb_pw_lt _ _ _
    have e := sr2lnkl_enc_inj_lt hr henc hs hg hcK (q := 0) (by norm_num) b1 b2
    exact e
  · cases hd : Γ.dense g
    · obtain ⟨h1, h2⟩ := hdig s hs g hg
      simp only [gAcu, gCu, hd, Bool.false_eq_true, ↓reduceIte] at h1 h2
      have e1 := sr2lnkb_copies_inj
        (fun cc _ => (sr2lnkb_acu_lt _ _ _ _ _ _ _).trans_le (Γ.capA g hd))
        (fun cc _ => (sr2lnkb_acu_lt _ _ _ _ _ _ _).trans_le (Γ.capA g hd)) h1 c hc
      have e2 := sr2lnkb_copies_inj
        (fun cc _ => (sr2lnkb_cu_lt _ _ _ _ _ _ _).trans_le (Γ.capC g hd))
        (fun cc _ => (sr2lnkb_cu_lt _ _ _ _ _ _ _).trans_le (Γ.capC g hd)) h2 c hc
      unfold bAcu sr2lnkbAcu at e1
      unfold bCu sr2lnkbCu at e2
      have hz : sr2lnkbZ (Γ.oT g) (Γ.oS g) (Γ.ch g) (Γ.om g) (Γ.vf t v₁ s g c 1)
          (Γ.af t a₁ s g c 3) (Γ.af t a₁ s g c 1) =
          sr2lnkbZ (Γ.oT g) (Γ.oS g) (Γ.ch g) (Γ.om g) (Γ.vf t v₂ s g c 1)
          (Γ.af t a₂ s g c 3) (Γ.af t a₂ s g c 1) := by
        rw [← Nat.div_add_mod (sr2lnkbZ _ _ _ _ _ _ _) (2 ^ Γ.oS g), e1, e2,
          Nat.div_add_mod]
      unfold sr2lnkbZ at hz
      have hraw := congrArg Fin.val ((sr2lnkbSig _ _ _ _).injective (Fin.ext hz))
      simp only [sr2lnkbRawF] at hraw
      rw [← Γ.nkt_raw_eq hs hg hcK hd, ← Γ.nkt_raw_eq hs hg hcK hd]
      exact hraw
    · unfold rpreN at hrp
      have hrR := sr2lnklR_pos Γ.ks Γ.wR
      have b1 : Γ.vf t v₁ s g c 1 < Γ.rR g c 0 := by
        rw [Γ.nkt_rR0 hc hd]; exact Γ.oT_lt hs hg hc _
      have b2 : Γ.vf t v₂ s g c 1 < Γ.rR g c 0 := by
        rw [Γ.nkt_rR0 hc hd]; exact Γ.oT_lt hs hg hc _
      have b3 : Γ.af t a₁ s g c 3 < Γ.rR g c 1 := by
        rw [Γ.rR1 hc hd]; exact Γ.oS_lt hs hg hc _
      have b4 : Γ.af t a₂ s g c 3 < Γ.rR g c 1 := by
        rw [Γ.rR1 hc hd]; exact Γ.oS_lt hs hg hc _
      have e1 : Γ.vf t v₁ s g c 1 = Γ.vf t v₂ s g c 1 := by
        have e := sr2lnkl_enc_inj_lt hrR hrp hs hg hcK (q := 0) (by norm_num) b1 b2
        exact e
      have e2 : Γ.af t a₁ s g c 3 = Γ.af t a₂ s g c 3 := by
        have e := sr2lnkl_enc_inj_lt hrR hrp hs hg hcK (q := 1) (by norm_num) b3 b4
        exact e
      unfold nktWO nktCO nktPO
      simp only [hd, ↓reduceIte, e1, e2]
  · have b1 : Γ.af t a₁ s g c 4 < Γ.rO g c 1 := by rw [Γ.rO1 hc]; exact Γ.us_lt hs hg hc _
    have b2 : Γ.af t a₂ s g c 4 < Γ.rO g c 1 := by rw [Γ.rO1 hc]; exact Γ.us_lt hs hg hc _
    have e := sr2lnkl_enc_inj_lt hr henc hs hg hcK (q := 1) (by norm_num) b1 b2
    exact e

/-! ## 3. Same words ⇒ same key -/

/-- **Equal physical words give equal key data.** -/
theorem nkt_key_of_same (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
    {t numR v₁ v₂ a₁ a₂ : ℕ} (hS : Γ.nktSame fp t v₁ a₁ v₂ a₂) :
    Γ.outerN fp t numR v₁ a₁ = Γ.outerN fp t numR v₂ a₂ ∧
      Γ.rpreN t v₁ a₁ = Γ.rpreN t v₂ a₂ ∧
      ∀ s < t, ∀ g < sr2lnklG ent,
        Γ.gAcu t v₁ a₁ s g = Γ.gAcu t v₂ a₂ s g ∧ Γ.gCu t v₁ a₁ s g = Γ.gCu t v₂ a₂ s g := by
  obtain ⟨hov, hova, hw⟩ := hS
  -- per-copy omitted data of sparse blocks
  have hZ : ∀ s < t, ∀ g < sr2lnklG ent, Γ.dense g = false → ∀ c < Γ.ks g,
      sr2lnkbZ (Γ.oT g) (Γ.oS g) (Γ.ch g) (Γ.om g) (Γ.vf t v₁ s g c 1)
          (Γ.af t a₁ s g c 3) (Γ.af t a₁ s g c 1) =
        sr2lnkbZ (Γ.oT g) (Γ.oS g) (Γ.ch g) (Γ.om g) (Γ.vf t v₂ s g c 1)
          (Γ.af t a₂ s g c 3) (Γ.af t a₂ s g c 1) := by
    intro s hs g hg hd c hc
    have hcK := lt_of_lt_of_le hc (Γ.ks_le g)
    refine sr2lnkt_Z_congr _ _ _ _ ?_
    rw [Γ.nkt_raw_eq hs hg hcK hd, Γ.nkt_raw_eq hs hg hcK hd]
    exact (hw s hs g hg c hc).2.1
  refine ⟨?_, ?_, fun s hs g hg => ?_⟩
  · unfold outerN
    rw [hov, hova]
    congr 1
    unfold outerEnc
    refine sr2lnkl_enc_congr fun s hs g hg c _ q hq h1 => ?_
    have hc := sr2lnklR_ne_one h1
    split_ifs
    · exact (hw s hs g hg c hc).1
    · exact (hw s hs g hg c hc).2.2
  · unfold rpreN
    refine sr2lnkl_enc_congr fun s hs g hg c _ q hq h1 => ?_
    have hc := sr2lnklR_ne_one h1
    cases hd : Γ.dense g
    · exact absurd (Γ.nkt_rR_sparse (c := c) (q := q) hd) h1
    · have e := (hw s hs g hg c hc).2.1
      unfold nktWO nktPO at e
      simp only [hd, ↓reduceIte] at e
      have hcK := lt_of_lt_of_le hc (Γ.ks_le g)
      have e' := sr2lnkb_pw_inj _ (Γ.nkt_co_lt hs hg hc v₁ a₁) (Γ.nkt_co_lt hs hg hc v₂ a₂) e
      unfold nktCO at e'
      obtain ⟨e1, e2⟩ := sr2lvg_split (Γ.oT_lt hs hg hc _) (Γ.oT_lt hs hg hc _) e'
      split_ifs
      · exact e1
      · exact e2
  · cases hd : Γ.dense g
    · simp only [gAcu, gCu, hd, Bool.false_eq_true, ↓reduceIte]
      refine ⟨sr2itEncD_congr fun c hc => ?_, sr2itEncD_congr fun c hc => ?_⟩
      · unfold bAcu sr2lnkbAcu; rw [hZ s hs g hg hd c hc]
      · unfold bCu sr2lnkbCu; rw [hZ s hs g hg hd c hc]
    · simp [gAcu, gCu, hd]

end Sr2lnklGeo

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
# W16(d) nested kind: bits, target sets and recovery of points (`ModSr2LayNestedKindTupRec`)

Nested item 3 (tuples), part 2. Prefix `nkt` inside `Sr2lnklGeo`, `sr2lnkt` outside.

* **Positions.** Bit `i` of word kind `k` (`0` fixed, `1` omitted, `2` unused sources) of block
  `(s, g, c)` sits at the global position `nktPos s g c k i`. `nktBit fp t v a` is the bit
  function of the physical words of a point. Equal physical words give equal bits
  (`nkt_bit_eq`).
* **Target sets.** `nktTgt fp t lam` is the set of positions that hold targets of tag word
  `lam` (fixed: `(fp lam)⁻¹ i < fT`; omitted: `(pO lam)⁻¹ i < oT`). `nktReal` is the set of all
  real positions.
* **Decoders.** `nktRow fp t lam f vov` and `nktPool fp t lam f aov` rebuild a row and a pool from
  a tag word `lam`, a bit function `f` and the overflows.
  * `nkt_row_rec`, `nkt_pool_rec`: they recover any point from its tag and bits.
  * `nkt_row_local`: the row depends only on `f` on `nktTgt lam`.
  * `nkt_rec_same`: the rebuilt point has the donor's physical words and tag `lam`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- A word below `2^n` is the encoding of its bits. -/
theorem sr2lnkt_enc_bits {n x : ℕ} (hx : x < 2 ^ n) : sr2lvgEnc n (fun i => x.testBit i) = x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [sr2lvg_enc_testBit]
  by_cases hi : i < n
  · simp [hi]
  · simp only [hi, decide_false, Bool.false_and]
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right two_pos (by omega)))).symm

theorem sr2lnkt_enc_congr {n : ℕ} {f f' : ℕ → Bool} (h : ∀ i < n, f i = f' i) :
    sr2lvgEnc n f = sr2lvgEnc n f' := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [sr2lvg_enc_testBit, sr2lvg_enc_testBit]
  by_cases hi : i < n
  · simp [hi, h i hi]
  · simp [hi]

theorem sr2lnkt_pw_symm' {n : ℕ} (p : Equiv.Perm (Fin n)) {x : ℕ} (hx : x < 2 ^ n) :
    sr2lnkbPw n p (sr2lnkbPw n p.symm x) = x := by
  have := sr2lnkb_pw_symm p.symm hx
  rwa [Equiv.symm_symm] at this

/-- Fields of `e + P·h` (`e < P`) are those of `e`. -/
theorem sr2lnkt_fld_add {t G Kc nk s g c q : ℕ} {r : ℕ → ℕ → ℕ → ℕ} {e h P : ℕ}
    (hP : (sr2lnklBs t G Kc nk r).prod = P) (he : e < P) :
    sr2lnklFld t G Kc nk r (e + P * h) s g c q = sr2lnklFld t G Kc nk r e s g c q := by
  subst hP
  unfold sr2lnklFld
  rw [← sr2lnkl_digit_mod _ (e + _ * h), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt he]

theorem sr2lnkt_mod_split {x n y : ℕ} (hx : x < 2 ^ n) : (x + 2 ^ n * y) % 2 ^ n = x := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]

theorem sr2lnkt_div_split {x n y : ℕ} (hx : x < 2 ^ n) : (x + 2 ^ n * y) / 2 ^ n = y := by
  rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hx, zero_add]

theorem sr2lnkt_div_add {P e h : ℕ} (he : e < P) : (e + P * h) / P = h := by
  have hP : 0 < P := lt_of_le_of_lt (Nat.zero_le _) he
  rw [Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt he, zero_add]

namespace Sr2lnklGeo

variable {ent : List IncFactor × ℕ} (Γ : Sr2lnklGeo ent)

/-! ## 1. Positions and bits -/

/-- Width of word kind `k` of group `g`. -/
def nktWd (g k : ℕ) : ℕ :=
  if k = 0 then Γ.fT g + Γ.fS g else if k = 1 then Γ.oT g + Γ.oS g else Γ.us g

/-- Position stride: every word of a group fits. -/
def nktW : ℕ :=
  ∑ g ∈ range (sr2lnklG ent), (Γ.fT g + Γ.fS g + (Γ.oT g + Γ.oS g) + Γ.us g) + 1

theorem nkt_wd_lt {g : ℕ} (hg : g < sr2lnklG ent) (k : ℕ) : Γ.nktWd g k < Γ.nktW := by
  have h : Γ.fT g + Γ.fS g + (Γ.oT g + Γ.oS g) + Γ.us g ≤
      ∑ g ∈ range (sr2lnklG ent), (Γ.fT g + Γ.fS g + (Γ.oT g + Γ.oS g) + Γ.us g) :=
    single_le_sum (f := fun g => Γ.fT g + Γ.fS g + (Γ.oT g + Γ.oS g) + Γ.us g)
      (fun _ _ => Nat.zero_le _) (mem_range.2 hg)
  unfold nktWd nktW
  split_ifs <;> omega

/-- Global position of bit `i` of word kind `k` of block `(s, g, c)`. -/
def nktPos (s g c k i : ℕ) : ℕ := (((s * sr2lnklG ent + g) * Γ.Kc + c) * 3 + k) * Γ.nktW + i

/-- Number of positions. -/
def nktNPos (t : ℕ) : ℕ := t * sr2lnklG ent * Γ.Kc * 3 * Γ.nktW

/-- Coordinates of a position. -/
def nktI (p : ℕ) : ℕ := p % Γ.nktW
def nktK (p : ℕ) : ℕ := p / Γ.nktW % 3
def nktC (p : ℕ) : ℕ := p / Γ.nktW / 3 % Γ.Kc
def nktG (p : ℕ) : ℕ := p / Γ.nktW / 3 / Γ.Kc % sr2lnklG ent
def nktS (p : ℕ) : ℕ := p / Γ.nktW / 3 / Γ.Kc / sr2lnklG ent

theorem nkt_pos_dec {s g c k i : ℕ} (hg : g < sr2lnklG ent) (hc : c < Γ.Kc) (hk : k < 3)
    (hi : i < Γ.nktW) :
    Γ.nktI (Γ.nktPos s g c k i) = i ∧ Γ.nktK (Γ.nktPos s g c k i) = k ∧
      Γ.nktC (Γ.nktPos s g c k i) = c ∧ Γ.nktG (Γ.nktPos s g c k i) = g ∧
      Γ.nktS (Γ.nktPos s g c k i) = s := by
  obtain ⟨h1, h2⟩ := sr2lnkl_divmod (x := ((s * sr2lnklG ent + g) * Γ.Kc + c) * 3 + k) hi
  obtain ⟨h3, h4⟩ := sr2lnkl_divmod (x := (s * sr2lnklG ent + g) * Γ.Kc + c) hk
  obtain ⟨h5, h6⟩ := sr2lnkl_divmod (x := s * sr2lnklG ent + g) hc
  obtain ⟨h7, h8⟩ := sr2lnkl_divmod (x := s) hg
  unfold nktI nktK nktC nktG nktS nktPos
  rw [h1, h3, h5]
  exact ⟨h2, h4, h6, h8, h7⟩

theorem nkt_pos_lt {t s g c k i : ℕ} (hs : s < t) (hg : g < sr2lnklG ent) (hc : c < Γ.Kc)
    (hk : k < 3) (hi : i < Γ.nktW) : Γ.nktPos s g c k i < Γ.nktNPos t :=
  sr2lnkf_mul_add_lt (sr2lnkf_mul_add_lt (sr2lnkf_mul_add_lt
    (sr2lnkf_mul_add_lt hs hg) hc) hk) hi

/-- The physical word of kind `k` of a block. -/
def nktWord (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))) (t v a s g c k : ℕ) :
    ℕ :=
  if k = 0 then Γ.fixW fp t v a s g c else if k = 1 then Γ.nktWO t v a s g c
    else Γ.af t a s g c 4

/-- A position belongs to a real block. -/
def nktRB (t p : ℕ) : Bool :=
  decide (Γ.nktS p < t ∧ Γ.nktG p < sr2lnklG ent ∧ Γ.nktC p < Γ.ks (Γ.nktG p))

theorem nkt_rb_iff (t p : ℕ) : Γ.nktRB t p = true ↔
    Γ.nktS p < t ∧ Γ.nktG p < sr2lnklG ent ∧ Γ.nktC p < Γ.ks (Γ.nktG p) := by
  simp [nktRB]

/-- **The bits** of the physical words of a point. -/
def nktBit (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))) (t v a p : ℕ) : Bool :=
  if Γ.nktRB t p then
    (Γ.nktWord fp t v a (Γ.nktS p) (Γ.nktG p) (Γ.nktC p) (Γ.nktK p)).testBit (Γ.nktI p)
  else false

theorem nkt_bit_pos (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
    {t s g c k i : ℕ} (hs : s < t) (hg : g < sr2lnklG ent) (hc : c < Γ.ks g) (hk : k < 3)
    (hi : i < Γ.nktW) (v a : ℕ) :
    Γ.nktBit fp t v a (Γ.nktPos s g c k i) = (Γ.nktWord fp t v a s g c k).testBit i := by
  obtain ⟨d1, d2, d3, d4, d5⟩ := Γ.nkt_pos_dec (s := s) hg (lt_of_lt_of_le hc (Γ.ks_le g)) hk hi
  simp [nktBit, nktRB, d1, d2, d3, d4, d5, hs, hg, hc]

/-- **Equal physical words give equal bits.** -/
theorem nkt_bit_eq (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
    {t v₁ a₁ v₂ a₂ : ℕ} (hS : Γ.nktSame fp t v₁ a₁ v₂ a₂) :
    Γ.nktBit fp t v₁ a₁ = Γ.nktBit fp t v₂ a₂ := by
  funext p
  unfold nktBit
  split_ifs with h
  · obtain ⟨hs, hg, hc⟩ := (Γ.nkt_rb_iff t p).1 h
    obtain ⟨e1, e2, e3⟩ := hS.2.2 _ hs _ hg _ hc
    unfold nktWord
    rw [e1, e2, e3]
  · rfl

/-! ## 2. Target sets -/

/-- Position `p` holds a target of tag word `lam`. -/
def nktIsT (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))) (t lam p : ℕ) : Bool :=
  Γ.nktRB t p &&
    (if Γ.nktK p = 0 then
      (if h : Γ.nktI p < Γ.fT (Γ.nktG p) + Γ.fS (Γ.nktG p) then
        decide (((fp (Γ.nktS p) (Γ.nktG p) (Γ.nktC p) lam).symm ⟨_, h⟩).val < Γ.fT (Γ.nktG p))
      else false)
    else if Γ.nktK p = 1 then
      (if h : Γ.nktI p < Γ.oT (Γ.nktG p) + Γ.oS (Γ.nktG p) then
        decide (((Γ.nktPO t lam (Γ.nktS p) (Γ.nktG p) (Γ.nktC p)).symm ⟨_, h⟩).val <
          Γ.oT (Γ.nktG p))
      else false)
    else false)

/-- **The target positions** of tag word `lam`. -/
def nktTgt (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))) (t lam : ℕ) :
    Finset ℕ :=
  (range (Γ.nktNPos t)).filter fun p => Γ.nktIsT fp t lam p = true

/-- **The real positions** (bits inside the words of real blocks). -/
def nktReal (t : ℕ) : Finset ℕ :=
  (range (Γ.nktNPos t)).filter fun p =>
    Γ.nktRB t p = true ∧ Γ.nktI p < Γ.nktWd (Γ.nktG p) (Γ.nktK p)

theorem nkt_tgt_sub_real (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
    (t lam : ℕ) : Γ.nktTgt fp t lam ⊆ Γ.nktReal t := by
  intro p hp
  simp only [nktTgt, nktReal, mem_filter, nktIsT, Bool.and_eq_true] at hp ⊢
  obtain ⟨hp, hrb, h⟩ := hp
  refine ⟨hp, hrb, ?_⟩
  unfold nktWd
  split_ifs at h ⊢ <;> omega

theorem nkt_pos_mem_tgtF (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
    {t s g c : ℕ} (hs : s < t) (hg : g < sr2lnklG ent) (hc : c < Γ.ks g) (lam : ℕ)
    (r : Fin (Γ.fT g + Γ.fS g)) (hr : r.val < Γ.fT g) :
    Γ.nktPos s g c 0 (fp s g c lam r).val ∈ Γ.nktTgt fp t lam := by
  have hw := Γ.nkt_wd_lt hg 0
  simp only [nktWd, ↓reduceIte] at hw
  have hi : (fp s g c lam r).val < Γ.nktW := lt_trans (fp s g c lam r).isLt hw
  have hcK := lt_of_lt_of_le hc (Γ.ks_le g)
  obtain ⟨d1, d2, d3, d4, d5⟩ := Γ.nkt_pos_dec (s := s) hg hcK (by norm_num : 0 < 3) hi
  have hlt := Γ.nkt_pos_lt hs hg hcK (by norm_num : 0 < 3) hi
  generalize Γ.nktPos s g c 0 (fp s g c lam r).val = p at d1 d2 d3 d4 d5 hlt ⊢
  subst d3 d4 d5
  simp only [nktTgt, mem_filter, mem_range, nktIsT, Bool.and_eq_true]
  refine ⟨hlt, by simp [nktRB, hs, hg, hc], ?_⟩
  have hI : Γ.nktI p < Γ.fT (Γ.nktG p) + Γ.fS (Γ.nktG p) := d1 ▸ (fp _ _ _ lam r).isLt
  rw [if_pos d2, dif_pos hI, decide_eq_true_eq]
  have e : (⟨Γ.nktI p, hI⟩ : Fin _) = fp _ _ _ lam r := Fin.ext d1
  rw [e, Equiv.symm_apply_apply]
  exact hr

theorem nkt_pos_mem_tgtO (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
    {t s g c : ℕ} (hs : s < t) (hg : g < sr2lnklG ent) (hc : c < Γ.ks g) (lam : ℕ)
    (r : Fin (Γ.oT g + Γ.oS g)) (hr : r.val < Γ.oT g) :
    Γ.nktPos s g c 1 (Γ.nktPO t lam s g c r).val ∈ Γ.nktTgt fp t lam := by
  have hw := Γ.nkt_wd_lt hg 1
  simp only [nktWd, one_ne_zero, ↓reduceIte] at hw
  have hi : (Γ.nktPO t lam s g c r).val < Γ.nktW := lt_trans (Γ.nktPO t lam s g c r).isLt hw
  have hcK := lt_of_lt_of_le hc (Γ.ks_le g)
  obtain ⟨d1, d2, d3, d4, d5⟩ := Γ.nkt_pos_dec (s := s) hg hcK (by norm_num : 1 < 3) hi
  have hlt := Γ.nkt_pos_lt hs hg hcK (by norm_num : 1 < 3) hi
  generalize Γ.nktPos s g c 1 (Γ.nktPO t lam s g c r).val = p at d1 d2 d3 d4 d5 hlt ⊢
  subst d3 d4 d5
  simp only [nktTgt, mem_filter, mem_range, nktIsT, Bool.and_eq_true]
  refine ⟨hlt, by simp [nktRB, hs, hg, hc], ?_⟩
  have hI : Γ.nktI p < Γ.oT (Γ.nktG p) + Γ.oS (Γ.nktG p) := d1 ▸ (Γ.nktPO t lam _ _ _ r).isLt
  rw [if_neg (by omega), if_pos d2, dif_pos hI, decide_eq_true_eq]
  have e : (⟨Γ.nktI p, hI⟩ : Fin _) = Γ.nktPO t lam _ _ _ r := Fin.ext d1
  rw [e, Equiv.symm_apply_apply]
  exact hr

/-! ## 3. Decoders -/

/-- The physical word of kind `k` of a block, read from a bit function. -/
def nktRd (f : ℕ → Bool) (s g c k : ℕ) : ℕ :=
  sr2lvgEnc (Γ.nktWd g k) fun i => f (Γ.nktPos s g c k i)

/-- Decoded fixed content word at tag `lam`. -/
def nktDecF (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))) (lam : ℕ)
    (f : ℕ → Bool) (s g c : ℕ) : ℕ :=
  sr2lnkbPw (Γ.fT g + Γ.fS g) (fp s g c lam).symm (Γ.nktRd f s g c 0)

/-- Decoded omitted content word at tag `lam`. -/
def nktDecO (t lam : ℕ) (f : ℕ → Bool) (s g c : ℕ) : ℕ :=
  sr2lnkbPw (Γ.oT g + Γ.oS g) (Γ.nktPO t lam s g c).symm (Γ.nktRd f s g c 1)

/-- Row field values decoded at tag `lam`. -/
def nktRowV (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))) (t lam : ℕ)
    (f : ℕ → Bool) (s g c q : ℕ) : ℕ :=
  if q = 0 then Γ.nktDecF fp lam f s g c % 2 ^ Γ.fT g else Γ.nktDecO t lam f s g c % 2 ^ Γ.oT g

/-- Pool field values decoded at tag `lam`. -/
def nktPoolV (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))) (t lam : ℕ)
    (f : ℕ → Bool) (s g c q : ℕ) : ℕ :=
  if q ≤ 1 then Γ.af t lam s g c q
  else if q = 2 then Γ.nktDecF fp lam f s g c / 2 ^ Γ.fT g
  else if q = 3 then Γ.nktDecO t lam f s g c / 2 ^ Γ.oT g
  else Γ.nktRd f s g c 2

/-- **The decoded row** at tag `lam`, bits `f`, row overflow `vov`. -/
def nktRow (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))) (t lam : ℕ)
    (f : ℕ → Bool) (vov : ℕ) : ℕ :=
  sr2lnklEnc t (sr2lnklG ent) Γ.Kc 2 Γ.rV (Γ.nktRowV fp t lam f) + Γ.PV t * vov

/-- **The decoded pool** at tag `lam`, bits `f`, pool overflow `aov`. -/
def nktPool (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))) (t lam : ℕ)
    (f : ℕ → Bool) (aov : ℕ) : ℕ :=
  sr2lnklEnc t (sr2lnklG ent) Γ.Kc 5 Γ.rA (Γ.nktPoolV fp t lam f) + Γ.PA t * aov

theorem nkt_word_lt (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
    {t s g c k : ℕ} (hs : s < t) (hg : g < sr2lnklG ent) (hc : c < Γ.ks g) (v a : ℕ) :
    Γ.nktWord fp t v a s g c k < 2 ^ Γ.nktWd g k := by
  unfold nktWord nktWd
  split_ifs
  · exact sr2lnkb_pw_lt _ _ _
  · exact sr2lnkb_pw_lt _ _ _
  · exact Γ.us_lt hs hg hc a

theorem nkt_rd_bits (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
    {t s g c k : ℕ} (hs : s < t) (hg : g < sr2lnklG ent) (hc : c < Γ.ks g) (hk : k < 3)
    (v a : ℕ) : Γ.nktRd (Γ.nktBit fp t v a) s g c k = Γ.nktWord fp t v a s g c k := by
  unfold nktRd
  rw [sr2lnkt_enc_congr (f' := fun i => (Γ.nktWord fp t v a s g c k).testBit i)
    fun i hi => Γ.nkt_bit_pos fp hs hg hc hk ((hi.trans (Γ.nkt_wd_lt hg k))) v a]
  exact sr2lnkt_enc_bits (Γ.nkt_word_lt fp hs hg hc v a)

theorem nkt_decF_bits (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
    {t s g c : ℕ} (hs : s < t) (hg : g < sr2lnklG ent) (hc : c < Γ.ks g) (v a : ℕ) :
    Γ.nktDecF fp (Γ.tag t a) (Γ.nktBit fp t v a) s g c = Γ.nktCF t v a s g c := by
  unfold nktDecF
  rw [Γ.nkt_rd_bits fp hs hg hc (by norm_num) v a]
  exact sr2lnkb_pw_symm _ (Γ.nkt_cf_lt hs hg hc v a)

theorem nkt_decO_bits (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
    {t s g c : ℕ} (hs : s < t) (hg : g < sr2lnklG ent) (hc : c < Γ.ks g) (v a : ℕ) :
    Γ.nktDecO t (Γ.tag t a) (Γ.nktBit fp t v a) s g c = Γ.nktCO t v a s g c := by
  unfold nktDecO
  rw [Γ.nkt_rd_bits fp hs hg hc (by norm_num) v a]
  exact sr2lnkb_pw_symm _ (Γ.nkt_co_lt hs hg hc v a)

/-- Fields of a decoded row. -/
theorem nkt_row_fld (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
    {t s g c q : ℕ} (hs : s < t) (hg : g < sr2lnklG ent) (hc : c < Γ.ks g) (hq : q < 2)
    (lam : ℕ) (f : ℕ → Bool) (vov : ℕ) :
    Γ.vf t (Γ.nktRow fp t lam f vov) s g c q = Γ.nktRowV fp t lam f s g c q := by
  have hr : ∀ g c q, 0 < Γ.rV g c q := sr2lnklR_pos _ _
  show sr2lnklFld t (sr2lnklG ent) Γ.Kc 2 Γ.rV (Γ.nktRow fp t lam f vov) s g c q = _
  unfold nktRow
  rw [sr2lnkt_fld_add (P := Γ.PV t) rfl (sr2lnkl_enc_lt hr _),
    sr2lnkl_enc_fld hr _ hs hg (lt_of_lt_of_le hc (Γ.ks_le g)) hq,
    show Γ.rV g c q = 2 ^ Γ.wV g q from sr2lnklR_of_lt _ _ hc]
  rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl
  · simp [nktRowV, wV, Nat.mod_mod]
  · simp [nktRowV, wV, Nat.mod_mod]

theorem nkt_row_div (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))) (t lam : ℕ)
    (f : ℕ → Bool) (vov : ℕ) : Γ.nktRow fp t lam f vov / Γ.PV t = vov :=
  sr2lnkt_div_add (sr2lnkl_enc_lt (sr2lnklR_pos _ _) _)

theorem nkt_pool_div (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))) (t lam : ℕ)
    (f : ℕ → Bool) (aov : ℕ) : Γ.nktPool fp t lam f aov / Γ.PA t = aov :=
  sr2lnkt_div_add (sr2lnkl_enc_lt (sr2lnklR_pos _ _) _)

/-- Fields of a decoded pool. -/
theorem nkt_pool_fld (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
    {t s g c q : ℕ} (hs : s < t) (hg : g < sr2lnklG ent) (hc : c < Γ.ks g) (hq : q < 5)
    (lam : ℕ) (f : ℕ → Bool) (aov : ℕ) :
    Γ.af t (Γ.nktPool fp t lam f aov) s g c q = Γ.nktPoolV fp t lam f s g c q % 2 ^ Γ.wA g q := by
  have hr : ∀ g c q, 0 < Γ.rA g c q := sr2lnklR_pos _ _
  show sr2lnklFld t (sr2lnklG ent) Γ.Kc 5 Γ.rA (Γ.nktPool fp t lam f aov) s g c q = _
  unfold nktPool
  rw [sr2lnkt_fld_add (P := Γ.PA t) rfl (sr2lnkl_enc_lt hr _),
    sr2lnkl_enc_fld hr _ hs hg (lt_of_lt_of_le hc (Γ.ks_le g)) hq, Γ.rA_eq hc q]

/-- **Row recovery.** -/
theorem nkt_row_rec (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))) (t v a : ℕ) :
    Γ.nktRow fp t (Γ.tag t a) (Γ.nktBit fp t v a) (v / Γ.PV t) = v := by
  have hr : ∀ g c q, 0 < Γ.rV g c q := sr2lnklR_pos _ _
  refine sr2lnkl_eq hr (Γ.nkt_row_div fp t _ _ _) fun s hs g hg c _ q hq h1 => ?_
  have hc := sr2lnklR_ne_one h1
  show Γ.vf t _ s g c q = Γ.vf t v s g c q
  rw [Γ.nkt_row_fld fp hs hg hc hq]
  rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl
  · simp only [nktRowV, ↓reduceIte]
    rw [Γ.nkt_decF_bits fp hs hg hc, nktCF, sr2lnkt_mod_split (Γ.fT_lt hs hg hc v)]
  · simp only [nktRowV, one_ne_zero, ↓reduceIte]
    rw [Γ.nkt_decO_bits fp hs hg hc, nktCO, sr2lnkt_mod_split (Γ.oT_lt hs hg hc v)]

/-- **Pool recovery.** -/
theorem nkt_pool_rec (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))) (t v a : ℕ) :
    Γ.nktPool fp t (Γ.tag t a) (Γ.nktBit fp t v a) (a / Γ.PA t) = a := by
  have hr : ∀ g c q, 0 < Γ.rA g c q := sr2lnklR_pos _ _
  refine sr2lnkl_eq hr (Γ.nkt_pool_div fp t _ _ _) fun s hs g hg c hcK q hq h1 => ?_
  have hc := sr2lnklR_ne_one h1
  show Γ.af t _ s g c q = Γ.af t a s g c q
  rw [Γ.nkt_pool_fld fp hs hg hc hq]
  have hb := Γ.af_lt hs hg hc hq a
  rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4) with rfl | rfl | rfl | rfl | rfl
  · simp only [nktPoolV, zero_le, ↓reduceIte]
    rw [Γ.nkt_af_tag hs hg hcK (by norm_num)]; exact Nat.mod_eq_of_lt hb
  · simp only [nktPoolV, le_refl, ↓reduceIte]
    rw [Γ.nkt_af_tag hs hg hcK le_rfl]; exact Nat.mod_eq_of_lt hb
  · simp only [nktPoolV, show ¬ (2 ≤ 1) by omega, ↓reduceIte]
    rw [Γ.nkt_decF_bits fp hs hg hc, nktCF, sr2lnkt_div_split (Γ.fT_lt hs hg hc v)]
    exact Nat.mod_eq_of_lt hb
  · simp only [nktPoolV, show ¬ (3 ≤ 1) by omega, show (3 : ℕ) ≠ 2 by omega, ↓reduceIte]
    rw [Γ.nkt_decO_bits fp hs hg hc, nktCO, sr2lnkt_div_split (Γ.oT_lt hs hg hc v)]
    exact Nat.mod_eq_of_lt hb
  · simp only [nktPoolV, show ¬ (4 ≤ 1) by omega, show (4 : ℕ) ≠ 2 by omega,
      show (4 : ℕ) ≠ 3 by omega, ↓reduceIte]
    rw [Γ.nkt_rd_bits fp hs hg hc (by norm_num) v a]
    simp only [nktWord, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]
    exact Nat.mod_eq_of_lt hb

/-! ## 4. Locality and reconstruction -/

theorem nkt_decF_tb (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))) (lam : ℕ)
    (f : ℕ → Bool) (s g c : ℕ) {i : ℕ} (hi : i < Γ.fT g + Γ.fS g) :
    (Γ.nktDecF fp lam f s g c).testBit i = f (Γ.nktPos s g c 0 (fp s g c lam ⟨i, hi⟩).val) := by
  unfold nktDecF nktRd
  rw [sr2lnkb_pw_testBit _ _ _ hi, Equiv.symm_symm, sr2lvg_enc_testBit]
  simp [nktWd, (fp s g c lam ⟨i, hi⟩).isLt]

theorem nkt_decO_tb (t lam : ℕ) (f : ℕ → Bool) (s g c : ℕ) {i : ℕ}
    (hi : i < Γ.oT g + Γ.oS g) :
    (Γ.nktDecO t lam f s g c).testBit i =
      f (Γ.nktPos s g c 1 (Γ.nktPO t lam s g c ⟨i, hi⟩).val) := by
  unfold nktDecO nktRd
  rw [sr2lnkb_pw_testBit _ _ _ hi, Equiv.symm_symm, sr2lvg_enc_testBit]
  simp [nktWd, (Γ.nktPO t lam s g c ⟨i, hi⟩).isLt]

/-- **Locality**: the decoded row depends only on the bits at the targets of `lam`. -/
theorem nkt_row_local (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))) (t lam : ℕ)
    {f f' : ℕ → Bool} (h : ∀ p ∈ Γ.nktTgt fp t lam, f p = f' p) (vov : ℕ) :
    Γ.nktRow fp t lam f vov = Γ.nktRow fp t lam f' vov := by
  unfold nktRow
  congr 1
  refine sr2lnkl_enc_congr fun s hs g hg c _ q _ h1 => ?_
  have hc := sr2lnklR_ne_one h1
  unfold nktRowV
  split_ifs
  · apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    by_cases hi : i < Γ.fT g
    · have hi' : i < Γ.fT g + Γ.fS g := by omega
      simp only [hi, decide_true, Bool.true_and]
      rw [Γ.nkt_decF_tb fp lam f s g c hi', Γ.nkt_decF_tb fp lam f' s g c hi']
      exact h _ (Γ.nkt_pos_mem_tgtF fp hs hg hc lam ⟨i, hi'⟩ hi)
    · simp [hi]
  · apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    by_cases hi : i < Γ.oT g
    · have hi' : i < Γ.oT g + Γ.oS g := by omega
      simp only [hi, decide_true, Bool.true_and]
      rw [Γ.nkt_decO_tb t lam f s g c hi', Γ.nkt_decO_tb t lam f' s g c hi']
      exact h _ (Γ.nkt_pos_mem_tgtO fp hs hg hc lam ⟨i, hi'⟩ hi)
    · simp [hi]

theorem sr2lnkt_mod_add_div {x n m : ℕ} (hx : x < 2 ^ (n + m)) :
    x % 2 ^ n + 2 ^ n * (x / 2 ^ n % 2 ^ m) = x := by
  have h : x / 2 ^ n < 2 ^ m := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.add_comm]; exact hx
  rw [Nat.mod_eq_of_lt h, Nat.mod_add_div]

/-- The tag of a decoded pool is the tag of `lam`. -/
theorem nkt_pool_tag (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))) (t lam : ℕ)
    (f : ℕ → Bool) (aov : ℕ) : Γ.tag t (Γ.nktPool fp t lam f aov) = Γ.tag t lam := by
  unfold tag
  refine sr2lnkl_enc_congr fun s hs g hg c _ q hq h1 => ?_
  have hc := sr2lnklR_ne_one h1
  split_ifs with hq1
  · rw [Γ.nkt_pool_fld fp hs hg hc hq]
    simp only [nktPoolV, hq1, ↓reduceIte]
    exact Nat.mod_eq_of_lt (Γ.af_lt hs hg hc hq lam)
  · rfl

/-- **Reconstruction**: the point decoded from a donor's bits at tag word `lam` has tag `lam`
and the donor's physical words. -/
theorem nkt_rec_same (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))) (t v₁ a₁ lam : ℕ)
    (hlam : Γ.tag t lam = lam) :
    Γ.tag t (Γ.nktPool fp t lam (Γ.nktBit fp t v₁ a₁) (a₁ / Γ.PA t)) = lam ∧
      Γ.nktSame fp t v₁ a₁ (Γ.nktRow fp t lam (Γ.nktBit fp t v₁ a₁) (v₁ / Γ.PV t))
        (Γ.nktPool fp t lam (Γ.nktBit fp t v₁ a₁) (a₁ / Γ.PA t)) := by
  set f := Γ.nktBit fp t v₁ a₁
  set v := Γ.nktRow fp t lam f (v₁ / Γ.PV t)
  set a := Γ.nktPool fp t lam f (a₁ / Γ.PA t)
  have htag : Γ.tag t a = lam := (Γ.nkt_pool_tag fp t lam f _).trans hlam
  refine ⟨htag, (Γ.nkt_row_div fp t lam f _).symm, (Γ.nkt_pool_div fp t lam f _).symm,
    fun s hs g hg c hc => ⟨?_, ?_, ?_⟩⟩
  · have hcf : Γ.nktCF t v a s g c = Γ.nktDecF fp lam f s g c := by
      unfold nktCF
      rw [Γ.nkt_row_fld fp hs hg hc (by norm_num), Γ.nkt_pool_fld fp hs hg hc (by norm_num)]
      simp only [nktRowV, nktPoolV, ↓reduceIte, show ¬ (2 ≤ 1) by omega, wA,
        show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega]
      exact sr2lnkt_mod_add_div (sr2lnkb_pw_lt _ _ _)
    unfold fixW
    rw [htag]
    show _ = sr2lnkbPw _ (fp s g c lam) (Γ.nktCF t v a s g c)
    rw [hcf, nktDecF, sr2lnkt_pw_symm' _ (by
      rw [Γ.nkt_rd_bits fp hs hg hc (by norm_num) v₁ a₁]; exact Γ.nkt_word_lt fp hs hg hc v₁ a₁),
      Γ.nkt_rd_bits fp hs hg hc (by norm_num) v₁ a₁]
    rfl
  · have hco : Γ.nktCO t v a s g c = Γ.nktDecO t lam f s g c := by
      unfold nktCO
      rw [Γ.nkt_row_fld fp hs hg hc (by norm_num), Γ.nkt_pool_fld fp hs hg hc (by norm_num)]
      simp only [nktRowV, nktPoolV, one_ne_zero, ↓reduceIte, show ¬ (3 ≤ 1) by omega, wA,
        show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega]
      exact sr2lnkt_mod_add_div (sr2lnkb_pw_lt _ _ _)
    unfold nktWO
    rw [htag, hco, nktDecO, sr2lnkt_pw_symm' _ (by
      rw [Γ.nkt_rd_bits fp hs hg hc (by norm_num) v₁ a₁]; exact Γ.nkt_word_lt fp hs hg hc v₁ a₁),
      Γ.nkt_rd_bits fp hs hg hc (by norm_num) v₁ a₁]
    rfl
  · rw [Γ.nkt_pool_fld fp hs hg hc (by norm_num)]
    simp only [nktPoolV, show ¬ (4 ≤ 1) by omega, show (4 : ℕ) ≠ 2 by omega,
      show (4 : ℕ) ≠ 3 by omega, ↓reduceIte, wA, show (4 : ℕ) ≠ 0 by omega,
      show (4 : ℕ) ≠ 1 by omega]
    rw [Γ.nkt_rd_bits fp hs hg hc (by norm_num) v₁ a₁]
    simp only [nktWord, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]
    exact (Nat.mod_eq_of_lt (Γ.us_lt hs hg hc a₁)).symm

/-! ## 5. Source positions and pool locality -/

theorem nkt_pos_mem_real {t s g c k i : ℕ} (hs : s < t) (hg : g < sr2lnklG ent) (hc : c < Γ.ks g)
    (hk : k < 3) (hi : i < Γ.nktWd g k) : Γ.nktPos s g c k i ∈ Γ.nktReal t := by
  have hcK := lt_of_lt_of_le hc (Γ.ks_le g)
  have hiW := hi.trans (Γ.nkt_wd_lt hg k)
  obtain ⟨d1, d2, d3, d4, d5⟩ := Γ.nkt_pos_dec (s := s) hg hcK hk hiW
  simp only [nktReal, mem_filter, mem_range, nktRB, decide_eq_true_eq, d1, d2, d3, d4, d5]
  exact ⟨Γ.nkt_pos_lt hs hg hcK hk hiW, ⟨hs, hg, hc⟩, hi⟩

theorem nkt_pos_nmem_tgtF (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
    {t s g c : ℕ} (hg : g < sr2lnklG ent) (hc : c < Γ.ks g) (lam : ℕ)
    (r : Fin (Γ.fT g + Γ.fS g)) (hr : Γ.fT g ≤ r.val) :
    Γ.nktPos s g c 0 (fp s g c lam r).val ∉ Γ.nktTgt fp t lam := by
  have hw := Γ.nkt_wd_lt hg 0
  simp only [nktWd, ↓reduceIte] at hw
  have hi : (fp s g c lam r).val < Γ.nktW := lt_trans (fp s g c lam r).isLt hw
  have hcK := lt_of_lt_of_le hc (Γ.ks_le g)
  obtain ⟨d1, d2, d3, d4, d5⟩ := Γ.nkt_pos_dec (s := s) hg hcK (by norm_num : 0 < 3) hi
  generalize Γ.nktPos s g c 0 (fp s g c lam r).val = p at d1 d2 d3 d4 d5 ⊢
  subst d3 d4 d5
  simp only [nktTgt, mem_filter, mem_range, nktIsT, Bool.and_eq_true, not_and]
  intro _ _
  have hI : Γ.nktI p < Γ.fT (Γ.nktG p) + Γ.fS (Γ.nktG p) := d1 ▸ (fp _ _ _ lam r).isLt
  rw [if_pos d2, dif_pos hI, decide_eq_true_eq]
  have e : (⟨Γ.nktI p, hI⟩ : Fin _) = fp _ _ _ lam r := Fin.ext d1
  rw [e, Equiv.symm_apply_apply]
  omega

theorem nkt_pos_nmem_tgtO (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
    {t s g c : ℕ} (hg : g < sr2lnklG ent) (hc : c < Γ.ks g) (lam : ℕ)
    (r : Fin (Γ.oT g + Γ.oS g)) (hr : Γ.oT g ≤ r.val) :
    Γ.nktPos s g c 1 (Γ.nktPO t lam s g c r).val ∉ Γ.nktTgt fp t lam := by
  have hw := Γ.nkt_wd_lt hg 1
  simp only [nktWd, one_ne_zero, ↓reduceIte] at hw
  have hi : (Γ.nktPO t lam s g c r).val < Γ.nktW := lt_trans (Γ.nktPO t lam s g c r).isLt hw
  have hcK := lt_of_lt_of_le hc (Γ.ks_le g)
  obtain ⟨d1, d2, d3, d4, d5⟩ := Γ.nkt_pos_dec (s := s) hg hcK (by norm_num : 1 < 3) hi
  generalize Γ.nktPos s g c 1 (Γ.nktPO t lam s g c r).val = p at d1 d2 d3 d4 d5 ⊢
  subst d3 d4 d5
  simp only [nktTgt, mem_filter, mem_range, nktIsT, Bool.and_eq_true, not_and]
  intro _ _
  have hI : Γ.nktI p < Γ.oT (Γ.nktG p) + Γ.oS (Γ.nktG p) := d1 ▸ (Γ.nktPO t lam _ _ _ r).isLt
  rw [if_neg (by omega), if_pos d2, dif_pos hI, decide_eq_true_eq]
  have e : (⟨Γ.nktI p, hI⟩ : Fin _) = Γ.nktPO t lam _ _ _ r := Fin.ext d1
  rw [e, Equiv.symm_apply_apply]
  omega

theorem nkt_pos_nmem_tgtU (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
    {t s g c i : ℕ} (hg : g < sr2lnklG ent) (hc : c < Γ.Kc) (hi : i < Γ.nktW) (lam : ℕ) :
    Γ.nktPos s g c 2 i ∉ Γ.nktTgt fp t lam := by
  obtain ⟨-, d2, -, -, -⟩ := Γ.nkt_pos_dec (s := s) hg hc (by norm_num : 2 < 3) hi
  simp [nktTgt, nktIsT, d2]

/-- **Pool locality**: the decoded pool depends only on the bits at the real non-target
(source) positions of `lam`. -/
theorem nkt_pool_local (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))) (t lam : ℕ)
    {f f' : ℕ → Bool} (h : ∀ p ∈ Γ.nktReal t \ Γ.nktTgt fp t lam, f p = f' p) (aov : ℕ) :
    Γ.nktPool fp t lam f aov = Γ.nktPool fp t lam f' aov := by
  unfold nktPool
  congr 1
  refine sr2lnkl_enc_congr fun s hs g hg c hcK q _ h1 => ?_
  have hc := sr2lnklR_ne_one h1
  unfold nktPoolV
  split_ifs
  · rfl
  · apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
    by_cases hi : i + Γ.fT g < Γ.fT g + Γ.fS g
    · rw [Γ.nkt_decF_tb fp lam f s g c hi, Γ.nkt_decF_tb fp lam f' s g c hi]
      refine h _ (mem_sdiff.2 ⟨Γ.nkt_pos_mem_real hs hg hc (by norm_num) ?_,
        Γ.nkt_pos_nmem_tgtF fp hg hc lam ⟨_, hi⟩ (by simp)⟩)
      simp only [nktWd, ↓reduceIte]; exact (fp s g c lam _).isLt
    · have b : ∀ x, x < 2 ^ (Γ.fT g + Γ.fS g) → x.testBit (i + Γ.fT g) = false := fun x hx =>
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right two_pos (by omega)))
      rw [b _ (by unfold nktDecF; exact sr2lnkb_pw_lt _ _ _),
        b _ (by unfold nktDecF; exact sr2lnkb_pw_lt _ _ _)]
  · apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
    by_cases hi : i + Γ.oT g < Γ.oT g + Γ.oS g
    · rw [Γ.nkt_decO_tb t lam f s g c hi, Γ.nkt_decO_tb t lam f' s g c hi]
      refine h _ (mem_sdiff.2 ⟨Γ.nkt_pos_mem_real hs hg hc (by norm_num) ?_,
        Γ.nkt_pos_nmem_tgtO fp hg hc lam ⟨_, hi⟩ (by simp)⟩)
      simp only [nktWd, one_ne_zero, ↓reduceIte]; exact (Γ.nktPO t lam s g c _).isLt
    · have b : ∀ x, x < 2 ^ (Γ.oT g + Γ.oS g) → x.testBit (i + Γ.oT g) = false := fun x hx =>
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right two_pos (by omega)))
      rw [b _ (by unfold nktDecO; exact sr2lnkb_pw_lt _ _ _),
        b _ (by unfold nktDecO; exact sr2lnkb_pw_lt _ _ _)]
  · unfold nktRd
    refine sr2lnkt_enc_congr fun i hi => h _ (mem_sdiff.2 ⟨Γ.nkt_pos_mem_real hs hg hc
      (by norm_num) hi, Γ.nkt_pos_nmem_tgtU fp hg hcK (hi.trans (Γ.nkt_wd_lt hg 2)) lam⟩)

end Sr2lnklGeo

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
# Shared-rows 2.8532298: the generic rectangle tuple builder (`ModSr2LayVisKindTup`)

**Input.** A frame `F` with its edges (`sr2lcEdges`), and a *labelling* `Sr2lvtLab`: `nT` tuples
with populations, crossing counts and child sizes `cR τ, cJ τ`; for every edge `x` its tuple
`etup x`, child row `erow x` and child name `ename x`; per tuple the receiving row `vOf τ ρ` of a
child row and the donor name `jOf τ j'` of a child name (row-independent). `Sr2lvtLabOK` says
the labels are in range and the decoders are right on every edge. Several edges may share a label
(merged donors; the receiving pool may depend on the donor).

**The tuple `τ`** (`sr2lvtTup`): child reads `cI = numI` with `i' = i`; the reads of child row
`ρ` are those of the receiving row `vOf τ ρ`; `T'(i, j') = T(i, jOf τ j')`; the donor records of
`(ρ, j')` are `l − ξ_D + ξ_P` over the edges labelled `(τ, ρ, j')`; read preimages are read
positions (pool-free), donor preimages `(v', j, l, a)` with the receiving pool `a`.

**Proved** for every phase assignment `ξ`:
* `sr2lvt_master`: the preimage triples of the tuple biject with the candidate triples
  (edge, read of the receiving row, donor key);
* `sr2lvt_fCnt`, `sr2lvt_fSum`: exactness against `sr2lcFor` (`exact_cnt`, `exact_sum`);
* `sr2lvt_redI`: `redI = sr2lcInc` (hence `inc`);
* `sr2lvt_pre_ne`, `sr2lvt_epre_lt`, `sr2lvt_shape`, `sr2lvt_len`, and the per-tuple data.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- **A rectangle labelling** of the edges of a frame. -/
structure Sr2lvtLab (numR numJ nP : ℕ) where
  nT : ℕ
  pop : ℕ → ℕ
  sig : ℕ → List ℕ
  cR : ℕ → ℕ
  cJ : ℕ → ℕ
  etup : Sr2lcEdge numR numJ nP → ℕ
  erow : Sr2lcEdge numR numJ nP → ℕ
  ename : Sr2lcEdge numR numJ nP → ℕ
  vOf : ℕ → ℕ → Fin numR
  jOf : ℕ → ℕ → Fin numJ
  /-- Receiving pool of a donor in a tuple (single receivers: unique per tuple). -/
  rp : ℕ → Fin numR × Fin numJ → Option (Fin nP)

variable {numR numI numJ w nP : ℕ}

/-- The labels of every edge are in range and decode to its receiving row and donor name. -/
def Sr2lvtLabOK (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (F : Sr2lcFrame numR numJ nP) (lab : Sr2lvtLab numR numJ nP) : Prop :=
  ∀ x ∈ sr2lcEdges inst π F, lab.etup x < lab.nT ∧ lab.erow x < lab.cR (lab.etup x) ∧
    lab.ename x < lab.cJ (lab.etup x) ∧ lab.vOf (lab.etup x) (lab.erow x) = x.2.2.1 ∧
    lab.jOf (lab.etup x) (lab.ename x) = x.2.1

/-- Every edge's receiving pool is the tuple's receiving pool of its donor. -/
def Sr2lvtRpOK (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (F : Sr2lcFrame numR numJ nP) (lab : Sr2lvtLab numR numJ nP) : Prop :=
  ∀ x ∈ sr2lcEdges inst π F, lab.rp (lab.etup x) (x.1, x.2.1) = some x.2.2.2

/-- The phase-shifted donor key `l − ξ_D + ξ_P` of an edge. -/
def sr2lvtSh (π : Fin numJ → Fin nP) (F : Sr2lcFrame numR numJ nP) (ξ : ℕ → ZMod (2 ^ w))
    (x : Sr2lcEdge numR numJ nP) (l : ZMod (2 ^ w)) : ZMod (2 ^ w) :=
  l - ξ (F.cls (x.1, π x.2.1)).val + ξ (F.cls (x.2.2.1, x.2.2.2)).val

/-- The read positions of row `v`. -/
def sr2lvtRows (rd : Sr2lcRd numI w) (v : ℕ) : Finset ℕ := Ico (rd.eOff v) (rd.eOff (v + 1))

/-- The edges with label `(τ, ρ, j')`. -/
def sr2lvtAt (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (F : Sr2lcFrame numR numJ nP) (lab : Sr2lvtLab numR numJ nP) (τ ρ j' : ℕ) :
    Finset (Sr2lcEdge numR numJ nP) :=
  (sr2lcEdges inst π F).filter fun x => lab.etup x = τ ∧ lab.erow x = ρ ∧ lab.ename x = j'

/-- Child reads of `(ρ, i)`: the keys of the receiving row's reads at `i`. -/
def sr2lvtE (rd : Sr2lcRd numI w) (lab : Sr2lvtLab numR numJ nP) (τ ρ : ℕ) (i : Fin numI) :
    Finset (ZMod (2 ^ w)) :=
  ((sr2lvtRows rd (lab.vOf τ ρ).val).filter fun p => rd.eI p = i).image rd.eD

/-- Child donor records of `(ρ, j')`: shifted keys of the labelled edges. -/
def sr2lvtL (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (F : Sr2lcFrame numR numJ nP) (ξ : ℕ → ZMod (2 ^ w)) (lab : Sr2lvtLab numR numJ nP)
    (τ ρ j' : ℕ) : Finset (ZMod (2 ^ w)) :=
  (sr2lvtAt inst π F lab τ ρ j').biUnion fun x => (inst.L x.1 x.2.1).image (sr2lvtSh π F ξ x)

/-- Read preimages of a child read: read positions of the receiving row. -/
def sr2lvtEPre (rd : Sr2lcRd numI w) (lab : Sr2lvtLab numR numJ nP) (τ ρ : ℕ) (i : Fin numI)
    (e : ZMod (2 ^ w)) : Finset ℕ :=
  (sr2lvtRows rd (lab.vOf τ ρ).val).filter fun p => rd.eI p = i ∧ rd.eD p = e

/-- Donor preimages of a child donor record: `(v', j, l, a)` over the labelled edges. -/
def sr2lvtLPre (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (F : Sr2lcFrame numR numJ nP) (ξ : ℕ → ZMod (2 ^ w)) (lab : Sr2lvtLab numR numJ nP)
    (τ ρ j' : ℕ) (l' : ZMod (2 ^ w)) : Finset (Fin numR × Fin numJ × ZMod (2 ^ w) × Fin nP) :=
  univ.filter fun q => (q.1, q.2.1, lab.vOf τ ρ, q.2.2.2) ∈ sr2lvtAt inst π F lab τ ρ j' ∧
    q.2.2.1 ∈ inst.L q.1 q.2.1 ∧ sr2lvtSh π F ξ (q.1, q.2.1, lab.vOf τ ρ, q.2.2.2) q.2.2.1 = l'

/-- The read cap of a read layout: the largest number of read positions of a row. -/
def sr2lvtCapA (rd : Sr2lcRd numI w) (numR : ℕ) : ℕ :=
  (univ : Finset (Fin numR)).sup fun v => rd.eOff (v.val + 1) - rd.eOff v.val

theorem sr2lvt_sumE_le (rd : Sr2lcRd numI w) (lab : Sr2lvtLab numR numJ nP) (τ ρ : ℕ) :
    ∑ i : Fin numI, (sr2lvtE rd lab τ ρ i).card ≤ sr2lvtCapA rd numR := by
  set v := lab.vOf τ ρ
  calc ∑ i : Fin numI, (sr2lvtE rd lab τ ρ i).card
      ≤ ∑ i : Fin numI, ((sr2lvtRows rd v.val).filter fun p => rd.eI p = i).card :=
        sum_le_sum fun i _ => card_image_le
    _ = (sr2lvtRows rd v.val).card :=
        (card_eq_sum_card_fiberwise (f := rd.eI) (t := univ) (fun _ _ => mem_univ _)).symm
    _ = rd.eOff (v.val + 1) - rd.eOff v.val := by simp [sr2lvtRows]
    _ ≤ sr2lvtCapA rd numR :=
        le_sup (f := fun v : Fin numR => rd.eOff (v.val + 1) - rd.eOff v.val) (mem_univ v)

/-- The child instance of tuple `τ`. -/
def sr2lvtInst (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (F : Sr2lcFrame numR numJ nP) (rd : Sr2lcRd numI w) (ξ : ℕ → ZMod (2 ^ w))
    (lab : Sr2lvtLab numR numJ nP) (τ : ℕ) : SrListInst (lab.cR τ) numI (lab.cJ τ) w where
  T i j' := inst.T i (lab.jOf τ j'.val)
  E ρ i := sr2lvtE rd lab τ ρ.val i
  L ρ j' := sr2lvtL inst π F ξ lab τ ρ.val j'.val
  capA := sr2lvtCapA rd numR
  capB := (univ : Finset (Fin (lab.cR τ))).sup fun ρ =>
    ∑ j' : Fin (lab.cJ τ), (sr2lvtL inst π F ξ lab τ ρ.val j'.val).card
  hcapA ρ := sr2lvt_sumE_le rd lab τ ρ.val
  hcapB ρ := le_sup (f := fun ρ : Fin (lab.cR τ) =>
    ∑ j' : Fin (lab.cJ τ), (sr2lvtL inst π F ξ lab τ ρ.val j'.val).card) (mem_univ ρ)

/-- **The tuple `τ`** of a labelled frame at phases `ξ`. -/
def sr2lvtTup (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (F : Sr2lcFrame numR numJ nP) (rd : Sr2lcRd numI w) (ξ : ℕ → ZMod (2 ^ w))
    (lab : Sr2lvtLab numR numJ nP) (τ : ℕ) : Sr2Tup numR numJ w nP where
  pop := lab.pop τ
  sig := lab.sig τ
  cR := lab.cR τ
  cI := numI
  cJ := lab.cJ τ
  ti := sr2lvtInst inst π F rd ξ lab τ
  ePre ρ i e := (sr2lvtEPre rd lab τ ρ.val i e).image fun p => (p, 0)
  lPre ρ j' l := (sr2lvtLPre inst π F ξ lab τ ρ.val j'.val l).image fun q => (q.1, q.2.1, q.2.2.1)
  nLab := 1
  rpool D g := if g = 0 then lab.rp τ D else none
  rpool_lab D g hg := by rw [if_neg (by omega)]

/-- **The tuple system** of a labelled frame at phases `ξ`: tuple `τ` at index `τ`. -/
def sr2lvtTups (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (F : Sr2lcFrame numR numJ nP) (rd : Sr2lcRd numI w) (ξ : ℕ → ZMod (2 ^ w))
    (lab : Sr2lvtLab numR numJ nP) : List (Sr2Tup numR numJ w nP) :=
  (List.range lab.nT).map (sr2lvtTup inst π F rd ξ lab)

@[simp] theorem sr2lvt_len (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (F : Sr2lcFrame numR numJ nP) (rd : Sr2lcRd numI w) (ξ : ℕ → ZMod (2 ^ w))
    (lab : Sr2lvtLab numR numJ nP) : (sr2lvtTups inst π F rd ξ lab).length = lab.nT := by
  simp [sr2lvtTups]

theorem sr2lvt_get (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (F : Sr2lcFrame numR numJ nP) (rd : Sr2lcRd numI w) (ξ : ℕ → ZMod (2 ^ w))
    (lab : Sr2lvtLab numR numJ nP) (τ : ℕ) (h : τ < (sr2lvtTups inst π F rd ξ lab).length) :
    (sr2lvtTups inst π F rd ξ lab)[τ] = sr2lvtTup inst π F rd ξ lab τ := by
  simp [sr2lvtTups]

theorem sr2lvt_mem (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (F : Sr2lcFrame numR numJ nP) (rd : Sr2lcRd numI w) (ξ : ℕ → ZMod (2 ^ w))
    (lab : Sr2lvtLab numR numJ nP) {c : Sr2Tup numR numJ w nP}
    (hc : c ∈ sr2lvtTups inst π F rd ξ lab) :
    ∃ τ < lab.nT, c = sr2lvtTup inst π F rd ξ lab τ := by
  simp only [sr2lvtTups, List.mem_map, List.mem_range] at hc
  obtain ⟨τ, hτ, rfl⟩ := hc
  exact ⟨τ, hτ, rfl⟩

/-! ## The master bijection -/

/-- **Master identity.** For any weight `h` of a child read key, child donor key, read position
and donor preimage, the sum over the tuple's preimage triples equals the sum over its candidate
triples (edge, read of the receiving row, donor key). -/
theorem sr2lvt_master {M : Type*} [AddCommMonoid M] (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (F : Sr2lcFrame numR numJ nP) (rd : Sr2lcRd numI w)
    (ξ : ℕ → ZMod (2 ^ w)) (lab : Sr2lvtLab numR numJ nP) (hlab : Sr2lvtLabOK inst π F lab)
    (τ : ℕ)
    (h : Fin numI → ZMod (2 ^ w) → ZMod (2 ^ w) → ℕ →
      Fin numR × Fin numJ × ZMod (2 ^ w) × Fin nP → M) :
    ∑ s : SrSol (lab.cR τ) numI (lab.cJ τ) w,
        ∑ p ∈ sr2lvtEPre rd lab τ s.v.val s.i s.d,
          ∑ q ∈ sr2lvtLPre inst π F ξ lab τ s.v.val s.j.val s.l, h s.i s.d s.l p q =
      ∑ x ∈ (sr2lcEdges inst π F).filter (fun x => lab.etup x = τ),
        ∑ p ∈ sr2lvtRows rd x.2.2.1.val, ∑ l ∈ inst.L x.1 x.2.1,
          h (rd.eI p) (rd.eD p) (sr2lvtSh π F ξ x l) p (x.1, x.2.1, l, x.2.2.2) := by
  simp_rw [← sum_product']
  rw [sum_sigma', sum_sigma']
  refine sum_bij'
    (fun a _ => ⟨(a.2.2.1, a.2.2.2.1, lab.vOf τ a.1.v.val, a.2.2.2.2.2), (a.2.1, a.2.2.2.2.1)⟩)
    (fun b hb => ⟨⟨⟨lab.erow b.1, ?_⟩, rd.eI b.2.1, rd.eD b.2.1, ⟨lab.ename b.1, ?_⟩,
      sr2lvtSh π F ξ b.1 b.2.2⟩, (b.2.1, (b.1.1, b.1.2.1, b.2.2, b.1.2.2.2))⟩)
    ?_ ?_ ?_ ?_ ?_
  · simp only [mem_sigma, mem_filter] at hb
    have := hlab b.1 hb.1.1; rw [hb.1.2] at this; exact this.2.1
  · simp only [mem_sigma, mem_filter] at hb
    have := hlab b.1 hb.1.1; rw [hb.1.2] at this; exact this.2.2.1
  · rintro ⟨s, p, q⟩ ha
    simp only [mem_sigma, mem_univ, true_and, mem_product, sr2lvtEPre, sr2lvtLPre, mem_filter,
      sr2lvtAt] at ha
    simp only [mem_sigma, mem_filter, mem_product]
    exact ⟨⟨ha.2.1.1, ha.2.1.2.1⟩, ha.1.1, ha.2.2.1⟩
  · rintro ⟨x, p, l⟩ hb
    simp only [mem_sigma, mem_filter, mem_product] at hb
    obtain ⟨hτ, hr, hn, hv, hj⟩ := hlab x hb.1.1
    rw [hb.1.2] at hr hn hv hj
    simp only [mem_sigma, mem_univ, true_and, mem_product, sr2lvtEPre, sr2lvtLPre, mem_filter,
      sr2lvtAt, sr2lvtRows]
    simp only [hv, and_true]
    exact ⟨hb.2.1, hb.1, hb.2.2⟩
  · rintro ⟨s, p, q⟩ ha
    simp only [mem_sigma, mem_univ, true_and, mem_product, sr2lvtEPre, sr2lvtLPre, mem_filter,
      sr2lvtAt] at ha
    obtain ⟨⟨_, hi, hd⟩, ⟨_, _, hr, hn⟩, _, hl⟩ := ha
    simp only [hr, hn, hi, hd, hl]
  · rintro ⟨x, p, l⟩ hb
    simp only [mem_sigma, mem_filter, mem_product] at hb
    obtain ⟨hτ, hr, hn, hv, hj⟩ := hlab x hb.1.1
    rw [hb.1.2] at hv
    simp only [hv]
  · rintro ⟨s, p, q⟩ ha
    simp only [mem_sigma, mem_univ, true_and, mem_product, sr2lvtEPre, sr2lvtLPre, mem_filter,
      sr2lvtAt] at ha
    obtain ⟨⟨_, hi, hd⟩, _, _, hl⟩ := ha
    simp only [hi, hd, hl]

/-! ## Exactness against the foreign run-sum -/

/-- Read ranges of distinct rows are disjoint (monotone offsets). -/
theorem sr2lvt_rows_eq {rd : Sr2lcRd numI w}
    (hmono : ∀ v < numR, rd.eOff v ≤ rd.eOff (v + 1)) {u v : Fin numR} {p : ℕ}
    (hu : p ∈ sr2lvtRows rd u.val) (hv : p ∈ sr2lvtRows rd v.val) : u = v := by
  have mono : ∀ a b, a ≤ b → b ≤ numR → rd.eOff a ≤ rd.eOff b := by
    intro a b hab hb
    induction b with
    | zero => rw [Nat.le_zero.mp hab]
    | succ b ih =>
      rcases Nat.lt_or_ge a (b + 1) with h | h
      · exact le_trans (ih (by omega) (by omega)) (hmono b (by omega))
      · rw [show a = b + 1 by omega]
  simp only [sr2lvtRows, mem_Ico] at hu hv
  apply Fin.ext
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := mono (u.val + 1) v.val h (by omega); omega
  · have := mono (v.val + 1) u.val h (by omega); omega

/-- One child solution's contribution, as a sum over its preimage pairs. -/
theorem sr2lvt_sol_term (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (F : Sr2lcFrame numR numJ nP) (rd : Sr2lcRd numI w) (ξ : ℕ → ZMod (2 ^ w))
    (lab : Sr2lvtLab numR numJ nP) (hlab : Sr2lvtLabOK inst π F lab) (τ : ℕ)
    (g : Fin numR × Fin numJ × ZMod (2 ^ w) × Fin nP → ℕ) (p : ℕ) (a : Fin nP)
    (s : SrSol (lab.cR τ) numI (lab.cJ τ) w) :
    (if s ∈ srListSols (sr2lvtInst inst π F rd ξ lab τ) then
        (if p ∈ sr2lvtEPre rd lab τ s.v.val s.i s.d then
          ∑ q ∈ (sr2lvtLPre inst π F ξ lab τ s.v.val s.j.val s.l).filter (fun q => q.2.2.2 = a),
            g q else 0) else 0) =
      ∑ p' ∈ sr2lvtEPre rd lab τ s.v.val s.i s.d,
        ∑ q ∈ sr2lvtLPre inst π F ξ lab τ s.v.val s.j.val s.l,
          (if p' = p ∧ q.2.2.2 = a ∧ s.d + s.l = inst.T s.i q.2.1 then g q else 0) := by
  -- names of the donor preimages
  have hname : ∀ q ∈ sr2lvtLPre inst π F ξ lab τ s.v.val s.j.val s.l,
      lab.jOf τ s.j.val = q.2.1 ∧ s.l ∈ (sr2lvtInst inst π F rd ξ lab τ).L s.v s.j := by
    intro q hq
    simp only [sr2lvtLPre, sr2lvtAt, mem_filter, mem_univ, true_and] at hq
    obtain ⟨⟨hx, hτ, hr, hn⟩, hl, hs⟩ := hq
    obtain ⟨_, _, _, _, hj⟩ := hlab _ hx
    rw [hτ, hn] at hj
    refine ⟨hj, ?_⟩
    simp only [sr2lvtInst, sr2lvtL, mem_biUnion, mem_image]
    exact ⟨_, by simp only [sr2lvtAt, mem_filter]; exact ⟨hx, hτ, hr, hn⟩, q.2.2.1, hl, hs⟩
  by_cases hp : p ∈ sr2lvtEPre rd lab τ s.v.val s.i s.d
  · have hd : s.d ∈ (sr2lvtInst inst π F rd ξ lab τ).E s.v s.i := by
      simp only [sr2lvtEPre, mem_filter] at hp
      simp only [sr2lvtInst, sr2lvtE, mem_image, mem_filter]
      exact ⟨p, ⟨hp.1, hp.2.1⟩, hp.2.2⟩
    rw [sum_eq_single_of_mem p hp (fun p' _ hne => sum_eq_zero fun q _ => by simp [hne])]
    simp only [hp, ite_true, true_and]
    rw [sum_filter]
    by_cases hL : (sr2lvtLPre inst π F ξ lab τ s.v.val s.j.val s.l).Nonempty
    · obtain ⟨q₀, hq₀⟩ := hL
      have hsol : s ∈ srListSols (sr2lvtInst inst π F rd ξ lab τ) ↔
          s.d + s.l = inst.T s.i q₀.2.1 := by
        rw [mem_srListSols]
        simp only [sr2lvtInst] at hd ⊢
        rw [(hname q₀ hq₀).1]
        exact ⟨fun h => h.2.2, fun h => ⟨hd, (hname q₀ hq₀).2, h⟩⟩
      have hcongr : ∀ q ∈ sr2lvtLPre inst π F ξ lab τ s.v.val s.j.val s.l,
          (if q.2.2.2 = a ∧ s.d + s.l = inst.T s.i q.2.1 then g q else 0) =
            (if q.2.2.2 = a ∧ s.d + s.l = inst.T s.i q₀.2.1 then g q else 0) := by
        intro q hq
        rw [← (hname q hq).1, ← (hname q₀ hq₀).1]
      rw [sum_congr rfl hcongr]
      by_cases he : s.d + s.l = inst.T s.i q₀.2.1
      · simp only [hsol.mpr he, ite_true, he, and_true]
      · rw [ite_cond_eq_false _ _ (eq_false (fun h => he (hsol.mp h)))]
        exact (sum_eq_zero fun q _ => by simp [he]).symm
    · rw [not_nonempty_iff_eq_empty] at hL
      simp [hL]
  · rw [sum_eq_zero fun p' hp' => sum_eq_zero fun q _ => by
      have : p' ≠ p := fun h => hp (h ▸ hp')
      simp [this]]
    simp [hp]

/-- **Weighted exactness**: summed over the system, the contributions at read `p` (of row `v`)
and pool `a` are the foreign records `sr2lcFor`, for any weight of the donor preimage. -/
theorem sr2lvt_weighted (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (F : Sr2lcFrame numR numJ nP) (rd : Sr2lcRd numI w) (ξ : ℕ → ZMod (2 ^ w))
    (lab : Sr2lvtLab numR numJ nP) (hlab : Sr2lvtLabOK inst π F lab)
    (hmono : ∀ v < numR, rd.eOff v ≤ rd.eOff (v + 1))
    (g : Fin numR × Fin numJ × ZMod (2 ^ w) → ℕ) (v : Fin numR) (p : ℕ)
    (hp : p ∈ sr2lvtRows rd v.val) (a : Fin nP) :
    ∑ τ ∈ range lab.nT, ∑ s ∈ srListSols (sr2lvtInst inst π F rd ξ lab τ),
        (if p ∈ sr2lvtEPre rd lab τ s.v.val s.i s.d then
          ∑ q ∈ (sr2lvtLPre inst π F ξ lab τ s.v.val s.j.val s.l).filter (fun q => q.2.2.2 = a),
            g (q.1, q.2.1, q.2.2.1) else 0) =
      ∑ q ∈ sr2lcFor inst π F ξ v (rd.eI p) (rd.eD p) a, g q := by
  -- each tuple: master identity
  have hτ : ∀ τ, ∑ s ∈ srListSols (sr2lvtInst inst π F rd ξ lab τ),
        (if p ∈ sr2lvtEPre rd lab τ s.v.val s.i s.d then
          ∑ q ∈ (sr2lvtLPre inst π F ξ lab τ s.v.val s.j.val s.l).filter (fun q => q.2.2.2 = a),
            g (q.1, q.2.1, q.2.2.1) else 0) =
      ∑ x ∈ (sr2lcEdges inst π F).filter (fun x => lab.etup x = τ),
        ∑ p' ∈ sr2lvtRows rd x.2.2.1.val, ∑ l ∈ inst.L x.1 x.2.1,
          (if p' = p ∧ x.2.2.2 = a ∧ rd.eD p' + sr2lvtSh π F ξ x l = inst.T (rd.eI p') x.2.1
            then g (x.1, x.2.1, l) else 0) := by
    intro τ
    rw [← univ_inter (srListSols (sr2lvtInst inst π F rd ξ lab τ)), ← sum_ite_mem]
    rw [sum_congr rfl fun s _ =>
      sr2lvt_sol_term inst π F rd ξ lab hlab τ (fun q => g (q.1, q.2.1, q.2.2.1)) p a s]
    exact sr2lvt_master inst π F rd ξ lab hlab τ (fun i d l' p' q =>
        if p' = p ∧ q.2.2.2 = a ∧ d + l' = inst.T i q.2.1 then g (q.1, q.2.1, q.2.2.1) else 0)
  simp_rw [hτ]
  rw [sum_fiberwise_of_maps_to (g := lab.etup) (t := range lab.nT)
    (fun x hx => mem_range.mpr (hlab x hx).1)]
  -- only edges into `(v, a)` contribute
  have hx : ∀ x ∈ sr2lcEdges inst π F,
      ∑ p' ∈ sr2lvtRows rd x.2.2.1.val, ∑ l ∈ inst.L x.1 x.2.1,
          (if p' = p ∧ x.2.2.2 = a ∧ rd.eD p' + sr2lvtSh π F ξ x l = inst.T (rd.eI p') x.2.1
            then g (x.1, x.2.1, l) else 0) =
        if x.2.2.1 = v ∧ x.2.2.2 = a then
          ∑ l ∈ (inst.L x.1 x.2.1).filter
            (fun l => rd.eD p + sr2lvtSh π F ξ x l = inst.T (rd.eI p) x.2.1), g (x.1, x.2.1, l)
        else 0 := by
    intro x _
    by_cases hxv : p ∈ sr2lvtRows rd x.2.2.1.val
    · have hv : x.2.2.1 = v := sr2lvt_rows_eq hmono hxv hp
      rw [sum_eq_single_of_mem p hxv (fun p' _ hne => sum_eq_zero fun l _ => by simp [hne])]
      by_cases ha : x.2.2.2 = a
      · simp only [hv, ha, true_and, ite_true, sum_filter]
      · simp [ha]
    · have hv : x.2.2.1 ≠ v := fun h => hxv (h ▸ hp)
      rw [sum_eq_zero fun p' hp' => sum_eq_zero fun l _ => by
        have : p' ≠ p := fun h => hxv (h ▸ hp')
        simp [this]]
      simp [hv]
  rw [sum_congr rfl hx, ← sum_filter, sum_sigma']
  refine sum_nbij' (fun b => (b.1.1, b.1.2.1, b.2)) (fun q => ⟨(q.1, q.2.1, v, a), q.2.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨x, l⟩ hb
    simp only [mem_sigma, mem_filter] at hb
    obtain ⟨⟨hx, hv, ha⟩, hl, he⟩ := hb
    simp only [sr2lcFor, mem_filter, mem_univ, true_and]
    rw [← hv, ← ha]
    exact ⟨hx, hl, he⟩
  · rintro q hq
    simp only [sr2lcFor, mem_filter, mem_univ, true_and] at hq
    simp only [mem_sigma, mem_filter]
    exact ⟨⟨hq.1, trivial, trivial⟩, hq.2.1, hq.2.2⟩
  · rintro ⟨x, l⟩ hb
    simp only [mem_sigma, mem_filter] at hb
    obtain ⟨⟨_, hv, ha⟩, _⟩ := hb
    rw [← hv, ← ha]
  · rintro q _; rfl
  · rintro ⟨x, l⟩ _; rfl

/-! ## Labelled preimages (single receivers: label `0`) -/

theorem sr2lvt_lpre_pool (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (F : Sr2lcFrame numR numJ nP) (ξ : ℕ → ZMod (2 ^ w)) (lab : Sr2lvtLab numR numJ nP)
    (hrp : Sr2lvtRpOK inst π F lab) {τ ρ j' : ℕ} {l' : ZMod (2 ^ w)}
    {q : Fin numR × Fin numJ × ZMod (2 ^ w) × Fin nP}
    (hq : q ∈ sr2lvtLPre inst π F ξ lab τ ρ j' l') : lab.rp τ (q.1, q.2.1) = some q.2.2.2 := by
  simp only [sr2lvtLPre, sr2lvtAt, mem_filter, mem_univ, true_and] at hq
  obtain ⟨⟨hx, hτ, -, -⟩, -, -⟩ := hq
  have := hrp _ hx
  rwa [hτ] at this

theorem sr2lvt_lpre_inj (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (F : Sr2lcFrame numR numJ nP) (ξ : ℕ → ZMod (2 ^ w)) (lab : Sr2lvtLab numR numJ nP)
    (hrp : Sr2lvtRpOK inst π F lab) (τ ρ j' : ℕ) (l' : ZMod (2 ^ w)) :
    Set.InjOn (fun q : Fin numR × Fin numJ × ZMod (2 ^ w) × Fin nP => (q.1, q.2.1, q.2.2.1))
      (sr2lvtLPre inst π F ξ lab τ ρ j' l' : Set _) := by
  intro q hq q' hq' h
  have h1 := sr2lvt_lpre_pool inst π F ξ lab hrp (mem_coe.1 hq)
  have h2 := sr2lvt_lpre_pool inst π F ξ lab hrp (mem_coe.1 hq')
  simp only [Prod.mk.injEq] at h
  obtain ⟨e1, e2, e3⟩ := h
  rw [e1, e2, h2] at h1
  exact Prod.ext e1 (Prod.ext e2 (Prod.ext e3 (Option.some_injective _ h1).symm))

theorem sr2lvt_lpreAt (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (F : Sr2lcFrame numR numJ nP) (rd : Sr2lcRd numI w) (ξ : ℕ → ZMod (2 ^ w))
    (lab : Sr2lvtLab numR numJ nP) (hrp : Sr2lvtRpOK inst π F lab) (τ : ℕ)
    (ρ : Fin (lab.cR τ)) (j' : Fin (lab.cJ τ)) (l' : ZMod (2 ^ w)) (a : Fin nP) :
    (sr2lvtTup inst π F rd ξ lab τ).lPreAt ρ j' l' 0 a =
      ((sr2lvtLPre inst π F ξ lab τ ρ.val j'.val l').filter fun q => q.2.2.2 = a).image
        fun q => (q.1, q.2.1, q.2.2.1) := by
  unfold Sr2Tup.lPreAt
  simp only [sr2lvtTup, if_pos]
  rw [filter_image]
  congr 1
  refine filter_congr fun q hq => ?_
  rw [sr2lvt_lpre_pool inst π F ξ lab hrp hq, Option.some_inj]

theorem sr2lvt_lpreAt_card (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (F : Sr2lcFrame numR numJ nP) (rd : Sr2lcRd numI w) (ξ : ℕ → ZMod (2 ^ w))
    (lab : Sr2lvtLab numR numJ nP) (hrp : Sr2lvtRpOK inst π F lab) (τ : ℕ)
    (ρ : Fin (lab.cR τ)) (j' : Fin (lab.cJ τ)) (l' : ZMod (2 ^ w)) (a : Fin nP) :
    ((sr2lvtTup inst π F rd ξ lab τ).lPreAt ρ j' l' 0 a).card =
      ((sr2lvtLPre inst π F ξ lab τ ρ.val j'.val l').filter fun q => q.2.2.2 = a).card := by
  rw [sr2lvt_lpreAt inst π F rd ξ lab hrp]
  exact card_image_of_injOn ((sr2lvt_lpre_inj inst π F ξ lab hrp τ _ _ l').mono
    (coe_subset.2 (filter_subset _ _)))

theorem sr2lvt_lpreAt_sum (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (F : Sr2lcFrame numR numJ nP) (rd : Sr2lcRd numI w) (ξ : ℕ → ZMod (2 ^ w))
    (lab : Sr2lvtLab numR numJ nP) (hrp : Sr2lvtRpOK inst π F lab) (τ : ℕ)
    (ρ : Fin (lab.cR τ)) (j' : Fin (lab.cJ τ)) (l' : ZMod (2 ^ w)) (a : Fin nP) :
    ∑ q ∈ (sr2lvtTup inst π F rd ξ lab τ).lPreAt ρ j' l' 0 a, q.2.1.val =
      ∑ q ∈ (sr2lvtLPre inst π F ξ lab τ ρ.val j'.val l').filter (fun q => q.2.2.2 = a),
        q.2.1.val := by
  rw [sr2lvt_lpreAt inst π F rd ξ lab hrp, sum_image fun q hq q' hq' h =>
    (sr2lvt_lpre_inj inst π F ξ lab hrp τ _ _ l') (coe_subset.2 (filter_subset _ _) hq)
      (coe_subset.2 (filter_subset _ _) hq') h]

theorem sr2lvt_lpre_card (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (F : Sr2lcFrame numR numJ nP) (rd : Sr2lcRd numI w) (ξ : ℕ → ZMod (2 ^ w))
    (lab : Sr2lvtLab numR numJ nP) (hrp : Sr2lvtRpOK inst π F lab) (τ : ℕ)
    (ρ : Fin (lab.cR τ)) (j' : Fin (lab.cJ τ)) (l' : ZMod (2 ^ w)) :
    ((sr2lvtTup inst π F rd ξ lab τ).lPre ρ j' l').card =
      (sr2lvtLPre inst π F ξ lab τ ρ.val j'.val l').card :=
  card_image_of_injOn (sr2lvt_lpre_inj inst π F ξ lab hrp τ _ _ l')

theorem sr2lvt_epre_card (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (F : Sr2lcFrame numR numJ nP) (rd : Sr2lcRd numI w) (ξ : ℕ → ZMod (2 ^ w))
    (lab : Sr2lvtLab numR numJ nP) (τ : ℕ) (ρ : Fin (lab.cR τ)) (i : Fin numI)
    (e : ZMod (2 ^ w)) :
    ((sr2lvtTup inst π F rd ξ lab τ).ePre ρ i e).card = (sr2lvtEPre rd lab τ ρ.val i e).card :=
  card_image_of_injective _ fun p q h => by simpa using h

theorem sr2lvt_epre_sum {M : Type*} [AddCommMonoid M] (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (F : Sr2lcFrame numR numJ nP) (rd : Sr2lcRd numI w)
    (ξ : ℕ → ZMod (2 ^ w)) (lab : Sr2lvtLab numR numJ nP) (τ : ℕ) (ρ : Fin (lab.cR τ))
    (i : Fin numI) (e : ZMod (2 ^ w)) (p : ℕ) (f : ℕ → M) :
    ∑ x ∈ (sr2lvtTup inst π F rd ξ lab τ).ePre ρ i e, (if x.1 = p then f x.2 else 0) =
      if p ∈ sr2lvtEPre rd lab τ ρ.val i e then f 0 else 0 := by
  simp only [sr2lvtTup]
  rw [sum_image fun p₁ _ p₂ _ h => by simpa using h]
  simp

theorem sr2lvt_fCnt_tup (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (F : Sr2lcFrame numR numJ nP) (rd : Sr2lcRd numI w) (ξ : ℕ → ZMod (2 ^ w))
    (lab : Sr2lvtLab numR numJ nP) (hrp : Sr2lvtRpOK inst π F lab) (τ p : ℕ) (a : Fin nP) :
    (sr2lvtTup inst π F rd ξ lab τ).fCnt p a =
      ∑ s ∈ srListSols (sr2lvtInst inst π F rd ξ lab τ),
        (if p ∈ sr2lvtEPre rd lab τ s.v.val s.i s.d then
          ((sr2lvtLPre inst π F ξ lab τ s.v.val s.j.val s.l).filter fun q => q.2.2.2 = a).card
        else 0) := by
  unfold Sr2Tup.fCnt
  refine sum_congr rfl fun s _ => ?_
  rw [sr2lvt_epre_sum inst π F rd ξ lab τ s.v s.i s.d p
    (fun g => ((sr2lvtTup inst π F rd ξ lab τ).lPreAt s.v s.j s.l g a).card)]
  split_ifs
  · exact sr2lvt_lpreAt_card inst π F rd ξ lab hrp τ s.v s.j s.l a
  · rfl

theorem sr2lvt_fSum_tup (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (F : Sr2lcFrame numR numJ nP) (rd : Sr2lcRd numI w) (ξ : ℕ → ZMod (2 ^ w))
    (lab : Sr2lvtLab numR numJ nP) (hrp : Sr2lvtRpOK inst π F lab) (τ p : ℕ) (a : Fin nP) :
    (sr2lvtTup inst π F rd ξ lab τ).fSum p a =
      ∑ s ∈ srListSols (sr2lvtInst inst π F rd ξ lab τ),
        (if p ∈ sr2lvtEPre rd lab τ s.v.val s.i s.d then
          ∑ q ∈ (sr2lvtLPre inst π F ξ lab τ s.v.val s.j.val s.l).filter (fun q => q.2.2.2 = a),
            q.2.1.val
        else 0) := by
  unfold Sr2Tup.fSum
  refine sum_congr rfl fun s _ => ?_
  rw [sr2lvt_epre_sum inst π F rd ξ lab τ s.v s.i s.d p
    (fun g => ∑ q ∈ (sr2lvtTup inst π F rd ξ lab τ).lPreAt s.v s.j s.l g a, q.2.1.val)]
  split_ifs
  · exact sr2lvt_lpreAt_sum inst π F rd ξ lab hrp τ s.v s.j s.l a
  · rfl

/-! ## The fields of `Sr2lcFamOK` for a rectangle system -/

theorem sr2lvt_sum_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i :=
  by intros; rfl

/-- **Exact counts** (`exact_cnt`). -/
theorem sr2lvt_fCnt (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (F : Sr2lcFrame numR numJ nP) (rd : Sr2lcRd numI w) (ξ : ℕ → ZMod (2 ^ w))
    (lab : Sr2lvtLab numR numJ nP) (hlab : Sr2lvtLabOK inst π F lab)
    (hrp : Sr2lvtRpOK inst π F lab)
    (hmono : ∀ v < numR, rd.eOff v ≤ rd.eOff (v + 1)) (v : Fin numR) (p : ℕ)
    (h1 : rd.eOff v.val ≤ p) (h2 : p < rd.eOff (v.val + 1)) (a : Fin nP) :
    sr2stFCnt (sr2lvtTups inst π F rd ξ lab) p a =
      (sr2lcFor inst π F ξ v (rd.eI p) (rd.eD p) a).card := by
  have hp : p ∈ sr2lvtRows rd v.val := by simp [sr2lvtRows, h1, h2]
  have := sr2lvt_weighted inst π F rd ξ lab hlab hmono (fun _ => 1) v p hp a
  simp only [sum_const, smul_eq_mul, mul_one] at this
  rw [← this, sr2stFCnt, sr2lvtTups, List.map_map, sr2lvt_sum_range]
  exact sum_congr rfl fun τ _ => sr2lvt_fCnt_tup inst π F rd ξ lab hrp τ p a

/-- **Exact name sums** (`exact_sum`). -/
theorem sr2lvt_fSum (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (F : Sr2lcFrame numR numJ nP) (rd : Sr2lcRd numI w) (ξ : ℕ → ZMod (2 ^ w))
    (lab : Sr2lvtLab numR numJ nP) (hlab : Sr2lvtLabOK inst π F lab)
    (hrp : Sr2lvtRpOK inst π F lab)
    (hmono : ∀ v < numR, rd.eOff v ≤ rd.eOff (v + 1)) (v : Fin numR) (p : ℕ)
    (h1 : rd.eOff v.val ≤ p) (h2 : p < rd.eOff (v.val + 1)) (a : Fin nP) :
    sr2stFSum (sr2lvtTups inst π F rd ξ lab) p a =
      ∑ q ∈ sr2lcFor inst π F ξ v (rd.eI p) (rd.eD p) a, q.2.1.val := by
  have hp : p ∈ sr2lvtRows rd v.val := by simp [sr2lvtRows, h1, h2]
  have := sr2lvt_weighted inst π F rd ξ lab hlab hmono (fun q => q.2.1.val) v p hp a
  rw [← this, sr2stFSum, sr2lvtTups, List.map_map, sr2lvt_sum_range]
  exact sum_congr rfl fun τ _ => sr2lvt_fSum_tup inst π F rd ξ lab hrp τ p a

/-- **Incidence** (`inc`): the tuple's pre-merge incidence is exactly `sr2lcInc`. -/
theorem sr2lvt_redI (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (F : Sr2lcFrame numR numJ nP) (rd : Sr2lcRd numI w) (ξ : ℕ → ZMod (2 ^ w))
    (lab : Sr2lvtLab numR numJ nP) (hlab : Sr2lvtLabOK inst π F lab)
    (hrp : Sr2lvtRpOK inst π F lab) (τ w' : ℕ) (hw : w' ≤ w) :
    (sr2lvtTup inst π F rd ξ lab τ).redI w' hw = sr2lcInc inst π F rd ξ lab.etup τ w' hw := by
  set c := sr2lvtTup inst π F rd ξ lab τ
  have hcond : ∀ s : SrSol (lab.cR τ) numI (lab.cJ τ) w,
      (if s.d ∈ c.ti.E s.v s.i ∧ s.l ∈ c.ti.L s.v s.j ∧
          reduceMod hw s.d + reduceMod hw s.l = reduceMod hw (c.ti.T s.i s.j)
        then (c.ePre s.v s.i s.d).card * (c.lPre s.v s.j s.l).card else 0) =
      ∑ p ∈ sr2lvtEPre rd lab τ s.v.val s.i s.d,
        ∑ q ∈ sr2lvtLPre inst π F ξ lab τ s.v.val s.j.val s.l,
          (if reduceMod hw s.d + reduceMod hw s.l = reduceMod hw (inst.T s.i q.2.1)
            then 1 else 0) := by
    intro s
    have hcE : (c.ePre s.v s.i s.d).card = (sr2lvtEPre rd lab τ s.v.val s.i s.d).card :=
      sr2lvt_epre_card inst π F rd ξ lab τ s.v s.i s.d
    have hcL : (c.lPre s.v s.j s.l).card =
        (sr2lvtLPre inst π F ξ lab τ s.v.val s.j.val s.l).card :=
      sr2lvt_lpre_card inst π F rd ξ lab hrp τ s.v s.j s.l
    rw [hcE, hcL]
    have hname : ∀ q ∈ sr2lvtLPre inst π F ξ lab τ s.v.val s.j.val s.l,
        lab.jOf τ s.j.val = q.2.1 ∧ s.l ∈ c.ti.L s.v s.j := by
      intro q hq
      simp only [sr2lvtLPre, sr2lvtAt, mem_filter, mem_univ, true_and] at hq
      obtain ⟨⟨hx, hτ, hr, hn⟩, hl, hs⟩ := hq
      obtain ⟨_, _, _, _, hj⟩ := hlab _ hx
      rw [hτ, hn] at hj
      refine ⟨hj, ?_⟩
      simp only [c, sr2lvtTup, sr2lvtInst, sr2lvtL, mem_biUnion, mem_image]
      exact ⟨_, by simp only [sr2lvtAt, mem_filter]; exact ⟨hx, hτ, hr, hn⟩, q.2.2.1, hl, hs⟩
    by_cases hE : (sr2lvtEPre rd lab τ s.v.val s.i s.d).Nonempty
    · by_cases hL : (sr2lvtLPre inst π F ξ lab τ s.v.val s.j.val s.l).Nonempty
      · obtain ⟨q₀, hq₀⟩ := hL
        obtain ⟨p₀, hp₀⟩ := hE
        have hd : s.d ∈ c.ti.E s.v s.i := by
          simp only [sr2lvtEPre, mem_filter] at hp₀
          simp only [c, sr2lvtTup, sr2lvtInst, sr2lvtE, mem_image, mem_filter]
          exact ⟨p₀, ⟨hp₀.1, hp₀.2.1⟩, hp₀.2.2⟩
        have hT : c.ti.T s.i s.j = inst.T s.i q₀.2.1 := by
          simp only [c, sr2lvtTup, sr2lvtInst]; rw [(hname q₀ hq₀).1]
        have hcongr : ∀ q ∈ sr2lvtLPre inst π F ξ lab τ s.v.val s.j.val s.l,
            (if reduceMod hw s.d + reduceMod hw s.l = reduceMod hw (inst.T s.i q.2.1)
              then 1 else 0) =
            (if reduceMod hw s.d + reduceMod hw s.l = reduceMod hw (inst.T s.i q₀.2.1)
              then 1 else 0) := by
          intro q hq; rw [← (hname q hq).1, ← (hname q₀ hq₀).1]
        simp_rw [sum_congr rfl hcongr]
        rw [hT]
        by_cases he : reduceMod hw s.d + reduceMod hw s.l = reduceMod hw (inst.T s.i q₀.2.1)
        · simp only [hd, (hname q₀ hq₀).2, he, and_self, ite_true, sum_const, smul_eq_mul,
            mul_one]
        · simp [he]
      · rw [not_nonempty_iff_eq_empty] at hL
        simp [hL]
    · rw [not_nonempty_iff_eq_empty] at hE
      simp [hE]
  unfold Sr2Tup.redI
  rw [sum_filter]
  refine (sum_congr rfl fun s _ => hcond s).trans
    ((sr2lvt_master inst π F rd ξ lab hlab τ (fun i d l' _ q =>
      if reduceMod hw d + reduceMod hw l' = reduceMod hw (inst.T i q.2.1) then 1 else 0)).trans ?_)
  unfold sr2lcInc
  refine sum_congr rfl fun x _ => sum_congr rfl fun p _ => ?_
  rw [card_eq_sum_ones, sum_filter]
  refine sum_congr rfl fun l _ => ?_
  simp only [map_add, sr2lvtSh]

/-- Every child record has a preimage (`pre_ne`). -/
theorem sr2lvt_pre_ne (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (F : Sr2lcFrame numR numJ nP) (rd : Sr2lcRd numI w) (ξ : ℕ → ZMod (2 ^ w))
    (lab : Sr2lvtLab numR numJ nP) (hlab : Sr2lvtLabOK inst π F lab) (τ : ℕ) :
    let c := sr2lvtTup inst π F rd ξ lab τ
    (∀ ρ i' e, e ∈ c.ti.E ρ i' → (c.ePre ρ i' e).Nonempty) ∧
      (∀ ρ j' l, l ∈ c.ti.L ρ j' → (c.lPre ρ j' l).Nonempty) := by
  refine ⟨fun ρ i e he => ?_, fun ρ j l hl => ?_⟩
  · simp only [sr2lvtTup, sr2lvtInst, sr2lvtE, mem_image, mem_filter] at he
    obtain ⟨p, ⟨hp, hi⟩, hd⟩ := he
    refine ⟨(p, 0), ?_⟩
    simp only [sr2lvtTup, mem_image, sr2lvtEPre, mem_filter]
    exact ⟨p, ⟨hp, hi, hd⟩, rfl⟩
  · simp only [sr2lvtTup, sr2lvtInst, sr2lvtL, mem_biUnion, mem_image] at hl
    obtain ⟨x, hx, l₀, hl₀, hs⟩ := hl
    have hx' := hx
    simp only [sr2lvtAt, mem_filter] at hx'
    obtain ⟨_, _, _, hv, _⟩ := hlab x hx'.1
    rw [hx'.2.1, hx'.2.2.1] at hv
    refine ⟨(x.1, x.2.1, l₀), ?_⟩
    simp only [sr2lvtTup, mem_image]
    refine ⟨(x.1, x.2.1, l₀, x.2.2.2), ?_, rfl⟩
    simp only [sr2lvtLPre, mem_filter, mem_univ, true_and, hv]
    exact ⟨hx, hl₀, hs⟩

/-- Read preimages are read positions (`epre_lt`). -/
theorem sr2lvt_epre_lt (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (F : Sr2lcFrame numR numJ nP) (rd : Sr2lcRd numI w) (ξ : ℕ → ZMod (2 ^ w))
    (lab : Sr2lvtLab numR numJ nP) (hmono : ∀ v < numR, rd.eOff v ≤ rd.eOff (v + 1))
    (τ : ℕ) :
    let c := sr2lvtTup inst π F rd ξ lab τ
    ∀ ρ i' e, ∀ q ∈ c.ePre ρ i' e, q.1 < rd.eOff numR := by
  intro c ρ i e q hq
  simp only [c, sr2lvtTup, mem_image, sr2lvtEPre, sr2lvtRows, mem_filter, mem_Ico] at hq
  obtain ⟨q, hq, rfl⟩ := hq
  set v := lab.vOf τ ρ.val
  have mono : ∀ b, v.val + 1 ≤ b → b ≤ numR → rd.eOff (v.val + 1) ≤ rd.eOff b := by
    intro b hab hb
    induction b with
    | zero => omega
    | succ b ih =>
      rcases Nat.lt_or_ge (v.val + 1) (b + 1) with h | h
      · exact le_trans (ih (by omega) (by omega)) (hmono b (by omega))
      · rw [show b + 1 = v.val + 1 by omega]
  exact lt_of_lt_of_le hq.1.2 (mono numR (by omega) le_rfl)

/-- The phase-independent part of the shape. -/
theorem sr2lvt_shape (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (F : Sr2lcFrame numR numJ nP) (rd : Sr2lcRd numI w) (ξ ξ' : ℕ → ZMod (2 ^ w))
    (lab : Sr2lvtLab numR numJ nP) (τ : ℕ) :
    let c := sr2lvtTup inst π F rd ξ lab τ
    let c' := sr2lvtTup inst π F rd ξ' lab τ
    c.pop = c'.pop ∧ c.sig = c'.sig ∧ c.cR = c'.cR ∧ c.cI = c'.cI ∧ c.cJ = c'.cJ ∧
      c.ti.capA = c'.ti.capA := by
  simp [sr2lvtTup, sr2lvtInst]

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
# Shared-rows 2.8532298: the multi-receiver tuple builder (`ModSr2LayTupMulti`)

Generalizes the single-receiver rectangle builder `sr2lvt` (ModSr2LayVisKindTup) to tuples with
several receiving labels per donor (nested unions, concise §3 "A rectangle": "In a union, use one
phase per virtual group and full tag. Use `e + ξ_P` per receiving tag and `l − ξ_D` per donor,
retaining all tags. Reconstruct the receiving pool from the donor and tag upon acceptance."), on a
frame over the **pool box** `nPv ≥ nP` (`Sr2lcFam.nPv`).

**Input.** A frame `F : Sr2lcFrame numR numJ nPv` with box pool map `π : Fin numJ → Fin nPv`
(the family's `fam.pv π`) and a labelling `lab : Sr2ltmLab numR numJ nPv`: per tuple `τ` the
population, crossing counts, child sizes `cR τ, cJ τ`, the number of receiver labels `nLab τ`, a
mode flag `un τ`, the receiving row `vOf τ ρ g` of a child row at label `g` and the donor name `jOf τ j'` of a
child name; per edge its tuple/row/name/label `etup, erow, ename, eg`; per donor and label the
receiving box pool `rcv τ D g`.
* **Union mode** (`un τ = true`): the receiving phase is on the read side, `e + ξ(rcl τ ρ g)`;
  the donor key is `l − ξ_D`. The class of the receiving point must be `rcl τ ρ g`.
* **Donor mode** (`un τ = false`, single receivers): the donor key is `l − ξ_D + ξ(dcl τ ρ D)`;
  the class of the receiving point must be `dcl τ ρ D` (independent of the label).

`Sr2ltmLabOK` (a structure) says: labels in range, decoders right, `rcv` gives the edge's box
pool at its label, the edge's receiving class is the mode's class, and **completeness**: for every
edge and every label `g < nLab τ`, the box point `(vOf τ ρ g, rcv τ D g)` is again an edge of the
donor with the same tuple, child row, name and label `g` (virtual box pools `≥ nP` make this
possible). The receiving row depends on the label (2026-12-22, nested item 3: each receiving
individual of a family has its own row, since the individual permutation moves the targets).

**The tuple `τ`** (`sr2ltmTup … nP τ : Sr2Tup numR numJ w nP`): child reads `cI = numI`; the
reads of child row `ρ` are `(p, g)` for read positions `p` of row `vOf τ ρ g` and labels
`g < nLab τ`, with key `eD p + shR τ ρ g`; `T'(i, j') = T(i, jOf τ j')` (`0` at a dead name); one donor record per
donor `D` of the labelled edges at `(ρ, j')` and key `l ∈ L D`, with key `sr2ltmDk`; the receiving
pool `rpool D g` is `rcv τ D g` when it is a real pool (`< nP`) and `g < nLab τ`.

**Proved** for every phase assignment `ξ` (this file): the master bijection `sr2ltm_master`, and
exactness `sr2ltm_fCnt`, `sr2ltm_fSum` at `Fin.castLE hPv a` (= `fam.box a`).
ModSr2LayTupMultiOK: `redI = sr2lcInc`, `pre_ne`, `epre_lt`, shape, `lMass`, `cand ≤ capA·lMass`,
the bundle `sr2ltm_ok`, and the single-receiver instance `sr2ltmOfLvt`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- **A multi-receiver labelling** of the edges of a frame on the pool box `nPv`. -/
structure Sr2ltmLab (numR numJ nPv : ℕ) where
  nT : ℕ
  pop : ℕ → ℕ
  sig : ℕ → List ℕ
  cR : ℕ → ℕ
  cJ : ℕ → ℕ
  /-- Number of receiver labels of a tuple. -/
  nLab : ℕ → ℕ
  /-- Union mode: the receiving phase is applied on the read side. -/
  un : ℕ → Bool
  /-- Union mode: phase class of the receiving points of label `g` at child row `ρ`. -/
  rcl : ℕ → ℕ → ℕ → ℕ
  /-- Donor mode: phase class of the receiving point of donor `D` at child row `ρ`. -/
  dcl : ℕ → ℕ → Fin numR × Fin numJ → ℕ
  etup : Sr2lcEdge numR numJ nPv → ℕ
  erow : Sr2lcEdge numR numJ nPv → ℕ
  ename : Sr2lcEdge numR numJ nPv → ℕ
  eg : Sr2lcEdge numR numJ nPv → ℕ
  /-- Receiving row of child row `ρ` at label `g` (nested unions: each receiving individual has
  its own row); `none` for a dead label (its row is not an instance row), which has no reads. -/
  vOf : ℕ → ℕ → ℕ → Option (Fin numR)
  /-- Donor of child name `j'` (`none`: a dead name, whose `T` column is `0`). -/
  jOf : ℕ → ℕ → Option (Fin numJ)
  /-- Receiving box pool of donor `D` at label `g` in tuple `τ`. -/
  rcv : ℕ → Fin numR × Fin numJ → ℕ → Fin nPv

variable {numR numI numJ w nPv : ℕ}

/-- The receiving phase class an edge must have (union: by label; donor mode: by donor). -/
def Sr2ltmLab.ccl (lab : Sr2ltmLab numR numJ nPv) (x : Sr2lcEdge numR numJ nPv) : ℕ :=
  if lab.un (lab.etup x) then lab.rcl (lab.etup x) (lab.erow x) (lab.eg x)
  else lab.dcl (lab.etup x) (lab.erow x) (x.1, x.2.1)

/-- **Soundness of a multi-receiver labelling.** -/
structure Sr2ltmLabOK (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
    (F : Sr2lcFrame numR numJ nPv) (lab : Sr2ltmLab numR numJ nPv) : Prop where
  lt : ∀ x ∈ sr2lcEdges inst π F, lab.etup x < lab.nT ∧ lab.erow x < lab.cR (lab.etup x) ∧
    lab.ename x < lab.cJ (lab.etup x) ∧ lab.eg x < lab.nLab (lab.etup x)
  dec : ∀ x ∈ sr2lcEdges inst π F, lab.vOf (lab.etup x) (lab.erow x) (lab.eg x) = some x.2.2.1 ∧
    lab.jOf (lab.etup x) (lab.ename x) = some x.2.1
  rcv : ∀ x ∈ sr2lcEdges inst π F, lab.rcv (lab.etup x) (x.1, x.2.1) (lab.eg x) = x.2.2.2
  cls : ∀ x ∈ sr2lcEdges inst π F, (F.cls (x.2.2.1, x.2.2.2)).val = lab.ccl x
  /-- Completeness: every live label `g` of the tuple (receiving row `vOf τ ρ g = some v`) gives
  an edge from the same donor at `(v, rcv τ D g)`, with the same tuple, child row and child name. -/
  all : ∀ x ∈ sr2lcEdges inst π F, ∀ g < lab.nLab (lab.etup x), ∀ v : Fin numR,
    lab.vOf (lab.etup x) (lab.erow x) g = some v →
    ((x.1, x.2.1, v, lab.rcv (lab.etup x) (x.1, x.2.1) g) : Sr2lcEdge numR numJ nPv) ∈
        sr2lcEdges inst π F ∧
      lab.etup (x.1, x.2.1, v, lab.rcv (lab.etup x) (x.1, x.2.1) g) = lab.etup x ∧
      lab.erow (x.1, x.2.1, v, lab.rcv (lab.etup x) (x.1, x.2.1) g) = lab.erow x ∧
      lab.ename (x.1, x.2.1, v, lab.rcv (lab.etup x) (x.1, x.2.1) g) = lab.ename x ∧
      lab.eg (x.1, x.2.1, v, lab.rcv (lab.etup x) (x.1, x.2.1) g) = g

/-- Read-side shift of label `g` at child row `ρ` (union mode). -/
def sr2ltmShR (ξ : ℕ → ZMod (2 ^ w)) (lab : Sr2ltmLab numR numJ nPv) (τ ρ g : ℕ) :
    ZMod (2 ^ w) :=
  if lab.un τ then ξ (lab.rcl τ ρ g) else 0

/-- Donor key: `l − ξ_D`, plus the receiving phase in donor mode. -/
def sr2ltmDk (π : Fin numJ → Fin nPv) (F : Sr2lcFrame numR numJ nPv) (ξ : ℕ → ZMod (2 ^ w))
    (lab : Sr2ltmLab numR numJ nPv) (τ ρ : ℕ) (D : Fin numR × Fin numJ) (l : ZMod (2 ^ w)) :
    ZMod (2 ^ w) :=
  l - ξ (F.cls (D.1, π D.2)).val + if lab.un τ then 0 else ξ (lab.dcl τ ρ D)

/-- The edges with tuple, row and name `(τ, ρ, j')` (any label). -/
def sr2ltmAt (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
    (F : Sr2lcFrame numR numJ nPv) (lab : Sr2ltmLab numR numJ nPv) (τ ρ j' : ℕ) :
    Finset (Sr2lcEdge numR numJ nPv) :=
  (sr2lcEdges inst π F).filter fun x => lab.etup x = τ ∧ lab.erow x = ρ ∧ lab.ename x = j'

/-- The donors at `(τ, ρ, j')`. -/
def sr2ltmDon (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
    (F : Sr2lcFrame numR numJ nPv) (lab : Sr2ltmLab numR numJ nPv) (τ ρ j' : ℕ) :
    Finset (Fin numR × Fin numJ) :=
  (sr2ltmAt inst π F lab τ ρ j').image fun x => (x.1, x.2.1)

/-- Read positions of an optional row (none for a dead label). -/
def sr2ltmRowsO (rd : Sr2lcRd numI w) : Option (Fin numR) → Finset ℕ
  | none => ∅
  | some v => sr2lvtRows rd v.val

theorem sr2ltm_mem_rowsO {rd : Sr2lcRd numI w} {o : Option (Fin numR)} {p : ℕ} :
    p ∈ sr2ltmRowsO rd o ↔ ∃ v, o = some v ∧ p ∈ sr2lvtRows rd v.val := by
  cases o <;> simp [sr2ltmRowsO]

/-- Read/label pairs of child row `ρ`: reads of the label's receiving row `vOf τ ρ g`. -/
def sr2ltmRL (rd : Sr2lcRd numI w) (lab : Sr2ltmLab numR numJ nPv) (τ ρ : ℕ) : Finset (ℕ × ℕ) :=
  (range (lab.nLab τ)).biUnion fun g => sr2ltmRowsO rd (lab.vOf τ ρ g) ×ˢ {g}

theorem sr2ltm_mem_RL {rd : Sr2lcRd numI w} {lab : Sr2ltmLab numR numJ nPv} {τ ρ : ℕ}
    {pg : ℕ × ℕ} :
    pg ∈ sr2ltmRL rd lab τ ρ ↔
      (∃ v, lab.vOf τ ρ pg.2 = some v ∧ pg.1 ∈ sr2lvtRows rd v.val) ∧ pg.2 < lab.nLab τ := by
  obtain ⟨p, g⟩ := pg
  simp only [sr2ltmRL, mem_biUnion, mem_range, mem_product, mem_singleton, sr2ltm_mem_rowsO]
  constructor
  · rintro ⟨g', hg', hp, rfl⟩
    exact ⟨hp, hg'⟩
  · rintro ⟨hp, hg⟩
    exact ⟨g, hg, hp, rfl⟩

/-- Child reads of `(ρ, i)`: `eD p + shR g` over read/label pairs at `i`. -/
def sr2ltmE (rd : Sr2lcRd numI w) (ξ : ℕ → ZMod (2 ^ w)) (lab : Sr2ltmLab numR numJ nPv)
    (τ ρ : ℕ) (i : Fin numI) : Finset (ZMod (2 ^ w)) :=
  ((sr2ltmRL rd lab τ ρ).filter fun pg => rd.eI pg.1 = i).image
    fun pg => rd.eD pg.1 + sr2ltmShR ξ lab τ ρ pg.2

/-- Labelled read preimages `(p, g)` of a child read. -/
def sr2ltmEPre (rd : Sr2lcRd numI w) (ξ : ℕ → ZMod (2 ^ w)) (lab : Sr2ltmLab numR numJ nPv)
    (τ ρ : ℕ) (i : Fin numI) (e : ZMod (2 ^ w)) : Finset (ℕ × ℕ) :=
  (sr2ltmRL rd lab τ ρ).filter fun pg => rd.eI pg.1 = i ∧ rd.eD pg.1 + sr2ltmShR ξ lab τ ρ pg.2 = e

/-- Child donor records of `(ρ, j')`: donor keys of the donors there. -/
def sr2ltmL (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
    (F : Sr2lcFrame numR numJ nPv) (ξ : ℕ → ZMod (2 ^ w)) (lab : Sr2ltmLab numR numJ nPv)
    (τ ρ j' : ℕ) : Finset (ZMod (2 ^ w)) :=
  (sr2ltmDon inst π F lab τ ρ j').biUnion fun D =>
    (inst.L D.1 D.2).image (sr2ltmDk π F ξ lab τ ρ D)

/-- Donor preimages `(v', j, l)` of a child donor record (pool-free, one per donor key). -/
def sr2ltmLPre (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
    (F : Sr2lcFrame numR numJ nPv) (ξ : ℕ → ZMod (2 ^ w)) (lab : Sr2ltmLab numR numJ nPv)
    (τ ρ j' : ℕ) (l' : ZMod (2 ^ w)) : Finset (Fin numR × Fin numJ × ZMod (2 ^ w)) :=
  univ.filter fun q => (q.1, q.2.1) ∈ sr2ltmDon inst π F lab τ ρ j' ∧ q.2.2 ∈ inst.L q.1 q.2.1 ∧
    sr2ltmDk π F ξ lab τ ρ (q.1, q.2.1) q.2.2 = l'

/-- The child read cap: the largest row times the number of labels. -/
def sr2ltmCapA (rd : Sr2lcRd numI w) (numR : ℕ) (lab : Sr2ltmLab numR numJ nPv) (τ : ℕ) : ℕ :=
  sr2lvtCapA rd numR * lab.nLab τ

theorem sr2ltm_sumE_le (rd : Sr2lcRd numI w) (ξ : ℕ → ZMod (2 ^ w))
    (lab : Sr2ltmLab numR numJ nPv) (τ ρ : ℕ) :
    ∑ i : Fin numI, (sr2ltmE rd ξ lab τ ρ i).card ≤ sr2ltmCapA rd numR lab τ := by
  calc ∑ i : Fin numI, (sr2ltmE rd ξ lab τ ρ i).card
      ≤ ∑ i : Fin numI, ((sr2ltmRL rd lab τ ρ).filter fun pg => rd.eI pg.1 = i).card :=
        sum_le_sum fun i _ => card_image_le
    _ = (sr2ltmRL rd lab τ ρ).card :=
        (card_eq_sum_card_fiberwise (s := sr2ltmRL rd lab τ ρ) (f := fun pg : ℕ × ℕ => rd.eI pg.1)
          (t := univ) (fun _ _ => mem_univ _)).symm
    _ ≤ ∑ g ∈ range (lab.nLab τ), (sr2ltmRowsO rd (lab.vOf τ ρ g) ×ˢ {g}).card :=
        card_biUnion_le
    _ ≤ ∑ g ∈ range (lab.nLab τ), sr2lvtCapA rd numR := by
        refine sum_le_sum fun g _ => ?_
        rw [card_product, card_singleton, mul_one]
        cases lab.vOf τ ρ g with
        | none => simp [sr2ltmRowsO]
        | some v =>
          rw [sr2ltmRowsO, sr2lvtRows, Nat.card_Ico]
          exact le_sup (f := fun v : Fin numR => rd.eOff (v.val + 1) - rd.eOff v.val)
            (mem_univ v)
    _ = sr2ltmCapA rd numR lab τ := by
        rw [sum_const, card_range, smul_eq_mul, sr2ltmCapA, mul_comm]

/-- The child instance of tuple `τ`. -/
def sr2ltmInst (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
    (F : Sr2lcFrame numR numJ nPv) (rd : Sr2lcRd numI w) (ξ : ℕ → ZMod (2 ^ w))
    (lab : Sr2ltmLab numR numJ nPv) (τ : ℕ) : SrListInst (lab.cR τ) numI (lab.cJ τ) w where
  T i j' := ((lab.jOf τ j'.val).map (inst.T i)).getD 0
  E ρ i := sr2ltmE rd ξ lab τ ρ.val i
  L ρ j' := sr2ltmL inst π F ξ lab τ ρ.val j'.val
  capA := sr2ltmCapA rd numR lab τ
  capB := (univ : Finset (Fin (lab.cR τ))).sup fun ρ =>
    ∑ j' : Fin (lab.cJ τ), (sr2ltmL inst π F ξ lab τ ρ.val j'.val).card
  hcapA ρ := sr2ltm_sumE_le rd ξ lab τ ρ.val
  hcapB ρ := le_sup (f := fun ρ : Fin (lab.cR τ) =>
    ∑ j' : Fin (lab.cJ τ), (sr2ltmL inst π F ξ lab τ ρ.val j'.val).card) (mem_univ ρ)

/-- The real receiving pool of donor `D` at label `g`: `rcv τ D g` when it is `< nP`. -/
def sr2ltmRp (lab : Sr2ltmLab numR numJ nPv) (nP τ : ℕ) (D : Fin numR × Fin numJ) (g : ℕ) :
    Option (Fin nP) :=
  if h : g < lab.nLab τ ∧ (lab.rcv τ D g).val < nP then some ⟨(lab.rcv τ D g).val, h.2⟩ else none

theorem sr2ltm_rp_eq (lab : Sr2ltmLab numR numJ nPv) {nP : ℕ} (hPv : nP ≤ nPv) (τ : ℕ)
    (D : Fin numR × Fin numJ) (g : ℕ) (a : Fin nP) :
    sr2ltmRp lab nP τ D g = some a ↔ g < lab.nLab τ ∧ lab.rcv τ D g = Fin.castLE hPv a := by
  unfold sr2ltmRp
  constructor
  · intro h
    split_ifs at h with hc
    · cases h
      exact ⟨hc.1, Fin.ext rfl⟩
  · rintro ⟨hg, hr⟩
    have hv : (lab.rcv τ D g).val = a.val := by rw [hr]; rfl
    rw [dite_cond_eq_true (eq_true ⟨hg, hv ▸ a.isLt⟩)]
    simp [hv]

/-- **The tuple `τ`** of a multi-receiver labelling at phases `ξ`, with real pools `nP`. -/
def sr2ltmTup (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
    (F : Sr2lcFrame numR numJ nPv) (rd : Sr2lcRd numI w) (ξ : ℕ → ZMod (2 ^ w))
    (lab : Sr2ltmLab numR numJ nPv) (nP τ : ℕ) : Sr2Tup numR numJ w nP where
  pop := lab.pop τ
  sig := lab.sig τ
  cR := lab.cR τ
  cI := numI
  cJ := lab.cJ τ
  ti := sr2ltmInst inst π F rd ξ lab τ
  ePre ρ i e := sr2ltmEPre rd ξ lab τ ρ.val i e
  lPre ρ j' l := sr2ltmLPre inst π F ξ lab τ ρ.val j'.val l
  nLab := lab.nLab τ
  rpool D g := sr2ltmRp lab nP τ D g
  rpool_lab D g hg := by
    unfold sr2ltmRp
    rw [dite_cond_eq_false (eq_false (fun h => absurd h.1 (by omega)))]

/-- **The tuple system** of a multi-receiver labelling: tuple `τ` at index `τ`. -/
def sr2ltmTups (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
    (F : Sr2lcFrame numR numJ nPv) (rd : Sr2lcRd numI w) (ξ : ℕ → ZMod (2 ^ w))
    (lab : Sr2ltmLab numR numJ nPv) (nP : ℕ) : List (Sr2Tup numR numJ w nP) :=
  (List.range lab.nT).map (sr2ltmTup inst π F rd ξ lab nP)

@[simp] theorem sr2ltm_len (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
    (F : Sr2lcFrame numR numJ nPv) (rd : Sr2lcRd numI w) (ξ : ℕ → ZMod (2 ^ w))
    (lab : Sr2ltmLab numR numJ nPv) (nP : ℕ) :
    (sr2ltmTups inst π F rd ξ lab nP).length = lab.nT := by
  simp [sr2ltmTups]

theorem sr2ltm_get (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
    (F : Sr2lcFrame numR numJ nPv) (rd : Sr2lcRd numI w) (ξ : ℕ → ZMod (2 ^ w))
    (lab : Sr2ltmLab numR numJ nPv) (nP τ : ℕ)
    (h : τ < (sr2ltmTups inst π F rd ξ lab nP).length) :
    (sr2ltmTups inst π F rd ξ lab nP)[τ] = sr2ltmTup inst π F rd ξ lab nP τ := by
  simp [sr2ltmTups]

theorem sr2ltm_mem (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
    (F : Sr2lcFrame numR numJ nPv) (rd : Sr2lcRd numI w) (ξ : ℕ → ZMod (2 ^ w))
    (lab : Sr2ltmLab numR numJ nPv) {nP : ℕ} {c : Sr2Tup numR numJ w nP}
    (hc : c ∈ sr2ltmTups inst π F rd ξ lab nP) :
    ∃ τ < lab.nT, c = sr2ltmTup inst π F rd ξ lab nP τ := by
  simp only [sr2ltmTups, List.mem_map, List.mem_range] at hc
  obtain ⟨τ, hτ, rfl⟩ := hc
  exact ⟨τ, hτ, rfl⟩

/-! ## Edge facts -/

theorem sr2ltm_don_iff (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
    (F : Sr2lcFrame numR numJ nPv) (lab : Sr2ltmLab numR numJ nPv) (τ ρ j' : ℕ)
    (D : Fin numR × Fin numJ) :
    D ∈ sr2ltmDon inst π F lab τ ρ j' ↔ ∃ x ∈ sr2ltmAt inst π F lab τ ρ j', (x.1, x.2.1) = D := by
  simp only [sr2ltmDon, mem_image]

/-- A donor at `(τ, ρ, j')` and a live label `g` (row `vOf τ ρ g = some v`) give the edge
`(D, v, rcv τ D g)`, labelled `(τ, ρ, j', g)`. -/
theorem sr2ltm_fwd {inst : SrListInst numR numI numJ w} {π : Fin numJ → Fin nPv}
    {F : Sr2lcFrame numR numJ nPv} {lab : Sr2ltmLab numR numJ nPv}
    (hlab : Sr2ltmLabOK inst π F lab) {τ ρ j' g : ℕ} {D : Fin numR × Fin numJ}
    (hD : D ∈ sr2ltmDon inst π F lab τ ρ j') (hg : g < lab.nLab τ) {v : Fin numR}
    (hv : lab.vOf τ ρ g = some v) :
    ((D.1, D.2, v, lab.rcv τ D g) : Sr2lcEdge numR numJ nPv) ∈ sr2lcEdges inst π F ∧
      lab.etup (D.1, D.2, v, lab.rcv τ D g) = τ ∧
      lab.erow (D.1, D.2, v, lab.rcv τ D g) = ρ ∧
      lab.ename (D.1, D.2, v, lab.rcv τ D g) = j' ∧
      lab.eg (D.1, D.2, v, lab.rcv τ D g) = g := by
  obtain ⟨x, hx, rfl⟩ := (sr2ltm_don_iff inst π F lab τ ρ j' D).1 hD
  simp only [sr2ltmAt, mem_filter] at hx
  obtain ⟨hx, rfl, rfl, rfl⟩ := hx
  exact hlab.all x hx g hg v hv

/-- On an edge, the read shift plus the donor key is the frame's shifted key. -/
theorem sr2ltm_sh {inst : SrListInst numR numI numJ w} {π : Fin numJ → Fin nPv}
    {F : Sr2lcFrame numR numJ nPv} {lab : Sr2ltmLab numR numJ nPv}
    (hlab : Sr2ltmLabOK inst π F lab) (ξ : ℕ → ZMod (2 ^ w)) {x : Sr2lcEdge numR numJ nPv}
    (hx : x ∈ sr2lcEdges inst π F) (l : ZMod (2 ^ w)) :
    sr2ltmShR ξ lab (lab.etup x) (lab.erow x) (lab.eg x) +
        sr2ltmDk π F ξ lab (lab.etup x) (lab.erow x) (x.1, x.2.1) l = sr2lvtSh π F ξ x l := by
  have hc := hlab.cls x hx
  unfold Sr2ltmLab.ccl at hc
  unfold sr2ltmShR sr2ltmDk sr2lvtSh
  cases h : lab.un (lab.etup x) <;> simp only [h, Bool.false_eq_true, ↓reduceIte] at hc ⊢
  · rw [hc]; ring
  · rw [hc]; ring

/-! ## The master bijection -/

/-- **Master identity.** The sum over the tuple's preimage triples (solution, labelled read
preimage, donor preimage) equals the sum over its candidate triples (edge, read of the receiving
row, donor key). -/
theorem sr2ltm_master {M : Type*} [AddCommMonoid M] (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nPv) (F : Sr2lcFrame numR numJ nPv) (rd : Sr2lcRd numI w)
    (ξ : ℕ → ZMod (2 ^ w)) (lab : Sr2ltmLab numR numJ nPv) (hlab : Sr2ltmLabOK inst π F lab)
    (τ : ℕ)
    (h : Fin numI → ZMod (2 ^ w) → ZMod (2 ^ w) → ℕ × ℕ → Fin numR × Fin numJ × ZMod (2 ^ w) → M) :
    ∑ s : SrSol (lab.cR τ) numI (lab.cJ τ) w,
        ∑ pg ∈ sr2ltmEPre rd ξ lab τ s.v.val s.i s.d,
          ∑ q ∈ sr2ltmLPre inst π F ξ lab τ s.v.val s.j.val s.l, h s.i s.d s.l pg q =
      ∑ x ∈ (sr2lcEdges inst π F).filter (fun x => lab.etup x = τ),
        ∑ p ∈ sr2lvtRows rd x.2.2.1.val, ∑ l ∈ inst.L x.1 x.2.1,
          h (rd.eI p) (rd.eD p + sr2ltmShR ξ lab τ (lab.erow x) (lab.eg x))
            (sr2ltmDk π F ξ lab τ (lab.erow x) (x.1, x.2.1) l) (p, lab.eg x) (x.1, x.2.1, l) := by
  simp_rw [← sum_product']
  rw [sum_sigma', sum_sigma']
  refine sum_bij'
    (fun a _ => ⟨(a.2.2.1, a.2.2.2.1, (lab.vOf τ a.1.v.val a.2.1.2).getD a.2.2.1,
        lab.rcv τ (a.2.2.1, a.2.2.2.1) a.2.1.2),
      (a.2.1.1, a.2.2.2.2)⟩)
    (fun b hb => ⟨⟨⟨lab.erow b.1, ?_⟩, rd.eI b.2.1,
      rd.eD b.2.1 + sr2ltmShR ξ lab τ (lab.erow b.1) (lab.eg b.1), ⟨lab.ename b.1, ?_⟩,
      sr2ltmDk π F ξ lab τ (lab.erow b.1) (b.1.1, b.1.2.1) b.2.2⟩,
      ((b.2.1, lab.eg b.1), (b.1.1, b.1.2.1, b.2.2))⟩)
    ?_ ?_ ?_ ?_ ?_
  · simp only [mem_sigma, mem_filter] at hb
    have := (hlab.lt b.1 hb.1.1).2.1; rw [hb.1.2] at this; exact this
  · simp only [mem_sigma, mem_filter] at hb
    have := (hlab.lt b.1 hb.1.1).2.2.1; rw [hb.1.2] at this; exact this
  · rintro ⟨s, pg, q⟩ ha
    simp only [mem_sigma, mem_univ, true_and, mem_product, sr2ltmEPre, sr2ltmLPre, mem_filter,
      sr2ltm_mem_RL] at ha
    obtain ⟨⟨⟨⟨v, hv, hp⟩, hg⟩, -, -⟩, hD, hl, -⟩ := ha
    obtain ⟨hy, hyτ, -⟩ := sr2ltm_fwd hlab hD hg hv
    simp only [mem_sigma, mem_filter, mem_product, hv, Option.getD_some]
    exact ⟨⟨hy, hyτ⟩, hp, hl⟩
  · rintro ⟨x, p, l⟩ hb
    simp only [mem_sigma, mem_filter, mem_product] at hb
    obtain ⟨⟨hx, hτ⟩, hp, hl⟩ := hb
    have hlt := hlab.lt x hx
    have hdec := hlab.dec x hx
    rw [hτ] at hlt hdec
    simp only [mem_sigma, mem_univ, true_and, mem_product, sr2ltmEPre, sr2ltmLPre, mem_filter,
      sr2ltm_mem_RL, and_true]
    refine ⟨⟨⟨x.2.2.1, hdec.1, hp⟩, hlt.2.2.2⟩, ?_, hl⟩
    exact (sr2ltm_don_iff inst π F lab τ _ _ _).2 ⟨x, by
      simp only [sr2ltmAt, mem_filter, and_true]; exact ⟨hx, hτ⟩, rfl⟩
  · rintro ⟨s, pg, q⟩ ha
    simp only [mem_sigma, mem_univ, true_and, mem_product, sr2ltmEPre, sr2ltmLPre, mem_filter,
      sr2ltm_mem_RL] at ha
    obtain ⟨⟨⟨⟨v, hv, -⟩, hg⟩, hi, hd⟩, hD, -, hl⟩ := ha
    obtain ⟨-, -, hr, hn, he⟩ := sr2ltm_fwd hlab hD hg hv
    simp only [hv, Option.getD_some, hr, hn, he, hi, hd, hl]
  · rintro ⟨x, p, l⟩ hb
    simp only [mem_sigma, mem_filter, mem_product] at hb
    obtain ⟨⟨hx, hτ⟩, -⟩ := hb
    have hdec := hlab.dec x hx
    have hrc := hlab.rcv x hx
    rw [hτ] at hdec hrc
    simp only [hdec.1, Option.getD_some, hrc]
  · rintro ⟨s, pg, q⟩ ha
    simp only [mem_sigma, mem_univ, true_and, mem_product, sr2ltmEPre, sr2ltmLPre, mem_filter,
      sr2ltm_mem_RL] at ha
    obtain ⟨⟨⟨⟨v, hv, -⟩, hg⟩, hi, hd⟩, hD, -, hl⟩ := ha
    obtain ⟨-, -, hr, hn, he⟩ := sr2ltm_fwd hlab hD hg hv
    simp only [hv, Option.getD_some, hr, he, hi, hd, hl]

/-! ## Exactness against the foreign run-sum -/

/-- Donor preimages carry the tuple's donor name. -/
theorem sr2ltm_name {inst : SrListInst numR numI numJ w} {π : Fin numJ → Fin nPv}
    {F : Sr2lcFrame numR numJ nPv} {ξ : ℕ → ZMod (2 ^ w)} {lab : Sr2ltmLab numR numJ nPv}
    (hlab : Sr2ltmLabOK inst π F lab) {τ ρ j' : ℕ} {l' : ZMod (2 ^ w)}
    {q : Fin numR × Fin numJ × ZMod (2 ^ w)} (hq : q ∈ sr2ltmLPre inst π F ξ lab τ ρ j' l') :
    lab.jOf τ j' = some q.2.1 := by
  simp only [sr2ltmLPre, mem_filter, mem_univ, true_and] at hq
  obtain ⟨x, hx, hxq⟩ := (sr2ltm_don_iff inst π F lab τ ρ j' _).1 hq.1
  simp only [sr2ltmAt, mem_filter] at hx
  obtain ⟨hx, rfl, -, rfl⟩ := hx
  rw [(hlab.dec x hx).2]
  exact congrArg (some ∘ Prod.snd) hxq

theorem sr2ltm_lpre_L {inst : SrListInst numR numI numJ w} {π : Fin numJ → Fin nPv}
    {F : Sr2lcFrame numR numJ nPv} {ξ : ℕ → ZMod (2 ^ w)} {lab : Sr2ltmLab numR numJ nPv}
    {τ ρ j' : ℕ} {l' : ZMod (2 ^ w)} {q : Fin numR × Fin numJ × ZMod (2 ^ w)}
    (hq : q ∈ sr2ltmLPre inst π F ξ lab τ ρ j' l') : l' ∈ sr2ltmL inst π F ξ lab τ ρ j' := by
  simp only [sr2ltmLPre, mem_filter, mem_univ, true_and] at hq
  exact mem_biUnion.2 ⟨(q.1, q.2.1), hq.1, mem_image.2 ⟨q.2.2, hq.2.1, hq.2.2⟩⟩

theorem sr2ltm_epre_E {rd : Sr2lcRd numI w} {ξ : ℕ → ZMod (2 ^ w)}
    {lab : Sr2ltmLab numR numJ nPv} {τ ρ : ℕ} {i : Fin numI} {e : ZMod (2 ^ w)} {pg : ℕ × ℕ}
    (hpg : pg ∈ sr2ltmEPre rd ξ lab τ ρ i e) : e ∈ sr2ltmE rd ξ lab τ ρ i := by
  simp only [sr2ltmEPre, mem_filter] at hpg
  exact mem_image.2 ⟨pg, mem_filter.2 ⟨hpg.1, hpg.2.1⟩, hpg.2.2⟩

/-- One child solution's contribution as a sum over its preimage pairs. -/
theorem sr2ltm_sol_term {M : Type*} [AddCommMonoid M] (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nPv) (F : Sr2lcFrame numR numJ nPv) (rd : Sr2lcRd numI w)
    (ξ : ℕ → ZMod (2 ^ w)) (lab : Sr2ltmLab numR numJ nPv) (hlab : Sr2ltmLabOK inst π F lab)
    (τ : ℕ) (f : ℕ × ℕ → Fin numR × Fin numJ × ZMod (2 ^ w) → M)
    (s : SrSol (lab.cR τ) numI (lab.cJ τ) w) :
    (if s ∈ srListSols (sr2ltmInst inst π F rd ξ lab τ) then
        ∑ pg ∈ sr2ltmEPre rd ξ lab τ s.v.val s.i s.d,
          ∑ q ∈ sr2ltmLPre inst π F ξ lab τ s.v.val s.j.val s.l, f pg q else 0) =
      ∑ pg ∈ sr2ltmEPre rd ξ lab τ s.v.val s.i s.d,
        ∑ q ∈ sr2ltmLPre inst π F ξ lab τ s.v.val s.j.val s.l,
          (if s.d + s.l = inst.T s.i q.2.1 then f pg q else 0) := by
  rcases (sr2ltmEPre rd ξ lab τ s.v.val s.i s.d).eq_empty_or_nonempty with hE | ⟨pg₀, hpg₀⟩
  · simp [hE]
  rcases (sr2ltmLPre inst π F ξ lab τ s.v.val s.j.val s.l).eq_empty_or_nonempty with
    hL | ⟨q₀, hq₀⟩
  · simp [hL]
  have hj : ∀ q ∈ sr2ltmLPre inst π F ξ lab τ s.v.val s.j.val s.l, q.2.1 = q₀.2.1 := fun q hq =>
    Option.some_injective _ ((sr2ltm_name hlab hq).symm.trans (sr2ltm_name hlab hq₀))
  have hsol : s ∈ srListSols (sr2ltmInst inst π F rd ξ lab τ) ↔
      s.d + s.l = inst.T s.i q₀.2.1 := by
    rw [mem_srListSols]
    have hd := sr2ltm_epre_E hpg₀
    have hl := sr2ltm_lpre_L hq₀
    simp only [sr2ltmInst]
    rw [sr2ltm_name hlab hq₀, Option.map_some, Option.getD_some]
    exact ⟨fun h => h.2.2, fun h => ⟨hd, hl, h⟩⟩
  by_cases he : s.d + s.l = inst.T s.i q₀.2.1
  · rw [if_pos (hsol.2 he)]
    exact sum_congr rfl fun pg _ => sum_congr rfl fun q hq => by rw [hj q hq, if_pos he]
  · rw [if_neg (fun h => he (hsol.1 h))]
    exact (sum_eq_zero fun pg _ => sum_eq_zero fun q hq => by rw [hj q hq, if_neg he]).symm

/-- The candidate triples at read `p` and box pool `b` are the foreign records. -/
theorem sr2ltm_edges_for (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
    (F : Sr2lcFrame numR numJ nPv) (rd : Sr2lcRd numI w) (ξ : ℕ → ZMod (2 ^ w))
    (etup : Sr2lcEdge numR numJ nPv → ℕ) (nT : ℕ)
    (het : ∀ x ∈ sr2lcEdges inst π F, etup x < nT)
    (hmono : ∀ v < numR, rd.eOff v ≤ rd.eOff (v + 1))
    (g : Fin numR × Fin numJ × ZMod (2 ^ w) → ℕ) (v : Fin numR) (p : ℕ)
    (hp : p ∈ sr2lvtRows rd v.val) (b : Fin nPv) :
    ∑ τ ∈ range nT, ∑ x ∈ (sr2lcEdges inst π F).filter (fun x => etup x = τ),
        ∑ p' ∈ sr2lvtRows rd x.2.2.1.val, ∑ l ∈ inst.L x.1 x.2.1,
          (if p' = p ∧ x.2.2.2 = b ∧ rd.eD p' + sr2lvtSh π F ξ x l = inst.T (rd.eI p') x.2.1
            then g (x.1, x.2.1, l) else 0) =
      ∑ q ∈ sr2lcFor inst π F ξ v (rd.eI p) (rd.eD p) b, g q := by
  rw [sum_fiberwise_of_maps_to (g := etup) (t := range nT)
    (fun x hx => mem_range.mpr (het x hx))]
  have hx : ∀ x ∈ sr2lcEdges inst π F,
      ∑ p' ∈ sr2lvtRows rd x.2.2.1.val, ∑ l ∈ inst.L x.1 x.2.1,
          (if p' = p ∧ x.2.2.2 = b ∧ rd.eD p' + sr2lvtSh π F ξ x l = inst.T (rd.eI p') x.2.1
            then g (x.1, x.2.1, l) else 0) =
        if x.2.2.1 = v ∧ x.2.2.2 = b then
          ∑ l ∈ (inst.L x.1 x.2.1).filter
            (fun l => rd.eD p + sr2lvtSh π F ξ x l = inst.T (rd.eI p) x.2.1), g (x.1, x.2.1, l)
        else 0 := by
    intro x _
    by_cases hxv : p ∈ sr2lvtRows rd x.2.2.1.val
    · have hv : x.2.2.1 = v := sr2lvt_rows_eq hmono hxv hp
      rw [sum_eq_single_of_mem p hxv (fun p' _ hne => sum_eq_zero fun l _ => by simp [hne])]
      by_cases ha : x.2.2.2 = b
      · simp only [hv, ha, true_and, ite_true, sum_filter]
      · simp [ha]
    · have hv : x.2.2.1 ≠ v := fun h => hxv (h ▸ hp)
      rw [sum_eq_zero fun p' hp' => sum_eq_zero fun l _ => by
        have : p' ≠ p := fun h => hxv (h ▸ hp')
        simp [this]]
      simp [hv]
  rw [sum_congr rfl hx, ← sum_filter, sum_sigma']
  refine sum_nbij' (fun b => (b.1.1, b.1.2.1, b.2)) (fun q => ⟨(q.1, q.2.1, v, b), q.2.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨x, l⟩ hb
    simp only [mem_sigma, mem_filter] at hb
    obtain ⟨⟨hx, hv, ha⟩, hl, he⟩ := hb
    simp only [sr2lcFor, mem_filter, mem_univ, true_and]
    rw [← hv, ← ha]
    exact ⟨hx, hl, he⟩
  · rintro q hq
    simp only [sr2lcFor, mem_filter, mem_univ, true_and] at hq
    simp only [mem_sigma, mem_filter]
    exact ⟨⟨hq.1, trivial, trivial⟩, hq.2.1, hq.2.2⟩
  · rintro ⟨x, l⟩ hb
    simp only [mem_sigma, mem_filter] at hb
    obtain ⟨⟨_, hv, ha⟩, _⟩ := hb
    rw [← hv, ← ha]
  · rintro q _; rfl
  · rintro ⟨x, l⟩ _; rfl

/-- **Weighted exactness**: summed over the system, the contributions at read `p` (of row `v`)
and real pool `a` are the foreign records at the box pool `Fin.castLE hPv a`. -/
theorem sr2ltm_weighted (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
    (F : Sr2lcFrame numR numJ nPv) (rd : Sr2lcRd numI w) (ξ : ℕ → ZMod (2 ^ w))
    (lab : Sr2ltmLab numR numJ nPv) (hlab : Sr2ltmLabOK inst π F lab)
    (hmono : ∀ v < numR, rd.eOff v ≤ rd.eOff (v + 1)) {nP : ℕ} (hPv : nP ≤ nPv)
    (g : Fin numR × Fin numJ × ZMod (2 ^ w) → ℕ) (v : Fin numR) (p : ℕ)
    (hp : p ∈ sr2lvtRows rd v.val) (a : Fin nP) :
    ∑ τ ∈ range lab.nT, ∑ s ∈ srListSols (sr2ltmInst inst π F rd ξ lab τ),
        ∑ pg ∈ sr2ltmEPre rd ξ lab τ s.v.val s.i s.d,
          (if pg.1 = p then
            ∑ q ∈ (sr2ltmLPre inst π F ξ lab τ s.v.val s.j.val s.l).filter
              (fun q => sr2ltmRp lab nP τ (q.1, q.2.1) pg.2 = some a), g q else 0) =
      ∑ q ∈ sr2lcFor inst π F ξ v (rd.eI p) (rd.eD p) (Fin.castLE hPv a), g q := by
  rw [← sr2ltm_edges_for inst π F rd ξ lab.etup lab.nT (fun x hx => (hlab.lt x hx).1) hmono g v p
    hp (Fin.castLE hPv a)]
  refine sum_congr rfl fun τ _ => ?_
  set f : ℕ × ℕ → Fin numR × Fin numJ × ZMod (2 ^ w) → ℕ := fun pg q =>
    if pg.1 = p ∧ sr2ltmRp lab nP τ (q.1, q.2.1) pg.2 = some a then g q else 0 with hf
  have h1 : ∀ s : SrSol (lab.cR τ) numI (lab.cJ τ) w,
      ∑ pg ∈ sr2ltmEPre rd ξ lab τ s.v.val s.i s.d,
          (if pg.1 = p then
            ∑ q ∈ (sr2ltmLPre inst π F ξ lab τ s.v.val s.j.val s.l).filter
              (fun q => sr2ltmRp lab nP τ (q.1, q.2.1) pg.2 = some a), g q else 0) =
        ∑ pg ∈ sr2ltmEPre rd ξ lab τ s.v.val s.i s.d,
          ∑ q ∈ sr2ltmLPre inst π F ξ lab τ s.v.val s.j.val s.l, f pg q := by
    intro s
    refine sum_congr rfl fun pg _ => ?_
    rw [sum_filter]
    by_cases hpg : pg.1 = p
    · simp only [hf, hpg, true_and, ite_true]
    · simp only [hf, hpg, false_and, ite_false, sum_const_zero]
  simp_rw [h1]
  rw [← univ_inter (srListSols (sr2ltmInst inst π F rd ξ lab τ)), ← sum_ite_mem]
  rw [sum_congr rfl fun s _ => sr2ltm_sol_term inst π F rd ξ lab hlab τ f s]
  rw [sr2ltm_master inst π F rd ξ lab hlab τ (fun i d l' pg q =>
    if d + l' = inst.T i q.2.1 then f pg q else 0)]
  refine sum_congr rfl fun x hx => sum_congr rfl fun p' _ => sum_congr rfl fun l _ => ?_
  simp only [mem_filter] at hx
  obtain ⟨hx, hτ⟩ := hx
  have hsh := sr2ltm_sh hlab ξ hx l
  have hlt := (hlab.lt x hx).2.2.2
  have hrc := hlab.rcv x hx
  rw [hτ] at hsh hlt hrc
  have hrp : sr2ltmRp lab nP τ (x.1, x.2.1) (lab.eg x) = some a ↔ x.2.2.2 = Fin.castLE hPv a := by
    rw [sr2ltm_rp_eq lab hPv, hrc]
    exact ⟨fun h => h.2, fun h => ⟨hlt, h⟩⟩
  have hk : rd.eD p' + sr2ltmShR ξ lab τ (lab.erow x) (lab.eg x) +
      sr2ltmDk π F ξ lab τ (lab.erow x) (x.1, x.2.1) l = rd.eD p' + sr2lvtSh π F ξ x l := by
    rw [add_assoc, hsh]
  simp only [hf, hk, hrp]
  by_cases h1 : rd.eD p' + sr2lvtSh π F ξ x l = inst.T (rd.eI p') x.2.1 <;>
    by_cases h2 : p' = p <;> by_cases h3 : x.2.2.2 = Fin.castLE hPv a <;> simp [h1, h2, h3]

theorem sr2ltm_sum_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i :=
  by intros; rfl

/-- **Exact counts** (`exact_cnt`) at the box pool of a real pool. -/
theorem sr2ltm_fCnt (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
    (F : Sr2lcFrame numR numJ nPv) (rd : Sr2lcRd numI w) (ξ : ℕ → ZMod (2 ^ w))
    (lab : Sr2ltmLab numR numJ nPv) (hlab : Sr2ltmLabOK inst π F lab)
    (hmono : ∀ v < numR, rd.eOff v ≤ rd.eOff (v + 1)) {nP : ℕ} (hPv : nP ≤ nPv)
    (v : Fin numR) (p : ℕ) (h1 : rd.eOff v.val ≤ p) (h2 : p < rd.eOff (v.val + 1)) (a : Fin nP) :
    sr2stFCnt (sr2ltmTups inst π F rd ξ lab nP) p a =
      (sr2lcFor inst π F ξ v (rd.eI p) (rd.eD p) (Fin.castLE hPv a)).card := by
  have hp : p ∈ sr2lvtRows rd v.val := by simp [sr2lvtRows, h1, h2]
  have := sr2ltm_weighted inst π F rd ξ lab hlab hmono hPv (fun _ => 1) v p hp a
  simp only [sum_const, smul_eq_mul, mul_one] at this
  rw [← this, sr2stFCnt, sr2ltmTups, List.map_map, sr2ltm_sum_range]
  rfl

/-- **Exact name sums** (`exact_sum`) at the box pool of a real pool. -/
theorem sr2ltm_fSum (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
    (F : Sr2lcFrame numR numJ nPv) (rd : Sr2lcRd numI w) (ξ : ℕ → ZMod (2 ^ w))
    (lab : Sr2ltmLab numR numJ nPv) (hlab : Sr2ltmLabOK inst π F lab)
    (hmono : ∀ v < numR, rd.eOff v ≤ rd.eOff (v + 1)) {nP : ℕ} (hPv : nP ≤ nPv)
    (v : Fin numR) (p : ℕ) (h1 : rd.eOff v.val ≤ p) (h2 : p < rd.eOff (v.val + 1)) (a : Fin nP) :
    sr2stFSum (sr2ltmTups inst π F rd ξ lab nP) p a =
      ∑ q ∈ sr2lcFor inst π F ξ v (rd.eI p) (rd.eD p) (Fin.castLE hPv a), q.2.1.val := by
  have hp : p ∈ sr2lvtRows rd v.val := by simp [sr2lvtRows, h1, h2]
  rw [← sr2ltm_weighted inst π F rd ξ lab hlab hmono hPv (fun q => q.2.1.val) v p hp a, sr2stFSum,
    sr2ltmTups, List.map_map, sr2ltm_sum_range]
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
# Shared-rows 2.8532298: multi-receiver tuples, the remaining tuple facts (`ModSr2LayTupMultiOK`)

For the multi-receiver builder `sr2ltm` (ModSr2LayTupMulti), on a frame over the pool box:
* `sr2ltm_redI`: `redI = sr2lcInc` (every `(read, label) × donor` pair is an edge incidence,
  by completeness `Sr2ltmLabOK.all`), hence `inc`;
* `sr2ltm_pre_ne`, `sr2ltm_epre_lt`, `sr2ltm_shape`;
* `sr2ltm_lMass`: `lMass = Σ_ρ Σ_j' Σ_{D ∈ donors(τ, ρ, j')} |L D|` (phase-free:
  `sr2ltm_lMass_shape`);
* `sr2ltm_cand`: `cand τ ≤ capA · lMass` with `capA = (largest row) · nLab τ`;
* the bundle `sr2ltm_ok` of the `Sr2lcFamOK` tuple fields (exactness at `Fin.castLE hPv a`, which is
  `fam.box a` by definition);
* the single-receiver instance `sr2ltmOfLvt` (`nLab = 1`, donor mode, label-free rows) with
  `sr2ltm_ofLvt_ok : Sr2lvtLabOK ∧ Sr2lvtRpOK → Sr2ltmLabOK`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

variable {numR numI numJ w nPv : ℕ}

/-! ## Incidence -/

/-- **Incidence** (`inc`): the tuple's pre-merge incidence is exactly `sr2lcInc`. -/
theorem sr2ltm_redI (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
    (F : Sr2lcFrame numR numJ nPv) (rd : Sr2lcRd numI w) (ξ : ℕ → ZMod (2 ^ w))
    (lab : Sr2ltmLab numR numJ nPv) (hlab : Sr2ltmLabOK inst π F lab) (nP τ w' : ℕ)
    (hw : w' ≤ w) :
    (sr2ltmTup inst π F rd ξ lab nP τ).redI w' hw = sr2lcInc inst π F rd ξ lab.etup τ w' hw := by
  set c := sr2ltmTup inst π F rd ξ lab nP τ
  have hcond : ∀ s : SrSol (lab.cR τ) numI (lab.cJ τ) w,
      (if s.d ∈ c.ti.E s.v s.i ∧ s.l ∈ c.ti.L s.v s.j ∧
          reduceMod hw s.d + reduceMod hw s.l = reduceMod hw (c.ti.T s.i s.j)
        then (c.ePre s.v s.i s.d).card * (c.lPre s.v s.j s.l).card else 0) =
      ∑ pg ∈ sr2ltmEPre rd ξ lab τ s.v.val s.i s.d,
        ∑ q ∈ sr2ltmLPre inst π F ξ lab τ s.v.val s.j.val s.l,
          (if reduceMod hw s.d + reduceMod hw s.l = reduceMod hw (inst.T s.i q.2.1)
            then 1 else 0) := by
    intro s
    show (if s.d ∈ sr2ltmE rd ξ lab τ s.v.val s.i ∧ s.l ∈ sr2ltmL inst π F ξ lab τ s.v.val s.j.val ∧
          reduceMod hw s.d + reduceMod hw s.l = reduceMod hw (((lab.jOf τ s.j.val).map (inst.T s.i)).getD 0)
        then (sr2ltmEPre rd ξ lab τ s.v.val s.i s.d).card *
          (sr2ltmLPre inst π F ξ lab τ s.v.val s.j.val s.l).card else 0) = _
    rcases (sr2ltmEPre rd ξ lab τ s.v.val s.i s.d).eq_empty_or_nonempty with hE | ⟨pg₀, hpg₀⟩
    · simp [hE]
    rcases (sr2ltmLPre inst π F ξ lab τ s.v.val s.j.val s.l).eq_empty_or_nonempty with
      hL | ⟨q₀, hq₀⟩
    · simp [hL]
    have hj : ∀ q ∈ sr2ltmLPre inst π F ξ lab τ s.v.val s.j.val s.l, q.2.1 = q₀.2.1 :=
      fun q hq => Option.some_injective _
        ((sr2ltm_name hlab hq).symm.trans (sr2ltm_name hlab hq₀))
    rw [sr2ltm_name hlab hq₀, Option.map_some, Option.getD_some]
    by_cases he : reduceMod hw s.d + reduceMod hw s.l = reduceMod hw (inst.T s.i q₀.2.1)
    · rw [if_pos ⟨sr2ltm_epre_E hpg₀, sr2ltm_lpre_L hq₀, he⟩]
      rw [sum_congr rfl fun pg _ => sum_congr rfl fun q hq => by rw [hj q hq, if_pos he]]
      simp only [sum_const, smul_eq_mul, mul_one]
    · rw [if_neg (fun h => he h.2.2)]
      exact (sum_eq_zero fun pg _ => sum_eq_zero fun q hq => by rw [hj q hq, if_neg he]).symm
  unfold Sr2Tup.redI
  rw [sum_filter]
  refine (sum_congr rfl fun s _ => hcond s).trans
    ((sr2ltm_master inst π F rd ξ lab hlab τ (fun i d l' _ q =>
      if reduceMod hw d + reduceMod hw l' = reduceMod hw (inst.T i q.2.1) then 1 else 0)).trans ?_)
  unfold sr2lcInc
  refine sum_congr rfl fun x hx => sum_congr rfl fun p _ => ?_
  simp only [mem_filter] at hx
  rw [card_eq_sum_ones, sum_filter]
  refine sum_congr rfl fun l _ => ?_
  have hsh := sr2ltm_sh hlab ξ hx.1 l
  rw [hx.2] at hsh
  rw [← map_add, add_assoc, hsh]
  rfl

/-! ## Preimages and shape -/

/-- Every child record has a preimage (`pre_ne`). -/
theorem sr2ltm_pre_ne (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
    (F : Sr2lcFrame numR numJ nPv) (rd : Sr2lcRd numI w) (ξ : ℕ → ZMod (2 ^ w))
    (lab : Sr2ltmLab numR numJ nPv) (nP τ : ℕ) :
    let c := sr2ltmTup inst π F rd ξ lab nP τ
    (∀ ρ i' e, e ∈ c.ti.E ρ i' → (c.ePre ρ i' e).Nonempty) ∧
      (∀ ρ j' l, l ∈ c.ti.L ρ j' → (c.lPre ρ j' l).Nonempty) := by
  refine ⟨fun ρ i e he => ?_, fun ρ j l hl => ?_⟩
  · simp only [sr2ltmTup, sr2ltmInst, sr2ltmE, mem_image, mem_filter] at he
    obtain ⟨pg, ⟨hpg, hi⟩, hd⟩ := he
    exact ⟨pg, by simp only [sr2ltmTup, sr2ltmEPre, mem_filter]; exact ⟨hpg, hi, hd⟩⟩
  · simp only [sr2ltmTup, sr2ltmInst, sr2ltmL, mem_biUnion, mem_image] at hl
    obtain ⟨D, hD, l₀, hl₀, hk⟩ := hl
    exact ⟨(D.1, D.2, l₀), by
      simp only [sr2ltmTup, sr2ltmLPre, mem_filter, mem_univ, true_and]; exact ⟨hD, hl₀, hk⟩⟩

/-- Read preimages are read positions (`epre_lt`). -/
theorem sr2ltm_epre_lt (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
    (F : Sr2lcFrame numR numJ nPv) (rd : Sr2lcRd numI w) (ξ : ℕ → ZMod (2 ^ w))
    (lab : Sr2ltmLab numR numJ nPv) (hmono : ∀ v < numR, rd.eOff v ≤ rd.eOff (v + 1))
    (nP τ : ℕ) :
    let c := sr2ltmTup inst π F rd ξ lab nP τ
    ∀ ρ i' e, ∀ q ∈ c.ePre ρ i' e, q.1 < rd.eOff numR := by
  intro c ρ i e q hq
  simp only [c, sr2ltmTup, sr2ltmEPre, sr2ltm_mem_RL, sr2lvtRows, mem_filter, mem_Ico] at hq
  obtain ⟨⟨⟨v, -, hq1⟩, -⟩, -⟩ := hq
  have mono : ∀ b, v.val + 1 ≤ b → b ≤ numR → rd.eOff (v.val + 1) ≤ rd.eOff b := by
    intro b hab hb
    induction b with
    | zero => omega
    | succ b ih =>
      rcases Nat.lt_or_ge (v.val + 1) (b + 1) with h | h
      · exact le_trans (ih (by omega) (by omega)) (hmono b (by omega))
      · rw [show b + 1 = v.val + 1 by omega]
  exact lt_of_lt_of_le hq1.2 (mono numR (by omega) le_rfl)

/-- The phase-independent part of the shape. -/
theorem sr2ltm_shape (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
    (F : Sr2lcFrame numR numJ nPv) (rd : Sr2lcRd numI w) (ξ ξ' : ℕ → ZMod (2 ^ w))
    (lab : Sr2ltmLab numR numJ nPv) (nP τ : ℕ) :
    let c := sr2ltmTup inst π F rd ξ lab nP τ
    let c' := sr2ltmTup inst π F rd ξ' lab nP τ
    c.pop = c'.pop ∧ c.sig = c'.sig ∧ c.cR = c'.cR ∧ c.cI = c'.cI ∧ c.cJ = c'.cJ ∧
      c.ti.capA = c'.ti.capA := by
  simp [sr2ltmTup, sr2ltmInst]

/-! ## Installed mass and candidates -/

/-- The donor preimages of one child cell, all keys together: the donor mass of its donors. -/
theorem sr2ltm_cell (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
    (F : Sr2lcFrame numR numJ nPv) (ξ : ℕ → ZMod (2 ^ w)) (lab : Sr2ltmLab numR numJ nPv)
    (τ ρ j' : ℕ) :
    ∑ l' ∈ sr2ltmL inst π F ξ lab τ ρ j', (sr2ltmLPre inst π F ξ lab τ ρ j' l').card =
      ∑ D ∈ sr2ltmDon inst π F lab τ ρ j', (inst.L D.1 D.2).card := by
  set P : Finset (Fin numR × Fin numJ × ZMod (2 ^ w)) := univ.filter fun q =>
    (q.1, q.2.1) ∈ sr2ltmDon inst π F lab τ ρ j' ∧ q.2.2 ∈ inst.L q.1 q.2.1 with hP
  have hfib : ∀ l', sr2ltmLPre inst π F ξ lab τ ρ j' l' =
      P.filter fun q => sr2ltmDk π F ξ lab τ ρ (q.1, q.2.1) q.2.2 = l' := by
    intro l'
    ext q
    simp [sr2ltmLPre, hP, and_assoc]
  simp_rw [hfib]
  rw [← card_eq_sum_card_fiberwise]
  · rw [← card_sigma]
    refine card_nbij' (fun q => ⟨(q.1, q.2.1), q.2.2⟩) (fun b => (b.1.1, b.1.2, b.2)) ?_ ?_ ?_ ?_
    · intro q hq
      simp only [hP, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hq
      simp only [coe_sigma, Set.mem_sigma_iff, mem_coe]
      exact ⟨hq.1, hq.2⟩
    · rintro ⟨D, l⟩ hb
      simp only [coe_sigma, Set.mem_sigma_iff, mem_coe] at hb
      simp only [hP, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      exact ⟨hb.1, hb.2⟩
    · intro q _; rfl
    · rintro ⟨D, l⟩ _; rfl
  · intro q hq
    have hq' : q ∈ P := hq
    simp only [hP, mem_filter, mem_univ, true_and] at hq'
    exact mem_biUnion.2 ⟨_, hq'.1, mem_image.2 ⟨q.2.2, hq'.2, rfl⟩⟩

/-- **The installed mass of a tuple**: the donor mass of its donors per child cell. -/
theorem sr2ltm_lMass (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
    (F : Sr2lcFrame numR numJ nPv) (rd : Sr2lcRd numI w) (ξ : ℕ → ZMod (2 ^ w))
    (lab : Sr2ltmLab numR numJ nPv) (nP τ : ℕ) :
    (sr2ltmTup inst π F rd ξ lab nP τ).lMass =
      ∑ ρ : Fin (lab.cR τ), ∑ j' : Fin (lab.cJ τ),
        ∑ D ∈ sr2ltmDon inst π F lab τ ρ.val j'.val, (inst.L D.1 D.2).card := by
  unfold Sr2Tup.lMass
  exact sum_congr rfl fun ρ _ => sum_congr rfl fun j' _ =>
    sr2ltm_cell inst π F ξ lab τ ρ.val j'.val

/-- The installed mass does not depend on the phases. -/
theorem sr2ltm_lMass_shape (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
    (F : Sr2lcFrame numR numJ nPv) (rd : Sr2lcRd numI w) (ξ ξ' : ℕ → ZMod (2 ^ w))
    (lab : Sr2ltmLab numR numJ nPv) (nP τ : ℕ) :
    (sr2ltmTup inst π F rd ξ lab nP τ).lMass = (sr2ltmTup inst π F rd ξ' lab nP τ).lMass := by
  rw [sr2ltm_lMass, sr2ltm_lMass]

/-- The labelled edge sets partition the edges of a tuple. -/
theorem sr2ltm_split (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
    (F : Sr2lcFrame numR numJ nPv) (lab : Sr2ltmLab numR numJ nPv)
    (hlab : Sr2ltmLabOK inst π F lab) (g : Sr2lcEdge numR numJ nPv → ℕ) (τ : ℕ) :
    ∑ ρ : Fin (lab.cR τ), ∑ j' : Fin (lab.cJ τ), ∑ x ∈ sr2ltmAt inst π F lab τ ρ.val j'.val, g x =
      ∑ x ∈ (sr2lcEdges inst π F).filter (fun x => lab.etup x = τ), g x := by
  set E := (sr2lcEdges inst π F).filter (fun x => lab.etup x = τ) with hE
  rw [← sum_fiberwise_of_maps_to (s := E) (t := range (lab.cR τ)) (g := lab.erow) (f := g)
    (fun x hx => by
      simp only [hE, mem_filter] at hx
      have := (hlab.lt x hx.1).2.1; rw [hx.2] at this; exact mem_range.2 this)]
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun ρ _ => ?_
  rw [← sum_fiberwise_of_maps_to (s := E.filter fun x => lab.erow x = ρ.val)
    (t := range (lab.cJ τ)) (g := lab.ename) (f := g)
    (fun x hx => by
      simp only [hE, mem_filter] at hx
      have := (hlab.lt x hx.1.1).2.2.1; rw [hx.1.2] at this; exact mem_range.2 this)]
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun j' _ => sum_congr ?_ fun _ _ => rfl
  ext x
  simp [sr2ltmAt, hE, and_assoc]

/-- At one child cell, each donor has at most `nLab τ` edges (one per label). -/
theorem sr2ltm_at_le (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
    (F : Sr2lcFrame numR numJ nPv) (lab : Sr2ltmLab numR numJ nPv)
    (hlab : Sr2ltmLabOK inst π F lab) (τ ρ j' : ℕ) :
    ∑ x ∈ sr2ltmAt inst π F lab τ ρ j', (inst.L x.1 x.2.1).card ≤
      lab.nLab τ * ∑ D ∈ sr2ltmDon inst π F lab τ ρ j', (inst.L D.1 D.2).card := by
  rw [← sum_fiberwise_of_maps_to (s := sr2ltmAt inst π F lab τ ρ j')
    (t := sr2ltmDon inst π F lab τ ρ j') (g := fun x => (x.1, x.2.1))
    (fun x hx => mem_image_of_mem _ hx), mul_sum]
  refine sum_le_sum fun D _ => ?_
  rw [sum_congr rfl fun x hx => (by rw [← (mem_filter.1 hx).2] :
    (inst.L x.1 x.2.1).card = (inst.L D.1 D.2).card), sum_const, smul_eq_mul]
  refine Nat.mul_le_mul_right _ ?_
  have hc := card_le_card_of_injOn (s := (sr2ltmAt inst π F lab τ ρ j').filter
      fun x => (x.1, x.2.1) = D) (t := range (lab.nLab τ)) lab.eg ?_ ?_
  · simpa using hc
  · intro x hx
    simp only [coe_filter, sr2ltmAt, mem_filter, Set.mem_ofPred_eq] at hx
    obtain ⟨⟨hx, hτ, -⟩, -⟩ := hx
    have := (hlab.lt x hx).2.2.2
    rw [hτ] at this
    exact mem_coe.2 (mem_range.2 this)
  · intro x hx x' hx' he
    simp only [coe_filter, sr2ltmAt, mem_filter, Set.mem_ofPred_eq] at hx hx'
    obtain ⟨⟨hx, hτ, hr, -⟩, hD⟩ := hx
    obtain ⟨⟨hx', hτ', hr', -⟩, hD'⟩ := hx'
    have hv := (hlab.dec x hx).1
    have hv' := (hlab.dec x' hx').1
    have hc := hlab.rcv x hx
    have hc' := hlab.rcv x' hx'
    rw [hτ, hr] at hv
    rw [hτ', hr', ← he] at hv'
    rw [hτ, hD] at hc
    rw [hτ', hD', ← he] at hc'
    have h1 : x.1 = x'.1 := (congrArg Prod.fst hD).trans (congrArg Prod.fst hD').symm
    have h2 : x.2.1 = x'.2.1 := (congrArg Prod.snd hD).trans (congrArg Prod.snd hD').symm
    exact Prod.ext h1 (Prod.ext h2 (Prod.ext (Option.some_injective _ (hv.symm.trans hv'))
      (hc.symm.trans hc')))

/-- **Candidates**: `cand τ ≤ capA · lMass`. -/
theorem sr2ltm_cand (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
    (F : Sr2lcFrame numR numJ nPv) (rd : Sr2lcRd numI w) (ξ : ℕ → ZMod (2 ^ w))
    (lab : Sr2ltmLab numR numJ nPv) (hlab : Sr2ltmLabOK inst π F lab) (nP τ : ℕ) :
    sr2lcCand inst π F rd lab.etup τ ≤
      (sr2ltmTup inst π F rd ξ lab nP τ).ti.capA * (sr2ltmTup inst π F rd ξ lab nP τ).lMass := by
  rw [sr2ltm_lMass]
  show _ ≤ sr2lvtCapA rd numR * lab.nLab τ * _
  unfold sr2lcCand
  calc ∑ x ∈ (sr2lcEdges inst π F).filter (fun x => lab.etup x = τ),
        (rd.eOff (x.2.2.1.val + 1) - rd.eOff x.2.2.1.val) * (inst.L x.1 x.2.1).card
      ≤ ∑ x ∈ (sr2lcEdges inst π F).filter (fun x => lab.etup x = τ),
          sr2lvtCapA rd numR * (inst.L x.1 x.2.1).card :=
        sum_le_sum fun x _ => Nat.mul_le_mul_right _
          (le_sup (f := fun v : Fin numR => rd.eOff (v.val + 1) - rd.eOff v.val)
            (mem_univ x.2.2.1))
    _ = sr2lvtCapA rd numR * ∑ ρ : Fin (lab.cR τ), ∑ j' : Fin (lab.cJ τ),
          ∑ x ∈ sr2ltmAt inst π F lab τ ρ.val j'.val, (inst.L x.1 x.2.1).card := by
        rw [← mul_sum, sr2ltm_split inst π F lab hlab]
    _ ≤ sr2lvtCapA rd numR * ∑ ρ : Fin (lab.cR τ), ∑ j' : Fin (lab.cJ τ),
          lab.nLab τ * ∑ D ∈ sr2ltmDon inst π F lab τ ρ.val j'.val, (inst.L D.1 D.2).card :=
        Nat.mul_le_mul_left _ (sum_le_sum fun ρ _ => sum_le_sum fun j' _ =>
          sr2ltm_at_le inst π F lab hlab τ ρ.val j'.val)
    _ = sr2lvtCapA rd numR * lab.nLab τ * ∑ ρ : Fin (lab.cR τ), ∑ j' : Fin (lab.cJ τ),
          ∑ D ∈ sr2ltmDon inst π F lab τ ρ.val j'.val, (inst.L D.1 D.2).card := by
        simp only [← mul_sum, mul_assoc]

/-! ## The fields of `Sr2lcFamOK` for a multi-receiver system -/

/-- **The tuple-system facts of a sound multi-receiver labelling** on the pool box (the
`Sr2lcFamOK` fields `shape`, `exact_cnt`, `exact_sum`, `etup_lt`, `inc`, `pre_ne`, `epre_lt`, and
`cand` up to `capA · lMass`). Exactness is at `Fin.castLE hPv a` (`= fam.box a`). -/
theorem sr2ltm_ok (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
    (F : Sr2lcFrame numR numJ nPv) (rd : Sr2lcRd numI w) (lab : Sr2ltmLab numR numJ nPv)
    (hlab : Sr2ltmLabOK inst π F lab) (hmono : ∀ v < numR, rd.eOff v ≤ rd.eOff (v + 1))
    {nP : ℕ} (hPv : nP ≤ nPv) :
    (∀ ξ, (sr2ltmTups inst π F rd ξ lab nP).map sr2lcShape =
      (sr2ltmTups inst π F rd sr2lcξ0 lab nP).map sr2lcShape) ∧
    (∀ ξ (v : Fin numR) (p : ℕ), rd.eOff v.val ≤ p → p < rd.eOff (v.val + 1) → ∀ a : Fin nP,
      sr2stFCnt (sr2ltmTups inst π F rd ξ lab nP) p a =
        (sr2lcFor inst π F ξ v (rd.eI p) (rd.eD p) (Fin.castLE hPv a)).card) ∧
    (∀ ξ (v : Fin numR) (p : ℕ), rd.eOff v.val ≤ p → p < rd.eOff (v.val + 1) → ∀ a : Fin nP,
      sr2stFSum (sr2ltmTups inst π F rd ξ lab nP) p a =
        ∑ q ∈ sr2lcFor inst π F ξ v (rd.eI p) (rd.eD p) (Fin.castLE hPv a), q.2.1.val) ∧
    (∀ x ∈ sr2lcEdges inst π F, lab.etup x < (sr2ltmTups inst π F rd sr2lcξ0 lab nP).length) ∧
    (∀ ξ τ (hτ : τ < (sr2ltmTups inst π F rd ξ lab nP).length) (w' : ℕ) (hw : w' ≤ w),
      ((sr2ltmTups inst π F rd ξ lab nP)[τ]).redI w' hw ≤
        sr2lcInc inst π F rd ξ lab.etup τ w' hw) ∧
    (∀ ξ, ∀ c ∈ sr2ltmTups inst π F rd ξ lab nP,
      (∀ ρ i' e, e ∈ c.ti.E ρ i' → (c.ePre ρ i' e).Nonempty) ∧
        (∀ ρ j' l, l ∈ c.ti.L ρ j' → (c.lPre ρ j' l).Nonempty)) ∧
    (∀ ξ, ∀ c ∈ sr2ltmTups inst π F rd ξ lab nP, ∀ ρ i' e, ∀ q ∈ c.ePre ρ i' e,
      q.1 < rd.eOff numR) ∧
    (∀ τ (hτ : τ < (sr2ltmTups inst π F rd sr2lcξ0 lab nP).length),
      sr2lcCand inst π F rd lab.etup τ ≤
        ((sr2ltmTups inst π F rd sr2lcξ0 lab nP)[τ]).ti.capA *
          ((sr2ltmTups inst π F rd sr2lcξ0 lab nP)[τ]).lMass) := by
  refine ⟨fun ξ => ?_,
    fun ξ v p h1 h2 a => sr2ltm_fCnt inst π F rd ξ lab hlab hmono hPv v p h1 h2 a,
    fun ξ v p h1 h2 a => sr2ltm_fSum inst π F rd ξ lab hlab hmono hPv v p h1 h2 a,
    fun x hx => by rw [sr2ltm_len]; exact (hlab.lt x hx).1, fun ξ τ hτ w' hw => ?_,
    fun ξ c hc => ?_, fun ξ c hc => ?_, fun τ hτ => ?_⟩
  · simp only [sr2ltmTups, List.map_map]
    refine List.map_congr_left fun τ _ => ?_
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := sr2ltm_shape inst π F rd ξ sr2lcξ0 lab nP τ
    simp only [Function.comp, sr2lcShape, h1, h2, h3, h4, h5, h6,
      sr2ltm_lMass_shape inst π F rd ξ sr2lcξ0 lab nP τ]
  · rw [sr2ltm_get]; exact (sr2ltm_redI inst π F rd ξ lab hlab nP τ w' hw).le
  · obtain ⟨τ, -, rfl⟩ := sr2ltm_mem inst π F rd ξ lab hc
    exact sr2ltm_pre_ne inst π F rd ξ lab nP τ
  · obtain ⟨τ, -, rfl⟩ := sr2ltm_mem inst π F rd ξ lab hc
    exact sr2ltm_epre_lt inst π F rd ξ lab hmono nP τ
  · rw [sr2ltm_get]; exact sr2ltm_cand inst π F rd sr2lcξ0 lab hlab nP τ

/-! ## The single-receiver case -/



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
# Shared-rows 2.8532298: tuple labels of the dense visible frame (`ModSr2LayVisKindLab`)

An edge joins a donor `(v', a₁ = π j)` of tag `λ₁` to a receiver `(v, a)` of tag `λ₂ ≠ λ₁` with the
same fixed and omitted words. Slots of the fixed word split, for the pair `(λ₁, λ₂)`, into
* crossing `xF = SF λ₁ \ SF λ₂` (donor source = receiver target),
* both-source `bF = SF λ₁ ∩ SF λ₂`,
* common targets `cF = range NF \ (SF λ₁ ∪ SF λ₂)`,
* `SF λ₂ \ SF λ₁` (donor target = receiver source),
and likewise for the omitted word. Labels:
* tuple `(λ₁, λ₂, z)`, with `z` = the word at the crossing slots (`zOf`);
* child row = the word at the common target slots + unused targets (`rowOf`);
* child name = slot + the word at the both-source slots + unused sources (`nmOf`).

Decoders: `vNum` rebuilds the receiving row from `(z, row)` (`vNum_eq`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- Bits of `x + 2^n y` with `x < 2^n`. -/
theorem sr2lvl_testBit_split {x n y : ℕ} (hx : x < 2 ^ n) (i : ℕ) :
    (x + 2 ^ n * y).testBit i = if i < n then x.testBit i else y.testBit (i - n) := by
  have hp : 0 < 2 ^ n := by positivity
  have h1 : (x + 2 ^ n * y) % 2 ^ n = x := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
  have h3 : (x + 2 ^ n * y) / 2 ^ n = y := by
    rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hx, zero_add]
  split_ifs with hi
  · have := Nat.testBit_mod_two_pow (x + 2 ^ n * y) n i
    rw [h1] at this
    simp [this, hi]
  · have := Nat.testBit_div_two_pow (n := n) (x + 2 ^ n * y) (i - n)
    rw [h3, show i - n + n = i by omega] at this
    exact this.symm

theorem sr2lvl_mod_split {x n y : ℕ} (hx : x < 2 ^ n) : (x + 2 ^ n * y) % 2 ^ n = x := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]

theorem sr2lvl_div_split {x n y : ℕ} (hx : x < 2 ^ n) : (x + 2 ^ n * y) / 2 ^ n = y := by
  rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hx, zero_add]

/-- `x + 2^n y < 2^n (Y + 1)` for `x < 2^n`, `y ≤ Y`. -/
theorem sr2lvl_split_lt {x n y Y : ℕ} (hx : x < 2 ^ n) (hy : y ≤ Y) :
    x + 2 ^ n * y < 2 ^ n * (Y + 1) := by
  calc x + 2 ^ n * y < 2 ^ n + 2 ^ n * y := by omega
    _ = 2 ^ n * (y + 1) := by ring
    _ ≤ 2 ^ n * (Y + 1) := Nat.mul_le_mul_left _ (by omega)

namespace Sr2lvgPar

variable (g : Sr2lvgPar)

/-! ## 1. Slot classes of a tag pair -/

def xF (l₁ l₂ : ℕ) : Finset ℕ := g.SF l₁ \ g.SF l₂
def xO (l₁ l₂ : ℕ) : Finset ℕ := g.SO l₁ \ g.SO l₂
def bF (l₁ l₂ : ℕ) : Finset ℕ := g.SF l₁ ∩ g.SF l₂
def bO (l₁ l₂ : ℕ) : Finset ℕ := g.SO l₁ ∩ g.SO l₂
def cF (l₁ l₂ : ℕ) : Finset ℕ := range g.NF \ (g.SF l₁ ∪ g.SF l₂)
def cO (l₁ l₂ : ℕ) : Finset ℕ := range g.NO \ (g.SO l₁ ∪ g.SO l₂)

/-- Crossing count of a tag pair (both words). -/
def sigma (l₁ l₂ : ℕ) : ℕ := (g.xF l₁ l₂).card + (g.xO l₁ l₂).card

/-! ## 2. Labels -/

/-- Crossing word: the receiver's bits at the crossing slots. -/
def zOf (l₁ l₂ v a : ℕ) : ℕ :=
  sr2lvgPack (g.xF l₁ l₂) (g.fw l₂ v a) +
    2 ^ (g.xF l₁ l₂).card * sr2lvgPack (g.xO l₁ l₂) (g.ow l₂ v a)

/-- Child row: the receiver's bits at the common target slots, then its unused targets. -/
def rowOf (l₁ l₂ v a : ℕ) : ℕ :=
  sr2lvgPack (g.cF l₁ l₂) (g.fw l₂ v a) + 2 ^ (g.cF l₁ l₂).card *
    (sr2lvgPack (g.cO l₁ l₂) (g.ow l₂ v a) + 2 ^ (g.cO l₁ l₂).card * g.unT v)

/-- Child name without the slot: the donor's bits at the both-source slots, then its unused
sources. -/
def nmOf (l₁ l₂ v' a₁ : ℕ) : ℕ :=
  sr2lvgPack (g.bF l₁ l₂) (g.fw l₁ v' a₁) + 2 ^ (g.bF l₁ l₂).card *
    (sr2lvgPack (g.bO l₁ l₂) (g.ow l₁ v' a₁) + 2 ^ (g.bO l₁ l₂).card * g.unS a₁)

/-- The valid tuples: ordered pairs of distinct tags with a crossing word. -/
def trips : List (ℕ × ℕ × ℕ) :=
  (List.range (2 ^ g.nK)).flatMap fun l₁ => (List.range (2 ^ g.nK)).flatMap fun l₂ =>
    if l₁ = l₂ then [] else (List.range (2 ^ g.sigma l₁ l₂)).map fun z => (l₁, l₂, z)

theorem mem_trips {l₁ l₂ z : ℕ} : (l₁, l₂, z) ∈ g.trips ↔
    l₁ < 2 ^ g.nK ∧ l₂ < 2 ^ g.nK ∧ l₁ ≠ l₂ ∧ z < 2 ^ g.sigma l₁ l₂ := by
  simp only [trips, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨a, ha, b, hb, h⟩
    split_ifs at h with hab
    · simp at h
    · simp only [List.mem_map, List.mem_range, Prod.mk.injEq] at h
      obtain ⟨z', hz, rfl, rfl, rfl⟩ := h
      exact ⟨ha, hb, hab, hz⟩
  · rintro ⟨ha, hb, hab, hz⟩
    refine ⟨l₁, ha, l₂, hb, ?_⟩
    rw [if_neg hab]
    exact List.mem_map.2 ⟨z, List.mem_range.2 hz, rfl⟩

theorem zOf_lt (l₁ l₂ v a : ℕ) : g.zOf l₁ l₂ v a < 2 ^ g.sigma l₁ l₂ := by
  unfold zOf sigma
  rw [pow_add]
  exact sr2lvl_split_lt (sr2lvg_pack_lt _ _)
    (Nat.le_sub_one_of_lt (sr2lvg_pack_lt _ _)) |>.trans_le (by
      rw [Nat.sub_add_cancel (Nat.one_le_two_pow)])

/-- Number of child rows of a tag pair. -/
def nRowP (numR l₁ l₂ : ℕ) : ℕ :=
  2 ^ (g.cF l₁ l₂).card * (2 ^ (g.cO l₁ l₂).card * (g.unT numR + 1))

theorem rowOf_lt {numR v : ℕ} (l₁ l₂ a : ℕ) (hv : v < numR) :
    g.rowOf l₁ l₂ v a < g.nRowP numR l₁ l₂ := by
  have h3 : g.unT v ≤ g.unT numR := Nat.div_le_div_right hv.le
  have hin := sr2lvl_split_lt (sr2lvg_pack_lt (g.cO l₁ l₂) (g.ow l₂ v a)) h3
  unfold rowOf nRowP
  exact sr2lvl_split_lt (sr2lvg_pack_lt _ _) (Nat.le_sub_one_of_lt hin) |>.trans_le (by
    rw [Nat.sub_add_cancel (by omega)])

/-- Number of child names (without slot) of a tag pair. -/
def nNmP (nP l₁ l₂ : ℕ) : ℕ :=
  2 ^ (g.bF l₁ l₂).card * (2 ^ (g.bO l₁ l₂).card * (g.unS nP + 1))

theorem nmOf_lt {nP a₁ : ℕ} (l₁ l₂ v' : ℕ) (ha : a₁ < nP) :
    g.nmOf l₁ l₂ v' a₁ < g.nNmP nP l₁ l₂ := by
  have h3 : g.unS a₁ ≤ g.unS nP := Nat.div_le_div_right ha.le
  have hin := sr2lvl_split_lt (sr2lvg_pack_lt (g.bO l₁ l₂) (g.ow l₁ v' a₁)) h3
  unfold nmOf nNmP
  exact sr2lvl_split_lt (sr2lvg_pack_lt _ _) (Nat.le_sub_one_of_lt hin) |>.trans_le (by
    rw [Nat.sub_add_cancel (by omega)])

/-! ## 3. Decoders -/

/-- Receiver target bit `i` from the crossing word `z` and the child row `ρ`. -/
def vBit (l₁ l₂ z ρ i : ℕ) : Bool :=
  if i < g.MF then
    (if sr2lvgUnrank (range g.NF \ g.SF l₂) i ∈ g.SF l₁ then
      (z % 2 ^ (g.xF l₁ l₂).card).testBit
        (sr2lvgRank (g.xF l₁ l₂) (sr2lvgUnrank (range g.NF \ g.SF l₂) i))
    else ρ.testBit (sr2lvgRank (g.cF l₁ l₂) (sr2lvgUnrank (range g.NF \ g.SF l₂) i)))
  else if i < g.MF + g.MO then
    (if sr2lvgUnrank (range g.NO \ g.SO l₂) (i - g.MF) ∈ g.SO l₁ then
      (z / 2 ^ (g.xF l₁ l₂).card).testBit
        (sr2lvgRank (g.xO l₁ l₂) (sr2lvgUnrank (range g.NO \ g.SO l₂) (i - g.MF)))
    else (ρ / 2 ^ (g.cF l₁ l₂).card).testBit
        (sr2lvgRank (g.cO l₁ l₂) (sr2lvgUnrank (range g.NO \ g.SO l₂) (i - g.MF))))
  else false

/-- The receiving row rebuilt from `(z, ρ)`. -/
def vNum (l₁ l₂ z ρ : ℕ) : ℕ :=
  sr2lvgEnc (g.MF + g.MO) (g.vBit l₁ l₂ z ρ) +
    2 ^ (g.MF + g.MO) * (ρ / 2 ^ (g.cF l₁ l₂).card / 2 ^ (g.cO l₁ l₂).card)

/-- **The receiving row decodes.** -/
theorem vNum_eq (hOK : g.OK) (l₁ v a : ℕ) :
    g.vNum l₁ (g.tag a) (g.zOf l₁ (g.tag a) v a) (g.rowOf l₁ (g.tag a) v a) = v := by
  set l₂ := g.tag a with hl₂
  obtain ⟨hSF, hcF, hSO, hcO⟩ := hOK l₂
  have hcF' : (range g.NF \ g.SF l₂).card = g.MF := by
    rw [card_sdiff_of_subset hSF, card_range, hcF]; rfl
  have hcO' : (range g.NO \ g.SO l₂).card = g.MO := by
    rw [card_sdiff_of_subset hSO, card_range, hcO]; rfl
  have hz1 : g.zOf l₁ l₂ v a % 2 ^ (g.xF l₁ l₂).card = sr2lvgPack (g.xF l₁ l₂) (g.fw l₂ v a) :=
    sr2lvl_mod_split (sr2lvg_pack_lt _ _)
  have hz2 : g.zOf l₁ l₂ v a / 2 ^ (g.xF l₁ l₂).card = sr2lvgPack (g.xO l₁ l₂) (g.ow l₂ v a) :=
    sr2lvl_div_split (sr2lvg_pack_lt _ _)
  have hr2 : g.rowOf l₁ l₂ v a / 2 ^ (g.cF l₁ l₂).card =
      sr2lvgPack (g.cO l₁ l₂) (g.ow l₂ v a) + 2 ^ (g.cO l₁ l₂).card * g.unT v :=
    sr2lvl_div_split (sr2lvg_pack_lt _ _)
  have hr3 : g.rowOf l₁ l₂ v a / 2 ^ (g.cF l₁ l₂).card / 2 ^ (g.cO l₁ l₂).card = g.unT v := by
    rw [hr2]; exact sr2lvl_div_split (sr2lvg_pack_lt _ _)
  apply Nat.eq_of_testBit_eq
  intro i
  unfold vNum
  rw [hr3, sr2lvl_testBit_split (sr2lvg_enc_lt _ _), sr2lvg_enc_testBit]
  by_cases h1 : i < g.MF
  · have hi : i < g.MF + g.MO := by omega
    simp only [hi, decide_true, Bool.true_and, ite_true, vBit, h1]
    obtain ⟨hs, hrk⟩ := sr2lvg_unrank_mem (S := range g.NF \ g.SF l₂) (r := i) (by omega)
    set s := sr2lvgUnrank (range g.NF \ g.SF l₂) i
    have hs' := mem_sdiff.1 hs
    have hfw : g.fw l₂ v a s = v.testBit i := by
      simp only [fw, hs'.2, ite_false, hrk]
    split_ifs with h
    · rw [hz1, sr2lvg_pack_testBit (S := g.xF l₁ l₂) _ (mem_sdiff.2 ⟨h, hs'.2⟩), hfw]
    · have hc : s ∈ g.cF l₁ l₂ := mem_sdiff.2 ⟨hs'.1, by simp [h, hs'.2]⟩
      unfold rowOf
      rw [sr2lvl_testBit_split (sr2lvg_pack_lt _ _), if_pos (sr2lvg_rank_lt hc),
        sr2lvg_pack_testBit _ hc, hfw]
  by_cases h2 : i < g.MF + g.MO
  · simp only [h2, decide_true, Bool.true_and, ite_true, vBit, h1, ite_false]
    obtain ⟨hs, hrk⟩ := sr2lvg_unrank_mem (S := range g.NO \ g.SO l₂) (r := i - g.MF)
      (by omega)
    set s := sr2lvgUnrank (range g.NO \ g.SO l₂) (i - g.MF)
    have hs' := mem_sdiff.1 hs
    have how : g.ow l₂ v a s = v.testBit i := by
      simp only [ow, hs'.2, ite_false, hrk]
      rw [show g.MF + (i - g.MF) = i by omega]
    split_ifs with h
    · rw [hz2, sr2lvg_pack_testBit (S := g.xO l₁ l₂) _ (mem_sdiff.2 ⟨h, hs'.2⟩), how]
    · have hc : s ∈ g.cO l₁ l₂ := mem_sdiff.2 ⟨hs'.1, by simp [h, hs'.2]⟩
      rw [hr2, sr2lvl_testBit_split (sr2lvg_pack_lt _ _), if_pos (sr2lvg_rank_lt hc),
        sr2lvg_pack_testBit _ hc, how]
  · simp only [h2, decide_false, Bool.false_and, ite_false, unT, Nat.testBit_div_two_pow]
    rw [show i - (g.MF + g.MO) + (g.MF + g.MO) = i by omega]

/-- The receiving pool of donor `(v', a₁)` (tag `λ₁`) at receiver tag `λ₂`: tag `λ₂`, then the
donor's words read at `λ₂`'s source slots, then the donor's unused sources. -/
def recvPool (l₁ l₂ v' a₁ : ℕ) : ℕ :=
  l₂ + 2 ^ g.nK * (sr2lvgEnc g.FF (fun r => g.fw l₁ v' a₁ (sr2lvgUnrank (g.SF l₂) r)) +
    2 ^ g.FF * (sr2lvgEnc g.FO (fun r => g.ow l₁ v' a₁ (sr2lvgUnrank (g.SO l₂) r)) +
      2 ^ g.FO * g.unS a₁))

/-- **The receiving pool decodes** from the donor (same words and unused sources). -/
theorem recvPool_eq (hOK : g.OK) {l₁ v' a₁ v a : ℕ}
    (hw : ∀ s < g.NF, g.fw l₁ v' a₁ s = g.fw (g.tag a) v a s)
    (ho : ∀ s < g.NO, g.ow l₁ v' a₁ s = g.ow (g.tag a) v a s) (hu : g.unS a₁ = g.unS a) :
    g.recvPool l₁ (g.tag a) v' a₁ = a := by
  obtain ⟨hSF, hcF, hSO, hcO⟩ := hOK (g.tag a)
  apply Nat.eq_of_testBit_eq
  intro i
  unfold recvPool
  rw [sr2lvl_testBit_split (g.tag_lt a)]
  by_cases h1 : i < g.nK
  · rw [if_pos h1]
    simp [tag, Nat.testBit_mod_two_pow, h1]
  rw [if_neg h1, sr2lvl_testBit_split (sr2lvg_enc_lt _ _), sr2lvg_enc_testBit]
  by_cases h2 : i - g.nK < g.FF
  · rw [if_pos h2]
    obtain ⟨hs, hrk⟩ := sr2lvg_unrank_mem (S := g.SF (g.tag a)) (r := i - g.nK) (by omega)
    simp only [h2, decide_true, Bool.true_and]
    rw [hw _ (mem_range.1 (hSF hs))]
    simp only [fw, hs, ite_true, sbit, hrk]
    rw [show g.nK + (i - g.nK) = i by omega]
  rw [if_neg h2, sr2lvl_testBit_split (sr2lvg_enc_lt _ _), sr2lvg_enc_testBit]
  by_cases h3 : i - g.nK - g.FF < g.FO
  · rw [if_pos h3]
    obtain ⟨hs, hrk⟩ := sr2lvg_unrank_mem (S := g.SO (g.tag a)) (r := i - g.nK - g.FF)
      (by omega)
    simp only [h3, decide_true, Bool.true_and]
    rw [ho _ (mem_range.1 (hSO hs))]
    simp only [ow, hs, ite_true, sbit, hrk]
    rw [show g.nK + (g.FF + (i - g.nK - g.FF)) = i by omega]
  · rw [if_neg h3, hu]
    simp only [unS, Nat.testBit_div_two_pow]
    rw [show i - g.nK - g.FF - g.FO + (g.nK + g.FF + g.FO) = i by omega]

/-- Same bin: same fixed word and unused sources. -/
theorem bin_words {v₁ a₁ v₂ a₂ : ℕ} (hb : g.binN v₁ a₁ = g.binN v₂ a₂) :
    (∀ s < g.NF, g.fw (g.tag a₁) v₁ a₁ s = g.fw (g.tag a₂) v₂ a₂ s) ∧ g.unS a₁ = g.unS a₂ := by
  obtain ⟨hw, hu⟩ := sr2lvg_split (sr2lvg_enc_lt _ _) (sr2lvg_enc_lt _ _) hb
  exact ⟨fun s hs => sr2lvg_enc_eq hw hs, hu⟩

/-- Same row: same omitted word and unused targets. -/
theorem row_words {v₁ a₁ v₂ a₂ : ℕ} (hr : g.rowN v₁ a₁ = g.rowN v₂ a₂) :
    (∀ s < g.NO, g.ow (g.tag a₁) v₁ a₁ s = g.ow (g.tag a₂) v₂ a₂ s) ∧ g.unT v₁ = g.unT v₂ := by
  obtain ⟨hw, hu⟩ := sr2lvg_split (sr2lvg_enc_lt _ _) (sr2lvg_enc_lt _ _) hr
  exact ⟨fun s hs => sr2lvg_enc_eq hw hs, hu⟩

/-- Donor fixed source bit `r` from the crossing word `z` and the name `nm`. -/
def aFBit (l₁ l₂ z nm r : ℕ) : Bool :=
  if sr2lvgUnrank (g.SF l₁) r ∈ g.SF l₂ then
    nm.testBit (sr2lvgRank (g.bF l₁ l₂) (sr2lvgUnrank (g.SF l₁) r))
  else (z % 2 ^ (g.xF l₁ l₂).card).testBit (sr2lvgRank (g.xF l₁ l₂) (sr2lvgUnrank (g.SF l₁) r))

/-- Donor omitted source bit `r`. -/
def aOBit (l₁ l₂ z nm r : ℕ) : Bool :=
  if sr2lvgUnrank (g.SO l₁) r ∈ g.SO l₂ then
    (nm / 2 ^ (g.bF l₁ l₂).card).testBit (sr2lvgRank (g.bO l₁ l₂) (sr2lvgUnrank (g.SO l₁) r))
  else (z / 2 ^ (g.xF l₁ l₂).card).testBit (sr2lvgRank (g.xO l₁ l₂) (sr2lvgUnrank (g.SO l₁) r))

/-- The donor pool rebuilt from its tag, the crossing word and the name (without slot). -/
def aNum (l₁ l₂ z nm : ℕ) : ℕ :=
  l₁ % 2 ^ g.nK + 2 ^ g.nK * (sr2lvgEnc g.FF (g.aFBit l₁ l₂ z nm) +
    2 ^ g.FF * (sr2lvgEnc g.FO (g.aOBit l₁ l₂ z nm) +
      2 ^ g.FO * (nm / 2 ^ (g.bF l₁ l₂).card / 2 ^ (g.bO l₁ l₂).card)))

/-- **The donor pool decodes.** -/
theorem aNum_eq (hOK : g.OK) {v' a₁ v a : ℕ}
    (hw : ∀ s < g.NF, g.fw (g.tag a₁) v' a₁ s = g.fw (g.tag a) v a s)
    (ho : ∀ s < g.NO, g.ow (g.tag a₁) v' a₁ s = g.ow (g.tag a) v a s) :
    g.aNum (g.tag a₁) (g.tag a) (g.zOf (g.tag a₁) (g.tag a) v a)
      (g.nmOf (g.tag a₁) (g.tag a) v' a₁) = a₁ := by
  set l₁ := g.tag a₁ with hl₁
  set l₂ := g.tag a with hl₂
  obtain ⟨hSF, hcF, hSO, hcO⟩ := hOK l₁
  have hz1 : g.zOf l₁ l₂ v a % 2 ^ (g.xF l₁ l₂).card = sr2lvgPack (g.xF l₁ l₂) (g.fw l₂ v a) :=
    sr2lvl_mod_split (sr2lvg_pack_lt _ _)
  have hz2 : g.zOf l₁ l₂ v a / 2 ^ (g.xF l₁ l₂).card = sr2lvgPack (g.xO l₁ l₂) (g.ow l₂ v a) :=
    sr2lvl_div_split (sr2lvg_pack_lt _ _)
  have hn2 : g.nmOf l₁ l₂ v' a₁ / 2 ^ (g.bF l₁ l₂).card =
      sr2lvgPack (g.bO l₁ l₂) (g.ow l₁ v' a₁) + 2 ^ (g.bO l₁ l₂).card * g.unS a₁ :=
    sr2lvl_div_split (sr2lvg_pack_lt _ _)
  have hn3 : g.nmOf l₁ l₂ v' a₁ / 2 ^ (g.bF l₁ l₂).card / 2 ^ (g.bO l₁ l₂).card = g.unS a₁ := by
    rw [hn2]; exact sr2lvl_div_split (sr2lvg_pack_lt _ _)
  have htag : l₁ % 2 ^ g.nK = l₁ := Nat.mod_eq_of_lt (g.tag_lt a₁)
  apply Nat.eq_of_testBit_eq
  intro i
  unfold aNum
  rw [htag, hn3, sr2lvl_testBit_split (g.tag_lt a₁)]
  by_cases h1 : i < g.nK
  · rw [if_pos h1]
    simp [tag, Nat.testBit_mod_two_pow, h1]
  rw [if_neg h1, sr2lvl_testBit_split (sr2lvg_enc_lt _ _), sr2lvg_enc_testBit]
  by_cases h2 : i - g.nK < g.FF
  · rw [if_pos h2]
    simp only [h2, decide_true, Bool.true_and, aFBit]
    obtain ⟨hs, hrk⟩ := sr2lvg_unrank_mem (S := g.SF l₁) (r := i - g.nK) (by omega)
    set s := sr2lvgUnrank (g.SF l₁) (i - g.nK)
    have hfw : g.fw l₁ v' a₁ s = a₁.testBit i := by
      simp only [fw, hs, ite_true, sbit, hrk]
      rw [show g.nK + (i - g.nK) = i by omega]
    split_ifs with h
    · have hb : s ∈ g.bF l₁ l₂ := mem_inter.2 ⟨hs, h⟩
      unfold nmOf
      rw [sr2lvl_testBit_split (sr2lvg_pack_lt _ _), if_pos (sr2lvg_rank_lt hb),
        sr2lvg_pack_testBit (S := g.bF l₁ l₂) _ hb, hfw]
    · have hx : s ∈ g.xF l₁ l₂ := mem_sdiff.2 ⟨hs, h⟩
      rw [hz1, sr2lvg_pack_testBit (S := g.xF l₁ l₂) _ hx, ← hw _ (mem_range.1 (hSF hs)), hfw]
  rw [if_neg h2, sr2lvl_testBit_split (sr2lvg_enc_lt _ _), sr2lvg_enc_testBit]
  by_cases h3 : i - g.nK - g.FF < g.FO
  · rw [if_pos h3]
    simp only [h3, decide_true, Bool.true_and, aOBit]
    obtain ⟨hs, hrk⟩ := sr2lvg_unrank_mem (S := g.SO l₁) (r := i - g.nK - g.FF) (by omega)
    set s := sr2lvgUnrank (g.SO l₁) (i - g.nK - g.FF)
    have how : g.ow l₁ v' a₁ s = a₁.testBit i := by
      simp only [ow, hs, ite_true, sbit, hrk]
      rw [show g.nK + (g.FF + (i - g.nK - g.FF)) = i by omega]
    split_ifs with h
    · have hb : s ∈ g.bO l₁ l₂ := mem_inter.2 ⟨hs, h⟩
      rw [hn2, sr2lvl_testBit_split (sr2lvg_pack_lt _ _), if_pos (sr2lvg_rank_lt hb),
        sr2lvg_pack_testBit (S := g.bO l₁ l₂) _ hb, how]
    · have hx : s ∈ g.xO l₁ l₂ := mem_sdiff.2 ⟨hs, h⟩
      rw [hz2, sr2lvg_pack_testBit (S := g.xO l₁ l₂) _ hx, ← ho _ (mem_range.1 (hSO hs)), how]
  · rw [if_neg h3]
    simp only [unS, Nat.testBit_div_two_pow]
    rw [show i - g.nK - g.FF - g.FO + (g.nK + g.FF + g.FO) = i by omega]

end Sr2lvgPar

/-! ## 4. The labelling of the dense visible frame -/

theorem sr2lvl_find {n : ℕ} (p : Fin n → Bool) (j j₀ : Fin n) (hj : p j = true)
    (huniq : ∀ k, p k = true → k = j) : ((List.finRange n).find? p).getD j₀ = j := by
  cases h : (List.finRange n).find? p with
  | none =>
    rw [List.find?_eq_none] at h
    exact absurd hj (by simpa using h j (List.mem_finRange j))
  | some k => exact huniq k (List.find?_some h)

/-- The tuple at index `τ`. -/
def sr2lvlTrip (g : Sr2lvgPar) (τ : ℕ) : ℕ × ℕ × ℕ := g.trips.getD τ (0, 0, 0)

/-- **The labelling** of the dense visible frame (`sigOf λ₁ λ₂`: the crossing counts per block;
`v₀, j₀`: defaults). -/
def sr2lvlLab (g : Sr2lvgPar) (sigOf : ℕ → ℕ → List ℕ) {numR numJ nP : ℕ}
    (π : Fin numJ → Fin nP) (v₀ : Fin numR) (j₀ : Fin numJ) : Sr2lvtLab numR numJ nP where
  nT := g.trips.length
  pop _ := 0
  sig τ := sigOf (sr2lvlTrip g τ).1 (sr2lvlTrip g τ).2.1
  cR τ := g.nRowP numR (sr2lvlTrip g τ).1 (sr2lvlTrip g τ).2.1
  cJ τ := sr2lvgSL numJ nP * g.nNmP nP (sr2lvlTrip g τ).1 (sr2lvlTrip g τ).2.1
  etup x := g.trips.idxOf (g.tag (π x.2.1).val, g.tag x.2.2.2.val,
    g.zOf (g.tag (π x.2.1).val) (g.tag x.2.2.2.val) x.2.2.1.val x.2.2.2.val)
  erow x := g.rowOf (g.tag (π x.2.1).val) (g.tag x.2.2.2.val) x.2.2.1.val x.2.2.2.val
  ename x := x.2.1.val / nP + sr2lvgSL numJ nP *
    g.nmOf (g.tag (π x.2.1).val) (g.tag x.2.2.2.val) x.1.val (π x.2.1).val
  vOf τ ρ := if h : g.vNum (sr2lvlTrip g τ).1 (sr2lvlTrip g τ).2.1 (sr2lvlTrip g τ).2.2 ρ < numR
    then ⟨_, h⟩ else v₀
  jOf τ j' := ((List.finRange numJ).find? fun j => decide ((π j).val =
      g.aNum (sr2lvlTrip g τ).1 (sr2lvlTrip g τ).2.1 (sr2lvlTrip g τ).2.2
        (j' / sr2lvgSL numJ nP) ∧ j.val / nP = j' % sr2lvgSL numJ nP)).getD j₀
  rp τ D := if h : g.recvPool (sr2lvlTrip g τ).1 (sr2lvlTrip g τ).2.1 D.1.val (π D.2).val < nP
    then some ⟨_, h⟩ else none

/-- **The labels are sound** on the edges of the dense visible frame. -/
theorem sr2lvl_lab_ok {numR numI numJ w nP : ℕ}
    (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP) (g : Sr2lvgPar) (hOK : g.OK)
    (ent : List IncFactor × ℕ) (t : ℕ) (sigOf : ℕ → ℕ → List ℕ) (v₀ : Fin numR) (j₀ : Fin numJ)
    (hdec : ∀ j j' : Fin numJ, π j = π j' → j.val / nP = j'.val / nP → j = j') :
    Sr2lvtLabOK inst π (sr2lvgFrame g ent t (numR := numR) π) (sr2lvlLab g sigOf π v₀ j₀) ∧
      Sr2lvtRpOK inst π (sr2lvgFrame g ent t (numR := numR) π) (sr2lvlLab g sigOf π v₀ j₀) := by
  have key : ∀ x ∈ sr2lcEdges inst π (sr2lvgFrame g ent t (numR := numR) π),
      (sr2lvlLab g sigOf π v₀ j₀).etup x < (sr2lvlLab g sigOf π v₀ j₀).nT ∧
      sr2lvlTrip g ((sr2lvlLab g sigOf π v₀ j₀).etup x) =
        (g.tag (π x.2.1).val, g.tag x.2.2.2.val,
          g.zOf (g.tag (π x.2.1).val) (g.tag x.2.2.2.val) x.2.2.1.val x.2.2.2.val) ∧
      (∀ s < g.NF, g.fw (g.tag (π x.2.1).val) x.1.val (π x.2.1).val s =
        g.fw (g.tag x.2.2.2.val) x.2.2.1.val x.2.2.2.val s) ∧
      (∀ s < g.NO, g.ow (g.tag (π x.2.1).val) x.1.val (π x.2.1).val s =
        g.ow (g.tag x.2.2.2.val) x.2.2.1.val x.2.2.2.val s) ∧
      g.unS (π x.2.1).val = g.unS x.2.2.2.val := by
    intro x hx
    simp only [sr2lcEdges, mem_filter, mem_univ, true_and] at hx
    obtain ⟨-, hne, hb, hr⟩ := hx
    have hb' : g.binN x.1.val (π x.2.1).val = g.binN x.2.2.1.val x.2.2.2.val :=
      congrArg Fin.val hb
    have hr' : g.rowN x.1.val (π x.2.1).val = g.rowN x.2.2.1.val x.2.2.2.val :=
      congrArg Fin.val hr
    have htne : g.tag (π x.2.1).val ≠ g.tag x.2.2.2.val := by
      intro ht
      obtain ⟨ha, hv⟩ := g.point_eq hOK hb' hr' ht
      exact hne (Prod.ext (Fin.ext hv) (Fin.ext ha))
    have hmem : (g.tag (π x.2.1).val, g.tag x.2.2.2.val,
        g.zOf (g.tag (π x.2.1).val) (g.tag x.2.2.2.val) x.2.2.1.val x.2.2.2.val) ∈ g.trips :=
      g.mem_trips.2 ⟨g.tag_lt _, g.tag_lt _, htne, g.zOf_lt _ _ _ _⟩
    have hlt := List.idxOf_lt_length_iff.2 hmem
    obtain ⟨hw, hu⟩ := g.bin_words hb'
    obtain ⟨ho, -⟩ := g.row_words hr'
    refine ⟨hlt, ?_, hw, ho, hu⟩
    simp only [sr2lvlTrip, sr2lvlLab, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
      Option.getD_some, List.getElem_idxOf]
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨hlt, htrip, hw, ho, hu⟩ := key x hx
    refine ⟨hlt, ?_, ?_, ?_, ?_⟩
    · simp only [sr2lvlLab] at htrip ⊢
      rw [htrip]
      exact g.rowOf_lt _ _ _ x.2.2.1.2
    · simp only [sr2lvlLab] at htrip ⊢
      rw [htrip]
      have h1 := sr2lvg_slot_lt (nP := nP) x.2.1
      have h2 := g.nmOf_lt (g.tag (π x.2.1).val) (g.tag x.2.2.2.val) x.1.val (π x.2.1).2
      calc _ < sr2lvgSL numJ nP + sr2lvgSL numJ nP *
            g.nmOf (g.tag (π x.2.1).val) (g.tag x.2.2.2.val) x.1.val (π x.2.1).val := by omega
        _ = sr2lvgSL numJ nP *
            (g.nmOf (g.tag (π x.2.1).val) (g.tag x.2.2.2.val) x.1.val (π x.2.1).val + 1) := by
          ring
        _ ≤ _ := Nat.mul_le_mul_left _ h2
    · simp only [sr2lvlLab] at htrip ⊢
      rw [htrip]
      simp only
      rw [g.vNum_eq hOK]
      simp [x.2.2.1.2]
    · simp only [sr2lvlLab] at htrip ⊢
      rw [htrip]
      simp only
      have hSL : 0 < sr2lvgSL numJ nP := Nat.succ_pos _
      have hs := sr2lvg_slot_lt (nP := nP) x.2.1
      have e1 : (x.2.1.val / nP + sr2lvgSL numJ nP *
          g.nmOf (g.tag (π x.2.1).val) (g.tag x.2.2.2.val) x.1.val (π x.2.1).val) /
            sr2lvgSL numJ nP =
          g.nmOf (g.tag (π x.2.1).val) (g.tag x.2.2.2.val) x.1.val (π x.2.1).val := by
        rw [Nat.add_mul_div_left _ _ hSL, Nat.div_eq_of_lt hs, zero_add]
      have e2 : (x.2.1.val / nP + sr2lvgSL numJ nP *
          g.nmOf (g.tag (π x.2.1).val) (g.tag x.2.2.2.val) x.1.val (π x.2.1).val) %
            sr2lvgSL numJ nP = x.2.1.val / nP := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]
      rw [e1, e2, g.aNum_eq hOK hw ho]
      refine sr2lvl_find _ x.2.1 j₀ (by simp) fun k hk => ?_
      simp only [decide_eq_true_eq] at hk
      exact hdec k x.2.1 (Fin.ext hk.1) hk.2
  · obtain ⟨-, htrip, hw, ho, hu⟩ := key x hx
    simp only [sr2lvlLab] at htrip ⊢
    rw [htrip]
    simp only
    rw [g.recvPool_eq hOK hw ho hu]
    simp [x.2.2.2.2]

/-- **Key classes** of the dense visible frame: at most one point per tag (`keycls`). -/
theorem sr2lvl_keycls {numR numJ nP : ℕ} (π : Fin numJ → Fin nP) (g : Sr2lvgPar) (hOK : g.OK)
    (ent : List IncFactor × ℕ) (t : ℕ) (D : Fin numR × Fin nP) :
    (univ.filter fun P : Fin numR × Fin nP =>
      (sr2lvgFrame g ent t (numR := numR) π).bin P = (sr2lvgFrame g ent t π).bin D ∧
        (sr2lvgFrame g ent t (numR := numR) π).row P = (sr2lvgFrame g ent t π).row D).card ≤
      2 ^ g.nK := by
  calc _ ≤ (range (2 ^ g.nK)).card := by
        refine card_le_card_of_injOn (fun P => g.tag P.2.val) (fun P _ => ?_) ?_
        · exact mem_coe.2 (mem_range.2 (g.tag_lt _))
        · intro P hP Q hQ h
          simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hP hQ
          have hb : g.binN P.1.val P.2.val = g.binN Q.1.val Q.2.val :=
            congrArg Fin.val (hP.1.trans hQ.1.symm)
          have hr : g.rowN P.1.val P.2.val = g.rowN Q.1.val Q.2.val :=
            congrArg Fin.val (hP.2.trans hQ.2.symm)
          obtain ⟨ha, hv⟩ := g.point_eq hOK hb hr h
          exact Prod.ext (Fin.ext hv) (Fin.ext ha)
    _ = 2 ^ g.nK := card_range _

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
# W16(d) nested kind: the nested labelling (`ModSr2LayNestedKindTupLab`)

Nested item 3 (tuples), part 3. Prefix `sr2lnkt`.

Frame: `F = sr2lnkfFrame (Γ.addr t numR numJ nP nPv π fp) Γ.phis` (for the instance,
`sr2lnkdFrame`). Two points share a key iff they have the same physical words
(`sr2lnkt_key_iff`). So an edge is a donor `D` and a receiver tag `λ' ≠ tag D`; the receiving
point is decoded from `D`'s bits at `λ'` (ModSr2LayNestedKindTupRec).

**Family structure** (`Sr2lnktFS`, abstract here, instantiated from the digit split): the family
word `fam λ`, individual index `ind λ < nInd`, the tag `mk κ g` of individual `g` of family `κ`,
and the outside envelope `env κ ⊇ targets of every tag of family κ` (`Sr2lnktFSOK`).

**Tuples** `(b, λ, κ, z)` (`sr2lnktTrips`, indexed by position):
* inside `b = false`: `κ = λ'` with `fam λ' = fam λ`, `λ' ≠ λ`; envelope `Q = targets(λ')`;
* outside `b = true`: `κ = fam λ' ≠ fam λ`; `Q = env κ`; labels `g < nInd` (receiving
  individuals);
* `z` = the donor's bits on `Q ∖ P` (`P = targets(λ)`).
* Child row: the donor's bits on `Q ∩ P` and the row overflow.
* Child name: the slot, the pool overflow, and the donor's bits on the real non-`P`, non-`Q`
  positions.
* Crossing count of L-block `g`: `|(P ∖ Q) ∩ block g|`.
* Union mode in every tuple. Class `tag + PA · row` (= the frame class).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- **Family structure** on tag words, with the outside envelopes. -/
structure Sr2lnktFS {ent : List IncFactor × ℕ} (Γ : Sr2lnklGeo ent) where
  fam : ℕ → ℕ
  ind : ℕ → ℕ
  nInd : ℕ
  mkT : ℕ → ℕ → ℕ
  env : ℕ → Finset ℕ

/-- Soundness of a family structure (at power `t` and digit permutations `fp`). -/
structure Sr2lnktFSOK {ent : List IncFactor × ℕ} (Γ : Sr2lnklGeo ent) (t : ℕ)
    (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))) (Y : Sr2lnktFS Γ) : Prop where
  mk_tag : ∀ a, Y.mkT (Y.fam (Γ.tag t a)) (Y.ind (Γ.tag t a)) = Γ.tag t a
  ind_lt : ∀ a, Y.ind (Γ.tag t a) < Y.nInd
  tag_mk : ∀ a, ∀ g < Y.nInd,
    Γ.tag t (Y.mkT (Y.fam (Γ.tag t a)) g) = Y.mkT (Y.fam (Γ.tag t a)) g
  fam_mk : ∀ a, ∀ g < Y.nInd, Y.fam (Y.mkT (Y.fam (Γ.tag t a)) g) = Y.fam (Γ.tag t a)
  ind_mk : ∀ a, ∀ g < Y.nInd, Y.ind (Y.mkT (Y.fam (Γ.tag t a)) g) = g
  env_sub : ∀ a, Γ.nktTgt fp t (Γ.tag t a) ⊆ Y.env (Y.fam (Γ.tag t a))

section Lab

variable {ent : List IncFactor × ℕ} (Γ : Sr2lnklGeo ent) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))) (Y : Sr2lnktFS Γ)

/-! ## 1. Sets of a tuple -/

/-- The receiving envelope `Q`. -/
def sr2lnktQ (b : Bool) (κ : ℕ) : Finset ℕ := if b then Y.env κ else Γ.nktTgt fp t κ

/-- `Q ∖ P`: the tuple bits `z`. -/
def sr2lnktZS (b : Bool) (l κ : ℕ) : Finset ℕ := sr2lnktQ Γ t fp Y b κ \ Γ.nktTgt fp t l

/-- `Q ∩ P`: the child row bits. -/
def sr2lnktRS (b : Bool) (l κ : ℕ) : Finset ℕ := sr2lnktQ Γ t fp Y b κ ∩ Γ.nktTgt fp t l

/-- Real positions outside `P` and `Q`: the child name bits. -/
def sr2lnktNS (b : Bool) (l κ : ℕ) : Finset ℕ :=
  (Γ.nktReal t \ Γ.nktTgt fp t l) \ sr2lnktQ Γ t fp Y b κ

/-! ## 2. The tuple list -/

/-- Tag words below `PA`. -/
def sr2lnktTags : List ℕ := (List.range (Γ.PA t)).filter fun x => Γ.tag t x == x

/-- Population flag and key of a pair `(λ, λ')`. -/
def sr2lnktB (l l' : ℕ) : Bool := decide (Y.fam l' ≠ Y.fam l)
def sr2lnktK (l l' : ℕ) : ℕ := if sr2lnktB Γ Y l l' then Y.fam l' else l'

/-- The pairs `(b, λ, κ)`: inside then outside. -/
def sr2lnktPairs : List (Bool × ℕ × ℕ) :=
  ((sr2lnktTags Γ t).flatMap fun l =>
    ((sr2lnktTags Γ t).filter fun l' => Y.fam l' == Y.fam l && l' != l).map fun l' =>
      (false, l, l')) ++
  ((sr2lnktTags Γ t).flatMap fun l =>
    (((sr2lnktTags Γ t).map Y.fam).dedup.filter fun κ => κ != Y.fam l).map fun κ =>
      (true, l, κ))

/-- The tuple of an edge with donor tag `l`, receiving tag `l'` and donor bits `f`. -/
def sr2lnktTupOf (l l' : ℕ) (f : ℕ → Bool) : Bool × ℕ × ℕ × ℕ :=
  (sr2lnktB Γ Y l l', l, sr2lnktK Γ Y l l',
    sr2lvgPack (sr2lnktZS Γ t fp Y (sr2lnktB Γ Y l l') l (sr2lnktK Γ Y l l')) f)

/-- Computable enumeration of the edges `sr2lcEdges inst π F`. -/
def sr2lnktEdgeL {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nPv) (F : Sr2lcFrame numR numJ nPv) : List (Sr2lcEdge numR numJ nPv) :=
  (List.finRange numR ×ˢ (List.finRange numJ ×ˢ (List.finRange numR ×ˢ List.finRange nPv))).filter
    fun x => decide ((inst.L x.1 x.2.1).Nonempty ∧ (x.1, π x.2.1) ≠ (x.2.2.1, x.2.2.2) ∧
      F.bin (x.1, π x.2.1) = F.bin (x.2.2.1, x.2.2.2) ∧
      F.row (x.1, π x.2.1) = F.row (x.2.2.1, x.2.2.2))

/-- The tuple of an edge `x`. -/
def sr2lnktEdgeT {numR numJ nPv : ℕ} (π : Fin numJ → Fin nPv) (x : Sr2lcEdge numR numJ nPv) :
    Bool × ℕ × ℕ × ℕ :=
  sr2lnktTupOf Γ t fp Y (Γ.tag t (π x.2.1).val) (Γ.tag t x.2.2.2.val)
    (Γ.nktBit fp t x.1.val (π x.2.1).val)

/-- Lexicographic order on tuples (`false < true`). -/
def sr2lnktLe (a b : Bool × ℕ × ℕ × ℕ) : Bool :=
  if a.1 ≠ b.1 then !a.1 else if a.2.1 ≠ b.2.1 then decide (a.2.1 < b.2.1)
  else if a.2.2.1 ≠ b.2.2.1 then decide (a.2.2.1 < b.2.2.1) else decide (a.2.2.2 ≤ b.2.2.2)

/-- **The tuples** `(b, λ, κ, z)`: the occurring ones, sorted and deduplicated (the image of
the edges under `sr2lnktEdgeT`). -/
def sr2lnktTrips {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nPv) (F : Sr2lcFrame numR numJ nPv) : List (Bool × ℕ × ℕ × ℕ) :=
  (((sr2lnktEdgeL inst π F).map (sr2lnktEdgeT Γ t fp Y π)).mergeSort sr2lnktLe).dedup

theorem sr2lnkt_tag_mem (a : ℕ) : Γ.tag t a ∈ sr2lnktTags Γ t := by
  simp [sr2lnktTags, Γ.tag_lt, Γ.nkt_tag_tag]

section Trips

variable {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w)
  (π : Fin numJ → Fin nPv) (F : Sr2lcFrame numR numJ nPv)

theorem sr2lnkt_edgeL_mem {x : Sr2lcEdge numR numJ nPv} :
    x ∈ sr2lnktEdgeL inst π F ↔ x ∈ sr2lcEdges inst π F := by
  obtain ⟨a, b, c, d⟩ := x
  simp only [sr2lnktEdgeL, sr2lcEdges, List.mem_filter, List.mem_product, List.mem_finRange,
    and_self, decide_eq_true_eq, true_and, Finset.mem_filter, Finset.mem_univ]

theorem sr2lnkt_edgeL_nodup : (sr2lnktEdgeL inst π F).Nodup :=
  ((List.nodup_finRange _).product ((List.nodup_finRange _).product
    ((List.nodup_finRange _).product (List.nodup_finRange _)))).filter _

theorem sr2lnkt_edgeL_len : (sr2lnktEdgeL inst π F).length = (sr2lcEdges inst π F).card := by
  rw [← List.toFinset_card_of_nodup (sr2lnkt_edgeL_nodup inst π F)]
  congr 1
  ext x
  rw [List.mem_toFinset, sr2lnkt_edgeL_mem]

theorem sr2lnkt_trips_mem_iff {e : Bool × ℕ × ℕ × ℕ} :
    e ∈ sr2lnktTrips Γ t fp Y inst π F ↔
      ∃ x ∈ sr2lcEdges inst π F, sr2lnktEdgeT Γ t fp Y π x = e := by
  simp only [sr2lnktTrips, List.mem_dedup, List.mem_mergeSort, List.mem_map, sr2lnkt_edgeL_mem]

theorem sr2lnkt_trips_nodup : (sr2lnktTrips Γ t fp Y inst π F).Nodup := List.nodup_dedup _

/-- **Tuple count**: at most one tuple per edge. -/
theorem sr2lnkt_trips_len_le :
    (sr2lnktTrips Γ t fp Y inst π F).length ≤ (sr2lcEdges inst π F).card := by
  unfold sr2lnktTrips
  refine (List.dedup_sublist _).length_le.trans ?_
  rw [List.length_mergeSort, List.length_map, sr2lnkt_edgeL_len]

/-- **Every edge's tuple is listed.** -/
theorem sr2lnkt_trip_mem {x : Sr2lcEdge numR numJ nPv} (hx : x ∈ sr2lcEdges inst π F) :
    sr2lnktEdgeT Γ t fp Y π x ∈ sr2lnktTrips Γ t fp Y inst π F :=
  (sr2lnkt_trips_mem_iff Γ t fp Y inst π F).2 ⟨x, hx, rfl⟩

end Trips

/-! ## 3. The frame: keys are physical words -/

theorem sr2lnkt_fenc_congr {bs : List ℕ} {t pre pre' : ℕ} {dig dig' : ℕ → ℕ → ℕ}
    (hpre : pre = pre') (h : ∀ s < t, ∀ g < bs.length, dig s g = dig' s g) :
    sr2lnkfEnc bs t pre dig = sr2lnkfEnc bs t pre' dig' := by
  unfold sr2lnkfEnc sr2lnkfLow
  rw [hpre, sr2itEncD_congr fun s hs => sr2itEncS_congr bs fun j hj => h s hs j hj]

/-- **Two points share a key iff they have the same physical words.** -/
theorem sr2lnkt_key_iff {numR numJ nP nPv : ℕ} (π : Fin numJ → Fin nPv)
    (P Q : Fin numR × Fin nPv) :
    ((sr2lnkfFrame (Γ.addr t numR numJ nP nPv π fp) Γ.phis).bin P =
        (sr2lnkfFrame (Γ.addr t numR numJ nP nPv π fp) Γ.phis).bin Q ∧
      (sr2lnkfFrame (Γ.addr t numR numJ nP nPv π fp) Γ.phis).row P =
        (sr2lnkfFrame (Γ.addr t numR numJ nP nPv π fp) Γ.phis).row Q) ↔
      Γ.nktSame fp t P.1.val P.2.val Q.1.val Q.2.val := by
  set A := Γ.addr t numR numJ nP nPv π fp
  obtain ⟨hA, -, hC⟩ := sr2lnkf_prods ent
  obtain ⟨-, -, -, pA, -, pC⟩ := sr2lnkf_mixDims_pos ent.2 ent.1
  have pA' : 0 < (sr2lnkfA ent).prod := hA ▸ pA
  have pC' : 0 < (sr2lnkfC ent).prod := hC ▸ pC
  constructor
  · rintro ⟨hb, hr⟩
    have hb' : A.binN P = A.binN Q := congrArg Fin.val hb
    have hr' : A.rowN P = A.rowN Q := congrArg Fin.val hr
    obtain ⟨ho, hda⟩ := sr2lnkf_enc_inj pA' (A.acu_ok P) (A.acu_ok Q) hb'
    obtain ⟨hrp, hdc⟩ := sr2lnkf_enc_inj pC' (A.cu_ok P) (A.cu_ok Q) hr'
    exact Γ.nkt_same_of_key fp P.1.isLt Q.1.isLt ho hrp fun s hs g hg =>
      ⟨hda s hs g (by rw [sr2lnkf_lenA]; exact hg), hdc s hs g (by rw [sr2lnkf_lenC]; exact hg)⟩
  · intro hS
    obtain ⟨ho, hrp, hd⟩ := Γ.nkt_key_of_same fp (numR := numR) hS
    refine ⟨Fin.ext ?_, Fin.ext ?_⟩
    · show A.binN P = A.binN Q
      exact sr2lnkt_fenc_congr ho fun s hs g hg =>
        (hd s hs g (by rw [sr2lnkf_lenA] at hg; exact hg)).1
    · show A.rowN P = A.rowN Q
      exact sr2lnkt_fenc_congr hrp fun s hs g hg =>
        (hd s hs g (by rw [sr2lnkf_lenC] at hg; exact hg)).2

/-! ## 4. The labelling -/

/-- The tuple at index `τ`. -/
def sr2lnktTr {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nPv) (F : Sr2lcFrame numR numJ nPv) (τ : ℕ) : Bool × ℕ × ℕ × ℕ :=
  (sr2lnktTrips Γ t fp Y inst π F).getD τ (false, 0, 0, 0)

/-- Receiving tag word of label `g` (outside: individual `g` of family `κ`; inside: `κ`). -/
def sr2lnktRT (b : Bool) (κ g : ℕ) : ℕ := if b then Y.mkT κ g else κ

/-- The rebuilt donor bits from tuple bits `z`, child row `ρ` and name bits `nm`. -/
def sr2lnktF (b : Bool) (l κ z ρ nm : ℕ) (p : ℕ) : Bool :=
  if p ∈ sr2lnktRS Γ t fp Y b l κ then ρ.testBit (sr2lvgRank (sr2lnktRS Γ t fp Y b l κ) p)
  else if p ∈ sr2lnktZS Γ t fp Y b l κ then z.testBit (sr2lvgRank (sr2lnktZS Γ t fp Y b l κ) p)
  else if p ∈ sr2lnktNS Γ t fp Y b l κ then nm.testBit (sr2lvgRank (sr2lnktNS Γ t fp Y b l κ) p)
  else false

/-- Receiving row of label `g` at child row `ρ` of tuple `(b, l, κ, z)`. -/
def sr2lnktRow (b : Bool) (l κ z ρ g : ℕ) : ℕ :=
  Γ.nktRow fp t (sr2lnktRT Γ Y b κ g) (sr2lnktF Γ t fp Y b l κ z ρ 0)
    (ρ / 2 ^ (sr2lnktRS Γ t fp Y b l κ).card)

/-- Donor pool decoded from tuple `(b, l, κ, z)` and name bits `nm`, pool overflow `aov`. -/
def sr2lnktDP (b : Bool) (l κ z nm aov : ℕ) : ℕ :=
  Γ.nktPool fp t l (sr2lnktF Γ t fp Y b l κ z 0 nm) aov

/-- Crossing counts per L-block: `|(P ∖ Q) ∩ block j|`. -/
def sr2lnktSig (b : Bool) (l κ : ℕ) : List ℕ :=
  (List.range (sr2lnklG ent)).map fun j =>
    ((Γ.nktTgt fp t l \ sr2lnktQ Γ t fp Y b κ).filter fun p => Γ.nktG p = j).card

/-- Pool overflow range. -/
def sr2lnktAO (nPv : ℕ) : ℕ := nPv / Γ.PA t + 1

/-- **The nested labelling** (`pIn`, `pOut`: populations; `nP`: the pool count of the slot;
`F`: the frame whose edges give the tuples, for the instance `sr2lnkfFrame (Γ.addr …) Γ.phis`). -/
def sr2lnktLab {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nPv) (F : Sr2lcFrame numR numJ nPv) (pIn pOut nP : ℕ) :
    Sr2ltmLab numR numJ nPv where
  nT := (sr2lnktTrips Γ t fp Y inst π F).length
  pop τ := if (sr2lnktTr Γ t fp Y inst π F τ).1 then pOut else pIn
  sig τ := sr2lnktSig Γ t fp Y (sr2lnktTr Γ t fp Y inst π F τ).1 (sr2lnktTr Γ t fp Y inst π F τ).2.1
    (sr2lnktTr Γ t fp Y inst π F τ).2.2.1
  cR τ := 2 ^ (sr2lnktRS Γ t fp Y (sr2lnktTr Γ t fp Y inst π F τ).1 (sr2lnktTr Γ t fp Y inst π F τ).2.1
    (sr2lnktTr Γ t fp Y inst π F τ).2.2.1).card * (numR / Γ.PV t + 1)
  cJ τ := sr2lvgSL numJ nP * (sr2lnktAO Γ t nPv * 2 ^ (sr2lnktNS Γ t fp Y
    (sr2lnktTr Γ t fp Y inst π F τ).1 (sr2lnktTr Γ t fp Y inst π F τ).2.1 (sr2lnktTr Γ t fp Y inst π F τ).2.2.1).card)
  nLab τ := if (sr2lnktTr Γ t fp Y inst π F τ).1 then Y.nInd else 1
  un _ := true
  rcl τ ρ g := sr2lnktRT Γ Y (sr2lnktTr Γ t fp Y inst π F τ).1 (sr2lnktTr Γ t fp Y inst π F τ).2.2.1 g +
    Γ.PA t * sr2lnktRow Γ t fp Y (sr2lnktTr Γ t fp Y inst π F τ).1 (sr2lnktTr Γ t fp Y inst π F τ).2.1
      (sr2lnktTr Γ t fp Y inst π F τ).2.2.1 (sr2lnktTr Γ t fp Y inst π F τ).2.2.2 ρ g
  dcl _ _ _ := 0
  etup x := (sr2lnktTrips Γ t fp Y inst π F).idxOf (sr2lnktTupOf Γ t fp Y (Γ.tag t (π x.2.1).val)
    (Γ.tag t x.2.2.2.val) (Γ.nktBit fp t x.1.val (π x.2.1).val))
  erow x := sr2lvgPack (sr2lnktRS Γ t fp Y (sr2lnktB Γ Y (Γ.tag t (π x.2.1).val) (Γ.tag t x.2.2.2.val))
      (Γ.tag t (π x.2.1).val) (sr2lnktK Γ Y (Γ.tag t (π x.2.1).val) (Γ.tag t x.2.2.2.val)))
      (Γ.nktBit fp t x.1.val (π x.2.1).val) +
    2 ^ (sr2lnktRS Γ t fp Y (sr2lnktB Γ Y (Γ.tag t (π x.2.1).val) (Γ.tag t x.2.2.2.val))
      (Γ.tag t (π x.2.1).val) (sr2lnktK Γ Y (Γ.tag t (π x.2.1).val) (Γ.tag t x.2.2.2.val))).card *
      (x.1.val / Γ.PV t)
  ename x := x.2.1.val / nP + sr2lvgSL numJ nP * ((π x.2.1).val / Γ.PA t + sr2lnktAO Γ t nPv *
    sr2lvgPack (sr2lnktNS Γ t fp Y (sr2lnktB Γ Y (Γ.tag t (π x.2.1).val) (Γ.tag t x.2.2.2.val))
      (Γ.tag t (π x.2.1).val) (sr2lnktK Γ Y (Γ.tag t (π x.2.1).val) (Γ.tag t x.2.2.2.val)))
      (Γ.nktBit fp t x.1.val (π x.2.1).val))
  eg x := if sr2lnktB Γ Y (Γ.tag t (π x.2.1).val) (Γ.tag t x.2.2.2.val) then
    Y.ind (Γ.tag t x.2.2.2.val) else 0
  vOf τ ρ g := if h : sr2lnktRow Γ t fp Y (sr2lnktTr Γ t fp Y inst π F τ).1 (sr2lnktTr Γ t fp Y inst π F τ).2.1
      (sr2lnktTr Γ t fp Y inst π F τ).2.2.1 (sr2lnktTr Γ t fp Y inst π F τ).2.2.2 ρ g < numR then some ⟨_, h⟩
    else none
  jOf τ j' := (List.finRange numJ).find? fun j => decide ((π j).val =
      sr2lnktDP Γ t fp Y (sr2lnktTr Γ t fp Y inst π F τ).1 (sr2lnktTr Γ t fp Y inst π F τ).2.1
        (sr2lnktTr Γ t fp Y inst π F τ).2.2.1 (sr2lnktTr Γ t fp Y inst π F τ).2.2.2
        (j' / sr2lvgSL numJ nP / sr2lnktAO Γ t nPv) (j' / sr2lvgSL numJ nP % sr2lnktAO Γ t nPv) ∧
      j.val / nP = j' % sr2lvgSL numJ nP)
  rcv τ D g := if h : Γ.nktPool fp t (sr2lnktRT Γ Y (sr2lnktTr Γ t fp Y inst π F τ).1
      (sr2lnktTr Γ t fp Y inst π F τ).2.2.1 g) (Γ.nktBit fp t D.1.val (π D.2).val)
      ((π D.2).val / Γ.PA t) < nPv then ⟨_, h⟩ else π D.2

end Lab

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
# Nested kind RAM, edge writer: the class list of the labelling (`ModSr2LayNestedKindRamEdBr`)

Prefix `sr2lnkrtEdBr`. The contract's class list `(tups φ ξ₀).map (pop, sig)` for the nested
labelling `sr2lnktLab` is `trips.map (popF, sigF)` with `popF e = if e.1 then pOut else pIn` and
`sigF e = sr2lnktSig e.1 e.2.1 e.2.2.1` (`sr2lnkrtEdBr_cls`). The contract's `etup` is
`idxOf trips (EdgeT x)` by definition (`sr2lnkrtEdBr_etup`). Every `sigF` has length
`sr2lnklG ent` (`sr2lnkrtEdBr_sig_len`).
-/

namespace APSPResearch.Modular.SharedRows

section Br

variable {ent : List IncFactor × ℕ} (Γ : Sr2lnklGeo ent) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))) (Y : Sr2lnktFS Γ)
  {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
  (F : Sr2lcFrame numR numJ nPv)

/-- The population of a tuple. -/
def sr2lnkrtEdBrPop (pIn pOut : ℕ) (e : Bool × ℕ × ℕ × ℕ) : ℕ := if e.1 then pOut else pIn

/-- The crossing counts of a tuple. -/
def sr2lnkrtEdBrSig (e : Bool × ℕ × ℕ × ℕ) : List ℕ := sr2lnktSig Γ t fp Y e.1 e.2.1 e.2.2.1

theorem sr2lnkrtEdBr_sig_len (e : Bool × ℕ × ℕ × ℕ) :
    (sr2lnkrtEdBrSig Γ t fp Y e).length = sr2lnklG ent := by
  simp [sr2lnkrtEdBrSig, sr2lnktSig]

/-- **The class list.** -/
theorem sr2lnkrtEdBr_cls (rd : Sr2lcRd numI w) (ξ : ℕ → ZMod (2 ^ w)) (pIn pOut nP nP' : ℕ) :
    (sr2ltmTups inst π F rd ξ (sr2lnktLab Γ t fp Y inst π F pIn pOut nP) nP').map
        (fun c => (c.pop, c.sig)) =
      (sr2lnktTrips Γ t fp Y inst π F).map
        (fun e => (sr2lnkrtEdBrPop pIn pOut e, sr2lnkrtEdBrSig Γ t fp Y e)) := by
  refine List.ext_getElem (by simp [sr2lnktLab]) fun τ h1 h2 => ?_
  simp only [List.length_map] at h2
  simp only [List.getElem_map, sr2ltm_get, sr2ltmTup, sr2lnktLab, sr2lnktTr,
    List.getD_eq_getElem _ _ h2, sr2lnkrtEdBrPop, sr2lnkrtEdBrSig]

/-- **The tuple index** of an edge. -/
theorem sr2lnkrtEdBr_etup (pIn pOut nP : ℕ) (x : Sr2lcEdge numR numJ nPv) :
    (sr2lnktLab Γ t fp Y inst π F pIn pOut nP).etup x =
      (sr2lnktTrips Γ t fp Y inst π F).idxOf (sr2lnktEdgeT Γ t fp Y π x) := rfl

end Br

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
# Affine moments: uniform shifts, common frames and fixed fractions (`ModSr2LayAffineKindMomFix`)

* `sr2lkm_mat_mean_eq`: `M x + c` is uniform (`srLinMap_zmod17_uniform` plus a translation).
* `sr2lkm_fix_sites_card`: fixed words of a shift vector `y` factor over sites
  (`2^17` at a zero shift, `2` at a nonzero one, `srShift17_fix_card`).
* `sr2lkm_fix_mean_eq`: the mean fixed fraction under a uniform shift vector is `φ^m`,
  `φ = (1 + 16·2^{-16})/17` (`sr2lkmPhi`); at a random matrix and `x ≠ 0` likewise
  (`sr2lkm_mat_fix_mean_eq`).
* `sr2lkm_fixFracX_mean_le`, `sr2lkm_fixFracK_mean_le`: the `hE_X`/`hE_K` means of W17
  (`srPrime17FixFracX/K`) for a uniform matrix `PF`/`PO`: at most `(17^k − 1) φ^m`.
* `sr2lkm_mat_joint_mean_le`: common-frame moment `E_M Π_s 2^{-u|(S_s + (Mx+c)_s) \ T_s|}`
  `≤ Π_s θ^{joint}_s` (`srThetaNums 17 … true`).
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Finset

/-- The mean fixed fraction of one prime-17 site, `(1 + 16·2^{-16})/17`. -/
noncomputable def sr2lkmPhi : ℝ := (1 + 16 * (2 : ℝ) ^ (-16 : ℤ)) / 17

theorem sr2lkmPhi_pos : 0 < sr2lkmPhi := by unfold sr2lkmPhi; positivity

theorem sr2lkmPhi_le_rate : sr2lkmPhi ≤ (2 : ℝ) ^ (-(17 * (srFreeRate 17 : ℝ))) :=
  srShift17_avg_fix_frac.2

/-- **Uniformity at a nonzero argument**: `M x + c` is a uniform shift vector. -/
theorem sr2lkm_mat_mean_eq {m k : ℕ} (x : Fin k → ZMod 17) (hx : x ≠ 0) (c : Fin m → ZMod 17)
    (G : (Fin m → ZMod 17) → ℝ) :
    (∑ M : Fin m → Fin k → ZMod 17, G (fun s => srMat17Hom M x s + c s)) /
        (Fintype.card (Fin m → Fin k → ZMod 17) : ℝ) =
      (∑ y : Fin m → ZMod 17, G y) / (17 : ℝ) ^ m := by
  have hunif := srLinMap_zmod17_uniform (m := m) x hx (fun y => G (fun s => y s + c s))
  have hcard : (Fintype.card (Fin m → ZMod 17) : ℝ) = (17 : ℝ) ^ m := by
    rw [Fintype.card_fun, ZMod.card 17, Fintype.card_fin]; push_cast; rfl
  have htr : ∑ y : Fin m → ZMod 17, G (fun s => y s + c s) = ∑ y : Fin m → ZMod 17, G y :=
    Equiv.sum_comp (Equiv.addRight c) G
  simp only [srMat17Hom_apply]
  rw [hunif, htr, hcard]

/-- Fixed words of a shift vector factor over the sites. -/
theorem sr2lkm_fix_sites_card {m : ℕ} (y : Fin m → ZMod 17) :
    ((univ.filter fun w : SrSites17 m => (fun s => srShift17ActWord (y s) (w s)) = w).card : ℝ) =
      ∏ s, ((univ.filter fun w : SrWord17 => srShift17ActWord (y s) w = w).card : ℝ) := by
  have heq : (univ.filter fun w : SrSites17 m => (fun s => srShift17ActWord (y s) (w s)) = w) =
      Fintype.piFinset fun s => univ.filter fun w : SrWord17 => srShift17ActWord (y s) w = w := by
    ext w; simp [Fintype.mem_piFinset, funext_iff]
  rw [heq, Fintype.card_piFinset]; push_cast; rfl

/-- One site: `Σ_b |Fix(b)| = 17 · 2^17 · φ`. -/
theorem sr2lkm_fix_site_sum :
    ∑ b : ZMod 17, ((univ.filter fun w : SrWord17 => srShift17ActWord b w = w).card : ℝ) =
      17 * (2 : ℝ) ^ 17 * sr2lkmPhi := by
  have h := srShift17_avg_fix_frac.1
  unfold sr2lkmPhi
  rw [div_eq_iff (by positivity)] at h
  rw [h]; ring

/-- **Mean fixed fraction under a uniform shift vector** is `φ^m`. -/
theorem sr2lkm_fix_mean_eq (m : ℕ) :
    (∑ y : Fin m → ZMod 17,
        ((univ.filter fun w : SrSites17 m => (fun s => srShift17ActWord (y s) (w s)) = w).card : ℝ)) /
        (17 : ℝ) ^ m / ((2 ^ (17 * m) : ℕ) : ℝ) = sr2lkmPhi ^ m := by
  simp_rw [sr2lkm_fix_sites_card]
  rw [← Fintype.prod_sum (fun (_ : Fin m) (b : ZMod 17) =>
    ((univ.filter fun w : SrWord17 => srShift17ActWord b w = w).card : ℝ))]
  simp only [sr2lkm_fix_site_sum, prod_const, card_univ, Fintype.card_fin]
  push_cast
  rw [pow_mul, mul_pow, mul_pow]
  field_simp

/-- **Mean fixed fraction at a random matrix** and a nonzero argument: `φ^m`. -/
theorem sr2lkm_mat_fix_mean_eq {m k : ℕ} (x : Fin k → ZMod 17) (hx : x ≠ 0) :
    (∑ M : Fin m → Fin k → ZMod 17,
        ((univ.filter fun w : SrSites17 m =>
          (fun s => srShift17ActWord (srMat17Hom M x s) (w s)) = w).card : ℝ)) /
        (Fintype.card (Fin m → Fin k → ZMod 17) : ℝ) / ((2 ^ (17 * m) : ℕ) : ℝ) = sr2lkmPhi ^ m := by
  have h := sr2lkm_mat_mean_eq (m := m) x hx 0 (fun y =>
    ((univ.filter fun w : SrSites17 m => (fun s => srShift17ActWord (y s) (w s)) = w).card : ℝ))
  simp only [Pi.zero_apply, add_zero] at h
  rw [h, sr2lkm_fix_mean_eq]

/-- `hE_X` for a uniform matrix `PF = M` on the fixed section (`X = (ZMod 17)^k`):
the mean of `srPrime17FixFracX` is `(17^k − 1) φ^m`. -/
theorem sr2lkm_fixFracX_mean_eq {Kgrp : Type*} [AddCommGroup Kgrp] {mF mO k : ℕ}
    (PFO : (Fin k → ZMod 17) →+ (Fin mO → ZMod 17)) (PO : Kgrp →+ (Fin mO → ZMod 17)) :
    (∑ M : Fin mF → Fin k → ZMod 17, srPrime17FixFracX (srMat17Hom M) PFO PO) /
        (Fintype.card (Fin mF → Fin k → ZMod 17) : ℝ) =
      ((17 ^ k - 1 : ℕ) : ℝ) * sr2lkmPhi ^ mF := by
  unfold srPrime17FixFracX
  simp only [srPrime17Action]
  rw [← Finset.sum_div, Finset.sum_comm, Finset.sum_div, Finset.sum_div]
  have hterm : ∀ x ∈ (univ : Finset (Fin k → ZMod 17)).erase 0,
      (∑ M : Fin mF → Fin k → ZMod 17,
        ((univ.filter fun w : SrSites17 mF =>
          (fun s => srShift17ActWord (srMat17Hom M x s) (w s)) = w).card : ℝ)) /
        ((2 ^ (17 * mF) : ℕ) : ℝ) / (Fintype.card (Fin mF → Fin k → ZMod 17) : ℝ) =
        sr2lkmPhi ^ mF := by
    intro x hx
    rw [div_right_comm]
    exact sr2lkm_mat_fix_mean_eq x (ne_of_mem_erase hx)
  calc _ = ∑ _x ∈ (univ : Finset (Fin k → ZMod 17)).erase 0, sr2lkmPhi ^ mF :=
        Finset.sum_congr rfl fun x hx => by convert hterm x hx <;> exact (Finset.filter_congr_decidable _ _ _).trans (Finset.filter_congr_decidable _ _ _).symm
    _ = _ := by
        rw [sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fun,
          ZMod.card, Fintype.card_fin]




end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Affine moments for the prime-17 frames (`ModSr2LayAffineKindMom`)

1. `srClassMomentSum` pairs the masks *per site, independently of the digits and the tuple*
   (`srSiteExch (maskFS s) (maskFT s) (gF ω τ s)`). Real frames order the multiset of sites
   uniformly, so the mask met at a site depends on `(ω, τ)`; the separated score `D` (tilts `Y`)
   is exactly the average over that order (`sr2lkm_sep_section_le`), which a fixed pairing cannot
   express. (The old root proof avoided this by fixing one permutation `π` per block, then
   tensoring — not available inside a per-layer conditional-expectation estimator.)
2. `hE_raw` has no population factor: `E = Σ_{τ ∈ pop c}(…)/D^K` is compared to `2^{-S}` with
   `S` a pure score, but a class has `N^{a_c}` tuples (`a_main = k`, `a_pure = t + z`).
3. The constant is exactly `1`, but the true bounds lose `(n+1)^{|κ|}` per block (and `2` per
   block for conditioning on good local maps), i.e. `N^{O(log b / b)}`.
Minimal fix: make the moment an arbitrary nonnegative function. Replace `gF, gO, maskF*, maskO*`
by `mom : SrTupleClass → (Fin K → Fin D) → ℝ` with `0 ≤ mom`, and `hE_raw` by
`∀ c, (Σ_ω mom c ω)/D^K ≤ Cpoly · |pop c| · 2^{-S_c}`-type bound with an explicit slack `Cpoly`
(the proof of `srPrime17_derand_exists` only uses nonnegativity). In the layout core the
estimator route (`ModSr2LayCondMean`, `sr2lce_*`) needs only these means, not the witness.
**Done (main-approved, W17 untouched):** `ModSr2LayAffineKindMomDerand` has
`Sr2lkmDerandWitness`, `sr2lkm_derand_exists_gen` (any nonnegative `mom`, positive bounds) and
`sr2lkm_derand_exists` (bound `Cslack · popN c · 2^{-S c}`, `popN ≥ 1`; `sr2lkm_allow_eq_gain`
rewrites it as `2^{-gain}`), plus the estimator form for `Sr2lakFD.pe` (ModSr2LayAffineKindFam):
`pe := sr2lceInt D (sr2lkmPot T Bd)`, `peB := pe []` (`pe_init` is `le_rfl`, `pe_step` is
`sr2lceInt_step`), and `sr2lkm_pot_final`: test means `≤ B_i μ_i` ⇒ at a good frame
`T_i φ ≤ B_i (Σ μ + 1/D)`. With `B_c = Cslack·popN_c·2^{-b S_c}` and `Cslack ≤ N^{η}` this is
`pe_final` (gain = `S − a`).

**Remaining, in order:**
1. (needs `sr2lakFam`) Express each tuple's exchange in the frame digits: fixed section =
   distinct frames (`D_f`) when the sources differ, else common frame with shift `E Δx`
   (`sr2lkm_mat_joint_mean_le`, `Δx ≠ 0`); omitted section = distinct local frames (`D_o`) when the
   local keys differ, else common frame with shift `P(arg)`: `O_o` when the projected argument is
   nonzero, probability `≤ 2^{-bρ}` (pure) / `2^{-b(ρ+x_f)}` (main) otherwise. Product over blocks.
2. The checker link: `srLookupQ (srEvalMaskSection 17 sites Y powers).sepVals u =
   Σ_i m_i srLg(Y_i mass / Σ_j m_j Y_j θ_ij)` (and `jointVals`) for a general site list (the root
   proof did this per instance by `decide +kernel`, `srRootF_eval_sums_ok`), then
   `srDiv_le_two_rpow_neg_srLg` (ModSrRootPrimaryMask2Sub) turns the product bounds here into
   `2^{-b·D}`, `2^{-b·O}` at `c_i = b·m_i`.
3. Block-diagonal `E`, `P` (independent per block): the fixed-fraction mean is
   `Σ_{x ≠ 0} Π_{β : x_β ≠ 0} φ^{m_β}`; per block use `sr2lkm_mat_fix_mean_eq`.

Pitfall: `srPrime17FixFracX` unfolds with a decidability instance that differs from the plain
filter; close the gap with `Finset.filter_congr_decidable` (a plain `convert` times out).
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Finset

section Section

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Separated site factor `θ^{sep}_{ij} ≥ E_g 2^{-u|g S_j \ S_i|}` (checker numerator / scale). -/
noncomputable def sr2lkmThSep (msk : κ → ℕ) (u : ℚ) (i j : κ) : ℝ :=
  ((srThetaNums 17 (msk i) (srMaskBits 17 (msk j)) false [srPowTable 17 (srFactorNum u)]).headD 0 : ℝ) /
    (srScale : ℝ)


theorem sr2lkmThSep_nonneg (msk : κ → ℕ) (u : ℚ) (i j : κ) : 0 ≤ sr2lkmThSep msk u i j := by
  unfold sr2lkmThSep; have := srScale_pos; positivity

/-- A power of a sum of exchanges is a product over the positions. -/
theorem sr2lkm_pow_sum (q : ℝ) (e : ι → ℕ) : q ^ (∑ p, e p) = ∏ p, q ^ e p :=
  (Finset.prod_pow_eq_pow_sum _ _ _).symm

/-- Orientation mean at fixed site order: `E_g Π_p 2^{-u|g_p S_{r p} \ S_{d p}|} ≤ Π_p θ^{sep}`. -/
theorem sr2lkm_orient_mean_le (msk : κ → ℕ) (hmsk : ∀ i, msk i < 2 ^ 17) {u : ℚ} (hu : 0 ≤ u)
    (d r : ι → κ) :
    (∑ g : ι → SrAff17, ((2 : ℝ) ^ (-(u : ℝ))) ^ (∑ p, srSiteExch (msk (r p)) (msk (d p)) (g p))) /
        (272 : ℝ) ^ Fintype.card ι ≤
      ∏ p, sr2lkmThSep msk u (d p) (r p) := by
  simp_rw [sr2lkm_pow_sum]
  rw [← Fintype.prod_sum (fun p (g : SrAff17) =>
    ((2 : ℝ) ^ (-(u : ℝ))) ^ srSiteExch (msk (r p)) (msk (d p)) g)]
  rw [show (272 : ℝ) ^ Fintype.card ι = ∏ _p : ι, (272 : ℝ) by rw [prod_const, card_univ],
    ← Finset.prod_div_distrib]
  refine Finset.prod_le_prod (fun p _ => div_nonneg (Finset.sum_nonneg fun _ _ => by positivity)
    (by norm_num)) fun p _ => ?_
  have h := srThetaNums_17_sep_bound (msk (r p)) (msk (d p)) (hmsk _) hu
  unfold sr2lkmThSep
  rw [div_eq_mul_inv, mul_comm, ← one_div]
  exact h

theorem sr2lkm_sep_section_le (msk : κ → ℕ) (hmsk : ∀ i, msk i < 2 ^ 17) {u : ℚ} (hu : 0 ≤ u)
    (d : ι → κ) (Y : κ → ℝ) (hY : ∀ j, 0 < Y j) :
    (∑ σ : Equiv.Perm ι, ∑ g : ι → SrAff17,
        ((2 : ℝ) ^ (-(u : ℝ))) ^ (∑ p, srSiteExch (msk (d (σ p))) (msk (d p)) (g p))) /
        (((Fintype.card ι).factorial : ℝ) * (272 : ℝ) ^ Fintype.card ι) ≤
      ((Fintype.card ι + 1 : ℕ) : ℝ) ^ Fintype.card κ *
        ∏ i, ((∑ j, sr2lkmThSep msk u i j * ((sr2lkmCnt d j : ℝ) / (Fintype.card ι : ℝ)) * Y j) /
          Y i) ^ sr2lkmCnt d i := by
  have hfact : (0 : ℝ) < ((Fintype.card ι).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h272 : (0 : ℝ) < (272 : ℝ) ^ Fintype.card ι := by positivity
  have hstep : (∑ σ : Equiv.Perm ι, ∑ g : ι → SrAff17,
        ((2 : ℝ) ^ (-(u : ℝ))) ^ (∑ p, srSiteExch (msk (d (σ p))) (msk (d p)) (g p))) /
        (((Fintype.card ι).factorial : ℝ) * (272 : ℝ) ^ Fintype.card ι) ≤
      (∑ σ : Equiv.Perm ι, ∏ p, sr2lkmThSep msk u (d p) (d (σ p))) /
        ((Fintype.card ι).factorial : ℝ) := by
    rw [mul_comm, ← div_div, Finset.sum_div]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun σ _ => ?_) hfact.le
    exact sr2lkm_orient_mean_le msk hmsk hu d (fun p => d (σ p))
  refine hstep.trans ((sr2lkm_perm_mean_le d (sr2lkmThSep msk u) (sr2lkmThSep_nonneg msk u) Y hY).trans
    (le_of_eq ?_))
  congr 1
  exact sr2lkm_prod_type d (fun i => (∑ j, sr2lkmThSep msk u i j *
    ((sr2lkmCnt d j : ℝ) / (Fintype.card ι : ℝ)) * Y j) / Y i)


end Section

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
# Shared-rows 2.8532298: conditional means as pessimistic estimators (`ModSr2LayCondMean`)

Generic support for the estimator fields `pe_step`, `pe_init`, `pe_final` of `Sr2lcFamOK`
(`ModSr2LayCoreDefs`), for any kind. For a nonnegative potential `f` on the frame indices
`Fin nd → Fin rad` (e.g. `Σ_α test_α / bound_α`, `sr2lvmPot`), the **conditional mean** over the
completions of a digit prefix

* has a next digit that does not increase it (`sr2lce_step`);
* is the mean at the empty prefix (`sr2lce_init`);
* is `f φ` at a full prefix (`sr2lce_final`);

and so does its integer scaling `⌊D · mean⌋` (`sr2lceInt`), which is the `pe` a kind's RAM
procedure computes (from closed-form local means, never by enumeration).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- The frame indices extending a digit prefix. -/
def sr2lceExt (nd rad : ℕ) (pre : List ℕ) : Finset (Fin nd → Fin rad) :=
  univ.filter fun φ => pre <+: sr2lcDigits φ

/-- Conditional mean of `f` over the completions of `pre`. -/
noncomputable def sr2lceMean {nd rad : ℕ} (f : (Fin nd → Fin rad) → ℝ) (pre : List ℕ) : ℝ :=
  (∑ φ ∈ sr2lceExt nd rad pre, f φ) / ((sr2lceExt nd rad pre).card : ℝ)

theorem sr2lce_digits_length {nd rad : ℕ} (φ : Fin nd → Fin rad) :
    (sr2lcDigits φ).length = nd := by
  simp [sr2lcDigits]

/-- A frame index realizing any digit list of length `≤ nd` with digits `< rad` as a prefix. -/
theorem sr2lce_ext_nonempty {nd rad : ℕ} (hrad : 0 < rad) (pre : List ℕ)
    (hlen : pre.length ≤ nd) (hlt : ∀ x ∈ pre, x < rad) : (sr2lceExt nd rad pre).Nonempty := by
  refine ⟨fun s => if h : s.val < pre.length then ⟨pre[s.val], hlt _ (List.getElem_mem h)⟩
    else ⟨0, hrad⟩, ?_⟩
  simp only [sr2lceExt, mem_filter, mem_univ, true_and]
  rw [List.prefix_iff_eq_take]
  apply List.ext_getElem
  · simp [sr2lce_digits_length, hlen]
  · intro n h1 h2
    simp only [List.getElem_take, sr2lcDigits, List.getElem_ofFn]
    simp [h1]

/-- Extending a prefix by one digit splits the completions. -/
theorem sr2lce_ext_split {nd rad : ℕ} (pre : List ℕ) (hlen : pre.length < nd) :
    sr2lceExt nd rad pre =
      (range rad).biUnion fun d => sr2lceExt nd rad (pre ++ [d]) := by
  ext φ
  simp only [sr2lceExt, mem_filter, mem_univ, true_and, mem_biUnion, mem_range]
  constructor
  · intro h
    have hl : pre.length < (sr2lcDigits φ).length := by rw [sr2lce_digits_length]; exact hlen
    refine ⟨(sr2lcDigits φ)[pre.length], ?_, ?_⟩
    · simp [sr2lcDigits]
    · rw [List.prefix_iff_eq_take] at h ⊢
      rw [List.length_append, List.length_singleton, List.take_add_one, ← h]
      simp [List.getElem?_eq_getElem hl]
  · rintro ⟨d, _, h⟩
    exact (List.prefix_append pre [d]).trans h

theorem sr2lce_ext_disj {nd rad : ℕ} (pre : List ℕ) :
    (↑(range rad) : Set ℕ).PairwiseDisjoint fun d => sr2lceExt nd rad (pre ++ [d]) := by
  intro d₁ _ d₂ _ hne
  simp only [Function.onFun]
  rw [disjoint_left]
  intro φ h₁ h₂
  simp only [sr2lceExt, mem_filter, mem_univ, true_and] at h₁ h₂
  have := List.prefix_of_prefix_length_le h₁ h₂ (by simp)
  have h3 := (List.prefix_append_right_inj pre).mp this
  simp at h3
  exact hne h3

/-- **Step**: from a prefix shorter than `nd`, some next digit `d < rad` does not increase the
conditional mean. -/
theorem sr2lce_step {nd rad : ℕ} (hrad : 0 < rad) (f : (Fin nd → Fin rad) → ℝ)
    (pre : List ℕ) (hlen : pre.length < nd) (hlt : ∀ x ∈ pre, x < rad) :
    ∃ d < rad, sr2lceMean f (pre ++ [d]) ≤ sr2lceMean f pre := by
  have hne : ∀ d < rad, (sr2lceExt nd rad (pre ++ [d])).Nonempty := fun d hd =>
    sr2lce_ext_nonempty hrad _ (by simp; omega) (by
      intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hlt x hx
      · exact hd)
  by_contra hall
  push Not at hall
  have hsplit := sr2lce_ext_split (rad := rad) pre hlen
  have hS : ∑ φ ∈ sr2lceExt nd rad pre, f φ =
      ∑ d ∈ range rad, ∑ φ ∈ sr2lceExt nd rad (pre ++ [d]), f φ := by
    rw [hsplit, sum_biUnion (sr2lce_ext_disj pre)]
  have hC : ((sr2lceExt nd rad pre).card : ℝ) =
      ∑ d ∈ range rad, ((sr2lceExt nd rad (pre ++ [d])).card : ℝ) := by
    rw [hsplit, card_biUnion (sr2lce_ext_disj pre)]; push_cast; rfl
  set m := sr2lceMean f pre
  have hlt' : ∀ d ∈ range rad,
      m * ((sr2lceExt nd rad (pre ++ [d])).card : ℝ) <
        ∑ φ ∈ sr2lceExt nd rad (pre ++ [d]), f φ := by
    intro d hd
    have hd' := mem_range.mp hd
    have hc : (0 : ℝ) < (sr2lceExt nd rad (pre ++ [d])).card := by
      exact_mod_cast (hne d hd').card_pos
    have := hall d hd'
    unfold sr2lceMean at this
    rw [lt_div_iff₀ hc] at this
    exact this
  have hsum := sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hrad.ne') hlt'
  rw [← mul_sum, ← hC, ← hS] at hsum
  have hc0 : (0 : ℝ) < (sr2lceExt nd rad pre).card := by
    exact_mod_cast (sr2lce_ext_nonempty hrad pre hlen.le hlt).card_pos
  have : m * ((sr2lceExt nd rad pre).card : ℝ) = ∑ φ ∈ sr2lceExt nd rad pre, f φ := by
    simp only [m, sr2lceMean]; field_simp
  linarith

/-- **Init**: the empty prefix gives the mean over all frame indices. -/
theorem sr2lce_init {nd rad : ℕ} (f : (Fin nd → Fin rad) → ℝ) :
    sr2lceMean f [] = (∑ φ, f φ) / (Fintype.card (Fin nd → Fin rad) : ℝ) := by
  have : sr2lceExt nd rad [] = univ := by
    ext φ; simp [sr2lceExt]
  simp [sr2lceMean, this]

/-- **Final**: at the full digit list of `φ` the conditional mean is `f φ`. -/
theorem sr2lce_final {nd rad : ℕ} (f : (Fin nd → Fin rad) → ℝ) (φ : Fin nd → Fin rad) :
    sr2lceMean f (sr2lcDigits φ) = f φ := by
  have : sr2lceExt nd rad (sr2lcDigits φ) = {φ} := by
    ext ψ
    simp only [sr2lceExt, mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro h
      have he := h.eq_of_length (by simp [sr2lce_digits_length])
      funext s
      have := congrArg (fun l => l[s.val]?) he
      simp [sr2lcDigits] at this
      exact Fin.ext this.symm
    · rintro rfl; exact List.prefix_refl _
  simp [sr2lceMean, this]

/-! ## Integer scaling -/

/-- The integer estimator `⌊D · mean⌋`. -/
noncomputable def sr2lceInt {nd rad : ℕ} (D : ℕ) (f : (Fin nd → Fin rad) → ℝ)
    (pre : List ℕ) : ℕ :=
  ⌊(D : ℝ) * sr2lceMean f pre⌋₊

theorem sr2lceInt_step {nd rad : ℕ} (hrad : 0 < rad) (D : ℕ) (f : (Fin nd → Fin rad) → ℝ)
    (pre : List ℕ) (hlen : pre.length < nd) (hlt : ∀ x ∈ pre, x < rad) :
    ∃ d < rad, sr2lceInt D f (pre ++ [d]) ≤ sr2lceInt D f pre := by
  obtain ⟨d, hd, hle⟩ := sr2lce_step hrad f pre hlen hlt
  exact ⟨d, hd, Nat.floor_le_floor (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _))⟩

/-- **Final, integer form**: `⌊D f φ⌋ ≤ ⌊D · mean⌋` gives `f φ < mean + 1/D` (for `f ≥ 0`). -/
theorem sr2lceInt_final {nd rad : ℕ} {D : ℕ} (hD : 0 < D) (f : (Fin nd → Fin rad) → ℝ)
    (hf : ∀ φ, 0 ≤ f φ) (φ : Fin nd → Fin rad)
    (h : sr2lceInt D f (sr2lcDigits φ) ≤ sr2lceInt D f []) :
    f φ ≤ sr2lceMean f [] + 1 / D := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  unfold sr2lceInt at h
  rw [sr2lce_final] at h
  have hm : 0 ≤ sr2lceMean f [] := by
    unfold sr2lceMean
    exact div_nonneg (sum_nonneg fun _ _ => hf _) (Nat.cast_nonneg _)
  have h1 : (D : ℝ) * f φ < ⌊(D : ℝ) * f φ⌋₊ + 1 := Nat.lt_floor_add_one _
  have h2 : (⌊(D : ℝ) * f φ⌋₊ : ℝ) ≤ ⌊(D : ℝ) * sr2lceMean f []⌋₊ := by exact_mod_cast h
  have h3 : (⌊(D : ℝ) * sr2lceMean f []⌋₊ : ℝ) ≤ (D : ℝ) * sr2lceMean f [] :=
    Nat.floor_le (mul_nonneg hDr.le hm)
  have : (D : ℝ) * f φ < (D : ℝ) * (sr2lceMean f [] + 1 / D) := by
    rw [mul_add, mul_one_div_cancel hDr.ne']; linarith
  exact (lt_of_mul_lt_mul_left this hDr.le).le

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
# Affine moments: generic two-moment derandomization (`ModSr2LayAffineKindMomDerand`)

Here the class moment is an arbitrary nonnegative function
`mom c ω` of the digits, and its mean is bounded by

  `(Σ_ω mom c ω) / D^K ≤ Cslack · popN c · 2^{−S c}`,

with `popN c ≥ 1` the class population (`N^{a_c}` tuples) and `S c` the class score in **bits**
(`b·S` at block length `b`, i.e. `S c · log₂ N` at the root scale). The gain is `S c − log₂ popN c`,
so `popN c · 2^{−S c} = 2^{−gain}` and the bound is `Cslack` times the moment allowance;
`Cslack = (n+1)^{#types} · 2^{#blocks}`-type losses are `N^{O(log b / b)} ≤ N^η` for a large
block length `b`.

`sr2lkm_derand_exists` returns one digit vector `ωStar` with every class moment at most
`C_test · Cslack · popN c · 2^{−S c}`, together with the orbit-count/faithfulness bounds for the
`X`/`K` actions (from the `hE_X`/`hE_K` means), the full-rank projection and the balanced prefix
lookup, exactly as `SrPrime17DerandWitness`.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Finset

/-- **Generic two-moment derandomization witness**: as `SrPrime17DerandWitness`, with the class
moment an arbitrary function `mom`. -/
structure Sr2lkmDerandWitness
    {K D mF mO y f_X a' x_f' n' b' A B hOrd : ℕ}
    {X Kgrp ι_key : Type*}
    [AddCommGroup X] [Fintype X] [DecidableEq X] [LinearOrder X]
    [AddCommGroup Kgrp] [Fintype Kgrp] [DecidableEq Kgrp] [LinearOrder Kgrp]
    [Fintype ι_key]
    (mom : SrTupleClass → (Fin K → Fin D) → ℝ)
    (PF_cand : (Fin K → Fin D) → X →+ (Fin mF → ZMod 17))
    (PFO_cand : (Fin K → Fin D) → X →+ (Fin mO → ZMod 17))
    (PO_cand : (Fin K → Fin D) → Kgrp →+ (Fin mO → ZMod 17))
    (expectBound : SrTupleClass → ℝ) (C_test : ℝ)
    (S : ι_key → Finset (Fin (A * B))) where
  ωStar : Fin K → Fin D
  P_lin : (Fin (y + f_X) → ZMod 2) →ₗ[ZMod 2] (Fin (a' + x_f') → ZMod 2)
  σ : Equiv.Perm (Fin (A * B))
  lookup : ι_key → Fin A → ℕ → ℕ
  hMoments : ∀ c : SrTupleClass, mom c ωStar ≤ C_test * expectBound c
  hOrbitsX :
    ((srPrime17OrbitsX (PF_cand ωStar) (PFO_cand ωStar) (PO_cand ωStar)).card : ℝ) ≤
      2 * ((2 ^ (17 * mF) : ℕ) : ℝ) / (Fintype.card X : ℝ) ∧
    ∀ x : X, x ≠ 0 → ∃ w : SrSites17 mF,
      (srPrime17Action (PF_cand ωStar) (PFO_cand ωStar) (PO_cand ωStar)).F x w ≠ w
  hOrbitsK :
    ((srPrime17OrbitsK (PF_cand ωStar) (PFO_cand ωStar) (PO_cand ωStar)).card : ℝ) ≤
      2 * ((2 ^ (17 * mO) : ℕ) : ℝ) / (Fintype.card Kgrp : ℝ) ∧
    ∀ k : Kgrp, k ≠ 0 → ∃ w : SrSites17 mO,
      (srPrime17Action (PF_cand ωStar) (PFO_cand ωStar) (PO_cand ωStar)).O 0 k w ≠ w
  hFullRank : Function.Surjective P_lin
  hOrbitDeg : ∀ {α : Type*} (W : Finset α) (r : α → ℕ) (S_pkt : ℕ)
    (place : Fin (2 ^ b') → Fin (2 ^ n') → α) (neighbors : Finset ℕ),
    (∀ p ∈ neighbors, ∃ x ∈ W, a1Packet W r S_pkt x = p ∧
      ∃ tg : Fin (2 ^ b'), ∃ bt : Fin (2 ^ n'), r x = r (place tg bt)) →
    neighbors.card ≤ 2 ^ (n' + b')
  hLookupBound : ∀ key a u, lookup key a u ≤ B
  hPrefixBal : ∀ key a,
    ((S key).filter fun x => A1IncPrefix.preIx (σ x) = a).card < hOrd
  hLookupRec : ∀ key, ∀ x ∈ S key, ∃ u < hOrd,
    lookup key (A1IncPrefix.preIx (σ x)) u = (A1IncPrefix.suffix (σ x)).val + 1




/-! ## The affine estimator as a normalized potential (`pe` of `Sr2lakFD`) -/

/-- The normalized potential `Σ_i T_i φ / B_i` over finitely many nonnegative tests (class moments,
fixed fractions, rank/balance tests) with positive allowances `B_i`. -/
noncomputable def sr2lkmPot {ιt : Type*} [Fintype ιt] {nd rad : ℕ}
    (T : ιt → (Fin nd → Fin rad) → ℝ) (Bd : ιt → ℝ) (φ : Fin nd → Fin rad) : ℝ :=
  ∑ i, T i φ / Bd i

theorem sr2lkmPot_nonneg {ιt : Type*} [Fintype ιt] {nd rad : ℕ}
    {T : ιt → (Fin nd → Fin rad) → ℝ} {Bd : ιt → ℝ} (hT : ∀ i φ, 0 ≤ T i φ)
    (hB : ∀ i, 0 < Bd i) (φ : Fin nd → Fin rad) : 0 ≤ sr2lkmPot T Bd φ :=
  Finset.sum_nonneg fun i _ => div_nonneg (hT i φ) (hB i).le

/-- **Estimator, final form** (feeds `pe_final` with `pe := sr2lceInt D (sr2lkmPot T Bd)` and
`peB := pe []`; `pe_init` is then `le_rfl` and `pe_step` is `sr2lceInt_step`): if each test mean is
`≤ B_i · μ_i`, then at any good frame every test is `≤ B_i · (Σ μ + 1/D)`. -/
theorem sr2lkm_pot_final {ιt : Type*} [Fintype ιt] {nd rad D : ℕ} (hD : 0 < D)
    (T : ιt → (Fin nd → Fin rad) → ℝ) (Bd : ιt → ℝ) (hT : ∀ i φ, 0 ≤ T i φ)
    (hB : ∀ i, 0 < Bd i) (μ : ιt → ℝ)
    (hmean : ∀ i, (∑ φ, T i φ) / (Fintype.card (Fin nd → Fin rad) : ℝ) ≤ Bd i * μ i)
    (φ : Fin nd → Fin rad)
    (h : sr2lceInt D (sr2lkmPot T Bd) (sr2lcDigits φ) ≤ sr2lceInt D (sr2lkmPot T Bd) []) :
    ∀ i, T i φ ≤ Bd i * ((∑ j, μ j) + 1 / D) := by
  have hfin := sr2lceInt_final hD (sr2lkmPot T Bd) (sr2lkmPot_nonneg hT hB) φ h
  have hmean0 : sr2lceMean (sr2lkmPot T Bd) [] ≤ ∑ j, μ j := by
    rw [sr2lce_init]
    unfold sr2lkmPot
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← Finset.sum_div, div_right_comm, div_le_iff₀ (hB j)]
    calc (∑ φ, T j φ) / (Fintype.card (Fin nd → Fin rad) : ℝ) ≤ Bd j * μ j := hmean j
      _ = μ j * Bd j := mul_comm _ _
  intro i
  have hi : T i φ / Bd i ≤ sr2lkmPot T Bd φ :=
    Finset.single_le_sum (f := fun j => T j φ / Bd j)
      (fun j _ => div_nonneg (hT j φ) (hB j).le) (Finset.mem_univ i)
  have h3 : T i φ / Bd i ≤ (∑ j, μ j) + 1 / (D : ℝ) := by linarith
  have := (div_le_iff₀ (hB i)).mp h3
  linarith [mul_comm (Bd i) ((∑ j, μ j) + 1 / (D : ℝ))]

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Affine estimator with rational allowances (`ModSr2LayAffineKindRat`)

Design constraint (main, 2026-12-22): the core RAM computes `pe` exactly, so the estimator potential
must take rational values computable by integer arithmetic. Real powers such as `2^{−u}` with
`u = 1/2` are not allowed as allowances. This file gives the rational form of the affine
estimator recipe (`pe := sr2lceInt D (sr2lkmPot T Bd)`, `peB := pe []`):

* `sr2lakr_rat_upper`: every positive real `x` has a rational upper bound `θ` with
  `x ≤ θ ≤ (1 + 1/n²)·x` (use `θ_i ≥ Cslack · popN · 2^{−S_i}`, paying a factor `1 + 1/n²`).
* `sr2lakrPotQ T θ`: the potential `Σ_i T_i φ / θ_i` with rational tests and allowances; its real
  cast is `sr2lkmPot` (`sr2lakr_pot_cast`).
* `sr2lakrMeanQ` and `sr2lakr_int_eq`: `sr2lceInt D` of a rational-valued potential is the natural
  floor of `D ·` a rational conditional mean, so the RAM can evaluate it with integer arithmetic.
* `sr2lakr_pot_final`: the final estimator bound with rational allowances `θ_i ≥ b_i`, from means
  `≤ b_i μ_i` (real `b_i`, e.g. `Cslack · popN · 2^{−S}`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset




/-- Rational conditional mean over the completions of a prefix. -/
def sr2lakrMeanQ {nd rad : ℕ} (f : (Fin nd → Fin rad) → ℚ) (pre : List ℕ) : ℚ :=
  (∑ φ ∈ sr2lceExt nd rad pre, f φ) / ((sr2lceExt nd rad pre).card : ℚ)

theorem sr2lakr_mean_cast {nd rad : ℕ} (f : (Fin nd → Fin rad) → ℚ) (pre : List ℕ) :
    ((sr2lakrMeanQ f pre : ℚ) : ℝ) = sr2lceMean (fun φ => (f φ : ℝ)) pre := by
  unfold sr2lakrMeanQ sr2lceMean
  push_cast
  rfl

/-- **The integer estimator of a rational potential is rational arithmetic.** -/
theorem sr2lakr_int_eq {nd rad : ℕ} (D : ℕ) (f : (Fin nd → Fin rad) → ℚ) (pre : List ℕ) :
    sr2lceInt D (fun φ => (f φ : ℝ)) pre = ⌊(D : ℚ) * sr2lakrMeanQ f pre⌋₊ := by
  unfold sr2lceInt
  rw [← sr2lakr_mean_cast]
  have : (D : ℝ) * ((sr2lakrMeanQ f pre : ℚ) : ℝ) = (((D : ℚ) * sr2lakrMeanQ f pre : ℚ) : ℝ) := by
    push_cast; rfl
  rw [this]
  set q := (D : ℚ) * sr2lakrMeanQ f pre
  rcases le_or_gt 0 q with hq | hq
  · apply le_antisymm
    · apply Nat.le_floor
      have := Nat.floor_le (show (0 : ℝ) ≤ (q : ℝ) by exact_mod_cast hq)
      exact_mod_cast this
    · apply Nat.le_floor
      have := Nat.floor_le hq
      exact_mod_cast this
  · rw [Nat.floor_of_nonpos hq.le, Nat.floor_of_nonpos (by exact_mod_cast hq.le)]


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
# W16(d) nested kind, item 2 (price ledger identity) (`ModSr2LayNestedKindPrice`)

`alloc + w + B_* = F − d − sr2Eps`.

Mixing with `λ` (`Sr2LaySpecOK.st/w/d`, `F` linear) gives the frame's `price` exponent.
-/

namespace APSPResearch.Modular.SharedRows

/-- The outer-bin rate `B_* = B − w − k − o + m` of a nested block (`0` otherwise). -/
def sr2lnkOuterOf (b : Sr2Block) : ℚ :=
  match b.lrec with
  | .nested _ row _ => b.s.B - b.w - row.k - (row.chunks.1 + row.chunks.2.1) + row.m
  | _ => 0

/-- The per-unit cost of a sparse nested template is the envelope allowance. -/
theorem sr2lnk_cost_sparse {b : Sr2Block} {pc : ℚ} {row : Sr2HighAnchor} {grouped : Bool}
    (hr : b.lrec = .nested pc row grouped) (hb : Sr2BlockOK b)
    (hd : (sr2lnProd b.s row).isDense = false) {g : Sr2Gate}
    (hg : (sr2lnProd b.s row).gate = some g) :
    sr2lnkCostOf b = ((sr2lnProd b.s row).alloc : ℝ) := by
  have hP := (sr2ln_blk_ok hr hb).2.2.2.product
  have := hP.u_pos; have := hP.u_lt_c; have := sr2LSlack_pos
  have hc : (sr2lnProd b.s row).c ≠ 0 := by linarith
  simp only [sr2lnkCostOf, hr, hd, hg, Sr2ProductRec.axes]
  push_cast
  field_simp

/-- **The block budget identity**: `alloc + w + B_* = F − d − sr2Eps`. -/
theorem sr2lnk_budget_eq {b : Sr2Block} {pc : ℚ} {row : Sr2HighAnchor} {grouped : Bool}
    (hr : b.lrec = .nested pc row grouped) (hb : Sr2BlockOK b) :
    (sr2lnProd b.s row).alloc + b.w + sr2lnkOuterOf b = sr2fsF b.s - b.d - sr2Eps := by
  obtain ⟨-, hw, hdd, -⟩ := sr2ln_blk_ok hr hb
  simp only [sr2lnkOuterOf, hr, Sr2ProductRec.alloc, sr2lnProd, Sr2ProductRec.bound,
    Sr2ProductRec.l, Sr2ProductRec.c, sr2fsF, hw, hdd]
  ring



end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, edge writer: the donor table bridges (`ModSr2LayNestedKindRamEdNb`)

Prefix `sr2lnkrtEdNb`. Pure. The prep stores, per block `(s, g, c)` (`s < t`, `g < G`,
`c < Kc`, padding copies included) and kind `k < 3`, the word `Γ.nktRd (Γ.nktBit fp t v a) s g c k`
(the donor table `DW`).
* **`sr2lnkrtEdNb_rd`**: it is `nktWord` on a real block (`c < ks g`) and `0` on a padding block.
* **`sr2lnkrtEdNb_bit`**: the bit at position `nktPos s g c k i` (`i < nktW`) is bit `i` of the
  stored word.
* `sr2lnkrtEdNb_rd_lt`: the stored word is below `2 ^ nktWd g k`.
-/

namespace APSPResearch.Modular.SharedRows

namespace Sr2lnklGeo

variable {ent : List IncFactor × ℕ} (Γ : Sr2lnklGeo ent)

theorem sr2lnkrtEdNb_enc_false : ∀ (n : ℕ) (f : ℕ → Bool), (∀ i < n, f i = false) →
    sr2lvgEnc n f = 0
  | 0, _, _ => rfl
  | n + 1, f, h => by
    rw [sr2lvgEnc, sr2lnkrtEdNb_enc_false n _ fun i hi => h (i + 1) (by omega), h 0 (by omega)]
    rfl

/-- **The donor table entry**: the word on a real block, `0` on a padding block. -/
theorem sr2lnkrtEdNb_rd (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
    {t s g c k : ℕ} (hs : s < t) (hg : g < sr2lnklG ent) (hc : c < Γ.Kc) (hk : k < 3)
    (v a : ℕ) :
    Γ.nktRd (Γ.nktBit fp t v a) s g c k =
      if c < Γ.ks g then Γ.nktWord fp t v a s g c k else 0 := by
  split_ifs with hcs
  · exact Γ.nkt_rd_bits fp hs hg hcs hk v a
  · unfold nktRd
    refine sr2lnkrtEdNb_enc_false _ _ fun i hi => ?_
    have hiW : i < Γ.nktW := lt_trans hi (Γ.nkt_wd_lt hg k)
    obtain ⟨d1, d2, d3, d4, d5⟩ := Γ.nkt_pos_dec (s := s) hg hc hk hiW
    simp [nktBit, nktRB, d3, d4, d5, hcs]

theorem sr2lnkrtEdNb_rd_lt (f : ℕ → Bool) (s g c k : ℕ) : Γ.nktRd f s g c k < 2 ^ Γ.nktWd g k :=
  sr2lvg_enc_lt _ _

/-- **The bits of the donor at a position** are the bits of the stored word. -/
theorem sr2lnkrtEdNb_bit (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
    {t s g c k i : ℕ} (hs : s < t) (hg : g < sr2lnklG ent) (hc : c < Γ.Kc) (hk : k < 3)
    (hi : i < Γ.nktW) (v a : ℕ) :
    Γ.nktBit fp t v a (Γ.nktPos s g c k i) =
      (Γ.nktRd (Γ.nktBit fp t v a) s g c k).testBit i := by
  rw [sr2lnkrtEdNb_rd Γ fp hs hg hc hk]
  split_ifs with hcs
  · exact Γ.nkt_bit_pos fp hs hg hcs hk hi v a
  · obtain ⟨d1, d2, d3, d4, d5⟩ := Γ.nkt_pos_dec (s := s) hg hc hk hi
    simp [nktBit, nktRB, d3, d4, d5, hcs]

end Sr2lnklGeo

end APSPResearch.Modular.SharedRows

end
end
